import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2542728 : Store4 := (node (node (node (node (node (lf 155655) (lf 3691421747) (lf 68725987057749) (lf 3408183)) (node (lf 6493974569610265067656) (lf 4228341815) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 33537319477275) (lf 6241787981) (lf 131407143362735) (lf 15033720928)) (node (lf 30239724216359) (lf 14698602707) (lf 210014908956734) (lf 136353804124246))) (node (node (lf 2483200005) (lf 1499191) (lf 123709890928845) (lf 3244363)) (node (lf 46730922074131) (lf 2105505) (lf 127008828350631) (lf 126453501706256)) (node (lf 87421577519247) (lf 15906480269) (lf 1859795) (lf 11275165736)) (node (lf 11879653541) (lf 9002984002601856041108) (lf 3350935) (lf 138553901154406))) (node (node (lf 9597689991) (lf 2039961) (lf 52232909938719) (lf 3539287)) (node (lf 47830836387863) (lf 97926681115943859833552900) (lf 7584129065) (lf 138548666662936)) (node (lf 10805829789) (lf 16040845519) (lf 16577781975) (lf 138550545711156)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 3522841) (lf 7315365933))) (node (node (lf 92918464454789) (lf 68723570810925) (lf 12986944728738600452128) (lf 3244399)) (node (lf 18143619768329) (lf 1035941177349128326) (lf 68727060930637) (lf 100066161770526)) (node (lf 1859747) (lf 123709085573265) (lf 1711436586065690716) (lf 1597552)) (node (lf 12819226791) (lf 104576584825608357357961242) (lf 3211559) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 6863008549520194945170) (lf 68725987057693) (lf 3178813)) (node (lf 1204243) (lf 11732412989545260630046) (lf 7315693605) (lf 3473789)) (node (lf 85837127663781805736230924) (lf 7315497029) (lf 1007667) (lf 1335408)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 17249050873) (lf 15772418144))) (node (node (lf 10000343173) (lf 1396149973036613654) (lf 139103322218653) (lf 3457357)) (node (lf 46730922074117) (lf 680003) (lf 1108012517094375590) (lf 92369177608216)) (node (lf 8191210140627843104910) (lf 6375989319) (lf 16980582645) (lf 138549740404776)) (node (lf 483375) (lf 52232641372183) (lf 3514795) (lf 16644923512))) (node (node (lf 13355835527) (lf 4228341787) (lf 6375989279) (lf 3318163)) (node (lf 47832446984211) (lf 125908377182341) (lf 925737) (lf 98966515908636)) (node (lf 15100813471) (lf 1712209) (lf 3080313) (lf 123157516910646)) (node (lf 11611185293) (lf 136903762043093) (lf 3293467) (lf 11611185293))) (node (node (lf 112710479126669) (lf 12685107357) (lf 1585320401323032608) (lf 3359091)) (node (lf 1261025489527668744) (lf 1477224662940811272) (lf 139104127590573) (lf 125354929586206)) (node (lf 55528894308389) (lf 123159329751184) (lf 1711436585126035516) (lf 123159530176596)) (node (lf 16040583343) (lf 16846151899) (lf 3162411) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 1387141674136125460) (lf 68725718491165) (lf 3350935)) (node (lf 12013707411) (lf 105015642808479) (lf 1062975421309026468) (lf 3383707)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 2007267) (lf 100066832859176)) (node (lf 127005875298439) (lf 12544200348022960848916) (lf 3162371) (lf 15301697636))) (node (node (lf 11074183301) (lf 1499305) (lf 139103053652125) (lf 3391829)) (node (lf 117108525670547) (lf 1728707) (lf 843877) (lf 116558433779736)) (node (lf 18144022470681) (lf 100949364644900102929432590) (lf 16980549861) (lf 117659824472116)) (node (lf 1925293) (lf 1540282755446259734) (lf 3244301) (lf 16912449648))) (node (node (lf 7305658333200028598407) (lf 12819325107) (lf 123710025162911) (lf 3490145)) (node (lf 118208171532435) (lf 5839118407) (lf 876643) (lf 123155772080156)) (node (lf 15100813465) (lf 53331750412305) (lf 2056315) (lf 15772074038)) (node (lf 8707709976289488437388) (lf 1008925627905638552) (lf 3522845) (lf 8707709976289488437388))) (node (node (lf 113809185431687) (lf 16980091061) (lf 141302345441489) (lf 3375481)) (node (lf 10404369013426501148690) (lf 1695949) (lf 1957999) (lf 138549069316126)) (node (lf 88255274378863047984037892) (lf 6107603027) (lf 9445872513900345131196) (lf 14227996756)) (node (lf 11879702697) (lf 9224371956933029675162) (lf 3309867) (lf 11879702697)))) (node (node (node (lf 1089541) (lf 12148170917) (lf 123709890977949) (lf 3408201)) (node (lf 14161240211) (lf 1548449) (lf 1892455) (lf 92368640737296)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 2023635) (lf 117659019165736)) (node (lf 10920688686960707141640) (lf 119311307415701) (lf 3252619) (lf 138553766936676))) (node (node (lf 1543577607) (lf 1482921) (lf 53332690001951) (lf 3359063)) (node (lf 1237015) (lf 6778691653) (lf 7584145449) (lf 126454038577176)) (node (lf 53328528777241) (lf 14027448463) (lf 16443547829) (lf 12080472116)) (node (lf 1053944579064430754) (lf 118211661586583) (lf 3408153) (lf 1053944579064430754))) (node (node (lf 22541666230281) (lf 1548349) (lf 1008928926708973774) (lf 3228003)) (node (lf 118209782145159) (lf 118211393151111) (lf 1925347) (lf 136349911810076)) (node (lf 811043) (lf 62128917192781) (lf 16980599003) (lf 14228676692)) (node (lf 7449600047) (lf 6241869851) (lf 3178789) (lf 7449600047))) (node (node (lf 113810124955783) (lf 103915996946589) (lf 9445746397716005126304) (lf 3506553)) (node (lf 120407060603027) (lf 1925327) (lf 7449927759) (lf 12215148598)) (node (lf 125906229436549) (lf 102157552558725185994768402) (lf 9445872510601273245884) (lf 125358687682646)) (node (lf 97318390276241) (lf 53332555816989) (lf 3424565) (lf 97318390276241))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 53332555767837) (lf 3424567)) (node (lf 7674638256168252850316) (lf 34638307647519) (lf 15504023779) (lf 3391869)) (node (lf 85837127537679366701088780) (lf 7315529805) (lf 131407344681134) (lf 15436374118)) (node (lf 30239321546759) (lf 14430134419) (lf 210014103650366) (lf 138552827412566))) (node (node (lf 4630683653) (lf 1396149973036711974) (lf 139103322218709) (lf 3260747)) (node (lf 29139004497941) (lf 1153025970829394080) (lf 1108016365720846534) (lf 9664593936)) (node (lf 7010483411371519295630) (lf 1695823) (lf 1859763) (lf 15771959336)) (node (lf 11342749833) (lf 9003002017000365523092) (lf 3416479) (lf 917611))) (node (node (lf 11208302727) (lf 16711491737) (lf 6376054863) (lf 3359067)) (node (lf 30238247673863) (lf 125908377247941) (lf 991333) (lf 86871887822876)) (node (lf 123705863954589) (lf 14966972559) (lf 16577781943) (lf 13087719478)) (node (lf 7315234829) (lf 9076798002144061472918) (lf 3195163) (lf 7315234829))) (node (node (lf 9887797121270329483268) (lf 68723570810909) (lf 1585320401457348640) (lf 3285391)) (node (lf 1261025489527685140) (lf 4765294601) (lf 68727060930605) (lf 116558836432926)) (node (lf 1351717) (lf 123709085556881) (lf 1711436586065690684) (lf 16643981379)) (node (lf 11745419407) (lf 14967087323) (lf 3227943) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 1482805) (lf 68725718556749) (lf 3277117)) (node (lf 1812127763) (lf 12819325087) (lf 6778560549) (lf 3506557)) (node (lf 103914386186381) (lf 5167947789) (lf 679987) (lf 16643981347)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 17249050849) (lf 15033303136))) (node (node (lf 10000375941) (lf 12282388647) (lf 139103053717709) (lf 3359055)) (node (lf 46732801155093) (lf 811075) (lf 1108016365720617126) (lf 98966247473176)) (node (lf 8191210140627843072142) (lf 7449731143) (lf 16712114405) (lf 100067638165556)) (node (lf 10994736881380318609442) (lf 1540282755446358086) (lf 3547567) (lf 16912449643))) (node (node (lf 11208417415) (lf 8254873627) (lf 123710025195735) (lf 3375457)) (node (lf 47832447049751) (lf 954875284410613892) (lf 991273) (lf 100066027552796)) (node (lf 10805813393) (lf 6510223439) (lf 17249018101) (lf 125356540198966)) (node (lf 15906218149) (lf 136904298930391) (lf 3375389) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 16980091067) (lf 123710025212121) (lf 3391859)) (node (lf 1269787) (lf 745549) (lf 139104127393965) (lf 126454441230366)) (node (lf 29140078338053) (lf 123159329734800) (lf 141304224768237) (lf 125358553464916)) (node (lf 16040452239) (lf 14967070875) (lf 3195179) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 10403111059) (lf 12819341473) (lf 1099004218327990436) (lf 3441023)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 2007251) (lf 11274838056)) (node (lf 6715398561535624495238) (lf 1531274456545656852) (lf 3187075) (lf 15772450916))) (node (node (lf 13221666949) (lf 2039991) (lf 1826911) (lf 3424597)) (node (lf 99516339626117) (lf 1859779) (lf 6913040425) (lf 117657945423896)) (node (lf 18144022437905) (lf 14027448519) (lf 16980549845) (lf 123157382692916)) (node (lf 1433763) (lf 119311441748167) (lf 3490067) (lf 138555109113976))) (node (node (lf 1122313) (lf 12550824091) (lf 123710025097375) (lf 3514795)) (node (lf 118209782145171) (lf 6912925767) (lf 1007723) (lf 125354795368476)) (node (lf 15100813457) (lf 6510223437) (lf 1024123) (lf 12214730806)) (node (lf 1433647) (lf 1117012018962530456) (lf 3277089) (lf 1433647))) (node (node (lf 96217938927759) (lf 12684992669) (lf 9445746397716005191888) (lf 3408249)) (node (lf 87421711769747) (lf 1794253) (lf 7584211047) (lf 11274616867)) (node (lf 125905692598437) (lf 5704933395) (lf 9445872513900345000124) (lf 136353669906516)) (node (lf 97318524493969) (lf 1810525) (lf 3326251) (lf 97318524493969)))) (node (node (node (lf 872488965) (lf 12685058213) (lf 139103053766869) (lf 3424585)) (node (lf 7748434236364146507923) (lf 2105533) (lf 6913024039) (lf 98965710602256)) (node (lf 1302559) (lf 15906480325) (lf 2023603) (lf 123156577386536)) (node (lf 11342766245) (lf 9003002018649834406084) (lf 3260675) (lf 15772467302))) (node (node (lf 2617319431) (lf 2039989) (lf 6510338127) (lf 3408215)) (node (lf 30238247673875) (lf 5704818693) (lf 991335) (lf 10201423896)) (node (lf 53328528744465) (lf 14966972615) (lf 16712130791) (lf 15772057652)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 3424537) (lf 4094009381))) (node (node (lf 1677860873) (lf 33539064504349) (lf 1843297) (lf 3309923)) (node (lf 6715326495144419672198) (lf 127007486173319) (lf 2056427) (lf 138548935098396)) (node (lf 1351843) (lf 7584096337) (lf 16980598971) (lf 14362894422)) (node (lf 11879702695) (lf 6376087635) (lf 3227941) (lf 11879702695))) (node (node (lf 113811198828687) (lf 139100905906333) (lf 9445746397715736690848) (lf 3539321)) (node (lf 102815008776339) (lf 1053962173398220994) (lf 7449927727) (lf 1597603)) (node (lf 6641602578041397330052) (lf 14430150867) (lf 8255168575) (lf 126458199326806)) (node (lf 11879686289) (lf 68725718605909) (lf 3506485) (lf 11879686289))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 68725987057741) (lf 3506487)) (node (lf 7674638256168252850312) (lf 4228309039) (lf 1876069) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 62129856946257) (lf 1925283)) (node (lf 56628540153895) (lf 14698569875) (lf 1720442135247568958) (lf 125359358771296))) (node (node (lf 4630814725) (lf 1396149973036711958) (lf 123709890928797) (lf 3293515)) (node (lf 46731190542357) (lf 565315) (lf 1108016365720846502) (lf 136349106503696)) (node (lf 8191075032088930599054) (lf 6376005711) (lf 1728691) (lf 11275206696)) (node (lf 792726454291169416) (lf 9003002018649834291348) (lf 3449251) (lf 1925232))) (node (node (lf 13355786375) (lf 1116992775226982552) (lf 52232641437727) (lf 3440987)) (node (lf 47830433718279) (lf 117111747289221) (lf 827433) (lf 10940022812)) (node (lf 10805829777) (lf 16040714383) (lf 16577650871) (lf 116560447045686)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 3244315) (lf 15906250925))) (node (node (lf 86321394720901) (lf 11658617006051033448476) (lf 12986944728738600452128) (lf 3342703)) (node (lf 1261021641035644936) (lf 581641) (lf 68726792429645) (lf 117658348077086)) (node (lf 29140078370853) (lf 123159329751244) (lf 1711436586065559612) (lf 16644595832)) (node (lf 16040452263) (lf 16846135515) (lf 3309863) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 11363464594523139899412) (lf 51132995575837) (lf 3211583)) (node (lf 82814444134824463330082835) (lf 12819292319) (lf 1099008066820260036) (lf 3539325)) (node (lf 121506572230797) (lf 7315496973) (lf 1666398938913718322) (lf 16644333688)) (node (lf 127005875314855) (lf 1531274456545771540) (lf 17249018081) (lf 136354475212896))) (node (node (lf 11074117765) (lf 12282290327) (lf 121510330736797) (lf 3277139)) (node (lf 46732801187861) (lf 1614019) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 8191210140077751713934) (lf 5302181903) (lf 16712114389) (lf 13087703092)) (node (lf 1433773) (lf 1540282755446358038) (lf 3383707) (lf 16913358972))) (node (node (lf 13355901063) (lf 12685107379) (lf 123710025195679) (lf 3408225)) (node (lf 47832446984199) (lf 1026932878448541828) (lf 893035) (lf 116558702215196)) (node (lf 123705863938193) (lf 7583965263) (lf 17249018073) (lf 126456051843126)) (node (lf 15906349229) (lf 136904298930389) (lf 3440925) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 103916399665309) (lf 123710025179297) (lf 3506547)) (node (lf 10404224882845128286226) (lf 745551) (lf 1067481769849749676) (lf 10604118046)) (node (lf 55528894341157) (lf 1728595) (lf 139105067180253) (lf 126458065109076)) (node (lf 8781505959783715618958) (lf 14698569883) (lf 3244331) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 11363464594523139899412) (lf 123709890978005) (lf 3227973)) (node (lf 12013723795) (lf 1564849) (lf 9003074083391570215076) (lf 3506559)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 2056439) (lf 13087604776)) (node (lf 1384489) (lf 119311307530437) (lf 3195139) (lf 15301738596))) (node (node (lf 13221798021) (lf 12282306713) (lf 6510338139) (lf 3490133)) (node (lf 117108525670533) (lf 1613893) (lf 8121098343) (lf 123155503644696)) (node (lf 53328528793625) (lf 14966989007) (lf 16980549813) (lf 125356405981236)) (node (lf 1532079) (lf 122610110881991) (lf 3277079) (lf 1532079))) (node (node (lf 1677795335) (lf 16845856923) (lf 122610245099679) (lf 3539297)) (node (lf 100615985488007) (lf 5839052807) (lf 1941739) (lf 126454307012636)) (node (lf 303139) (lf 7583965261) (lf 1007707) (lf 136351656640566)) (node (lf 4228243495) (lf 1117015867454570648) (lf 3293473) (lf 4228243495))) (node (node (lf 113810124972175) (lf 16980091053) (lf 8302034753247350751392) (lf 3424633)) (node (lf 102815008792731) (lf 1695939) (lf 7584211023) (lf 11275624488)) (node (lf 125906229469349) (lf 6107619411) (lf 9445872513899808129212) (lf 138552693194836)) (node (lf 11879702673) (lf 53332555817045) (lf 3375413) (lf 11879702673)))) (node (node (node (lf 2483101701) (lf 12148056213) (lf 121510733455517) (lf 3457353)) (node (lf 1220629) (lf 12685025441) (lf 6912794663) (lf 100065222246416)) (node (lf 34636831121435) (lf 13758931085) (lf 2056419) (lf 125355600674856)) (node (lf 11879653543) (lf 8117540287063797563540) (lf 3293443) (lf 15435956326))) (node (node (lf 2617434119) (lf 1384601) (lf 6510338079) (lf 3424599)) (node (lf 47830433718291) (lf 55531042086981) (lf 843817) (lf 10201464856)) (node (lf 10625756950164884652048) (lf 16040714439) (lf 16712130775) (lf 12080513076)) (node (lf 3020201997) (lf 8191327264458147414166) (lf 3473689) (lf 3020201997))) (node (node (lf 2751668233) (lf 68723570860085) (lf 53332690051105) (lf 3342691)) (node (lf 7896026202252887867526) (lf 127008023044231) (lf 1941613) (lf 92369580261406)) (node (lf 1368227) (lf 7583965201) (lf 1135045110511911098) (lf 15436636262)) (node (lf 11879702671) (lf 6376087579) (lf 3309861) (lf 11879702671))) (node (node (lf 927837190414786694) (lf 1564735) (lf 9445746396616225063072) (lf 3187075)) (node (lf 981886983952621714) (lf 1679437) (lf 7449731119) (lf 14228414548)) (node (lf 8412526040113757855906) (lf 14698586323) (lf 210014909087838) (lf 15772336214)) (node (lf 11879653521) (lf 68725718605853) (lf 3522869) (lf 11879653521))))) (node (node (node (node (lf 1204357) (lf 12550824083) (lf 53332555702301) (lf 3522871)) (node (lf 7674638256168252833928) (lf 4228309023) (lf 55531981545509) (lf 3441021)) (node (lf 85837127663780156267462668) (lf 6241755205) (lf 1007699) (lf 917539)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 141304224751841) (lf 126458870415456))) (node (node (lf 9463472261) (lf 1396146124410372118) (lf 139103322218701) (lf 3342667)) (node (lf 29138736029701) (lf 581699) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 9224480056518695862450) (lf 136350717116456)) (node (lf 483373) (lf 1761367) (lf 3482023) (lf 16643981419))) (node (node (lf 11208351879) (lf 4228358203) (lf 6376054815) (lf 3277149)) (node (lf 47832447000599) (lf 125907840311429) (lf 991345) (lf 92369446043676)) (node (lf 123705863954577) (lf 8781650092566125265038) (lf 2039929) (lf 117659958689846)) (node (lf 12684992677) (lf 123709622509781) (lf 3277083) (lf 12684992677))) (node (node (lf 95118293082253) (lf 11658900734477227884572) (lf 1585320401457250336) (lf 3482023)) (node (lf 1261025489527685128) (lf 5436383241) (lf 139104127590605) (lf 123155906297886)) (node (lf 29139809902597) (lf 114912791199888) (lf 14020088513050138345532) (lf 117661971955796)) (node (lf 12819226767) (lf 14967070931) (lf 3408169) (lf 12819226767)))) (node (node (node (lf 1335431) (lf 1387141674136125476) (lf 68725718556701) (lf 3277119)) (node (lf 10134659219) (lf 12819226783) (lf 1099008066820260004) (lf 3359103)) (node (lf 6936696433977169445004) (lf 100344827939109294114897932) (lf 2056437) (lf 98967321215016)) (node (lf 127004935774343) (lf 1531270608053633044) (lf 141304157634784) (lf 138553498501216))) (node (node (lf 13221601413) (lf 9076653868811560468630) (lf 139103053717661) (lf 3375445)) (node (lf 99516339626131) (lf 1630403) (lf 7584145509) (lf 10201096216)) (node (lf 1318945) (lf 7449731087) (lf 16712114357) (lf 116560312827956)) (node (lf 1532077) (lf 1540278906820018198) (lf 3178765) (lf 16643981424))) (node (node (lf 13356032135) (lf 12685107355) (lf 123710025162959) (lf 3440993)) (node (lf 84023517546408279781031942) (lf 1630279) (lf 909419) (lf 117658213859356)) (node (lf 15100813469) (lf 62128917192783) (lf 1153058410315284696) (lf 12214689846)) (node (lf 15906218125) (lf 123709622493337) (lf 3490077) (lf 15906218125))) (node (node (lf 87420906365063) (lf 139100906021021) (lf 123709890961569) (lf 3252619)) (node (lf 10404369013426501156891) (lf 12175328519692063703106) (lf 1135037413930401964) (lf 136350046027806)) (node (lf 55528894275589) (lf 5839167571) (lf 9445872513900345131228) (lf 15772319828)) (node (lf 1450033) (lf 16846119067) (lf 3260715) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1387141674136010772) (lf 139103322218715) (lf 3375433)) (node (lf 12013756563) (lf 2105535) (lf 1099008066820014244) (lf 3539327)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 2023651) (lf 116559507521576)) (node (lf 22542605918217) (lf 121510599237829) (lf 3227907) (lf 136354743648356))) (node (node (lf 1105927) (lf 16711606441) (lf 6510338135) (lf 3539285)) (node (lf 6641530511650192507012) (lf 5704884293) (lf 925799) (lf 125354526933016)) (node (lf 18143888220177) (lf 16040730831) (lf 16443547861) (lf 126455917625396)) (node (lf 1925295) (lf 119311441649815) (lf 3375385) (lf 1925295))) (node (node (lf 1677795333) (lf 9224227824150620029082) (lf 122609976598687) (lf 3195235)) (node (lf 118208171532423) (lf 127008023109831) (lf 1958123) (lf 10469900316)) (node (lf 319523) (lf 5436448785) (lf 1007675) (lf 138550679928886)) (node (lf 7449468967) (lf 1117015867454554264) (lf 3326241) (lf 7449468967))) (node (node (lf 96217938911367) (lf 16980091037) (lf 9445746397716005191840) (lf 3449251)) (node (lf 120407194837147) (lf 1794255) (lf 7584210991) (lf 12080930868)) (node (lf 125905424130181) (lf 5839151123) (lf 9335178535360133824700) (lf 123159664394326)) (node (lf 11879686313) (lf 68725987057755) (lf 3391797) (lf 11879686313)))) (node (node (node (lf 4630585349) (lf 9002857884217955877012) (lf 139103053766813) (lf 3490121)) (node (lf 29138736029715) (lf 2105521) (lf 61029808136231) (lf 116557896908816)) (node (lf 52231030448159) (lf 15906611405) (lf 2056403) (lf 126455112319016)) (node (lf 11342766217) (lf 9003002018649834406036) (lf 3326211) (lf 136354877866086))) (node (node (lf 4765048839) (lf 2039977) (lf 6376087639) (lf 3490135)) (node (lf 30238650343447) (lf 55531042021381) (lf 925797) (lf 136349643374616)) (node (lf 88521357631633) (lf 13893165199) (lf 16712130743) (lf 136351522422836)) (node (lf 7315234853) (lf 9076798002144061571222) (lf 3490073) (lf 7315234853))) (node (node (lf 92918464454791) (lf 33538661785629) (lf 1585320401457348688) (lf 3162479)) (node (lf 1253401) (lf 963883583311200390) (lf 68727060930661) (lf 98966650126366)) (node (lf 1466531) (lf 62128917192721) (lf 2072701) (lf 917571)) (node (lf 16040468655) (lf 8255135771) (lf 3162407) (lf 16040468655))) (node (node (lf 44531361882121) (lf 34638576148511) (lf 1859683) (lf 3219847)) (node (lf 1286173) (lf 5436448837) (lf 110620845065368920025317422) (lf 14362632278)) (node (lf 1368103) (lf 14295916691) (lf 210014909087806) (lf 14362214486)) (node (lf 1466419) (lf 53332555767885) (lf 3359031) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed62dd86770c9d 0xa1c3dbc5530b01 0x1eee1b783ac8f73 0x7260e381c9021d) (w 0x1aa3dec5070b01 0x143c2ba47bf863a 0x10e41d845758af2 0x80405582108af3)) (q (w 0x1f0e34886388f83 0x16dc3e2c6910bfd 0x80407182250f8f 0x1ee23e5c0ab0f93) (w 0x1a1434147cd887a 0x125a3e8c64d0f9f 0x88a248c4910a22 0x5c40d582850302))) (q (q (w 0x164c2cc85d90bda 0x125e00185910b2e 0x12923e9c1eb00f9 0x38a28dc51b0a46) (w 0x13cc2bf47d5818e 0x46412780fc8faf 0x1f0c2db424f8222 0x160428482248fb3)) (q (w 0x16a434986050fb7 0x1f7631e863f0b4a 0x5a3efc50b0759 0xe6c1cf80330162) (w 0xe94289839c8fc3 0x15bc28f839e873b 0x80411243a58a66 0xe323f2c0cb0fc7)))) (q (q (q (w 0x150417047e786de 0x1a3a3f4c3bd077e 0x14641e147eb8d22 0x28c10843bd877a) (w 0x15e606085788787 0x1fb62c4858d0f1d 0x1fbe145828f0371 0x1fc631c86910c5d)) (q (w 0x1fce3c681490ddd 0x1fd62fc86770b99 0x1c9a106c20d0212 0x192a3fbc241047a) (w 0x1fee34787f98d22 0x19a428647fd88ce 0x14a42a746698b5a 0x2006296854e8fff))) (q (q (w 0x200e2d6868f0b01 0x17d2402c6770bf1 0x1a1431848078f8a 0x18e2405c64d1013) (w 0x194c32847f98ff2 0xf7c12580f08ca3 0x1aa411f86be8497 0x154c2be43df8fee)) (q (w 0x203633b86328d53 0xe4608483910b9a 0x15f2407c451077d 0x204e1d588118a0e) (w 0x11a240ac67d0c11 0x205e31885a30c9a 0x152240cc5530afd 0x170a40dc5a30ce6))))) (q (q (q (q (w 0xf6423245c38cfe 0x7dc0dc43d987ba 0x119640d85f683ef 0x84a40dc2010426) (w 0x14a43a0481d8402 0x16a42e7481f8a5e 0x14a429987728b9f 0x14d4299872e9043)) (q (w 0x17c432486248a6b 0x204a411c1ab05de 0x15ca196c32d065e 0x17ca197c3f304b2) (w 0x6e22f9c1ab0b42 0x10dc23348138ab6 0x10bc299839e904b 0x107421682fa904f))) (q (q (w 0x20ae34285f69053 0x1d963868765002d 0x20b631a86530bf5 0x18d240bc8170725) (w 0x19dc33a482f8ca6 0xe3c40486728ceb 0x15542c048318a92 0x20d62ac83f09067)) (q (w 0xbea2f8c5f10355 0xcec1f1c3e30632 0xfc241bc47b08fa 0xeb207cc38501f2) (w 0x102408443858f7a 0x64c0da82089073 0x20ee0ae823f0476 0x84441ec8050d0d)))) (q (q (q (w 0x28c20482630aca 0x1f8641487e0907f 0x1e0a414c83d0ac9 0x158a420c2630b12) (w 0xf8c1cf48438aa6 0x21163f483e38742 0x48c19d83eb08b1 0x10dc1d543eb8256)) (q (w 0x211e2d6863908b3 0x5a424c50b0421 0xe7c1df8033011e 0xdec1f283e90736) (w 0x254048884487cb 0xdec296822b1076 0x64c0da855c8123 0xdec3f0409582ba))) (q (q (w 0x13c0ae82af05be 0xf7c26486bc87d3 0x19dc31e48458a8e 0x186a426c6931097) (w 0x19dc301461b8cee 0x160411186038d26 0x213e33785968cef 0x123424981cb09dd)) (q (w 0xc427862090a3 0x1f442b2484f85de 0xb2442847d188d2 0x2156100820e90a7) (w 0x1862423c8470c5d 0xfc230cc6310d0a 0x123a42bc0f7083e 0x804111485989ce)))))) (q (q (q (q (q (w 0x9bc13d81b890b7 0x3e62ac80f884df 0x15722cfc5a10b3d 0xee441d852707de) (w 0x13c094812b0126 0x1686329863e8773 0x24c06e463f8c0a 0x21762a985608127)) (q (w 0xe3242fc5590a4d 0x153a430c403015a 0x5041dc486387a2 0x10f414386768773) (w 0x8cc35648658aa6 0x219e40584628d5b 0xa8a434c52b0a9d 0x137c3a9486b84b2))) (q (q (w 0xd6c234486d8e96 0x14b41e4854e90df 0x76c0ce819290e3 0x57411f8192833b) (w 0x21d6264871890e7 0x21ce3bf8873031a 0x62c38c84c90efd 0x89a439c04f10e6)) (q (w 0x8041d888778c7e 0x13243884879818e 0xb3c21b887910f7 0x21fe264870e90fb) (w 0x10dc43c487d90fa 0x220e3a9873d1103 0xb3c119823b10fa 0x187a439c87302fe)))) (q (q (q (w 0x8fc439461f8ca6 0x17062d585c090e7 0xee4366488581d2 0x804432883f0dc6) (w 0x1cbc0da81e303c2 0x8cc11d81930e8a 0xed43b78553047e 0x14ec2a7887310e2)) (q (w 0x1284027817f02ba 0x137c3b848718abe 0x17e42d286870ac6 0x5041518259041e) (w 0x219441f86e30d9a 0x1d140f081db0402 0x5fc0ae82330326 0x8fc38b81690aa6))) (q (q (w 0x14b4295872f0ed6 0x211402788710a5e 0x21c61af84668a5f 0x1b22439c2b90725) (w 0x20343434887814a 0xad42b083931113 0x222e247849309ba 0x18d42b285070719)) (q (w 0x17ec2d285a90d0e 0x21cc3a5488d8bf2 0x16642cb8002911f 0x166612c87c08b2f) (w 0xe32448c52b1115 0x1a1c28585a50c66 0x224e44685650422 0xba244ac52b0919))))) (q (q (q (q (w 0x1de230cc3930c32 0x225e0b181691122 0x211e1b788470719 0xa8c11981e10325) (w 0x84c285838c9133 0x226244dc5f70c62 0x3a40cc812f03de 0xa8a0ccc17f02ba)) (q (w 0x6620edc1e103b6 0x168c2dc85e700ba 0x224c12c804f1136 0x8fc05584010aa6) (w 0x1e520ccc52f108a 0xad426e835b0922 0x193c1c9856108d2 0x168c2d286310d06))) (q (q (w 0x17407485b90b76 0x64c0ed812f0802 0x6640b181690466 0x13c0ae889304b2) (w 0x2114055823f0802 0x1c920ccc5530a5e 0xee436e41ef897e 0x78c0f0820110ca)) (q (w 0x8cc0c98711036a 0xed444982630d8e 0x7bc38e852b0a9e 0x211c0cc87230e32) (w 0x14ec16780ab0aa6 0x1284027817f02ba 0x14bc11f84010abe 0xfbc04d4199908a)))) (q (q (q (w 0x5e429380170aba 0x6dc0da8219043a 0x157417988508137 0x1c01a883b0a4e) (w 0x6d40db809b02f6 0x157c0ae8193035a 0x131439a409b8a56 0x13243ca41798e1e)) (q (w 0x131439241ef8e3a 0x1c3a10ec1ef097e 0xee60f784c50476 0x123c249831b09dd) (w 0x64c04d81ad036e 0x157c027815d055e 0xf441d983b70466 0xee422d83890a9e))) (q (q (w 0x1284297823f0332 0x8fc1dc852b0a76 0x164073409b8332 0xee615c87348333) (w 0x181a184c3090ac1 0x62c0dc452f8b56 0x1c3c264873c8bcf 0x226607a81148c0f)) (q (w 0x17f244ec0ab1039 0x1a1c2b045ab8b56 0x223c319886d0b4a 0x21b625f873c8bfb) (w 0x17ec2b084891139 0x18d42d285a90d0e 0x2ac20083930c66 0x17f415c855310da))))))) (q (q (q (q (q (q (w 0x154c43680ab0802 0x7ba244c233108a 0x22720f7c489047e 0x1a1c36585a50bf2) (w 0x137418f85610232 0xc4016889510a2 0x6b40db817b006a 0x57415082330326)) (q (w 0x66c0b1854b0abe 0x224c448825904c6 0x181a016c5530156 0x7bc01682a1847e) (w 0x26c42284a1009e 0x2ac44d402d8802 0x58c15a849283df 0x2ac31881ef0726))) (q (q (w 0x142444682108913 0x16a62f681aa8a97 0x17b62b088890719 0x17e626484c50f29) (w 0xb22fec62105dd 0x9b40dc402d8476 0x1a142dc426d84f2 0x71c0bd42798bee)) (q (w 0xb2c18c85750436 0x64a10dc895006a 0x8ec119817d035a 0x86c0bec19b02ba) (w 0x86e0cd838902ba 0x8640bd80071075 0xbec2ac85270456 0x13540e5817d09ce)))) (q (q (q (w 0x13c0ae82af0436 0x153c1d985290336 0x14a416b84a10a76 0x72e2fc872482fb) (w 0x84a0bec58902f9 0xa1c3e542198156 0x12fc3a5421b817e 0x17e6333861c8767)) (q (w 0x100c15a84930da5 0xd6c25f846905d2 0x18742dd85a50c9e 0x221a2d3c5bd0b4e) (w 0x25c10445bb8156 0x187625f8734812f 0x3a2310c1350435 0x16c34c45a78b4e))) (q (q (w 0x5140a085a700ba 0x86c36e45a78256 0x2ac2d384c90e22 0x4ac13b86c28b4f) (w 0x4bc09c813503b6 0x78c0f0887f0b4e 0xedc11d82330326 0xb3c2c4854f076a)) (q (w 0x1284027815d0a76 0x8fc0be8529108a 0x18c6274848e8b4f 0x72a244c6850911) (w 0x15640e5c2fb10b2 0xabc115852709b6 0xb5c250853b0a52 0xe043d281ca8457))))) (q (q (q (q (w 0x12841158529055e 0x59c24b41cb85ae 0x2ec061816902ca 0x89c10c821104b6) (w 0x5042ff85f70dae 0x16e409585ad0b46 0x86c07486ed0b6e 0x2ac38387a30ebe)) (q (w 0x4ac376422b8402 0x1cf4115812f026a 0x1d4c392805d0476 0x78c0bf83b5076e) (w 0x13c0ae819303c2 0x5f411f85a70396 0x16242a7417d908a 0x5f6294853b02fa))) (q (q (w 0xa0e5c8090b71 0x1e62115c5930b22 0x8fc3944591898a 0x8fc26487288b27) (w 0x1e62319c7b10b4f 0x18d6295881f02d2 0xb6016817d0c65 0x17d20bec4030719)) (q (w 0x22741d7864f8f86 0x1d5a361c36f018e 0xb3c361883b8466 0x21b644087568d87) (w 0x31c3ea87d9075d 0x122431d47d586de 0x5a41d7845d0f32 0x1ca406388790faa)))) (q (q (q (w 0x1b0c119823f0eae 0xdbc250817f059e 0x1d04055802d0f06 0x118a244c8450476) (w 0x21dc1d747d58806 0x22260638201110f 0x63439486350d85 0x122440f88890eae)) (q (w 0x5fc167878306de 0x211a244c02d108a 0xec231ac4010156 0x16ac10c46c38172) (w 0xe340e580e28eaf 0x99440a865e903f 0x764193850509fe 0x15f40e08247099a))) (q (q (w 0x117c2b285610f6e 0x169432586810d26 0x29431c863d0b5a 0x154c21b884708b2) (w 0xdbc2008499059e 0x89a0e0c2cf0c6a 0x7bc05c85a30c02 0x78c0f0889707d6)) (q (w 0x5fc0ae81930e32 0x8042a980ab009e 0x1b940a0823f0e8e 0x8cc3a3820110ca) (w 0x154c44988410d9e 0x12840bf845b0156 0xb404d81c10802 0x8ec398409b908a)))))) (q (q (q (q (q (w 0xb424481c10136 0xad41c5409b908a 0x7862c4809a8383 0x1b820cec15d0339) (w 0x5040ed41ef8182 0x784431426584ee 0xe24016809b0a52 0xb7a016c45b0a76)) (q (w 0x9e4109409b855e 0x1dfc167888283c3 0x12261008226864f 0xf24193887d10e9) (w 0x1dc2193c5290a9e 0xc9c38b85a58992 0x14ec11f823b0466 0xc9e016884502fe))) (q (q (w 0x18d604e83f3073d 0xc9a260c4c10f25 0xb2424943278b12 0x197e26487b08c7b) (w 0x169240ac0a701d1 0x17fc1134841805a 0x8fc38b45ff8b5a 0xb60168841108f)) (q (w 0x1f8436384c90dad 0xabc11f8193036e 0x1f86296804f02ba 0x18ca32fc65f0e51) (w 0x18ce10087e1107e 0x24429383e50129 0x18cc3a88095847e 0x14b4027815d055e)))) (q (q (q (w 0x2421f2c37b0792 0x15442a985270f5a 0xb5c1e4837b07ca 0x1284027853b055e) (w 0xb42968327108a 0xf9643687828123 0x44a319c04f0135 0x8fc43a472981e6)) (q (w 0x24444087ad8efe 0x1f86167817f108a 0x1c4434e81fd0109 0x1324029805b025e) (w 0xad41ad82e908ce 0xbc419f833310a2 0x192c30b8751059e 0x128402782af05be))) (q (q (w 0xb42968327108a 0xfac19f82de8c2f 0x9f441f86cb0282 0x1edc370850b0172) (w 0x1a3c2bc84590762 0x116c16782af0c72 0x15e63a384370aa6 0x15e42d686170765)) (q (w 0x211419383e5009e 0x1d1c21b82cf02fe 0x1f843a980910fc2 0xece03380828123) (w 0xf9610885090ac9 0x15e62d185f70d06 0x14b431983c907d1 0xec43fc846687d3))))) (q (q (q (q (w 0x132436345a3886e 0x17de11980908b5b 0x1de230bc2c90739 0x17dc3034639898a) (w 0x24c09546078476 0x4d413e86df0252 0xec42d187dd025e 0x31c39e843706b6)) (q (w 0x63404887310e56 0x211402782cf0c0e 0xb5c19f833b0476 0x27444286548123) (w 0x17421983e308c6 0x8dc116870f0fd2 0xb7c1e4837b0a5a 0x25439d804f055e))) (q (q (w 0xfa436481390812 0xf242fb87410e76 0xabc0ae82df06f6 0x8ec19388450942) (w 0x13c01680910a5a 0xd92016c2410a76 0x2460428081062e 0x149a049c37b077d)) (q (w 0x158a04ac25504a6 0x1f2116c4e304c2 0x131438b42df83c6 0x201c10843178ed6) (w 0x124c18d848e864f 0x98c207889287c7 0x128616b83d087d3 0x15f22d1c0730109)))) (q (q (q (w 0x103c1c645f789e6 0x14ec24184a88c0f 0x1a3e22783ba8d07 0x1d9234ec3830781) (w 0x1fc41c640d381a6 0x9cc0dc46e18f76 0xcf4281473184d2 0x13e427d88228e77)) (q (w 0x1f9c3f883ae89f3 0x1ee227dc36f05a6 0xee41c74741888e 0x114423d43b986de) (w 0x1f8626f85628ea3 0x1fa60bf82cf0951 0x1eea3f8c7c30ce1 0xf1c04947f9909a))) (q (q (w 0x111c3fc87408127 0x11425447418196 0x1fe6190806c808b 0x12a22cfc59f0005) (w 0xe7a403c4830a82 0x9ac0dc48418846 0x2b4303486584ea 0x21b624184a28c0f)) (q (w 0x1e62370c36f0dc1 0xd143e9487d8572 0x1efe01787be8fa7 0x82216fc04705bd) (w 0x136c2ae420982be 0xb8615782e089b7 0xb2a1c3c2b1070d 0xab416642cb855a)))))))) (q (q (q (q (q (q (q (w 0x64e0ae8192859b 0x13b2281c4d70a05 0x135427744ed89aa 0x5ee0ad817a89df) (w 0x1cea04bc253012d 0x55c0c4425389ae 0x626154837882af 0x13fa160c2a50581)) (q (w 0x13442404379899e 0x5c60aa81708903 0x18c227fc53110b1 0x14dc31e455d8a62) (w 0x18f615688368c63 0xcb21f4c0ad07d1 0x14dc429432d8886 0x13e626784f88e77))) (q (q (w 0xa0aac155092d 0x165400144978b3a 0xe2cd80028b2b 0x6aa046c5b30119) (w 0x17ac0d5459b8bd2 0x6ae2f781aa8b3b 0xbba2d9c62305dd 0x189c17745e98c4a)) (q (w 0xc3e314830e85df 0x622198c62b0661 0x190c1f041898c5a 0xf8632283e08bd7) (w 0x12022f7c6590901 0x195c24046238cba 0x120632d84808c4b 0x1432313c66b0a19)))) (q (q (q (w 0x1a44198450d8cda 0x17ae34885ea8663 0xc3a313c6850c4d 0x194c2df430f8cce) (w 0x236329808c8b7f 0x177a2e8c6130ba1 0x19f42cd45df8cfa 0x165633f85948b37)) (q (w 0x18922cec67f0b39 0x19bc2ed46138cfe 0x178e33785e28bb7 0x17ba30ac66f0c29) (w 0x198c00145ef8cde 0x6ae33181aa8007 0x17222d9c6630b65 0x19242ea45c98c92))) (q (q (w 0x125e32484968bab 0x175a2f4c6490bd1 0xbd400b45d78c22 0xac6158801685eb) (w 0x5a156c2ad002d 0xacc00b42af855e 0x184638a80168567 0x5a312c759002d)) (q (w 0x1d6c00b46298ec2 0x18b63a180168c57 0x5a321c75d002d 0x5417d40178e5a) (w 0x191637d82fa802b 0xbea005c00b05f5 0x1c1432240118022 0x25e0af809685f7))))) (q (q (q (q (w 0x188a0afc1610565 0x56424042b382b2 0x184e0ac86128903 0x18420acc1590bdd) (w 0x1bf431245ef8dea 0x188e38486288c23 0x18b2312c6ff0c55 0x1c0c32146298df2)) (q (w 0x5e37b80168c57 0x14842b484dd0929 0x14dc1ce83a107e6 0x4400a8764892b) (w 0x12a2290c7a90016 0x8922b4c18d0a86 0x190e34b862d8a5e 0x147c27681cd0ae5))) (q (q (w 0x14cc1cf839d0636 0x165a1d2c423074a 0xeb41d8837705aa 0x111422085e88c8b) (w 0x80419387e4888b 0x194e3ee87ba8c93 0x213a32bc18d0949 0x205a32cc37306e2)) (q (w 0xe4a32dc403014a 0x29432ec0e90396 0x71440946638806 0x224a333c5750ae6) (w 0x7d40dc454b8a96 0x2ec2cb466b83f6 0x19be21a88328cdb 0xd3e1a7835905dd)))) (q (q (q (w 0x156422a838110ad 0x1ea433586a486b3 0xc2da467d8e1a 0x1fec23140cf819e) (w 0x16d61fa84350cde 0x118a337c2050449 0xc7c276467f886a 0x142c11245718ae2)) (q (w 0xfe61fc867e8d0b 0x19fe22b84550a41 0x202348c183044d 0x1c1603786fb80ce) (w 0x892336c0c30cd9 0x1fac3ed4715817e 0x1cb632a864b0a5e 0xb323a1c5530fc1))) (q (q (w 0x21723acc31d005e 0x35c3b244df89be 0x364069475b81a2 0xaa4152838a81a7) (w 0xe4c15e865881b3 0x17f206cc0d9071a 0x133c2be475d8696 0x155c2c044cf89a6)) (q (w 0x1f6e1bd83a28ec3 0x3f23f0c197044d 0x19841bc47fb8282 0x204e2ab857e8cc3) (w 0x5400580110c49 0x34c1df477d8efa 0x1a5c2c040d38a8a 0x10c420f85208a8b)))))) (q (q (q (q (q (w 0x1d6c33f83bc9067 0x213e17e8520906f 0xb323e6c6030f99 0x214e1cf83a10632) (w 0x17a242bc00b0599 0x17f242cc43b086a 0xe7a42ec43b086a 0xd92440c37b0792)) (q (w 0x217423048838666 0x223616783c4910b 0x223e07487b508cd 0x12a425181e50325) (w 0xe0e1c182b09123 0x1b92449c06f0101 0xc6c1664897817e 0x21401380829137))) (q (q (w 0xafc0548392804f 0x23c00582ae857f 0xe6c1d08421082a 0x79c03e43a1809a) (w 0xe7203ec127024a 0x10c02241258846 0x11603981228087 0x1c920f3c4e90aed)) (q (w 0xb4252489f898e 0x120c44a402d8946 0x228e1bd83c09143 0x229629d84830059) (w 0x191405e80c50b3d 0xcc2453c5fd05de 0x1f0c27a82d1065a 0x108c2ba432d8fd6)))) (q (q (q (w 0x22a606383ae8663 0x20c23f8c7f10a91 0x20c615282a90156 0x8942a487c50ce1) (w 0x22b624185269157 0x80410848af8a56 0x22ce2c684769163 0x22d61cd8033073d)) (q (w 0x4e433148b78a5a 0x22e605180e28cc7 0x22ee05284030725 0x84245ec4f11149) (w 0x131c3af482d905a 0x23062a083c0917f 0x230e11e84cb0e25 0x15ca462c2770ae9))) (q (q (w 0x18b432048c784ee 0x210629988408c5b 0x11ea389c4c90e25 0xcec1e0447b86c2) (w 0xf241df43c1877e 0xf2c40748c98a7a 0x1c561008714901f 0x153a3f2c52f0fc9)) (q (w 0x80431348cb8a76 0x21a629d8868919b 0x1c52389c23f0e25 0x16ac1094715850e) (w 0xeec02683be919f 0x14f41bd83c911a3 0x235606b83c491a7 0x21c246bc5510c4d))))) (q (q (q (q (w 0x142445548718276 0xb6616c83c48a13 0x22ae28a851f11a1 0x23662c5815108ed) (w 0x201e16e818f100d 0x13ba46dc37f073d 0x120c24948dd839e 0x20d6225883491bf)) (q (w 0x1abe41888c30d5d 0xe6c418c51f0add 0x230e2998311062a 0xfa2470c1cd09dd) (w 0x1ff42c143e98aa6 0x238e0e580e48ffb 0x1d8a389c7130ebd 0x118a389c713117e))) (q (q (w 0xe041df44398872 0x108c299839a917f 0x3ee07d825691cb 0x184212bc7df044d) (w 0x1dbc008800b002a 0xefc16e83828edf 0x140a1c1c541077a 0x7c40fb43bf83be)) (q (w 0x129c2a0809a83ef 0xa1441148e7894a 0xf3440048e98502 0x23ae01a817a9003) (w 0x20d2476c4830ad1 0x1e7241ac4170702 0x892477c4bb098e 0x1f0c3e280c70fbe)))) (q (q (q (w 0x1b5c217877091e3 0x22e2479c0a30156 0x1a440b848b98262 0x16a424b85db019a) (w 0xfc1d746918be2 0x19c429787c3044e 0xe12066c0cd0cf6 0x132438348f5886e)) (q (w 0x204640883ac91ef 0xb2a43bc8770759 0x18ec45448f98636 0x154c21b857c91f7) (w 0x23fe20087e691fb 0x26a480c13701d1 0x15a4481c4a5067a 0x1bce47b86f28ad3))) (q (q (w 0x123221cc1350871 0xfcc0e048f7862a 0xc840e784ec920b 0x241e21b845e89db) (w 0x1bca484c4290ae5 0x7cc2d146f3847e 0x168e19a847c83e7 0xb2a2a5c4010a95)) (q (w 0x14dc3ac490b806a 0x1d661cf8119073a 0x1bcc38584c70e0d 0x120615584808de7) (w 0xaca0acc2ab02b1 0xaac30942b38556 0xc8619088dc8557 0x2322309c52d1101))))))) (q (q (q (q (q (q (w 0x14ec016470786f6 0x1c2e18988c2805b 0x22ba407c53d101d 0x4e432d48818a76) (w 0xcb6221832c8cb7 0xda61b582f106d1 0xdae25385170955 0x1a72196c34d0659)) (q (w 0xc7408a434d811e 0xffc17743198632 0x13b408c44a787ea 0xacc33444ab8aea) (w 0x5be0b782128a2f 0x95e3e287c304ad 0x1eea34ec3d308ed 0x3923ecc0e30fb2))) (q (q (w 0x2f41d648af818e 0x230e16983ae817b 0x23260648205044d 0x202420583090715) (w 0x131c3d2438b8f9e 0x243626387b091bb 0x243e26384c30f29 0x32c22382870709)) (q (w 0x168e2d184769223 0xeb20c4c3db0311 0x15fa1edc0c10882 0x110c41144418a12) (w 0x118a489c6f3087e 0x13e2180c4670602 0x1bcc11544638de6 0xe37980028457)))) (q (q (q (w 0x196227cc6f30b29 0x1bcc2cf45958de6 0x165e37985968b3f 0x17c224bc6f3092d) (w 0x1bcc2f945f18de6 0x16a637985a88be7 0x16722cdc6f30b35 0x1bcc0d5459d8de6)) (q (w 0x191637986448357 0x33a06cc6f301b1 0x1bcc41140cf8de6 0x19b6379866c8cb3) (w 0x23a2411c6f3114d 0x1bcc34848a78de6 0x125c2f281568d23 0x191e2d986468bcb))) (q (q (w 0x1f6232bc4830cad 0x167c17746f3818e 0x23a60b482128fb3 0x46248ac4e50cb1) (w 0x179a48bc1cf039a 0x71415145e782ba 0x2b41f241c5839a 0xf963e7882b081e)) (q (w 0x89248cc2b70fb1 0x123a48dc201018e 0x23743d4490b9216 0x24760bf84a491bb) (w 0x128a48fc2cf06d5 0x135c490c4a5009e 0xb7446a492389b2 0x1ea425a87a491ab))))) (q (q (q (q (w 0x1ea628983c4896b 0x23aa3ebc5530fad 0x14ac44a848f0476 0x6c626c84d50362) (w 0x12d226ac0ab01c9 0x170407241b18362 0x6c60d88792896b 0x6c23c9c4e30cb1)) (q (w 0x95a0d8c7230966 0x31c1d844b3818e 0x8bc16786c2924b 0x249e0b1848e8d87) (w 0x23ae24788eb0919 0x64a494c1590c4d 0xc943ec492b8096 0x31c34288a8864b))) (q (q (w 0x19c43e1867b0a5e 0x1f661e5809a8d0b 0x108c299837b1169 0x4540158112925b) (w 0x1c8c25c879a8057 0x153c29584c0925f 0x64425187890fb2 0x136417c892f005a)) (q (w 0x1e9411b87230a7e 0x8dc0d842f989ae 0x136417c84a50f36 0x64a0d8c53f09ae) (w 0x1e6c29d84a51246 0x6dc11f87230972 0x6c426b87a509b2 0xb425b879a8363)))) (q (q (q (w 0x136426b858d0f12 0x241a0d8c1b10f4a 0x1f7c32141b786b6 0x1f5a260c7dd05f3) (w 0x12417044d78c06 0x153e12c821089b3 0x10dc49246438546 0x1e2605d80e28e47)) (q (w 0x109422883c708e9 0x16a40c185968f37 0x55c2ce85e08f4b 0x6c60d888dc8faf) (w 0x55a1c5c36f0715 0x10a446247df8bc2 0x2d430b48dd8b16 0x241e0bf82288c2f))) (q (q (w 0x6da491c02f0231 0xa142cd492587e6 0x1aa22cdc2670c12 0x182622183ab0656) (w 0x53c2c584290d39 0x24c62a8857c925f 0xe3c1d782e301c9 0x6ac30542e386de)) (q (w 0x1344334426784ce 0x1554177460b89a6 0x1d8614087609267 0x5a4100816502a9) (w 0x146037805082d3 0x155e2ab82470b01 0x1b2a49ac5e90901 0xfec2fe493784ee)))))) (q (q (q (q (q (w 0x32404649398816 0x24ee2988492811b 0x8940c2857b0a2d 0x3243374185844e) (w 0x145e274817a8193 0x18f20dcc1b10371 0x6c43f7463d8362 0x1cee0d8873a8cdf)) (q (w 0x9b2137c1b104dd 0x6c4428426d8362 0x1cc60d887308fdf 0x2a428c1b110c9) (w 0x6c4333400b8362 0x19ae0d8866a8ccf 0x52008c1b10021 0x6c442b40158362))) (q (q (w 0xe860d883a090af 0x179a0fbc1b103ed 0x2c00b41b18362 0x2c00a8628802f) (w 0x18a60a086d68bcf 0x5a066c2010199 0x17ba00bc0150022 0xaca2f7c00b002a)) (q (w 0x2ac39948658be6 0x2b435546b58d6a 0x237a353c5bb0d4e 0x202355c53902ea) (w 0x31c171493d80e6 0x250606088b8927f 0x19c4a1c0f50371 0x251613781190226)))) (q (q (q (w 0x17ba0e3c1c70ae9 0x442f345ef8022 0x251e0ea81568bcf 0x24fa064c8c90192) (w 0x19c42e088090f86 0x4aa49fc67b0ce6 0xaec48c494984fa 0x284054859e9233)) (q (w 0x87e136821e9297 0x195a136c4f70afd 0x195e2a188ed04a6 0x23b62268453002d) (w 0x5c24a6c1bf041d 0x240c25441718376 0x253e12984a49207 0x1cda484c5871211))) (q (q (w 0x22f62fb857d117a 0x14824a8c1730ab9 0x14824a9c36106c6 0x4ec352495588a6) (w 0x25662d082e292af 0x180430288090b7e 0xaae15587de92b7 0x6e2382c05f0e09)) (q (w 0xc6c27747df89d2 0x23e4247431b891e 0x257e0ef836a92bb 0x23e225ac4b50c81) (w 0xce249848f0066 0x1e4a382c1f90e09 0x10c481479389c2 0x23e60eb857e8087))))) (q (q (q (q (w 0x3924b0c2cb0fdd 0x13c41b5496380aa 0x31c4ad891a92cb 0x16fc41782e292cf) (w 0xb8e2fa85fb0f86 0x89a4b4c0c70f82 0xfec32c496b82fe 0x17542f8496d8816)) (q (w 0x4ec1af846892df 0x100c09c886686bf 0xa44117486790c2 0x117a148c18d0cae) (w 0x1f9232bc38d1016 0x1b8440f8637023e 0x304055836f071a 0x202e07b81108fcb))) (q (q (w 0x240a4b4c0ab12d1 0xb3c4b249038a76 0x25c603981b892cb 0x1e32316c62d0f75) (w 0xa424b9c58b086e 0x1d5c31b42918a86 0x155c0dd859a8eaf 0x1d544b487dd113a)) (q (w 0x16842d586950462 0x219c2af87bb0c82 0x26c256455786de 0x166e0f88666895b) (w 0x1a72433c25f0f81 0x10cc06f83a70712 0x21aa4bac78d0292 0x246c3e081fd04fa)))) (q (q (q (w 0x4dc29785ab0d4a 0x207c1c686d90c6e 0x5244ba83f30852 0x31c3c680ab06de) (w 0xe240a7869c90d7 0x10cc3c680df074e 0x219c2f8469d87e6 0x111413f82831056)) (q (w 0x22e420687cb0b72 0x1f9434e86d90262 0x31c3b1886b0dde 0x91c0dd826684ff) (w 0x100c09c881e8507 0xcbe1978210881b 0x6ec2b984631261 0x1a543e0889d04b2))) (q (q (w 0xffc32085a10b56 0xeb414083f307ea 0xdbc21b862d0dc2 0x16621fac2010156) (w 0xfcc32085730b56 0x2ac1b786e1075a 0x5a60b38168888b 0x2422197c32f09f5)) (q (w 0x19bc093446384ee 0x14040ed84a489f7 0x5fc16788868b33 0x11e234ec4a50946) (w 0x66219dc33b0666 0x15c433341998276 0x19ac0fa81fb0ab6 0x121c38e41fb8546))))))))) (q (q (q (q (q (q (q (q (w 0x39444e838f032e 0x14342e085ab1012 0x1544320863b0b42 0x80422287bb10ee) (w 0x121e055836f018e 0x1c0c13b866b0545 0x156c13e86d50d42 0x1034097813b07ea)) (q (w 0x1bcc38984450ca6 0x2ac21b836f018e 0x1036055896687eb 0x22742e0819701c9) (w 0x1eec17188770c82 0x2ac1b780c70402 0x12d625a87ba8ae3 0x17cc07281850b6d))) (q (q (w 0x89c44e8165032e 0x256c1718281050a 0xdbc0638201081a 0xaac28641858156) (w 0x15442d0803b050a 0x12d443b862d090a 0xdbc24384450f76 0x65e10080c70156)) (q (w 0x12d20c2c1850ae1 0x2462155c0c1088e 0x53c25542a5854a 0x8ec2dd82770852) (w 0xa8a243c09d0b12 0x76c25281df03d2 0x23742ad84e90372 0x16ec13b8909029e)))) (q (q (q (w 0x121c241823b0dee 0xee2243c5890a52 0x1cac063805d11c6 0x8a21dcc23b090a) (w 0x5fc02580471292 0xebc16786831122 0x16dc0a487c50f86 0x12d407286df0866)) (q (w 0x31c02e84830556 0x8ec1b7872b0e6a 0x118a023c4870772 0x1f8444e42298a52) (w 0x16dc2fa860101ca 0x1d3c100860b0c4e 0x134c11f82330e42 0x84a155c0ab09a2))) (q (q (w 0x6140cb416982d2 0xe9c1c48862832f 0x14a42c4824108b6 0x2274245838e8773) (w 0x190431d85ab1012 0x2ac1b780c70f76 0x39417288a888c7 0x18dc31785c10f86)) (q (w 0x31c15cc2b9071e 0xdbc05584c50e22 0x1c3c023873685cb 0x13243a940478e66) (w 0x94a243c2e5030a 0x524151868303be 0x89c36e827d02fe 0x1a7422382591236))))) (q (q (q (q (w 0x65c4b4848312b6 0x1c4438e8201018e 0xb94243871b0e3e 0xdbc42280470156) (w 0x8cc120823f0476 0x11e29483b90b12 0x23320cbc4bd07bd 0x89c31d85510936)) (q (w 0x256c17188c3065e 0x1c440558201018e 0x11c0cb84bd0e1e 0x8fc11d854706de) (w 0x11e29485890466 0x1ae20cbc27901c9 0x1af2171c53b0482 0x151c12083df0972))) (q (q (w 0x1cda171c04705c6 0x162429483f50476 0xb9629f853b0e9a 0x8a436a80a50571) (w 0x1d3406382e50f0e 0x14fc29d851506de 0xae625882e3008e 0x8fc39b81850e3d)) (q (w 0x14fc29d874d0476 0xcbe29f875285cb 0x12e419781850e79 0x23ea0c2c23b05ca) (w 0x15ec24e849b119a 0x11144ad891b044e 0x1c3c06380ab0402 0x8ec11f81850e22)))) (q (q (q (w 0x14fc28a852906de 0xb8c15c82e50b12 0x31c1554047808e 0x8ec11987390e9e) (w 0x11c12086bb06de 0x61603b81b8808f 0x14c424685170925 0xae626487ae8557)) (q (w 0x58c46f42e387be 0xb8e02382e285cb 0x1e5c197c4bf0f5d 0x12e02584a88773) (w 0x199a1efc8510545 0x6840f888df120a 0x1af20d0c5310546 0xfd62638725047a))) (q (q (w 0xb8e17184458996 0x117a243c7f10f75 0x12dc3d7448b8c9a 0x12c64a784a8893b) (w 0x9fe3d3843704fd 0x18ec13e88090341 0x1eec3168797025e 0x80413f84630de6)) (q (w 0xdbc1188755018e 0x257a0d0c0ab0e1a 0x25a43aa41db83b6 0x235c2b944b58462) (w 0xfcc31d849b0a62 0x1b843dd88770f2e 0xdbc063820108c6 0x8c43aa44638156)))))) (q (q (q (q (q (w 0xb8c02384630937 0x118c13f849a88c7 0x12d213fc04705c6 0x9c439f82e304b2) (w 0x31c2434271808e 0x1c94118875288c7 0x12d62cd82a2890f 0x1f0225cc2390e49)) (q (w 0x17640b8c89d02e2 0x134e49f854889a3 0x134c23184370d69 0x11c15c446381be) (w 0x9fc0d0879e8a2f 0x1c9c171804704e2 0x686023873f0a2e 0x121a138c0ab09a5))) (q (q (w 0x9c413fc4c70996 0xb8c0d084c70e7a 0x155c063849a8343 0x1ebc3c684c90e4e) (w 0x11c3d3873f12e6 0x9c60d0858b05c6 0x132c2638463090d 0xb8c0d0858b04e2)) (q (w 0x145c39382390343 0x12dc3cf4047808e 0x131c26584b884e3 0x11e0d0804705c7) (w 0x15ca0d0c0b90259 0x140bd4463883e 0x12e60bf89648937 0x1f7a087c1cf021d)))) (q (q (q (w 0x10c42b744d38ab6 0x229439a451789ce 0x134c2ba453f89e2 0x1e2a137c26f0ae6) (w 0xb2c15544d38992 0x15722abc0050557 0x1e720e3c4e9038e 0x1c7a2b7c4c9097a)) (q (w 0x10a41374571896e 0x83e0b2820e8af7 0x26604c83ed070d 0x1ec03b81eb0959) (w 0x1ee1e3892c80ef 0x145a0a1c1430f35 0xaa42ca43ed8a62 0xf6e1ba83da895b))) (q (q (w 0x9ba046c2050119 0x14c42bd42058a62 0x1336266879284df 0x32203bc1e300ed) (w 0xddc04640c98002 0x78e09f8704811b 0x22ba1f2c26307c9 0x11344aa451780ba)) (q (w 0x165626487268af7 0x11e22cdc5ff0b6d 0xd8429045bb86c2 0x18b62ca87ae8bff) (w 0x11da320c4cb113d 0x160a329c417089a 0x148c278822f04fa 0xb3c05c84a906d6))))) (q (q (q (q (w 0x1f0c3f58459075a 0x15ca22cc4370a86 0x1cf2288c51d0a22 0x131c3a9451d898e) (w 0x1c6c26287848a47 0x1a762c388008b07 0x1a863d787710f16 0x1c9c38b869d0e35)) (q (w 0x1a8626486a08d6b 0x209a35dc2330e89 0x1d2a36ac0b106fe 0x2092370c233098a) (w 0x1bce07485c10caa 0x1aec40082330e91 0x1c0e2af87ed0a76 0x119c382c7b501c5))) (q (q (w 0x1c4611987108e3f 0x14042ac84e70bcd 0x10bc10285730aea 0x1bcc09c86cb126e) (w 0x1d4c37c805d06b6 0x1c0c45285890466 0x208438886e10d76 0x10bc46245e7808e)) (q (w 0x179e2f386ac8d77 0xb2431880310739 0xa8c0fa86668d5b 0x179e2f3862c8ccf) (w 0x10bc30846cb8996 0x4c004800f0d8a 0x43433580828c23 0x117c091834901ea)))) (q (q (q (w 0x1a7c3b7843700ea 0x10bc3088431083e 0x227a086c04707e6 0x4622f3c5e70d96) (w 0x1c5a308c065016a 0xcd404246c58996 0x15a2365c0750256 0x1e5a2b4c18d0a86)) (q (w 0x26c1b546e1897e 0x1be629d869c8de7 0x179c118823f0ea9 0x120c0bb86308e07) (w 0xdac28d86c28e23 0x1ef42be827d09e2 0x150c21b84590a0e 0x1b3222cc7eb0f86))) (q (q (w 0xf8228dc4230852 0xf8621f83750aaa 0x155612d825f0be1 0x1c0c29182310bcd) (w 0xf742e180ee8bcf 0x1b0e26386bc81df 0x8420c6c18d08b1 0x63433842038406)) (q (w 0x247c342418d8a92 0x1fac220854909e2 0x31c3e28907018e 0x47408080ee8883) (w 0xddc04685e1075a 0x15c12385e502ae 0x38c45881d500aa 0x1f0c48d8227115e))))))) (q (q (q (q (q (q (w 0x19e429785c10b56 0x8042a4867b0ce2 0x372077c0c70e26 0x1b40958007000a) (w 0x7cc040836311da 0x9dc13a885100e6 0x162c0fe86f70cce 0xddc2f2406d8846)) (q (w 0x10dc12b83ad0203 0x9f4142806d0e66 0x4bc36f869b0882 0x14c02a805700b6) (w 0x1fac45780e31222 0x19ec33885c10f86 0x31c1108713074e 0x65407785350e5e))) (q (q (w 0x152402384990bce 0x47625c881080db 0x3ba0f9c72304ae 0x31c100881b0fc2) (w 0x91c28b870e848f 0x19ec29785c1115e 0x179c24c806d0a92 0x91e058872880db)) (q (w 0x95c1d682850201 0x31c38987c311e2 0x1f0c3f581f28203 0x21a0f9c437018e) (w 0x15640e784eb0bfe 0x199c19885730cde 0x1106211870d0b16 0x111c22cc52f0a89)))) (q (q (q (w 0x9f42a886ef1236 0x208433385730882 0x1dcc211870d0b16 0x3ac0464441808e) (w 0x19bc03985e50252 0x40437782270866 0x17d42fd89410f8a 0x21442a786d903a6)) (q (w 0x7f4220827704ea 0x1c4c24c870d0d4a 0x3940298201032a 0x16c06380e3025e) (w 0x31c072805500ae 0x153c25a408d847e 0x246c488827d0fe6 0x20ac3e287c30fd6))) (q (q (w 0x80404685b90b6e 0x1dcc211870d08b6 0x11c410858b047e 0x7b44a18128811b) (w 0xd94075c337066a 0x19bc040808500d2 0x1d940c781e300de 0x10bc308824703fa)) (q (w 0x1b6435286ef04ee 0x4bc09c813b026a 0x31c07280e300a6 0x1e3402387730e1a) (w 0x7cc2db406f811a 0x2343c6806f03c7 0x1be2f3806d047e 0x1b4037823f0e7d))))) (q (q (q (q (w 0xeb41bb816880df 0x60c38984370502 0x912046c201044e 0x5a62f3806f0442) (w 0x14ec02385170d69 0x1c2c2f7418388b6 0x524329847d0b46 0x1c5c36e83cd0846)) (q (w 0xefc32142758b12 0x120c34184a5067a 0x1b8c0a488e90ed6 0x11c48882750df2) (w 0x20ac0b485890a76 0x9f43f587c30b72 0x1f14113817f1236 0x804063806f0b6e))) (q (q (w 0x1b42f381830bce 0x246a0c1c16900de 0x199c2a8827d08b2 0x1b1c13b842f0ae6) (w 0x16c09781390d32 0x1bd406380e501c6 0x78c21b80470e2e 0x1a820f1c71b0b12)) (q (w 0x133c04642758a76 0x1fac48d8275086e 0x16dc41587c50f86 0x31c0f185170b72) (w 0x1bc023806d1042 0x2360c181690bce 0x11f42d1870b002d 0x244436f81490ca6)))) (q (q (q (w 0x11c39783cd0846 0x1a0c0bc40178b12 0x95c1d8817f059e 0x1fac00b8733086e) (w 0x1c3c28b85b70f86 0x1b4037808d0e7e 0xec200bc5e7018e 0x1b0c35f406d807e)) (q (w 0x5c422801700df 0xcf4008809a802f 0x6c416184a9094a 0x147c2ad85590746) (w 0x108c24185330a2a 0x4400a82ac811b 0x5a616482c305f6 0x215c00a82b10745))) (q (q (w 0x5e617d80110016 0xeaa0c1c4c70dad 0x19820f1c2a70552 0xec440886450656) (w 0xa9e26386ec84eb 0x209a195c6410c59 0x13a4046433587aa 0x23740a785730956)) (q (w 0xefe2638770811b 0x1652220c2310c81 0x1d5425ac7af0462 0x1cfa13fc27f0973) (w 0x7643de44eb8a3a 0x9d613a8811075a 0x14cc1d182b505d1 0x14d449786cc8a6b)))))) (q (q (q (q (q (w 0x162c28d84790692 0x1b4419a87688a6b 0xec409784330a6a 0xfc1b680e70e46) (w 0x6542f280cd0076 0x17043898047074e 0x19e430f86710f86 0xa1410080c7044e)) (q (w 0xcd633d852f1236 0x88404e8549048a 0x14d604f80a70146 0x10bc13b858b0119) (w 0x40401f8722811b 0x10dc06387c304ae 0x14bc34b88f48a8b 0x10dc063891b0fba))) (q (q (w 0x39c30889568a9f 0x179401b803b0eca 0xdb41ea839e8aa3 0x504123855110ee) (w 0x153c14282870dde 0x31c1d385450b6e 0x1e3421b82010e26 0x12641d38195011a)) (q (w 0x1dcc21782771042 0x14d436c8245008e 0x9fc110809d0932 0x5c04f80a70146) (w 0x95c0368100811b 0x13aa036c7c3018e 0x40611f808d811a 0x161c1e688690749)))) (q (q (q (w 0x14d6264871a84ff 0x1d4a2a2c23310f5 0x40404685450466 0x23411f85348203) (w 0x274046827f0f16 0x1bd41024545802e 0x22940b484c90a02 0x192c233812f0956)) (q (w 0x147c2ac83a303e6 0x16b421782770ae6 0x28c294809d06b6 0x153e2c4823f086e) (w 0x9d63e187eb04e9 0x199c48b866f0dd9 0x39c351812f026a 0x17413a85b70332))) (q (q (w 0x23cc39282770d76 0x16242a787090dae 0x28c294809d0932 0x10dc38980c7014e) (w 0x5c0468545047e 0x16643b742758202 0x14442ac826f09ce 0x8a446e814f0956)) (q (w 0x1da42c3851b04ee 0x1bf4046853b013a 0x11c00b80a30d9a 0x7a4102422984ea) (w 0x14442558667005a 0x52c13b85890a52 0xa541d9866e8a23 0x24ac34142958296))))) (q (q (q (q (w 0xa8c08681fb03b6 0x1b8c2508075052a 0x117c21c876f0692 0x14441f98431083e) (w 0x192c0cc869f0296 0x1c5c46581f30b6e 0x10dc11f858904ee 0x14a404e822908b6)) (q (w 0x40411080c7011a 0x11c13a86cd0dfa 0x1872080c0170146 0x1f0c1d68507117a) (w 0xd6c233864b0fd6 0x8dc43f410d886e 0x12fc29f88108333 0x76e3f587c3086e))) (q (q (w 0x9dc4a2828f0ccd 0x4ec36f869b0b12 0x10bc086812f026a 0x1ccc37b85290d92) (w 0x274023872f04fe 0x4360cc872b018e 0xd6c23381db0c95 0x31c0868139086e)) (q (w 0x9fc39981990e56 0x1cf404e80470e5e 0x5e080808d002e 0x1ba046c0c703dd) (w 0xdd41d6406f802e 0x4fc4a24101887e 0x119c1fc875c821b 0x5c42241998602)))) (q (q (q (w 0x60442d406f80de 0x8d432041db850a 0x1e2a0f7c2350c5a 0x7bc03741fb898e) (w 0x1bc11e864083df 0x15cc12c86488453 0x14843778559050e 0x11f42d1870b0af6)) (q (w 0x1d540a8858b11b2 0x7bc299809d0452 0x7be03783cf0846 0x162c1d285a302d1) (w 0x21041be81250846 0x1bc0f78151079e 0xcdc251412589d6 0xc4419b801083df))) (q (q (w 0x4940fd878c8453 0x8d616688e4824b 0x1be43c582430a69 0x1b12092c06f024a) (w 0x1dcc023806f047a 0x1bc1208047024a 0x38c13c88b0824b 0x90e02d86a4846f)) (q (w 0xe8a13ac0071135 0x2c00882b1016e 0x139c0b482fb002a 0x10bc463427f8a66) (w 0x25ac25442958a66 0xd2605188b08603 0x108c29988b50469 0xf3c0a885a2846b)))))))) (q (q (q (q (q (q (q (w 0x2de04780b682a3 0x45a193c3271235 0x78428b43a58ff6 0xfe628a869c83c3) (w 0x5a413f883111c9 0xac213fc4230a66 0x147c1f6801105f6 0x9fc47286d50c2e)) (q (w 0x15ca13fc42302d2 0xbee211853307f2 0xfb62b785710e49 0x17c21fcc09d01c9) (w 0x101c234441f8502 0xbe41c2435386a6 0x111c14380cb0fba 0xbe632384128197))) (q (q (w 0xde62be81d906f1 0xc021c2c5070f7a 0x1ae2180c2cf0752 0x12ec320823d00de) (w 0x28c04f83348753 0x3bc2a4809d014e 0x151c25d874d0e6e 0x37c00b8641032a)) (q (w 0xc4424643358752 0xb8c19a4311862a 0xb8c0c6864085c7 0x354117418d91de) (w 0x2f61bb80bc845f 0xb8e25186330949 0x4960c6812511dd 0x8ba0c6c8030ce1)))) (q (q (q (w 0x77c0d241918322 0x190411c8124834b 0x8be24e879e824b 0xcd61bd83c70775) (w 0x1e921bbc8490719 0x105423a41818302 0xc3403143a9889a 0x6043368226861b)) (q (w 0x104e100809f014e 0x1294251804f0325 0x84441e85668873 0x11f613180ad081e) (w 0x14462df882f12b1 0x146e056882d0c0d 0xbde17982f706cd 0x11c29ac4c70efd))) (q (q (w 0x11cc0a982f68a7f 0x14d22a2c41708ee 0x8cc25a454f824a 0x11c3b744418882) (w 0x4417044b58efa 0x90431645518666 0x113c23d45678c82 0x1516225854488f7)) (q (w 0xe4a2b3c23d0acd 0x170405480e9003e 0x15f632688090caa 0xeaa1a4c2630691) (w 0x3621d5c6a912ca 0xafc07180e90072 0x16560a98084857f 0x3ea2ccc53b10d9))))) (q (q (q (q (w 0x83a07dc55b04d6 0x7c256420f84c2 0x3a41c9838d0072 0xac41dd426b81c6) (w 0x80419345e7855e 0x17be1b9838c864f 0x56e0b0815b07c5 0x18aa1f1c4c70ec9)) (q (w 0xa0440945ff896e 0x187614284cc8c0f 0x2002316c64f1151 0x5243a846338b1a) (w 0x5840ae84b08c83 0x11da0aec53b0366 0x5742ff41618626 0xf8c00780090026))) (q (q (w 0x2600780130012 0xeea007c33b0135 0x125a009c53d0796 0x140a050c0a10152) (w 0x2a625484a303ca 0xe6a0aec05d09a9 0x14ec05441b3878e 0x2417a82af02be)) (q (w 0xeba0afc3e30bfe 0x23dc3f741e58a0e 0xdbc31687c085eb 0xcee131851a8627) (w 0x2020f0c20103c1 0x52c1d7c0870672 0x61c2cd80e687c7 0xd041dd418780aa)))) (q (q (q (w 0xef228dc5410946 0x39a2ffc33d0682 0x224201ec055007a 0x1074005404b8096) (w 0xb5c347462d885a 0x98c10b46438a82 0x112c45f46478146 0x193e29588de8c93)) (q (w 0xe7a329c45502d1 0x1a9c32e4661883a 0x12cc3f483b08cbb 0x25b2342c0c70f86) (w 0x3442f3468f89ea 0x19721c1c38301ae 0x17da2f3c3f30852 0x1eda2fbc64b0fd6))) (q (q (w 0xb4439144c18982 0x10dc06384c085a3 0x1a6627886a88cbb 0x1664252804f001d) (w 0x136a007c53b0906 0x13e04a852707de 0x25628b81cb0fcd 0x165a26dc70508d1)) (q (w 0x21b22ccc05700aa 0x604113469b8a82 0xeea34ec50b06e6 0xeee29e83c906f6) (w 0x632094c13f0251 0xa1c05f85490a12 0x10f409a8466831b 0x63621e818c8a13)))))) (q (q (q (q (q (w 0x117a1bcc3790b01 0x23021a5c43b0696 0x23c157458185ba 0x23e1dd88d30e0e) (w 0x202a040c1210101 0x21740cc4121883a 0x19ac39888988333 0xb243ed41f583ea)) (q (w 0x23c309466b8a6e 0x184e1bd83c9116e 0x2b4350c84910c1 0x193440486550b56) (w 0x1ad60f485028d4f 0xb2a362c48312a1 0x206a363c02f063a 0x1b2640a80a7003a))) (q (q (w 0x1b3635980a30d9d 0x1c22311c15f0c45 0xe0442f40098012 0x6462a181908703) (w 0x188a2a1c1b50a05 0x1aca057c0af0166 0x1232059c6b1008e 0x1e02358c53702d2)) (q (w 0x11ea367c773008e 0x28c480415382a6 0x1b7e29b88ac88f7 0x8961128947044d) (w 0x7663db81d90d51 0xbea0e1c1c30619 0xa2c07d42fb8b0e 0xa2e16b851a81f7)))) (q (q (q (w 0x7d2186c5410705 0x78c32241f58296 0x3ae19c80ea83c7 0x179a0c3c0c3030d) (w 0xaa434e438381be 0xca619488a68553 0x147440481c10d55 0xcac2a483e90ce6)) (q (w 0x103c477890f0a8e 0xfa600586228383 0x87a28dc0f701e6 0x147429c8175015e) (w 0x151c19581ff0402 0x3b41f040af921e 0x5642e485e91272 0x88c31382810902))) (q (q (w 0x62c46480af0c16 0x1214004836f02fe 0x19c433985530932 0x19ec29781830cea) (w 0x148c3a087130a92 0x151c19583a70ad2 0x2434477890f0906 0x24d4313421f808e)) (q (w 0x5d418d42238c16 0x14740d685390d56 0x10fc1118201015e 0x1c4c291821f0756) (w 0xcac00483a70ad2 0x12644878483090a 0x151c0e0818311de 0x18242a986730716))))) (q (q (q (q (w 0x152433887c30fd6 0x2be1b78047121a 0x14e4355817512b9 0x35414841c18906) (w 0x88c0ff82010a46 0xa9c0e0851d0d5e 0x63c1d58447087e 0x1fac30480af000a)) (q (w 0x19cc338838b0f86 0x121424c85530a92 0xcac48788ef121a 0xdbc2a380470712) (w 0x3561468190815f 0x1994177843f06f1 0x6fc42a41c19266 0x19ec2d582611086))) (q (q (w 0x252a0dfc6730f9e 0x7fe07480e70186 0x1542cf894b0f11 0xf0a0ffc1ff00ae) (w 0x19c08a421f84c6 0xa3605888da8447 0x22a448d83290759 0xa4606387c50f86)) (q (w 0x58622881610ea1 0x57218dc1bf0a91 0xc0445441cb8396 0x1642194c7c30d0a) (w 0x12f42c9437990d2 0x116c3f683788717 0xde62c9838b0f42 0x256c2db84830651)))) (q (q (q (w 0x1314055815d0f32 0xdbc063853b0402 0x8ee11d82a08653 0xf343c187750652) (w 0xe2c3d083790796 0x20ec12086c10b26 0x3dc20c83f08653 0xe2e24f881086f3)) (q (w 0xfaa057c0af0f65 0x1dc0f4809b009a 0x224203bc253067a 0x8fc05743ab8136) (w 0xdcc15240af8cbe 0xeb61c9838d06e2 0xe721e1c9130d51 0xc5424843e1858a))) (q (q (w 0xfc62e081fe87d7 0x23e1bd808f10a5 0x26604c80970a4d 0x79a150c2a109d5) (w 0xc0c2b041e78a62 0x1fe2181c40508be 0x30c4b141cf839e 0x120619f84d88833)) (q (w 0x1df211cc2390541 0xc2224fc417084e 0x11943e04307860e 0x1cc40fa893c8613) (w 0x42c022873083eb 0xa3c3984045827e 0x2024282848a8217 0x122e200838d0bda))))))) (q (q (q (q (q (q (w 0xe321f0c42107c1 0x2c431144d98802 0x2ac2a544eb816a 0x87c13c847a8a0b) (w 0x152e3e687148a3b 0x15a62db87c50e29 0x11da1bcc44d06f1 0x1ee223bc14f084a)) (q (w 0xc922c8c7150c06 0xdc400f82ff0186 0x38c23480e906e6 0x2940be88bb0faa) (w 0x19ec2e081390806 0x19e432886731012 0xd0c09140a58a92 0x9d41d24123824e))) (q (q (w 0x147c1f782550746 0x1f6a0bec1170a1e 0x4943bc42558a6e 0x1674306828884eb) (w 0xc9600687d885ff 0x13ba1d2c7eb11f9 0x193c24783ef8586 0x143e0bd84830a56)) (q (w 0x72424781cd021d 0x72611f887a821f 0x6b40e6c5030871 0x7260e487528873) (w 0x4aa2e4c2090701 0xbc428145e7809a 0x23ac01a81ad0596 0x228201ac52b112a)))) (q (q (q (w 0x1ab439d82c9063e 0x2ac47f42c98906 0x72611981c8863f 0x1e3a005c2c70015) (w 0x91c0af42338652 0x35c2c0415f8c22 0x12ac276817c858f 0x9dc21782950d76)) (q (w 0x18bc24583a482fb 0x10dc1b7831f0156 0x131436e431f8aa6 0x18e438c43298dd2) (w 0x122e31688b4874b 0x59420583fb0521 0x5740f080950b6e 0x11c057836f0e26))) (q (q (w 0x172204ac0ab018e 0xbc42ab4165800e 0x120c12985031122 0x156c103888083c3) (w 0x6e40d284a484a7 0x90442241a58362 0xb5c22b83ba8483 0x14ec28081e08523)) (q (w 0x143a0f0c1c90442 0xdf433043bb835a 0x13b606388968957 0xfa20f7c33303dd) (w 0xd9a008c0150022 0x1428d811100ca 0x17f427a87fc802b 0x12c2ff43e990ba))))) (q (q (q (q (w 0x1dc252404b85ae 0x12fc36940778952 0x133627a84cc894b 0x1a542b0861d0afd) (w 0x181c2a987130d16 0x143e31787eb105e 0x6820b2c1650555 0x216c11386e504fa)) (q (w 0xe920d0c2010e2a 0x8ec1058017047e 0x822155c24101be 0x2204054824d064a) (w 0x12d42ac83e70ae6 0x884236800f0682 0x161c24185290392 0x8ec10582ab07a2))) (q (q (w 0x93629d824101be 0x4b43e287150dc9 0x248402485f50d6a 0x9643ec87c1009a) (w 0x156404c85730152 0x14a40e48221096a 0xf442c387670906 0x8ec10580170556)) (q (w 0x93429d824101be 0xcf448e81a08093 0xd140d0404d867e 0x13434184a302fe) (w 0x9643e085f50f8a 0x88429d80990ae6 0x1d9c24185290392 0x37c11d820b002e)))) (q (q (q (w 0x524372412d8482 0x1404007812f0436 0x124096855b0372 0x1d9c37f81c9049a) (w 0xf442418587038e 0x8ec10580170556 0x23aa007c24101be 0x71c00784e7047e)) (q (w 0x8ec10584830a52 0x90406f83d10b0e 0x242c450400f8556 0x66c0f040498906) (w 0x1f1402686830946 0x14ec0b1889d0bea 0x5c3b384830392 0x90406f823b0416))) (q (q (w 0x94409186e4809b 0x14bc44087150412 0x1431b838701ba 0xad41658393000e) (w 0x15b404c804d0c9e 0x11bc24f846b0092 0x3c1f98417084e 0x14ec3b383d10156)) (q (w 0x5c29481c90442 0x90406f823b0416 0x64a007c2ab0906 0x1404341819b0936) (w 0x1df42748049867a 0x106c21588a10c9e 0x22940e48221072e 0x5c00783cd0eee)))))) (q (q (q (q (q (w 0x90406f823b0416 0x884024404d8556 0x12611d820b0392 0x120c00287110755) (w 0xdf42ac86de8133 0x1ac4273877c81bb 0x140c0da820901ba 0x5ec0cd8903001a)) (q (w 0x14ec0e380490132 0x82c00b81c90442 0x120c12080df0476 0xf343bb88a50a9a) (w 0x82c00b800f0556 0x13412080df0476 0xab40c78874801b 0x140434181b904a6))) (q (q (w 0x1dfc45286ff067a 0x82c00b83cd0eee 0x18c412080df0476 0x193c1ca84830aba) (w 0x12600782ab001a 0x8ec105801710e9 0x692026c24101be 0x1342a181b10086)) (q (w 0x1dfc006855d0092 0x3c1e68777114a 0x14ec37f82ab0906 0x37c11d820b002e) (w 0x20241d6400d8482 0x10e0b28010801f 0x10c273843911d5 0x724110853b047e)))) (q (q (q (w 0xf24294823b0416 0x732021c483001a 0x120c0e482210a76 0x10e021823f036a) (w 0x1284251823f03c1 0x14ec12080df0796 0x8ec10583c90906 0x872006c00d0086)) (q (w 0x360068043847e 0x12630285bf01c9 0x42026c19711d1 0x142204cc41b0856) (w 0x2fc21e82870e5a 0x342c4886881bb 0x48e3e3815c801b 0x16a40c0866d044e))) (q (q (w 0x10a096c2010e26 0x48c38a400d801a 0xc043424123817e 0xc4c3e085f50f8a) (w 0x92c41f41658402 0x30c00d80030b8e 0x20e408280bf0176 0x16fc2e780e901c6)) (q (w 0x87c13184090bf6 0x28c0e482010e26 0x5ee12081390476 0xb9c15b866d1109) (w 0x3a4071839300ae 0x1c4c2df882f0ca2 0x343d582410392 0x90402e85928327))))) (q (q (q (q (w 0x193c43e4197801a 0x58c0cb8663056a 0x100c0c985fb113a 0x72409c817b0eea) (w 0x8ec12080a3001a 0x5840a9876e8327 0x1a7c1e586490b1a 0x54e3b487670dc6)) (q (w 0x18e42c1880f0651 0x92442d8157032a 0x70c08380f10352 0x13e42d885c50bc2) (w 0x137445082bb0cda 0xdb41b882b508fa 0x103c19d83930a0e 0x2ec061812f02a6))) (q (q (w 0x39407480b9017e 0x1c4c29d84990a3a 0x17d43e282630146 0x17ec41785cf0b7e) (w 0x340c98233043e 0x9040e4823b0402 0x1642f2885a820f 0x3c40e181a90492)) (q (w 0x41408485b10b8a 0x2fc06180e10cda 0x1f1413180a30e26 0x87c2fd85cf0bea) (w 0x1742f240598402 0x89c3f1803b03aa 0xdcc00f847d00b2 0xcec1c9850706e2)))) (q (q (w 0x28c3898499081e 0x17ec41785f50f8a 0x72411d8201043e 0x17442340598482) (w 0x64c119810700b2 0x215a02cc241001a 0xe8420a842102d2 0x14ec19a80930c26)) (q (w 0xdec321852d0012 0xb0c3a186e881c3 0x108438a839b0dda 0x384228844b0022) (w 0x9040e4837b0c86 0x70c52d0476 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,163),(5,1031444175261311109),(6,16980582631),(7,126034427818946618084982790),(8,14631420108),(9,9187491980683735875782),(10,4462647634006995484622141202268293),(11,9335092931777203462169),(19,7674638256168252850309),(21,8117414157133615939717),(22,1121527164602957921),(25,9003042556543971393685),(26,5050911797983117331313223733149861),(30,1261029338288168967),(33,2040036),(34,470474342650882534234549002381),(35,16979255381),(36,1400633229484130312),(37,4990064567660894320024308059390120),(38,250079908047615778067237208072),(39,76171403532808471092543643),(40,59847953106111429574983815),(44,1121523315036045341),(54,1022569303526504009374862876676),(55,1139537711398584407),(59,609136323133427085377342275743),(61,1139534415213011077),(62,549707643026093256057979797638),(64,435803256728001198336219644040),(70,819741999438700567),(71,5050924174965400246435337649537156),(72,67707446749699107198189704),(73,9076811516241478590614),(74,32039744336092707045056537),(75,100067639189659),(76,139103053717710),(77,117661570228358),(80,14942245541958624911366),(82,299613529620333006754272223257),(84,1108012517094441158),(87,138546787311701),(89,1139528367697231896),(91,6641530511650326749316),(94,1540282755445891091),(100,93702598165064096694992915),(101,5838921759),(102,13909236889828251312135),(103,212945636025492529259076435972),(105,614085362838499057492575682680),(106,1040432131183206535),(108,6896281739058667973788143892611076),(110,436893148011290649),(112,63144617963324599312972109646423629884),(117,34730280319139297086324912641604313245),(119,299612320325443395514253123604),(124,9335052421375286550675),(125,1139513522008613011),(128,188022595969046),(133,860291443549528221),(134,626464157218677831915835392145),(135,604183958513146043694744551572),(142,945889561694426729069674815510),(144,66196547657539709675143308),(145,3136194219649939005465),(146,16979533911),(148,67102393467518591576449166),(150,144293847798449069675703121449807792717828),(161,8302003224201131188381),(168,9445746396616023728281),(170,3456759802112509794809503356636015011421011972),(172,218259904036963),(173,134155788198051),(174,10330559516385485201430),(175,4462657532085520261415322724122737),(178,4990044759103979694512358411378713),(180,1031444175731146949),(183,11363649242107861958661),(184,6247705145133938837241673724141572),(188,604183656060532902276514807956),(189,136897587060765),(190,9445872501803636203668),(192,2150098843603716459575852614696964),(193,10469974044),(194,6862963503626974257287),(195,3800277004653611393031),(196,14757823148216879308818),(198,544988884917018649),(200,8523251546600273862791),(204,980554900497293899663631712285),(206,100067437764742),(213,1806001728584532012),(217,73752777022235678772707524),(219,1585329197751697495),(220,102266259734690),(223,1697925782686834733),(224,8276168938333729681868740755030082),(226,1153051809486839968),(228,2039862),(229,12581062293378050498582),(231,130302598029444),(236,210015110283311),(237,1396146124611772457),(241,14648255077280829849604),(242,1540298698364862486),(243,9335178527112722612397),(247,1108012517094465743),(249,15238050989730165088281),(250,4462598103105616735667037930619016),(251,102266461036706),(253,15033376864),(255,123622995615119366364069913),(257,1387141674538803220),(258,77380587539282836839481501),(262,1866130252360779871084523250941964),(263,11363757328498919055401),(268,11363577184513824161817),(269,3136194219649335025689),(271,11363757328498918924313),(273,66497856833787026402918545),(274,767611684168060962188527058950),(276,1076480171736342663),(277,1751936540138848260),(278,14020088513050473570349),(279,16644882552),(281,138555176222816),(282,76472970819351584565772492),(283,18135916674775919785852948),(284,1384500),(285,2039860),(288,2039832),(289,1116971880478351369),(291,66498779238544706425299091),(293,1270082716897075218),(295,544759509646406076895413289100),(298,8449599695888791928980),(299,15237433991081509568534),(306,9445872472663491076253),(307,37480611392548597035008028),(309,56497869158019043824780075127055523860),(310,1720442135448633391),(311,77380587539285585618550941),(312,136354877866097),(314,1139536064412590180),(316,2531609),(319,42540427881791579919349884147113296024),(321,37480611401557445557133340),(325,8523413694331284504783),(326,9003002018649833971859),(328,9187518998433075159199),(330,1153060609606721693),(336,1474612),(338,32039855016569794759639046),(339,10604191774),(340,51509734982558371181429147004546760708),(343,896305396087570564),(344,950348591616016516),(345,224307217989731),(348,16643981353),(351,56497869158021764166160151371535556628),(352,11953940565911115702276),(355,8523368657784919023751),(356,76171514154727767864418437),(358,125358017388676),(360,12618009843415246102553),(364,74357129229057803783684231),(367,113260906021007),(368,126457663250566),(369,9076870067985174937806),(370,1099005318040944677),(375,15053020595190753755202),(378,9298258017367942111428),(379,14698553488),(380,2515281262251981731506388558430236),(381,1139547610023633084),(383,32038858770779428822024222),(385,114860939934234693262360653),(387,1711436586065436741),(388,4464494904795078238233),(390,69823657410009289765150852),(391,128452353245149422426816524),(392,1099004218328096973),(395,125358554021972),(396,7564052382712339865754),(397,563016477566214189),(399,37783101264014818383667225),(400,16913375373),(403,26296424243129542303227924),(405,2031784),(406,227056735150159),(407,16643981413),(408,9445872506202488479932),(420,11363757329598631878681),(421,193520556802127),(422,9076770979995400183955),(423,123314603042287727034376258),(425,1585320400316006429),(428,1139531116677685405),(431,12987016787981905371153),(436,15034097808),(437,130857387475110),(443,102770058275970783923052564),(444,9224385467181551575197),(448,76473634987712128990503090),(449,5132006769541343782800510391885832),(450,115465919294318281243648078),(453,945889556972060246200029601814),(456,1866192158128120523177374324523020),(462,990910679573102740),(468,68010158000121807321170079),(470,102762605791365006471888902),(471,7637744768020833730696),(473,62870636653085369849487502),(476,16644866168),(477,5111783784083700717107889323704452),(478,999917878962077846),(479,14228070484),(480,9076770979996205965462),(481,63473172372309037777039007370652794924),(492,12986944727088527310875),(493,1540281106178498585),(495,77380587363618262116221088),(496,8302007727800557142149),(497,7637744766371566289032),(498,1878069769794920477),(500,65799077966111156447896891583153815584),(501,1031439227391869092),(502,1884328),(503,9298226492169678004396),(504,130881309792778158476623897),(506,8120500248),(508,1261089810957910024),(518,3210116308882340356121),(521,540419908405385789073630399235132445892629),(524,1261038133911388167),(527,14905446627756126617644),(544,183),(546,991256),(556,170982246170686),(561,77380587633871626173907101),(562,2531449),(571,9445746397715736731805),(573,10330415388002196004872),(576,15436669071),(579,7516635176),(580,1396146124611698710),(581,73752444949314405359919237),(584,129757741613220),(586,7707882691215480920226931841933372),(587,1823994134176776196),(590,16643981415),(594,125354795474972),(595,123314344747336099095494722),(597,9002997515050206601364),(598,32039670540121858879045636),(600,1108012517094178982),(601,15237433991081509568537),(604,16643981366),(608,4612109404625277739030),(614,309519166071417308204323258414),(615,25636462686),(616,7870337527507329603326250598998020),(617,15033172009),(618,10330559516384411435016),(619,1400688211173105726),(620,12544348973407935283220),(621,29319845686869884097708052),(623,1711436585461653596),(629,117108525670534),(630,963857185367072791),(631,138554371571884),(636,1769950938648330244),(637,67101729398244386517762198),(639,1139536614974398628),(641,16040706222),(642,4612122914324513988633),(646,1927607717301207090),(647,844312889893951911843857023031),(648,15827698275141298602004),(651,10330568524684251570196),(654,37780887443024900887027720),(656,1117012568181407864),(657,12214804534),(663,3547447),(666,14362288214),(671,139102583201877),(674,9445872500154771898583),(677,4612122897831369629721),(679,16980295801),(680,1035947775090065607),(682,14905446626656480772125),(691,153),(692,1265541735417896985),(695,1884201),(696,126455112409128),(698,1153060608667254972),(700,15385147558008749203476),(701,9150598493085333971064),(702,13023815693936053395461),(704,8523368657784918950023),(712,4612109387032487518233),(714,8301971678658546483336),(715,1787965337157812228),(716,1787965337627672585),(717,1265541735216627734),(718,1769972931565568044),(719,1842008532686258180),(720,3514711),(721,9445746396616225054880),(722,14227767337),(723,138555176222833),(724,1783483730447679532),(725,3547445),(726,92369446641692),(729,14794766178158820032578),(730,436899197338763296),(733,77379554490089513927573649),(735,3514649),(736,3547417),(737,3219739),(744,3547421),(746,3318049),(747,3350817),(749,3252517),(751,3186983),(753,3252519),(754,252559716987521837668862312452),(755,67102725648525156399825031),(757,124826092304153396034289690),(758,37783433354950489835978772),(759,1531274456545263635),(760,1819512527466643500),(761,1842030525603495980),(763,1589837746255224926),(764,3481929),(766,14610298737421724516418),(769,3137847),(776,66498779238544706290983045),(778,3252549),(779,8449599696438547423365),(780,27808430157955459302195208),(781,3449161),(783,3514697),(784,3579051186508106293273),(785,9798992004),(786,963850593599782998),(787,1878068121400131634),(788,88521357262876),(789,1035908187637710950),(790,995412629462950021),(792,1031448573777313925),(793,136905708282069),(794,9002984002601855197205),(798,77379554463061318557016224),(799,2810167),(800,9445746394417134698655),(801,8523409190731657134287),(803,11363757328497979400217),(808,3514721),(809,69219231389185426411004063),(811,29319919527918515348176916),(812,262470492037476332793191841836),(813,3579051200253008257049),(814,4612122915424159850521),(815,16912810108),(819,5192923329947298450621701312217233),(820,1860053722890649650),(821,8449599695888791535749),(822,14647012062339038109700),(823,105014904504479),(827,4501428926438655279142),(830,1116994974048518160),(831,9150589481488032718968),(839,20771479621279251839931340023090495532),(840,28317776298909169624835092882556359134184931999748),(844,210022760947806),(845,1071983720276877510),(848,841892317581220102634742194196),(851,13023838211936069525533),(852,210015110414430),(856,8707894651365021622478),(858,16040706239),(865,10201538584),(866,1139537714687090857),(867,14228693133),(868,84629271732816998652125189),(869,512564606734553706001419346056),(870,7895909108658213396501),(871,1139547059529613432),(874,1139529467276009619),(880,136354743648369),(889,8781690628261239111814),(893,53199119357155448965939336),(905,67),(906,1396146124611641369),(911,29319919473846178935914516),(913,12618009843414642122777),(920,103915527094429),(929,1711436585461653564),(939,12581062293378654568473),(940,544758907139085345617897300116),(941,9150553421901131186296),(944,210013029621815),(946,1116972980930379896),(980,9076901588234025877654),(982,16711860310),(987,210015110283326),(990,210013029818430),(991,108313439240333),(992,11363577188362450542617),(993,3383639),(994,3383607),(996,18740379584583234373206036),(999,3416445),(1000,37783433305410893599178784),(1001,131401304367238),(1003,262474118076930293647676858374),(1005,9003002018100078477460),(1009,1396149973036736534),(1011,1531274456680013844),(1013,3383679),(1015,9298258017367942070468),(1017,1116981226327769118),(1018,2531613),(1019,10268639272),(1022,4058720597062372016160),(1023,1153060609539883224),(1024,1153058410315129045),(1026,3449141),(1027,1040457422433755271),(1028,3416405),(1030,3449173),(1032,14094852763866106617878),(1034,10330415389651463372805),(1035,29319845709414273399390228),(1036,210015110414398),(1038,1387138925356941332),(1041,56826646987983072070380302455355416580),(1043,9335025395928627650708),(1044,1391681012522254396),(1045,3416373),(1047,3514709),(1049,9335169515514481582200),(1050,1139534415481462938),(1051,614083549412826601206813065336),(1054,3121461),(1059,136903425425448),(1061,3449175),(1062,3137879),(1063,1117012568180719693),(1064,139100905914530),(1065,73752887684684622807072900),(1066,1387141674270367780),(1068,14942340134597927993410),(1069,1396149973036736550),(1070,14610298741271156064322),(1072,12544222866021097578525),(1074,32040297805993102333558828),(1076,1153058409308528856),(1079,1585329197751697440),(1080,12987016787982039588881),(1081,1531279404817883156),(1084,28412966809694825110355993),(1089,123159329734855),(1092,26297162157928486959104025),(1093,4949474988139360190908788021829652),(1094,9076798001593969721415),(1095,29319919473846178935898120),(1097,53198639737299335484866695),(1102,11363577185613537116185),(1105,9076770979996407218326),(1106,1121527164602982497),(1107,262470492037476332793527459884),(1109,1130525566757953671),(1112,1387141674270367764),(1113,9187491980684071469216),(1117,12544222866020157857817),(1127,1950087779065298964),(1128,9076798002144061571207),(1130,74357461301979076927676551),(1134,139104060448925),(1136,138554371571901),(1139,8781690634858308878470),(1143,1884281),(1145,9335047858390890127381),(1148,1720442132025958439),(1150,1720443784515035223),(1158,16912449657),(1159,1867897),(1161,262472003526792244406432153644),(1162,20771398479259925572409333558976823340),(1163,8744747577974843482260),(1165,11437373172956055117849),(1169,66498188942734347585355909),(1170,1585388572453380183),(1171,1099008066820259877),(1172,126045163959114853190877234),(1180,119688268305299409180672066),(1181,1139536614974324900),(1190,11363685274753373192237),(1193,9150598490336890331256),(1200,76171329678278181978210436),(1203,26297272802364132197343252),(1207,1301598570319036460),(1208,6862963503626974273679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542728,get4 s2542728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a2083c4f5114d 0x1d0c3bc81538b1a 0x16ac34680e10efe 0x80410f85f50f8a) (w 0x8ec13182410392 0x115435840e180b2 0x120c16484dd061a 0x98c25f87850ac6)) (q (w 0x154c38085ab0d1a 0x1f1438a86e70522 0x34119821f0bea 0x90411d81c90402) (w 0x16407087770f16 0x1dda070c00d0466 0x16407083cd0792 0x340bd85a680b3))) (q (q (w 0x3402c817b0f62 0xf0414880da80b3 0x14ec00380050916 0x90406f81c90442) (w 0x36e1bd83c90a5a 0x197a070c56901c5 0x24520abc23f001a 0x15fc2b08435050a)) (q (w 0x13c42a9834b0d52 0xb60e48713005a 0x17f4453866d0fc5 0x158428684e506e2) (w 0x14bc38985530696 0x20bc34588090c9a 0x22740b6820102de 0x2ac43986370b56)))) (q (q (q (w 0x2e42c041618802 0x274058804d0c46 0x1c9406d805d10a6 0x8ec10086d70f2a) (w 0x8fc1bd82410392 0x1320b6c52d0792 0x4d438f404d80ba 0x1361ad804d0dba)) (q (w 0xb2402583bb0a05 0x88429d8483114a 0x3411d820b0392 0x1ba2025c3c9047e) (w 0x2e431182c7009a 0x2741bd88a3069a 0xabc05884a4809b 0x1644026405d85ba))) (q (q (w 0x23c429843300ba 0x72411d82010a76 0x2411f837b0482 0x12c0b6852d0792) (w 0x36c2d6404d82ae 0x8fc025816d009a 0x136412e82a88097 0x20243e287c1041e)) (q (w 0x5742dc85b71056 0xb2026c0ab0402 0x1fac326868b08fe 0x18bc404882f02c2) (w 0x2ac26288730e42 0x141412e82610802 0xb611d82410392 0xaec0b387570725))))) (q (q (q (q (w 0x10ec1d6405d8156 0xa1430086771012 0x30c096818103b6 0x1c7402e804d0176) (w 0x98412e802d0f22 0xc5c05584010a0a 0x8043898553047e 0x12c11d81570392)) (q (w 0xd4247402d8482 0x120c295823b0416 0x13602585a4806b 0x15840b188cf0d19) (w 0xd42a984dd1116 0x120c29581c90402 0x8ec12080ab114a 0x65402680358802))) (q (q (w 0x136016804b02ae 0x12c0ab823f0069 0x1340258847005a 0x134c38d402d80b2) (w 0xf2c0a94035847e 0xb60168043006a 0xd62c6853b1001 0x22c2016c02d0f59)) (q (w 0x1c82021c563107a 0x7543eb404b847e 0x38c2db87c5044e 0x804000809f0f92) (w 0x196442582d08003 0xa04349822d07ee 0x1a04325845f0606 0x10dc32e828511fa)))) (q (q (q (w 0xd6c389855303e6 0x132402588a509e2 0x90401681c90476 0x16611f871c809b) (w 0x162026c4c9009a 0xa1443240598992 0x259c286826104ba 0x2ac1b7851102ca)) (q (w 0x154c06382010932 0x1c5c01a871a80bb 0x8ec29d805d047e 0x120c120802d0392) (w 0x1324025804d00b2 0x28c1318042806b 0x169c25f80348087 0x18fc0f1400d801a))) (q (q (w 0x31c38985a90826 0x3428b87a3014e 0x9040e4802d0476 0x8042db85f5041e) (w 0x7cc0ab81c90476 0x19741428281086e 0x7241208157005a 0x12e11f8724806b)) (q (w 0x1540f1863f0449 0x1bca026c0c700ae 0x7040bf84f10646 0xb5434a887911fa) (w 0x78c2cb85a1006e 0x1c4c24c85f30b52 0xa1414080c7074e 0x154c34083030cba)))))) (q (q (q (q (q (w 0x27c0f9864b086e 0x25342b14059814e 0x134072405d84c2 0x10dc063849900b2) (w 0x16742f085a90b6e 0x7cc34085f500ba 0xa0414282010aa6 0xd411f87210cba)) (q (w 0xb412081c90476 0x1e8a01ac157001a 0x18cc3b8404d801a 0x72411d853b012a) (w 0x1e2c026802d0482 0xd4006804b001a 0xb6212828c801b 0xd638a828709ad))) (q (q (w 0x12e392800d0ae1 0x5c2026c1690735 0x1ffa02cc4970bba 0x2ec152408f8a7a) (w 0x15c05380e4812b 0xb14090817881b7 0x2ac13541218cd6 0x19409087da825b)) (q (w 0x1c9a090c13f0c5a 0xa82025c04b098e 0x5d415041538a72 0x576105824482af) (w 0x5a04bc20b012d 0x82c13f40178416 0x1be105806e82c3 0xe0a05bc20b016d)))) (q (q (q (w 0x343b641658416 0x16c23d41678ee6 0x1074216801082db 0x126024822682eb) (w 0xf1c1bd85370099 0x5e6257879e809b 0x1f0c12b811d0761 0xefc0b3411d8fd6)) (q (w 0x2be02380ae82f7 0x6bc352867d0df5 0x20ac40483768303 0x98c20485788327) (w 0x2342768746832b 0x1c8c1c5806c811b 0x1f0c21b80c70966 0x166a036c0a70fd6))) (q (q (w 0x20420cbc0e302fe 0x1c920d0c7c30fd6 0x2024135404b8096 0x96411b41a58b82) (w 0x524110808d025e 0x7b40f8832a8353 0x9f43e2822702fe 0x6e407187c90b6e)) (q (w 0x13a42ad8009035f 0x6a4198857305f6 0x113c1a18341011a 0x4bc29982010442) (w 0x162c21185a30292 0x13a42ad81ae8363 0x162c198857305f6 0x2429984230402))))) (q (q (q (q (w 0x21440cb81ec835f 0x2340d78293053a 0x52409782010442 0x2dc1de408d8012) (w 0xccc046807b032f 0x6c42398339066e 0x108c2d1814f02a2 0x15ca046c09d0b16)) (q (w 0x8d428f837b0352 0x14cc178809d011a 0x2362c584230b46 0xe7c28f82990ae5) (w 0x108c29985a3011a 0x5c117408d8b16 0x162c21181510f02 0x5e04683cd078e))) (q (q (w 0x5a0d4c4530b75 0x5e04683c70a9e 0xf342d1829905f5 0x65a046c4230b16) (w 0x11dc239839f0666 0x113c03d837b078e 0x23435f81250d66 0x108c2998151002e)) (q (w 0x8f402540178b16 0x162c1e5808e80f7 0x111400b80b30d7e 0x12f4025408d8ace) (w 0x72c1c6408f847e 0x4c1de836d0172 0x1904459833307e6 0x2ac1e5844f0292)))) (q (q (q (w 0x2ce11f83ec8027 0x68c21481cf0921 0x165423c80270d8e 0xd8403a81fd0106) (w 0x1a9421485ba804f 0x4bc09881330db2 0x162c01341338436 0x546047849c804f)) (q (w 0x12c09180130dd5 0x162c006877b047e 0x572009c047011a 0x11e04680df0442) (w 0x19bc280819d07bd 0x201c36284a30952 0x4cc37787f3008e 0x113c241854105ae))) (q (q (w 0x1b3c38687970f3e 0x8840a881670026 0x23400b858b08b6 0x12a023c32f0027) (w 0x11c2628123847e 0x9c0ae40138026 0x3aa013c4530292 0xa3c132815d03ee)) (q (w 0x9bc23c84e9036a 0x5c1df404791ba 0x10a402340eb8026 0x131c00940478b16) (w 0xccc34d88ee8267 0x5462278479066e 0x23bc15a82e51139 0x4dc2dc81651056))))))) (q (q (q (q (q (q (w 0x1b5c351805b08f6 0x14c404680eb0026 0x11c0998151004e 0x37c00b858b0442) (w 0x14fc227808d0a8e 0x24153801301d6 0x52415340178026 0x4c4878013002e)) (q (w 0x60c0c5826e802f 0xb5c24181310952 0x24477821b0a82 0x132c2638725121e) (w 0x3ac29f808d0b16 0x11e2009c0170026 0x2a414c863d076a 0xc442738575091a))) (q (q (w 0x120c298858b084e 0x25c1c040178a82 0x5c0084027906a 0x14c42418541004e) (w 0x4c110890f11de 0x11c29f817a808f 0x4943bf40478976 0x15140b0890e811b)) (q (w 0x11c0468567078e 0x11e009858b098e 0x1482046c24308f5 0x15042418027002e) (w 0x8843d784b70f3e 0x4e2988013008e 0x1b8200bc00d0165 0x11c00b87af0026)))) (q (q (q (w 0x1e7c3fb806e8027 0x1ebc3c084b70992 0x4e0238013002e 0x8e2013c2390095) (w 0x8ec19540478026 0x209a009c0470026 0x2fc07040478a3e 0x23e442d40b3826a)) (q (w 0x37e14287c50fd6 0x1592070c0b50241 0x30c11540eb8c6a 0xec11241218176) (w 0x177c090848909aa 0x107a01dc1710bb2 0xea098c2850636 0x19ec29785c10b56))) (q (q (w 0x66201dc2010a92 0x38c1a980570cda 0x4ce2df865101d2 0x15ba09bc1570095) (w 0x18d410a4149801a 0x3ac45841518aca 0x1f8a075c82b0f9e 0x131c3cf415788b2)) (q (w 0x23c315415d896e 0x81c07d408f801a 0x51e0a381a881f7 0x57a057c31f015d) (w 0x42c022415f827e 0x58627b84cc808b 0x12a0b2c14503e9 0x7f4025416783f2))))) (q (q (q (q (w 0x65e118804a82f7 0x12a030c0610095 0x62c025405f80be 0x63e0c7804a8317) (w 0x12a0b9c1730095 0x67c025417782ee 0x66e0cd804a8333 0x2025c1a30095)) (q (w 0x4dc24940018176 0x23c3b2415382a6 0xb4c06d85e4811f 0x74109419d807e) (w 0x125a0cfc0a701ca 0xf62050c0a10bde 0xc2e380f105ce 0x18a001c08b0072))) (q (q (w 0x21740d3846106a2 0x218418584ad0006 0x16bc2fd882f1176 0x33c11585970f82) (w 0x64c2dc80e90072 0xe04580ab0d4e 0x33c08487f50f81 0x16e407480390006)) (q (w 0xe04580ab0326 0x6c106850b0721 0x1a8200dc01d003e 0x4142e6880d100a) (w 0x16e4074801b0006 0x1612001c0ab0326 0x5c40eb82bf0876 0x203440281db10b6)))) (q (q (q (w 0x172c2e687c50fd6 0x161200dc2850156 0xc2c096885d09fa 0xc2c1f4401d9176) (w 0x167c3d7834f0cb6 0x165c24b8555050a 0x202434b801c803f 0x7a00ec6010a5e)) (q (w 0x740ed81230b6a 0x97c2d48285014a 0x75c2c2401d84b6 0x18bc29787eb10b6) (w 0xbac1ee812d0c6e 0x7408180f105da 0xa142e280ab0036 0x6e12d825f0b52))) (q (q (w 0x2174031807f08c1 0xc14234401d8b62 0x17443268103003a 0x92c1c686371012) (w 0x2ac074801b0a0e 0x161200dc5c504be 0xaf428381d710ba 0x22ec430885b02aa)) (q (w 0x20243e287eb0426 0x6c2dc85b71056 0x4842d485d9050a 0x2ec06182010cda) (w 0x6e12f825b0156 0x762ac827708c5 0x2fc09c801b0005 0x6e03981288007)))))) (q (q (q (q (q (w 0x148a00fc37b0365 0x18e40e8039832e 0x3f415880d50a45 0x9a4292837f10aa) (w 0x44408c83a304b2 0x1b5c0a78063013a 0x58c0bb84650c8e 0x123424981530642)) (q (w 0x1af409284830f62 0x131c265877f0f3a 0xb0c00f82f30976 0x14dc0ad83cf0842) (w 0x1d54167888880c7 0x74c0c880a90bca 0x93c39881e9006e 0x53c08c82e3011e))) (q (q (w 0x1464292836d06fe 0x29c04f83a30db2 0x56c178809d0146 0x1d8c210801f0f02) (w 0xc8424c83cf0d7e 0x4dc0bb848d09ce 0xb0c29b84830926 0x18c17987af0992)) (q (w 0x5ec043407f879a 0x39409780530486 0x84c2fd85bf01c6 0x1d5403f8201018e) (w 0x108400f8781032e 0xc8418883cf0d7e 0x1324249813702c6 0x120c24684e70f5e)))) (q (q (q (w 0x18c1e682c30a6e 0x18e1e68063045e 0x10604380410105 0x54203fc45109f5) (w 0x137429b8483124e 0x154c3a185630f2e 0x19a424281588107 0xc74017836d059a)) (q (w 0x97408c87590b52 0xb0c1ce402f84b2 0x5dc318408b885a 0x61404740a58906) (w 0x49c09580f301ea 0x94011881c817f 0x33e12e82028047 0x74206ac05f1125))) (q (q (w 0x3c60b9806702ce 0x13a407ec173091d 0x1c400841038a62 0x106020808500d2) (w 0x1041b183610021 0x1c627480f08083 0xebc0e8831506c9 0x142042c067010e)) (q (w 0xb740c7805f01ae 0x3c606b82d880a3 0x17e02f80610c45 0x44311806901a9) (w 0x52c04840e181c2 0x12042f382e0820b 0x4a6028815e8213 0x19aa096c66d0911))))) (q (q (q (q (w 0x5a412a40b5816a 0x1d8406f8266825f 0x11742008507099e 0x8c3648393071e) (w 0x1fac33988090b82 0x8640dd80ab0ce2 0x8042a4867b0b56 0x12ec01d40238612)) (q (w 0xfd401184c30e26 0x24ea011c03901fe 0x207448682b502c6 0x100c05683e50726) (w 0x23bc48781830906 0x19cc404867b0b56 0xefc01c80230a92 0x84414182128047))) (q (q (w 0x2b622b86528077 0x212038c27b00e1 0x3cc02f86230062 0x4fc086811501aa) (w 0x19c0b3827b035a 0x19404740318012 0x17c0a683af0082 0x21c03480108083)) (q (w 0x17c0a689530082 0x4ac1db83468083 0x7740ef836908ae 0x139c15186670022) (w 0x8140a08575051e 0x460048277003a 0x195414285ab0075 0x7610084670ffa)))) (q (q (q (w 0x22c406782610cb1 0x21e00b82b880cf 0x3560a0828f0545 0x7206ec0dd0ddd) (w 0x19ac311413789e6 0x213c17c413f89d6 0x10cc21a843b01e2 0xdec1c487630f4e)) (q (w 0x90c028879e81e3 0xd6c3d3888f026e 0x19bc36580e0826f 0x14cc038817b00be) (w 0x38600483590282 0x9c412a80ad11a9 0xfcc078888f013a 0x4ec121835b06f6))) (q (q (w 0x19fc05f40f18d4a 0x15dc0f384e70cde 0x35c07080f10a2a 0xd64123813f000a) (w 0x14cc2af83f30282 0x243d7827701fe 0xd6c0cb875501ba 0x1f6a05fc78d0f5e)) (q (w 0x35e27586231246 0xb0205fc0bf0771 0x85c1748025804a 0x74c2de85550bf2) (w 0x3ec2cc81b901d2 0x185431182cf0112 0x216442e88d5078a 0x4e41bd83890866)))))))) (q (q (q (q (q (q (q (w 0x22600485410146 0x188c03980fb0371 0x5ec02886cb0122 0x223c0298243028a) (w 0x1d6c081866f0112 0x17ec13880a50906 0x4e43b187a70266 0x1ebc1ad84850146)) (q (w 0x65c3aa80090f1a 0x1e3405f86d9080e 0x3760cb87548113 0x1e3404486ef0166) (w 0xee405f86d90146 0x21e00b86bf010e 0x640ff827902e1 0x216418684a70bba))) (q (q (w 0x241ff84330876 0x19541f884a68113 0x22400e846709ea 0x1d8c3d384b70f3e) (w 0x121420180ab0abe 0x1ebc1ad86210dde 0x148402584fe8113 0x1cc0f68501020a)) (q (w 0x1c4337817b0316 0xca025c0090906 0x12c08684b10336 0x1a940ae85410906) (w 0xfcc1eb80890276 0x1bbc1ac85310f5e 0x100c36c86bf0c42 0x5c3c680870ee6)))) (q (q (q (w 0xee400b80dd0012 0x5c3d784c9002e 0x91c08581268067 0x4fc3ad804b81e6) (w 0x150446a8141014a 0xee4038c00906f6 0x1ebc1f984b70f3e 0x10043b9843d0dde)) (q (w 0x21e21984090db2 0x8b435481070f6d 0x193432587cf0fd6 0x13ac09740898aa6) (w 0x1c4028845708aa 0x10043b983f304e2 0x152c37784090db2 0xfdc04488710d4a))) (q (q (w 0x1ebc3d38763080a 0x7b43f5869880e3 0x1d0c039818b0d02 0x57c12c87310216) (w 0x5e4004817b00a2 0x21c435280710f2e 0xfcc2a586ef0112 0xfdc20287630f4e)) (q (w 0x102436c84010ee6 0x1ecc04380dd0f5e 0x504068804a80e3 0xae4038404b8012) (w 0x5c3c686bf0066 0x23540528622802f 0x229a019c37b0a82 0x1c611b87c904c2))))) (q (q (q (q (w 0x592043c66d01cd 0x504308806500c2 0x11408840bf8012 0x50405880f3048e) (w 0x52c11140458012 0x150446a40b184e6 0x94053821281a3 0x4c25c40258582)) (q (w 0x112c227804c81c3 0x24c05b839e809b 0x15040528537009a 0xdec1e382710772) (w 0xfcc36c840f0ee6 0x1ebc00b80e10f66 0x20dc1bc85508127 0x15043cf80350dde))) (q (q (w 0xb0c3aa88d11156 0xe7c00f80d309d6 0xdec3d78537016a 0x11d41dc801f878e) (w 0x53c07087b307e6 0x164406e4035878e 0xd421984510dde 0x5c201ac0e10f66)) (q (w 0x16c02440b58bb6 0x175c0bf8071027a 0x24e417784a90cda 0xfec055832305ae) (w 0x1262a082010816 0xbc416b87a912c1 0x1f2038c4830a82 0x23c079807f0162)))) (q (q (q (w 0x1c603880a905ba 0x20ac34b826d00cd 0xa1c22486010a5e 0x19e2a985910e2a) (w 0x1043e982df11cd 0xa7c015812b01ee 0x11e41db829b052e 0x14003814f08ea)) (q (w 0xd9c00583ea800b 0x59408a400785ee 0x254c032806101ee 0x240bb814f000e) (w 0x116c02480a9000a 0x3fc3d987630f4e 0x120c2a080350ee6 0xfcc07086ef02ba))) (q (q (w 0x1c2002c0190f5e 0x65c3aa80050eb6 0x1bbc0ae85410906 0x53c3d780e107e6) (w 0x5c35f8093006a 0x19c06e40058012 0x1d8c3d38005000f 0x102c1fd80ab0f5e)) (q (w 0x1afc04980350ee6 0xee400b80e10f66 0x114400386ee800b 0x1dcc05583fb0816) (w 0x3843d987af006a 0x24c00287a70ec6 0x11d2002c0170d7e 0x1a3a003c3c7003e)))))) (q (q (q (q (q (w 0x1324002400b89ee 0x5e09180058f5e 0x159c00b81490009 0x19542e0808c800b) (w 0x1bbc0a286a506be 0x5e05180050166 0x15f42e0800301c5 0x5c3d740038caa)) (q (w 0x24200bc6bf0db2 0x3ec36581b900e6 0x29408186230cde 0xee4004817b0906) (w 0x1a9402980b900a2 0x17040b680e901c6 0x2cc43786ef0caa 0x28c09c80050ee6))) (q (q (w 0x1afc36c80170f5e 0x4e400140178f1a 0xe9c00b886f0146 0x1ebc3b187a7000a) (w 0x1afc3c686d90272 0x654326886e8007 0x1ebc00280030f66 0x1b64051878d0272)) (q (w 0xe11780dd0d7e 0x4dc04e812f0771 0x35c46a843308ae 0x1bbc0a08359048e) (w 0x21bc32a852f0e2a 0x157c07f87af000a 0x10bc299837b04ee 0x4a435240178a82)))) (q (q (q (w 0x5c09a813b0dde 0x10bc13b87af045e 0x25200bc0dd0f1a 0x205c26d84350876) (w 0x804055801d030e 0x19403083e2803f 0x1d4095875b006b 0x202024c17b0282)) (q (w 0x46408a875b0052 0x14840848069077a 0xa60bd81410092 0x195c22f85070bed) (w 0xc433780290866 0xd6400f813b0d4a 0x1431084f30dde 0x9dc2af80ff0f4e))) (q (q (w 0x1e7c00b87730156 0x243c687af06b6 0x1afc001801707ae 0x202406c84d0803f) (w 0x10ec06181210b56 0x136c32a864d0afa 0x760558469003a 0x18444183d7106d)) (q (w 0x12433781810766 0x4ec352817b00ea 0x5041ad8457003a 0x1431084f30dde) (w 0x3fc3d787630f4e 0x1e3400b87730abe 0x10c4419879f0d7e 0x7e0048003003e))))) (q (q (q (q (w 0x193427a82b70349 0x21bc00e88170caa 0x3d44b8401d8156 0x1240158061020a) (w 0x19bc0bd8141061a 0xec3de40298012 0x192c06f85ab0fd6 0x195c22f85070caa)) (q (w 0xc4014402b8402 0xf5c00e813b0d4a 0x10cc00f82770ec6 0x1884377835b0056) (w 0x5c3b980ab0f5e 0xc07f855f0d7e 0xa600287a70f1a 0x4ec352817b0069))) (q (q (w 0xa400e830d1066 0xd6c015843307ae 0x1e9c00286210dde 0x157c07f87af0ec6) (w 0x5c3b980ab0f1a 0x2400f86bf0006 0x2054043401781ba 0x37c00085a90b32)) (q (w 0x192c12e82610b82 0xd6c43787d10caa 0x11431140018aa6 0x60200ec0bf0eb6) (w 0xf14337875b00c2 0x19fc16b80750092 0x14400e842d02ea 0xdec2a081410d4a)))) (q (q (q (w 0x4ec000401d8012 0x1d8c3d38005003a 0x1afc2a586ef0f5e 0x1e9c000401d8932) (w 0x66404240018ec6 0x1e5c24181730962 0x35433787af097e 0x4ec352817b0546)) (q (w 0x1dcc28282590002 0x8bc24c8541003a 0x152c2c786ef0282 0x5c3d98003000a) (w 0x2435f878d0f5e 0x20a4458400181ba 0x97413085a88007 0x1ebc2648000802f))) (q (q (w 0x154c00180dc8003 0x98c35f80a3000a 0x1b6400080e10f66 0xee40268006803b) (w 0x53c07087b30d7e 0x1e00e8001084a 0xe4c00b82bb0169 0x16dc415880901be)) (q (w 0x154c05580030b72 0xe4c15d80a0803f 0x17ec06f882f0be2 0x1772014c0ab0bea) (w 0x38c0b8813d0baa 0xae10080ab033e 0x18bc09e80df12dd 0xaec02b839301d2))))))) (q (q (q (q (q (q (w 0xa401580bb00b2 0x1862015c0ab0832 0x222c15d8513111a 0x2ec2a0848300b2) (w 0x16c072815d0172 0x46c228802b06ba 0x22740b1879708b6 0x12fc00f84190052)) (q (w 0x2ac001825d04c2 0x407087b30aa6 0x1afc00287a70ec6 0x3c30040298ee6) (w 0x1bbc2c887150892 0x1e9c00f84190052 0x3843d984bf0156 0x1435f87730002))) (q (q (w 0x7407f87af01ba 0x6e2000c2b9000e 0x2433740058012 0x3e0048730800f) (w 0xc3200ec0090409 0x1fdc00040098012 0x52409180018572 0xdfc04140018002)) (q (w 0x41434085f500be 0x7b427885010342 0x964007818b00e6 0x504352817b0546) (w 0x224377827d10e2 0x8042a580c70982 0x10dc22d87a70ec6 0x12dc3cf80af0ee6)))) (q (q (q (w 0x3743d780010f02 0xfdc20284090db2 0x1e7c03787b30b1e 0x1ebc22d84b707aa) (w 0x7e35f80010f02 0x17d4271832d114d 0x104410f8043064e 0x8042a980a307fa)) (q (w 0x7ac2f3809a8053 0xb8c05486b50a06 0x3c123402b83de 0x63c0c586d90eca) (w 0x1a94121836b0a3a 0x1ecc0a383370666 0xa2018c0a501c2 0xde40b4402984c6))) (q (q (w 0x11e401580310a2a 0x13a018c4830002 0x6c3df4035812e 0x44c0888007001e) (w 0x245c07e4007821e 0x1e41a38501000a 0x3dc311852105b6 0x11c400380f301ea)) (q (w 0x15ec1cc83950062 0x29429b80630fde 0xee4002c0e10906 0x8041f983d304e2) (w 0xa436c80cb0dde 0x7c3c680e10f66 0x43c086bf0f5e 0xdaa003c7630f4e))))) (q (q (q (q (w 0xbdc1b382290666 0x3e24182f50622 0x47404585b707f1 0x3c23a84330af6) (w 0x32c37780c70486 0x185c29b802d0c46 0xde428a802a801f 0x10422683a906fa)) (q (w 0x188c0c7800f02f6 0x185c138802d0906 0x32c37783f30a6e 0x3843d980290db2) (w 0x43c087af0f1a 0xf0a007c7630f4e 0x1a542fd805d0016 0xa1414085110d16))) (q (q (w 0x1dcc20680ab0816 0x1ebc3d38763001e 0x1e3407087b30aa6 0x43c080c70402) (w 0x32c3f980070772 0x7c35f80010f02 0x1e3d784c901ba 0x2e3d9806f04e1)) (q (w 0x3e48d86031031 0x43c0800b0f5d 0x33c06082888017 0x208c05380db1162) (w 0x16cc30781d90f6e 0x4f41ae82e88037 0x940ce8599007a 0x89c0648225043e)))) (q (q (q (w 0x804063891b050a 0x111c26481970eaa 0x16ac2e0852f0036 0x186c3f587c30d1a) (w 0x17f430a85e30d0e 0x1e9c3b185b30ba6 0x1e043d78681065a 0x1afc19783890002)) (q (w 0x15943458651036e 0x1ebc003800b0aa6 0x1a4200dc0010f02 0xa04053809f037a) (w 0xc48d828510aa 0xad43aa830f0402 0x1d8c26487ef032e 0x157c00087810f4e))) (q (q (w 0x1a342d5852f0d12 0x138417e85530aca 0x1e5c24187af06aa 0x1d54063811c8007) (w 0xa00fc781032e 0x6c25f87970a6e 0x1c00586bf0f3e 0x2ac3f340038f5e)) (q (w 0x1a1c40680030ee6 0x1afc00087810aca 0xe0058553000e 0x244c45384f7001d) (w 0x3e130825d0886 0x5c0f1884d0d51 0x229c14280db09ea 0x3c00f81570b6e)))))) (q (q (q (q (q (w 0x13240cb8755018e 0x1ebc3c087a70ec6 0x984000879f0aa6 0x3e001800b0d7e) (w 0xbc3eb803709d5 0x37c11386ef000a 0x1d542238201018e 0x1e9c0cb801f0fde)) (q (w 0x154c2af80010f02 0x10940a7826104ba 0x1e7c24182630db2 0x1a0417e84c90a6e) (w 0x6dc3c6868d0a5e 0x13842b0868b0ca2 0x43c087af0aa6 0xee400580070d7e))) (q (q (w 0x65a002c003001e 0x143c007c7550992 0x17b43178161065a 0x1dcc055836f0fce) (w 0x1d8c001825d000a 0x1c00087810d7e 0xe00585530f5e 0x13e4076816b0c8d)) (q (w 0xa2417f860d0b86 0x76412480c7018a 0x4041ed80bd0f6e 0x16ac3e187eb0bd6) (w 0x1e9c3b1868d0d02 0x1e041ba843f0aa6 0x24a400b40058002 0x55c08082850c76)))) (q (q (q (w 0x10fc2a98201018e 0x137c2b2800f06ea 0x1c35f87a7000a 0xc00585530f5e) (w 0x1ebc25b80010f02 0x63d784c90fee 0xe27384e900d5 0x342b781230001)) (q (w 0x14dc00840018002 0x23bc0004005885e 0x4bc07c813e800f 0x12a416b82dd076a) (w 0x1c2a084830316 0x40c1842f003a 0x50408783ee8017 0x1bc401a8493091e))) (q (q (w 0x1e840c685410906 0x429b800b0db6 0x1b4a005c37b0442 0x1b9a006c79902fa) (w 0x1e3c3688715000a 0x14bc051800d0016 0x27400085490cf6 0x8442a383d50d86)) (q (w 0x16ac42a81630402 0x1600085490cf6 0x24341bd88270305 0x11c14a400b813a) (w 0x3604e86cd0f06 0x2e00080a30015 0x14dc1458099073d 0x1ae435b86c10906))))) (q (q (q (q (w 0x14006837b0016 0x19ec2d58211013a 0x1600082010a92 0x45c089814b0005) (w 0x123c2b58527012e 0x19ac00385410906 0x8840c18277085e 0x151c2c78533013a)) (q (w 0xe051837b0002 0x2e05682470065 0x1b0c0008003121d 0x21540b182010422) (w 0x42a4867b0b56 0x5040c780768007 0x209c37286250a32 0x63405284830daa))) (q (q (w 0x1ddc3bd82750d9a 0x163c00183d50d66 0x16ac108809d0a8e 0x410085490cf6) (w 0x360c180008007 0xb0c19088e1022d 0xd4249848f072e 0x14dc1bd85410906)) (q (w 0x58c110800d000e 0x804108809d10aa 0xd242a383d50abe 0x42a4867b0b56) (w 0x2007c001121e 0x120c14540118d86 0x429a837b000e 0x125400684ab02d2)))) (q (q (q (w 0x27433987cf0a6e 0x3c1a482010422 0x16ac42a81630022 0x1400085490cf6) (w 0xe000890f0006 0xe7c3d889250f1d 0x3340f2836d01d6 0x89c0ea85e5007e)) (q (w 0x494063891b07aa 0x121429b8003074e 0x14bc33987130a8e 0x19e432886710f86) (w 0x27c04e88550042 0x152433d85ab0422 0x2001c0010402 0x43618003121e))) (q (q (w 0x1b5c09c81328007 0xcc00483970096 0x2942418493015a 0x23bc15387a30efe) (w 0x8041098163098e 0x19ec2d586790e26 0x40c685370a92 0x954314800a800b)) (q (w 0x1dfc47986ed0dae 0x131c051809d0f3a 0x40c68259000a 0x1e000890d000b) (w 0x1524338806d01dd 0x9f40e2400b8002 0x124c42d831909de 0xdec2a08035091e))))))))) (q (q (q (q (q (w 0x1dfc24186290fae 0x23bc15381830f46 0x10641098163098e 0x170429782010442) (w 0xd24005818d0a6e 0x37c0df867b0b56 0x42a486710aa6 0x6241a58384801b)) (q (w 0x1994089862707e6 0xdec2a0803502b2 0x18a42d481ab0be6 0x60c3d1877f0906) (w 0x27c26388ef054e 0x163c06f800d013a 0xd240df855304ba 0x6340058007000a))) (q (q (w 0x80411085470a6e 0x1fac33d85ab0ce6 0x152433c86510ce2 0x243c12c83890002) (w 0x1600081fb0002 0x1c4c2d487d70259 0x42618004800f 0xe00080030d86)) (q (w 0x7ec00180230001 0xe400084bb0002 0xe00084cb0002 0x2002c3e10029) (w 0x11043a9400b898e 0x2c00187b10026 0x16ac1a48486801b 0x3e00085490cf6)))) (q (q (q (w 0xdb407980d10c45 0x2e4313827d024e 0x36c0b782b310b6 0x17cc3eb84510032) (w 0x106406f86ed000e 0x1e743d182010e2a 0x170429786710ce6 0x42a4867b0b56)) (q (w 0x4601c8000800f 0x19ec2d580cf000d 0x3c36b814f0aa6 0x42a48011037e) (w 0x190c0028008800f 0xf1c1bd84250286 0x1c04e80ab0ee2 0x4438a86ed08a2))) (q (q (w 0x1e7400786d7029e 0x42a4867b0a5e 0x160058003001a 0x1600284cb0001) (w 0x1e00080ef0071 0xc1c09e835705d1 0x4c414089130baa 0x15401e811f00ba)) (q (w 0x6742f283b103ca 0x31c48d848903aa 0x1e8c3af845b0402 0x170429781250f62) (w 0x19cc3e7867b0b56 0x19e430f86710f86 0x27c05380010a92 0xc24380070146))))) (q (w 0x132c00580050efe 0x1b0c00084bb0002 0x4265807b0002 0x132c001c0270003) (w 0x1415c8002800b 0x10476 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h96 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2542728 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),Z2341,Z3574⟩,⟨Z400,(R u63 Z1566 63),Z2511,Z3873⟩,⟨Z674,(R u37 Z1907 37),Z2851,Z4000⟩,⟨Z941,(R u121 Z2102 121),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4130⟩⟩,⟨⟨(R u1 Z43 1),Z1341,Z2366,Z3665⟩,⟨Z463,(R u96 (R u92 Z1651 92) 96),Z2636,Z3911⟩,⟨Z761,(R u101 Z1941 101),(R u121 Z2942 121),Z4028⟩,⟨(R u92 Z1026 92),Z2167,Z3328,Z4152⟩⟩,⟨⟨(R u65 Z115 65),(R u96 (R u92 Z1439 92) 96),Z2395,Z3724⟩,⟨Z519,Z1737,(R u52 Z2660 52),Z3938⟩,⟨(R u96 Z806 96),(R u101 Z1998 101),(R u121 Z3039 121),Z4048⟩,⟨(R u21 Z1085 21),Z2220,Z3439,(R u21 Z1085 21)⟩⟩,⟨⟨Z179,Z1518,(R Z2457 u44 44),Z3821⟩,⟨Z570,(R Z1814 u100 100),Z2767,Z3965⟩,⟨(R u85 (R u65 Z875 65) 85),Z2046,(R (R Z3179 u58 58) u64 64),(R Z4096 u120 120)⟩,⟨(R u85 Z1166 85),Z2299,Z3500,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1282,Z2345,Z3598⟩,⟨Z406,(R Z1574 u32 32),(R u52 Z2554 52),Z3877⟩,⟨Z697,(R u37 Z1911 37),(R u57 Z2925 57),(R Z4010 u120 120)⟩,⟨Z959,Z2117,(R u96 Z3303 96),Z4136⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1366 u28 28) u59 59),Z2371,Z3675⟩,⟨Z474,(R u37 (R u1 Z1677 1) 37),(R Z2644 u116 116),Z3922⟩,⟨Z774,(R u37 Z1969 37),(R u121 Z2973 121),Z4032⟩,⟨(R u21 Z1050 21),Z2188,Z3337,Z4157⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1461 21),(R u63 Z2402 63),Z3756⟩,⟨Z528,Z1758,(R u52 (R u36 Z2666 36) 52),Z3944⟩,⟨(R u96 Z813 96),Z2011,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4056⟩,⟨(R u85 Z1108 85),Z2252,Z3447,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R u96 Z1529 96),(R (R Z2461 u44 44) u64 64),Z3833⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u36 Z1840 36) u44 44),Z2797,Z3973⟩,⟨Z898,(R (R Z2062 u100 100) u120 120),(R (R Z3184 u58 58) u64 64),Z4115⟩,⟨(R u85 Z1170 85),(R u101 Z2316 101),Z3517,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1311 u28 28) u58 58),Z2349,Z3613⟩,⟨(R u65 Z440 65),Z1596,(R Z2590 u116 116),Z3881⟩,⟨Z719,(R u101 Z1932 101),(R u121 Z2932 121),Z4018⟩,⟨Z982,(R Z2142 u58 58),Z3317,Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u92 Z1425 92) 96),Z2375,Z3708⟩,⟨Z492,(R u101 (R u65 Z1703 65) 101),(R u52 (R u36 Z2650 36) 52),Z3929⟩,⟨Z778,Z1983,(R u121 Z2977 121),Z4040⟩,⟨(R u85 Z1064 85),(R (R Z2195 u44 44) u59 59),Z3375,(R Z4163 u120 120)⟩⟩,⟨⟨Z139,(R u85 Z1484 85),Z2415,Z3762⟩,⟨Z551,(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z3952⟩,⟨(R u96 Z822 96),Z2020,Z3105,Z4060⟩,⟨Z1128,(R Z2271 u100 100),Z3458,Z1128⟩⟩,⟨⟨Z333,(R u96 Z1539 96),Z2478,Z3858⟩,⟨(R Z644 u5 5),(R u101 Z1889 101),Z2806,Z3979⟩,⟨Z906,(R u57 Z2070 57),Z3206,(R Z4120 u120 120)⟩,⟨(R u96 Z1213 96),Z2325,Z3524,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1316 92),Z2359,Z3653⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1644 92) 96),Z2594,Z3900⟩,⟨Z723,(R u101 Z1936 101),(R u121 Z2937 121),Z4024⟩,⟨(R Z1010 u28 28),Z2158,Z3322,Z4146⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1431 92) 96),Z2389,Z3716⟩,⟨Z512,(R u36 Z1726 36),(R u52 Z2654 52),Z3933⟩,⟨Z790,(R u101 Z1988 101),(R u121 Z2981 121),Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2211,Z3433,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z158,Z1500,(R Z2429 u127 127),Z3769⟩,⟨Z558,Z1809,(R u101 (R u85 Z2745 85) 101),Z3958⟩,⟨(R u21 (R u1 Z849 1) 21),Z2025,(R u121 Z3137 121),Z4082⟩,⟨(R u21 Z1144 21),(R u37 Z2285 37),Z3488,(R u21 Z1144 21)⟩⟩,⟨⟨Z344,Z1543,Z2485,Z3863⟩,⟨Z651,(R u101 Z1896 101),(R u63 Z2823 63),Z3986⟩,⟨Z929,Z2086,Z3210,Z4125⟩,⟨Z1220,Z2333,Z3566,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2342,Z3575⟩,⟨Z403,Z1570,(R u121 Z2516 121),Z3874⟩,⟨Z693,(R u37 Z1908 37),(R (R Z2856 u120 120) u127 127),Z4004⟩,⟨Z944,(R u121 Z2106 121),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4131⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1363 u28 28) u59 59),Z2367,Z3666⟩,⟨Z471,(R u96 Z1656 96),(R Z2641 u116 116),(R Z3914 u120 120)⟩,⟨Z771,Z1958,(R u121 Z2943 121),Z4029⟩,⟨(R u92 Z1029 92),Z2168,Z3331,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1440 92),(R u63 Z2399 63),Z3733⟩,⟨Z520,Z1755,(R u52 (R u36 Z2661 36) 52),Z3940⟩,⟨Z807,(R u101 Z1999 101),(R u121 Z3040 121),Z4052⟩,⟨(R u21 Z1086 21),Z2221,Z3443,(R u21 Z1086 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1519,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1822 36),Z2768,Z3970⟩,⟨Z883,Z2052,(R (R Z3180 u58 58) u64 64),Z4097⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3501,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,Z2346,Z3602⟩,⟨(R u1 Z417 1),(R u96 Z1582 96),(R u52 Z2557 52),Z3878⟩,⟨Z705,(R u37 Z1912 37),(R u57 Z2928 57),Z4011⟩,⟨Z969,(R (R Z2138 u44 44) u58 58),(R u96 Z3306 96),(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1369 92),Z2372,Z3680⟩,⟨Z475,(R u37 (R u1 Z1678 1) 37),(R Z2645 u116 116),Z3923⟩,⟨Z775,(R u37 Z1970 37),(R u121 Z2974 121),Z4034⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2191 u44 44) u59 59),Z3339,Z4158⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1467 21),Z2409,Z3758⟩,⟨Z531,(R Z1760 u100 100),(R u52 (R u36 Z2667 36) 52),Z3945⟩,⟨(R u96 Z817 96),(R u36 Z2016 36),(R u92 Z3091 92),Z4057⟩,⟨(R u85 Z1109 85),Z2255,Z3451,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1530 96),Z2462,Z3835⟩,⟨Z618,(R u37 Z1875 37),Z2799,Z3974⟩,⟨Z900,(R (R Z2063 u100 100) u120 120),Z3186,Z4116⟩,⟨(R u85 Z1171 85),(R u101 Z2317 101),Z3519,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1312 u28 28) u58 58),Z2354,Z3620⟩,⟨(R u65 Z443 65),(R u96 Z1635 96),(R Z2591 u116 116),Z3883⟩,⟨Z720,(R u101 Z1933 101),(R u121 Z2933 121),Z4020⟩,⟨Z983,(R (R Z2143 u44 44) u58 58),Z3318,Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1427 92) 96),Z2382,Z3710⟩,⟨Z502,(R u101 (R u65 Z1704 65) 101),(R u52 Z2651 52),Z3930⟩,⟨Z782,(R u101 Z1985 101),(R u121 Z2978 121),Z4041⟩,⟨(R u85 Z1065 85),Z2198,Z3408,Z4165⟩⟩,⟨⟨Z141,(R u85 Z1490 85),Z2417,Z3763⟩,⟨Z554,(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z3953⟩,⟨(R u96 Z823 96),(R u36 Z2022 36),(R u63 (R u57 Z3106 57) 63),(R Z4061 u120 120)⟩,⟨Z1129,(R Z2273 u100 100),Z3472,Z1129⟩⟩,⟨⟨Z334,(R u96 Z1540 96),Z2482,Z3859⟩,⟨Z645,(R u101 Z1891 101),(R u63 Z2811 63),Z3981⟩,⟨Z922,(R u57 Z2074 57),Z3207,Z4121⟩,⟨Z1214,Z2329,Z3525,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z1325 92),Z2361,Z3654⟩,⟨Z455,(R u96 (R u92 Z1645 92) 96),(R u52 Z2598 52),Z3901⟩,⟨Z724,(R u101 Z1937 101),(R u121 Z2938 121),Z4025⟩,⟨(R u92 Z1017 92),Z2164,Z3323,Z4149⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1433 92) 96),(R u63 Z2390 63),Z3718⟩,⟨Z515,(R u36 Z1727 36),(R u52 (R u36 Z2655 36) 52),Z3934⟩,⟨Z795,(R u101 Z1995 101),(R u121 Z3027 121),Z4045⟩,⟨(R u21 Z1081 21),Z2217,Z3434,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1506,Z2435,Z3773⟩,⟨Z559,Z1810,(R u101 (R u85 Z2746 85) 101),Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2028 36),(R u121 Z3138 121),Z4084⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3491,(R u85 Z1156 85)⟩⟩,⟨⟨Z346,Z1546,Z2486,Z3864⟩,⟨Z656,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63),Z3992⟩,⟨Z930,(R u121 Z2093 121),(R u63 Z3227 63),Z4126⟩,⟨(R u96 Z1222 96),Z2335,Z3569,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),Z2343,Z3578⟩,⟨Z404,(R u63 Z1571 63),Z2541,Z3875⟩,⟨Z694,(R u37 Z1909 37),Z2862,Z4008⟩,⟨Z945,(R u121 Z2109 121),(R u63 (R Z3237 u59 59) 63),Z4133⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1364 u28 28) u59 59),Z2368,Z3668⟩,⟨Z472,(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z3915⟩,⟨Z772,(R u37 Z1960 37),(R u121 Z2944 121),(R Z4030 u120 120)⟩,⟨(R Z1038 u116 116),Z2169,Z3333,(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1444 92),Z2400,Z3737⟩,⟨Z521,Z1756,(R u52 (R u36 Z2663 36) 52),Z3942⟩,⟨(R u96 Z811 96),(R u101 Z2000 101),(R u121 Z3041 121),Z4054⟩,⟨(R u85 Z1106 85),Z2222,Z3445,(R u85 Z1106 85)⟩⟩,⟨⟨Z284,(R Z1521 u32 32),(R Z2459 u64 64),Z3825⟩,⟨(R (R Z589 u28 28) u44 44),(R u52 (R u36 Z1828 36) 52),Z2770,Z3971⟩,⟨Z894,(R (R Z2058 u100 100) u120 120),(R (R Z3181 u58 58) u64 64),Z4098⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3505,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1309 u28 28),Z2347,Z3608⟩,⟨Z429,(R u96 Z1585 96),(R Z2588 u116 116),Z3879⟩,⟨Z706,(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4012⟩,⟨Z971,(R (R Z2140 u44 44) u58 58),(R u96 Z3309 96),Z4138⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1375 92),Z2373,Z3703⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),Z2646,Z3924⟩,⟨Z776,(R u37 Z1971 37),(R u121 Z2975 121),Z4037⟩,⟨(R u85 Z1060 85),(R (R Z2193 u44 44) u59 59),Z3341,Z4159⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1478 85),Z2412,Z3759⟩,⟨Z532,(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z818,(R u36 Z2017 36),(R u92 Z3097 92),Z4058⟩,⟨(R u85 Z1111 85),Z2261,Z3454,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1532,Z2468,Z3840⟩,⟨(R Z639 u5 5),(R u37 Z1879 37),(R Z2802 u120 120),(R Z3977 u120 120)⟩,⟨Z901,Z2064,Z3192,Z4117⟩,⟨Z1180,(R u101 Z2320 101),Z3521,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1313 u58 58),Z2356,Z3635⟩,⟨(R u65 Z446 65),(R u96 (R u92 Z1637 92) 96),Z2592,Z3885⟩,⟨Z721,(R u101 Z1934 101),(R u121 Z2935 121),Z4021⟩,⟨Z989,Z2145,Z3319,(R Z4144 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1428 92),(R u63 Z2385 63),Z3713⟩,⟨Z503,Z1712,(R u52 Z2652 52),Z3931⟩,⟨Z784,(R u101 Z1986 101),(R u121 Z2979 121),Z4042⟩,⟨(R u85 Z1066 85),Z2201,Z3427,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1493 85),Z2421,Z3764⟩,⟨Z555,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2023 36),(R u63 (R u57 Z3117 57) 63),Z4062⟩,⟨(R u21 Z1140 21),(R Z2274 u100 100),Z3473,(R u21 Z1140 21)⟩⟩,⟨⟨Z335,(R u96 Z1541 96),Z2483,Z3860⟩,⟨Z647,(R u101 Z1894 101),(R u63 Z2814 63),Z3982⟩,⟨Z924,(R u57 Z2076 57),Z3208,Z4122⟩,⟨(R u96 Z1216 96),Z2330,Z3563,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1328 92),Z2362,Z3656⟩,⟨Z459,(R u96 Z1646 96),(R u52 Z2604 52),Z3902⟩,⟨Z727,(R u101 Z1938 101),(R u121 Z2939 121),Z4026⟩,⟨(R u92 Z1020 92),Z2165,Z3325,(R Z4150 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1437 92) 96),(R u63 Z2392 63),Z3719⟩,⟨Z516,Z1729,(R u52 (R u36 Z2657 36) 52),(R Z3936 u120 120)⟩,⟨(R Z801 u32 32),(R u101 Z1996 101),(R u121 Z3028 121),(R Z4046 u120 120)⟩,⟨(R u21 Z1082 21),Z2218,Z3436,(R u21 Z1082 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1507,Z2439,Z3774⟩,⟨Z562,Z1811,Z2753,Z3963⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2030 36),(R Z3155 u127 127),Z4090⟩,⟨(R u85 Z1158 85),(R u37 Z2291 37),Z3495,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z2487,Z3866⟩,⟨(R Z670 u69 69),Z1905,(R u63 Z2826 63),Z3996⟩,⟨Z931,(R u121 Z2096 121),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4128⟩,⟨(R u96 Z1225 96),Z2339,Z3570,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),Z2344,Z3579⟩,⟨Z405,(R u63 Z1572 63),Z2551,Z3876⟩,⟨Z696,(R u37 Z1910 37),(R u57 Z2924 57),(R Z4009 u120 120)⟩,⟨Z956,Z2112,Z3302,Z4134⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1365 u28 28) u59 59),Z2369,Z3670⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),(R Z2643 u116 116),Z3918⟩,⟨Z773,(R u37 Z1961 37),(R u121 Z2945 121),Z4031⟩,⟨(R u21 Z1046 21),Z2170,Z3335,Z4156⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),(R u63 Z2401 63),Z3746⟩,⟨Z522,Z1757,(R u52 (R u36 Z2664 36) 52),Z3943⟩,⟨Z812,Z2009,Z3052,Z4055⟩,⟨(R u85 Z1107 85),Z2250,Z3446,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,(R Z1524 u32 32),(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1831 36),Z2796,Z3972⟩,⟨Z897,(R (R Z2060 u100 100) u120 120),(R Z3183 u58 58),Z4114⟩,⟨(R u85 Z1169 85),(R u101 Z2313 101),Z3509,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1310 u28 28) u58 58),Z2348,Z3610⟩,⟨(R u65 Z434 65),(R u96 Z1587 96),(R Z2589 u116 116),Z3880⟩,⟨Z718,Z1931,(R u121 Z2931 121),Z4017⟩,⟨Z972,(R (R Z2141 u44 44) u58 58),(R (R Z3311 u120 120) u127 127),Z4139⟩⟩,⟨⟨(R u65 Z68 65),Z1393,Z2374,Z3707⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),(R u52 Z2648 52),Z3926⟩,⟨Z777,(R u37 Z1974 37),(R u121 Z2976 121),Z4039⟩,⟨(R u85 Z1062 85),(R (R Z2194 u44 44) u59 59),Z3372,(R Z4162 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),Z2413,Z3760⟩,⟨Z538,Z1765,(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨(R u96 Z819 96),Z2019,(R Z3099 u116 116),Z4059⟩,⟨(R u85 Z1112 85),Z2262,Z3456,(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1536,Z2474,Z3854⟩,⟨(R Z642 u5 5),(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120),Z3978⟩,⟨Z903,(R u57 Z2067 57),Z3205,Z4119⟩,⟨Z1182,(R u101 Z2322 101),Z3522,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1314 u28 28) u58 58),Z2358,Z3652⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1639 92) 96),(R Z2593 u116 116),Z3886⟩,⟨Z722,(R u101 Z1935 101),(R u121 Z2936 121),Z4023⟩,⟨Z992,Z2154,Z3321,Z4145⟩⟩,⟨⟨Z88,(R u92 Z1429 92),(R u63 Z2388 63),Z3715⟩,⟨Z506,(R u36 Z1723 36),(R u52 (R u36 Z2653 36) 52),Z3932⟩,⟨Z788,(R u101 Z1987 101),(R u121 Z2980 121),Z4043⟩,⟨(R u85 Z1068 85),Z2205,Z3432,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1496,Z2426,Z3767⟩,⟨Z556,Z1808,(R u101 (R u85 Z2742 85) 101),(R Z3957 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2024 36),(R u63 (R u57 Z3118 57) 63),Z4063⟩,⟨(R u21 Z1142 21),(R Z2275 u100 100),Z3475,(R u21 Z1142 21)⟩⟩,⟨⟨Z343,(R u96 Z1542 96),Z2484,Z3861⟩,⟨Z648,(R u101 Z1895 101),(R u63 Z2815 63),Z3984⟩,⟨Z925,(R u57 Z2080 57),Z3209,Z4124⟩,⟨(R u96 Z1219 96),Z2332,Z3564,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1339,Z2365,Z3658⟩,⟨Z462,(R u96 (R u92 Z1650 92) 96),Z2613,Z3907⟩,⟨Z734,(R u101 Z1939 101),(R u121 Z2940 121),Z4027⟩,⟨(R u92 Z1023 92),Z2166,Z3327,Z4151⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1438 92) 96),(R u63 Z2394 63),Z3722⟩,⟨Z518,Z1732,(R u52 (R u36 Z2659 36) 52),Z3937⟩,⟨Z805,(R u101 Z1997 101),(R u121 Z3029 121),Z4047⟩,⟨(R u21 Z1083 21),Z2219,Z3437,(R u21 Z1083 21)⟩⟩,⟨⟨Z173,Z1517,(R (R Z2456 u44 44) u64 64),Z3818⟩,⟨Z565,(R Z1813 u100 100),Z2764,Z3964⟩,⟨(R u85 (R u65 Z873 65) 85),Z2031,Z3158,(R Z4095 u120 120)⟩,⟨(R u85 Z1159 85),(R u37 Z2296 37),Z3498,(R u85 Z1159 85)⟩⟩,⟨⟨Z366,Z1565,Z2488,Z3868⟩,⟨Z671,(R u37 Z1906 37),Z2829,Z3998⟩,⟨Z936,(R u121 Z2100 121),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4129 u120 120)⟩,⟨Z1235,Z2340,Z3572,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
