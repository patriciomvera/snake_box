import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 12913153249393756520526) (lf 3277151)) (node (lf 95118293049477) (lf 69823216672815) (lf 1117024664621449384) (lf 1597596)) (node (lf 118209782145171) (lf 6241787981) (lf 16711884985) (lf 118209782145171)) (node (lf 1351717) (lf 1531274456545771540) (lf 3227943) (lf 1351717))) (node (node (lf 4630814725) (lf 3288670225) (lf 14967038159) (lf 3539301)) (node (lf 6493974569610265067656) (lf 680003) (lf 1957999) (lf 16644374568)) (node (lf 119309428007049) (lf 6375989319) (lf 140754603065534) (lf 119309428007049)) (node (lf 30239724199943) (lf 122060220711062) (lf 3309875) (lf 30239724199943))) (node (node (lf 11208302727) (lf 1499191) (lf 9445746397716005126304) (lf 3482023)) (node (lf 86321931657363) (lf 6912860231) (lf 140203773452463) (lf 15033983072)) (node (lf 990879889489084556) (lf 1712209) (lf 3293443) (lf 990879889489084556)) (node (lf 1384489) (lf 6376104027) (lf 3211591) (lf 1384489))) (node (node (lf 22541666230281) (lf 136901614297269) (lf 128108608413863) (lf 3383707)) (node (lf 47830433718279) (lf 1477224662940811272) (lf 9445818463007429755056) (lf 2031723)) (node (lf 10805813401) (lf 123709085556881) (lf 3227925) (lf 10805813401)) (node (lf 1433773) (lf 121510733455517) (lf 3178833) (lf 1433773)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 140202833862875) (lf 3440993)) (node (lf 1216014783430647814) (lf 17114325179) (lf 1007723) (lf 15436316774)) (node (lf 118209782145159) (lf 7315628109) (lf 136904835801273) (lf 118209782145159)) (node (lf 99517413531813) (lf 1761367) (lf 3408169) (lf 99517413531813))) (node (node (lf 13221568645) (lf 11216124826914795094032) (lf 53332690051153) (lf 3457383)) (node (lf 7674638256168252833928) (lf 5704884293) (lf 69826572574799) (lf 14228553812)) (node (lf 7969822190145161576584) (lf 7449731087) (lf 141304358969585) (lf 7969822190145161576584)) (node (lf 88859811084653856798556166) (lf 136904298930391) (lf 3506487) (lf 88859811084653856798556166))) (node (node (lf 11208417415) (lf 1396149973036711958) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 86321931657349) (lf 56630687948871) (lf 1974385) (lf 117661971955796)) (node (lf 12819062935) (lf 6510223437) (lf 3416479) (lf 12819062935)) (node (lf 1333091880732508196) (lf 14832853147) (lf 3424585) (lf 1333091880732508196))) (node (node (lf 84122371432583) (lf 101716973658265) (lf 1071984270166769830) (lf 3506559)) (node (lf 10256777044238822162438) (lf 745549) (lf 811091) (lf 10256777044238822162438)) (node (lf 15100813465) (lf 1008921229322190992) (lf 3277079) (lf 15100813465)) (node (lf 15906250925) (lf 1008927827197329612) (lf 3473749) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 15101321431) (lf 3539297)) (node (lf 13892722831) (lf 17114325167) (lf 7584194661) (lf 1474723)) (node (lf 13745439023113) (lf 14027432077) (lf 8523833435) (lf 13745439023113)) (node (lf 8412490009117514285188) (lf 1540278906820018198) (lf 3522857) (lf 8412490009117514285188))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 1585320401457250336) (lf 3309933)) (node (lf 10134659219) (lf 6778560517) (lf 110620845065368920025317422) (lf 15436513382)) (node (lf 12550643867) (lf 16040730831) (lf 141304291852528) (lf 12550643867)) (node (lf 100616656707719) (lf 123709622493337) (lf 3375425) (lf 100616656707719))) (node (node (lf 1122313) (lf 101717107859607) (lf 1603336999258325028) (lf 3219847)) (node (lf 117110136316053) (lf 127007486173319) (lf 1657386792527724592) (lf 16644751446)) (node (lf 999903581619568782) (lf 6510223377) (lf 3547567) (lf 999903581619568782)) (node (lf 101716705222823) (lf 53332555817045) (lf 3162443) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 833265998702641304) (lf 128108608659625) (lf 16644177936)) (node (lf 10268893319) (lf 1794253) (lf 2040037) (lf 10268893319)) (node (lf 123705863938193) (lf 5839167571) (lf 3424537) (lf 123705863938193)) (node (lf 1062946280693858444) (lf 1826911) (lf 3408215) (lf 1062946280693858444)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 140202699612375) (lf 3391845)) (node (lf 1187857) (lf 401441) (lf 132507057823917) (lf 1925283)) (node (lf 1261021641035644936) (lf 1695823) (lf 1720444884832075870) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 122060287959238) (lf 3309867) (lf 56628003282983))) (node (node (lf 2617434119) (lf 3691405331) (lf 141302345474265) (lf 3375473)) (node (lf 46730922074131) (lf 1026937276964839618) (lf 132507192058031) (lf 2031796)) (node (lf 121506840682651) (lf 13893165199) (lf 3187075) (lf 121506840682651)) (node (lf 127005875298439) (lf 1008925627905638552) (lf 3506497) (lf 127005875298439))) (node (node (lf 13745036271621) (lf 101167352037526) (lf 1612349146651181126) (lf 3441021)) (node (lf 1237015) (lf 4765294601) (lf 9445818464107210014928) (lf 15301697636)) (node (lf 2214797329) (lf 132506252353743) (lf 3244303) (lf 2214797329)) (node (lf 8560118005452542083208) (lf 6510321749) (lf 3293515) (lf 8560118005452542083208))) (node (node (lf 147335631970308) (lf 1564735) (lf 136905372803301) (lf 16644243480)) (node (lf 118207768879239) (lf 1794243) (lf 1745077) (lf 118207768879239)) (node (lf 417827) (lf 5839151123) (lf 3293467) (lf 417827)) (node (lf 7449485359) (lf 69825498701911) (lf 3539287) (lf 7449485359))))) (node (node (node (node (lf 155655) (lf 7449468943) (lf 12913288357932669026382) (lf 3318163)) (node (lf 112710479093893) (lf 1432213954964668462) (lf 893035) (lf 14228357204)) (node (lf 12282159239) (lf 7315529805) (lf 141303956185305) (lf 12282159239)) (node (lf 55528088969221) (lf 1531270608053633044) (lf 3309863) (lf 55528088969221))) (node (node (lf 9463472261) (lf 7583703081) (lf 17114587351) (lf 3359079)) (node (lf 7674566190327676371080) (lf 811075) (lf 69826572574823) (lf 12215287862)) (node (lf 6789122479188201341064) (lf 7449731143) (lf 140754602934462) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 123709622509781) (lf 3359031) (lf 56628540203047))) (node (node (lf 13355786375) (lf 34638307680279) (lf 9445746397715736690848) (lf 3539313)) (node (lf 99516071190675) (lf 6912925767) (lf 140203773255855) (lf 876611)) (node (lf 990879889489035404) (lf 6510223439) (lf 3318163) (lf 990879889489035404)) (node (lf 26940786663461) (lf 6376087635) (lf 3342663) (lf 26940786663461))) (node (node (lf 1677860873) (lf 101717107875993) (lf 131407143297191) (lf 3408255)) (node (lf 47832447000599) (lf 180324605132808) (lf 1007715) (lf 2031851)) (node (lf 10805813393) (lf 132505178579089) (lf 3277077) (lf 10805813393)) (node (lf 1925295) (lf 123709890928845) (lf 3375445) (lf 1925295)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 15101321435) (lf 3473761)) (node (lf 9731956871) (lf 12819292335) (lf 1941739) (lf 2031772)) (node (lf 7896026202252887867526) (lf 100344827939109294114897932) (lf 1153058409375531192) (lf 7896026202252887867526)) (node (lf 99517145063557) (lf 52232641372183) (lf 3424553) (lf 99517145063557))) (node (node (lf 10000375941) (lf 97318524493969) (lf 1585320401457348688) (lf 3506535)) (node (lf 1543675923) (lf 6778626117) (lf 69826572574767) (lf 14362771542)) (node (lf 7969822190145161560200) (lf 100949364644900102929432590) (lf 141304358969569) (lf 7969822190145161560200)) (node (lf 88859811120685952352403462) (lf 123709622509721) (lf 3522871) (lf 88859811120685952352403462))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 1876069) (lf 3252619)) (node (lf 99516339658901) (lf 56630687883271) (lf 1657386792662171728) (lf 16644735060)) (node (lf 12819062927) (lf 7583965261) (lf 3449251) (lf 12819062927)) (node (lf 1333088032240467976) (lf 14967070875) (lf 3457353) (lf 1333088032240467976))) (node (node (lf 92918464454791) (lf 136901614280873) (lf 127558852591782) (lf 3539327)) (node (lf 10268893331) (lf 12175328519692063703106) (lf 811059) (lf 10268893331)) (node (lf 15100813457) (lf 1080978823360118928) (lf 3293463) (lf 15100813457)) (node (lf 11611185293) (lf 1008927827197329564) (lf 3490133) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 140202833862863) (lf 3228003)) (node (lf 11745222791) (lf 1144019321196298414) (lf 7584194637) (lf 548899)) (node (lf 18143619751945) (lf 14832738445) (lf 893021) (lf 18143619751945)) (node (lf 8412526040113556504708) (lf 1540282755446259734) (lf 3162411) (lf 8412526040113556504708))) (node (node (lf 1105927) (lf 132503030833321) (lf 1585320401323032608) (lf 3211631)) (node (lf 10403111059) (lf 55531042086981) (lf 110621361578709332567638062) (lf 1474667)) (node (lf 14698127515) (lf 14027448463) (lf 141304291786976) (lf 14698127515)) (node (lf 127005875314855) (lf 136903762026649) (lf 3408193) (lf 127005875314855))) (node (node (lf 22541666164743) (lf 855785096552431766) (lf 1603340847750348836) (lf 3375485)) (node (lf 99516339626117) (lf 127008023044231) (lf 141303419363537) (lf 125359358771296)) (node (lf 999903581619536014) (lf 7583965201) (lf 3358983) (lf 999903581619536014)) (node (lf 101716168335497) (lf 6510321755) (lf 3195211) (lf 101716168335497))) (node (node (lf 92919001325701) (lf 1116994424628641944) (lf 136905372803303) (lf 12080840728)) (node (lf 12282175639) (lf 1695939) (lf 2040021) (lf 12282175639)) (node (lf 123705863905425) (lf 6107603027) (lf 3473689) (lf 123705863905425)) (node (lf 1433647) (lf 53332690034775) (lf 3424599) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 14967070935) (lf 3424613)) (node (lf 82209907429036952849072136) (lf 175926021586976) (lf 132507057627309) (lf 2031651)) (node (lf 1261025489527685128) (lf 5436465223) (lf 1720444884832075838) (lf 1261025489527685128)) (node (lf 30239321546759) (lf 999917878962077846) (lf 3326251) (lf 30239321546759))) (node (node (lf 4764917767) (lf 1378131176212152338) (lf 141302345474257) (lf 3408241)) (node (lf 46730922074117) (lf 1026932878448541828) (lf 140203907735759) (lf 17047126142)) (node (lf 720662262378037388) (lf 14966972559) (lf 3227907) (lf 720662262378037388)) (node (lf 6715398561535624495238) (lf 1117012018962530456) (lf 3522881) (lf 6715398561535624495238))) (node (node (lf 22541666164741) (lf 104465886920854) (lf 1612349146651181094) (lf 3473789)) (node (lf 30238247673875) (lf 5436399625) (lf 9445818464107210014896) (lf 16644866148)) (node (lf 53328528744465) (lf 123709085573265) (lf 3457297) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 6510321741) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 86321394720901) (lf 4228309039) (lf 136905372803241) (lf 1335452)) (node (lf 118209782161559) (lf 1053962173398220994) (lf 17249018073) (lf 118209782161559)) (node (lf 811043) (lf 1744981) (lf 3227941) (lf 811043)) (node (lf 4228243495) (lf 69825498701903) (lf 3391835) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 12913288357382577635406) (lf 3375457)) (node (lf 112711552966797) (lf 12819325111) (lf 909419) (lf 14362574934)) (node (lf 14429642887) (lf 6241755205) (lf 141303956185273) (lf 14429642887)) (node (lf 1315073083908046852) (lf 1531274456545656852) (lf 3326247) (lf 1315073083908046852))) (node (node (lf 10000343173) (lf 62125695639569) (lf 17114587343) (lf 3408231)) (node (lf 7674638256168252850316) (lf 1614019) (lf 62129856897103) (lf 1474627)) (node (lf 7969714099905612644488) (lf 5302181903) (lf 1153061708313116862) (lf 7969714099905612644488)) (node (lf 56628540137479) (lf 136903762043093) (lf 3408183) (lf 56628540137479))) (node (node (lf 11208351879) (lf 34638307581975) (lf 9445746396616225063072) (lf 3359091)) (node (lf 99516339626131) (lf 5839052807) (lf 8855513644349823500462) (lf 2031683)) (node (lf 12819112087) (lf 7583965263) (lf 3326211) (lf 12819112087)) (node (lf 22542605918217) (lf 104576584825608357357961242) (lf 3375433) (lf 22542605918217))) (node (node (lf 2751602697) (lf 136901614297257) (lf 130857454854342) (lf 3441023)) (node (lf 47832446984211) (lf 180325276237832) (lf 1007699) (lf 16644964464)) (node (lf 15100813469) (lf 132506252353681) (lf 3293461) (lf 15100813469)) (node (lf 1053944579064430754) (lf 123709890928797) (lf 3391829) (lf 1053944579064430754)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 123710025162959) (lf 3490145)) (node (lf 113809185431687) (lf 140200551833775) (lf 1958123) (lf 17046929534)) (node (lf 1253401) (lf 14832771277) (lf 1040507) (lf 1253401)) (node (lf 125906229469349) (lf 1540282755446358086) (lf 3457321) (lf 125906229469349))) (node (node (lf 11074117765) (lf 132503030849705) (lf 1585320401457348640) (lf 3539303)) (node (lf 1812111379) (lf 6778691653) (lf 69826438291535) (lf 15033860192)) (node (lf 18924920850) (lf 14027448519) (lf 141304358904033) (lf 18924920850)) (node (lf 100617059377319) (lf 136903762043033) (lf 3277119) (lf 100617059377319))) (node (node (lf 13356032135) (lf 1396149973036613654) (lf 1603340847750594628) (lf 3449251)) (node (lf 117108525703317) (lf 98531217821735768159698950) (lf 1657386792662171696) (lf 139652204838996)) (node (lf 999887088542466190) (lf 62128917192781) (lf 3482023) (lf 999887088542466190)) (node (lf 1333091880732508168) (lf 122060556427418) (lf 3490121) (lf 1333091880732508168))) (node (node (lf 92919001325703) (lf 136901614280857) (lf 130857387475110) (lf 10470162448)) (node (lf 100615582834835) (lf 1695949) (lf 679987) (lf 100615582834835)) (node (lf 88521223381137) (lf 1080987069898670224) (lf 3375385) (lf 88521223381137)) (node (lf 15906218149) (lf 1008927827197264028) (lf 3539285) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 15101321423) (lf 3342691)) (node (lf 13892706439) (lf 516145) (lf 7315693645) (lf 1597603)) (node (lf 10330320810210796666888) (lf 15906480269) (lf 208915397443676) (lf 10330320810210796666888)) (node (lf 1368103) (lf 119311441649815) (lf 3244331) (lf 1368103))) (node (node (lf 2617319431) (lf 132503030833297) (lf 141302345490653) (lf 3285391)) (node (lf 84672462880915) (lf 55531042021381) (lf 140203907735783) (lf 1925300)) (node (lf 102814874558611) (lf 14966972615) (lf 141303889133792) (lf 102814874558611)) (node (lf 127004935774343) (lf 136904298930329) (lf 3440961) (lf 127004935774343))) (node (node (lf 1677795335) (lf 104465954168998) (lf 1892455) (lf 3391869)) (node (lf 117110136348821) (lf 963883583311200390) (lf 141303419314385) (lf 126458870415456)) (node (lf 999903581216882830) (lf 62128917192721) (lf 3383707) (lf 999903581216882830)) (node (lf 6789194545579406164104) (lf 6241869909) (lf 3244363) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 12819325083) (lf 132506789404841) (lf 100065759117336)) (node (lf 14429659287) (lf 1794255) (lf 2039989) (lf 14429659287)) (node (lf 303139) (lf 5704933395) (lf 3490073) (lf 303139)) (node (lf 3288719399) (lf 69825498701915) (lf 3473751) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 62125695688745) (lf 17114587355) (lf 3457381)) (node (lf 114908697059465) (lf 565315) (lf 1080994218402152652) (lf 2031779)) (node (lf 1261025489527668744) (lf 6376005711) (lf 1720444884831944766) (lf 1261025489527668744)) (node (lf 56628540153895) (lf 122060287959190) (lf 3178801) (lf 56628540153895))) (node (node (lf 79187223900077411688054791) (lf 12416622757) (lf 8302034753247350751392) (lf 3441009)) (node (lf 1243006692703223812) (lf 1630279) (lf 140203907735727) (lf 116560447045686)) (node (lf 8117288054694580748428) (lf 16040714383) (lf 3252619) (lf 8117288054694580748428)) (node (lf 8486285992611741450374) (lf 1117015867454554264) (lf 3547567) (lf 8486285992611741450374))) (node (node (lf 1677795333) (lf 101717107974313) (lf 1612345298024710182) (lf 3506557)) (node (lf 47830433718291) (lf 180325276237892) (lf 8892402629997261095088) (lf 15435915366)) (node (lf 6509830169) (lf 132505178595473) (lf 3522833) (lf 6509830169)) (node (lf 8560118009301034107016) (lf 6241820749) (lf 3457357) (lf 8560118009301034107016))) (node (node (lf 95118293082253) (lf 8523341879) (lf 1080992019110461608) (lf 1474716)) (node (lf 12282159251) (lf 1679437) (lf 17249018041) (lf 12282159251)) (node (lf 1351843) (lf 51132995510293) (lf 3309861) (lf 1351843)) (node (lf 7449468967) (lf 69825364451415) (lf 3440987) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 123710025195735) (lf 3408225)) (node (lf 1171471) (lf 140200551866551) (lf 876643) (lf 15033663584)) (node (lf 14429905047) (lf 7315497029) (lf 141303956054201) (lf 14429905047)) (node (lf 1315106069256880132) (lf 990910679573102740) (lf 3375401) (lf 1315106069256880132))) (node (node (lf 11074084997) (lf 7583703057) (lf 1843297) (lf 3424615)) (node (lf 7674638256168252850312) (lf 1630403) (lf 62129856897071) (lf 1597620)) (node (lf 7969822190145161576596) (lf 7449862223) (lf 140203706269886) (lf 7969822190145161576596)) (node (lf 88858040197222780681601030) (lf 119311441764505) (lf 3424567) (lf 88858040197222780681601030))) (node (node (lf 13355835527) (lf 1396149973036711974) (lf 6913040483) (lf 3391859)) (node (lf 117108525670547) (lf 6912794631) (lf 9372022478413690945710) (lf 2031811)) (node (lf 10403111055) (lf 62128917192783) (lf 3350935) (lf 10403111055)) (node (lf 10920688686960707141640) (lf 14967087323) (lf 3408201) (lf 10920688686960707141640))) (node (node (lf 2751668233) (lf 136901614297241) (lf 130857454854310) (lf 3473791)) (node (lf 47832446984199) (lf 180325276221448) (lf 1007667) (lf 17047683198)) (node (lf 10805780625) (lf 1080987069898670284) (lf 3227927) (lf 10805780625)) (node (lf 11879686309) (lf 123709890863261) (lf 3424597) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 140202833862871) (lf 3514795)) (node (lf 11745239183) (lf 17114325175) (lf 1941613) (lf 1474595)) (node (lf 18143619768341) (lf 15906513101) (lf 1007707) (lf 18143619768341)) (node (lf 99517413499013) (lf 1540282755446358038) (lf 3506473) (lf 99517413499013))) (node (node (lf 11074183301) (lf 132503030849681) (lf 12986944728738600452128) (lf 3178861)) (node (lf 5570207763) (lf 5704818693) (lf 69826438291503) (lf 15302295652)) (node (lf 10537361555) (lf 14966989007) (lf 141303956250849) (lf 10537361555)) (node (lf 127005338443943) (lf 136904298930389) (lf 3350935) (lf 127005338443943))) (node (node (lf 7305658333200028598407) (lf 105015777091735) (lf 1603340847750594596) (lf 3187075)) (node (lf 99516071190661) (lf 127008023109831) (lf 1657386792661942320) (lf 123159664394326)) (node (lf 999903581619568790) (lf 7584096337) (lf 3514795) (lf 999903581619568790)) (node (lf 1333091880732491784) (lf 1810525) (lf 3539273) (lf 1333091880732491784))) (node (node (lf 84122371432581) (lf 136901614182553) (lf 136904835916005) (lf 12080775184)) (node (lf 118207768879251) (lf 1679555) (lf 1666398938913718322) (lf 118207768879251)) (node (lf 123705863938201) (lf 1080987069898653840) (lf 3408153) (lf 123705863938201)) (node (lf 15906218125) (lf 1008927826794610844) (lf 3359063) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 17114603743) (lf 3375461)) (node (lf 927837190414786694) (lf 516129) (lf 13429734148749317144652) (lf 15033720928)) (node (lf 1261025489527685140) (lf 8707854109071898083468) (lf 2089087) (lf 1261025489527685140)) (node (lf 30239724216359) (lf 122609976533143) (lf 3260715) (lf 30239724216359))) (node (node (lf 4764803079) (lf 132503030800529) (lf 123709890961617) (lf 3342703)) (node (lf 1220629) (lf 97926681115943859833552900) (lf 132507192058063) (lf 16107602032)) (node (lf 120409073885339) (lf 16040714439) (lf 3162371) (lf 120409073885339)) (node (lf 127005875364007) (lf 1117015867454570708) (lf 3473729) (lf 127005875364007))) (node (node (lf 2751537159) (lf 104465954168982) (lf 61029808136231) (lf 3416479)) (node (lf 7822230218758660702340) (lf 1035941177349128326) (lf 141303419117745) (lf 16644833376)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 3293453) (lf 1318945)) (node (lf 8560118009301034123428) (lf 53332555767885) (lf 3260747) (lf 8560118009301034123428))) (node (node (lf 756688309476966532) (lf 12752216218) (lf 136904835915945) (lf 116558433779736)) (node (lf 100615582834823) (lf 1925327) (lf 1876149) (lf 100615582834823)) (node (lf 319523) (lf 6107619411) (lf 3522841) (lf 319523)) (node (lf 4228259887) (lf 53332690001999) (lf 3490135) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 7583703087) (lf 140202699579599) (lf 3506533)) (node (lf 114909770817679) (lf 581699) (lf 1067481769849749676) (lf 12080971816)) (node (lf 119309428072601) (lf 7449747535) (lf 140754603065566) (lf 119309428072601)) (node (lf 56627600613383) (lf 118761685827734) (lf 3244337) (lf 56627600613383))) (node (node (lf 10134560903) (lf 101167217803412) (lf 9445746397716005191840) (lf 3457393)) (node (lf 1243039678052057092) (lf 5839118407) (lf 140203773452495) (lf 16644489270)) (node (lf 990879889489084564) (lf 8781650092566125265038) (lf 3260675) (lf 990879889489084564)) (node (lf 8486322024707295297670) (lf 1794139) (lf 3178821) (lf 8486322024707295297670))) (node (node (lf 2751537157) (lf 101717107974297) (lf 1612349146650951718) (lf 3359103)) (node (lf 30238247673863) (lf 1477224662940811272) (lf 9445818464106941382832) (lf 16644882534)) (node (lf 6509830161) (lf 132506252353741) (lf 3178773) (lf 6509830161)) (node (lf 163834346455074) (lf 123709890977949) (lf 3359055) (lf 163834346455074))) (node (node (lf 112710479126669) (lf 8523341871) (lf 1117020816129425576) (lf 12215091254)) (node (lf 14429642899) (lf 5436448837) (lf 16712016089) (lf 14429642899)) (node (lf 1368227) (lf 1531274456545771588) (lf 3326245) (lf 1368227)) (node (lf 4228243471) (lf 69825364418639) (lf 3211615) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe32374c2c30719 0x1822375c2c907ee 0x8fa376c5710c9a 0x8fa377c0d3031e) (w 0x1472378c0d30316 0xdc41c746f38a1a 0x1454272837e8deb 0x153432c85e90def)) (q (w 0x114c30d861d0a96 0x14722a6c491055a 0x195c30c46f989ca 0xe4a37ec63b0df7) (w 0x46c2b685550bde 0x1c0620f83988dff 0x1714381c6610bdd 0x1c1e33085a28e0b))) (q (q (w 0x195c32a47098ada 0x14c02d80048e17 0x1c3e07181168e1b 0x15b2388c4a30a35) (w 0x139c12447138e06 0x153c33285a90a3a 0x1c562f985f70a96 0x1c5e20a840b05f5)) (q (w 0xe0238cc4ed071d 0x3d41ce471b86e2 0x1c7e330865e8e3b 0x1c8609780c50275) (w 0x1c8e07580f10029 0x1162392c70b0c75 0x19842f14727888e 0x19442e947298bde)))) (q (q (q (w 0x1cb633086048e57 0x1ca41c1472f8cbe 0x155432284ee8e63 0x9a413686a08c8b) (w 0x18a432085f48e67 0x1cde27484508e6b 0x179239cc28f04ad 0x1cf6303873b8cae)) (q (w 0xe34396c72d0bdd 0x1836307860c8e7f 0xe723a0c64d0bcd 0x139428c47438822) (w 0x9bc35c4745871a 0x1472399c7330d3e 0x19842d8474784fa 0x1d2e38385b08e93))) (q (q (w 0x1d3633e80d10d05 0x18e23a7c1610299 0x150c2b547518cc2 0x166430185d88a87) (w 0x9622b5c1df05d6 0xca43a247538362 0x62411f4325864a 0x77c2a3859a8653)) (q (w 0x1d1637c838c8b37 0x1c723aac6070865 0x192c2b347578846 0x32c06686a88acf) (w 0x1b1c00a474d8e9a 0x19042f446c78d3a 0x11441c187598c3a 0x1d7639e84328eb7))))) (q (q (q (q (w 0x197a143c28703c9 0x1d7e14d87498e92 0x17aa3aec75d0709 0x10441cd47618c1e) (w 0x1d9633086228ec7 0x77a3b3c5110a39 0x105c22145998b32 0x1d4432f476982d2)) (q (w 0x1d461e4843e8cbf 0x131a3b5c65f0a35 0xa3c0a9476d866e 0x1dc627a86aa8edf) (w 0x1dce248863b09a1 0x19de33b826d0d51 0x19d633982610ce9 0x19d4133826d0d45))) (q (q (w 0x1dd61f887468ceb 0x523bbc27d048d 0x4aa3bcc0c90182 0x19342da477b8192) (w 0x1cac319458b8b16 0x1d123bec4b105d6 0x152c2a786650bee 0xfe412385a70b52)) (q (w 0x19342f9474584fa 0xe343c0c6650eff 0x139c27687470f07 0x17223a2c3f90e8a) (w 0x1e1e30487858c9a 0x1e2e218878985ca 0x19942d3c64d0b4d 0x1e3e28e82470f1b)))) (q (q (q (w 0x16543c8c64b0a75 0x1e442ea4793800a 0xe323c8c2eb000a 0x13d4339479587f2) (w 0x179432b85c68f2f 0x1e6e13e829a8f33 0x14723cec4eb048d 0x9d4149479f8e5e)) (q (w 0x1512149c153029a 0x13b412345458a8e 0x13a4226454786fe 0x179430c837f0f43) (w 0x183421546198a92 0x183c2fb47a38cd2 0x1bca3d3c5a90f4b 0x1814332842d052e))) (q (q (w 0x17bc2f985550a96 0xa5e1ec8371071a 0xe0a2f9c0ad0259 0xd3c21847a989d2) (w 0x1eb6211851e8f57 0x93239fc73f0859 0xe342fb854f0b52 0xaf4355837101c6)) (q (w 0x1a8c211827907e2 0xe323d7c19509ea 0x1ebc29047b186e2 0x10ca3d7c79708c6) (w 0x1ed60ae87b3869e 0x1ede32a85490c0e 0x1ebe23187af0a3d 0x7a626f81e909b1)))))) (q (q (q (q (q (w 0x118c3d7828f0a41 0x1eb427986c88f5f 0x13640f4849e8f5b 0x147c19a82d48f73) (w 0x1eee1c4804d054e 0x74610281d10375 0x1ebc3d684630f75 0x88c0e647ad88c6)) (q (w 0xb942e6854f0b1e 0x1e9c12547af869e 0x1ef630785cc8f77 0x1efe0e682e50b1e) (w 0x1aa22bbc5510aed 0xe123e0c4f309ea 0x5743cd47c3855a 0x19542a485b30f8b))) (q (q (w 0xab416f47c78432 0x8dc1a0866f00c6 0x123c24886b709b2 0xf6415e87c70a2a) (w 0x136c35b44d98a1a 0x1ada3e3c48f0922 0x10cc3db834109be 0x19542a4860702ba)) (q (w 0x118426c87c70a2a 0x6cc35183d908c6 0xdfa26cc50d09ea 0x172426c47b7855a) (w 0x1f1c10c87c489b3 0x14342da86590a2a 0x1f142a584d88f8b 0x118427a86a30d76)))) (q (q (q (w 0x13660d983d908c6 0x1aba3e2c3410865 0x136626c87c989e2 0x123e5c7410cb1) (w 0x13623e6c53d0a76 0x1ca43ca44d989ea 0x127a3e7c3710702 0xc3e26d84df061e)) (q (w 0x7323e8c131029d 0x163c28a87c70432 0x17342a4854f0caa 0x143415682e30b8e) (w 0x1a7c35d86af00ce 0x65415e84f509e2 0x13641ec846308c2 0x13663cb87ad0f82))) (q (q (w 0x151a14bc3f9052d 0x15542a585a30bce 0xe722a3c6530cb2 0x46c21680d907e2) (w 0x19542a4856f0c0e 0x173603382e28b1f 0x1f1232ac2ad0d5d 0x123c2a584dd0c12)) (q (w 0x163c17185150b92 0x163e1ec82bd00ce 0x13723d6c59b0c6d 0x10cc28a8341091e) (w 0x152c30386590f83 0xf642f285e70a92 0x181432987c08bcf 0xc1c28a47c187b2))))) (q (q (q (q (w 0x1f1e27a86548f8b 0x16c43e082190535 0x1f1e27887c68f83 0x18242a585c905b9) (w 0xd44337454b8866 0x16462a885908fa7 0xb8c10c85cf039a 0xaf434f80670b1e)) (q (w 0x15442d5458f82ba 0x65427d858e8aa3 0x145c299846308c2 0x163e28687c7084e) (w 0x152410c85b30535 0x13b41bf85e50bce 0x1f042aa85a3048e 0x163c0d986a304fa))) (q (q (w 0x5742318461032a 0x1f1c21385170a66 0x1e5c27a850d07b2 0x1e4c0ef454989b2) (w 0x168e3c384328b1f 0xe022cac59503bd 0x11322d5c5150f96 0x175417545e789c6)) (q (w 0x18fe320863e8bab 0x1e4e21984d10c16 0x1adc0ae834f0a95 0x13d435d86550a52) (w 0x13641ec84f10a92 0xb722a4c797057a 0x1bec2e347c1855a 0x1f5601380768f8f)))) (q (q (q (w 0x15cc2e5c6410b95 0x1f663cc83828faf 0xa6a3edc07b0285 0x4c413b47dd8b6a) (w 0x1f8613082568fbf 0x1c2612687090235 0xe0c3f1c73b0add 0x1f9e1eb837e8fcb)) (q (w 0x14de29c85370009 0x15cc29cc6410b19 0x1fa6033811c8b1b 0xe4a3ddc7bb0721) (w 0x1ce42f787eb81b2 0x1fb621686050aaa 0xfc43f7c28f0a4d 0x57414b86bb0fda))) (q (q (w 0x13d41ec8463057a 0x1fb627a86ab09fa 0x1d1435b85290d75 0x92c27385150922) (w 0x15542a786530b52 0x38c1c885ef0bee 0x1dc41b886a30d5e 0xaf427a84f10fda)) (q (w 0x1cfa2a7c3d9032a 0x45a2aac37107b2 0x46a2fbc3810fc6 0x1c34002877181be) (w 0x1e5a29dc53d0a76 0x136626c85490a9e 0x16d429ec64d0ae1 0x7460bf81d08a93))))))) (q (q (q (q (q (q (w 0x12c22a7c2a705a9 0x146428e82010f5a 0x1c3627683908ae3 0x1aa23cbc0670235) (w 0x4fa26cc4f509b2 0x1f405247ad825e 0xe4c39684308fdb 0x1f5e3eb811a8fe3)) (q (w 0x54a3f9c2350149 0x2d209cc1550272 0xa2429347f5825e 0x136627984d88fef) (w 0x114a3fcc167014d 0x28a3fdc60f0c3e 0x1943d747fd80de 0x200633085868fff))) (q (q (w 0x200e3bc8161024d 0x201615e81950e89 0x17fa403c4910a29 0x1014395c2eb0e56) (w 0x1ff603d87fc9013 0x48c09780730029 0x203610680969017 0x54391812f0299)) (q (w 0xcd419683390ffa 0xe42391c2d5054e 0x1de440547a78f4e 0xa9c19c82d48ef3) (w 0x3cc39c47fd809a 0x3d4401867c9017 0x134153817f09fa 0x1aa2401c3ad09ea)))) (q (q (q (w 0x200c26c480f89e6 0x19bc02887f89007 0xb5419687ff0f5e 0x1adc3d7c2a7057a) (w 0x8343a286bb0a52 0x1ccc0e886ab0376 0x99c33a826d04de 0x13415e817f032a)) (q (w 0x74640184d9021a 0x8340d787af0d3d 0x1adc0268195040a 0x1aa414b86bb0a52) (w 0x200c35584d909e6 0x1c8c337426d857a 0x5fc0ab815f0cfa 0x1aea391c04d054e))) (q (q (w 0x15541f882970a4e 0xaf427986a90e46 0x5843bc47458d56 0xe4406c867d0e9e) (w 0x10cc30286610bde 0x7ac050435586aa 0x59c118807503ba 0x6ec3fe83550cde)) (q (w 0x1d143fb828f03ca 0x9b4391855507e2 0xa5c35d85290d6e 0x13415382bd02fe) (w 0xdc41ec86b508c6 0x13640e884f30d52 0x13d440186ab08c2 0xaf414b86aa83a3))))) (q (q (q (q (w 0xcd428f86a90d76 0x13cc28583ad05aa 0x6ec137826d89ea 0x118402682a702fe) (w 0xb560e884d908c6 0xd5628c865f0999 0x95a10ec4ab043a 0x99c136455581e6)) (q (w 0x118c230804d054e 0x1d1a136c1d109b2 0x1c8e1fc865f8a1a 0x1af627988050d79) (w 0x1b241d686770a15 0x1b34279810d0d7a 0x151c28a467789e6 0x1abc32a827d0922))) (q (q (w 0x14341ec86a30d6e 0x65427a84f1061e 0x81410585210cee 0x9b416a81e103c6) (w 0x118423184d903a2 0xc3e27a86ba83c7 0xb54105852103c6 0x74623181d104da)) (q (w 0x78e14d874b0499 0x1ab423184170a3d 0x9b618781d109ea 0x72216ac7cb06fd) (w 0x13d435644618b22 0x9b4187852b08c7 0x198430b426d83a2 0x13661338554861f)))) (q (q (q (w 0x1332290c0670399 0xe6435545478ed6 0x19de1a982e48aab 0x146235ec08f014d) (w 0x193433246c98946 0x1d1603e81428d9b 0x1d2e27a82550d45 0xe623b5c79905cd)) (q (w 0x101c1cc4779881a 0x1ebe080839e8f33 0x1fde37a87290701 0x148a3fcc4b50d6d) (w 0x195c31247fd882e 0x12c02682588fff 0x20160c0823e9007 0x15aa408c7c705c5))) (q (q (w 0x1172409c4ad095e 0x1c14171481589d2 0x2066326863c902f 0x206e22d8627099a) (w 0x186a40ec6fd0999 0x1d64226461b8c9a 0x1b3636686268eb3 0x1c5e35386b50e2d)) (q (w 0x1792314c6410c51 0x19541c145e58ffe 0x103422147ff86e2 0x2004311481f86b2) (w 0x128415e846c8c47 0x1fec2f5446d832a 0x36412c45eb8922 0x190430e47fb832a)))))) (q (q (q (q (q (w 0x4a401281268c3b 0x172640c85c89003 0x1941a982e709a2 0x208615e846a9033) (w 0x8fa1d1c3a30739 0x2012411c025004e 0xc3c2f74805816e 0xb0c156839108a2)) (q (w 0x10c235430f888e 0x145439284d08bdf 0x15162a280048e4b 0xb9a412c50d0e49) (w 0x10412c482780ca 0x20ae0dc82589053 0x54a416c62508b5 0xa34143482f811e))) (q (q (w 0x83e1078254850f 0x82e12b820b04b1 0xe72146c44708b5 0x16f42dd4831881e) (w 0x20ce13c82548b77 0x2a241ac35309a1 0x111c22e483786ca 0x24419f48398586)) (q (w 0x10402280a09077 0x17ae2f58382907b 0x1fda313c64d0c4d 0x143428d464d86e2) (w 0x79414485228fef 0xb40f58190907f 0x646022880c805b 0x131a016c17d0059)))) (q (q (q (w 0x123426241eb891a 0xb5e15382d6898b 0xaea15cc2a50571 0x5fc0dd42a5854a) (w 0x6fe0bf81be8377 0x12720dec17f0379 0x122c24f42bb8916 0x5f60be81928917)) (q (w 0x202a0c9c48d0ed9 0x120c24b448d84be 0x69e0bb81a6892f 0x6a20d5c1770355) (w 0x5e411d41a982ee 0x8ee14e82b682f3 0x61215bc29f0599 0x1214259418582ea))) (q (q (w 0x127624284b0859b 0x61a224c4870891 0xffc192418782ea 0x8961128818864b) (w 0x1224fc4851025 0x14fc00244b18a82 0xf62a9803c800b 0x77a259c59303bd)) (q (w 0x16840bc41df8b2e 0x131e2e882ea82f3 0xbaa29fc5d305d5 0x176417545418bae) (w 0xbae2ed82ea8aa7 0xcaa185c5dd0615 0x17ec1e2432b8bbe 0xf162fe83c48b27))))) (q (q (q (q (w 0x11222cbc6130891 0x191c27744498c2a 0x13be32484ee8b43 0xcaa01ec6610079) (w 0x195c2c9432b8cc2 0x168632b85a08b27 0xc2a2adc6410ab5 0x183c2ba430b8c82)) (q (w 0x15762de855c8aeb 0x131a259c64f0965 0x194429f44c78c9e 0x158632585608a7f) (w 0x16022bdc64b0af5 0x192c2cb45818c96 0x1631a80048b2f 0x15020efc63503bd))) (q (q (w 0x180c2ab45418c6a 0x159630185648aaf 0x12c22bcc6030af1 0x180c2a944b18c06) (w 0x15fe2d7857e8aa7 0x522c2c5af0b09 0xa9c00a42f385e6 0xbbe1778014854f)) (q (w 0x5217cc2f90029 0x1a9c00a45af8d82 0x5634080148b7b 0xbea009c01305f5) (w 0x2c17d45d18d2a 0x3e00782fa8017 0x112217dc6990ba1 0x5ec2cb444982f6)))) (q (q (q (w 0x165e34b85ae82f7 0x522d7c6910b79 0x4c36340158cf6 0x16f6371800b001e) (w 0x9222e8c1b308d5 0x175e33585d38aa2 0x176611384911069 0x1f322edc2c30d61)) (q (w 0xe3c1c98379058a 0x1adc25186b08bbb 0x17ee38a86f48bbf 0x3b607b80ed0b5d) (w 0x17f611f802d0285 0x1c2c22784e30a29 0xdcc3c846038df6 0x1f8c1c2460f86ea))) (q (q (w 0xb9a30ac11d0c27 0x7ec2b545a38b46 0xe040e6829b06e6 0x14f439d85390b6a) (w 0x14e608e856f0ae6 0x13a411f818108a1 0x18d61c2837f016e 0x163a320c73b0df6)) (q (w 0x1f322c7c199033e 0xfd43b3464781b6 0xd1c1a682ea8c93 0x192e0ce828c868f) (w 0x15a6002856901d1 0x91608d82450399 0x5d60bb81750391 0x31409780ff0169)))))))) (q (q (q (q (q (q (q (w 0x16442bb824482ef 0x916397842c8393 0x19261e883f50c92 0x36c327c2390491) (w 0x195e1e8837e8ca3 0xf461e883f50859 0x158a330c0670391 0x67422e4005800a)) (q (w 0xb9a33dc4470ac7 0x128c22c46818b92 0x1ec0544695888e 0x1a9e27382468d33) (w 0x1b0603382ad05cd 0x10ca3b3c19b0495 0x37c323434d869a 0x1db638f856c8c8f))) (q (q (w 0x180a3c8c3d90865 0x7c2405c49107b2 0x122428a418f831e 0x204e210839a901b) (w 0x1b1a40cc34f0f25 0x206241ac0ff020a 0x88c36d849102ba 0xf6427c86ca9033)) (q (w 0x146a40cc8191083 0xe7a421c1f703f2 0x1a9c4214845820e 0x1672353c1f703ea) (w 0x7c229459d8966 0x131e26385e0908f 0x4722f0c28f0a45 0x13ac22e4849803e)))) (q (q (q (w 0x7dc0fa824c9097 0x7de241880c83eb 0x203624a82b30c31 0x125417f85e70a29) (w 0x1600280be909b 0x213e02d80bb0239 0x212201ec03d0ad9 0x1f342cf484980b6)) (q (w 0x214627582488b3f 0x211a429c4470899 0x121428c48478306 0xc2422648558912) (w 0x215e05580048613 0xb9a42cc51308a5 0x14c3b8485b86a2 0x217600e81ca8ee3))) (q (q (w 0x148c29384b50a69 0x60c02d81ce90bf 0x47401c885690c3 0x218e0ba81cd0236) (w 0x3a2432c10704b5 0x7240fd85950ace 0x7dc0ba85bb0536 0x2ac2c881cd0072)) (q (w 0x5d62bb811b023a 0x159e24184870899 0x292433c4bb0a3d 0x1bda434c09106ba) (w 0x127217fc2ff0606 0x1bb408d43038c6e 0x1bde10d85988ddb 0x1e1e218878705cd))))) (q (q (q (q (w 0x47442480ab017d 0x19c36085a30236 0x18243c286110aee 0x1b8421986f70aca) (w 0x20f43ea486b8d36 0x7c2016c02d0152 0x7942de807d0936 0x4c40478091005a)) (q (w 0x58c0a7825b02a6 0x20241df8107051e 0x1a740e0810d0692 0x1b9436286e30dc2) (w 0xfc437386d11032 0xd0411086710432 0x1b6c435868b063a 0x1b04431402d8d7e))) (q (q (w 0x16443c2886100ce 0x10cc30886090aee 0xa0a41ec6c50fab 0x8d40c742838b5a) (w 0x16f40f2807b0936 0x23c04881310d8e 0xefc0a9814f0116 0x5dc083828f02c6)) (q (w 0x1b8c370869d1012 0xfc437386d10d8a 0x1a2c35f883d063a 0x20f41a483510ce2) (w 0x206437286db005a 0x41b980be805b 0x2ac09680e90b26 0x46c08e85530a1e)))) (q (q (q (w 0x21ac42680670686 0x1bdc2b285430af2 0x15dc36286e10d36 0x181c38586fb0c22) (w 0x2fe36d802d085a 0x2fc074c06702e9 0x10b430886070e16 0x162c0e6402d805a)) (q (w 0xef41ce40bf8536 0x4341f8810709f2 0x5d635f86d1084e 0x1c7c07482950de5) (w 0x184430386050e16 0x21040168175085a 0x2e42b7853a805b 0x1854074c6410176))) (q (q (w 0x165427c86cb055a 0x1b8434d821b00ce 0x70412082730d8a 0x1b6c0168841021a) (w 0x65c13d80be82eb 0xab40748538831f 0x63c2ca84f90d96 0x19c3ea831d0692)) (q (w 0x1b8434d884102ea 0x90413986db0d8a 0x3a608681c1005a 0x60c42487370b25) (w 0x36c28787cd025a 0x19c1a1811b0aa6 0x1bdc2ca884d0af2 0x1b8434d821b10d6)))))) (q (q (q (q (q (w 0x15dc3b886fb0d8a 0x10b4303870b0c22 0x198414d41759082 0x10b430885bb02ea) (w 0xb436d80e91082 0x3a63c48432805b 0x4720bac37306fd 0x15dc427418f8a92)) (q (w 0x126e31181cc877f 0x14e62b985cb05cd 0x166229dc2b105c5 0x57401645438502) (w 0x91612286f2805b 0xdfa0c7c18f0535 0x13d401645498e6e 0x159625a851e805b))) (q (q (w 0x1544316458b8a52 0xfec1fa85528b5b 0xfec1fa85d48c47 0x195e1b986568cc3) (w 0x111c0ce849b08b9 0x1cde08387388937 0x16360e6858d0235 0x10b23c4c32d06cd)) (q (w 0xaf41d047d587b2 0xf6424886189033 0x210637d844c907b 0x9323eec53d0fb9) (w 0x1cf41c048498e0e 0x70c266484d885a 0x218e31f844f051a 0x1cbe216872f0a31)))) (q (q (q (w 0x1ee2435c50d0a31 0xf642a6486d8976 0x170e2e182b690df 0x10c242dc06310b5) (w 0x21c61a182dd0642 0x1132439c2db0235 0x8a243ac2ab092a 0xc6c22c459d8b3a)) (q (w 0x18cc166431f863e 0x29c01180a4859b 0x21de20c83988c67 0x21e615a80bb0709) (w 0x145c232826d08cd 0xfbc17883ea84db 0x534108809687d7 0x84617a840b029e))) (q (q (w 0xd56251850d06a9 0xfbe248850d0a8d 0x151e2fa863f0995 0x1a061a986810bb1) (w 0x1d0e1d580f50e85 0xe3a2f7c0410bdd 0x4aa396c42d0e5a 0x1c0c374487b80de)) (q (w 0x21fe07d839e90fb 0xb5a440c5290a15 0x220e1cf839d066a 0x1a40b380f10251) (w 0x49c01f812a910b 0x222603e80a8910f 0x119a40ac8150dd1 0x48a445c46503a2))))) (q (q (q (q (w 0x83a446c0c900de 0x1240de420f8426 0x1e7e3cf842c8427 0x1512447c46f1115) (w 0xbac2ee80dd01c2 0xc9419545dd8baa 0x1c7c38184a9057e 0xcae39a8458864b)) (q (w 0x22460c2857b0ba9 0x1d6a449c73508b9 0x180a3adc447055a 0x1b3428d46038302) (w 0x22563ac83828d9b 0x113a3d0c7a10705 0xddc3964897888e 0xe4244cc3d307e6))) (q (q (w 0x13d4352489b81c6 0x184e3098116913b 0x1c723bdc0730ef5 0x57408b489f875a) (w 0x228e250888e9143 0x54a25ec4bd0a49 0x10f2452c525042a 0xd9422048a782d6)) (q (w 0x227644e86c49153 0x636134818d047d 0x22ae25d84130a49 0x1882456c3510b45) (w 0xd6c221446188c2 0xe7419a839e915f 0x210642085f09163 0x22ce0b380750245)))) (q (q (q (w 0x197a45ac2210535 0x173245bc7a50cd2 0x146a315c62b0f7a 0xf3c21e48b984fa) (w 0x5ac22148bb8682 0xe64025839c917b 0x2306033878a917f 0x132a461c16f087d)) (q (w 0x226a37ec44d0dfa 0x231e17188c58e0a 0x922464c165087d 0x18c08d48cb84fa) (w 0x18b42a88776919b 0x9e404381528c5b 0x233e1af843c8eef 0x11021e5c3cb0ea1))) (q (q (w 0x30c05a4751882e 0xcc429248d181de 0x59421e48d3865e 0x105c45e48d587ce) (w 0x89c1a984ce917b 0x23663c285b491af 0x236e1b1807f0151 0x16723f1c7e30231)) (q (w 0x4ea2cec6c30d26 0x70423f469380f6 0x1b0e0da81d888ff 0x96a46ec16f024d) (w 0xd0422048df851e 0x238e0d9825891c3 0x21fa472c169024d 0x5bc091487f8086))))))) (q (q (q (q (q (q (w 0x23a61d5883091cf 0x14b4176835910d9 0x23ae38c824a90db 0x7943efc2890fbd) (w 0xb8a476c235045e 0x71641c82c3038a 0x69a477c2810ad5 0x69e22c845d03fa)) (q (w 0x23c61ec850d0e5d 0x1c1c07187190491 0x940ea48f38e06 0xcec1d048f5805e) (w 0x49a04bc097059e 0x11c42e8433b876e 0x85419e84c488e3 0xc3e1b8830e842b))) (q (q (w 0xb0c41c87350725 0x184110818e898b 0x23de32085f0831f 0x1a6a26cc27909b1) (w 0x4243a9469b89ea 0x23e60e082728ea7 0x1462267c34f099d 0x10ca47dc50d07f2)) (q (w 0xcdc2a748fd86a2 0x1b4091433788ce 0x1a6c34740f781ee 0x1a6e25a826c8d1f) (w 0x11121a6c3d70699 0x11cc34d48ff865e 0x5ee151817a8d37 0x3da151c2a30891)))) (q (q (q (w 0xf7440640f784c6 0xbde17b886c84c7 0xc920c7c159031d 0xbb41b6432587fe) (w 0xf7417f436d86de 0xc961a2832485ff 0xdbe25f84130a3d 0x8042ca849f02f5)) (q (w 0x19a40fb86f30a32 0x1e9438585a10b26 0x39405686f50be2 0x1a3c1b8889d0472) (w 0x1464100859482f7 0x1c2c33481f70de6 0x39c1c885f10f4a 0x157c2b08537058a))) (q (q (w 0x1bca100c68f113a 0x1c2c33481f70a86 0x112634785f10f4a 0x80610080e30179) (w 0x12a42a9812d0789 0xa04259862f092e 0x7dc28a86f30a32 0x112438586690af2)) (q (w 0x1bd42f887a50efe 0xdc444e817b0402 0x1a3c15482af055a 0x15141518644825b) (w 0xb1416180e50486 0x1c7c1c6838f0de6 0x5ee347889d0e06 0x5ec2f1812d0701))))) (q (q (q (q (w 0x4b61b882ad055e 0x18dc15184910939 0x90c14084ef0b36 0x215428a82bf0586) (w 0xe341c786f30a32 0x1d84381871f0cba 0xdc4096837f0bc6 0x1dac1bf412d8d1e)) (q (w 0x8061b882ad02f7 0x20e2121c52d1151 0x71422842a38bca 0x17a43b285cb0c3a) (w 0x111c1b887b70bc6 0x1c1c38188ea878b 0xde406e83908893 0x10fa25fc2c3093b))) (q (q (w 0x1c4c37a44ef8776 0x167a2b0c1170a87 0x8a634782290b3a 0x11622cec79d08b5) (w 0x167e22384598586 0xe3a2d0c0e30231 0x17fc20145e581ba 0xb0c1c844038a7e)) (q (w 0x39411c824a8bff 0xf743e2837e8c6f 0x2f2389c70b0e76 0x2f634785370abe) (w 0x49a2afc0cf10f5 0x149a3b5c0ef0186 0x23fc21f479d8982 0x39407380bc8f8b)))) (q (q (q (w 0xf9c220480d81c6 0x10c1cd486d86be 0xff428c487b807e 0xffc2b548a98a22) (w 0x2a475c68f07fa 0x15c247fc36106b6 0x1a3c24f45718d1e 0x163e347858e893f)) (q (w 0x183a29bc68f0a6d 0x1a3c2a2460f8d1e 0x1f3634787cc8a8b 0x1662258c68f0961) (w 0x1a3c2cd45998d1e 0x165634785948b37 0x77a259c68f0965 0x1a3c2b441df8d1e))) (q (q (w 0x15ae347856a8ad3 0x1237bc68f0ded 0x1a3c42b40058d1e 0x191e347864690af) (w 0x23ba2eec68f0bb9 0x12c42cc468f8d1e 0x240603a812891df 0x1a2c33c867102da)) (q (w 0x24162a282ea9207 0x241e1a182bf05b9 0x75a484c1010739 0x50a485c1db004e) (w 0x2044226490d83de 0x82e12f820a9023 0x21ee07c887b0249 0x2f20efc1df0505)))))) (q (q (q (q (q (w 0xfcc2ea42838156 0x99412b490f87ee 0x244e14385269223 0x4b2482c2a91209) (w 0xfba48ac50d07f2 0x84c12b49178946 0x1184227421384aa 0xf1615683c488c3)) (q (w 0x1faa48cc2c305b9 0x13323f5c25b057a 0x324091491b8922 0x247e072838e923b) (w 0x248602580470525 0x49406480c1054d 0xf94220492382da 0x249e12e8254924b))) (q (q (w 0x205235ac4f50d69 0x57414d48158586 0x143c1ea85149253 0x1ff614787fc9257) (w 0x1d94425c84b048d 0xdc43db492d8aa2 0x24c608383a0925f 0x73a1cdc0f50735)) (q (w 0x1d9440a41cf80ce 0x129c2b548158e06 0x1ad635a86e29267 0x160e0d384b10b05) (w 0x196c3b2861b10c5 0x196e22386530cb2 0x1b8e1a783f90855 0x1c42431c37106fd)))) (q (q (q (w 0x18e433384cd052a 0x128c24887650c52 0x1f1c16e46678a1a 0x1c642eb47c7889a) (w 0x9f4071865f0e2a 0x14543e587b68baf 0x1c663c186c88e2b 0x1994274862708b1)) (q (w 0xb0c25186c90e32 0x1c6602382d688b3 0x45a49ac2ad0705 0x614228493781b6) (w 0x24ee00f88569273 0x5d615683d502e9 0xb0c1bb83fd0719 0x12ce259862e927b))) (q (q (w 0x11421abc4c706ad 0x1452263c183056a 0x19c173462f87ba 0x16540cd87cc927f) (w 0x250e11184d09283 0xf0628783c10a29 0x10b421883d3068d 0x3740708544928b)) (q (w 0x252612e8256928f 0x1b224a5c04b0a9d 0x238c16b494d8a1a 0xf5e1eb8432929f) (w 0x114a4a8c0370f99 0x41c1d14953830a 0x255613f85988747 0x255e079825f04ad))))) (q (q (q (q (w 0x23aa389c3710e25 0x116a4acc51b03fa 0x1cc48e445b89c6 0x256e07387cc923b) (w 0x53245ac15f1169 0xb2c1c8495d808e 0x6f2165c9470a8a 0xa3c0a98045041a)) (q (w 0xdfa106c16511be 0x1a32184c2b30612 0x83233fc67f11be 0xc8c435420d882e) (w 0x24d24afc3ff071a 0x105c121496186e2 0xa3c29685248487 0x15140ba82ea92c7))) (q (q (w 0x259e39d893492cb 0x1a8c4b4c7390d75 0x5e6258817892d7 0xbaa4b6c16509dd) (w 0xff41ff850d0e26 0x70e0e1828c92df 0x21724b8c1b908d5 0x121c322485d8032)) (q (w 0xc8c26544878912 0x22c02743238636 0xf741ea85d4809f 0xbac2c281aa8913) (w 0x6f2322c2bf0586 0xcf42934045808a 0x15c17141bd82a6 0x67422f433d858a)))) (q (q (q (w 0x193e072864e88bf 0x7924b9c31d05b9 0x1ad43dc41e58d6a 0xa1e35a82868f73) (w 0x2a41fc6b5107d 0x1ad4007400b8d6a 0x4e35a8012801f 0x23fa476c6b511d9)) (q (w 0x1ad448948ff8d6a 0x244e00585ae8d6b 0x16624bac10304a5 0x1cec3db497784f6) (w 0x25ee16d84d092f3 0x159a347c68f0805 0xa4441f4567855a 0xaf41c8497d8a46))) (q (q (w 0x25ce190897292ff 0x244a4c0c7290bfd 0x260e0098913801e 0x79225ec2910979) (w 0x1ec01849858522 0x261e0ac866c8063 0x262607382c50721 0x22924c5c44708a1)) (q (w 0xa443ce48a58522 0x263625085248f3b 0x1a1a4c7c8a5107d 0xcea4c8c16102d2) (w 0x2656079899382c2 0xa1a229c49108a5 0x59433e42878652 0x265e04780a08653))))))))) (q (q (q (q (q (q (q (q (w 0x11c615e84710bb5 0x8b6116823303c9 0x2666145828503c9 0x25b20d3c447034d) (w 0x143c2c9499b882e 0x21f643e86168b27 0x18dc32781fb0351 0x1b407881228353)) (q (w 0x24161578904933b 0x165e07e81030b2d 0x267e05c80bb0a89 0x195214ec29d1209) (w 0xd6422049a188e2 0x26643e881e49347 0x26963e684888fa3 0x269e03987f50d8d))) (q (q (w 0x3cc0938123076a 0x1a2a07bc16f01ee 0x3cc47249a9876a 0x1a724d4c9a911cb) (w 0x26a24d5c69109ea 0x118c36b40f781ee 0x1b1a07bc0f708c7 0x95a4d6c10301fa)) (q (w 0x8fc0c489af9332 0x26c637884f5135a 0x5260a480810275 0x3f42d782551332) (w 0x1cd441c49b38206 0x13c435789b58bfe 0x6cc4dcc6b1136f 0xdc406c89b3032a)))) (q (q (q (w 0x26ce35c81651356 0x2414171896f0b8d 0x26e40708111128e 0xffc1fe83710586) (w 0x2ec05c86a50d72 0x238c12c81950d62 0xfe407b86731366 0x3de05b89ab1362)) (q (w 0x44623b833708d5 0x19f419bc4f50d15 0xfe423180f71373 0x1aec29585e081ef) (w 0x26ee4d589b10d72 0x1b1c0f280b304ed 0x6c411f86f10312 0xa1c4a48255035a))) (q (q (w 0x1cd42ff40b38dce 0x1ac42ed8727035b 0x444401846a84ef 0xe2413b828788ee) (w 0x111c42085fe8e6b 0xed409348418922 0x13d405949bd82de 0x1ae41b889b68167)) (q (w 0x3640ca81b30d62 0xa3c4b48255136f 0x26fe4d580b30d76 0x3de05b80f71372) (w 0x2dc4d8c9ab1361 0x24424e0c4f50d16 0x259435749c384f2 0xe340708471057e))))) (q (q (q (q (w 0x1cec389877f0dea 0x270c37986630cca 0x26f433980b90176 0x2dc1b8850d1366) (w 0x270435c86a501ee 0x25962ed829688e3 0xaf44b284770ba1 0x26843c345d1852e)) (q (w 0x19bc028815f0f16 0x1e1e0b088b30246 0x1ae423885d10d59 0x11c64e0867d1382) (w 0x2ce05b80b3066d 0x1aec05b84171375 0x22cc3e98786866f 0xcdc35680b701e6))) (q (q (w 0x1bd406c89688ba3 0x5743ea86050e06 0xcdc35685d10ce6 0x26ac07b84710166) (w 0x26ac23880b30cfa 0x1edc3e588068167 0x15aa19bc6e501ef 0x26b412c447184fe)) (q (w 0x31406986c70362 0x1a022e8c68b1362 0x1742340c2ad00c6 0xf6432645d189ea) (w 0x19364d986ad07f2 0x19323c3c21502a1 0x174405989bf01b2 0x4442ef87348c9b)))) (q (q (q (w 0xa1406b88f5045a 0x1d2c35780f30206 0x1a44120838909e2 0xdc41bd80b101b2) (w 0x35e32685d10d72 0x1ae4120828f0e95 0x26dc2e880d70d76 0x1ffa06bc2590ba2)) (q (w 0x1ae427886af0546 0x6cc0ca80b30d62 0x174433e85d101ae 0x146445186b08167) (w 0x97435c40d78d92 0x2ce059822d84ca 0x3ac07886f10d8d 0x17fc1e788f684bb))) (q (q (w 0x11d426a86df087a 0xa1615683710a62 0xd6c151c0630ce1 0xf9c1a085bd0402) (w 0x10fc22183cf07be 0xeec2eb83f1050a 0xdec0b2825d0cf2 0x174606c85170712)) (q (w 0x764058803f0215 0x12dc4a5464d847e 0xc3c36f846b08ce 0x3641c4864d0302) (w 0xe0c4c4899e8d93 0x16a439d896f0f4a 0x15322d4c3710b4a 0x14c40c0843f079e)))))) (q (q (q (q (q (w 0x654364864d0dca 0x175c1f885a9049a 0x9742e886790776 0xdec156868b02ca) (w 0x36428b8389113a 0x1b1a2e8c6bf04fa 0x1bd2326c0eb01e2 0x1b5a364c3f9116e)) (q (w 0x1afc06c86c90ba2 0x12e423345d18166 0x26744d381228e6b 0xf7c2de474b8196) (w 0x10fc43683590f4b 0x1f8c1c147cb8886 0x8fc0ec80b700a2 0x11ac381897e8fc7))) (q (q (w 0xc3c22886df0c2e 0xab41b887e30302 0x1f2c1e783368fc7 0x6543f18285087e) (w 0x16a4124824d09d6 0xeec07185d707e2 0xdec156874b0cf2 0x143428b83710712)) (q (w 0x1afc44e816504fa 0x19e40658992850b 0xa1436b86c901c6 0x2cc35f838906f6) (w 0x1f2a142c68b0ba2 0xd842de43378a5a 0x25cc20145d186b6 0xf5438187bd0dea)))) (q (q (q (w 0x153430b861f07ba 0x25ea2a6c2ad08a6 0x75408c889b0432 0xfc2bb87030c7e) (w 0x17b42f185e90092 0x2dc05883830216 0x12442a68181047e 0x19e41dd83370dca)) (q (w 0xdec0b2841704ba 0xe2435f889d06e2 0xab406c84270dce 0x2c63ef81e48093) (w 0x12614280b30091 0x1d2a085c13503c9 0x9e442841d582de 0x154430e8153089a))) (q (q (w 0x1b1c2f685e90116 0x8fc05b80c50706 0x153433881810de2 0xcdc37284910d02) (w 0x109c1b88165082e 0xdec1c483bb055a 0x1b9c0ea867901c6 0xcde31f85f483ab)) (q (w 0xc7419385471135 0x752201c4030642 0x2cc35f889d0092 0x21cc2194049850a) (w 0x97433c815d03ab 0xdc406c839101b2 0x190430385f10ade 0x226a12ec3d9055a))))) (q (q (q (q (w 0x756071815d03aa 0x240c142c15f11f9 0x17c4303825d03aa 0xedc15686410ade) (w 0xe2435f837106f6 0x226a12ec6d707b2 0x3143fa45479126 0x2cc024825c8d93)) (q (w 0x9760d1856a8093 0x16f2024c0490d15 0x10742de474b882a 0xdc44c087b68fbf) (w 0x12427b86da8fc7 0x81e10381528093 0x142a428c0e51209 0x201a439c47b0a5e))) (q (q (w 0xf6448a45e78bce 0x187432e85e69127 0x1edc24885e90ec2 0x17fc00e880c9147) (w 0x1bec381838308a2 0xb742e385c50e76 0x20361b884470586 0x122459c0cb047d)) (q (w 0xfcc428404989ea 0x1ba437585ff05ba 0x1bae1b889890586 0x1ef417180190179) (w 0x114407280e70c3e 0x111c161875b061e 0x7623adc2ad06e2 0xf643f14851832a)))) (q (q (q (w 0x23d64cf82ea916f 0x174e2f684eb0ba5 0x17da47bc27f0de5 0x124c2b548fd87b2) (w 0x4ac0b9866e9207 0x1f1c02880b706a6 0x176c2238811112a 0x195435783710d62)) (q (w 0x16ba44ac6b9076a 0x26f44ce80eb81d6 0x1b0a482c3b50ef6 0x17ac2d7818100da) (w 0x1dec48280b70182 0x225423b867d1322 0xed443986b70922 0x1abc35c83710d5a))) (q (q (w 0xd3c37545eb8caa 0x11ec23b86b70d62 0x133c35b46c38d72 0x6fc445869b0942) (w 0x7640ee8219040a 0x1ac434d86b6837f 0x81635c875b10de 0x6540da88390d61)) (q (w 0x8020dfc1d9037e 0x1bae02880750fa6 0x1ae41028181037d 0x18fc3b288930d76) (w 0x1c0c2f485cb0d86 0x1a8c1b887b70bc6 0xf6437580b3113a 0x19cc2f580490ce6))))))) (q (q (q (q (q (q (w 0x1ac20dfc0490d5e 0x11ec23b86b71082 0x175c2d4824c840b 0x65423bc0e304fa) (w 0x82449045eb83b2 0x444235846703b6 0x19f40ca83f102ca 0x22741c484770bae)) (q (w 0x5f2104c6a30d76 0x79e0f38111000e 0x60418782090d61 0x1954357889d0bd6) (w 0x82635186bb01c6 0x1f8c0d183dd11d5 0x17bc08845eb8d62 0x11dc2eb81950bd6))) (q (q (w 0x38c102889d0712 0xdc435c80b30d46 0x176c40b85fe8bd7 0x17ac10446c38d62) (w 0x6fc07182050d76 0x1abc32a80b30d46 0x8261b880490d72 0xc3c4da818110a1)) (q (w 0x5d4201430f86e2 0x18e439d82630892 0x124407183710c76 0x7740c0854c8893) (w 0x65422484cd0432 0x76a2a6c49101c6 0x15320f3c1d903ce 0x1a8c0718205113a)))) (q (q (q (w 0x1241b886b90166 0x9b435b84a103ce 0xe2418786b10d36 0x1a8c0df80e3040a) (w 0xdc435786550166 0x1ae435682090a2e 0xf9c00941e78092 0x16bc3a8830f87be)) (q (w 0x132c0b880710682 0x1a04224867d0cde 0x145c05986a3113a 0x12435c86ad0a56) (w 0x128408881950922 0x9b42f7836f0d6e 0x79c02886c30d36 0x8141c482090a56))) (q (q (w 0x2cc35181bf01c6 0xdc435c86af0caa 0x752088c0490d5a 0x1cec2bb87030c0e) (w 0x1edc0eac5ed0bc6 0x1abc0df811107b2 0x12405986a306e2 0x12602486b909e2)) (q (w 0x2032088c75906fd 0xeec15687e31176 0x19e4071838906f6 0x17ec1f8868b02ca) (w 0x227433c827d01c6 0x2cc35f81c10e66 0x25720dfc04904d6 0x11a4099854f0096))))) (q (q (q (q (w 0xd64269835f0b7a 0x1c7c4ac41e782ca 0x1edc08885e3092a 0x13ac0f3843d079e) (w 0x11dc2d481950492 0x1a2c0b287cb0a1a 0xe241bd83bb055a 0x9f42fd83f106e2)) (q (w 0x254a0f3c67901c6 0x68442442058a26 0x7f424a88ea8413 0x1974126851b0a2a) (w 0x178c3b085510e3e 0x9b6286827d0bda 0x6fc36f847503cd 0x1afc0e08733113a))) (q (q (w 0x6fe024826b0166 0xdec345853112d9 0xfc40df83cf0712 0x1b5c28b827d0bf6) (w 0x1ccc33c80e30db6 0x9ac05986bf0382 0x9b43db41bf8092 0x38c13e85fb06e2)) (q (w 0x1ccc44e81bf0cf2 0x1b6c05986bf0382 0x1f2a0dfc04904d6 0xdec1dd841702ca) (w 0x1b9c36b852d0712 0x16f20f3c26b0d16 0x50c188835b0266 0x5c420b843d027e)))) (q (q (q (w 0x1bd405b873084db 0x1a04338840304da 0xe241bd83bb055a 0x1b9c36b80e306e2) (w 0xf3c24886790d16 0x228a136c3d507ba 0x9b41b88311855a 0x1afc0e0889d0e66)) (q (w 0x1b94024826b0166 0x70439981bf03ce 0x6fe024826b0db6 0xdc43db87291311) (w 0xdfc2e9845083cf 0x243c0f387cc84db 0x1cb447e80bb0172 0x574071837107b2))) (q (q (w 0x138c32e85148893 0xacc1bf81110ec2 0x22742244477892a 0xf6423b80b30d7e) (w 0x9ac33c86db037e 0xdc40e080490e66 0xafc4628972837f 0x11de3ee811a8893)) (q (w 0xa6a031c063044e 0x130c293454d843e 0x6fe27b81be8987 0x16a64c482c5102d) (w 0x267c17582bf118d 0x8122d4c3710b52 0x15f422488f30c2e 0x1544cf84b105d6)))))) (q (q (q (q (q (w 0xf541ee83710b52 0x22741be80bb0172 0x1a8c0e087330ce6 0x8160df80490166) (w 0x2624224805d1349 0x1c0c47986510232 0x17b42f185510aee 0x38c1b882ad0ffe)) (q (w 0x19cc44e82050d5e 0x2cc35181c10e66 0x8160df86af0092 0x18742be818504d9) (w 0x1edc0f385e90962 0x2ec0f3c371055a 0x19cc071889d0172 0x2cc35181c10e66))) (q (q (w 0x79a136c1bf0092 0x15dc328811900ba 0x9b41c085ed0aa2 0x38c44e8371040a) (w 0x1a8c0e087330ce6 0x6fc35780490166 0x81629c811a83cf 0x100c26583370de9)) (q (w 0x9dc25a86b70922 0x19f40b284410682 0xdc41e783dd07aa 0x105c35c852b01c6) (w 0x9b625086bb0d5a 0xab413b88a30ff1 0x149413684a106e2 0x9f435d852b082e)))) (q (q (q (w 0x227435781e704f2 0x704399867301c6 0x12435c80b30d46 0x18a0f3c1bf0d5a) (w 0x13c40f3406382b2 0xf640f3c1bf0d72 0x7543db87c884db 0x19cc0f3826d06e2)) (q (w 0x1a8c0e080490e66 0x1260df86b90166 0x1e92059c3b510e5 0x10943ef41bf87ce) (w 0x446156811083ab 0x79e1ef830f1225 0x1e043d8426d87ce 0x9de1ff82bf0cbe))) (q (q (w 0x11a219bc64d0251 0xb0c34a44038942 0xa1e0d982868893 0x8560a982150a4d) (w 0x2442265c12f0d8d 0x171c3e045259332 0x16a6366828c8a73 0x24722e9c803054d)) (q (w 0xf542b545eb82c2 0x12cc24b45ef87ba 0x1ba4271832a8967 0x96a195c4590586) (w 0xd7c22244598516 0x2ce13780b28bf7 0x2322143c265050d 0xf641884639882e))))) (q (q (q (q (w 0x16062c0890e8d87 0x15ba201c2bd0805 0xed422146e992ce 0xcae251832a8dd7) (w 0x222a394c351104d 0xff417547318942 0x24e04981e48ea3 0x13823acc6070855)) (q (w 0x1af23adc341046e 0x2142de46bd845e 0x21609f81430266 0x1462201c1950805) (w 0xa244c24781893e 0x1e964cc81528513 0x4a23e5c81d112d 0x46a133c26701e6))) (q (q (w 0x5bc22247d380a6 0x6dc22c47dd876a 0x1f7e252893288b3 0x1b1a3edc0c90fb5) (w 0x10641d047e380d2 0x90e0b582428ff3 0x2f2150c2a10c1d 0x227414140bd913a)) (q (w 0x120e24189028507 0x4b2307c4850fbd 0xc0d4412d8a1a 0x191616286448353) (w 0x1eb22b8c8550ae1 0xa7c32247df8182 0x168603385a08c8b 0x122406c3711099)))) (q (q (q (w 0x102c3a548178d66 0x1e603c830a8e97 0xc2e4cc882f0fa1 0x20762f6892d0bc5) (w 0x15aa2d6c5ad08b9 0x13ac3dd45118a22 0x11da2a3c0e30a8e 0x802030c06102b2)) (q (w 0x1bdc0e34477879e 0x109414884c2904f 0x20be03781248987 0xa4a420c35b0881) (w 0x18a44254207840e 0x21262fc85f50aa2 0x1e5638188210f29 0x15aa075c0f101d5))) (q (q (w 0x23fc05148218436 0x54a0a3c133028e 0x5f2425c4150122 0x5f60eb890b03da) (w 0x9e425087eb08d1 0x1e5427286f90a32 0x75e38f870307f2 0x51e03d8165028d)) (q (w 0x250a063c0c70f59 0x6cc0eb41ed869e 0x15416286fe83af 0x1eb607087d28f2b) (w 0x23323cac0e10f29 0xde448f47d382b2 0x28e04580a28fd7 0xc0a3b3c0e70ecd)))))))) (q (q (q (q (q (q (q (w 0x36426243038b36 0x131612a8257032a 0x16b2172c7d705c9 0x92e3dd824b09d2) (w 0x15922a3c54709da 0x1fec41c44098812 0xb0c38187650726 0xb0c07185468727)) (q (w 0x9e44c64547833a 0x11e02381528b5b 0x1eee13f821b0535 0x48a117c22f03c9) (w 0x16c4a347d780d2 0x2146072895a8ff7 0x1b76242859f0db9 0x20e429f81fd0599))) (q (q (w 0x11a2166c6dd0b3e 0x167e1b387890662 0x96a36ec2c30b99 0x17429d48558206) (w 0x17961bc85e48a77 0x160e16184bf0b05 0x249a0dcc1b910a9 0x1d942c148558366)) (q (w 0x174302886f8e06 0xb0c3c5843100aa 0x19b60af866c8f17 0xfa241ec2ad1079) (w 0x4ec18684370792 0x23a2439c0a90286 0x13d4359489581f6 0x65c4a048978dc2)))) (q (q (q (w 0xc1e18384969147 0x153a24bc47b1101 0x96425b83951006 0x16a21cac46708d6) (w 0x6ea140c2810346 0x1362338465009a 0x1aba0ddc8bf05ad 0x214a233c6550f42)) (q (w 0xab4429454f8df6 0x220620884408b53 0x1bb2206c40d115d 0x6c1c246ed80ce) (w 0x18442bb80bb023a 0x45a00dc6070e76 0x1514457c11b0032 0x16d4383853d0ca2))) (q (q (w 0x21f42d448bb8b62 0x70c227487d86e2 0x198c33286fb0c4e 0x111c4a684a306aa) (w 0xd447741c38922 0xd561538398806b 0x1ff2227c73110d5 0xf0c16647318a56)) (q (w 0x1c0c3b288750bfe 0x15bc2b6831d0df6 0x115437f811b05ca 0x1a7a18ec2c3088e) (w 0xf0e3548655127e 0x107e20f84191305 0x16ba17dc3df05f5 0xd8446a46ff89ea))))) (q (q (q (q (w 0xbee1f382fa8ffb 0xb72200c72b0801 0xb5a18fc31f0582 0x20f43ac472b865a) (w 0xe1a3acc34f07b2 0x186c2d4438787ca 0x41c185486b8cb2 0x23261d48398918b)) (q (w 0x1d8e1d580f50ec5 0x23ba46ac4930a29 0x46c457865100aa 0xe7a474c53d0b4e) (w 0x2ec25848f381ea 0x1f409d48ff8172 0xdc437485a09207 0xe3c34782488b43))) (q (q (w 0xf641b8848910a2 0x1ec2347c3d507ba 0x13ac34782bf12e6 0x1874229844d0306) (w 0x17a42a887030b96 0x187615685ed0bc6 0x14e61a7883d0a71 0x1b1a1c3c3b1070d)) (q (w 0x14b42b243b18dfe 0x46c49d811c8d1f 0x139427181108dd3 0x1bdc4bb829a8223) (w 0x44608885148dff 0x123d8c0cb11cd 0x1faa473c89d0c9e 0x15220d4c1a90b02)))) (q (q (q (w 0x160a2a4c73b0df6 0x1d943de889b0a76 0x111c30b861f0e06 0x15443745818586) (w 0xf6c219458380ba 0x67422384608c3f 0x2a419980a088c3 0x674161824a8f7b)) (q (w 0xfdc1a187f08497 0x15401c811a8fd7 0x1de616787788fe3 0x17ea437c4070739) (w 0x7ec0ef43e387c6 0x17ee0b087de83bf 0xa82066c0cd070d 0x1b0417183430076))) (q (q (w 0x1e5c3e482ad0f6e 0x15dc3c286b900ce 0x1acc30886090036 0xe1e39d83d902ba) (w 0x1f7e3dd86230b31 0xfb617682f507d9 0xf1c197830d1305 0x147426c86a2865f)) (q (w 0x1c5a1e3c50d0e8e 0x136621f844506be 0x260c3a3c3df0cf9 0x13641af8359120b) (w 0x1ac2487c3b502d2 0x19f2488c6af078a 0x243c375871707ce 0x13660b483b509b2)))))) (q (q (q (q (q (w 0x2dc35784910b55 0x1a8c35888e508de 0xdc41da812d0656 0x1da41f886bb0a1a) (w 0x136435b81690dd6 0x1d0c35583b50a16 0x124278847c825b 0x3dc357432b8d66)) (q (w 0x1adc286832b08de 0xed4285837109b2 0x241207bc7430d56 0x10fc186851f0662) (w 0x4b407b86bb082e 0x3de40783b502d2 0x19f41a083e50fb9 0x19f2096c491104a))) (q (q (w 0x1aec20b843f07ca 0xed427886af025a 0x136435b822302d2 0x19ba096c0f70e66) (w 0x1bac1ad8655044a 0xf9c1ef87171306 0x1ccc26c86b702d2 0x4b609686a901ee)) (q (w 0x18e41a088250d75 0x124433e812d0fba 0x1ccc11183b50d5e 0x3de07b84d90d6e) (w 0x4b61b0835b1305 0x13f43e283cb1305 0x4fc01180830256 0x3240b783b50286)))) (q (q (q (w 0x1d0449786aa8657 0x14544c186590ef2 0xcac1e783e707be 0x13cc35483b50cfa) (w 0x13c4357850d0922 0xbc0b9812a8663 0x86411381dd0cde 0x9b4195402f80e6)) (q (w 0x1aec295836f0cfa 0x1e1417041dd8662 0xb8629784d884db 0x7760ee832b8d6e) (w 0xfc4207887d0d55 0x88c40d84a10a3e 0xcc635884470922 0x67419884d90d6d))) (q (q (w 0x142c35487330cea 0xed4086852b09e6 0x77435884f10d5e 0xdbe366864a8663) (w 0x9f41b782e10bbd 0x1abc08687330cea 0x14340ee86b109e2 0xfba170c3310d76)) (q (w 0x67411186a31066 0x1adc333828d032a 0x1abc1da850b0a5e 0x6043e5436f89e2) (w 0x1a7c039802f03b2 0x199c146819506de 0x14bc35b85df0922 0xcc435d82e10a16))))) (q (q (q (q (w 0x1ac427886af076a 0x141407b402f83ba 0x7661e784f1005e 0xd94095802b0151) (w 0x884337817300de 0x8641da80b30d3e 0x5cc3bd867c8057 0x88c113869f0cde)) (q (w 0xae1da802b0d6e 0x3da0b9c0c90cf9 0xd4c41286bb0a56 0xed4095806f0cde) (w 0x12440b981d90056 0xae27883cf0d5e 0xac0b9c16f0cf9 0x8c0a1402b8656))) (q (q (w 0x20c1b540238192 0x11143e287db0286 0xed4011812b0a0a 0x5bc264802b005e) (w 0x13a438a40238192 0x201c32c861b089a 0x124432a802b8a1a 0x766278802f8d5e)) (q (w 0x8e19580230cf9 0x3da0eec4170d75 0x10d407bc3cf09e2 0xb8620886aa851b) (w 0x19435582010d51 0xa943378407019a 0xd041af83651306 0x14bc34f84450f8a)))) (q (q (q (w 0x13c435783b50166 0x2ce0b7828d0046 0x201c329871f0ee9 0x143433e80b30d6e) (w 0x33627886af03ba 0x16bc43f871b0d55 0x4a405b80c10e9a 0x1a8c33a80ed137a)) (q (w 0x201c32c8741019a 0x19f40b780b30d6e 0x1abc01183b5021a 0x2ce0ee850d09e2) (w 0x19bc32a82250d3d 0x1d342d7806900da 0x5bc4de81290182 0x43433a84f1076a))) (q (q (w 0x19f401186a301da 0x13c43578491019b 0xa3625485ee81db 0x88c10e827d07de) (w 0x13cc35484910a1a 0xfc40ee80b301da 0x1a9435984f10d5e 0x1acc02482e08167)) (q (w 0x13cc35480b30d3e 0x5cc21f40b38656 0x3b607b80b3076a 0xe7407c80ef0b5d) (w 0x3ae01180ea81ef 0x1c5434f861d0199 0x203c1b887ff0092 0x1a940b48127016e))))))) (q (q (q (q (q (q (w 0x1aac28684910d66 0x1adc29586bb01ee 0x8c05980ed0a5e 0x3ac1da84f10d5e) (w 0x1a8a011c0ed09fa 0x41c47140b3851e 0x41407f8354819b 0x3d433940eb873a)) (q (w 0xdf43f886e881db 0x57449f811d0a42 0xd3c352867300ce 0x16442bb869f0446) (w 0x3de31e87850c86 0x5ce2a886270b39 0x776223862b08b9 0x8761ac835f1305))) (q (q (w 0x10fc22284070259 0x10341f38982854b 0x19f40b882a507be 0x13cc35486810cde) (w 0x13c401186730d5e 0x21b40f3843e854b 0x1adc2088165103e 0x19ba0f3c67d054a)) (q (w 0x250a170c681117a 0xd041e1832b8b92 0x1a6c35b849105c2 0x19cc29584f10d5e) (w 0x70427986a90046 0x1240f386aa85c3 0x14ac35982e10d3e 0x2382170c4f30d52)))) (q (q (q (w 0xb1c1714331879e 0x181438f80d686ab 0xf643ac842b0d5e 0x1aba1b7c34f0a1a) (w 0x1c2c38f880701ae 0x143437186070c0a 0xac402e82e686fb 0x1e1406b85dd0d5e)) (q (w 0x1824381871f064a 0x143435986a50c0a 0xdf41e983db069e 0x18640ca882c81af) (w 0x1384250848f02fa 0x20320bec44709be 0x1a6c488432587b2 0x19542e6437d89e2))) (q (q (w 0x5cc33243cb857a 0x15520b9c51b0cd6 0x1aa2203c3f107f2 0x12dc4c1436f86de) (w 0x19f443683df0f72 0xfc410083410882 0x80633980670d5e 0x16ba0ddc1bb10ed)) (q (w 0x1543e6440d81fe 0xec141443580ba 0xe3437a801f0077 0x1cec381838106fe) (w 0xfe421586070c0a 0x1e1c293442b86e2 0x12c045814c889b 0x1244392404b8e56))))) (q (q (q (q (w 0x19bc11384f10d5e 0xd0410e812d0d6e 0x1d1c35c850d079e 0x11f63a386ac88df) (w 0x9e403180e30165 0x4b446986b70cde 0xc3423e8983043a 0x1aec01186730876)) (q (w 0x2ce35c86ad08de 0x1caa10ec32d0e01 0x260c45f887705c2 0x1aec05986ab043a) (w 0xcbc356843708de 0x1caa059c6b9061a 0x22fc43b83670b16 0x2cc213830d065e))) (q (q (w 0xd9a10ec6b905ea 0x12434f42e18d36 0x1acc35883c5086f 0x109c18682e1079e) (w 0x1aac35c82f50166 0x1abc35c880f043a 0xd9a10ec6b909e2 0xb860598427061a)) (q (w 0x1a8c05c81f50451 0x36408381170f2e 0x8a615e82c70ff2 0xdf421dc8170d3d) (w 0xf3c1d683670d56 0x2cc21386b9061a 0xb74114829a88df 0x20f42c580990d62)))) (q (q (q (w 0x1aac1b383690caa 0x21e41c3869f102e 0x15dc39d82630f0a 0x181c30485bb0aa2) (w 0x19cc0ae87910c22 0x13cc35786a908de 0x148c13c821d09e2 0xc3419783cf0682)) (q (w 0xbd435c80b3084e 0x7ac0d983948133 0x22e43518265041e 0x11ec11b84db0942) (w 0xf0a0f5c6bb0a1a 0x145424781eb09e2 0x1824385871f0f0a 0xd9c1b486070c0a))) (q (q (w 0xf3c1a083a50866 0x143417a8427061a 0x2cc0ae80990d76 0x7e401a41eb8d72) (w 0x1944126811b0a36 0x15442bb871f0536 0x1e4430886050b76 0x5c33e83e10d52)) (q (w 0x3fc35182f904fa 0x22fc1ce80d9020e 0x1a4435986a503d6 0x1aec286832f0682) (w 0xd6059815d0132 0x1aa407fc3e10cf9 0xda20f5c3f90dea 0x3640a78155013e)))))) (q (q (q (q (q (w 0x1c7c379827903d6 0xfe421786050e06 0xd040ae80350d56 0x109c186832f079e) (w 0x1aec1e482f50166 0x10ac35540358132 0x19f41f086a9113e 0x26435d80350ce6)) (q (w 0x2cc19783cf0682 0xe941cc40358d72 0x1eb4374893e8133 0x13cc1f441eb80ce) (w 0x109c1868035043b 0x7aa01ac6b90166 0x18442bb869f0d4a 0x57421986090f0a))) (q (q (w 0x8ec249830683d7 0x111c31885bf0a2a 0x160c258853709c6 0x3a416e805500ba) (w 0x18243c286070e16 0x10cc3028703097e 0x1a9435885db02ba 0xee41bd81eb0382)) (q (w 0x2cc213810d0712 0x167a114c341079e 0x75c0d986bb0a52 0xee41bd81eb0452) (w 0x1a8c1c48427061a 0xf3c2198605021a 0x140c059815d0682 0x1dba0ebc0350d72)))) (q (q (q (w 0x14cc19983ed02c6 0x7ae186836706da 0x4e6199813907d9 0xf240aa809f029d) (w 0x9e409c898306d2 0x14a435d83f90de6 0xcbc3cb80d903d6 0x15dc01a8427061a)) (q (w 0x10cc302871f0c22 0x2cc0ae8341079e 0xe4c357409f8d72 0x1aec27886b107f2) (w 0x11ec24b84d31116 0x1ae413280350166 0x55617a821c8273 0x27c34f813906ce))) (q (q (w 0x574219860503ae 0x109c18683cf0682 0x27e35186b90166 0xc34059842702a9) (w 0x10ac35441398d72 0xb8429486bb09e6 0xf3c1a0809f0272 0x27e01a86b90166)) (q (w 0xf3c1fc87a30e45 0x1aec29483668273 0x109c18683410272 0x27c01a86b90166) (w 0xc34059842702aa 0x2641f4409f8d72 0xd9c3c482f50133 0xcb404c4139861a))))) (q (q (q (q (w 0x3aa04cc30d05ea 0x45c05b81630d26 0xe7438e80d90ce6 0x18442bb86910a0e) (w 0x7e414d41558866 0x1a8c13e88b911d2 0x36444f81070ce6 0x182428686b30d4a)) (q (w 0x181438f86110b76 0x76c1e141d78866 0x12c04e888f03a2 0x134c26b8163029a) (w 0xfac0aa86090f0a 0x19cc1d083c906d2 0x10cc0eb839d075a 0x14a435d84d501fe))) (q (q (w 0xd041e780350272 0x2cc21380991306 0x1aac35c830d065e 0x227c3394035813e) (w 0x1aac01a804b82ba 0xcbc35c80b3013e 0x26627986b8806b 0x27620d84211305)) (q (w 0xe0a04fc083062d 0x2ce0c382af003a 0x231207fc2a90fcd 0x1c434c413982c6) (w 0x110c01a843e82ab 0x61e150837e806b 0x40412c41d18176 0x7ae20f88be83b7)))) (q (q (w 0x1d9443a825d08b9 0x111c30386050df6 0x8a62a7863a843b 0x15ec22885cd0309) (w 0x18242ca86fb0f0a 0x1cbc21684af0c0e 0x8ee223815d0a1a 0x28a12ec1050819)) (q (w 0x56c46640438086 0xb8640c82e282b7 0x2242052c08b0149 0x11442e6853b10e2) (w 0x15dc37d85cb0c22 0xc1e223856f0ae6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099350253504691224580),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(13,13023815693936053395461),(17,136904298627225),(21,38387564223369425923514436),(22,8412530502476195242009),(23,8412526015371054645333),(24,59243416400319521383055493),(26,9445746397715736461472),(29,319768769226514436),(30,84929621543246900267909127),(33,7674741838959682355335),(34,1035923583082487951),(35,8191250689517230932103),(36,92915846799445),(37,9187478466034213330977),(38,8781695141205104771240),(39,7305658333200229924999),(48,2287612460463764455441),(49,508940844431228945),(60,8620687650057408584839783952547844),(66,74961518311336082767323284),(73,837764099563708551),(75,69823398966405338145874054),(76,1745076),(78,122609976574132),(79,71334740861516989099909253),(81,7674566190327542120583),(82,7674638256168252833927),(88,1148513574035144861),(89,12545101076194973597733),(94,108097937136992260),(95,2287612460464636952584),(99,990909026748571795),(102,1040449723772100777),(107,7160307138634951643643405071474713),(116,3579082725450534092808),(117,999917878961782916),(118,118209580818456),(123,111530048444004384671277149),(127,1531277205324841037),(133,6420241645857810899091),(136,1711427238807437397),(150,1013429776953016465),(156,67103315912816914985099409),(163,68007870329103000978653317),(164,57732591180710308773789829),(170,62870636635070971340005509),(173,1261061223655587857),(185,38387896273771049448300582),(186,186923755462741),(187,118209647976595),(188,2435213440148293337092),(189,3394583760616229994504),(190,191583959063845219131843301179901071354869380916355140),(194,160531382312964),(195,6896281736338326593711902633803780),(198,1031423831812808852),(199,279245718563225617),(200,113260906021007),(201,1144045712428294318),(211,886453927976558133305177079814),(212,465557787682868470582723969438175038078995),(213,10847144912193109417990),(214,1616848896913981462),(220,127006345191559),(221,77077507502626044578029774),(222,9408839390521353044118),(223,1117016417478754461),(225,4685981958111746572329),(226,886464203846024866999950450725),(228,1072075116632156291904443719688),(231,1333091880732491801),(232,56494339984083571455687906377395773446),(234,140204377366732),(235,41376724596106141341050008305945673760),(236,9187289266466855813205),(237,968375087236694163),(238,31133566412668950641164313),(239,567511831393255463),(241,2287643989510319243286),(242,102266259734690),(243,9445854485756061081780),(244,9445818464106941382829),(245,9408812373322575020167),(246,1657386792527863849),(250,1396146124343336982),(251,25502244956),(256,191583959063849305844147920692665702093267282158067753),(258,2951785314162053398536),(259,76774980719650129333895310),(260,15237289858300710666247),(261,824258249356419222),(262,77077507516117049029140630),(263,131403989049519),(264,68010157747887788702957702),(265,8486358059002946240680),(266,77077876473537963310186646),(270,7159953064510934663018101011398711),(274,508966136084504593),(276,1661887643040653380),(278,12416639145),(279,8892168410377017901201),(285,172881056756119171958687504411251542532100),(289,1148550411231920273),(290,4685909895569302077472),(293,3800421122591674408982),(302,118209580818564),(305,229254953082957),(307,9187451426842921345160),(310,1896059428286267400),(315,572004987136761911),(320,38387896273771052065546287),(321,108099036849946628),(322,193520556802065),(323,1121523315171057833),(324,140200551743650),(326,314470926228545320155580219438),(329,76774980719648480066453646),(331,572010484829167686),(334,32039855016569794759639046),(336,32039670540121858879045636),(337,136349105725449),(338,77380439947313652381941873),(339,896305396087570564),(347,12027736550504854511622),(348,125358554316997),(349,131957302001868),(357,8296352310013454361379438493581316),(358,487322567291523635773375323645597236953154),(362,1715922041267961924),(363,126457663250566),(368,12102064029678308982792),(370,2951794321361308139528),(373,15053020595190753755202),(375,923326993851793540),(377,932334193106534532),(379,9408924972660719100111),(380,986377388634980484),(381,1013431426018992285),(383,1711554781082427469),(385,4132570630350539702318),(387,3133398997232986238582608827015471487254790169),(388,107606942186589563183054925),(389,549700692145365843807141281937),(391,1013431426018943123),(392,508962289404780626),(398,20937612818534210665086773302172762120),(399,13209345994085242626116),(401,1657386792527716423),(402,3579091736499086163988),(404,15100969121),(405,1481746407060275241),(408,9445746397711977652305),(411,74961370638297153993244804),(413,5030592243528567713122289458528404),(414,1477228511097069575),(419,123314603042287727034376258),(422,12987016787981436035104),(426,1477237307189821447),(427,2271892347914856037619194541916176),(439,75263454501215678474494046),(446,631424684559956292908983427113),(461,999917878962077849),(465,1013431976379195575),(472,9798992004),(479,15975263196342934249477),(480,208914457813083),(482,3800484193329906098217),(483,14094433967587627884638),(485,99140329820012491479261209),(488,12987079838376621940768),(491,12986944723789992796192),(497,77380144799408472895103136),(503,4685981961960037007408),(512,262472306053458114634320543810),(513,1044962114592628775),(515,7969885251533315776607),(516,9445881516150925041883),(538,1787965337627672585),(539,810706212882128936),(541,98961885667368),(548,13208440776058035019863),(550,77077876473537963310186650),(551,115461603296707909207728222),(553,1603343596529418276),(556,127005875363990),(557,1612356293946564646),(559,13208364209364596613161),(560,32644797613767974040444964),(561,1835104),(563,107606942758591797379375124),(566,127001042673703),(568,38387305887874955239505983),(571,8153915791976446951432),(575,1117020816129425449),(577,4169455102501000331310),(579,227056332455986),(580,14610298739071461736514),(581,130307430383788),(582,140200014946457),(587,9408961006404734746793),(589,31133566412661804285370376),(590,1540278906014343187),(591,4685972950911753486402),(600,1823994134176776196),(601,4132561623151150727214),(606,1153061708514443439),(607,1540287703248216083),(609,17114456239),(610,57430765657729374349934679),(611,13134536697925339521029),(613,1116979029653635204),(615,1657386792662081584),(631,5192910944804581875748044407046296),(648,38387933149231055402188846),(656,1333091880732508185),(658,9187302802008508219542),(668,508962289740324934),(669,1477236207812550661),(670,3449113),(671,14499618272979467206722),(672,14794766178158820032578),(673,1265563178176782358),(674,1842008532686258180),(675,463918594066292761),(676,15385039471619370156068),(677,3579082725450534387744),(678,1441214007326662688),(680,3547447),(681,14942340130748496445506),(683,3318029),(685,3481873),(686,3547409),(687,65288783476248604302254213),(688,28412966877236173258014740),(689,13208332681418425950249),(690,1153061708514517214),(691,195720251220053),(692,25994340335139282386731012),(693,3911115110478942584878),(696,115457101795692542446780494),(698,3514649),(699,3547417),(700,3318043),(703,3350821),(704,7241075274680326177755466064666630),(705,8376890211578125284721349147959305),(706,3350823),(709,1148554810352263390),(710,14508622639543973983731720),(711,32040334546326975309561860),(712,3547433),(713,15385007946422381330458),(714,26575978542),(715,1008906931979452512),(716,27112849454),(717,27448393774),(720,30528587061574419771236372),(721,3579082725450399875080),(723,3449143),(724,1603340847884836949),(726,1153061707238465599),(727,98965845491844),(733,3547457),(734,136354073264332),(737,15053002578593220976646),(741,3481929),(742,1477219165248233497),(744,1117016417277452433),(745,7342632904284024488068),(746,14610298737421724516418),(747,572008835561480217),(748,202317723639825),(749,126455917502535),(750,56826646987983072070380302455355416580),(751,1080990366486749295),(752,140754602934455),(754,1540282755445891091),(755,114861087454136391097352260),(757,6789163013784072274053),(759,3911128625126249611310),(761,18924920853),(763,27808430166941764950343700),(765,120956816400531),(766,564567155623429272985993978004),(767,1540287703248683030),(769,1878091761571373148),(774,3514721),(775,4169464116847886041154),(777,27808430103891370167156756),(778,27808430103891370167140360),(780,15385071001765033975876),(783,1585320400517701664),(785,122408425186410819356295234),(788,3481959),(789,1616830753696718873),(790,1616862088905768998),(791,1711434935858536525),(793,7674638256168252850309),(794,881516073455075025397207441476),(795,1396163716931960851),(799,3481969),(800,126037305911851280644087876),(802,262470492369517728868474404903),(803,14647012062339038109700),(804,4685909893919564873760),(806,136349710737540),(807,1396163717401862163),(808,1396149973036507155),(810,125356405858373),(811,1531277205727518788),(813,115154353777909426801123369),(815,210015244501047),(816,119688342092277903713206338),(819,1616862092798517349),(822,85771571437601),(826,136901613240344),(827,1477242804882251784),(829,13208332683067693391913),(831,747683310117830710),(832,508962288934526993),(839,1148550411634614494),(842,13208440776058035019846),(844,62870636594536924620849285),(845,140204444623079),(851,14094708658021262041135),(858,9408911456361258516642),(862,8892267488468502978696),(864,12101519022650443505689),(865,508962289740324946),(867,136349240836228),(868,99516339634323),(878,12101528030948404568089),(886,1589793210597842966),(887,828761848849604741),(888,828761848581169285),(889,210015244501054),(890,1540282755446382614),(891,222108462751785),(892,1720444882952806462),(893,3416421),(894,34156213174253781957345348),(895,14906410421715883860000),(897,3383639),(898,2810185),(899,3383607),(900,18740379517029239962648584),(901,3416445),(902,1540278906014556182),(903,10330568524683647590420),(904,14093884496544566927422),(905,1878068120661958733),(906,4501491998276398522450),(907,123710025072820),(908,126457663250575),(909,1531274456680013844),(911,3383679),(912,815239504021577868),(915,1612349146651205702),(916,1477234008655208465),(917,126457864577158),(918,29319919527919614859411478),(919,38387896273767753061204000),(920,140204444491959),(921,12416393256),(922,1085495069048692902),(923,140202162454711),(924,140200082071702),(925,3416405),(926,2892117),(927,29319919527919614859722784),(930,8117346603139205333137),(932,3137857),(933,136354543165644),(934,10268876884),(935,8191061518541202309262),(936,1010197459362780702218998349890),(937,968375087236718727),(938,1873550777474744352),(939,140202229817497),(941,77380144848956861935919185),(942,29319845709414273399390228),(943,210560637861920),(944,3514709),(945,123709488152729),(946,3383655),(947,11437373169107428777991),(949,65289927187903518518485139),(950,3137817),(952,10330424401798990340103),(953,1873559574171746352),(955,999887088273317903),(958,2271904730338006202848682145497134),(959,3449175),(960,945824577910272770929064509506),(961,1724930340168548422),(962,3449161),(965,140212620182001502745039445450184330575897),(966,3137847),(967,38387896201690914952200230),(968,1585320400853270560),(969,34156139337732942207516704),(970,423386195876323335),(971,1261030437799796758),(972,1013430327178879174),(973,1441221703438303264),(974,140203236507823),(975,38387896215219308503482400),(976,107606942218116409841975316),(978,67102135271651103980306574),(979,1400667318371532822),(980,1531278304836354068),(981,1585329197751713824),(982,10330568516987066195975),(983,972895730301067411),(984,68008866570379870677942408),(985,1585329197751697440),(986,1585329197751697433),(987,1531279404817883218),(988,77380144857964065150599372),(989,1441221702901375008),(990,7637744768020833730696),(991,2951794330158475034632),(992,1477236208819634246),(993,1531279404817883156),(995,3984951637365066612804),(996,16711581796),(998,1787965337157812228),(999,38386973855493776128655380),(1000,549700692219197857197966205078),(1001,153933305790481),(1002,1585320401457291296),(1003,55616491349509745386070151),(1004,1481731012152557588),(1007,6490685541978626338274668043378720),(1008,1121500773102297238),(1009,9150274191577006022788),(1010,1265558230038773780),(1012,1261030437799796756),(1013,3579060206902641426454),(1014,62870636653085369849487502),(1015,140203706269879),(1017,72845455256526777146785932),(1018,86321730322579),(1019,210015244632126),(1021,123615875086324775648419849),(1022,8302034751047588880529),(1023,12544812889799421239316),(1024,7969822190145161576581),(1025,109413756493959),(1026,101167216762901),(1027,1711434936194211932),(1028,311992929939422362203222278210),(1029,15385093519763506372644),(1031,16711581780),(1032,3984951637364395507720),(1033,972895730905170070),(1034,1860043277261791270),(1035,98967388610645),(1037,34156213174254881468710950),(1038,12581143367518601535526),(1040,32039854985043497655345193),(1041,101167217582213),(1043,122112428730973285739954184),(1044,828762946817564807),(1045,1040432681274491015),(1047,65287897906426778783719557),(1048,1148541614534877334),(1050,136353871487108),(1051,72846082459336082153635976),(1052,1612345298226176038),(1053,8781650092566125265041),(1054,1878063173799256149),(1055,9445881505701738938530),(1056,77379554490089513927573649),(1057,1720444884831576111),(1058,118761685827767),(1059,13134568224769045602309),(1060,12654930343813439741990),(1061,8301967182756507205777),(1062,29319919527918515347783700),(1063,10330559509787811454981),(1064,14647106643980540108804),(1065,1603340847884836932),(1066,1040435979809628329),(1067,3099350254604404178948),(1068,1603336998922780708),(1069,1477234008655077393),(1070,1333088032240345093),(1071,9408956497308086419646),(1072,10920927381589449711621),(1073,1531274456680013892),(1074,118210252169382),(1075,1153061708514443471),(1076,8892262985418631422092),(1077,1715930838569099349),(1078,77380144799411770892746909),(1079,1013430327178879126),(1081,4401807823767709211526896590880904),(1082,195719848542285),(1083,1148538315999994054),(1085,67103352950413652806238343),(1088,9445746396616157954208),(1089,1035946675980648582),(1090,972878684850626695),(1091,7969822190145161560199),(1092,62870636653085369849487496),(1093,1121527164670107745),(1094,55616491367525793297211525),(1097,572010484829167671),(1098,1148541614467506329),(1099,107),(1100,436899197472735254),(1101,12617964804669589348377),(1102,67),(1104,1261061223655587860),(1105,32038969437725924901666820),(1106,9445881505701805949078),(1107,8302034753247350751377),(1108,1720444884026613847),(1109,9445881516150522241214),(1110,3579082718850914066440),(1111,1261025489527685125),(1112,118761685901462),(1113,828761848245624985),(1114,1441205211233591313),(1115,3800484196078685167638),(1116,1720444884832075831),(1117,8296300305348318085153005750108166),(1118,9445881507353825247377),(1120,29319919473867070730666009),(1121,77379554490089514531528857),(1123,26297162157935633918795784),(1124,1121520017173307590),(1125,1396185707164614678),(1127,72846082666534655126773920),(1128,968373436022988947),(1130,1711434936194138189),(1131,202317723713553),(1132,2695489),(1133,72845344589573134576918664),(1134,68010047175511386971357332),(1135,140200014823574),(1139,767549121592844646420087619588),(1140,8539156906375245416729863193305110),(1141,38387305910397901178683438),(1142,9408924942419719594129),(1143,3911007006491806842884),(1144,4685968444013859741728),(1145,118761685827737),(1146,2150158272886700134584116373004294),(1147,210015244501039),(1148,1116994424628510761),(1149,1720444884026662999),(1150,29319587441460051418726420),(1151,14942245541958624911366),(1152,65288783422205408773849233),(1153,6383294111765882896529),(1155,1477234009930588228),(1156,999917878961954963),(1157,8560118009301034123397),(1158,8744747577974843482260),(1163,4685981958111746310192),(1164,1477237308465479748),(1165,1657386792662114352),(1169,4381493223491685054086858595696774),(1170,77379554490085665703985309),(1172,1441205211233648665),(1173,208914457780309),(1176,122060220711095),(1178,1531279404348096532),(1179,10330424396850718212115),(1180,107605171299158485924904964),(1182,1540300898462031959),(1183,1477224662806372377),(1185,1657386792527724585),(1186,1010265461698437987236542169120),(1187,15089828501747556081668),(1188,855784546662424726),(1191,62267022343057686991650950),(1192,14647034586384019038212),(1194,222109872504895),(1195,104465887043737),(1199,14094852773211485651023),(1200,1531279404482338836),(1201,9408924975959052632247),(1205,828761297550032950),(1208,1044962120432017543),(1209,180326282944580),(1210,855785096552431751),(1211,222108462866487),(1212,1878056576125411410),(1214,1153061707238965410),(1217,119860593524916),(1219,85771570913305),(1220,1540278906819895303),(1221,1603338098971279396),(1223,77380661294707545201705110),(1226,5030592243528567713134934110707860),(1227,6494042131851214160008),(1228,105015642783906),(1229,5192928282916566014320453006631064),(1231,15089819494548301324294),(1233,77380144799411771899764896),(1236,8301863596116518576276),(1237,163),(1238,136351724003460),(1239,828762948294164630),(1244,156),(1246,75263934134592488791523476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55611b816302a9 0x133218bc27d1169 0x119a114c4a30452 0x1bec39d86af0922) (w 0xab424887a0865b 0xb32197c6fb0e76 0xb4c4b842cd88aa 0x31406983b08667)) (q (w 0xdcc1ea859286cf 0x3c607887d686d3 0x1eba1b6c4ed1311 0x4063a98101129e) (w 0x99a0e8c1d10709 0x9321c1c169076a 0xe1e1b880e30f4e 0xe8a1c9c13102a1))) (q (q (w 0x5ac42543958822 0x6f621281bc8747 0x263a181c4850605 0x58c18543b59356) (w 0xf0e15f87ea8617 0x1821e4c2ad0a91 0x19c2c140618442 0x7de0fb859487c3)) (q (w 0xbaa1f5c52d0811 0x38c4a38179090e 0x1a3a0bcc0e101ba 0xd6419f43ed882e) (w 0x102600583b0867f 0x267a206c133025e 0x107e08e811b01be 0xfec33082eb086a)))) (q (q (q (w 0xf5e1a483d6884b 0x1542a2899f126d 0x1cb220fc41f00ba 0x201a215c15d01c6) (w 0xf7c461442f8a1a 0x1c3c47f86fe88a3 0x11762bb85bb0f5a 0x16e02d80bb0231)) (q (w 0x235211cc2391145 0x8e41264305860a 0x227413e84678492 0x57437687b488df) (w 0xa8421a835488fb 0xdcc1ba831f0baa 0x564113879a863f 0xcae19586c086ab))) (q (q (w 0x1b72243c4111191 0xf32249c3710fb2 0x17b21e6c13307be 0x11321dfc947077e) (w 0x88405f444d8266 0x135620e852289a7 0xa72078c16701e1 0xe141c0837306ea)) (q (w 0xeac0778830870b 0xb6e16d875c89af 0x12b4160862b0e4d 0x14fc32e892a89b3) (w 0xadc49a85c10ec2 0xd1401c84570542 0x46443085cd0696 0x18ec2688521099a))))) (q (q (q (q (w 0x88c2b785890b8e 0x19c156832f0922 0x1bdc45185208233 0x1aac27a86d0856f) (w 0x13864cf85c289bf 0x251c029803d0f59 0x23f201ec0bb133e 0x7fc01e8381077e)) (q (w 0x15ac37b892903f6 0xdc40ae82eb0aa6 0x1a8a01ec3f307ee 0x117435d85290bc2) (w 0xfc41fc86b70d72 0x1cec30387d5069a 0x57435286b30bda 0x1aa4355837101fe))) (q (q (w 0x1edc05981c683ff 0x1bdc49481fb00ce 0x1eb447f857d0b32 0x1acc2dd85770b22) (w 0xdc41c0815d0d4a 0x1ada059c6ab0d52 0x251c358858b08fa 0x1ae435d82eb0596)) (q (w 0xfc41fc83f707e6 0x2cc2fc86110faa 0x7fc0ae86a50d66 0xdc41c080bb0172) (w 0x45a059c6a90d56 0xfcc1c582eb133e 0x1eb43ea803d07ee 0x1cec2dd85770c0e)))) (q (q (q (w 0x1aa40ff80b30bda 0x1aac0ae86a50d66 0x45c3fd811c807b 0xbac1a3861e8167) (w 0x71e4a283f707e6 0x7be0f783150915 0x1aa20fdc3f911ed 0x8c33941ff8132)) (q (w 0x20f43c286ad0d82 0x1244268863b0c7a 0x7cc08585ae8597 0x166c019807b00fa) (w 0xbac3e6813f0286 0x211c05c83cf0912 0xcbc30c8175016e 0x1acc348873b0df6))) (q (q (w 0x246a085c4910d4a 0x18ec29085cd08da 0xc5611185890b8e 0xc5433e81710215) (w 0x1ab433780230ce6 0xd3c1a5834506a6 0x88c22586550596 0xdec1ec803c8217)) (q (w 0xb2e07088fe807b 0x7fa18ac15d0f21 0x42e35886b90216 0x1ae401181ed0d59) (w 0xab440741ed8922 0x1bec1a3c8530d72 0x124408581ed0c76 0xc84182855283db)))))) (q (q (q (q (q (w 0x70c32d89550782 0x143434a85df122e 0x124426486a50d66 0x70e111810b08aa) (w 0x5744a180f70f25 0xd3c33981c10446 0x8a433381c281ef 0x70e111810b0922)) (q (w 0xd1a182c3d903fd 0x1cc435c43218c42 0x1644290819d0d46 0x1aec07b86ad0642) (w 0x7b433982230386 0x163a07bc4910216 0x70e0ee80b90176 0x1ac41d485470d55))) (q (q (w 0x1a8c138869b0a16 0x14bc08681c10e62 0xc8607b86b70d72 0x19541cc82bd03b9) (w 0x1aac354840f0752 0x1a8c0ce854709e6 0x124a1a3c6b90896 0x1a9435986550386)) (q (w 0x1cc41a341c38896 0x1ae419084730d62 0x1c5a190c0f70d6e 0xebc194803507c6) (w 0x14bc2ed81c30d52 0x115407b86b70d72 0x1cec2f781d0806b 0x12542e3819f0332)))) (q (q (q (w 0x19c40885cd03ba 0xaf42434199888e 0x1aa432a84d90332 0x1acc01a86ab0132) (w 0x1aec35c844b0d4a 0xea40f340358642 0x5d441041998a5e 0x198c2c8873b0a42)) (q (w 0x22a4238419f8cd6 0x12840ca819f0a36 0xaf4286846508d6 0x65635886a50d66) (w 0x67e24a83dd0e29 0x1ffc1c880bb02f1 0x171439d870302ea 0x1a940ca85cd0b8e))) (q (q (w 0xdc40cf844b0caa 0x1c141c641798a1a 0x5e415f83ff0b9a 0x19540cc86ab06e2) (w 0x1ac423984f30d52 0x1ae419086bb006a 0xd607b86b70896 0x5e635b80f70f91)) (q (w 0xf3c10041958d36 0x13cc27884410d52 0x5e4239852f06ca 0xfc4356866f02d6) (w 0x9f42eb83f900c2 0x151c35881950d76 0x5e608686a301c6 0x71a0cac3f90bad))))) (q (q (q (q (w 0x16e40d0860d1176 0x38c10f892903c6 0x23a430441c382ba 0x38c0ae859b038e) (w 0x1acc35286a30386 0x1c0c38682488387 0x12440741c78e0e 0x83c10941dd8d66)) (q (w 0x80647f838083cf 0x1f22107c235045d 0x1a7c0118673006a 0x664355403583ba) (w 0xea41524199806a 0x66435b80350d56 0x84e47f859883bb 0x4f42e380b70659))) (q (q (w 0x3ac15e807b0f82 0xd0409687990266 0x1a44208816b087a 0xbc1e7867d0d5e) (w 0x13c435786810cde 0x1adc1d480230ce6 0x1aec04c86a90332 0xd435581dd0a56)) (q (w 0xbe12e839c8047 0x12a01ac3f10f3d 0xb5c43b404b8836 0x19ba096c2f50d36) (w 0x75c1a0835102aa 0x1e7c1f8839d0cfa 0x26413e86a907b2 0x1c09686bb0a1a)))) (q (q (q (w 0x55601186ad0096 0x1aa41ce83d90069 0x143404c827d04ba 0xd601186ad0096) (w 0xd435d81eb0259 0x7fa01ac2f102aa 0xaf427886af0a72 0x4b601186ad10ee)) (q (w 0x26435483d903b1 0xd435b812d0d76 0x3b201ac0230d5a 0x101c1cf879f02ba) (w 0x9f428682ed05ae 0x1aa401186ad07b2 0xc1c21240ed8132 0x184c10e80b907ae))) (q (q (w 0xaf40ae823b0c92 0x36407a83990ce6 0xf6435286b31162 0x1ab413e80990d52) (w 0x260c04e83190046 0x13c4357865501da 0x5c00380350d62 0x101a04ec0990d52)) (q (w 0x3b601186ad059e 0x4b62f68577083d 0x15b44cf82090ad5 0x3d4339841f0c26) (w 0xf6432a839d01b2 0x1acc17580230d5a 0x2c17e84f10d4a 0x1e7c1f883fb01da))))))) (q (q (q (q (q (q (w 0x1aa41ec80350c92 0x1ab4286827d0132 0x17aa01ac09d0046 0x19cc33e826f01ea) (w 0x1ab401a809d82ba 0x27435640358046 0x25dc2a6409d8046 0x15421a84b103ee)) (q (w 0x1c2c450811b0172 0x184430385bb0aee 0x12ec3dc40ed8f66 0xb5c39584f105da) (w 0x1a6c29480070732 0x36407686b708f6 0x19cc04c86a9073a 0x1a9435984230eae))) (q (q (w 0x1aec00b80230d5a 0x1ab201ac09d006a 0x181a04ec023060a 0x220a0aac7b3107a) (w 0x1c13280cd020e 0xd604e80350d46 0x1ebc48483350201 0xd413287530b5e)) (q (w 0x4064358110819b 0x108c017c035005d 0x19bc13789008223 0x55c0ae815f0ce6) (w 0x1aec286827d0f3e 0x1ab404e83970222 0xfc406686a30046 0x9741cf402f805e)))) (q (q (q (w 0x19ca017c035005e 0x1834216815d11e6 0x108c35d865f0cd2 0xfc404e80230d5a) (w 0xd442286a2806b 0x1f2422583ca806b 0x5743ea86090f0a 0x1a7c01186ad0ce6)) (q (w 0x1aa401a83f1005e 0x17cc42640cd8132 0x127c2bc837306d2 0x1e7c478860712aa) (w 0x2f2088c50d085a 0x60c171837500ae 0xf243c287b70f86 0x10b430386090e76))) (q (q (w 0x27401186ad0caa 0xfc4017869f0896 0x2643548035057a 0x4ea0ccc0cd021a) (w 0x1bc2d7812f0182 0x1fc02186911246 0x260c337867d06c6 0x6640ab804b02be)) (q (w 0x8c35680f70d6e 0xe5c19a802f0d3e 0xd63e480cd006a 0x10e33980f5073a) (w 0x228c38482950b19 0x41c05d80b90d46 0x19541ce861501b2 0x1aa4033815d013a))))) (q (q (q (q (w 0x1a9435980350132 0x1a7c02180230d5a 0x1e5a017c4f1005e 0x1a943d6811d10ae) (w 0x19c01186ad02ba 0xf601e880e806b 0x13cc27886550d51 0x12e143869e8087)) (q (w 0x1e1448c86b1127e 0x57404e87b30c12 0xd3c021802f0d56 0x26635b80230d5a) (w 0x25dc2ab80790aa5 0x120c1a787b30c16 0x574457815b04f6 0xf640d4800480f3))) (q (q (w 0x22bc02a807907b6 0x14f42d388a10236 0xf0c35286b30efe 0x1ab40ae80e31132) (w 0xf6c2a940798046 0x30630489770f6a 0x3043c2891900f1 0x70c07183c31132)) (q (w 0xd3c04c86a302f2 0x1ab40ae86a50d66 0x10c01786ab0046 0x22dc35440998d6e) (w 0x1aec34d84f30d62 0x1ab435180e3032a 0x26401786ab0046 0x1f52066c4f10d5e)))) (q (q (q (w 0xdc41fc837f0e7a 0x125c35486bb07b2 0x574066826509e6 0xbc35580230d5a) (w 0x1eea04cc0990086 0x1d240fd40cd8e92 0xf434f40f78f76 0xbc01186ad0132)) (q (w 0x125c1be869e807b 0x1ab41ec802f0d56 0x205c35540998046 0x59c133415b805e) (w 0x56c34f80650cde 0x14401e86730d46 0x6660f687c882b7 0x1acc21b803d0ce6))) (q (q (w 0x1f220d4c02f0d56 0x1a6c39986b1078a 0x1aec0d486b70132 0x1ab41ec815b1126) (w 0x19cc01786ab0046 0x158a0adc80f007a 0x92c27584ed035a 0x19cc0cc87328353)) (q (w 0xf6443141ad807a 0x11e424c84da83af 0x1abc25084bd107e 0x20e422f83f10432) (w 0x16443b28815039a 0x56c34885cf0b8a 0xbc35585db0a52 0x19d434d86b1033a)))))) (q (q (q (q (q (w 0x76601e86730e66 0x176c0ec804305c5 0x56c01786ab0d36 0x203a0d6c1ad0d6e) (w 0x1ab40d686bb1126 0x19d401786ab0046 0xad401d41ad807a 0x1dfc1bf83810dea)) (q (w 0xf641b882970e76 0xf1c35486630cca 0xfe401e867309e6 0xbc35580230d5a) (w 0x1adc1a7817a8077 0x1aec1ec83710132 0x13cc021803b0d52 0x1aac0d6815b0d5e))) (q (q (w 0x13c401186ad005e 0xdf40cc86b6805f 0x1aa41ec83ad0d56 0x8c356802f0766) (w 0xe3c00f82828077 0x1cec3bf871b06fe 0xb0c2b886630cca 0xa5c1b782c5057e)) (q (w 0xf64086850d07f2 0x1aa41b880230d5a 0xbc1d686ab0766 0xf614386a2803f) (w 0x7c35d803b0875 0xeb41d986ab0d52 0x1274002401f805e 0x22bc08d82d900aa)))) (q (q (q (w 0x1dfc29e80791142 0x70c1e188990182 0x1acc12080e302f2 0x8c356815d0d4a) (w 0x13c408586ae800b 0x1adc002803d0d3e 0x1aac22a86730d36 0xbc01183b906f6)) (q (w 0x57406b87aa800b 0xee01186ad07f2 0x3dc00e81ab104d 0x16140ca815d0166) (w 0x177421a804b0002 0xd0c17585530baa 0x1dfc30685e50862 0xf4c1ed85770b22))) (q (q (w 0x1cbc33586650cd2 0x11cc44584a111f6 0xfe4351803b0d6e 0x1435d850d032a) (w 0x57435286b30d56 0x115401186ad0ce6 0x11cc38f844e8003 0xdbc3ea86b70c0a)) (q (w 0x1aa401186ad02ba 0x7630383d6800b 0x76c119890b0b5d 0x41c13281b30a4a) (w 0xbaa01dc4730d22 0x15dc131803d883e 0x1a8c45c866b0cc6 0x1ab40ae86a50d66))))) (q (q (q (q (w 0x1f7a021c50d0046 0x255428d866b0b76 0x19c2d183490c46 0x10c199803b0d3e) (w 0x1adc239888b0942 0x1a943598155055a 0xfec28686a902ba 0xe9404e800507ea)) (q (w 0x8c3568673005e 0x1600086bb0f92 0x165410f827b1251 0x16ec00d80ed0c8e) (w 0x6e0ae87b30c22 0x1a6c35b81550f91 0xe9404e86a9000a 0x19cc0ae802f0002))) (q (q (w 0x1aa2000c0230d5a 0xbc1d2809d02aa 0x1601186ad02ba 0x7e42ba85b90f35) (w 0x1a943518043083e 0xee01186ad02ba 0x7a2000c01f0001 0x13ec40181930e56)) (q (w 0x2664145893109fe 0x10e28b810704ae 0x15aa00ec2630039 0xfd417580430076) (w 0x7408883f107f6 0xf641dc81550d6e 0x1a94359869106f6 0x7c339815d005e)))) (q (q (q (w 0x1ac435780230d5a 0xbc28081ff0002 0xc543ad866e8077 0x172c303848f10b6) (w 0xdcc2f4873b0e2a 0x8c356850f02ea 0x10e01785070a12 0x12e1a182c10a95)) (q (w 0x185405582c70ad1 0x90442787970b9a 0x9c42bb85cb00ce 0x10c2f685e90d3e) (w 0x19cc0ae86a502ea 0x1852021c0230d5a 0x1e6163899f05b6 0x10142e5860b0fa9))) (q (q (w 0x1a8c132869f0b9a 0x180403c8307083e 0x12c02182eb0a82 0x1aa435b8655003a) (w 0xe241d2809d000a 0x57401786a50d66 0x8c356801f0ce6 0x10e00086b10d5e)) (q (w 0x182c03cc7b50599 0x2662e285cb0eca 0x10d449c83790b01 0x1b74171853b00aa) (w 0x1a9435985d50132 0x1ab40ae804b088e 0x12543e340998046 0xddc39f40ab8692)))))))) (q (q (q (q (q (q (q (w 0x15fc04c40b387e6 0x1acc02580ab05d6 0x57405984470d4a 0x181204cc0230d5a) (w 0x10b407180e907c2 0x111c1fb83c30686 0x18a430280788157 0xc7203cc5f50e06)) (q (w 0x12fc21a80e9069e 0xbac2ea894700f2 0x26415582b10156 0x57435286b30166) (w 0xb9203cc0230d5a 0x151421a87950852 0x25dc4734099928e 0x18a401a8117034e))) (q (q (w 0x17e42fa85510aee 0x251c04c8003097e 0x16142ea855302ba 0x1a9435983db05d6) (w 0x8c356807907a6 0x12443b282cc8007 0x14ec15888110b8a 0x111c352800300ba)) (q (w 0x1ab403c83db07a6 0x23043c540038046 0xfdc1e1834301c6 0xee42ed837b0006) (w 0xbc35280430d56 0x1ab400f867302ba 0x1ac435784470046 0x38c4b540358002)))) (q (q (q (w 0xf0c001404381b2 0x176c1dc837b0086 0x19cc0ae802f0712 0x1ac401186ad003e) (w 0x1cec0e840038002 0xc542d1860700aa 0x8dc0be404382ba 0xc7c3db405588f6)) (q (w 0x2ec39d87650b96 0x184c2b7856d0ae6 0xada02ec4470f2e 0x74447f85ed0b22) (w 0x185406d80df0176 0x19c39b86a300ba 0xd4433780550d3e 0x14a402580430682))) (q (q (w 0x1aa435b8655003a 0x1aac1d2809d000a 0xec35d80350006 0x57401786a50d66) (w 0x8c356801f0ce6 0x13c400086b10d5e 0xe03e87f28003 0x1ae2002c0c9105d)) (q (w 0xce438c40018002 0x8e20989a2803f 0x258a017c36d0ecd 0x13d43574035896a) (w 0xfe4192403b8db6 0x12e20583cc8087 0xfe020803f04a5 0x246a02ac3d90d05))))) (q (q (q (q (w 0xd84222405d8c76 0x2661b886c280f3 0xe8204ec4f50001 0x552055c2cf0842) (w 0xb400040b387b2 0xf9c1ef800a805b 0xd1416288f48183 0x1bfa06bc32b118e)) (q (w 0x1c2c2f340e98aa6 0x3aa076c4910df6 0x227423340eb8846 0x42e27c800081ef) (w 0x44639483c90b8d 0x208bc0f51025 0xf6432041558c6a 0x45e167811682b7))) (q (q (w 0x5e6047829102a1 0x5ee0bc89030161 0x228a0bec0c5025e 0xc3c153419390c2) (w 0x16c23741958182 0x71c2fc856d0aa2 0xdc413e80e31136 0x3de02d80f68333)) (q (w 0x10220c9c1930a41 0xc3c1ef800f801e 0x4c00741a787ce 0x4e0b88078801f) (w 0xb72015c4910055 0x18ec2e383450646 0x6e1ec801a80f3 0x103409e807b06d5)))) (q (q (q (w 0xc9c20041ab800e 0x1dc442788ee835b 0x15442bb87bb0ca2 0x70e13e889d0b76) (w 0xf7415982d5100d 0xcbc402845283a3 0xaa0ecc2ad0df6 0x76e1ec802b855a)) (q (w 0x200dc89d0035 0xc0430741dd84d6 0x18ca0f4c4cd09a2 0x69410941eb841e) (w 0x35400041ed8346 0x7de211897c81ab 0x2065c0cb0001 0x10640dd41f98fc2))) (q (q (w 0x13dc00041bb85ea 0x6260c4800083f7 0x20ffc6ef0001 0x344000420984c2) (w 0x84e11f800081a3 0x210ec7210001 0x34c000422f8de2 0x316062800081a7)) (q (w 0x2061c0c30001 0x8f400040cf819e 0x8ee13480008467 0x20c5c18b0001) (w 0x208c000423d84be 0x9262468000847f 0x20bbc1770001 0x17f4000424b8c82)))))) (q (q (q (q (q (w 0x6360c6800084a7 0x212ec8d10001 0x157c000425f8ed6 0x82e105800084c3) (w 0x2132c9490001 0x22cc00042678d92 0x9ae42a800084d3 0x2137c9570001)) (q (w 0xd9c00042718f62 0x56e0ad8000850f 0x20bec17d0001 0x274365400183b2) (w 0x146c0d686f283b3 0x32401841ad8a1a 0x84c1e786028063 0x3b2064c49104a6))) (q (q (w 0x24ac2f7856b0566 0x2c2076c4910e16 0x26b418542538e8a 0x94c0a181e100f6) (w 0x14840e481de83c3 0x145c370829b00ce 0x1b9411185910b76 0x186402e41c98d42)) (q (w 0xab424884a1079e 0x9cc36d87ef03c2 0x19c4109841703f6 0x73c0ab81590302) (w 0x88c34e85910392 0x43434586e50d42 0x136240804c80bb 0x190c085805d0d95)))) (q (q (q (w 0x148c25085351236 0x19e4111828f0fde 0x17637286a10db6 0x32440581650dad) (w 0x134250891b0c76 0x118436586df0f3a 0x9cc10981810216 0x1a2c111805d0d7e)) (q (w 0x1b9436d84910d42 0x176211839a809b 0x32604d87770535 0x21b20e4c23d04ad) (w 0x13ac2b141cf82ca 0xf220efc765048e 0x78615686fb10b2 0xd2c38f85110e21))) (q (q (w 0x1bf430b821f068a 0x111c15685a90452 0x18b422d421f8946 0x5ce13e817309ce) (w 0x8a624883d90201 0x22aa080c4910201 0x105c21e42478a5a 0xa2e0fe830284e7)) (q (w 0xa5603d80d30285 0xa5e03480f90245 0x2102152c09d0d41 0x159c36c42a7882a) (w 0x1c403586c68557 0x88c05082b1854a 0xaec0f842b38432 0xade03284d283e3))))) (q (q (q (q (w 0xb7400c80370179 0xf640ec401985ce 0x82e07d820a806f 0x3be07780f90d8d) (w 0x1a2a088c2ad0221 0x108c26f42bb82c2 0xafe26f80f9073a 0x84c36d81810791)) (q (w 0xe820c6c23b031a 0x344d5823d0ba6 0x1a2a11dc0f9000e 0x54c050828900fa) (w 0x86411086710116 0xf5c404842c8143 0xaa40578018859b 0x1c2c39d82ff01fe))) (q (q (w 0x1cec3c2838501d2 0x184430386090b76 0xcc370889d059a 0x2f200cc3d90a2e) (w 0xda432b80ad055e 0x10b442686070e76 0x78a056c37307b2 0xa0c10d827b032e)) (q (w 0x5d41e082af0966 0x1cec38583850cae 0x2b605682e907b2 0x54c05382350511) (w 0xa141a086710116 0x2b400c40af8866 0x6626480330dc2 0x26a019c0a10535)))) (q (q (q (w 0x22c338822100ca 0xcc13c8153010e 0x16ec2ae80190686 0x26ac05786110c0e) (w 0xf6426f80f9021a 0xd742de40198e66 0x22c05381330067 0x19c447688db02f6)) (q (w 0x48400c815f0d16 0xeac36b89ab023e 0x8ec35f83a70d96 0x194064401989be) (w 0x63415282bb0442 0x184430385bb0aba 0x19c40af8351050a 0x3e41ec801901e2))) (q (q (w 0x1b5c1d386cb0846 0x6626f82bf0756 0x88c26785ad0535 0x16ec0c6863f054a) (w 0x10cc30886070c16 0xfa2043c6e5069e 0x94c09980a3061a 0xed4452817b00fa)) (q (w 0x57c345867100d2 0xf6429a808702ae 0x1b2c21180f91356 0xeac1d380190dae) (w 0x2c200cc4df057e 0x21e35e88ed1112 0xa9202ac0550f9d 0x6743df406d80da))))))) (q (q (q (q (q (q (w 0x5dc14b86c68143 0x2b607a888d0196 0x54c0a7808b0995 0x32638f81ac815f) (w 0x924074c09d0cf1 0x994047804481f3 0x19fc20b828f02a6 0x145c0ab8241130e)) (q (w 0x1ce2022c20d01f2 0x1b5a022c045045a 0x574022828f03f2 0xfc4262404581f2) (w 0x7fc0f386d30d6a 0x1b5434b825103f6 0x41c3678597051e 0x95410486d681ff))) (q (q (w 0x8ba07fc28f01fe 0x1a1c2cb80ff045a 0x8b411783b081ff 0x73c26a800a823f) (w 0x48620b852d048e 0x137c1b883110dc9 0x7ec36583cf0076 0x2c4040814307ca)) (q (w 0x48406980090986 0x20c0a1400982ae 0x824004800b0182 0xec4090844d01a6) (w 0x105c083810301fa 0x3e40ae804501fe 0x1fba004c28f02ae 0x3f408f800903ce)))) (q (q (q (w 0x3fc20b828f0206 0x26e407c815d008a 0x2740fd804c8013 0x105c01a828704d6) (w 0x1b92005c28f0372 0x2c4dc4035813a 0x1b5a005c00901e6 0x2c04e804582ba)) (q (w 0x2e124809d0cf2 0x2040a181bd0181 0x1f44143812f0762 0x237c20b817f029e) (w 0x55c14781b908b2 0x264dc80090016 0x274004804501d1 0x3cc41440098492))) (q (q (w 0xe0c345400b847a 0xbe4007400b8016 0x33c06182ef05e6 0x8f400589a91356) (w 0x1b1c0ff89ae8017 0x26f413887f51052 0x32c4d5823d01e6 0x19b4343400b8016)) (q (w 0x48c037802704d2 0x2c11e8157019e 0x2c231402781e6 0x1a141618054808b) (w 0x2214344868b075a 0x19b434680151056 0x32c06880c30e9a 0x3cc11e8009016e))))) (q (q (q (q (w 0x2b419d4015804e 0x2744dc810b0ce2 0x55c022815f002a 0x2e079800b047a) (w 0x1ec11f81470275 0x9e02080a2802b 0x2c231815d01d1 0x5606980148083)) (q (w 0x55c00a809d1359 0x2c07440158082 0x56404e8670808b 0x5600a804d808a) (w 0xfc3a5807f0145 0x22c00189990616 0x1b1a01fc3650d3a 0x1564cc81ff04ce))) (q (q (w 0xfe34e803f04ae 0x15612b869d00a9 0x1f436d82b307dd 0x95c13c899903f6) (w 0x20ac04586df0946 0xfc3728055001a 0x13404e869d0dce 0x240ab8041002a)) (q (w 0x17943e6400d9372 0x34104868a802b 0x4e403e813c807f 0x4cc17c821101a6) (w 0x10440bb810707be 0x13614a80ae8083 0x1fc14a80270d8d 0xe8c0df804d0e96)))) (q (q (q (w 0x502013c36504b6 0xc434814b037e 0xd944cc807d046a 0xa544d68026809b) (w 0xe4c0f54027809a 0x1d2c1d18091135a 0x1561b283e7037e 0x20e09780c5027d)) (q (w 0x19c40268055004e 0x544127814c804f 0x1140ac8026809b 0x55c0068209007e) (w 0x9e00682090d3a 0x13bc026808b0081 0x10610481330816 0x4c1b088810775))) (q (q (w 0x8240d38041001e 0x40436540139356 0xb3c37286df0db6 0x110c1dd81fb1262) (w 0x1054153835b079e 0xfc00581570026 0x82401380090a62 0x824338810b001a)) (q (w 0x1b5c0228159001a 0x1140ae800d0412 0x160b680048013 0x8a005c16d1119) (w 0x3f43fa400d8a5a 0x8e17d81948027 0xa9a013c06f0061 0x27442f403182d6)))))) (q (q (q (q (q (w 0x1062578280807f 0x1df2022c29f09c1 0x440be404d890a 0x1560b1817a8023) (w 0xa92051c16304a5 0x18a42e581c50092 0x262c22582ab0bea 0xdc42ff85f10df6)) (q (w 0x8c41524049855a 0x2be0c482a4815b 0xa92060c4750549 0x8ac15240c5846e) (w 0x1d603a82a481a3 0xa92039c0730549 0x1ac152407180e2 0x3e60c582a480d7))) (q (q (w 0xa9207fc22d0549 0x6d41524101835e 0x4860d982a4823f 0xa920a0c1d30549) (w 0x774152414b8362 0x1de0e0807682a3 0x3140b5c171106d 0xa220bec07b02f7)) (q (w 0x34e06981450292 0x51633882a30ced 0xec2012c02500ed 0x4d405a414980da) (w 0x33c07c8212816b 0x4d63af851a819f 0x4bc09880930761 0x1cd2049c14f02a6)))) (q (q (q (w 0x16a2097c0c10202 0xd64007414f8df6 0x108c147821482ff 0x42412c4189820e) (w 0x9a2084c0ff0296 0x234007418b815e 0x23605280a700fe 0x2961b0835b001d)) (q (w 0x103c10a408d811a 0x91c26a800e831b 0x24400741958a5a 0x12c433800e835f) (w 0x6c6207852d039e 0x62e399818b0161 0x6ce1ea851303d1 0x6d6296840f0ac9))) (q (q (w 0x58c03e80ad0151 0x48414782548383 0x1ac082804e838b 0x85a027c2d3023e) (w 0x404148808f01a2 0x5940c4408f8982 0x107409980548203 0x47e07d81c880ab)) (q (w 0x62603580710761 0x29a0e4c16d11b5 0x29e0b188db035e 0x29c0d7c35d001d) (w 0x1e92053c0c511b6 0xd7404880030842 0xe4d58163020e 0x1ec03e82890125))))) (q (q (q (q (w 0x58c05340939356 0x1c7c37c8934814f 0x2c1d841d38e76 0x1ec1d8400b81e2) (w 0x6240b887bd011a 0x2a403f800e811b 0x6240b885d1011a 0x14b40e7800e80ff)) (q (w 0x265a006c165001a 0x11c498408d81a2 0x2a6255828c808f 0x24c2068c14b04b1) (w 0x11c04b401f803e 0x26ac0f2404782a6 0x3c64d588ec812f 0x2c20eec9ab1331))) (q (q (w 0x26ac3e840b19356 0x4e64d5813883cb 0x3aa0f3c9ab041d 0x26ac0fb40eb9356) (w 0x28e4d580a283d3 0x62a043c9ab010d 0x26ac069418b9356 0x1564d5805481a7)) (q (w 0x7e083801f02a5 0x19c20f5c74b114d 0x1b9410c822700fe 0x14405382a280ff) (w 0x7e615880a683ef 0x14b414781cf0329 0x22f449283ba832b 0x8261b281650a5a)))) (q (q (q (w 0xa4099809f0b79 0x9403b890d027a 0x1f4048816b037e 0xd940b282350fda) (w 0xa63c18518804b 0x1932037c06f0fc5 0x21203bc12700e6 0x21442444091834e)) (q (w 0x28616180a0813f 0x21241bf893d0539 0x49e1618371103a 0x19411080a10dbd) (w 0x110433883eb0682 0x105c2968243001a 0x28620b8194801b 0x40c39c80fd0761))) (q (q (w 0x36402440fd8e72 0x12b416480288207 0xd7c0bf402987fe 0x1a603483b0827b) (w 0x4cc35e81c90065 0x59c3a78293040e 0x5ae38381de8067 0xb8a0bfc2c30351)) (q (w 0x161c02f81cb0042 0xf4401e40218b8a 0x21e0b18086807b 0x5b444382610761) (w 0xf5c01e41958196 0x16d42dc853d0c1a 0x14034403d82ba 0x5aa002c0cb024a))))))))) (q (q (q (q (q (q (q (q (w 0x8404f4069833a 0xa413e8069024e 0xb0c1b8819d0a1a 0x860bf80e501ce) (w 0x12dc04a82d1067d 0x70c3354029882a 0xf541ee827d035a 0x6fc25b883a80d3)) (q (w 0xfc41b287fd03d6 0x175c15e86df0ce2 0x664071854700c2 0x1b8436883bb0d16) (w 0x25613e810d0d96 0x9e412381bf1335 0x1c40be409f8a5a 0x10fc43d802280e3))) (q (q (w 0xeac0658763022e 0xb82011c1650822 0xd6c0d340e5855e 0xfc4221843f0ce2) (w 0x175c298806302ca 0x145c264827d0d16 0x1b44071810d0776 0x12c402c811480c7)) (q (w 0x14f4328859903da 0x16d40d181a50e0e 0x89c14d81e30b62 0x234058405982b2) (w 0x62405280930382 0x1564044408d82ca 0x235c32382c10406 0x18fc07281450136)))) (q (q (q (w 0x16d42db87850ab6 0x19c40ac83530536 0x36406f808d0546 0x5dc025807f081e) (w 0x51c0bc40898992 0x2340e088350162 0x5dc2078189014a 0x162046c04b02ca)) (q (w 0x1b7c04686710112 0xa8410040598dc2 0x1cec31f89770366 0x15cc15482c1058e) (w 0x81417280170ade 0x63406c88350236 0x5641a9805904f2 0x1fc04682a30ce2))) (q (q (w 0x1b7c0bb81650096 0x1fa202cc6e10992 0x32c345407f933e 0x53409980a68113) (w 0x58c082808b00d6 0x24e08586ca80d7 0x6b204dc2990325 0x29639d817504c6)) (q (w 0x22b2053c0370489 0x48c338805107b2 0x5dc06581610016 0x3d439986db055a) (w 0x39634581fb0cf2 0x39e0bb80cb0015 0x3940af868b0ce2 0x39633c873301ea))))) (q (q (q (q (w 0x41630384e512f1 0x45618b88d90e51 0x5c39d8057030d 0x65c1d885b3017e) (w 0x1bdc2cd808b0536 0xfec2a982eb0066 0x29c01b801d07e2 0x22741bd817700de)) (q (w 0x3d413e86490dc2 0x1b6c15681150ce2 0x7ec28b86790d7e 0x1e7c082842c802f) (w 0x39400b868a80af 0x228c3c740178dca 0xdfc0c184ed06ea 0x197c331873b0792))) (q (q (w 0x29e28682ad04fa 0x4ec439813103cd 0xcc04583b100f6 0x141ec80a707e2) (w 0x5dc06580f500de 0x19c400b81570d16 0x22741bd80e5022a 0x19e428b86e10d7e)) (q (w 0x7ec37286db055a 0x3d40bb800a802f 0x5a005c15f0ce2 0x1b5c36d809303b6) (w 0x32c005401783f6 0xce0fc86708017 0x15ac20f876d1085 0xa6c286801d05d6)))) (q (q (q (w 0xfec0ae827d007a 0x1b8444e83d900ae 0x1afc13e815d0c92 0x5c36b81fb0db6) (w 0x2bc04b40178126 0x30c12e821304ea 0x77201ec0cf0762 0x95c1d8805783fe)) (q (w 0x42407f810702ee 0x3ec11e80e680f7 0x8f4084803c8117 0xf633c820b023e) (w 0x60433883d90221 0x8f436d82690116 0x1a2c0fd803d0cf2 0x22e03d868a807b))) (q (q (w 0x5c36b803d005a 0x5e36881fb0126 0xf615a87a9098d 0x29e3318513029d) (w 0x5a061c71f0149 0x6740b94017813a 0x7ec36d40e58946 0x3fc0a5897481cf)) (q (w 0x33606688f6820b 0x1afc345823d1329 0x1b2c33c88930112 0x2552084c0170712) (w 0x10c39682450596 0x1b2c0ae837107b2 0x42c08486c50dc2 0x118c04e801707f2)))))) (q (q (q (q (q (w 0xee0fd803a802f 0x97c09488010291 0xeac399816901ea 0x3a084c0170087) (w 0x1b7c08b81bf119e 0x14433882210936 0x21bc0bb8125000a 0x104404e83ab0196)) (q (w 0x1d8c15e80f502d2 0xec00b809d0d16 0x237207ac0350212 0x8f434581118196) (w 0x5c1d586bf01f6 0x3a407a809d01f7 0x1ac1d840e989be 0x4dc09f406b80e2))) (q (q (w 0x12e425b8097001e 0x236c0f7807d09ba 0x3141b280c102f6 0x15b2038c1fb02e2) (w 0x4741ea83dd0192 0x227400b84270c2a 0x1a9c3cd40c984fa 0x169433185b30b32)) (q (w 0x23fc2be818503c2 0x227415180c90176 0x37c36582ad0dc2 0x5dc208806a8193) (w 0x15bc061856c80d7 0x19c40ac80c90fa6 0x109c08586cb00d6 0x9f4370889d002e)))) (q (q (q (w 0x1ae01d80e90d16 0x70c2f6862102a9 0x227400b842700d2 0x1b0418d82a080d3) (w 0x1e1401e893505c6 0x198c332873b0df6 0x109c1ea83dd035a 0xab4033889d002e)) (q (w 0x92c2c4809a807b 0x37c06d810f007a 0xab4034827d113a 0x15442bb80f6807b) (w 0x16c11c40698cd6 0x16942b7824d1196 0x1b2c01e8069014a 0x1b8444e8017084e))) (q (q (w 0x43412088f904fa 0x3a4035810b007b 0x1e0202dc09d0076 0x1a61ea850d014e) (w 0x1fa42b781d30ad9 0xa404083b080d7 0x11640f280850286 0x1ac03480b70dbe)) (q (w 0x2400b81650d8a 0x1712034c3dd079e 0x10044b985c70186 0x1b1400b842700d2) (w 0x1a61ee83d5055a 0xec418c82950321 0x54c00f81b90ad6 0x1a413c827f10ca))))) (q (q (q (q (w 0x10441e783d507ba 0xe5436581070d8a 0x5c03d816502ee 0x18401c856880d3) (w 0x24409c4039856e 0x104401c86710006 0x1ec0b280090d8a 0x11a001c0170d7e)) (q (w 0x6e40db81e5004a 0xc13c8865003e 0x185405b80bb0172 0x1ec03382ad00d2) (w 0x104444b810d02ca 0x5c1ca86cb020e 0x27434586bf0012 0xe01d80e900b6))) (q (q (w 0x137a00fc4950c5d 0x522001c0350006 0x33c326827104ce 0x1a2c33c80170e66) (w 0x185c43a88ea804b 0x1042eb82c3038e 0x38c36286e1088e 0xec286827d0006)) (q (w 0x93414587f6806b 0xe613e87070e3e 0x19c406382b100e1 0xf940b2856d0fa6) (w 0x1fda023c01701aa 0x1c7c0e3824d0806 0x11c345405b8e0e 0xd436f80c100b6)))) (q (q (q (w 0x1afc001827d01c6 0x1fda01ac02501fe 0x1c7c0e3824d08ae 0xc2447540478e0e) (w 0x10402385e30c2e 0x9f4071803b088e 0xc2eb83710a1a 0x13740f7817a8083)) (q (w 0x11a41b280c50282 0xe1c0ac82bd0ce2 0x13442181fd0f36 0xffc34587f70942) (w 0x7c2d885d707fa 0x1b7c060805b0ca6 0x9f437086c50082 0x1b2c07f86bf01c6))) (q (q (w 0xc012850d006a 0x11e0fd803b002e 0x15ac0d0899f12c1 0x11c3358551049a) (w 0x194c2f1801f05d6 0x10436f80c100b6 0x1b2c2eb83ff07fa 0x38c36286e1006a)) (q (w 0xc01d850d04fa 0xd601280ff0d7e 0x267c1ab82c505bd 0x11e4b087d30226) (w 0x1a6421878d03e9 0x1a43cd82ad008d 0x178c00f82eb11d6 0x16c4329856d0b8a))))))) (q (q (q (q (q (q (w 0x10436f80c100b6 0x9f42eb83ff07fa 0xec00b842701c6 0x1b2c28686c50dc2) (w 0x7e01280030216 0x84c12b80f91359 0xa1a020c105050e 0x7fc10989ad01a2)) (q (w 0x1afc02081dd015e 0x7e01a868b003e 0x20404280290761 0x4fc0a18131012e) (w 0xa606581690bf6 0xe40e6805f10a1 0x1edc2f685e30b22 0x86c0cb8029079e))) (q (q (w 0xff42ea804d03e6 0x9f400b851d1172 0x14340cf82770d16 0x8436f803b06e2) (w 0x1b8435f810b0d96 0x1b14001801f0cf2 0x2f40cb885c8043 0x25840ba802f0ad6)) (q (w 0x164439d877f0c9e 0x19ac33186650aa2 0x1b8413b819f0042 0x9f401d850d0d8a) (w 0x1afc08586cb06e2 0xb8a010c003003e 0x16d41fe87850c8a 0xa6c09a851d03fa)))) (q (q (q (w 0x9e414d8749017e 0x904338822104ae 0x1a2a014c0510012 0x67c014806f0026) (w 0x3cc0448123055a 0x42c365837102d2 0x19e42868021047a 0x7c001803b002e)) (q (w 0x42c04a40138dc2 0x1afc00f8389002e 0x1d42010c0030026 0x1c7c38986f312be) (w 0x16c42d985450e06 0xa6c05d80b901c2 0xdc4110818f00c2 0x1eb400a40298a1a))) (q (q (w 0x15dc3bf8595109e 0x334379866b0cca 0xbe2a1811a802b 0x12c415a87e5109d) (w 0xdc407080dd11fe 0x158402988fe806b 0x1eb447f402f805e 0x17bc38985f70ade)) (q (w 0xd401783ff11d6 0x14341b8827f12aa 0x11da01cc03b0006 0x19c0cf843d06ae) (w 0xffc1fe83bb06ca 0xa400a867107e2 0x143434581650072 0x2408586cb06e2))))) (q (q (q (q (w 0x1b14009810d0042 0x5c213801f0dc2 0x27400183890076 0x4e03b812a8007) (w 0xe04e80030dc9 0x8c345401581ca 0x5c08480150dbe 0x145c00184c90a62)) (q (w 0x5635f867909be 0x137c33c824101f5 0x6aa00ac09d002a 0x110414383b106c2) (w 0x104402781770062 0x87c01586df079e 0x14c41aa867102e2 0x124437085170992))) (q (q (w 0x1b2c13e80030db6 0x7e0fd80170216 0x1c2c3fb80a9085d 0xc2d885b30e3e) (w 0x8401e801e8043 0x9f4345810b0d96 0x227436d86e10d7e 0xcc200fc1fb002a)) (q (w 0x1a2c195802b02ca 0x22c1ca84110d96 0x7c29886db0922 0xc26480170a2e) (w 0x137c04e81fb002a 0x5443998678802b 0x8e04e8024803f 0xe2400b80630d7d)))) (q (q (q (w 0x8c0858003002a 0x7444754017813a 0x3b4331865f0047 0x9f41f784ab0952) (w 0xdc444e86e10d7e 0x42c0ec82230a1a 0x5c01d8003002a 0x15c4d64017813a)) (q (w 0x1b7c090825904aa 0x4312868b0892 0x5407f810b0d96 0x7ec00186db002e) (w 0x1b84010829a804b 0x42c36586db0d8a 0x9411180170012 0xba010c1fb0006))) (q (q (w 0x9bc33c80350046 0x8413c827f12aa 0x1b1437080170012 0x9436d80030a1a) (w 0x5408586cb06e2 0x3ba001c09d03f6 0x10cc09183410d32 0x1a2c00580cb02da)) (q (w 0xa1433880c500ea 0xab4372815b0c0e 0x42c365822907b2 0x1b4433c801f01ce) (w 0x5e02186d6802b 0x5633c86d1002a 0x7dc2d183510065 0xab41ec81bb02ee)))))) (q (q (q (q (q (w 0x1b9408586cb077a 0x1b44373810d08aa 0x540ae842701ce 0x6c04940218006) (w 0x5435f86e10042 0x6c4372401b8d16 0x115436886bf00b2 0x227408586cb002a)) (q (w 0xc00d86d70dce 0x40c36540158d16 0x19e400f810b0222 0x4c08583b68037) (w 0x7c1c4842702c2 0x4e33c80cb002a 0xec445284390bf5 0x1cc03684170316))) (q (q (w 0x1b2c02480d904e2 0x1b5c085816f0036 0x1b9c00a80e70026 0x1a2c0018679003e) (w 0x39c02480928027 0x5435f801301c6 0x5614382128027 0x4c37380ff01f9)) (q (w 0x54345401b8006 0x3fc00d800701f2 0x23c05140078026 0x4bc05a80968027) (w 0x84c07783b1015e 0x1b443738019019e 0xc33c80cb003e 0x5634580070dbe)))) (q (q (q (w 0x2c01b883d0ea9 0x1b941a7801f0db6 0x19e4368801503b2 0x5c085868b03f6) (w 0xe72005c6d10cf2 0x108c075803f01a6 0x42c005810d077a 0x1b4400386df036a)) (q (w 0x5634580030dce 0x2c36d815d0165 0x42c0ec80150dca 0x234338401783f6) (w 0x76400b86d70d02 0x1b4437386db0216 0x7ec00a86e50016 0xcda005c68b0006))) (q (q (w 0x19c403a816704c2 0x1edc39d8607050a 0x19e400f86db076e 0xdc4213838907b2) (w 0x7ec005810b03b2 0x1edc09682ea802b 0xfdc1ec815d003a 0x57444c83d90856)) (q (w 0x42c0ec837101c6 0x1b6c35f800b002a 0x560fd889d0dc2 0x1b9c00383ed0dbd) (w 0x5e00180150dae 0x176406580130ce1 0x41e7863b0d16 0xdc437386df0622))))) (q (q (q (q (w 0x2c3728679003e 0x42c0ec86db002e 0x660fd8003000e 0x6e387832f0add) (w 0x59437380910161 0x2dc009401f8006 0x1a0400d83cf0ce2 0xdc436f86e70622)) (q (w 0x76435f80190d16 0x2c36d80070216 0xc0fd80170dca 0x2b403e81f08027) (w 0xeec05887fd015e 0x4c0ac8671011e 0x1b7c3738017082e 0x4341c480150dae))) (q (q (w 0x1c08580190d16 0x2e00181fb0016 0x3fc37381c50dbd 0x27400180070016) (w 0x21c46d81ae800f 0x762005c16301e2 0xb436b40138216 0x1b9a00ac00703f6)) (q (w 0xc4c04140038006 0x1944564017843a 0x1bc0054019800e 0x62005c0cb00aa) (w 0xf64005867102be 0x19e436d82ad02ee 0x1a2c0fd80130006 0xd3c41e87728033)))) (q (q (q (w 0x6437282230026 0x7ec00386d10db6 0x75200ac6d7002a 0x59c0058011002e) (w 0x19e40ae845c8017 0x1ca4338868b0016 0x17b42f486e50b96 0xab400a81d70132)) (q (w 0x1b6c36286e10d7e 0x4c00380030dae 0x1fc33c400b83f6 0x1f541f9824905d6) (w 0x172c3038907067a 0x17b42f4873b0aee 0x1b8400a81d7003a 0xab400580090d8a))) (q (q (w 0x4c00186d70db6 0x19ea004c1fb000e 0x189431b81cd12a2 0x3b42ca85a50b12) (w 0x129c25284610306 0x1244223819d1036 0x1c1118013000e 0x114409e84428017)) (q (w 0x11fa008c3ab02de 0x7fc17b88350156 0x12c0f481cf001e 0x14b4207801111f2) (w 0x7ec00380030012 0x284345400f8d16 0x3e0018009001e 0xae40778233004d)))))))) (q (q (q (q (w 0xeac0ca87fd000a 0x7ec0b8840f09ae 0x9b431e40058216 0xaf403285d906a6) (w 0xeac002805d0ce2 0x1c37286db055a 0x112002c01303f6 0x14842e6819b033a)) (q (w 0x403c85890b8e 0x1433c88f90232 0xab436286e10d7e 0x2424882230712) (w 0xc36d800f0dca 0x60fd80070026 0x4040de8459003d 0x2dc0b8828f020e))) (q (q (w 0x19e434081190ce2 0x1b143708001112a 0x1b941c486db0012 0x4c0038003001e) (w 0x6fa000c68b03f6 0x5bc20b800d10ce 0x14b435f80010da2 0x1600380090006)) (q (w 0x18420b82090ce1 0x1433c809f01c6 0x1afc00086d10012 0x16003810b0006) (w 0x32c20b879d0145 0x1b7c1b88311079e 0x19c437086c50016 0x1b6c1568491044a)))) (q (q (q (w 0x7ec00380130da2 0x19c06b85a08017 0xf741ea800b0cf2 0x1437284910622) (w 0x2436286e10d7e 0xdc400186db055a 0x1c00980010da2 0xd04139400583f6)) (q (w 0x92433c83bb0656 0x8941e7867102e2 0x28437284910622 0x1b6c1568009000a) (w 0x436883710006 0x7ec0858013000e 0x9d0d16 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R Z2404 u15 15),Z3754⟩,⟨Z290,Z1571,(R Z2699 u100 100),(R Z3948 u14 14)⟩,⟨Z554,(R u37 Z1907 37),(R u122 Z3094 122),Z554⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3501,Z883⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1199 32),(R u79 Z2426 79),Z3783⟩,⟨Z400,(R u37 (R u1 Z1677 1) 37),Z2806,(R Z4031 u60 60)⟩,⟨Z611,(R u37 Z1969 37),(R (R Z3259 u123 123) u125 125),Z611⟩,⟨Z953,(R (R Z2222 u105 105) u123 123),Z3560,Z953⟩⟩,⟨⟨(R u65 Z117 65),Z1341,Z2485,Z3830⟩,⟨Z486,(R u36 Z1771 36),Z2850,Z4086⟩,⟨(R Z721 u94 94),Z2011,Z3325,(R Z721 u94 94)⟩,⟨Z989,(R u37 Z2278 37),Z3644,Z989⟩⟩,⟨⟨Z158,Z1424,Z2630,Z3881⟩,⟨Z521,(R (R u36 Z1841 36) u52 52),Z2911,(R Z4156 u60 60)⟩,⟨(R u79 Z804 79),Z2052,Z3415,(R u79 Z804 79)⟩,⟨(R u85 Z1060 85),Z2362,Z3689,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),Z2411,Z3760⟩,⟨(R (R Z326 u5 5) u15 15),(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),(R Z3954 u14 14)⟩,⟨Z558,(R u37 Z1913 37),Z3098,Z558⟩,⟨Z920,Z2170,Z3509,Z920⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u22 22),Z2437,Z3789⟩,⟨Z405,(R u36 Z1723 36),Z2814,(R Z4039 u26 26)⟩,⟨Z616,(R u37 Z1974 37),Z3295,Z616⟩,⟨Z959,Z2255,Z3578,Z959⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u28 28) u59 59),Z2511,Z3840⟩,⟨Z496,Z1782,Z2859,Z4114⟩,⟨(R u79 Z762 79),(R u36 Z2022 36),Z3331,(R u79 Z762 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z2311 101),Z3654,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1434,(R Z2643 u113 113),Z3885⟩,⟨(R Z538 u15 15),(R u37 Z1875 37),(R u57 Z2926 57),(R Z538 u15 15)⟩,⟨(R u79 Z810 79),(R Z2059 u100 100),Z3427,(R u79 Z810 79)⟩,⟨(R u85 Z1106 85),(R Z2376 u126 126),Z3712,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),(R u79 Z2415 79),Z3764⟩,⟨(R u79 Z335 79),(R u79 Z1599 79),(R u62 Z2764 62),(R Z3984 u26 26)⟩,⟨Z567,(R u101 Z1935 101),(R u57 Z3117 57),Z567⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),Z3515,Z932⟩⟩,⟨⟨Z87,Z1220,(R (R Z2460 u44 44) u64 64),Z3816⟩,⟨(R u65 Z434 65),(R u36 Z1728 36),Z2829,(R Z4043 u26 26)⟩,⟨(R u79 Z647 79),(R u101 Z1987 101),(R (R Z3312 u96 96) u126 126),(R u79 Z647 79)⟩,⟨Z970,Z2262,Z3614,Z970⟩⟩,⟨⟨Z141,Z1375,(R (R Z2565 u52 52) u58 58),Z3868⟩,⟨Z501,Z1810,(R (R Z2885 u52 52) u64 64),(R Z4130 u60 60)⟩,⟨(R u79 Z774 79),(R u36 Z2029 36),Z3339,(R u79 Z774 79)⟩,⟨Z1020,Z2330,Z3661,Z1020⟩⟩,⟨⟨Z179,(R Z1441 u96 96),Z2677,(R Z3915 u60 60)⟩,⟨(R u79 Z543 79),(R u101 Z1891 101),(R u122 (R u121 Z2974 121) 122),(R u79 Z543 79)⟩,⟨Z818,(R u57 Z2067 57),Z3434,Z818⟩,⟨(R Z1128 u94 94),Z2382,Z3718,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2420,Z3776⟩,⟨Z353,(R u32 (R u30 Z1620 30) 32),Z2792,Z4008⟩,⟨(R (R Z589 u28 28) u44 44),Z1958,(R (R Z3232 u59 59) u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨Z943,(R (R Z2217 u105 105) u123 123),Z3524,Z943⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),Z2473,Z3826⟩,⟨Z463,(R Z1759 u100 100),Z2839,(R (R Z4047 u26 26) u60 60)⟩,⟨Z701,(R u101 Z1997 101),Z3318,Z701⟩,⟨Z982,(R Z2271 u100 100),Z3618,Z982⟩⟩,⟨⟨Z152,(R (R Z1391 u89 89) u123 123),(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z512,(R u36 Z1822 36),Z2906,Z4142⟩,⟨(R u32 Z794 32),Z2045,Z3385,(R u32 Z794 32)⟩,⟨Z1039,(R u62 Z2341 62),Z3668,Z1039⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z1553,Z2684,(R Z3937 u60 60)⟩,⟨Z547,(R u101 Z1898 101),(R u122 (R u121 Z2982 121) 122),Z547⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2080 57),Z3447,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),Z2388,Z3724,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1145 21),(R Z2406 u15 15),Z3756⟩,⟨Z291,(R (R Z1579 u15 15) u29 29),(R u37 (R u21 Z2710 21) 37),(R Z3950 u14 14)⟩,⟨(R u79 Z555 79),(R u37 Z1908 37),Z3095,(R u79 Z555 79)⟩,⟨Z899,(R (R Z2141 u44 44) u58 58),Z3505,Z899⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1200 32),(R u79 Z2427 79),Z3784⟩,⟨Z401,(R u37 (R u1 Z1678 1) 37),Z2811,(R Z4034 u26 26)⟩,⟨Z612,(R u37 Z1970 37),(R (R Z3260 u123 123) u125 125),Z612⟩,⟨Z954,Z2250,Z3572,Z954⟩⟩,⟨⟨(R u65 Z118 65),Z1353,Z2486,Z3832⟩,⟨Z488,(R u36 Z1773 36),Z2852,Z4091⟩,⟨(R Z723 u94 94),(R u36 Z2016 36),Z3326,(R Z723 u94 94)⟩,⟨Z990,(R u37 Z2287 37),Z3651,Z990⟩⟩,⟨⟨(R u36 Z159 36),Z1428,Z2639,Z3882⟩,⟨Z522,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2923 57),(R Z4157 u60 60)⟩,⟨(R u79 Z805 79),Z2053,Z3417,(R u79 Z805 79)⟩,⟨(R u85 Z1068 85),Z2366,Z3707,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),(R u79 Z2412 79),Z3761⟩,⟨(R u79 Z331 79),(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),(R (R Z3958 u14 14) u60 60)⟩,⟨Z562,Z1931,(R Z3103 u123 123),Z562⟩,⟨Z923,Z2188,Z3510,Z923⟩⟩,⟨⟨(R u65 Z66 65),Z1214,(R (R Z2456 u44 44) u64 64),Z3791⟩,⟨(R u1 Z408 1),(R u36 Z1724 36),Z2815,(R Z4040 u26 26)⟩,⟨Z617,Z1983,Z3296,Z617⟩,⟨Z962,Z2256,Z3579,Z962⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1365 u28 28) u59 59),Z2541,Z3854⟩,⟨Z497,Z1785,(R (R Z2880 u52 52) u64 64),(R Z4121 u60 60)⟩,⟨(R u79 Z764 79),(R u36 Z2023 36),Z3333,(R u79 Z764 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z2317 101),Z3656,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z173,Z1435,(R (R Z2644 u113 113) u123 123),Z3886⟩,⟨(R u79 Z539 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),(R u79 Z539 79)⟩,⟨(R u79 Z812 79),(R Z2060 u100 100),Z3428,(R u79 Z812 79)⟩,⟨(R u85 Z1108 85),(R Z2378 u126 126),Z3713,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),Z2416,Z3769⟩,⟨(R u79 Z343 79),(R Z1601 u96 96),(R u62 Z2767 62),Z3989⟩,⟨Z576,(R u101 Z1940 101),(R u62 (R u30 Z3178 30) 62),Z576⟩,⟨Z934,(R (R Z2195 u44 44) u59 59),Z3517,Z934⟩⟩,⟨⟨Z88,Z1221,(R (R Z2461 u44 44) u64 64),Z3820⟩,⟨(R u65 Z443 65),Z1729,Z2830,(R Z4044 u26 26)⟩,⟨(R u79 Z648 79),(R u101 Z1988 101),(R (R Z3314 u96 96) u126 126),(R u79 Z648 79)⟩,⟨Z971,Z2265,Z3615,Z971⟩⟩,⟨⟨Z149,(R Z1388 u89 89),(R (R Z2567 u52 52) u58 58),Z3873⟩,⟨Z502,Z1811,Z2893,Z4133⟩,⟨(R u79 Z775 79),(R u36 Z2030 36),Z3340,(R u79 Z775 79)⟩,⟨Z1023,(R u62 Z2332 62),Z3663,Z1023⟩⟩,⟨⟨Z181,(R Z1445 u96 96),Z2678,(R Z3923 u26 26)⟩,⟨(R u79 Z544 79),(R u101 Z1894 101),(R u122 (R u121 Z2975 121) 122),(R u79 Z544 79)⟩,⟨Z821,(R u57 Z2070 57),Z3436,Z821⟩,⟨Z1129,Z2383,Z3719,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),(R u79 Z2421 79),Z3778⟩,⟨Z378,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2795,(R Z4011 u60 60)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z944,(R Z2218 u105 105),Z3525,Z944⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1256 u26 26) u29 29),Z2475,Z3827⟩,⟨Z474,(R Z1761 u100 100),Z2840,(R Z4049 u26 26)⟩,⟨(R Z718 u94 94),(R u101 Z1999 101),Z3321,(R Z718 u94 94)⟩,⟨Z983,(R Z2273 u100 100),Z3619,Z983⟩⟩,⟨⟨Z155,(R (R Z1393 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨Z515,(R u36 Z1825 36),Z2907,(R Z4145 u60 60)⟩,⟨Z795,Z2046,Z3395,Z795⟩,⟨Z1040,(R u62 Z2343 62),Z3670,Z1040⟩⟩,⟨⟨Z284,(R u32 Z1558 32),Z2691,(R Z3942 u14 14)⟩,⟨Z548,(R u101 (R Z1904 u69 69) 101),(R u122 Z3090 122),Z548⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,Z3491,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1140 21),Z2390,Z3735,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),(R Z2408 u15 15),Z3758⟩,⟨Z293,(R u79 Z1591 79),(R u37 (R u21 Z2716 21) 37),(R Z3951 u14 14)⟩,⟨(R u79 Z556 79),(R u37 Z1910 37),Z3096,(R u79 Z556 79)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z2143 u44 44) u58 58),Z3506,(R (R Z904 u22 22) u26 26)⟩⟩,⟨⟨(R u65 Z63 65),Z1201,(R u79 Z2428 79),Z3786⟩,⟨Z403,(R u101 (R u65 Z1692 65) 101),Z2812,(R Z4036 u26 26)⟩,⟨Z613,(R u37 Z1971 37),(R Z3261 u125 125),Z613⟩,⟨Z956,Z2252,Z3574,Z956⟩⟩,⟨⟨(R u65 Z126 65),Z1358,Z2487,Z3833⟩,⟨Z491,(R u36 Z1774 36),Z2855,(R Z4097 u60 60)⟩,⟨(R u79 Z756 79),(R u36 Z2017 36),Z3327,(R u79 Z756 79)⟩,⟨Z992,Z2299,Z3652,Z992⟩⟩,⟨⟨(R u36 Z160 36),Z1429,(R (R Z2641 u113 113) u123 123),Z3883⟩,⟨Z528,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2924 57),(R Z4162 u60 60)⟩,⟨(R u79 Z807 79),Z2057,Z3418,(R u79 Z807 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2368,Z3708,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),Z2413,Z3762⟩,⟨Z333,Z1597,(R u101 (R u85 Z2742 85) 101),(R Z3960 u14 14)⟩,⟨Z565,(R u101 Z1933 101),(R u62 (R u57 Z3106 57) 62),Z565⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),Z3512,Z924⟩⟩,⟨⟨(R u65 Z67 65),Z1215,(R (R Z2458 u44 44) u64 64),Z3792⟩,⟨(R u1 Z411 1),(R u36 Z1726 36),Z2823,(R Z4041 u26 26)⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u101 Z1985 101),Z3298,(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29)⟩,⟨Z967,Z2259,Z3610,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3861⟩,⟨Z498,Z1791,(R (R Z2881 u52 52) u64 64),Z4123⟩,⟨(R u79 Z772 79),Z2025,Z3335,(R u79 Z772 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2325 u105 105) u125 125),Z3658,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z175,Z1436,(R (R Z2646 u113 113) u123 123),(R Z3896 u14 14)⟩,⟨Z541,(R u101 Z1889 101),(R u57 Z2928 57),Z541⟩,⟨Z814,(R Z2062 u100 100),Z3432,Z814⟩,⟨(R u85 Z1109 85),(R Z2379 u126 126),Z3715,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),(R u79 Z2417 79),Z3774⟩,⟨(R u79 Z344 79),(R u32 (R u30 Z1608 30) 32),(R u62 Z2770 62),Z3992⟩,⟨(R Z586 u28 28),(R u101 Z1941 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z586 u28 28)⟩,⟨Z936,Z2205,Z3521,Z936⟩⟩,⟨⟨(R u1 Z91 1),Z1224,Z2464,Z3823⟩,⟨(R (R Z455 u89 89) u105 105),Z1732,Z2837,(R Z4045 u26 26)⟩,⟨Z650,(R u101 Z1995 101),(R (R Z3316 u96 96) u126 126),Z650⟩,⟨Z972,Z2268,Z3616,Z972⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1389 u89 89) u123 123),Z2594,Z3874⟩,⟨Z504,(R Z1813 u100 100),Z2902,Z4134⟩,⟨(R u79 Z776 79),Z2031,Z3341,(R u79 Z776 79)⟩,⟨Z1036,(R u62 Z2335 62),Z3665,Z1036⟩⟩,⟨⟨Z184,(R u85 Z1487 85),Z2680,Z3924⟩,⟨(R u79 Z545 79),(R u101 Z1895 101),(R u122 (R u121 Z2976 121) 122),(R u79 Z545 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2074 57),Z3437,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2385,Z3721,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1189,(R u79 Z2424 79),Z3780⟩,⟨Z386,(R u37 (R u1 Z1666 1) 37),(R Z2800 u126 126),(R Z4012 u60 60)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),(R (R Z591 u28 28) u44 44)⟩,⟨Z945,(R (R Z2219 u105 105) u123 123),Z3545,Z945⟩⟩,⟨⟨Z113,(R u122 Z1329 122),Z2483,Z3828⟩,⟨(R (R Z480 u14 14) u26 26),Z1765,Z2841,Z4054⟩,⟨Z719,(R u101 Z2000 101),Z3322,Z719⟩,⟨Z985,(R Z2275 u100 100),Z3620,Z985⟩⟩,⟨⟨(R u36 Z156 36),Z1422,(R (R Z2618 u52 52) u59 59),Z3878⟩,⟨Z516,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2908,Z4148⟩,⟨(R u32 Z796 32),Z2047,Z3399,(R u32 Z796 32)⟩,⟨Z1041,(R u62 Z2346 62),Z3675,Z1041⟩⟩,⟨⟨Z287,(R u32 Z1560 32),(R Z2696 u100 100),(R (R Z3944 u14 14) u26 26)⟩,⟨(R u79 Z550 79),Z1905,(R u122 Z3091 122),(R u79 Z550 79)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2135,Z3495,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1142 21),Z2394,Z3737,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2409,Z3759⟩,⟨Z300,Z1592,(R u37 (R u21 Z2719 21) 37),(R Z3952 u14 14)⟩,⟨(R u79 Z557 79),(R u37 Z1911 37),Z3097,(R u79 Z557 79)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z2165 u105 105),Z3508,(R (R Z908 u22 22) u26 26)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1202 32),Z2435,Z3787⟩,⟨Z404,(R u101 (R u65 Z1698 65) 101),Z2813,(R Z4037 u26 26)⟩,⟨Z614,(R u37 Z1972 37),(R (R Z3263 u123 123) u125 125),Z614⟩,⟨Z957,Z2253,Z3575,Z957⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u28 28) u59 59),(R u57 Z2490 57),Z3835⟩,⟨Z492,(R u36 Z1775 36),Z2858,(R Z4098 u60 60)⟩,⟨(R u79 Z761 79),Z2019,Z3328,(R u79 Z761 79)⟩,⟨(R Z1010 u28 28),(R u101 Z2304 101),Z3653,(R Z1010 u28 28)⟩⟩,⟨⟨(R u36 Z161 36),Z1430,(R (R Z2642 u113 113) u123 123),Z3884⟩,⟨Z532,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2925 57),(R Z4166 u60 60)⟩,⟨(R u79 Z808 79),(R Z2058 u100 100),Z3425,(R u79 Z808 79)⟩,⟨(R u85 Z1103 85),Z2370,Z3710,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2414,Z3763⟩,⟨(R u79 Z334 79),(R u79 Z1598 79),Z2753,(R Z3983 u26 26)⟩,⟨Z566,(R u101 Z1934 101),(R u62 (R u57 Z3111 57) 62),Z566⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),Z3514,Z926⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R Z2459 u64 64),Z3810⟩,⟨(R u1 Z415 1),(R u36 Z1727 36),Z2824,(R Z4042 u26 26)⟩,⟨(R u79 Z645 79),(R u101 Z1986 101),Z3307,(R u79 Z645 79)⟩,⟨Z969,Z2261,Z3613,Z969⟩⟩,⟨⟨Z139,Z1373,(R (R Z2563 u52 52) u58 58),Z3866⟩,⟨Z499,Z1808,(R (R Z2884 u52 52) u64 64),Z4124⟩,⟨(R u79 Z773 79),(R u36 Z2028 36),Z3337,(R u79 Z773 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2329,Z3660,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z178,Z1440,Z2675,(R Z3901 u26 26)⟩,⟨Z542,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z542⟩,⟨Z816,(R Z2063 u100 100),Z3433,Z816⟩,⟨(R u85 Z1112 85),(R Z2381 u126 126),Z3716,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1180,(R u79 Z2418 79),Z3775⟩,⟨(R Z349 u69 69),(R u32 (R u30 Z1609 30) 32),(R Z2776 u22 22),Z4000⟩,⟨(R (R Z588 u28 28) u44 44),Z1957,Z3211,(R (R Z588 u28 28) u44 44)⟩,⟨Z941,Z2214,Z3522,Z941⟩⟩,⟨⟨(R u1 Z92 1),Z1227,Z2472,Z3825⟩,⟨Z459,Z1737,Z2838,(R Z4046 u26 26)⟩,⟨Z654,(R u101 Z1996 101),Z3317,Z654⟩,⟨Z980,(R Z2270 u100 100),Z3617,Z980⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1390 u89 89) u123 123),Z2613,Z3875⟩,⟨Z509,(R Z1814 u100 100),Z2905,(R Z4138 u60 60)⟩,⟨Z777,Z2035,Z3378,Z777⟩,⟨Z1037,Z2340,Z3666,Z1037⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2682,Z3929⟩,⟨Z546,(R u101 Z1896 101),(R u122 (R u121 Z2981 121) 122),Z546⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2076 57),Z3439,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),Z2387,Z3722,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1191 32),Z2425,Z3782⟩,⟨Z388,(R u37 (R u1 Z1672 1) 37),(R Z2804 u126 126),(R Z4017 u26 26)⟩,⟨Z610,(R u37 Z1961 37),(R (R Z3258 u123 123) u125 125),Z610⟩,⟨Z946,(R (R Z2220 u105 105) u123 123),Z3547,Z946⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1335 u89 89) u94 94),Z2484,Z3829⟩,⟨(R (R Z484 u14 14) u26 26),(R u36 Z1770 36),Z2849,(R Z4062 u60 60)⟩,⟨(R Z720 u94 94),Z2009,Z3323,(R Z720 u94 94)⟩,⟨Z988,Z2276,Z3632,Z988⟩⟩,⟨⟨(R u36 Z157 36),Z1423,(R (R Z2619 u52 52) u59 59),Z3880⟩,⟨Z520,(R (R u36 Z1840 36) u44 44),Z2910,(R Z4151 u60 60)⟩,⟨(R u32 Z797 32),Z2051,Z3412,(R u32 Z797 32)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2359,Z3680,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩,⟨⟨Z288,(R u32 Z1562 32),(R Z2697 u100 100),(R Z3945 u14 14)⟩,⟨(R u79 Z551 79),(R u37 Z1906 37),(R u122 Z3092 122),(R u79 Z551 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2138 u44 44) u58 58),Z3496,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1143 21),Z2399,Z3752,(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
