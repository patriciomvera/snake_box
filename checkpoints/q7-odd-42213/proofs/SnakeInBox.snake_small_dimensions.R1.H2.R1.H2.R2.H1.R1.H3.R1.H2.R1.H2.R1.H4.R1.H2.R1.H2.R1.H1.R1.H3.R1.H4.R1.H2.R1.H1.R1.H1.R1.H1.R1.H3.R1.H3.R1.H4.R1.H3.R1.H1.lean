import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2695618 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 7584211023)) (node (node (lf 6198790635083801870468) (lf 126454307012636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 6375989263) (lf 2039929)) (node (node (lf 47830836371475) (lf 12080144436) (lf 47830836371475) (lf 47830836371475)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 52231030431771) (lf 138553901154406) (lf 52231030431771) (lf 52231030431771)) (lf 106115557138605) (lf 9003074083391570215076) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 14027382981) (lf 13577312605488510992432)) (node (node (lf 1187857) (lf 126454441230366) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 16174948559) (lf 16980598971)) (node (node (lf 118208171532435) (lf 12214689846) (lf 118208171532435) (lf 118208171532435)) (lf 100617327796375) (lf 14832853149) (lf 3391773)) (node (lf 12953297049) (lf 35738356211759) (lf 1108016365720617126) (lf 3424597))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 1794253) (lf 811091)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 14698569875) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 14967038111) (lf 3457321)) (node (lf 1859747) (lf 864796144299262110) (lf 1941739) (lf 3424613))) (node (node (node (lf 13745036271621) (lf 10201423896) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 14832771277) (lf 1859795)) (node (node (lf 99516339626131) (lf 16912769148) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 122609976631495) (lf 17249050817)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311925) (lf 15504023779) (lf 3522869)) (node (lf 125906229469349) (lf 565315) (lf 132507057823949) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 12027664488512300269574) (lf 110620845065368920025317422)) (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 14966972615) (lf 140754200477940)) (node (node (lf 47832446984199) (lf 126455917625396) (lf 47832446984199) (lf 47832446984199)) (lf 1098977826827436180) (lf 16846119067) (lf 3211535)) (node (node (lf 10551960982613777367054) (lf 16644923512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 139101174472877) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 114362498449544) (lf 141303419363565)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 14027432081) (lf 1711436586065690716)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220161190) (lf 16980353181) (lf 3359007)) (node (lf 1253521) (lf 4362592303) (lf 57731273498665) (lf 3490135))) (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 1925327) (lf 2023669)) (node (node (lf 3556941843) (lf 15301640227) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 679957) (lf 9445872510601273245884)) (node (node (lf 10404224882845128286226) (lf 15436636262) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824091) (lf 1827037) (lf 3244331)) (node (lf 29139809902597) (lf 1441187619047702576) (lf 1941613) (lf 3359079))) (node (node (node (lf 9731907719) (lf 138548666662936) (lf 9731907719) (lf 9731907719)) (lf 15906250925) (lf 13758931085) (lf 16980582645)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 999917328870719638) (lf 17248952513)) (node (node (lf 51131384569883) (lf 136353804124246) (lf 51131384569883) (lf 51131384569883)) (lf 33538661785629) (lf 55531981545509) (lf 3473719)) (node (lf 125906229436549) (lf 1614019) (lf 132507057627309) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 13893165191) (lf 1080995317913796814)) (node (node (lf 17043571204103) (lf 92369580261406) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 16040714383) (lf 2056315)) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680295) (lf 6241869853) (lf 3277079)) (node (node (lf 14966841503) (lf 138554572243056) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 13208337187768711561254) (lf 3195211))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 13960249480) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 16174948497) (lf 14020088513050138345532)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653868811560468630) (lf 6376087583) (lf 3178789)) (node (lf 1335331) (lf 4228309039) (lf 66528037642341) (lf 3391835))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 5436448837) (lf 2007219)) (node (node (lf 1677893637) (lf 1925155) (lf 1677893637) (lf 1677893637)) (lf 7084346957107568115856) (lf 565269) (lf 210014908956734)) (node (node (lf 120407060603027) (lf 1925315) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 17248788689) (lf 3457325)) (node (lf 55528894275589) (lf 175926223028272) (lf 68727060930637) (lf 3539303))) (node (node (node (lf 9731907717) (lf 92369446043676) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 1695823) (lf 16980549813)) (node (node (lf 810733705035423876) (lf 126455112319016) (lf 810733705035423876) (lf 810733705035423876)) (lf 1482805) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 12684861595) (lf 15772450916) (lf 12684861595) (lf 12684861595)) (lf 95507501207548606221221916) (lf 13134568226422340206628) (lf 3178813)) (node (lf 1368103) (lf 1613893) (lf 139104127393965) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 127008023109831) (lf 62129856946281)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 62127843418129) (lf 1007707)) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (lf 1396146124410372118) (lf 8389369885) (lf 3490073)) (node (lf 1302681) (lf 9298010295745849426076) (lf 1108016365720846534) (lf 3342667))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 92919873962120) (lf 745539) (lf 1153054011597390000)) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 745555) (lf 141304224522429)) (node (node (lf 10268893333) (lf 131954281152576) (lf 10268893333) (lf 10268893333)) (lf 4228341787) (lf 12913148743045081579550) (lf 3227943)) (node (lf 811043) (lf 106115691372719) (lf 893035) (lf 3514795))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 7315497029) (lf 2023603)) (node (node (lf 3557007381) (lf 16107462768) (lf 3557007381) (lf 3557007381)) (lf 1466419) (lf 6376054807) (lf 17249050873)) (node (node (lf 120409073868947) (lf 16644595832) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 140752388325584) (lf 3391797)) (node (lf 99517413531813) (lf 12953559217) (lf 110016382146554406048989228) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 6375989319) (lf 16712130743)) (node (node (lf 17044108140551) (lf 136350717116456) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136125460) (lf 991257) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 15435915366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 1099008066820260036) (lf 3440961)) (node (lf 56628540153895) (lf 15369609413) (lf 1957999) (lf 3408249))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 1630279) (lf 7584210991)) (node (node (lf 1155085) (lf 10469859356) (lf 1155085) (lf 1155085)) (lf 4228243471) (lf 14027448519) (lf 25233924200)) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 14832853147) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 16107044971) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115557138589) (lf 1099008066820014244) (lf 3227973))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (lf 57727649128487) (lf 13356277897) (lf 13577312605488510795824)) (node (node (lf 10035389090457605750792) (lf 10604077086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35737416622097) (lf 132505178595473) (lf 16846119099)) (node (node (lf 118209782145171) (lf 15772074038) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 139103053766813) (lf 3440925)) (node (lf 1286297) (lf 35738356211743) (lf 9076870067985174806694) (lf 3490133))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 1925325) (lf 811059)) (node (node (lf 1677893651) (lf 1597603) (lf 1677893651) (lf 1677893651)) (lf 106114751766697) (lf 981902380672499858) (lf 9445872513900345000124)) (node (node (lf 17044376608787) (lf 15301640259) (lf 17044376608787) (lf 17044376608787)) (lf 16845873339) (lf 122610245099679) (lf 3522857)) (node (lf 1351717) (lf 860289795624386718) (lf 1958123) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 15771828248) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 15906513101) (lf 1859763)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 118211661586583) (lf 17249018097)) (node (node (lf 981886983952621714) (lf 14362173526) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 8634112179769926238370) (lf 3359031)) (node (lf 125905424130181) (lf 581699) (lf 132507057823917) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 12027736546106338197510) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 16040714439) (lf 16712122612)) (node (node (lf 84023517438318590189256710) (lf 12080472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3457297)) (node (node (lf 10671579287) (lf 16912449643) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 61029808136231) (lf 3293511))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929608) (lf 114362498449544) (lf 132507192107217)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 16174948557) (lf 1711436586065690684)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161174) (lf 139103053652125) (lf 3440927)) (node (lf 1581209) (lf 4362592287) (lf 66528037642343) (lf 3539287))) (node (node (node (lf 4764917767) (lf 10200834072) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 1794243) (lf 2056437)) (node (node (lf 29139004497941) (lf 15302156388) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 6241804357) (lf 8255299647)) (node (node (lf 10404369013426366930962) (lf 876611) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845856923) (lf 17248805073) (lf 3260715)) (node (lf 55528894308389) (lf 1441187619047702576) (lf 68727060930661) (lf 3408231))) (node (node (node (lf 92919001325703) (lf 86871887822876) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 15906611405) (lf 16712114405)) (node (node (lf 702645114753925252) (lf 13087604776) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550856883) (lf 1108007568553951382) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 138552827412566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570810925) (lf 59930430971941) (lf 3506487)) (node (lf 6641602578041397330052) (lf 1630403) (lf 139104127590605) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 15503909063) (lf 1080995317913600174)) (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 8781650092566125265038) (lf 1024123)) (node (node (lf 87421443301511) (lf 138550545711156) (lf 87421443301511) (lf 87421443301511)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3375385)) (node (node (lf 1302685) (lf 138555109113976) (lf 1302685) (lf 1302685)) (lf 139100905906333) (lf 13208364209916567142438) (lf 3244363))) (node (node (node (lf 11074084997) (lf 105562780467216) (lf 11074084997) (lf 11074084997)) (lf 97318121824393) (lf 647245) (lf 1085498367919390896)) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 16174948497) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 6376054863) (lf 3227941)) (node (lf 303139) (lf 4228309023) (lf 62129454227497) (lf 3277149))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 6241787981) (lf 2056439)) (node (node (lf 3556974613) (lf 1335403) (lf 3556974613) (lf 3556974613)) (lf 8855301943827497320616) (lf 6241689621) (lf 210014103650366)) (node (node (lf 120409073885339) (lf 16107044931) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 1810641) (lf 3457327)) (node (lf 88253503491431971867082756) (lf 175926223011888) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 5436465223) (lf 16443547829)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 991319) (lf 3252619)) (node (node (lf 121506572230805) (lf 131956697071716) (lf 121506572230805) (lf 121506572230805)) (lf 95509714816837451367415836) (lf 13134550210374361710628) (lf 3277117)) (node (lf 30239724216359) (lf 6778626117) (lf 8855504637150434525356) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 118211393151111) (lf 62129856946225)) (node (node (lf 783713206245908614) (lf 13087522846) (lf 783713206245908614) (lf 783713206245908614)) (lf 1450033) (lf 1513254010252525584) (lf 1007675)) (node (node (lf 118207768879239) (lf 117659958689846) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036613654) (lf 68725718491165) (lf 3522841)) (node (lf 1302673) (lf 1564735) (lf 1108016365720846502) (lf 3178833))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 96768366002312) (lf 12175328519692063703106) (lf 1007715)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 679955) (lf 139104664395965)) (node (node (lf 10268893321) (lf 136352327729216) (lf 10268893321) (lf 10268893321)) (lf 94905178124558541550665754) (lf 14967070935) (lf 3375401)) (node (lf 1351843) (lf 106115691372703) (lf 909419) (lf 3195235))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 5167947789) (lf 2056419)) (node (node (lf 3556941829) (lf 16643981347) (lf 3556941829) (lf 3556941829)) (lf 3691421747) (lf 5839052823) (lf 141304224751809)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 1859683) (lf 3424565)) (node (lf 95119098552453) (lf 17248559281) (lf 110016824881924623630434348) (lf 3285391))) (node (node (node (lf 10268844169) (lf 13087506460) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 7449731143) (lf 16577781975)) (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 189124053745688) (lf 3350935)) (node (node (lf 1302559) (lf 15772467302) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1099008066820260004) (lf 3473729)) (node (lf 56627600613383) (lf 13758931077) (lf 7584211047) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 56630687948871) (lf 7449927759)) (node (node (lf 15944059559941) (lf 15771861020) (lf 15944059559941) (lf 15944059559941)) (lf 7449600047) (lf 14966989007) (lf 140754200477940)) (node (node (lf 30238650327047) (lf 117659824472116) (lf 30238650327047) (lf 30238650327047)) (lf 1098981675319574692) (lf 14967070875) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 16108052592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 139101174472885) (lf 1892455) (lf 3162439))) (node (node (node (lf 2483134469) (lf 85771570872336) (lf 2483134469) (lf 2483134469)) (lf 10920688686960707141640) (lf 14027382921) (lf 13577312605488242360368)) (node (node (lf 10035389090457605734408) (lf 15771877406) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62126769446959) (lf 1712333) (lf 1135045110511911098)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (lf 135801968320663) (lf 16980353229) (lf 3490077)) (node (lf 1286289) (lf 4362592311) (lf 62129454243941) (lf 3359063))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 1695939) (lf 679987)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 761939) (lf 9445872513899808129212)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 122609976598687) (lf 3162411)) (node (lf 29140078370853) (lf 1581121) (lf 1925347) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 14832738501) (lf 1728691)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 122609976533143) (lf 141303956250817)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 1876069) (lf 3408183)) (node (lf 99517413499013) (lf 680003) (lf 139104396091597) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 100616656707719) (lf 14430101703) (lf 132507192058031)) (node (node (lf 918828892453732493) (lf 10603487262) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 13893165199) (lf 17181909238)) (node (node (lf 87421443301523) (lf 15772057652) (lf 87421443301523) (lf 87421443301523)) (lf 1098981675319459988) (lf 1810525) (lf 3490067)) (node (node (lf 14966579355) (lf 16913358972) (lf 14966579355) (lf 14966579355)) (lf 103915996946589) (lf 13208364209916567371846) (lf 3342663))) (node (node (node (lf 4630814725) (lf 92368640737296) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 13289160840) (lf 141303419347121)) (node (node (lf 1812127763) (lf 11274616867) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 1974481) (lf 1711436586065559612)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107986125593821334) (lf 1826911) (lf 3490079)) (node (lf 1581201) (lf 4228341815) (lf 62129454243881) (lf 3211609))) (node (node (node (lf 4765048839) (lf 10939990040) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 1946361877) (lf 15435874339) (lf 1946361877) (lf 1946361877)) (lf 132504104607913) (lf 761925) (lf 210014909087838)) (node (node (lf 87421711769747) (lf 1925187) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 1827025) (lf 3309867)) (node (lf 55528088969221) (lf 175926223028284) (lf 62129722662989) (lf 3424615))) (node (node (node (lf 10268778631) (lf 10469269532) (lf 10268778631) (lf 10268778631)) (lf 15906218149) (lf 15906480269) (lf 16712114357)) (node (node (lf 810733705035423890) (lf 117659019165736) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282388627) (lf 1108003719927611542) (lf 3187075)) (node (node (lf 10478164998020038557708) (lf 126459138850916) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570810909) (lf 57731139018789) (lf 3522871)) (node (lf 8412490009117514285188) (lf 1728707) (lf 139104127590573) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 14430036103) (lf 1076488969238724782)) (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 1712209) (lf 8389615707)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036711974) (lf 8389369933) (lf 3408153)) (node (lf 10671562897) (lf 7084401006900703232156) (lf 13208364209366475784230) (lf 3260747))) (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 745549) (lf 9445818464107209818288)) (node (node (lf 14161191059) (lf 12214255651) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 1728595) (lf 139105067180253)) (node (node (lf 1677910025) (lf 12885778496) (lf 1677910025) (lf 1677910025)) (lf 4228358203) (lf 6376054815) (lf 3309861)) (node (lf 319523) (lf 4228243487) (lf 66527500738601) (lf 3211615))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 7315529805) (lf 2023651)) (node (node (lf 29139004465157) (lf 1925283) (lf 29139004465157) (lf 29139004465157)) (lf 8855234388183685070992) (lf 1531274456344330260) (lf 1720442135247568958)) (node (node (lf 120407194820755) (lf 16107724912) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 2105565) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 12953575613) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 10268778629) (lf 100066027552796) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 6376005711) (lf 16712130791)) (node (node (lf 17044108140563) (lf 15771959336) (lf 17044108140563) (lf 17044108140563)) (lf 33538661834773) (lf 712729) (lf 3260675)) (node (node (lf 12684861581) (lf 136354743648356) (lf 12684861581) (lf 12684861581)) (lf 106115557187765) (lf 13134568226422339960868) (lf 3375425)) (node (lf 56628003282983) (lf 6778560517) (lf 9298240007368015970476) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 127008023044231) (lf 62129856913457)) (node (node (lf 927828394321764486) (lf 117658348077086) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416622121) (lf 1712335) (lf 8255135803)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 12839492372788972978204) (lf 3277083)) (node (lf 1581215) (lf 35738356244535) (lf 1071983720075411622) (lf 3211601))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 96768365985928) (lf 1695949) (lf 1007699)) (node (node (lf 14161240211) (lf 548899) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 14698602707) (lf 139104127525053)) (node (node (lf 10268876937) (lf 138551351017536) (lf 10268876937) (lf 10268876937)) (lf 12819341499) (lf 14967070879) (lf 3408169)) (node (lf 1368227) (lf 105015911309471) (lf 876643) (lf 3375461))) (node (node (node (lf 13745036271623) (lf 125354526933016) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 7315628109) (lf 2056403)) (node (node (lf 86321931657363) (lf 16644333688) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 52232641470535) (lf 17249050865)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 6913040483) (lf 3473717)) (node (lf 125905692598437) (lf 1153027620231151792) (lf 110016824868412175078228012) (lf 3342703))) (node (node (node (lf 11342585993) (lf 117658213859356) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 5302181903) (lf 16577781943)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 6376104027) (lf 3416479)) (node (node (lf 34636696870935) (lf 131956831289446) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021045) (lf 1062975421309026468) (lf 3522881)) (node (lf 56628540203047) (lf 15369543813) (lf 62129856897103) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 56630687883271) (lf 7449927727)) (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 91277957943850287122137102) (lf 16040730831) (lf 140754200477940)) (node (node (lf 47832447049751) (lf 125356405981236) (lf 47832447049751) (lf 47832447049751)) (lf 1098981675319574676) (lf 14698569883) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 16643981419) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115557073053) (lf 61029942616103) (lf 3211591))) (node (node (node (lf 4630618117) (lf 86871082516496) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929636) (lf 13960265924) (lf 13577312604388730732592)) (node (node (lf 11879456905) (lf 131951999451166) (lf 11879456905) (lf 11879456905)) (lf 35737416605737) (lf 16174948557) (lf 2072701)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 855784546461073558) (lf 14832738461) (lf 3522845)) (node (lf 1581213) (lf 35738356146207) (lf 66527500755045) (lf 3424599))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 1532077) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 1946329107) (lf 14362632278) (lf 1946329107) (lf 1946329107)) (lf 132503030833321) (lf 680005) (lf 9335178535360133824700)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 1004422578034032798) (lf 3195179)) (node (lf 55528357437477) (lf 35738356260913) (lf 2056427) (lf 3539301))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 15906480325) (lf 9224480056518695862450)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 1108007568553951430) (lf 17249018049)) (node (node (lf 33537051025429) (lf 131955757547606) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311901) (lf 57731139264549) (lf 3424567)) (node (lf 125906229502117) (lf 811075) (lf 139104396091565) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 15503843527) (lf 132507191861423)) (node (node (lf 918828892453707908) (lf 10940039198) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 16040845519) (lf 17181909236)) (node (node (lf 100615582834835) (lf 131953475846196) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 8389369947) (lf 3227927)) (node (node (lf 10671546511) (lf 136355548954736) (lf 10671546511) (lf 10671546511)) (lf 139100905971885) (lf 13208364209916567371814) (lf 3162443))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 13960265864) (lf 1153054011731837136)) (node (node (lf 82814444134824463330082835) (lf 11275624488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446957) (lf 1712273) (lf 14020088513050138345532)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220062870) (lf 6376087639) (lf 3522847)) (node (lf 864778000343957648) (lf 4228341791) (lf 66527500754985) (lf 3293529))) (node (node (node (lf 10134560903) (lf 92369177608216) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1679437) (lf 2007251)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 761877) (lf 210014909087806)) (node (node (lf 102814874558611) (lf 1597547) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 2105567) (lf 3326251)) (node (lf 55528894341157) (lf 1441187619047702576) (lf 62129722662957) (lf 3457383))) (node (node (node (lf 11342520455) (lf 10940022812) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 8707854109071898083468) (lf 16980549861)) (node (node (lf 810733704834072708) (lf 125355600674856) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 1108007568553853078) (lf 3195139)) (node (node (lf 10537361557) (lf 15301697636) (lf 10537361557) (lf 10537361557)) (lf 68723570745373) (lf 13134568226422340206660) (lf 3391803)) (node (lf 8412526040113556504708) (lf 1859779) (lf 130307497500845) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 15503777927) (lf 1974385)) (node (node (lf 9961593105863934074886) (lf 105563719991326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 62127843434513) (lf 8389615675)) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036711958) (lf 6241755165) (lf 3424537)) (node (lf 12953313433) (lf 9298023808194401632412) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 96768366002340) (lf 647235) (lf 1153054011731607728)) (node (node (lf 10403111059) (lf 12215148598) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 712787) (lf 139105067180221)) (node (node (lf 1261021641035644936) (lf 15772155968) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124083) (lf 6375989279) (lf 3211559)) (node (lf 417827) (lf 106115691405495) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 6241755205) (lf 2023635)) (node (node (lf 1946329093) (lf 16107044899) (lf 1946329093) (lf 1946329093)) (lf 8855301943827497320592) (lf 1761367) (lf 141304224751857)) (node (node (lf 120409073901723) (lf 16643981379) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 2105553) (lf 3375413)) (node (lf 88255274414894044026257412) (lf 12953575601) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 11342520453) (lf 105563585773596) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 7449747535) (lf 16712130775)) (node (node (lf 30238247673875) (lf 131952670539816) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125476) (lf 8120885273) (lf 3293443)) (node (node (lf 14832607389) (lf 138553766936676) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 130307497681061) (lf 3408193)) (node (lf 30239321546759) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 8486466157489704943750) (lf 13577312605488510992464)) (node (node (lf 927837191354310790) (lf 125354929586206) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941189333009) (lf 16174948559) (lf 16980599003)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 16980353243) (lf 3293467)) (node (lf 10537345169) (lf 4362592315) (lf 1108012517094375590) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 15771762704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 1679555) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 1597475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 14430134419) (lf 9445872513900345131228)) (node (node (lf 84122707067016) (lf 14362001475) (lf 84122707067016) (lf 84122707067016)) (lf 12685107379) (lf 14967038159) (lf 3424553)) (node (lf 1466531) (lf 105015642808479) (lf 1007723) (lf 3391845))) (node (node (node (lf 22541666164743) (lf 126454038577176) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 14027432133) (lf 2056371)) (node (node (lf 99516071190675) (lf 16912449571) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 12617996332616565440534) (lf 141304224686273)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 99517145063557) (lf 1597507) (lf 139104396091621) (lf 3375473))) (node (node (node (lf 11342651529) (lf 125354795368476) (lf 11342651529) (lf 11342651529)) (lf 3154436111) (lf 7449862223) (lf 16577650871)) (node (node (lf 30238650327059) (lf 105565196386356) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 8255168603) (lf 3449251)) (node (node (lf 52228882915351) (lf 136354877866086) (lf 52228882915351) (lf 52228882915351)) (lf 139100906021021) (lf 1099004218327990436) (lf 3547567)) (node (lf 56628540137479) (lf 125907840311429) (lf 62129856897071) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24924cac3a30799 0xcba4cbc91f0b56 0xc32193c3270cb2 0xe34181c3030ca2) (w 0xcaa0f2c0e903ca 0x1a4c368430d85ca 0x1efa4ccc3b3065f 0x266e3f087bf9016)) (q (w 0x1b16364864b0d89 0xb6c364c0d305f1 0x267e40b87a4933b 0x20224d0c8170ec5) (w 0x11940bc49a39016 0x19342c149a588d2 0x7cc18a457d8afa 0x1d240ea82410762))) (q (q (w 0x1bc437686f30e62 0x1b3a2c1c0070dd6 0x2cc0ad49a78bf6 0x18fc18b416f82de) (w 0x1dac4d5c6d11353 0x1ea437f87011036 0xb6c18b49ad8f4e 0x20524d8c107135f)) (q (w 0x26d640389b3902e 0x14d44dbc6ad0da2 0x44c00d49b98d26 0x195c277410d821a) (w 0x14fc206811389d2 0x13be066813689d3 0x1aa44ddc9a30fc1 0x32c17c49bd8c3e)))) (q (q (q (w 0x2706322835f137f 0x270e38288150da5 0x243c48985df120d 0x19b43388992938b) (w 0x1b64373893c938f 0x272e32986be9393 0x1c824e6c55d0b19 0x205c3fb47219016)) (q (w 0x19a434749cf902a 0x274e48989d18db2 0x270c3ba49d59222 0x67449d49c38792) (w 0x1ff439149d79152 0x202c3bb49d98eb6 0x1a3c324868c93b7 0x1a3e40287908d1b))) (q (q (w 0x191a4eec4ad0ab1 0x1a2a3f5c7050fd6 0x205436849df8cea 0x1d6a4f0c7750e0a) (w 0x16ac31249e38ffa 0x6ac0cc889693cb 0x27a64d0875693cf 0x202c3cf49eb862a)) (q (w 0x19ec107859e8f3f 0x24cc48a89ed8826 0x167a4f7c92f11ce 0x27b442749f18826) (w 0x27b6429885f10b6 0xf244f9c9db0eb1 0x27de33f832a93eb 0x1b324fcc41309d9))))) (q (q (q (q (w 0x27ac17d49fb8d26 0x27f600f82fa93d7 0x1e824ffc6690d11 0x135439187a18ffa) (w 0x15042754a0182da 0x281634986ce9407 0x7640f0897104a9 0x10540894a078376)) (q (w 0x282e1d286d09413 0x205c3ba4a0d8d26 0x28463ba83d0941f 0x1b3c509c8150e0a) (w 0x285e40b8806942b 0xbfa50cc9a10ee9 0x286e1e4877913c6 0xc52161c2c304a9))) (q (q (w 0xf4213fc28304fe 0x1d8c18a4283874a 0x287e16d82fa943b 0x1f24510c8170fbd) (w 0x19b433489129447 0x289e33c868a944b 0x1b12514c63f0d9d 0x1c043924a2b8bbe)) (q (w 0x1d343db87968e4b 0x1a22516c2410876 0x19a44884a2f8cee 0x8341964a318ce2) (w 0x28d633c86889467 0x6a51bc2e9060d 0xe143614a39882a 0x1d3a51ec6711477)))) (q (q (q (w 0x27aa3a7c2410df6 0x193c27649eb85b6 0x1d6440587f8947f 0x290e02c82389483) (w 0xcaa522c20d064d 0x190c2b94a4785da 0xe4433886c29493 0x1c3e3fa870e9497)) (q (w 0x10ba526c5fb0da5 0x952527c42d08be 0x202c3ac4a5184ca 0x23744ac801a94a7) (w 0x29562f286c492b3 0x1ee43af452b8a56 0x16c442e4a578f46 0xbb400d4a5990ca))) (q (q (w 0x83c33e85a094b7 0x297e1c8830694bb 0x2052530c207064d 0x284c3694a63941e) (w 0xf4a533c5fb14cb 0x16944de4a6993e6 0x29ae34985cb0bf6 0x29b617e864509a9)) (q (w 0x23fa537c7b90f45 0xfac51c4a718356 0x29ce0d5892e9473 0x29d6089854d085d) (w 0x293253bc66509d9 0x29e63de8705102a 0x8e253dc54f0d85 0x1b1253ec1bb037a)))))) (q (q (q (q (q (w 0x1ff43fd4a7f8b92 0x1a0c541c7791503 0x2822543c3d1150b 0x15040894a898a76) (w 0x2a3640b87c89517 0x1a643684a8f8f7a 0x2a4e2ef862e9523 0xcb254ac6dd095a)) (q (w 0x1b4254bc6570cca 0x1a7c2854a998c7e 0x2a7633283049537 0x156254fc5250d85) (w 0x1d341204aa18a4a 0x288651088148e9b 0x1b3a53ac41314e9 0x84411d4aa39442))) (q (q (w 0x2a9e2948a4a954b 0x18da554c48b0c29 0x119c3174aab8dd2 0x105c52d832c955b) (w 0x1afa52dc20f0cfa 0x5442854aaf8ca2 0x17e43694ab18982 0x1b4431f82fa9567)) (q (w 0x1c1437e88150eb2 0x163255ac7750eee 0x18e255bc7050f92 0x269a55cc5e7058e) (w 0x1bf43b24abb9426 0x2af616d8759062e 0x226e447889b0035 0x2afe08b811b0222)))) (q (q (q (w 0x231c4a0810d1139 0x19fc196410d957e 0x6f40df88b7157f 0xb943388a5e9583) (w 0x2b0e166823a94bf 0x2032562ca190799 0x1ff440649e393c6 0x2b264f186ac958f)) (q (w 0x29a417f4acb85fe 0xf32534c1cb0566 0x1bf43bb8acd874a 0x2b3e16d82f90eb2) (w 0x1bfc349880d0d59 0x1a4c35646ff8eb6 0x2b4614d83d28eb7 0xc4a569c6930d55))) (q (q (w 0xc4e1d189951432 0x1ab418a89a1100d 0xc5256ac693074a 0x1c143b18ad7874a) (w 0x2b6e3ba83cc95b3 0x2b761d28ac50629 0xf344edc9db1011 0x1d64405873c95bf)) (q (w 0xacc2d982f7044e 0x30409f4ae18396 0x1cfc3fe877895c7 0x2b9e23385f495cb) (w 0xa0c574cad90ee9 0x1a8e351866695d7 0x2bb621d868f0fb1 0x1ff43d34aef8c12))))) (q (q (q (q (w 0x206c3fe87668f4f 0x2bc636883150ecf 0x1d24579c7f50de1 0x9b42fa4af5800e) (w 0x8f257bc5790afe 0x2be62fa826904da 0x1cfa57dc38f04a9 0xdf457d473f8ffa)) (q (w 0x1c579879295f7 0x20243564af38876 0xb6c17b4afd8dfa 0x2c06172830895ff) (w 0x15e250ec7051439 0x1a843334b038bd6 0x190c18a4b0585de 0x2c2616d8314960f))) (q (q (w 0xe4e1bf839304a9 0x1be2585c1cb0ae5 0xba405f46f98df6 0x9a43168ae68df7) (w 0x7842bd823d0afe 0xef413582548c5b 0xb941868309060e 0x1ea63dc87a895cf)) (q (w 0x1b4251bc0e1146d 0x72c1134b0d8d22 0x952588c5b3161f 0x3a452f4b1385d6) (w 0x2c5e34986a8962b 0x2bc258cc3a51611 0x19ac3424af1874a 0x24742e589249637)))) (q (q (q (w 0x27ce4f983cc963b 0x9a43174b1f85f2 0x2c8631785f70c6e 0xf4c591c9db0d55) (w 0x174c3554b2586c2 0x2ca630d86aa964f 0x1c6a595c0c102f1 0x172c592471b8e06)) (q (w 0x3344394b2d8566 0x2cc63368686965f 0x1a599c7a11019 0xf72378c6f30de2) (w 0xc6a379c28f0512 0x12f43514b3581e6 0x2cde22c86a88d47 0x6f41098b130655))) (q (q (w 0x2ce617283049627 0x1db23a1c7030e85 0x82c12a4b3b8e06 0x2cfe0698a1e967b) (w 0x9025a0c7030ec1 0x79c59c4af595ea 0x1d263a482409687 0x10ea5a2c63b0add)) (q (w 0xdd412a47938f26 0xe341bd825486eb 0x2d1e4ed86b2871b 0x9523f2c7e70fc9) (w 0x12fc58242c5858a 0x2c461598b10960b 0x1df431387030fd1 0x2d2601c83068e07))))))) (q (q (q (q (q (q (w 0xbea5a5c26b060d 0x34c5974b4d81a6 0x2d3e31f8a0a965f 0x1c143b1881515ae) (w 0x2d462f6857a8e0b 0x1a5a9c0fb0635 0x2d4a375c6ed0dd6 0x72c4bb46ed8766)) (q (w 0x1d025aac66b144a 0x6dc5a64b578fce 0x20243ad4b598366 0x2d763bb8b5b8dfa) (w 0x15fc4984b5f959a 0x1c5a5b0c1c30396 0xbac1a647178ffa 0x2d961d1831a96c7))) (q (q (w 0xc623d2ca0f0f49 0xecc4dc4a0f85b6 0x1c06380881096cf 0x1ab25b4c6510655) (w 0x2db617c8b6b8c7e 0x1bf637e87591012 0x2fa3acc2d90655 0x1a4c3574809829a)) (q (w 0x2db25b7c5c90d5f 0x1cea408c8110ebe 0xe8c5844b71902e 0x27ce4f982f696e7) (w 0x1aaa5bac5cb0d51 0x1ed25bbc5d306d6 0xf3a347c43b0d1e 0xac41e94b79856e)))) (q (q (q (w 0x2df61b6887696f7 0x1d0435587e7101d 0xd845708b110c7e 0x19b434547418b96) (w 0xdd61c0837495c3 0x18825bfc26b072d 0x24125c0c6cd1442 0xbe25c1c85109ea)) (q (w 0x286418d4b8593d2 0x119c2bd4b8787a2 0xcc2184b898afe 0x2e361b383d29717) (w 0x1d8c5c7c8170f79 0x14d41d586d08ec7 0x2e4e08a832a9723 0xbec5cac6430ae1))) (q (q (w 0x1ff43b087c1172f 0x1d86409880d0efe 0x3aa551caa30c41 0x14d444a4b998162) (w 0x197c13283049737 0x1b325cec2690d82 0x51c5164b9f8bf6 0x2e3c40a4ba1828a)) (q (w 0x2e3e3fe881a902b 0x19d45d1c6e30d0d 0x90c12383c0974b 0x2ea63738a2e974f) (w 0x2b1c3e04bab8cda 0x139a5d7c6ab175b 0x2d2459c4bb18a7e 0x14ec2734b4985ca))))) (q (q (q (q (w 0x12fc2764bb3897a 0x2ede33f8123176b 0x1aa25dcc12312b1 0x26341ba4bbb8c76) (w 0xe1c12a4bbd870a 0x285c3e4437786ee 0x15742e5858f0d56 0xb9c0f68304870f)) (q (w 0x1641964a17848e 0xe44ac4bbf80ae 0xb941838b390162 0x2f0e24586129783) (w 0x2f1630286071459 0x16325e3c5190eb5 0x166a511c6211446 0x1ff43f14bc98ac2))) (q (q (w 0x8623f1c7cd0c42 0x2a5c1958bcb851e 0x1f8c2c74bcd8cca 0x2f2a5e7c5cb0fc7) (w 0x13b4196832b177e 0x68c0774bcb823a 0x24028813f17a3 0xcac14782190022)) (q (w 0x17ec1c34bd3865a 0x17ec5e74bd58d26 0x14d44cc4bcf8aba 0x1b5431f831c97af) (w 0x1ff43f3881b0ed2 0x188236ac7cd0f9e 0x17ec2c64bd99336 0xdb428c8a6c97b7)))) (q (q (q (w 0x17ec3104a6d81b2 0x2f7e31d858c97bb 0x1dfc321876d0639 0x2f5c36a88210b1e) (w 0x1db61d981070a6a 0x1ac236ac6d50b1d 0x1f02599c4d51666 0x2eb42b847c18ffa)) (q (w 0x2f862eb81c70d62 0x1f325f1c14702d5 0x1f9c3e74b8f971e 0x2f861b78be08f9f) (w 0x2f2c5f2c11d1581 0x1f265b887c89797 0x2bd25b8c0931741 0x5140a180910126))) (q (q (w 0x1aaa048c1850312 0x14d44554be78b96 0x295c26a4be992d6 0x1f0e3f387c294af) (w 0x19d45f5c66b0d15 0x2fbe371868c97db 0xc24183833d16fd 0xe6c079832a96ff)) (q (w 0x2fce109832897e3 0x3aa3fdcac70ff5 0x4437086c30a52 0xcc1814ac78012) (w 0x177c3604bf58062 0x2fe62fd858e97ef 0x167a528c28b14a1 0xd42bf4bfb80a6)))))) (q (q (q (q (q (w 0x1934331830497fb 0x1934331830897ff 0x300e25686369803 0x1a047c46d011d) (w 0x21c5d046f98df2 0x44a602c16b02da 0xdbc6024c078a76 0x61404a80931742)) (q (w 0x24e391872b0312 0x25ca391c4f312c9 0xcb2395c5b70b6a 0x17ec3b64ba1842a) (w 0x302619e83c08edb 0x1ab24dcc3ab1371 0x7a41844c0b8a32 0xa4c1944c0d8ce6))) (q (q (w 0xc34147832c981f 0x17ec4e14c1185ca 0x1a8460882549387 0x15742c74c138ca6) (w 0x305e33e8bf2982b 0x302260cc67d0619 0x10ba604c30d1822 0x2d2c1844c1b882e)) (q (w 0x2c00481309697 0x207c3d484de983b 0x14d41d589c2983f 0x7c41cd83269843) (w 0xacc15888409847 0xd9c28c89b8984b 0x1df63bf877c9373 0x30a64108c27879e)))) (q (q (q (w 0xca2615c3ab079d 0x15742c84c2d8736 0x30445738c08985f 0x28d2573c2e5060e) (w 0x30c63368a358dce 0x1b4a619c4ad085d 0x1ff43e64c35971e 0x2f961878be48f9b)) (q (w 0xde61c4837904a9 0x30de121824d0731 0x109a61cc5610b31 0xad449c4c3b87e2) (w 0x30a45c84c3d9066 0x1aca61fc3ab0d26 0x1cba359c7a30e02 0x105c61947018efe))) (q (q (w 0x1e8e3498b908e5f 0x3106494836710e9 0x310e4c083671101 0x284a622c77d07a1) (w 0x24a2509c7a30756 0x1602623c8ab020e 0x4c2624c6bf0cb6 0xcba625c2e505d2)) (q (w 0x171c3524c4d8a6a 0x18562e186148d4b 0x107a308c5c30c21 0xfbc2b1441f87d6) (w 0x130e1f684c28ac7 0x85a200c3e90801 0x6f410d4217837a 0x8660de82188437))))) (q (q (q (q (w 0x17ca309c5c30c25 0x17042fa45f38b82 0x17de2e085f68beb 0x7aa0f6c1bb03d9) (w 0x6ec0f741eb8376 0x2aa62e18aa883df 0x2d52627c6790619 0x19b45804b558cd2)) (q (w 0x2cc633c8b309603 0x2f0a528c1bb14a1 0x16e42ee4bc38b86 0x176e2dc85da8bbb) (w 0x8022ecc5b90bb1 0x6d41024201836a 0x80e0da8202840b 0x10221fbc3e107ed))) (q (q (w 0xf8c205440987c6 0x74e0d981d28817 0x157a304c5bb0c11 0x6cc0ea455f8b7a) (w 0x75e0d981d683ab 0x2d42552c06f1549 0x19e45c94b518cde 0x2da633c8b689727)) (q (w 0x2e72624c66f1891 0x19f45894b9d871e 0x2be62e08af89627 0x2f3a50bc251142d) (w 0x16945ea4bcf8b4a 0x2f3632b8bcc97ab 0x2f1252dc3eb14b5 0x19b43164bc58b76)))) (q (q (q (w 0xe1e2d283868c5b 0x160a5e5c30f1795 0x1bdc00345838366 0x1bbe37780068def) (w 0x2ba003c6f5000d 0x1d1412040af8e1a 0x1c363a382408deb 0x98a120c74b0481)) (q (w 0x1d4c14342638ea2 0xcee3b7833a850f 0x10ea3a2c78f0875 0x1e5421d47478f22) (w 0x1d463cb843a8e97 0x140221dc7990875 0x1eec2af45018f62 0x1d4e3f686468abf))) (q (q (w 0x191a3b7c7ef0c8d 0x1fc4323478f8fe6 0x1ca640b87288c8f 0x140219dc80b0675) (w 0x202c3a945019016 0x1c2e3f3870a8ea7 0xa1a131c7e704c5 0x1ff43b742878fce)) (q (w 0x1c663dc87188edf 0x2ba396c7b90e59 0x1dfc39340af8f72 0x1dfe40187848e4f) (w 0x1d1237ac8030de9 0x201437747459006 0x1c36402870c8ddf 0x157a3a3c8050e8d)))))))) (q (q (q (q (q (q (q (w 0x1fd4399455f900a 0x1ce63fa87388e67 0x1e223c1c7f50f05 0x1f6c00347858fea) (w 0x9063ed8240800f 0x1c1a3a5c7db0e95 0x1edc38f47078f6e 0x1e263db878a8e3f)) (q (w 0x1bda3c5c7b70f5d 0x1edc3a846f78f6e 0x1e464a8801a8ea3 0x6a222c4450035) (w 0xfa400d43ed87da 0x1e5645f801a87d3 0x6a3cbc94f0035 0xfac00d43df87be))) (q (q (w 0xfbe1f7801a87d7 0x6a21fc43f0035 0x23ac00d444b8896 0x1ebe4a2801a8f33) (w 0x6a3d8c92d0035 0x255400d47b792ba 0x1eee4a0801a8f73 0x6a3edc9190035)) (q (w 0x216400d47e79292 0x1fbe481801a8fdb 0x6a3f8c8370035 0x64226401b90f6) (w 0x1fce461844c8033 0x1132007c00f0899 0x23543f94015802a 0x1e4646a8790889b)))) (q (q (q (w 0x1e522b1c1c10ac5 0x234c3cb47958362 0xf7e46083de8f2f 0x2d221f7c1c107dd) (w 0x6e42af47f38cda 0x1e6645787988abf 0x1ec23d7c8cb0f5d 0x23843db47b19176)) (q (w 0x1ee646c87b88f6f 0x1f6a3ddc8c70f75 0x233c3f347db916e 0x1fb642687ec8fcf) (w 0x1fc23f7c8b30fdd 0x21bc00d47f19056 0x1fd63388b9c8037 0x2f2a3fecb13064d))) (q (q (w 0x72c5cb48038cfe 0x202e54283d2900b 0xbda40bc1cb0ae9 0x2a1a415c1cb1492) (w 0x1b439748378756 0xd7c1b0888a8e5f 0xb7c16e8af490b3 0xbfc17c81c910f7)) (q (w 0x2d2c01981ec916f 0x1efc41548bf8612 0x644ac482b94a6 0x230e4c4800f002a) (w 0x18ec3bb87bf0ae1 0x72c2e58b2d07a6 0xff421848d58b66 0x43c1f448eb895a))))) (q (q (q (q (w 0x1bf43bb49038232 0xd7c28c83d31233 0x43c4ac492d81b2 0x2e5417b49418232) (w 0x204c4068b410f82 0x72c2d985cb0d56 0xe8c0838316928b 0x253e33e859e9293)) (q (w 0x2cec18b4951841e 0x17cc13786c292ab 0x2f9c0b486a892bb 0x206438089a3030a) (w 0x14d41d98bd71042 0xbe2524c5cb0d26 0x290616d86831482 0x202a541ca830799))) (q (q (w 0x2a0c3414b1386be 0x28b2596c3ab1507 0x15cc2dc825b08b2 0x17ec4844b498ae2) (w 0xadc5434b97921e 0x2e765428994950f 0xb945e5c1df0611 0x16c44834bd78ce2)) (q (w 0x16c44be4c51921e 0xd9c4394c538b4e 0x8341f64c5586c2 0x257435f4c57952e) (w 0x3166250855892bb 0x2540c28b710311 0x2e144d84b718312 0x166a4d8c3a305b6)))) (q (q (q (w 0x1f0c2b84c5b841e 0xbdc62ec63b0eba 0x172c0e585b3128a 0xacc1b088d498bf) (w 0x251431f8c5e91ab 0x317e2fc86ce928b 0xc12630c2d9062d 0x285c1738c638072)) (q (w 0x268c5dd8570942f 0x12e45794bbb8f7e 0x9b42f94af38976 0x1b04361830508d6) (w 0x2bd2632c6530cb2 0x7b2633c1f503f6 0xc14183803904da 0x31a636286c30cbe))) (q (q (w 0x285e1738a17060d 0x15742fd81f90b1d 0x31b632f86c698d7 0x3052637c65d09d9) (w 0x3ec4d54c7183f2 0xacc1e949ab8766 0x16e42dd862098e7 0x6d40d9822698eb)) (q (w 0x12fc09080be98ef 0x31e6070814d05d2 0x31ee3a887d50bb9 0x3dc63ec2e3062d) (w 0x4a41dd832a81ef 0x22a463fc67f05ca 0x16cc4ba4c81924e 0x1a843614c838b6e)))))) (q (q (q (q (q (w 0xdcc1208772990b 0x1dce29686d086e7 0x1642643c4eb0d22 0x322e2ae8c8983f2) (w 0x230a646c4110851 0x2f6a647c5450a86 0x104c4bf8c918aba 0x643d84c938806)) (q (w 0xc5264ac00f002a 0xebc3684c978c7e 0x326e26587529933 0xc5a64ec129112d) (w 0x49c5044c9f81f6 0x328e38081849943 0x172c2b74ca59042 0xf9c4a1895b194f))) (q (q (w 0x1aac4c54ca987c2 0x2f9a655c5b90b7e 0x1dc41b84cad8d26 0x1dc62a2811286e3) (w 0xd6c657c6970d59 0x32ce2e58b169963 0x32d6090812712b1 0x1b3a5dcc12b1771)) (q (w 0x13b265bc27904f6 0x1f4c2ed4cb98252 0x32da3a2c5b90e8a 0x32ee13c8277192e) (w 0x32f633d841309cd 0xc1a65fc25b0bb5 0x16f42b84cc185ca 0x170c1498afa9987)))) (q (q (q (w 0x190c2c84cc5837a 0x332613c8314998f 0x332e0da81b30451 0x1642657c355195d) (w 0x9dc60a4ccd8096 0x1f0c3ff4ccf84f6 0x19c41c28cc099a3 0x33360248ccc99a7)) (q (w 0x2ce266ac55d0add 0x1b0a66bc671070a 0x19c41c2830b0cbe 0x16fc2dd86cc99b3) (w 0x337634d86d099b7 0x104c2cc4cdf873e 0x330e2dc8cc299c3 0x338e2eb82590d55))) (q (q (w 0x1aaa672c39f0799 0xf41f44ce7968a 0x33ae014822899d3 0x3c00c80150f5d) (w 0x734031822c99db 0x33c633f830c99df 0x2ef61c288e11779 0x44a674c1bb19d1)) (q (w 0x4a41984cf381e6 0x33de296811299eb 0x33da64ac9371929 0x33ee0798cf98806) (w 0x1b3a1d3c3a707a1 0x1f3c3ff4cfd8d36 0x182c20c849299ff 0x2662a280990946))))) (q (q (q (q (w 0x1762251c01907d5 0x1822680c7510faa 0x1e143c947dd8fba 0x33961aa8ce49a07) (w 0x341614e82a70e99 0x6400780150f75 0xee41ee4d0792ca 0xf44572822a9a13)) (q (w 0x19fc5dc84ea95cb 0x105409584ec9a17 0x1df41e64d0d8cfe 0x34464f083cc9a1f) (w 0x44a689c1291151 0xc5a647ccb5191e 0x2d3e4d089b3169e 0x11443548bad0add))) (q (q (w 0x11ec2c84d158baa 0x7e42ae85a918e2 0x34660c780a89a2f 0x44a68dc413085d) (w 0x347e0798d1d8806 0x348624f84a71185 0x1a963528343142d 0x1b0250bcadf0eb5)) (q (w 0x179c3604adf8d42 0x33a2691c25515f6 0x2cec3e84d25802a 0xf32694c3151a4f) (w 0x1d9c07b4b239646 0x287650e873a9a57 0x4da56ccad90e75 0x1c5c09b4d2d8e32)))) (q (q (q (w 0xb2415f82549a5f 0x6fc0dd83049a63 0x13c4330859e9a67 0x103420a84a29a6b) (w 0x6400a87b88947 0x268418b4d37930a 0xfec2184d398eea 0x174c5a383d29a77)) (q (w 0x276c1e94d3d86ca 0x350620981129a7f 0x10b26a1c069085d 0x2d3a6a2ca4f0802) (w 0xa4c10b4b4f874a 0x10ba6a3c59f0b32 0x158a6a4c0690962 0xd421345638b8a))) (q (q (w 0x10042134d4b885e 0x353e0fc8b869a9b 0xc3c2718ac11799 0x2f36631830689c7) (w 0x44a631c1f9044d 0x12a42144b35966a 0x2aea254c07107f6 0x87c3104abb8d26)) (q (w 0x35463f28571182a 0x354e20a812b0225 0x2fca6aac4bf07d9 0x3ec44e4bf3877e) (w 0x356636d86889aaf 0xe9a6adc4870c25 0x333c1e843a78546 0x1d2439c82029abb))))))) (q (q (q (q (q (q (w 0x35861d183169abf 0x1342044d6381f6 0x11dc239858c9acb 0xab615683d29acf) (w 0x74a6b4c2070651 0x3ec5b24d6b84be 0x35b61b086aa96cb 0x20626b7c6e50d19)) (q (w 0x1a4c5c04d718ea6 0x1b644ff4b818bf6 0x35d64d18be69ae7 0x2a8a524c1071491) (w 0x1e62551c5cb0d26 0x104c5db4d7780da 0x29ee2a48a7a9af3 0x35ca6bdc6dd0d7d))) (q (q (w 0x177c35f4d7d8cf2 0x2e8633e8ba09aff 0x2cce31d86411665 0x280a6c0c34102c1) (w 0x1445fd4d83822e 0x36162f0857c97f7 0x4fa6c3c5e10c71 0x13aa6c4c32d00a2)) (q (w 0x16c447b4d8b823a 0x2bf440c4d8d91de 0x19a46ac4afd8d26 0x19a436b86889ab3) (w 0x30ae15b8c2a9b1f 0x364608e8a9709d9 0x4fa54ec64f1539 0x16626c9c0e717ea)))) (q (q (q (w 0x1e041fb4d958806 0x79c2bd46eb8dd6 0x19d434345e38bc6 0x1e062b0857a8d0f) (w 0x862607c295181d 0x15746534d9780aa 0x2886510861e994f 0x18e26ccc5fb173e)) (q (w 0x5a40c24d9b895a 0x14641b689b682d3 0x2e3c36749b78d26 0x367e0748c0c9b3b) (w 0x36862ae85a50ae1 0xc5a6d1c9a10fed 0x369e4d08da5874a 0x2dc099818b0259))) (q (q (w 0x141c33b850509d6 0x36ae1b38a169b53 0x22646d6c5190746 0x36bc0d188789b5f) (w 0x256c0d5892b1b5f 0x36a442b8d831ae6 0x36a633b8507122e 0xc0c18382e919d1)) (q (w 0x36ce1d183d09b63 0x26b629a89ad09bd 0x1b3a6dac4f5127d 0x206440383cb1652) (w 0xd843a987eb0eee 0x1a4c1f383e505b6 0x66442b4b29874a 0x328c3d54db789ea))))) (q (q (q (q (w 0x2264083853509be 0x5041f283e31b6e 0x6ac42b4ca3874a 0x328c49584f51b6f) (w 0x328e48b8da9127e 0x255a6d4c0e707bd 0x6ac42b8ca309f2 0x3346668856e9b73)) (q (w 0x14146ddc6dd13b9 0x33443414dbd8a06 0xf9c1f085b119a3 0x3ec07388569b7f) (w 0x25c48081830616 0xf7c384835f03c6 0x56438688791132 0xccc1a4815302ae))) (q (q (w 0xc4a588bd086e 0x78418541538282 0x56c48080b30176 0x21e40cd816506be) (w 0xa944748153034a 0xf4441a82590566 0x254c1d283cd150e 0x1c043be895b1b7a)) (q (w 0x20d40cd889882a7 0x202c1e682b70746 0x36fc4a18153069e 0x256c6de89530b92) (w 0x32f449f41538efa 0x5662d5894709e6 0x56434181531001 0x14144ad8dbd12a6)))) (q (q (q (w 0x56434141538a0e 0xe941e687791502 0x14240a986c7069e 0x254c28185050a0e) (w 0x22620a9c95b1b7a 0x13ac6c180f31ac2 0x200459d84f3127e 0x16c427c868310ae)) (q (w 0x56616d85050a0e 0x24040ac8dbb12a5 0x192433786711286 0x141448b895b02a6) (w 0x24ac65189570a06 0x172c6df41539b72 0xe943f58ada82b3 0xb6c1f383e50d26))) (q (q (w 0x16ac543433386c2 0x142628c8a168a07 0x68c43c8adb86ce 0x370649583a51ac3) (w 0x37046e1c4f910ad 0x255c6dc8153122e 0xd9c3ad41539946 0x36e620785989947)) (q (w 0xc1a6e2c5b50ae5 0xc0a1a4c1610692 0x6640ae4dc783c2 0x19ec6704dc98346) (w 0x250c6df89529b97 0x1b1433785c90bca 0x251a6e6c54f14f6 0x1b7433d89530a06)))))) (q (q (q (q (q (w 0x256c6e6855909d6 0x13a400c8d61094a 0x2dc1a0834b0746 0x57c41a8899017a) (w 0x68c0d481991b92 0xf8c4d64503929a 0x24fa4d6c10707ca 0x54c2818d6189e6)) (q (w 0xf7a281c9171256 0x12846e6c019001e 0xd22230c94d08c2 0x295c17c43499b02) (w 0xb6c06c835f14af 0x35826c0c3e107ca 0xd24324864f1b06 0x21e40ae8d811202))) (q (q (w 0x24fc2068d4a8693 0xd24293800f09e6 0x1184286894d07be 0x256c65188788693) (w 0x13a400c85250a4e 0x25344d184f3127e 0x36ac43c44618a1a 0x64292852712b6)) (q (w 0x2dc279893f09d2 0x14344a683a50692 0x54c48b892b0a06 0x251c03f8a748693) (w 0x16dc2d5893f11d2 0x1fe253ac68309e6 0x372405b8a7508c2 0x1a0c5ad87f888c3)))) (q (q (q (w 0x24ac230850294eb 0xd261a4895302a6 0x21e40738d811201 0xd24059817307be) (w 0x245c49585030a1a 0xd2634987ea82e7 0x13cc230c4e9127d 0x2d6e06c82f88a07)) (q (w 0x13b20b9c1ab02e5 0x72c6e24dab8cf6 0x351a6e2c3e707c2 0x373e33d84130ac2) (w 0x37143df87f90d05 0x374603f813e9b8b 0x36a24fcc67b13f1 0x5cc6e14da98166))) (q (q (w 0x35366a58d4c82e7 0x374e6cd84ad0bca 0x1b1a3d5c9550f55 0x104c2d049558bd6) (w 0x375e517893e9bab 0xd040b1819302c1 0x1a840c981629bb3 0x1b6433485290d86)) (q (w 0x13d423041639bb2 0x6640c5885708c3 0xd2c3618525001e 0x37640b1816102ba) (w 0x19a40a9894d0db2 0x5861ef817312ae 0x13b20b1cb410f8d 0x11846db434b881a))))) (q (q (q (q (w 0x25342358019016e 0x19a436d86c30d82 0x36de36c86c288c3 0x36417c89d902d5) (w 0xc1c48082db06be 0x504286852910f2 0x36dc33480b30176 0x2ce230892b0cd2)) (q (w 0x2ee3f5875705f1 0x35ca230c8150add 0xb6c64f48158ca6 0x36de3348a2e93b3) (w 0x205405946db8db6 0xf9406c8a568167 0x5c40af481587c2 0x57a52bc3410332))) (q (q (w 0x63633b84eb031a 0x1d7a52bca570165 0x3ec4ce81850e5a 0xe4444c89010746) (w 0x13ac296818d029a 0xd3c05b80bd0282 0x5366da86770682 0x24fc0c6c6771405)) (q (w 0x24ac1c5815f09ea 0xd0452b8857029a 0x58405e80b70166 0x5cc4ab8153122e) (w 0x2f6409875a8167 0xf420a6cd390799 0x104c52741538562 0xe2e336830682c3)))) (q (q (q (w 0x2d2c1a081a3072d 0x2b846d48659060e 0xf1419989010cda 0x1b9c3464a5792b6) (w 0x36a452b892a9b53 0x1a4c6b88a0c94af 0xb6c1f383e50a5a 0x376e5c7858c9bb3)) (q (w 0xf9c1f185fb134e 0x255c0598a569bbb 0x32a252bc91702e6 0x1a4c6ee894717da) (w 0xd845f34ca992b6 0x2b844a189011bbf 0x1a326f0c67517da 0x3f426f4de38a9e))) (q (q (w 0x1a2637386889bcb 0x19b434586771b69 0xf941f18de49b6b 0x27661d989d89bcb) (w 0x379449f85411132 0x191c3c787a91676 0x1a4c1f383e505b6 0x36d442b46478a5a)) (q (w 0x295e0b9895714ae 0x24041998da91255 0x5cc4ab891714ae 0x13aa059c0b312b6) (w 0x44a0b9c4e700ae 0x106e09383338836 0x1a2a52bc6771ae5 0x2ca44954db58cee))))))))) (q (q (q (q (q (q (q (q (w 0x16b46ee4de792a6 0x37ae6b9895a9bd3 0x44c24284bd0029 0x19dc2178a4f09da) (w 0x13c26f6c05100aa 0x19dc5d144f1824e 0x37be326868a9747 0x13b26f8c5df0af5)) (q (w 0x266c30f4df380aa 0x19b44ef499b8ade 0x2ca457089009beb 0x1b9c4ad89531256) (w 0x37de33a86d90dc6 0x19343358bfb1a89 0x19d400484170d0a 0x37de05989171bee))) (q (q (w 0x1d4a6fcc52d0ab1 0x19543164dfb8d22 0x169403789430d16 0x37a46ee866d11d2) (w 0x1a4c59483a51202 0x1b9c4ad89531256 0x37f64a686d90dc6 0x37fe3e88b3b15ad)) (q (w 0x37dc4a38dfd0d19 0xbe26fbc9170166 0x1ac11d4dfd85b6 0x380e1af82f89c03) (w 0x35fa702c415149d 0x13cc4ab4d7f8cde 0x36fc4a14e079bee 0x370c4ab4e098bd6)))) (q (q (q (w 0x17247044df79bee 0x442828dc89c13 0x24fc6fb811b1412 0x2262059c0b31c0e) (w 0x150465045058332 0x12941fc84289bef 0x245c0d58dc09c0f 0x366c146862e9b83)) (q (w 0x1b7451585df15f6 0x23042568dc112b6 0x10ba6e0cdc3129a 0x382e1ef806d082a) (w 0x2a34706c7f70d05 0x20d415888369c1f 0x6ac0d488991256 0x3582708c8e90332))) (q (q (w 0x2fa709c4ad1a36 0x44406f82e9097e 0x8e415e821a9c2b 0x385470bcce9047a) (w 0x384c279893f082a 0x384403f8431085e 0x384a70cc4ad0166 0x16d44a388e900fe)) (q (w 0x37044a18e190b4e 0x13a454480149b83 0x37066e08dc29513 0x2b7a6e6c0151b99) (w 0x25346e64adf8bbe 0x16d47088dc29b9b 0x29d2708c94311d2 0x105470b4e1386ce))))) (q (q (q (q (w 0x385461984311a36 0x13cc42b893f00fe 0x37042a980b309f2 0x46c1994dc19c22) (w 0x23aa708c53f0667 0x38547058e1780ea 0x13e42798857127e 0x37060598dc1095a)) (q (w 0x2a22705c4a50851 0x1b408d84151c0e 0x38664a68d611c0f 0x15f470dc2710be9) (w 0x10a42068d609c3b 0x147c2854e1f893a 0xfc2bf8e1d0cb6 0x14ec1ef80e703d2))) (q (q (w 0x19cc0598e15097a 0x370470c8e1f1b9a 0x12942184e1d9ac2 0x358270ece1d1c3f) (w 0xff4710c3df1c2a 0x387670c80b31c3a 0x386470e80751c41 0x15842bf4e198166)) (q (w 0x386670c8dc29c3b 0x1afa54dc53b1535 0x382c5444e218a9e 0xf7c036811b082a) (w 0x2a264a680e701be 0x24ac41a83a3150d 0x6640d581a91132 0x37044a989170b62)))) (q (q (q (w 0x37066e18e191286 0x2fda51dc6e11475 0x14fc6e64bf78cde 0xe941e54dc38a76) (w 0x21e46c0892a9c17 0x20526c0c1a30356 0x256c40ac87906da 0x386628685250a4e)) (q (w 0x147c711c49d1b99 0x389e03f842e9c4b 0x3752714c0750851 0xd7c58f4dd58cf6) (w 0x24ac44c88790746 0x6ac0cc81a3099e 0xb6c27c88571b02 0x360648b8dc11202))) (q (q (w 0x6644958daf12b5 0x36be2ac81ab0db2 0x109c33b806d083d 0x19b44ef8ae10862) (w 0x240416d8e189b83 0x10f46d784651b82 0x28bc0cc85469b5f 0x38ae3368441087a)) (q (w 0x16944a183f91b81 0x268c6548de1128e 0x1a4c50688190f7e 0x254c296843d12b6) (w 0x1b9c49583a50dc6 0x38ac36c8daf1c56 0x379c4ad4ca99b5e 0x370636c86e30dce)))))) (q (q (q (q (q (w 0x37644ad8db70a8d 0x37040d581991256 0x10f46d78ca91202 0x3f43d54ca98882) (w 0x375c3d5c2db1bca 0x255c6e08857074a 0x36be29689171b02 0x24fa6eccdc1145d)) (q (w 0xecc2968dd90f56 0x36bc495819d1132 0x215c33485250ab2 0x36044ab8dc11952) (w 0x191c48b47ab922e 0x1eac70c855912b6 0x32a442b82db1b82 0x191e48b8d8112ae))) (q (q (w 0x20d23d5c4f51bad 0xd9c15b8879034a 0x1b644ad899507a2 0x245c1d286e312a6) (w 0x36044ab86e71256 0xabc1598d5e906b 0x357e001894b117a 0x25c0c18adb0295)) (q (w 0x1c3412087090e3a 0xc4a588bd086e 0x2c9a002c439000a 0x75c116409786ca) (w 0x133c35485cb0c32 0x1ce41018065026e 0x25c3a480050e66 0x1b3c17082811abe)))) (q (q (q (w 0x1c5c6b18b65134e 0x26844d989a30e7e 0x1dd43bb87790e52 0x252c45e80fb106a) (w 0x1b8c4a980030002 0x1b644ad8693074a 0x36044ab86e71256 0x14645af4001922e)) (q (w 0x21e4002c3670007 0x24ac00088990326 0x215c36c86e712b6 0x36044ab86471952) (w 0x240433687ab122e 0x245c65488570c8e 0x3692000cd8112ae 0x75e07e818385b6))) (q (q (w 0x2052120c5a51921 0x255a21bc50d0a42 0x17d221ccd810d1a 0x15ec182861984de) (w 0x78434586550cb2 0x37a42d288e91286 0x256c34989531bba 0x37d44a346478cda)) (q (w 0x370448083a50c8e 0x437186e71256 0x255c21c86d9122e 0x1a2c4ab40019b02) (w 0x154434644399b02 0x2cc32986570a16 0x15460008d8112ae 0x142c48082db086d))))) (q (q (q (q (w 0x10e4325864f0cda 0x2cc48b8e230aa2 0x10de0008d8112ae 0x10e66c089571bd6) (w 0x3894059850b1c45 0x256c21c86530cae 0x26b2059c001086e 0x373429e88990766)) (q (w 0x2cc6e18485127e 0x42528001122e 0x2ce15986248003 0x27e221bc36105ed) (w 0x37b42cf4439897e 0x14f620986771a8e 0x28aa2a8c07f117d 0x7c411b46478722))) (q (q (w 0x1c7630786308e13 0x8e23d5c06d0889 0x1eac21648158422 0x23042518dcd176e) (w 0x13aa3d5c001129a 0x1eac41ac4bd1b86 0x387c000811d0cfe 0x12fc4fc88028f57)) (q (w 0x1fc03683df05da 0x1eae000811d0f56 0x373245ec4bd09d5 0x433f84a5106a) (w 0x1d4218842d0906 0x1eae000811d0f56 0xcb241ac28d0c29 0x12b4218491785da)))) (q (q (q (w 0x26b61af83cc9297 0x3582593c20f0471 0x19e45f547ab8f56 0x43d589571953) (w 0x357e08c8d888f57 0x13aa515c6dd1455 0x19e43278d819bc6 0x19e43458001023a)) (q (w 0x14126d7c0011b13 0x2282c9b30f46 0x146426a4dc1944e 0x375e1f083e501b2) (w 0x1a4c5f38505100d 0x1b8c495895306c2 0x19b4480868d1b52 0x256c6d7893f1b82))) (q (q (w 0x1eac4a180011afa 0x12b403f84308a0b 0x16d44a988e91b5f 0x255c3d589430b62) (w 0x37144744dc18a0a 0x250c282895700fe 0x254c6e0894b0f56 0x255c3d5894302b2)) (q (w 0x199419541598a0a 0x1afc23185589b8b 0x2a5a6ecc64f0cba 0x23a46488947041e) (w 0x1fdc1a7882b151a 0x382434186c70ff2 0x376436e89530b62 0x250c00083e107c6))))))) (q (q (q (q (q (q (w 0x256c327865d0f56 0x3246282895702b2 0x3244281c5031b99 0x408e850512ae) (w 0x140a648c4e1097a 0x256c28289570a4a 0x12f4000811d02b2 0x15bc2e48e208a07)) (q (w 0xf8434187f90f7e 0x250c282895707ce 0x19740ac895b0f56 0x140c64881130c9e) (w 0x566000811d1b82 0x21e4281c35f1659 0x255c0d581a31256 0x360c44c8dc10a0a))) (q (q (w 0x3584000867f02b2 0xcb20acc50512ae 0x2a246e84c91841e 0x255c279893f023a) (w 0x40ac89010a0a 0x373632789f89b83 0x304409f8219117e 0x4745448d5f065a)) (q (w 0x1eac279893f0cfe 0x2404172850512ae 0x5666e0800102b2 0x4fc6748423176d) (w 0x141608e867f1abe 0x8340f681ab174d 0x37c6748e071bee 0x5644a6803d0a0a)))) (q (q (q (w 0xb9433f832d061a 0xc12282c001023a 0x37dc32781ab1812 0x47433f82e51a1a) (w 0xd401d813e8f57 0x22fe211813e806b 0xd41ef8bb701be 0x24fc08e85050f56)) (q (w 0x14160ac800109e6 0xd41ef88bf176d 0x1eae0008159023a 0xf042a7833d0d89) (w 0x21e44db895b0356 0x119423387ab01ba 0xe6c147852d1b86 0xcac19684eb1b06))) (q (q (w 0x24041ef82ed097e 0x47401a867f0a0a 0x2f421efc1590002 0x564000811d006a) (w 0x14c6c847ab8022 0x4fa45fc67f00a2 0x4741ef88bf0f56 0xf7e6b085050002)) (q (w 0x41ef8d8912ad 0x83420f8a4e8a0b 0x14144608bd300fe 0x19e4328832d0cda) (w 0xd43358401087a 0x56400083df12ae 0x23a43a0892a8a0b 0x7c4282820f1b52))))) (q (q (q (q (w 0x19ac19689011286 0x256c33c86510cda 0x255c5f789531afa 0x19e4345800107be) (w 0x141600083df12ae 0x315428c86b31bad 0x6ac0d1892b10f2 0x2c044a189010b96)) (q (w 0x240c67483fd0076 0x254c2828119021e 0x256c0ac88c117de 0x41ef89571afa) (w 0xb94339830882b3 0x78406f830887bf 0x154409f45058ce6 0xf9c1f18bda8aa3))) (q (q (w 0x81639c82048d67 0x5462608151017d 0x1002359c6b312a5 0x1d062138d4b08ce) (w 0x44c275841d1aa9 0xa3430947ab8cf6 0x784173830490f3 0xb0e15d82c2917f)) (q (w 0x35ca481c67d0651 0xec2004a898cea 0x117427e843a97a3 0xeb41d88a2c97a7) (w 0x302601e81ea97b7 0x1be26aac56112a1 0x1fb26afc0c901b6 0x218c00780150032)))) (q (q (q (w 0x147c25e8a9a9ac3 0x127425280149537 0x370619e82549b13 0x34de4c2800f1a6d) (w 0xbe01b802f0469 0x370e01c80310469 0x44a43dc87b05f1 0x6dc21b4dd7823a)) (q (w 0x313c45844378366 0x2b5c1af839b116a 0x1df459d83d307a2 0x22b26ecc1b7036a) (w 0xadc159882900f2 0x23245f688cc80f3 0x204c4108be7134e 0x22341b38dd90756))) (q (q (w 0x1e40d1819910da 0x235c46f8693027e 0x1b9c45c86e30db2 0x47445a40798182) (w 0xadc1898a13118a 0x235c436882906ce 0x6d437181a30352 0x3cc37388b9036e)) (q (w 0x1b6446f8199111a 0x19e4570407980f2 0x37762e585709bb3 0x13b26f0c39b1725) (w 0x1b43ca4de5823a 0x37a627988c49bcf 0x212c6f5c4f911b5 0x28ce0958a329bdb)))))) (q (q (q (q (q (w 0x38265ab87ff0d05 0x37aa70cc4f91095 0x38864258e1f9bb2 0x33fe3418cff0b1d) (w 0x236a5ebc0e717ad 0x23146ec8e2389e6 0x4746f44e258cfe 0x38b66ec88db1c57)) (q (w 0xc0c11e82671b81 0x23440d881df00e6 0x38be03f823c9b83 0xe3419e839704ce) (w 0xc24181867106ea 0xc3460888d10362 0x38c671282e51c5a 0xd14573864f017d))) (q (q (w 0x38c40ec8255076e 0x23440d88dc10f2a 0xcb4106830d1822 0x370671282e51c5a) (w 0x38c606f80e70f29 0x38b4196820d1b82 0x236c70c82e51c4a 0x38ac4254dc19bb2)) (q (w 0x38946088dd911b6 0x38ae25686329c4b 0x2f22712ce1f1c49 0x30bc4664bc98426) (w 0x30be0da84030826 0xcb43ca8d790431 0x388408e807500da 0x19fc7128dc105ca)))) (q (q (q (w 0x39c5df8d449af3 0xb9408e813f1c62 0x236c6bc8e190cfe 0x381c7184dc19bb2) (w 0x387c425811d027e 0x37a46bc8dc111a2 0x8926bccdd911b6 0x22b441482b115b2)) (q (w 0x6d402d806b00ce 0x30ca033c1b3036e 0xf4415b88d7082a 0x6d456b89a10eea) (w 0x1b645174ad9836e 0xe8c56c4dc191b6 0x6640d4888d1052 0x22d40d588b900ce))) (q (q (w 0xacc63b40679af2 0x373c4644ad98b6e 0x22b42d785b5119a 0x22341a7831298ef) (w 0x10c407981171b62 0x6d403f84ad027e 0x38c46bc88b5036e 0x19c3388c770627)) (q (w 0x31de6bc81ab1172 0x373e0db81b515ad 0x373c70fc9a11c19 0x6ac45c8c771c43) (w 0x166263bcd79116a 0x15846e3859f198a 0x16c446688c90826 0x2b6434188ad0b56))))) (q (q (q (q (w 0x1da44d08b570fee 0x22d40db81b515ae 0x1f3c2c74ad99af2 0x2b5c2fd85ab0ed2) (w 0x235c56c867b119a 0x6e40db81b518ee 0x6ac45c8d79116a 0x19c46e080671c62)) (q (w 0x19e4e888db1bd2 0x3c00a80190f29 0x19e0338e1895b3 0x19e03389d111b5) (w 0x223263bc1e716a1 0x15846704cc58766 0x30d661a858e99c3 0x37061d287670d9d))) (q (q (w 0x2e7a6f4c67715c1 0x373c45a4e258a5a 0x38b66d488b91af2 0x235c2fd89df1199) (w 0xe94367868d0dc6 0x38b459d88210d26 0x35e445a8da91172 0x38b6336806711be)) (q (w 0x6e40db84b70ea5 0x6d45fc4e338d26 0x38b47114bf98372 0x14b43498af09c6b) (w 0x19c46f81b7036a 0x37b2033cd79116a 0x388446d4af19c5a 0x37b66bc88b51c5a)))) (q (q (q (w 0x23144688e070625 0x23243398af11c6a 0x16ac2d388ad11ae 0x38b446d8ded0b5e) (w 0x2f2c3ca4313919a 0x19943308e311a8e 0x139c08d81110c9e 0x2314189867b0226)) (q (w 0x35e40338af11c6a 0x38d446283130826 0x19c0d588b880cf 0xc4e247801480cf) (w 0x38b446d80671c31 0x1fdc5468bf880cf 0x10dc4584af18d06 0x76c11e4bcb80ce))) (q (q (w 0x35e62db868297f3 0x15e26f6c3191169 0x36a445c4e2188c6 0x373e7118dcf1c5b) (w 0x373e6e78e330ec9 0x38c6279868d11b5 0x1a4c3f5880717cd 0x6e40db86e311ae)) (q (w 0x19c4588361096e 0x13cc46d81ab1172 0x32a44644e319c62 0x22d427988db1c62) (w 0x1d5c5ac4dcf9b9e 0x6dc1a480671162 0x373c42584b70372 0x29fe1a78a7e8693)))))))) (q (q (q (q (q (q (q (w 0xfc42018495084d 0xbec03c884a9b9f 0x22c40d981b716b2 0x14a4361407980ce) (w 0x3641a7886d16b3 0x6cc0db82fb05ee 0x388a718c0671162 0xd261a488df13a2)) (q (w 0x2f22711c3ab0799 0x245c3ca4bc98cfa 0x8ec70080730276 0x245e166867d041e) (w 0x22d2568cad11b35 0x22c40da8a271632 0xd845694e0180ce 0x232446f8e338b96))) (q (q (w 0x235c700866b0cd2 0x268403388b117de 0x38b45a088130eae 0x237a03cc0791c03) (w 0x1e43428669086e 0x19dc7008da91172 0xd2446280671162 0x1a0c6d18b7280f3)) (q (w 0x22c403c88db036a 0x68c436443780ce 0x6dc17d80d916e7 0x368e03388b10366) (w 0x37b256cc8d115b1 0x27e46f6c0f3023a 0xd2446281b7036a 0x30bc61d4e018c9e)))) (q (q (q (w 0x380446685a70ae6 0x23140dc81b3095a 0x30ee03c88db0692 0x14fc29d84a515b1) (w 0x30bc1f884e7084e 0x30ec46b85b10ae6 0x1d744d08a8d0f86 0x6e40d98da30eae)) (q (w 0x1e446d8349118a 0x19bc464864f0c92 0xff403a842c985f 0x10e608884389877) (w 0x44c52784bd0625 0x1e5408d8bfb13f2 0x104c2cc8c3b0872 0x2314468867b0ac2))) (q (q (w 0x16ac57843138692 0x23343cac07911b6 0x8a44564af18626 0x6cc0da805b00fe) (w 0x6dc0da8dec9877 0x2b626f6c349118a 0x27e408984bd090a 0x30ec2178a4f1bda)) (q (w 0x23142098b3b0e86 0x1d46f344858692 0x1f1c2b983f1085a 0x23342098439090a) (w 0x2bc446485b10f2a 0xd2446281b90366 0x121646b807911b6 0x18c431c84870c29))))) (q (q (q (q (w 0xee41db82550bce 0xde2318c8d10362 0x18c41ee8327040e 0x18c646881b1059a) (w 0x332c17d805b15c5 0x234640087431682 0x18c445685af0d06 0x22c40d981b7119a)) (q (w 0x1e446d848500ce 0x19c06c88b08c63 0xc4e18988c895b3 0x232603c88db0b6a) (w 0xbec52987f90d06 0x18c448b88ad15b2 0x6cc0db81a110da 0x19c458807911b6))) (q (q (w 0x65c6624485890a 0x65c06c89ea832f 0x6cc0da81a110da 0x121445a80671162) (w 0x19c4d688b0832f 0x368c529877716e6 0x22320d0c1971172 0xd2446283ab0a82)) (q (w 0x12160cb88b90342 0x19fc318cdc509d5 0xe6c24283a5116a 0x23140cb88b90342) (w 0x37ec71841978692 0x294c17d81b90992 0x6dc03388b10366 0x30bc0cb8ded0eca)))) (q (q (q (w 0x65e03c88db1c32 0x17940d0c4ab0c71 0x245e03c8dea890b 0x65c46f49eb9096) (w 0x1d6c26287ea832f 0xd840dc81b70d26 0x204c3ab80671162 0x65e0cb8bcb1682)) (q (w 0x1e446d81ab1c31 0x65e0cb88b90373 0x2e7a262c5ab0d05 0xc4c4664ad9971e) (w 0x1b7446b87950b62 0x294c21b8bcb11be 0x4744468765116a 0xd2446281171bda))) (q (q (w 0xc4e03c88db032e 0x10de0dc88b91ba2 0x13aa3cac0c113d6 0x19fc0cb888d8a9e) (w 0x212c1898349118a 0x268456b88b5122e 0x6cc3ca82fb0eae 0x6e445c81b5036e)) (q (w 0x21b20cbc0671162 0xcac071839b135a 0x65c33284bf18ae 0x245c4258313086e) (w 0x1ddc56b88b50cfe 0xbec3ab8a531342 0x6d40dc88b90f2a 0x23140d981b1036e)))))) (q (q (q (q (q (w 0x65e03388b10692 0x32c41481a510d9 0x2cec6f6884b00ca 0x6dc5a082fb1996) (w 0x236c34188010e86 0x22b403388b100f2 0x23320d8c1b3032e 0x1e446d85af1192)) (q (w 0x23420dac197115a 0x212c0da86830362 0x22b40d981b7122e 0x22c403c88db032e) (w 0x56442b406780ce 0x5661f3855e80f3 0x2f420cbc46d1c35 0x19f45f941b188ca))) (q (q (w 0x6d63378ade8367 0x28ca0dbc6711475 0x16e45e941b98cfe 0xd2633988be8627) (w 0x364221bc5ad18d5 0x1924632455f8cfe 0x20a62dc8c7a8f2b 0x31a2425c4531a29)) (q (w 0x19c469148578ce2 0x22b61578d3c90db 0x3c2458c6dd1ba5 0x1682076c0ed0016) (w 0x1412078c59d0caa 0x16a4638450585d2 0x10b401d8d448b3b 0x16bc2da896c8b43)))) (q (q (q (w 0x23e403e8842916b 0x23e403789589173 0x23160588bb4917f 0x19fc2768ac118ad) (w 0x76466b48c9976e 0x23462ae8b0a919b 0x3492323c5290c8d 0x327448a48d78032)) (q (w 0x2ac6668af491b7 0xbec17b8279066a 0x2d045848319044e 0x7e416d8b3b0e86) (w 0x96417b48df80ce 0x1d0c5a088df044e 0x89a46fc1f905b6 0x16a46678285143a))) (q (q (w 0x1bda48bc59d03f2 0xc640158ccd0156 0x1efc4d082fb0ae6 0xb6c39e873b14a6) (w 0x72c2ae830f0002 0xae03381f90b52 0xb6c5a089fd11bd 0x1e3a46fc30f0002)) (q (w 0x32fc37b86950976 0x2d2401184590c36 0x237c3e385730ae2 0xac1148227008a) (w 0x43a686f50fa6 0x16a42c88d17061e 0xb6c48b855d03f2 0x19c2ce85bb0396))))) (q (q (q (q (w 0x1a5c579878e8057 0x1d1603384590e8a 0x1d1434e84b90f1d 0x15c430d825b0056) (w 0x446f87c70ae6 0x16742dd8d17061e 0x16441148045044e 0x1a762ae81f90b52)) (q (w 0x292a375c0670dd5 0x199a291c69f0a46 0x13d442a47458ac6 0x1b5e36b868c8f1f) (w 0x58e17d81630ae5 0x8e411e82890589 0x163a162c1e10692 0x9ec13c8917960e))) (q (q (w 0x27ae4b88cec84f3 0x179e2f3838f0d89 0x8e2021c0430401 0x3ba4fec06b041a) (w 0x15ba50ec0110012 0x19246484a338b9a 0xa043124a3b8ca2 0x1efc4024a4b84ee)) (q (w 0x201426988169583 0x1fe45a087bf1776 0x16d42e58d791002 0x34e41e548178396) (w 0x42a56fc3a505b6 0x2b8e18b83150092 0x2bc602a80590225 0x2bce02780530225)))) (q (q (q (w 0x1eaa4e7c9cf0d05 0x5c00585410242 0x11642e78a2c95eb 0x2c1e03385730ae2) (w 0x2c2e33d84131765 0x2d261d981070635 0x2dce34c852f0d99 0x28b2205c78d0815)) (q (w 0x1e36033852f0a66 0x1b225dacc271025 0x17b435f46c985ba 0x19c0484bbb92ba) (w 0x24e03380928123 0x2f125e5c0671809 0x19c45b4bc580ce 0x2f460338c66916f))) (q (q (w 0x1bba003c067000d 0x19c37c46ef80ce 0x1bc603386f08df3 0x1d3237bc0670ded) (w 0x19c5b8474d80ce 0x1d3e033874e96e3 0x1bd23a4c0670e91 0x19c38646f580ce)) (q (w 0x28b60338a2c8e1b 0xdca5e9c0671a09 0x19c5ed437380ce 0x21ee033887a97b7) (w 0x632033c0671abd 0x19dc6c74bf38252 0x1a2c33a891e980b 0x169c48f4c27944e))))))) (q (q (q (q (q (q (w 0x1bdc3a64c2f923a 0x28ee51d8a269877 0x316a632c0d3163d 0x72c4764c678ac2) (w 0x18543194c6992be 0x31c6687882098d7 0x31ee13682650c65 0x15742fd85a51869)) (q (w 0x75437b8734986b 0x1d2439c82008e6b 0x1794253862e8403 0x32fe37c843a993b) (w 0xc64662c6430b1d 0x48c2754ccb951a 0xbea676c4bf0cfe 0x17545164d058396))) (q (q (w 0x8ec01982369a1f 0x2abe32f8aae9a2b 0x345e33186590b35 0xcaa59ec1bd1679) (w 0x348e3328657023a 0xbdc17c80290e69 0x349623a861e8e6b 0x1fdc4d986010d9a)) (q (w 0xe5269cc7ff0fca 0x167a69ec243049a 0x357e33d8211083a 0x2db26c7c27b0c11) (w 0x268c529851901b2 0x36460738c0c96db 0x2652046c2710119 0xe8c18b8da39432)))) (q (q (q (w 0x374e1af8b5a9b8b 0xc5a648c67d1921 0x18ba6f3c2db01fa 0x37ae2e085c3095a) (w 0x316a6f6c67d18cd 0x4741964c5b8cfa 0x171c33886c09bf7 0x387c18b45c78b82)) (q (w 0x13cc4c44e0185b6 0x386e0fc8b089c33 0x269a5a9c1f916a5 0x38c64d98e2d8d26) (w 0x2a8a71ac2e50ccd 0x14c45e24e378bf6 0x2faa71cc6cf065e 0x34742c94e3b8cee))) (q (q (w 0x38f62e98a2c9a3b 0x89a71fc1ab10c5 0x9840154e099c12 0xb6c70d82f7075a) (w 0x1cec54689a114a6 0x72c39e87bf0ae2 0xcaa39dc5a90aba 0x38fa6cbc3291b2e)) (q (w 0x36a44c44e3f89f2 0x1a344c44e3f9c7e 0x102e37c840a9c83 0x26341278bbd0b8d) (w 0x15ec6048578977b 0x390e6e589649813 0x39162e285c309e6 0x2622723c9cf065d))))) (q (q (q (q (w 0x35d43b24e459c8a 0x1a4c4868b0906c2 0x26344b8866d130a 0x1a2c4918bef074a) (w 0x7c41078d7317da 0x24dc2e285c30b36 0x35d672286751c7e 0xb4c37184b30c5d)) (q (w 0x9247228d7505a2 0x38fc2e0824f0b86 0x391614d8e0a9aeb 0x93c4b88a070af5) (w 0x281e2e285c104a6 0x316e2e285c318b5 0x2cec4d98a990629 0xf42724c8010fee))) (q (q (w 0x2a5c2754e4b8756 0x25c43398a069c9b 0x9741308570940f 0x38fc1d289369c9f) (w 0x394e27c88629ca3 0x6a416b4e5580fe 0x93c12484011296 0x8e40ef8e3f0886)) (q (w 0x159472a84f910c6 0x4741934443940e 0xf2c1cd8e511246 0x394671f89370536) (w 0xd7c72ac1a31109 0x395272bce3f126e 0x1b744c6875b0a32 0x1a0c2d589851bd6)))) (q (q (q (w 0x1ddc3bc89a31502 0x13e44318e571ca2 0x25ec221890d0e46 0x169471b44439aea) (w 0x1b644c2898d0e47 0x19c1894e378dc6 0x1aac3ad81ff0c0a 0x2c243678a0b05f2)) (q (w 0x26844d98a531346 0xb6c1e587750eee 0x19e1b08693074a 0xc4e03981df0471) (w 0xc1418480e5072d 0x248c1d28e36872f 0x19b4503868d144e 0x262471f89370536))) (q (q (w 0x39466ba897b0886 0xa6c39189d11319 0x110c4c48d7512f6 0x395c5f789849caf) (w 0xca272bc4431312 0x19e45138e598ca2 0x396e1cd83a51246 0x1a3403386d91319)) (q (w 0x25c43358a271246 0x39444868e5b1cae 0xa6c4a684431312 0x35d44bd8e3f126e) (w 0x19c5f782d280cf 0x110e1278e3f0492 0x2cec0fc8cc715ad 0x331e3fb8a8d1002)))))) (q (q (q (q (q (w 0x24dc14d88371149 0x924168819b1c7e 0x23d44c485af049e 0x110c71f8d7512f6) (w 0x394442406780ce 0x22161b388848887 0x39460e987330e91 0x395e34a850f0d51)) (q (w 0x397632486590609 0x3932622cc451001 0x6a47294e4d8cfe 0x38fc127824905ae) (w 0x9241688d491cbf 0x93c10c80591c7e 0x107a6a4c0671aea 0x35d42248c3300b2))) (q (q (w 0x19c6a482331cbe 0x33b401a87909cc3 0x10542a7821b023a 0x39844a58c331bd6) (w 0x13e44318d490466 0x19c6ba824f1cbe 0x14411982188f23 0x352602c8df28467)) (q (w 0x17142e0822f0af5 0x17fc516422f80ce 0x93c513821a9bd7 0x1e444c4866d1aea) (w 0x1e447204df380ce 0xa6c1d28e371c83 0x1e444c48e3f126e 0x37cc1068923140e)))) (q (q (q (w 0x37ce6ba897b00ce 0x38fc49b829b0505 0x19c0f88ae89c6f 0x243416d8e3f126e) (w 0xf02574ce371be6 0x193c5b484eb0322 0x38fc129811d144e 0x2ba44918679049e)) (q (w 0x4fa0c8c7911312 0x107c12782330b42 0x11246ba820d0322 0x2ba449180671952) (w 0x2292119c7911312 0xd841198115187e 0xa6c5138669131a 0x37cc4868e3f126e))) (q (q (w 0x1e444c48ae91246 0x8ba0c8c19112ca 0x8be3c889890cd6 0x1a2c33b84f512c9) (w 0x218c3c889890467 0x2f3c4c241918322 0x644334898d0dc6 0xa6c720822f12e2)) (q (w 0x19c0f88d7512f6 0x3902033c7911312 0xb4c3c889890dc6 0x93c71f824900ce) (w 0x2c3c3e48c1480cf 0x3684547802a8323 0x25141b583590396 0xacc47a402b8b96))))) (q (q (q (q (w 0xc5c0558734845f 0x7fc16d8e1b05f2 0xd8458c809717ce 0x20845a08b3b0d26) (w 0xe9471688191346 0xf2c503822e8157 0x110c1c5422f97ce 0x243432c834f06ce)) (q (w 0x25ec33c89230156 0x263437189850cea 0x1a346d4893713a2 0x2ac486822f129a) (w 0x208440c877d1346 0x25ec49183a51c5a 0x24dc4a686750cf2 0x1a4c37189851b52))) (q (q (w 0x8be4e8898d0d1a 0x166c49181f11631 0x9262e285c318b6 0x2f5471681f11cb5) (w 0x204c59d824912f6 0x1a4c5f388071366 0x8bc570890d06c2 0x1b8c4c28da9126e)) (q (w 0xb4e34689d1131a 0x2614169894511e9 0x24341b0868d0dc6 0x27444c6822f15c2) (w 0x25c2169cda9126e 0x8be11782d317d6 0x8ce117823310c5 0x25ec0e1870917a9)))) (q (q (q (w 0x2cec5a0824905fe 0x1a4c35588f51026 0x1b8c4c285cb128a 0x24344b8836101a6) (w 0x8cc324866d0cd6 0x36a449b868d00ce 0x8bc43189d1131a 0x8ce0e182fe845f)) (q (w 0x203c54687c11aa1 0x9262ae8807101a 0xb4e4d9839b1c59 0x2f9c31083c7134d) (w 0x1f3c4d187df103a 0x17ec2e587cb151a 0x1734516438b8d26 0x72c17b44438b9e))) (q (q (w 0x1cd63b38e2c8893 0x37723c8cc291c59 0x16023e4c55d0396 0x35ac2b748638386) (w 0xb8418a48f58ae6 0x25c637a87d2929b 0x281e0e683f50ae5 0x2a3e1178e531311)) (q (w 0x1892574c39f19f9 0x1bc2587c4750c02 0x1aa25b4c74903ee 0x1aaa62dc69509fa) (w 0x28b26a8c69706b2 0x1a4c5cf4d6b84b2 0x377615783ca9aeb 0x189a39bc70d0e6d)))))))))) (q (q (q (q (q (w 0x114c30f4df388a6 0x1fe44d185d10d52 0x80a71bc7ff0fca 0xe7c3a642038e6e) (w 0x2f7c4d347378752 0x38661178e189c7f 0x47418681990781 0x93c70c89650cfe)) (q (w 0x2ef2127ca8f04a6 0x2a3a129c98d0dc2 0x6a441f49658332 0x2a3c1178989150e) (w 0x2ef436e8984977b 0x22944ca834f0b8e 0x1a0c400877d12ca 0x26241278923074a))) (q (q (w 0x94c49b898d045e 0x68c4428e22849f 0x2a3c49b8965114a 0x93c34188010efa) (w 0x2a3c0d5822f1312 0x20fc15b8836849f 0x2a3c0cc81a9114a 0x94e49b822f1312)) (q (w 0x261436e84ad0c69 0x17042e1898d04a6 0x2db472a425380ce 0x1a0c3fc8361151e) (w 0x8bc4c4824f121a 0x2a3c0d58253126e 0x94e0f88592849f 0x38ac4c245c7864e)))) (q (q (q (w 0x19c2e085c30b56 0x19e127822f1312 0x17142e18e191c85 0x2c4a033c06712f6) (w 0x18ec2c7422f8562 0x17062fd8b9f049f 0xa1613e82850b1d 0xf2c584821f05ed)) (q (w 0x170e3be8b3b1682 0x1e57180070e21 0x8a22e2c3a51c35 0x1c460e5855d11be) (w 0x1d32404c2ed1011 0xd9c605483f838e 0x1d2c3d9851c910b 0x1d2e2eb86aa8a3b))) (q (q (w 0x334c66b803901d5 0x2296032822c8f67 0x237e1c286e110ad 0x1aaa323c6dd0c8d) (w 0xe94367490d8d2e 0x72c1af82fe9247 0xd740e782fe926f 0x1d2e1b2874a92cb)) (q (w 0x109a10fc21f1829 0x177c31c497b895a 0x26260728a5e930b 0x24324c6cab301e1) (w 0x7d45164a5f86aa 0x8143a44a8f880a 0x17046118a4c840b 0x2b8e0338c129567))))) (w 0x9525dec2150b3d 0xcb41db83b9037a 0x609c0670656 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,562985691576197149),(2,68723839262749),(3,421964425521710937570674693505602948218884),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,37783101291044110716018729),(23,792726454290980997),(26,108312164221061),(33,10846928735012546469897),(51,235),(60,548888),(70,1067465272343003277),(71,1067447680156934276),(72,389300641935207681905832873525591345864708),(73,38365811920806453636391324482660539411576364630033),(75,14020088513050473668653),(76,8892371093253319286929),(85,37783101291024869933637685),(87,129660319644891343849947155),(89,111225344864159681416273961),(93,36875853429412795251048468),(94,237502900961340),(118,98966516727957),(120,130857387475110),(123,1396149973036507155),(134,689133764974657566),(137,122060220711062),(166,2398355985748178911254),(168,8080475631340185878675),(169,1441187619047546897),(172,216060880781411),(176,127008023093384),(177,257522057164172478927826354196),(180,708130115659372115451963482134),(183,102265185853589),(185,1108007568553951367),(193,1396151622304178198),(198,1121514518809403542),(200,272378244514577812723161440294),(203,138554573168781),(208,1153054011597365424),(216,125359158239381),(217,1040432131183337631),(218,9445872508951535780027),(219,1139548159443738805),(220,968374537145360519),(233,10773132750418941878276),(234,10773348923201055662084),(235,11437373174605322559513),(242,99517413433477),(245,810742502202318980),(246,1026915284316102788),(247,1026919682631049348),(256,262460819745340580137078677510),(257,262474118076930293647676858374),(258,262474118076966323544475885574),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(271,886398317425758372751909134373),(279,36573843258872979710517265),(281,1387199398966370324),(288,1612350795918647366),(292,943344466148634024904693162025),(295,13208422760010325221414),(297,13208620918393929523270),(305,128452353101016640017170444),(316,886458763716739078921877053478),(319,1396146124410445839),(321,175926222970928),(322,13208337187768711503919),(323,128452426897000134244352014),(342,1441187618913361937),(353,8633945523490613698722),(354,579425156325521922339992903816),(361,1860091657854001255),(385,103366241058964),(390,1107989974220185750),(393,815244452427931781),(403,104465886920854),(407,210015110283326),(409,999917328669024391),(413,126035017979635242799349786),(420,1031427681311695017),(421,1108003719927685270),(440,117268165960611931365933084),(441,307041168527758110209454997532),(442,8633945525140149616802),(443,8633945525139679756445),(444,9335106449725394895010),(451,309521886228302928163606331430),(453,108505704505395335228334145),(454,8633927506343123763357),(457,9335106447525364908189),(459,5111771392894694557955879068795033),(467,1441187618040832017),(495,1031424932129833108),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(507,1459221259950268420),(512,125358017388676),(516,1468220762757849094),(517,30830486412040401280090116),(525,999917328669073543),(527,1035945575865442438),(539,13208377720165559099433),(540,127008022667411),(541,15053020595190753755202),(543,923326993851793540),(545,2292182188181463838263381710028846),(546,932334193106534532),(548,11363649245956354228265),(549,986377388634980484),(550,119860593524899),(560,14130692406402655993924),(578,1153060609002676400),(593,70730204196258027511496836),(596,112713230590085),(609,119861130453138),(610,206716307120231),(625,69521167678161807717236870),(628,14430101654),(631,1261023840260243464),(632,74357129229057803179778183),(640,126035018123768025208995866),(641,4464580475936642949149),(642,1031423831812808851),(644,562985691710455837),(654,307041169708493860410606764060),(657,1153060607526084765),(661,9445872508949925167261),(670,75264266387692935362035880),(680,73752887527039390570430612),(687,968382783818088601),(689,15436906723),(702,129757741613220),(705,3456759802112509794809503356636015011421011972),(718,13208364209366676987945),(720,125357614342280),(736,115465624150917801633890342),(737,1072075721353374567144484126761),(738,11437445232199360487465),(739,886422498856947903115492646982),(748,13429734148748914294828),(749,13429788193594314162220),(750,13429788191944442740780),(753,9003096601389706944685),(755,9445872508950931742893),(761,1080994217999302828),(762,1135039063399170220),(763,1135037413527748780),(772,13503521126143398363182),(776,131957436235982),(777,131957436039342),(778,131407076245678),(780,1135039063399170237),(790,5213203265182545509298726564601992),(792,9076798001592627814550),(803,1139543212245295261),(835,140754200461543),(836,136905708437697),(838,2097401),(839,12950091770787864870978),(846,59488956659663841706005026728650768388),(849,74357940935341591244529842),(850,76171588000250308236583080),(855,1711436585126035516),(857,1612420614974136387),(866,1153060608667254972),(868,1387141674538803225),(874,2231322579063310946018978504687638),(875,16980582641),(877,139104932782273),(885,30225949706249592599789572),(886,1396146123605008409),(887,1769950938648330244),(888,1787965337157812228),(889,1153027620096827559),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,7748447747163028619411),(894,15385147558008749203476),(895,169882935853116),(896,3547423),(897,11843318661460032880688),(898,1860038327513047078),(899,3318029),(900,96768365985831),(901,3481873),(902,1769972931565568044),(903,3252503),(904,589428548463732511108972005697780283940902),(907,3449113),(908,3514649),(909,3547417),(910,9445818463005751771311),(911,3318043),(912,3416349),(913,4612194981816908103728),(914,3514653),(915,3547421),(916,3383583),(917,1080989263015518249),(918,3514655),(919,132506654548103),(921,3252517),(922,1400688211173105726),(923,1819512527936544812),(924,3252519),(925,10957829906074121445417),(927,3449129),(928,130307430416582),(929,3547433),(930,75566940623003356736667826),(931,14499618272979467206722),(932,1783483730447679532),(933,14020088513049668362285),(934,1819512527466643500),(935,1842030525603495980),(936,14942340130748496445506),(937,1878068121400131634),(940,1107989974219931699),(941,208915598639164),(944,115154169283443240294711316),(945,2924855),(947,3137847),(950,309519165813135867924619509791),(951,1896082519909613618),(952,968387732626989206),(953,210021687181374),(958,3547457),(959,3187015),(960,1099008066954502308),(961,3252549),(962,3252551),(964,3318087),(965,3318105),(966,262472003526792244406432153644),(967,105563317526592),(968,37783101291024319976538160),(969,14610298737421724516418),(970,77380587620358628872519861),(971,80273342496875),(972,756685010740740136),(975,3416405),(976,3449173),(977,1720443782971269151),(978,2810177),(979,3449175),(980,3514711),(981,8523395679379461947524),(983,1026900988382969956),(984,864771401797632064),(985,76471679358095995268432018),(987,1134987379439861884),(988,1080944183911415920),(989,963850593599782998),(991,3416421),(992,3449189),(993,3481957),(996,881451091072486304541118472233),(998,3449191),(999,3481959),(1005,819735405523927094),(1006,15053047628335000698926),(1009,279807698323500495343442067494),(1010,3481969),(1011,1035908187637710950),(1013,1860053722890649650),(1014,684627416702812184),(1015,810728206269186100),(1016,657604719426961424),(1017,1121499673590669445),(1018,1153060604975915181),(1021,3121529),(1022,8634116662475879710870),(1025,69521167673649411661299865),(1026,881506399244266231986032812052),(1028,63475357754257671850197139),(1029,544992733879042096),(1032,15790975927630359339028),(1034,1040424433662099591),(1035,4612231016111485132841),(1044,307042076661112988414421516332),(1045,126034354072493372836585513),(1050,131407076245681),(1051,544992733878943775),(1055,122105418945716624359235621),(1061,37783433336941040001228877),(1067,77380587534779238151790760),(1068,1134992872366907445),(1073,9003074083391570214949),(1078,5192923331761462141452026243301538),(1084,131957436039345),(1085,51177427936563469212387987540404125700),(1090,1711436586065338397),(1094,1157560358594560150),(1101,711649014467035166),(1106,89464347790445215033270289),(1110,563012082002829357),(1112,1139543212178325680),(1114,1035953266741813289),(1115,51177427936563469212387987541813526534),(1116,1116968032187777040),(1118,1108007568822427798),(1119,9150242661430939549736),(1121,1117012568181407864),(1122,1108003719121903763),(1124,64987068539191157731655734),(1126,9334921796642577686697),(1128,107598235332395619655786537),(1130,4612194980714980483113),(1131,8634058124478226407589),(1133,7932964725840985636894),(1135,9335079442971306139816),(1141,132506520191109),(1146,7221260807318735326679160785797124),(1153,1040435979809603750),(1158,1711436585125773371),(1163,886458763938104537795170590758),(1164,11843372695856515293204),(1169,1720442135247331383),(1174,562985691106377757),(1179,93091014645392451370721300),(1184,9150409303414520447096),(1186,4612194980714644938793),(1188,11437373174605322534943),(1189,16174841992),(1190,1396149973305188390),(1191,1040455772025577638),(1192,1040455772025577641),(1194,76473782561666368001384636),(1196,1116972980930379896),(1198,633901773896676373164203933900),(1202,11363649248705133256724),(1208,1643872141999194156),(1213,16174858436),(1218,9445872508951535943856),(1220,1139511323186667673),(1222,14094352912690812010558),(1226,1441187618913443871),(1227,8855473083358559150134),(1228,1720443783440949279),(1229,279807698323500494243930701892),(1230,1387141674270367769),(1231,3383639),(1232,3383607),(1233,3416445),(1234,7564052382712138514580),(1235,1720442135448969278),(1236,1396183508611162134),(1237,14094708639879320035353),(1238,1441187619047645213),(1239,1396149973036736534),(1240,26296534923593984560586772),(1241,3383679),(1242,3137917),(1243,563001634629001245),(1244,562997786539450397),(1245,3121521),(1246,309521886228302930912586989648),(1247,11363464594523139842073),(1248,11363568183911840456729),(1249,34155954856766561615052848),(1250,8744567407048492089396),(1251,134702322122872),(1252,141303955292224),(1253,9445872512251077689564),(1254,13208364209916567396422),(1255,25703686248),(1256,2072825),(1257,136901278269492),(1258,98964368982068),(1259,136347495432222),(1260,1396146124611641369),(1261,3121473),(1262,140753663410396),(1263,16712106215),(1264,176479804309566),(1265,3121461),(1266,111225640025578959729721392),(1267,10268180510),(1268,2548021),(1269,1026940575633997924),(1270,68309917077839400690581528),(1271,68311392817365298125914152),(1272,1108012517094514854),(1273,2398355985748044693540),(1274,1391648023146627120),(1275,968378385771675798),(1276,127008023134358),(1277,210015110414430),(1278,824251651548455047),(1279,140754468937974),(1280,27808319423442321341054988),(1281,1108003719927292054),(1282,210015110414398),(1283,13134550210374361489413),(1284,122060220317831),(1285,1720442134173589559),(1286,1720443783441031223),(1287,1396146124611698710),(1288,226503757905968),(1289,562997786539589663),(1290,549499632041312304),(1291,563000535318773820),(1292,2629943),(1293,19647332235247981995261972),(1294,98966516703367),(1295,1387138925356941332),(1296,14130714927699797540944),(1297,279807698323500495343442247728),(1298,136905640345652),(1299,16712106167),(1300,210014103388211),(1301,1139543212245614780),(1302,262470492037476332793191841836),(1303,140754200461527),(1304,139104663568436),(1305,107598567378292548068548676),(1306,136905573802167),(1307,1098981675319402643),(1308,968383332164452484),(1309,1121523313090568342),(1310,9445872513898734166197),(1311,1108020212937572502),(1312,4464580473187998277652),(1313,896309245586243719),(1314,855784545856962695),(1315,1107989974219931795),(1316,37783101282029214879703069),(1317,13577312602188096593959),(1318,1720437186975481918),(1319,13758939272),(1320,1053947328648847525),(1321,3416373),(1322,9445872508950931939516),(1323,16980582615),(1324,8855464059666629992472),(1325,69822808711137822655037572),(1326,1071983718196240553),(1327,1711436585125814331),(1328,855784546259771542),(1329,3137857),(1330,495447640419844144),(1331,4169428083101386915888),(1332,34155880939183128199897108),(1333,4612194981816908349520),(1334,102770058424580225307541533),(1335,3514709),(1336,98966314680372),(1337,117658012532800),(1338,563016480854868028),(1339,1108003719122149526),(1340,1607847196291219518),(1341,1139548161054597308),(1342,11342733448),(1343,1153060607592603709),(1344,3449209),(1345,544992733879058492),(1346,21542936680),(1347,4464621029774571585553),(1348,16980582631),(1349,118210788843670),(1350,3383655),(1351,144296839210555928168030771995941166981159),(1352,210013029883966),(1353,9445872508952140095696),(1354,139104396099813),(1355,116010759012502),(1356,210013029646387),(1357,139102919516314),(1358,116011094679716),(1359,9445872513900344877244),(1360,1153060607727632589),(1361,37783101322570960462135344),(1362,127005405552775),(1363,1153060609606459549),(1364,131407076188334),(1365,1085498366040219824),(1366,9445818464105330745541),(1367,1153060608667254963),(1368,9224371956933029240979),(1369,945894395627069972385255710814),(1370,11843233067774922489876),(1371,15237506058024618049606),(1372,9445872508950126370985),(1373,4612194981814492184624),(1374,1391646373409366038),(1375,968374537145335958),(1376,1032535084037082625523725967380),(1377,1085473624411127944),(1378,170978420703292),(1379,626473226745008739485014466695),(1380,1391681012522254396),(1381,37783433282875301464145940),(1382,175926223011895),(1383,292766964819337236),(1384,11807069261185709252668),(1385,208915598770236),(1386,37782326356633689086378022),(1387,1396151622304153638),(1388,1616859344019447902),(1389,68723839320093),(1390,292766964819312678),(1391,2398346975800010866710),(1392,16712122549),(1393,76473819180408546650243222),(1394,31434469665959508711882760),(1395,4990076947966727011303534261092500),(1396,210014103412795),(1397,292764215704682534),(1398,13540387581146570522690),(1399,2271904730338006202848682145497134),(1400,122060220457095),(1401,122060220211335),(1402,127008022716563),(1403,623995533130319274531454812356),(1404,9298240007366002417800),(1405,9335106447525834768546),(1406,210564866080828),(1407,1387141674270367780),(1408,1121496924677243028),(1409,9335151505515361181892),(1410,76473634987712128721838227),(1411,3969686470582679748221268326546125840978395172),(1412,1396149973036736550),(1413,15503941847),(1414,210023566000190),(1415,13577312602189103489072),(1416,89464680070542517336350758),(1417,4464580475936643088413),(1418,1139511323186667653),(1419,208915598770268),(1420,1396151622304178214),(1421,140754200477925),(1422,8855464076159572877366),(1423,2398355985748044693524),(1424,633901471333153051283839123660),(1425,4612235516959917588540),(1426,4612235516959917514800),(1427,1040432130579267720),(1428,4612194962023282827317),(1429,8117414155484147056661),(1430,544992733879042079),(1431,98966515687445),(1432,140754199961781),(1433,37782916805584028181168148),(1434,93699942342885263777652774),(1435,14020088513049064480837),(1436,1098981675453816996),(1437,3547447),(1438,8634116660276118233255),(1439,1387138925356941337),(1440,3547445),(1441,9003042535651304448173),(1442,13134635782615975370820),(1443,1445724207111176252),(1444,1396163716931960863),(1445,1098977826827509908),(1446,1387137825643986969),(1447,1860038327513047062),(1448,1139536614974136484),(1449,93695551328666361425813529),(1450,1121531005711491109),(1451,3481897),(1452,9445872513900344737949),(1453,1387141674136125469),(1454,176480005619772),(1455,563000535318757431),(1456,604183050712062203909672083493),(1457,9224227824150620070042),(1458,11437274089914821238809),(1459,4612100397425888780319),(1460,17613609726801645310645872814238875652),(1461,1711436584052031539),(1462,1878069768117198877),(1463,1711498158918041660),(1464,389300641935232441916208542080267184160785),(1465,210014103625815),(1466,14020088513050473963612),(1467,14020088513050473570349),(1468,11806425149670295044113),(1469,1441187618913329169),(1470,7084252354570109820981),(1471,623995531359238162279860240532),(1472,37783101313563761341874224),(1473,117659825012788),(1474,1400652473018236948),(1475,2398355982998929981462),(1476,1099004218328064164),(1477,114362363977861),(1478,1441220604597764125),(1479,3137895),(1480,1720442133703827487),(1481,9187334333253817720985),(1482,13134568226422339821604),(1483,1080990366486618164),(1484,702645114888167556),(1485,819741999976079414),(1486,4464580475937112907807),(1487,1720442135448969310),(1488,1040432131183132807),(1489,136905574195415),(1490,136905574195431),(1491,105565935476894),(1492,136905573982401),(1493,136903627645109),(1494,3121509),(1495,1607853794636169276),(1496,1108003719927685318),(1497,135254628819142),(1498,1715907196317302832),(1499,118210789040275),(1500,9150553435095270719608),(1501,633901773896676373163666931885),(1502,9076838540037124972679),(1503,1107994922022486151),(1504,614092010897345138692159750264),(1505,131957435981998),(1506,33551491928950896100589612),(1507,208915598376989),(1508,1071983720276615343),(1509,3166850113202627131669033295454382120826470417),(1510,1098981675319574661),(1511,4612194981816907989030),(1512,2150190453584585897409895756611588),(1513,14905446628855839596585),(1514,4612194981816908087334),(1515,9334876759545986883717),(1516,13171484235866900856880),(1517,262470492037476332793527459884),(1518,13577312604388730921008),(1519,13208422760010325221446),(1520,2535603289261842429467073706270749),(1521,85837127803408787481796628),(1522,118209782243481),(1523,14020088513050473963580),(1524,1135024764445753439),(1525,16712122597),(1526,16711999717),(1527,2040049),(1528,1107986125592977431),(1529,1121514518809600159),(1530,103366240837765),(1531,9445872513900143747260),(1532,792728653515522181),(1533,1108012517093875847),(1534,9003042556540749947013),(1535,124807187701924),(1536,124806717800596),(1537,140753663541424),(1538,139104932995287),(1539,120410953269398),(1540,73753182891143742128226472),(1541,1711436586065297437),(1542,1031423832416747653),(1543,1108016912255041711),(1544,1107986125795221654),(1545,9076667379610442629270),(1546,13208364209916567396390),(1547,1040435979809603759),(1548,1040435979809628310),(1549,127007552766087),(1550,963870386419851397),(1551,14130629346660748673046),(1552,34155954825241364089143327),(1554,1080943079768596521),(1555,136905573056566),(1556,1724914395572043824),(1557,11806425149670160588817),(1558,1107986125593821247),(1559,8486529194685113376822),(1560,136902151168181),(1561,16174858376),(1562,4169428086951623770150),(1563,1135011022027219100),(1564,1108016365720871110),(1565,262463237744553761983627837444),(1566,8855301925678172479529),(1567,4612077867333123964959),(1568,9297978754048064987190),(1569,9298194926832661831741),(1570,207262304419888),(1571,9297978755151536250903),(1572,77380587570812985120686244),(1573,7896021713497137275014),(1574,1720443782971244575),(1575,1121500773102297238),(1576,8855464075059792781364),(1577,1080990362527146085),(1578,810733703222796349),(1579,63777589254200074196631684),(1580,1153054010657964239),(1581,1711436585126060123),(1582,11400641839687277518884),(1583,210022760923198),(1584,1396214294936739862),(1585,89464348038150891925479460),(1586,2398355985748044693529),(1587,9076870067985376010409),(1588,8412679160296561352741),(1589,72846488530926476014780590),(1590,9335151509363249086643),(1591,1130538760830238870),(1592,210560839303228),(1593,1441214007528095785),(1594,1657386792460812336),(1595,1139536614974202029),(1596,968373436358566035),(1597,1085498366040055973),(1598,1396149973036482579),(1599,968380035039142047),(1600,74961333785352945877303326),(1601,1117018059497611305),(1602,9445872510600199241915),(1603,115461677146725808306569278),(1604,108202698242201285109932073),(1605,108202698242202934377373737),(1606,936862535100989575),(1607,74961333834901890245099640),(1608,1040432131183288470),(1609,886440029462144617835840471141),(1610,981897982156210240),(1611,1396183508611162150),(1612,1720442134173540383),(1613,15385134050510616698930),(1614,1153060609002946765),(1615,11437260579116744433689),(1616,122060220391559),(1617,1711436584052072477),(1618,14130629332913430413334),(1619,107599010140684363347304516),(1620,16711983287),(1621,208924121587772),(1622,1711436585461653564),(1623,1711436584052072507),(1624,1711436584052023325),(1625,1711436585461653596),(1626,9150553421901131186296),(1627,210014908588079),(1628,9076766473646994022559),(1629,1720545485649223727),(1630,127008492937426),(1631,262470492037476332790507159556),(1632,1098981675453816980),(1633,1603340298196131876),(1634,13208364209916566986790),(1635,113945095885355380191453225),(1636,11437229051170506792998),(1637,1022632168259496368033604354070),(1638,13208337187768711176199),(1639,13208337187768912715823),(1640,4464598511778850947140),(1641,1139516820879220884),(1642,13134568226422474448964),(1643,1139516820879220900),(1644,77380587498735597255950484),(1645,25636462686),(1646,210013029646395),(1647,210013029670971),(1648,1108016365720871127),(1649,14020088513049668231213),(1650,175930249584699),(1651,940942028867007175288410374204),(1652,108312969494662),(1653,89464347758918367367462917),(1654,122060220588179),(1655,89464348029139843910148101),(1656,968378385771700374),(1657,122060220710935),(1658,74356870862035935812698271),(1659,118210788769887),(1660,118207567093831),(1661,118203875909655),(1662,210014103388219),(1663,4464607518978239905830),(1664,2271899778577775274351287710793772),(1665,12064648055249806393410),(1666,11363649242107862130708),(1667,981902380337037398),(1668,9445602263833748308143),(1669,74961592138865116760277112),(1670,118211594346631),(1671,20771398479259925572409333558976823340),(1672,549490835948290108),(1673,9150553435095270621214),(1674,96768366002309),(1675,130857387319462),(1676,62870636590030026458628232),(1677,127008023117960),(1678,886432171444096440866301599782),(1679,122060219670551),(1680,1117025213370474616),(1681,968389931113570457),(1682,111225344864161882050388047),(1683,2941239),(1684,1616826354777866278),(1685,1724912745834553363),(1686,1932057985513848840),(1687,1896029188494884872),(1688,8892384591956164354210),(1689,134153036538019),(1690,74357461301979076122427542),(1691,1080983771162443888),(1692,13909394532861196697679),(1693,114362967720069),(1694,864795044384989340),(1695,209461327659056),(1696,127008492937366),(1697,114362498031751),(1698,125357614235780),(1699,74357461319984127709347974),(1700,1108003719927357575),(1701,13960265861),(1702,125358285881542),(1703,31132238211059700178690070),(1704,1711436585125765173),(1705,122060220588167),(1706,1040457421293019305),(1707,7895918079571503816727),(1708,139104933036225),(1709,131957436063918),(1710,886461786031288140784655122479),(1711,1040455773166313607),(1712,981897982155882520),(1713,11437274089915626545177),(1714,1468220762757849127),(1715,13208337187768711651407),(1716,9076653868811560542377),(1717,2150158270771006118243477641109550),(1718,14020088513050138124341),(1719,16712081601),(1720,1724945734069534770),(1721,16980582646),(1722,1720443784716410974),(1723,6198795139782940852264),(1724,206716307120169),(1725,9335178535360469500124),(1726,16980582583),(1727,9445872513900143747292),(1728,1121531561575596182),(1729,1108003719927292057),(1730,1085493418036592804),(1731,9445818459157528420528),(1732,128657491894407),(1733,9076798001593969991833),(1734,8855464068462723014696),(1735,13503521126143398363185),(1736,1031423832416788613),(1737,846776246016852101),(1738,1108016365720846407),(1739,74357424264358147099312296),(1740,36876406948852789460844624),(1741,140753663525040),(1742,197370525368382),(1743,1031423832416821381),(1744,13134590746619634556964),(1745,1400655222267109407),(1746,1396151622304153622),(1747,1860022383923314710),(1748,2040001),(1749,1040449725517054102),(1750,562985691240456221),(1751,132504305868953),(1752,9002898420463094104198),(1753,1441187618577842207),(1754,16712106199),(1755,140754468937943),(1756,1108016365720846543),(1757,139104395968732),(1758,139104395944091),(1759,544997684567384131),(1760,1400686561704026167),(1761,792726454291046533),(1762,2398346975799809400854),(1763,1031427680908943508),(1764,119857170555026),(1765,130857387704535),(1766,134705678311574),(1767,5436399685),(1768,92919001432212),(1769,1387144422915194909),(1770,130857387614374),(1771,999917328065290393),(1772,16711606453),(1773,14130701413602044952646),(1774,11806425149670295044141),(1775,114852565098909482709688373),(1776,9187302805306371940415),(1777,2040031),(1778,9076766473646994022553),(1779,11437373172956055117849),(1780,16711868597),(1781,18777597050402363529304283675741339692),(1782,1071983720276615337),(1783,16712122595),(1784,9335151512112632447140),(1785,111225344855152483034046512),(1786,16711999669),(1787,14429708423),(1788,140752254009439),(1789,9076766458802244731033),(1790,1387141674270367764),(1791,1616828004045307942),(1792,4464580474287509905430),(1793,11363487112521276694548),(1794,118211258417287),(1795,1053968221315735687),(1796,4464580466589988864036),(1797,1441187618913443888),(1798,27649843304),(1799,24093073512),(1800,118211392774279),(1801,4612231011163078926365),(1802,968373436022988947),(1803,132506520330373),(1805,11437445230550093045801),(1806,1099005318040944804),(1807,20871848040),(1808,9003042556543770403012),(1809,175926223011871),(1810,1720497661390233703),(1811,114362498228377),(1812,936857587298803845),(1813,132507124990128),(1814,1720443784716410942),(1815,96768365985945),(1816,1860055373164896318),(1817,14020088508101866037301),(1818,75566940623001156505231541),(1819,113945870734198511432958029),(1820,63473172402018691619650015179443634207),(1821,16711983319),(1822,20771479616327491572077834781940203566),(1823,945894393044345653132953960510),(1826,1441249191900184631),(1827,563016480854884414),(1828,1697908740726382630),(1829,175926222913567),(1830,999917327058518166),(1831,13134550210374361653293),(1832,262460819671553603842240454660),(1835,208915598770267),(1836,1108020211259728038),(1838,135802303979684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695618,get4 s2695618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a00fc01f19d5 0x187a413c1990352 0x214a23dc47308f6 0x33ae6698c238356) (w 0xbfa14fc29f0e91 0x326270cc1c506ba 0xeb466e4c998d36 0xb6c0e2858299bb)) (q (w 0x143c3c945838396 0xaa414f4e418a2a 0x59e0b383c8853f 0x1b741a782331891) (w 0x21aa119c5df1456 0x11746f942a98332 0x37ce58784fd0a3a 0xb74721cbd10b1d))) (q (q (w 0x394e0e2864305be 0x39560df81bd0651 0x396e0e2836905fd 0x164a72fc2dd0fd5) (w 0x4040574e6183f2 0x1b7448740af8286 0x398e245862e8203 0x2492732c65b0af1)) (q (w 0x40c63e4e678dba 0x31f62b085788207 0x241c48489c50cde 0x9560338254938b) (w 0x18b23fec0670ff9 0x19c1c9462d80ce 0xe36033838c8727 0xdd257bc06715ed)))) (q (q (q (w 0x19c1bb437580ce 0x2c860338b2086ef 0xde2528c06714a1 0x19c57d437980ce) (w 0x2b9e0338ae695f7 0x52007c067001d 0x19c00c401580ce 0x21b6033886c8033)) (q (w 0x128a698c0671a61 0x19c70344a380ce 0x14f6033853c9c0f 0x3622161c0670585) (w 0x19c1624d8980ce 0x235e03388d6858b 0x1faa033c0671679 0xdd41814b3d85c2))) (q (q (w 0x1a5e34b8b3c9cd3 0x6ac59ec19d1091 0x39b600787ee9cd7 0xdc21d0c3a10e99) (w 0x643ed43718dea 0x643db4e6f801e 0x12746c4800f1ce3 0x1bdc41f4e73894a)) (q (w 0x6400a87e6907f 0x119c2fb4e75801e 0x252c0d885589cef 0x547364e79895a) (w 0x643cc4e6d8032 0x15742b84e7b801e 0x3c00a8e709cfb 0xd441ae874c9ce3))))) (q (q (q (q (w 0x3a061b388709cff 0xc22741c07f1865 0x243a742c1bf0376 0x2142743c86501a6) (w 0x2cbe597884701b2 0x2912154c1a30551 0xb1c12a4a458232 0x69c44b4e89857a)) (q (w 0x68c43b4e8b8326 0x2ce2747c1ab1d1b 0x952748c67303c2 0x37421dec3bf077a) (w 0x2bea1dfc07f1cf2 0x5400d4e79851a 0x1b12749c00f0032 0x3a43f6426b84d6))) (q (q (w 0x140274ac84701c2 0xbb46484e978d2a 0x68c0d488249d33 0x39ee00a8e7a904b) (w 0x952737c0151cdd 0xb946484e9b876e 0x324433189509d3b 0x3a8615b8b129d3f)) (q (w 0x2382751c20f1205 0x3a6a752c1bb19ae 0x180c3674e9b8772 0x2bec14582349d4f) (w 0x35545e18c669d53 0x97c17b4c678cfa 0x1b3c6c783ca9aab 0x3aae0ce88549b1f)))) (q (q (q (w 0x3ab637486dd1279 0xf2a2e3c39b0b8d 0x180c3104eaf996e 0x3ace0d388469d63) (w 0x256252dca5b1d3d 0x166a75ac125023e 0x3344334eb79786 0x35f43db4eb99112)) (q (w 0x2f0a75dc119021e 0x345c1938bc3852a 0x345e1078e9f1922 0x3a7e25283fb0851) (w 0xb945a58c1315cd 0xc061808ea89d7b 0x1b744c78a790ae1 0x157436386c30b92))) (q (q (w 0xfcc0448a0094f3 0x2e3c2c94a018a2e 0xc1c57d8b7e9d53 0x2d6636c8b5896ff) (w 0x29e42aa83bf0f29 0x3a4453d81c312ea 0xcb41808ae31cba 0x2564522820d174e)) (q (w 0x3a746e8897f01be 0x271c4c98bd71282 0xb9429a83ab1372 0x664454807f11ba) (w 0xf1427981a31112 0xefe0d5893a8603 0x376427988670602 0x68c439430189ea)))))) (q (q (q (q (q (w 0x36a447f89b90aab 0x2e0c4ea81991126 0x135c18087959222 0x7745a8430189e6) (w 0x26ee4dd8be693ab 0x8f2522c60d0b35 0x6644334a79857a 0x376636e8d7e9707)) (q (w 0x9525efc5fb17bd 0x2d4412a4ebf8bda 0x1fc5218e829d83 0x6644dc88a89487) (w 0x13d443381a31112 0x3b0e27a8867077e 0x312c02ac0550471 0x1fc26b8dd10612))) (q (q (w 0x2bec10482389d8b 0x11845264ec791ba 0x172463644618aba 0x14d47638461060a) (w 0x1434266881512fe 0x2564521898f1152 0x66476280df01ce 0x13cc27a886700fe)) (q (w 0xfd423e8cbe88c3 0x135434c84df07e6 0x1d4c3d380af0312 0x207c16c87010f3e) (w 0xc1441088191036 0x12dc29a8ec7149a 0x20544bf855d0082 0x290c4c784610182)))) (q (q (q (w 0x3b1406f80e712b2 0x222403f80010746 0x66445481070346 0x271c49384f510ce) (w 0x1062798ec31326 0x100424484410a8d 0x36bc74184ad0ab2 0x100c26f40af8dba)) (q (w 0xf3c3ba899f1a8a 0x2bc292840088c3 0x15c6a240af9b5e 0x11841a783071896) (w 0x37440d48843056e 0x14d40ef807f09ae 0x210a23ec98f1152 0x207e15b87a78352))) (q (q (w 0x25fa636c4170b41 0x256440f8c6d14ce 0x2bc4c7847d01be 0x41c03f84d70a6a) (w 0x6ac49d89270746 0x1040ef85651152 0x6ac49d89c7096e 0x219c0cc8ec31326)) (q (w 0xb5a020c4f309ea 0x290c5ff82c516a2 0x39c144895915f6 0x14147628239047a) (w 0x6ac020897503c2 0x1fc76189c71326 0xc0427a88670332 0x3b02020c4f311ba))))) (q (q (q (q (w 0xa2457d834917fe 0x1fc162c239047a 0x2d145ba42d783c2 0x15ec23385f48693) (w 0x38c4403481f8afe 0x3941c6830294cf 0x31b62008430968b 0xa242d080590435)) (q (w 0x1fc71782390612 0x19b434586750cb2 0x10f42418c6c9c5f 0x6644504c6d9a8a) (w 0x3b0e3be87e89d83 0xb160f08a7d0589 0x3b02763c9b3134d 0x22044998ec99372))) (q (q (w 0x14644434ecb9302 0x29bc12084d51322 0x15cc3de87c5151a 0xfc425b8ecb0aba) (w 0x1a345f785570862 0x26e444f457380fe 0x25dc43f89310332 0x154406083db0ae6)) (q (w 0x107c02c80570476 0x77c6a28c6d0806 0x18b40d18e2f0386 0x1a3432a86590cea) (w 0x19b426b868b00fe 0xf6e020830113a2 0x1b3a2b9ccb71d61 0x26cc3f5858f0622)))) (q (q (q (w 0x17ec6d087bd151a 0x95c31043118aba 0xa6c0e187088f8b 0x2a8c188858f0e13) (w 0x15742e5838b074a 0x219442a86930bf6 0x214c42e886910be 0xb846b88cfc8623)) (q (w 0x1bc40a4d718d36 0x10f4200842a902b 0x3c414688791ab6 0x1bc1088aa5082e) (w 0x15ec1fc8618954b 0x195472e857f0c33 0x784336868b17de 0x17fc0fe858e9ab7))) (q (q (w 0x38f62e88e3c9c5f 0x27443738d5b0621 0x13d44ef8bef0d1a 0x12dc020866d07b6) (w 0x149c00c40418602 0x18ec58343018a42 0xf6e0cc88928623 0x3b2e0d188731372)) (q (w 0x13cc26b80410f29 0x189c23b86208083 0x1e5627a886688ef 0x37c4039806b07dd) (w 0x3b360f08505058a 0x3b3e0578c1d0069 0x15f2266c4cd1795 0x39725e5c5e107f2))))))) (q (q (q (q (q (q (w 0x14947364ed183c2 0xea47574ed38a3e 0x3b5626c8a0c9d5f 0x217a758c2a51d61) (w 0x120c20f4ed78482 0x15f276cc42d0862 0x3b6276dc1e307fa 0x4640f183fd164e)) (q (w 0x15fa76cc07f1282 0x305276ec6490caa 0x26840eb4edf9b3a 0x2efc1f54ee18eae) (w 0x3b96144821a9dc7 0x28b2773c23d0472 0x1762774c5150a1e 0x294c6e9497192e2))) (q (q (w 0x3bb628c88469dd7 0x3bbe0dd81bd046d 0x32fa778c1c305f9 0x1d9265fc407080a) (w 0xa8c5324eeb9dd6 0x3bd615b8ade9de7 0x3bde28f85251185 0x29321d0c39d0741)) (q (w 0xadc4e14ef98756 0xfe473286be9df7 0x269a732c66f0bd6 0x35f448f4efd8c7e) (w 0x6ec6f888d89dff 0x3c0e546869c9e03 0xbec0b1875707ea 0xb6c0e5855d0e76)))) (q (q (q (w 0x160e0e485829e0b 0x1f1c3de87431e05 0xb6c2ae81cb0ae2 0x3c1e058832c9e07) (w 0x3c2619486f31b2d 0x29fe17f8a7f1009 0x2a62785c60b01e1 0x2242616c2d9185a)) (q (w 0x2fbc4874f0d833a 0x3c4630586369e1f 0xc42789c21512b1 0x1b4c36886030c02) (w 0x1b44ac43119932 0xff40f4857e9e2b 0x37c55289589e2f 0x127c31c4aa581ce))) (q (q (w 0x1a7c69883f911ae 0x37c246bc57b0af2 0x16d44658df18cde 0x3c660dd81c1115e) (w 0x235a395c72b1b19 0x19bc5fb81b50cb6 0x1fc53e48d78bbe 0x241c2da88e294fb)) (q (w 0x213c2db88649b1b 0x243c2db88e29e37 0x23c42db897c9e3b 0xff40f18e1c9e3f) (w 0x1f3c503869c9c3b 0x1d943b487bf16ae 0x3c8616d81cb0aba 0x170654689b30b81))))) (q (q (q (q (w 0x2d8a791cb831151 0xa345e44b638d42 0x3ade75b859e9e4b 0x2612793c5a5131d) (w 0x3c6446c4985895a 0x25b278cc5b7043a 0x34c2794c9730b56 0x103c7854f2b836a)) (q (w 0x2c0e1fc8b029e17 0x2152788c49f1e21 0x3cb647388bb05ae 0x36e278ac0751e29) (w 0x3c8470d4db98c16 0x3cbe1d285a91e43 0xe946e989e91c35 0x16a473e4f3185b6))) (q (q (w 0x3cce307862e9cfb 0xf3479aca631531 0x15ea79bc3a515ba 0x365a132cc0904ca) (w 0x14a41338395067a 0x198c2b08d7f17ee 0xa3413286550cb6 0x19bc4c284ad0c5e)) (q (w 0xe7c5e24c098bbe 0x3c12366c6d10d9a 0x1f843104f058b52 0x3cee0d1885e9e73) (w 0x39fa5eccbd91b41 0x1a8475f4f3d8dee 0x3cfe2e486229d7f 0x3d0670d87671499)))) (q (q (q (w 0x25727a1c4551051 0x3afc3624f4588c6 0xe5275fc3930d86 0x3d1435f4f47867a) (w 0x17b41358b509e8b 0x2d4616d8dd284d7 0x30a61d28c291415 0x3afa7a4c2a51cfd)) (q (w 0x17f46f54ebf8a52 0x3cd679a8b1e9bd7 0x26cc5298a9905f1 0x3d2e1e587750eee) (w 0xe947a6c9f505f1 0x11b40464f4f85b6 0x338633d8ce0811b 0x23426c8c2e51b21))) (q (q (w 0x1b7424248d18b52 0x2d663348b58890b 0x3c5a780c1c11e01 0x1b744c24f178ce6) (w 0x3d462d58bdc930b 0xe2a1f0c3e10dd5 0x19ec69a438b8b4a 0x271635389c48dd7)) (q (w 0x1f22205c3e30815 0x27446ad47c98b4a 0x356e3378ebe9a6b 0x38f2464c30f1191) (w 0x16e42214e3d8b72 0x32fe1f18cbe8887 0x2b9a6f5c5bb1bd5 0x26144584ae79d0a)))))) (q (q (q (q (q (w 0x9e60fe82789163 0x2dfa0c8c5a90321 0x16a47814b7f9d0a 0x35c61d68d709d7f) (w 0x1a725ecc5a517b1 0x16b4124469d8396 0xf8e1f18a8e8493 0x2c1a547cc751be5)) (q (w 0xe4451b4b079986 0x19bc7804c758ce2 0x37ce3378ecc9987 0x18da5b6c36d16d9) (w 0x102766c49f0c1e 0x14d477c4f018b4a 0x3d4e0cc88949e07 0x1a727aac35f1e9d))) (q (q (w 0x24527abca8d16ae 0x6ac4994f598356 0x3d766d488fe9eb7 0x1f2c18d84db0b21) (w 0x2a347304f5f8eca 0x3d8e23286be9ec3 0x2fdc12a865b18ed 0x18bc1468afb036a)) (q (w 0x3d964ba89850bbe 0x2fdc18281e715c5 0x18827b3c2e50ce2 0x2a944bf4f6984c2) (w 0x129424e800e954b 0x41c07e8f229ed7 0x1e9e15887a69edb 0x3dbe4ba81cb1436)))) (q (q (q (w 0x22a41af8c090756 0x3db45c18889124e 0x23e443386dd0346 0x22227b8c911078a) (w 0x3d2c1af8f738346 0x219c5c188a90756 0x263c159891109b2 0x274447c84f51ee2)) (q (w 0x3dd60cc88a89ee3 0x14940d88c8d1185 0x181426641b18a3e 0x1c843df89cd0ade) (w 0x17243ba8777151a 0x35ec1e48a0104ea 0x215c571834f15f6 0x210c15881b10bce))) (q (q (w 0x25fc0d4855d0b52 0x39c4ac872f00da 0x261c2b2855101be 0x19c447c88dd12ae) (w 0x68c44484ad0dba 0x18ba13ac3ab05ca 0x177c4c28f671cf2 0x22a413a84cd92ea)) (q (w 0x12b47b68b83124e 0x219c46e84b70dba 0x136c07989d109ea 0x20fc58344db9ee2) (w 0x2e0a41fc5b3140e 0x3c4a42bc9d109ea 0x3af419680df01ce 0x29942fd897f0cfa))))) (q (q (q (q (w 0xeac083892705ca 0x263c15988571152 0x13647b8867109b6 0x13d443388dd01e6) (w 0x3dba26cc9d111f2 0xd7c4d889271812 0x22241e288f91222 0x2e0c45488670346)) (q (w 0x136e4e884f50dba 0x10042338ae31af5 0x1b40d884290bce 0x100c06f80e712b2) (w 0x1b7446e82750aa2 0x15941728671095a 0xf243d284de8363 0x10a415882758806))) (q (q (w 0xd3c0d4803d1086 0x1d40738bcd0612 0x13323d2c2e511f2 0x12dc3d289410362) (w 0x19c443384ad11ba 0x22a429a83ab09b6 0x274427a86dd1706 0xa2410b41b189b2)) (q (w 0x9d2266cf0b1e22 0x35ec3618741069e 0x3bdc2ac85470d3e 0x12dc26b872f099a) (w 0x136c3388867095a 0x2e0c45485350756 0x13644e884f50dba 0x50c61d42758362)))) (q (q (q (w 0x6140e38045028a 0x1cb4113822b0b22 0x181c5038b570f9e 0x1b543df87690ed6) (w 0x15742d48f5f1692 0x261c13a897f03f2 0x222426c88f912ae 0xeac29a88670346)) (q (w 0x249c27a8b831152 0x3d942b289d10362 0x22a41d584db0f4e 0x237436e84ad1706) (w 0x274447c84f510ce 0xeac55a83d08363 0x263c15988571152 0x23e448881cb0362))) (q (q (w 0x14d47ba427593a2 0x9d429a8f22899b 0x20fa13ac9d109ea 0x50c0a380470c76) (w 0x62426f8b911932 0x267c4d987bf030a 0x180c3ba87770e52 0xeac53283d10c02)) (q (w 0x66444488a90a6a 0x255c4c384b71312 0xacc26c84f510ce 0x274447c81b1131e) (w 0x2d3c508404784ea 0x263c15984d904eb 0x249c1d288f90362 0x219c26689d1008e)))))))) (q (q (q (q (q (q (q (w 0x137a023c9d109ea 0x267c33e85611b2a 0x17e42fd877512fe 0x136e1d58a6507a2) (w 0xeac26d8275124d 0x274425b88571152 0xacc0238975099a 0x219c26c81b1131e)) (q (w 0xefc4e888f909ea 0x11e4e884f510ce 0x199a0d8cf350799 0x130c2ac834d0d76) (w 0x111c24486a11b92 0xc84192832304aa 0x8e453c8563083e 0x2c0048035164e))) (q (q (w 0x36bc0578ab9007a 0x9d603f8c33095a 0x26cc5298c2d1de1 0x1ddc107867d164e) (w 0x30841e7897f0eea 0x9d44c78321856e 0xd7c1d589b1124e 0x6ac44488431276)) (q (w 0x22a429a81a30352 0x1fc46e84d71706 0x244427a8867008e 0xc8213ac56513a2) (w 0x6a4444884306be 0x22a429a83ab0346 0xc86488807f0332 0x68c58f835f1111)))) (q (q (q (w 0xc8449382db074a 0x1b74370898f1276 0x11c27a886704ea 0x296a13ac9d11222) (w 0x398c20f43219c3a 0x1b7461984ad0bbe 0xc844bf8efb131e 0x249c76c8dd1143a)) (q (w 0x14d41d5835f1362 0x22a444488431276 0x6640d181a90356 0x244413a89750cde) (w 0x11c03f88dd09ae 0x9d64e884f510ce 0x3b12190cecf1b5d 0xeac33884b708fa))) (q (q (w 0xc844548927020e 0x24ec26b82d70332 0x13d443382750356 0xc964e8804711ba) (w 0x263c19285a51549 0x25d40cc84d70642 0x237427a886705ae 0x261c02382f10082)) (q (w 0x3c9a192c27513a2 0x250474e897f015e 0x1044ba832517ae 0x9d417882d70332) (w 0x219c46e898709ae 0x10602389d109ea 0x219a023c0d91101 0x34c44480af8346))))) (q (q (q (q (w 0x2744020891101b2 0xc960d1879484eb 0x3cc3d2447d93a2 0xc245a5855103da) (w 0x33ac49d83ab05ca 0x7b629a8671124e 0x1cb43ba81670309 0x102a0b3c76b1342)) (q (w 0x210c0c484df012a 0x1dd40d48729133e 0x1bc43a483630792 0x7dc0fc81f305c2) (w 0x1e9c0b38b491292 0x14d447c8957130e 0x7b40b3c3b3020e 0x2e0c45480c1095a))) (q (q (w 0x15ba0c2c1ab1276 0x326431d86990886 0x180c4d987bf0da2 0x29943ba87770c02) (w 0xacc29a83ab07a2 0x24ec0c2898f1906 0x13445c188a90356 0x25d447c8957096e)) (q (w 0x35c0668eb904ea 0x274423e8889018e 0x27443ca40cd8082 0xa3457d8f66830b) (w 0x12b4493862f1282 0x23740b389851c2e 0x59e32388890bbe 0x59c57d88d71275)))) (q (q (q (w 0x18bc06b80c7051a 0x191c4c284ad1112 0x237402084b70bbe 0x215c4548185019a) (w 0x1ff2063c9d104ea 0xb944a08bc916fe 0x25243488927154e 0x2a645c88c771e2e)) (q (w 0x25fc4d089b30ac2 0xf442fc85fb0eea 0xf141d582b314ca 0x263c1df85350cde) (w 0x215c4548275018e 0x23e402080c1030a 0x269a063c0cd13a2 0x19f457340d7849e))) (q (q (w 0x252478b89271282 0x26cc4bf8a990ac2 0x29943ba85fb1342 0x22a429a83ab07a2) (w 0x9d427a88670332 0x1b844c7893b0566 0x33433780c70dba 0x10406089d111f2)) (q (w 0x3a24103823a818f 0x19c4660837d15f6 0x59e2f8800e819b 0x61615782a50e9d) (w 0x66403f80cd0641 0x1182066cdf311ba 0xc1c1a784b70a6a 0x15c15b83a31896)))))) (q (q (q (q (q (w 0x25046a2898f124e 0xb5c76281df019a 0x22a406c89111462 0x3cc44488431276) (w 0x68c0d481ab0332 0x13d4433807f1ba2 0x30406389d111ba 0x23c2020c4d70082)) (q (w 0x31e45a88ef0b4e 0x33642785af10bd 0x7b62d585af11ed 0x10213acf19115d) (w 0x169c484432189e6 0x169c42f440b920e 0x321412a446190ba 0x3ca223ec67115f6))) (q (q (w 0xa54633448998a6 0x1336069885e8987 0x136648785ab1211 0x29fa26dc0f30305) (w 0x15460e58a530f7e 0x259417f81d110f5 0x15be5298ac083a3 0x3a9a2f8c5b31e72)) (q (w 0x1c1c3a646478c7e 0x6fc0de832c8d77 0x1c1e1cd87588dab 0x1cdc1e68f4907a1) (w 0x345413681ee8eb3 0xa2c12a41ef846e 0x1e9e1a78e228f4b 0x25423fec2af0e6d)))) (q (q (q (w 0x37b241fc3ef07d6 0xd8c3a644c38986 0x1ff41e9485786a6 0xda43a647fd879a) (w 0x8fc73f436986ae 0x6c23acc7590ffa 0xb7417c47fd8756 0x2526257843090f7)) (q (w 0x26261ae82af1e9d 0x624cfce8b10ed 0xb6c6b149b19562 0x284675088229403) (w 0x296e1d881f31611 0x29e615982b71059 0x1f7253fc10f1d31 0x35437b47dd8e9e))) (q (q (w 0x1e021b4c369018a 0x27d42244aa58cde 0x2a9e16d844893eb 0xf0e12182470785) (w 0x2ac648a835f10e9 0x1d0c5a0801f1a09 0x72c75f8e7d0f8e 0x2ad60fc82db0b52)) (q (w 0x35fa55cc65b17ed 0x19409b4ac18d3e 0x2d2e24f842e964f 0x2754744871d04a9) (w 0x2dfe2ef865b0d42 0x15625c1c3851da1 0x2e146f34b91893a 0x11f62f3847c970b))))) (q (q (q (q (w 0x179e3a181f90e21 0x1be2388c29d07a1 0xea43884bc980c2 0x2f5e0fc85c08e23) (w 0x2732604cd331165 0x2dca2fec5fd080a 0xbcc6d04c2d8bf6 0x190426e858c9877)) (q (w 0x312e201859289bb 0x314e42f85ab10c9 0x31de49985a71261 0x321649c85ab1265) (w 0x323649c85b11261 0x33ae1d486070d9d 0x7aa68acf0d11cd 0x14c2134d33806e))) (q (q (w 0xf546b440538862 0x195e332865706f2 0x35a629a8107169d 0x3a6cac2af1ea1) (w 0x3d426e4c49f094e 0x3556157835d1aaa 0x22926f3c34f1659 0x119c36342b5856a)) (q (w 0x944126847c914b 0xc4654883109bdb 0x27e2548c3a511c9 0xd845914df3823a) (w 0x39e63fd86829cc7 0x39f64858d6d1269 0x35b473fc36d1d1d 0x10b2745c5bf0b72)))) (q (q (q (w 0x374403f88c90076 0x163c20185af11e6 0x4742de85bb0b2a 0xe6c29686d29d33) (w 0x28ba74ec3271c9a 0xcac3288665111a 0x2f9a750c11d0cfe 0x260a745c5bf1d16)) (q (w 0x35b449a8e8b0dca 0x32a4570896f1216 0x16e436988191346 0xe6c33f85bb0b7e) (w 0x1b966be898b1d42 0x14b4275864f144d 0x1a3408e867f0dca 0x16ec2d78cfe8dcb))) (q (q (w 0x364c3cb45bd8b7a 0x33fe19e83451c2a 0x33fc0cc81ab0781 0x1f3474c8979042a) (w 0xe6c0f886cf1036 0xb94608830d065a 0x47433f85bb0b7e 0x1b3a372c6e5130e)) (q (w 0x220c1d589ad14c6 0x16fc0cc81a31146 0x242c0d589350b76 0x261a372c9210dca) (w 0x13e44304cff89f2 0x30e63058c389b27 0x260a745c64f09cd 0x104c4bc824117de))))))) (q (q (q (q (q (q (w 0x3a664038a8d0806 0x3a862df85b90d52 0xd3c3f983611215 0x3afc74c8caa9d7f) (w 0x146444181a7126a 0x2c8a74cc98b1d42 0x16fc2dc8ebf0756 0x28d449a4ea19316)) (q (w 0x193c09488a31d42 0x19fc74c84e70226 0x28d46a98796946b 0x19fc5f54a3599da) (w 0x218467f8a3512de 0x28d649089630dca 0x364e4b186e51b25 0x28d46c98d73130d))) (q (q (w 0x28d64b189210cfe 0x364e27c8a57130d 0x20645b681a71105 0x30c6618890b19b6) (w 0x24d266dc3ab1cc5 0x2cc44858cdb1862 0x364c4c585bf0b72 0x28dc0dc87969863)) (q (w 0x242c44182e50cda 0x35b41a783671d7e 0x23cc3be89a31c46 0x1b4c15988211032) (w 0x260c49a83ab14ca 0x16fc2dc86e30dce 0x364c4c58c310b76 0x228c4308cff10c2)))) (q (q (q (w 0x1b9451a852d0a82 0xcaa372c92112c6 0x16b451148838252 0x185463d48a38566) (w 0x28d6121843d094e 0x390251bc1f316d1 0xcea5b4c0790de2 0x1b8c4c84c31828a)) (q (w 0x1b3c30d8d6c98f7 0x1d5c5a089b31026 0x1a4c16d82f91e9e 0x364e06c8b1e99ff) (w 0x163c0e1855b0af5 0x398e5ab87cf044e 0x3a661d881fd1dbd 0x166c2cc8059042d))) (q (q (w 0x192432a8af6842f 0xd040b8815a9d43 0xfa75fc18b016e 0x91c138826d02de) (w 0x17cc210842507d6 0x192433784e702e6 0x62c75f86c30d8a 0x3c5c4ac4247816e)) (q (w 0xe542568df71e8a 0x192432a86c31776 0x91c0aa8157117a 0x1a7c22084bd1536) (w 0x12b446e819d0326 0xc844b4851f0ab2 0xf4476186229d7f 0x246c2fd82b7074a))))) (q (q (q (q (w 0x24bc4b3883912c2 0x3d1458d86770cf2 0x172424a8687095a 0x1a7c28f86690d7e) (w 0x6742ac8ebf0082 0x216a75fc51f0336 0x7a42254ec389f2 0x108445e8edd0376)) (q (w 0x3d147618df70226 0x66475f8321095a 0xe540c581550ab2 0x9bc0ce819302ae) (w 0x1a7c28f86c30d7e 0x55e54d8ec282ab 0x66475f832102aa 0x62c2758ec282ab))) (q (q (w 0x554324864f0a16 0x1a7c0cc8ebf0642 0x91c45e41558a3e 0x1b142f982451d86) (w 0x1924327850b02e2 0x1a7c190844112ba 0x1b0c0b881568317 0xc8434f818b0cde)) (q (w 0x156425781af095a 0x55e0aa851f078a 0x2dc123825102b5 0xd040b7813e8317) (w 0x44c32484250d86 0x12f454d818b09d6 0x12b40aa869f0882 0x109628f81a30ab2)))) (q (q (q (w 0x141447685b71015 0xd3c1a0815b072a 0x19243618f451776 0x30022f9c967078a) (w 0x2eec33383950aee 0x110436186bf1e8a 0x16c458945778d3e 0x19bc338895f120a)) (q (w 0xba42bb495d8642 0xd041ca816f02b6 0x1a7c22086c31776 0x11042f9895d0a0e) (w 0x21f41e2851f0d3e 0x12b419089670346 0x258463388ec82b7 0x20dc48d85ab0b6e))) (q (q (w 0xdf448280d91e9e 0xd3c1908967049a 0xf4c2db870282df 0x5bc1ca82d711da) (w 0x3d145dd834f0b92 0x142c32786c30d7e 0x22744b382b702b6 0x68c21288c710fa)) (q (w 0x1a7c22083c502ae 0x12b41908155092a 0x29ca0abc51f0ab2 0xc84761415b884a) (w 0x936629868282df 0xbfc52987f909f2 0xd0627c885085af 0x15fc1a781c305ae)))))) (q (q (q (q (q (w 0x195421086c31e8a 0x13ac0898b2f0c92 0x12b40d7818b147a 0x13aa0c5c559095e) (w 0x22ec36182470c92 0x2c2c0c581a702e2 0x56c0b784bd1536 0x55434f844102ae)) (q (w 0x147c2ac84ad0642 0x12bc27c882282af 0x55c41c84250ab2 0xc8428f8559095e) (w 0x56e3be8e2282af 0x24444ec89e91339 0xd3c0b881af147a 0x192433f86c3124e))) (q (q (w 0x12f454d824709d6 0x237443388a912d2 0x110425684af0d1a 0x55428f85590d3e) (w 0x25a20aac1570642 0x55c190868d084a 0x3bac0c1415582aa 0x1be20abc92705b6)) (q (w 0x5be21d80f501f2 0x552045c6bb0115 0x5c637081558a76 0x62e32786570d85) (w 0x3962123c3211209 0x1044b442d78c92 0xe5627c89688083 0x6ac212cd7d10b6)))) (q (q (q (w 0x231a0b8c32102e2 0xb0c1ee44418642 0x2c456387ba8a0f 0xca419386530cfe) (w 0xf7479582d50de6 0xe1437081e71d36 0x334c66b803905ca 0xe63538ea5035a)) (q (w 0x34ca16ac40d09cd 0x11bc3628c490712 0x1b8425283f90bd6 0x142e29f8b908713) (w 0x304a2bbc7bf19a9 0xb9446687b30246 0xedc0af45f38cfe 0x12fc091832b017e))) (q (q (w 0x1b1235dc67f05da 0x13b42a483eb02ce 0x5c40b3c4e909d6 0x3a381c6e10cfe) (w 0x315c0c5852509d2 0x304c1ea87030cba 0x1aec33f81b90656 0x5c437081a7033a)) (q (w 0xf5453083788e07 0x1ecc53d84ea8f67 0x1c0c32f86510cca 0xc7c28347038cfe) (w 0xd34161431f85d6 0x9b411b434d87ba 0xd3474d83d70646 0x6740d3815d0d82))))) (q (q (q (q (w 0x141e370831f02e2 0xfac0ed802f04e5 0x152435a802f89ce 0x13e446146b58cba) (w 0x1b142f681ee919b 0xf7474d83230d6a 0x19fc28386a10586 0x7ba283c12b0dc2)) (q (w 0x152401741ef8cde 0xf5c19181ef0d8a 0x192c327834d1d36 0x57433f831f0a0e) (w 0x67437081a70d76 0xbe381812b02e2 0x3c246848b0531 0x14942a484e707d6))) (q (q (w 0x120c231800e83df 0x184218fc4e70ab2 0x3c14c85e513e2 0x27618f853f013a) (w 0x274222843f1199 0x7bc55781ef14ae 0x195c10383290cc6 0xbc1ea83d906f2)) (q (w 0x3b435d87030256 0x69c0ce81ad0be6 0xbe33f81710dc2 0x295c01784f911b9) (w 0xb0c1ec8b62805f 0x93c367409d87ae 0x194453d8e4c8533 0x6e410687b30cbe)))) (q (q (q (w 0x1394214434d8256 0x2abc18f803d0a9a 0x81c0f78329046a 0xf541bc86570f66) (w 0xd34370867f02e2 0x14940c541ef80ee 0x13a40b3800f0cba 0x3a6c0ed82350646)) (q (w 0x1fb403b81ef07ba 0x1aec0ae809d069a 0x3aac0b285f301da 0x19fc0178eb3109a) (w 0x10940b886e1078a 0xc84212402f8642 0x57629f82d4813b 0x354c6768d4b07d9))) (q (q (w 0x59e24e840d02ba 0x62e33f8ef70a7e 0x76e04e86db11ba 0x1b1455783d50661) (w 0x7c44c780f30bca 0x1cf411482b5026e 0x25d40e585510e2a 0x19fc17880d30712)) (q (w 0x230c0d6884300ca 0x1b840b881db0a16 0x27436d802f11f2 0xe601c88de83df) (w 0x76c0f789111462 0x27436d802f0642 0x7be1ec86c483b7 0x348420987411162))))))))) (q (q (q (q (q (q (q (q (w 0x320c2d4898f12fe 0x230a16ac6e112ea 0x1b8416a8e650a16 0x19fc0b342d591f2) (w 0x62c16a41678a7e 0x5c446e886703b6 0x62e04e86db005e 0x62a0edc5250711)) (q (w 0x128c4bd42d589f2 0x640078d3707d2 0x7bc242431f802a 0x39944b981ef8bca) (w 0x16dc2da831f0a4a 0x7bc395434d8dc2 0xd3473d85251cca 0x5c4370827502ce))) (q (q (w 0x7be04e818b005e 0x76c428855110b9 0x149442786e1165e 0x76c338803883b7) (w 0x14940d386830ff2 0x7bc16a802f0642 0x59c6b0402f8316 0x27416a884d005e)) (q (w 0x2f94463402f82e2 0x25a42da895e8073 0x19fc6f2409d91da 0xbe0d5802e82e3) (w 0x168a0c5c3211a0d 0x76e33d84e70cc2 0x272a0f7c66109cd 0x192474542758c92)))) (q (q (q (w 0xd362fc81da85ab 0x1fb21c4c5410259 0xf5e0d583d589f2 0x19dc273838909d9) (w 0xbc22283d71186 0x1b840aa84a30356 0x109627c88528713 0x5429f8af3085d)) (q (w 0x128c1c484639b12 0x4b21c4c6e102aa 0x4c22684e9033a 0xe2423183ec8907) (w 0x6ac01784830946 0x293a1c4c6e102aa 0x31ba231c415009e 0x28fc35f44838ca6))) (q (q (w 0x1d02246c48304ea 0x1b84292848d0bd6 0x118e2318415094a 0x2d344ce825d16e1) (w 0x1d943b58a530e5a 0x33643f782db13b2 0x6c0dd80fb0766 0x1f6c3cb889b0fe2)) (q (w 0x3ac231843f0fda 0x6740d681a70a5a 0x113c29284a50ab2 0xbc00086e10712) (w 0x6400780eb8356 0x4b212ec6e102aa 0x118e07583898012 0x141e095812307d1))))) (q (q (q (q (w 0x17b61b283550f19 0xa2c17582c30781 0x15c2145c327065a 0x206c3df87cd043e) (w 0x35d42fd8b811032 0x321a10fc5cb0aba 0x16422f9c6530cba 0x48c05f4045808a)) (q (w 0x139a2c8c4bf05da 0x139a325c6590cca 0x391a32bc3eb07da 0xc8448d46b58a5a) (w 0x1b6e279892e8d77 0x17763a787d70bb9 0x2512381c1151831 0xbac69847b386da))) (q (q (w 0x23361b083ca8faf 0x4ba4aec2b30f21 0x117c635412f8162 0xb6c5c2445f887a) (w 0x27f4039883e9397 0x27f653f820f0472 0x167a431c86305fd 0x104c51ec1bd0382)) (q (w 0x113251fc8c70cf6 0x295c2204a618a42 0x91433683968883 0x6fe12881bb037e) (w 0x9462fd8a3f119d 0x5c1288bef0f71 0x94626b8013001a 0x112414d8eef115d)))) (q (q (q (w 0x20843be8b410796 0xe9416d83610d9e 0x6fc3ed87af0fde 0x1a9c1288be51c76) (w 0x3400b87b10d26 0x35cc47042518026 0x207a128c67704a2 0x1a9c46a88cb0cd6)) (q (w 0x23640e081bb048a 0x231c19081be872f 0x2fbc46e41bf84a2 0x1f3c41080d6903f) (w 0x386c2d687691676 0xc844704a9b83f2 0x207c53e8799072e 0x94446381bf0fde))) (q (q (w 0x5c3d8884d11ba 0x2a920dfc013001a 0xe943ed42518bbe 0x207e2938a60872f) (w 0x298634989cf0d9d 0x28fa347c68f0a71 0x6fa467c8cf09e6 0xe945414aa589e6)) (q (w 0x1ec4604834f158f 0x3400b80130fb6 0x16bc53e88ae9627 0x2d8e28c8e1294fb) (w 0x2c4c00d867111c2 0x22cc53e87b101ca 0x5c009800d119e 0xc0c1a78acc8037)))))) (q (q (q (q (q (w 0x1a0c400877d0376 0x5c3d888cf14fa 0x1f6c00d8013001a 0x22cc009800d002e) (w 0x21345f2884d037e 0x5c0068aa50f76 0x11e4516401b8026 0xe456687da837f)) (q (w 0x3400b87b1154a 0x21ba467c84d0026 0x294c6e98a7d8346 0xb6c3d888cf0eee) (w 0x213455280390fb6 0x6c00b8013001a 0xe41af8a7c8073 0x3400b87b1109a))) (q (q (w 0x213200dc01b0026 0x87a01cc01b0356 0xd84604421f8b52 0x6ec5c448cf869e) (w 0x29f62bd85f50382 0x29f2552ce310ee9 0x29f60e081bb048a 0x1022589c3ad19f9)) (q (w 0x35942c64b859a06 0x268c58b4b898b1e 0x19ac53e4b918ff2 0x1d5c7ab875c94fb) (w 0x185c75b4bbb85b6 0x19d412581c1037a 0x223c0c9886e8383 0xf441e983a306ce)))) (q (q (q (w 0x1a4c4dd862090df 0x223e2e585a50bf6 0xa6c1598237115d 0x6ec33688cf111e) (w 0x1f9c6d487b1037a 0x4c00680170382 0xe6c67e48cf91c2 0x19e472a82011366)) (q (w 0x9dc157804d100e 0x223c4e68be70fb6 0x17ec34980ab17aa 0x169446988c10716) (w 0x23541b081c10fce 0x3400b8da90f62 0x238446787ef0026 0x706009800d002e))) (q (q (w 0x704465861714f9 0x13e44ac41c18882 0x230627989588883 0x2564465c4f90071) (w 0x5c009800d0382 0x233e15b83d28383 0x139a469c3b3193d 0x168c3f349bb8cee)) (q (w 0x45c5454a7d83e2 0x16ac2fd8a609517 0xe5e33f83969803 0x1662604c07d0859) (w 0x2aec53287e70bf2 0x7041f583ef0566 0x1ebc6ef87ee9893 0x268c345866b0cda))))) (q (q (q (q (w 0x20fc3f38ef91032 0x1edc3498c490f32 0xeac4dd852d14ae 0x7041f683eb1136) (w 0xfb41f58cb90cee 0x29f241fc6770382 0x29943828a4d0bf2 0x26cc0e083eb07de)) (q (w 0x1c161d283d10eea 0x1c1444dc52d0cad 0x1f6c33b81c10566 0x70444d4a7d907e) (w 0x30243f8489b8cee 0x1e6444d8705056e 0x19dc41f87db14fa 0x11040e083eb07d2))) (q (q (w 0xadc0d487f08e0b 0x1f6c5a7877507a2 0xfac27680f3023a 0x10fc3828d6107da) (w 0x14b40e0844b088a 0x20fe4e78a4c8fe3 0x19ec4ac87e70b56 0x1fc629687f10cee)) (q (w 0x18fc59d8cf3062d 0x273c26289a71002 0x1fc40e083eb0b56 0x226c33b88c29137) (w 0x19fc33d87db0fce 0x111421f87f10cae 0x13b23f8c1c10896 0x1fc41cb83ab021a)))) (q (q (q (w 0xfac22587051ac2 0x7041f6843f088a 0x34437b439789ae 0xa4c30940c38186) (w 0x3252382c59f0b32 0x10fc225839707ae 0xf5e4ac81c1088a 0x2f5a3f8c7851711)) (q (w 0x36a464a489b8b5a 0x10fc2258445072e 0xf5e1eb89cf8382 0x2faa1f0c05f07c1) (w 0x1ec446a89eb1d42 0xfa422586170356 0x1a9c0e0843f088a 0xf5c2798d068f63))) (q (q (w 0x704225843f088a 0x2f5e3358af694fb 0x112c53e87b11185 0x1ec60e0843f088a) (w 0x1ec4604c4f50fd9 0x10fc22283d71a0e 0x1eda3d8c1c10896 0xf5c3d8818b8316)) (q (w 0x704225843f088a 0x2e465c886828f63 0x3026216807f1811 0xfac1f487b10f32) (w 0x111422583d71a0e 0x30223d8c1c1087e 0xf5c68383eb07d2 0x70421f84450896))))))) (q (q (q (q (q (q (w 0x7e42cf87e69813 0x351a624c3ef03e2 0x2a3421b87e70cea 0xc3c3498b75100e) (w 0x1ebc604879907d6 0x1a9c53e88c317ae 0xfa421f84450896 0x319e30b83ef0382)) (q (w 0x19e417286a50ccd 0x230c5eb8c670fb6 0xfa41f7861714fa 0x10fc222844b07da) (w 0x30243d887ef0382 0x1a943f74a7d8d4e 0xfbc3538bd70f62 0x112c60483e90c2e))) (q (q (w 0x1eba352c1c1087e 0x10fc3538bd7179e 0x185c1f781c107d2 0xacc3448c9498cf) (w 0x351c62487e718ce 0x30243cc83eb07de 0x704225843f088a 0x35c41b846898fb6)) (q (w 0x17ec1c582a10556 0x7e421b8bcf17aa 0x1a2433a87e70aba 0x1e643d887970fb6) (w 0x1a9c5eb87af1812 0x341c25b861707de 0x1114225851907ae 0x29f40e083e9087e)))) (q (q (q (w 0xa8433c8e348543 0x7041f683ef0d4a 0x341c46087b10fde 0x10fc222844b07ae) (w 0x112c1eb818b0382 0x62e0e0843f088a 0x341c0c5866d1181 0x112c21f844507ae)) (q (w 0x62e3d887ef0382 0xd6c1b785731459 0x5ca150c51b0a26 0x14ec0b9435b8a7e) (w 0x1a267108af686df 0x1a96587860113f5 0x193432d84651149 0x34e41508be68f2f))) (q (q (w 0x268c2e58693162e 0x1f943fb89b30ff2 0x39c3dd42a18ffe 0x4643dd47b181be) (w 0x1cc3dd4119821e 0xa146ae48a580d6 0x276c6394a7d8aba 0x2f5e1b386af15ef)) (q (w 0x1122604c40f1a99 0x112652989a316d6 0x283a5b5c4191871 0x150c45e4a0f83f2) (w 0x27ce1b089f29873 0x2f9a624c2b31199 0x203c17b8c678c7e 0x36843e387c31682))))) (q (q (q (q (w 0xbac12a47c78b96 0x123c2734c6b9826 0x2ec2637c67b0b32 0x253a5d8c67b0832) (w 0xdb417f4c878ac2 0xe6c16b4cb98196 0x22f629d88bc99a7 0x3b9a4bdc41312f5)) (q (w 0x2be266bc2391a92 0xff476d8431094a 0xb6c0658b1e95f3 0x283423f86ce99b3) (w 0x31402489b316d2 0x2c7c0a687750052 0x2b745af83cd13e6 0xe9466c869305b6))) (q (q (w 0x277c4c0402986ce 0x216406c8f4a95bb 0x1ec4a54d219116 0x17a62f481a09a67) (w 0x3a69bc11109d9 0x19a251c4a3081a 0x27544f887ef160a 0x158470e8d5f0cf6)) (q (w 0x314478e84d90cde 0x10f42438c0880cf 0x36d24eac5990e0a 0x91c03389111462) (w 0x2e4c4494a318c2e 0x1b443d188fd0736 0x2832505c6931416 0x3c3a582cc5515fa)))) (q (q (q (w 0x1d9c5a44b938c2e 0x2d266db82468ecf 0x7e42d68cc515ad 0xa6c1e84c518bf6) (w 0x1fc3be81f10476 0x206c3e68c5111c6 0xe9471688211676 0x1b9c47f86d91226)) (q (w 0xf6a662c6e3121e 0x155c2174107820e 0xc7432185950806 0x238c03f81070bf6) (w 0x2cec40d87cd18a2 0x244c1d28e2d1042 0x19dc4828cc5121e 0x23fc371866b0d16))) (q (q (w 0x41e34686d90dce 0x23f218ec6651b05 0x2422083c1071952 0x3152083c10717da) (w 0x1e8c1ed45958346 0x23f41d183ce998b 0x24140cc811d1126 0x6a441743cf998a)) (q (w 0xf3a6a3c2b7198b 0x204c403877d1366 0x351c34985cb0d56 0x23fc08389070b2a) (w 0x3c3c4ef8a251b52 0x241415b8c3e879f 0x13ac417889318aa 0x153c0d481990346)))))) (q (q (q (q (q (w 0x19d46d488ff0d1a 0xf3c4ef8a250c9e 0x27a1e7cbef121e 0x36742ce409f852e) (w 0x2a8c6698a26852f 0x7c40fc82b311fa 0x36a447f838b182a 0x1a34371890f0b4a)) (q (w 0x2f622cac107120e 0x1cc6a382390386 0x30540f8859511c6 0x2e5c2e585a50716) (w 0x241c34686e3121e 0x24246d488ff020e 0x285a1e7c9d3079e 0x2d1c5c6459598aa))) (q (q (w 0x2d1e1d58a169547 0x1a4c4cc89b516e9 0x2f661b38b469333 0xeac2ca4c3f8a32) (w 0x15044498da911fe 0x315457e8a0a8b2b 0x36a434588ff0ca2 0x241447e86790a5a)) (q (w 0x2c147ae45958b2a 0x16560d1852d0b2a 0x16540d1851910e5 0xd541b28ee88b2b) (w 0x18047744a0b8c02 0x2c161588a1295fb 0x2a8a2cac59513a5 0x244c2e58c550a32)))) (q (q (q (w 0x20bc43982b71692 0x6ac47f81a90346 0x2a8e4878107120e 0x2a8a5a4c1110fdd) (w 0x46c5a44aa39726 0x334e1c582409693 0x44c3d584031212 0x24126a3c8b31692)) (q (w 0x1b644898d471d96 0x1b8c48786e711fe 0x241c1e785951546 0xe9461a4107820e) (w 0x100c53b8330879f 0x16562c7858d03e2 0xa5a3f8c7f10e91 0x1f4459d81f9192e))) (q (q (w 0x7d422142978b3a 0x1f9460a8cfd0c42 0x14c429b8a8d1366 0xf4453287750ef6) (w 0x1dd22cec2b30756 0x48432b4a77969e 0x245a551c7ab024e 0x2f5a6a3cb3b0f9a)) (q (w 0x153c2734bd78a32 0x275432686610d0a 0x104c33b86170aca 0x352471d89069a93) (w 0x35760c988929a93 0x1df45c688731c96 0x24244e98d751042 0x1d6a6afc8e30566))))) (q (q (q (q (w 0x2c3c2e8868f0a26 0x1dec4d187e50c42 0x21cc62a8b8d0eee 0x274c48589011aba) (w 0x16b430b8b9709ae 0x357c47182b31212 0x357e1d58aba9abb 0x24244e982b31aba)) (q (w 0x13d44284d5d91c6 0x6ac1a04107820e 0xafc30a4d899222 0x36826cecd9b0c5e) (w 0x36de2e78f5104ae 0x24226efc5a519a9 0x379620184130482 0xf72709c2e1146d))) (q (q (w 0xec41b847d78fae 0x351c40d4e21875a 0x18c26a3c6cf1042 0xeee1dd86318252) (w 0x361a718cda91221 0xde47954d87894e 0xbbc05f4e35857e 0x395641b889285df)) (q (w 0x31f25b5c67b16d5 0x124404f4e598bc2 0x124633f8d8a813f 0x38826c5c4f31209) (w 0x26cc71f4e21874a 0x235a71fc5fb151a 0x24421bcc6df06f2 0x1a9c4e988d789f2)))) (q (q (q (w 0x399474188509ccb 0x91c03384131b1a 0x1a9c4e989110816 0x154c5608e6c9d17) (w 0xde46c386391d9a 0x177c45986df1c6a 0x244412380671d16 0x3a2a1bcc6a713a6)) (q (w 0x24441238067130a 0x2712560c6a713a6 0x3b6c1fe88e30b5e 0x3a2c2ef85651462) (w 0x274c488824700ce 0x158448449c58d4e 0x361e47182650b5e 0x3a86123810102a9))) (q (q (w 0x2bcc752c1210fdd 0x3a0c24784e9035e 0x22cc2518e6d085e 0x37643178525095a) (w 0x40475084ad1ab6 0xb3c4e283791462 0x361c74486a1057a 0x22cc745866f0bbe)) (q (w 0x274c488824700ce 0x3b4a033cac10d4e 0xde61238dd909d2 0x3b6c7448b490d42) (w 0x123e2ef82471166 0x91c1bc8e171691 0x1b7e36f8e3486f3 0x123c132865b06f1)))))))) (q (q (q (q (q (q (q (w 0x24441a085df0cde 0x9964c286a713a6 0xde635389d31b11 0x128c089448f91fe) (w 0x28c6201858c938b 0x190625a864109ce 0x167a560ca8b1125 0x19ec20985610526)) (q (w 0x39525a4c6110c26 0x274c48880670332 0x243c66282b70d4e 0x13e4428848f04ca) (w 0x99635389d31222 0xd026adc06d0851 0x24441238113023a 0x248a6c3c6a713a6))) (q (q (w 0x23f41d289a99352 0x3cc4d089b31b0e 0x19c70682470226 0x14b435389d31222) (w 0x36267078de49b0f 0x241c03382471b0e 0x1a9c4e9891104ca 0x19c6c482469b0f)) (q (w 0x274c4888265120e 0xeac5604d898d4e 0x1a0c3fb89b30da6 0x91c6c380671b12) (w 0x2b0635389d31222 0x2b046c3ce6510a1 0x39240f880f09583 0x2b045cb84130bf2)))) (q (q (q (w 0x1a0c47e83a5048e 0x274c488861700ce 0x35045cb4d898d4e 0x14b430b82471582) (w 0x7c40ed4e0f9b12 0x14b470780f30636 0x1a0c4008b3b1b12 0x17e403388fd074a)) (q (w 0x185c5608b970826 0x1a9c4e98911048e 0x238c10781da9b13 0x4a444988370566) (w 0x2e5c20985f900ce 0x244412386171582 0x14b46c486a713a6 0x2e5c209852d0226))) (q (q (w 0x383e12386171582 0x91c0338a8b1ca9 0xacc35389d31222 0x36246c38d1711c6) (w 0x91c5608b970826 0xacc7284d178c2e 0x20dc188801d055e 0x4ac449818b0756)) (q (w 0x337c68b81290246 0x1fdc3df89b31c1e 0x180c6c486830ff2 0x91c48589011582) (w 0x2444132890700ce 0x3d8a188c6a713a6 0x193c270842908ce 0xc46188848e9203))))) (q (q (q (q (w 0x4042568ed30ab1 0x1034247c311121e 0x242e1238541048e 0xde43628de711fd) (w 0x3a8476984a30bca 0x243c03388b30202 0x242c449840d0622 0x1a9c4e98911048e)) (q (w 0x2b0624284a29217 0x15041a78b2d1125 0x149424786c511fe 0x19c21e85e506f2) (w 0x91c188890f0202 0x353435389d31222 0x243c256890b04ca 0x10746d540678622))) (q (q (w 0xbb4091832c8203 0xecc72342478cfe 0xc462bb87e084cb 0xde61c585a51399) (w 0x39b2093c1271d49 0x1f8a247c53b0a7e 0xe942fd8d470c76 0x1efc4d18ce68aef)) (q (w 0xa5614a86128fc7 0x17ec2d283110c41 0x184e5c782408623 0x1dfc3cd490b9df2) (w 0x11cc15b849b0812 0xde46cc8b81009a 0x17ec2d2838b0b1e 0xde62e586930aba)))) (q (q (q (w 0x14cc39b845d0ea1 0x27ec36786ab0d5a 0x2d044d9881316e6 0x1e92204c6930eae) (w 0x4b23bfc33d04ce 0x28746e8479b897e 0x32c43e405780ae 0x94c67a47a590b6)) (q (w 0x13ac08986650806 0x3e437842538252 0x105c5de4b7381ea 0x9bc1824b8f8cfa) (w 0xb942b081e70af6 0xa542cd4ce78ce6 0xcf619e8cc09a2f 0x2d419e80b91831))) (q (q (w 0x2c460c40b58ce6 0x199c1a183471982 0xb942b0867d016a 0x339c12a40b18ce6) (w 0x2d605880170426 0x19f405a82e51e0d 0x15ec137830a8173 0x95219ec67303ce)) (q (w 0x166c05c833d181e 0x19f400b80b1016a 0xfaa058c2e50ac2 0x16640de82151e2e) (w 0x2c42b0867d0b36 0xec5c783e8816b 0x15840f3833d0afe 0x2e6058867305ca)))))) (q (q (q (q (q (w 0x19f410a8bbf129d 0x23020dec2e50ac2 0x1c142bc86291662 0xfac22287bb07d2) (w 0x19cc2b0867d037a 0x158478b80b50162 0x2cc427988dc837b 0x2364463857b0c52)) (q (w 0x2d40de81bb0382 0x178a05ac6730ac2 0x62c3dc41bb8ce6 0x19f420e8bbc837b) (w 0xdf430585f4867b 0xffc185857b001e 0x15841f4803b19d2 0x18ac21343438ce6))) (q (q (w 0x15e40f483d70f72 0x95435183430afe 0x166451e82130172 0x19cc172867d0b3e) (w 0x158405a833d0162 0x2362058c0b50826 0xffc2c040b58382 0x25a205cc67303d2)) (q (w 0xe3c18542138f2a 0x2d0a0f3c67303ce 0xd0e3398e9b06ea 0xcc21a3c53514c9) (w 0x6f214ac5a3052a 0x216a198c0e101d2 0xc8447643d78642 0x167e6128c3c888b)))) (q (q (q (w 0x3a5a2d1cd8b1221 0x397a2f1c4b90a1e 0x1d1c38683e507ce 0x117412d86090fb2) (w 0x11fc27e827b0c3a 0x1a0c3ad8d6d1956 0x204c36886cf0796 0x2d044d987770ff2)) (q (w 0x1a4c353875714a6 0x13f457743e586c2 0x1b3c13d861b08fe 0x20043be83cb0da2) (w 0x1a9c65587f71366 0x1d6c3498d6d08ba 0xf9e3fc89a306c2 0x8ec175c2eb14a1))) (q (q (w 0x27f403f8c91064e 0x18a61588b8c8beb 0x18ae1f583e90859 0x17d2333c4a70861) (w 0x387c56b45f5841e 0x117457647478c7e 0x1a4c53a86ab1b1e 0x1df434986ad09fa)) (q (w 0x26cc3fc89a31002 0x391c23f86830fee 0xba40c547b994c2 0xc0c33981e9060e) (w 0xf2c12d86aa9183 0x2d741e548d986ca 0x330a4a7c3a506ce 0x7b478f41c18382))))) (q (q (q (q (w 0x46608e811883db 0xdba4fec66f1605 0x12fc69b436f897a 0x294633f8cf4947b) (w 0x2aa1a1c3b90685 0x7045bf40ab9652 0x17762dc85dc8383 0x2a8a576c41918dd)) (q (w 0x16ec3ee4aa38cf6 0x1a7616d869c8fbb 0xc7a581ce851d79 0x119c22f431f889a) (w 0xa2e36a828a88bf 0x2be22f3c5a90bcd 0x16c415046d580ee 0x240632e89008543))) (q (q (w 0x16524eac67513a9 0xfe421845958cfe 0x2ca670e862a95f3 0x2d0e4c085a712ed) (w 0x2642594c8151651 0x26025aec8fb0b6e 0x34c4894b7f8b56 0x2dfc4c84bbd90d2)) (q (w 0x2efe2dc8e7c96ff 0x85a60cc3f91cb1 0x85e319859b0512 0xab20a8c2ed02a1) (w 0x16d447d42ad86ca 0x2ab45904c2592ee 0x30f62508492955b 0xc7a637c00f0379)))) (q (q (q (w 0x25ec5b58b0b07f2 0x5c43ed4c918c2e 0x1ab20b8c3eb07da 0xca21f6c69509fa) (w 0x1b6c49d46959d36 0x89e66482268db7 0xc5a4dfc36d137d 0x27c219bc337066a)) (q (w 0x18ca4f8c67b0ac2 0x1dd42e489b318be 0x1a4c62fc3cd1646 0xe9463889229983) (w 0x78421082169987 0x1e042b0867b0b32 0x258210bc67318fa 0x166652b84218642))) (q (q (w 0x27861d589e11c45 0x16644bf84f91e75 0xd1e1d583468b33 0x272463d835f1de9) (w 0x25ac2a088aa9993 0x26420ebc1d713b2 0x260477c8ce797de 0x34c09b805b02c2)) (q (w 0x2cec07d87191042 0x75c4558e710ed6 0x14b42a0853b0a7e 0x1564180812c82c3) (w 0x264463d84ad0326 0x100c20989810482 0x13ac0b9815d12ee 0x19dc327866b05aa))))))) (q (q (q (q (w 0x294c3e7899d10b2 0x3cc0c187650ed2 0x5846da864f09d6 0x58633b8133061e) (w 0x364a0b9cd2d0ebd 0x68c49e888b10b2 0x222a0ebc2db0356 0x3645de8cf58346)) (q (w 0x2ef65128681138e 0xb6c66b81c302c5 0x58e2ae8585061e 0x1d6466a85cd0ea1) (w 0x14dc29887750f7a 0xeac2d2890b1c7e 0xb542a58d4a8b9b 0x22ac4e785cd0806))) (q (q (w 0x24a40dc81290246 0x19444ad898b02c2 0x24f43358977144a 0x152e3468c7b1b52) (w 0x47403f81631251 0x193c324854b10d2 0x1a3463d85a5144a 0x10c20b1c66b12ee)) (q (w 0x392a2a5c07f0aae 0x38fc15b85cd8eea 0x10b42578403108a 0x273c1d580770862) (w 0x6e409481231156 0x152c43481611252 0x31ec2d2816307e2 0x25dc51286510d1a)))) (w 0x36a449e8bbd0cd6 0x16391f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,562985691576197149),(2,68723839262749),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,12886237208),(15,10920940888539839766533),(20,4612163435725708501021),(21,37783101291044110716018729),(23,16980123831),(26,108312164221061),(28,1335320),(32,139104865665144),(33,10846928735012546469897),(34,108202698242201282962071559),(35,1035913683047718933),(41,13960249479),(42,761198507113644167),(43,7342614882188531015815),(51,16980017204),(60,548888),(69,262466260059102798556430442500),(70,130302598054029),(71,1067447680156934276),(72,389300641935207681905832873525591345864708),(73,38365811920806453636391324482660539411576364630033),(75,14020088513050473668653),(76,8892371093253319286929),(78,9150611998933997396054),(79,131402243891334),(85,4612194981814492127285),(87,136349978918936),(88,127008962437301),(89,111225344864159681416273961),(90,1966243),(92,8707894651364148945029),(93,36875853429412795251048468),(94,237502900961340),(97,1823994134646661126),(99,1035953269896061033),(102,8486258962214796730392),(107,945894393044345653132953894950),(117,1139528916177928324),(118,98966516727957),(120,130857387475110),(123,1396149973036507155),(128,1040449725516660871),(129,1396163717401862163),(131,136901277966388),(134,689133764974657566),(137,122060220711062),(140,824242854582845526),(147,7932910687049342812212),(151,7895918115861831000198),(166,2398355985748178911254),(168,8080498149338322731155),(169,1441187619047546897),(170,140754468692183),(171,74960115971417532077940758),(172,216060880781411),(173,238048629981215),(174,135254360342735),(176,623997043364761103002004529177),(177,623997044471975622274299256872),(179,118211393020066),(180,708130115659372115451963482134),(183,2150158270771006118226982751887364),(184,64985740238497216365363254),(185,1391626030229389320),(193,1396151622304178198),(194,15089945617330784911409),(197,80273342496881),(198,1121514518809403542),(200,33249260523574189116170278),(203,138554573168781),(208,1153054011597365424),(216,3468280653922062213140),(217,1040432131183337631),(218,9445872508951535780027),(219,1139548159443738805),(220,968374537145360519),(221,1085493419445756077),(222,131951194325124),(223,2150170653798176453410861072367660),(224,77380587638373577205080233),(232,51177428023221085793878941840464576518),(233,10773132750418941878276),(234,10773348923201055662084),(235,9297848132066483822645),(237,8781690632659889864870),(242,99517413433477),(243,9335083925129450070164),(245,810742502202318980),(246,1080990365681393769),(247,1108010317802823878),(256,262460819745340580137078677510),(257,262474118076930293647676858374),(258,262474118076966323544475885574),(265,136353804386424),(267,596759038729724023150615118005),(268,1035923583082487942),(269,1035927981531652230),(271,4612194981816908365865),(275,6288279869069375453580677416796196),(279,36573843258872979710517265),(281,762647537650246963435265237012),(288,1612350795918647366),(291,118209782268051),(292,115154353777909426801123369),(294,13873032533794190467096),(295,13208422760010325221414),(296,1139543212379906212),(297,59487942833847847839469779504709042279),(298,102266259734690),(302,1139528917050818753),(305,128452353101016640017170444),(306,4612231011163213062175),(309,9445872502354264948909),(314,1153060609405583580),(316,108210298305266000844955695),(319,1396146124410445839),(321,175926222970928),(322,13208337187768711503919),(323,128452426897000134244352014),(325,74355690211860725858812054),(330,40878629220687649552298099707510833302),(331,4058747622507218919465),(332,115465624137407002751516710),(335,14610298719827592028177),(336,933444573017660715312148398109),(340,10267901980),(342,1441220604597739537),(346,89464680084040120937947153),(353,869296994543542434),(354,1139536611954204808),(361,1860091657854001255),(362,134705074331846),(363,134702926586022),(373,860288146155643045),(375,7748474768760792842387),(384,121509860581523),(385,103366241058964),(390,1107989974220185750),(392,4169450606049742061616),(393,815244452427931781),(398,1108003717846917273),(399,981902930092851312),(400,2072663),(402,136349978918999),(403,104465886920854),(407,210015110283326),(408,1080963426908545158),(409,999917328669024391),(411,1396149423549374486),(413,126035017979635242799349786),(414,1040455773166428295),(416,98966248038452),(417,8449478085502700003490),(419,495443792129032223),(420,7708197100478707265419444872773700),(421,1108003719927685270),(422,8523395679381877997679),(429,1108003719927685255),(436,262463237855265752723526688774),(439,135254628819079),(440,262462633392378466706752110620),(441,307041168527758110209454997532),(442,869298644079460514),(443,869298643609600157),(444,309519165776233376428317048897),(451,309521886228302928163606331430),(452,6715326495144419672197),(453,13245325257006199382081),(454,851279847053607069),(457,1139514621251829917),(458,136353803845657),(459,7932757550916841644097),(464,14905446628856175190060),(467,1441187618040832017),(477,9076798001592829141151),(478,860288145685758111),(479,136349710483520),(481,105015575683230),(487,34155954888307702126534694),(490,684627416702812281),(491,139102583455768),(493,98966314582046),(495,1031424932129833108),(496,247610979993484076435887955972),(497,17614360255194815450199064448174727207),(498,93394131796240165501386805),(499,113945870644100677342052405),(500,887298196832829572),(501,896305396087570564),(502,1711436584253612092),(503,124804368744580),(507,1459221259950268420),(512,125358017388676),(516,6267574085787558647063809985314860),(517,8486529193585601749044),(525,999917328669073543),(527,1035945575865442438),(528,139103657705574),(530,100065759666230),(539,13208377720165559099433),(540,127008022667411),(541,15053020595190753755202),(543,923326993851793540),(544,1116972980930379801),(545,279807395833728110513388732462),(546,139102583586856),(548,126035128835757662777286697),(549,986377388634980484),(550,119860593524899),(559,8892366584155462828206),(560,8486529178192438960152),(561,626462646762469659872786047122),(571,13577312604388730724400),(573,13577312604388730724423),(574,77380587593326032837787810),(577,138003139313814),(578,139104395829424),(580,1080990369707925609),(582,77380587570808036982833302),(583,1004420928095289396),(584,999917328870596761),(593,981902929958592674),(596,112713230590085),(609,8855477612801408032937),(610,206716307120231),(614,1035911484024463381),(620,8855473082259047522356),(621,1396198901975277621),(622,108202919607636519708975187),(625,69521167678161807717236870),(628,14430101654),(631,1261023840260243464),(632,74357129229057803179778183),(640,126035018123768025208995866),(641,4464580475936642949149),(642,1031423831812808851),(643,7932987261437885997188),(644,562985691710455837),(645,140752254066895),(654,307041169708493860410606764060),(657,1153060607526084765),(661,9445872508949925167261),(670,9187519004480523124904),(680,8458398706495535807934369781587988),(682,98966314582044),(687,968382783818088601),(689,15436906723),(695,126034501659974902867107860),(697,115465993126336620609208367),(699,279807093713012210945944322086),(702,129757741613220),(705,51509734935509093791522631834990166022),(712,968374535534575763),(714,7261635009754919340917610303512674),(716,139103657238630),(718,2292184663457153335725910523191327),(719,1080969473349263401),(720,125357614342280),(721,136353804615732),(734,544994385696464934),(736,15237519568823500128294),(737,1072075721353374567144484126761),(738,11437445232199360487465),(739,886420382019098321365909422143),(742,226503757791263),(748,13429734148748914294828),(749,13429788193594314162220),(750,37480722248663321169739820),(753,1878069770399211546),(755,1072164276793168497290850508841),(756,1153054009516753069),(758,2535563672459985595237813312790574),(760,279807698323486957053413761044),(761,1720513060794449982),(762,8523220013705227083926),(763,1135037413527748780),(766,108203030288100962368938063),(772,13503521126143398363182),(776,131957436235982),(777,1724940786602909766),(778,131407076245678),(780,623995533130296754882104238244),(788,11806479192864413949969),(789,729663413110751364),(790,636377351706831180215142916232),(792,9076798001592627814559),(800,886439425257561279649062641747),(803,1720437184223666223),(805,122060220711091),(811,74357129229031411410845828),(819,132504910069896),(835,140754200461543),(836,76171329727819428086292676),(838,2097401),(839,262472003637517751443241058334),(842,74356059173768746019111074),(843,15237573608719084118071),(846,886454532439467932373360123908),(849,74357940935341591244529842),(850,115465993139847419222679600),(855,1711436585126035516),(857,1612420614974136387),(858,1004371444501381182),(861,139102583701558),(866,1153060608667254972),(868,1387141674538803225),(870,7748182557097831983063236356874284),(874,1135039062862012549),(875,16980582641),(877,136353804714048),(879,9335137994714264248482),(882,7181353014),(885,8523395679381877997718),(886,1396146123605008409),(887,1769950938648330244),(888,1787965337157812228),(889,1153027620096827559),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,7748447747163028619411),(894,15385147558008749203476),(895,169882935853116),(896,3547423),(897,8523251546600475189401),(898,9076879075184429613254),(899,1107986123713929267),(900,92912021200933),(901,3481873),(902,1769972931565568044),(903,3252503),(904,175926222905385),(907,3449113),(908,3514649),(909,3547417),(910,9445818463005751771311),(911,3318043),(912,3416349),(913,4612194981816908103728),(914,3514653),(915,3547421),(916,3383583),(917,1080989266169765993),(918,3514655),(919,132506654548103),(921,3252517),(922,1400688211173105726),(923,1819512527936544812),(924,3252519),(925,10957829906074121445417),(927,3449129),(928,130307430416582),(929,3547433),(930,75566940623003356736667826),(931,4538444034866428698662),(932,1783483730447679532),(933,14020088513049668362285),(934,1819512527466643500),(935,1842030525603495980),(936,14942340130748496445506),(937,1878068121400131634),(941,208915598639164),(944,115154169283443240294711316),(945,2924855),(947,1724926489730007071),(950,309519165813135867924619509791),(951,1896082519909613618),(952,968387732626989206),(953,210021687181374),(958,3547457),(959,105016045478050),(960,1099008066954502308),(961,3252549),(962,3252551),(964,3318087),(965,3318105),(966,262472003526792244406432153644),(967,105563317526592),(968,37783101291024319976538160),(969,14610298737421724516418),(970,136349643374679),(971,1139535514053419196),(972,756685010740740136),(973,64987548150027427373047942),(975,3416405),(976,3449173),(977,1720443782971269151),(978,7895909108658213396501),(979,175934544551967),(980,3514711),(981,8523395679379461947524),(983,1026900988382969956),(984,7896021699202881994838),(985,4612194980714175078429),(987,1134987379439861884),(988,20771641883031961537770422966644359228),(989,963850593599782998),(991,3416421),(992,3449189),(993,3481957),(994,111225344864161882049978405),(995,37783101291044111051563044),(996,107599010140683813456879657),(998,3449191),(999,3481959),(1003,633898145016045481903590367394),(1005,819735405523927094),(1006,33854018585804027250196524),(1009,126035128867289459990233148),(1010,3481969),(1011,1035908187637710950),(1013,1860053722890649650),(1014,684627416702812184),(1015,810728206269186100),(1016,487302628465918862921509093492559708536876),(1017,1121499673590669445),(1018,1153060604975915181),(1021,3121529),(1022,3468280652822080643092),(1025,69521167673649411661299865),(1026,881506399244266231986032812052),(1028,63475357754257671850197139),(1029,544992733879042096),(1032,15790975927630359339028),(1034,127004935749767),(1035,4612231016111485132841),(1039,121509860630685),(1042,10267885584),(1043,10267901968),(1044,307042076661112988414421516332),(1045,126034354072493372836585513),(1050,131407076245681),(1051,544992733878943775),(1055,4464621029777121984574),(1061,37783433336941040001228877),(1067,14905446628856040898589),(1068,1134992872366907445),(1073,6247586343998958740120056403238932),(1078,633901773896662832675353378978),(1079,11806650362637213687856),(1084,131957436039345),(1085,1387141674538803220),(1089,9076766462650871070879),(1090,1711436586065338397),(1094,1157560358594560150),(1095,4612194981816908087344),(1101,15237519568273140015145),(1105,279807698323495988993156718633),(1106,7895967656007152246870),(1110,563012082002829357),(1112,139104395772080),(1114,1035953266741813289),(1115,51177427936563469212387987541813526534),(1116,1116968032187777040),(1118,135254628819094),(1119,9150242661430939549736),(1120,8449455562004655816817),(1121,1117012568181407864),(1122,1108003719121903763),(1124,7932991765037983121540),(1125,1335417),(1126,11806479192865823432752),(1127,1441214007528095761),(1128,13134545706772720951337),(1129,1396146124410314777),(1130,4612194980714980483113),(1131,136351521865753),(1132,114859759342613973703311405),(1133,7932964725840985636894),(1135,9335079442971306139816),(1141,132506520191109),(1146,7221260807318735326679160785797124),(1152,633901772900421572850433499272),(1153,1040435979809603750),(1157,34155954888307702462160927),(1158,1711436585125773371),(1163,886458763938104537795170590758),(1164,11843372695856515293204),(1169,1720442135247331383),(1174,562985691106377757),(1179,93091014645392451370721300),(1184,9150409303414520447096),(1186,4612194980714644938793),(1188,13154525320),(1189,16174841992),(1190,1396149973305188390),(1191,4612100385330925273117),(1192,1040455772025577641),(1194,76473782561666368001384636),(1196,1116972980930379896),(1198,37783101291024319976538153),(1202,11363649248705133256724),(1208,277331515939669825596911108140),(1213,132506655056068),(1218,139104396026032),(1220,4169256924874264649748),(1222,14094352912690812010558),(1226,1441187618913443871),(1227,8855473083358559150134),(1228,37783101282033065653624863),(1229,279807698323500494243930701892),(1230,1387141674270367769),(1231,105557411479580),(1232,3383607),(1233,3416445),(1234,7564052382712138514580),(1235,1720442135448969278),(1236,115463853249954483406299158),(1237,14094708639879320035353),(1238,1441187619047645213),(1239,1396149973036736534),(1240,75566055071188231870718099),(1241,3383679),(1242,3137917),(1243,563001634629001245),(1244,562997786539450397),(1245,1121518367436062918),(1246,309521886228302930912586989648),(1247,11363757328498918924313),(1248,11363568183911840456729),(1249,34155954856766561615052848),(1250,8191336271656999207062),(1251,134702322122872),(1252,141303955292224),(1253,26296424243129542303227924),(1254,13208364209916567396422),(1256,2072825),(1257,136901278269492),(1258,9187559539626821304518),(1259,136347495432222),(1260,1396146124611641369),(1261,3121473),(1262,140753663410396),(1263,16712106215),(1264,549490835948273695),(1265,3121461),(1266,111225640025578959729721392),(1267,10268180510),(1268,2548021),(1269,1026940575633997924),(1270,68309917077839400690581528),(1271,68311392817365298125914152),(1272,127008962699430),(1273,4611978786491584626724),(1274,250083535267882063511752671273),(1275,968378385771675798),(1276,127008023134358),(1277,210015110414430),(1278,139103590695117),(1279,140754468937974),(1280,11437274089915827871769),(1281,1108003719927292054),(1282,210015110414398),(1283,13134550210374361489413),(1284,122060220317831),(1285,2535581008456939921856173227614254),(1286,1720443783441031223),(1287,11437445226701668032534),(1288,3083282823060543569872442968219672),(1289,562997786539589663),(1290,549499632041312304),(1291,563000535318773820),(1292,2629943),(1293,19647332235247981995261972),(1294,98966516703367),(1295,1387138925356941332),(1296,14130714927699797540944),(1297,279807698323500495343442247728),(1298,136905640345652),(1299,16712106167),(1300,210014103388211),(1301,1139543212245614780),(1302,262470492037476332793191841836),(1303,140754200461527),(1304,13208765033582005379170),(1305,107598567378292548068548676),(1306,1085493967792218277),(1307,2150098843603716459575852614696964),(1308,968383332164452484),(1309,1121523313090568342),(1310,1108003719121936531),(1311,15503482966),(1312,4464580473187998277652),(1313,1085460429935943815),(1314,9076883578784056729766),(1315,1107989974219931795),(1316,37783101282029214879703069),(1317,13577312602188096593959),(1318,1720437186975481918),(1319,13758939272),(1320,7932955736241568268447),(1321,3416373),(1322,9445872508950931939516),(1323,16980582615),(1324,8855464059666629992472),(1325,1396146124611772457),(1326,1071983718196240553),(1327,1711436585125814331),(1328,563016481257619518),(1329,3137857),(1330,495447640419844144),(1331,1715940185089040446),(1332,34155880939183128199897108),(1333,4612194981816908349520),(1334,102770058424580225307541533),(1335,3514709),(1336,98966314680372),(1337,117658012532800),(1338,563016480854868028),(1339,1445707161794961430),(1340,756683909819277361),(1341,1139548161054597308),(1342,108210667240147478123126831),(1343,1040432130579177619),(1344,3449209),(1345,544992733879058492),(1346,21542936680),(1347,4464621029774571585553),(1348,16980582631),(1349,118210788843673),(1350,3383655),(1351,7464233777429549245094465548714012),(1352,819747495520755752),(1353,9445872508952140095696),(1354,139104396099813),(1355,116010759012502),(1356,210013029646387),(1357,34156213151714340457848873),(1358,116011094679716),(1359,9445872513900344877244),(1360,1153060607727632589),(1361,8523395679379462021252),(1362,1445724207446810686),(1363,11363649245956488470569),(1364,131407076188334),(1365,1085498366040219824),(1366,77380550699847784177729733),(1367,1153060608667254963),(1368,7084369465202650300469),(1369,945894395627069972385255710814),(1370,3984960646211910934569),(1371,15237506058024618049606),(1372,9445872508951536099516),(1373,4612194981814492184624),(1374,1391646373409366038),(1375,968374537145335958),(1376,76473450403171752926904482),(1377,1085473624411127944),(1378,170978420703292),(1379,544992733879042103),(1380,1391681012522254396),(1381,37783433282875301464145940),(1382,175926223011895),(1383,292766964819337236),(1384,11807069261185709252668),(1385,208915598770236),(1386,37782326356633689086378022),(1387,1396151622304153638),(1388,1616859344019447902),(1389,68723839320093),(1390,1135044011670601830),(1391,2398346975800010866710),(1392,16712122549),(1393,76473819180408546650243222),(1394,31434469665959508711882760),(1395,74357940782199410422628500),(1396,210014103412795),(1397,292764215704682534),(1398,1040455773166649551),(1399,2271904730338006202848682145497134),(1400,122060220457095),(1401,122060220211335),(1402,127008022716563),(1403,1715933584797696041),(1404,125908041703560),(1405,1139514621721690274),(1406,2535581008456939921856172757729324),(1407,1387141674270367780),(1408,1121496924677243028),(1409,9076897063191639670932),(1410,4612077867331848757265),(1411,484580867950477526198262923972349360717860),(1412,1396149973036736550),(1413,15503941847),(1414,210023566000190),(1415,13577312602189103489072),(1416,89464680070542517336350758),(1417,210014103363639),(1418,1139511323186667653),(1419,208915598770268),(1420,1396151622304178214),(1421,140754200477925),(1422,8855464076159572877366),(1423,2398355985748044693524),(1424,77380550699847784177729740),(1425,4612235516959917588540),(1426,4612235516959917514800),(1427,10330361342607443001361),(1428,604184563086718303252438466696),(1429,8117414155484147056661),(1430,544992733879042079),(1431,98966516727829),(1432,140754199961781),(1433,37782916805584028181168148),(1434,93699942342885263777652774),(1435,14020088513049064480837),(1436,1098981675453816996),(1437,3547447),(1438,106113072873496),(1439,1387138925356941337),(1440,3547445),(1441,9298194966416557285481),(1442,6678505071188846551193),(1443,563000535318757407),(1444,1080995317578129614),(1445,132505044304008),(1446,1387137825643986969),(1447,1860038327513047062),(1448,1387144423049437213),(1449,93695551328666361425813529),(1450,1121531005711491109),(1451,3481897),(1452,1139548161389854877),(1453,1387141674136125469),(1454,9298239969427482157161),(1455,563000535318757431),(1456,604183050712062203909672083493),(1457,563016480854646813),(1458,11437274089914821238809),(1459,4612100397425888780319),(1460,309517049787010548074169810948),(1461,1085494519158989007),(1462,229256563433501),(1463,1711498158918041660),(1464,389300641935232441916208542080267184160785),(1465,14647012049144898576388),(1466,14020088513050473963612),(1467,14020088513050473570349),(1468,11806425149670295044113),(1469,1441187618913329169),(1470,7084252354570109820981),(1471,9298240003512342618217),(1472,37783101313563761341874224),(1473,9335165016312028504233),(1474,262470492332633250670230126598),(1475,2398355982998929981462),(1476,886463599641382996314285588558),(1477,114362363977861),(1478,1441220604597764125),(1479,127008761110663),(1480,563016481123401820),(1481,136905372368948),(1482,13134568226422339821604),(1483,1080990366486618164),(1484,702645114888167556),(1485,819741999976079414),(1486,4464580475937112907807),(1487,1720442135448969310),(1488,1040432131183132807),(1489,136905574195415),(1490,136905574195431),(1491,105565935476894),(1492,136905573982401),(1493,136903627645109),(1494,3121509),(1495,1607853794636169276),(1496,127008023134415),(1497,135254628819142),(1498,1715907196317302832),(1499,118210789040275),(1500,9150553435095270719608),(1501,93393320049403090404974596),(1503,14020390286112150470763),(1504,614092010897345138692159750264),(1505,131957435982015),(1506,33551491928950896100589612),(1507,208915598376989),(1508,123615100138413450204356614),(1509,132506520756388),(1510,1098981675319574661),(1511,4612194981816907989030),(1512,2150190453584585897409895756611588),(1513,14905446628855839596585),(1514,4612194981816908087334),(1515,4612194984563271082013),(1516,563000535318519837),(1517,262470492037476332793527459884),(1518,13577312604388730921008),(1519,13208422761659592663110),(1520,2535603289261842429467073706270749),(1521,85837127803408787481796628),(1522,118209782243481),(1523,14020088513050473963580),(1524,1135024764445753439),(1525,16712122597),(1526,16711999717),(1527,2040049),(1528,1107986125592977431),(1529,1121514518809600159),(1530,103366240837765),(1531,9445872513900143747260),(1532,792728653515522181),(1533,1108012517093875847),(1534,9003042556540749947013),(1535,124807187701924),(1536,563016481458937918),(1537,140753663541424),(1538,139104932995287),(1539,120410953269398),(1540,1040456872208490700),(1541,1711436586065297437),(1542,1031423832416747653),(1543,1108016912255041711),(1544,1107986125795221654),(1545,9076667379610442629270),(1546,13208364209916567396390),(1547,1040435979809603759),(1548,1099010815733571789),(1549,127007552766087),(1550,963870386419851397),(1551,14130629346660748673046),(1552,34155954825241364089143327),(1553,106115086336024),(1554,9298185926231953711209),(1555,136905573056566),(1556,4501428928088258306096),(1557,11806425149670160588817),(1558,1720437186975457367),(1559,8486529194685113376822),(1560,1032478867289171909012273487901),(1561,16174858376),(1562,4169428086951623770150),(1563,1135011022027219100),(1564,1108005919286091926),(1565,881447464110555515214675484723),(1566,8892402622299001897102),(1567,68723839066141),(1568,9297978754048064987190),(1569,9298194926832661831741),(1570,207262304419888),(1571,9297978755151536250903),(1572,96718677764131257546350633),(1573,13208765033582005379110),(1574,1720443782971244575),(1575,1121500773102297238),(1576,108210298345798398162427945),(1577,8855473066865884733464),(1578,810733703222796349),(1579,63777589254200074196631684),(1580,1153054010657964239),(1581,1711436585126060123),(1582,11400641839687277518884),(1583,596749969571990184192217956412),(1584,1396214294936739862),(1585,89464348038150891925479460),(1586,2398355985748044693529),(1587,14020088508101865996339),(1588,8412679160296561352741),(1589,74356059173766546995822742),(1590,125358218215556),(1591,8855419053362740609158),(1592,210560839303228),(1593,1441214007528095785),(1594,139100368904339),(1595,8486529200182671515712),(1596,968373436358566035),(1597,1157563659410440304),(1598,1099008066954502340),(1599,968380035039142047),(1600,74961333785352945877303326),(1601,1117018059497611305),(1602,8855473088856117289024),(1603,1040457421293019302),(1604,108202698242201285109932073),(1605,108202698242202934377373737),(1606,8855464081656862548032),(1607,74961333834901890245099640),(1608,132506655170775),(1609,886440029462144617835840471141),(1610,981897982156210240),(1611,1396183508611162150),(1612,210013029621791),(1613,15385134050510616698930),(1614,1153060609002946765),(1615,11437260579116744433689),(1616,122060220391559),(1617,1711436584052072477),(1618,14130629332913430413334),(1619,107599010140684363347304516),(1620,16711983287),(1621,208924121587772),(1622,1711436585461653564),(1623,1711436584052072507),(1624,1711436584052023325),(1625,1711436585461653596),(1626,9150553421901131186296),(1627,210014908588079),(1628,11363757328497979400217),(1629,1720545485649223727),(1630,127008492937426),(1631,262474421489161483201370275844),(1632,72845455270018329206046780),(1633,549499632041295927),(1634,98966314582032),(1635,113945095885355380191453225),(1636,5213203265178486441881057343225873),(1637,1022632168259496368033604354070),(1638,13208337187768711176199),(1639,13208337187768912715823),(1640,4464598511778850947140),(1641,4612194981816908169281),(1642,13134568226422474448964),(1643,609136020496080744111670591624),(1644,19647332235249081842376729),(1645,4612235516959917514783),(1646,210013029621815),(1647,210013029670971),(1648,130857387729111),(1649,14020088513049668231213),(1650,175930249584699),(1651,138555176222832),(1652,108312969494662),(1653,1720442134777569327),(1654,122060220588179),(1655,89464348029139843910148101),(1656,968378385771700374),(1657,122060220710935),(1658,138548733771804),(1659,118210788769887),(1660,118207567093831),(1661,118203875909655),(1662,210014103388219),(1663,309519164374105167747145441300),(1664,2271899778577775274351287710793772),(1665,12064648055249806393410),(1666,11363649242107862130708),(1667,981902380337037398),(1668,9445602263833748308143),(1669,74961592138865116760277112),(1670,118211594346631),(1671,20771398479259925572409333558976823340),(1672,549490835948290108),(1673,9150553435095270621214),(1674,92363272028190),(1675,74357793383910847391719590),(1676,62870636590030026458628232),(1677,127008023117960),(1678,886432171444096440866301599782),(1679,122060219670551),(1680,623968932482012533470202863664),(1681,968389931113570457),(1682,111225344864161882050388047),(1683,2941239),(1684,1616826354777866278),(1685,1724912745834553363),(1687,1896029188494884872),(1688,1085473625552068770),(1689,132504305737873),(1690,136904567070889),(1692,13909394532861196697679),(1693,114362967720069),(1694,864795044384989340),(1695,209461327659056),(1696,127008492937366),(1697,114362498031751),(1698,125357614235780),(1699,36876296250373396186456102),(1700,9187518998430859796532),(1701,13960265861),(1702,125358285881542),(1703,31132238211059700178690070),(1704,1711436585125765173),(1705,122060220588167),(1706,7464689341782189981671616531546157),(1707,7895918079571503816727),(1708,139104933036225),(1709,936857587298803847),(1710,616563660731657910071903920180),(1711,4612194981814492069919),(1712,981897982155882520),(1713,11437274089915626545177),(1714,1468220762757849127),(1715,13208337187768711651407),(1716,1860034479222349855),(1717,2150158270771006118243477641109550),(1718,14020088513050138124341),(1719,16712081601),(1720,495449840583925815),(1721,16980582646),(1722,1720443784716410974),(1723,6198795139782940852264),(1724,206716307120169),(1725,9335178535360469500124),(1726,16980582583),(1727,9445872513900143747292),(1728,1121531561575596182),(1729,1108003719927292057),(1730,1085493418036592804),(1733,117659824758836),(1734,8412526037911579992116),(1736,1031424932129742981),(1738,111225640025577860217970733),(1739,74357424264358147099312296),(1740,36876406948852789460844624),(1741,140753663525040),(1742,77380144848955765042036929),(1743,1031423832416821381),(1744,13134590746619634556964),(1745,1400655222267109407),(1746,1396151622304153622),(1747,1860022383923314710),(1748,2040001),(1750,562985691240456221),(1751,132504305868953),(1752,9002898420463094104198),(1753,1441187618577842207),(1754,16712106199),(1755,111234310031324049505558573),(1756,1108018014988288207),(1757,139104395968732),(1758,139104395944091),(1759,544997684567384131),(1760,1400686561704026167),(1761,792726454291046533),(1762,2398346975799809400854),(1763,1031427680908943508),(1764,132505782591621),(1765,130857387704535),(1766,134705678311574),(1767,5436399685),(1768,92919001432212),(1769,1387144422915194909),(1770,130857387614374),(1771,999917328065290393),(1772,1139548160853319900),(1773,14130701413602044952646),(1774,11806425149670295044141),(1775,13134590746619634556996),(1776,9187302805306371940415),(1777,2040031),(1778,108206793851776295720755252),(1780,16711868597),(1781,279808000370424893023302664236),(1782,9445872508950931792053),(1783,16712122595),(1784,1139543212245663908),(1785,1040449725516931225),(1786,16711999669),(1787,14429708423),(1788,140752254009439),(1789,9076766458802244731033),(1790,1387141674270367764),(1791,1616828004045307942),(1792,4464580474287509905430),(1793,11363487112521276694548),(1794,118211258417287),(1795,125908511039623),(1796,4464580466589988864036),(1797,1441187618913443888),(1798,27649843304),(1800,118211392774279),(1801,2150098842696874520912291057254404),(1802,968373436022988947),(1803,132506520330373),(1804,11363487112520941248532),(1805,11437445230550093045801),(1808,32038858784290777862602780),(1809,175926223011871),(1810,1720497661390233703),(1811,114362498228377),(1812,936857587298803845),(1813,132507124990128),(1814,1720443784716410942),(1815,108203030288100962167349295),(1816,106114952658996),(1817,14020088508101866037301),(1819,113945870734198511432958029),(1820,63473172402018691619650015179443634207),(1821,16711983319),(1822,309519165997544756919495245870),(1823,15237519568823499931710),(1824,14610384314611744227394),(1825,3991983132392807325053001755931206494487461892),(1826,1441249191900184631),(1827,563016480854884414),(1828,1697908740726382630),(1829,175926222913567),(1830,999917327058518166),(1831,13134550210374361653293),(1833,487302628465918862920328353238210046107652),(1835,208915598770267),(1837,11363433064927097757716),(1838,135802303979684),(1840,108202919607636518030991401),(1841,70620186768393860360222747684763934758),(1843,1157564204669861942),(1844,7121258459652959781012),(1845,12952256536),(1846,981897982156111924),(1847,981897982156128310),(1848,1135026966690889852),(1849,138553096544380),(1850,1035947774888738918),(1851,1135037413527691436),(1852,25569468520),(1853,981897982156013608),(1855,689119466759888949),(1856,6198808639032118452264),(1859,1080962876816883733),(1860,1085469776657326242),(1862,105563384447004),(1863,10268180508),(1864,1031427681043259561),(1865,981897982155915292),(1866,6678405983748827086872),(1868,36876296250373398803701807),(1869,869299743725289634),(1870,14094280846850437333102),(1871,112713230516357),(1873,1040435979809603753),(1875,1720442135448633391),(1876,14130701413602044723238),(1878,141303418421312),(1879,14094753691269427855407),(1880,13577312604388730609711),(1881,106113072857112),(1882,9150409306713055330424),(1883,9076879075184429351078),(1884,1116978479696379925),(1885,9187302791561939550332),(1888,126454105686046),(1889,117657945710678),(1891,1860053723897454654),(1892,69518879894533767021731869),(1898,14093875470100637081623),(1899,108207347042392490075799576),(1902,135805055565988),(1904,11400479686457903456281),(1905,74356280534697629862477956),(1906,1035927981732978822),(1908,309517049787010571166598676524),(1910,702645113142878232),(1913,4058707070319363219473),(1915,1139547059999326328),(1916,14093821435703147896863),(1918,1720437186975219763),(1919,1139547610358267958),(1920,51081285320316933118812212),(1921,14093821435702678134815),(1922,3800484172986658922516),(1924,5192905994554511962466671706652840),(1925,132506654990502),(1928,1153054011261837488),(1930,1116976830026424440),(1931,125909249466501),(1933,8855193843688987762712),(1934,8855247895680609230900),(1936,31435871794157193626296361),(1937,136347495153688),(1938,1040457420286337199),(1942,76473007564201692827549720),(1943,3800484178484351377449),(1944,3800322043400073584669),(1945,9445818463005819134127),(1947,423374103127711782),(1949,126454374121496),(1950,2150098845719558045365482201071620),(1951,13577871053491706396720),(1952,34155954856764911877791785),(1953,307042076661112990063823175724),(1955,7084410015749225414812),(1958,19647332235247982129578004),(1959,2398346975800010866708),(1960,13577348635934797389872),(1961,100065826226206),(1962,2398324456702026686484),(1964,100065826308150),(1965,126454105686080),(1968,124825649627337669183201321),(1972,111225344864159680141066285),(1973,14631444613),(1977,136349710483484),(1978,136349710483486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a2a5c4f512d5 0x389c4558be90806 0x1a344c885570332 0x58c2a5886917de) (w 0x19ac4bb8da9127a 0x1b8c68b416391f6 0x1d66346820f1d46 0x152c0ae81611252)) (q (w 0x19343248da9127a 0x273e51286510c9e 0x75a5dec9c90d19 0x2ef451281d7874a) (w 0x254420787589a2f 0x19343248d171252 0x26044e788690ca2 0x37340b1c8fb02c6))) (q (q (w 0xe6c61a8c7a881f 0xcb4195868d03e2 0x27244858c7a8eb3 0x22ac20789810d1a) (w 0x13ac0c684030a5a 0x25dc327864909da 0x107a207c1630cd6 0x10c402b803518da)) (q (w 0x37442ab81a30b42 0x13d4346886900fe 0x19ac34089c70b0a 0x103c4b5816311f6) (w 0x13d40cc886880af 0x1dac3d484df17d2 0x2ef44ea81830806 0x2894335864d17de)))) (q (q (q (w 0x25ac51d8929096e 0x58c20780571302 0x634455405791f6 0x103e0798d8082c7) (w 0x2fa451d87591301 0x25ac0798199188e 0x19443358977081e 0x21a226fc6490c9e)) (q (w 0x25ac26f875989ea 0x19243278057081e 0x289c494405791f6 0x15c0cc886901fa) (w 0x289c623440f92d6 0x103e4b58057081e 0x1f3c59d881d1351 0x8da26fc3a50fa2))) (q (q (w 0x2c1c31081c30536 0x100c60f44438886 0x22ac5f48e271e06 0x21a425b81990aae) (w 0x264420789c909ea 0x23ec4ef898117de 0x103e346896b00ae 0x13b23d4ce3f0ee9)) (q (w 0xb6c58f490b8a0e 0x103a51dc35f139f 0xa0a207c0571b6a 0x17e44914283856e) (w 0x68c42c4b078b36 0x31ec6288adc983f 0x54c3ba8a8d1342 0x103c34689c90756))))) (q (q (q (q (w 0x173c043826295bb 0x70c0488977069e 0x2fa400e8d91179a 0x47475d82e51602) (w 0x1dec3948add1252 0x21141d581530eea 0x6a409c888b1156 0x274c51281a30332)) (q (w 0x31ec159895b1316 0x3cc207868d1392 0x348408e8be884c7 0x211466483ab1252) (w 0x6640d4888b1156 0x272463d82b30346 0x98c079840f0d1a 0x1a340eb89c884c7))) (q (q (w 0x15dc2e48e6283af 0x16b42fd81f90566 0xb6460f89f48aef 0xacc193832d0736) (w 0x103c34689c918f6 0x2b7665489770cf2 0x1dec580c2b307a1 0x2b740f88b1116ae)) (q (w 0x27246548977081e 0x22aa56ec68d18f6 0x2b741d58be98332 0x75c494868d1392) (w 0xd1c4b541d784c6 0x26044558af10bf6 0x1edc10a81990a9e 0x2b9c19680df01ce)))) (q (q (q (w 0xacc373867905ca 0x103c34689c918f6 0x75c4e98a2504c6 0x35a46f4896a84c7) (w 0x6641e888ab0eea 0x274c2078c7b0566 0x98c49483a503ae 0x58a0ebc68d1392)) (q (w 0x75c43480f301f6 0x98e2fd829682c7 0x15045a785cd1155 0x19844dd81630a5a) (w 0x103c10e853d0826 0x15dc3b44163861e 0x351c4bb863f15ae 0x7e42fd85ad04c6))) (q (q (w 0x11946a64297874a 0x58c2a54347884e 0x75c43482971302 0x25aa0b1c40f0566) (w 0x2d540b08b3f1dc2 0x75c434840f144a 0x26445d1854a82c3 0x75c434816102c6)) (q (w 0x7e42fd8d4682c3 0x18c3e7869c82c7 0x1cec18c82290ed2 0x25dc16d85a90396) (w 0x19dc5d58b1b1226 0x272449e81d710d2 0x18e20781f902c2 0x294c68280cf0d39)))))) (q (q (q (q (q (w 0x1da43e78b570eca 0x21a4031854a819f 0x674455406383ae 0x75c434806301f6) (w 0x152a031c161127a 0x874343864d0a7a 0xc3c0eb8869081e 0x18c4c081611392)) (q (w 0x58622c85dc80c7 0x75e4b581d70eb1 0x1a2a14bc5ad17b9 0x24a433c8681138e) (w 0x1724451445980c6 0x15fc2be84030ab6 0x39cc73883f9084e 0x392a232cce7081e))) (q (q (w 0x2e2a2a5c3ab0f52 0x39c423287b707f2 0x150445e8ced1ce6 0x10542a588ab0252) (w 0x16b415986790806 0x19ac67385fb081e 0x18c49488e102ce 0x39c41fc842688cb)) (q (w 0x59c2328bb31ce6 0x18c494867911c2 0x4a42a08e4c88cb 0x16740c888ab03e2) (w 0x16b42fd846512ee 0x244c031892912b6 0x103c67382b308b2 0x242c213440f83ae)))) (q (q (q (w 0x1c1473986611a96 0x23842098b0b02ce 0x185c03189290cf2 0x103c5de406399ce) (w 0x18e0eb80631302 0x7c41a78da30635 0x39c0ef83130606 0x75e49e89290746)) (q (w 0xb646068c251739 0xf243ba89a1062e 0xc4e1d18303069e 0xc4c0f48c25106d) (w 0x24a40eb88fb0562 0x3cc279896b023a 0x66445581a9108a 0x75e07381ab127a))) (q (q (w 0x2fe20c8c1f90321 0x13cc4c9431380ee 0x78c11e440f80c6 0x119661b86f288b3) (w 0xda657f8369143d 0x152e1fc84a7084d 0x26042078c9112d5 0x23ec5ae8c250b5e)) (q (w 0x46c08887b68aef 0x39c06f8ee28b9b 0x7842d0468785ca 0x37c3db841500fe) (w 0x1a76073840f12d6 0x1a7472e8a9d09d9 0x37c2e687b7082a 0x1bce207896b01ce))))) (q (q (q (q (w 0x374418181df0b99 0x1bce207896b0de6 0x25ac6e881d70b99 0x2e7449e41d7881e) (w 0x105446489290356 0x39c2e680df0f6e 0x37a44c986f3069e 0x2dfc5f4840f12d6)) (q (w 0x103c4b58de91326 0x105403f88151866 0x25ac07380df0f6e 0x264c0eb869d081e) (w 0x75e207896b1bd2 0x264a2e6c2e5157d 0x6a4422469d80c6 0x23ec45588370562))) (q (q (w 0x1a740eb893d0aee 0x1fc20ebc1ab0332 0x1574668457795d2 0x11b42fb46f38b4e) (w 0x393c569473b84e2 0x1d664d187bf0bae 0x24323d4c2b71719 0x20561aa839f176a)) (q (w 0x350a422c0671225 0x14b464c4417882e 0x114472b8a2c9193 0x17fc0fa858e88a3) (w 0xd54170814c8bff 0x242e3358ba291c3 0x23fc0838d5d1209 0x2e4c48786811c62)))) (q (q (q (w 0x253e28c894e921b 0xde2061c0c30e99 0x26ec736852d089e 0x241c66984031766) (w 0x59c5138beb0c9e 0x1a0471888ff1166 0x352448489d30cee 0x41c4828b93121e)) (q (w 0x26540d28c5492b7 0x12fc27581271126 0xff41fc8397091e 0x10c46f28415120e) (w 0x20bc257807d085e 0x206c3be87cd0506 0x256c47e89231042 0x1a4c6a48b97121a))) (q (q (w 0x241433b8b93121e 0x38c447f89d3020e 0x1dc21841078d02 0x1dc69d412787fa) (w 0x20be2018cd2872f 0x2f12482c05b1a5d 0x34fc3a549078baa 0x235a486c365054e)) (q (w 0x14fc6eb48d7820e 0x224a4ddc41912b7 0x14b42a0832f0756 0x235c53888509127) (w 0x274c5b1855493a7 0x41c4888c911e3a 0x244c10e88d710a2 0x41c4888d8b00ce))))))) (q (q (q (q (q (q (w 0x274c4498d408aab 0x1fdc4d985a3023a 0x244c2aa8d8d0d06 0x2144083891100ce) (w 0x4fa2aac21d11ae 0x10743f780731b86 0x4740cc855f0516 0x238c1078a7f0cfa)) (q (w 0x168c46b88510aaa 0xd04488428b820e 0x54c662441d820e 0x16bc34188010efa) (w 0xeac083891111c6 0x315c01a8dae8aab 0xa2c48488b30aaa 0x19fc08e84eb19da))) (q (q (w 0x155608389110682 0x385c51a8daf03d5 0x391a3f7cbcb07f2 0x19c48987ef0816) (w 0x14b424783ab083a 0x41c488828b0aaa 0x375a033c1070b46 0x38fc52684030a5a)) (q (w 0xeac14589091366 0x13642d1841d1c1a 0x24441458067121e 0x24441a083db020e) (w 0x348c2484067820e 0xa2e03b8458820f 0xfda033c06713a5 0x9c404743418f06)))) (q (q (q (w 0x211462a8002811f 0x21cc47f806711fa 0x347c18d40678346 0xe940fc85af198e) (w 0x372a138c8011676 0x19c20e41ef83de 0x86e028821a80cf 0x214403383c514e1)) (q (w 0x1134251406791ae 0xfde4d18cb087b7 0x2a4a205c72f12c1 0x1d0c113441d8dba) (w 0x2612113c1f31676 0xdb46fe444d8dbe 0xdd4033445981b2 0x123e23c858c86eb))) (q (q (w 0x36416d835f1e99 0x147c2928d0689b3 0xe161c280668aab 0x351a2d1c457166d) (w 0x1b7e1d281f90e8e 0x523a3c4f910d1 0x6ea1adc36f06b6 0xeb419d41bb8ac2)) (q (w 0x7ba19dc69b05c2 0x2a820f7c67b0826 0x17d439547838dba 0x3a9c68045f58912) (w 0xcbc367847f145a 0x11fc30d8d00908b 0xcbc36783cb1ada 0x2d044d987771026))))) (q (q (q (q (w 0x6f230dc75714a6 0x2f7c5cf41018202 0x21ce1718e1290a3 0x259a449c40f12d5) (w 0x13d443248b389ea 0x238e3b086a891af 0x33e16d80cf1c35 0x23f6342867712c1)) (q (w 0x14f247fc4f511d9 0xa1a29ec6771bde 0x9fc30381fd04f2 0x13e44c742798762) (w 0x356c0de427f9b52 0x2b22143c4390826 0x1164484c36d0a32 0x24460d58864921f))) (q (q (w 0x2442489c1a3110d 0x13e4432427f84fe 0x104620884269223 0x17d24e9c2ed0379) (w 0x48c0de45f5816a 0xc4c2fb4a1f8256 0xb346cd828b072e 0xa2e25686e9005e)) (q (w 0x33c4193846518d5 0x365a189ce9b0cfe 0xcfe61b8399067e 0x2b4a1cbc7d71e11) (w 0x13946a543999cf2 0x340d38313095a 0x17da232c02f0dd2 0xf646cd446b88d6)))) (q (q (q (w 0x104c6a543d98dd2 0x59c30a86368faf 0x14fc2494a25895a 0x11944ee4493881a) (w 0xbc374826f08d6 0x23ac01883de88cb 0x9bc232833f03d2 0x19fc017839707b2)) (q (w 0x12b43eb800d034e 0x2892137c6e90516 0x9bc1db83b91a62 0x12b43eb800d0dd2) (w 0xa2e1b6839884df 0x216a164c2c90bd1 0x6ac27c833f89e6 0x9be13f826f072f))) (q (q (w 0xc9a1ecc4f310f9 0x109a232c051009e 0x4ac091850707d6 0x641f484268bd3) (w 0x17a445e84a3002a 0xf52512c67f02ce 0x29c600b801317ca 0x48c5db88bd0945)) (q (w 0x13a400a4a7f8cfe 0xdbe33f812b06de 0xe5c53884ad1449 0xc4a549c26f04fe) (w 0x1ba401781a70592 0x48c21f4a9d94e2 0x10fe5388a9d0256 0xe5a538c4f312c1)))))) (q (q (q (q (q (w 0x9fc1378a93087e 0x10fe6a88a2c84df 0xbfa436c86d00cd 0xdac5698a9384be) (w 0xebc1da8a2c953b 0x2afe0eb88689543 0x35b256ec4f312bd 0x1b22466c8cd13b6)) (q (w 0x1a4c5924b3786a2 0x2cfe36c8154964b 0x35b21ffc3ff001d 0x1a4c66d4b558c7e) (w 0x2d8e27a892e96bb 0xb5c4a88bc30b35 0x83c33a8a270c9a 0x2dfe27a891a92a3))) (q (q (w 0x309c32689d50826 0x2e2e4a88bed0b0a 0x201c4d987a31ea5 0x104c1b0891b195a) (w 0x2b8432689d500ce 0x24a45c5885313be 0x2fb448e86751512 0x25446d48915124a)) (q (w 0x2e2e29486c492a3 0x24525c6cae100cd 0x103c03388d51b52 0x37d45f6891d0642) (w 0x2e4e492895111ca 0x25445c9853d1235 0x23346f088908a7b 0x19442e586931426)))) (q (q (q (w 0x1242466c8d513be 0x29e446688ed1bc6 0x25444ef864f0352 0x2354427853d11aa) (w 0x2e840c548cd92a2 0xb9407380df0232 0x2e5e1b2874e9727 0x23345d0cdf500cd)) (q (w 0x19c73f8944919b 0x19d46d48ae111ce 0x21525dac8cd12a2 0x23364668bb51b52) (w 0x1d6a5dac1a310fd 0x21fc28c836715ee 0x23bc6d489310346 0x25445f688cd10ba))) (q (q (w 0x2bde5aa82f8919b 0x352c5db83ef13a9 0x105c27a88ed0826 0x1df4467882d095e) (w 0x23541b08e331026 0x352c5db818a87df 0x105e2578413082e 0x27525aac4f512be)) (q (w 0x257c20989f90cc2 0x1c5c09b80f309ea 0x2ef603288cf0ef2 0xd845de8b551075) (w 0xfbe1f788ef01a6 0x2d561f78da91261 0x36a4419841716c5 0x72c2b7873d056a))))) (q (q (q (q (w 0x105e069853d0b66 0xfbc20b8da911cd 0x254429e8b550b96 0xfbe5d088cd17da) (w 0xfbc0318d7d0a79 0x105e190887c87df 0x15be4dc8b051049 0x15bc39ec199114d)) (q (w 0x35f40318da91272 0x352c2f4456f91ae 0xc7c33084a513f2 0x104c585816713aa) (w 0x23dc05a856f12ce 0x14f44a88bed07de 0xfbe1dc8c16863f 0x2752080ca1f0201))) (q (q (w 0x85454b453d8826 0x27d2080c1010316 0x62e16e8351073e 0x15be49788d512d5) (w 0x29a2466c4951a95 0xc7a46bc35f0196 0x1484007431f97de 0x172456849518a4e)) (q (w 0x2d043bb88131ada 0x27561b0869314a6 0xd22568c5e913f1 0xd262e587bf1346) (w 0x2c1a1cec39d11c1 0x2b5440381f11366 0x10fa470c6930eb6 0x15a4599443f96ee)))) (q (q (q (w 0x201c5a087eb05fa 0x3641b686ad1026 0x133c47042fd8a32 0x2e944ea864d05f2) (w 0x215443283610dc6 0x37d403382db0cea 0x14644894569863e 0x24e4326836111c2)) (q (w 0xb6c2b48bef13be 0xc7c33a8df500ce 0x193447045699b52 0xc7c16d867513be) (w 0x238603384cf06c2 0x238456ac3a519fd 0x15a40338361063e 0xbf474748e19bea))) (q (q (w 0x24c416d86930b96 0x12dc5708bed00ce 0x15a4470892f10aa 0xbf66d4831f0cea) (w 0xbf617e8a8900c5 0x2c6407981f10dd5 0x2fbc29e45698306 0xbf44ef864d17da)) (q (w 0x14f65d68cb285fb 0xc6a470c11b0379 0xc3c000831710e6 0x2b86190892e90e7) (w 0x17622e1c2db0b85 0x1f5411f829d13ea 0x117423f875115de 0x8fe50686cf09fa)))))))) (q (q (q (q (q (q (q (w 0x35b22eccbcd00cd 0x20843ad8cab047e 0x434985c31026 0x8fe1b082db061e) (w 0x1eaa3eacbef11ed 0x2fbc49c48e191c2 0x238408887aa93eb 0x1dc608b877091c3)) (q (w 0x306a11fc3a5047d 0xe9418f4b0797f6 0x8fe353823e9667 0xc064a8830107d5) (w 0x355a4a8cf6b1a95 0x3a0447d4b5581fa 0x117471e8aee974b 0x32ac59183ed1246))) (q (q (w 0x1ddc4d98b4f1346 0xf345af839d0eea 0xe94349830f0002 0x2eb65d288e695df) (w 0x2ef6497836710f9 0x1c4a5e1c01518dd 0x2e525e6c137169e 0x13bc18b82210b9e)) (q (w 0x8860798b8710e6 0xc5a5c3c0191785 0xe94322863d1b82 0x2f0e1af8cd8972b) (w 0xbf21a8c351163d 0x34c4e54bdd96c6 0x18c1d2836105fa 0x272e18f8ba11512)))) (q (q (q (w 0x259c4ce86e313a9 0xd8417e831f1396 0x272e54480631742 0x272c0698b3319fd) (w 0xc7c5d08bdd06c2 0xbf6544806305fa 0x193c5768bef0e09 0xbf420989df0c9a)) (q (w 0x12945c342fd8cea 0xbf66d482fc863f 0x236233ac36115a9 0x2d0430d87771026) (w 0x267428a850f14a6 0x1a4c1b0830f0002 0x278c6fe461b874a 0x268c60549cb8d56))) (q (q (w 0x2ac43498b9f1032 0x19c48f892510ea 0x36a417e8d351952 0x2a261b68c0a93bf) (w 0x35d4558c9b51959 0x2cce0d1886495db 0x11425d0ca2710a5 0x36646ef8d5108f6)) (q (w 0x42e582411d32 0x1f343df85fb061e 0x2ddc40e87e51036 0x35d440c89a30d26) (w 0x1c2439144518b4a 0xe942e583cf1b42 0xf3e6ba88190f7e 0x1f8c17c84d30d5d))))) (q (q (q (q (w 0x2732384ca531346 0x14547748deb08f6 0x172c3578a5f1cae 0x114c6f5447b8b4a) (w 0x2aa2313c6210c4e 0x17dc6cd47e3851a 0x2c84554828d0486 0x1cda590c4ad1a9a)) (q (w 0x3684310878904ae 0x1f043f28b891c5a 0x20344078d671366 0x157465989bd100e) (w 0x16942e585fb0716 0x1e1472047898d26 0x1a3a4dec4791712 0xfc44cd4bdd88f2))) (q (q (w 0x1fc713842d092a 0x14bc6b8844297bf 0x7c42ae83cf09ba 0x16942fe8e99182a) (w 0x1f9440c87bf0716 0x1a4c2fd8923103a 0x34d46f4885d10b6 0x217c03c80ab00ce)) (q (w 0xb4c16b444385fa 0x2f545f381f1100e 0x19ac033885d06c2 0x110c5d088530cda) (w 0x18c34982fd10be 0x100c5ef42d393a2 0x15742e585a519a6 0x26e45da44438bf6)))) (q (q (q (w 0x193c44f849112be 0x137648e8a270332 0x68c0cc8b9b13bd 0x13746548e3b1236) (w 0x137603186170886 0x268c221888510fd 0x19c0d188191a6a 0x17ec26e80ab1246)) (q (w 0x110e03186931bc6 0x37a44408ec912c1 0x137617e80670346 0x66441e8c2b1141) (w 0x1d6c409877d0352 0xd840d188810a32 0x18c169844309ba 0x225a169c2fd13a2))) (q (q (w 0x38b40cc816b0302 0x201c39389b31aea 0x3641b686ad1026 0xbf449988770a32) (w 0x1a344e48da90d26 0x3c0449744438346 0x19c69a8de91262 0x24d417e89330886)) (q (w 0x36a416988551b52 0x70c2488cd685a7 0x1a2c0338a6d0c9e 0x19dc6f48b410f42) (w 0x1d6c4b38813101a 0xd9c28c89b907e2 0x155c44388a70862 0x1fc17e81a30332)))))) (q (q (q (q (q (w 0x27440318bef0d1a 0x2fbc43244439bc6 0x36a416989f50886 0x268c633870885a7) (w 0x66c41e44438b96 0x373c30f44dd9142 0x17ec66985a51bbe 0x233c40687c109ba)) (q (w 0x1f8434985cb17ce 0x13761b087771c46 0x1741e68bf1026d 0x2d040e8819b1082) (w 0x272c35589251026 0x1944324836101a6 0x22ca2abc98312a6 0xe9458e832b0252))) (q (q (w 0x194432483cd0736 0x155c71188a70cd6 0x1c5434988a71d5e 0xd843bb8e231032) (w 0x1f422abc2fd09ba 0x4a42c688a702b6 0x259c27384eb0806 0x143c28a8bc509ea)) (q (w 0x15ac321895312fa 0x32b43ad86ab124a 0xbfc36482f912ca 0x155c52989a3133a) (w 0xd8434980d305fa 0x388a0adc64f0c92 0x21fa2abc3ab154a 0x20ea2fecb6d0326)))) (q (q (q (w 0x17f43bb88cf0336 0x25b44b98557113e 0xbf43358bef02b6 0x13aa0adc06306c2) (w 0x28a090c4bf0242 0x11d424081d50042 0xbfc1f6843b0e66 0x1c2c3a7874913f6)) (q (w 0xea44d98a531346 0x1dec2e985d1073e 0x2c943c887750eee 0x66c41882b7119e) (w 0x17ec2ab8921112a 0xd84069821d0156 0x2b5448f40218002 0xd8406982fd0042))) (q (q (w 0x37f430d8ac88043 0x34c0108983124a 0x13aa010c3610d26 0x12d433b89a109b6) (w 0x37f405d89670eae 0x24942ae82db09ea 0x1a4c06982fd12fa 0x378c169802106c2)) (q (w 0x2f9c4d184dc8177 0xb4c17e80210176 0x2dfa010c3610d26 0x1b8c5d189d5133a) (w 0xd840ad8a270042 0x861698de300c6 0x2d645aa834f0299 0xb6c5e184170326))))) (q (q (q (q (w 0x194c33b86bb074a 0x19a436c8a270d0a 0x2b82010c2d30042 0x2ee33486d9145e) (w 0x2cec5b689d9133d 0x24e471688211032 0xdb456489be829b 0xecc0a6415b8a32)) (q (w 0x1a4c16d815b133e 0x27641d98734829b 0xfb607989ae83ab 0x18c513814d1229) (w 0x36a417e89330176 0x32cc1798c9a829b 0x268c2218da11bbe 0x100c4e687cb0f7e))) (q (q (w 0x169427a892f05aa 0x19ac498855d0b96 0x24cc49c85fb029a 0x2ec031869305fa) (w 0x378c0108bef1b52 0x3c0449c402185a6 0x24cc49a8931125e 0x16941c589bc8177)) (q (w 0x15743c485fb19a6 0x258c4b08967079e 0x2ec27a891b12be 0x2fbc4e8800100c6) (w 0x19b469a8de9144e 0x36a417e802100ce 0x3ba4659402185a6 0x2f543e582591346)))) (q (q (q (w 0x100c0f88241179e 0xed41d782d505ae 0x38b429685370736 0xc8447e40bb9aea) (w 0x53617e89810cd2 0x19a16bc6771765 0x13d442743838706 0x12d60d5884e879f)) (q (w 0x295c22244dd89ea 0x69c438444591f6 0x23c46ba881916da 0x35bc47b844505fa) (w 0x2ea2fecbab00ce 0xb5447784030c26 0x7544728ba91c76 0x23c447988e9096a))) (q (q (w 0x22446b788f705fa 0x2eac0338445033a 0x2ec29685fc8177 0x2ec26e88ec8177) (w 0x11162d28ca68177 0x30e0fe81ff0185 0x23e425ac4f311d9 0x17f627c88f889bb)) (q (w 0x6ac309c84f0176 0x194620687708c37 0x2242342c7d715a1 0x2c2c4a846ab84a6) (w 0x173c3e285708e13 0x23c417e88f88e6b 0x2cec4d989a88ee3 0x1f161d288010fee))))))) (q (q (q (q (q (q (w 0xa3e8c0c70d05 0x1a9c4738871175a 0x1f8c20e48fd8346 0x12b447e88fb130a) (w 0x301c73d47e38c36 0x44427487e30a96 0x23b47038e170f32 0x7b427c84f3109e)) (q (w 0x152e47c87d10d06 0x23e43e8c4f9109d 0x1e0e25587828fc7 0x3934089805909c5) (w 0x19a271c11d0922 0x313c03340e581ca 0xba6174806691fb 0x19a4c1c36116bd))) (q (q (w 0x32dc31247f38fe6 0x764033499f8c06 0xc16182806683b3 0x19a184c30900cd) (w 0xc3403341e583ca 0xc1e1838066861b 0x19a1c0c38100cd 0xc0c033430b8616)) (q (w 0x3a607480668607 0x19a077c2f101dd 0x37c03340e181c2 0x39e073806681bf) (w 0x19a336c66d00cd 0x19cc03346718ce2 0x77e0ef80668ce7 0x19a172c2e500cd)))) (q (q (q (w 0xdec03342e785ce 0xdf61be806686f7 0x19a0f0c1e100cd 0xbc40f541e983d2) (w 0xe461c8806683d7 0x19a1c7c38f00cd 0x2ce403349a9938e 0x18b63168066937b)) (q (w 0x19a4dfcb1500cd 0x2fd4033438d871a 0x1fd63fa8066938f 0x19a4eacafb00cd) (w 0x2f0403349df95ce 0x289e608806693eb 0x19a517cbff00cd 0x31e40334a6d9902))) (q (q (w 0x2b566788066954b 0x19a573cc7f00cd 0x36c40334afb9b8e 0x6de0db8066962b) (w 0x19a592ce1500cd 0x1bec0334b399b3e 0xf7e1ef80668df7 0x19a282c50500cd)) (q (w 0xbc450e45238a46 0x3b617880ec943b 0x19a5aace5d00cd 0xbc469e4b599b22) (w 0x2b8e571806696ff 0x19a46fc8df00cd 0xbc45974b039606 0x2e6e74a8066965f))))) (q (q (q (q (w 0x3a1a5d0ce6900cd 0x3a440334bb585e2 0x2d165a280669783 0x19a5e1cf2d00cd) (w 0x3c5c0334bdf98ea 0x2e0e5c1806697cb 0x19a5f3c2f11e8d 0x37b403342c5858a)) (q (w 0x11f623e806697d3 0x19a598cb3100cd 0x37a403347038e06 0x2eae5d5806697db) (w 0x2efa1a1c34300cd 0x2e40334bbf85e2 0x79e0f380668173 0x19a198c33100cd))) (q (q (w 0x2c403348c19182 0xbc617887ee8163 0x19a10bc21700cd 0x75c03345cd8b9a) (w 0x1a1e343806683af 0x19a3f7cb9300cd 0x1ec40334abf957e 0x19e0dd80668f63)) (q (w 0x6ee32786491119 0x391a324c2db16b5 0x6ac42d488d8b5e 0x17ec5c44b5b89f2) (w 0x15cc21f4b938aba 0x1a4c2e58d391cae 0x1fdc4d987f91346 0x2a8221fc7ff0fca)))) (q (q (q (w 0x1a3a550c5370a62 0x1b3c1978bf188fe 0x26cc3524bf58d26 0x1a963ff87e50fee) (w 0x1eea5fcc1c505fd 0x2baa092c125023e 0x35aa575c1fd054a 0x188462d8335196e)) (q (w 0x1fe44d183991a72 0x27ec53087ff0fca 0x1a0c71b87f71366 0xf145394bfb8d26) (w 0x301e12486a897ff 0x31ca605c3211139 0x127418f49199232 0x28b41f98348863f))) (q (q (w 0x172c4d18e571dd2 0xbe44f1847a8693 0x1f2c3e381cf0c7e 0xd842d284430fc2) (w 0x4dc021804488f7 0x7443a48ccd0e72 0x35b44098b410d92 0xf4c152847b1396)) (q (w 0x73c2ae80d30b96 0x1f2c38a87770f8e 0x10e1b085a50886 0x116173837b0615) (w 0x22220e8ca1916c9 0xd545cb447b834e 0x104c71482868e73 0xdac0e787c6850f)))))) (q (q (q (q (q (w 0x294c4d18af68f8f 0x2c8c2b589f29397 0xd8434983a505b6 0x2bde3fe88a893e7) (w 0x5c600d81710fd9 0x4b445e83db09d9 0x1fe2096c15d06b6 0x38e21adc6830dfa)) (q (w 0xb346cd43db8d26 0x9fc49c4b978dd2 0x3b7445e800e84ff 0x23ac1fe80331796) (w 0x147c29284a2981b 0xc543218c889823 0x1fdc59d8c1b951a 0x12fc2314c1f9002))) (q (q (w 0x118e0d58bb109d2 0x4b2612c66d1745 0x4b632c866505d2 0x103a32cc0b71349) (w 0x280c449440f8642 0x199469187468ccb 0x22ac494867f0252 0x6ac21246659126)) (q (w 0x18c2212c665005e 0x245457085410cfe 0xec43328425112e 0x10961cd83a9076a) (w 0x2972318cb4919c1 0x324449846658826 0xa5633082949407 0xbf452ec4f91275)))) (q (q (q (w 0x100c2c58b3495c3 0x128c5a58c948b17 0xb944014b359176 0x2d2e0fc8c1e9007) (w 0x2da260fc3d91111 0x41418c4b698c02 0x17842bc431983ee 0xcdc1b9457987f2)) (q (w 0x1df459d83cd0306 0xe941314337874a 0x1b8c2b7896684c7 0x4cc1694c278db2) (w 0xbf46af89609857 0x259a619c96b0562 0x35f46198c3597de 0x6a444e8c1d1072))) (q (q (w 0x23b4539813f0332 0x2e2c4b54c1d9856 0xd3c1af836110fa 0x35f4496896a9717) (w 0x259c1598f4f1236 0x21f4060835f17de 0x35f42b78c349867 0x30cc3d8456f9236)) (q (w 0x30ac4768c1d01c6 0x307603a800914e6 0x1f0c114802311a1 0x2a9c3ae8bbb16ae) (w 0x7e455a85c91716 0x31a4613856f0b52 0x257c17e896111da 0x25a409982d3078a))))) (q (q (q (q (w 0x23b41318c348047 0x257c17e89611856 0x2a9e33c8b8c8adf 0x25a4011856f1236) (w 0xe6c5338d6c8047 0x7c4196832705ca 0x17ec349838b182a 0x2ac4716456f8b96)) (q (w 0x8e0118a7294cf 0x93a558cda912d1 0x351c5abc63f1bfe 0x1f3c1274b8b874a) (w 0x17ec5ddc7691a8e 0x351a613c3a51632 0x2c0a615c1f9074a 0x24bc1b08bbd01ca))) (q (q (w 0x30d60cc889c9867 0x19e461987910756 0x17ec615891b0232 0x259c34985ad0566) (w 0x1a3436c86e312d6 0x25844768ab1125e 0x8c3358c1d05fa 0x22943164c1d92d2)) (q (w 0x19544b580ab0a0a 0x1a2c48d892f0db2 0x32a44b38da90d1a 0x8c3358c1d17de) (w 0x8e4b482fd12c2 0x46222fc45f0801 0x2eec70d462d96b2 0x26144b34c1d83f2)))) (q (q (q (w 0x25ac41b829b0566 0x258407285af177a 0x19cc17280b1060e 0x30ce1a78023078a) (w 0x26144b5819f1779 0xacc15889671072 0xc1a61bc3c50536 0x1ec43dd8c4785d2)) (q (w 0x259c4b08e170e5e 0x2a0434185b70b5e 0x8c33983d10ef2 0x313c1d1891a989f) (w 0x25aa619c34f1866 0x229416280e5177a 0xb161a78afb0a0a 0xb144768c371865))) (q (q (w 0x16bc7044afb878a 0xc9c4b081c303e2 0xe9448d8703137a 0xd3c01186730736) (w 0x2bec073810d113a 0x4fa619c34f189e 0xba408687bb00da 0x30cc181830703d2)) (q (w 0x30ce57d834f0ce6 0x30de15881951071 0x2bee57d889d1866 0xf1457d82c511d9) (w 0x16ac5218966858b 0x2ca409f89610f62 0x8c33988c71016 0x141445281e1058a))))))))) (q (q (q (q (q (q (q (q (w 0x290c14d823c9487 0x290e28288a503c2 0x1543d883df0261 0x141445281991486) (w 0x102c4b3405583c2 0x8c54285b70b5e 0x14160d488388817 0x23b2205c40b16f6)) (q (w 0xf4a452c055186e 0x4c44528da70eea 0x1ec418482d901e6 0x154476891b0816) (w 0xc241748673058a 0xb14339840b0f62 0x432098c05511da 0xb1409881e9132a))) (q (q (w 0x25aa205c62d1236 0x14dc2fc841d15de 0x259c2568c291246 0x2a144d985b70446) (w 0x7cc0fc840b0eea 0x8c18b831b0c7e 0x3cc02a88ed058a 0x4c40f4810d0746)) (q (w 0xe8c562862d1236 0x246c09881e9021a 0x2b32086c2c50c5a 0x36f44b54131858a) (w 0x341c260894f0df6 0x70c11281f11e16 0xba4158805b0612 0x1eec41c887d027e)))) (q (q (q (w 0x6a40d18c190f62 0x259c4b0872f1c2e 0x1cfc34185b70b5e 0x19cc09887791502) (w 0x43402a88ed0046 0x20043be8b7a821b 0x16bc28280230d06 0x43448d80b112c2)) (q (w 0x8c162805511da 0x2d6c497405594e6 0x12c171810a821b 0x16bc5a58ad70636) (w 0x1d243ee870f03f2 0x42e1d288011676 0x4c6340809d0d05 0xb1600a849f0821))) (q (q (w 0x14e16284a700a5 0x2752047c08f0151 0x2462054c6b91e66 0x204c5bb42c586c2) (w 0x10263498b410812 0x102e3d183ab18e1 0x233c448819b1059 0x35d4410877d0aae)) (q (w 0x224453c8e4a8823 0x2eb4253c193034a 0x1df435388e70822 0x23e2208cd751042) (w 0x2a0420880bb098a 0xb92208cd751036 0x13452882011aaa 0x18fc1cd8a91074a))))) (q (q (q (q (w 0x21440f8827d1122 0x337c77c8b9f0da6 0x2a344d985c10fca 0x20043fb87ff1682) (w 0x17ec47985ab098a 0x18ec546859484fb 0x2244094839b173e 0x17ec3698a911df2)) (q (w 0x13410044c191da 0x188413083ca809b 0x1b6458d4201855e 0x38ec47c44c58cee) (w 0x186c473827d0b2b 0x1046208840f11da 0xbc451246218faa 0x152c25f88e51006))) (q (q (w 0x381c70b8a810f32 0x22bc197881b095a 0x18b647c84f311da 0x18b41d581991121) (w 0x360c4f088908c5b 0x9d41a7865d0d22 0x177c36e8a2b1af6 0x103c47d88ed0cde)) (q (w 0x161442786210c5a 0x23fa310c41111ee 0x23dc27c88f91216 0x239a208c6210822) (w 0x104620886218c36 0x137212bc25715fd 0x25443cc44dd85fa 0x213c70384391616)))) (q (q (q (w 0x104c17e88f909f2 0x104447884dd0c5b 0xe6c1298a908823 0x13762fd8a8d1c7e) (w 0x1b64361834f0799 0x38b436788fb0d22 0x1df405d88e70bf6 0x1ae63ef89b30fd2)) (q (w 0xe6c1d586ab1521 0x17ec3ef8a8d0d72 0x1aae05d88e70cee 0x17ec4cf8a4b049d) (w 0x1f943fb89b3151a 0xab477446b98ffe 0x33944488537074e 0x23cc30d88e70326))) (q (q (w 0x21c40d2882d11d2 0x64c44846fb8a32 0x1df437d84108e1f 0x94a37dc6831002) (w 0x224447282538cfe 0xec61cd83b50762 0x1e8e68a82531521 0x1fdc546852d1122)) (q (w 0x10ea3f4c39b0d06 0x1fa4401c5310a6e 0x38b419a83b10e9e 0x23a447985fb1c6e) (w 0x1fdc4d98a8d0a5a 0x2c5c34986ad04c2 0xec634187f91346 0x17e4319829b106d)))))) (q (q (q (q (q (w 0x239c1d58a61095a 0x1ed429c47e98c36 0x25c43868433086a 0x239c65784d711e6) (w 0x33ac3fc89a30c36 0x23dc30d88e70fd2 0x2c5c13085c90762 0x159434986fb0d5a)) (q (w 0x26cc3fc89a30822 0x18b447886830fee 0x98451588fa84c3 0x139c20184dc8763) (w 0x23dc36386530cba 0x1e1c6b2824e886b 0x11d438686cf1c7e 0x187c7588d95078e))) (q (q (w 0x2ba421a85c91ea2 0x2a3426b852d11e6 0x1ffc3f287f71366 0x23dc2fd834f0d06) (w 0x18ec3c38b88878f 0x10d667e86cf0e1a 0x9de65b8277049d 0xd3c1d883c70c41)) (q (w 0x19bc31688f10822 0xec6448826111f6 0x2b9c08386c9109d 0x20045a08b1311ca) (w 0x1e8a083c7f71366 0x14b447984350736 0x1fdc4d98a8d09ae 0xf1e2fd88910d06)))) (q (q (q (w 0x1b3c473839b020d 0x66c31d85dd14f2 0x11d4587858d0c3e 0x14b41e3843308f2) (w 0x1f943fb89b3151a 0x17ec44886830ffe 0x96c4058d14820f 0x96c6ca8d1484b7)) (q (w 0x96e34187ff0fca 0x20a427f84250d9d 0x9dc23a8f5108aa 0x17ec12d81070d72) (w 0x1fdc4d98a8d11d2 0x41e34187ff0fca 0xec40838dbb11ed 0x23c4208852d0aca))) (q (q (w 0x41e13088fb0c5a 0x10d435c8f431d61 0x20043be83ab0402 0x1f943fb89b3151a) (w 0x23dc31085fb0ffe 0x41c29885371b76 0x23cc341826111f6 0x1044296856511d2)) (q (w 0x41e31688f109ae 0x2eb4100c1a30fa1 0x1464100887084b7 0x36ec47d825b142e) (w 0x7b4208852d0756 0x41c30d88e70c5a 0x22440cc87d0820f 0x213a083c595020e))))) (q (q (q (q (w 0x14d444884f50332 0x104408388ed03db 0x8064dc840e820f 0x1265848049135d) (w 0x17ec31e8e250c81 0x9860d183ce84b7 0x20644d1875b175a 0xc84083850d173e)) (q (w 0x1a4c17e88f10176 0x7b420784f311f2 0x7b627988f90faa 0x41c29385211cf5) (w 0x23b471d85fc84ef 0x23b21d8c84f03da 0x152a1e3c1ed1c76 0x41c286875b0ff6))) (q (q (w 0x23940f688ed0c5a 0x41c2a484e2879f 0x7b447683b10c5a 0xf1c47d8bad079e) (w 0x1e641fe8e28878f 0xf3e24e84e90222 0x149428f8c111cf6 0xec47038107115e)) (q (w 0x1fe2208c1ed11da 0xf1a219c68316da 0xf1e20883b10356 0x148413b84a3079d) (w 0xec470383c70a4e 0x22bc08381ed11da 0x28f46bb8d44820f 0x30142fe41ed820e)))) (q (q (q (w 0x37e213bc1a3109e 0xd8459087fd0a4e 0xbf461286e301a6 0x213c08384f911f2) (w 0x12b430d88e70346 0x9de387827711f6 0x17f21d8c1a30c25 0xde41e3c8f105fa)) (q (w 0x135c08388ef0a5a 0x16943b843cf91ee 0x23dc08388ef0e56 0x23c435586268823) (w 0x17f447482fd0cda 0x14541e781a514f2 0x25c72b8d6d14be 0x239c0d1884f1966))) (q (q (w 0x23bc2e584110762 0x1a4c13b88f7020e 0x204c3be84a6879f 0x239c13b88f7079e) (w 0xf1a1e7c8fb0762 0x23ec1e7850d0f12 0x135c08388ef11e6 0x9dc47b81a3109e)) (q (w 0x13021e3c3b111ce 0x15643ba852d1366 0x2cfc478831f094e 0x23dc26b82fd0db2) (w 0x9dc20883b111ce 0x213c2fe83c70a52 0x34e41a442778346 0x1a4c04b8a5f1d62))))))) (q (q (q (q (q (q (w 0x1f943fc89a30b96 0x98447643b18ffe 0xd541a4426184ee 0x9de40c82a5055e) (w 0xf1e2798bef11f1 0x1ec257882f0851 0x1114416884f07e2 0x1df43e087a909ea)) (q (w 0x2eb43578813101a 0xbf405d88f111ce 0x23dc2e584b511f2 0xc842078519078e) (w 0x21c408388ef09ae 0x14643c443c784c2 0x41c47788f3079f 0x23c41e3826110e2))) (q (q (w 0x23dc05d88e705fa 0x11d452b88fa88eb 0x374a23ac3c711da 0x1354322863d1212) (w 0x11d2253c81114de 0x12d63f1847597de 0x13a42f98a9f1cf5 0x13061e388ed02aa)) (q (w 0x4e44728c61060d 0x26cc26080f3023a 0x1fdc1a786711676 0x1a0c59685031002) (w 0x11d447c826110e2 0x23b40cc88910756 0x1f5c0f644c1878e 0x41c063867b0826)))) (q (q (q (w 0x11d447c83c711da 0x186c26088e6818f 0x7b625684b5018e 0x7b447d8bad178d) (w 0x31c34187f91346 0x23e41308871096a 0x7b630d84ad08ea 0x13e425680c7109d)) (q (w 0x23ec5d2851914ea 0x23e413088710dba 0x31e31081ed08ea 0x9042fd84790aed) (w 0x157413e8db714fa 0x23b408388ef11e6 0x31c20888f7078e 0x1fe43df88010efa))) (q (q (w 0x1f943fb89b3151a 0x41e23a88f90ffe 0x224441b81a914f1 0x104447b84131516) (w 0x213c1e388ed018e 0x7b623a88f909f2 0x1a0c0f6810711e1 0x11d447c80c70822)) (q (w 0x149452a40c78c42 0x8c1908b5a820f 0x219a0f6c3d70642 0x206c0108a81049a) (w 0x16147a086d3018e 0x314c700424d8bf6 0x8454d80ba84c3 0x44c079826110ce))))) (q (q (q (q (w 0x93429685591822 0x9fc2fd8585109a 0x67442483b3078a 0x6ac3708155063e) (w 0x304467940bb83da 0x14b431f8559062e 0x2cec4d98a4d0d9e 0x17ec34188010fee)) (q (w 0x9863e689cc849b 0x2eac4338c530499 0x67442483b30176 0x21341e2827f063e) (w 0x1b840f681ab02aa 0x2b043a040bb8b0a 0x1b840aa8b97059a 0x2952126c44d095a))) (q (q (w 0x9f60aa84a31822 0x194c32e854909cd 0x1d041e3c6c10d8a 0x3c841c2867104fa) (w 0x2174230824d018e 0x3014256844d10ce 0xecc42685850176 0x1b840f681ab1cd6)) (q (w 0x3cc55e86488177 0x1b14246834f070a 0x9342338426849b 0x118c6b084a50a4a) (w 0xecc05d885f0826 0x69c4238e6b033a 0xc3c0f681ab02aa 0x104c3a040bb8dc2)))) (q (q (q (w 0x1d020f6c5eb094a 0x22a2126c5eb094a 0x4dc07d827d89f2 0xe6c36888210e36) (w 0x3ac05f80c107ba 0x2ec370805b00ee 0x57c16184310042 0x197c34886a10d6e)) (q (w 0x69c233819d02aa 0x139429685e5016a 0x14942ac824d09c2 0x228205fc6e1094a) (w 0x2a344d989d910a2 0x1a0c40087f71676 0x349c64944118912 0x25fc1d98c9f0b4a))) (q (q (w 0xb6c20889d712ea 0x2ec01080bf036e 0x179413f85eb033a 0x14942ac852d078a) (w 0x100c0f686e1094a 0x396c5b840bf849a 0x1cb44b7887f1076 0x1d943b58a530aa2)) (q (w 0x407d83b3193e 0x227a0dbc2db061e 0x34c0db88a1156a 0x16b40a68c82836f) (w 0x5340db88de829b 0x14b40f680bf018e 0x15640d381ad04fe 0x67429285e50bd6)))))) (q (q (q (q (q (w 0xf14353844f094a 0x2fe2e480bb0dc2 0x1d020a6c3c307b9 0x6de12e849d081a) (w 0x9f20f6c00b0711 0x4dc38989a113b2 0x2e0c069842f00b6 0x934040842e849b)) (q (w 0x4425f84c502ba 0x3cc0f680eb036e 0x127427481ad033a 0xc3c05f825d081a) (w 0x327a040c0bb0266 0x275c4ce83b313d2 0x295c05fc4f905b6 0xb541e3834f070a))) (q (q (w 0x1b841e2840d0a7e 0x2fa075c0810176 0x9d41a783851ab2 0x3ac12e85250d8a) (w 0x2ec37083c50102 0x2ec27b8b5a8103 0x1b8434640bb8102 0x20604080bb0082)) (q (w 0x39d205dcd1f0b25 0x230a05fc8c305fa 0x2b6412040eb8a76 0x93633f8bb2836f) (w 0x97662980b114b1 0x17ec54689b301ad 0xb566bc80c681af 0x11a41c2c8bd1ac1)))) (q (q (q (w 0x9cc0b3857d143e 0x213416181dd0daa 0x17bc1c241dd8cfe 0x1b540ee8167143e) (w 0x211c540837705aa 0x213419789b71036 0x219433f8ca910ce 0x338442f41dd90d2)) (q (w 0xb52139c5f90bf6 0x1b3c40d8a810daa 0x33b46a987ed04e6 0x1a4c43281dd0a5a) (w 0x776654886710d2 0x774139c61704dd 0xd0c6548867067e 0x3a6c1db83b90736))) (q (q (w 0x10fa0eec02f109a 0x172c3418b910a2a 0x217c2fc86648587 0xdde3498e2d0d9e) (w 0xb0e43080790585 0x2dd440389b306ed 0x6e45d08b9b0a32 0xb94349884d03b2)) (q (w 0xdde1508eb28373 0x296416181b905aa 0x13cc42d827310ca 0x218403c8da910ce) (w 0xbc43481dd10ba 0xe6c42683b91d36 0x198425686848373 0xc3c42685b513da))))) (q (q (q (q (w 0x7ba0eec85b0b0a 0x391c530852d0bf2 0x13cc42d81dd83ba 0x2122139c39b10ca) (w 0x211c1ed82c38326 0x175c1b383551366 0x2e4453a87f70baa 0x9cc42f84610d06)) (q (w 0x6e442a839b00f2 0x339477442738aca 0x1814303877d0eb2 0x1a0c53088010ff2) (w 0x1e442f84610aba 0x159442a839b10c2 0x9cc279885b03ba 0x77643281b90736))) (q (q (w 0x9ce2798c9110b5 0x252c3f68231048d 0x22f41fc8bcb00a6 0x12b409385e9144a) (w 0x19fc4268683019a 0x208a029c4f310b6 0x1c406380cd82a6 0x354c3f688eb024e)) (q (w 0x1b4429684ad19da 0x20043fb877d1366 0x1a4c279885b00a6 0x774432885d04e6) (w 0x14e0dc88550736 0x296462984c31e35 0x2c41d8885c824f 0x1a0c2fd83e710be)))) (q (q (q (w 0x14c30b812714c2 0x21541cd886100f2 0xa9402640538372 0x31a093c58f0b1a) (w 0xe941f341b99782 0x8c6279891a83bb 0xb5600783ff1b09 0x15521c2c3211071)) (q (w 0xe2646386bd0152 0xec6040802f1235 0x129a1dbca210d9d 0x2540c343c381b2) (w 0x1c0441041878a6e 0xf7665286d0878f 0x3b0a208cdb90841 0x27444b4843f8332))) (q (q (w 0x3645148b1e889b 0x10741c489b30bf2 0x22741d58e230eea 0x5dc2a9887d089a) (w 0x5de1a783b1125e 0x26cc36785f91529 0xeac1a78e230eea 0x35fc34883b1125e)) (q (w 0x22720bbc6dd02ee 0x27444b48177087e 0x20dc2d7841082ef 0x113444e86390536) (w 0x196c25081c1018e 0x28ac5fb85550ca6 0x24bc36e85df02ee 0x5de4e889690762)))))))) (q (q (q (q (q (q (w 0x25a20e0c1a310f9 0xec4497829b106e 0x3024210438993a2 0x5dc4af83890b4e) (w 0x128421e89d112d2 0x18dc30584208713 0xe2478844118b4e 0x6a442d443f8dba)) (q (w 0x2e241f98d02889b 0x172436786f30d32 0x157431b86390bf2 0x2a344d9843f0842) (w 0xe2420886830fee 0x1b7449f89630756 0x27444b483b1125e 0x1284238817712be))) (q (q (w 0x21f41af8e228713 0x10460cc889d0346 0x10fe21085a70d05 0x4c41a78b151b5d) (w 0x104433887b11c46 0x1cbc3bb8199113a 0x5dc4af87f9087e 0xe2444e41318046)) (q (w 0x374c5f443898332 0x1b4c2fc86371d12 0x1dd404e89b31532 0x1a044638e23165a) (w 0x4c4529802302ee 0x156429681a310fa 0x22741d584ad0dba 0x19c4361409d8332)))) (q (q (q (w 0x1a7c04e834f06be 0x15542ac81990a8e 0x68c43e84ad0dba 0x14b4132409d8712) (w 0xe266e484288263 0xc1a11ec23d018d 0x31a208c64d0cc6 0xba418441e183c2)) (q (w 0x28fc315443f81be 0x11d606f8c4688c7 0x256223cc11d144d 0x1db2253c1110236) (w 0x31a25ac5ad03f2 0x1a4c544406b80d6 0x130e54685e68983 0xb4e1698945018d))) (q (q (w 0x31a11cc239018d 0x10e423144dd9586 0xcd467e446389ae 0x13863068dd4866b) (w 0x248c271c47f0fb9 0x13fe2128ea689cf 0x2582290c4550bb9 0x13cc421453985fa)) (q (w 0x2fbc0de45479072 0x22ac52b827c8a97 0x41a13ec8ab1816 0x13dc3dd41078dba) (w 0x18dc14d886e89ef 0x1dd441086cf0bf2 0xe9418d89a11676 0x1f9c45d81f90d26))))) (q (q (q (q (w 0x237417e86e31b52 0x1eec07e84ad09ee 0x3f61f480c7037a 0x2ab227bc8cb07d1) (w 0x23743718c050c2a 0x92c200843d09ee 0x12b41f484d7147e 0x242c22044f7837a)) (q (w 0xfa40de803909ee 0xbc04087da89ef 0x19e407e87da8aa7 0x1b8c2078b1b0042) (w 0x13cc46e8039037a 0xe61f484f70f76 0x107c16880a7085d 0x119c6d480210c72))) (q (q (w 0xe420084ad087a 0x13cc46e82fd0dc6 0x9140de84f70f76 0x1102010c3e90496) (w 0x6f420787bb180a 0x18e201cc01b0f6e 0x154c01c40a78b92 0x12b418f40398f6e)) (q (w 0xe600b803881fb 0x106a02bc66900ad 0x4a409242458a8a 0x92e17e8efe824b) (w 0x2022168c5bf177d 0x1274249411f823e 0xfa600b8a7e863f 0x1a52180c81f0601)))) (q (q (q (w 0x16b42ff441b85ca 0x2d605a88e0883f 0x3a62220c5b912e1 0x16e468044938c0e) (w 0x13de15b8d5e893b 0x33fa2a2c3611395 0x287c080455386c2 0x15562d786de8203)) (q (w 0x2a22bbc6931d5d 0x16945c940a98d7a 0x15be2d2856e8b27 0x16721e1c36d0785) (w 0xb1c06345958bf6 0x7660ec80c6858f 0x31a15dc2bb018d 0xb3406342cb8596))) (q (q (w 0xb3e16780c6859b 0x31a15ec2bd018d 0x1fc063407d80fa 0x1ce03980c680ff) (w 0x31a037c06f018d 0x81c06341df83be 0x82610480c6840f 0x31a105c20b018d)) (q (w 0x83c06342118422 0x78e0f180c6841f 0x31a03bc077018d 0x8dc063420d841a) (w 0x8d611a80c6846f 0x862063c23b018d 0x8740f54219843a 0x8762dc884483d7)))))) (q (q (q (q (q (w 0x8411dc0fd084d 0x10b2010c44b07d6 0x6c01043eb80fe 0x256200dc1330356) (w 0x6c1ea40218a96 0x1cc123801b8042 0xf5603f82388043 0x37ea216c4ad1a35)) (q (w 0x3ae45f1444b8cfe 0xbf44bc454b9112 0x3d6c42f459d930e 0xaf412a45b985fa) (w 0x23744e242c7858e 0x157a223c447087a 0x1fc217455f841a 0x3ae29f80ea8bcf))) (q (q (w 0x6400a800f0035 0x24dc1a08748801f 0x308445440199c32 0xc9c11a8eb50536) (w 0x16021a0c20d08ca 0x25aa01bc46d006e 0x28c4089446d8732 0x1b3c079852d0c76)) (q (w 0x2cec1d989af107e 0x1fdc4d98a8d1002 0x37722c0c5fb0d06 0xbc42945e986ba) (w 0x5f40bf86d08bdf 0x5f617c816b0c7e 0x121c5838d4b0035 0x19ec67085611692)))) (q (q (q (w 0x53c177417f8826 0xbbe1d189ce829f 0x8621d1caf10431 0x1bc00d44879aa6) (w 0x293c25f85fd80ee 0x14641ad45ff89da 0x8d21adc35f01b2 0xb646e946138536)) (q (w 0x10e46a80428c37 0x1efc3a984c70889 0xebc02644c78aba 0x16342c78e2d0ae6) (w 0x17ec3e587e11032 0x30ec263461f8d26 0x1f1c30f87bf0886 0x16942ae85cb0d26))) (q (q (w 0x26cc12d87ea8887 0x7c468e44c7951a 0x26cc5598e9d0a5a 0x7aa310c5fb151a) (w 0x83c54b4627946a 0x380a315c11d1be6 0xfe4333462d85b2 0x293467c8e3e8c7b)) (q (w 0x14b472446419366 0x3692324c1f904e2 0x77c181464d81e6 0x30e44e2465f81ce) (w 0xfe41fe8a1f0a82 0x83c01046658cfe 0xcac14782188043 0xa3e1768123048e))))) (q (q (q (q (w 0x199e11e8ee50471 0xc9c19682eb018d 0x10262fd840885d7 0x17ec54685c71c7d) (w 0xf7e0f083de8b8f 0x25321acc35910f5 0xe861538bd30742 0x8e2334c20f190d)) (q (w 0x83403782eb85d6 0xca43bf82368d0b 0x16b40fc8c268d1b 0x27ec14281be8d2b) (w 0x15745e286cf139a 0x73c2b841bf8d26 0xdac2eb8baf0bae 0xdd4103841a839f))) (q (q (w 0x4c01c441b8702 0x130c3fb4039801a 0x76411e44c39002 0x146104805104aa) (w 0x245a34fc20b1489 0x2a344008b3b03f2 0x147c00746ab8fee 0x14fc62c451f8a4a)) (q (w 0x76c148809a8a4b 0x30f40d483331516 0x185204dc53f0832 0x76e0d0862f057a) (w 0xecc5a5858b0d55 0x37c2148c8011676 0xe40f080a91572 0xf40f540398d4e)))) (q (q (q (w 0x182c0f740a984d6 0x381c00d41eb8a7e 0x14411b426b9c2e 0x1066039801a80a3) (w 0x9b411e458b80d6 0xbb42c5426984d2 0x162e0ec89bc84db 0x43e08780df13bd)) (q (w 0x1aae106812b0b99 0xe3e338838f0b15 0x8f20c2c1850875 0x11415e80510832) (w 0x19cc21f80e5168a 0x1664440405183c2 0x34009801a8833 0x17bc434400d802e))) (q (q (w 0xd6422085448027 0x15161f98a32802f 0x8f22c5c1f10c25 0x259a2f7c29b00b6) (w 0x184e19084210b56 0xc8e191877f0469 0x16611c80590ccd 0xb2e165807d0479)) (w 0x83c08e802105d5 0x10c561067a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,562985691576197149),(2,68723839262749),(3,421964425521710937570674693505602948218884),(6,163),(7,14631420108),(9,869278299288158232),(10,119860593524871),(11,567642165837541605569224058171043128639508),(12,3434459052926356048874098329712725972570243076),(13,9798992004),(15,10920940888539839766533),(16,74357461333504272507281448),(17,117658012811350),(20,4612163435725708501021),(21,37783101291044110716018729),(23,16980123831),(26,108312164221061),(27,73752924623204367513788549),(28,5192923329040936266926642786893864),(32,139104865665144),(33,2535581006945672002902241520820249),(34,9002853371271070253108),(35,1035913683047718933),(36,1396149973036736519),(38,262464748901864310168371920935),(40,72846229970236628315570216),(41,7047480478460130828312),(42,1031441972680376372),(43,136905640345640),(44,8486398590298805567528),(49,16913473660),(51,1085494519158644788),(53,84121834545192),(55,9195020328),(57,84121834528808),(59,9195003944),(60,548888),(62,9731907624),(63,10268778536),(64,16980123703),(69,262466260059102798556430442500),(70,130302598054029),(71,586846449257846766231025156228),(72,389300641935207681905832873525591345864708),(73,38365811920806453636391324482660539411576364630033),(75,14020088513050473668653),(76,8892371093253319286929),(77,8892402627247341166745),(78,9335137986465241940033),(79,131402243891334),(83,1153054009718079597),(84,5192923325414048123108663245578281),(85,4612194981814492127285),(87,136349978918936),(88,127008962437172),(89,111225344864159681416273961),(90,8855477608954727702660),(92,8707894651364148551732),(93,886432171443916293582604255255),(94,237502900961340),(95,981897982155620454),(97,2150190453584585946951140925186069),(99,96768164429864),(102,96719674027922826310524952),(103,31133566376633007601950745),(107,15237519568823499866150),(111,84122639949876),(112,86321663205428),(114,86321931657268),(115,84122639835188),(116,86321663090740),(117,1117015317564457080),(118,85772108734517),(119,702643465285042229),(120,130857387475110),(123,1396149973036507155),(126,1786065),(128,72544072541014339292790897),(129,1396163717401862163),(131,139104395829436),(133,2311093828806945619470829106257066924936480872837056544792),(134,117655865049152),(135,74357940782199408543555636),(137,122060220711062),(140,824242854582845526),(143,7748456757111532191891),(144,1108007568553533587),(146,824246153117728854),(147,32702359277124525600797663008257470864362171629608),(150,64987289895621940714078260),(151,7895918115861831000198),(152,8227810873355314585631),(166,77378373745325516384477342),(167,7748474770410060284051),(168,8080498149338322731155),(169,1441187619047546897),(170,140754468692183),(171,74960115971417532077940758),(172,216060880781411),(173,4612235486722340921369),(174,135254360342735),(176,37480722248659472879042604),(177,36876406930837838443765801),(179,118211393020066),(180,708130115659372115451963482134),(183,2150158270771006118226982751887364),(184,64986847011609844342243352),(185,1391626030229389320),(187,1139543212245565526),(190,63476884484065407467442492165276753940),(191,1080990919531618450),(193,1396151622304178198),(194,2292174755704676234238833057022001),(195,10551893428619366842385),(197,3726535069304258691113),(198,1121514518809403542),(200,33249260523575288963399721),(203,138554573168781),(208,1153054011597365424),(216,3468280653922062213140),(217,1040432131183337631),(218,9445872508951535780027),(219,4501514517374651056198),(220,1031427681042202664),(221,141303687602326),(222,131951194325124),(223,4259929638040117430992961071562445587168575532),(224,117658012532764),(231,37783433336941040000999469),(232,11843102459536431374361),(233,10773132750418941878276),(234,37783101291018821814181913),(235,138548733771828),(236,95118829191208),(237,633898146602645627224366620712),(238,113945870644100677341995061),(239,90718635196456),(240,125905154768936),(241,125905155432488),(242,95118292983860),(243,9335083923479846879284),(244,125905155432500),(245,132506655056079),(246,819742003801809029),(247,130857387671767),(256,47833118138397),(257,262474118076930293647676858374),(258,262474118076966323544475885574),(259,100617059360808),(260,96218475716648),(261,127005338427432),(262,100616522227752),(263,127005875298344),(264,127004801294376),(265,136353804386424),(267,596759038729724023150615117876),(268,1035923583015108649),(269,1035927981531652233),(270,519972228317351984283084773371408185507884),(271,4612194981816908365865),(272,17879086246386609427185646100147220160359495523217442211045380),(275,130870057143776410199203876),(279,36573843258872979710517265),(280,117659958976566),(281,762647537650246963435265237012),(282,792724804889280552),(283,96768164659240),(284,91270472073256),(285,14631354564),(286,96768030212136),(287,37783064393032572460245033),(288,1612350795918647366),(290,118211392823431),(291,118209782268051),(292,115154353777909426801123369),(293,139104931856438),(294,120410953269431),(295,13208422760010325221414),(296,1139543212379906212),(297,7261652348471514111895649307656295),(298,102266259734690),(299,11363464595622852960301),(301,945894397951652459648438296659),(302,72542301369822399038914584),(304,15532653963203970900038),(305,4169428086949677555753),(306,4612231011163213062175),(308,130303738839080),(309,1085493418707329170),(310,824257148368265256),(311,106115153993840),(312,933473892936810283072366239785),(313,8892371100946209382424),(314,1153060609405583580),(315,521333357602486625273169182695410842968113),(316,1052357243690878499665100554287),(318,86869740339225),(319,16107044928),(321,1441214007528054801),(322,13208337187768711503919),(323,8855477605105967595673),(325,4612231013362907389981),(327,74357424376948135702872105),(328,933473892936733721878029738015),(330,40878629220683116080474544848105685142),(331,13577312604388663361577),(332,115465624137407002751516710),(335,14610298719827592028177),(336,933444573017660715312148398109),(340,10267901980),(342,1441220604597739537),(346,89464680084040120937947153),(349,106114751782952),(350,132503030849576),(353,86321863573528),(354,37783101241484723471327252),(355,1085469776657268776),(356,1153054009516892333),(357,106113879121960),(358,132504104607784),(359,132503030603816),(360,1711473419906539573),(361,75260244465991380770398232),(362,8892362087703264919685),(363,136903896260806),(370,12282388532),(371,12550823988),(372,12013690932),(373,9076622334266440745000),(375,2398346975800010727444),(376,8892366597350139043893),(382,2040039),(384,995408780702490758),(385,103365100077108),(386,1098981675118133300),(387,1098981675118002228),(388,1098976176620339252),(389,9002857882567748780084),(390,1107989974219931700),(392,4169450606049742061616),(393,5192920845301511531941116196913302),(396,11437229051169969790983),(398,1108003717846917273),(399,130856313806990),(400,2072663),(401,472950223504239066627131375656),(402,136349978918999),(403,104465886920854),(407,210015110283326),(408,1080950232232017972),(409,999917328669024391),(410,210014103380027),(411,8782590399549848612117861386911766),(413,1878034033922203674),(414,1040455773166428295),(415,117657945710616),(416,22655394198536800139848255766213893227380730200104),(417,8449478085502699847732),(419,125359158329542),(420,567611759503734256304188129306130849841196),(421,1108003719927685270),(422,8523395679381877997679),(424,2398355985198288879636),(428,1387177408666705940),(429,4612231011161266888733),(436,6247244621162348395399592877989894),(439,118211191693447),(440,262462633392378466706752110620),(441,307041168527758110209454997532),(442,869298643609600052),(443,62643784182789220622223321142751936536),(444,309519165776233376428317048897),(445,103916399468596),(446,139100906020916),(448,106115557072948),(449,106115556941876),(450,139102583390224),(451,309521886228302928163606331430),(452,8892312537111576248453),(453,13245325257006199382081),(454,851275997957562420),(455,1139511322648936488),(456,139100905775156),(457,1139514621251829917),(458,136353803845657),(459,14362878073),(460,563016481123401788),(462,562985691509088278),(464,1000349247404609903721594560550),(465,8486502191232848289833),(467,1441187618040832017),(472,139102583791702),(475,36876406957862187805835326),(477,9076798001592829141151),(478,860288145685758111),(479,136349710483520),(481,4612100386980863844381),(483,3137823),(487,309519165886922851918119706653),(490,91270472212520),(491,139102583455768),(492,117658214146076),(493,7748189984737403504464144032432159),(494,4501428926437044469782),(495,1031424929914322984),(496,247610979993484076435887955972),(497,17614360255194815450199064448174727207),(498,93394131796240165501386805),(499,113945870644100677342052405),(500,118211191693459),(501,108864805740584),(502,1396198901773951029),(503,1040437629077045423),(507,1878069770264731677),(511,1031444175261311109),(512,125358017388676),(516,51343966918199321262849399550065999925),(517,562997786539687967),(519,1015895),(520,124807187431476),(523,139102583488540),(524,139103656787996),(525,74356059200793091890380840),(526,1139543212849668304),(527,13208377720165357707305),(528,139103657705574),(530,68177841610799),(534,132506655056008),(537,563016480854548509),(538,520010941839332878283232819386161406787628),(539,13208377720165559099433),(540,127008022667411),(541,15053020595190753755202),(543,1098968479300739124),(544,33853944789819433645621292),(545,2535581006945672002895643645640735),(546,13134644792563942072388),(547,9150584977888606601336),(548,126035128835757662777286697),(549,968374537145335961),(550,117657475661848),(552,309519165886922851918656495669),(556,1387177408398270493),(559,72846267160984342918185092),(560,8486529178192438960152),(561,8523364120095464931460),(562,104465886683271),(565,1135037413527888044),(566,76170222387180121214337084),(570,1098981673440272436),(571,13577312604388730724400),(572,9076766458802043297844),(573,136352394838044),(574,77380587593326032367927348),(577,138003139313814),(578,139104395829424),(579,69521425950584441463431209),(580,1080990369707925609),(582,77380587570808036982833302),(583,108202919607636519910367311),(584,999917328870596761),(585,4501473984978004402223),(590,277331515718263861816842534956),(593,981902929958592674),(595,9150553418602596302968),(596,112713230590085),(602,37783101291036414134525983),(608,208915598319645),(609,113945169672348716788785193),(610,139104932896983),(611,8377244297791732610989707831820338),(614,1035911484024463381),(620,2398355982999265607709),(621,1396198901975277621),(622,1085473624209555496),(623,1616852743728062486),(624,1085494518219137190),(625,33854018585813373099032620),(627,63473111530030778348448003184524640300),(628,14430101654),(631,1261023840260243464),(632,74357129229057803179778183),(635,4612194981814491930641),(639,14093870985746221768751),(640,126035018123768025208995866),(641,4464580475936642949149),(642,117658012532752),(643,7932987261437885997188),(644,562985691710455837),(645,140752254066895),(654,307041169708493860410606764060),(655,16980353230),(656,37480722248666069948809260),(657,1153060607525888052),(658,1153054010523705551),(661,9445872508949925167261),(668,136903559790678),(670,1607853794032132188),(674,13134590744420477059149),(675,136353804320784),(677,5760818392850275264668853774811167),(680,8458398706495535807934369781587988),(681,37783101119885884399198228),(682,4464607518425933602857),(683,4612194981814492168223),(687,7932991765036909256744),(689,15436906723),(692,767592648014341266775235551285),(695,609121813219240698730718732353),(697,115465993126336620609208367),(699,14094753692918695297071),(700,1099010815599329485),(702,129757741613220),(704,532350791068189452387303727135),(705,51509734935509093791522631834990166022),(709,738665108968112167),(712,968374535534575763),(713,108210888641608759284252750),(714,279805884750290101520522616863),(716,139103657238630),(718,8053940326),(719,1080969473349263401),(720,125357614342280),(721,1711436586065436741),(732,136896043286552),(734,544994385696464934),(736,15237519568823500128294),(737,130868618329269356340879401),(738,11437445232199360487465),(739,124828343059143513477013574),(742,968374536339898420),(748,1098981675117879348),(749,13429788193594314162220),(750,37480722248663321169739820),(753,1878069770399211546),(755,114362498097192),(756,11806425149670294986797),(758,2535563672459985595237813312790574),(759,90163242139657),(760,279807698323486957053413761044),(761,1720513060794449982),(762,72543961716418216553554025),(763,1135037413527748780),(766,9799016488),(767,9076766470898214682664),(772,13503521126143398363182),(776,131957436235982),(777,9335133491665801519209),(778,131407076245678),(780,623995533130296754882104238244),(781,1387207095883309085),(783,4638725161255366285845016373467896381522116639),(784,124829523799403360160645223),(787,72846267057383956348837929),(788,11806479192864413949969),(789,1040449723704746024),(790,11364000529476068024340),(792,1080990919531618510),(798,132506520756360),(800,124829523650764230888316990),(803,1720437184223666223),(804,933471773848556985929699876905),(805,122060220711091),(806,1396198901975277618),(808,118211392823449),(811,74357129229031411410845828),(812,61964717119177838510112915),(815,846760851511083048),(818,72543998754045743519252639),(819,8486322019207656554536),(820,1040457421293019176),(822,16712114228),(824,16980549684),(825,16443547700),(826,4612194960923100094484),(834,1107986123714519080),(835,74356280534688833165500468),(836,76171329727819428086292676),(838,609123627825693949460714111016),(839,262472003637517751443241058334),(842,4169428067157797150761),(843,15237573608719084118071),(846,16912449656),(847,9076883578784056729640),(849,74357940935341591244529842),(850,13909408043659810168880),(853,968374534258720808),(857,1612420614974136387),(858,1004371444501381182),(861,139102583701558),(870,7748182557097831983063236356874284),(875,16980582641),(877,136353804714048),(882,7181353014),(885,8523395679381877997718),(886,1396146123605008409),(887,1769950938648330244),(888,1787965337157812228),(889,544994935452770372),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(894,15385147558008749203476),(895,169882935853116),(896,3547423),(897,8523251546598998745140),(898,9076879075184429613254),(899,1107986123713929267),(900,127008023036037),(901,3481873),(902,1769972931565568044),(904,175926222905385),(907,3449113),(908,3514649),(909,3547417),(910,9445818463005751771311),(911,3318043),(912,3416349),(913,4612194981816908103728),(914,3514653),(915,3547421),(916,3383583),(919,132506654548103),(921,3252517),(922,911231467481445198121057140781),(923,1819512527936544812),(924,15089999660526313381934),(925,138554371768461),(926,131951663906846),(927,3449129),(928,130307430416582),(929,3547433),(930,75566940623003356736667826),(931,138548666663033),(932,1783483730447679532),(933,14020088513049668362285),(934,1819512527466643500),(935,1842030525603495980),(936,14942340130748496445506),(941,208915598639164),(944,115154169283443240294711316),(945,2924855),(947,1724926489730007071),(951,1896082519909613618),(953,210021687181374),(958,3547457),(959,105016045478050),(960,1099008066954502308),(961,139104395968717),(962,3252551),(964,309519165886922851918522531905),(965,3318105),(966,262472003526792244406432153644),(967,105563317526592),(968,37783101291024319976538160),(969,14610298737421724516418),(970,136349643374679),(971,1139535514053419196),(973,64987548150027427373047942),(975,3416405),(976,3449173),(978,7895909108658213396501),(979,175934544551967),(981,8523395679379461947524),(983,1026900988382969956),(985,4612194980714175078429),(988,20771641883031961537770422966644359228),(991,3416421),(992,3449189),(993,3481957),(994,1697917537020731414),(996,107599010140683813456879657),(998,3449191),(999,3481959),(1003,127008023117957),(1006,33854018585804027250196524),(1010,3481969),(1013,1860053722890649650),(1015,69822218280208476723134516),(1016,487302628465918862921509093492559708536876),(1017,1121499673590276148),(1018,1153060604707446836),(1022,3468280652822080643092),(1025,15053020597939398524959),(1026,881506399244266231986032812052),(1032,15790975927630359339028),(1034,563009331411771440),(1035,4612231016111485132841),(1042,10267885584),(1043,10267901968),(1045,126034354072493372836585513),(1050,131407076245681),(1051,544992733878943775),(1055,4464621029777121984574),(1061,37783433336941040001228877),(1064,115465624150917801633890374),(1067,14905446628856040898589),(1068,1134992872366907445),(1073,6247586343998958740120056403238932),(1078,633901773896662832674883518516),(1081,767554863178799545422083964932),(1084,131957436039345),(1089,9076766462650871070879),(1090,1711436586065338397),(1094,4612231010613457305641),(1095,4612194981816908087344),(1097,16913186940),(1101,15237519568273140015145),(1105,279807698323495988993156718633),(1110,563012082002829357),(1112,139104395772080),(1113,131955757547545),(1114,1035953266741813289),(1115,51177427936563469212387987541813526534),(1116,1116968032187777040),(1118,135254628819094),(1119,9150242661430939549736),(1120,8449455543861774262324),(1121,1117012568181407864),(1122,1108003719121903763),(1124,210021686665247),(1126,13288644689),(1127,1441214007528095761),(1128,13134545706772720951337),(1129,1396146124410314777),(1130,4612194980714980483113),(1131,34155880939179279103795225),(1132,114859759342613973703311405),(1133,7932964725840985636894),(1137,2535603290470878943056944557228052),(1141,132506520191109),(1146,7221260807318735326679160785797124),(1150,1121500773102043188),(1152,633901772900421572850433499272),(1153,1040435979809603750),(1154,1896090761347383316),(1155,2535576056092209226105308012036140),(1157,136905372770519),(1158,4612235513111626752041),(1159,563017027322028061),(1160,131951596871792),(1161,131951663906844),(1169,1720442135247331383),(1174,562985691106377757),(1179,93091014645392451370721300),(1184,9150409303414520447096),(1188,13154525320),(1189,16174841992),(1191,562985691240595485),(1192,14631354501),(1194,76473782561666368001384636),(1196,1116972980930379896),(1197,968387732627185817),(1198,37783101291024319976538153),(1202,11363649248705133256724),(1213,132506655056068),(1217,563000535318716469),(1218,139104396026032),(1220,4169256924874264649748),(1222,14094352912690812010558),(1227,8855473083358559150134),(1228,37783101282033065653624863),(1229,279807698323500494243930701892),(1232,3383607),(1233,3416445),(1234,7564052382712138514580),(1235,1720442135448969278),(1236,134698496884788),(1237,14094708639879320035353),(1238,1441187619047645213),(1240,75566055071188231870718099),(1241,3383679),(1242,3137917),(1244,562997786539450397),(1245,1040449725315604633),(1247,1139511321575858228),(1248,11363568183911840456729),(1249,34155954856766561615052848),(1251,103363288014900),(1252,141303955292224),(1256,2072825),(1257,1080964527896445060),(1258,1139514621251829812),(1259,136347495432222),(1260,1396146124611641369),(1261,3121473),(1262,140753663410396),(1263,74357940782199408342237236),(1265,3121461),(1266,111225640025578959729721392),(1267,10268180510),(1268,2548021),(1269,1026940575633997924),(1270,68309917077839400690581528),(1271,68311392817365298125914152),(1272,127008962699430),(1273,4612158951917961535541),(1274,614092010897345122198344368180),(1275,968378385771675798),(1276,127008023134358),(1278,139103590695117),(1279,140754468937974),(1280,11437274089915827871769),(1281,8892371093252312170560),(1282,210015110414398),(1283,13134550210374361489413),(1284,122060220317831),(1285,2535581008456939921856173227614254),(1286,1720443783441031223),(1287,11437445226701668032534),(1288,3083282823060543569872442968219672),(1289,562997786539589663),(1290,549499632041312304),(1291,563000535318773820),(1292,2629943),(1293,19647332235247981995261972),(1294,85771907293237),(1295,1080982120351064196),(1297,279807698323500495343442247728),(1298,7933036812580068540548),(1299,1107986125392363572),(1302,262470492037476332793191841836),(1303,124807187562548),(1307,2150098843603716459575852614696964),(1308,968383332164452484),(1309,2398355982999265452052),(1312,4464580473187998277652),(1315,1107989974219931795),(1316,37783101282029214879703069),(1318,1720437186975481918),(1319,13758939272),(1320,7932955736241568268447),(1321,3416373),(1323,16980582615),(1324,8855464059666629992472),(1325,1396146124611772457),(1326,136352327270425),(1327,1711436585125814331),(1328,563016481257619518),(1329,3137857),(1330,495447640419844144),(1331,4612194981816908103740),(1332,34155880939183128199897108),(1333,4612194981816908349520),(1334,74961333785319406343454750),(1335,3514709),(1336,126458199482470),(1337,117658012532800),(1338,563016480854868028),(1339,1445707161794961430),(1341,1139548161054597308),(1342,108210667240147478123126831),(1344,3449209),(1345,544992733879058492),(1347,4464621029774571585553),(1348,1711436586065240093),(1349,118210788843673),(1350,3383655),(1351,7464233777429549245094465548714012),(1353,11363685274753373151252),(1354,139104396099813),(1356,210013029646387),(1358,14020912673427523215380),(1360,32040039443471537736613919),(1361,8523395679379462021252),(1362,968361341596360756),(1363,16711606324),(1364,131407076188334),(1365,1085498366040219824),(1367,1153060608667254963),(1368,117660697165910),(1371,15237506058024618049606),(1373,4612194981814492184624),(1375,138546787024920),(1379,544992733879042103),(1380,1391681012522254396),(1381,37783433282875301464145940),(1383,292766964819337236),(1384,69823399128566813185818756),(1385,208915598770236),(1386,968378385771446324),(1387,1396151622304153638),(1389,68723839320093),(1390,125358687854692),(1391,2398346975800010866710),(1392,127006478434329),(1393,76473819180403598176731188),(1394,31434469665959508711882760),(1396,210014103412795),(1397,4169428067157797126191),(1398,4612194981816908365884),(1401,122060220211335),(1402,127008022716563),(1403,614066016483065345995786592276),(1404,125908041703560),(1406,2535581008456939921856172757729324),(1408,1441214007528112169),(1409,9076897063189559279668),(1410,4612077867331848757265),(1413,15503941847),(1414,210023566000190),(1416,89464680070542517336350758),(1417,210014103363639),(1419,208915598770268),(1420,1396151622304178214),(1421,140754200477925),(1422,8855464076159572877366),(1423,2398355985748044693524),(1424,9445868005351975846092),(1425,4612235516959917588540),(1426,968358592548855860),(1427,10330361342607443001361),(1429,8117414155484147056661),(1430,544992733879042079),(1431,85772107948053),(1432,140754199961652),(1433,131951932342296),(1434,72845824380583628097257536),(1435,1387144423317872665),(1436,1031422181739896884),(1437,3547447),(1438,106113072873496),(1440,3547445),(1441,9298194966416557285481),(1443,563000535318757407),(1444,1080995317578129614),(1445,113945095885355379990126633),(1446,1387137825643986969),(1447,1860038327513047062),(1448,1387144423049437213),(1449,93695551328666361425813529),(1450,135802303840308),(1451,37178527705277053681459238),(1452,1031424930250530868),(1454,563009331411722271),(1455,563000535318757431),(1456,604183050712062203909672083493),(1457,117660629598233),(1458,11437274089914821238809),(1459,4612100397425888780319),(1460,2535581008456939921833080328863748),(1461,1085494519158989007),(1462,229256563433501),(1463,1711498158918041660),(1465,14647012049144898576388),(1467,14020088513050473570349),(1468,11806425149670295044113),(1469,1441187618913329169),(1470,7084252354570109820981),(1471,864795044049289269),(1472,37783101313563761341874224),(1474,262470492332633250670230126598),(1475,131956026753228),(1477,4058752127206559244326),(1478,16712122420),(1479,127008761110663),(1480,563016481123401820),(1482,495441593105834006),(1484,702645114888167556),(1485,5608481308422950846488),(1486,4464580475937112907807),(1487,1720442135448969310),(1489,136905574195415),(1491,105565935476894),(1492,136905573982401),(1493,136903627644980),(1496,127008023134415),(1498,1080947480969256981),(1499,118210789040275),(1500,9150553435095270719608),(1501,93998041227164624691322918),(1502,7896071240446439505981),(1505,76473007564137370592018456),(1506,33551491928950896100589612),(1507,208915598376989),(1508,123615100138413450204356614),(1509,132506520756388),(1510,28412155085385092724588552),(1511,4612194981816907989030),(1512,2150190453584585897409895756611588),(1513,14905446628855839596585),(1514,4612194981816908087334),(1515,4612194984563271082013),(1516,563000535318519837),(1517,262470492037476332793527459884),(1518,262472003637517750343393886238),(1519,139098758209588),(1520,2535603289261842429467073706270749),(1522,125909249073204),(1523,7084410015748688412725),(1524,9445872508950931791924),(1525,16712122597),(1526,16711868468),(1527,2040049),(1528,274854728760860953956114251806),(1529,1121514518809600159),(1530,7748189985644614468088869446729758),(1532,11363464594522804396052),(1533,309521583996848027255427629122),(1534,9003042556540749947013),(1535,117660697436246),(1536,563016481458937918),(1537,140753663541424),(1539,2535603291982257610035363467460649),(1542,8892362086053997363333),(1543,1108016912255041711),(1544,1139532216189640866),(1545,9076667379610442629270),(1546,13208364209916567396390),(1547,1040435979809603759),(1548,1099010815733571789),(1549,8377402720568368475406257415856166),(1550,33249297426074484062199849),(1551,136353804419100),(1553,106115086336024),(1554,136905372655668),(1557,36876296250373396387782697),(1558,1720437186975457367),(1559,8486529194685113376822),(1560,1032478867289171909012273487901),(1562,117658012532766),(1564,1108005919286091926),(1567,68723839066141),(1568,9297978754048064987190),(1569,9298194926832661831741),(1570,207262304419888),(1572,96718677764131257546350633),(1573,13208765033582005379110),(1574,1720443782971244575),(1577,8855473066865884733464),(1581,1711436585126060123),(1582,11400641839687277518884),(1583,596749969571990184192217956412),(1585,89464348038150891925479460),(1586,2398355985748044693529),(1593,1441214007528095785),(1595,8486529200182671515712),(1598,1099008066954502340),(1601,1117018059497611305),(1602,8855473088856117289024),(1605,108202698242202934377373737),(1606,8855464081656862548032),(1607,74961333834901890245099640),(1608,132506655170775),(1609,886440029462144617835840471141),(1611,1396183508611162150),(1614,1153060609002946765),(1616,122060220391559),(1617,1711436584052072477),(1620,16711983287),(1622,1711436585461653564),(1623,1711436584052072507),(1624,1711436584052023325),(1625,1711436585461653596),(1626,9150553421901131186296),(1627,210014908588079),(1628,11363757328497979400217),(1629,1720545485649223727),(1630,127008492937426),(1631,262474421489161483201370275844),(1632,72845455270018329206046780),(1633,549499632041295927),(1635,113945095885355380191453225),(1637,1022632168259496368033604354070),(1639,13208337187768912715823),(1641,4612194981816908169281),(1642,13134568226422474448964),(1646,210013029621815),(1648,130857387729111),(1649,14020088513049668231213),(1650,175930249584699),(1652,108312969494662),(1654,122060220588179),(1655,89464348029139843910148101),(1658,138548733771804),(1659,118210788769887),(1661,118203875909655),(1662,210014103388219),(1666,11363649242107862130708),(1667,981902380337037398),(1668,9445602263833748308143),(1669,74961592138865116760277112),(1670,118211594346631),(1671,20771398479259925572409333558976823340),(1672,549490835948290108),(1673,9150553435095270621214),(1676,62870636590030026458628232),(1677,127008023117960),(1682,111225344864161882050388047),(1684,1616826354777866278),(1685,1724912745834553363),(1689,132504305737873),(1692,13909394532861196697679),(1693,114362967720069),(1696,127008492937366),(1698,125357614235780),(1699,36876296250373396186456102),(1701,13960265861),(1702,125358285881542),(1703,31132238211059700178690070),(1704,1711436585125765173),(1705,122060220588167),(1712,981897982155882520),(1713,11437274089915626545177),(1715,13208337187768711651407),(1718,14020088513050138124341),(1720,495449840583925815),(1721,16980582646),(1722,1720443784716410974),(1724,206716307120169),(1725,9335178535360469500124),(1726,16980582583),(1727,9445872513900143747292),(1729,1108003719927292057),(1741,140753663525040),(1742,77380144848955765042036929),(1744,13134590746619634556964),(1745,1400655222267109407),(1746,1396151622304153622),(1748,2040001),(1750,562985691240456221),(1753,1441187618577842207),(1755,111234310031324049505558573),(1756,1108018014988288207),(1757,139104395968732),(1759,544997684567384131),(1762,2398346975799809400854),(1765,130857387704535),(1769,1387144422915194909),(1771,999917328065290393),(1772,1139548160853319900),(1773,14130701413602044952646),(1784,1139543212245663908),(1787,14429708423),(1790,1387141674270367764),(1792,4464580474287509905430),(1793,11363487112521276694548),(1794,118211258417287),(1795,125908511039623),(1797,1441187618913443888),(1800,118211392774279),(1803,132506520330373),(1804,11363487112520941248532),(1805,11437445230550093045801),(1808,32038858784290777862602780),(1809,175926223011871),(1810,1720497661390233703),(1813,132507124990128),(1814,1720443784716410942),(1815,108203030288100962167349295),(1819,113945870734198511432958029),(1821,16711983319),(1822,309519165997544756919495245870),(1823,15237519568823499931710),(1825,3991983132392807325053001755931206494487461892),(1826,1441249191900184631),(1827,563016480854884414),(1829,175926222913567),(1830,999917327058518166),(1833,487302628465918862920328353238210046107652),(1837,11363433064927097757716),(1840,108202919607636518030991401),(1843,1157564204669861942),(1847,981897982156128310),(1851,1135037413527691436),(1862,105563384447004),(1863,10268180508),(1865,981897982155915292),(1871,112713230516357),(1875,1720442135448633391),(1876,14130701413602044723238),(1878,141303418421312),(1880,13577312604388730609711),(1881,106113072857112),(1882,9150409306713055330424),(1883,9076879075184429351078),(1884,1116978479696379925),(1888,126454105686046),(1891,1860053723897454654),(1898,14093875470100637081623),(1899,108207347042392490075799576),(1902,135805055565988),(1905,74356280534697629862477956),(1908,309517049787010571166598676524),(1910,702645113142878232),(1913,4058707070319363219473),(1915,1139547059999326328),(1916,14093821435703147896863),(1918,1720437186975219763),(1922,3800484172986658922516),(1930,1116976830026424440),(1937,136347495153688),(1938,1040457420286337199),(1943,3800484178484351377449),(1944,3800322043400073584669),(1947,423374103127711782),(1949,126454374121496),(1950,2150098845719558045365482201071620),(1951,13577871053491706396720),(1959,2398346975800010866708),(1961,100065826226206),(1962,2398324456702026686484),(1964,100065826308150),(1965,126454105686080),(1968,124825649627337669183201321),(1972,111225344864159680141066285),(1977,136349710483484),(1978,136349710483486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2152357c11d1c99 0xff423146b795c2 0x844209807f07d6 0x33b400d43eb93e2) (w 0x1b0603880690d73 0x13c2254c4e50951 0x23020dec1bd1472 0xb9c35144e58662)) (q (w 0x90e121821889e3 0x1faa272c38309c9 0xda2171c2e30976 0x20045a082db044e) (w 0xacc6d942278d06 0x12ee611891486d3 0x2172351c11d0619 0x134c17f46c38356))) (q (q (w 0x1b0e361893089a7 0x72c22484d31055 0xd842e1444986c2 0x221c1af8b9c89a7) (w 0x78c11e46c5914e 0x291c00d46c780ee 0xd845be46c9943e 0x109e20984268d9f)) (q (w 0x1b92056c0ad0295 0x52e2df85bb1246 0x3cf236ac1291091 0x296c1d285c30092) (w 0xb741a845c39676 0x1b5608e86d486a3 0x1f72056c0ad0311 0x3ec6e2418984f6)))) (q (q (q (w 0x1b661af82db04f7 0x25d22a1c543001d 0x136c32046df82fe 0xa3a26dc3a51342) (w 0x4633b82fd0022 0x1dd42e989b30439 0x294c54983da843b 0xd443ba87771366)) (q (w 0x229c1d58b5d1c46 0x1b861b08953176a 0x155c44c8043113d 0xeac533404386c2) (w 0x2fac021884910ba 0xd8437080ab0dca 0xd442e5821c8087 0x34c1d58b5d1c46))) (q (q (w 0x251c42f897d1142 0x135c34981930086 0x2fbc1b0867705fa 0x18c28785150346) (w 0x295c031421d94ae 0x2fac2b7887e8dc3 0x10c05588750252 0x14544408bef110e)) (q (w 0xbf426b86e10a32 0x21fa021c21d0cee 0x216428c888705a6 0x2fbc71d8a5700c6) (w 0x10e10e80430266 0x286c0e583f912e9 0x210c0ba82b108de 0x179425581a5069e))))) (q (q (q (q (w 0x22a446183ab0a56 0x34c0c981550a4a 0x6820bac6dd10ce 0x14ac2f2837f058e) (w 0x1b740aa85251186 0x5d60ba81a1801a 0xacc2d68a8f1df1 0x34145478a98843b)) (q (w 0x2edc0bf86df1906 0x249c10e897f0826 0x26cc52987e513b2 0x1dd43bb877b1342) (w 0x64c45483ab1c96 0x219c069816512ae 0x5d44c782b30d4e 0x8d210ec0430a1a))) (q (q (w 0x6c79281e317fa 0x19bc2b0833d1d6e 0x210a1bfc20f0cfe 0x299415b846f834a) (w 0x117431144ab8a5a 0x14dc3f2851d08a6 0x392c532877b09fa 0x261c0d28843056e)) (q (w 0x14761d5816512ae 0x3ac10583930f2d 0x7bc078823b1b96 0x17ec4bf84131616) (w 0x64c454851d0bf2 0x14340ba898f0d4e 0x876006821d0086 0x97c5e281ef12fd)))) (q (q (q (w 0x294c50282ff0bf2 0x14b43ba87771366 0xeac5ae8e2306a2 0x255c0c988a915ee) (w 0x143c1b0886701a6 0x10c10e89930a2a 0x2e9c5f3421d8346 0x14b42a08af684bf)) (q (w 0x219c065851d86be 0x1464444456f9112 0x1b7e021821d0c47 0x1e0c0aa8525001d) (w 0x14644c946fb8dba 0x15bc44486fb0e1f 0x1cae2868043043a 0x16b434a85c7124d))) (q (q (w 0x44c6a0840312fe 0x1dd4032813701e6 0x171e63987790e2e 0x171c396c19b1085) (w 0x32c2b7872b131e 0x874444835f10ce 0x191c51645c78086 0x14dc28b8dd3166e)) (q (w 0x22a41d587fd09fa 0x26cc4ab89870b8e 0x1ddc5298e5b0eea 0xd7c395898f18e6) (w 0x87444488670196 0x1b7c4c945c78086 0xfc01b89748c8f 0x25fc1fd80770482)))))) (q (q (q (q (q (w 0x70c2098a390946 0x1ddc5468a5305fe 0x66c42188cf0eea 0x22f4201864f0cc2) (w 0x4a4676811309d6 0x3b456789270cfe 0x222443380cb06be 0x25d201bc00d0ade)) (q (w 0x28b44bf896506fe 0x2cdc31f8ea7134e 0x294c676851718ca 0x249c27e85371366) (w 0x1b643fe87750eee 0xdc45483ab1c46 0x32c1af8957130e 0x8742b7888910ce))) (q (q (w 0x10c395898f0b8e 0x1362120c0430c8e 0x185449386350536 0x112c493437f93ee) (w 0x18bc14d859709b2 0x2abc246837f0c72 0x4740ab437f8bca 0x97c1bf815781e6)) (q (w 0x22a408383ab16fe 0x14fc2a080eb0a9a 0x22241e286fb0dba 0x71410786ae84bf) (w 0x269c17f874d12fe 0x26cc52987511d4e 0x1dd43bb863f0a6e 0x26b458f81b106a2)))) (q (q (q (w 0x261c0cc88a90756 0xd7c567892712ae 0x144428b81b1931e 0x143412f80d90a3a) (w 0x10c120821d1112 0x10c10e88890e1e 0x220478288748087 0x17ec1db41c590fe)) (q (w 0x9061b58bf8843b 0x34221b5cccf0099 0x1f9479f437f8576 0x2040178926876f) (w 0x112c31189928897 0x24ea27ec0431276 0x13f4021854d834e 0x165e29b8a2c89fb))) (q (q (w 0x11ea2e3c60315f9 0x36a427e46238a32 0x1abe6b980628c8f 0x349236cc6e109f9) (w 0x1144263868f0fbe 0x17ec26b82db03aa 0x172c2d2855d0d26 0x13ac22188da88a3)) (q (w 0x24c4228868b0c9e 0x19dc28785151c76 0xbf4499892b126a 0x35441b544439272) (w 0x172c0db8c151702 0x2ddc5f589310b4a 0x206c0ea89a30f9a 0x15046ba88971032))))) (q (q (q (q (w 0x1b6434984430a5a 0x215449989390bf6 0xbf40218647126a 0x21da1b5c4fd0cee) (w 0x156c51144438a32 0xcc2be857f0b92 0xff46a584310806 0x1f7c2018ab688a3)) (q (w 0x1a2431282d70ab6 0xff4228849501fa 0x172c2f842d78cd6 0x354c00d82d71262) (w 0x225c0ea891519da 0x16b40d2859f0326 0x1a9c17e89330bf6 0x215449c86e101a6))) (q (q (w 0x156c5b082fa83ab 0x8ec201858d0c86 0xfe45a087cd0cd6 0x3c410881b1262) (w 0x14fc29d8d75043e 0x110c06981d50a5a 0x24e42d685fb0dc2 0xdac32388551266)) (q (w 0x2fbc27e82fd0086 0x146474741d589fa 0x75427e8a5700c6 0x38bc3f840438086) (w 0x6c106832c83ab 0x2b246fe423b9772 0x32c0b98dfc85f7 0x56c23d417386da)))) (q (q (q (w 0x264c349886705b6 0x15041dd436b8896 0xfc11d43bb8cfe 0x20c09b859100b6) (w 0x5b40be83f10282 0x70c5a084d502d6 0xb64322872514de 0x2b2c38a88191026)) (q (w 0x2db4260815b1022 0x10c44480ed06da 0x19fc349886701a6 0x13a445e800e8107) (w 0x22a40d380828477 0x264c1b589270776 0x952041c93b0896 0x341c94255801a))) (q (q (w 0xe36006838c86d7 0x27521bac00d06e9 0x344364393801a 0x114600684a28887) (w 0x2b8a251c00d0f55 0x341de44fd801a 0x11f6006847c877b 0x195a0b3c00d02cd)) (q (w 0x34283455b801a 0x17c60068aa28a0f 0x1dfa1a1c00d0685 0x347714647801a) (w 0x19ae00686868caf 0x2892343c00d15a1 0x341894689801a 0x1b660068c108627))))))) (q (q (q (q (q (q (w 0x14236fc00d1471 0x343324051801a 0xc8e00683228ccb 0x106a163c00d058d) (w 0x34346441b801a 0x3600681bc8d1b 0x5f422d83e1026d 0x13540ce88a902da)) (q (w 0x191416f81c91682 0x13040ad8acb1026 0x206438a87b30d26 0x2044537872516da) (w 0x264c43380d306da 0x11ec4c780430896 0x5ce07d817282fb 0x5f649d817d0105))) (q (q (w 0x1dc11e8ce91295 0xb2418941bd8036 0xed429b80908593 0x2140448441093a) (w 0x9041ac86b1028e 0x268c394816b02da 0x1c54389872114a6 0x1a4c1b680cb026e)) (q (w 0x11644f48a0e810b 0x194042409181f6 0x6b411d884301e6 0x261c0218d9d0bc2) (w 0x12b4374861712ae 0x249c0b3867f0aca 0x22a4648897f0122 0x112c4c98083033a)))) (q (q (q (w 0x2160be88671276 0x24402d8d1b12fd 0x9c721409182e6 0x23442d4855d178a) (w 0x35345dc82c88197 0x32c4bf84130fae 0x1a4c35885d70baa 0x1ba44ab89870086)) (q (w 0x264c444836d095a 0x24449389750896 0x5b42a581450286 0x1f0c392881302d6) (w 0x1d743af8b41151a 0x25d40e58cb90eae 0x10c444836d010a 0x12b4041844b1326))) (q (q (w 0x5f449d819d1152 0x24ec0d3886701a6 0x219c1d28c648107 0xb6c041888906be) (w 0x2463498aca810b 0x10c42be84af0119 0x1dc1fe81e3007e 0x27f43308d0a807f)) (q (w 0x19fc5dc823b0ade 0x214493408d8106 0x3b401f808c8197 0x13541f98a2c807f) (w 0x294c3cf8ea712ca 0x14dc31f86451366 0x31943ba87770a62 0xeac71187fd06a2))))) (q (q (q (q (w 0xdc454408d81a6 0x255c4c38043011a 0x20c444835f10ce 0x32c01f8975131e) (w 0xa6c7aa8926806f 0x219c0698985007e 0xfe01b80831112 0x55424284511161)) (q (w 0x1b641a340cb8dba 0x6bc2a08dbb0287 0x12b401f80cb059e 0xde04183c5006e) (w 0xce4013845b0115 0x1c941e6816b02da 0x204415b82a50eee 0x22b449683c316da))) (q (q (w 0x264c1af8987131e 0xb6433f8882804f 0x56c493839b1152 0x260c01fca17168e) (w 0xdc4c9835f0d26 0x10c04188671112 0x392c0e185ee806f 0x1c643ba8b4d026e)) (q (w 0x1d943b589a114a6 0x249c16d8a0101f6 0xeda045c86701a6 0x10c42be877b092a) (w 0x1dc1fe81e307a2 0x33b4421801b056e 0x17ec25581a51aa6 0x59c5a48ce112fe)))) (q (q (q (w 0x64c45483ab0116 0x5ce0418037131e 0x2332045c08b0105 0x17ec2d286251926) (w 0x906209870882fb 0x2a343f2817d12fe 0xadc1e887750ef6 0x354c67688430036)) (q (w 0x83c078417d834a 0x17e42fd897f0826 0x25d4045817d0956 0x64c45483ab02e6) (w 0x22e4c780370106 0x22c01b85290341 0x3c60c988a88117 0x1d6c409877d1c46))) (q (q (w 0x22c0b9c99306c2 0xde0418043006e 0x5fc00c841f12fd 0x1354321859108b6) (w 0x2cdc17f8141004a 0x5ac0b689c11ba6 0x2a343908a530f3e 0x31cc49387750eee)) (q (w 0x3b401b8987010a 0x34c444898f06be 0x66021808310ce 0x263c00c88d712e9) (w 0x20c444803710ce 0x18540b389268033 0x10744bf828d1e62 0xdc04189851922)))))) (q (q (q (q (q (w 0x9600c84ad1112 0x3cc20985410dd5 0x60c4bf88a903e2 0x219c7978a011632) (w 0x36ea042c0370106 0x249c0b38ef70ade 0x24dc3ab89a1010a 0x219c069802512ea)) (q (w 0x640418889006e 0x1a4c014803e8033 0xd7c43389870086 0x644c980831112) (w 0x7d40b084d48033 0x16b406b825b052e 0x59c5a48ce112fe 0x276470c89270cfe))) (q (q (w 0x26cc529879f0fca 0x1ddc3bd89a1151a 0xeac72583510eea 0x10c35381931152) (w 0xacc00c886701a6 0x159401b8083131e 0x10c1628992804b 0xdc43380d30106)) (q (w 0x3a9c102403f931e 0x2c44116863f00be 0x294c39f89d91a0a 0x1ddc3bc89a11366) (w 0x234725835d0eea 0x62c45483ab0b2a 0x25d464181cb0326 0x263c159803f004a)))) (q (q (q (w 0x20c4ab89870086 0x6401b886701a6 0x20c2948174804b 0x640b98019004a) (w 0x341200cc0430106 0xffc431402585b6 0x1ddc4ba8a530bd6 0x193c33083d314d2)) (q (w 0xd7c28e8491016a 0x26ec007898f0566 0x19fc00c811d117a 0x10c06c802701b2) (w 0xde1df8018804f 0xfe1af80d9159d 0x270a02fc889006e 0x6c445483ab0a62))) (q (q (w 0x6a44218199056e 0xd7c00c898f0a3a 0xdc4bf80d9089e 0x19fc00c811d0476) (w 0x20c013862a8107 0x6401b805f124e 0x35400340279112 0x374a003c2db018a)) (q (w 0x204c5a08a170e0e 0x15fa01bc35f0eb6 0x193c330803503c6 0xccc1a58ced0036) (w 0x17e08e867f0a7e 0x26a041cef704bd 0x1d431340858c16 0x62045c63d1796))))) (q (q (q (q (w 0x20c013408d8356 0x222400c815709d2 0x252c1f883c28107 0x64013804300fe) (w 0x26e04189931112 0x24dc11d82f112e9 0x249c5a0867f0136 0x264c3ad80291026)) (q (w 0x24ec1af81570106 0x644c38043011a 0xa644480d9004e 0x10e439787d712b1) (w 0x6401384ad0052 0x127c20685e6804f 0x41407f86f08053 0x640d180268107))) (q (q (w 0x1d6c4ed8c488033 0x92013c3610756 0x2360e588e318ba 0x2f204dcae90099) (w 0x2f61d2836109a6 0x166444080471ea9 0xacc17e80bd1302 0x13044f18458818b)) (q (w 0x32cc263880681ab 0x3b634985a50aba 0xb6c0768e3b1261 0x35cc03182fd1266) (w 0x1882082cda90cee 0x201c4d1861f11b6 0x157465985cb039e 0x24545f589310b4a)))) (q (q (q (w 0x24cc49a8693020a 0xbf46b980631b52 0x13342a941058cee 0x25220abc3a50156) (w 0x2fac41d416180fa 0xfc40b0883d0f12 0x34c17c864509aa 0x1df437282fd119e)) (q (w 0x20343d088131682 0x35cc03183610eb6 0xb4c5f5885c82e7 0xd840ab817302eb) (w 0x135c0828d7300c6 0x6433b82fd0086 0x229c3278bf2820b 0x1ddc4928e230d16))) (q (q (w 0x1a4c5da86fd05f6 0x9fc6b9806306c2 0x6433b8043020a 0x18c4e489fe820b) (w 0x2320abc0190cee 0x2c6c4b685b30b96 0xbf449986e701a6 0x7140d38930811b)) (q (w 0xc3c17e80d51c76 0x19dc046802b01a6 0x38ec42e408d84fe 0x55c046885f0056) (w 0x41400c82fd0086 0x34c471402b84fe 0x25b40e585b30b96 0x72c2e588e2811b)))))))) (q (q (q (q (q (q (q (w 0xbf45d4893282af 0x247c654808c82fb 0x301c48e408d85fa 0xcb20c5ce3b163a) (w 0x394a0d0cc130486 0x2db40ad8acb0f96 0x69c43f415b86da 0x343400d801d02b6)) (q (w 0x55c4a18ba90c9e 0x1a4c06980110b5a 0x34c0ab415b8bf6 0x62c71d815b1262) (w 0x9fc04685ad0bf6 0x1b8434984d70dca 0x217429e87c8811b 0x21544298ca90026))) (q (q (w 0x9fc015808d10be 0x41400c82fd0086 0x25f406789728057 0x2354031408d90ca) (w 0x1a544b680cf9ae6 0x38ec1d2808d05fa 0x94a046c67705fa 0x17ec54689b31c4a)) (q (w 0x33e067891c81a7 0x34a0abca570031 0x227c2d688070736 0x9c4b6875b12ba) (w 0x18c46a83610d26 0x10c71d80cf02ae 0x414046867705fa 0x13ea013c02b0032)))) (q (q (q (w 0x10c20abc70d0f5a 0x150433284af0d82 0x388c5bd88a71082 0x18c1b086fd0eee) (w 0xd84048415b898a 0x25cc0e58a5700c6 0x9c4928bb502b6 0x414015808d0086)) (q (w 0xbcc3b040278032 0x32cc16985cb05ea 0x16e449885a501da 0x201a015c67704fe) (w 0x1a4c3ad83ab1d8e 0xbf4169896d113e 0xfb4492408d86c2 0x1b44296849109d6))) (q (q (w 0x204c4038b3b1366 0x229c349875b0756 0x360c0158361011a 0x38ec0d5813300ae) (w 0x15e33b868b0c9e 0x167c1d98195112d 0x17ec2d68191183a 0x35f448a409184fe)) (q (w 0x16e471d89310122 0x2460d580570266 0x38ec048802b1279 0x62015c1ab0266) (w 0x31402b40919c76 0x92c17e897d0056 0x25f44b688d51302 0x31602b802b05fa))))) (q (q (q (q (w 0xacc1e986210ee9 0x19dc06740ed8b5a 0x15c01580c50d2a 0x10c00c80270122) (w 0x3b41b086ae819f 0x15c33b80cf023a 0x9c04880c50056 0x221a067c0430032)) (q (w 0x35f40d18063006e 0x25cc7978925023a 0xac33b80c5019e 0x10c00c802700ae) (w 0x86c11e40278122 0x24dc423402b846e 0x2fbc0134037965e 0x8fc4c040198032))) (q (q (w 0x13d44b44027923e 0x266a02bc0190087 0x6da048c45708a6 0x31634984050a66) (w 0x274a02bc05710cd 0xee415d8c170d8e 0x83c2b08b8f1d6e 0x117404840cf8cfa)) (q (w 0x3b602089928123 0x4162b0820f0b35 0x1d2439b86071de5 0x17403086f10dee) (w 0xcb413682ea82b7 0xf0a0c5c67d041e 0x6ac02b41918a32 0x66410088a88363)))) (q (q (q (w 0x15c0d18889036f 0x6c449d801912d2 0xf2c5318a0480af 0x264c225893a8363) (w 0x21840d58934838b 0x18e4e880628397 0x8c42d41cf80ae 0x8162998e3c83c7)) (q (w 0x13d442a8b6713cd 0x36a449789150a32 0x86e1b680570032 0x24c4121c4f505a5) (w 0x646548da9125e 0x9fc10d836d00ae 0x19d448d421b839e 0x73c00c80230f4a))) (q (q (w 0x35448f424b8436 0x8047a9425385fa 0x13d412980ab10a6 0x86c0e780570496) (w 0x146437f8b508497 0x73c1b6824b124a 0xf3c4af424b8436 0x232129c96312c2)) (q (w 0x13d40ba85190332 0xdb417e801904a6 0x23602b8ca90cf2 0x13d4453819910c9) (w 0x92c04689670402 0x23610d81cf0032 0x211a10dc4f510bd 0x6443e81ab09ea)))))) (q (q (q (q (q (w 0x220405588868497 0x21fa129c87705fa 0x21d433c8beb0486 0x15c00c887d04a6) (w 0x92c43b81cf06c2 0x25aa046c08d110e 0x69c497424393a2 0x92e27a808d0032)) (q (w 0x69c129ce8f10a9 0x92e04681650496 0x143c6698bdd06f1 0x32a40b9895f0a2a) (w 0x2ac2ab891b0cf2 0x24fc4b1896110b6 0x15c17e80190046 0x8e0e7824b06c2))) (q (q (w 0x3cea0b9c1a310a5 0x2ac0b9425b85fa 0x68c0ba40ab84b6 0x13d41b080ab0cf2) (w 0x92c04680570046 0x64c44e4023839e 0x644b083610aae 0xbf412581cf011a)) (q (w 0x2da2055c4f500ae 0x32406d81b10212 0x2f433a83a515be 0x25e44b68ca9123e) (w 0x2354159836105fa 0x72465f8dda817b 0x190c16f878d0d9a 0x102417c8e1905fe)))) (q (q (q (w 0xea42fd85ad0d26 0xd841598791073e 0x4243c685e28213 0x16340a485d10f96) (w 0x1cdc203871f1146 0x386432182df116e 0xeac2fd85ad05f2 0xacc3c8839f0752)) (q (w 0xa5a084c3610812 0x1f946ba8c2d040a 0x526403880f1366 0x1d6c16884cf0211) (w 0x1e441d4839f0292 0xacc1b083c5017a 0x8c05581e300f2 0x59402b80190496))) (q (q (w 0x22ca011c1cf011a 0x8c59980230032 0x196c6f84019811a 0x2fbc00c40239afe) (w 0x124101401980ae 0x23612c8f6880af 0x2602055c67d0209 0x1adc49940bd8842)) (q (w 0x248c0408934820b 0x16fc2dd86e51316 0x5261d8892e8213 0x5d62c6804d0b1d) (w 0x21a20a4c14912d5 0x6a009c0130102 0x2b1c00c41c9867a 0xd7412b8e0a839f))))) (q (q (q (q (w 0x73e1b081ce8407 0x19fc09182ed1825 0x31f428f80a8840b 0x158412885df0cde) (w 0x20ea054c6dd16d6 0x92e41c883d19c2 0x2602128c02f12ed 0xd5c17c42578832)) (q (w 0x5bc347425985ba 0xe9402b8b1882df 0x96e07e8d1a80af 0x4a4089425f9616) (w 0xb165db817e84db 0x15a40f8852d1319 0x200459d83a51632 0x2942164c7f71366))) (q (q (w 0x13e400c42d1877a 0x7d4212829885a7 0x123a14cc5af0c0e 0x248c21a86d30c76) (w 0x2a7216cc3a50296 0x1fe44d188011682 0xb7e4a885f085bb 0x24c2179caf502fd)) (q (w 0x175466a41bf837e 0x16c414542f58b46 0x2aaa145c0190b96 0x2a845cf42fb859a) (w 0x2a344d98b770d66 0x1fe43fb8e371346 0x17ec2d58c010d06 0xbfe34980190c2e)))) (q (q (q (w 0x24ca162c4130589 0xc4e2d785b51406 0x2d043fc82dd002d 0x2f2c11d40179002) (w 0x70c42e81290cfe 0x644565856d10a6 0x2cbc776835b121e 0x67442a8693108e)) (q (w 0xb760c9801905a6 0x214c1378b4710a9 0x644238eed121e 0xcce16988490d26) (w 0x17f45db89f310a5 0x217c3dc8413085a 0x21241d5886100f2 0xb4c00c886505ba))) (q (q (w 0xce42d38b2c8673 0x6443282dd1092 0x2a7424e433985a6 0x133c29b8a531346) (w 0x34443bb845d0a1e 0x1a4c7118b23168e 0x1e419c833d8756 0xb4c43282dd1092)) (q (w 0xd2e0d388548673 0x219416e83330672 0x3acc42a433385a6 0xb4c199836106da) (w 0x214a199c2d310b6 0x1bec7a7851f02ce 0xa6c0c98541165e 0x3a19cc2d30196))))))) (q (q (q (q (q (q (w 0x14a41b58525020e 0x6ba1a8c6dd02aa 0xd44423835f0672 0x32c42a82bd059e) (w 0xccc16988690026 0xb3e169885b10ca 0x217442982c518a5 0x6414580d506b6)) (q (w 0x2842199c2d30c2e 0x44c209819b18a6 0xb4c30b80190252 0xbcc52c43398a82) (w 0xce442a42f398a6 0x1fe44298b6d0026 0x2cbc17986831482 0xb4c42386170032))) (q (q (w 0xbce16982cf10b6 0xdb41af801310a9 0xbce169884705e6 0x215442f80cf10a5) (w 0xccc17f80d510ba 0xb3c30b88610516 0x216c1798849108e 0x15844f640cf85a6)) (q (w 0x16ac52c835f05de 0x4c42a850318a6 0xb3c30b8019019e 0x2cbc1798849108e) (w 0x19fc11d40cf85a6 0x104c16f40d58252 0x33a145c5411616 0x296470042df8326)))) (q (q (q (w 0x214c07986310766 0x12fc5db89f91762 0x104c07e8d1b0bfa 0xb3c30b80191616) (w 0xb4c42d82df1092 0x6941d3882285df 0x17a471f80d7009a 0x1df44d983ab15d2)) (q (w 0x4c40087f710aa 0x17ec17f85810d06 0x2184177885f18a6 0xb3c30b801910b6) (w 0xb4c16f8849019e 0xb3e2798018819f 0x2d0422440cf819e 0x16d434188010ff2))) (q (q (w 0x16bc59642df8032 0x324416e885f1092 0x33c1b082df10ba 0x54a16ec01905a6) (w 0x212441182ef8756 0x2d0401b8193034a 0xde34188010efa 0x6416980cf0b6a)) (q (w 0xcce0b3883485e7 0x21740548985083a 0x215416e886905e6 0xb4c432826f095a) (w 0x33a054c019019e 0x212216ec019102e 0xb1442f80d305fe 0x1a4c02982dd10ba))))) (q (q (q (q (w 0x1a0c3fb861710c2 0x6416980cf0b6e 0x33c2db803685e7 0xbcc00988550032) (w 0x177201bc2d30152 0x1b5422a83ab0bd2 0x188414b80b315d2 0xb1442f85fb0532)) (q (w 0x2154159803710ba 0x26cc3f282f30026 0x1fdc3ff877d151a 0x185c2db86831002) (w 0x6416980cf0152 0x2cbc164834a806f 0x2d0442f80250826 0x16d434188010986))) (q (q (w 0x64067886110ba 0xecc59e40a985a6 0x2cec2e28e1b10aa 0x217c2d786831002) (w 0xb4c06780a91922 0x170c42a40a98032 0x9400980c901b6 0xb4c430807905ba)) (q (w 0x16dc34188011682 0x572012c019019e 0x19ec318817f097e 0x283c67d8e608167) (w 0x2cc42f85fb1136 0x2cec546802510ba 0x16dc34188010fee 0xdc42980a910ca)))) (q (q (q (w 0xcfc1698019019e 0x252a012c2d30032 0xbac4b38119007a 0x83c03f862b07aa) (w 0x64201bc0250cfa 0x252c4f7888107e2 0x158c0d181ab00fe 0xc3c012803712fa)) (q (w 0x62c70b81188153 0x9433e802112ce 0x22f4178800e8043 0x25f408e805f0cfe) (w 0x94054802112c2 0x8ec2f281da8043 0x19fc0b386dd095a 0x2f44c0897d023a))) (q (q (w 0x860108025006e 0x94244862b12bd 0xde00c85b10c2e 0x122c03f8879018d) (w 0x9410780ab0cd2 0x8ec07e8af880bf 0x47433f807f117a 0x185c01b805f12c2)) (q (w 0x2b4a010c0250042 0x15ac264876f101a 0xde17b82f90ace 0x1a4c1b083a507ca) (w 0x257c48d810d05b6 0x9403f842d0032 0x2740a440a98042 0x2a421680ab92d6)))))) (q (q (q (q (q (w 0x3512054c02500fe 0x259c2098b0b12a2 0x2a6012807f0152 0x1a4c1f28361006d) (w 0xde1d2801905b6 0x3641af829b1e9d 0xdc5a182570196 0x25f448f81ab1266)) (q (w 0x64054896112da 0x70201bc021004a 0x246c0558693121e 0x8401283eb12ce) (w 0xc044d840a9806e 0x260414d80ca817b 0x11c1af81911e9e 0x14ec32980bd1102))) (q (q (w 0x44400783f10476 0x18f44a5842f1266 0x6ac703826b0052 0x247c012807f095a) (w 0xdc054896112fa 0x1fc12f40378042 0x16c4012895f008f 0x2c4c02b40a98032)) (q (w 0x26844d982a50c3a 0xd7c3ab89891e9e 0x70402bcb5101b2 0x844b1891b021a) (w 0xfac01b80250032 0x2a601280370152 0x25e402b81a31101 0xdc0128021123e)))) (q (q (q (w 0x6ac64240218152 0xdc30b80a90042 0x2272010c0250032 0x77434140378a06) (w 0xeac44e40579236 0x640c581150f72 0x258c012813300f2 0x6402b836112c2)) (q (w 0x434012813300f2 0x9400c89670156 0x1fc21640578042 0x140c0038e028153) (w 0x2d04012813300f2 0x2cec1d2804905b6 0x1e00c86831002 0x41c242834f1c89))) (q (q (w 0x32605480248093 0xc9c1cd89ad1225 0x33e012820f023a 0x3cc45e807f04b5) (w 0x2cec06789250306 0x9434188010efa 0x24e2067c0190cf6 0x8406480cf0356)) (q (w 0x2282064c057004a 0xe6c1d5832b063a 0x2a0a067c67f023a 0x33c1f3825706be) (w 0x1a0c012813300f2 0x1c12b40cf8032 0x84067891f039e 0x32406dcf5b019f))))) (q (q (q (q (w 0x43202bc057004a 0x6434985cb1ada 0x45430d832c8193 0x20045a08503113a) (w 0x70401280190d06 0x3240a4867d041e 0x257c34187f91346 0x70208ac0250032)) (q (w 0x52408a891b000e 0x1a0c3fc89a30192 0x25844af8019004a 0x33a064c0570042) (w 0x33e0648025008e 0x32606480470049 0x24cc08ac1ab0049 0x62064c0cf0192))) (q (q (w 0x68c01240cf821a 0x84003887d02ff 0x185c4b0805f1236 0x8606780c900ae) (w 0x9401083eb0191 0x86012802101b6 0x15e2c2801909e6 0xd8402fcb2d0031)) (q (w 0x227428c8b468193 0xd840d1819907b2 0x43401282cf0032 0xf62067c2cf0032) (w 0x68c3098199006e 0x6402b8025013a 0x4340678893059e 0x9201bc019059e)))) (q (q (q (w 0x3274749409d99ea 0x5fc36286dd02aa 0x13a416c85f9013a 0x1df410180071366) (w 0x2a3416d82791682 0x60c0bd80f30ffe 0x1fdc26d88011676 0x135c01080190d06)) (q (w 0x135c00382a9006e 0x21d2003c025006e 0x6401285030346 0x1e00380251ea6) (w 0x10c459a846703b5 0x33e03f84ad0052 0x160449c8ead02aa 0x135c0108025127a))) (q (q (w 0x36e00c8057006e 0x225c0c1c1990049 0x1e003891501b6 0x94064835b0551) (w 0x2db474740db8032 0x1fe4003802501b6 0x179a003c0190d06 0x12b431e815508a2)) (q (w 0x221c43f80db8dba 0x169c03f809d02fe 0x6400380210b56 0xfc012803709ae) (w 0x2761548024807f 0xa47378e6702a9 0x265c2d5807f0c7a 0xfc48f8929185e))))))))) (q (q (q (q (q (q (q (q (w 0xdc02b80250032 0x1fc06d403f800e 0xfc49e8c77190a 0x6401b8057004a) (w 0x1e419e403f800e 0x169c1b080db8266 0x135c00c80210b56 0x2720c5c025006e)) (q (w 0x1c0c58693121e 0x2f443a409d807e 0xfc427581910ca6 0x252c29d81110bce) (w 0x12f41358e07095a 0x1fc31e80291cde 0x9404e8c2f132e 0x1c00c8057006e))) (q (q (w 0x243c7464007807e 0xfc3498007122a 0x157a003c115004a 0x37407181710dbe) (w 0x1fc09f830f0266 0x41c443403f823a 0x20dc59682b7069e 0x21dc44588250476)) (q (w 0xfc08e867f0032 0x2760128037000e 0x33a05ec5030031 0x3aa452640cf8dba) (w 0x91c1cd840303e2 0x4cc0b886c9176e 0x1fc09f8a1d061e 0x842fd867f023a)))) (q (q (q (w 0x135c0128007007e 0xd421840e3806e 0x3f403f80e3006b 0x47449c867f117a) (w 0x38e0038037004a 0x14b467680350ab5 0x22f406780fd01c6 0x15c04e80bd127a)) (q (w 0x47403f813f143a 0x94003803f0cfe 0xbc40df4035806e 0x24e40a38145010e) (w 0x26cc310816b02da 0x20cc2278727151a 0x6a411d8813100e 0x17c43b85191512))) (q (q (w 0x1e401a86930d9e 0xc3c37280570266 0x1fc09f80c10cfe 0x1c01f8021023a) (w 0xd601b84d7004a 0x20041958b410c59 0xd7c54186830736 0x30401a82a913ce)) (q (w 0x19fc00c807f027e 0xdc0128007023a 0xcac10383c0806b 0xbb425f8247029e) (w 0x153c676403f8cfe 0x119c24487af0c5e 0x81c55483f90076 0xbac09f8a4f0862))))) (q (q (q (q (w 0x1fc11d868501fa 0x9408e88bd00ae 0x842d380070cfe 0xd400c803709ae) (w 0x54c4124007822a 0x1df401280bd0756 0x6400386831002 0x1c11780188043)) (q (w 0x844358827006b 0x860c1817f004a 0x160c34d83571861 0xc6418b822701fe) (w 0x4cc03c82db0766 0x200459d87f9004a 0xde00c80070d06 0x5fc43b84330031))) (q (q (w 0x153c48040578042 0x17e07e8d531a1a 0x22f4708801500da 0x15c49e811d0cfe) (w 0x24c200ac0250042 0x24e42ed8233100a 0x1d3c3e9880310a2 0x104c49982990dea)) (q (w 0x1e41fd8e9f0806 0x2a343fc87bf0266 0x396c12c87f71366 0x1c34188011682) (w 0x15c49e84e90a3e 0x47433f823b089e 0x5fc43b8037122a 0x9401089350032)))) (q (q (q (w 0x24e46ec8930810f 0x57c42885510d42 0x24cc201852d0a9e 0x118c5db8ced0b22) (w 0x13a428f80870036 0x1fdc4d98a8d0ff2 0x19fc45e80070d06 0x5406c8025023a)) (q (w 0xdc48a8057127a 0x640bf8877112e 0xa3a02bc021126a 0x9403a801b0872) (w 0x5402b867f000e 0x21dc44b8037122a 0x56010893502fe 0x15e00a817f1439))) (q (q (w 0x21c0778463051d 0xdc48a867f000e 0x24d40bf8877112e 0x5402b80c10042) (w 0x9400a813d004a 0x9200ac0250332 0x68c50e402180da 0x9408d8021027e)) (q (w 0x16bc2db8026806f 0x25f2013c0070032 0x9412088b504d6 0x1c00c85af0b6e) (w 0x9409f81110036 0x106202bc015006e 0x9c1d582b109b2 0x10e4450891f107a)))))) (q (q (q (q (q (w 0x9403d80750036 0xdc00380190b5e 0x6a02bc01500ae 0x15a036c0750872) (w 0x118a02bc0250332 0xeac51d40758482 0x247c01385991102 0x1c00c85af1142)) (q (w 0x1b60368074804f 0x5401b8025004e 0x940cc80570182 0x860108e04804f) (w 0x1b445a808b12f9 0x16bc2db823b0042 0x47433f80070032 0x860138015004a))) (q (q (w 0x542db83131271 0x6ac0108019000e 0x1cbc0364015804a 0x9405589668043) (w 0x9e00c84f3002a 0x105a01bc3a51601 0x15e00a896b02fe 0x92036c2b3106d)) (q (w 0xd400a83850352 0x644b5810d00ae 0x133c00b4035802a 0x20043be857705be) (w 0x26cc1b08a750a2a 0xd400386830fee 0x640128bff125e 0x1a9471e4017802a)))) (q (q (q (w 0x2fd41cf80170566 0x1df44d985770192 0x143c28a88010fee 0xd842368a750d06) (w 0x4cc03c8bff125e 0x258c00c8007004a 0x13cc01a86a7002a 0x16dc01340178032)) (q (w 0x9e0038019002e 0x8c411f84f30219 0x16bc2db8015004e 0xd600c8007002e) (w 0x1b6c1b085b501b5 0x16dc013868104de 0x6400a8025006a 0x341a02bc017000e))) (q (q (w 0x47c0a8864f1832 0x46433e8db901ba 0x16dc4b38e170036 0x29c401a8561171e) (w 0x1c00c85af004a 0x5402b889d002e 0x18a4699854680af 0x2db40c8877707e2)) (q (w 0x9c4b3805707b2 0xd4012826f0db6 0x5400380170b6e 0x6427980190d02) (w 0x5400b85b515ba 0x9c2003c019000e 0x1c27840158a5a 0x1f140798640802f))))) (q (q (q (q (w 0x662fd83a50fee 0x8a012c2bb04a9 0x8e00381e10dba 0x9e003837d0369) (w 0xd6003805510b5 0x30aa02aca2f0af5 0x268460d40578bf6 0x1ee6d18b6480eb)) (q (w 0x1c4467284e71419 0x191c23240878d26 0x22e10682370472 0x227204ec9a11995) (w 0xe6c1d588fd024a 0x1c17e89611576 0x6c0398666817b 0x1a0c00a8e4680e7))) (q (q (w 0x318a00ac3a50b5e 0xe9432440c18b5e 0x1b7c08d84ec8193 0x1b7c21740cf8036) (w 0x15e2d6805681b3 0x15c0fc85ad16ad 0x1b2c18a40db8bf6 0x216a06ec63f049e)) (q (w 0x9a402a40e394e6 0x78411e867304ce 0xb9c11e8025000e 0xe0c272830500de) (w 0x9600381e10ce6 0x6c65082450a85 0x1c339857917ca 0x3be33084ea80ab)))) (q (q (q (w 0x1a603480710035 0x8c28f84a10071 0xc22011c0070dba 0x1c0f24039800e) (w 0x47e0038306822b 0xc2a092c0070701 0x1c181414f800e 0x37e00380de82a3)) (q (w 0xba2073c00701cd 0x1c0e9416d800e 0x5fe003866c82e3 0x19ca0c1c0070ce1) (w 0x1c172418b800e 0x6d6003837a8323 0xe420dfc00703d1 0x1c4d441c1800e))) (q (q (w 0x74e00389be839f 0x2e320eec0070719 0x1c3f941e5800e 0x80e003837483d3) (w 0x1fd2113c007138d 0x1c1c9422f800e 0x8e600389f48467 0x28ba11ec007144d)) (q (w 0x1c536423f800e 0x9660038aa4848b 0x2b5212dc0070619 0x1c2214267800e) (w 0x9c6003837284d3 0x2c9213cc0070bb1 0x1c59c428f800e 0xa9600385228533))))))) (q (q (q (q (q (q (w 0x2d62154c00716a9 0x1c27e42bb800e 0xb260038b02858b 0xdc2167c0071735) (w 0x1c5e142d3800e 0xb6e0038bde85b3 0x2fa216ec00717c9 0x1c23e42df800e)) (q (w 0xb9e0038b3085cb 0x2fb2174c0070e05 0x1c71042ed800e 0xbce0038baa85e3) (w 0x277a17bc0070685 0x1c05c42f9800e 0xbfe00388f48173 0x2c20f3c00703cd))) (q (q (w 0x1c10b40b1800e 0xc0600385cc842f 0x19aa0ebc00703ad 0x1c3f74303800e) (w 0xc1e0038aa6860b 0x19a184c007157d 0x1c0704067800e 0x39600380e481c3)) (q (w 0xcc2185c0070705 0x1c074430d800e 0x4b6003812c81d3 0x3092022c0070089) (w 0x1c0f04313800e 0x976003825c83c3 0x104218ac00708e9 0x1c0ef4317800e)))) (q (q (q (w 0x76600381d883bf 0x10fa18cc00708f1 0x1c028431d800e 0x6e600381b880a3) (w 0x197a193c00707bd 0x1c0874331800e 0xce6003838e821f 0x106a19ec0070d55)) (q (w 0x1c351433f800e 0xc747038072800f 0x2194039c1e10316 0xc242c280350046) (w 0x79c12a4343881e 0x9c146816d01be 0x79e4c28a9504d6 0x324341434b8dba))) (q (q (w 0xd2c05543518b5e 0x219a1abc309081e 0x4c485885506a2 0xd0c184835707ae) (w 0xd4452b898e86af 0xd5c4b380811272 0xd0e20783090686 0x307c36d84f3036d)) (q (w 0x1445f78073006a 0x61a1abc5850356 0x200c38f8095015a 0xe9c39c874d1dd2) (w 0x143c28a836506aa 0x1b7c037842e812b 0x59407482cf01c2 0x5b402a812c815b))))) (q (q (q (q (w 0xd3c66040558cc6 0x1141638055029e 0x7842568bcb015a 0xd9c5af40ad8316) (w 0xe9405688471dda 0x300a056c34306ae 0xb3411b802b0526 0x2b442a802b8dd2)) (q (w 0x2b61ab81e10b0a 0x216c2798bef10cd 0x2b61ab80ad030f 0x18cc21785f91895) (w 0x304114829b00b6 0x17241a7814f0386 0x21dc28c8b910d5a 0x2a341a886930346))) (q (q (w 0x1fe43fb87431346 0x7e42d786831002 0x37c0b684ad0356 0x1600288888183) (w 0x30449d816d8346 0xc4c0d5818b04d6 0x16bc09882908183 0x168c00f84d48263)) (q (w 0x3ba43a483db0de2 0x1914170804b0216 0x2b5c18d88d905c6 0x1e7c4d189b30b12) (w 0x18143be8b3b0e86 0x1fe43fb8cc70c0e 0x1a4c1d285551002 0x16f427986db0d06)))) (q (q (q (w 0x7e0fc86810b5e 0xc6a025c7671899 0x201c59d89b31daa 0x14641b3875b1026) (w 0xe945f781a3183e 0x1d2085c1e303f2 0x7c085407583f2 0x2b406080010356)) (q (w 0x2fbc36d410b8686 0xd0c0d580c10216 0x4c459e40c1815a 0x242c43385af0d06) (w 0x242c433835110aa 0x61c05680c10686 0x161403940ad8182 0xaa430c8edc8183))) (q (q (w 0x7840c581e50caa 0x13cc06080348217 0xd0c353810b131e 0x7a060c0ad10ca) (w 0x21940d5893906a2 0x259c025873c803f 0x7c4c783a51c76 0x6ac49c80c103f2)) (q (w 0x41a180ad10ca 0x12e1a58308803f 0x19c10b860d04a9 0x2b4025885e815b) (w 0x177c36e8177004e 0x9aa025c309081e 0x3060c581e1063a 0x29841aa836509c5)))))) (q (q (q (q (q (w 0xa0bbc7b91c8e 0x32440d188811886 0x6fc16a40038d4e 0x45c2a08c390be2) (w 0x12a08bc67b16d6 0x24ca001c01f0006 0x6ac00f80031922 0x3dca001c4f3006a)) (q (w 0x24ec08b88a91b5a 0x45e0d5890b12fe 0x2fbc02881b7183d 0x1f640ac869680a3) (w 0x281429986090312 0xa9c40389b3065e 0xd9c4a7875b053a 0x1440d18c1f0a32))) (q (q (w 0x78c25b8565074a 0x2fbc00f804b022e 0xc5f7893b0006 0x9cc43340038356) (w 0x7c001885f05fa 0x3c34889548007 0x62c296853b0da2 0x20c439404b8a3e)) (q (w 0x13cc059896680a3 0xc4be82fd131e 0x28645a94003803e 0xf2a00fc3a51c46) (w 0x20843be8b3b0742 0x10ec39c801f17ea 0x7e430386050ea2 0x7e28a850f074a)))) (q (q (q (w 0x264c041c4f90005 0x252011c90b0046 0xab41e683db078e 0x7fc5e440958a2a) (w 0x3dc3768803026e 0x1de44d08b4f0e2e 0x3ec1ce80950eea 0x145426781931152)) (q (w 0x45e0b28987074a 0x3a407088bf01b1 0xb1c1a78c5e81b3 0x15406c8045029e) (w 0x4cc0c584ad1796 0xe94485869303c2 0x14001802309f2 0x8c485800309f2))) (q (q (w 0x178400b80be8047 0x19ec34f878104aa 0x25fc2b0806716d6 0x1d1a00bc1e10316) (w 0x4cc2aa85f9152a 0x8bc1468254808b 0x1b740138a95130a 0x11648580451326)) (q (w 0x2b202ac0e90035 0x264c2ef86dd004e 0x242c02284f912fe 0x353c158846e808b) (w 0x242c07883a501f6 0x8c0228083000a 0x25fa011c0031216 0x242c04180231922))))) (q (q (q (q (w 0x20c5f780428047 0xaa011c0030046 0x20c49d80170b0a 0x5e485802303c2) (w 0x1b4418d8cfb1695 0x2cec0fc80dd1366 0xae3fb8a8d1002 0x1164558081112d)) (q (w 0x19e59381ad1085 0x1dac38c81a71d72 0x22a40fc80fb0dda 0x4cc648819d12fe) (w 0x24ec00180171216 0x5e48580830046 0x2d8c27c8da90085 0x5e0018023002e))) (q (q (w 0x8e49982fd0db5 0x5c0418e3b131d 0xe00180171166 0xc42980c11249) (w 0x22541778830802f 0x1df44298193033e 0x247c2d786831002 0x242c49380171922)) (q (w 0x79a041c003124a 0x2b600189251cce 0x2b41848c41178d 0x1fe44d1808310ea) (w 0x324448f85af0d06 0x214c492890b124e 0x249c27c8003002e 0x5e00189251216)))) (q (q (q (w 0x5c041c4f90975 0xc492890b124e 0x8c45f78926802f 0xe0018925002e) (w 0x314c00bc0190d05 0x185c16c807310be 0x2cc18480810006 0x219a056c0030c2e)) (q (w 0x2b40598073098a 0x2b600186170612 0x3205fc3a51801 0x195433083fd0242) (w 0x21242bd857d0a82 0x29845fd83b30b92 0xc30b80010316 0x8fc2bd400d90c2))) (q (q (w 0x32060c5c9069e 0x2b40f0861718a6 0xc039885f0bf6 0x3471d8866801b) (w 0xc30b80b300e6 0x232056c4f9001b 0x2bac21a87690fca 0x18fc29b8d6304f6)) (q (w 0x137c1d289a7149a 0x190206ec5fb01f6 0x3a61d289a10c9a 0x20449d82830e59) (w 0xfc475c84d481e3 0x5840d282710a2e 0x36cc42182af030a 0x26843cf87750506)))))))) (q (q (q (q (q (w 0x358c13d8aeb0eca 0x293431f86990a6e 0x261c0998b13134e 0x17ec07d8b95074a) (w 0x5664c980811276 0x36cc5b288b90b15 0x20843be8b3b0506 0x264c040893b02b2)) (q (w 0x125c24080a282b3 0x22424c80a48147 0xadc09a80a30d1e 0x1a646d2819b1086) (w 0x1c2c4d38a4d0c7e 0x1dd43bd89a11366 0x22a40c980f11112 0x20449d83a502b2))) (q (q (w 0x2264c384d71326 0x1df40d282831085 0xe944d380051042 0x108c76e40a38d26) (w 0x17f465a81210226 0x22a46fb866700ee 0x38b46ba83b30a5a 0x25fc00081e10112)) (q (w 0x2b471d8003001a 0x1ab406086a8814b 0x146405288191346 0x28c49d80251112) (w 0x2b44bf80890d26 0xc30b80010316 0x2cc0068e3b03c2 0x1b2006c0030c2e)))) (q (q (q (w 0xac34140258b6e 0x16dc1d980251266 0xc24040800d0006 0x54c0cd824a8113) (w 0x2004328877d0c22 0xd44341885f1142 0x135c30b8565074a 0x22400680030b6e)) (q (w 0x100c7b087f68147 0x1142fd8a8b0d06 0x22405188551266 0x20400680030b6e) (w 0x2602044c4f90612 0xc06d897f098a 0x2d4a051c089001a 0x2960fc83b31776))) (q (q (w 0x351c31f8d29049d 0x204262893a815b 0x22604480a30d3a 0x2b5a051c1450675) (w 0xe940f98ea70c7e 0x222060c9b31342 0x22600186170166 0x1d2451b8c9709fd)) (q (w 0xecc439805101fe 0x12e40a3850081b7 0x3fe34c85310a22 0xacc1d28c451af1) (w 0x25fa09ac003001a 0x1a4c02b81351c76 0x2cc00680030112 0x217a09ac0030c2e))))) (q (q (q (q (w 0x24cc0d5814589f2 0xc09a83b31802 0x312c54541478112 0x24cc44b81f90bf6) (w 0x2ec04e41598356 0x21240fc85fb0a82 0x56427c8a8d10be 0x35e43fb8a8d028e)) (q (w 0xc00681350b6e 0x27600186170166 0x2ee0d58e3b1275 0x51e43382f310a9) (w 0xbcc4bf40bb8176 0x67445441599266 0x2ec2d685fb014a 0x274001893b001a))) (q (q (w 0x34640c64161826a 0x19840cb84af00d2 0xb742be829b0b3e 0x6c0df83fd05ae) (w 0x225c2a08df70242 0x2940b0867705e6 0x3430b85fb0b5a 0x2ec00180890d4e)) (q (w 0x562006c135013a 0xc30b800d0166 0xd2006c09d026a 0x1a600684f309f2) (w 0x68c49d8dad183d 0x42c4338f230356 0x340f18321081e 0x226001861700d2)))) (q (q (q (w 0x10644980630081 0x1a400680430111 0x1a402086a70216 0x22600680030c2e) (w 0x307a04ec53912d1 0x274159894f064a 0x1a4020869300ae 0x296001800d0112)) (q (w 0xbf444081a30435 0x274159894f014a 0x224020869300ae 0x15e00680690006) (w 0x25a436d81ab0f29 0x29602b800d00d2 0x12d444b81990f1d 0x2946d4892f0046))) (q (q (w 0x3403480890082 0x1ca006c0570006 0xd3c5ce40238166 0x1a60e8836880af) (w 0x214c00186170045 0x947a94023801a 0x12ec0018e3b124e 0x8e006802310a6)) (q (w 0x961598837124d 0x3104039c19f1061 0x17ec49481b109ee 0x9417e891f14ae) (w 0x12ec15988530756 0x4b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,15369420912),(2,9150287690829337731127),(3,1108003718585311385),(6,15369420855),(7,14631420108),(8,1121514516997365801),(9,106113073643544),(10,64984375035296929651548201),(11,64984227425316095262203959),(12,113949191107594434233507895),(13,9798992004),(15,170159628649101209185292140608002931892249),(16,132506655056025),(17,125908511277080),(18,532369227186938548543243411480),(19,1153060609002873019),(20,1085485721589063720),(21,113949191067061485079814185),(23,16980123831),(26,125908443381784),(27,1441214007528054825),(28,134152365310100),(31,4361193489074380852818412053880872),(32,14362312824),(33,136353804124185),(34,711636915140878366),(35,127008022667304),(36,11807055750384746766391),(37,945862663021734362005435285566),(38,262464748901864310168371920935),(40,65969227100266820102851095985805058052),(41,7047480478460130828312),(42,86321663197318),(43,6973414252596089511967),(44,8486398590298805567528),(47,76472601839428064773210247),(49,2039932),(51,693321382521612727901179002900),(52,34154552728563378471297049),(53,84121834545192),(54,4464621029774571413535),(55,9195020328),(57,819741454112309264),(58,124825428261887042562482217),(59,9195003944),(60,548888),(61,2398346975799004094489),(62,9731907624),(63,10268778536),(64,16980123703),(65,100063678824502),(66,1085494518219399321),(67,7748672788003145138356357890932777),(69,851280945893924904),(70,13577312605488242204717),(71,586846449257846766231025156228),(72,34156213156239383447969869),(73,38365811920806453636391324482660539411576364630033),(74,3568289390562720434493555030416921000335867921),(75,14020088513050473668653),(76,8892371093253319286929),(77,63472868126250883775022148526333558823),(78,117655798071382),(79,131402243891334),(81,15384854805890692538397),(83,1153054009718079597),(84,1085494518218956840),(85,1085485168209133654),(86,4058752127206357917734),(87,136349978918936),(88,15504023735),(90,8855477608954727702660),(92,1062975421309100165),(94,5050849884959306829137348059996208),(95,4612231016111619448887),(96,15237519547379801776169),(97,2150190453584585946951140925186069),(98,4612194981816908308559),(99,96768164429864),(100,113949191143622678946439209),(101,139104395911344),(102,96719674027922826310524952),(103,9076766473643973820548),(105,8377167537955761254773703444332647),(106,118211191693471),(107,15237519568823499866150),(108,74961333852893748095025192),(109,34896808375581240277096386598228345158683802722308),(110,63472928973489669770141916294879109145),(111,10268876947),(112,10537312403),(113,117653516058648),(114,10537345173),(115,10268876933),(116,1022603456381960985033633620018),(117,1117015317564457080),(118,136353804157048),(119,1108010317802823830),(120,96723400738651757825892407),(123,1396149973036507155),(126,1786065),(127,229254281551901),(128,72544072541014339292790897),(129,1396163717401862163),(130,105563317649472),(131,139104395829436),(132,210015043280982),(133,1135044011403026472),(134,117655865049152),(135,9076897068139576238227),(137,122060220711062),(138,11611119749),(139,337586196620586571928831888792978718924817),(140,824242854582845526),(143,134153036513428),(144,1108007568553533587),(146,12953559213),(147,32702359277124525600797663008257470864362171629608),(150,7933018786086662684824),(151,7895918115861831000198),(152,933471773996212024202920009759),(161,1139536064883122384),(162,126454038732902),(163,968357490821955608),(164,117656066375744),(165,210013902258241),(166,77378373745325516384477342),(167,1098981675118133396),(168,12617810068),(169,1441187619047546897),(170,140754468692183),(171,36271685685523958544564248),(172,1035946119849099328),(173,144296839291633569775961749336702241087497),(174,135254360342735),(177,36876406930837838443765801),(179,14430101687),(180,708130115659372115451963482134),(182,9150274180030455619639),(183,17614197995917684079190267902617116676),(184,1315075283132653572),(185,100066094661656),(186,487302628465918862921508967378575197306920),(187,20771641883031961537770422966644359214),(190,1121530462063083584),(191,2040053),(193,2072821),(197,2007269),(200,1499315),(208,609136019684302405478212747305),(217,1040432131183337631),(218,12685107357),(220,125906699345960),(221,141303687602326),(222,1085464277018525736),(224,16980091037),(226,136347764326464),(228,8523413693779380682884),(229,7181172760),(231,16442687608),(233,139100503122053),(234,3991987216445864941503620972782266136431878188),(235,16912687228),(236,11611185192),(237,633898146602645627224366620712),(238,12685000861),(239,11074052136),(240,15369281576),(241,117655797940248),(244,136901815623813),(245,132506655056079),(246,819742003801809029),(247,130857387671767),(256,47833118138397),(257,12953559214),(258,968380035039068307),(259,100617059360808),(260,96218475716648),(261,127005338427432),(262,100616522227752),(263,127005875298344),(264,127004801294376),(265,136353804386424),(268,1035923583015108649),(270,36876406948852789460729918),(271,4612194981816908365865),(272,17879086246386609427185646100147220160359495523217442211045380),(275,12617588869),(280,117659958976566),(281,16980091054),(282,792724804889280552),(283,96768164659240),(284,74962403673992324487102584),(285,135254360293526),(286,135252212572310),(287,15235252388),(288,15503908997),(289,136903559970902),(290,9150553440590747844638),(291,118209782268051),(292,115154353777909426801123369),(294,120410953269431),(296,1026926830194491492),(297,105557411463192),(298,12483674284),(299,126452159528988),(300,118208171581587),(301,135252682399894),(302,8855261397683398320152),(303,15503909000),(304,15532653963203970900038),(305,4169428086949677555753),(306,4612231011163213062175),(307,118210252169366),(308,9445872513900143394990),(309,1085493418707329170),(310,999917328065290399),(311,106115153993840),(314,1153060609405583580),(315,521333357602486625273169182695410842968113),(316,134153036513413),(318,86869740339225),(319,16107044928),(321,1441214007528054801),(322,13208337187768711503919),(323,8855477605105967595673),(325,15503909023),(327,118207836004499),(330,40878629220683116080474544848105685142),(331,13577312604388663361577),(332,125906028044421),(335,14610298719827592028177),(336,933444573017660715312148398109),(338,140754468692125),(346,89464680084040120937947153),(349,125906363555973),(350,132503030849576),(353,86321863573528),(354,1139548706716352662),(355,132503634845736),(356,1108019661033881748),(357,106113879121960),(358,132504104607784),(359,684629065969401880),(360,7932924208294994952351),(361,32038895677780574146494492),(365,16979828883),(367,1153060609002799291),(369,1860053722890428435),(370,1153060609002799278),(371,17181909175),(372,1040435979809448089),(373,9076622334266440745000),(374,2040023),(376,3910993503941745279004),(377,16711868609),(378,940942028867070225683328049229),(379,125907034955959),(380,9076897068139576213652),(381,1085498366040219688),(382,2040039),(383,881501563393400308432514646020),(384,118209782268054),(385,1107994922022281365),(386,8523220004908261318742),(387,2039991),(388,16912449560),(389,12953559197),(390,131951932645510),(392,4169450606049742061616),(393,16712081623),(394,134153036308627),(395,15235252372),(396,1108003718115483801),(398,134151425695891),(399,130856313806990),(400,2072663),(401,57733181580107307199561768),(403,125906363514920),(407,210015110283326),(408,103364361756712),(409,1076486769208647857),(410,210014103380027),(411,8782590399549848612117861386911766),(412,139100503253032),(414,118209782013992),(415,1107991623890296872),(416,22655394198536800139848255766213893227380730200104),(419,125359158329542),(420,567611759503734256304188129306130849841196),(422,8523395679381877997679),(424,7932644943879230382121),(439,118211191693447),(443,62643784182789220622223321142751936536),(447,9445602263833748299816),(451,309521886228302928163606331430),(452,8892312537111576248453),(453,13245325257006199382081),(458,136353803845657),(459,14362878073),(460,563016481123401788),(462,562985691509088278),(465,8486502191232848289833),(477,118210453495967),(478,105015642783903),(490,91270472212520),(493,7748189984737403504464144032432159),(494,4501428926437044469782),(497,17614360255194815450199064448174727207),(500,118211191693459),(503,1040437629077045423),(507,1878069770264731677),(512,125358017388676),(517,562997786539687967),(519,1015895),(527,13208377720165357707305),(531,127008023118020),(534,132506655056008),(539,13208377720165559099433),(541,15053020595190753755202),(546,13134644792563942072388),(547,9150584977888606601336),(549,139104865493112),(550,117657475661848),(552,119861197504711),(559,72846267160984342918185092),(560,8486529178192438960152),(565,1135037413527888044),(566,76170222387180121214337084),(571,13577312604388730724400),(577,138003139313814),(578,139104395829424),(579,69521425950584441463431209),(580,1080990369707925609),(582,77380587570808036982833302),(585,4501473984978004402223),(593,1040453574142902404),(595,9150553418602596302968),(596,8228216243504421150853),(605,100059853537304),(622,1085473624209555496),(623,1616852743728062486),(624,1085494518219137190),(628,14430101654),(631,1261023840260243464),(642,117658012532752),(643,968382234062151812),(644,562985691710455837),(645,140752254066895),(655,16980353230),(656,37480722248666069948809260),(661,9445872508949925167261),(674,13134590744420477059149),(678,136349978918976),(697,115465993126336620609208367),(700,1099010815599329485),(702,129757741613220),(713,108210888641608759284252750),(715,2150170653798176430888464083681311),(718,8053940326),(720,125357614342280),(721,1711436586065436741),(736,15237519568823500128294),(739,309519166071403799054708588588),(755,114362498097192),(758,2535563672459985595237813312790574),(761,1720513060794449982),(762,72543961716418216553554025),(763,1135037413527748780),(766,9799016488),(767,9076766470898214682664),(778,131407076245678),(785,1116998818849554525),(803,12819341489),(805,122060220711091),(811,9076694401208206639236),(812,61964717119177838510112915),(835,8523364151436378562692),(836,968388282785652868),(838,74355911599816155940028456),(846,16912449656),(858,1004371444501381182),(860,999917327058256004),(861,139102583701558),(865,125351036977176),(874,968374535332282392),(875,16980582641),(876,139103053734087),(877,136353804714048),(879,118210855846020),(880,16711868540),(882,7181353014),(886,1396146123605008409),(887,1769950938648330244),(889,544994935452770372),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,1139543211775852759),(896,3547423),(898,9076879075184429613254),(902,1769972931565568044),(904,175926222905385),(907,3449113),(908,3514649),(909,3547417),(910,9445818463005751771311),(913,4612194981816908103728),(915,3547421),(921,3252517),(922,911231467481445198121057140781),(925,138554371768461),(926,131951663906846),(927,3449129),(928,130307430416582),(929,3547433),(930,75566940623003356736667826),(931,138548666663033),(932,1783483730447679532),(933,14020088513049668362285),(934,1819512527466643500),(941,208915598639164),(945,2924855),(953,210021687181374),(958,3547457),(961,139104395968717),(962,3252551),(965,3318105),(967,105563317526592),(969,14610298737421724516418),(970,136349643374679),(973,64987548150027427373047942),(975,3416405),(979,175934544551967),(991,3416421),(992,3449189),(999,3481959),(1010,3481969),(1034,563009331411771440),(1043,10267901968),(1051,544992733878943775),(1055,4464621029777121984574),(1061,37783433336941040001228877),(1067,14905446628856040898589),(1081,767554863178799545422083964932),(1089,9076766462650871070879),(1090,1711436586065338397),(1094,4612231010613457305641),(1095,4612194981816908087344),(1114,1035953266741813289),(1116,1116968032187777040),(1118,135254628819094),(1119,9150242661430939549736),(1122,1108003719121903763),(1124,210021686665247),(1129,1396146124410314777),(1141,132506520191109),(1153,1040435979809603750),(1154,1896090761347383316),(1155,2535576056092209226105308012036140),(1158,4612235513111626752041),(1160,131951596871792),(1161,131951663906844),(1169,1720442135247331383),(1184,9150409303414520447096),(1189,16174841992),(1192,14631354501),(1197,968387732627185817),(1213,132506655056068),(1218,139104396026032),(1228,37783101282033065653624863),(1232,3383607),(1233,3416445),(1234,7564052382712138514580),(1237,14094708639879320035353),(1241,3383679),(1242,3137917),(1244,562997786539450397),(1256,2072825),(1259,136347495432222),(1262,140753663410396),(1266,111225640025578959729721392),(1267,10268180510),(1269,1026940575633997924),(1276,127008023134358),(1282,210015110414398),(1283,13134550210374361489413),(1284,122060220317831),(1285,2535581008456939921856173227614254),(1286,1720443783441031223),(1289,562997786539589663),(1290,549499632041312304),(1291,563000535318773820),(1302,262470492037476332793191841836),(1316,37783101282029214879703069),(1323,16980582615),(1326,136352327270425),(1327,1711436585125814331),(1328,563016481257619518),(1330,495447640419844144),(1331,4612194981816908103740),(1333,4612194981816908349520),(1336,126458199482470),(1339,1445707161794961430),(1341,1139548161054597308),(1342,108210667240147478123126831),(1344,3449209),(1345,544992733879058492),(1347,4464621029774571585553),(1349,118210788843673),(1350,3383655),(1354,139104396099813),(1360,32040039443471537736613919),(1368,117660697165910),(1373,4612194981814492184624),(1389,68723839320093),(1394,31434469665959508711882760),(1396,210014103412795),(1398,4612194981816908365884),(1401,122060220211335),(1408,1441214007528112169),(1410,4612077867331848757265),(1413,15503941847),(1414,210023566000190),(1417,210014103363639),(1419,208915598770268),(1421,140754200477925),(1422,8855464076159572877366),(1424,9445868005351975846092),(1425,4612235516959917588540),(1427,10330361342607443001361),(1429,8117414155484147056661),(1430,544992733879042079),(1437,3547447),(1438,106113072873496),(1443,563000535318757407),(1447,1860038327513047062),(1449,93695551328666361425813529),(1455,563000535318757431),(1458,11437274089914821238809),(1463,1711498158918041660),(1465,14647012049144898576388),(1468,11806425149670295044113),(1472,37783101313563761341874224),(1474,262470492332633250670230126598),(1475,131956026753228),(1477,4058752127206559244326),(1480,563016481123401820),(1482,495441593105834006),(1484,702645114888167556),(1486,4464580475937112907807),(1487,1720442135448969310),(1489,136905574195415),(1499,118210789040275),(1500,9150553435095270719608),(1502,7896071240446439505981),(1506,33551491928950896100589612),(1509,132506520756388),(1510,28412155085385092724588552),(1511,4612194981816907989030),(1512,2150190453584585897409895756611588),(1513,14905446628855839596585),(1514,4612194981816908087334),(1515,4612194984563271082013),(1516,563000535318519837),(1517,262470492037476332793527459884),(1520,2535603289261842429467073706270749),(1527,2040049),(1528,274854728760860953956114251806),(1533,309521583996848027255427629122),(1536,563016481458937918),(1537,140753663541424),(1542,8892362086053997363333),(1543,1108016912255041711),(1546,13208364209916567396390),(1551,136353804419100),(1557,36876296250373396387782697),(1559,8486529194685113376822),(1562,117658012532766),(1567,68723839066141),(1568,9297978754048064987190),(1569,9298194926832661831741),(1574,1720443782971244575),(1581,1711436585126060123),(1593,1441214007528095785),(1601,1117018059497611305),(1602,8855473088856117289024),(1605,108202698242202934377373737),(1606,8855464081656862548032),(1607,74961333834901890245099640),(1609,886440029462144617835840471141),(1616,122060220391559),(1617,1711436584052072477),(1620,16711983287),(1622,1711436585461653564),(1623,1711436584052072507),(1624,1711436584052023325),(1625,1711436585461653596),(1627,210014908588079),(1629,1720545485649223727),(1630,127008492937426),(1633,549499632041295927),(1641,4612194981816908169281),(1646,210013029621815),(1649,14020088513049668231213),(1650,175930249584699),(1652,108312969494662),(1654,122060220588179),(1655,89464348029139843910148101),(1659,118210788769887),(1662,210014103388219),(1668,9445602263833748308143),(1670,118211594346631),(1671,20771398479259925572409333558976823340),(1672,549490835948290108),(1673,9150553435095270621214),(1682,111225344864161882050388047),(1685,1724912745834553363),(1692,13909394532861196697679),(1693,114362967720069),(1696,127008492937366),(1698,125357614235780),(1702,125358285881542),(1705,122060220588167),(1712,981897982155882520),(1715,13208337187768711651407),(1720,495449840583925815),(1722,1720443784716410974),(1724,206716307120169),(1725,9335178535360469500124),(1741,140753663525040),(1744,13134590746619634556964),(1748,2040001),(1750,562985691240456221),(1753,1441187618577842207),(1755,111234310031324049505558573),(1757,139104395968732),(1759,544997684567384131),(1771,999917328065290393),(1787,14429708423),(1800,118211392774279),(1809,175926223011871),(1813,132507124990128),(1814,1720443784716410942),(1815,108203030288100962167349295),(1819,113945870734198511432958029),(1821,16711983319),(1823,15237519568823499931710),(1827,563016480854884414),(1829,175926222913567),(1851,1135037413527691436),(1862,105563384447004),(1871,112713230516357),(1878,141303418421312),(1880,13577312604388730609711),(1882,9150409306713055330424),(1883,9076879075184429351078),(1884,1116978479696379925),(1888,126454105686046),(1899,108207347042392490075799576),(1908,309517049787010571166598676524),(1910,702645113142878232),(1918,1720437186975219763),(1930,1116976830026424440),(1937,136347495153688),(1947,423374103127711782),(1961,100065826226206),(1964,100065826308150),(1977,136349710483484),(1978,136349710483486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec71f809b01ad 0x13e449340899366 0x8e011800d1c76 0x42a04dc2b31c95) (w 0x249c35d80030c2e 0xe00680230462 0x804582807310e9 0x10448d84bb10a6)) (q (w 0x225400180230462 0x8c48d84f5001a 0x6644294003801a 0x13d4001800d00e7) (w 0xe00680231236 0x103c01a867f0d19 0x6441848233040e 0x3600181b903c2))) (q (q (w 0x264c11982070d19 0xc0dc81e10322 0xc33f84f91952 0x13e40204023801a) (w 0x6a006c00d0046 0x7840c582bb063a 0x2d1c36a40238006 0x64443380530656)) (q (w 0x8c33f81b9069e 0xc1c020c003067a 0xcf401182cf0a32 0x360068003064e) (w 0x8a052c4f30069 0x6e40f088670116 0x340528ca90006 0x1dc475400d8006)))) (q (q (q (w 0x1de2568bcb0d12 0x263a052c4f90019 0x7840018ca900ee 0x32a44b44077814a) (w 0x6a059c00309ea 0xc9c0c8829901c2 0x1dc05940bb8006 0x8da006c00d014a)) (q (w 0x1de1668203040e 0x8c42a8e3b14b9 0x6e433f833d067e 0x42e00680b38006) (w 0x7845f780770db5 0x42c00680030372 0xcfc33c898e80ef 0x1dc4b3893909e6))) (q (q (w 0xc0dc800d0216 0x1b5411e8232801b 0x13e412e8b2d0612 0x3430b81b9069e) (w 0xc19e80230cfe 0x2ee4018832280ef 0x8cc103823d0652 0x7840c880771326)) (q (w 0xc33f83270372 0x8c776804080ef 0x106001833d0176 0xe6c19583ab1a25) (w 0x201c4d98e2d0217 0x146433f81910eb6 0x10427c897f1112 0xcf405d8e3b00ee))))) (q (q (q (q (w 0x340dc834f0162 0x191c11a40418006 0x8c035820d0682 0x6e41a781e10576) (w 0xc058897f001a 0x3602080a512d2 0x3443380410085 0x360018ca9014a)) (q (w 0x6ac10940418166 0x10400686db072e 0x24bc011878e80d7 0x1ac33c833f0116) (w 0x7840dc800d0082 0x120c134400d8006 0x46408783190cae 0x135c0c8818b0576))) (q (q (w 0x1b7401380030cfe 0xa5c04685208047 0x31cc3888ae913ca 0x1ffc3be89b30fca) (w 0xacc2b288010fee 0x9e2fd800d0b5a 0x15046fb8c0d0d71 0x75c3a340418252)) (q (w 0x2a54199898480d7 0x1ac03bc0030162 0x375c708804a80d7 0x195c1cd801b0466) (w 0xaec003810f0632 0x19fc1e281910316 0x2e436f404b8006 0x44c67685eb0cc2)))) (q (q (q (w 0x4a433f80d509d6 0x2442045c5410006 0x1a0c3fb89b30096 0x1ac4be89910b5e) (w 0x12e00680030162 0x12c4c780771325 0xe6c00381448097 0x2004013877d07a2)) (q (w 0x19fc05885b70d06 0x9e00682b30006 0xa5c31284551709 0x35c71f87e503f6) (w 0x1dd43bd86990a6e 0xeac7258a1514ca 0x1ae2fd85ad0566 0x264c035808b1151))) (q (q (w 0x2c4013895712fe 0xc18784d70dca 0x375a013c00d0096 0x19fc0c882bb0cae) (w 0x38ac432404b8006 0x33b458b85c90096 0x11fc29689a31dd2 0xd5414d829d0bf2)) (q (w 0x298472387f906ca 0x1b943418a83106e 0x34001830f09ae 0x9aa03bc3ab00f2) (w 0x16bc4be885f021e 0x19fc00680b10316 0x1ad4025408b8006 0x62c003810f0736)))))) (q (q (q (q (q (w 0x15e2046c0030cfe 0x212406a854101de 0x19fc0c580770daa 0x22c04688650006) (w 0x34c42f4077878a 0x2343fb884900a6 0xacc2db8d79106e 0xc05883c500ee)) (q (w 0x9c27c8693001a 0x22e56d888880ef 0x1c17c839b01ca 0xf140c582bb1282) (w 0xc03b80270cfe 0x2ce0d28888814b 0xd9c05940b98a32 0x1dc01380b9142e))) (q (q (w 0x172426786a88167 0xff4079857d026e 0x354c5e5801b0476 0x2e629681c319da) (w 0x1cfc38b832f045a 0x1ddc3bc89b31346 0x19415883d10eea 0x1a4c33f80b31086)) (q (w 0x219c0068003004e 0x22a205dc077014a 0x2ec020c3ab0082 0x263c03b800302ce) (w 0x2e411240bb80ee 0x268c39f8717065e 0x1ddc3bc85871366 0xac41e88a150eea)))) (q (q (q (w 0x19fc059884300ca 0x2ec4c780270d26 0x3400180b112fe 0x10403b80a510ce) (w 0x1dc001898f02ce 0x22a41cd88828083 0x104159806b1576 0x1b9433f800d0322)) (q (w 0x255c013830f09ae 0xc058807712fe 0x103c01a40279c76 0x39408f4041804e) (w 0x8042058c1f069e 0x13cc43381910316 0x1040018027006a 0x10465480028083))) (q (q (w 0x10401383948083 0x2c6a03bc04109ea 0xc33c89670dc6 0x10427a8077004e) (w 0x2aec509809c8083 0xeac02082b300c6 0x1dc340800d004e 0x9c1ca80348083)) (q (w 0x18e2798866804f 0x10443384f31ee9 0x9c27a802709e6 0x24f2013c0031952) (w 0x24ec01185af011a 0x2c40d589391266 0x8e00680270006 0x8c42a826f10cd))))) (q (q (q (q (w 0x20fa011c003004e 0x32141cd804b0a5a 0x1c08789331276 0x9c058818b0356) (w 0x10630b80030cfe 0x38dc2e98aa10b81 0x1a4c5fd87f703e2 0x17ec34183291802)) (q (w 0x219c17b80130b5a 0x10442a885f1092 0xd4372867f0046 0xc0588191061e) (w 0x8e03c8027001a 0x135c03181ab0db5 0x195c5454041804e 0xeec42a82bb021e))) (q (q (w 0x10401a867f0046 0x9c00181910316 0xd61d78cfc8047 0x9c49d86e91805) (w 0x5ac0c08e2c8083 0x201c39389b30b82 0x263c2d686ad1026 0x3ae444485190082)) (q (w 0xa641a78c0f0512 0x7c434982390432 0xca44c9812b1772 0xbdc225867f04b6) (w 0x24ec4bf89691152 0x2c40c8818b09f2 0x4cc013800d0006 0x13e4021400d8046)))) (q (q (q (w 0x36011800d09ae 0x25a2020c4f90045 0xc187893b048a 0x104006817b004e) (w 0x3427a8022801b 0x3512001c0031952 0x1fc19883150dbe 0x1b7c2d0400d8006)) (q (w 0x1fc09f80df01ce 0xa8c50a40238006 0x39c00d4027945a 0x47403f813f01be) (w 0x76412a4041867a 0x37c1478151068a 0xc02021c3310036 0x19fc18c8d41090e))) (q (q (w 0xbe418181128097 0xef2031c1830cfe 0x964195801b022a 0xcf433f81910252) (w 0xb6c0e9801a80ef 0x19fc0c8810a811b 0x6c0ef8150814b 0x1bc10484dc8163)) (q (w 0x2c618680b08167 0x6a05cc1df0035 0xcf40ec81df040a 0x1bc10884dc8177) (w 0x35e10584e081a7 0x10aa02ac0e100a9 0x105406980b308be 0xc166800900de))))))) (q (q (q (q (q (q (w 0x77c04f808e80df 0xb2c31b806f0c72 0x1be166807d0962 0x1c18c82330085) (w 0x4741644043867a 0x27e0fc8b8a811f 0x58c5e782ab05e1 0x32b434985a903f2)) (q (w 0x2ce2fd85cb0492 0x27aa069cca3108d 0x2004014877d0092 0x20449883510d06) (w 0xa600186dd02aa 0x32c00682bd0465 0x13e442e8029116a 0x3600185850306))) (q (q (w 0x1b74256814313b9 0x344af40298006 0x25d2006c00312e6 0x25cc00680df8626) (w 0x3cda006c00312be 0x14b4270834f03e2 0x27ac37d82e5020e 0x55442e80850a3e)) (q (w 0xbf44ba86dd09f2 0x25b400180811262 0xc4af8973001a 0x41c1b7801a801b) (w 0xc64047823301ce 0x25d427c885d021e 0x19fc36e818305ce 0x256c28f40e18006)))) (q (q (q (w 0xc6404782e50606 0x39633f86dd0306 0x3448e825101c1 0xc4b9897712be) (w 0xd1c283848c801b 0x104c21382410e82 0x38600186dd095a 0xc4bb83210019)) (q (w 0x16408880b8801b 0x179c03f8023082a 0x161400a8023895a 0xc4c4ba800d061e) (w 0x1b0c4af897310ba 0x844b640598006 0x25cc42e80590173 0x37c27c800312be))) (q (q (w 0x166001895f12e6 0x104025852d1119 0x19fc003839b023a 0xc4c4ba80b90097) (w 0x2474006897310ba 0x13e4001895f00b2 0xc4b9895f01be 0x2fbc4ba400d89e6)) (q (w 0x360018973001a 0x216a02cc5a705e9 0x384400d40ab8156 0x41c1988315001e) (w 0x2e636e81550306 0x46c2f98a7b1411 0xd3c19883150036 0x26cc1d28183173a))))) (q (q (q (q (w 0x8a06fc6830fee 0x12400740e7861e 0x1b740738155010a 0x1df40cc80df114e) (w 0x3a024c6831002 0x704152852b0a16 0x6ba06fc6dd0a52 0x1c343aa82b90142)) (q (w 0x2e7465d836306a6 0x1df41e2817b1b66 0x1fdc4d988011676 0x1a0c43280df108e) (w 0x150401440a18612 0x12443280a11092 0x1a0c3fb89b30212 0xaf406540298612))) (q (q (w 0x25f2024c0b90466 0xb92050c049008e 0x12b420980d7068e 0x28443284610dba) (w 0xc2400680290b4e 0x2ac4b340298006 0x2ae0d4883c8143 0x2140078057020d)) (q (w 0x1b740aa81530156 0x15c0108ec080af 0x15e34188010efa 0x281c05a863b0ee5) (w 0x1d22055c5b5003a 0xd8c1a9829d00a2 0x2cec1d28b9d106e 0x229a028c6831002)))) (q (q (q (w 0x21040558051032a 0x25f40d1888702a6 0x1df41d280c900ae 0x26cc3fc87bf1002) (w 0x342da86830fee 0x734053857480af 0x20dc028829b07ea 0x208c0d284b3108e)) (q (w 0x1df41d2807902a6 0x1a0c3fc87bf1002 0x332028c6dd0b6a 0x1e0c42f800f0132) (w 0x1df41d280c902aa 0x21242a086dd1002 0x42402b886500a2 0x16d434187f71366))) (q (q (w 0xc2400680790052 0x19fc02140298142 0x6a021c049124a 0x60c083827907d2) (w 0x1b5411e40518322 0xd3c1198b2d00af 0x1182028c67f00a2 0x214c19e805101c2)) (q (w 0x10e001804310ca 0x54c028c1a91061 0x1a0c400877d0756 0x2660728f5301ca) (w 0x18c241823314f5 0x47418c808f0606 0x26449280638cfe 0x342da8183078a)))))) (q (q (q (q (q (w 0x29e36e86388133 0xfcc37980e110bd 0x5540078471145a 0x29c2e486dd00f2) (w 0x41c42380ff06a6 0xa9c1a781a50966 0x20dc59688230536 0x1c443fc83ab02a6)) (q (w 0x16d434188010efa 0x44c36c86fa814f 0x29c42486d50a82 0x10c04c886510a6) (w 0xc2405080290dca 0x2a40114029801a 0x8a021c30f0047 0x2ef428440238082))) (q (q (w 0xf141d281a3183e 0x16451640998d02 0x32dc23f853102ee 0xeac41b8a611c8e) (w 0x33943fb89b30f7e 0x268c3a588010efa 0x3434986830ff2 0x258c050cc3500b3)) (q (w 0xbac0ef8118814f 0x1fc33e820f07aa 0x8c405385a714e2 0x1e400680230132) (w 0x36b448940238052 0x249203fc199114e 0x8c4b3807f0082 0x5404340238052)))) (q (q (q (w 0x268c3a588010efa 0x26cc01486930ff2 0x342da86830fee 0x342da8058802b) (w 0x14b42c283a280ff 0xcb41cd8e4702ee 0x47438880070632 0x20043be81910cfe)) (q (w 0x21e00685b50d06 0x54043807f1ea5 0x26cc0a5802900f2 0x8c2da86830fee) (w 0x26cc0a580a1001a 0x8c2da86830fee 0x8e014800d00f2 0xb0a03fceed01a5))) (q (q (w 0x1fc430807900b2 0x8c34187f91346 0xd3c4d2407f8052 0x14b46d68d11108e) (w 0x27e465e8853016e 0x12fc5db88c50756 0xa2c2fe8d611092 0x25ec585867b0826)) (q (w 0x1fc230842d03d6 0x219442d80290d26 0x216a03fc0030046 0x5603f8023002a) (w 0x14c02c86d50655 0x5442981910cfe 0x216c430807f0b6a 0x1e400680290046))))) (q (q (q (q (w 0x147c35e871c802b 0x3aa011c2330dba 0xaf401186fb090a 0x295c4c780b90466) (w 0xe2401e80388053 0x192c25381390276 0x1bec28f86d9088e 0x14e36e831302aa)) (q (w 0x3c5403a84031d3d 0x19741478775019e 0x1afc13a815f0792 0x41c2f282df069e) (w 0x25fc02980eb0a92 0x1b740aa81a30042 0xc4c0d488430562 0x25fa029c17b074a))) (q (q (w 0x249c02985a90042 0x263c0cc80e51152 0xc240e7802914ae 0x30fc4444029801a) (w 0xbb40cc81a31152 0x68c04540298052 0x8a029c927014a 0x219a011c2330582)) (q (w 0x78c01488650626 0x2c346bd4015802a 0x3c37d85e50a5a 0x26cc49980850a3e) (w 0x16d434187f70056 0x3d6444b83b30092 0x60c072819902aa 0x3e0d583091d5a)))) (q (q (q (w 0x4c4014c0211265 0x10c2da8683001e 0x5407181ab1272 0x322c0144049801a) (w 0x12444b8a8b0806 0x16d434187f7151a 0x24e4071800d0086 0x24ca014c0150356)) (q (w 0xa448a80210096 0x340d58939001e 0xbea007c01501c6 0x4940a64021895a) (w 0x29842fc80208053 0x67442483b30026 0x366c73b897a8087 0x674014804308c2))) (q (q (w 0x4c35386e9059a 0x217a021c003061e 0x14b42fc81ef0056 0x1a0c1d9826514c2) (w 0x4c43280430b6a 0x54071800f10aa 0x5442a8b3d001a 0x9bc25d4013801e)) (q (w 0x5400788550026 0x24e4189893a801f 0x38c00781470356 0x1e0c06a400f802a) (w 0xb1410787448027 0x6c25f8123048e 0x19fc19e833904f2 0x5600181830322)))))))) (q (q (q (q (q (q (q (w 0x5416882070465 0xae0c8833904fa 0xb1c0ef81b502a1 0x10e02a81bd0036) (w 0x1540218123007d 0x2edc33081c88087 0x12b412084130d0e 0x10e19e80428093)) (q (w 0x36ea025c4f9001d 0x14a40e0852b01d6 0x2e6408940598dba 0x4b4228811f04f2) (w 0x1b740aa810701d6 0x1a740e78ba300b2 0x8cc16080ca80eb 0x2e8c02c81af00ea))) (q (q (w 0x1a74040830f039e 0xc7a03ac13302f6 0x9e40c782330c1e 0x1b6464784e90c96) (w 0x15044ee87830a3e 0x1b740e78ba31152 0x12c00780750d3a 0x1fe36b893a80eb)) (q (w 0x13a428f823d05c9 0x53a042c67f0dba 0x1144214803d0076 0x1b740aa84ad020e) (w 0x36ec25480ea807b 0x2ee4038803d0046 0x2e8c02c81af010a 0x8e0c8869d039e)))) (q (q (q (w 0x249c01185410025 0xf1434e81cf1746 0xbcc22540138266 0x3c03a801300fe) (w 0x25a2009c04b0d3a 0x12c34e801313a2 0xd3c0a081788027 0x1cec2968b2307ba)) (q (w 0x149c0ed89dd0b92 0x1a4c3538b21087a 0x1962011c003095a 0x22fc6a685ff03ba) (w 0x104c216897b01ae 0x12b406c867b0482 0x17541ed403d8006 0x268c4d980598d52))) (q (q (w 0x1d634987150e26 0xfc417187bd05fd 0x174030894b0dee 0x176187800100b6) (w 0x30c17f87630dd9 0x17409b84d101a2 0x1d343a4873300ea 0x210c08b8b4706ca)) (q (w 0x261c1878001034a 0x25fc249855d074a 0xe743498005007a 0x140c988a901f6) (w 0x268c410805880bb 0x1d9459d801f00b3 0x43498b531856 0x1e6a00fc3a5061e))))) (q (q (q (q (w 0x18665e84a315e6 0x1c4c0a08b2b026d 0x34445a783dd069e 0x16c03084690a5a) (w 0x10b44bd8401068e 0x7c4bf82410826 0x22a407d890d073a 0x12b44c3830f0d26)) (q (w 0x1740998005074a 0x7e00281930006 0x14b44bf82610125 0x277422784030826) (w 0x210c23585f70e82 0x1bc0148d9b0bf2 0x435382cd0042 0x14642568987061e))) (q (q (w 0xecc37481a71112 0x176001819d1152 0x2d4c3b5871900cd 0x3ec09981a71d72) (w 0x24a033c19d1152 0x4dc29688430e2e 0x18403fc44f035a 0x104c2168d4d00b6)) (q (w 0x17403381590482 0x22a428c80fb0766 0x69c0ce88891d72 0x4cc256801f1276) (w 0xc4c3830f0002 0x4c007804b001a 0x175c1408596803f 0x330c688851b0a26)))) (q (q (q (w 0x7a02ecb2300f6 0xfc00d401f8626 0xfe19e80551772 0x1aa2021c1a70085) (w 0x15642868caf120e 0x268c197852d0a62 0x28543ba87771366 0x69442182b102a6)) (q (w 0xeac349890d12ae 0x5bc2678b2680cf 0x54c3bc87170a2a 0x32bc68786a880f7) (w 0x268c197853100f6 0x1ddc0fa86051366 0x54c5728a150eea 0x69442180650562))) (q (q (w 0x354c676801b003a 0xeac349890d12ae 0x25fc2a680670a9e 0x299200ec4ad0092) (w 0x1d245e98ae50502 0xeac07c8b730dee 0x3400e804280cf 0x249c3728013001e)) (q (w 0x7602588a9003e 0xcfc010837f0c29 0x1ba4024867f02ce 0x2f4414f822a8043) (w 0x281c65880f516e6 0x1d0c3df89a3026e 0x146441088190e36 0x1d203dc0650aba)))))) (q (q (q (q (q (w 0x3cc593871507ee 0xcbc2968d530342 0x2dba042c67f0322 0x1c5431a834f1346) (w 0x2c9c15f8d09181e 0xca4079812b0432 0x1ec042839b04ce 0x124256867f0322)) (q (w 0x14640108be10dd2 0x6b4421855d0d26 0x3ae428c8bd91276 0x255c099804912fe) (w 0x249c454801d1112 0x4c025800f001a 0x76189801f0dca 0x1ee28c80a5142d))) (q (q (w 0x24ec0c9888906ce 0x2fbc0bd8927048a 0x4c025801f003a 0x268c3a583da803b) (w 0x2543ba87771366 0xf44bf81a51086 0x5944ab89870d26 0x249c07d839d0766)) (q (w 0x2f3200fc00d0a2a 0x16c030852d099e 0x16a44bf8241085a 0x3ec00e800d003e) (w 0x12c00988a9124e 0x56a00fc00f0266 0x53a042ca0d1a56 0x10040f681df0376)))) (q (q (q (w 0x9a043c003025a 0x14c4043844f178a 0x16c21880850a6e 0xecc07d839d0266) (w 0x2cec02c40278d26 0x4dc06186ed0eca 0x1d40d28843004e 0xf406c897f0046)) (q (w 0x255c4c38693095a 0x22a407d839d0766 0x249c5af8365069e 0x88c5b24023801a) (w 0x20843ba8b3b1b66 0x1842968a0d169e 0x16a44bf8241085a 0x4cc006801f0046))) (q (q (w 0x249c07d801d0026 0x7e007804b1152 0x10c2d4804912fd 0x740d3893b003e) (w 0x7e0c9804b001a 0xd9c5ec839d00b9 0x8e1d980fb0d26 0x14b44a589050125)) (q (w 0x210c2ac844f08ce 0x11ac2fb8eb90a32 0x4cc2568d9b00de 0x22a44ab89870d4e) (w 0xc16686e91112 0xecc07d82cd0052 0x249c011893b0dd2 0x261c4ab88891152))))) (q (q (q (q (w 0x3ae428c807e804f 0x25ec200805b00c2 0x16a40ac8241085a 0xecc011893b004e) (w 0x261c099892701f6 0xc44488a912ae 0x16a402481588047 0x8c61f893b0042)) (q (w 0x2fc2010c8891152 0x330c688851b0a26 0x1a4c1b383a516be 0x249c4448957130e) (w 0x67449d836700f6 0x7c444802102f6 0x34009804b001e 0x25a2006c313003a))) (q (q (w 0x36006804b17de 0x12c4c782ed12cd 0x3e279800d801a 0x24ec45482011ee5) (w 0x66400688670356 0x32007c00f10ce 0x3b2007c00f09ea 0x6ac43b401389ae)) (q (w 0x2fbc007401d908e 0x24ec0d58866801f 0x103c4dc8912803f 0x219439e800d001e) (w 0x9fc00684f5001e 0x10546a2400d801e 0x2c42fe885b0012 0x70400686170346)))) (q (q (q (w 0x26001830905b6 0x3e00680251235 0x8600685fb013d 0xacc0d1883710cd) (w 0xc00680091906 0x95c03680468013 0x21d42d886830032 0x21fc43e88471112)) (q (w 0x26001800d0012 0x8e0e385cf0ae9 0x9642b878b09f5 0x8c01280a302ad) (w 0x16ac00b402587e2 0xc006895f12ea 0x642268838802f 0x342d28683150e))) (q (q (w 0x1dd431f80e8804f 0x210c15b8db3142a 0x9c0f188670352 0x342d285fb0756) (w 0x11c4b64017802e 0x9e001895f10ba 0x6a44bf8a871079 0x1412014c00d008e)) (q (w 0x3401481e3150e 0x11c4bf40298756 0x3401485b103c6 0x1f42174029804e) (w 0x104c585882301fa 0x219c42f85b1150e 0x34013802910b6 0x2a1c02840278756))))))) (q (q (q (q (q (q (w 0x5c4938c2f10a6 0xeac00680270b0a 0x9414340178006 0x219c4bf8b0b01fa) (w 0x424341897503c6 0x26cc06087bf1502 0x843ba87770ef2 0x320c159800f1b66)) (q (w 0x3430b8009002e 0x2c0402340098006 0x1a0c400877d074a 0x64450800d0b62) (w 0x225442485b10d06 0x3444f889d1152 0x664004c0030012 0x64145885e801f))) (q (q (w 0x217443385b10d06 0x24006800f10b6 0x2600480730006 0x3e0d180471101) (w 0x1a0c400877d1602 0x5e1d2800d017e 0x2fc00b85b7001d 0x1222007c00d1ee6)) (q (w 0x185c54185b7008e 0xd9c0b68003001a 0x2ef2007c3a5001e 0x172c2d8846d0346) (w 0x1a9c007895f03c6 0xc1e2800d0012 0xd541b28348801f 0x180c30087f9002f)))) (q (q (q (w 0x16c45fd86830732 0x24744938b1d0033 0xc00686170dca 0x34e43018016804b) (w 0x1a0c5fd83990ff2 0x219c2e580178b62 0x94007885d10c2 0x243498079001a)) (q (w 0x180c50540098006 0xc1402f8218801f 0x4f4180823b117a 0x47418c8041011e) (w 0x960c1800d0cfe 0x9c6db8a7d0111 0x1b940cc889d0756 0x20043be8009061e))) (q (q (w 0x1fdc54687f90f7e 0x16c434187ff0fca 0x9e001895f001a 0x9c15988371869) (w 0x34012895f0b62 0x18a012c0030012 0x940f140278306 0x9600483c5004e)) (q (w 0xd3c1198e2300ad 0x3b5a014c67f002a 0x3408984030826 0x1504001885d10b6) (w 0xacc41b86d51092 0x1fdc3be8a8d0052 0x219c2d886831002 0x34012885b10ba))))) (q (q (q (q (w 0x21fa012c0030012 0x180c30087f90692 0x1a0c1b3835506ca 0x14c2fa8a8314c2) (w 0x47400381a30736 0xc3c00686170cfe 0x3c5fd40078006 0x172c2d8846d1722)) (q (w 0x1e4006895f03c6 0xc24004830f0dca 0x62007c003004a 0x1c42e88670b96) (w 0x1b940128309001e 0x1e40068009061e 0x844b640078006 0x78a004c003123a))) (q (q (w 0x1e003868105da 0xe9471689b51109 0x3448e887f12da 0x1a007c0030d26) (w 0x5a426a401989f2 0x75406183f10a6e 0x1c0419b879f0852 0x208440c8c931ae2)) (q (w 0x12bc15784df172a 0x36cc07d8e2301ba 0xa0c45488431172 0x1a744c3800701e2) (w 0x2b40fe89750aba 0xc00683a50bf6 0x26cc77e80e8804b 0xe9400680250eea)))) (q (q (q (w 0x14b453b8282804b 0xa607d80611172 0xa2c4a888a91a8a 0x944bf84131616) (w 0x40038133001a 0x960018019124e 0x25444548029085d 0x104c585828b01fa)) (q (w 0x3401285a512fe 0x249c4ba80070266 0x32012c0030032 0x151421d4029806e) (w 0x190c29b85310df2 0x1a446989ab03ee 0x8844444037801a 0x22a42a081930226))) (q (q (w 0x1c5c07b8cef006e 0x26844d987bf0e7e 0xa43ba87770ef2 0x261c4ba80010826) (w 0x844bf82b3074a 0xc493800d1906 0x860038019004a 0xa0c42181a50009)) (q (w 0x297c2e34005801a 0x268c50280971966 0x1a4c3ba87771366 0x14012c00d0b96) (w 0x25d44c38927074a 0xc00080210032 0x543d3802a800b 0x36dc57481748043)))))) (q (q (q (q (q (w 0x1efc2fd855d14fa 0x1fdc4d98a8d0ff2 0x3434187ff0fca 0x129469d801a8053) (w 0x19fc06a8df70242 0xc40a7402b8a82 0xac090801b0066 0x150433f81911bee)) (q (w 0x26c63988a9069e 0x14003800d0042 0x8600c869d039e 0x13bc0ef805b0645) (w 0x8f419480f31772 0x2341198889040e 0x19fc0c8833d002a 0x8542748294802b))) (q (q (w 0x3430b812b1a1a 0x210a015c67f0322 0x53c0d281c3056a 0xc0068c8300aa) (w 0x3d467b80668063 0xce0328b2701e6 0x44a018c1c10061 0x71c07980331192)) (q (w 0xacc67782b5164e 0xec01c4033801a 0x644038842919d2 0xac00d824d01fa) (w 0xcc4214037976e 0xac0188eb9006e 0x644099806b12fe 0x73c4ab830f0dca)))) (q (q (q (w 0x25d4649873f1366 0x546418775151a 0x1a7401087790e2e 0x1400c800d000e) (w 0x1504136402b8006 0x25d4649802b1152 0x546418775151a 0x1a7401087790e2e)) (q (w 0x3400380050032 0x2c05840158006 0xd9c4448077007e 0xcf40528b23069e) (w 0x172c34983c50c2e 0x2e001800d12ea 0x32cc75884771dd1 0x1ddc3bd89a30fca))) (q (q (w 0x22240c988a90136 0x2434641895717ae 0x2c15988150d26 0xc00689750b96) (w 0xc3c37280150032 0x25a2002c2ed000a 0x2e00282430032 0xe6441c81a51779)) (q (w 0xf144b485b1150e 0x3400585cb074a 0x56001800512be 0xabc1aa847303a9) (w 0xe2c3918a67043a 0x17ec2d2855d19a6 0x172c00a82fd12c2 0x257c006800b0d26))))) (q (q (q (q (w 0xc1d2800512c6 0x31a00ac0051236 0xa6c08f812f009e 0xef454183d1069e) (w 0x83c481832d0736 0x1df401489610cfa 0xce42d886831002 0x90c4b589690306)) (q (w 0x257c0038133001a 0x644187800512c6 0x5a003c003002a 0x172c3498963127e) (w 0x144af800d000e 0xd9409340178006 0xe6c591872306aa 0xe2c60a81f10652))) (q (q (w 0x19e42fd85a50aba 0x172c00b8969013a 0x257c00680070d26 0x644187800512c6) (w 0x7a2003c003002a 0x27405e888f069e 0xacc005801912d2 0x144af8015000e)) (q (w 0x165a002c003001a 0x36dc41f80350a8a 0x1efc2fd855d1c5e 0x1fdc4d98a8d0ff2) (w 0x16c434187ff0fca 0x24ca003c3b3001a 0x7407f8007008e 0x21540cc81a3112e)))) (q (q (q (w 0xc240e580790102 0x342d886830ff2 0x2152003c0030d86 0x12ec005c02f004e) (w 0x1e184801f000e 0x24c412880811239 0x1a00ac00312ee 0x52427c830914ae)) (q (w 0x1cc40b84007800a 0x1c0e240178dea 0x140a486e1000a 0x2a3421b8082800f) (w 0x1c2d986830fee 0x660028015001a 0x36c0798cf719b9 0xa1c1f8802310e6))) (q (q (w 0x185c585841301fa 0x1fe43df88011676 0x16cc34187f71366 0xecc05583b3001a) (w 0x26cc3fc87bf0c2e 0x342d986830fee 0x6640224021802a 0x20442a89330042)) (q (w 0x52427c80010612 0x1a0c3fb89b30212 0x5400680070b66 0x140418019000a) (w 0x1a7452b81c4800f 0x140a48007002b 0x13e40058308800f 0x1e00380050292))))))))) (q (q (q (q (q (q (w 0x193c74f815d170d 0x2edc0808279044e 0x3430b8b0b0826 0x52005c67f0322) (w 0x1e0028149000e 0x560d584f910b9 0x1a0c15084f904a5 0x185c4988935191a)) (q (w 0x1c000800d000a 0x96405840198006 0x5400c40218616 0x72c1bb40158006) (w 0x342d886830356 0x14fc18b87048047 0x9042fe8061118a 0x19ec145841304be))) (q (q (w 0x8a013c00d0c2e 0x14000802389f2 0x560038019002a 0xc00284f90d85) (w 0x14176801e8033 0x25d417989308053 0xbb449d402b8006 0x752018c005005f)) (q (w 0x82019c7351626 0xecc29688a91942 0x3430b8e2d1aea 0x35c4169402185e6) (w 0x111439a8cad0996 0x20743df89a30fca 0x146444480211032 0x124c2ae85fb130e)))) (q (q (q (w 0x1a4c006802b0b4a 0x359c019402185e6 0x2a344d987c10fca 0x29ac403880d101e) (w 0xbcc4c380211966 0xac2d2855d0bf6 0x2662010c00d000a 0x184444852d0a32)) (q (w 0x9c12088a90616 0xac006828b04be 0x840ac82f3124e 0x4cc01882f3124e) (w 0x1c00280150052 0x146c6928bda8043 0x338c16980278fbe 0x2f3c62d8a8d1966))) (q (q (w 0x124c12483ad070e 0x58c0fc821f086e 0x245417e81590bf6 0x434989351276) (w 0x3401585b30b96 0x32cc67180268053 0x9245e78c5b151a 0x7e410f84370166)) (q (w 0x172c34985fb02c6 0x188a013c00d0b66 0x7c41a6403185e6 0xce1d986ed140a) (w 0x34015899913ad 0x14b401989d6806b 0x201c59d89b3006a 0x104c0188cb31026))))) (q (q (q (q (w 0x249c0138159001a 0xa4179801f130e 0x5401080010056 0x41200ac007000a) (w 0x172c6df80231d1a 0x1a0c2fd82a1001a 0x172c2d88dbf17f6 0x3400380050032)) (q (w 0x6600a830f0dca 0xa141fa8735002d 0x17ec2ae85a5075e 0x25fc71684451b42) (w 0x2a344d987c10fca 0x201c406880f0016 0x15444485191966 0x91405d833f02a2))) (q (q (w 0x19fc19e802f05e6 0xac2e5830f0dca 0x6a00bc00d000a 0x32b46a9834f03d2) (w 0x17ec10f82490a5a 0x24ec0bf801102fa 0x34002802b0b96 0xcd47744011802e)) (q (w 0x1f7c40e87350ae6 0x1f2c54687cf0f7e 0x17ec2e586930b26 0x14015855d001a) (w 0x32cc04887930f0a 0x92462d8537195a 0x1b942fd855d043e 0x3400b85b30b96)))) (q (q (q (w 0xc3c12280050056 0x5400882f312ae 0x2a00bc019000e 0x5c0ac83ef0406) (w 0x540c880190022 0x432003c007000a 0x24bc5588007000a 0x103c002c005000e)) (q (w 0x2e2798004800f 0x460028a490019 0x25b400685ad0011 0xc005897505fa) (w 0x1e7401686ee8013 0x126c08184450ae2 0xadc4258b3b0f7e 0x1c8c10e88211032))) (q (q (w 0x172c34983a51246 0x101c2ae85fb018a 0x1694002800d19a6 0x107c2d185ec802b) (w 0xc4410f888f0492 0x247c2fd855d0716 0x2c05740179242 0x307c1008f228033)) (q (w 0x2c00284d70032 0xc0d1885c8033 0x68c00a885e8037 0xbf4003800d0036) (w 0x6e00c800102e6 0x217a00ac0150019 0x941008b79104e 0x542ce88811886)))))) (q (q (q (q (w 0x2c0068005074a 0x5617e80070d4e 0xea41cf82af0099 0x334c533888f17aa) (w 0x54490891f1882 0x6417e801b001e 0x400680070d4e 0x5627a8004801f)) (q (w 0x941e8400f801e 0x261c49383a50033 0x2c20782b30002 0x3c004800d000a) (w 0xacc00080168037 0x1420785cb0d26 0xbf40078009001a 0x167400c40178036))) (q (q (w 0x103c00b83a504c6 0x3400782b30012 0x6000800b000a 0x14004c4f5003d) (w 0x279a007c0010016 0x21540d1801d0022 0x36a400180070d86 0x13d425d4007802a)) (q (w 0x4002800f000e 0x2c00980048003 0x2e0413b801e800f 0x14d427a8aed173e) (w 0x172c3498957130e 0x16940038005018a 0xc006800b12ea 0x3c27a8f22801f)))) (q (q (q (w 0x307a007c0050016 0x13d428c88670346 0x313440c89a31966 0x1c4ba800509ae) (w 0x83c194839b001a 0x3c4bf867d0322 0x4600180010016 0x3adc0ef868d047d)) (q (w 0x4445481b31d6a 0x25fc33e820f065a 0x2c0068617001e 0x284a007c0010322) (w 0x1c002800d0566 0x2c0028009001e 0x14bc1f983e28023 0x87c6698bcf0622))) (q (q (w 0x1a4c4868987000a 0x172c00782b3102a 0x2c4ba8007001a 0x261c00c40138006) (w 0x2c003897512ae 0xc006800f0566 0xe6c17487948007 0x4009897f0006)) (q (w 0x2c00888a9000a 0xc1c00580050012 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695618 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,Z957,(R Z1763 u106 106),(R u63 Z2814 63)⟩,⟨⟨Z188,Z3954,Z188,Z188⟩,(R u21 Z1142 21),(R u37 Z1973 37),Z3052⟩,⟨⟨Z525,Z4036,Z525,Z525⟩,Z1331,Z2299,Z3337⟩,⟨⟨Z740,Z4152,Z740,Z740⟩,Z1537,Z2592,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u100 Z1845 100),(R Z2881 u64 64)⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,Z1189,(R u112 Z2045 112),(R u121 Z3138 121)⟩,⟨⟨Z551,Z4059,Z551,Z551⟩,Z1381,(R u112 Z2359 112),Z3452⟩,⟨(R u80 Z815 80),Z1558,(R Z2645 u116 116),Z3710⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1218,(R u121 Z2109 121),Z3206⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,(R u85 Z1481 85),(R u112 Z2415 112),Z3512⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1603 u127 127),(R u101 (R u85 Z2736 85) 101),Z3778⟩⟩,⟨⟨⟨Z152,Z3934,Z152,Z152⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4014,Z491,Z491⟩,(R u57 Z1248 57),Z2207,(R u112 Z3306 112)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1513,(R u121 Z2516 121),Z3570⟩,⟨Z924,(R u37 (R u1 Z1666 1) 37),Z2791,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R Z1787 u36 36),Z2829⟩,⟨⟨Z262,Z3958,Z262,Z262⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,(R Z1338 u92 92),(R u101 Z2322 101),Z3384⟩,⟨⟨(R Z749 u16 16),Z4157,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1541,Z2606,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1013 u28 28),(R (R u100 Z1866 100) u108 108),Z2887⟩,⟨⟨Z402,Z3978,Z402,Z402⟩,Z1194,(R u100 Z2050 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,(R Z1389 u92 92),(R u112 Z2371 112),Z3460⟩,⟨(R u112 (R u80 Z821 80) 112),(R u63 Z1562 63),Z2651,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R u121 Z2930 121)⟩,⟨⟨(R u42 Z469 42),Z4001,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1223,(R u44 (R u42 Z2121 42) 44),Z3210⟩,⟨⟨(R Z639 u5 5),Z4090,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1490 85),(R u112 (R u80 Z2465 80) 112),Z3521⟩,⟨Z897,(R (R Z1627 u16 16) u28 28),Z2753,Z3784⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3938,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u121 Z2973 121)⟩,⟨⟨Z502,Z4020,Z502,Z502⟩,(R u121 Z1271 121),(R Z2218 u108 108),(R u112 Z3310 112)⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,Z1517,Z2551,Z3577⟩,⟨Z929,(R u101 (R u65 Z1692 65) 101),Z2795,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u100 Z1798 100),(R Z2853 u127 127)⟩,⟨⟨Z305,Z3963,Z305,Z305⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z3105⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,Z1352,(R u42 Z2336 42),Z3427⟩,⟨⟨(R u80 Z760 80),Z4163,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1545,(R Z2618 u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3983,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u100 Z2056 100),(R Z3183 u58 58)⟩,⟨⟨Z564,Z4071,Z564,Z564⟩,Z1393,(R u63 Z2398 63),Z3488⟩,⟨Z830,(R u63 Z1571 63),Z2658,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨(R u42 Z474 42),Z4006,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1229,(R u44 (R u42 Z2132 42) 44),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z651,Z4094,Z651,Z651⟩,Z1501,(R u112 Z2475 112),Z3531⟩,⟨Z903,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2767,Z3792⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3943,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1112 85),Z1958,(R u121 Z2979 121)⟩,⟨⟨(R Z511 u106 106),Z4027,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1288,Z2222,Z3321⟩,⟨⟨(R u80 Z700 80),Z4143,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1521,(R Z2563 u58 58),Z3598⟩,⟨Z936,Z1712,Z2799,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1808,Z2860⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,Z1180,Z2027,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z546,Z4052,Z546,Z546⟩,(R (R Z1365 u28 28) u59 59),(R u42 Z2348 42),Z3437⟩,⟨(R u112 (R u80 Z810 80) 112),Z1551,(R Z2641 u116 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1882 37),(R Z2911 u116 116)⟩,⟨⟨(R u65 Z447 65),Z3987,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,(R u57 (R u42 Z2070 42) 57),Z3200⟩,⟨⟨(R u80 Z592 80),Z4075,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u21 Z1461 21),(R Z2404 u48 48),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1584,(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨(R u42 Z478 42),Z4010,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1235,(R u44 Z2177 44),(R u112 Z3302 112)⟩,⟨⟨Z663,Z4098,Z663,Z663⟩,Z1507,(R u112 (R Z2482 u108 108) 112),Z3564⟩,⟨Z920,(R u80 Z1646 80),Z2776,Z3820⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u121 Z3029 121)⟩,⟨⟨Z517,Z4031,Z517,Z517⟩,(R (R Z1311 u28 28) u58 58),(R u44 (R u42 Z2239 42) 44),Z3327⟩,⟨⟨Z722,Z4148,Z722,Z722⟩,Z1530,(R Z2588 u116 116),Z3616⟩,⟨Z945,(R u100 Z1750 100),Z2806,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,Z959,Z1765,(R u63 Z2815 63)⟩,⟨⟨Z247,Z3955,Z247,Z247⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R Z1335 u92 92),(R u101 Z2311 101),Z3339⟩,⟨⟨(R Z745 u16 16),Z4154,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1538,(R Z2593 u116 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z996,(R u100 Z1848 100),(R Z2883 u64 64)⟩,⟨⟨(R Z378 u16 16),Z3975,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1190,Z2047,(R u121 Z3150 121)⟩,⟨⟨Z554,Z4060,Z554,Z554⟩,Z1384,Z2365,Z3454⟩,⟨(R u112 (R u80 Z816 80) 112),Z1559,Z2646,Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨(R u42 Z463 42),Z3992,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1219,(R Z2112 u106 106),Z3207⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,(R u85 Z1482 85),Z2421,Z3515⟩,⟨Z883,(R Z1605 u127 127),(R u101 (R u85 Z2742 85) 101),Z3780⟩⟩,⟨⟨⟨Z155,Z3935,Z155,Z155⟩,Z1102,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,(R u57 Z1251 57),Z2211,(R u112 Z3307 112)⟩,⟨⟨(R Z670 u69 69),Z4127,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1514,Z2537,Z3572⟩,⟨Z925,(R u37 (R u1 Z1672 1) 37),Z2792,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R Z1788 u36 36),Z2838⟩,⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z534,Z4044,Z534,Z534⟩,Z1339,Z2325,Z3395⟩,⟨⟨(R u80 Z751 80),Z4158,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1542,Z2613,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1014 u28 28),(R (R u100 Z1867 100) u116 116),Z2888⟩,⟨⟨(R u1 Z408 1),Z3979,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,(R u112 Z2051 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,(R Z1390 u92 92),Z2375,Z3463⟩,⟨(R u112 (R u80 Z822 80) 112),(R u63 Z1563 63),Z2652,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3920,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,Z1225,(R u42 Z2122 42),(R u63 Z3226 63)⟩,⟨⟨(R Z643 u5 5),Z4091,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1493 85),(R u112 Z2469 112),Z3522⟩,⟨Z898,(R (R Z1628 u28 28) u64 64),Z2764,Z3786⟩⟩,⟨⟨⟨Z175,Z3940,Z175,Z175⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u121 Z2974 121)⟩,⟨⟨(R Z507 u106 106),Z4021,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1274 121),(R Z2219 u108 108),Z3317⟩,⟨⟨(R Z694 u16 16),Z4131,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1518,Z2554,Z3578⟩,⟨Z930,(R u101 (R u65 Z1698 65) 101),Z2796,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,(R u100 Z1799 100),(R Z2856 u127 127)⟩,⟨⟨Z308,Z3964,Z308,Z308⟩,(R u85 Z1168 85),Z2009,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,(R Z1362 u28 28),Z2339,Z3432⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4165,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,Z1546,(R Z2619 u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1021,(R u37 Z1873 37),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R u112 Z2057 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1447,(R u63 Z2399 63),Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1572 63),Z2660,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨(R u42 Z475 42),Z4007,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1230,(R u42 Z2135 42),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z654,Z4095,Z654,Z654⟩,Z1503,(R u112 (R u80 Z2476 80) 112),Z3540⟩,⟨Z904,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2768,Z3810⟩⟩,⟨⟨⟨Z181,Z3944,Z181,Z181⟩,Z1128,(R u37 Z1959 37),(R u121 Z2981 121)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,Z1293,(R u44 (R u42 Z2226 42) 44),Z3322⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,Z1525,(R Z2565 u58 58),Z3602⟩,⟨Z941,(R u42 Z1729 42),Z2802,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,Z1809,Z2863⟩,⟨⟨(R Z347 u69 69),Z3968,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1182,(R (R Z2033 u36 36) u48 48),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R (R Z1366 u28 28) u59 59),Z2349,Z3439⟩,⟨(R u112 (R u80 Z812 80) 112),Z1553,(R Z2642 u116 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1040 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z449 65),Z3988,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,(R u57 (R u42 Z2074 42) 57),Z3203⟩,⟨⟨(R u80 Z596 80),Z4076,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1470,(R u112 Z2409 112),Z3508⟩,⟨(R u85 (R u65 Z862 65) 85),Z1585,(R u37 (R u21 Z2716 21) 37),Z3767⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨(R u42 Z479 42),Z4011,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1239 57),(R u44 Z2179 44),Z3303⟩,⟨⟨(R Z665 u69 69),Z4099,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1510,Z2488,Z3566⟩,⟨Z921,(R u80 Z1652 80),Z2777,Z3823⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3948,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,(R (R Z1312 u28 28) u58 58),(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3328⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,Z1532,(R Z2589 u116 116),Z3617⟩,⟨Z946,(R u100 Z1751 100),(R u63 Z2811 63),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,Z1782,(R u63 Z2823 63)⟩,⟨⟨Z258,Z3956,Z258,Z258⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,(R Z1336 u92 92),(R u101 Z2317 101),Z3341⟩,⟨⟨(R Z747 u16 16),Z4155,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1539,Z2594,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1010 u28 28),(R u100 Z1851 100),(R Z2884 u64 64)⟩,⟨⟨(R Z379 u16 16),Z3976,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1191,(R u112 (R u100 Z2048 100) 112),(R Z3155 u127 127)⟩,⟨⟨Z555,Z4061,Z555,Z555⟩,Z1387,(R u112 Z2369 112),Z3456⟩,⟨(R u112 (R u80 Z818 80) 112),(R u63 Z1560 63),Z2648,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,Z1220,(R u44 (R u42 Z2118 42) 44),Z3208⟩,⟨⟨Z621,Z4088,Z621,Z621⟩,(R u85 Z1487 85),Z2426,Z3517⟩,⟨Z894,Z1606,(R u101 (R u85 Z2745 85) 101),Z3782⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,(R u121 Z1265 121),Z2214,Z3308⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1515,Z2541,Z3574⟩,⟨Z926,(R u37 (R u1 Z1677 1) 37),Z2793,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u100 Z1796 100),Z2839⟩,⟨⟨(R Z297 u69 69),Z3961,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,(R Z1340 u92 92),Z2329,Z3408⟩,⟨⟨(R u80 Z754 80),Z4159,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1543,(R Z2615 u59 59),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1015 u28 28),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2900⟩,⟨⟨(R u1 Z417 1),Z3981,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,(R u112 (R u100 Z2054 100) 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,(R Z1391 u92 92),Z2382,Z3465⟩,⟨(R u112 (R u80 Z823 80) 112),(R u63 Z1566 63),Z2654,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3921,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨(R u42 Z472 42),Z4003,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1226,(R u44 (R u42 Z2128 42) 44),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,Z1496,(R u112 (R u80 Z2470 80) 112),Z3524⟩,⟨Z899,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2765,Z3787⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3941,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u121 Z2976 121)⟩,⟨⟨(R Z508 u106 106),Z4024,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u121 Z1277 121),(R Z2220 u108 108),Z3318⟩,⟨⟨(R Z697 u16 16),Z4141,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1519,Z2557,Z3579⟩,⟨Z932,(R u101 (R u65 Z1703 65) 101),Z2797,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,(R u100 Z1800 100),(R Z2858 u127 127)⟩,⟨⟨Z309,Z3965,Z309,Z309⟩,(R u85 Z1170 85),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z544,Z4050,Z544,Z544⟩,(R (R Z1363 u28 28) u59 59),(R u42 Z2346 42),Z3433⟩,⟨(R u80 Z808 80),Z1547,(R Z2620 u59 59),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u37 Z1875 37),Z2909⟩,⟨⟨(R u65 Z441 65),Z3985,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,Z2064,Z3192⟩,⟨⟨(R u44 Z574 44),Z4073,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u21 Z1449 21),(R u63 Z2401 63),Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z1573 63),Z2662,Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,Z1231,(R (R u42 Z2142 42) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z657,Z4096,Z657,Z657⟩,Z1504,(R u112 (R u80 Z2477 80) 112),Z3546⟩,⟨Z906,(R u80 Z1635 80),Z2770,Z3816⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3945,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1129,(R u37 Z1960 37),(R u121 Z3027 121)⟩,⟨⟨Z513,Z4029,Z513,Z513⟩,Z1294,(R u44 (R u42 Z2227 42) 44),Z3323⟩,⟨⟨(R u80 Z711 80),Z4145,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1527,(R Z2567 u58 58),Z3614⟩,⟨Z943,(R u42 Z1732 42),Z2803,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,Z989,Z1811,Z2866⟩,⟨⟨(R Z348 u69 69),Z3971,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1187,(R u112 (R u100 Z2042 100) 112),(R u57 Z3124 57)⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,(R Z1367 u59 59),(R Z2353 u48 48),Z3446⟩,⟨(R u112 (R u80 Z813 80) 112),Z1554,(R Z2643 u116 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),Z3989,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u121 Z2102 121),Z3204⟩,⟨⟨(R u80 Z602 80),Z4077,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u85 Z1475 85),(R u112 Z2412 112),Z3509⟩,⟨(R u85 (R u65 Z868 65) 85),Z1591,(R u37 (R u21 Z2719 21) 37),Z3775⟩⟩,⟨⟨⟨Z146,Z3932,Z146,Z146⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z486,Z4012,Z486,Z486⟩,(R u57 Z1242 57),Z2181,(R u112 Z3304 112)⟩,⟨⟨(R Z666 u69 69),Z4100,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1511,(R u57 Z2490 57),Z3568⟩,⟨Z922,(R Z1654 u92 92),Z2778,Z3825⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3951,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1140 21),(R u37 Z1971 37),(R u121 Z3040 121)⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3331⟩,⟨⟨Z736,Z4150,Z736,Z736⟩,Z1533,(R Z2590 u116 116),Z3619⟩,⟨Z954,(R u100 Z1754 100),Z2812,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,Z1785,(R u63 Z2824 63)⟩,⟨⟨Z261,Z3957,Z261,Z261⟩,Z1154,(R u101 Z1987 101),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z531,Z4042,Z531,Z531⟩,(R Z1337 u92 92),(R u101 Z2320 101),Z3378⟩,⟨⟨(R Z748 u16 16),Z4156,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1540,Z2601,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3897,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1011 u28 28),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2885 u64 64)⟩,⟨⟨(R u80 Z396 80),Z3977,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1193,(R u100 Z2049 100),Z3158⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,(R Z1388 u92 92),(R u112 Z2370 112),Z3458⟩,⟨(R u112 (R u80 Z819 80) 112),Z1561,Z2649,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u42 Z466 42),Z3998,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1221,(R u44 (R u42 Z2119 42) 44),Z3209⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,(R u85 Z1488 85),(R Z2434 u127 127),Z3519⟩,⟨Z896,Z1608,(R u101 (R u85 Z2746 85) 101),Z3783⟩⟩,⟨⟨⟨Z172,Z3937,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨⟨Z499,Z4019,Z499,Z499⟩,(R u121 Z1268 121),(R Z2217 u108 108),(R u112 Z3309 112)⟩,⟨⟨Z677,Z4129,Z677,Z677⟩,Z1516,Z2545,Z3575⟩,⟨Z927,(R u37 (R u1 Z1678 1) 37),Z2794,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u100 Z1797 100),Z2842⟩,⟨⟨(R Z298 u69 69),Z3962,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,Z1341,(R u42 Z2335 42),Z3425⟩,⟨⟨(R u80 Z755 80),Z4162,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1544,(R Z2616 u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3901,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2906 u116 116)⟩,⟨⟨Z429,Z3982,Z429,Z429⟩,Z1197,(R u112 (R u100 Z2055 100) 112),(R Z3182 u64 64)⟩,⟨⟨Z560,Z4069,Z560,Z560⟩,(R Z1392 u92 92),(R u63 Z2394 63),Z3467⟩,⟨(R u80 Z824 80),(R u63 Z1569 63),Z2656,Z3730⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),Z1905,(R u121 Z2933 121)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,Z1227,(R u44 (R u42 Z2130 42) 44),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z650,Z4093,Z650,Z650⟩,Z1500,(R u112 (R u80 Z2471 80) 112),Z3525⟩,⟨Z901,(R (R Z1630 u16 16) u64 64),Z2766,Z3789⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3942,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),Z1957,(R u121 Z2977 121)⟩,⟨⟨(R Z510 u106 106),Z4026,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1280 121),(R Z2221 u108 108),Z3319⟩,⟨⟨(R u80 Z698 80),Z4142,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1520,(R Z2562 u58 58),Z3591⟩,⟨Z934,(R u101 (R u65 Z1704 65) 101),Z2798,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,(R u100 Z1801 100),Z2859⟩,⟨⟨(R Z323 u5 5),Z3966,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),Z2021,(R u57 Z3112 57)⟩,⟨⟨Z545,Z4051,Z545,Z545⟩,(R (R Z1364 u28 28) u59 59),(R u42 Z2347 42),Z3434⟩,⟨(R u80 Z809 80),Z1550,Z2639,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1878 37),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3986,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R u57 (R u42 Z2067 42) 57),Z3193⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4074,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u21 Z1452 21),(R u63 Z2402 63),Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1580,Z2665,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨(R u42 Z477 42),Z4009,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1232,Z2170,Z3301⟩,⟨⟨Z660,Z4097,Z660,Z660⟩,Z1506,(R u112 (R u80 Z2481 80) 112),Z3563⟩,⟨Z908,(R u80 Z1640 80),Z2771,Z3817⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3946,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u121 Z3028 121)⟩,⟨⟨Z515,Z4030,Z515,Z515⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2233 44),Z3325⟩,⟨⟨(R u80 Z713 80),Z4146,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1529,Z2574,Z3615⟩,⟨Z944,(R Z1735 u36 36),Z2804,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,Z1817,(R Z2880 u64 64)⟩,⟨⟨(R Z352 u69 69),Z3973,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1188,(R u100 Z2043 100),(R u121 Z3137 121)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,Z1379,(R u112 Z2358 112),Z3447⟩,⟨(R u80 Z814 80),(R u63 Z1557 63),(R Z2644 u116 116),Z3708⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,Z1217,(R u121 Z2106 121),Z3205⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4083,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u85 Z1478 85),(R u112 Z2413 112),Z3510⟩,⟨(R u85 (R u65 Z873 65) 85),Z1596,(R u37 (R u21 Z2720 21) 37),Z3776⟩⟩,⟨⟨⟨Z149,Z3933,Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z488,Z4013,Z488,Z488⟩,(R u57 Z1245 57),(R Z2196 u59 59),Z3305⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1512,Z2511,Z3569⟩,⟨Z923,Z1659,Z2790,Z3826⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3953,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R u121 Z3041 121)⟩,⟨⟨Z524,Z4035,Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2290 37),Z3333⟩,⟨⟨Z737,Z4151,Z737,Z737⟩,Z1536,(R Z2591 u116 116),Z3620⟩,⟨Z956,Z1757,Z2813,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
