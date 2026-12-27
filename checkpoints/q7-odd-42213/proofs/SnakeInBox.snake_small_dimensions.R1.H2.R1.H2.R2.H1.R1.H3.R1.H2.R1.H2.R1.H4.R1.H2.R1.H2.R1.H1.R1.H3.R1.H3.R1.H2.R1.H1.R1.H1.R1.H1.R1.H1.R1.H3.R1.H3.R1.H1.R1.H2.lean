import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2580333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260783) (lf 57349) (lf 57349)) (lf 123705863905425) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 110510650499205) (lf 116561118134336) (lf 110510650499205) (lf 110510650499205)) (lf 12483674284) (lf 114912455614601) (lf 16712016041)) (node (lf 46732801122309) (lf 12550824083) (lf 123709085556937) (lf 16980598971)) (node (lf 828750302635262088) (lf 35738221912093) (lf 14967070875) (lf 3211529))) (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (lf 11342749829) (lf 46734412128261) (lf 1013431976714698912)) (node (node (lf 918828892453732493) (lf 117661971955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 5436448837) (lf 140203773452495)) (node (lf 99516339626117) (lf 846777897163571348) (lf 14295916691) (lf 139104127525053)) (node (lf 3394471143134332141580) (lf 106115557138605) (lf 68725718556749) (lf 3195179))) (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 56630151028807) (lf 1892455)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 15906480269) (lf 2023635)) (node (lf 5838675991) (lf 106115288604825) (lf 120960574963860) (lf 141304358887647)) (node (lf 6375858199) (lf 1564735) (lf 139103322218653) (lf 3260741))) (node (node (node (lf 40133852209157) (lf 105564391079976) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 118211393151111) (lf 8781695141208057757862)) (node (lf 1220629) (lf 106114751783081) (lf 14966972615) (lf 141303956185273)) (node (lf 13745371906056) (lf 12819341499) (lf 1108003719927611542) (lf 141304224555201)) (node (lf 35736342732825) (lf 140200686117051) (lf 6510338135) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 1008894837687255184) (lf 141300197728417) (lf 1144036915530088654)) (node (node (lf 92919001391241) (lf 1572928) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 1044945627757707400) (lf 1941613)) (node (lf 86321931657363) (lf 32988906012708) (lf 1008921229322191048) (lf 2072701)) (node (lf 102814874558611) (lf 68723570810925) (lf 53332555817045) (lf 3326229))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 13758963909) (lf 1153045214430625952)) (node (node (lf 113809185431687) (lf 136353669906516) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 7315497029) (lf 139654017630414)) (node (lf 6641530511650192507012) (lf 3422871575) (lf 981902380739747986) (lf 1139548160517701820)) (node (lf 121506840682645) (lf 139101174472877) (lf 105181121517887267174711324) (lf 3326251))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 126455515504774) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 6376005711) (lf 2056371)) (node (lf 5838659591) (lf 864792845361676440) (lf 1761367) (lf 9445881521099733975230)) (node (lf 1318945) (lf 4362592303) (lf 139103053652125) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 1035941177416278150) (lf 1908841)) (node (lf 29139004465171) (lf 106114751766673) (lf 16040714383) (lf 136905708339384)) (node (lf 84122774184073) (lf 12550824091) (lf 6376104027) (lf 1157564758855778496)) (node (lf 53330676293661) (lf 1581121) (lf 69825364451415) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342715) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 9445602264933595545776) (lf 53332622934096)) (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 745549) (lf 15906480301)) (node (lf 117108525670547) (lf 101716973740197) (lf 5839167571) (lf 68727664771132)) (node (lf 119859250954395) (lf 95509714830349899919622172) (lf 51133398294557) (lf 3227941))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 13490495621) (lf 15906709669)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 7449468967) (lf 14832771277) (lf 1007699)) (node (lf 1677910035) (lf 3355754518) (lf 50583239802900) (lf 69826438225983)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 139103053766869) (lf 3178813))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 57727112241189) (lf 12027736550504854511622) (lf 468430992672604198)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 5302181903) (lf 1126035161941164210)) (node (lf 118207768879239) (lf 1116998273120665752) (lf 47834259308566) (lf 141304359002361)) (node (lf 6509830173) (lf 69823350956079) (lf 9298154428528259072156) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 109963242962996) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 44535120453641) (lf 66527500509225)) (node (lf 29139004497941) (lf 1466419) (lf 53331750395977) (lf 8389615707)) (node (lf 88520954912905) (lf 35738222026781) (lf 8255168603) (lf 3195139)) (node (lf 53330676293649) (lf 35738289143840) (lf 6376054863) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 9445602263833815416992) (lf 53332488618016)) (node (node (lf 95118293082253) (lf 1638472) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 1794253) (lf 69826438291535)) (node (lf 117108525703317) (lf 103916265447573) (lf 5839151123) (lf 141304224768189)) (node (lf 33537319477269) (lf 139101174472891) (lf 53332555767837) (lf 3211559))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 6912532487) (lf 14295801989) (lf 129757943185572)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 15906480325) (lf 679987)) (node (lf 204823) (lf 136902151184565) (lf 121510330785941) (lf 69826371108926)) (node (lf 4228128791) (lf 9298023808194401697948) (lf 139103322218709) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 136349911810076) (lf 22541666164743) (lf 22541666164743)) (lf 468396903785332744) (lf 127008023060679) (lf 127008828350631)) (node (lf 12013723795) (lf 35737416605713) (lf 14027448519) (lf 17114783975)) (node (lf 13745439023113) (lf 8254890043) (lf 122609976533143) (lf 141304358969537)) (node (lf 4362346513) (lf 8523341883) (lf 69825498701915) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 1474612) (lf 110511187370119) (lf 110511187370119)) (lf 163831125229612) (lf 468418346611146760) (lf 136904835915977)) (node (lf 46732801155093) (lf 483379) (lf 12396644407632502292496) (lf 8255135803)) (node (lf 720660063086346376) (lf 68723570860061) (lf 16846135515) (lf 3293443)) (node (lf 106113677893777) (lf 106115691389089) (lf 140202833862875) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 141300197728441) (lf 140202699579599)) (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 1044949476249747652) (lf 15638012073)) (node (lf 83417800140907063963435012) (lf 102266662445202) (lf 114912724066449) (lf 17114816731)) (node (lf 1946378259) (lf 68723839311917) (lf 14698569883) (lf 3178773))) (node (node (node (lf 11074084997) (lf 126453501706256) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1459208065542299652) (lf 1153045214564941984)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 6241787981) (lf 140203773452463)) (node (lf 117108525670533) (lf 828761849185206420) (lf 14698602707) (lf 1153060609606910172)) (node (lf 88521223397525) (lf 106115557138589) (lf 51132995575837) (lf 3244331))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 56630687899719) (lf 57731273482279)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 8707854109071898083468) (lf 2023603)) (node (lf 188435) (lf 136902151184553) (lf 117112082825364) (lf 141304358756543)) (node (lf 6375858191) (lf 4362592315) (lf 139103053717709) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 127007486173319) (lf 9076843046387410583718)) (node (lf 15944596496403) (lf 97318524493969) (lf 16040714439) (lf 140754200477928)) (node (lf 17593863946248) (lf 12685107355) (lf 1108007568553853078) (lf 141303956119745)) (node (lf 53328528777241) (lf 140200686117039) (lf 69825498701903) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 1008911880453062800) (lf 141300197695649) (lf 1843297)) (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 4094009381) (lf 1044949476249747592) (lf 200118431744044)) (node (lf 99516071190675) (lf 32988906012692) (lf 941365585509941392) (lf 68727731888189)) (node (lf 120407060603027) (lf 68723570810909) (lf 68725987057755) (lf 3326235))) (node (node (node (lf 13221601413) (lf 139647641436176) (lf 13221601413) (lf 13221601413)) (lf 810742502202318980) (lf 112713432342661) (lf 23757373539)) (node (node (lf 113811198713999) (lf 138552693194836) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 5167947789) (lf 131407076245678)) (node (lf 7822122132367603810436) (lf 4228177943) (lf 1744981) (lf 1153060608667254972)) (node (lf 121506840682637) (lf 139101174472861) (lf 123709890978005) (lf 3178801))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 56630687883271) (lf 61029808136231)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715618958) (lf 7449747535) (lf 1859795)) (node (lf 712727) (lf 1116998273120764072) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 2214830105) (lf 532543) (lf 8265136760400524181660) (lf 3293511))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 1035945575865442438) (lf 66527500755017)) (node (lf 46731190509587) (lf 106114751733905) (lf 1712209) (lf 140754200363192)) (node (lf 101715094462613) (lf 9224227824150620029082) (lf 6241869907) (lf 1157563659344150720)) (node (lf 35736342700049) (lf 35738356260897) (lf 6376087639) (lf 3162467)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 9445602264933595545760) (lf 53332622934048)) (node (node (lf 7379454317793297612932) (lf 117661166649416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12685025453) (lf 745551) (lf 139104127393965)) (node (lf 117110136283283) (lf 101716973740181) (lf 6107603027) (lf 68726725247036)) (node (lf 119859250946194) (lf 95509714816837451367415836) (lf 68725718605853) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751782919) (lf 14295867589) (lf 15637979301)) (node (node (lf 2951695242168969052172) (lf 1753174) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228243471) (lf 15906513101) (lf 1007667)) (node (lf 1677910035) (lf 4161060886) (lf 46734747664404) (lf 69827176546398)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 121510733455517) (lf 3244349))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 118211393167559) (lf 495453140528185382)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 7449862223) (lf 17114800375)) (node (lf 83573018345606) (lf 1531963) (lf 51682885550102) (lf 141304359002337)) (node (lf 2214797329) (lf 8523358271) (lf 9298167940976408625308) (lf 3244363))) (node (node (node (lf 92918464454791) (lf 116560312827956) (lf 92918464454791) (lf 92918464454791)) (lf 8560118005452542083208) (lf 468418346611163204) (lf 16712016103)) (node (lf 46731190542357) (lf 434227) (lf 53331750395921) (lf 8389615675)) (node (lf 101715631349909) (lf 68723839311931) (lf 4501428942933745877018) (lf 3227907)) (node (lf 88521223381137) (lf 35738289045536) (lf 8523604055) (lf 3342691)))) (node (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (lf 11611218085) (lf 1613893) (lf 141302345474257)) (node (node (lf 112710479126669) (lf 136352864600136) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 1794255) (lf 69826438291503)) (node (lf 99516071190661) (lf 101716973625493) (lf 12470404365078758055954) (lf 141304224653533)) (node (lf 51129505521685) (lf 103916399665309) (lf 68725987057741) (lf 3227943))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 10847144907794660253702) (lf 954875284611965060) (lf 127558517031076)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 13758931085) (lf 67076786634802)) (node (lf 5838675991) (lf 101716973658265) (lf 117112149942421) (lf 141304358985967)) (node (lf 6375612439) (lf 9298023808194401632412) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 468400752277372936) (lf 118210990497927) (lf 131407143297191)) (node (lf 12013756563) (lf 35737416572945) (lf 14966989007) (lf 17114783959)) (node (lf 18143619751945) (lf 4228341787) (lf 1108007568553951430) (lf 141304358772929)) (node (lf 6509830161) (lf 516143) (lf 6510338139) (lf 3178833))) (node (node (node (lf 110512261111943) (lf 138550545711156) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 114912455614661) (lf 136904835915945)) (node (lf 29139004465157) (lf 417811) (lf 123709085573321) (lf 13946306041455445753914)) (node (lf 828750302635278484) (lf 35738221977645) (lf 14832853147) (lf 3326211)) (node (lf 123705863938193) (lf 141300197744817) (lf 123710025162959) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 123708011454609) (lf 106115557105825) (lf 1008928926708973774)) (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 936859236700815496) (lf 136904835670185)) (node (lf 83418980732527781374738436) (lf 1482805) (lf 123709085556881) (lf 17114816699)) (node (lf 3959660571) (lf 68723839311901) (lf 9224371956933029675162) (lf 3227925))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 12148121765) (lf 1459212463857246212) (lf 9445746397716005126304)) (node (node (lf 1171471) (lf 126458065109076) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 7315529805) (lf 131407143362735)) (node (lf 117110136348821) (lf 846776247694688404) (lf 14430134419) (lf 1153060609606910140)) (node (lf 103914654638235) (lf 139101174472885) (lf 68725718556701) (lf 3260715))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 10134560903) (lf 10134560903)) (lf 95668787273862) (lf 47833655336967) (lf 57731273252903)) (node (node (lf 3422724115) (lf 1884262) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1695823) (lf 2056419)) (node (lf 5838659603) (lf 136902151184537) (lf 990909030104334484) (lf 9445881521099734106334)) (node (lf 423372451980984334) (lf 4362592315) (lf 121510330736797) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 127008023044231) (lf 9076870068535266164902)) (node (lf 29138736029715) (lf 106114751783057) (lf 13893165199) (lf 1153058410315186360)) (node (lf 17593863929864) (lf 16845873339) (lf 9076798001593970114710) (lf 1157564759124410592)) (node (lf 35736342732817) (lf 105565935583406) (lf 6510338127) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3277179) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 141300197630113) (lf 53332690051105)) (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 1044949476249731208) (lf 16980484301)) (node (lf 117108257235091) (lf 29140413874196) (lf 1008921229322190992) (lf 68727664902236)) (node (lf 102265051635858) (lf 68723570745373) (lf 53332555816989) (lf 3178789))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 14295834821) (lf 1892579)) (node (node (lf 113261375774854) (lf 139652204838996) (lf 113261375774854) (lf 113261375774854)) (lf 4228243495) (lf 7315628109) (lf 139654017433774)) (node (lf 7822230220957683957892) (lf 4161159206) (lf 51132995510293) (lf 2089087)) (node (lf 121506572181645) (lf 103915996946589) (lf 139103322218715) (lf 3211569))) (node (node (node (lf 11208417415) (lf 109961632350236) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 12027664488512367419398) (lf 495453140528414790)) (node (node (lf 3025491222364862709779) (lf 2064508) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 6375989319) (lf 1859763)) (node (lf 5838659591) (lf 1116998273120764056) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 2214830097) (lf 8523358271) (lf 9298167940976811344028) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 139649252048936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 1646665) (lf 66527500754985)) (node (lf 46732801122323) (lf 864788446912544936) (lf 53331750412361) (lf 2056315)) (node (lf 88520954929289) (lf 1548349) (lf 8255152219) (lf 3162371)) (node (lf 53328528744465) (lf 35738356162593) (lf 8523604059) (lf 3195235)))) (node (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (lf 1315075283132653572) (lf 9445602264933595480224) (lf 436900847076114464)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 181425459019852) (lf 138554371571884)) (node (lf 86321931657349) (lf 103915996995749) (lf 5704933395) (lf 141304224768237)) (node (lf 1286173) (lf 106115557187765) (lf 53332555767885) (lf 3326245))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 6912548903) (lf 117111747289221) (lf 15906414757)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 14027432077) (lf 811091)) (node (lf 47830433718291) (lf 106115288703145) (lf 50583239688212) (lf 69827176546366)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 139103053766813) (lf 3277117))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 216195324652584968) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 14161191059) (lf 139654889193596) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 7449731087) (lf 16712130791)) (node (lf 117657878806662) (lf 4228358203) (lf 423386199232135190) (lf 141304359002305)) (node (lf 4362346521) (lf 516155) (lf 1826911) (lf 3260747))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034107016) (lf 468414498119122952) (lf 15638257865)) (node (lf 29138736029701) (lf 3959857203) (lf 53331750363153) (lf 8523833435)) (node (lf 101715094446217) (lf 33539064504349) (lf 14967087323) (lf 3252619)) (node (lf 106113677893785) (lf 35738154827808) (lf 8523604047) (lf 3178861)))) (node (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 46734412161093) (lf 141302345474209)) (node (node (lf 112710479093893) (lf 138551887888456) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 14631420108) (lf 1648378493358686254)) (node (lf 117108257235077) (lf 103915996881045) (lf 14430150867) (lf 141304224653501)) (node (lf 51131384602653) (lf 139100906021045) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1630279) (lf 129757540286628)) (node (node (lf 7674638256168252850312) (lf 1835104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 15906611405) (lf 2056439)) (node (lf 1677910023) (lf 136901614280873) (lf 121510330671253) (lf 141304358985951)) (node (lf 6375858209) (lf 9298010295745849426076) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 139648446742556) (lf 40134925950983) (lf 40134925950983)) (lf 468400752277356552) (lf 127007083520135) (lf 9076870068535266394310)) (node (lf 14161240211) (lf 11215841098488869093392) (lf 16040730831) (lf 16577781975)) (node (lf 144128933447761928) (lf 8254906427) (lf 999917328870719638) (lf 141304224751841)) (node (lf 6510092321) (lf 8523341871) (lf 53332690001999) (lf 3244369))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 110514274869385) (lf 128108608430249)) (node (lf 46731190509573) (lf 12550840499) (lf 114912858284177) (lf 17114833147)) (node (lf 828746454143238280) (lf 35738221977629) (lf 14967070931) (lf 3350935)) (node (lf 123708011454621) (lf 141300197744801) (lf 140202833862871) (lf 3211631))))) (node (node (node (node (node (lf 141838207991812) (lf 3252619) (lf 141838207991812) (lf 141838207991812)) (lf 864779649611399312) (lf 141300197728433) (lf 1144037465621479630)) (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 8560226109437932765320) (lf 1117020816129196200)) (node (lf 83418980840616371454885892) (lf 33538661720085) (lf 123709085524113) (lf 1144052860663316666)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 1810525) (lf 3277077))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 96216999387271) (lf 1736788) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 6241755205) (lf 140203773255855)) (node (lf 117110136283269) (lf 846777897163456660) (lf 14698569875) (lf 1153060609606779068)) (node (lf 103914654638229) (lf 106115557073053) (lf 105181121531399715726917660) (lf 3309867))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 126455112851590) (lf 56629748359175) (lf 61029808365607)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 12819226767) (lf 5436465223) (lf 2056403)) (node (lf 188423) (lf 136901614182553) (lf 120960574849172) (lf 9445881521099734106302)) (node (lf 423372451980951566) (lf 69823350956091) (lf 139103053717661) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 1376296) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 963883583378350214) (lf 9076870067985174806694)) (node (lf 46730922074131) (lf 106114751766697) (lf 16040845519) (lf 140754200477880)) (node (lf 88520954929301) (lf 12819325083) (lf 1794139) (lf 1157564759124213952)) (node (lf 53328528777233) (lf 139650796044462) (lf 8523620447) (lf 3342685)))) (node (node (node (node (lf 9798992004) (lf 3309947) (lf 9798992004) (lf 9798992004)) (lf 29140078370853) (lf 7121298999747529801888) (lf 53332555735073)) (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 647245) (lf 16980484269)) (node (lf 99516339626131) (lf 32988905898004) (lf 1728595) (lf 68727664902204)) (node (lf 119857237680274) (lf 95507501207548606221221916) (lf 68725718605909) (lf 3195173))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 3154452519) (lf 117111478853765) (lf 15906709701)) (node (node (lf 26940249612297) (lf 123159664394326) (lf 26940249612297) (lf 26940249612297)) (lf 3154436111) (lf 14027432133) (lf 1007715)) (node (lf 1237015) (lf 4161159190) (lf 50583239802948) (lf 69827243532351)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 123709890977949) (lf 3244337))) (node (node (node (lf 13355901063) (lf 116558702215196) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 12027736546106405347334) (lf 495453140528414758)) (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 7449731143) (lf 1728691)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 4362346525) (lf 4362592303) (lf 9298167940976811278492) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 105565196386356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 40136939708425) (lf 57731273269289)) (node (lf 15944596496389) (lf 797232803100295312) (lf 53331750412305) (lf 8523849851)) (node (lf 101715631349911) (lf 35738222026805) (lf 6376087635) (lf 3187075)) (node (lf 53330676293657) (lf 35738289143856) (lf 69825364418639) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 98965710602256) (lf 4630585349) (lf 4630585349)) (lf 1315079681447600132) (lf 9445602264933327044768) (lf 53332622835744)) (node (node (lf 95117487743109) (lf 126457259802696) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 1695949) (lf 1957999)) (node (lf 99516339658901) (lf 103916265447589) (lf 6107619411) (lf 141304224768221)) (node (lf 51131384569883) (lf 106115557187741) (lf 68725987057749) (lf 3162407))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 6912598055) (lf 13758931077) (lf 129757943185604)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4058562945784431820814) (lf 14832738501) (lf 811059)) (node (lf 1677910023) (lf 106115288703129) (lf 121510330785989) (lf 69827176415294)) (node (lf 4228128795) (lf 9298023808194401697964) (lf 123709890928845) (lf 3309885))) (node (node (node (lf 13745036271623) (lf 1277980) (lf 13745036271623) (lf 13745036271623)) (lf 468400752277372964) (lf 113812943986823) (lf 128108608413863)) (node (lf 10403111059) (lf 26941055115281) (lf 4058707078566841466894) (lf 16712130775)) (node (lf 1253401) (lf 4094124083) (lf 118211661586583) (lf 141304358969569)) (node (lf 6509830169) (lf 8523341883) (lf 53332690034775) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 126455917625396) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 468418346611163144) (lf 15638257833)) (node (lf 46730922074117) (lf 3557187603) (lf 12396576851988690042896) (lf 8523833403)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 14832853203) (lf 3260675)) (node (lf 123705863938201) (lf 106115691421857) (lf 123710025195735) (lf 3244397)))) (node (node (node (node (lf 9463472261) (lf 117657408552976) (lf 9463472261) (lf 9463472261)) (lf 12148088997) (lf 46734143692805) (lf 1153045214564942032)) (node (node (lf 918828891648401540) (lf 139651399532616) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 1679437) (lf 1648386740299874350)) (node (lf 117110136316053) (lf 846777897163571364) (lf 14698586323) (lf 141304224522429)) (node (lf 51131384569877) (lf 139100906021021) (lf 68725987057693) (lf 3162411))) (node (node (node (lf 4764917767) (lf 1245208) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 47834058006599) (lf 129757942939812)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 14832738445) (lf 2023651)) (node (lf 47830433718279) (lf 136901614280857) (lf 120960574963908) (lf 141304358953199)) (node (lf 6375858203) (lf 9298023808193998979228) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335525) (lf 127008023109831) (lf 9076870068535266394278)) (node (lf 7748434236364146507923) (lf 11215908654132681342992) (lf 14027448463) (lf 2039929)) (node (lf 17593863946260) (lf 4501284810151336230938) (lf 1108007568553951382) (lf 141304224751809)) (node (lf 18143888220177) (lf 1040447) (lf 69825498701911) (lf 3227987))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 128107132035271) (lf 16712016073)) (node (lf 46732801187861) (lf 12148170899) (lf 123709085573265) (lf 16980599003)) (node (lf 828750302635278472) (lf 68723839311925) (lf 16846151899) (lf 3178761)) (node (lf 106113677861009) (lf 106115557171377) (lf 140202833862863) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e0e783cb07e1 0x153246cc4430a99 0xc9a46dc4490bba 0x1cda46ec121043a) (w 0x23861ef88df8dde 0x6ba471c5110a9d 0x14ba472c2990536 0xa02473c70d0d62)) (q (w 0x1cda1f0c3e107c6 0x21400748e98d62 0x1d6c31448eb80f2 0x23be2f0855291db) (w 0x23c617980f90615 0xe8c479c3370641 0x1b6c301855a91eb 0x194435b833091ef))) (q (q (w 0x23ee221855291f3 0x238247ec0f902bd 0x8bc19648ff8bce 0x1e8c10a827907ba) (w 0x1dcc3b787750f1a 0x57a480c0070eda 0x87c19249038282 0x2e2482c6cf0a76)) (q (w 0x241e24e80a30152 0x242636086c70e89 0x68e0d180d10319 0x6c40da83630325) (w 0x2436359832e9217 0x1ae42a7490f8e6e 0x244e088800e9223 0x245629f8541005e)))) (q (q (q (w 0x245e39186c70a81 0x52c48cc2f3065d 0x247637e87229237 0x157a48fc5110a61) (w 0x1b7423449218db6 0x1c42491c55d0abe 0x9a419049258dde 0x52c2a84927864a)) (q (w 0x153a495c5111253 0x24b6288814b0be6 0x15762ae86c10ac5 0x150a2b1c5fb08a6) (w 0x24c6093892f885e 0x23ba499c0f10615 0xd1c43048ef8276 0x1d4448e49359116))) (q (q (w 0x1d7c3ae8884926f 0x23043b1888c9273 0x1af4391493b9272 0xcec19b8860927b) (w 0x1bf43aa8726927f 0x250e08f85409283 0x22324a2c3451269 0x223a4a3c7590ea2)) (q (w 0x251e4a388d50ebe 0x21a24a4c80b0fa1 0x24d649a89450682 0x25024a2c6fd0e4d) (w 0x1d6c311494b874a 0x253e3a886e2929b 0x1baa029c45b00a5 0x1a0c43f49518d0a))))) (q (q (q (q (w 0x1a0c31b495390c2 0x255e22c866292ab 0x1cca4acc4590ac1 0x14fa4adc54d0d62) (w 0x1bf4392495d884e 0x258622d855c92bf 0x25124b1c3cd0e6d 0x47c42749658ea6)) (q (w 0x1b0c19049679092 0x25ae173828092d3 0xcb24b6c3e11159 0x151a157c2b3055e) (w 0xbcc18642b3884e 0x21bc1a0885e92df 0x47c4564971927e 0x47c453497390fa))) (q (q (w 0x1fa43eb497590f2 0x25de13c84950f4e 0xc824bcc6d70dcd 0x25f6089897b85fe) (w 0x256a4bfc113001d 0x3a268c4d109aa 0xe9439344d588b6 0x9e43be87a892b7)) (q (w 0x260628e85408f53 0x8644c1c3e10821 0xec43934985874a 0x26263808280930f) (w 0x259c08b811910e5 0x262e2e3854092cf 0x16cc4c6c5c50939 0x1224257848a931f)))) (q (q (q (w 0x264e14882809323 0x109c2e281110a8d 0x1b4c3a886e4932b 0x21d4101886e932f) (w 0x22bc10188829333 0x7dc0fa88849337 0x267e2888532933b 0x1cda4b0c5f712c1)) (q (w 0x1bfc2c246f58dea 0x268e2da849c9343 0x9e24d2c6b90a65 0x1b4c37347a78f4e) (w 0x26a62dc8964934f 0x261a4d5c57b0c45 0x12dc24e49ad8b82 0x62c2c249af8aea))) (q (q (w 0x23a42a7418b8a4e 0x26ce0a7800e9363 0x45c0c049b582a2 0xeac20c49b783ea) (w 0x9fc18149b983ea 0x26ee1a18339048a 0x26f62cf838b0e21 0x25fa48ac98f1229)) (q (w 0x10cc24e497f824e 0x12340118324937f 0x151c2e184b10776 0x148424e800f084e) (w 0x1b424e0c6cf0a3e 0x3c24e82ff0af2 0x150c2a0842f084e 0x151a4e0c97f1382)))))) (q (q (q (q (q (w 0x3c2e284270246 0x245428f8521093a 0x27162e282b29387 0x151a4e3c51f093a) (w 0x23ac213848d0962 0x272628f8521093a 0x27244e5c42d0a85 0x2736086800e9393)) (q (w 0x27264e489cf823a 0x5fa4e8c08b02f1 0x15e42e749d38116 0x150c2a08915086a) (w 0x150c4d7854093ab 0x1c1a4ebc9cf135f 0x1cf613f857f0e7a 0x276628e89d70abd))) (q (q (w 0x26d24edc4b30c6d 0x275628e816b13aa 0x150418187170da1 0x14744ec816b029e) (w 0x277e1e683f293bb 0xcb24f0c4330a7d 0x26bc49149e3879a 0x279e08a818093cb)) (q (w 0x27224f4c4b90d29 0x272632b805108aa 0x271a4f5c42d0c75 0x9fc4e08915024a) (w 0xce419e824504f6 0x33c00749c18dd2 0x36406989e4938f 0x26ee28e83491376)))) (q (q (q (w 0x1c1a4f0c5c313c1 0x77430949e584fe 0x12544a487fc93db 0x24524f7c69d1293) (w 0x27c602884670a3a 0x278c4f9c6b312c5 0x277a4fbc5df13eb 0x1bf43a249f983ba)) (q (w 0x27f60a5833093f7 0x1dca409c0671025 0x1c3d189ff900e 0x1dbc3de84249403) (w 0x1a52501c4950f9e 0x281631b863b053a 0x1a5414b829d04e9 0xe741d78280940f))) (q (q (w 0x282e1e988de9413 0x125400389ff0fa5 0x283600e825893ff 0xc22507c4391409) (w 0x177c2a64a1185e6 0x285634686369427 0x1b4250bc68d0c71 0xcb250cc3010e02)) (q (w 0x89418f4a1b85e6 0xe7c1d98280943b 0x268e2e489a2873f 0x27a23bdc77d0ef5) (w 0x18e413a863b052e 0x1c323bec33d043e 0x1441224a1f8d12 0x288e0ee83f29443))))) (q (q (q (q (w 0x28963b787bd0845 0xd22513c4950f9e 0x43c4bd4a298622 0x28ae377870c92f7) (w 0x1b42516c3cd1435 0x3fc2984a2f8dfe 0xcb2519c5991463 0x127251ac2f307be)) (q (w 0x1b543714a378d1a 0x153251dc6571473 0x1c141404a3d8a22 0x29060a08552947f) (w 0x4ec0b14a438bbe 0x58a523c1d7148b 0x1b543724a49825e 0x293607988489497))) (q (q (w 0x1dce3ba8773000d 0x1dd6344820d0c7d 0x293e16082b90821 0x294618686b90a61) (w 0x58a529c5e70c25 0x4bc1994a5580c6 0x2966018822a94af 0x201252dc37f0e21)) (q (w 0x202c3b84a5d8f52 0x297e34e80070ffa 0x1a2a530c4a90e19 0x12543e7876f0fea) (w 0x299617f800e94c7 0x25ba533c23f0501 0x287c31b4a6981f2 0x14d2535c5970dde)))) (q (q (q (w 0x106c2cb887901f2 0x280413c4a6b94d6 0x196432b8a6a9403 0x8a45324a6b907e) (w 0x10ea532c3270642 0x18ec0128a6d8972 0x1df610f877d0c72 0x1b44383827f0489)) (q (w 0x10ec29282ff0932 0x18dc31c8031001e 0x165c50f4a6f80a2 0x87c5374a1f8dde) (w 0x1cb45358a1f0c72 0x14ac32c86570daa 0x95250fc70908b2 0x1a4412825585b6))) (q (q (w 0x22244338a6b9132 0x29c616182b90172 0x29bc38287590502 0xbfc25784bb0da2) (w 0x3c21d80930a4a 0xc4106821f044a 0x14411686370c72 0x13042598a7094df)) (q (w 0x1d6438286950502 0xbfc36888cf045a 0x8a400780930a4a 0x1c24028820d044a) (w 0x91413d869494e3 0x1df4538863b0972 0x1df6384805114de 0xdfc07c86b30615))))))) (q (q (q (q (q (q (w 0x165c4448a5b94b6 0x233a538c87914df 0x1df45388a738eb2 0x196432b86d5143e) (w 0x28ec22c852b107e 0x1e8e3d182788efb 0x1c3250fc6b70659 0x1252538c5310d62)) (q (w 0xe5414047d38fa6 0xeb41cd828094eb 0x1c4253cc84b14ef 0x29f62978a7b8d62) (w 0x233c53fc7511199 0x2a0e34886389503 0x195c36a8a810dc5 0x28a612f8a28950b))) (q (q (w 0x12bc25d80930171 0xb6c41286370062 0x219c44481ef13be 0x127412282c30572) (w 0x14436a86d10dfe 0x2a1422f86590cae 0x1d7c12f8a290efa 0x2a1e41f84591476)) (q (w 0x18da544c0f31099 0x2a1c292800f0062 0x2a1e32c865700a2 0x1c543688523146d) (w 0x196436a8a29150e 0x28a651d875f08be 0xc82049c0230125 0x28a43744a878532)))) (q (q (q (w 0xc32514c6570daa 0x4e447e4a8b81f2 0x1dbc3c68214951b 0x1b92547c0070eda) (w 0xcf43744a918686 0x293607c8a4c9527 0x127206dc0db0605 0x75c5464a95942e)) (q (w 0x2a5e04a81b4951b 0x2a5254cc2f10649 0x1a3c31c4a958a46 0x2a7609c83329537) (w 0x2a7e0f781e31095 0x248a550c6b30e6d 0xf344fa85d514ae 0x1b54371875f1112))) (q (q (w 0x116432b8051045a 0x2a543be8a8508be 0x117c32c86571452 0x28a62ca852e9247) (w 0x1dbe3b7876d000d 0x2332542c3df1539 0x14c23bec77d1246 0x5042a849238b32)) (q (w 0x1c512876c952b 0x28962cc86128edb 0xcc2551c43d11dd 0x17543094aa58272) (w 0x2aa655188b2954f 0x9523bec83f0efa 0x23fc45c425580c6 0x207c12a88830eb2))))) (q (q (q (q (w 0x83400780290172 0x8b4190832705fe 0x14ba12ac2b90586 0x4f40b14aab8836) (w 0x2abe3af8888955b 0x1d1a558c3cb0665 0x4e441f4ab38dfa 0x284e2888a12956b)) (q (w 0x233a55bc9f71165 0xbcc1984ab98bbe 0x2af63be88a69577 0x27d255fc3d307e1) (w 0x1d7c444822d0bce 0x178445c49f59476 0x1c244fa8a809583 0x11544e049f59476))) (q (q (w 0x196432b80510daa 0x2b0e012800e9383 0x2a4a562c521001d 0x3a549c6570daa) (w 0x1ae41984ac78452 0x2a4c4334ac98aa2 0x2aa6554883e9597 0x3c566c4390c75)) (q (w 0x2b22568c2ff159f 0x2b564598ad38282 0x245437483390775 0x1b54554845f0a3a) (w 0x9ec4fa865700a2 0xbfc0a94aa984fe 0x12742bc86d115af 0x15042a1855f096e)))) (q (q (q (w 0x1b5422f851d135e 0x26be028897f0cb2 0xc9456cc031001d 0x15042a386cf0a42) (w 0x2b6e554805112fe 0x2e2568c31115a1 0x222453580bd0356 0x2b44192820d0126)) (q (w 0x8b456d85cf14ca 0x25fc41f86590cae 0x2b2c30589f51526 0x125c55482b90586) (w 0x26bc23384d90936 0x9520d5c0511382 0xc9c04988cd1546 0x13640d58339149e))) (q (q (w 0x270455489af08ce 0x2a4c028897f107e 0x2a4c1228acb13ea 0x24e3be88a700a2) (w 0x215a0d5c0f502c9 0x233212ac051122a 0x95628e8255137a 0x26ec1a189e31119)) (q (w 0x1acc37686ef0da2 0x117c28e86e904aa 0x14411686d508b2 0x24c4fa86590cae) (w 0x290c45b4255957a 0x20fc4fa825511fe 0x270c2334255887a 0x1acc38842c380a2)))))) (q (q (q (q (q (w 0x27c248ac30b0efb 0x2b52161c2c308b2 0x117c41f822d087a 0x2ac2161cabd0586) (w 0xb0c42b49af8272 0x20fc179837f1266 0x26ee09783308587 0x222412a82c31501)) (q (w 0x151a12ac25514e6 0x10b429f42c38872 0x24c12a88789383 0xcfc43c40939476) (w 0x1ba24e1c09304ab 0x270e4e186570daa 0x285c4f8ca590c6d 0x10ec31d49f58d1a))) (q (q (w 0x1b44181800b0456 0x293e4fa849d0dfe 0x2f405a84b50a11 0x2996291849c8a13) (w 0x9fc4ee89f5149e 0x1b8c1a3824504f6 0x14436a845f0dd2 0xc1404986590cae)) (q (w 0x8b455b46599386 0x2abc37149dd8cb2 0x277632b86d513ba 0x233a4fac3cb1435) (w 0x13844ee8a8113f6 0x14436a865908ce 0x27d44a346598cb6 0x27dc22c88b2928f)))) (q (q (q (w 0x195c36a86e3128e 0x277611689c30cb2 0x27744418a131101 0x1b8c1a289c9128e) (w 0x8b432c84590dd2 0x24c32b843d0daa 0xc2a32cc8cd1386 0x27261c5894781fe)) (q (w 0x1a724eec1d10c25 0x132c15a8a1394ba 0x29761a386e8949f 0x2762535c51d0abd) (w 0x23fc32c49d988be 0xd144fa888e94e7 0x1ba45398093045a 0xeda539c6570daa))) (q (q (w 0x23c0c043b786c6 0x2a8e16d83f49527 0x1784554c14b0aa5 0x1d6421e8883155f) (w 0x8b44fa4ab794e6 0x1bb43884ab7956e 0xd1c12282c10e9e 0x2af62cb837f0dd2)) (q (w 0x165c55e85d513d9 0x27543a74abd80a2 0x91416089d913ae 0x1b54374851d068e) (w 0x182c32d865700a2 0x117c04986590e12 0x229c55e888893ab 0x29cc3ac8ab713aa))))) (q (q (q (q (w 0x24c32d86570daa 0xcfc37440938cb2 0x270a4eac8790cb3 0xe8453a40938126) (w 0x275e11483229387 0xefa4ecc43b1409 0x1b8a1dcc3b904fa 0x24e36a86570126)) (q (w 0x18e21dfc4b90c71 0x195e34a8a0514b2 0xfd252cc1d502c5 0x8c2464a7386fe) (w 0x2ade28e854294eb 0x233c55ec7571179 0x258a51dc0931476 0x16943884acb8be6))) (q (q (w 0xf3454e4ad18716 0x2b6e33f86ea95ab 0x2b7622185f30aa5 0x2b7e2a886b50c99) (w 0x105c20982e51385 0x2b8e2d2891e95c3 0xba41f04ae581e6 0xc7a573c4130832)) (q (w 0xa5c39286c90522 0x2bae2d2853095d3 0x19cc576c62d0cc5 0x1a8c1404aef8daa) (w 0xafc14982ee95e3 0x25e2579c4170826 0x17ec2ad4af58ec6 0x148c2fb855a95ef)))) (q (q (q (w 0x1064148832695f3 0x1a4031881a95f7 0x2bfe33986e495fb 0xe5e1cb83a70501) (w 0x106257fc6d515fd 0x138c3564b0183fa 0x2c1614d81b49607 0x2c1e34c869b12ed)) (q (w 0xc8a584c6b50ca1 0x2c2e08d81810046 0x18a2586c5f311c1 0x2c462de8b0f8a02) (w 0x2c4e2fb85af0c45 0x150a58ac08513cd 0x840bd46338c66 0x161c2a34b1782fe))) (q (q (w 0x1b5433986e89633 0x2c7608b83269637 0x154258fc2b9082d 0x8c1934b219612) (w 0x19b444b4b238042 0x1a2431e4b258ce2 0xb040268244964f 0x22cc22188989653)) (q (w 0x264e15d89929657 0x264a596c0490cc5 0x1064190832705fa 0x2cc608f8542965f) (w 0x198a599c6cd063d 0x106c23c4b358db2 0x2ce63668322966f 0x1d1a59dc51d1661)))))))) (q (q (q (q (q (q (q (w 0x12cc3144b3d857e 0x1dee3bd8006967f 0x15725a0c5f70ab9 0xa5c31e4b438bfa) (w 0xdb41e08412968b 0x2d262218550968f 0x22b445c889f0a22 0x2d3622e848a9697)) (q (w 0x2482543ca870645 0x240aa4b4f8bfa 0xb6c4124b518016 0x2d5601481b496a7) (w 0x4aa5abc6ef1595 0x1502095c00d0012 0xe641404b598b72 0x3fc5754b5b8752))) (q (q (w 0x2d7e012854296bb 0x1cd25b0c62f0e45 0x10f42424b638dde 0x2d9e1c2884c96cb) (w 0x1bb419783c10e91 0x19c444c4b698d66 0x2db6362863c96d7 0x2cbc2094b6f8e46)) (q (w 0x1af43a64b2f874a 0x2bac466474b8e96 0x17cc46f474d90ae 0x2dce36b86e296e3) (w 0x1ba206dc36901b5 0x45c47a43698dae 0x26de19b89b691eb 0x2ac256ec13b15b9)))) (q (q (q (w 0xebc5744ab18296 0x13462f784d0875f 0x1a3bcc779000d 0x1ddc00347718ee2) (w 0x1dde3cf8278800f 0x9e23cfc7a104f1 0x1f3c24a42798f4a 0x1e963e884948f43)) (q (w 0x12523e7c7d50929 0x1f6424a47d18fae 0x1f563ef851a892b 0x18aa28dc7e10a35) (w 0x1fcc31547d78fde 0x1f7e3f6862a8fb3 0x18aa3f0c7f10c55 0x203437d462b8fd6))) (q (q (w 0x1fb640886fa8fd7 0x1e5a37dc80f0df5 0x20243bb47979012 0x1e8640487a08eef) (w 0x1e3a315c8090c55 0x202c3b8478f9016 0x1e7e405879e8ee3 0x1f7a3d2c80b0f49)) (q (w 0x201c3c247df9016 0x1e4640387908f0b 0x1efa3cdc8070f35 0x201c3e447bf900e) (w 0x1f5640387d48f93 0x20023ebc8070fad 0x200c3e047ef9006 0x1e40180068f83))))) (q (q (q (q (w 0x1f3a13cc80304f1 0x1fa43e147cf9006 0x1f2e3f487ca8f87 0x1f423bcc7e90ef1) (w 0x1eec3ca47d18fd2 0x1e2e3dd878a8f2b 0x1ee23c4c7bb0f11 0xcd44c247b98f76)) (q (w 0x1fa600489068f77 0x1b2c3f8cb270e25 0x1fce2a385430b0e 0x20061be837f10b5) (w 0x84417b82f51401 0xcba401c30f0616 0x1272403c3cb0296 0x1c9a404c5f90bfe))) (q (q (w 0xf7c48d480b8542 0x2a1c1dd8320901b 0xc2a407c6c90e0a 0xbfc191481185e6) (w 0xdf41fa4907843e 0x2ba608e800e930b 0x21da5bac37d157d 0xf925bbc8710886)) (q (w 0x1bf44fd87490592 0x2dee222877296f3 0x2df62a785530a32 0x2dfe2f885eb0fa1) (w 0x21e45c0c2f3100d 0xdfc1c288489707 0x2e1e5628942970b 0x235a5c4c38511ad)))) (q (q (q (w 0xf8c20b4b8b86fa 0x2e3e178832e971b 0x2e4615d82c70169 0x27fa5c9c02d063d) (w 0xc2a5cac5150a26 0xa5c4c449a5934a 0x1d224c4c72b0e4e 0xb941404b978dfa)) (q (w 0x4cc3b94b9985d2 0x2e761e0840e9737 0x158237ac5d90de9 0x3bc0b24b9f8d8e) (w 0x2e8e2ed86129743 0x2e9634b85d50e89 0x2e9e1ef8139121d 0xcba5d4c2f91401))) (q (q (w 0x2eb60998bab85f6 0x2e5a5d7c5d90c25 0x7429a4bb18db6 0x2ed62c48ba29767) (w 0x2ede073813102bd 0xcba5dcc6010939 0x4e40af4bbb8d72 0x2efe3808726977b)) (q (w 0x1e1a13cc2790f69 0x16345d74787800e 0x2ebe25d80a28f6b 0x1ce25e0c2350ca1) (w 0x12125e1c3df0bce 0x4942a04bc588ae 0x12f43934bc78b8e 0x2f2e22988f69793)))))) (q (q (q (q (q (w 0x1de25e6c5c312b9 0x1acc1964bcf81c6 0x2f4e119833097a3 0x1cda5eac755172d) (w 0x16455643d987b2 0x2e6e09e8b9a955b 0xcba5ebc06902c5 0x94c0b14bd98272)) (q (w 0x1ddc3d8838e97b7 0x1ec63798710871f 0x1b6c3a74bdd86f2 0xaa4155873497bf) (w 0xaa4155873897c3 0x2f963aa895e97c7 0x2f825f3c351064d 0x2f4615482a717a2))) (q (q (w 0xb7e16f87770f55 0xcb23d5c7a10fb5 0x11642ad4be987ae 0xbe45f44beb8dba) (w 0x2fb635b865097d3 0x2fbe15482a70665 0x1c4a5f8c2a90659 0xdcc3d84bf3850e)) (q (w 0x41e3c3810697eb 0x59201fc03f0ca1 0x19323c3c05f01ee 0x2fe62668bf789a6) (w 0x2fee1d283a310b5 0x1eba01fc03d007d 0xf0419647af8ee6 0x2ffe504832497fb)))) (q (q (q (w 0x1f9407380e30b51 0x30063e987cf0ee6 0x300e19286c90e4d 0x233c602c7551111) (w 0x116432e4c07919a 0x302e28e85449813 0x41a606c3c707e1 0xf141f84c0f8186)) (q (w 0x6412c4c1186e6 0x2fce1448bf29827 0x256260ac76b0e91 0x93c1984c178a3a) (w 0x306e367855e9833 0x1cd260ec3cf07e5 0x12dc2e74c1f8dee 0x12944734c218a86))) (q (q (w 0xe0c5004c238942 0x30361b98c0c984b 0x309e16782d50f4d 0x1592614c1131395) (w 0x144c2974c2b8a3a 0x27ce4f9832e985b 0x2faa617c23504b1 0x10f42ae4beb8a3a)) (q (w 0x58a619c12f1863 0x179c46a4c358272 0x2edc3c38772986f 0x17643e84787955a) (w 0x17643e94c398bc6 0x1d444af45d98bc6 0x30f60798bbc9877 0x186261fc5970c25))))) (q (q (q (q (w 0x167c3094c4189e6 0x311636483229887 0x311e097843d0ac9 0x24c2624c4530939) (w 0xf344f94c4b8a3a 0x1974162824493e7 0x942414c4d8cc6 0x44c2a14c4f8916)) (q (w 0x314e1b6871298a3 0x1aaa5c9cb930641 0x2ec44fd8c558592 0x2f265e48c3a98af) (w 0x157261dc0450909 0x140c2424a5794ae 0x1c1a040c0810856 0x149400745038af2))) (q (q (w 0x316e377873298b3 0x1b4262ec09b0369 0x137435645778aee 0xb4e1698c1c98bf) (w 0x58a60ec0f315d5 0x11045fb4c6188e2 0x4e41e5832e97ef 0x2fe65fc861698c7)) (q (w 0x1a2c21187c30ff1 0x14c4147801b18cb 0x31a602a827098cf 0x31ae1e482370659) (w 0x2e6c636c2390661 0x31be3d387a30ef2 0x2fe426584c70c99 0x31c62f2861697f3)))) (q (q (q (w 0x197a639c6010ab5 0x1b4c396865d1476 0x31d61bf870e9477 0x195463bc4e308d1) (w 0x31e62d5849c8cab 0x31f629f8c7b8b6e 0x173263fc0d70325 0x185a2e6c5d30932)) (q (w 0x28a2e9c1ed09ea 0x7e05d80bd003e 0x189a640c1e91449 0x1d743734c8389f6) (w 0x321e3ab89a6990b 0x9c25f81ad0145 0x9e05b80bd052a 0x6b6042811b0301))) (q (q (w 0x1d6c1f083a115f5 0x2bee3b08b2e852b 0x11a2644c5b90a8d 0x157c2b085fb0092) (w 0x3236344863e9917 0x269a596c0471659 0x1ac42a749a78eb2 0x32463aa8ab2991f)) (q (w 0x3a649c07d0301 0x19fc3744c9580f2 0x157c2708468992f 0x1b5c29285611933) (w 0x1c40a8817e9937 0x327e0a588e2993b 0x32860bd80450301 0xc40c08409064d))))))) (q (q (q (q (q (q (w 0x2ce431d4031804a 0x329635f863a9947 0x1ca4653c6350a89 0xc84654c6c90d9e) (w 0x32b608a800e9957 0x32be32e80930cbd 0x32c6339862d0c6d 0x3a659c51d0ac1)) (q (w 0x10b42a3410f821e 0xeac2e38940996b 0x19cc3168cae996f 0x1d7c4bc4caf8daa) (w 0x4d409f877a9973 0x1f4c24a8b7d1977 0x134626884d6997b 0x135e0fc8b990831))) (q (q (w 0x287265fc51d0a7d 0x252c4354a1d8742 0x330e2dc872a9983 0x43a662c6ef15a1) (w 0x2fcc1fa410f8242 0x8dc5d441218706 0x2ea6199832f175a 0x331e2b4856f0a61)) (q (w 0x106420983671325 0x332e31686d09993 0x333629f802f0a81 0x2b62667c6690c75) (w 0x3346193832105fe 0x57a669c0f102bd 0x33442a24cd583de 0x14d266bc1250746)))) (q (q (q (w 0x1b8a66cc0f30b32 0x17844ee4cdb8cfe 0x48c217854699bb 0x33861e5891899bf) (w 0x115432e4ce3825e 0x1532672c6d90d42 0x87c1934ce78baa 0x2744854ce98676)) (q (w 0x17ec27d8620813b 0x33ae2ff874a9217 0x63a676c4310909 0x1b742b0418f83ea) (w 0x33c614e822a99df 0x1caa3f9c42d0fe5 0x35c0c74cf38756 0x5f267ac17d0302))) (q (q (w 0x23c67a4cf7811e 0x1b744ac4cf58682 0x33e61d5872692b3 0xc9a664ccc9064d) (w 0x122267dc21f066a 0x171c3944cfd88b2 0x1bf41d4872499ff 0x1e4410a47258d1e)) (q (w 0x340e37e89ac9a03 0x1ca2631c2f318c5 0x1d744d64d058d1a 0x342627f86269a0f) (w 0x342e1a186810dd5 0x34362af84e10ac1 0x1caa687c6d70abd 0x344e2de8d118d1a))))) (q (q (q (q (w 0x2f6268ac3390641 0xd144bc4d1785e6 0x346e33c8a389a33 0x34762a084b70a85) (w 0x23da610cc210a81 0xdfc1f84d1f88be 0x348e0eb86129a43 0x1baa692c2db07e5)) (q (w 0x1aea693c3450ec6 0x19cc51c4d2985e6 0x34b61ef8d169a57 0x157a697c5b70a8d) (w 0x1572698c55b009e 0xf2c511446188c2 0x1b5c28e8d309447 0x34d61bf88f09a67))) (q (q (w 0x197412184e70d59 0x136c5324d378cc6 0x122c4c885610aba 0x2996023804d0dae) (w 0x1345a18d370ab9 0x34e636b84650cc6 0x122a348c6910455 0x87c1914d3b98be)) (q (w 0x1b0431786e29a7b 0x2d6448b8c891a7f 0x350e03281629a83 0x31563a28c550e91) (w 0x8d44fb4d458da6 0x351e070830a93ef 0x262a6a4c51d1799 0x353628e8d4b8232)))) (q (q (q (w 0x102e0bc840b02f9 0x2cba6a7c38b0615 0xe9467d4d51866e 0x355622e84889aa7) (w 0x117431682411669 0x1af43638d309aaf 0x2cfe59f872a9ab3 0x356e3b082030c45)) (q (w 0x353a6aec5bb1969 0x16044d54d4f85e6 0x357e0e5815e9357 0x12126b0c5010c41) (w 0xfc26b1c5010852 0x359e1e58d6583aa 0x3844cf4d6986da 0x35b608f8cb49ad7))) (q (q (w 0x42c17f852501bd 0x258424e4d6f829e 0x14842a049618ac6 0x9bc16084169ae3) (w 0x11860a884609ae7 0x54422d8d6312c1 0xa8c34a496180f2 0x35d629089ca9ac7)) (q (w 0x26826bbc62d0c75 0x1d844ad49a18bee 0x35ee1e683ee9af3 0x35f62fc87030b09) (w 0x35fe26d84dd0e95 0x120a6c0c51f1af9 0x2146764d83885a 0x3616363872299db)))))) (q (q (q (q (q (w 0x361e25784b30a7e 0x189a6c4c0850909 0xf341974d8b8406 0x28d26c7c2f31b1b) (w 0xa8434a4a35846a 0x364e00581529b23 0x332a6cac5231a61 0x19ec3744d978daa)) (q (w 0x2bbc5328c4c9b33 0x366e292895894cb 0x19e422c86d714c9 0x8d45424a658c5a) (w 0x367e19c86e49b3b 0xfc26d0c2f31265 0x136c2424da383d2 0x36960a8855d00f2))) (q (q (w 0x156a6d3c5e10c25 0x45c0d94da988d2 0x7741f84dab83ea 0x36be08f89809b5b) (w 0x157a6d8c42d197d 0x33c431b4db38a46 0x35d2678c6cb0c76 0x1e40bf4db5821a)) (q (w 0x36e63a886e69b6f 0x24726ddc5b90a7d 0x36fe2dc8dbd8ea6 0x181a6e0c11f0645) (w 0x73c5ba4dc38932 0x87c085832296eb 0x371e14d822a9b8b 0x31626e4c9110661)))) (q (q (q (w 0x1b742ae855f08ca 0x372e15f86ac98b3 0x373610f82fd063d 0x15424b5c2e112d5) (w 0x1b6432e4dcf8a22 0x12b42b484949ba3 0x305e36e8c169ba7 0x37561eb83dd12ed)) (q (w 0x3e4425898710dd 0xec44254dd781e6 0x3b4080877a9bb3 0x37762cb8a7c9bb7) (w 0x26862d685231341 0x13ec6efc5010939 0x378e33588c49bc3 0xa026f2c911065d))) (q (q (w 0x1c9c39182a106c2 0x215c2e388a69bcf 0x334a6f4c0f101f2 0x1dec6e94deb8396) (w 0x1c44185870f0032 0x841364dd38612 0x148c6394ded805a 0x1bbc4de4c738db6)) (q (w 0x13d40ed8616937b 0x144409d854e9bdf 0x231422c8aec9be3 0x2bb63348b6b0cda) (w 0x8524aec5b712b9 0x1de43c8814d17a6 0x1c4a6f9c7a70f46 0x37d61c48309051a))))) (q (q (q (q (w 0x53419880410aa1 0x37e63fe869c9bef 0x37ee2f983d31361 0x18fa523c069148d) (w 0x17844714dfd8836 0x37ee09d8dfa9bff 0x153a700c1cf07e1 0x75c0af4e038baa)) (q (w 0x381e2dc8dae9c0b 0x2a6a704c6cf0645 0x14744e54e0b844a 0x383e08f8cfa9c1b) (w 0x11ca604c62d1811 0xcfc4bc4e118952 0x1a5c2ea874a9c27 0x385e10184169c2b))) (q (q (w 0x1c3a70cc597123d 0x13d430c4e1b8d16 0x30a62908c289c3b 0x387e19a83951b99) (w 0x119a710c3411525 0x1dc0bb4e2389c6 0x389e21685449c4b 0x198a714c1d71b4d)) (q (w 0x1232715c24108ba 0x17043934e2d8966 0x38c636385449c5f 0x18a2719c08f02f1) (w 0x128c2d44e3589b6 0x175427586168b53 0xd0404181809c6f 0x366e0a78d9a9c73)))) (q (q (q (w 0x2cfa497c51d125d 0x30c43284b3f8b7a 0x38ee28e8b589863 0x358a71ec6ed0e91) (w 0x14746874d638982 0x1c963aa87249a1f 0x361a6dcc6d31b71 0xe8c6d54d878962)) (q (w 0x371619d8dc49b57 0x326a407c6fd101d 0x1bf45e44c9b801a 0xb4e0ec82d29793) (w 0x315a3ddc7550f75 0xbc0184c578db6 0x35ce1708d728063 0x185a60ac6d91829))) (q (q (w 0x1afc3324e3f8bbe 0xbfc6e246618cc2 0x2f263a88bc88ccb 0x308a018c3370061) (w 0x1ec0074c238b42 0x16242ca84949b8b 0x3be0778bce9c83 0x1cac60186c7194d)) (q (w 0xec42e38bcf8e4e 0x204c41a4ca7824a 0x1d4c4fd481395fa 0x390e11a833095fb) (w 0x1caa722c5c11095 0x44c4834e478972 0x146409a85509c93 0xb72726c4431c97))))))))) (q (q (q (q (q (q (q (q (w 0xd5c19647af8f5e 0x287c3274e4f86aa 0x394e15582a91ca3 0x58272ac4430c99) (w 0x1ad42984e578282 0x4d609a854e9cb3 0x396e00680090259 0x397636d85230ac9)) (q (w 0x1db424a858f0a5d 0xbec1984e5f8ef6 0x29842974e61828a 0x6c6124e638b42) (w 0x3096298852f0e22 0x39963b787830205 0x10fc51e84c908ed 0x39a614282169ccf))) (q (q (w 0x324a735c2d709f1 0x42c0bd4c938236 0x80c0c04e6d829e 0x18f46b180329cdf) (w 0xc9c59c83a50872 0xcdc08f8083043a 0x2b062f38ac09ce3 0x1b42739c6a30cc1)) (q (w 0x26c239fc73f0e76 0x39d60a585f307be 0x3a73bc21f04d9 0x39ee03b8e798cca) (w 0x39e273bc3371ced 0x39c473d8e77047a 0x383c1ca896b1386 0x7440ed88149c1f)))) (q (q (q (w 0x1b6457886669ce3 0x39de27a889895e3 0x399271ace350c45 0x39e60a08145029a) (w 0x39ee36d85fd0ac9 0x1c4228dc56f0a35 0x1442ae456f8706 0x1242ae4e7d809a)) (q (w 0x116457c4e7f808a 0x17ac2a74e818dba 0x243439a4e838276 0x1dec3e6844e921b) (w 0x57c01d80f70f9b 0x14ca742cbb702c6 0x1e943b880f70842 0x2eb4020844f0f8e))) (q (q (w 0x2a5474281bd0666 0x4ec28888e30bd6 0x141427f849c8843 0x3a1e34787229d0b) (w 0x184a52cc13b14b1 0x25da744c6170946 0xf4c6b24e8b89da 0x3a3634c88c49acb)) (q (w 0x3a3e3bc879d0475 0x16a62d487cf0fc9 0x3022748c5750c0d 0xf4c6d64c098cea) (w 0x3a5633b865e9d27 0x20a274bc6c11381 0x125274cc89d09ea 0x1dbc3bf4e9b9bb6))))) (q (q (q (q (w 0x1b4c36a88c89d3b 0xfd41e18c269d3f 0x7a46214ea187e2 0x2c061cb8b009d47) (w 0x193a752c5750939 0x3a9e11a83310d6e 0x391a754c72507c1 0x1b345934e47896e)) (q (w 0x3aae1018628964f 0x3ab615182a10369 0x3abe0a88e7f02f1 0x54473e8e7f00a5) (w 0x3164234855c80a7 0xc2c00c8a8e9d63 0x25c05a4eb38612 0x6b275ac07d1732))) (q (q (w 0x376c3ec4eb7866e 0x240a75cc443088a 0x9fc1da4ebb83aa 0x11943314ebd84f6) (w 0x399275fc6dd0482 0x175c3e94ec18186 0xaac34e4ec38bba 0x3b1e15180a09d8b)) (q (w 0x27fa4a3c37d128d 0x165c4f64ec9883a 0x10bc08e85469d97 0xbcc0a0832e9d9b) (w 0x3b46116865e9d9f 0x113a769c0e112dd 0x1f4a76ac7d30f92 0x1b0c5c94ed78fae)))) (q (q (q (w 0x5fc06781809727 0x3b6e11a8a1a9db3 0x2c1a54ec2351539 0x3b7639a88df0bda) (w 0x79c76fc5990c31 0x3b8e0e981629dc3 0x582772c23504b5 0x1b5c64b4ee781f2)) (q (w 0x34cc28e8da89dd3 0x4747374eeb8dae 0x3bbe21e86609ddb 0x2cda6fec20d1bf9) (w 0x1ae454a4ef180d2 0x27c431c4ef38662 0x3bd62ea88e093e3 0x324277bc1450a9d))) (q (q (w 0xd1458d4ef98db2 0x73e0e789de9df7 0x277e0a7810d02f9 0x34601780d1001d) (w 0x27fa77ec109001d 0x2a841964eff8992 0x5045dd8a949e03 0x3c1628e8dba9e07)) (q (w 0x3c1e2dc851d1999 0xcca784c3c912ed 0x1b4c3744f0b8a96 0xdbc1bd87a89e1b) (w 0x8d45f689e29e1f 0x1b674e806c97db 0x2c86225814d1641 0x3a76378858f0e19)))))) (q (q (q (q (q (w 0xc7a788c06914b1 0x17547804f138d86 0x3c5e034825c9e2b 0xf345f68f0b1e01) (w 0x1bbc3874f0b846a 0x3c6e1e687389e33 0x3c761e685df0e6d 0x269278fc5df0c21)) (q (w 0x4640bd4f2181f2 0x3c96038817e9e47 0x11a258cc41b1631 0x3946374f278096) (w 0x2e6c3d14f2981ea 0x3cb617a83089e57 0x1cca5f4cbe905bd 0x1092797c5e30d32))) (q (q (w 0x1fd2798c77b0f8a 0x1eac27c4f338eee 0x11e4253861889f3 0xf1c60f47ab89e2) (w 0x3cde182834e9e6b 0x188279cc06908f1 0x8cc3b94f3b8a0e 0x1b746044f3d8f46)) (q (w 0x1bc42b4870c9813 0x1bcc1bb870e9e7f 0x3d0e20d899e9e83 0x3bca7a2c5950c31) (w 0x3bce0a0803b0072 0x1e627a3c0410ef5 0xf045c74f498f3e 0x3d267a4823a971f)))) (q (q (q (w 0x398a7a5c0e10a81 0x17046794f4d8a22 0x48c1614f4f8ec2 0x3d4e11683329ea3) (w 0x193a7aac23513f9 0x132c4bb4f578d5e 0x3d6e1198e649eb3 0x201a5fcc6b517f1)) (q (w 0x3d762f0814b1222 0x37fa620c59b1881 0x5343b94dff8296 0x3d8611c8b209ebf) (w 0xc227b1c11d02f9 0x3d961f78a1b049a 0x3492791c1f51e45 0x1ae45194f6783e2))) (q (q (w 0x4043b94f69928e 0x3db6020825a9ed7 0xfba7b7c44f0076 0x5343bd41998332) (w 0x3dce3a98b969ee3 0x1dec7bac44b0aa1 0x340c4644f779976 0x3de645d8855118e)) (q (w 0x316a7bdc56d0d75 0x1f942d34f7d899e 0x124c2d347cf8f9e 0x154402c8f6c8927) (w 0x1c427b6ccbb0ef6 0x3e062c78f7f8de2 0x37625d4c3c91751 0x16fc24e4dd9874a))))) (q (q (q (q (w 0x10412c4f838b5e 0x4fc02c85511f0b 0x3e263f185a69f0f 0x25dc3fa86f31c35) (w 0x3e243fac58f0f42 0x17c5134e1b8f42 0x15440b084cd00d2 0x14cc66384a70276)) (q (w 0x3e266f885110a62 0x3db43bd8e691f0d 0xf3439a4f6d8f2a 0x1bee37d86ba9f0f) (w 0x8d47728e6904b1 0x3e2e3bc87cd0f26 0xf6c35b869f0c9d 0x108411a8a9d0662))) (q (q (w 0x14441828f6d100a 0x1dcc25187d28843 0x14b421084451e72 0x3a0c2a880e701ee) (w 0x39a412d464f8a22 0x107424a4f8d84b2 0x193c29784211f1f 0x154426685f31d06)) (q (w 0xc1407b80e71eda 0x37c47c4813b0a22 0x5c237876c8843 0x5c2378a268c9f) (w 0x331c2a88161099a 0x14c429984a711c6 0x3e2609d8f6d8a22 0xe42210c42110cd)))) (q (q (q (w 0x3e46143827984f2 0x10847c9c0f910f1 0x13ec24e44219f12 0x1d842e086229f2b) (w 0x398c24a4f9783fa 0x3e6e0f786189f33 0x340a7cecb3f0a15 0x211441688430ea6)) (q (w 0x1dea681c8311076 0x12727cfc495028a 0xdcc70d4fa18bf2 0x1db270dc58f12ee) (w 0x193c2218235141a 0x107c21f89fe941b 0xe943b084189f47 0x19d43168b349f4b))) (q (q (w 0x3e9e1ac86ba966b 0x2cd644c8b351189 0x3f42c885a313fd 0x304e0098c129f53) (w 0x3eae009801904b9 0x3eb621f84f908f1 0x3e927d7c2d10f45 0xc3a7d8c3370406)) (q (w 0xf627d9c20f06f6 0x8444b743d98dee 0x2ce059806c9f6b 0x2406179820f1201) (w 0x3ede37b83550e6d 0x1e843e0843f0845 0x129c2d387e30fca 0x10fc2218ed68f83))))))) (q (q (q (q (q (q (w 0x1ef4224862a8fcb 0x1aec3f28423144e 0x18ae25387c10e16 0x10fc3f287d10df5) (w 0x16842c787d28df7 0x3b5e16b8fae8f7b 0x3cb2722ce451109 0xf3c3d14f2d86ee)) (q (w 0x123c2494faf878a 0x2ce059825a8927 0x129c7d187e11ef5 0x144417985310a66) (w 0x93c23c4fb98886 0x129c3b64fbb9436 0x1fb27dec5310a66 0x3ed27dfc56d06b2))) (q (q (w 0xd747dd4fb58202 0x15b42d387ed0946 0xd7607f87e70a5a 0x8bc50d82a904b5) (w 0x107424a86f91be6 0x83c1ae852f08de 0xd7621f82f30a22 0x14bc143846f04b9)) (q (w 0xc241ac8fbf0722 0x3fc179851106ba 0x1bc47c7852e86b3 0x3ae435d83590f7a) (w 0x10fc3d9851105e6 0xcb41ad81a086b3 0x2bc76b82f91c9e 0x1f347c5823500da)))) (q (q (q (w 0x14b43b6848f0956 0x3e9c185406d8ee6 0x1f947d182f70df6 0x2ffc44640af8a22) (w 0xcdc19341a190de 0xd763a988bc86b7 0x3e8a057c445015d 0x376a247c41d088a)) (q (w 0x123c24a85510292 0x17ac0768511083a 0xec7c2456d8be2 0x371a37cc1490aa2) (w 0x1ece31e86fb8052 0x230a3f2c1490aa1 0x1d4c4424bff8ec2 0x2ffc4474dc78eaa))) (q (q (w 0x5143b74bff9b8e 0x169c3e087e30aa2 0x51406645a7894e 0x134c32987e08f83) (w 0x3ee424a822f0d76 0x1dec4808df30fd6 0x1f0400387791f7a 0x37dc7da8375032e)) (q (w 0x129c179830b198e 0x83c28885310a66 0x5142a8400792de 0x3b0c5138773015e) (w 0x1c2d385dd0bbe 0x14c42998cc7094e 0x14441798df71f6a 0x2be11a87cc800f))))) (q (q (q (q (w 0x17c42b685510662 0x3b417985110296 0xcc41ac80ae8b4f 0xbcc288814b0aa2) (w 0x17cc07687731bb6 0x2e042d3852f0926 0x1c6ed87e701fe 0xbcc6fb8fb5193e)) (q (w 0x1e64f85e10a22 0x108c329824f08ed 0x11d2057c7c50fb2 0x1fd21acc44500ba) (w 0xfd23f1c5a1059e 0x1f8c3f5c3ef037a 0x134c3bd80ae8fc7 0x15447cf81450992))) (q (q (w 0x1684385862b0d76 0x25bc663830b0b2e 0x3ed45ae85310a66 0x2be28882f31bee) (w 0x1ef2315c2350ca5 0x2bc07687730be2 0x3ed428882f31bee 0x1fd42d3852e8feb)) (q (w 0x3ed40038c9f015e 0x1e28882f31bee 0x972057c1830f81 0x11143f24183851a) (w 0x1f963e187928b4f 0xf423b8f8d0846 0x13342648551006e 0xf42a847f58002)))) (q (q (q (w 0x1e4c222805d1f1a 0x43fa87d1144e 0x15442258f6e80bb 0x1be41ac81491cd2) (w 0x1f1c07580fd1f52 0x1f443d287cf0f26 0x27fa0a4c52d0a22 0xd662f585f100ba)) (q (w 0x3b52222c0eb1f51 0x154411a82fb1f46 0x52c2f88ab1100e 0xbec05747f58a22) (w 0x8cc3fa40af86b2 0x14cc2538cc71562 0x113a3fac5110a62 0x1f1c001841f141a))) (q (q (w 0x1743e787a5015e 0x331c0a585f10aa2 0x14442988533094e 0x1b643518afc815f) (w 0x2eae0a28baa9cd3 0x3ae600d848f0f99 0x399459a801308f1 0x52422284a3119e)) (q (w 0x8cc11a8eb90a5e 0xf2c5588bab045a 0x14440a58551087a 0x21c47ca8626888b) (w 0x16b442480eb091e 0x3ae6ad85bd0b82 0x1c9c2d183ab1091 0x3ac29785870292)))))) (q (q (q (q (q (w 0x21f443789990dfa 0x2ffc28888751062 0x223c1018d5081d7 0x5265ff88451186) (w 0xcdc10182950825 0x20fc1d288bd1aa3 0x3ac0a48bff1112 0x1114288814b0aa2)) (q (w 0x3842f985f10bd6 0x3ae46685d5015e 0x8cc222c03b1f19 0x8cc22285509f0b) (w 0x11163c78771029a 0x113a7c5c68f0455 0x66c1f84f8f846a 0x1c075419f833e))) (q (q (w 0x21f27cac421193e 0xa1416f41498292 0xbe43c88bef1dae 0x37dc37c8f851ede) (w 0x11143e38eb9091e 0x1aea222c01b0a22 0x1c247ca46f985f2 0x304c0814eb98496)) (q (w 0x178475c4f859cc2 0xafc4e14eb9993e 0xcdc1018d51082e 0x1b6441e8f958eb6) (w 0x22f43ad874b16d2 0x222443c8f9f919e 0x3145d586bb0782 0x17545bf83590fc2)))) (q (q (q (w 0x37fc2f9801b01c2 0x92c2108c9f000e 0x28127d1c5110296 0x221c43f862d0cea) (w 0x3e7c3ef86ba9f4f 0x2eac22783c10f8e 0x17542228005018a 0x3e9c2f585f10be6)) (q (w 0x327c7d1849f083a 0x14440a5855101c2 0x1c75c8dff0836 0x1c43c824b0842) (w 0x1aec1e08f9e888b 0x1f1e07080c51756 0x11e237cc6f30df1 0x39ae0098fab1cd6))) (q (q (w 0x40c43c87c71111 0x3b5437c87a71cd6 0x1f6c7c28233045e 0x2dfc3d087850fae) (w 0x15442d285a10f7a 0x52c2f985f101d6 0x37fc2ea8421000e 0x1444222852f0ad2)) (q (w 0x214a222c24b193e 0x2ca37cc1f50406 0x12ac0de81c300da 0xccc5a485510942) (w 0x327c288814b06b2 0x1c2108c131cca 0x8d47308b210496 0x304c73285a50a5e))))) (q (q (q (q (w 0x144411a8e611642 0x11141258421000e 0x1c64f8dff01d6 0x2eaa036c24b0842) (w 0x2ce17d87c1037e 0x1742478a0d1da9 0x2cc0038c9f0a22 0x14cc0a585f10aa2)) (q (w 0x14c42d08c9f198e 0x2ba02ec06d0a22 0x1c64f805d0bc2 0xb543f5405d80da) (w 0x19243f0406d8fc6 0x309c10b86bb04ae 0x1b41b983830e16 0x13343de87d10f22))) (q (q (w 0x399476080c50aa2 0x17421080070a22 0x16841258c9f0ad2 0xb542f88e1a80db) (w 0x172057cfab059e 0x2eac7ad40b39712 0x14bc00d83cb1562 0x17421080070a22)) (q (w 0x2ac2003c0b30496 0x2cc02e806d0466 0x1c2d080af000e 0x37fc02e8c9f0166) (w 0x1b61e487a6800f 0x17464f80070fe9 0x1c75c88cc800f 0x1761ea8976800f)))) (q (q (q (w 0x16b4057c5bd0939 0x1c210882e8167 0x70e3ad88bc81d7 0x21bc41980f90a61) (w 0xd661798df6842f 0xe841f044219bb6 0x12ae20b8419088b 0x270c3c8c3e10825)) (q (w 0x12ae25582e105ce 0xdb41918b270e25 0x1f1e67d821f0f43 0x3cc5fd47d7866a) (w 0x1f5a3edc84319f6 0x3ac288852f0836 0x3ac07087db01c2 0xb9c1f047d7923e))) (q (q (w 0x20fa3edc4130832 0x247c3eb87e19f26 0x1f8e00388668faf 0xf843a485e10385) (w 0xc8c1d086c30d92 0xd042ea821f19f6 0x15b429747eb81c2 0x215c0fa8a931132)) (q (w 0xd04288887901fe 0x37d475947f581c2 0x266407f86f8941b 0x1f8c3f587f49643) (w 0x15b443e47eb8fae 0x80c549889f0f8e 0x14bc20d85e11186 0x144407087eb11aa)))))))) (q (q (q (q (q (q (q (w 0x247c3eb87e30682 0x1e863d083268adb 0x254c33b8b49110d 0x314c19247c790c2) (w 0x18ec31f86cd0d12 0x14bc20d87c70faf 0x20cc44680e10282 0x85c0038861043e)) (q (w 0x1fae48f856d0a22 0x1e8649f821f0f41 0xddc3d183db1235 0xd646fa87731d66) (w 0x1e8443780ed05e6 0x384297841b0036 0x223400388610a22 0x15b648f87eb0ada))) (q (q (w 0x3e443a8f971499 0x14c4070883f1aa6 0x15b42ea85110bc2 0xbf44b547a181d6) (w 0xe9419383210f76 0x1fae1cc896a8f77 0xe641f0896b082d 0x1f6e3aa87db0752)) (q (w 0x17044a047f58406 0x217c07f88470756 0x1d2c29880e11f2a 0x1444432872507c2) (w 0x260a49fc755000e 0xe9470f872512d6 0x1f6a4c1c3410eaa 0x260c29883411642)))) (q (q (q (w 0x175428885e1127e 0x25aa49fc7a10ada 0x26e420981b306ce 0x3fc42e83ab0b82) (w 0xd040ab80e10292 0x526461820317fe 0x260e7d28e1f12d5 0x21b455c81490a61)) (q (w 0x1c28887a1127e 0x254c24441498ada 0x10f420d80550f43 0x14bc54a848f10fe) (w 0x1e8249fc0e70a22 0x58c0f68819011a 0x10f4247887f127e 0x5042978a950836))) (q (q (w 0x21842eb891f01ce 0x1e862888833000e 0x26b442580f30a61 0x85c3d08bff110a) (w 0x223c37e85111066 0x2de210bc56d0292 0x34f43d0c6c305fa 0x1c43085d5127f)) (q (w 0x2674311495381c2 0x2ae607f884b1c8a 0x22142ea895310de 0x2ffc10b888f123e) (w 0x254e0a485e10ada 0x254c4b88ab90a61 0x85c2f08bff110a 0x1c288856d0292))))) (q (q (q (q (w 0x144421041498baa 0x108609087a6842f 0xd6407682f31419 0x2fd4210456d86fe) (w 0xfd415483f08843 0xdfc38944218842 0x1dec01d855092a7 0x39c65d816312e3)) (q (w 0x328a506c51103de 0x2ae644e821f0d06 0x1252590c6b30611 0x6c7cd8a0d0942) (w 0x283648f85110a5e 0x2962593c1f11055 0x1444073813b12e2 0x40c5c4884292e3))) (q (q (w 0x1e244b883cb1756 0x399c2114971892a 0x1dfc21081e500d6 0x1dec3b787790f8a) (w 0x1ae73c814d070a 0x11bc6128ba90f99 0x15bc5fa852f1de6 0x193a0f2c5110aa2)) (q (w 0x2a540a081631de6 0x1e245d581028843 0x11be24a83cb1712 0x1043bb83c90665) (w 0x1dde0818e650f06 0xf2432487a90fb1 0x3145d58e610d76 0x39e42a88777018b)))) (q (q (q (w 0x15c47c0856f070a 0x1542237c5f108de 0x52c5588bab1e8e 0x17ac3bfc4950796) (w 0x6c0a487898be2 0x296648f85110a5e 0x2ea67a686b3100d 0x107420d80e11572)) (q (w 0x21aa55cc5110a5e 0x1c52c8ab91752 0x1aa52cc91f0292 0x13342a88a950186) (w 0x14bc00d8149000e 0x1a2a035c91f0a22 0xccc02087730fee 0x7960f2816307d6))) (q (q (w 0x39e42a880c50eee 0x3cfc7c0856f070a 0xc14035877f0ae2 0x247c288852f0036) (w 0x792062c14917ea 0x15c479f8f810ade 0x55c23741e58efe 0xc94366863a88df)) (q (w 0x5245d480c48ae3 0x37840468486818b 0x19dc6bb44878d06 0x227422188c70eef) (w 0x7ac414821f090e 0x5244b885670842 0x14bc00d841b060a 0x247c07385e11182)))))) (q (q (q (q (q (w 0x210c54a84cd087a 0x2964003886b0676 0xc92210c511018a 0x1a0c31d86cd1ad2) (w 0x108420e889d043e 0x314435833b1086 0x384297841b14b2 0x5240038511123e)) (q (w 0x14442b68530818b 0x2a540a081e48843 0x6c418806b01ce 0x52428885310a5e) (w 0x6c003842108de 0x2fd428885310a5e 0x5245d48149018a 0x3acc14283ee80d7))) (q (q (w 0x192411d41e58612 0xdbc1bd87a68843 0x1ac5c0887a88df 0x211a035c149018a) (w 0x7dc54940c5870a 0x20ec07c8874890f 0x1dfe59087108adb 0x1a8c35080af1bcd)) (q (w 0x1bf436c8afd172e 0x175c50640af8ea6 0x1a0c2b8487b8bba 0x214c44a821f0762) (w 0x1d4c4d688568ae3 0x14c4070848f0ae2 0x1bf4288852f0836 0x21ec54a85eb00d6)))) (q (q (q (w 0x52429880e701e6 0x2d2444f45718a22 0xf24341879d0476 0xcbc198863b0ef2) (w 0xc9417886cd1bee 0x21740a0821f0762 0x3cc073841b0ae2 0x14c429780e10036)) (q (w 0x5240038511107e 0x33a2035c0eb00d6 0xdb446b40eb8762 0x2ce438e863c8ae3) (w 0xcec10f8ce9127e 0xc8c17888068bd7 0x3843f1833b043e 0x1ac0a485110a62))) (q (q (w 0x20b407f883080d7 0x1ac43c487b949a 0x25c634b874a80d7 0x1ae0a48b8100d5) (w 0x1dea0a4c5111529 0x58c5db80f71de6 0x3db24d6c14b1206 0xccc020877301ee)) (q (w 0x5244d681bd1756 0x1f4c41f89ad8296 0x15a42d085f1092a 0x357a506c8cd00d6) (w 0xdb41f84a4d8282 0x35a43934a598796 0x129c299835d1bae 0x15a42888d030f9e))))) (q (q (q (q (w 0x252c37e87090bc2 0xd762f8806b0b0e 0x20ec419857112c9 0x168c3e98495135a) (w 0x28344a585f106ba 0x178403585690b0e 0x15c619d8a9286bb 0x36ac1d1875b1991)) (q (w 0x330443049ad822e 0xb4c1c187a6941b 0x7642d08b7f07e2 0x2ae62f088bc85a7) (w 0xb4c5bfc37307e1 0x80442588150796 0x16940e4820303ee 0x299c3e38e729753))) (q (q (w 0x33a41cd83ad14f2 0xe6e2a8843d022e 0x221a3e3c21f0eed 0x1c2888b490736) (w 0x26b408b8a9310fe 0xe6e2c385a50676 0x107c4cf80131f59 0x373c03585a10ad2)) (q (w 0xbe4169889914f3 0xe6c1e588070f12 0x52c28881171526 0x2ea42f087e30676) (w 0x1ac1ae8ab90b42 0x2fee3ad84aa8737 0x205453c8f3b1099 0x201c3c482f905a6)))) (q (q (q (w 0xe6c5fd884b0796 0x52c3f1833b1752 0x175428885a50b42 0xd742f0806b0b0e) (w 0xaec6bf42d39572 0xdb446b88468737 0x1bf43a98965130e 0x161c003886b141a)) (q (w 0xcec49f47e380d6 0xe6c136493f8ea6 0x35f411e84b3093a 0x5c40d1800f0c3e) (w 0x24fc085811b063a 0xe745048b790d82 0x1bf43a989650e46 0x5c6101833b111a))) (q (q (w 0x8dc4bb838111ad 0x3f4299848f1daa 0x1e242a8804105f2 0xf2c55888071756) (w 0x215c2d1817101fb 0x161c2ea851103ee 0x52c2f8806b0ad2 0x3ac44641718fc6)) (q (w 0x3ae19d8117135a 0x3ac42d894b1095 0x10ec2f5889c81d7 0x4c0088a9308f2) (w 0x15440208e6501c2 0xf2c5588bab0a66 0x128c25380eb07d2 0x144429587cf093e))))))) (q (q (q (q (q (q (w 0xcec0a581570b0e 0x22343a9862281d7 0x168c07e833b17f6 0x52c3f1817101d6) (w 0xd742f88ab905a6 0x15a42c385d50a22 0x373a075c5e100d6 0x3ac43c40fd825e)) (q (w 0x15e02b816281d7 0x1720b8c3c512ed 0x246c40883db0712 0x3ac2d08495042e) (w 0x1762f8806b0ad2 0x129c2b485f10f9d 0x37aa169c5110a66 0x15b4169835d8276))) (q (q (w 0xc1403585e11076 0x1f6a169c05d01d6 0x201c442899d0682 0xe6e17988c110a6) (w 0x1f043b985f10fa5 0xc2c299801d032e 0xe6c07f85a312de 0x1784432835905e6)) (q (w 0x1c288805d05a6 0xb4e075806b0ad2 0xe6e10181f71095 0x1fb43cc84210d75) (w 0x40407682170ee2 0xf6c1ea84a70a66 0x246c3e783310aa2 0x1c02e85f10296)))) (q (q (q (w 0xb4c305806b0ad2 0x3ac179851106b2 0xe1c3e08a8e80bb 0xc2c299801d032e) (w 0xbcc02e80ff12de 0x1c28880eb06b2 0x1e64f88cf00d6 0x181202ec4e30e89)) (q (w 0x1ae5cb8ab309ce 0x15ca075c01d1f79 0x3ac18641978de2 0x80440a40eb8a66) (w 0x8fc1cf421783ee 0x19dc31689650cc6 0x2172169c6d90b82 0xab411d43598b32))) (q (q (w 0xf167308bab0477 0x387c341896b04e9 0x1dc1364421843e 0x107c764448f847a) (w 0x39c07b877a8adb 0x168e53b83248ae7 0x1a000c0010205 0xa3418440079cea)) (q (w 0x1cd476283ee8207 0x1e2603b800e8bd7 0xc2c3ccc28b0429 0x1f8e25184728f83) (w 0x2ac2243c117090d 0x9ac0c047ed8082 0x26b6581865e927f 0x283642e80f31089))))) (q (q (q (q (w 0x14ca3e7c4a70f9d 0x177c4714a798ada 0x25163a88944951f 0x14c2549c75d1c5d) (w 0x19ec5254ab98b2e 0x2ea610d8a9a9497 0x1862612c5050939 0x5040f78a9518c2)) (q (w 0x31860f88e1c98a7 0x3ec24f6c5e113d9 0x2c72651ce1f12d6 0x1a3c1404b1d8762) (w 0x2ccc54d82809983 0x9d415c8a091b9a 0x23c3418ce984e6 0x7e42074cfb843e))) (q (q (w 0x354e04187889a7b 0xc9a4f4c2a113d1 0x2de26b4c11714ee 0x1b0c193839d074a) (w 0x87c6744b798646 0x1f326a9cd5319d3 0x1b546cc4d778082 0x18e40178a6c9b33)) (q (w 0x1b0c191802f8c76 0x1acc39a4a6d8d7e 0x18e42148d909b9b 0x23744bd8dc49baf) (w 0x241c00748dd8842 0x2a3e0a08a8e9b8b 0x37ae58a8ed9001d 0x14ca70dc2b10e69)))) (q (q (q (w 0x1f5a717c161002e 0x3a3a3ebc52f0836 0x1d5c3714e658072 0x2bf2735c6d31ccf) (w 0x172a739c6a10db2 0x321c4674eb98aea 0x115c24e4ec1917a 0x3b2602d81609d8b)) (q (w 0x11aa2a6c43d0a99 0x3cee244848d09b2 0x1a0c11084310c7d 0x3d1e47888449e7f) (w 0x35da7adc01d1349 0x15444718331099a 0xf0c7844d778a22 0x92615c82489e13))) (q (q (w 0x25da15cc22d0661 0x1ba27b6c5a10b1e 0xdb45ce4f858d02 0x3cce799868a9f27) (w 0x233a7cacbdd12ed 0x3e470c4f97961a 0x34066808fae9f37 0x247a7cfc7731f5d)) (q (w 0x75447e4fa381f2 0x3e9e34086e49f4b 0x3ea60fa83970831 0x27fa3cdc79b1d85) (w 0x2802225c44b0892 0x1a0c6ab4fad8472 0x3ebe49688d29aaf 0xc2c186837b0429)))))) (q (q (q (q (q (w 0x3eee26e849c9f73 0x2592036c3c300d9 0x6d27dfc5c1073e 0xb844c44fc186da) (w 0x3f164dc83ab1f87 0x9e24a3c2f3128d 0x23413a4fc78516 0x3f260f78902811b)) (q (w 0x379a7e5c39f0e4d 0x2e5c0578e690b5a 0xf0476740af8dfa 0x247c30689029cd3) (w 0x37c248fc0f91be2 0x8444804fcd8be6 0x8d417989fc9203 0x3dd60a68f749f9f))) (q (q (w 0x106420982bb1311 0x2a4e1d58a929fa3 0x1d227e9c345107d 0xeac4a04fd59d52) (w 0xeac0fa87909faf 0x110c4944fd98e4a 0x1d1c2738b969fb7 0xe9443c4fdd8dfa)) (q (w 0x3f864b488789fbf 0x31325a5c14b1695 0x7b452a4e239c46 0x3f8e09d8e0483db) (w 0x3a927f2c5ad0939 0x1c941f08b971fba 0x3f9e0f189028e4b 0x357a7f4c1411575)))) (q (q (q (w 0x247c41f4feb81e6 0x19a43af86e5068a 0x1d7c6cf8879000e 0x247e44480070cd2) (w 0x19a448f89390dc5 0x944534491f800e 0x1baa49cc8791fd2 0x1d7c00386691fa6)) (q (w 0x3a7e4968e9e9b3f 0x34a249cc3391271 0x3b3c198872f0c86 0x217c0a082f311c6) (w 0xce41a1893910da 0x190e74f86d30a22 0x190c334875f0dd5 0x222448f80071b3e))) (q (q (w 0x1cbe25e8ea48c87 0x247e31b8f8b0c75 0x24e621882290c75 0x232a694c04d0cc5) (w 0x28dc4af46438c86 0x257c25e87249b3f 0x1c9646786d91282 0x3aa45ad86a31df1)) (q (w 0x1c9639288cf1d3f 0xd0446787f51179 0x3a96351865e8feb 0x1c9649687251189) (w 0x1d5477cc92d119d 0x8843bb47258e4a 0x2b0464f47778862 0x23c44c4ac18a92))))) (q (q (q (q (w 0xafc3554c9f907e 0x24b46ff87f49f17 0x1c336883f10ce 0x198a392c7250c86) (w 0x92c79b47f5935a 0x3cde346895e935b 0x2e5a17bc2f71f79 0x231446786d91d52)) (q (w 0x19b46f885d51f9a 0x3f0c20a4fbd800e 0x29a43cc88f09f87 0x3e8c2c389408f33) (w 0x1c947e688cf10f2 0x161c07085309fa7 0xcd4467894b0f76 0x3f347e9851110ce))) (q (q (w 0x190e39286431f7a 0xdb41d288f110f1 0x22f2321c7250c86 0x190c3b08725151e) (w 0x190c3aa88ce8e4b 0x299c75246438e4a 0x2852392c6d90502 0x190c4444a158852)) (q (w 0x2a3e004822a8c87 0x2b2a752cb810c85 0xa8c0d74fbd8dda 0x2ace3558ab29f9b) (w 0x2fc05b82bd05d9 0xaf62778616816f 0x33027e9c77908dd 0x17243914cc18e02)))) (q (q (q (w 0x3e843114fe98d1a 0xf444014fed9c6a 0x16602c81629fdf 0x25da752cea510f1) (w 0x7dc3144ff185ea 0x1c9c660872a9fe7 0x3f74559439f873e 0x33061b083b49567)) (q (w 0x247a20fc41f0ef1 0xe7a7fac00b0876 0x83c1844ff78b82 0x2a5e08a8a969ff3) (w 0x14a22c0c5810325 0x198a06ec0dd0b06 0xac5d7452988c6 0x2ebe2608ec68b07))) (q (q (w 0x321272ec6011cb9 0xcec2434c858dae 0x1eee19a87ba890f 0x3b92741c5171d05) (w 0xcd42104ec78cda 0x2fee19a8bfa8843 0x260a255c3350955 0xcec67d4983866a)) (q (w 0x38fe0ee8e3e99f7 0x3542772c5a50ef9 0x1d547ec4d518eb6 0x3e9609c8fa49fb3) (w 0xf12729c2371ca5 0xd047e243c5800a 0x397e5ca8e5e9f8b 0x32aa7fdc3b112f5)))))))))) (q (q (q (q (q (q (w 0xec409283270b8e 0x14fc31786ea9ffb 0x1af42dc87230d82 0x193a7ffc75d0dce) (w 0x7fc75a464f8076 0xbf42bb849c9d6b 0x28241408bc90e4e 0x1a8c3a886fd0daa)) (q (w 0x395a2bbca3b0d42 0x382c2bb500180d2 0x15de46786730c5a 0x28244b28bc91fc9) (w 0x15de2bb8ea49793 0x25a61d8811712d1 0x190a5a5c5491695 0x240a705c8bd1f92))) (q (q (w 0x341c66d884d03c2 0x1bf436986431c16 0x261c4164e0b8ea2 0x20d2801c5870b32) (w 0x1d443698e0b19b6 0x36e2705cea5119e 0x233c7059005867e 0x3f6c4624e0b9d4a)) (q (w 0x15de2bb8e0b0a22 0x15da705c33f0dd5 0x136432e4577925a 0x401e33788c49fb7) (w 0x233a57fc75d15fd 0x1940b24997932e 0x1e347dc41eb83d6 0x40261a28ada9f73)))) (q (q (q (w 0x122a805c6c50e51 0x15dc465500d80f2 0x403e108830c8aef 0x320a808c5f91bc1) (w 0x3fb405990138bfe 0x11741218aeea02b 0x6660cc83f2a02f 0x231280cc4a10ed9)) (q (w 0x161c4f6501b846a 0x190c37e8987203b 0x3cc42b501f8ea2 0x400c66e882ca043) (w 0x1bf42bb901f2042 0x401477c87511d4a 0x400e4658ef91d4a 0x18b433986a11475))) (q (q (w 0x400e80188bca00b 0x1b8a544ca891069 0x18c43ae8d070d7a 0x17041d88c030e56) (w 0x24b450646318eba 0x400c2bb80e10c62 0x2d2c46446319d4a 0x2b6c58d892d0a56)) (q (w 0x400c3ae8631067e 0x1a8c5e446319d4a 0x18b433990051476 0x3de4079883c941b) (w 0x2a240a58b49141a 0x1cb430585110e12 0x1d7466d86fd1a0e 0xcfc6434a0d8da6))))) (q (q (q (q (w 0x15dc7528631141a 0xd841f24577a006 0x232a318cebd1566 0x1b4c4a745778aee) (w 0x28363368866929f 0x2ac256dcb6b10cd 0x373c21e8663045a 0x1b640a580070cd2)) (q (w 0x2834462862d119e 0x11740074ab18c86 0x15dc55880069697 0x10f46e74ab1925a) (w 0x4047e94bc9825e 0x186401d90189807 0x50454a8c5302c6 0x14bc00d80e703de))) (q (q (w 0xa02629c5110a62 0x3aca5dfca09177e 0x1f1a683c27706de 0x3de65588ea51e86) (w 0x22647c48cfb107d 0x3de46f18ea51562 0x22f2801c577000e 0x390280cc6431eba)) (q (w 0x314c07380f71eee 0x22f4462883f11b6 0xbc46c64c538a22 0xec41698325119e) (w 0x3cc54a8857087a 0x87c288883f0282 0x2ac475280e10c86 0x354a169d0191ef2)))) (q (q (q (w 0x19a416986650676 0xb4e7528ab1000e 0x19141d88a990661 0x5040798a9510ae) (w 0x87c28888c5107e 0x2ac4752900301c2 0x2262321c2d3000e 0xb4c6f1864319f6)) (q (w 0x3a945588577000e 0x15de238861685a7 0x22f4321c75d0dc5 0x247c0168c888ccb) (w 0x18b433a842d13d6 0x16c42e1849c9533 0x444290898a9563 0x33ce2e38cf299f7))) (q (q (w 0x2d526a9ce9f1281 0x10b44f5891f005a 0x2d5631685c70cea 0x10e4566802d0a8d) (w 0x105417289889b1b 0x74c28388269313 0x22fc3b085b90c52 0x592752c1c91116)) (q (w 0x202c48e4f7780d2 0x8443bc480b8dfa 0x18b433a89ea9ef3 0x292a80cc20d2007) (w 0x184a80fc3430ebe 0x88456650218b0e 0xe043d350238c5a 0xe1c3d3502586e2)))))) (q (q (q (q (w 0x3bbc781502786ea 0x3d4c0a0890d0d2e 0xa2c7a44eef8282 0x20441aa82ad00b6) (w 0x25bc19783311cae 0x190443c814105e6 0x19f443f4f538496 0x8b402a83eb04e6)) (q (w 0xcc472b815f1022 0xbcc4b7820d1d9e 0x3aec43743eb8282 0x1b7c1a68f5307d6) (w 0xa2c1aa8f48869b 0x395c40882ad1de6 0xbcc4b78ecf0662 0x33e409443eb8282))) (q (q (w 0x27042a386c70a42 0x3d4e21687610b72 0x21242dc8fe710e9 0x39d443e8cb71aa6) (w 0x92c1a683eb10e6 0xfaa1a6c64105a6 0x504179896f1832 0x1d5474f8ae69093)) (q (w 0x3aec4378e7510fa 0x212442f8063102e 0xd3c72b815f0392 0x50432086df069a) (w 0xc3c14283f4869b 0x3aec444481786f6 0x1d8473489889093 0x217e16988a90b72)))) (q (q (w 0x217c1d5835d10b1 0x5040af81c9104e 0x26261a18a4a90bf 0x5040b0806510bd) (w 0x57a42fc7611312 0x22a442f889b1d4a 0x50430587611312 0x22fa42fc3e905a6)) (q (w 0x212480f885f1fc6 0xf2c7674849869a 0x2126424887890bf 0x400444a86790dd1) (w 0x2bfc7e486d510ca 0xd3442483491196 0x9899112 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,83417800140907063963435015),(3,6980034645),(15,515044718053547161499015979150),(19,66800826099900788803485832),(23,8560307180278673342613),(24,9482513769128321556613),(31,468430992672219143),(41,8191322753158112985223),(43,144128933447737351),(44,184665178586136583),(46,77380661420849020725223623),(53,633902378470275643323539177662),(54,222105711403052),(64,923348437818286213),(70,70125113957525223174865041),(73,1121523314164293729),(78,544759511306622050728527675525),(87,77380661434359820211462366),(89,139103322218702),(91,515041091128496350622567727240),(98,6198808639032118452264),(104,108312298430598),(109,12081062043),(110,117661972979867),(117,210474592314386611514491682822),(119,1823973793681547270),(126,83018967064646),(129,490925348289396781),(131,25389360799403214108672004),(135,99516339626118),(144,563000535318634528),(149,954848893111279751),(154,423386199231766547),(164,47834460635161),(184,27203708975713965157236780),(193,4021858608821228085256),(197,9224371956933029240979),(199,8043649699386536173714),(203,4612109407376003186714),(204,292768063861006357),(207,418870503634346005),(208,475422778704764485921533329460),(209,102265387180181),(213,238708374114467845),(214,7416419879479216906373),(225,141304358510688),(231,69823350833181),(242,160950945671151469604966121478),(245,328798508603834385),(246,436871705521209361),(267,1013398437112283152),(285,10847144917140509089798),(292,126455716831366),(298,136901614051380),(316,37479061866046405432672284),(330,631417429234200764237563035796),(343,3355828239),(345,990909029768831124),(348,11207589910),(350,436900846203306001),(353,120960574455941),(361,16979255381),(367,2361444477154332344336),(379,210474592314386612064247398404),(422,626467481985997644138887192596),(428,9371648620262064889941),(429,7121289988698641997972),(430,47832312815641),(436,136904768676024),(455,19345063877848428137775132),(459,106115557081245),(461,1013398437112578076),(463,1153060607593136285),(471,9445872477612233072813),(475,9298023808193998979227),(476,1135012671898681500),(479,1044959372122824868),(482,1324114371378741267),(492,8523595835),(496,140200686117036),(501,3763527633344072458260),(517,9482495732737499103368),(527,14942245545809868374022),(528,905329640121639048),(546,1148524020670898357),(549,31133160660864922755940356),(560,999917328669024391),(567,1819489987679658030),(579,8301940156211544694937),(583,55617081744409742328144007),(585,12839492374438441771036),(586,224306412503116),(597,9445881489759290073248),(616,38387453479846891496267846),(618,968384434159108228),(619,77378373745327715944472721),(636,3542180230654153293840),(641,1144052860663341242),(644,554659404659050867546205044872),(653,14757823148216879308818),(660,74357498236005668105797767),(678,109407715909714),(686,122060220711062),(689,1013428127551529110),(694,27203967239142594794635270),(695,563017029805154349),(696,7416406362083265028244),(697,1842018978516606982),(699,3579091728801565245449),(704,122608030015634),(705,108313439338637),(721,6678523091085048389780),(723,47834259333127),(724,307037240588872628475169177628),(742,1135030266232471708),(745,436900845800595473),(748,1783495277937418316),(757,906210496653136089734894305340),(789,495453140528185385),(792,5192928284428498097113735378665628),(793,1049455825259896980),(801,1139547611433074913),(807,342312608973602825),(810,1076488417469587590),(811,76170886942897517291208872),(812,1121531562716209305),(816,1071984270166769830),(818,1139547611433074784),(840,8744680027829260558468),(890,69825498669118),(892,869283249036984348),(893,98967322140813),(914,77077581330138582339649705),(919,130307094978766),(926,1157563659545469103),(927,9482775003198496850098),(933,1153061708313116862),(934,1134992873709256724),(950,2804229396311381688324),(951,213856219611140),(952,216055242866692),(953,218254266122244),(954,127556503052325),(955,127007083274373),(956,222652312633348),(957,224851335888900),(958,68725651243059),(959,563000534983155748),(962,3252501),(963,1787975784061992985),(964,761192459464155268),(965,3350811),(967,3219749),(968,77380661164111953577476256),(970,3350821),(971,3186983),(972,10773281374154447331332),(973,1328615222764298316),(975,216057927548972),(976,77380661434346623454322867),(977,217707194990636),(978,216060075294796),(979,222105241501740),(980,224854020571180),(981,3837359658831538552840),(983,121332028120386467543837097988),(984,68725651243067),(985,8707881124070914588813),(986,572010485097168925),(988,3350845),(989,9408978994412616229012),(990,1783494178157273166),(991,3252549),(992,88253540411941717050294276),(993,3318085),(995,127006747828393),(996,3252551),(997,3318087),(998,30830486416546749686530052),(999,37480242601799905253564444),(1000,222657145061452),(1001,217709342736460),(1002,14647120165776485146642),(1003,574458888172952667170584305746),(1004,27381252195),(1005,9408978994412817555616),(1007,26374619235),(1008,98966247743509),(1009,3837341644433029382212),(1010,2662693),(1012,4422080338314117699579800034803847),(1013,1139516821281841321),(1014,47833521070087),(1015,3285359),(1016,8338811117012024787004),(1017,7859218289095257071676),(1018,76775866388575340004229286),(1024,1134992872366907445),(1025,18135842856281025699545094),(1027,5839003698),(1028,140202833862860),(1029,1153061709319733421),(1030,8523538485),(1031,77078282130749907755303060),(1032,4026966036),(1033,900803498021822473),(1035,292763115857379348),(1060,626467481986074222374982721556),(1071,47833118318617),(1085,810733705034899477),(1131,4362567709),(1132,463922444504809545),(1133,463924093772251215),(1134,60755643725625465079406749),(1135,69827377741886),(1136,8523849822),(1137,51682885672982),(1138,6383316631413488566420),(1139,563009333223923780),(1140,69825297276990),(1141,110511187443849),(1142,9408852908468268966048),(1143,53332152991769),(1144,46733271146521),(1145,7121289988699581522068),(1146,869294245831483545),(1147,1148536116574019782),(1148,468430990793293846),(1149,463922444504735766),(1150,382835107532316694),(1151,8523849825),(1152,38385534833790349327089670),(1153,47830903496724),(1154,7859263343236157448361),(1155,828761848581095571),(1156,1153061708313116883),(1157,8302025743298712903840),(1158,69826370846742),(1159,69825297104918),(1160,51682885394454),(1161,959353042293014660),(1162,563000534983155732),(1163,9445872506202152935572),(1164,4161183766),(1165,5838979125),(1166,1153061709319864540),(1167,76473118397796776538341508),(1168,1148539965200285846),(1169,436895898602283028),(1170,69827377725500),(1171,6936791021115222950025),(1172,5839142982),(1173,5839167558),(1174,8523538517),(1175,968391031363108997),(1176,959382182841196677),(1177,270245118056046617),(1178,833250051756654632),(1179,1148557009912430812),(1180,1044959371854258309),(1181,1157562001754161216),(1182,1153060609405583580),(1183,70426718155570332015206548),(1184,1148557007965921468),(1185,990909030104211609),(1186,1148557009912299708),(1187,46733606690845),(1188,201766424133708),(1189,1148557007965921461),(1190,9408852909568585900192),(1191,140204713124072),(1192,1153058407294894249),(1193,563009333223759925),(1194,1062973770363863209),(1195,74357498236005668642955430),(1196,1040449725517078678),(1197,9445872513898734166197),(1198,1013427028241260745),(1199,1153061709319864508),(1200,1013428127148482695),(1201,69827176415297),(1202,1148557008301686972),(1203,689132662241525788),(1204,9335164991572211376281),(1205,106115355779241),(1206,7822288786995836600404),(1207,3557064724),(1208,1153061707239112815),(1209,9371635122109512581172),(1210,84122639433780),(1211,3320765255823988736044),(1212,140754200223928),(1213,846777897163399315),(1214,959370087072440467),(1215,117110136283270),(1216,120960709206164),(1217,9335065917328211648672),(1218,292763116058705949),(1219,9445872513898734067869),(1220,626467482428845619739913035796),(1221,1139527817807241364),(1222,995415378712182941),(1223,121510330744989),(1224,1044947826982305928),(1225,105015844151461),(1226,959379434061930643),(1227,1139547610493157502),(1228,6641553030194527731764),(1229,7895931627206777421888),(1230,725165861937872960),(1231,47834460618772),(1232,1139534415481462938),(1233,139103053660317),(1234,382843355748802580),(1235,140204444229816),(1236,1148557008301629628),(1237,1153045214363123867),(1238,1116994422614433833),(1239,4362387481),(1240,572008835561537558),(1241,968358042658717828),(1242,118207768879236),(1243,869294244422164616),(1244,77380587377133459179020441),(1245,10133848102),(1246,572025878662783005),(1247,119861063303365),(1248,120960574963913),(1249,106115557138606),(1250,959379434061930644),(1251,83023128215684),(1252,562996686222671901),(1253,117112082866324),(1254,959350843269759108),(1255,117108257235078),(1256,7416311777694326096017),(1257,7416419867933875028113),(1258,1121531562715979828),(1259,828761849185075333),(1260,76170886942901916948562052),(1261,1044959372391325892),(1262,53332622934045),(1263,7933059319581075726472),(1264,139102516822221),(1265,69823350849574),(1266,1144052860663316655),(1267,6789122481387425824901),(1268,138554371514557),(1269,1044959372659728548),(1270,53332488675393),(1271,4095636601008770613294),(1272,8707908162161353261224),(1273,69825297129494),(1274,4362510374),(1275,4685936918815998222377),(1276,69825498456112),(1277,9445881522749001547998),(1278,5838880806),(1279,3320765255821304053764),(1280,2140029502323630850052),(1281,3320792278522472734724),(1282,1135034664614461636),(1283,76171071437359852419358856),(1284,139100905971886),(1285,69827377741889),(1286,92367097765991),(1287,9298203972522273767557),(1288,4026966052),(1289,4095636594410358423596),(1290,1139538264241840329),(1291,1139538264241840292),(1292,9335160511064274591891),(1293,4161183782),(1294,869295895300423853),(1295,6644285478),(1296,109413085282471),(1297,6510092336),(1298,436900846605959197),(1299,3320765255824928448516),(1300,436895898602676292),(1301,69827377856604),(1302,69823350874150),(1303,9335160511064878760114),(1304,414377900465627165),(1305,436895898602479645),(1306,69825901010985),(1307,139104127500494),(1308,140754200363239),(1309,9408961004756541432034),(1310,51682885673030),(1311,140204578291884),(1312,51682885550105),(1313,572010484829044761),(1314,47830903496712),(1315,436896997510029337),(1316,83015275585544),(1318,47830702170132),(1319,4095636596059961507884),(1320,414377898519330836),(1321,69825498677280),(1322,184665178586136593),(1323,999917328064299046),(1324,12684107808),(1325,4612100396326712680473),(1326,1121531562716111001),(1327,33551454981403057256972292),(1328,563017029805252677),(1329,490941842641748012),(1330,1121523315238314152),(1331,1040433780048076967),(1332,46732801245209),(1333,1108007568553975958),(1334,74659729605326637284892836),(1335,7084112727589907767321),(1336,563009333223923732),(1337,562985691106377760),(1338,8560226109437798293637),(1339,103915996954781),(1340,222854899770652609344622968838),(1341,68725651431484),(1342,563000536661000252),(1343,141304358969468),(1344,141303955308668),(1345,1044959372122628260),(1346,8523137049),(1347,828761849185280148),(1348,7379400274594278998037),(1349,382835108740366361),(1350,53332018634777),(1351,810742502202318983),(1352,9445854497302006735017),(1353,9335178538108174475421),(1354,47834259308569),(1355,66497856775238581711151237),(1356,76473081499814376750088360),(1357,1139538264241578148),(1358,56629009915929),(1359,864776896871931929),(1360,69825297104947),(1361,292766963879641105),(1362,3355754521),(1363,122602056810528),(1364,6308945990),(1365,108308070047826),(1366,22542136057863),(1367,6510272582),(1368,139103053717710),(1369,77380661434359820144066734),(1370,1245207),(1371,118211795779732),(1372,563003285440184340),(1373,3557081110),(1374,141304358969440),(1375,69823350931488),(1376,139644487000149),(1377,108311694352518),(1378,117112149426308),(1379,99516876472454),(1380,47833453740054),(1381,69827176357953),(1382,1044959372659425413),(1383,8560307180826013089926),(1384,563017029335293981),(1385,47833453740057),(1386,69823350751257),(1387,815249949046530182),(1388,108312969494662),(1389,109962438058089),(1390,572013783363952665),(1391,4058752127208035762198),(1392,77378373754333815486283921),(1393,562997787881611284),(1394,562997787881611289),(1395,77380661164111953577377937),(1396,959350843269857414),(1397,562996688168656916),(1398,9076766449452570189865),(1399,136904701427878),(1400,77077544414117043620905126),(1401,633897540553135672388972970128),(1402,1121520016703365304),(1403,9076811512392852299974),(1404,1108009218089869510),(1405,76472859994754359898669204),(1406,9408979023553500029150),(1408,77379554359465331444269213),(1409,139654017376430),(1410,66497856833789775383339156),(1411,38387490413869084560539692),(1412,468430991665971238),(1413,6789217068524942598277),(1414,8523849815),(1415,9445746396615486808224),(1416,9445872500153832251552),(1417,9445746396066401747101),(1418,7416419867934143488133),(1419,828750302635278469),(1420,117107921231941),(1421,16711999672),(1422,9334881263145278742681),(1423,77378373754333815083688096),(1424,67623992074276),(1425,846777897163235461),(1426,1035937873579024425),(1427,9371594577066536214561),(1428,105014636109975),(1429,117661166788679),(1430,9076843046387410083975),(1431,77380587377133459514589332),(1432,959382182505652377),(1433,1022420481855627428),(1434,1148526767771533384),(1435,887266306565939208),(1436,1022418282630906004),(1437,968391031027835033),(1438,77380661420849018577494191),(1439,9445872500153832145056),(1440,1013430327111630998),(1441,1148541614467629206),(1442,1017921279804940452),(1443,9445602261633180622909),(1444,463918595878494230),(1445,1040442028197036164),(1446,8560329696077853819015),(1447,1148541614467727510),(1448,14362534021),(1449,79169199677481),(1450,5132021622404738795317990031360157),(1451,69827377684545),(1452,1139534415078768788),(1453,139101174472878),(1454,562996688168853533),(1455,959382179284066437),(1456,9445872513899606802629),(1457,69827377872958),(1458,936859236566106183),(1459,7379400259749999550525),(1460,9445881518899099295766),(1461,109959283810345),(1462,138004548583588),(1463,9445872506202152796324),(1464,69827377684542),(1465,140754200363223),(1466,69823350874141),(1467,8486403092793753395252),(1468,633902378470167534939766292628),(1469,14647106647829904506884),(1470,14647138180724011745284),(1471,562985691710447648),(1472,5839003701),(1473,12080308289),(1474,810733703222796349),(1475,8117526758668903694468),(1476,8389140509),(1477,4362510365),(1478,77380661164109754017374368),(1479,12819259414),(1480,7047444454062500708488),(1481,1112492474403037317),(1482,3136320334185749331972),(1483,9445881522749001416894),(1484,106115355779217),(1485,218254736023556),(1486,7121289990348714803263),(1487,1130538760830238870),(1488,144131132672245765),(1489,53332488708128),(1490,9445881521099733065823),(1491,8523595801),(1492,1139538264241578153),(1493,5838979091),(1494,4160954387),(1495,130302598054029),(1496,9445881522747390746814),(1497,414377897445457925),(1498,53332421550112),(1499,46731391868947),(1500,1148540514956067020),(1501,5570543638),(1502,2147688468),(1503,9445872497403442348204),(1504,468430992672604201),(1505,8523726945),(1506,7674777890300112208007),(1507,1139527817807437981),(1508,109411541114965),(1509,1148536116574019785),(1510,1139527817807634633),(1511,77380587498746592842129556),(1512,8523227183),(1513,27490542338055),(1514,9408979023552426025150),(1515,328785314934104086),(1516,4161159193),(1517,1807965588250882678806),(1518,68725651234845),(1519,9408965508355497582782),(1520,69827176046639),(1521,69825296998447),(1522,1148557009039663292),(1523,614076294861681134167680811156),(1524,38385756176707584581222416),(1525,1040453574143418569),(1526,4685941425713019625513),(1527,3288719382),(1528,27491079413798),(1529,68725651152941),(1530,68725651284027),(1531,3837386691975651647561),(1532,3837386691425090527264),(1533,9408852893623049855136),(1534,12818202662),(1535,1157564200911634496),(1536,2515249074903823188992562502352900),(1537,210469453973824877519932899334),(1538,141304359002176),(1539,141295700901952),(1540,130857387614409),(1541,990910129817288852),(1542,572025876515348512),(1543,25389360799404313821626372),(1544,68723839295520),(1545,468396903785209861),(1546,5172638446277990141194655717916862),(1547,1040449725718405270),(1549,1108007568553697430),(1550,562996688168656921),(1551,69826370846779),(1552,76170591758968490734878868),(1553,68725181653069),(1554,1013429776953229457),(1555,1819489987478298665),(1556,117111478722707),(1557,9076798001594171441302),(1558,50583642480708),(1559,468430988847120392),(1560,67103315764160739926622246),(1561,122060219670551),(1562,2147688456),(1563,1144052852139499615),(1564,1824027674583752780),(1565,7674750867053080666247),(1566,46731391901721),(1567,563003286044188704),(1568,563003284902903825),(1569,563003286043754525),(1570,1130504673687797908),(1571,9076798001593969074199),(1572,981902929958609095),(1573,968391031363379333),(1574,74357498236005667501834374),(1575,1044949476249747589),(1576,959382182505652371),(1577,69521499453781177245638677),(1578,77380661420849021262217422),(1579,77380661434351023514378446),(1580,1040453574142902404),(1581,69827377872990),(1582,66498484090639526938181777),(1583,139654017458350),(1584,436899746289295377),(1585,4362510361),(1586,4021732521227411881988),(1587,269898736994379865885369737277),(1588,8560081976655523119113),(1589,56629211316271),(1590,56628204453895),(1591,255033179362054345897000714244),(1592,53331683303456),(1593,140202431144134),(1594,563017030878896181),(1595,1076486768202145926),(1596,1013431426489106636),(1597,123709890928846),(1598,1013427028241268932),(1599,119859250946199),(1600,436900846606229533),(1601,9445746397715132653728),(1602,1139547610023649464),(1603,140204444491960),(1604,1139534415078654100),(1605,609136020865038158979241525385),(1606,127556503502957),(1607,67626274054166),(1608,9408979023553499766974),(1609,6789217058628868120709),(1610,905307647540011140),(1611,136905708085432),(1612,609136020496080754009288392838),(1613,9187514494832574906515),(1614,7932928701997742432391),(1615,92917927051288),(1616,828750302635262087),(1617,9335065917328211648665),(1618,135805256892580),(1619,1153060607123431581),(1620,76472675617387814239641748),(1621,626464158657640977000998150292),(1622,707149264137109638),(1623,136905171460193),(1624,136905037242564),(1625,1108003720128938134),(1626,120960574890132),(1627,1148557007496159389),(1628,1139547609352380600),(1629,1842020078028251140),(1630,232759931426677612220204130308),(1631,120960709206212),(1632,7084410015749225414812),(1633,9445872506202488479932),(1634,572025877857476637),(1635,52232909922324),(1636,633883637721715640168799756436),(1637,1126035162276708530),(1638,120960574963845),(1639,124257968619625),(1640,7268863942938726662278),(1641,238708374383042582),(1642,436884899660742676),(1643,544758000333963606812479692934),(1644,436895897662758937),(1645,140754200477897),(1646,53332488675357),(1647,990909029500035205),(1648,4362510358),(1649,10133970997),(1650,9408884439714182586569),(1651,122601385640006),(1652,9335097437577800917128),(1653,9445881514501254799550),(1654,936859236700463237),(1655,1040449725517054102),(1656,8560239617486827618436),(1657,9445872506201683009693),(1658,65893873629402568479416468),(1659,7416419872881677353108),(1660,9445872513898734166173),(1661,139102516387987),(1662,8560329699926145007752),(1663,9335178530960543547549),(1664,2398360480550706520068),(1665,45943830283361617287807000),(1666,1139548159443837116),(1667,19647221523256692541898758),(1668,9445746397715132317841),(1669,140754200043689),(1670,1108003719927685270),(1671,1121518367436087446),(1672,1153060607593390268),(1673,1153060607928934588),(1674,9187347846801680384148),(1675,4161183769),(1676,1153058408234492057),(1677,140754200355017),(1678,117112082899092),(1679,1148544913002610895),(1680,562985691710398496),(1681,53332622934041),(1682,292768063391268881),(1683,1121523865665151129),(1684,74357498236005667501695111),(1685,17181909223),(1686,8523259929),(1687,1013427027905642644),(1688,1108007568553951367),(1689,1121518367436087431),(1690,562996687028002841),(1691,628947897455209185317934907527),(1692,75264192600716641195188359),(1693,76775608134141813517041800),(1694,58337681405931764137042065),(1695,1153058409711034565),(1696,77380587629357581253386388),(1697,328780366661992465),(1698,77380661420850670529659086),(1699,81917643235378),(1700,1139528917520589001),(1701,1139527817807241369),(1702,1139528917520195737),(1703,68723033743380),(1704,77077322904563873509220500),(1705,1148557008704340161),(1706,8560329692229227577479),(1707,1148544912062750855),(1708,138003609215111),(1709,9335065933273747693721),(1710,1013427027636887700),(1711,15944596504596),(1712,8302034753246612496544),(1713,16913375373),(1714,69823350931481),(1715,4362567705),(1716,6789217066326187810969),(1717,81919455436868),(1718,990909029500231833),(1719,968373436022988947),(1720,120960574455955),(1721,633895424932924320242417828000),(1722,117111478452371),(1723,252566065287064973457032888324),(1724,9335178524913699397813),(1725,69823350931504),(1726,9408852908469007302810),(1727,1153061706366836926),(1728,9408852908469007327386),(1729,1044952225498603718),(1730,1153060608667254995),(1731,1153060607123661005),(1732,7674750867053080682629),(1733,9445746397715199697049),(1734,1044959373129588869),(1735,69823350874134),(1736,138554371571901),(1737,83573018247301),(1738,1108007568822427783),(1739,1126036811544150194),(1740,136904701313193),(1741,1040449724912705683),(1742,69825900912665),(1743,9445881522747122237628),(1744,32988905840665),(1745,436884902144081949),(1746,64987400661665223802036359),(1747,53332488675360),(1748,609136020754357694537387278470),(1749,8117436686676624883865),(1750,53330676531260),(1751,990910129817165977),(1752,120960709206217),(1753,1108007568822427798),(1754,117111478493331),(1755,7416419867933875028103),(1756,140204713124024),(1757,1139534415078768836),(1758,1148557009039925468),(1759,1148557009039925461),(1760,7859141737249454194841),(1761,1144037465621381325),(1762,6789217063576334811268),(1763,1157565308946088000),(1764,51682885287958),(1765,139654017433777),(1766,69826370846771),(1767,47834460635158),(1768,9408911461862038323398),(1769,2535603286540910613948541442342918),(1770,4685878361574743728172),(1771,76170886942895869164757156),(1772,1139514621720789020),(1773,1842018980395655174),(1774,563003285440069692),(1775,1013429776953229513),(1776,123709689569481),(1777,126451958227017),(1778,51682885484566),(1779,9445872513898734149806),(1780,1139532205316579349),(1781,60755311558116503454810246),(1782,6789194545579406041221),(1783,53332622778385),(1784,51682885672985),(1785,215419098104922177101034045444),(1786,563000534513369133),(1787,47834259144711),(1788,1765472083670319150),(1789,69824827367449),(1790,129757941899301),(1791,6510272597),(1792,35738289143837),(1793,122601385639958),(1794,53327991848980),(1795,9335065929424987136153),(1796,950360688592978068),(1797,1153058409375244441),(1798,118211795820692),(1799,959372835650085017),(1800,4021858626415561875526),(1801,1153058408234393753),(1802,1153061705090981983),(1803,77379554359468630516039833),(1804,563003285574426644),(1805,572024227046481959),(1806,436899746289025041),(1807,106115422920873),(1808,7416460405278793474196),(1809,4990064567963310287404148496597126),(1810,55616823422429918951276679),(1811,990909030104375444),(1812,53332488675353),(1813,74357498236005667703169159),(1814,8744801638765309755528),(1815,3136315801445440061445),(1816,1130524467044843668),(1817,7416352313939464470676),(1818,1153045214430617760),(1819,122609573044256),(1820,7121204408760111628421),(1821,1139534415213011092),(1822,9445881518899099844731),(1823,572010484829126721),(1824,1837521980522930254),(1825,56628204609558),(1826,9335047902374241239068),(1827,1153060606586691772),(1828,959367887847760019),(1829,47833453633555),(1830,463918595274121235),(1831,4094124070),(1832,495453140528119846),(1833,57181517258799),(1834,4058752127208774099017),(1835,47830433693704),(1836,54432000286740),(1837,954862087519248519),(1838,1148538315932745878),(1839,309510702373046268248740380676),(1840,5838782483),(1841,563017029335531597),(1842,30829305680793252013350916),(1843,1148554810687815905),(1845,140204444549345),(1846,7932928713543084351635),(1847,8301904129062719357064),(1848,85771571437601),(1849,9408979015306290381007),(1850,1040471),(1851,109957673000977),(1852,3209967671400791711748),(1853,9408852905719624155286),(1854,122060220457095),(1855,122060220211335),(1856,1040455223679312073),(1857,6107619353),(1858,123709689569425),(1859,1153060609606779053),(1860,53332622811168),(1861,240187571441019956135555612716),(1862,126452360929359),(1863,30829305680793252013326340),(1864,1144037465621504206),(1865,69825498456124),(1866,9076870067985174569126),(1867,135804451725513),(1868,9298059812248247607377),(1869,27203967239144242988359686),(1870,68726725238869),(1871,1148557008704118973),(1872,1819489987612450848),(1873,563003286044024861),(1875,495453140527947798),(1876,140204712665279),(1877,9445746396615688069273),(1878,8744747577974843482260),(1879,8191322730618124664967),(1880,67103316016415098771914884),(1881,18135842874295424141901830),(1882,58337533764408135539343493),(1883,7416460411875863240837),(1884,8265145769249046364316),(1885,47833118089236),(1886,864795044384989340),(1887,8560329705974398263431),(1888,136901546721376),(1889,1783478785128718412),(1890,981896882443313287),(1891,544992182982221832),(1892,328776518169952263),(1893,563003286044188737),(1894,990909029500002437),(1895,47832916992025),(1896,9076870068535266394151),(1897,9999654948),(1898,30830929165428868883472390),(1899,1783457341564592145),(1900,828750302635253896),(1901,56629010014249),(1902,314474553411819013518439956524),(1903,436895898468089885),(1904,436895898468065297),(1905,13745371881480),(1906,562996686692442141),(1907,382835107062530056),(1908,136903627710648),(1909,75264118773201901591314632),(1910,68009936535594184767242373),(1911,8560329651539981877273),(1912,7268485583388174262297),(1913,47830433603591),(1914,14966317181),(1915,51682885648403),(1916,17046364245),(1917,136904701386905),(1918,707149264137011332),(1919,28715308994614063085436932),(1920,69825297104934),(1921,47833453936665),(1922,1139534415213011140),(1923,1139534415213011077),(1924,3320765255824458637356),(1925,4685941425714160476201),(1926,140204444549304),(1927,1842007985816510510),(1928,391853304118059033),(1929,1112492474403037348),(1930,122604069830694),(1931,3837251556495415607321),(1932,69827377856572),(1933,69826371108929),(1934,572024229395619905),(1935,572010485164728400),(1936,382843355748802585),(1937,7859182271293958594710),(1938,6789122479188201316487),(1939,1035941177416278159),(1940,255033179472752825838554259477),(1941,2140029502324100751364),(1942,68723436593188),(1943,572024229798355023),(1944,3099395315889243996164),(1945,490934144717930540),(1946,69826370871355),(1947,1153061709319610556),(1948,3837283095438514528281),(1949,70126184003803232857030790),(1950,17531121683047830522052612),(1951,129755862343813),(1952,68726724976693),(1953,108307734503444),(1954,436895898468458528),(1955,9371630605862749831221),(1956,30829748429675369062522886),(1957,120960574963733),(1958,563017029469773901),(1959,1139540463197888669),(1960,120960574529669),(1961,626465669814974047030357459076),(1962,56630687711273),(1963,554003234286264358),(1964,33551012273072582468943916),(1965,3136216737647807332357),(1966,6510272577),(1967,1787976882365546500),(1968,57181517570055),(1969,7859141721854412128389),(1970,2398355985748044693545),(1971,436884902143926289),(1972,436895897461628957),(1973,14647097629632178044934),(1974,37782363340203724858834988),(1975,807168341448865030987638505513),(1976,1842020077893992452),(1977,9408979023552627589310),(1978,56630687973383),(1979,328785314934104084),(1980,14942101413027458990086),(1981,441403896880578610),(1982,572025878461669447),(1983,68725651497020),(1984,68725584339004),(1985,123709890871453),(1986,136905707946153),(1987,69827176546369),(1988,47834460266516),(1989,131407076245681),(1990,88255421988844984502124548),(1991,98530332314965985013850118),(1992,37479061866046405634015260),(1993,7121271971551084273725),(1994,309512818435961461018982711325),(1995,17046675543),(1996,123315045836199241475309646),(1997,4612122915425703338009),(1998,5192923324204495051146783974752400),(1999,2398360480549229871108),(2000,1148541615004565708),(2001,414379000178581529),(2002,46733606690841),(2003,1153058410314793129),(2004,77378373727307819205763225),(2005,468400752277233669),(2006,31131979884579026288918532),(2007,1144050652847726677),(2008,9335065917328211706009),(2009,292763115857453076),(2010,46732801286149),(2011,69825297096763),(2012,117268202818066882914058244),(2013,131406270963916),(2014,137997232824385),(2015,1148557008301310109),(2016,8117288054694178029629),(2017,633901772789642017670159474848),(2018,77380587498735596450586777),(2019,37479061866046405432614940),(2021,9445872513898734010525),(2022,71635791567149200395419796),(2023,56630687735849),(2024,77380587498735597725876384),(2025,19647295310230786880356356),(2026,77380661434362020241326273),(2027,1148557007965921437),(2028,9408978994412817457305),(2029,74357719601440902302277839),(2030,9445881522749001294014),(2031,139101174472756),(2032,1112492474402766900),(2034,1139534415615606988),(2036,1153060609606656157),(2037,46731190542358),(2038,9445881507354093650080),(2039,2576026970911664750211264705363974),(2040,27203708975707367282163756),(2041,9445746396615687774361),(2042,5132024102214232180264296217116819),(2043,1153060607928680605),(2044,270245118056177705),(2045,1139511872942481555),(2046,1139527816062607517),(2047,1139547610023633080),(2048,391853302507315220),(2049,127007888842916),(2050,140204444541135),(2051,126450884223017),(2052,1153058407294967961),(2053,1139540463332327612),(2054,8560226109437932413063),(2055,238718270792957957),(2056,1148541615004590281),(2057,9445881507353221210272),(2058,77380661434348273527234720),(2059,1121523314298577031),(2060,127007888842789),(2061,15435374631),(2062,121502545141825),(2064,121502545199136),(2065,1044962121438535813),(2066,1819489987679600669),(2067,1819487788119474205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2580333,get4 s2580333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2580333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354c46983df1d9d 0x292e16988a90b72 0x226c42c83ab16a9 0x57c80081c903c6) (w 0x22a44348a4b117e 0x21241a6814105a6 0x1d7c695434d9312 0x21a62dc8d529093)) (q (w 0x21e44c488490699 0x2626588849c869b 0x53419880410aa5 0xd361a6883e9497) (w 0x3f2a57fc75d1a55 0x138c24e4b558b8e 0x299c21986630cbe 0x1b1c38086ff0a8a))) (q (q (w 0x16e433b862d0d7a 0x39a64df85469833 0x3d3c393868f1831 0x3a960fe8fd09833) (w 0x11d27a7c50f0a9d 0x4fc02c4fc98942 0x3f2e2dc8cb480b3 0x30626f9c20f1be5)) (q (w 0x30662e383ab0ec2 0x3a961d587611d49 0x22f27f1cb2d001d 0xf1c6134fe795fe) (w 0x21744348852a03f 0x37ce1798df290d3 0x58c1e480691d1d 0x40a62d38ecf0662)))) (q (q (q (w 0x230c60c834f1d49 0xd3e4348cb70b8e 0xd3c60ccb831111 0xd340788e7501c2) (w 0x21321a7c2d3114e 0x227a752c8531f96 0x39d44674fcb996a 0x40b60788856a057)) (q (w 0x7bc0a082f32051 0x143c07280f51112 0x32dc32080e11316 0x40ac1a6834f205a) (w 0x389e2e38e269317 0x226471385e11e9d 0x40b44c580e10276 0xb4c453834d069e))) (q (q (w 0x262e2638c00869f 0x1812713c85f1109 0x2d52302c4970932 0x1bf43a88caf0d46) (w 0x40ac42b8cb71c4e 0xd3c1a680f115fe 0x2a4c42f888096ab 0x354a549c6fd05a6)) (q (w 0xf04440806b0b6a 0xb4c2a48ecf100e 0x213c3a88a9305e6 0x39d41698b55115a) (w 0xd3c36a834d01e2 0xed21a6c87900d7 0x145c2a7434f86c6 0x1dbc3c181048b6b))))) (q (q (q (q (w 0x1e0e28c8ef6820b 0x286a1a6c34d107d 0xfba549c3dd045e 0x219a5aacfb31fde) (w 0x8044c28e2796a6 0x17cc4474ef78392 0x223a7a7c5d51ab6 0xd341a08fb3901a)) (q (w 0x40a605380b49fdf 0x2d6c1ff85830a16 0x1c9c7438dbb1532 0x361c24e86ff0a3e) (w 0xd2c3b086291c6a 0x5d40b9800f1fde 0x46408e810d0b72 0x1d847e84173869a))) (q (q (w 0x20441b6888902eb 0xffc1018fb287ff 0x3845c085b902e6 0x2b0c0bc4173869a) (w 0xffe5ac85211912 0x80c2c1ce75111d 0x5ec3b0834a9587 0x1dc596862f122e)) (q (w 0x32242dc817907fe 0x2b0c5ac86cb0d82 0x5ce1a68b8102e6 0xffe2f9814b13e5) (w 0x3eea0b9c17310f1 0x5d42c149f3895e 0x3d3c488830b06da 0x16e4070816702d6)))) (q (q (q (w 0x3d3c2a74ac3825e 0x2e045618b590a1e 0x5cc097834d0b72 0x2e4417284169587) (w 0x28c0b4816b0a16 0x2d646a589c116b6 0x147c5a887271d0e 0x38d46c3849d0dfe)) (q (w 0x21bc4cc87610c52 0x5cc561887d07fe 0x5a61a685490b72 0x230a0a6c14d17a5) (w 0x5a60b48875101a 0x5ce07480fb0ef1 0x409a0b4cfe702d1 0x2034439417382e6))) (q (q (w 0xb4c0b488ad05a6 0x10641608b5a90e7 0xcfc4374999882e 0x147c29f486f868a) (w 0x3aa47ee4ac38b62 0x2abe2218aae97a7 0x8d46e44f4f918a 0x215c1ae883e9f67)) (q (w 0x3d227ddc889196e 0x8d45524fef87b6 0xbcc721502d85e6 0x5040f18cd2a05f) (w 0x3ece0a58fb2a063 0x1b42819c141205d 0xd0c7d350358a3e 0x9ec13e83e49f4f)))))) (q (q (q (q (q (w 0x33e62e38cf8a06f 0x23ca81cc2b90cc5 0xf8c67548f3823e 0x350e0ef8d42a077) (w 0x23b270ace1515bd 0x356c41f503d8406 0x354c2fc88c52066 0x1a3443c8867093a)) (q (w 0x40fe2dc894b1b7e 0x1a342dc8fa11ab5 0x352c1a74fa19b7e 0x259428f8d7d1286) (w 0x110c569434f8b72 0x1c48144ad3846a 0x80c71a4d7d801e 0x1a9e353903aa053))) (q (q (w 0x40ee2dc896516b6 0x35fc48489431981 0x38d430f81f709ba 0x118c3334d7f8bfe) (w 0x11d2820c6a50486 0x110c4b5822d18d2 0xcc420d862f0c6a 0x1514752886910aa)) (q (w 0xbcc18580e101e2 0x1a5c56f48698282 0xf8443b8b770e96 0x1cb40a088691aa6) (w 0x21a64a58cb71016 0x354c43bcde31131 0x17e44e0883f10d2 0xe647d08a370a3e)))) (q (q (q (w 0x16e46df896506da 0xc2c078885c90d3 0xc7a5bbc36d0756 0xcd44ad821f0d92) (w 0x380c5cb4c69874a 0x3842a286c10a1e 0x50476788110782 0x2b7c1e08970972f)) (q (w 0x187a6f1c1411e06 0x35fc24e4e0389f6 0x33c094434f869e 0x3a96280861e9aff) (w 0x190a7d0c6c71b75 0x16e46a050438d7a 0x1bfc5b08ac29a83 0x1c9c3178fa096c3))) (q (q (w 0x36ea661c5b91986 0x16e44df8a371b0a 0x36ee7f4849c9b0b 0x16e43938cc32085) (w 0x3e8680388989987 0x2d22739c5ff1ce5 0x154a5a4c8070d72 0x378e0a08de30baa)) (q (w 0x3e460828f911f55 0x1862750d0251d41 0x410e27890078b3a 0xf24822c2cf07e5) (w 0x52c4d84ea19d42 0xf4482249b187be 0x411e0e8885ca08b 0x2772824c1d11095))))) (q (q (q (q (w 0x177c4d8504b8baa 0x143c2a68484a09b 0x23122a6cbcd0116 0xe9474f88791f9e) (w 0x413e4338889119e 0x215a828c7830209 0x171c2c38da703a2 0x233c82786fd0e4e)) (q (w 0x3b14007504fa09a 0x15347668ac3090a 0x1536216808b1b6a 0x3de4184505390fe) (w 0x1b43c182f31496 0x3de61fa82d507e2 0x3a242c684ed02e1 0xfc416a86130c2e))) (q (q (w 0x215c152889907ea 0x21e46538a091ada 0x219c1b6904f1ef2 0x329e50688c482e3) (w 0x37ca0b8d02102e1 0x5c27bcc0e901f6 0x2f6c1fa41718bc2 0x20fc43381411b92)) (q (w 0x413c1b681dd02e2 0x407439341718bc2 0x1c9a5edc8cf0dfa 0x177c30985871f7a) (w 0x774827817117b6 0x410424e4171a09e 0x2efc35e86ff12fe 0x2f6e3168727179e)))) (q (q (q (w 0x32ea0b8c1711179 0x1e0c7b84cbb80be 0x2e8602f8ba09b93 0xfd27b8c05f0355) (w 0x247a7dec38105aa 0x247e2168d6d1d9a 0x40763848e75180d 0x20aa762cec50909)) (q (w 0x20622a6c89f0a9a 0x19d4246504fa0a6 0x413c3aa854ca0a7 0x182c80e81708a9b) (w 0x413e08c8546a03b 0x18f431f862d0d0d 0x10b42e3904e8d0f 0x20ca82ac89f10ba))) (q (q (w 0x3d7480e505783ae 0x205c1678802a03b 0x38401a837d130a 0x35b42a3800f10f2) (w 0x26166da842d1d9a 0x1272584c2351611 0x161c6a950598a3e 0x411a82dc613119e)) (q (w 0x41760e483410fb6 0x20427a7d05b1e9d 0x2d6a0cdc19d0336 0x2f420c8417058e) (w 0xd04175808903fe 0x153c2878d4aa0b7 0x417e0ee814b1096 0x3d744d88f4f1111))))))) (q (q (q (q (q (q (w 0x3f12830c1d11e9f 0x215c4448c070b8e 0x3d3c0ee89b10e12 0xfd27a7d01d20c2) (w 0x416c40d4fc5859a 0x270443f8e770a9a 0x26c40a5854f0a1e 0x1a0c246454d89d6)) (q (w 0x327c44c842d20c3 0x161c2a6506382ae 0x40747a786170c26 0x10b404790608a9b) (w 0x7447ae854ca0c3 0x185c27590628a9b 0x32dc82e5063a03a 0x418c4d8905f20aa))) (q (q (w 0x15367a7901d0a9a 0x3d7a4d8cffd1095 0x5c2124f4f828a 0x40e27afc47708e6) (w 0x15322a5c43d0a96 0x6410a454d8bc2 0x41562218de2a073 0x3eea669c14119a5)) (q (w 0x3943bd4fbb8a9a 0x11c42a9505d81ea 0x417e8218ec30c2e 0x154c263858d1801) (w 0x300630b86131d12 0x300476184f3200d 0x1dc43c0905f00de 0x1be00980e30ee6)))) (q (q (q (w 0x1bc08385e10f05 0x57c0b180131de6 0x50412582d30e12 0x40747dd883f03ae) (w 0x2112037cf5d0a9a 0x1be2a6806f209a 0x184c74485171315 0x17842a9854f0c2e)) (q (w 0x57c0b18ef30026 0x13ce384806f0282 0x1ba2a6c7cb0f39 0x33a2037c4f303ae) (w 0x1ec21044f38d06 0x1e0634189ea8ee3 0x12223cec34d1079 0x23c6da842d1696))) (q (q (w 0x2ccc3c0498ba046 0x222410f83a5066a 0x241436849eb90ee 0x1b64392839d05fa) (w 0x19ac43f49058dfa 0x38475d4c01910e 0x262c10f834c99d3 0x1ac446c498ba006)) (q (w 0x407a565cacb0be6 0x5941f883f501de 0x1bc45e4ec383c2 0x401e81d903e9f77) (w 0x1a341a7501da056 0x16e46df89651016 0x3eec80e88889017 0x40743b08888a03b))))) (q (q (q (q (w 0x233a80fcfbb203b 0x2b2c436503f9596 0xfa4417880b10db 0x202c78588ce9597) (w 0x2b2e56583e9107e 0x3c442218de310d9 0x3eec56d88991596 0x1d4c81f486da03e)) (q (w 0x407c7dd886d1132 0x2b2e08c854090db 0x32d2436c86d1189 0x202c4194ce999d2) (w 0x215a785d0071017 0x12748278e351dee 0x32d4169883f12ea 0x1a3480e842d1586))) (q (q (w 0x21b44e086c70e46 0x38475d8fbb0b72 0x3eec80e85b9196a 0xfb45504f1190da) (w 0x17544c2830b16aa 0x37841be8ef70c42 0x413c0078857006a 0x20fc4ba88cf1d9a)) (q (w 0x3844e08521085a 0x25cc42243ed996a 0x2b0c16983ec92e7 0x3aec80e85b9085a) (w 0x38480e8f110ea6 0x219c7dd85b9196a 0xdb45cb43ed90da 0x1bc44285b912ca)))) (q (q (q (w 0x26161be8e0090db 0x4d2550c01b08e9 0x40ec43441358a32 0x202e037880b10d3) (w 0xd040ba87eb082d 0x202c44788450406 0x1bc5ff8fbb0b72 0x221475488c28fd7)) (q (w 0x35cc31a872296ab 0x2d6c37f8b611586 0x40a46ad81750c12 0x223c42283410406) (w 0x1fac5aa85b91016 0x2e04037854917fe 0x1d4c1a7417587da 0x1a3c34685b912ca))) (q (q (w 0x39d40ba434f9b7e 0xdb446b885282eb 0xcec19388851ffa 0x21d410f8e0f023e) (w 0x1bc1f681751076 0x21e465188888c13 0xfb430481750fd7 0x87c19d8e089017)) (q (w 0x39d44b9887d16b2 0xb4c40583e9069e 0x5d61f6860902ea 0x1e02304c76118d1) (w 0x20fa3c0c9c10d96 0x334c42e417582ea 0x2ddc7e181c903fa 0x3b3c6f183c1111e)))))) (q (q (q (q (q (w 0x16e40378bff05e6 0x202e2218add1f76 0x21a4436842d10fd 0x8843c0486d80de) (w 0x223c44f87819ea6 0x55c0378bff10da 0x202c73a83050b72 0x1cc42a9480b9f76)) (q (w 0x1cc60a08f0315be 0x16e4444860910f1 0xfb40ba880b1f76 0x21dc4f587809017) (w 0x16e40ab880b1112 0xfb61f681751f76 0x2d223c0c2f51a0d 0x25947e5480b8282))) (q (q (w 0x359c75d836d01c2 0x37ec7dd880b0b72 0x23140bac17507da 0x202e0e5816287db) (w 0xf34777486d8276 0x1b0433e8e2a90eb 0x4fc0b149738d96 0x233a4f5c1e11d86)) (q (w 0x16e46b3836d12ca 0x2d2675d883e95bb 0xc9a5aac0c30209 0xe9419b88f31952) (w 0x2d8631a832491e7 0x371c7854b778e52 0x1bc1a6816902ae 0x18d43944b9787da)))) (q (q (q (w 0x12748208a090342 0x147c2198439001e 0x1b0436386cf0a42 0x47c4a188f31912) (w 0xc142dc862d0e12 0x20cc034886c8343 0x2f3c1d2886d90c2 0x3eec5cb81a10b72)) (q (w 0x32ac5f348f387da 0x23cc3b0886c97cf 0xfb47dd8b970342 0x1d841a889b090db) (w 0x1b7c4368dd9179e 0x3eec5cb81a10b72 0x4004419486d87da 0x1a3c5ed48f390c2))) (q (q (w 0x1d841d2872b0d1a 0x16e443680e111e6 0xfb47dd8b970342 0x21b621c863c8343) (w 0x3c24e9041177d 0x44c093868d0d1e 0x2f3c39586bd0dfe 0x21fc3b083a51af2)) (q (w 0xfb43168b970342 0x5a20d0cfbb0b72 0xfb4037834d069e 0x3c8208a08869f) (w 0x147c21c89bf16ee 0x1b0436386cf0a42 0x18b408f89431912 0x2afc56e48f38b72))))) (q (q (q (q (w 0x3ff4417884703c2 0xfb447986df06a2 0x3eec0d083e9069e 0x2b744f58856905f) (w 0x3ff4417883f00d2 0xfb447986df06a2 0x3eec0d083e9069e 0x1b7c1a88be706da)) (q (w 0xfa41a788f30b72 0x20be1f68fbb0342 0x2d22436c22910d9 0x20bc07083ed11e6) (w 0x3eec0d083e9069e 0x1d5443441a19132 0xfb40378169069e 0x14a2037cfbb0342))) (q (q (w 0x147c00789bf0482 0x2d6464486c10a42 0x47c33b90230c5a 0x16e4304888882d3) (w 0xd3e7dd81a100de 0x233a294c3ff1089 0x5a433b852910ea 0x1f1c7dd8905069e)) (q (w 0x68433b8ba900de 0x5c2037c3ed0c5a 0xd3454c891f0e36 0x262c316842d0c6e) (w 0x5a603783ed0cea 0x3c6f0845d0905 0x16e465a8ac30226 0x19d40b482291f76)))) (q (q (q (w 0xfb40379003085a 0x5046478f1c80df 0xf1c4bb41698bbe 0x6862fe855a82e3) (w 0x3d8a1a7c7571a55 0x14742ad43c7810a 0x14a6339865c87db 0x31d2304c22f1e79)) (q (w 0x164c082482f8d12 0x164e3b987d30f7a 0x215a0c2c18506bd 0x21a612a835f9716) (w 0xcc2479c4a90d15 0x39407a86091736 0x288432e490585e6 0xb0458f491f8cbe))) (q (q (w 0x262e35f8a048583 0x6324d8c75318ad 0x27ae06b8363034a 0x26844594a218e4e) (w 0xb4c37f8727034a 0xfa430f8507040e 0x5f254cc5ad0c46 0x18ec0d183b5062e)) (q (w 0x12043938e8706c6 0x157435f847b08fe 0x148c4d08a210abe 0x188c0fb861f0dfe) (w 0x2a6445983178b5a 0x266a1dac2d307d2 0x188c3058d5b062e 0x1bfc39343178b5a)))))))) (q (q (q (q (q (q (q (w 0x2a6616988b29337 0xdb4106830f10f1 0x11ec23f87270c76 0x157c2ae887b0d7e) (w 0x188c1038a2112b6 0x1c9a103c61f0a0e 0x148c4d08207034a 0x1bfc1da83171532)) (q (w 0x6962d682d30c46 0x6342ae800d08d1 0x636393836313d6 0x63436e8a211b65) (w 0x142c0fd8a991342 0x1bfc24c849b034a 0x6362d686230c3e 0x696440806f1105))) (q (q (w 0x2d642c283630345 0x229c2d686ff0a3e 0x16b431186ff0e4e 0x311c23b418d831a) (w 0x4dc3bd41a382c6 0x592103c4950262 0x74c40c431783be 0x18c0b2436383aa)) (q (w 0x17ec229855a876b 0x21ee0e5884c9033 0x3b8a4d0c5fb1905 0x1b2c33349eb80c6) (w 0x2bf2333c6dd0ab6 0x136424e4a218db6 0x2bf61ef832e95bb 0x219c179902f1192)))) (q (q (q (w 0x2b742ae812f10f2 0x16b410187610c4e 0x13743554b1f8b7a 0x1d845d88a2107c6) (w 0x80c3b08627163e 0x2c7e2fd80b28d57 0xf7c19946ab8d56 0x8b455d887d1693)) (q (w 0x157426e812f0cce 0x17ec22f8e730c4e 0x80c3b086ab0166 0x12cc2578b6e8d57) (w 0xbcc184820d093a 0x1d8471a8f9d06da 0x80c31185f71d56 0x1aae35588790ec2))) (q (q (w 0x38d4755849d0a0a 0x1d8410186230bee 0x2dbe27f80b290fb 0x1aaa58fcb1f0c4d) (w 0x21f458f887d16de 0x3422355c2030ec2 0xbbc059887d8bf6 0xebc2098fd10576)) (q (w 0x1aac7d88337074a 0x28a15dc7610406 0x26645c885051bda 0x6041d48b5b20b6) (w 0x22420c84171372 0xd04101876105d6 0x142c7f28eaa85df 0xbbe3b082bb05de))))) (q (q (q (q (w 0xb2416086c51d29 0xd043b082e1082e 0x24f464587230406 0x4b40a78ed90a4a) (w 0x16f47558d870966 0xb844dc898305de 0x80c15d83410ec2 0x5ec65089b2825b)) (q (w 0xaec1a0812d05df 0x37b471c412d8406 0x1d8417082c1025a 0x4b615d83410406) (w 0x2cfa1d4c5f70319 0x1274101876116b6 0x4b63b083a9025a 0x1574355c12f1231))) (q (q (w 0x104c1f487eb0782 0x189c26c82bb0682 0x1d8409685fb0406 0xb0413646c596b6) (w 0x20c71c802d05c2 0x5440a7800f0d8a 0x17ec31384d90aba 0x80c15d8341025a)) (q (w 0x1b6c0d0412d8ec2 0x26841d489888343 0x4b63b08203025a 0x2e7a15dc15312b1) (w 0x1b1639182c18d7a 0x15742b0857d0c0d 0x181e341863e8afb 0x1fae350845f1ba1)))) (q (q (q (w 0x57a4c4c38b1b41 0x1e8a4ccc1630026 0x3dca4d9c12117ea 0x1da24dcc6db0bfa) (w 0x1cae39587290dfa 0x88431d802504e1 0x1b543168528963f 0x26fc2db853e8a53)) (q (w 0xe247fc4b6f893a 0x8a459c8acc96ef 0x2e7e2c58494972f 0x14c401b80171729) (w 0x2e560af81650a6a 0xfca5d8c1251301 0xe45004bbf97de 0xccc4cc816305f2))) (q (q (w 0x28065d68bbf065e 0x2f3e36186cf0ab5 0x18ea5edc37d1d25 0x2e942a94be78ce6) (w 0xe5c2094ba595be 0x17a446c4bef83fa 0x20bc31f45e98a2e 0xc3c185820d0d66)) (q (w 0x1bc451482f86fe 0xdfc1844bff85a6 0x320e0eb8bbc98d3 0x1e8a644c6031771) (w 0x26fa226c44d0f92 0x129c3f14c8b8b56 0x28862fe8a208fc7 0x1a52647c3cd1219)))))) (q (q (q (q (q (w 0x16fc6b04ca38866 0x5ec719834a9953 0x341e0768f6a9957 0x342611c84470ca5) (w 0x3b46adc5150a61 0x18440de86189ac3 0x2c3e2db8b0e9ae7 0x18426bcca7b0a61)) (q (w 0x17f43134dbf8bca 0xf5c60f4dc78eb6 0x25461a18950983f 0x29aa6ecc5bb0a8d) (w 0x39ac5814a6b8bfa 0x1b543398aef0cbe 0x169453d8aea9bc7 0x2ec62dd8bb09bdb))) (q (q (w 0x1a246b18fc10e1d 0x156c71b84849bf7 0x39c07b87789c03 0x197416286ac9c57) (w 0x264c20c4e378cc6 0x15470049938826 0x38062b0812f02c6 0x14fa743c6791899)) (q (w 0x1b547434e958b76 0xce43b186e69d0f 0x3b0e3408a049d57 0x2d12582c2991609) (w 0x178430842918522 0x3bbe2fd8d30968b 0x253277bc5f71a61 0x1ac42a8494d8406)))) (q (q (q (w 0x3c4638190349e17 0xeea78ece7511a5 0xd861b0827b07c6 0x281279ec7530319) (w 0x3d4e24189db93b6 0xe3416b81830e1d 0x3d8e08e85428307 0xc2418581010429)) (q (w 0x41a7b5c36f05ea 0x377a7b9cbab1d9e 0x188c71a86290bf2 0x2a8e0f88aa29f3b) (w 0xf161e2879b0f05 0x15042a38d3f122d 0x1b2438c83208f37 0x13c42cd86188e33))) (q (q (w 0x33c62168cf0922f 0x2d605f84df0169 0x58a678ccf11395 0x17dc5b74d3f80b6) (w 0x16ac2db8adc9f77 0x26fa7e0c6230c4e 0x31642b0857509c2 0x156a270c6dd0a3a)) (q (w 0x3f0e36e865d09ce 0x139e27184e70ab9 0x58a617c069185d 0x68a7e5c05b007a) (w 0x34a46264fe580d2 0x1b7422f8af69a53 0xa3c14483f495ef 0x401e1e089189ff3))))) (q (q (q (q (w 0x6d40c9c57b0325 0x31462908c50a03b 0x39407a83770c11 0xcc44b78a1116ee) (w 0x3bc750501f85e6 0x40d61798c6881df 0x1eb409f805705b9 0xaa43d3879f0ef2)) (q (w 0x3c5a02bc3f507e2 0x132427b413f8ce2 0x387216ec6190c26 0xedc0da44f78b3e) (w 0x79c27b41b18362 0x13de2fb8db2876f 0x19a43d6c41b105d 0x2f9a70ec007133e))) (q (q (w 0x10bc7b14be78c5a 0x3d8e2d985409e2f 0xdf442e8d4b11a9 0x4646ec503b86fe) (w 0x12342808a069bb3 0x1502503c4311e7e 0x364279fc5210226 0x414c235503f874a)) (q (w 0x2b12826c009010a 0x32840c08541004a 0x2b160fb85bb1bb2 0x1a2a692c1d91a49) (w 0x1f4c378870d0ade 0x1fdc2cb84f109da 0x7bc3c385970c32 0x165c61186188adf)))) (q (q (q (w 0x416e0a78560a0a7 0x417e24b849b0b9d 0x38326c1c67f1b05 0x259c2a05063819e) (w 0x419629585870b3e 0x1572697c4331a5d 0x38d430f816f09b2 0x16fc04e50678bf6)) (q (w 0x95458d409d8932 0x41ae08a8178a0d3 0x3a579caf30e8d 0x24094506d809e) (w 0x2dcc3178cf28253 0x1d1c7c5841096e7 0x33ce2cb8e288e8f 0x3ea27c5c2f90c11))) (q (q (w 0xe3a5c6c1f5171a 0x34aa1c7c3d707ba 0x76c30c4fa98ec6 0x41c618080dea0df) (w 0x34c2af857f0da1 0x364368457f819e 0x15042a1857909c2 0x18b436e851d0afe)) (q (w 0x11a2270c00b01b3 0x3c6a2bccc731b2a 0x16c3b9457f8bce 0x2e1446b405b80c2) (w 0x100e20181ae970b 0xe3a78dc90911ed 0x136478d438f879a 0x1b5c1f64f1b89ba))))))) (q (q (q (q (q (q (w 0x32366468712a0e7 0x31b27afc7bf1ebd 0x6c5134c6d807e 0x2f4e36d8bd2a0eb) (w 0x3f563aa86db1fa9 0x35242168c490905 0x41e63aa8bd2a0ef 0x198a06dc0db0da1)) (q (w 0x11643168675058a 0x1b4635486ad0dba 0x26c283dc0790909 0x179c5d349b18bfa) (w 0x370e24b8dc2a0fb 0x11ca20ec41d1451 0x13b430844cf899e 0xa7c0514a298bc6))) (q (q (w 0x18b433b8ebe853f 0x23b4808894c9d7f 0x33be2328cee91db 0x185a5afc11d16bd) (w 0x25da808c55f0baa 0x1b742af507f8bb6 0x48e0918912a103 0x244e69989c71a1d)) (q (w 0x348a4e3c5b70939 0x35c0074d0f8bce 0x4a6006812881af 0x34629f80d10b09) (w 0x3152691c28707e5 0xa1c50050838e06 0x379c16489faa10b 0x26026f3c6fd0e92)))) (q (q (q (w 0x421e28e8ccd1226 0x31c2844c1fb0c41 0x1dcc3e98c7189da 0x1f4a845c131026e) (w 0xf347b3508d80b6 0x2f40f980a2a11f 0x45404e50918172 0x2ea204ec1f70016)) (q (w 0x10ea5d4c62d0cee 0x20d2849c02b0976 0x21c6438884d022e 0x9a4331847d17cd) (w 0x1b54316867f04c6 0x2d0c292815284c7 0x11f636d85fd0ab6 0x6ac07a801512dd))) (q (q (w 0x130e3d984c28357 0x1ece41c80f110a1 0x3e7a84ac06f1199 0x58c16a8131026e) (w 0x4c60ea83f107ea 0x89431c82a10649 0x2b3e5638ace826f 0x3e7e034867108e9)) (q (w 0x18f2517c523145d 0x1ca284bc229086e 0x3c4424e50998b86 0x2d4c4444f118d42) (w 0x3b9677289c8a137 0x213284ec9bf0c6d 0x427e448889d1392 0x130a56dcadb1195))))) (q (q (q (q (w 0x12fc26084bb096a 0x42743488be6897f 0x1a46339862d137e 0x65a4f2c9e51605) (w 0x27ba0cbc5130b1e 0x1cd415584d30ad2 0x31d425683ef0e6e 0x1cd61bf89250dde)) (q (w 0x1c4c15484a512ed 0x4845fa83f507e2 0xec01c8ac897eb 0x113c2a6823a9593) (w 0x1536102887c889f 0x1c3c2f584ad1291 0x1c442b486ef124a 0x2d8c46f84d30dde))) (q (q (w 0x169e35c85a68bd7 0xccc4cc80411ee5 0x240e0a08f031206 0x3a2a4a4c6db14d5) (w 0x3a2430986170b16 0xcbc11d833094d7 0x3a2e3a98de68477 0xa243874f038b82)) (q (w 0x3842144c38307de 0x38463f18a2b094a 0x408a7b9c5f70c4d 0x1d6c35350238cee) (w 0x5d632081748d4f 0x196268cc75f1a31 0xce457a50a18dae 0x3cf62fc8f3ca147)))) (q (q (q (w 0x2a5a75ac27d1d69 0x16dc7524a9783e6 0x35063ae8d409d4b 0x2e5a661c75d1985) (w 0x80c6e34b97824e 0x3bde2918ef69b8f 0x3c6a82dc52520b5 0x117c7e14f1b8c06)) (q (w 0x3b961c58ee49f87 0x378a227c041089d 0x19bc6174de38c5a 0x128e25185a88cdf) (w 0x281a2d4c3c9177d 0x4f469f4a07810e 0xee631883b8977f 0xaca098c0690261))) (q (q (w 0x1ddc00746318222 0x3d0c24447779aae 0x1c334800f009e 0x3b640c08a0701c2) (w 0xb4c047834102fe 0x281e10180070cd2 0x5e42408ce70c41 0x3c0848f831792)) (q (w 0x80c21e845508ba 0x14445ae8857194e 0x1c43c82d3119a 0x1b647cb4455940e) (w 0x18b4334800d189a 0x1c16988cd194e 0x16bc4768f96985f 0x3c03c848b1bc2)))))) (q (q (q (q (q (w 0x80c3348455185e 0x23342888b5d10ae 0x281c003887905a6 0x5e45e4848888ab) (w 0x115404281150862 0x21e44668b5d10ae 0x1c334851105a6 0x3f40bd44558406)) (q (w 0x10f422e800f0216 0x328207ec007194e 0x106c617800f1ad6 0x329c31680fd1ea6) (w 0x3f6003866905a6 0x3f4476c08f0841 0x80c22a83371d6e 0x11563b8800e81fb))) (q (q (w 0x115400683351b89 0x15472b883e88ab 0x3f422a80e10842 0x1154043842088ab) (w 0x5843278dce88ab 0x267c2888531094e 0x2eac0df87828c9f 0x37dc0758145019a)) (q (w 0x3e24288883105e6 0x11b407e845501c2 0xb4c7c48842819b 0xc2668a2681d7) (w 0xe6e7864f11c6 0x129c23681bf8276 0x3f4075858f0a66 0x18fa503c5110a62)))) (q (q (q (w 0x2044106870b1bf6 0x20b441881fd12de 0x161c0758ae3140e 0xb4c29985310836) (w 0x33407e80070cd2 0x58a066c51108aa 0x10401d8333037a 0x1f8406640eb8f9a)) (q (w 0x3aa066c45501fa 0x3e2426680f701ce 0x28340a08dcf1be2 0x11b407e883f000e) (w 0x3d0c41740cd819a 0x3ae003866901f2 0xbec19080e10c9d 0x1a8c2a58a7705e2))) (q (q (w 0x10f44678dd10db2 0x5046f88a9510ea 0x215c075887906a2 0x19a4288815715ca) (w 0x18b416988cd0dbe 0x3ae0038889194e 0x3b543c280050001 0x16842d2858f0f7a)) (q (w 0x13347a9841b0a5e 0xb4c6e788e3087a 0x11b400386690a22 0xb4c4668a0d0296) (w 0x329c31680cd01d6 0x175451e4001800e 0x3d4c0fb8ca9087a 0x2bac20d8857140a))))) (q (q (q (q (w 0x19a42888001133e 0x329c31682d3119a 0x1c06680eb107e 0x254c3ba877e8003) (w 0x161bf841b0a5a 0x1bec0d882990369 0x358c75681b081fb 0x161c07e86390533)) (q (w 0x387407080050a5e 0xc145ae885703ee 0x2224075883f0002 0x144465388cd0c5a) (w 0xb4c06680070cd2 0x121c0668c188003 0x3842b840eb8002 0x23345ae8ae310f2))) (q (q (w 0x4169851110ae 0x3fc40840eb81d6 0x122421e892888ab 0x14442d2852f0836) (w 0x404780070cd2 0x152e0fb8856890f 0x3ac2a584871199 0xb4c46640eb85a6)) (q (w 0x163c0df8832890f 0x267c2988e1d094e 0x2e0441941bf8a22 0x121c23681bf01f2) (w 0x397a0dfc0cd01d6 0x1f5c26685a10fda 0x144407080f701ce 0x238c6e780070cd2)))) (q (q (q (w 0x129c00140e7843e 0x39c4cf8531198e 0x1444471888910f2 0x334000848708da) (w 0x20fa000c13b037e 0x24aa000c00101d6 0x41d42984003887a 0x319c61640cd8a5e)) (q (w 0x12442c78f811d3a 0xe0c50040e78a22 0x3d3406641bf83aa 0x70c1f08748819b) (w 0x21e455587c68923 0x21dc36f8adb1dca 0x43c2d1454b8b4a 0xbc41798879043e))) (q (q (w 0x8fc4fe86df15b6 0xc331822d0482 0x1b64466854b10ae 0xb4c56d88770c5a) (w 0x1c33485110dbe 0x2842001cef90002 0x152e1c48f19051a 0x1c422b8c5970e21)) (q (w 0x3a2a2b4c6f10ad2 0x4f42b945a38bfa 0x193e02d816502c6 0x17662f185d9092a) (w 0x220a378c4f11e89 0x1bee44588810006 0x293a385cbf104ad 0x237c62d8611160e))))))))) (q (q (q (q (q (q (q (q (w 0x1e161c589328eeb 0x1f1e33a84310c75 0xcba3e6c151001d 0x255a1aac35706aa) (w 0xd5e36e862d0cea 0x28123ebc11b06b5 0x1fb63168547097a 0x20be36d85fd1a61)) (q (w 0x2c6a418c1111ae1 0x19146bb48758672 0x24ae19e8d989253 0x17e02f80f702c1) (w 0x2c4c43e8c250c51 0xb4c03788a490fb 0x13fc2fd86209267 0x156c280846889ff))) (q (q (w 0x1af424b861f1ab2 0x13347be49578d8e 0x132c2648c5a899b 0x57c3c18106933f) (w 0x75c0b18ac91332 0x27f62cb859f0bc2 0x5d6427817510b5 0x280615682b50ca5)) (q (w 0xbcc1978b470615 0xcfe19f86e6940f 0x336a506cf1b0c4d 0x12c43134a3d8dae) (w 0x12f46584a4f8c46 0x2b262b684749557 0x41aa572c6a3147d 0xc6c8014aeb810a)))) (q (q (q (w 0x2d7649d8d2a968f 0x19b45e4c23511f1 0x147c2d589c097e3 0x30961e58dac9833) (w 0x1914227841d0789 0x5147308bab1b9e 0x27621e2c0070a22 0x38dc62684970012)) (q (w 0x119c62646458c5a 0x30b602a84209757 0x25ba617cca1001d 0x250a62dca1102e6) (w 0x38224a1c51f0b56 0x319e08f8b5f0046 0x14c428985150ad9 0x5446db4cc78a6a))) (q (q (w 0x34fe011800e99cf 0x3a487c3df121d 0x3adc6abcce71cda 0x14945a74d63866e) (w 0xf2c6924d6b829e 0xfdc20487489ae3 0x156c5e786c70642 0x87c04643f78db6)) (q (w 0x35de22b848a811b 0x5926dbc3df17b1 0x383265dc15f1976 0x37460af8dc581c2) (w 0x11da6f5cce71bd5 0x1ffc3d2805b1f92 0x274a3d2c69f0ffa 0x3b6483647ff83fe))))) (q (q (q (q (w 0x151a4e9c17f162a 0x12cc31f4435886a 0x10a44c8848304d2 0x2c560ee8a5284d3) (w 0x14ba6f8c6b71781 0x3c326fdc5970a22 0x37406d4e1d8cfe 0x12543458e9c81b7)) (q (w 0x196c3a740dd8ff6 0x193c3e9465b8aca 0x185a327cbb7092a 0x3d5c3864bb789da) (w 0xfcc34582a70556 0x30440908977079e 0x193a090c7d10ff2 0xf3e5da86f118e2))) (q (q (w 0xe14327cbf50c31 0xaac32947f98b3e 0x194e50083f3054e 0x1c32225c9990895) (w 0x1c362cd8611094a 0x23bc09d81350895 0xf3a225c5e103ae 0xb3409f43cf83ae)) (q (w 0x2fd63d480dc827f 0x1ad41988c470ca1 0x1842328c6b90a1e 0x8b41ab44c7898e) (w 0x2fb46198332988f 0x30ce1e682350cda 0x6fe6b38139037d 0x3b8a72bc13d1d91)))) (q (q (q (w 0x16ec844406580ca 0x3a2e24d90829cbf 0x20fa272c4e51e4d 0x375274ec85701e6) (w 0x23a439983870996 0x1ac428984a11022 0x184407f8a330a6a 0x42c68a43878b32)) (q (w 0x12d405144cb85fe 0x9ec1728b91017a 0x185c1438f5885cb 0x2f8c37a83d91d12) (w 0x7741f98abf0afe 0x12cc56e457f87a6 0x1c2e117870a8e67 0x4052474d0130939))) (q (q (w 0x17e44a64b119622 0x270e4e1887897c7 0x298268ace1f10f1 0x3cc6bc4a61894e) (w 0x4cc6374dd58b4a 0x3bdc777849c9c3f 0xe8417484149d5b 0x3b6638187489d93)) (q (w 0x169c0a64ee38db2 0x1d1e75487468b4f 0xa02777c5991155 0xf6c732436586ca) (w 0x10d62db84349ccb 0x21e2786c15119dd 0xbec7c5480f901e 0x22641a28e1c9e4f)))))) (q (q (q (q (q (w 0x22f447f88cc9c3b 0x226480487630ebe 0x22ca70ece1d119e 0x39d44594f439dd2) (w 0x269c4678ee91e8b 0x3d3643c88990672 0x3d4e2df85af11d1 0x188c31485f71bbd)) (q (w 0x18047454ddf9342 0xbcc72188669eb3 0x23127c5c1411efb 0x28f44598f8b1a56) (w 0x23124a8c951107e 0x2a14433823514ca 0x1d644678e751166 0x3d3470e883f12a2))) (q (q (w 0x1d648154f8b9132 0x25447c583431e86 0x25467a68e1d1132 0x22b27a1ce751141) (w 0x40b44334f4d9cea 0x34b44674f8b918a 0x8dc72982b69f93 0x40261ee82af0d36)) (q (w 0x1a6c11b8bd1056d 0x12725e8c3dd055e 0x404e1d489a1167e 0x1bc80ac2d3114d) (w 0x1bf42fe8fd4a05b 0x41ac70288bca0d7 0x381681688b30272 0x3e46f48981114d)))) (q (q (q (w 0x22cc7028de981c2 0x3a946244e05a05a 0x70c2fe81a11eb2 0x3a9628e86db117a) (w 0x3c22d81d71c01 0x337c36d84270c62 0x18c628e8bcb131e 0x1c0c300818b09a9)) (q (w 0x18c424e8c730317 0x1e1442b898f19be 0x233428e8bcb1d4a 0x14d420d86068c63) (w 0x25bc538820d0d12 0x377a303c8cd0b2e 0x215a700c1fd1ea6 0x22f40e18e011312))) (q (q (w 0x18c445380f90c0e 0x181e70288cd05e6 0x215c0fe85bb1f39 0x18c600088a71312) (w 0x2042700c8bd0386 0x1c342254ea586ee 0x5042a786b10a2e 0x1ec61bb87b08897)) (q (w 0x22cc70085e10895 0x3f2470288cd0c0e 0x232c44c88c51f16 0x1784525444b92a2) (w 0xfac07280f51d1e 0xbcc0a08331055a 0x406480f46079d9e 0x5047cd88a70c0e))))) (q (q (q (q (w 0x181e46686411132 0x1904198822d1669 0x4e444c845905e6 0x320a303c6071166) (w 0x181c03588b31bd2 0x181e2258157060a 0x39cc45980b30b45 0x1b640ab830500d6)) (q (w 0x11f473e83568b47 0x2cd60ab84590bfa 0x37a60fe85bb0c45 0x22ca700c1c902bd) (w 0x168c4668b350c62 0x232c30388bd0386 0x112e225889912a2 0x28cc2d1c2ad1f8d))) (q (q (w 0x143c198832f06aa 0xbcc2ae855b025e 0xcbc1aa85a28c0f 0x112c7e445a38662) (w 0x18c64e78e0c8897 0x37d438984a918c9 0x245435881010a5e 0x2cd617985970ae2)) (q (w 0xc2c10680e10fe5 0x226459a88a71422 0x23123f9c8cd05e6 0x5e433a812f1c86) (w 0x35d436588eb140a 0x3884433842d1396 0xbcc44c8119138a 0x1fcc1c5885703ea)))) (q (q (q (w 0x2cd6225883f119a 0x14d43588a610845 0xc1c10887bf1572 0x8d476382591dae) (w 0x20940078d9b118a 0x5e44e8805500f2 0xe2c42b889915d6 0x1c45983770b2e)) (q (w 0x8d41ab88c48f7f 0x1efc0978331045a 0xbcc44c80071166 0x2746683896e8f7f) (w 0xab411982510f46 0x94617989190662 0x3c6cd814b1165 0x4bc575817900f2))) (q (q (w 0x22643df8ca704a2 0x20fc1c5885703ea 0x2cd4453824b0896 0x23343f983770712) (w 0x602128c9511196 0x9444338341193e 0x1fcc1c5885703ea 0x946225883f119a)) (q (w 0x12a400e80350ed9 0x29c429a800f0a2a 0x42408a896f1572 0x229c128859701c2) (w 0x1fcc1c58857166a 0x946225883f119a 0x366c22c907b001d 0x33d480584c28edb))))))) (q (q (q (q (q (q (w 0x6cc25d84c1096a 0x7d41d585c9036a 0xc1407080ff10ae 0x179c7db44b58932) (w 0x3fa225dcbd11f8e 0x12ec4678c070dfa 0x13060ca870907d2 0x231422c82c11a09)) (q (w 0x17242d1812f0982 0x22cc38483e9032a 0x181a160c36d205a 0x166436e84592096) (w 0xcc41568fac8983 0x233a2e4c2f31232 0x157436d85d5070e 0x181e519850f0ac2))) (q (q (w 0x1efe5e88f2f12ed 0x1efc467904b1241 0x130446285c9025e 0x143c28a8513003a) (w 0xdd451985350d62 0xa2c16088570b32 0x127c25a896f1022 0x22cc38482f307d2)) (q (w 0x3d62160c83f205a 0x333a25ac6db180a 0x1de46d98c6d0d7e 0x2f441c390270baa) (w 0x181c62484b5119e 0x7446285c9025e 0xa2c1ba84c10836 0x14d435a8515041a)))) (q (q (q (w 0x1664519896f1022 0x22cc38482f301fe 0xbcc25d40ffa05a 0x219c5498fc68977) (w 0x3c2ea89731f6e 0x23146cd895918b2 0x168c0978aeb0976 0x215c41f88b305e6)) (q (w 0x2bac64a81788977 0x181e1ef89188983 0x28d446247bf825e 0x38cc26088671b36) (w 0x25bc25d88108fe7 0x1c243df87f301c2 0x3fc42b902d1166 0x31cc24e44bb907e))) (q (q (w 0x3c22d8bd30fe7 0x256681688b30212 0x366c82d84b51891 0x256426044b58db6) (w 0x22cc25a81f515d6 0x2ee225ac3e9205a 0x24641e08bd51fba 0x301c36d84b5025e)) (q (w 0x215c0fa84bb119e 0x20fc1f482c101fe 0x3fe81688b30e12 0x53c4e7892f001d) (w 0x136c24e42c182a2 0x15742168ac3090a 0x38344e7807908b6 0x3fc4538d490582))))) (q (q (q (q (w 0x3fe41f902d1166 0x12d636d86011b65 0x254446580ff04a1 0x127207fc44b1132) (w 0x1b6c0e185011eb2 0x13da128c8bd1b8e 0x331442b44bb8f7e 0x377c2db85bf114e)) (q (w 0x11fc23d898a8983 0x130424e8f730976 0x215a25dc8cd08a6 0x16ac2d788a71dca) (w 0x102c5758efc8983 0x329c11a88f9025e 0x10f44e9834110ce 0x273c2a3440b918a))) (q (q (w 0x102c42b8ad1114e 0x1304310848108f6 0x116c22c82030bee 0x229a205c12d119a) (w 0x11ee3778ad10c62 0x11ec42b8ef51951 0x1bbc25d840b1892 0x116c4668251119e)) (q (w 0x80c096845908a6 0x3e5c4664251917a 0x16ac4a6440ba05a 0x70c587880911d2) (w 0x22cc07588a70816 0x94645e820304a2 0x233a205cb0d1199 0x2d04639812f15fa)))) (q (q (q (w 0x306445380011166 0x3bd42ae447b85e6 0x120646688cf0f7e 0x70c6e3850111d1) (w 0x4459812d0902 0x20fc128847b0406 0x2c3c4744001917a 0x102a240c8bd0386)) (q (w 0x268471a88b30b72 0x22cc16085628977 0x12ec3b088cd161a 0x1e44e742c18406) (w 0x16dc21384850a8e 0x233c160849d0a02 0x11ec00088a70902 0x3fc45e820304a2))) (q (q (w 0x2544465844b107e 0x16dc15940019132 0x355a128c11f01ff 0x30a461742b3835a) (w 0x22cc07588a712ea 0xcdc10181ad0566 0x8c5b240eb90f2 0x1c441b68325152a)) (q (w 0x161c27d88cf0dde 0x147c2a3849d0902 0x10bc21a86cf0a1e 0x233430581271262) (w 0x6b600188a7205a 0x229c0d68c29001d 0x3ac41f88790006 0x254446588990002)))))) (q (q (q (q (q (w 0x14bc1ef8bba835b 0x6842b188cf025e 0xb062928c49093a 0x3a7406f812f1abd) (w 0x37e2d7857b10ae 0x161c41f85250582 0xbfc06f883e8583 0x249c43340df8a4a)) (q (w 0x17445a483a3046a 0x12144628761025e 0x2bdc4d08563119e 0x312424e81a109f6) (w 0xbfc160841b01be 0x37e61488a70a4a 0x57c35c85731f31 0x74c19782390bea))) (q (q (w 0x4e41ef8a8511c2 0x188428388250dde 0x17dc46788cd118a 0x1d6c3b085671d02) (w 0x37c4858ddf093a 0x37e41f8c29114e 0x17546548e9d0e99 0x1bbc19787370d72)) (q (w 0x4e43ad88cf07be 0x30f2160c8cd107e 0x16fc21ac8570396 0x140441f82c10c52) (w 0xe943b090128583 0x37c08784348897 0x30a4453844b0582 0x2f4463740df907e)))) (q (q (q (w 0x143c28a82bb118a 0xa3c1bc85310d72 0x3c0088a711baa 0x215c2d28e9d107e) (w 0x2c4c4d0849c8577 0x219c19a8b9286f3 0x10f415d8bf10746 0x13dc5a088c5119e)) (q (w 0x158c24e8e81096a 0x229c0a981390582 0x233406f800f1896 0x21e40d688b30896) (w 0x226400080eb107e 0x1dea06fc9511196 0x398c24a85731c5e 0x238435c85f50bda))) (q (q (w 0xf7c3778bad065e 0xb041bc875b119e 0x112c4668bb1114e 0x20fa0d6c83f0272) (w 0x30b443342bb886a 0x72c09c8a9d02ba 0x21e44628dc507be 0x257436e8eac8583)) (q (w 0x147441788cf0582 0x6b442b82bb114e 0xd4075883f10f2 0x26ac2d58d80835b) (w 0x40ac30581c30902 0x6b44598003114e 0x232c44c800101be 0x3840af40df92a2))))) (q (q (q (q (w 0x6b62db84270a8e 0x1d2429c83f9150d 0x202424e8e030922 0x39d446781c3035a) (w 0x1b3c28e851f1166 0x72430586c10d8e 0x38452641ad8272 0x12745e588b31396)) (q (w 0x25740fe88570b56 0x383445942bb9382 0x6b415d88cf1cea 0x3ab436e82c086f3) (w 0x22cc1bc8113001e 0x257415d88cf1cea 0x215c43c81ad1262 0x6b6075883f03fa))) (q (q (w 0x6b44538e9d02bd 0x37c0e481fd0272 0x226400080eb107e 0x22ca06fc9511196) (w 0x37c075c8bd1bfe 0xaee64f8420835b 0x20fc0a089fd1c51 0x22cc81688cd0002)) (q (w 0x254446580df117a 0x41942638ed48583 0x1ac428785170e1a 0x154c4888fb31496) (w 0x23340a585e10a9e 0xb047078867205a 0x232c45981ad114e 0x22f4000887912a2)))) (q (q (q (w 0x375442b41ad81be 0xdb41d283a3119a 0x128409e8efe8583 0x59428a8513002e) (w 0x3364512815f0c32 0x78c2cc80f31246 0x1dc452a886686f3 0x2ada1d2c13903b6)) (q (w 0x25ec563442199a2 0x219a21ac10f064e 0xcd421a41ed83da 0x4e41d183a503da) (w 0x229a0f6cd63107e 0xe9609c83791ba2 0x215c0ed8d63107e 0x1cba0f6c8bd03da))) (q (q (w 0x1bf47ea8be517a6 0x10d61f48c051282 0x23342cb905305b9 0xb043c384350fba) (w 0x57c0708e0d114e 0x233c0eb81ed0272 0x6b46b1883f20fa 0x21e406f88bd1132)) (q (w 0x232160c8670002 0x23619a82eb0d06 0x6b40f688250582 0x2264000887901be) (w 0x21e4046889883db 0xe8c46e408d8002 0xaec19a81570412 0x21e40f680df1132)))))))) (q (q (q (q (q (q (q (w 0x2892046c08d0002 0x116c0a8855d0baa 0x20940318c348413 0x215a031c1c903f2) (w 0x219c0e48063074a 0xaee512897480c7 0xaec7068a25114d 0x287a15dc8cf0bce)) (q (w 0x8d45f88bc10382 0x10f422c88c5194e 0x229c51285d507ee 0xb0643381c91c1a) (w 0x46c0858209001d 0x72445e887912ea 0xaec16081f510ae 0x215c19b88cb0392))) (q (q (w 0x22f4031883f03ea 0x6b40f6808d10f2 0x22644a8800101be 0xe2c2cf877c8003) (w 0x17945ca40638f0a 0x3e42cb8c3f20a6 0x72c42b408d83ae 0x6b67b6853081bf)) (q (w 0x22b20f6c0f914a1 0x37f2104c8b90006 0xc42742bb8d12 0xc45242c190a2) (w 0x6dc0cb42dd9162 0x3edc309870d0eea 0xa3c37785e711be 0x6ba0cbc5971456)))) (q (q (q (w 0xc3a0dbc3a7203a 0xe961c48f19051a 0x1f5a1d3c5db0929 0x3e4c49242238446) (w 0x167c42743f791be 0x8400744358b2e 0x112e49988b08043 0x1ab223dcbff115d)) (q (w 0x328c31c44818eb2 0x1246339862d17ce 0xa847e644bb8456 0x1912260c8e50c72) (w 0x2c0c62f8245201a 0x18b436a891f1bc6 0x131e69587570ce6 0x10b418d87ed1961))) (q (q (w 0x140658d86732006 0x141e2328d2919dd 0x15ce356827b13e1 0x363450784391555) (w 0x29f22d7c6730c5a 0x149c6cb4005800a 0xea22e8c7030b7f 0x10dc24e46318eba)) (q (w 0x1cbe3598c74886f 0x1d366cb827d0e0d 0x22ba3b8c5f91dc5 0x1414314477585a6) (w 0x15743658d288a0b 0x1df622f85fb15ee 0xc2a3c3c3830f51 0x75c5eb472f8e5e))))) (q (q (q (q (w 0x263c66647d7913a 0xb140238d3a8fbb 0xb163168aef1d0e 0x1fb61698e191199) (w 0x204246ec75d1471 0x15a43fc48e986fe 0x151c09383488ff3 0x175c2da490b9d9a)) (q (w 0x175e2fb89be8b6b 0x21e2488c3431b31 0x217c44440318062 0x217c495887890bf) (w 0x249e23680009247 0x1b5449187591521 0x20fa491c67b119e 0x24be33d86d514ba))) (q (q (w 0x122433089f30915 0x24c61bf8c248cc3 0x165c1bf80051229 0x24ce54c88cc800b) (w 0x250638083011b2d 0xc2418681471805 0xd5a4acc2f31b1e 0x149421d894114ce)) (q (w 0x20ea4b9cba90016 0x228a4bdcefb1f52 0x2c0c16247758eea 0x19cc31686d5123e) (w 0xcbc79383329343 0x9ec356891e9357 0x27f61ef88ce93a7 0x2212507c6a119d5)))) (q (q (q (w 0x25ec4fe834f0796 0x27f61798f64869f 0x2bfc4668a1f86fe 0x24bc433834f117a) (w 0x28ae64e800e944b 0x41a2519c7cd18b1 0x3f2512c83f144a 0x212c1cd822b005a)) (q (w 0x12e425e89c917ce 0x131c13d89f10cae 0xbcc18287090a56 0x286a016c6730c5a) (w 0x12ec13d8de3045a 0xd3c01688810b5e 0x24bc51283050e12 0xb64bd883f117a))) (q (q (w 0x20fc016886f1635 0xb65128b5d144a 0x33340868f0d001d 0x21e207ec51d1302) (w 0x39d4441434f8842 0x28cc0a78c588737 0x39b45918c2e8843 0x7d44db81170746)) (q (w 0x21be2f389dc898f 0x1116573844515c1 0x1a424bdcefb1111 0x9f41818f110932) (w 0x272613d84ba8d23 0x3d8a4bdc97b107d 0xefc5f34a258a3e 0x28ce5968b4c877f)))))) (q (q (q (q (q (w 0x25ec36a86591705 0x29364598673107e 0x19cc8508d2110f1 0xb44bd81dd0796) (w 0x34aa528ca4d107e 0x2a6a52aca5114fe 0x2d4c05c90910536 0x11c00489f9059a)) (q (w 0x18b43398aef189a 0x138c26e88cd10ce 0x294449786d509d2 0xb44bd8a55119e) (w 0xb46578497107e 0x2946847881c93f3 0x18b436a86590ae5 0x1d9c34685738ce6))) (q (q (w 0x29541f4860b125e 0x34ac0168caf12f6 0x27e64fc849d107e 0x9fc07e8ff50605) (w 0x15cc51786ad0e36 0x126424d8a550daa 0xb4657862d13f2 0x19cc850892f14ca)) (q (w 0x1d9c41f8a4d1a56 0xb43058a551a56 0x379a016c97b07d2 0x24ac53240fd8ea2) (w 0x1bfc17f85be8ae7 0x405c352849d001e 0x32bc49c89a1142a 0x19e44a7892b0c5a)))) (q (q (q (w 0x346c3ae85730eea 0x229c679802c8b7f 0x21e42df88cd1166 0x19e416285288eeb) (w 0x24be6f08c4e858b 0x16fc467840b1165 0x346c3ba8abd10f2 0xfca205c8790ae6)) (q (w 0x2b3a2b9c3cd1c4e 0x16fe29086cb0cf2 0x16fc22e8b2d0911 0x1b5433c86cb0a6e) (w 0x10b44bf85428b7f 0x21aa22ec5bf08ba 0x1d4428040c5818a 0x117449582c51a36))) (q (q (w 0x1982162c8790816 0x242a22ec045009a 0x27cc32e4501885e 0x15042a386cb0a3e) (w 0x19e436a86e9168e 0x3cfc2808b4b1b06 0x1ba419c840b058a 0x21e449586d50cf2)) (q (w 0x3c09382c2858b 0x1c543b3440b9e7e 0xc6c39f8d970c72 0xce451c85410626) (w 0x140631686d50dd2 0x16fe367853b16c1 0x19862a3831b17cd 0x1d9c1ce85bf0e51))))) (q (q (q (q (w 0x10cc09b8f110502 0x1b1c36786610a76 0x14a457782430a02 0x1ba451c83390c5a) (w 0x90e20586d50ce6 0x147c58d89bf0cc1 0xe76205824308c6 0x18b433985010cbd)) (q (w 0x102c1218051073a 0xc6c24842438daa 0x378c28f827b0a82 0x2b3c2318051137e) (w 0x2c6c3308f3f0c5a 0x12421cec67311ba 0x150418d83130e9a 0x15cc44443139636))) (q (q (w 0x15cc1cd431b8fd2 0x4dc176831b03f6 0x72418986cf0a76 0x126c82084dd0c42) (w 0xe7471b85291a6e 0x23747358339119e 0x19842198d39165a 0x18b43398acf1636)) (q (w 0x90c4958f3f0daa 0x31606288608487 0x140a121c24310f1 0xbfc48f8d9704fe) (w 0x18b436a800f1c46 0xd8c18d43138ce6 0xb417680a3016e 0x1b54339862d165a)))) (q (q (q (w 0x4dc1788aa48147 0x41046f1822d0146 0x14f44df8af70626 0x19cc2d78a050a6e) (w 0x186c30e88cf0c5a 0x24ac01686d50eae 0x16e42dd85b70b56 0x28e36a8eab1a56)) (q (w 0xc4466540b7917a 0x1c6c65886390a6e 0x19cc31686d50e2e 0xbb60348a44826f) (w 0x2a7c01688991166 0xbfc6654311805a 0xc44699851d001e 0x2dc65787410e76))) (q (q (w 0x28c43a87670daa 0x219c69581370b5e 0xb141218b1b1256 0x40144df40b790f2) (w 0x19cc6958a050ece 0x18cc19241378c5a 0xc463a289090d92 0x171c2d985c5026d)) (q (w 0x90c0518875016e 0x1412051c2c510f2 0x7ec43e40b783f6 0x22cc0f782ec826f) (w 0x219c0168889117a 0xb1444c88791256 0xbb680a88b28487 0x39ac46780a31e85))))))) (q (q (q (q (q (w 0x1912189c6730486 0xb1436a8149087a 0x237443c8e6b1256 0xb405186730486) (w 0x15720a4c8b30626 0x2b5c39f42439a52 0x10dc5f343138aae 0x12d462c831b8452)) (q (w 0x1194189439ba00a 0x28ec3a082430736 0x24ac01681570daa 0x247a121c62d1472) (w 0x14946cb873d13ca 0xc6c0078eb105fe 0x24ac3be8a3909ee 0xc4e3168d390daa))) (q (q (w 0x2794383827f123d 0x276417f84991b2e 0x1b54322862d001e 0x12644e986948737) (w 0xe6c114831b0c72 0x1df469c83130aae 0x18b412187670c8a 0xb1451c892b0daa)) (q (w 0x52443c86730146 0x1bd42ec87388293 0x7bc1e68bd70266 0x7bc34b88a70de2) (w 0x28c44c802d195e 0x5244a788cf058a 0x28e43ae88bd0ce6 0x24ac43386730292)))) (q (q (q (w 0x34a427340a390f2 0x28c444414988be 0xefa051c87910ea 0x220a121c6730c5a) (w 0x27ea162c88105a6 0x2092189c6a10c06 0x4e43eb431b9cee 0xe761be8da08737)) (q (w 0x2bbc12f8a8f0489 0x28c18284e30d4a 0x248118baa848b 0x1bfc665425f8c5a) (w 0x28dc84e43bf8a3e 0x2502181c303077e 0xdbc7a443bf8a42 0x1b9c33d83488817))) (q (q (w 0xb40ab86d51472 0x354a231c0a3060a 0x3644df44919562 0x1272280ccbf001e) (w 0x10b450a82451586 0x2c6c339862d2006 0x3418142459752 0x38dc356846704fe)) (q (w 0xefc00743038c5a 0x1a943fa82810482 0x28c18286d50606 0x408c5d486730c5a) (w 0x2ac42804245848a 0x91428e8fc31d7e 0x2c6c65783492046 0x118c3a8862d0ce6))))) (w 0xb40ab8fe71092 0x91645380a3060a 0x139c577812f0571 0xae605182f308be)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581128),(1,123703179010133),(2,8559852253486671994933),(3,6980034645),(15,515044718053547161499015979150),(16,81923415285894),(19,66800826099900788803485832),(22,16711999512),(23,8560307180278673342613),(24,9482513769126442344500),(31,468430992672219143),(41,8191322753158112985223),(43,14456672959355533238530143528209760260),(44,391835709717291015),(45,1787969185918369801),(46,77380661420849020725223623),(47,382828509992763397),(49,563003283292266521),(50,40133852315665),(53,76473081297118850762317849),(54,222105711403052),(55,139102516093015),(64,923348437818286213),(70,563003285439946777),(73,1121523314164293729),(78,1013422626637553797),(81,16711999540),(87,77380661434359820211462366),(89,139103322218702),(90,7637744768020833730696),(91,9445746396615486447761),(98,9298023796647515365416),(102,2535603285634659092710122863575112),(104,619037123143232547231437594758),(107,85222285688964),(108,8523382168584002363524),(109,75566940541929766276989083),(110,15053106160834894725164),(111,10469253145),(115,562999987039543368),(117,15034138709),(119,19646557345882900944560134),(126,9408979025203304317148),(127,1013427027905683604),(129,490925348289396781),(130,25388475337673277540712452),(131,25389360799403214108672004),(135,99516339626118),(144,2535558723117864623443701752406048),(145,117108525670534),(148,810733705035423879),(149,954848893111279751),(150,1139534415212847257),(152,2693517401725474119684),(154,51682885181459),(155,9445746396616157536401),(159,6530692377783019274265),(164,609138741206458775317956386984),(166,47832111587335),(180,572010484829003801),(184,314463973687462303789534789676),(185,2250741493063529701382),(186,47152682302493003382161436),(193,309521885895968766771362668552),(194,4501284810151336230941),(197,631415919036265033522105000068),(198,1153060607929073883),(199,8043649699386536173714),(201,121508518387858),(203,572025878663045181),(204,292768063861006357),(205,51130847731741),(207,418870503634346005),(208,1148541614467727558),(209,40878264097695863098152565067800059912),(210,9335016377178527531072),(213,29139205824517),(214,309510702520629220342969499668),(216,5111711971772587458231506138464396),(219,477901076598062978133166014604),(223,68723839320089),(225,141304358510688),(231,69823350833181),(242,160950945671151469604966121478),(245,328798508603834385),(246,414377898519330841),(259,3320765255821773955076),(260,9371959417022582866041),(267,1013398437112283152),(273,7121289988699245977733),(285,10847144909993683369990),(289,136904701485220),(290,139104932913236),(292,126455716831366),(296,8301994212603360354457),(298,136901614051380),(303,609136625549304393228386631813),(305,9187518990734614405257),(308,8560212598639050563753),(316,37479061866046405432672284),(324,563017027993190445),(328,124257968726189),(330,631417429234200764237563035796),(332,623993416772076007855203000468),(335,918838238302544004),(343,3355828239),(345,7933005276387426435225),(348,1121527714358681807),(349,127550664253477),(350,436900846203306001),(352,8301998720048258031644),(353,120960574455941),(354,1139528367697559616),(361,16979255381),(366,8486515701484524347494),(367,2361444477154332344336),(370,3914977999496187675971710406951044),(374,16980295892),(375,7932928701997742456964),(379,210474592314386612064247398404),(392,42540468488704678120736752740846706836),(393,77380661434359820211380431),(395,130618134431408136),(397,109960827248721),(415,1153058410314768537),(422,1139537711398584407),(423,64987621964039613358063668),(426,4094124054),(427,127008023060646),(428,9371648620262064889941),(429,7121289988698641997972),(430,47832312815641),(431,10469515317),(432,9408974489714014150812),(433,105562780213273),(434,138001394286764),(436,136904768676024),(444,53332018438169),(451,4685909895568832241693),(455,4685756755037345120284),(459,106115557081245),(461,9298059801251318931481),(462,35737684910105),(463,1153060607593136285),(466,572025875709927444),(467,1837521980657090636),(468,1153060607929049303),(471,9445872477612233072813),(474,184665178586120209),(475,563003284634443793),(476,633902378211949151103435047068),(482,3579060210201713246227),(483,7859218300090709098629),(487,53332018798617),(492,8523595835),(496,140200686117036),(501,3763527633344072458260),(502,1108007568553976006),(507,477900472245833618766617624668),(511,8523538497),(513,636359517689497836690741559436),(517,2068966730215651793863039443591174),(526,436895898602676297),(527,14942245545809868374022),(528,1040453574142926980),(538,954848891298914397),(539,119860593467525),(546,77380661164109754352795793),(549,1139537163924217958),(550,212949263467218826628199448582),(551,30830486416546752706707495),(554,46733271146525),(558,70126220915305778919956615),(560,999917328669024391),(561,140754200355008),(567,1819489987679658030),(573,1139533865389334624),(574,9408852905718818472070),(576,9482747981599390310574),(579,8322211925),(583,55617081744409742328144007),(584,9408979015305484943553),(585,12839492374438441771036),(586,224306412503116),(593,37480131907821365780660252),(597,9445881489759290073248),(602,140202431144086),(605,623997043955457796957317431428),(607,1017926227808551053),(608,70126036245180515852959892),(609,584376010969011970168549965992),(611,7932969247590407446681),(613,9187347846801680179347),(614,69827377619015),(615,4095645602710534299716),(616,38387453479846891496267846),(618,968384434159108228),(619,77378373745327715944472721),(624,1040451924875976851),(626,126457260597391),(627,131406069620886),(633,9334957825989352431752),(635,1108009218089869462),(636,3542180230654153293840),(639,8302025743298712567953),(643,609136625549358437523694878855),(644,554659404659050867546205044872),(653,14757823148216879308818),(677,69827377405997),(678,9445746393866841890961),(686,122060220711062),(689,1013428127551529110),(692,68725852823612),(694,27203967239142594794635270),(695,37782510914153566225899545),(696,563017030140862524),(699,3579091728801565245449),(700,631423777459952433327421112520),(702,76775866352537745550262422),(703,69825498693697),(704,122608030015634),(705,139650862342208),(713,2535531480880623379406947543465988),(721,37479061866042006782050326),(723,47833655091207),(724,35737282281494),(727,1135044010798915717),(730,53332421566486),(740,31131979916104222539661316),(742,1135030266232471708),(744,9408961000907377885331),(745,436900845800595473),(747,8302039254097997709509),(756,572013783632502857),(757,4686036000755103023164),(770,123160269340877),(771,8523259926),(772,2140020493476518051844),(789,495453140528185385),(792,1139547610023682263),(801,1139547611433074913),(807,309514329667076999896604573728),(808,74357129228999522687541286),(809,3837386676580475330592),(810,1076488417469587590),(811,76170886942897517291208872),(812,1121531562716209305),(813,42374213577181429352227435052864430230),(818,1139547611433074784),(819,8781690632659889864870),(823,463910896545333273),(835,9150648020036314529956),(840,23295459122616046743826102352197943892053012398212),(851,1148541613930717359),(853,10133946421),(866,77380587570808036982833302),(872,1144045711421718729),(888,436895898267099168),(890,69825498669118),(892,869283249036984348),(893,9150598488138068787264),(901,468401852191678500),(902,563017030140936269),(908,9482766002593493065876),(914,77077581330138582339649705),(917,76473708738658527365038268),(919,4612172442925298786324),(920,4685941425714160517145),(921,130306759336135),(922,4686036000755103023157),(931,42540468506039465927842291342470774968),(933,1153061708313116862),(950,69823399119555766512722052),(951,213856219611140),(952,9445881510652964200638),(953,218254266122244),(955,1148544912062750866),(956,222652312633348),(957,224851335888900),(959,563000534983155748),(960,2398342471099999207430),(961,6308945939),(962,562979093835128857),(963,15089999637986056552494),(964,761192459464155268),(965,3350811),(967,3219749),(968,77380661164111953577476256),(970,3350821),(971,3186983),(972,10773281374154447331332),(973,9445872513348978516116),(974,9334863232799689334808),(975,216057927548972),(976,77380661434346623454322867),(977,217707194990636),(978,20937592538597162213973322437239185426),(979,222105241501740),(980,224854020571180),(981,3837359658831538552840),(982,8559852238092166930452),(983,121332028120386467543837097988),(984,68725651234869),(985,7895909108658213396501),(986,572010485097168925),(988,3350845),(989,9408978994412616229012),(990,1783494178157273166),(991,10134478901),(992,88253540411941717050294276),(993,3318085),(995,1040455772226748549),(996,3252551),(997,3318087),(998,968358042658816132),(999,37480242601799905253564444),(1000,222657145061452),(1001,217709342736460),(1002,14647120165776485146642),(1004,27381252195),(1005,9408978994412817555616),(1006,959382183176544389),(1007,26374619235),(1008,98966247743509),(1009,468425493705203782),(1010,2662693),(1013,9408884439714182652111),(1014,53332153114644),(1015,3285359),(1016,8338811117012024787004),(1017,1148536116305559750),(1018,76775866388575340004229286),(1020,309514329777703413996172083229),(1023,7416460413524660895889),(1024,1134992872366907445),(1025,18135842856281025699545094),(1027,5839003698),(1028,140202833862860),(1029,15944596504584),(1030,8523538485),(1031,77078282130749906077515828),(1032,4026966036),(1033,900803498021822473),(1035,292763115857379348),(1036,9076811512392852299977),(1047,1148541614467727495),(1048,120960574529683),(1060,139104932913345),(1071,105558955171865),(1076,1121498022511059009),(1078,1062973771169046661),(1079,69825498677277),(1080,7379368705414207340568),(1081,9372085527155850346583),(1083,126457259958377),(1085,900805692213174297),(1131,4362567709),(1132,463922444504809545),(1133,463924093772251215),(1135,69827377741886),(1136,8523849822),(1137,51682885672982),(1138,6383316631413488566420),(1139,563009333223923780),(1140,68723839246356),(1141,110511187443849),(1142,905329640121639065),(1143,53332152991769),(1144,46733271146521),(1145,200118431686700),(1146,869294245831483545),(1147,1148536116574019782),(1148,468430990793293846),(1149,463922444504735766),(1150,382835107532316694),(1151,8523849825),(1152,38385534833790349327089670),(1153,3210111805281169276953),(1154,119988027657779468155691029),(1155,828761848581095571),(1158,69826370846742),(1159,8523595798),(1160,136904701386921),(1161,9187478466036428349572),(1162,563000534983155732),(1163,563003284903239712),(1164,4161183766),(1165,5838979125),(1166,1153061709319864540),(1168,1148539965200285846),(1169,9187518973138468266009),(1170,69827377725500),(1171,1646785),(1172,17447882224784108490119921025115373572),(1174,8523538517),(1175,8560302679977648242821),(1176,68725986828341),(1177,14362312789),(1178,833250051756654632),(1179,1148557009912430812),(1181,1157562001754161216),(1182,1153060609405583580),(1183,70426718155570332015206548),(1185,1013430326977274009),(1186,1148557009912299708),(1187,46733606690845),(1188,1148541614467752086),(1189,1148557007965921461),(1190,9408852909568585900185),(1191,140204713124072),(1192,16711688264),(1193,563009333223759925),(1194,1062973770363863209),(1195,633901168695811224612172914893),(1196,38386531012020122845216786),(1197,9445872513898734166197),(1198,1013427028241260745),(1199,1153061709319864508),(1200,1013428127148482695),(1201,69827176415297),(1202,1148557008301686972),(1203,689132662241525788),(1204,9335164991572211376281),(1205,106115355779241),(1206,7822288786995836600404),(1207,3557064724),(1208,1153061707239112815),(1209,5132066193686835874207368696111251),(1210,84122639433780),(1211,3320765255823988736044),(1212,140754200223928),(1214,959370087072440467),(1215,117110136283270),(1216,120960709206164),(1217,9335065917328211648672),(1218,35738289086493),(1219,9445872513898734067869),(1220,68723033743385),(1221,1135042911354323140),(1222,995415378712182941),(1223,121510330744989),(1224,1044947826982305928),(1225,77378373745327715944538272),(1226,959379434061930643),(1227,1139547610493157502),(1228,17593863946245),(1229,1153060607593504956),(1230,725165861937872960),(1231,69827377635407),(1232,9372067512758750789800),(1233,139103053660317),(1234,382843355748802580),(1235,140204444229816),(1236,1148557008301629628),(1237,279247368904425476),(1238,1116994422614433833),(1239,4362387481),(1240,9408979014756534509774),(1241,14610384306913283522592),(1242,118207768879236),(1243,869294244422164616),(1244,1148557008301646014),(1245,10133848102),(1246,572025878662783005),(1247,119861063303365),(1248,120960574963913),(1249,106115557081140),(1250,959379434061930644),(1251,1013431426824708302),(1252,623997043955457796957518758020),(1253,117112082866324),(1254,959350843269759108),(1255,117108257235078),(1256,1787975784867332102),(1258,1121531562715979828),(1259,828761849185075333),(1260,76170886942901916948562052),(1261,1135034664614502596),(1262,53332622934045),(1263,7933059319581075726472),(1264,139102516822221),(1265,69823350849574),(1267,6789122481387425824901),(1268,138554371514557),(1269,22541666271249),(1270,53332488675393),(1271,4095636601008770613294),(1272,8707908162161353261224),(1274,4362510374),(1275,4685936918815998222377),(1277,9445881522749001547998),(1278,292768064666509353),(1279,3320765255821304053764),(1280,468430990793498671),(1281,3320792278522472734724),(1282,1135034664614461636),(1283,77378373727299014991462420),(1284,139100905971886),(1285,69827377741889),(1286,77380661308245835431665824),(1287,9445881510652964102334),(1288,4026966052),(1289,4095636594410358423596),(1290,1139538264241840329),(1291,1139538264241840292),(1292,9335160511064274591891),(1293,4161183782),(1294,869295895300423853),(1295,562985691710398505),(1296,1148557009174143191),(1297,6510092336),(1298,120410818715796),(1299,3320765255824928448516),(1300,572010485164662857),(1301,64986551926765506073337988),(1302,69823350874150),(1303,9335160511064878801074),(1304,414377900465627165),(1305,74357498236005668173193351),(1306,69825901010985),(1307,139104127500494),(1309,9408961004756541432034),(1310,140754200223945),(1311,140204578291884),(1312,51682885550105),(1313,572010484829044761),(1314,47830903496712),(1315,436896997510029337),(1316,83015275585544),(1317,51682885386247),(1319,1153045214564819104),(1320,64078381673879059237969961),(1321,69825498677280),(1323,999917328064299046),(1324,12684107808),(1325,4612100396326712680473),(1327,33551454981403057256972292),(1328,68727664648261),(1329,490941842641748012),(1330,1121523315238314152),(1332,46732801245209),(1333,309514329740787404001386004512),(1334,74659729605326637284892836),(1335,7084112727589907767321),(1336,563009333223923732),(1337,562985691106377760),(1338,8560226109437798293637),(1339,103915996954781),(1340,222854899770652609344622968838),(1341,68725651431484),(1342,563000536661000252),(1344,141303955308668),(1345,1044959372122628260),(1346,8523137049),(1347,828761849185280148),(1348,7379400274594278998037),(1349,382835108740366361),(1350,53332018634777),(1353,69822545518633),(1355,8117414155484079988869),(1356,16980295765),(1359,864776896871931929),(1360,3837251568588701106181),(1361,436884902009708561),(1362,3355754521),(1363,122602056810528),(1364,6308945990),(1366,22542136057863),(1367,56631359103049),(1368,139103053717710),(1369,77380661434359820144066734),(1370,1245207),(1371,118211795779732),(1373,3557081110),(1375,69823350931488),(1376,139644487000149),(1377,139102919499972),(1378,8301994201055535243412),(1380,2109593453679396780227621541707782),(1381,990909030104015001),(1382,1044959372659425413),(1383,8560307180827153940614),(1385,463918595274252313),(1386,69823350751257),(1388,108312969494662),(1389,136352864993385),(1390,119860794851527),(1391,4058752127208035762198),(1393,562997787881611284),(1394,1148555909729673388),(1396,959350843269857414),(1397,7416311779893550694533),(1398,9076766449452570189865),(1400,77077544414117043620905126),(1401,42540468498610614810775367169288175760),(1402,1121520016703365304),(1403,1040455223410835663),(1404,1108009218089869510),(1405,76472859994754359898669204),(1408,77379554359465331444269213),(1410,8117346605888185802900),(1411,38387490413869084560539692),(1412,468430991665971241),(1413,6789217068524942598277),(1414,8523849815),(1415,9445746392767196111008),(1416,9445881522747591958688),(1417,9445746396066401747101),(1418,69825498677313),(1419,828750302635278469),(1420,117107921231941),(1421,16711999672),(1422,9334881263145278742681),(1423,8560307160485383684229),(1424,67623992074276),(1425,846777897163235461),(1426,1035937873579024425),(1427,9371594577066536214561),(1428,105014636109975),(1429,117661166788679),(1431,77380587377133459514589332),(1432,959382182505652377),(1433,1022420481855627428),(1435,887266306565939208),(1436,1022418282630906004),(1437,968391031027835033),(1438,77380661420849018577494191),(1439,9445872500153832145056),(1441,1148541614467629206),(1442,53332488675408),(1444,8523137046),(1447,1148541614467727510),(1448,14362534021),(1449,79169199677481),(1450,25388475337674377253666820),(1451,69827377684545),(1452,1139534415078768788),(1453,139101174472878),(1455,959382179619610757),(1457,69827377872958),(1459,7379400259749999550525),(1460,9445881518899099295766),(1461,109959283810345),(1462,138004548583588),(1463,1013429777221697742),(1464,69827377684542),(1465,633901773859652265782103515293),(1466,69823350874141),(1467,562979093835259945),(1468,633902378470167534939766292628),(1469,14647106647829904506884),(1470,14647138180724011745284),(1471,562985691710447648),(1472,5839003701),(1474,810733703222796317),(1475,8117526758668903694468),(1476,8389140509),(1477,4362510365),(1478,77380661164109754017226905),(1479,12819259414),(1480,7047444454062500708488),(1483,1044952223887827077),(1484,106115355779217),(1485,218254736023556),(1486,7121289990348714803263),(1487,15053106167432971141196),(1488,184665178854596613),(1489,53332488708128),(1490,5192928283521803164900275335512086),(1491,8523595801),(1493,4990047236500344315688311944708230),(1494,4160954387),(1495,130302598054029),(1496,1013428127954018461),(1497,414377897445457925),(1498,53332421550112),(1499,436900846203641888),(1500,1148540514956067020),(1502,2147688468),(1503,40134322102279),(1504,468430992672604201),(1505,8523726945),(1506,7674777890300112208007),(1507,1139527817807437981),(1508,468430990793318422),(1509,1148536116574019785),(1510,1139527817807634633),(1511,122060220711091),(1512,69825900986415),(1513,9445881522746920919233),(1515,328785314934104086),(1516,4161159193),(1517,572010483352510493),(1518,68725651234845),(1519,9408965508355497582782),(1520,69827176046639),(1521,9408852908469007163545),(1522,1148557009039663292),(1523,136904701411492),(1524,38385756176707584581222416),(1525,1040453574143418569),(1526,4685941425713019625513),(1527,77379554359468630516023453),(1528,544992184458616854),(1529,68725651152941),(1530,37782068160772248602787884),(1531,3837386691975651647561),(1532,3837386691425090527264),(1533,9408852893623049855136),(1534,12818202662),(1536,8486403099393105141824),(1539,141295700901952),(1540,130857387614409),(1541,990910129817288852),(1542,572025876515348512),(1543,25389360799404313821626372),(1544,68723839295520),(1545,468396903785209861),(1546,5172638446277990141194655717916862),(1547,1040449725718405270),(1548,123709756711113),(1549,1108007568553697430),(1550,562996688168656921),(1551,8523726907),(1552,76170591758968490734878868),(1553,68725181653069),(1554,6510092348),(1555,1819489987478298665),(1557,9076798001594171441302),(1560,67103315764160739926622246),(1561,67103315660587294345666601),(1562,2147688456),(1563,1144052852139499615),(1564,1824027674583752780),(1565,7674750867053080666247),(1568,563003284902903825),(1569,563003286043754525),(1570,1130504673687797908),(1571,127008023060519),(1572,981902929958609095),(1573,968391031363379333),(1575,1044949476249747589),(1576,117111143178387),(1577,69521499453781177245638677),(1578,77380661420849021262217422),(1579,77380661434351023514378446),(1580,1040453574142902404),(1581,238716071434231814),(1582,66498484090639526938181777),(1583,139654017458350),(1584,436899746289295377),(1585,4362510361),(1587,7859141737247776252037),(1588,562985691106394148),(1589,56629211316271),(1590,468430992672440327),(1591,255033179362054345897000714244),(1592,53331616145440),(1593,140202431144134),(1594,563017030878896181),(1595,1076486768202145926),(1596,1013431426489106636),(1597,123709890928846),(1598,1013427028241268932),(1599,119859250946199),(1600,436900846606229533),(1601,6509764628),(1602,1139547610023649464),(1603,140204444491960),(1604,140202699579596),(1605,1013431426489106629),(1606,8560172045896539406396),(1607,69826370871318),(1608,9408979023553499766974),(1609,6789217058628868120709),(1611,136905708085432),(1612,609136020496080754009288392838),(1613,9187514494832574906515),(1616,828750302635262087),(1618,135805256892580),(1621,614079015092344711674588217492),(1622,707149264137109638),(1623,136905171460193),(1624,136905037242564),(1625,1108003720128938134),(1626,120960574890132),(1627,1148557007496159389),(1628,1139547609352380600),(1629,15089828488004130512916),(1630,232759931426677612220204130308),(1631,120960709206212),(1632,7084410015749225414812),(1633,1139547610023633084),(1635,3394583758416736583686),(1636,633883637721715640168799756436),(1638,120960574963845),(1640,7268863942938726662278),(1641,391842306787090457),(1642,436884899660742676),(1643,544758000333963606812479692934),(1645,140754200477897),(1646,53332488675357),(1647,990909029500035205),(1648,4362510358),(1649,10133970997),(1650,9408884439714182586569),(1651,7933005276386017091719),(1652,8117526769659590221849),(1654,936859236700463237),(1655,1040449725516660871),(1656,70125556755946384825417860),(1659,7416419872881677353108),(1660,9445872513898264404125),(1661,139102516387987),(1662,8560329699926145007752),(1663,9335178530960543547549),(1664,2398360480550706520068),(1665,45943830283361617287807000),(1666,1139548159443837116),(1667,1787975784867209222),(1668,495453140528209927),(1669,140754200043689),(1670,1108003719927685270),(1671,69825498677273),(1672,1153060607593390268),(1673,1153060607928934588),(1674,106115422822452),(1675,4161183769),(1676,1139547609352380569),(1678,117112082899092),(1679,1148544913002610895),(1680,562985691710398496),(1681,292768064733552672),(1682,35738288988177),(1683,1121523865665151129),(1685,17181909223),(1686,8523259929),(1687,123709353992340),(1688,1108007568553951367),(1689,1121518367436087431),(1690,562996687028002841),(1694,58337681405931764137042065),(1695,90719508308102),(1696,1139547610023633044),(1697,328778717394550801),(1698,77380661420850670529659086),(1699,81917643235378),(1700,1139528917520589001),(1701,1139527817807241369),(1702,1139528917520195737),(1703,68723033743380),(1704,77077322904563873509220500),(1705,1148557008704340161),(1706,8560329692229227577479),(1708,138003609215111),(1709,50583239294995),(1710,1013427027636887700),(1712,50583239565331),(1713,7933005281335228760217),(1714,69823350931481),(1715,4362567705),(1716,6789217066326187810969),(1717,1148541614467260563),(1718,990909029500231833),(1719,968373436022988947),(1720,4362412049),(1721,53332488618047),(1722,117111478452371),(1723,8560226112736668483719),(1724,563000536660934676),(1725,69823350931504),(1726,435807790236709231395010084996),(1727,6641530511650326749316),(1730,9445872500154704765134),(1731,1153060607123661005),(1732,7674750867053080682629),(1733,9445746397715199697049),(1735,69823350874134),(1736,138554371571901),(1737,83573018247301),(1738,1108007568822427783),(1741,1040449724912705683),(1742,69825900912665),(1743,9445881522747122237628),(1745,436884902144081949),(1746,64987400661665223802036359),(1747,53332488675360),(1748,609136020754357694537387278470),(1749,8117436686676624883865),(1750,53330676531260),(1751,990910129817165977),(1752,120960709206217),(1753,1108007568822427798),(1754,117111478493331),(1755,8523235353),(1756,140204713124024),(1757,9445872513898600054941),(1758,1148557009039925468),(1759,53332488618063),(1760,7859141737249454194841),(1761,139653010940109),(1763,9408852905719489896601),(1764,1842023930479697924),(1765,139654017433777),(1766,69826370846771),(1767,47834460635158),(1769,2535603286540910613948541442342918),(1770,562996686692261913),(1771,76170886942895869164757156),(1772,1013427027301343385),(1773,1842018980395655174),(1774,563003285440069692),(1776,123709689569481),(1778,51682885484566),(1779,9445881522749001416924),(1780,9445746397715535241373),(1781,64987179224154252283945096),(1782,562996686692261908),(1783,53332622778385),(1784,468430990793400361),(1785,215419098215602639894023913476),(1786,563000534513369133),(1787,47834259144711),(1788,1765472083670319150),(1789,563003285574426692),(1791,6510272597),(1792,88512363937812),(1795,9335065929424987136153),(1796,950360688592978068),(1797,1153058409375244441),(1798,118211795820692),(1799,959372835650085017),(1800,4686036001855420047430),(1801,1153058408234393753),(1802,5192928265382676990855906528378902),(1803,77379554359468630516039833),(1805,572024227046481959),(1806,136902150922312),(1807,255033179362054345897000755204),(1810,55616823422429918951276679),(1813,1824004580007124998),(1814,8744801638765309755528),(1816,1130524467044843668),(1818,1153045214430617760),(1819,76775866388575340004491462),(1820,7121204408760111628421),(1821,1139534415213011092),(1822,9445881518899099844731),(1823,572010484829126721),(1824,1837521980522930254),(1825,56628204609558),(1826,9335047902374241239068),(1827,1153060606586691772),(1828,959367887847760019),(1829,47833453633555),(1830,463918595274121235),(1831,4094124070),(1832,495453140528119846),(1833,57181517258799),(1834,4058752127208774099017),(1835,40133852299271),(1836,54432000286740),(1837,954862087519248519),(1838,1148538315932745878),(1839,8302034749398522765457),(1840,5838782483),(1841,563017029335531597),(1842,30829932870091758138105860),(1843,1148554810687815905),(1844,990911779084812436),(1845,140204444549345),(1846,7932928713543084351635),(1847,8301904129062719357064),(1848,85771571437601),(1850,1040471),(1852,3209967671400791711748),(1853,9408852905719624155286),(1854,122060220457095),(1855,122060220211335),(1856,1040455223679312073),(1857,6107619353),(1858,123709689569425),(1860,53332622811168),(1861,9445881518899636977883),(1862,126452360929359),(1863,30829305680793252013326340),(1864,1144037465621504206),(1865,69825498456124),(1866,1013427028241186973),(1867,135804451725513),(1868,9298059812248247607377),(1869,27203967239144242988359686),(1870,85772108210197),(1871,1148557008704118973),(1872,1819489986337308701),(1873,563003286044024861),(1874,68723436593172),(1875,495453140527947798),(1876,140204712665279),(1878,9076811512392852275335),(1879,8191322730618124664967),(1881,18135842874295424141901830),(1882,7121222419309793493125),(1883,7416460411875863240837),(1884,8265145769249046364316),(1885,47833118089236),(1886,864795044384989340),(1887,127008022798471),(1888,136901546721376),(1889,9298280533715335020713),(1890,65894131933376791251583111),(1891,544992182982221832),(1892,77378373754332165681971345),(1893,563003286044188737),(1895,47832916992025),(1896,9076870068535266394151),(1897,9999654948),(1900,9445881518899100082366),(1901,56629010014249),(1902,314474553411819013518439956524),(1903,436895898468089885),(1904,436895898468065297),(1905,9445881510652762874046),(1906,68725181423645),(1907,382835107062530056),(1908,136903627710648),(1909,75264118773201901591314632),(1910,68009936535594184767242373),(1911,9298113844446847803421),(1912,7268485583388174262297),(1913,47830433603591),(1914,14966317181),(1915,1108009218089869447),(1916,17046364245),(1918,707149264137011332),(1920,69825297104934),(1921,9408979023552627589277),(1922,1139534415213011140),(1923,1139534415213011077),(1924,3320765255824458637356),(1925,67625804152854),(1926,1040449725516685447),(1927,1842007985816510510),(1929,1112492474403037348),(1930,122604069830694),(1931,959382182840967301),(1932,69827377856572),(1933,1153061706769506511),(1934,139654620708951),(1935,572010485164728400),(1936,382843355748802585),(1937,7859182271293958594710),(1938,6789122479188201316487),(1940,255033179472752825838554259477),(1941,2140029502324100751364),(1942,68723436593188),(1944,3099395315889243996164),(1945,490934144717930540),(1946,69826370871355),(1947,1153061709319610556),(1948,3837283095438514528281),(1949,70126184003803232857030790),(1950,140204712927451),(1951,120960574726291),(1952,68726724976693),(1954,1753215),(1955,9371630605862749831221),(1956,30829748429675369062522886),(1957,120960574963733),(1958,139652204519508),(1959,218258896773124),(1960,120960574529669),(1962,56630687711273),(1963,554003234286264358),(1964,9445881518899636953303),(1965,3136216737647807332357),(1966,6510272577),(1967,119989724897865631441428550),(1968,57181517570055),(1971,436884902143926289),(1972,436895897461628957),(1973,88254721071126875306557480),(1974,37782363340203724858834988),(1975,807168341448865030987638505513),(1976,238713322386694149),(1978,56630687973383),(1979,328785314934104084),(1980,215419098215602639894024003605),(1981,441403896880578610),(1982,92365889380374),(1983,68725651497020),(1984,68725584339004),(1985,123709890871453),(1986,136905707946153),(1987,69827176546369),(1988,47834460266516),(1990,88255421988844984502124548),(1991,98530332314965985013850118),(1992,11327797442410331555254121133047154339623584546822),(1994,309512818435961461018982711325),(1995,17046675543),(1997,4612122915425703338009),(1999,4464440867097980248089),(2000,126457259827241),(2001,414379000178581529),(2002,46733606690841),(2003,1153058410314866857),(2004,136904701649089),(2005,468400752277233669),(2007,1144050652847726677),(2008,9335065917328211706009),(2010,46732801286149),(2011,69825297096763),(2012,117268202818066882914058244),(2013,8302039254097997742286),(2014,292758717542432797),(2015,1148557008301310109),(2016,9445746397715535290528),(2017,8560329705974398599375),(2018,97311141625888),(2019,37479061866046405432614940),(2020,17046085657),(2021,328784215422476295),(2023,56630687735849),(2024,77380587498735597725876384),(2025,19647295310230786880356356),(2026,9408979025751449460929),(2027,1148557007965921437),(2028,9408978994412817457305),(2029,74357719601440902302277839),(2031,139101174472756),(2032,1112492474402766900),(2033,74357498236005664011919492),(2034,40878264097695863098152565068404097049),(2036,1153060609606656157),(2037,46731190542358),(2038,9445881507354093650080),(2039,30829932951159301686484998),(2040,27203708975707367282163756),(2041,9445746396615687774361),(2043,1153060607928680605),(2044,59927746158624),(2045,1139511872942481555),(2046,1139527816062607517),(2047,1139547610023633080),(2048,391853302507315220),(2050,140204444541135),(2051,12818227222),(2052,572014334193319983),(2055,238718270792957957),(2056,74356870952089780981727264),(2061,15435374631),(2064,121502545199136),(2065,127007888580741),(2066,1819489987679600669),(2068,9445746396615620960409),(2069,2080855),(2070,16979533911),(2071,56628405936150),(2072,436896996167753753),(2073,463918593932075033),(2074,68723839246372),(2075,12886466733),(2076,1315075283132653589),(2077,628937923005189289626902700085),(2078,9408852908468268966041),(2079,1067465274826399925),(2081,436891499951816733),(2082,571992889958408224),(2083,1144000075715584033),(2084,864776896872185889),(2085,122602056810525),(2086,529901208557726609681908179077),(2087,990909029164490905),(2088,232759024621407228233905127428),(2089,563003285440143392),(2090,77380660763244850986950681),(2091,864774697848930337),(2092,117112150016204),(2093,1108003719121936531),(2094,1842001386330562566),(2095,1135030266232430748),(2096,959381083329470617),(2097,968391031363133587),(2099,77379554481079565893968025),(2103,53332488618001),(2104,7748474768760792842387),(2105,1121518367436087494),(2107,76473118361778427094761673),(2108,1148557007630491841),(2110,8523620377),(2111,29319956358351318570876972),(2112,1040453574143393942),(2114,19647332239749381525544982),(2115,1121518367771648213),(2117,240187571256538982057374834692),(2118,27203708975718360653381641),(2121,116561655931021),(2122,117106310848599),(2123,1062973770632175749),(2124,9335178530960543686844),(2125,105562780344361),(2126,8707908162163903733966),(2127,76170148956014583069712434),(2128,1121523864993964185),(2129,1121520016703365301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2580333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c181c20d14d1 0x2c7c007852b12e6 0xae471b80931b96 0x1b544a78245195e) (w 0xd2475f862d0ce6 0x28c1828d2b0ebe 0x24e01681571636 0x914049830317cd)) (q (w 0x1fd2049c02d0146 0x19041168f49054a 0x1ac04988b28573 0xb40518157060a) (w 0x24ec7d2824480d7 0x1ac01680a30e12 0x317a035c84908c6 0x8fc24584dd0fe6))) (q (q (w 0x30241ab826904c6 0x2c6c33c845914ca 0x23f442f88a08127 0x173426081c90272) (w 0x34c18085850e4a 0x10b42e8852701b6 0x1ac36a8ec3093a 0x1d0439d8ce50126)) (q (w 0x1ddc33c862d1476 0xc1469587590692 0xb40ab8b1b0146 0x10a47168cb081a7) (w 0x1d641a4826301a6 0x28c182802d02ae 0x34e6958b1b0cf2 0x90c2598a750455)))) (q (q (q (w 0x9ec32b89f10852 0x34c3b389111342 0x19e403580a3060a 0x22ca069cd2b0c5a) (w 0x233c44483cd1d9e 0x34c33c802d1cd6 0x34c7d480930146 0x1ac3c288cc8127)) (q (w 0x34e01680a305e6 0x2bdc8438c8b18f9 0x147457b8fbb0a3a 0x1f740a98d0c81b7) (w 0x55c36a800b0012 0x2332005c51d005a 0x29bc016424580d6 0x20c2131c2450146))) (q (q (w 0x9a600780d9131a 0x127484e84bd197d 0x3f0c00780d9137e 0x19cc316851d2046) (w 0x98c45380d99d7e 0x98c1a4836884c7 0x28c18281570ce6 0x27242404263805a)) (q (w 0x32bc69585af0292 0xc1436a862d0ce6 0x526488806b0146 0x229a180c1c91779) (w 0xb40518a8d0292 0x3ea445e414984c6 0x364283826884c7 0x18b436a851d0016))))) (q (q (q (q (w 0x23c445140d98ce6 0x214c016900501b2 0x28c131888506fe 0x3a06cc06b119a) (w 0xda441883491d7e 0x161c69a88a30016 0xdfc06c88cf124a 0xc140ab8853110a)) (q (w 0x28c03588cd005a 0x31a2005c67304c6 0xbcc4ec8243041a 0x18b4049806b0146) (w 0x1a2438740d98ce6 0x36c06c82210c72 0x1bbc31680a306fe 0x22243398e6b119e))) (q (q (w 0x98c0058b1b0692 0xb40ab8149119a 0x34c03580a3060a 0xf2c690400b9166) (w 0x241480040d383de 0x504198822f0f46 0x2dc7f640d985e6 0x12ec0068690816f)) (q (w 0x36802825f1756 0x36e1c481030e1d 0x3661798b7701b1 0x2ddc40889050f45) (w 0x34b4051410385e6 0x32ba0a4c8cf005a 0x1b54453862d001a 0x1524049806b060a)))) (q (q (q (w 0x9140518f9b0ce6 0x524396802d1246 0x399c45e400b8016 0x52436a86730016) (w 0x3602e8c548017 0x632016c33d10f1 0x37846bb405d8eba 0x24678406b893a)) (q (w 0x1b0447586591e76 0x10b433f800b0a86 0x2b8c46640939b6a 0x1b5c57c40a385a6) (w 0x6362e38cde8293 0x1502121c6db1d15 0x34637f85b101a2 0x21e2122c3a310f1))) (q (q (w 0x3f04839425f8672 0x1b4c2fc8e8a84c7 0x26fc65f42698016 0x23dc27189fa8607) (w 0x2ada19cc6db0c06 0x37dc759433d8872 0x1c4440886b101d2 0x167c179838b1bea)) (q (w 0xda62cf8cdc81d3 0xe8e2ea859913b9 0x39a21dfc4f520dd 0x4644e244298232) (w 0x35cc0dd891888c7 0x120608c89ca88cf 0xcc2066c5110199 0x6c06686b31252)))))) (q (q (q (q (q (w 0x37ec3f683c51b9e 0x150a066c597000e 0x3d40b043c58d8e 0x4e403244bb80c2) (w 0x165c0cb89248983 0x114e2298da4832f 0x15fa280ce81125d 0x2ec443c45038bce)) (q (w 0x6fe1e581be8a0b 0xcfa092c12510f1 0x17745db45078eae 0x171421985468a4f) (w 0x21e229bc1190a53 0xdfc48a4117822e 0x126c30085788a77 0xbfe17f88788a7b))) (q (q (w 0xaa440b8ff10615 0x12722a3c3f107ea 0x74442745579a22 0x110c33587308ae7) (w 0xcde19b88788af3 0xfd463a82851641 0x3c6a2bfc37b1ff2 0x305a2c2cdc70eb6)) (q (w 0x33c5a745af82a2 0xeb443c40d581aa 0x86610c8878875b 0x21e218fc31f10f1) (w 0xc8443c43238646 0xe561ca88788643 0x21e21d0c3a110f1 0xc9443c411f823e)))) (q (q (q (w 0xc9e1938878864b 0x21e2085c10b10f1 0x46c43c41138226 0xc6618c88788237) (w 0x21e2093c12710f1 0xcec43c4335866a 0x87610e88788677 0x21e21dec3050779)) (q (w 0xbf443c4315862a 0x87e10f887885fb 0x21e2112c22510f1 0xc141a442298452) (w 0xd2e182834a8693 0x21e2115c3050455 0xec443c431d863a 0x16c64db88788763))) (q (q (w 0x21e22dfc98710f1 0x2c8c43c45cd94ee 0x176659888788ba3 0x21e22fccb3b10f1) (w 0x2a1c43c43af875e 0x188650488788c3b 0x21e2319cb0b10f1 0x2ccc43c464593ae)) (q (w 0x196659c88788caf 0x21e2330cbc710f1 0x2e1c43c4673965e 0x19ee48388788cf3) (w 0x21e2348c94b10f1 0xa5443c46a592fe 0x1ab66b68878852b 0x21e236accd110f1))))) (q (q (q (q (w 0x256c43c47079992 0x1c566b788788e1f 0x21e238bccd710f1 0x381c43c471b9c26) (w 0x1cc66e088788e4b 0x21e239dcdab10f1 0x36bc43c473d9896 0x1d0670788788e7f)) (q (w 0x21e23a6ce6d10f1 0x392443c47759926 0x1df61828e5a8eef 0x21e23ebceb710f1) (w 0xc1475e47dd9e26 0x1fce7d888788fd3 0x21e23facd5110f1 0x23d443c47a18f42))) (q (q (w 0x1f8618287e09063 0x21e2424cbfb10f1 0x260c43c44ab8956 0x218657d887890bf) (w 0x21e23ddc7bb10f1 0x29b443c486b9ad2 0x21f65bc887890eb 0x21e246ecb1d10f1)) (q (w 0x25a443c48f59ffa 0x24267fd8878920f 0xee2485ce0b10f1 0xc1466043b9860a) (w 0x21ce18288729223 0x1e72279c4f310f1 0x21b443c479d860a 0x247e5cb887890db)))) (q (q (q (w 0x35fa1a6c3050699 0xd6c43c4923860a 0x24a61828caa86b7 0x21e2495d0a110f1) (w 0xc140d849399e7e 0x250681f88788363 0x21e24a5d0a310f1 0x314443c47198e32)) (q (w 0x25a64be887892b7 0x21e24b9d09710f1 0xc1425f497b959e 0x130e18284c2897f) (w 0x4a2087c10f10f1 0xc1414c4129860a 0xc161828b848533 0x21e24a1c94310f1))) (q (q (w 0x382443c497d988a 0x260e633887892ff 0x21e24c3cd6310f1 0x3b2443c42b38566) (w 0x88e1118878931b 0x21e2265c4cb10f1 0x94443c48ed91da 0xcfe19f887884a3)) (q (w 0x21e2263c4c710f1 0xc4443c4445888a 0x268650e88788623 0x2a2a283c50710f1) (w 0x5c00a85330d72 0x22a400588a4802f 0x228473a896c90f3 0x22d67d788b492db))))))) (q (q (q (q (q (q (w 0x25aa3e3c62d0f8d 0x271620789b79a2a 0x27264cf84cd08ed 0x1de41ea83db0f4d) (w 0x4047ad830e93a7 0x27661e08d1693af 0xbcc1988a931e55 0x279607a900e93bb)) (q (w 0x83c50d83d713b9 0x38d424e420f8422 0x22c24eec761167e 0x188243cc87905a6) (w 0x18bc5e9895f0772 0x11f473f806b090a 0x13ec24b83a90bfa 0x1b6c7df89b109c6))) (q (q (w 0x26e451082c90ea6 0x6462bd819080d7 0x189c6f08e810485 0x1b2c4e542438bfa) (w 0x123402486a512f6 0x18ea1dcc95b0906 0x1014165447d8cb2 0x9fe13f83bb06c2)) (q (w 0x3a202c6db1855 0x3c1c5ac80cf1a62 0x25242fe86db0a3a 0x120e1b98786819f) (w 0x13ee22c8d890ed9 0x19f43338b290e9d 0x1b1c2ae8ce50d42 0x116436e855b0d96)))) (q (q (q (w 0x199e10187d68af7 0xb0a3b6c51d1795 0x30ec65942c3823a 0x257e3778edc8f0f) (w 0x16ac24e90630ac5 0x822b1cdb10b6e 0x10b44e584851cfe 0x444440218a3a)) (q (w 0x31242fd802092f7 0x16dc2d5849d1bc2 0x3122010c5631b62 0xcb22b1c5ad0b7a) (w 0xff43a749f19be2 0x25cc05049f38e8a 0x7d40ff83a1175e 0x10c41ad80330cb2))) (q (q (w 0xcdc11487d7010a 0x1f5e3688c088143 0x2f3c2ae816f0645 0x10f43258a5682df) (w 0x806100877492e7 0x2832361c6c30645 0x79c62049f98bfa 0xcb463689d293f7)) (q (w 0x27c2504c6b90a2a 0x25c431549f1846a 0x11124b8c9f10782 0x9f40db4a0d866e) (w 0x8cc0a38330836f 0x371c258894c943b 0x5440bc494d8bfa 0xa404f4a3980f2))))) (q (q (q (q (w 0x29361be83f09477 0x28b2345c4ad0d15 0x2d441e34a55846a 0x954361833e878f) (w 0x36b46808a1094af 0x87c46e4a5d8202 0x41147de817094cb 0xc820b8c1e91b46)) (q (w 0x2822533c3b1022e 0xad450d4a098d6a 0x1b0c57942b18562 0xbf457842b592fa) (w 0x1c86390869494db 0x3d02537c2ff0641 0xca13bc2770d16 0xce113863d0546))) (q (q (w 0x3c493834b078d 0x1214246867f08ae 0x36d44759061085a 0x16ec46042278a3a) (w 0xc92151c37f1002 0x89c114886d0e42 0x273c0078cb50066 0x1b2c367849708ae)) (q (w 0x10b46da88eb090a 0x184c2ee87f88067 0x218c43280c5108e 0x17742b487d0818b) (w 0x215c3098ea1070a 0x222406288b3117a 0x5f446681c9066e 0x161c2e285c302f2)))) (q (q (q (w 0x4184356811f04a2 0x13c28f849d093e 0x19d428e803308d6 0x23ac2168485091a) (w 0x11b44bd40c59b6a 0x89c1f4820a844f 0x18f411582910172 0x17142db84bd02f2)) (q (w 0x12c027904d0a72 0x123433a851d08d6 0x12fc475842d090a 0x147c019849d018a) (w 0x2e683086cb1b6a 0x384105c8011021 0x130c827868d12f6 0x127406280b9196a))) (q (q (w 0x10b423690610066 0x173a019c51f0d96 0x178430a40b98962 0x12cc34a40c583a2) (w 0x219c1bf8aa284a3 0x2d1440f429192f6 0x13f446688bd0522 0x11b42c384b1093a)) (q (w 0xcc6f084eb0a3a 0x167c48a42918a3e 0x22f442b83c78716 0x413c070846b919a) (w 0x37842168291196a 0x1222148c51f0066 0x10b434189550e66 0x36d4475851f0d96)))))) (q (q (q (q (q (w 0x285456e44bf8066 0x22ca261c6cb0912 0x1474465853980de 0x10b414884c30cfe) (w 0x36d428f803311d6 0x2c9c4474291897e 0x20c445e86191e3e 0x161c275806f0172)) (q (w 0x20c43b544c39166 0x1d14459806f0172 0x13f426d88cb0986 0x12c4049849d09ba) (w 0x12fc14886ad023e 0x147c28e80331bc2 0xce36086c70d9e 0x12c4286853920bd))) (q (q (w 0x21441e388b68127 0x2ac42354291915e 0x24e049848508ae 0x30642db8de11d89) (w 0x3c03c89c1085a 0xf1e0198f171b6a 0x369a235c4fd1789 0x12c01344bf8392)) (q (w 0x13ac5a24027890a 0xa4445e84bf004e 0x384049846b1562 0x3552013c0790b0e) (w 0x15d405c40938cea 0x114c2ae84851562 0xa4603c815108b6 0xf1c4e585d9004e)))) (q (q (q (w 0x270478b8db5001e 0x9e21680330902 0x216446889bd11a5 0x114e66d8e8b117e) (w 0x31645f80c510b1 0x11b4062886912f5 0x1dac22940c59166 0x15d40628c970ffe)) (q (w 0x2ac4286849d1316 0x176423f84d9009e 0xa4403c80930b0e 0x3c5c6da800f078e) (w 0x13ac013842d0902 0x24e01989c10962 0x1224062c67f1195 0x3c01380790126))) (q (q (w 0x10b40198f171b6a 0x24c062848c8127 0x36d40078079004e 0x9e0198f17085a) (w 0x35d2019c5b908f5 0x1d423540938222 0x1cf4089800e80eb 0x16482e40c59c1a)) (q (w 0xec3bd41119976 0xa4611283248077 0x26fa1e3c5e707b1 0x1ed484544538c06) (w 0x11fe6f0861e88d7 0x3f2240c3cb1499 0x3db47bf40fd8da6 0x3e40f544b192ee))))) (q (q (q (q (w 0x3e43d68f2083d7 0xa1450844bf86fe 0xf7c4f78b628987 0x5440bb44fd8bea) (w 0x3bdc234450d80e2 0xfca0a4c6d70292 0xfc20f8c1f105b2 0x255c56e451f9a46)) (q (w 0x1716363855b0c3e 0x298c79984d31e69 0x2f841538f568d17 0x4860ee81208d5b) (w 0x526005849b0291 0xf650d803d1231 0x14ec1798df514b9 0x1794090472186fe))) (q (q (w 0x19fc49541218bb6 0x1dee676800e8e67 0x3323d6c0e10649 0x1fb473c88e30bba) (w 0x3cf423f40cd890e 0x168a23fc5fd0ea6 0x25bc5de830b0396 0x38d20e5c2f30272)) (q (w 0x1fe63b085b90602 0x1fe2418c9230ab9 0x1bc42c47f981c2 0x3ffc70080f10f66) (w 0x147439381390802 0x7f43fc85410d8e 0x1d842dc90291c6a 0x38d42008cc28f67)))) (q (q (q (w 0x10062dc87611ffe 0x187c2a084d91061 0x17ec783851d1bd2 0x1004420806f1072) (w 0x1d842dc90290f66 0xd061a088668803 0x1004176c12d05d9 0x83c53447b3907e)) (q (w 0x100620088a6841f 0x1c2420080f90395 0x2dba0e5c7b307d2 0x1d84200c51d0752) (w 0x1fe62fb849c8f67 0x1bc45981cb0f65 0x12643b08d848f67 0x1ecc46544998396))) (q (q (w 0x57c800887a8f67 0x20d447d879c9063 0x1754433814b1062 0x3ffc02e80e10686) (w 0x1bfc67c87b31a82 0x1d844598499093a 0x1d8420081cb124e 0x1154416405d8396)) (q (w 0x344a200c36d0756 0x17441b84010ec2 0x12742d6899a8933 0x20dc20084990b5b) (w 0x100602e81cb0ec2 0xdb40e587610b59 0x1d84689840111e2 0x229c20088f106da)))))))) (q (q (q (q (q (q (q (w 0x1bfc4ee440180ba 0x2cc10187610e4e 0x100224cc1cb0802 0x4346be42ed85da) (w 0xa7c82c8b9916b2 0x18a41618d870a16 0xe641d58b5b05da 0x100410180b30932)) (q (w 0x72e49387610396 0x104c1d7811f12d9 0x2a6419b87f310c2 0x3f7c3b0812d0406) (w 0x13747ed429f8396 0x1bc6618f1c8587 0x72c7ef89a91166 0x3ab400742ed914e))) (q (q (w 0x3c1c72389390733 0x1af436382ed1e0a 0x1d8445385b90e1e 0x1712176c1cb1fbe) (w 0x1b1c35e85fb15ee 0x3f7c3b085568803 0x72c38784010396 0xc9a200c7610752)) (q (w 0x205224cc335043a 0x58c0b081d301e6 0x13642ae812f107e 0x30d441f44d99026) (w 0x136431381c91026 0xbb414f892710ce 0x12742a685fb0b82 0x1d8420085bd0752)))) (q (q (q (w 0x4e4032881489b3 0x2ef454480f300cb 0x136442f81c9107e 0x17042de849d0a9a) (w 0x72c3b083a90802 0x72e493829f05da 0xa0214fc94b1195 0x7e24b801f0156)) (q (w 0x72e0e58a9905d9 0x1c9a0f2c2f303c9 0xbb637e8ab30fd2 0x286a1d4c3d51235) (w 0x29ca200c3dd1c36 0x20fc45e88cd03de 0x13e47af44d99112 0x17bc268454d8fa6))) (q (q (w 0x41fa268c99f0d32 0xea2abca6b18e2 0x4e23c84730026 0x1dba01dc59714e1) (w 0x8ea09ec133027a 0x4f455d8ee70072 0xe63cc878d0f2e 0x3ae211dc22d1549)) (q (w 0x216a239cfd51fb2 0x215a2d6c4351dde 0x17be45385bd8b32 0x1bfe45682d31171) (w 0x682387c43119f9 0x1a8c1f2472788b2 0x1e5e1018e388ec3 0x22b201cc2f30071))))) (q (q (q (q (w 0x1e76455879991c2 0x57c821806108d5 0x87c433406182ca 0x125c24d85ca843f) (w 0xe540c8871488d7 0x1cfc36a800f048a 0x64608f83370bf2 0x15d47f08fdf0b9d)) (q (w 0x80c0248e7f1966 0x544650817d1e46 0x17e425b811f066e 0x10e40c845cf8e7e) (w 0x22cc36ac5f90b9e 0x1ece3ac871a8e2b 0xd6a13ac27510cd 0x1d223f4c11b0452))) (q (q (w 0xa562fe875b052a 0x13f23f8c6590fe1 0x21745a488e1046a 0x1fc42d0858f0b4a) (w 0xdb4012886709fb 0x17444e182a5048a 0x8c4be86c3052a 0x19c40c189aa8fe3)) (q (w 0x224442786ef07be 0x1fc4456881d1152 0x25f43618245052a 0x4bc02a80230ba2) (w 0x219c0bd8181119a 0x80c43086670402 0x46c45e894b0f2e 0x1c5445983370022)))) (q (q (q (w 0x80c3a6800e8307 0x9141934201866e 0x199e7ef8320852b 0x22cc0c182011179) (w 0x80636d8ed88307 0x13ca3cbce6317e9 0x12f45f244f380f2 0x121225ecfdf0d22)) (q (w 0xc82259c4b90966 0x83418f47f18d9a 0x219c677825d0d9e 0x1fce0a8805500ee) (w 0x1e6240ac8e110b9 0xdb407088151bda 0x3b1c3f988c88f33 0x1dc433805511be))) (q (q (w 0x3b1c1ef88c89063 0x219c02a87f31062 0xfdc46747f380ee 0x1e742d287f3059a) (w 0x1e6414f8adb102a 0x45c03b85d50bfa 0x2334650817f1cfe 0x252c101812d19ce)) (q (w 0x1c540c18151117a 0x20aa0c1c8b3066e 0x184c30883f70162 0x1c46508117086a) (w 0xa7e16683370b9e 0x2c4007807d1055 0xb34309861107ee 0x165c47f88ac87ef)))))) (q (q (q (q (q (w 0x260c0c843f787ee 0x1d3414f83f70e2b 0xcdc38a429f866e 0x249427e88ac87ef) (w 0x270c0978435054a 0x9458b836d048a 0x3c08d80230ba2 0xa7c2ea8e7f07ee)) (q (w 0x2172011c3370e9a 0xa7e44f882b076e 0x219a152c6cf0641 0x23fc14f40238046) (w 0x8e01181f503fe 0x404430c851d0b59 0x13f427a882489fb 0xe9a27ac6db0e12))) (q (q (w 0x27ec30c861309de 0x167c5ee87a90b3e 0x206c42682d705a2 0x7d40ff816d09ea) (w 0xdb418f43a78392 0x83417886b30e22 0xa9c1548259065a 0xb7a12cc055066e)) (q (w 0xfa442b8bdd076e 0x96644c825917e6 0x9642c3873f0b59 0x8941f042598e12) (w 0x91420783270553 0x8c1d38259022e 0x8e1668867066e 0x157a12cc337098d)))) (q (q (q (w 0x5b40078525154e 0x96421a89870392 0x1e41fb80850db6 0x23fc415416d8046) (w 0x13bc7ca885c84b3 0x414c5da861903ea 0x3c456874d0b2e 0xb4419b88ff03b6)) (q (w 0xfdc0b6825905ae 0x8c04280790116 0x8e0c188671166 0x5b608582ff0645) (w 0x229a12cc20d066e 0xa3426484a50962 0x1c4c30986190de6 0x17e421a8e710e22))) (q (q (w 0x9403e836d048a 0x3a168c3370ba2 0x96c11782d104b2 0x966433805504ba) (w 0xb4630985d51cfd 0xb5e08b824506b5 0x1c421a8e7105a1 0x83416b82590b9e)) (q (w 0x8c02a886704ba 0x25ea011c1831166 0x219c1f480230ce2 0x88e1d082228047) (w 0x544007811b0141 0x1572050c8b3029e 0x42c21a84d5154e 0x5f4738811b023e))))) (q (q (q (q (w 0xcdc2d880a10ffe 0x28601181831166 0x259a12cc1d110e1 0x45c08f84352096) (w 0x13b453142d18306 0x14c42898259074f 0x184c53884a5051e 0x3846bc85d50c22)) (q (w 0x184425283a684b3 0x55c12c82d0874f 0x45c08f84350142 0x2f0444b42598306) (w 0x1b6c2b2843d08ca 0x179466342d1913e 0xd40a882d1074e 0x14c428986b50a1e))) (q (q (w 0x22cc0cb800f051e 0x29c429886b10e22 0x46c0708b6b0306 0x45c08f84350216) (w 0x219c12c89750306 0x54406b42598142 0xa3e36a88a681af 0x1c4c20d86890d0d)) (q (w 0x8a41ad836d14fa 0x54400785970dbe 0xa3c19b8177029e 0xe9e18d861885a3) (w 0xb441dbc1c903fe 0x28412c828f0b2e 0x8e0c188b30046 0x2864268ee11035)))) (q (q (q (w 0x1ca40da868d013d 0x15942ea86110b0e 0x3c0a881770092 0x1b3c11482250636) (w 0x237448386730e32 0x45c0fa890914ce 0x184204fcfdf066e 0x1242b285d50b7a)) (q (w 0x8a4007815102ee 0xc9c7f086cf05fe 0x27c7ef83370cce 0x28a441542298636) (w 0x166430c8cc703ce 0xd418d80a110ae 0x38408d810b001e 0x22cc01188cd013e))) (q (q (w 0x3b7c42b40a18306 0xc6c05082290392 0x60c01188cd013e 0x21bc467409f9166) (w 0x3f7c7e8858710ae 0x215a050c33703fe 0x2841f48c0710de 0x60c01188cd013e)) (q (w 0x42c17f86668143 0x16f405041e7866e 0x29c17240a18306 0x7fc004807107ce) (w 0x103c5c88280814f 0x2e642e882230052 0x237428682fd001e 0x7fc050811714ce))))))) (q (q (q (q (q (q (w 0x3f7c4598337013e 0xa601188cd03ce 0xcdc08f85cf069d 0x22cc7ef88a7013f) (w 0x21ba050c023119a 0x249c01442298b32 0x12f423940298142 0x27c01486910dfa)) (q (w 0xcdc01188cd1fbe 0x8e0c1860b1166 0x11ac24e8eb91b65 0x1a4425e8fd902ce) (w 0x1d0419b87bb0fb6 0x35c0bb40298db6 0x99417e870506d6 0x8641f0840f12d6))) (q (q (w 0x9140fa82d70932 0x3a04fc337022e 0x2860a781511c72 0x1dc041867b001d) (w 0x28619b80a102ee 0x1442b286cf1341 0x1d0c1fd821904da 0x123a028c6db07c2)) (q (w 0x27144e1831d080e 0x3c0a8807700a2 0x12ac050811b0216 0x7241d34051866e) (w 0x10d402881ff11da 0x1d0401488cd013e 0x60c01188b30c16 0x7d4383873a8053)))) (q (q (q (w 0x1d942d68117048a 0x1462c3860b066e 0x126400781511c49 0x27e0f38fdf066e) (w 0x28644885991099 0x14419b8a650bdd 0x33da028c6df0e82 0x35e19b84990f9a)) (q (w 0x35c08d84f3001d 0x35e0f38fdf066e 0x96606b8051076d 0x99608b8e71074d) (w 0xbac2078d15014d 0x45c7ef833704ca 0x27c0f3811b001e 0x27e02880d704b2))) (q (q (w 0x29e19b83b70831 0xdb406bc925119d 0x1d9402889b7014e 0x27c46686df0c16) (w 0x22cc011802911da 0xa646580238306 0x642028c10b14dd 0x13542b0409f8b9e)) (q (w 0x1d343ba8a2a814f 0x18520c8c33703fe 0x175418d85ad1ce2 0x3c0a8817f1cfe) (w 0xcdc26389870e9a 0xbf41b541e7813e 0xc6c2d6861484b3 0xb2c4d0828084cb))))) (q (q (q (q (w 0x63c36782590096 0x39f46ac855d0d52 0x17542308d951a62 0x2c36b8ee904ca) (w 0x64419b84c71a32 0xff420681c9013e 0x1024265800f02a2 0x64468c81e70e36)) (q (w 0x370c2348bce8097 0xc5431e8695092e 0x10244c386330d9a 0x2411180310fd2) (w 0x2c68c871b0096 0x182c45983370052 0x31dc3a740298306 0xa43d988ca8063))) (q (q (w 0x3c92011c0231166 0xa942b0402983fe 0x1260a8817d0092 0xc82025cdfb090d) (w 0xcdc190409f8d92 0xa0459e84108307 0xda442b418f87c2 0x1fd40118191917a)) (q (w 0x23945cc8a3a83cf 0x18142c0840f035e 0x6da111c9930e86 0x88c3a783e10536) (w 0x3f84011854903ea 0xd6c3fa8337013e 0x6de0c182ff05fa 0x79a111cea91921)))) (q (q (q (w 0x3f8411188cd036e 0x178445141b7866e 0x23340fa819083cf 0x63c15f8755081e) (w 0xcdc04f8fe10502 0x60c17e80230fea 0xaa41ad8225036e 0x3e14433418386b6)) (q (w 0x6de8158022831f 0x34fc0c041838306 0x269c7cb42239942 0x3f7c4668023066e) (w 0xc45a42258306 0x80c50681b684b3 0x260c6508090836f 0x24610183371cde))) (q (q (w 0x2b6c10682cd04b9 0xd8415a8067082e 0x226c45a88271386 0x3f7c19b88a70006) (w 0x219c1018183048a 0x2440118549044a 0x232a033c927036e 0x8c04888a70006)) (q (w 0x962048c927044a 0x7c24e41b78a92 0x1c433c8d2f0c36 0x3d34737894300fa) (w 0x1d6c2038091036e 0xcdc011822500ce 0x60c1ca83a1048a 0x260c3c4401f8406)))))) (q (q (q (q (q (w 0x19e19b8e6f0eee 0x19c048c1b7114d 0x7c011875b0ec6 0x349c49f8a5680cf) (w 0x2420dbc203066e 0x152419b81550eee 0xcdc650817b0046 0x7c03381b70406)) (q (w 0x7e101801f1092 0x3f7c46682450321 0x7e011801f0306 0x39c442981cd1041) (w 0x2462f8854e80cf 0x215a0aac003114d 0x38401188a70146 0x7e00f811f022e))) (q (q (w 0x2312011c07710cd 0x1d647d340778016 0x3e9c7be40a38da6 0x1b4c3ac801f0296) (w 0x28c433418380ee 0x60e0c18ef88147 0x6461a289a7119d 0x3ad405f84df0159)) (q (w 0x1f40ff827b05d2 0x2c0a78c9a815b 0x22f447f8190836f 0x60c459834515ea) (w 0x64668c88cc8307 0x60e0c184871166 0x22cc0058f551189 0x644433801f05e6)))) (q (q (q (w 0x23343af8d0a8323 0x60c45341918322 0x73647f81908307 0x1552112c1191589) (w 0x342c43385f31612 0x22cc3b1817b025e 0x11b403b8af51656 0x19a41a282031c3a)) (q (w 0x9660e688bd1a4e 0x22f41128d4f10ad 0x7c0c88345039a 0x60e0c1825901c2) (w 0x233a0c8c68110cd 0x60e1a289a70306 0x7361c5859f0e25 0x185a12cc8e1053d))) (q (q (w 0x232a132c2591d32 0x1024394428f8306 0x9cc433429b8e46 0x72418d8616854b) (w 0x27c40e088f88553 0x18d41398867046a 0xa7a139c29b0c5e 0x9cc14dcc370bce)) (q (w 0x2302139c8770552 0x9cc45e429f9a9e 0x179c6f742738406 0x208c45d88971192) (w 0x39f42ae843d04e6 0x3c8c78689211ab2 0x5440bf82030052 0x225a139c53f051e))))) (q (q (q (q (w 0x185215ac8231bde 0x2c1c2ce82bf8636 0xf641ef8bc30dea 0xfa480483d904f2) (w 0x227a13cc01f05e6 0xa2c13c882b1bde 0xad400f881112de 0x9662ea8f0d04b2)) (q (w 0x21dc12c84b508a5 0x7240148f231e1a 0x5440be80e102fe 0x966139853f051e) (w 0x5440bf82031179 0x72401482be84f3 0x161c13c85d502fe 0x96613c825902a2))) (q (q (w 0x1be2132c29b04c9 0x9cc5588265053e 0x7c12c892108c2 0x80c0e480291e46) (w 0x5440be80e102fe 0x366c0074029804e 0x35240688c4884b3 0x284a068c45b0a3a)) (q (w 0x9ce7c3826589a6 0xf413cc01916a9 0x43c0da428f9232 0x7740ea883a821f) (w 0x209c001881c8537 0x1bc160429f903e 0x1e547b542b590a2 0x16242ca8e4112ee)))) (q (q (q (w 0x3a0c4cc8cbc8597 0xb460eb813b0bc2 0xb5e0708ab10a89 0x9a2172c01f107d) (w 0x112c43c42698eae 0xc560058eea85d3 0x3d620bac48702e9 0x1b64189431d8db6)) (q (w 0xcde36d853c8627 0x35121a2c6030af5 0x1bf47ea435b8016 0x2b600480ac86c3) (w 0x121a1b4c00b1829 0x65418240e781ce 0x2de0fd80b6860b 0x1cba0fdc2ab0d59))) (q (q (w 0xf84100436b86fe 0xe9e36c865a8403 0x134213fc27b04fd 0xc62943b78892) (w 0xfde1088df287cf 0x171200bc0f7002d 0xd9404f40f78d7a 0x219a1b2c6c90c3a)) (q (w 0xb9c4334347868e 0x86610c886685cf 0x219a170c2e110cd 0x1a1443342eb85d6) (w 0xff633b886687f7 0x219a204c68310cd 0xd0c433440d8cfa 0xcd619a88668687))))))))) (q (q (q (q (q (q (q (q (w 0x219a171c2e310cd 0x99c433426184c2 0x226044886684cf 0x219a047c08f10cd) (w 0x1fc43340838106 0x1ce039886680ff 0x219a03dc07b10cd 0x8f4433421d843a)) (q (w 0x8fe11f8866847b 0x219a120c24110cd 0x884433421b8436 0x21e04388668443) (w 0x219a135c26b10cd 0xb4433433b8676 0x9be1378866805b 0x219a136c26d10cd))) (q (q (w 0x92c123427184e2 0x8ae125822a848f 0xd221a8c24b06a1 0x92c1a543498496) (w 0xfcc84283f08497 0x10462ea8eca8697 0xf540e083db14d5 0x3b6c55d8b770372)) (q (w 0x2e8a224c23505e6 0xbe416f44538b16 0xa1426089af154a 0x11ae10f863a88c3) (w 0x18dc31d829d0455 0x11ce1a386e8853b 0x23c244448f8dae 0x21fc0138880892f)))) (q (q (q (w 0x12ae1b68a108933 0x412258c3411719 0x31e0638a7b0b3e 0x26ca082c37f1249) (w 0x1de43b98c2704ee 0x3dc43fd880301ca 0x4461bf811100b2 0x186426485690c9d)) (q (w 0x56c59b8e30898f 0x12ec747415b81c2 0xbda020c0410886 0x129c21142f78d72) (w 0x3cc18b44a78a66 0x38ac6ad8778862f 0x20f40c188868997 0x32fc45944d18016))) (q (q (w 0x2e7226fc5b70866 0xbc417e832f1732 0x2fc02180ba89df 0x1d2c57287488087) (w 0xa5609282948177 0x13ce459875b2055 0xba227ac0831dd9 0xba62a4834d00de)) (q (w 0xc2a27ec06f1121 0xddc17a8f2d2072 0xa217ac78f0f3e 0x38455b40298046) (w 0x144e0808e8e8a1b 0x13745198c4f001d 0x302433a862d0da2 0x337a26ec4590dba))))) (q (q (q (q (w 0x16cc0c5453d931e 0x62e3b6853d18e6 0x41c22aacc471175 0xdb419341898312) (w 0x123e0c8848e8ac3 0x228a2b2c3491dd1 0x15a607080f91c1a 0x21e043807b001d)) (q (w 0x1a5c35b8bfd17bd 0x15ee11a862b1782 0x11ce0c886d308e5 0x29a2c0c4390bf1) (w 0xc7c08d81670d9e 0x32ca053c051064e 0x884566458b9932 0x32ca2cec3fd0c5a))) (q (q (w 0x269a022c45b008a 0x37345ec45ad84be 0x366c26e45b187be 0x16f674885408b67) (w 0xa628e83410051 0x30ca2e2c1431fa5 0x46c32245cf9e2a 0x46c10e83268ba3)) (q (w 0x17ce10f83228bcb 0x162a14ec6cb0539 0xbfc2f9458b8a3a 0x92415245f38676) (w 0x644372424984ea 0x185617082808c0b 0x2b230dc08902ed 0x6c4b74097812e)))) (q (q (q (w 0xddc1fb40ad803a 0x3a30ec96f1022 0x8c041826b02da 0x6ee0dd83f084d7) (w 0x1ba2256c4ad1e65 0x1a6c5b1462b87f6 0x393402d43d187a2 0x10b414e853e8c67)) (q (w 0x41e424e429d8cfe 0x25ba31bc47b097a 0x19164e982111826 0xbcc11a8edb16ee) (w 0x9d2327c143028e 0x8f402382810432 0x180451b891c808f 0x196e83c83611562))) (q (q (w 0x1eb2248c3130921 0x87c3108cc70f42 0x161c1f489471a12 0x8d472846679bce) (w 0x1494029877a8ce7 0xb6e16d8ec680a7 0x14a33ac1cb1101 0x2cc27483391e36)) (q (w 0x11fc2b185fd1442 0x27c44b9867280a7 0x20bc6d4447f87be 0x3a274c6db0bfa) (w 0x253424e456392c2 0x8142224673863a 0xa0410d8a828cef 0x1d2c382849d0d46)))))) (q (q (q (q (q (w 0x19e631687491dc6 0x127428580970401 0x16146e3894d0842 0x8144c640978bfa) (w 0x16162c286728403 0x3f04353836513e5 0x13a441784e30d4a 0x17f436d851d07da)) (q (w 0x1d2c27184e886cb 0x13a62fe851d07da 0x1a942a08d1d18f1 0x56e275815a8ce7) (w 0x19ee50787710939 0x724312815b0e91 0x151427c8ef082b7 0x10fc287851713d6))) (q (q (w 0x56c2ea85530a9e 0x182c33d849f0b6e 0x385a0adc0e10db2 0x262442a443f8682) (w 0x9ba27cc8c7107a 0x28d44634047808e 0x16ac6f0451791aa 0x2c3c40486270c46)) (q (w 0x1a3c10d86388a8b 0x1896041800e8c47 0xf3c41e46278046 0x186a33ec897114a) (w 0x3c3c24a461b81c2 0x31ac6128bb518e2 0x226446286f105e6 0x4a340c8a703ba)))) (q (q (q (w 0x2222009c0ed0a5a 0x165c39046818d02 0x119e23386188d07 0x9b2340c6811179) (w 0x16642974685843e 0x50c35c83930ada 0x8b4199832d1c9e 0x3c01a80230d0a)) (q (w 0x1f442f280510f6e 0x31c428f82cd06da 0x30941e586f1176a 0x14619d81dd1446) (w 0x3b2c37881211189 0x1d12090c59703ba 0x484028439392fa 0x1a04453889910ee))) (q (q (w 0x58a028c8bd1112 0xf3c41f412180aa 0xd2a2b6c0510a3f 0x7bc1a5c3cb0272) (w 0x1442b688350d03 0xf3c419456d914e 0x1442b6888110fe 0x356463b855a8adb)) (q (w 0x1b6c3a4874b0d8e 0x22141a5883a8d0f 0x1442b688850536 0x165c263861280a3) (w 0x205c70f456d86fe 0x15ae2b58f7a8d1f 0x1a46690857f1a01 0x1842353c4ed1b7d))))) (q (q (q (q (w 0xaec29a446788ce 0x165c07c81ed0076 0x7b634890348077 0x27d41e5823903c9) (w 0x3c0c7f4880883cb 0x215c15dc6fd0ea6 0x1a464a388cd0db6 0x1aa602880031166)) (q (w 0x161c722850f1461 0x1d4c4d88de70672 0x1bec44685fd0db6 0x14430586df0d52) (w 0x72467181788673 0x189c47480e103da 0x5e61bf89d71ad6 0x79647480ed03c9))) (q (q (w 0x1441bf817905ba 0x216a0bcc8890672 0x14216ec843073a 0x170405b43398d22) (w 0xe7415a450f8ea6 0x23340f5829f0a1e 0xc36f83391072 0x7920bcc17900a2)) (q (w 0x22240bc88c506fe 0x59c0b741799132 0x27e427184e7043e 0x23343a989b11442) (w 0xb24333416f8bfa 0x26e451084c50d2e 0x210c68187531362 0x1b6c2fe860b0e5a)))) (q (q (q (w 0x7ae0ea834a83cb 0x231443b816f03ca 0x5e402880031166 0x3abc312818083cb) (w 0xa7e19d811703ee 0xa7c15acb8910ad 0x17f40f281791ad6 0x2a424e42c980a2)) (q (w 0x10e02180bd0136 0x79416481bf107d 0x222402880031166 0xa7c46b884c8153) (w 0x224c2fe887f1ad6 0x7946b3883483cb 0x144001887f02f2 0xa7c5b341e58152))) (q (q (w 0x17f443f8d6b02de 0x5bc0f5883482df 0x2a443f889303ca 0x229c028800302f2) (w 0x194c2f887a480a3 0x7545208e8315be 0x3934221866b0276 0x5be17387908153)) (q (w 0xd0425883ab03ea 0x8b413741798eaa 0xd84301874683cb 0x1b6c42b845506da) (w 0x1bf43aa801f0682 0x5e6466805102f2 0x111c0a3823911f1 0x107411b8a0884df))))))) (q (q (q (q (q (q (w 0x1de406e83770f4e 0x3b40808ddb1d66 0x165c3538df5198e 0xa7e13782f3117a) (w 0x44628877003e 0x168a0bcc05102f2 0x23c409c8a691fd6 0xb26179851f1076)) (q (w 0xb941e786371181 0x268a164c3e90592 0x213447e85bf20f2 0x75c3aa86fd0272) (w 0x225444e883506f2 0x5e402883370592 0x225404688348593 0x13bc18f408d853e))) (q (q (w 0x214c0fc8245053f 0x13047f58821043e 0xcd428f883b0272 0x2361f4808d12f6) (w 0xb24046867d1175 0x236028887702f2 0x7f4122816f0831 0x23320b7c3350eb6)) (q (w 0xb9c30a41798396 0x27643a484150e0a 0x3e41b683010593 0xc063ad883f11e2) (w 0x1d140a986551cf5 0x1b3c17f812b005e 0xc7c32b83270d92 0x38f2095c5fd0db6)))) (q (q (q (w 0xdb41d0871107c2 0x20b42d2821f0256 0x5e4180816f066a 0x1b6c2fe875b0b0a) (w 0x3cca095c051011a 0x2f7460e8651046e 0x29c42548dd5071a 0xce62d280f30a6a)) (q (w 0x2ef419c81df1045 0x19dc095806501e6 0x5e4180833502de 0x161443b85fd0db6) (w 0x196028808d0eb6 0x427c1b681fd0591 0x1d6c0e582f311e2 0x206c0e98bbc81e7))) (q (q (w 0xcd40b786771512 0x1614032883501e6 0x17f4028875b0db6 0x1a5c5ef4051811a) (w 0x236363855a80cb 0x279a028c051114d 0x1c45940f383ea 0x5be02888770257)) (q (w 0x224422181e71551 0x1440b788a51142 0x5bc0aa88b282df 0x12cc395405180a2) (w 0x1574301849d02ab 0x69c0d484b509aa 0x59e0b38109022a 0x23340b38ce302f9))))) (q (q (q (q (w 0x37ac0e486df0ada 0x268c0aa41679112 0xdb42ae8603093a 0x45440884b509aa) (w 0x1b7c070816b0212 0x554097892882ab 0x1a0c1e588cd1232 0x1b7c028808f02ce)) (q (w 0x2fe416541679112 0x341c05685350a66 0xdbc23787a30ef2 0x246401e83f10286) (w 0x31ac41283cb03e2 0x7cc44481c905e6 0x338c494416782ce 0x59e0b388c482d7))) (q (q (w 0x22240b7c94710ad 0x5aa0b3c8bd02ce 0x222436f8deb02aa 0x1e8c10689d082ab) (w 0x8b40a1878104e2 0xb641668919007a 0x209451183cb13ea 0x231433482f318d6)) (q (w 0x14466815503e6 0x251c42b8669011e 0x1440b388bd1112 0x23f409e8fb882ab) (w 0x20fc0f780f90356 0x20ea0b3c88905e6 0x5540b3888518c6 0x14e3a9805282ab)))) (q (q (q (w 0x59e02988e91199 0x1b7c42d81f702d5 0x7240b5405380a6 0x40402986df03da) (w 0x5544a3816701c2 0x1f9410a405380a2 0x26942d0828d0846 0x296c1b589d7061e)) (q (w 0x23320b3c0f906fe 0x14441f806b1a6a 0x229c444815500a6 0x1ae1428d0080a7) (w 0x22f44598005090d 0x14c095866902ab 0x5e600188b282d7 0x2d120b5c05302d6))) (q (q (w 0x236c00d8a271846 0x11b4073804b0fda 0x221446685970a22 0x221c37d82c51106) (w 0x14c02886df02d6 0x22045c088a082d7 0x20fa029c05302d6 0xdb47e2416b83d6)) (q (w 0xacc05382750392 0x87c053c08f0676 0x7ac36d883f0812 0x4ac444805300a2) (w 0x87c4b082488257 0x77e19d808f0812 0x1b6c33480a700a1 0x14c095821f1112)))))) (q (q (q (q (q (w 0x1a0445e40a7907e 0x5aa053c0a71112 0x29c028805303be 0x8f412440a79112) (w 0x23c19d886b054a 0x22cc1f38f8883bf 0x87c33481df107e 0x29f420d8c8c83bf)) (q (w 0x215c2d2838503cf 0x87c54c88cd03be 0x4ac334805300a2 0x6c066412b814e) (w 0x654073804b0fda 0x3374425404b88da 0x221444685970096 0x14409582c51106))) (q (q (w 0x29c0bc80a700a6 0x249c028404b914e 0xc746dd404b8096 0x1463aa86fd20f2) (w 0x1d5483c831d1b3d 0x29e1758d3c80a7 0x2fba029cfdf00a5 0x3360fe841705c2)) (q (w 0xfc401e82870815 0x7741e58a23054e 0x1904444812b93ea 0x18ea0efc8bd0096) (w 0x88467184b5086e 0x7c601e8eb283db 0x1fac41f81ed0841 0x17f4025862d07fa)))) (q (q (q (w 0x7b64448fa503be 0x6c41418d0103e1 0x161c14c863f2126 0x351c0f380ed03ee) (w 0x23a441c820d13ae 0x233425f903506fe 0x12c36c83fd0576 0x251c16082f30006)) (q (w 0x7b40ef86df0df6 0x397417889ba81db 0x6c650a849d145e 0x103424b843104b1) (w 0x77e1ab824108b2 0x20ec00281b11085 0x3c11087c68363 0x127414085231432))) (q (q (w 0x18b42068a150c46 0x79e1ab823f0482 0xe40f7801502c9 0x59c07c88c112de) (w 0x8b40ef81b103ce 0x1904316835719ca 0x1164206846d0db2 0xd144c8849c82cf)) (q (w 0x1164206808f18e6 0x33940f3888c8363 0x103436c862d0076 0x59c44281b11066) (w 0x55201dc04b01da 0xec076804b081a 0x22146ff888282ab 0x3a01dc03b02aa))))) (q (q (q (q (w 0x2d0c497852508ba 0x55674084590e4e 0x12c076840d1166 0x5fa01dc03b0006) (w 0x98451f874f0ab2 0xe5c1a0840f05ce 0x1b6432f865d047e 0xff402540ed83ea)) (q (w 0x18044d185ca82cf 0x3a7c1b08d531e6e 0x23340f6c7550626 0x119a0f8c03b0096) (w 0x1a8c1cb80a70636 0x792076c34101da 0xf8450d82e70436 0x18b41a080ed0782))) (q (q (w 0x2ecc01c40ed87fa 0x3b441f87e11516 0x215c2cb82f30c82 0x7c401d804b1dca) (w 0x7043094039917a 0x8b4198832d0372 0x7c4179859706ae 0xd5a076c04b0072)) (q (w 0x3b441d82f30476 0x3ac02580390362 0x1d6c0d880968073 0x3b6206815481d7) (w 0x19e41e08ab51231 0x3ac0b3862d0fd6 0xe43ad81790bfa 0xe602586d90076)))) (q (q (q (w 0x18e4017871d064d 0x79a01dc62d043e 0x103436c862d19ca 0x12e46c8832681d7) (w 0x87c31c863b005e 0x239a0aac62d07fa 0x18e431d86890836 0x21f20b3c62d043e)) (q (w 0x1fac0178a171772 0x18b41fe821f0076 0x6e617e831e8077 0xcec0d8803b1199) (w 0x36ca01dc0390096 0x10ec3008d951b26 0x18ec3f58a17093a 0xff436c862d043e))) (q (q (w 0x233402580390076 0xee466804b01d6 0x3ae2cb83fd02cd 0x9f430083e51dc5) (w 0x12e434a849d04f6 0x87c31c846b0fd6 0xe4025862d07fa 0x1b7c01d87090ed6)) (q (w 0xe402580eb1266 0x2504193403b917a 0x18e431d802f0972 0xcd431683fd043e) (w 0x12c01c803b01d7 0x2ba01dc03b124e 0x2be2fe86d90ea6 0xcc41e0812f074d)))))))) (q (q (q (q (q (q (q (w 0x1b24367822d065a 0x94192827105e2 0x1a5414b82a10876 0x18e431d802f0972) (w 0x12c31683fd043e 0x12c2fe80ed015e 0xea012c03b0072 0x96453802502f2)) (q (w 0x26640b180e51cc9 0x320c68b8139154a 0x190401cc2f303ae 0x3b680d89f48077) (w 0xe8c42b4167804a 0x22cc444805106c2 0x15ea028c16705a6 0x157c2ae86c7087a))) (q (q (w 0x112446641798db6 0x9402888c512f6 0x5e2028c8bd02ce 0x6c68178167825e) (w 0x9433680510bfa 0x7f409c8a068383 0x22cc0e088c483cb 0x3172028c0510006)) (q (w 0x1bcc2b841c183e6 0x1ec43d141e786ee 0x22220f8cd610ee6 0x17144fe41ed83da) (w 0x27d41e5822f1232 0x233210ac2f3143a 0x947da821503da 0xf6c50d41ed80a2)))) (q (q (q (w 0x28746b081f10c12 0xbcc7da81e71bea 0x22f40f68597004a 0x80c121809683cf) (w 0x4410a40978eb6 0x25c210888903db 0x1440f380250bfa 0x22240e181e48437)) (q (w 0x3b9442b89ad1a6a 0x233410d883f0fc2 0x1b7c0f3860b015e 0x25ea028c051004a) (w 0x22f43348671000a 0x22cc0018007090e 0x192002c02500a2 0x8d41998ea70782))) (q (q (w 0x28e4040825880a3 0xda43b0874480cb 0x1e8a040c6c905fa 0x7964d583d507b6) (w 0x1a84382836717bd 0x43c0d78f830326 0x2604a80090bfa 0x1b1c3818af70939)) (q (w 0x1a8c5c88bde821f 0x1f404a80090b9a 0x43c08d8d6b0bfa 0x1b1c0d04009813a) (w 0x17f45f88051087a 0x1f62fe8179025e 0x1052087c3ad0521 0xc941f0820d027e))))) (q (q (q (q (w 0x1272087c245021e 0x2ea09fca4f13f2 0x195c01740bb87c2 0x26ac1e08200805f) (w 0x19b40b3805082f3 0x59e6b8882480a3 0x180c64489a30382 0x45c37e83b100a2)) (q (w 0x14421e808c8327 0x104433686db12e2 0x1b7c0c988cd0ed6 0x2364628889117a) (w 0x14bc2508bb50fa1 0x18642ea84c90ca2 0x16640f48c811d42 0x19b411a808d10ae))) (q (q (w 0x222445e86db118a 0x50c2288ac8811b 0x393c1aa8a1d04a6 0x1f4c4bb87c905f2) (w 0x31c416782d50de2 0x288c0ee8bb5184a 0x22f42a481939132 0x9404686411112)) (q (w 0x7cc03241a1800a 0x31cc24e8a2316a6 0x682032c459068a 0x22f408b806516d6) (w 0x94002808d1112 0x31cc215849c80cb 0x11641a284fb0842 0x6845b581928343)))) (q (q (q (w 0x320430c85d509d6 0x19442b859903d2 0x1524002808d0c82 0x5ac0128889117a) (w 0x147c00040659112 0x1445e8065003e 0x2314336807c80cb 0x7dc004816680fb)) (q (w 0x19403e85fd0842 0x233415a8025000a 0x94032807d015e 0x1182004c88902d6) (w 0x8d43378ec71ca6 0x7c41f80690ce2 0x5e4412407d8002 0x20fc09c84c100be))) (q (q (w 0x2ec1418001003e 0x240e1807d118a 0x1b6c032860b0bfa 0x2c42002c005004a) (w 0x37243e240098ea6 0x289c21185dd0122 0x1fb4502801b093e 0x18b4073852f0836)) (q (w 0x19b43388597118a 0x144416988bd0cd2 0x22cc0018007090e 0x155a002c025000a) (w 0x1c2c62d4007922e 0x193c817401b85e6 0x8d40a18644804b 0xbcc50e8edb205e)))))) (q (q (q (q (q (w 0x5643c68f8c80cb 0x241203ecc13027a 0x345c0f2816107aa 0x14453408d8272) (w 0x2be7d5861c800b 0x2aec20a824d0955 0xb3448d814b0782 0x377447987128177)) (q (w 0x30c19840e78b2e 0xbcc5bb413d85f6 0xb541c183f482b3 0x1e167800682cf) (w 0xf241e1837f0205 0x44616781108207 0x288c6088167000d 0x81a0bcc1dd000f))) (q (q (w 0x114c5eb8c71122e 0x1241a7419383ae 0x12639f811f0e3e 0x1b6c1f68d310061) (w 0xdb484c40318a3a 0x14fc07084b91022 0x401a0d0c5c31a3a 0x157c01881af825e)) (q (w 0x147436d81a11912 0x1220d0c6fd000a 0x1b7c3b581a10676 0x157a0f2c0050db6) (w 0x147436d8687035e 0x348446641af800a 0x79e0d083cb03ba 0x23a481a82791231)))) (q (q (q (w 0x23041e5898504de 0x55c29581e71176 0x79e0d08877000a 0xc14100c28f2069) (w 0x79c44e83cb11d2 0x68400281570a56 0x2b641c941e79112 0x12741f68d3109c6)) (q (w 0xcec25b85f31912 0x79c2fc873f023e 0x147436d833703ca 0x7960028027000a) (w 0xbcc635868f19a9 0x292420241e783de 0x23a2103c43d08e2 0x1fc00742018402))) (q (q (w 0x3442ad407380e6 0x147436d8d491912 0x3460b5888880ff 0x263c42b416b83ca) (w 0x18e46680631b62 0xe14751859f098d 0x20441b781e683cb 0x2a820d5c1ef0356)) (q (w 0x5940d18c0f040e 0x147436d852b02c6 0x338c4a441a3800a 0x20fa0f3c889000a) (w 0x2adc21c800f1ad6 0x1428e882f0d4a 0x8862c0800e8437 0x79e0b581e70435))))) (q (q (q (q (w 0x11a210dc75518ad 0x210c11dc3ed0052 0x2332121c6db0436 0x79c002824320f2) (w 0x1411d883e8487 0x308211dc1e70db6 0x53c313800f01e6 0xd04014855f139e)) (q (w 0x126c002851d0db6 0x90c384823b107e 0x1d6c0d7423b83ce 0xb940f3823b0487) (w 0x1d6c1b241e783ce 0x94e0ab80d08477 0x6fc44e426183ce 0x9ee0fc8508837f))) (q (q (w 0x114c638891713fd 0x320c0eb84bb01ca 0x9f6466813904de 0x86c45e88c51132) (w 0x86e43b81e704c2 0x79c45e827d1189 0x98410d907910ee 0x86e13082431132)) (q (w 0x4f2121c3e117bd 0xbac02d8685045a 0x58c41287d300aa 0x320c6388453122e) (w 0xcd40eb81390982 0x79c45e88cd00b7 0x1419a80530476 0x14e44c82610436)))) (q (q (q (w 0x14010800102d5 0x3332029c05308da 0x14742108d1f1562 0xee01d8052827b) (w 0x14029859d0841 0x7960f481e483cf 0xee0f3803b107d 0x22f20f3c7550921)) (q (w 0x1384007403b8076 0x2bdc26f859d093a 0x14742a4803b105e 0x20fa01dc00500a6) (w 0x14029813d827a 0x20410e87308437 0x20fc36d833b0842 0x1436f821b0ed6))) (q (q (w 0xb92040c03b00a6 0x7ac040c0810076 0x1194536421b9112 0x86419087f10482) (w 0x914092898f0e2e 0x87619a851d052a 0x86404f86a10485 0xa541228125043a)) (q (w 0xec19a8053000a 0x13c42ed908c813f 0x186430980e309da 0x4e42cf8c8302c6) (w 0x2264466885703ae 0x79c0408beb117a 0x86c04f800500a6 0x20bc57b86728103))))))) (q (q (q (q (w 0x14c01d80810a3a 0x3384446403b800a 0x13544ca8c4880a7 0x2063b6853d0316) (w 0x157c09781a100a5 0x27e36d80050a3a 0x27c83c902f118d 0x11a401d855f025e)) (q (w 0x147436d8d3107da 0x1dac0d7409f800a 0x38e04f87090dbe 0xac07981f50805) (w 0xf145af8c2118fe 0x474018874b0e0a 0xcdc2af814f001e 0x1474698846909c6))) (q (q (w 0x38c80386db07da 0x1428e855f025e 0x9c04f87090db6 0x9441e4031800a) (w 0x9dc3d84025964a 0x2e6c7298c6f0fee 0x40bc034825b0266 0x27944628899046a)) (q (w 0x2c941798159004a 0x279404640258076 0x9404f408d82b2 0x6c427c40258062) (w 0x156c123808115da 0xc4012807f1a62 0xec002851d0db6 0xc608e833c804b)))) (q (q (q (w 0x1fe01280050842 0x9446681e701a1 0x287a040c07f000a 0x27940c9409f8206) (w 0x2fac1798899107e 0x1fc01d8005004a 0x1a404640e38102 0x38c44a883b05e6)) (q (w 0x945f5807f0102 0x3a012c03b000a 0x34c403fc14f0062 0x1428e86db0abe) (w 0x2360d888c68103 0x2312071c3cb143d 0x233437e803b00a2 0x1409e88cc80a3))) (q (w 0x2ab407781a28207 0x1a433881ef1eee 0x14408188890076 0xe6a028c899004a) (w 0x14401d82e506c2 0x34c40624051804a 0x147436d805101df 0x28c025000a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581128),(1,123703179010133),(2,17114497145),(3,4612122907727779668000),(4,1148557008301531296),(5,2040039),(6,77380661420849021262217415),(9,1012666387638228292889693560853),(11,382835107062423557),(13,3837161480654241898502),(15,12953264180),(16,123709488275657),(17,84121834545192),(18,9408848405968622395445),(19,14295834777),(20,7933059324528877953064),(22,136901613223976),(23,574468258676400430279296196660),(24,118211795427461),(25,9335047914476721348704),(28,459420491862835225),(29,1148539965199556648),(30,4161183751),(31,468430992672219143),(32,14456835245865532232684363010661335058),(33,539804727765020336780639010951),(34,9076766475296462413959),(35,574460400068223070638363279400),(36,636377653827542561888771711028),(37,1148544363044741160),(40,77077286141694954865369185),(41,1135012667535564822),(43,14456672959355533238530143528209760260),(44,391835709717291015),(45,58335282919313584586817561),(46,9335065928324133093429),(47,382828509992763397),(48,38386973769895142880387092),(49,623986767421876772298234961945),(50,468430989652492329),(51,123155772473377),(53,2398360483299485589508),(54,222105711403052),(55,139102516093015),(57,80274080735272),(58,932355636938809479),(59,2039910),(61,110510113611816),(62,31433989956032501456756757),(63,968391028141908102),(64,1148539965199818873),(65,84121834528808),(67,110510717607976),(68,84122371432488),(70,5172638440232401740317099408400425),(71,110511187370024),(72,47834259382294),(73,117111478526099),(75,9408879932815282020505),(78,1013422626637553797),(79,562985691106320409),(80,7822320292946741272648),(81,140204444229672),(83,58337681405931762861875240),(84,38085627893845251989184537),(86,4630945797),(87,2535558718280722309778656823754757),(89,139103322218702),(90,7637744768020833730696),(91,9445881507354093265041),(92,9298167940976811319452),(93,77378373619172491760377897),(98,968391031362994228),(99,2535541386214584808419358486347780),(102,77379554359468630515884072),(103,1148557008301646037),(104,1573016),(105,563003284097769497),(106,1148541614467227795),(107,139646366089276),(108,37782141925220649363906585),(109,563017027187785773),(110,15053106160834894725164),(111,10469253145),(113,68723839246377),(115,13429792688945993580588),(116,4612122915423555747869),(117,8523350635138930606120),(118,126448199704617),(119,74357129229059453252870196),(121,7121271961105254645893),(123,633901168695811224612172939479),(126,1148557009912316124),(127,1013427027905683604),(130,572025878327337013),(131,25389360799403214108672004),(133,84122639949876),(135,2854842505497415182758118382661162287763890201),(136,2535516621670294603471349908504601),(137,117107988783156),(139,86321931657268),(141,84122639835188),(143,117108257234996),(144,75318694191126),(145,117108525670534),(146,117108525670452),(147,117107988668468),(148,702645114753835061),(149,459420492668248104),(150,1139534415212847257),(152,2693517401725474119684),(154,51682885181459),(155,9445746396616157536401),(159,77380661308245835633057952),(164,1121520016971981000),(166,47832111587335),(170,76170849986356776333115432),(172,68723033874473),(173,191585237866623428515117370201206496139971313241604117),(179,562985690569449504),(180,572010484829003801),(181,77077507511631043198132264),(182,828752501658509364),(183,85767611752501),(184,2576106207235092483328596299292701),(185,2250741493063529701382),(186,5755942663878540451868),(188,563003284634738729),(193,16711688345),(194,4501284810151336230941),(196,7748474770410060284051),(198,1139527817203261573),(199,136905707946024),(200,16712015912),(203,69827377766485),(204,292768063861006357),(205,51130847731741),(207,418870503634346005),(209,2843647219279937059696608478997756274790170630),(210,9335016377178527531072),(213,3800466164085707448340),(214,309510702520629220342969499668),(216,77077212323132438330384425),(219,1121514518138265747),(220,846779546632224820),(221,427877702889340951),(223,1135017062092513305),(224,66498484090637877402304657),(225,141304358510688),(229,16980385985),(230,563009333559205917),(231,69823350833181),(239,1040449724912705576),(242,68725986828317),(245,532505),(246,73121885757481),(248,309512818251381413798393987076),(253,572014334193311791),(256,37782031208729609110781976),(259,5172564159296240149042029454950425),(260,9371959417022582866041),(261,1134992872366841876),(263,4685855829830362513433),(266,35737685008388),(267,1013398437112283152),(271,11073388584),(272,7933059302538175627316),(273,6789145001034830217362),(274,1013427026496037017),(275,1646656),(276,69825498619933),(277,774709854475821097),(286,96218475716648),(287,127005338427432),(288,127004801294376),(290,106115556941876),(291,126455045472297),(292,70126183868674899044253736),(293,1116998273119723561),(296,138554371612844),(297,1572889),(298,136901614051380),(300,8523364146484884848772),(303,136902151184436),(305,77380439947316950917095584),(306,4095636603756207259692),(307,128104984256552),(308,140204444491995),(309,8597011484801921089576),(310,6789194543930004275240),(311,57181517455367),(312,8560081975006121230376),(313,314473645979548504753575411756),(314,8560118009300698333224),(315,1639378990081204277),(316,25388807397082652425232390),(317,4543769842967571968301209161416840),(319,5172638442649035714316601402818702),(324,563017027993190445),(330,7859182271294428389428),(332,623993416772075996859885322293),(333,123155503390753),(334,75263749797780328735481897),(335,477901681466819171116938330134),(337,76170481055921719178928181),(338,8560118003803140194344),(340,900808445824606302),(343,3355828239),(344,7449518127),(346,10470006849),(348,42207978913407579308308911862795526150),(350,436900846203306001),(351,7379346201162784931872),(353,9076843046387410673871),(360,3579060206353288601625),(363,9335011883480209981461),(365,4464575972336210157576),(366,9297861658262689554485),(367,2361444477154332344336),(369,97318524297256),(370,12952436760),(371,106114751766568),(372,9334737114967692730421),(373,106114751537192),(374,42540468506038256411681822661533728821),(375,7932928701997742456964),(378,14499703821029274386472),(379,25692330236676303277309956),(382,12550823988),(383,12013690932),(385,990911779219087566),(386,68723839246365),(392,42540468488704678120736752740846436404),(394,9187478466036428816584),(395,382821912922955784),(396,103916265185332),(397,109960827248721),(399,846777896962129972),(401,828760198978109492),(402,846774597487591476),(403,846777896022474804),(410,106115287646248),(411,1148544363515273416),(413,101715093651496),(414,118211795386501),(415,1153058410314539060),(416,106115288473640),(417,136902151184424),(419,136901614051368),(420,864792843481686057),(422,1139537709519003701),(424,1116998273120534569),(428,9371648620262064889941),(429,9445881521099935301838),(430,47832312815641),(431,10469515317),(433,105562780213273),(451,4685909895568832241693),(455,4685756755037345120284),(458,106115557187636),(460,74357239909522245839634564),(463,1153060607593136285),(466,572025875709927444),(468,5838954549),(471,9445872477611964604468),(472,139100905775156),(474,184665178586120209),(475,572025879065714767),(476,8560248631284561641524),(478,9298010295745312423989),(479,53332488560657),(483,8523620411),(487,53332018798617),(488,572025879065534511),(492,8523595835),(496,140200686117036),(501,3763527633344072458260),(502,1108007568553976006),(507,26296276637646806627688466),(509,136904835670056),(510,15638257704),(511,8523538497),(512,69827176079407),(516,15638011944),(518,128108608430120),(527,14942245545809868374022),(528,1040453574142926980),(532,8117549294262783549593),(538,954848891298914397),(543,77379554359468629978980392),(546,77380661164109752943386676),(549,1139537163924217958),(550,212949263467218826628199448582),(551,30830486416546752706707495),(561,959379434061930649),(563,53332488618037),(565,1044959371517657128),(567,1819489987679658030),(569,140204443901992),(573,1139533865389334624),(574,8560172056894273388596),(575,8191322712472894103593),(576,35737684934685),(577,1842040971433844782),(579,8322211925),(583,136903627317288),(585,12839492374438441771036),(586,224306412503116),(587,8560194582591139160104),(588,864775246732394560),(593,37480131907821365780660252),(595,97926422866033726263033860),(598,490943490566766636),(606,1148557006959288372),(608,4899151889),(609,32988906004525),(613,14942277077601376845828),(614,69827377619015),(615,4095645602710534299716),(616,136896043286552),(618,968384434159108228),(619,77378373745327715944472721),(620,9298167925029462253616),(622,1144041313375166610),(624,1040451924875976851),(626,126457260597391),(628,5192928282312287594472423474921662),(633,141302345416897),(634,68009936535594184767217704),(635,1108009218089869462),(638,9334953287748799856712),(639,8302025743298712567953),(640,70126220946838673094656133),(641,8523620417),(642,1013428127953821748),(643,9408961009154117541940),(644,554659404659050867546205044872),(646,118211795779605),(649,2069016245399113288403397306892294),(651,9372081023002708713513),(653,14757823148216879308818),(659,436896997912944672),(660,117111746961556),(667,117111746961561),(668,139102583955577),(669,563000535318700052),(674,9445881507353623863456),(675,222852783929048800919285923860),(677,69827377405997),(678,2109608310471246862759391677431824),(682,8265109729449528262695),(686,122060220711062),(688,828752501322260532),(689,8302003217600370327684),(690,75263565276291449651372073),(692,67707778903647234107318293),(693,53882311630898),(695,37782510914153566225899545),(697,954848889419759649),(699,3579091728801565245449),(700,4686017986907825840153),(701,631424986090592554350415495209),(702,76775866352537745550262422),(703,562985691106353184),(704,968391028141760564),(705,139650862342208),(709,74357424376964631934189702),(713,2535531480880623379406947543465988),(718,127007888285736),(723,47833655091207),(724,35737282281494),(726,140204444229684),(727,8523364153085175996551),(728,8523726873),(729,1144041313375166617),(730,53332421566486),(734,76775054691293803459494036),(740,31131979916104222539661316),(743,532352604752062255020539977766),(744,828760198239789108),(745,436900845800595473),(747,8302039254097997709509),(748,959382182505422900),(754,6936804518167793008680),(756,572013783632502857),(757,4686036000755103023164),(759,116558702321757),(761,689132116713570344),(764,968391031027605556),(770,1153058410314793000),(771,8523259926),(772,2140020493476518051844),(781,55616491349509745183883285),(782,37782141835142058941251602),(784,139100905914420),(787,84122438541352),(789,1121531560635858984),(792,1139547610023682263),(793,14647178713120658104329),(801,1139547611433074913),(808,74357129228999522687541286),(812,1022418281489924148),(813,9445881522746920968385),(816,1139527817807241268),(818,1139547611433074784),(823,463910896545333273),(826,1139534415010627648),(829,9445881510652964077758),(835,77380661330763833568460990),(837,314469716712357828226470756396),(850,117107988676660),(853,10133946421),(865,1112490274037334068),(866,77380587570808036982833302),(888,436895898267099168),(890,69825498669118),(895,1144053407936053374),(902,563017030140936269),(903,8560329699926144516229),(909,1153058408234164276),(914,9335065929424986906676),(921,1121514518205374516),(922,4686036000755103023157),(926,968391031362986036),(927,990910129816936500),(951,213856219611140),(952,9445881510652964200638),(953,218254266122244),(954,6789122479187865673780),(956,222652312633348),(958,954848892909838389),(959,563000534983155748),(961,6308945939),(962,562979093835128857),(963,609131486950461216205479379079),(965,3350811),(971,309521885195159145499523924012),(973,9445872513348978516116),(977,217707194990636),(980,224854020571180),(981,3837359658831538552840),(983,121332028120386467543837097988),(984,68725651234869),(986,572010485097168925),(988,3350845),(990,1783494178157273166),(991,10134478901),(992,88253540411941717050294276),(993,3318085),(996,3252551),(997,3318087),(999,37480242601799905253564444),(1000,222657145061452),(1001,217709342736460),(1002,14647120165776485146642),(1003,1144041313375207625),(1004,27381252195),(1006,1112492474402897972),(1007,26374619235),(1008,83568588398613),(1009,468425493705203782),(1010,2662693),(1015,3285359),(1020,1013432526134952140),(1024,1134992872366907445),(1027,5839003698),(1028,140202833862860),(1029,15944596504584),(1030,8523538485),(1031,77078282130749906077515828),(1032,4026966036),(1033,900803498021822473),(1036,9076811512392852299977),(1047,1148541614467727495),(1079,69825498677277),(1081,9372085527150213128245),(1082,74659729605326637284753460),(1083,126457259958377),(1131,4362567709),(1132,463922444504809545),(1134,9334881253798960111668),(1135,69827377741886),(1136,8523849822),(1140,68723839246356),(1143,53332152991769),(1146,1139527816062410804),(1147,1148536116574019782),(1149,463922444504735766),(1151,8523849825),(1152,38385534833790349327089670),(1153,3210111805281169276953),(1157,1153058409375014964),(1158,69826370846742),(1159,8523595798),(1160,7084410015748688412725),(1161,9187478466036428349572),(1162,563000534983155732),(1163,563003284903239712),(1164,4161183766),(1165,5838979125),(1167,1044952223887433780),(1169,5756068781163868618805),(1170,69827377725500),(1171,1646785),(1172,614079015092254635833548767285),(1173,1121523864993734708),(1174,8523538517),(1176,68725986828341),(1177,14362312789),(1178,833250051756654632),(1179,1148557009912430812),(1181,1157562001754161216),(1182,1153060609405583580),(1185,1013430326977044532),(1186,1148557009912299708),(1188,1148541614467752086),(1189,1121520016703365172),(1191,140204713124072),(1192,16711688264),(1193,563009333223759925),(1196,38386531012020122845216786),(1197,117111142899764),(1198,1013427028241260745),(1199,38388006922695450907066412),(1200,1013428127148482695),(1201,69827176415297),(1202,1148557008301686972),(1204,959370087072161844),(1207,3557064724),(1208,77380661294670157846200361),(1211,3320765255823988736044),(1212,140754200223928),(1213,589888),(1214,1130504672546816052),(1215,950360687451996212),(1216,120960709206164),(1220,68723033743385),(1223,121510330744989),(1227,1139547610493157502),(1228,17593863946245),(1230,725165861937872960),(1237,279247368904425476),(1239,4362387481),(1242,118207768879236),(1244,1148557008301646014),(1247,119861063303365),(1251,1013431426824708302),(1252,4686036001855554265096),(1254,959350843269759108),(1255,117108257235078),(1258,1121531562715979828),(1259,46733271146501),(1261,1135034664614502596),(1263,7933059319581075726472),(1264,139102516822221),(1265,69823350849574),(1268,138554371514557),(1270,53332488675393),(1275,4685936918815998222377),(1278,292768064666509353),(1280,468430990793498671),(1281,3320792278522472734724),(1283,77378373727299014991462420),(1285,69827377741889),(1287,9445881510652964102334),(1288,4026966052),(1289,4095636594410358423596),(1293,4161183782),(1294,3355779079),(1295,562985691710398505),(1298,120410818715796),(1300,572010485164662857),(1302,69823350874150),(1305,74357498236005668173193351),(1306,69825901010985),(1310,140754200223945),(1311,140204578291884),(1313,572010484829044761),(1314,47830903496712),(1315,436896997510029337),(1317,51682885386247),(1319,1153045214564819104),(1320,64078381673879059237969961),(1321,69825498677280),(1322,572013781887393833),(1324,12684107808),(1327,33551454981403057256972292),(1328,68727664648261),(1340,222854899770652609344622968838),(1344,141303955308668),(1346,8523137049),(1349,382835108740366361),(1350,53332018634777),(1353,69822545518633),(1355,8117414155484079988869),(1359,864776896871931929),(1364,6308945990),(1366,22542136057863),(1367,56631359103049),(1368,139103053717710),(1371,118211795779732),(1373,3557081110),(1375,69823350931488),(1376,139644487000149),(1377,139102919499972),(1381,990909030104015001),(1385,463918595274252313),(1386,69823350751257),(1391,4058752127208035762198),(1396,959350843269857414),(1397,7416311779893550694533),(1403,1040455223410835663),(1408,77379554359465331444269213),(1410,8117346605888185802900),(1411,38387490413869084560539692),(1414,8523849815),(1417,9445746396066401747101),(1418,69825498677313),(1419,828750302635278469),(1420,117107921231941),(1426,1035937873579024425),(1429,117661166788679),(1439,9445872500153832145056),(1449,79169199677481),(1451,69827377684545),(1452,1139534415078768788),(1457,69827377872958),(1460,9445881518899099295766),(1461,109959283810345),(1462,138004548583588),(1464,69827377684542),(1465,633901773859652265782103515293),(1466,69823350874141),(1469,14647106647829904506884),(1470,14647138180724011745284),(1471,562985691710447648),(1472,5839003701),(1476,8389140509),(1477,4362510365),(1479,12819259414),(1487,15053106167432971141196),(1488,184665178854596613),(1490,5192928283521803164900275335512086),(1491,8523595801),(1494,4160954387),(1499,436900846203641888),(1502,2147688468),(1503,40134322102279),(1505,8523726945),(1508,468430990793318422),(1510,1139527817807634633),(1512,69825900986415),(1515,328785314934104086),(1517,572010483352510493),(1521,9408852908469007163545),(1524,38385756176707584581222416),(1526,4685941425713019625513),(1531,3837386691975651647561),(1536,8486403099393105141824),(1541,990910129817288852),(1542,572025876515348512),(1544,68723839295520),(1548,123709756711113),(1549,1108007568553697430),(1551,8523726907),(1554,6510092348),(1560,67103315764160739926622246),(1561,67103315660587294345666601),(1564,1824027674583752780),(1569,563003286043754525),(1572,981902929958609095),(1580,1040453574142902404),(1581,238716071434231814),(1584,436899746289295377),(1585,4362510361),(1588,562985691106394148),(1589,56629211316271),(1592,53331616145440),(1597,123709890928846),(1599,119859250946199),(1601,6509764628),(1602,1139547610023649464),(1603,140204444491960),(1604,140202699579596),(1607,69826370871318),(1616,828750302635262087),(1618,135805256892580),(1622,707149264137109638),(1625,1108003720128938134),(1627,1148557007496159389),(1628,1139547609352380600),(1631,120960709206212),(1633,1139547610023633084),(1635,3394583758416736583686),(1638,120960574963845),(1641,391842306787090457),(1642,436884899660742676),(1645,140754200477897),(1647,990909029500035205),(1652,8117526769659590221849),(1655,1040449725516660871),(1660,9445872513898264404125),(1661,139102516387987),(1663,9335178530960543547549),(1666,1139548159443837116),(1667,1787975784867209222),(1670,1108003719927685270),(1671,69825498677273),(1678,117112082899092),(1682,35738288988177),(1686,8523259929),(1687,123709353992340),(1688,1108007568553951367),(1689,1121518367436087431),(1690,562996687028002841),(1696,1139547610023633044),(1697,328778717394550801),(1700,1139528917520589001),(1701,1139527817807241369),(1702,1139528917520195737),(1703,68723033743380),(1709,50583239294995),(1710,1013427027636887700),(1712,50583239565331),(1714,69823350931481),(1715,4362567705),(1720,4362412049),(1725,69823350931504),(1733,9445746397715199697049),(1735,69823350874134),(1736,138554371571901),(1738,1108007568822427783),(1741,1040449724912705683),(1742,69825900912665),(1745,436884902144081949),(1752,120960709206217),(1755,8523235353),(1756,140204713124024),(1758,1148557009039925468),(1769,2535603286540910613948541442342918),(1771,76170886942895869164757156),(1772,1013427027301343385),(1773,1842018980395655174),(1776,123709689569481),(1778,51682885484566),(1780,9445746397715535241373),(1781,64987179224154252283945096),(1783,53332622778385),(1786,563000534513369133),(1788,1765472083670319150),(1791,6510272597),(1798,118211795820692),(1800,4686036001855420047430),(1802,5192928265382676990855906528378902),(1818,1153045214430617760),(1821,1139534415213011092),(1823,572010484829126721),(1824,1837521980522930254),(1825,56628204609558),(1829,47833453633555),(1830,463918595274121235),(1833,57181517258799),(1834,4058752127208774099017),(1835,40133852299271),(1836,54432000286740),(1839,8302034749398522765457),(1840,5838782483),(1841,563017029335531597),(1845,140204444549345),(1847,8301904129062719357064),(1850,1040471),(1858,123709689569425),(1860,53332622811168),(1862,126452360929359),(1863,30829305680793252013326340),(1865,69825498456124),(1866,1013427028241186973),(1867,135804451725513),(1869,27203967239144242988359686),(1870,85772108210197),(1874,68723436593172),(1885,47833118089236),(1888,136901546721376),(1891,544992182982221832),(1895,47832916992025),(1896,9076870068535266394151),(1897,9999654948),(1901,56629010014249),(1906,68725181423645),(1908,136903627710648),(1913,47830433603591),(1914,14966317181),(1918,707149264137011332),(1920,69825297104934),(1923,1139534415213011077),(1924,3320765255824458637356),(1925,67625804152854),(1926,1040449725516685447),(1927,1842007985816510510),(1932,69827377856572),(1933,1153061706769506511),(1940,255033179472752825838554259477),(1944,3099395315889243996164),(1948,3837283095438514528281),(1949,70126184003803232857030790),(1950,140204712927451),(1954,1753215),(1955,9371630605862749831221),(1957,120960574963733),(1959,218258896773124),(1960,120960574529669),(1962,56630687711273),(1966,6510272577),(1968,57181517570055),(1971,436884902143926289),(1972,436895897461628957),(1975,807168341448865030987638505513),(1976,238713322386694149),(1978,56630687973383),(1979,328785314934104084),(1980,215419098215602639894024003605),(1984,68725584339004),(1987,69827176546369),(1990,88255421988844984502124548),(1991,98530332314965985013850118),(1992,11327797442410331555254121133047154339623584546822),(1999,4464440867097980248089),(2000,126457259827241),(2001,414379000178581529),(2002,46733606690841),(2005,468400752277233669),(2010,46732801286149),(2011,69825297096763),(2019,37479061866046405432614940),(2020,17046085657),(2021,328784215422476295),(2023,56630687735849),(2024,77380587498735597725876384),(2025,19647295310230786880356356),(2027,1148557007965921437),(2031,139101174472756),(2033,74357498236005664011919492),(2034,40878264097695863098152565068404097049),(2036,1153060609606656157),(2039,30829932951159301686484998),(2041,9445746396615687774361),(2043,1153060607928680605),(2047,1139547610023633080),(2048,391853302507315220),(2052,572014334193319983),(2064,121502545199136),(2066,1819489987679600669),(2070,16979533911),(2071,56628405936150),(2072,436896996167753753),(2073,463918593932075033),(2075,12886466733),(2077,628937923005189289626902700085),(2078,9408852908468268966041),(2081,436891499951816733),(2082,571992889958408224),(2083,1144000075715584033),(2084,864776896872185889),(2088,232759024621407228233905127428),(2090,77380660763244850986950681),(2091,864774697848930337),(2092,117112150016204),(2093,1108003719121936531),(2094,1842001386330562566),(2099,77379554481079565893968025),(2105,1121518367436087494),(2107,76473118361778427094761673),(2110,8523620377),(2112,1040453574143393942),(2115,1121518367771648213),(2122,117106310848599),(2125,105562780344361),(2126,8707908162163903733966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2580333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14401d81791111 0x14601282e51132 0x68c7cf8ba11e61 0x1eac55682070266) (w 0x14ac36d8fe517ae 0xec03480050a3a 0xec5b5805103ae 0x882028c899004a)) (q (w 0x1b6c2af8d31029e 0x3ba081c0050a3a 0x14028851d0db6 0x202a012c8bd004a) (w 0x3be42980518272 0x210c046809700a5 0xec48c83c11372 0x140128949025e))) (q (q (w 0x347406a815280a7 0x3d2a046c49d012e 0x20cc57b88e918f6 0x9428e8081107a) (w 0x283c0464097800a 0x25c3ad84e90ee2 0x14c0d889190782 0x147441780210db6)) (q (w 0x140128949025e 0x582029c03b0ce2 0x3e7c034841b0a1a 0x2524097803b00a6) (w 0x1b6c01283ed087a 0x203c2bd4053800a 0x1b7c0818351107a 0x106c7cf8af70a0a)))) (q (q (q (w 0x347424e843d156e 0x20bc35285410b56 0x14c28e86db07da 0x1401d80250ce2) (w 0x7c4b8883c811b 0x2bdc7cf808d0eb6 0x2adc2d5849d0836 0x14c35285411a3a)) (q (w 0x1474417803b0ce2 0x1b6c01283ed087a 0x1d6c6f44053800a 0x27c3c2887f109a) (w 0x2dac01d408d85e6 0x25e00280250042 0x31ec57b8bc9112d 0x227404686a50a82))) (q (q (w 0xec0298081106a 0x4bc28e882f0042 0x1b6c1f6843d1292 0x25c0028025019e) (w 0xee4f08004804b 0x161c42181190381 0x184c1b688011052 0xf2c0ee83f11bde)) (q (w 0x147401d88c1111a 0x12742fe85d5000a 0xee01286030c02 0x602029c7550cb5) (w 0x2240ff89df15d2 0xa41a08def1052 0xec02988c11086 0x942fe85d5000a))))) (q (q (q (q (w 0x20663188888077 0x14c466403b8076 0xee002803b00a7 0x384046c9bf1815) (w 0x12742e1813902be 0x1401286030c02 0x942fe829b012f 0x170c39f883f1112)) (q (w 0x180c300849d097a 0xec4668005004a 0x7941e582008077 0x273c294409f8a56) (w 0x5ac5c48f0d10a6 0x180424e851d013e 0x17f441f803b0c06 0x2044448005004a))) (q (q (w 0xa44e78d1c8103 0x180424e80050a3a 0x20441f80250c06 0x7e409080be813f) (w 0x13ac09c82eb0136 0x75c2e98617104a 0x2043018601093a 0x215c04f80250baa)) (q (w 0xec04f82f30f0a 0x20601285fd117a 0x27e28e811f1a39 0x180424e808101a2) (w 0x33e00280250c06 0x180424e809f107d 0x1404080250c06 0x20402d803a81a3)))) (q (q (q (w 0x17f445e80d1019e 0x16342a3403b804a 0x150442b80e106fa 0x222427685871a9a) (w 0x147430b8613119a 0x180424e849f0baa 0x16e00280250c06 0x7444468d4d1095)) (q (w 0x16e002805b03ba 0x212a003c0071111 0x1c0ee81d10a6e 0x180424e800500b6) (w 0x16e01d80250c06 0xb5c1b684b919fd 0x222409888570dfa 0x3ddc7b880f1119a))) (q (q (w 0x7bc82b4081800a 0x33c0038080819f 0x1428e805b107e 0x943018601093a) (w 0x170c046405b8076 0x3ddc00380e1119a 0x16c04f883f019e 0x180c300849d000a)) (q (w 0x12003c03b004a 0x215a003c00700a6 0x310c41f85870852 0x18042ea80050c26) (w 0x1e00380250c06 0x180c28e898f1595 0x74442b8005004a 0x232003c83f000e)))))) (q (q (q (q (q (w 0x3ddc30980e10b0e 0x180430185d5000a 0x75c01d8007004a 0x35344294007800e) (w 0xee1bf837d1182 0x942fe80071179 0x9c029c899000f 0x412202dc83f000a)) (q (w 0x2e43c3408183ba 0x14fc09286a509aa 0x35242138d1d12b6 0x25c0df408d8e7a) (w 0x16c003887f000e 0x25c6a48062812f 0x180c300849d000a 0x1c000805b004a))) (q (q (w 0x18c046805280c7 0x147436d805b03ae 0x180424e85fd000a 0x17f445e80250c06) (w 0x140c4674025804a 0x16e012888900a7 0x71c0e280c9030d 0x29c28483c1014a)) (q (w 0xc6c3c5808905d6 0x31c43788617092a 0x233c1d585e7078e 0x182c01288a7119a) (w 0xd040ca85670936 0x233a02dc05b03ea 0x9402d88a7032e 0x18e1ac88ac80b7)))) (q (q (q (w 0x229c467822910ad 0x20fc02d808d804a 0x942f388ce80b7 0x53c0848188812f) (w 0xa0404a800f0a4a 0x2f405f80ab0132 0x140c44482eb0086 0x13ac18d808903e6)) (q (w 0x9446780970c2e 0x944674043907e 0x1274021808c812b 0x284437404380b6) (w 0x10c44c405b909a 0x2961e788a68087 0x2222021c8990086 0x7cc05f82eb0a06))) (q (q (w 0x13ac18d80890136 0x20fc46780970c2e 0x22640528043004a 0x3f1c4084043811a) (w 0x774021408d92de 0x25bc1458390812f 0x4e3dc80131022 0x26e1ee82b10e71)) (q (w 0xf40a185130119 0x243c15886991e02 0x39041ec8bc307be 0x165c009c3d90026) (w 0x2540ca860f0c1a 0x3a6a052c0970086 0xf7c04686f5007a 0x2e627880ab832e))))) (q (q (q (q (w 0x179c30883d90136 0x29404a8a29032a 0x186a052c899012e 0x243c046881d025e) (w 0xf640e488e103b6 0x179c44083410136 0x654021883703ba 0x75c01280a5115a)) (q (w 0x9482340a58086 0x10c05285e7017b 0x183421a8012817f 0x25c050819b0c1e) (w 0x4e02180a5017a 0x184442684ed0171 0x2fc1c383d90136 0x29404b80bd0026))) (q (q (w 0x10c05285730086 0x1a5c7688f008027 0x18b42f38bc307be 0x25433488770dba) (w 0x16c44f40138026 0x16e7da82148087 0x13b426740978026 0xf1c04680ab0a5a)) (q (w 0x2a4c2ca85971786 0x4c04a81950137 0x2e42334097812e 0x2a4c050ca29078e) (w 0x25c02d8195012a 0xf47e940978026 0x29654983cd13fa 0x26a04bc0971131)))) (q (q (q (w 0x94031859900b6 0x28202dc0970026 0x35840528a9310de 0x9402d88cf1f6a) (w 0x9404b80430026 0x1bf47f48c888087 0x18e07e875100b7 0x3e9441f83471b71)) (q (w 0xdbc5838738812f 0xf342f38e9306f6 0x2c4628097119e 0x25e2ca85891196) (w 0x26e2f186990e71 0x229a050c2ab1425 0x2a0402d4097812e 0x16e8438709119e))) (q (q (w 0x3846a68c83107d 0x2ae2c380971302 0x322417686931221 0x24dc07e89450ea2) (w 0x162a05cc6d70016 0x2f649181291b62 0x14744c08ccd091e 0x232c00586d7012e)) (q (w 0x234204bc5870156 0x18e2055c0971262 0x38447440bf87fa 0x210a064c5871302) (w 0x32446640cf891e 0x22ac7d280ce8193 0x25c05589310192 0x1bd42518616812f))))))) (q (q (q (q (q (q (w 0x179c0f783d30136 0x2ae1d9822a8137 0x22b203bc0771195 0x20fa02dc05b00c6) (w 0x16c0ca8d4d0136 0x16e4538587119a 0x2e44678bdb10ad 0x16c466858707d2)) (q (w 0x16e03b88cb1262 0x23342c38063119d 0x16c2cc885714aa 0x1dc4658931012e) (w 0x260466680bc80b7 0x1de36b800b0a3a 0x25e36b81910cc9 0x421c45e85fb0bad))) (q (q (w 0x3dc1ad409b997e 0x9a42fe861f1e36 0x26c45340bd8eae 0x32602d85870137) (w 0xd22067c05b1179 0x2db2068cc8507d2 0x3fa42578b3f0156 0x419c24e809d0d1a)) (q (w 0x321406881f71fe6 0x190c0c8875d0c62 0x27636b8587019e 0x2ae1bf8d65107d) (w 0x233205ec00b0179 0x3d1a068c09d01c6 0x2ae1bf80ab017a 0x32b2047c08f1bd5)))) (q (q (q (w 0x189c0bf818102a2 0x7dc1a3808f036e 0x233406780d10156 0x23e2c380c9013a) (w 0x26a04ec5a510ad 0x16c2c3808f02de 0x1d7c5b9405b9196 0x161c65f80771112)) (q (w 0x2a34453408f80b6 0x1812047c08f0137 0x23c41f40ab8686 0x23c696883a811f) (w 0x32602d8888811f 0x175469688e11085 0x33e0478587210e 0x229a068c343031d))) (q (q (w 0x22f406ac8cd0b2e 0x2e2047c08f019e 0x17ba031c88f00c6 0x161c4678fd700ee) (w 0x18e02d858700c6 0x421c2198c89119d 0x2e606a8587197e 0x1812067c3fb0dd5)) (q (w 0x18c05c40f78eb2 0x18e46588bd011e 0x4e424a905d02bd 0x17dc2fd8302811f) (w 0x11dc220808e8173 0x2aa047c1d3177e 0x232c055c6d70ec6 0x3f602d888900c6))))) (q (q (q (q (w 0x233403b809d114d 0x18c46585870396 0x227c047882a80ef 0x163c7d08d2d1192) (w 0x204c65f88a7107e 0x13ac6f084af093e 0x38d43148b13093a 0x233403b81fd026e)) (q (w 0x2f400587630396 0x18c07e85871196 0x273202dc05b1112 0x232a031c02909ea) (w 0x60c0644077891e 0x1e8a02dc05b1196 0x572047c3770712 0x140204ec13901e2))) (q (q (w 0x43431340bd88b2 0x5ec08486268193 0x189c07940fd82fe 0x3ce07e814f136a) (w 0x3f60a381430ee5 0x40e11881fb04b5 0x83a086c1d71eed 0xd0c07b411d846a)) (q (w 0x75c07c8f7681ef 0x1b5c0684121914e 0x2c5444440d19196 0x34602d80d1119e) (w 0x1d44094c1910dc5 0x4c606888cb0dae 0x1b5c07b80d31111 0x232c0688131119a)))) (q (q (q (w 0x10f423a40d1907e 0x150c20d89bf11ee 0x233c19b810d01c2 0x1a40058fa11a1e) (w 0x34441f81210a3a 0x34644c88cb00b6 0x25e06880971195 0x2ac07bc1051111)) (q (w 0x2ae46688bd119e 0x22f4086c1911cd5 0x344465805b0156 0x2e44894097812e) (w 0x22f45ac8f070b72 0x271c05c40ab8a3a 0x27442b40b98bf6 0x16ec3b182630392))) (q (q (w 0x27646580b9210e 0x16c04e80f7119d 0x233445e814900d2 0x25c46580d10156) (w 0x23341c58924813b 0x421c2dd85b9105a 0x21140a4883b0172 0x34402d809d1076)) (q (w 0x474453409d9196 0x2c04b88c5119e 0x226441f809d1196 0x34606888bc813b) (w 0x25e41a483f9027d 0xcdc2fe87570d0e 0x25c04e80d10016 0x1de03b80979196)))))) (q (q (q (q (q (w 0x27600781511a19 0x2224068c00b01d9 0x1dc46580970306 0x312426d907280ef) (w 0x36c45618ab120ee 0xfec28e8bcd085a 0x25ec08288cd1196 0x26c02d807708da)) (q (w 0x25e41f88bd119e 0x229c1bf87e11229 0x25c0108643119a 0x11b436b805b12f6) (w 0x16e03b88cb07f6 0x25e1a18759019d 0x20fc45e80d31199 0x39ac4a780971112))) (q (q (w 0x232c03b83fb00b6 0x25e113807680b7 0x16c04b83e90ac9 0x123a02dc8cb00ee) (w 0x1dc02d822701a2 0x18b405f405b9196 0x83404bc68900ef 0xb1c24d827a8137)) (q (w 0x5dc1b3828118fe 0x22417580a70132 0x3d3c3d1409983ea 0x18f4133909c814f) (w 0x9444df853f0d96 0x80c81e8be31c6a 0xb9c34a40bf85ce 0xc32067c2750c72)))) (q (q (q (w 0x2222068c30902e6 0x334c41f40d397b6 0x20fa076c05b1166 0x3b642b80ed03c6) (w 0x60c06940f7917a 0x120444740d39196 0x232c42b80d30306 0x215c0c1888903d2)) (q (w 0x34e07b88bd1196 0x232c0ab848109a1 0x1b9c7aa893481ef 0x16c45987510da6) (w 0x34c24082f31196 0x20407680f701da 0x215c46580ed0306 0x16c45940ed917a))) (q (q (w 0x40c4239883e81ef 0xf0c07d80a6820b 0x286c40881590792 0x222408282351c86) (w 0xe2c818883f0306 0x34c17988c5119a 0x232c00580ed01ee 0x1b8a053c8bd10ae)) (q (w 0x9c41e40d39d2e 0x3ee0c886ea81db 0xd0c09486d30b05 0x121c33a8fff1276) (w 0x29c30588cd01ee 0x1741a441059196 0x19d47ff8157020a 0x29c46680f7090e))))) (q (q (q (q (w 0x72c44440a79196 0x1d8c1a180fa81ef 0x29e4c480a681f7 0x176466818300b9) (w 0x4164448183107d 0x29e5c588cb014e 0x215a069c3fb01a5 0x1d424e40a7814e)) (q (w 0x135c15440759586 0x1d7c1d583431fa2 0x1c0446785df15a6 0x171c3af8cf9196e) (w 0x41446688a708da 0x23144bd88bd1112 0x22cc24380a70016 0x9c208ec05b1196))) (q (q (w 0x4860c8839f05c6 0x276a098ca591289 0x10b4246853f0d96 0x4de66f829c8267) (w 0x23340b48131119d 0x121c45385c703de 0x47445e88cd014e 0x4c6465805b1166)) (q (w 0x6040f9831b1c7d 0x4641a386270c56 0x1e6c3608a8113ee 0x20fc08c8cfb1a96) (w 0x233445385c70262 0x2c08e88c5117a 0x232c4598487014e 0x1cc090411d80b6)))) (q (q (q (w 0x3fa474a850b0c6a 0x1b0449e8e350c52 0x4a40d3823d0d7a 0x17040698cc31fee) (w 0x35040918cfb0eba 0x17408c834880e7 0x23347ff8d4100e6 0x22cc243811d114e)) (q (w 0x17605388cb00b6 0x122479d8457131d 0x10b404980870266 0x233a039c3fb0016) (w 0x178445940878146 0x2cac477409380b6 0x22cc465800b118a 0x16c03988bd00b6))) (q (q (w 0x17438480a71196 0x22cc523889880e7 0x408409b40a380b6 0x11b44bd81ef0126) (w 0x232c03988bd0146 0x24c40824073814e 0x1cc45e88cb00ba 0x1d8c1a180cc80e7)) (q (w 0x18e4582822a8127 0x3d444df8e350dc2 0x16ec2a086cb144a 0x7dc6ec82250532) (w 0x2b4c07d40a38232 0x2c4628889020a 0x43446740d39132 0x16c45980d316ae)))))))) (q (q (q (q (q (q (q (w 0x3ee02e88cb00e6 0x1d5c05b83631489 0x2d5c46740b78b76 0xfa403480b7021b) (w 0x2dc051883e816f 0x226406983e901f6 0x1cc2dd805d0e12 0x16c45988cb014e)) (q (w 0xfec735810c8147 0x28c09b846d12f6 0x16c03985bb1166 0x1ce02e80a71196) (w 0x22cc4658fa30209 0x22f406a88a700b6 0x28e039805d0e12 0x376c3fd8df501cd))) (q (q (w 0xdfc28882f31eea 0x35400588c50a76 0x232c02d88b3114e 0x17438488bd0146) (w 0xb9c58040a380e6 0xd0c04983e107c6 0x24b446790330ec6 0x34d400588c51112)) (q (w 0x16c4598073114e 0x28c46580a700ba 0x4141e6891a80bb 0x1cc23988ce80e7) (w 0x22cc02e8fcf107e 0x232c005805b118a 0xd601a800e80b7 0x17619785b51e11)))) (q (q (q (w 0x230a039d07d10b9 0x78c03040939a5a 0x24c83e88ce80c3 0x10c4564093907e) (w 0x149c16840a380b6 0x24c01288b3122e 0xba40eb805b119a 0x16c04980251166)) (q (w 0x2de22588c6814f 0x34e42d806f10a1 0x23ba073d0951165 0x24c01288b30886) (w 0x24e45e805b014e 0x29e2218e1511f5 0x220a049c093107d 0x19d445540fb8396))) (q (q (w 0x3ee07d88b6821b 0x280c3e98b7b08e9 0x4863ad9054823b 0x48e02d80251f91) (w 0x3a3c2a981bd1f95 0x3b3c55d82ad0082 0xfac07280f50282 0x9da020c1231166)) (q (w 0x36482e87b10ff6 0x40b446690010b4e 0x48c459804100b6 0x36609188b28083) (w 0x2c1c4bb8a0116c5 0xedc2f48e11074a 0x16c75284430cd6 0x16c33581208263))))) (q (q (q (q (w 0x3d4319811c8243 0x17a470881310fa6 0x3934221866b076e 0x2a4444411d80b6) (w 0x233408e88cf0242 0x24c06c902d0006 0x10641f805b0082 0x22b446180431171)) (q (w 0x22c2049c05b000a 0x22da054c8c9004a 0x220a08ec8d5004a 0x230a090c88f004a) (w 0x58a098c8af004a 0x23bc2f081d70aee 0xbcc79441338276 0x4ee0d2888c826f))) (q (q (w 0x1ed461c8bb70fa1 0xa2c4b7413da086 0x7a409e413f9022 0x363c0dd8962827b) (w 0x130c6bd4147879a 0x1bbc0a3415386f6 0x134c46c414786fe 0x1abc35885931caa)) (q (w 0x37d406d82130fc6 0x3d8409f8a11028a 0x16c335844305e6 0x3c2c06d41458712) (w 0x36e22182f3028a 0x228a07dc0fb115d 0x72c4614145821a 0x57608e80fb004a)))) (q (q (q (w 0x225c05b8e0d1149 0x5ae020897a82c3 0x229a0b7c0951165 0x22ca0b9c8990042) (w 0x16c09180b7069a 0x343455840b7919a 0xdec1b781368247 0x4da0bbc2f318d6)) (q (w 0xfc450882850786 0x7bc0d5817707ea 0x1bfa09bc2f318d6 0x4dc05b4177800a) (w 0x1f04545417982d6 0x129a0c0c0f905ee 0x1dbc3e184cb0196 0x3e40c0878d0f26))) (q (q (w 0xc037810c8197 0x48207dc47b01f6 0x1524696810d82ba 0x22520aec05b01f6) (w 0x5cc45e41818ad2 0x32a0c1c04102f2 0x57c0b28017006e 0x5740c181d501f2)) (q (w 0x22ca00bc04102f2 0x16c00b8037a05a 0x32e27e8892802f 0x5e400b8a5502b9) (w 0x844564017816e 0x57e012889f1186 0x69c360891105d9 0x187c40480ff12ba)))))) (q (q (q (q (q (w 0x1d4c00482a11bc2 0x22e46de89651e7a 0x11ec065806f0066 0x2602d815f02ee) (w 0x242958005119d 0x5e40ae83e9002e 0x16c05b86410082 0x7f41ae81748013)) (q (w 0x14446875b0a8a 0x33a200bc8c100b6 0x5c16e80338b76 0x235400281791182) (w 0x2444e8d2d023a 0x2602d8041016e 0x5e4498025113d 0x2de42e802510a1))) (q (q (w 0x1aea065c0051159 0x4dc0b540ff8a36 0x166c5cf40398072 0x30442bf8056826f) (w 0x39407a837f03aa 0x15e004816b1d76 0x5c05b8d5d0195 0x241bf8d6481cb)) (q (w 0x16c02080e502d6 0x3c407c80e100ae 0x3940c088ae81cb 0x23a402b80390082) (w 0x16a01cc00902d6 0xcc42b405782de 0xc065835d12f6 0x364020889900b6)))) (q (q (q (w 0xb5408840339a5a 0xfa445e84d903de 0x36401c80090e12 0x20fc020897b0066) (w 0x137429288188013 0x37e2019c6dd0fae 0xe65b182f50bea 0xae432f8697183d)) (q (w 0x54c516803d045a 0x23340968889079a 0x94316800902de 0x3ca020c6dd00b6) (w 0x13d417740cb8682 0x18e1a0820300c6 0x1bbc200803911c1 0x10401cc3df0a96))) (q (q (w 0x23140b788b307fa 0x32c004404180b6 0x10602088bc8197 0x2407081190415) (w 0x39673a804081b3 0x5fa078cb810081 0x326004817b0192 0x13e120804f0cc5)) (q (w 0x3ce00482031111 0x273c02786d9119d 0x17fc1618d8a809f 0x16ac24e88cf0db2) (w 0x39bc31385210a82 0x324279804f1a5e 0x3c407988890682 0x2445e854901ca))))) (q (q (q (q (w 0x13e31683fd0082 0xf3443987351199 0xc0278005115a 0x39602088bd00b6) (w 0x22b40728b0d0289 0x22f4001804f000a 0x13e462805b0082 0x16bc24b842f04b1)) (q (w 0x13a072c40d08b2 0x4ac02740f19eba 0x9e418540f38c82 0x3d600481570612) (w 0x2207cc51d2101 0xb0c5194111804e 0x1b043659059001e 0x118c6a58cfb031a))) (q (q (w 0x2402d88b701a6 0xbac01580b481a7 0x20ac4da808903fe 0x161c55883bf1a1a) (w 0x1b744e78ab70a82 0x22cc28e8029000e 0x13c00480f30242 0x1dfa003c05b0c82)) (q (w 0x167c1c581cd0136 0x1c08e8641009e 0x22ca003c05b002e 0xae00481f50196) (w 0xac05b8027000d 0x16c07980090242 0xae02d9095000f 0x240ab8a4b20a1)))) (q (q (q (w 0xbcc18583090032 0x13c07485e10137 0x246c7f78aba816b 0xbcc2f08a4b0296) (w 0x2d41bb8389009e 0xac320852b000e 0xe2015ce75000f 0x2d600380398c82)) (q (w 0x21ba074c1f50195 0x4ae4e785410b0e 0x353428e884b1e1a 0x13c004888d1106) (w 0xac00380f30c82 0x26440f40f3816a 0x6d40d985e71bde 0x224c45b85c70756))) (q (q (w 0x1c320804f0c16 0x4641a080b50056 0x32c079800903ea 0x215c079800903ea) (w 0x39420680d28133 0x2d401580090132 0xae01588b28133 0xac28e80290255)) (q (w 0x3cc0038641009e 0x4a003c0990012 0x37fc45c402b83be 0x16c0028099915a) (w 0xe40038641009e 0xe401b88cc8073 0x13c004802b00b6 0x1e02d80070c82))))))) (q (q (q (q (q (q (w 0xae00380f1110d 0x17840a588fb10fd 0xae179802b100e 0x394c1588a01056d) (w 0xde1798237055e 0x1ea456f88050d3d 0x36c1d4814b0be2 0x110c01b800902ae)) (q (w 0x300443f84431552 0x13c0038b8100b6 0xdc5c0888c806f 0xae015805b00de) (w 0x226455780071189 0x161c05f889e806f 0x642e48df501b6 0x189c50883530182))) (q (q (w 0x39bc173836d077a 0x384066843f0826 0x55c48c8a070782 0x4bc02d806f05e6) (w 0x241a082030192 0x1c43b805a8073 0x24641e080a6816b 0x2d401c88d5113a)) (q (w 0x80c064812f09e6 0xd0401b804f117a 0x16c004806f0056 0x3d4197402b80ae) (w 0xbcc18283cb04de 0xde1bf805b0cd6 0x39d400480270055 0x2b0445e402b9166)))) (q (q (q (w 0xac02588ad0412 0x22cc73a805b000e 0x152449881208057 0xfd201cc05b0056) (w 0x2dc0f48da300d6 0x6401c811d1a9a 0x48481d8a111022 0x1524012851d0012)) (q (w 0x47200cc05b0056 0x4c40af8e3b006e 0x384464852b0032 0x24090903b1022) (w 0xac01285490a3a 0x23fc00cc05b000e 0x1f4c1098772806f 0x1a64583814318b6))) (q (q (w 0x243c3da8e89007a 0xf7c2f38bc3078e 0x22346a6884b0102 0x221c1798bd1006e) (w 0x64003802b0012 0x215a01bc0190a06 0x150201cc0091a9a 0x3d401c80d90546)) (q (w 0xf345ba8d8f007a 0xac28e852b05e6 0x6600c80371112 0xde02d80950055) (w 0x72474440398a06 0x3846ed8929092a 0xe1c34c808d025e 0xf1c197803d0dea))))) (q (q (q (q (w 0x1b7c1ef85e71786 0x6444080130012 0x221c44782f32012 0x1c01580250072) (w 0x2204447819700b6 0x16c01580250072 0x4242b140078032 0x1b7c0fb892915d6)) (q (w 0x22f41af805b0012 0xac6c7812f000e 0x1ac43258f868073 0x2b400a853308ea) (w 0x5623783070ef2 0x2afc1f781d90f5d 0xf3401e815313ae 0x2262025cd8f0286))) (q (q (w 0xf4516804b002a 0x363c0a18959079a 0x152402082f32012 0x6401c88a70056) (w 0x15240b78889000e 0x24a2003c05b0056 0x1b7c0048aeb1dfa 0x4bc6c7401580b6)) (q (w 0x240fb8961002a 0x140c45e88570056 0x140c020866b1132 0x16c003802b0a92) (w 0x15240b7888916ea 0xafa003c05b0056 0x2240e485410b0e 0xcbc097817d0192)))) (q (q (q (w 0x147417983df0bce 0x4c01489cf0682 0x249c004805b0056 0x3a40044013800e) (w 0x4c01b40158056 0x214c096885a8027 0xa609688bc8033 0xde004802b119a)) (q (w 0x168453081010a69 0x23c4af80fd0faa 0x50c35d8dd306ee 0xf42fa85ed0c8e) (w 0x23845b18a1b065e 0xbcc804854907be 0xdc015854b0dde 0xde01585490082))) (q (q (w 0x10401b866b0001 0xde015854900b6 0x544568ee5016d 0xdc086813100c6) (w 0x942a480090026 0x1c1f4805b0056 0x212c52a8854800f 0x29444404013800e)) (q (w 0xae5ed8880802b 0x122c242862f0d89 0x185c2cb84eb0a2e 0x13542ae85d50c26) (w 0x6a40848115002a 0x7240be802503e6 0x1b7c125800902fe 0x222200ac00700b6)))))) (q (q (q (q (q (w 0x54009802b1ed2 0x1b7c01287690222 0x4fc032401380b6 0x38401280131192) (w 0x16c36f824b02fa 0x16ca009c009000e 0x4c004805b004a 0x181c10a81208027)) (q (w 0x53c0a8800f0022 0x15240048013025e 0x221a009c05b000e 0x560038503146a) (w 0x1e400780091b36 0xae0048013010a 0x232409082db1055 0x1e40078d9b0056))) (q (q (w 0x4c02a808b010a 0x1c01285490012 0x29542aa401380b6 0x4c0988885145a) (w 0x4e02d80070a92 0x7243098b1908e9 0x5ec2ea843d00aa 0x1b7407c8cb302fa)) (q (w 0x2428e8f0d139e 0x92c281887f0f7e 0x5402d80070dbe 0x140c44040158026) (w 0x4c02d80150086 0x147481d8c24802b 0x2400a81210126 0x4c02d80250a92)))) (q (q (q (w 0x124c2b587ce8027 0x14546ad87d90a66 0x1f9c7da8d07014a 0xec78787a31146) (w 0x2dd411989fd06de 0x2a4c52a83cd028e 0x22141798153145a 0x1c2a480090262)) (q (w 0x3a009c01300b6 0x5ec650814f03da 0x16c00386df0496 0x56004801303ee) (w 0x9741088215000d 0x5fc02a807116a6 0x5440fb86df0496 0x45402d8007001e))) (q (q (w 0x4c00a80090212 0x844769817a802b 0xf4c6928215042e 0x1aac003800916ea) (w 0x1c36f824b07a6 0x2da015c01300b6 0x16c2a4802b1716 0x3edc4804015802a)) (q (w 0x3164408896f0baa 0x221c0bd8b1701c2 0xcbc76d812f0286 0x92c17983df143a) (w 0x5444780090dbe 0x267402d8007004a 0x5400480130c16 0x1bdc1ba81848027))))) (q (q (q (q (w 0xcbc00d81431202 0x1c17983df143a 0x16c012888f0057 0x4e00a80131096) (w 0x2402d807916d5 0x140c4644015800e 0x15f436e80379176 0x116c2ae848b09b6)) (q (w 0x16c3368669004a 0x540048151000e 0xe602d800716d6 0x147467780ed1649) (w 0x1c02d866d02ae 0xe201dc00902a2 0x5f401d877d03ee 0x240a8801502fe))) (q (q (w 0x943878036802b 0x1c02d866d0cd2 0x140c00b40398026 0x152401c803b912a) (w 0x16c00380130ce2 0x3c6cd80368073 0x19b40128009010a 0x152401d800700b6)) (q (w 0xf6003805b0ce2 0xdc01c82590075 0x19c40128549007a 0x1b7c12580150cda) (w 0x24009800700b6 0xe605e8258806f 0x1c02d866d1189 0xec01c8b6a8077)))) (q (q (q (w 0x543348009006e 0x1c02d86df0496 0x4009c8890026 0x28d4003401588da) (w 0x16c01288cf118a 0x34342de80f8806f 0x147478689cf0dba 0xee03f80088073)) (q (w 0xdc02d80250071 0x3c3401d80398012 0x182c00480370a3a 0xc601889b48077) (w 0x16dc01584290031 0x3e401c85f7093a 0xdc28e86dd1a1a 0xfa402d810d0012))) (q (q (w 0x1efc01d85490026 0x4c1f48549021a 0x2e200cc03b00b6 0x3bd407c403989ee) (w 0x3c3403f8019006e 0x6600480370a3a 0xc436e803901f1 0x16c2a480190262)) (q (w 0x6601d8009006e 0x24640a18f9101e9 0x287447f83c7011a 0x240ab802b07be) (w 0x10c0038a9305e6 0x5400983e90146 0xae00c805b004a 0xac00980290011))))))))) (q (q (q (q (q (q (q (q (w 0x3f43de4013919a 0x238448c81f10bea 0x233c50e8a9307be 0x1c7da815905e6) (w 0x9400c8013114e 0x1c02d8b6b00b6 0x4ec02d4013802a 0x4c45940158026)) (q (w 0x5417988070033 0x3447c840158a56 0x1e0c1fb8a1112de 0x246c1d485e107b6) (w 0xbcc003800902ae 0x1c0098a1d1166 0x541f482f30a56 0xa407d88cc8053))) (q (q (w 0x16c009801507d2 0x4c0718882802b 0x12a423c4029800e 0x15444a984a51ede) (w 0x4dc02e824d049e 0x17748178abb018e 0x9e410887a90f96 0xf241e1806d0136)) (q (w 0xdfc4748c6903ca 0x5640048157143e 0x222400382f3029a 0xae29580150052) (w 0x1b7c12582251095 0x2445e800700b6 0x353c7bc801a8063 0x246c1d483db0062)))) (q (q (q (w 0xa45c082f3029a 0x6e00a80070056 0xb7c4bb81db0579 0x1ac430e8fab0e1a) (w 0x16d42a787830c12 0xea42f083db1576 0x1c0ac891b0296 0x62014c3e90032)) (q (w 0x2bc5be402b901a 0xea43d1814b0f06 0x1c0ac891b07b6 0x233c33d88c48063) (w 0x2ec01885d5149e 0xa445e820309e6 0x246c1e0802b0012 0x6c00c814b205e))) (q (q (w 0x40098007002a 0x3d1437f40158036 0x540028013119a 0x23fc04c401b80b6) (w 0x16c014c0050026 0x6e00a88bd0036 0x6c002802b0411 0x5602d80150026)) (q (w 0x16c00a802716d5 0x62003c009000e 0x2602d88cd205a 0x2402d80070051) (w 0x82458688b2802b 0x4c0048015117a 0x1e02d8007000a 0x261e682350b9d))))) (q (q (q (q (w 0x179c780401390aa 0x14ac0b083cd046a 0x5c200ac007023e 0x41143da813d204a) (w 0x7a400a861909e2 0x13142c38d4d0026 0x1c466873f1562 0x17cc361809c8027)) (q (w 0x147408f821f0676 0x3a00ac0070b02 0x1b74786845f20b6 0x9400988ce8033) (w 0x22f4003801f1112 0x2ac400c80150e4a 0x14742c088cd0e7e 0x1b5c0244013800e))) (q (q (w 0x232c003871b04aa 0x39c009c8cd0026 0x9546dc88ce8037 0x1c4598e751196) (w 0x4e46680130036 0x364406789691fc5 0x1dc2ce846b0972 0x87c36e862d07fa)) (q (w 0x122200dc007066a 0x314204845b00f6 0x20fa014c007085a 0xa444c40138026) (w 0xae0f580128053 0xc9c070806100e5 0x22247ef833511ea 0xc60038025043e)))) (q (q (q (w 0x233401880f71179 0x5bc01580130052 0x233429c88cd00de 0x38340708c828053) (w 0xac83e80168057 0x19c1da402b80de 0x38409280751042 0x38346a4842d018a)) (q (w 0xac44c80070042 0x8601488cd0026 0x2334037907d02dd 0x141445e402b8026) (w 0x1444254031800e 0x3ba01bc03100d2 0x7ac01880370396 0x840098069119a))) (q (q (w 0x86073802b0052 0xa6003802d031d 0x116c33f80450911 0x1c36b842d018a) (w 0xc636b80288057 0x49c19e40379196 0xde01080368073 0x2262010c0211195)) (q (w 0x48c4c0403b8056 0x5945eb80e1025e 0x1b5c54f803b00d2 0x2ac003851d0cc2) (w 0xdc46680130042 0x8412f8cb8806f 0xde00388cd006e 0x35047ff83191985)))))) (q (q (q (q (q (w 0x3294315403b800e 0x644016821f085a 0x110c521403d800e 0xf444c88bd118a) (w 0xdc45980130016 0xf646680210076 0xec45e816912f5 0x10452388bc8083)) (q (w 0xdc4598013007a 0xee46680210076 0x226433f894f119d 0xb40c88996807b) (w 0xec01e800715a6 0xdc45988cd0026 0x8400588c50042 0x3c2ba8d948027))) (q (q (w 0x1604361816d093a 0xcec00a873f0043 0x27c0104037823e 0x47c19d80150e7e) (w 0x56003821f107e 0x27c003821f006d 0x544594021800e 0x9b4026817c802b)) (q (w 0x10e4149800f0046 0x5b42ec82fd0776 0xc9c4bf8323044a 0x4c384811f0676) (w 0x5201bc007043e 0x37841dc40159cea 0x10b4204803b9832 0x30cc462403d800e)))) (q (q (q (w 0xf3446f85d50842 0x232c00380130b02 0x4a020c0151166 0x644df404391fe) (w 0x1474786800f09c2 0x6600385810bf2 0x250c05c847f110d 0x220c44286710032)) (q (w 0x10c020888b0932 0x39d400380150a56 0x1c1724015907e 0x27a431d4015802a) (w 0x4c38483fd00ee 0x2e9200cc007043e 0x233c4628b2b0296 0x6443b897d0d86))) (q (q (w 0x47c10f8659064e 0x8445980270676 0xdc3b588cb000e 0x7c00a80130e12) (w 0x3d740b74019800e 0x1c00f8889002a 0x17547428e5e8043 0x35c46f2882510ae)) (q (w 0x250c0a58b890796 0x5bc01088bd0026 0x222400380150032 0x20fc4658007003e) (w 0xc8a00cd07d002b 0x22f2010c2ff0226 0xcd414a40198032 0x6600c816e806f))))) (q (q (q (q (w 0x2da201bc007006d 0x1dac2168409194a 0x192435d8899119e 0x392c04885d5089e) (w 0xbec28c8e61026a 0x26644818ef3020e 0x7bc0f28cd502c6 0x4c10f87090a56)) (q (w 0x5400c8e750282 0x4cc000897b000e 0x645e80150032 0x6629581731165) (w 0x17b43258e110a99 0x16c454284c10bea 0x94c00a404191c2 0xe600380388087))) (q (q (w 0x6c43b80411189 0x10c4598025119e 0x1c24295801908da 0x430580150026) (w 0x6e01e88988033 0x2312012c007053d 0x4c2bc8f19012e 0x111201ec007043e)) (q (w 0xdb401e88cf0386 0x350c4128205004a 0x222419a803710ae 0x640a0801b03d6) (w 0x4305821f002a 0x82000c8cb000e 0x13342264019800e 0x225c5f69045181a)))) (q (q (q (w 0x284a00bcb25002e 0x2a45b18b7f1392 0x1f411a822f0656 0x5c0348f7702c6) (w 0x1c5928aad02ce 0x30341398a0a802f 0x5a00dc6ef208a 0x49400d8e0d0c82)) (q (w 0xfc41c1838510ae 0x4c0b788b3079a 0x141442b4017800e 0x7bc0f088b3117a) (w 0x540008007002e 0x392c0488f8e802f 0x1f243b985191cc2 0x59c03487a30282))) (q (q (w 0x16a4608899900b2 0x754009814102c6 0x5e0008015002e 0x1ff43f787df01fd) (w 0x27245b188df0d3a 0x8bc054801b8dde 0x1f41958329046a 0x19c47bb81630186)) (q (w 0x2fa2010c00700d2 0x19bc7638103050a 0x960348671046a 0x29847c687e50849) (w 0x940588f39003a 0x19c411a866f1d8e 0x8400386ef00d2 0x6a00ec16f118a))))))) (q (q (q (q (q (q (w 0x1f4117832b0652 0x19c47bb81630186 0x37a00dc00700d2 0x1c83e88bd0a0a) (w 0x22cc00e86410036 0x4c295897b02de 0x6e00b8001002a 0x4cc4bd401d9cea)) (q (w 0x8600a801b002e 0x70c0878b8f02b5 0x22244678857117a 0x58c0e480e10ce2) (w 0x2b4c80088c500d2 0x144003814112f6 0x44bd80690042 0x7400a801b002e))) (q (q (w 0x5611a89ae8003 0x1a409c81d702c5 0x600088ca802f 0x6e49284ad1e31) (w 0x27c6448d33001d 0x1d9c19f401d836e 0x72010c007108a 0x414000401d800e)) (q (w 0x27c1cc8766806f 0x1cb441f833f036e 0x147401c80130e12 0xfa4000802b0dae) (w 0x20fa01ec007006e 0x4c3848021003a 0xfa401586d70072 0x76000803d006e)))) (q (q (q (w 0x34cc00781b7107d 0xac00e81490172 0x7600088b30072 0x2312010c23515a9) (w 0x28fa01bc00b002a 0x3481b831104fe 0x1d5c27486e304c6 0x2c27285050dae)) (q (w 0x1c18a907309c6 0x401b8030801b 0x18e42198d90806f 0xa43ee86bf194a) (w 0x1c2410f802d0322 0xf600380010026 0xde00e80371165 0x1f742038395008d))) (q (q (w 0x1c01686e90dd6 0x64441891f001e 0x87c018802d0322 0x227a00cc0070002) (w 0x225c2d68235150a 0xc6003800b10fe 0x40058d9d1189 0xac00b80308083)) (q (w 0x16b444240178002 0x32018c0071186 0x223c6998913048e 0x1c244a581490172) (w 0xe4015800b0026 0xc2006c0070002 0x74020800d002e 0x22cc00080370032))))) (q (q (q (q (w 0x10b433f803a801b 0x20fa00bc0070002 0x110c5e44019804e 0x647d088990296) (w 0x34000800b007a 0x66000800b118a 0x1b2c29f85870c31 0x19fc1dc84eb13b6)) (q (w 0x40098709085a 0x2b4c0f78899000e 0x4e006803d0032 0x4c44c80171179) (w 0xf4006801915a6 0x4e000800b118a 0x25ea00bc0871111 0x3400c801315a6))) (q (q (w 0x400588c5007a 0x3c04182488003 0x18840dc8280801b 0x9d415283af047a) (w 0x1882009c0070046 0x20c2f282a5047e 0x5b4009800f001a 0x166458a4013800e)) (q (w 0x400280528033 0xd4663401d9196 0x1c070811b0216 0x7400f8888804f) (w 0x8f4152401d800e 0x41f400e883e8057 0x232c0008005119e 0x229c4958932803b)))) (q (q (q (w 0x40c88031907e 0x19fc0184035800e 0x229a018c0070002 0x7cc11140378002) (w 0xe600388dd022e 0x209401c801910ad 0x6dc46783cd1ece 0x41441f82551b72)) (q (w 0x22cc0188035119a 0x1c00e8037090e 0x1d9c36989d48033 0x19fc4a8883f1216) (w 0x1c2400e860b08da 0x3a018c0070032 0x45c0f98ca10eea 0x6dc15a8039800e))) (q (q (w 0x318441289ed1166 0x20fc44c80d504aa 0x643848031020a 0x66003801d0002) (w 0xdb4017c02f064d 0x359c07085608063 0xee00381ef177a 0x25ea01ec13917ad)) (q (w 0x2314774802d0042 0x28f4540846d0016 0x445384871166 0x375c23e4021800e) (w 0x14c407083270cb2 0xb477488b30a22 0x19fc00088a7043e 0x1c242cb8015000e)))))) (q (q (q (q (q (w 0x2314236897b0042 0x8600088a70016 0x2a041e6803107e1 0x87c01681910252) (w 0x121c45986d70002 0x231400a800703de 0x445380210016 0x8401e88988063)) (q (w 0xc4444875f0252 0x121c45986d7119a 0xc60eb8001114e 0x6410f802d0075) (w 0x22642b78007003a 0x7400c80310042 0x5a016c001114e 0x64018859714a6))) (q (q (w 0x740168001114e 0x640108899007a 0x5e00c81d7003a 0x660038001005d) (w 0xcc400782f10ba1 0x3e003812f02a2 0x97a00ec007063d 0x1c1924021800e)) (q (w 0xbe003811a805b 0x2752018c0070761 0x1c310403b800e 0x10600387dc807b) (w 0x2372021c00710e9 0x1c1c74045800e 0x126003894a808f 0x952025c0070a0d)))) (q (q (q (w 0x1c08b404d800e 0x1460038244809f 0x1b0a029c0070e65 0x1c10f4055800e) (w 0x7e003801e80af 0xcd202cc0070675 0x1c0b6405b800e 0x186003826a80bb)) (q (w 0x3aa031c00702a9 0x1c03e4065800e 0x10244b0800c800f 0x19e02b805900ba) (w 0x3401e80230055 0x15c02c805d0032 0x35ec0ce83f2801b 0xfc53c4023879a))) (q (q (w 0x1adc35c82fb17ee 0x8b4199832d1e02 0x67c01182cd04da 0x14d2011c3cd0b22) (w 0x6648128d5b083e 0x8e413682cd1af6 0xae1e6822d046e 0x3c35b85d51861)) (q (w 0x8c015832d1e02 0x15c02c805d079a 0x21dc006806101ee 0x11442b80671132) (w 0x22f4465883f00b2 0x5c02b80351166 0xdc24388cd0c82 0x232c0268c84801b))))) (q (q (q (q (w 0x22cc0e588890012 0x5c00688bd107e 0x2601b8487119a 0x233c46586d30095) (w 0x2445e816f107e 0x2601b8017090e 0xa2435c82f90f2d 0xf344f183d1099a)) (q (w 0x19b4377823517da 0x3c647c0868a801b 0x1942007c0dd0906 0x398c013864b00aa) (w 0xa2400785a11c22 0x2d8c2ea869b1d1a 0x5bc37783cd11be 0x19c465889910ee))) (q (q (w 0x22f43208549091e 0x15c00f8889002e 0x375c652400f80b2 0xec35f80430082) (w 0x16402b80010322 0xc00788b28047 0x1c2401b80231196 0x20fc00b88bd0012)) (q (w 0x1400688ce801f 0x20fc00f88890002 0x20940ec83f2801b 0x7c44480392136) (w 0x16941c280d68047 0x14c0db802310ae 0x3b041e688bd190e 0x7c4448017009a)))) (q (q (q (w 0x8c5b888b28047 0x232c0268ec1079a 0x7c444800f001a 0xdc00b8009107e) (w 0x3600b88bc8013 0x2d8c1b9838304c9 0xb2007c5eb11be 0x8bc1b68257041a)) (q (w 0xf3400785eb059e 0x4c38e8018801f 0x15c02c807707fa 0x7043fc84208027) (w 0x209427f804f152e 0x17040fb80311a4a 0x341200bc01f1112 0x17dc39b849d0dda))) (q (q (w 0x26aa00cc0b30baa 0x64210801101fa 0xe041b882cf0f46 0xf3446b81cf06da) (w 0x22241e6801710ae 0x2846474019803e 0x73c097838106e2 0x117c2fd855d11ae)) (q (w 0x5c42b8019098a 0xcc0b783cd0026 0x1400680031166 0x20fc00f88890002) (w 0x231400588cb006e 0x16403140138012 0x4bc60d40178002 0x5c5b589ab001e)))))))) (q (q (q (q (w 0x17542108011005e 0x23343778a0b0512 0x22cc36e80330026 0x14001816f079a) (w 0x2c00f88cb1112 0x2400688c5107e 0x6a002c001006e 0x6b2004c3d7008e)) (q (w 0xccc35c82f9000e 0x17d452f4007865a 0x24345d68233045e 0xf7c5428ba700be) (w 0x24003400f8272 0x27247638103050a 0x94034866f062e 0x12003c2350cda))) (q (q (w 0xbc46db400983d6 0x4602d8051003a 0x39642668e8d0c99 0x3a742d28e57198e) (w 0x231443b801110ae 0x11b40ab805700ca 0x445381cb119a 0x3a008c0491196)) (q (w 0x232c4668011000e 0x22244bd80490396 0x229c00680050012 0x5444440078002) (w 0x2c0248029118a 0x5bc46788cb0da6 0x340028549000e 0x15c0c88042800f)))) (q (q (w 0x1d8c2368ad30c0a 0x2314444897b0042 0x229c00188cb0016 0x2b4c44c40098002) (w 0x1b4c3ab812919b6 0x231400483ff119e 0x22cc00188cb0016 0x1400688a7000e)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2580333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3822,(R u1 Z3 1),(R u1 Z3 1)⟩,Z821,Z1644,Z2420⟩,⟨⟨Z180,Z4068,Z180,Z180⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1851,(R u114 Z2688 114)⟩,⟨Z479,(R u121 Z1280 121),Z2048,(R u121 Z3138 121)⟩,⟨(R Z617 u108 108),Z1514,(R u101 Z2317 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3909,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z925 114),Z1730,(R Z2483 u108 108)⟩,⟨⟨(R Z297 u69 69),Z4114,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1906 37),Z2849⟩,⟨Z502,(R Z1337 u122 122),(R u121 Z2100 121),Z3204⟩,⟨(R Z695 u142 142),Z1537,Z2346,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,Z1771,Z2594⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨(R u27 Z522 27),Z1437,(R (R Z2166 u108 108) u122 122),Z3245⟩,⟨(R u15 Z743 15),Z1553,Z2371,Z3637⟩⟩,⟨⟨⟨Z156,Z4019,Z156,Z156⟩,Z1021,Z1809,Z2643⟩,⟨Z459,Z1213,(R u101 Z1995 101),Z3096⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R Z2220 u108 108),Z3306⟩,⟨Z789,Z1583,(R u15 Z2389 15),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z825 u79 79),Z1648,(R Z2434 u79 79)⟩,⟨⟨Z184,(R (R Z4075 u56 56) u120 120),Z184,Z184⟩,(R u21 Z1080 21),(R Z1868 u108 108),Z2753⟩,⟨Z486,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2058 u120 120),Z3158⟩,⟨Z650,Z1518,Z2330,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z929 114),(R u114 Z1750 114),(R Z2487 u108 108)⟩,⟨⟨Z333,Z4121,Z333,Z333⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R (R Z2853 u117 117) u120 120)⟩,⟨Z506,(R u27 Z1355 27),(R Z2112 u97 97),(R Z3209 u122 122)⟩,⟨Z710,Z1541,Z2354,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z988 u81 81) u91 91),Z1782,Z2610⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨(R u15 Z530 15),(R Z1441 u91 91),Z2170,Z3260⟩,⟨Z777,(R u27 Z1558 27),Z2375,Z3645⟩⟩,⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1029,(R Z1814 u97 97),Z2647⟩,⟨Z465,Z1222,(R u101 Z2000 101),(R (R Z3102 u108 108) u122 122)⟩,⟨Z593,(R u85 Z1490 85),(R u37 Z2278 37),(R Z3315 u120 120)⟩,⟨Z793,Z1606,Z2394,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3872,Z35,Z35⟩,Z897,Z1654,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z190,Z4103,Z190,Z190⟩,(R u85 Z1103 85),(R u37 Z1875 37),(R u114 Z2798 114)⟩,⟨Z492,Z1316,(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1524,Z2336,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u114 Z1754 114),(R u114 Z2580 114)⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,(R u21 Z1142 21),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨(R u15 Z513 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3231⟩,⟨Z719,Z1545,Z2361,Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z993,(R Z1791 u33 33),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z547,(R Z1445 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨(R u15 Z781 15),Z1562,Z2380,Z3663⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,Z1038,Z1825,Z2667⟩,⟨Z471,Z1235,Z2022,(R u57 Z3111 57)⟩,⟨Z602,Z1503,(R u37 Z2290 37),Z3319⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,Z1658,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,(R (R Z4110 u56 56) u120 120),Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1891 101),Z2823⟩,⟨Z498,Z1326,(R u57 Z2080 57),Z3188⟩,⟨Z683,Z1530,Z2342,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z956 27),(R u114 Z1758 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨(R u27 (R u15 Z518 15) 27),Z1433,Z2150,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z730 15),Z1549,Z2367,Z3604⟩⟩,⟨⟨⟨Z149,Z3958,Z149,Z149⟩,(R (R Z1013 u28 28) u148 148),Z1799,Z2636⟩,⟨(R u65 Z446 65),Z1196,(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨Z567,(R u21 Z1456 21),Z2214,Z3297⟩,⟨(R u15 Z785 15),(R u15 Z1569 15),Z2385,Z3670⟩⟩,⟨⟨⟨Z176,(R (R Z4046 u56 56) u120 120),Z176,Z176⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1844 u44 44) u164 164),Z2681⟩,⟨Z475,(R u57 (R u27 Z1248 27) 57),(R Z2035 u56 56),(R u57 Z3124 57)⟩,⟨(R Z613 u108 108),Z1510,(R u101 Z2310 101),Z3325⟩,⟨Z817,Z1638,Z2411,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z822,Z1645,Z2425⟩,⟨⟨Z181,Z4069,Z181,Z181⟩,Z1076,(R Z1865 u108 108),(R u114 Z2689 114)⟩,⟨Z480,(R (R Z1282 u81 81) u91 91),Z2050,(R u121 Z3143 121)⟩,⟨(R u15 Z619 15),Z1515,(R u101 Z2320 101),Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3911,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R (R Z1735 u33 33) u50 50),(R Z2484 u108 108)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1907 37),Z2850⟩,⟨Z503,(R Z1338 u122 122),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨Z698,Z1538,Z2347,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,Z981,Z1773,Z2598⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),Z1957,(R u121 Z2938 121)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1438,(R (R Z2167 u108 108) u122 122),Z3247⟩,⟨(R u15 Z744 15),(R u27 Z1554 27),Z2372,Z3639⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,Z1023,Z1810,Z2644⟩,⟨Z460,Z1214,(R u101 Z1996 101),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R Z2221 u108 108),Z3309⟩,⟨Z790,Z1588,Z2390,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z827 u79 79),Z1651,Z2435⟩,⟨⟨Z185,Z4076,Z185,Z185⟩,(R u21 Z1081 21),(R Z1869 u108 108),(R (R (R Z2776 u50 50) u53 53) u56 56)⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2060 u120 120),Z3168⟩,⟨Z651,Z1519,Z2332,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3917,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z930 u81 81),Z1751,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R (R Z2855 u117 117) u120 120)⟩,⟨Z507,(R u27 Z1358 27),Z2117,(R Z3210 u122 122)⟩,⟨Z712,Z1542,Z2356,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,Z1785,Z2613⟩,⟨⟨(R u1 Z421 1),(R (R Z4162 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1180,(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1442 u91 91),Z2188,Z3261⟩,⟨(R u15 Z778 15),(R u27 (R u15 Z1559 15) 27),Z2377,Z3649⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,Z1031,(R Z1817 u97 97),Z2655⟩,⟨Z466,Z1225,Z2011,(R (R Z3104 u108 108) u122 122)⟩,⟨Z594,Z1496,(R u37 Z2281 37),(R Z3316 u120 120)⟩,⟨Z794,Z1609,(R u15 Z2395 15),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,Z900,Z1655,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z191,Z4104,Z191,Z191⟩,(R u85 Z1104 85),(R u37 Z1879 37),Z2799⟩,⟨Z495,Z1317,(R u57 Z2070 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1525,Z2339,Z3495⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,(R u27 Z944 27),(R u114 Z1755 114),(R u114 Z2583 114)⟩,⟨⟨(R Z377 u136 136),(R (R Z4129 u56 56) u120 120),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1143 21),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨(R u27 Z515 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z720,Z1546,Z2362,Z3601⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,Z995,Z1796,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u37 Z1972 37),(R u121 Z3026 121)⟩,⟨(R (R Z559 u79 79) u91 91),Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u15 Z782 15),(R u15 Z1563 15),Z2381,Z3665⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,Z1039,(R (R Z1839 u44 44) u164 164),(R u114 Z2675 114)⟩,⟨Z472,(R u57 (R u27 Z1239 27) 57),Z2026,(R u57 Z3112 57)⟩,⟨Z603,Z1504,(R Z2299 u173 173),Z3321⟩,⟨Z814,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z922 114),Z1712,Z2475⟩,⟨⟨Z288,Z4111,Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z2824⟩,⟨Z499,Z1328,(R Z2086 u33 33),Z3198⟩,⟨Z684,Z1532,Z2343,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z959 u17 17),(R Z1760 u97 97),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z519 15),Z1434,Z2152,Z3239⟩,⟨(R u15 Z731 15),Z1550,Z2368,Z3613⟩⟩,⟨⟨⟨Z150,Z3959,Z150,Z150⟩,(R (R Z1014 u28 28) u148 148),Z1800,Z2639⟩,⟨(R u65 Z449 65),Z1199,(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨Z576,(R u21 Z1461 21),(R Z2217 u108 108),Z3300⟩,⟨(R u15 Z786 15),(R u27 (R u15 Z1570 15) 27),(R u15 Z2386 15),Z3689⟩⟩,⟨⟨⟨Z177,Z4048,Z177,Z177⟩,(R u85 Z1060 85),Z1845,Z2682⟩,⟨Z476,(R u57 (R u27 Z1251 27) 57),Z2042,(R Z3129 u53 53)⟩,⟨(R Z614 u108 108),Z1511,(R u101 Z2311 101),Z3327⟩,⟨Z818,Z1641,Z2413,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,Z823,Z1646,(R Z2430 u79 79)⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,(R u21 Z1077 21),(R Z1866 u108 108),Z2693⟩,⟨Z481,Z1288,Z2052,(R u121 Z3144 121)⟩,⟨(R u15 Z621 15),Z1516,Z2325,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3914 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z927 114),(R (R Z1737 u33 33) u50 50),Z2485⟩,⟨⟨Z300,Z4117,Z300,Z300⟩,Z1129,(R u37 Z1908 37),Z2851⟩,⟨Z504,(R Z1339 u122 122),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨Z700,Z1539,Z2348,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z983 u81 81) u91 91),Z1774,Z2604⟩,⟨⟨(R u1 Z414 1),(R (R Z4150 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1168 85),Z1958,(R u121 Z2939 121)⟩,⟨(R u27 Z528 27),Z1439,(R Z2168 u122 122),Z3258⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1556 15),Z2373,Z3641⟩⟩,⟨⟨⟨Z159,Z4025,Z159,Z159⟩,Z1027,Z1811,Z2645⟩,⟨Z462,Z1216,(R u101 Z1997 101),(R Z3100 u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2222,(R Z3311 u120 120)⟩,⟨Z791,(R (R Z1600 u79 79) u91 91),(R u15 Z2391 15),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3870,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1652,Z2439⟩,⟨⟨Z186,Z4077,Z186,Z186⟩,(R u21 Z1083 21),(R Z1870 u108 108),(R u114 Z2796 114)⟩,⟨Z489,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2061 u120 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,Z2333,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R u114 Z1752 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4123,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R (R Z2856 u117 117) u120 120)⟩,⟨Z510,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2135,Z3211⟩,⟨Z715,Z1543,Z2358,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R Z1787 u33 33),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z429 u137 137),(R (R Z4163 u56 56) u120 120),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1182,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨(R u27 Z532 27),(R Z1443 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u15 Z779 15),(R u27 Z1560 27),Z2378,Z3651⟩⟩,⟨⟨⟨Z163,Z4033,Z163,Z163⟩,Z1036,Z1818,Z2656⟩,⟨Z469,(R Z1230 u120 120),Z2016,Z3105⟩,⟨Z596,Z1500,(R u37 Z2284 37),Z3317⟩,⟨Z795,Z1614,(R u15 Z2398 15),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z906 u17 17) u50 50),Z1656,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,(R u85 Z1105 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2803 u117 117) u120 120)⟩,⟨Z496,Z1319,(R u57 Z2074 57),Z3186⟩,⟨Z671,Z1527,Z2340,Z3496⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u27 Z945 27),Z1756,(R u114 Z2586 114)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u21 Z1144 21),(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨Z516,Z1431,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z723,Z1547,Z2365,Z3602⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R (R Z1010 u28 28) u148 148),Z1797,Z2626⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1193,(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨(R (R Z564 u79 79) u91 91),(R u21 Z1449 21),(R (R Z2196 u59 59) u171 171),Z3294⟩,⟨(R u15 Z783 15),(R u27 (R u15 Z1565 15) 27),Z2382,Z3666⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,Z1041,(R (R Z1842 u44 44) u164 164),(R u114 Z2676 114)⟩,⟨Z473,(R u57 Z1242 57),Z2029,(R u57 Z3117 57)⟩,⟨Z605,Z1506,(R u101 Z2304 101),Z3322⟩,⟨Z815,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,Z1723,Z2477⟩,⟨⟨Z291,Z4112,Z291,Z291⟩,(R u85 Z1109 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2829 u53 53) u56 56)⟩,⟨Z500,Z1331,(R u121 Z2093 121),Z3199⟩,⟨Z687,Z1533,Z2344,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,Z1765,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z404,(R (R Z4137 u56 56) u120 120),Z404,Z404⟩,(R u85 Z1158 85),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨(R u27 Z520 27),Z1435,Z2161,Z3240⟩,⟨(R u15 Z734 15),Z1551,Z2369,Z3632⟩⟩,⟨⟨⟨Z151,Z3960,Z151,Z151⟩,(R (R Z1015 u28 28) u148 148),Z1801,Z2641⟩,⟨(R u65 Z450 65),(R Z1205 u56 56),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1462 21),(R Z2218 u108 108),Z3302⟩,⟨(R u15 Z787 15),(R u27 Z1571 27),Z2387,Z3691⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R u85 Z1062 85),Z1848,Z2683⟩,⟨Z477,(R u121 Z1268 121),Z2044,(R u121 Z3132 121)⟩,⟨(R Z615 u108 108),Z1512,(R u101 Z2313 101),Z3328⟩,⟨Z819,Z1642,Z2414,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3854,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z824 u79 79),Z1647,(R Z2432 u79 79)⟩,⟨⟨Z183,Z4072,Z183,Z183⟩,(R u21 Z1078 21),Z1867,(R Z2698 u120 120)⟩,⟨Z484,Z1305,Z2055,(R Z3155 u117 117)⟩,⟨(R Z643 u5 5),Z1517,Z2329,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z928 114),Z1749,(R Z2486 u108 108)⟩,⟨⟨Z332,(R (R Z4120 u56 56) u120 120),Z332,Z332⟩,(R u21 Z1130 21),(R u37 Z1910 37),Z2852⟩,⟨Z505,(R Z1340 u122 122),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨Z709,Z1540,Z2353,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z986 u81 81) u91 91),Z1775,Z2607⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1440,(R (R Z2169 u108 108) u122 122),Z3259⟩,⟨(R (R u15 Z749 15) u143 143),Z1557,Z2374,Z3644⟩⟩,⟨⟨⟨Z160,(R (R Z4030 u56 56) u120 120),Z160,Z160⟩,Z1028,(R Z1813 u97 97),Z2646⟩,⟨Z463,Z1219,(R u101 Z1998 101),(R (R Z3101 u108 108) u122 122)⟩,⟨Z592,(R u85 Z1487 85),Z2276,(R Z3314 u120 120)⟩,⟨Z792,(R (R Z1605 u79 79) u91 91),(R u15 Z2392 15),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3871,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z894,Z1653,Z2450⟩,⟨⟨Z187,Z4078,Z187,Z187⟩,(R u21 Z1085 21),(R u37 Z1873 37),(R u114 Z2797 114)⟩,⟨Z491,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1521,Z2335,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z941 27),Z1753,(R u114 Z2579 114)⟩,⟨⟨Z370,Z4124,Z370,Z370⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z512,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3227⟩,⟨Z718,Z1544,Z2359,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,(R Z1788 u33 33),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨Z542,(R Z1444 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u15 Z780 15),(R u15 Z1561 15),Z2379,Z3661⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,Z1037,Z1822,Z2657⟩,⟨Z470,(R Z1231 u120 120),Z2020,(R u57 Z3106 57)⟩,⟨Z597,Z1501,(R u37 Z2287 37),Z3318⟩,⟨Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z908 u17 17) u50 50),Z1657,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z285,Z4107,Z285,Z285⟩,(R u85 Z1106 85),(R u101 Z1889 101),Z2806⟩,⟨Z497,Z1325,(R u57 Z2076 57),Z3187⟩,⟨Z681,Z1529,Z2341,Z3498⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z954 27),(R u114 Z1757 114),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R Z1154 u151 151),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨(R u15 Z517 15),Z1432,Z2148,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z727 15),Z1548,Z2366,Z3603⟩⟩,⟨⟨⟨Z146,(R (R Z3957 u56 56) u120 120),Z146,Z146⟩,(R (R Z1011 u28 28) u148 148),Z1798,Z2630⟩,⟨(R u65 Z443 65),Z1194,(R Z1983 u167 167),(R u121 Z3028 121)⟩,⟨Z565,(R u21 Z1452 21),Z2211,Z3296⟩,⟨(R u15 Z784 15),(R u27 Z1566 27),Z2383,Z3668⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R u21 Z1046 21),(R (R Z1843 u44 44) u164 164),(R u114 Z2677 114)⟩,⟨Z474,(R u57 Z1245 57),(R Z2034 u56 56),(R u57 Z3118 57)⟩,⟨Z612,Z1507,(R u101 Z2307 101),Z3323⟩,⟨Z816,Z1635,Z2409,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3908,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z924 114),Z1727,(R Z2482 u108 108)⟩,⟨⟨(R Z296 u69 69),Z4113,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),Z1905,(R (R Z2830 u53 53) u56 56)⟩,⟨Z501,(R Z1336 u122 122),(R u121 Z2096 121),Z3200⟩,⟨Z690,Z1536,Z2345,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3936 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,Z1770,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R u85 Z1159 85),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨Z521,Z1436,(R (R Z2164 u108 108) u122 122),Z3242⟩,⟨(R u15 Z740 15),Z1552,Z2370,Z3635⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z1017,Z1808,Z2642⟩,⟨Z455,(R Z1206 u56 56),(R u101 Z1988 101),Z3052⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R Z2219 u108 108),Z3303⟩,⟨Z788,(R u27 (R u15 Z1572 15) 27),Z2388,Z3701⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,(R u85 Z1066 85),Z1850,(R u114 Z2687 114)⟩,⟨Z478,(R u121 Z1271 121),Z2046,(R u121 Z3137 121)⟩,⟨(R Z616 u108 108),Z1513,(R u101 Z2316 101),Z3351⟩,⟨Z820,Z1643,Z2416,Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
