import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 3288703013) (lf 14698602707) (lf 1859795)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 68725987057749) (lf 141304359002361)) (node (node (lf 47830836371475) (lf 1597542) (lf 47830836371475) (lf 47830836371475)) (lf 140200551866527) (lf 59930162520133) (lf 3309867)) (node (node (lf 35736342700049) (lf 16643981419) (lf 35736342700049) (lf 35736342700049)) (lf 1695939) (lf 132507057823917) (lf 3309923))) (node (node (node (lf 4630683653) (lf 15771828248) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 1761367) (lf 25233924200)) (node (node (lf 44531361882121) (lf 15302197348) (lf 44531361882121) (lf 44531361882121)) (lf 8120606745) (lf 121510330736797) (lf 3195139)) (node (node (lf 32437673615379) (lf 1638502) (lf 32437673615379) (lf 32437673615379)) (lf 680003) (lf 61029942616103) (lf 3178813)) (node (lf 417827) (lf 14832771277) (lf 69826438291503) (lf 3375473))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 15101239497) (lf 2072701)) (node (node (lf 1220629) (lf 12080431156) (lf 1220629) (lf 1220629)) (lf 35738222026805) (lf 69825364418639) (lf 3326223)) (node (node (lf 121508719730843) (lf 139652204838996) (lf 121508719730843) (lf 121508719730843)) (lf 125907840311429) (lf 132506789388457) (lf 3195211)) (node (lf 125906229436549) (lf 7449731087) (lf 13577312605488510992464) (lf 3539321))) (node (node (node (lf 84122371432581) (lf 117658348077086) (lf 84122371432581) (lf 84122371432581)) (lf 132503030800529) (lf 6376104027) (lf 2089087)) (node (node (lf 99516071190675) (lf 1925184) (lf 99516071190675) (lf 99516071190675)) (lf 139100906021021) (lf 9371954918371161194654) (lf 3522845)) (node (node (lf 999903581619609742) (lf 138553498501216) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027399367) (lf 1925347) (lf 3408215)) (node (lf 8560081976655523119240) (lf 12396716465226540220432) (lf 8892402629997261095088) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 11275534360) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 1744981) (lf 16980582645)) (node (node (lf 918828892453707908) (lf 16107044899) (lf 918828892453707908) (lf 918828892453707908)) (lf 1098981675319574692) (lf 68725718556749) (lf 141304358969569)) (node (node (lf 18143619768341) (lf 16107044931) (lf 18143619768341) (lf 18143619768341)) (lf 140200551768223) (lf 13134550210374361710628) (lf 3522863)) (node (node (lf 88521357631641) (lf 17046683755) (lf 88521357631641) (lf 88521357631641)) (lf 1925339) (lf 139104127590605) (lf 3506533))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 3288719375) (lf 1540278906820018198) (lf 8523849851)) (node (node (lf 7674638247921714299016) (lf 16107503728) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 1826911) (lf 3293443)) (node (node (lf 102815008792731) (lf 16644636792) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 13208364209916567371846) (lf 3408193)) (node (lf 55528357404677) (lf 13758931085) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 14295834777) (lf 1711436586065559612)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 35738221977645) (lf 105785658223678075989245982) (lf 3227927)) (node (node (lf 8117414155484147122316) (lf 14362173526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8412670172895966150788) (lf 136905372803273) (lf 3342667)) (node (lf 1324083581831888902) (lf 14027448463) (lf 13577312604388730732592) (lf 3375485))) (node (node (node (lf 110512261111941) (lf 10604077086) (lf 110512261111941) (lf 110512261111941)) (lf 3959840787) (lf 8255135771) (lf 1720444884831944766)) (node (node (lf 99516339658901) (lf 17046683712) (lf 99516339658901) (lf 99516339658901)) (lf 139100905906333) (lf 53332555735073) (lf 3522847)) (node (node (lf 35736342749213) (lf 131956697071716) (lf 35736342749213) (lf 35736342749213)) (lf 13490495625) (lf 62129722662989) (lf 3539287)) (node (lf 483375) (lf 132505178579145) (lf 1007715) (lf 86871082516496)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 1531270608053633044) (lf 16980549861)) (node (node (lf 87420906365063) (lf 12080971828) (lf 87420906365063) (lf 87420906365063)) (lf 1098981675319459988) (lf 105181121531399715726917660) (lf 141304224686305)) (node (node (lf 10805780629) (lf 16912449603) (lf 10805780629) (lf 10805780629)) (lf 35738356260897) (lf 9003074085041039229124) (lf 3277107)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 7315529805) (lf 9298226494919463764140) (lf 3457383))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 16711868629) (lf 8523833403)) (node (node (lf 1204243) (lf 12080119860) (lf 1204243) (lf 1204243)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3449251)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 55531042021381) (lf 13208364209366475784230) (lf 3178821)) (node (lf 95119098552453) (lf 5436465223) (lf 1974385) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 10603487262) (lf 13745036271623) (lf 13745036271623)) (lf 35737416605713) (lf 16711950489) (lf 141304224653501)) (node (node (lf 46730922074117) (lf 1597504) (lf 46730922074117) (lf 46730922074117)) (lf 68723839311917) (lf 140202833862863) (lf 3408153)) (node (node (lf 52228882915351) (lf 138552827412566) (lf 52228882915351) (lf 52228882915351)) (lf 12027664488512300269574) (lf 1117024664621449416) (lf 3293521)) (node (lf 11745419399) (lf 14966972559) (lf 141303419363561) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 138549069316126) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 1810525) (lf 141304358887615)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3211559)) (node (node (lf 35736342749201) (lf 876646) (lf 35736342749201) (lf 35736342749201)) (lf 647245) (lf 68726792429645) (lf 3318163)) (node (lf 1433773) (lf 132506252353681) (lf 679987) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 14832804037) (lf 16443547829)) (node (node (lf 927837190414786694) (lf 1638568) (lf 927837190414786694) (lf 927837190414786694)) (lf 1556646) (lf 139103053766813) (lf 1157564758855909600)) (node (node (lf 1269787) (lf 14228717652) (lf 1269787) (lf 1269787)) (lf 11806208975238779502624) (lf 9003074083391570215076) (lf 3506485)) (node (lf 1008894837821505688) (lf 5167947789) (lf 62129856897071) (lf 3211631))) (node (node (node (lf 1006706695) (lf 13423050780) (lf 1006706695) (lf 1006706695)) (lf 11879702695) (lf 15101255833) (lf 16980598971)) (node (node (lf 3422740499) (lf 116560312827956) (lf 3422740499) (lf 3422740499)) (lf 12819325083) (lf 53332689936415) (lf 3178761)) (node (node (lf 33537319477269) (lf 15772319828) (lf 33537319477269) (lf 33537319477269)) (lf 112713432342661) (lf 66528037642343) (lf 3211591)) (node (lf 125905424130181) (lf 6375989319) (lf 62129722695761) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 10603749406) (lf 110510650499207) (lf 110510650499207)) (lf 97318524493969) (lf 1117015867253227672) (lf 9445872513900345000124)) (node (node (lf 46732801187861) (lf 15033172032) (lf 46732801187861) (lf 46732801187861)) (lf 68723570745373) (lf 140202699612319) (lf 3293467)) (node (node (lf 86441664369572614550765582) (lf 15033262176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 927851487757353094) (lf 876643) (lf 3473749)) (node (lf 128104447402149) (lf 62128917192783) (lf 132507057660081) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 524323) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 68725718605909) (lf 1153061709118554302)) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 69823216705567) (lf 6913040483) (lf 3162411)) (node (node (lf 53328528777241) (lf 16912449638) (lf 53328528777241) (lf 53328528777241)) (lf 1695949) (lf 110016824881924623630434348) (lf 3473761)) (node (lf 1925295) (lf 5704933395) (lf 2007251) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 7315267629) (lf 14430134419) (lf 1859763)) (node (node (lf 95118293049477) (lf 15033172003) (lf 95118293049477) (lf 95118293049477)) (lf 11363464594523139899412) (lf 53332555767837) (lf 141304359002353)) (node (node (lf 47830836371463) (lf 1925187) (lf 47830836371463) (lf 47830836371463)) (lf 12819226783) (lf 59930430971973) (lf 3326251)) (node (node (lf 53328528744465) (lf 16644923512) (lf 53328528744465) (lf 53328528744465)) (lf 1794255) (lf 139104396091597) (lf 3391845))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 52232641372183) (lf 17249018089)) (node (node (lf 44533509398541) (lf 1376358) (lf 44533509398541) (lf 44533509398541)) (lf 8120705049) (lf 139103053717661) (lf 3227907)) (node (node (lf 10404369013426366930962) (lf 1638507) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 811075) (lf 57731273252903) (lf 3309887)) (node (lf 811043) (lf 15906513101) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 11208302727) (lf 10469818396) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 16711950549) (lf 68727732019293)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311931) (lf 52232641437727) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125908377182341) (lf 136904835899593) (lf 3244363)) (node (lf 1026915284316102788) (lf 100949364644900102929432590) (lf 13577312605488510992432) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 123155906297886) (lf 110510650499205) (lf 110510650499205)) (lf 1080961229026328744) (lf 6376087635) (lf 69827243663423)) (node (node (lf 99516339626131) (lf 16107044928) (lf 99516339626131) (lf 99516339626131)) (lf 103915996946589) (lf 9371954918370892693662) (lf 3359007)) (node (node (lf 999903581552459918) (lf 139653010145376) (lf 999903581552459918) (lf 999903581552459918)) (lf 15638012103) (lf 2056427) (lf 3424599)) (node (lf 1044928033423917192) (lf 132505178595529) (lf 9445818464107209818288) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 51132995510293) (lf 16712114405)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 1098981675319574676) (lf 51132995575837) (lf 141304358904033)) (node (node (lf 1677910037) (lf 16107724912) (lf 1677910037) (lf 1677910037)) (lf 1144019321196232862) (lf 130307766132901) (lf 3211569)) (node (node (lf 88521357631633) (lf 17047576702) (lf 88521357631633) (lf 88521357631633)) (lf 1053962173398220994) (lf 139104127590573) (lf 3359079))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1540282755446259734) (lf 8389615707)) (node (node (lf 7674638256168252850316) (lf 16644374648) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124083) (lf 53332690034775) (lf 3326211)) (node (node (lf 120407194837147) (lf 16913072252) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 13208364209916567371814) (lf 3506497)) (node (lf 10773132750418740527108) (lf 15906611405) (lf 132507191861423) (lf 3359091))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 16711852185) (lf 14020088513050138345532)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 35738221977629) (lf 140202833862875) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 15772336214) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630279) (lf 136905372803241) (lf 3440975)) (node (lf 11745435815) (lf 14966972615) (lf 132507192107241) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 15771877406) (lf 92919001391241) (lf 92919001391241)) (lf 11289668610479358230546) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 117108525703317) (lf 1638467) (lf 117108525703317) (lf 117108525703317)) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3227941)) (node (node (lf 53328528793629) (lf 136354743648356) (lf 53328528793629) (lf 53328528793629)) (lf 15638077641) (lf 62129722662957) (lf 3178845)) (node (lf 876591) (lf 132505178579089) (lf 1007699) (lf 11275468816)))) (node (node (node (node (lf 106662426886276) (lf 13423018008) (lf 106662426886276) (lf 106662426886276)) (lf 12685025453) (lf 12544200348022960848916) (lf 16980549845)) (node (node (lf 113809185431687) (lf 1376320) (lf 113809185431687) (lf 113809185431687)) (lf 12752142502) (lf 105181121517887267174711324) (lf 141303956250849)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (lf 4362592305) (lf 9003074085041039229092) (lf 3309875)) (node (node (lf 123705863954577) (lf 138555109113976) (lf 123705863954577) (lf 123705863954577)) (lf 5436448781) (lf 1957999) (lf 3506535))) (node (node (node (lf 13221798021) (lf 10469507100) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 14430150809) (lf 114248139091603012690067514)) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 69825498701911) (lf 3514795)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 11953868503918561476612) (lf 1908841) (lf 3227973)) (node (lf 125905692598437) (lf 6376005711) (lf 62129856946257) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 11275583518) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446957) (lf 16711753881) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 1638464) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311901) (lf 123710025097375) (lf 3522841)) (node (node (lf 52231030431771) (lf 139652339056726) (lf 52231030431771) (lf 52231030431771)) (lf 12027736546106338197510) (lf 1925227) (lf 3375445)) (node (lf 95668787273862) (lf 16040714383) (lf 141303419347177) (lf 3506557))) (node (node (node (lf 7379382255801213173892) (lf 139648580960286) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532083) (lf 53332555817045) (lf 141304358756543)) (node (node (lf 117110136348821) (lf 14362001475) (lf 117110136348821) (lf 117110136348821)) (lf 35738356146207) (lf 1585320401457250336) (lf 3227943)) (node (node (lf 53328528793617) (lf 1925222) (lf 53328528793617) (lf 53328528793617)) (lf 745551) (lf 68726792429613) (lf 3375457)) (node (lf 1532077) (lf 1728595) (lf 1666398938913718322) (lf 13422952464)))) (node (node (node (node (lf 1409392645) (lf 125354526933016) (lf 1409392645) (lf 1409392645)) (lf 15906218149) (lf 14832803989) (lf 16443416757)) (node (node (lf 927837191354310790) (lf 14228455508) (lf 927837191354310790) (lf 927837191354310790)) (lf 12752142502) (lf 139103322218701) (lf 1157563659344281824)) (node (node (lf 17044376608787) (lf 14362935382) (lf 17044376608787) (lf 17044376608787)) (lf 1597507) (lf 9003074085041038983332) (lf 3522869)) (node (lf 1008894837821505680) (lf 7315628109) (lf 69826572574799) (lf 3285391))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 16711868617) (lf 17114816731)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 16845889723) (lf 69825498701855) (lf 3244301)) (node (node (lf 51129505521685) (lf 131955623329876) (lf 51129505521685) (lf 51129505521685)) (lf 125908377215173) (lf 66528037642341) (lf 3227975)) (node (lf 99517413499013) (lf 7449731143) (lf 62129722695729) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849705) (lf 1117010369560772760) (lf 9445872513899808129212)) (node (node (lf 46732801122309) (lf 15301640256) (lf 46732801122309) (lf 46732801122309)) (lf 95507501207548606221221916) (lf 140202699579599) (lf 3326235)) (node (node (lf 122608365592731) (lf 15772418144) (lf 122608365592731) (lf 122608365592731)) (lf 963880284776317062) (lf 1007723) (lf 3490133)) (node (lf 128104984289447) (lf 53331750412305) (lf 141303419117745) (lf 3408255))) (node (node (node (lf 9887797121270329483268) (lf 1597475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834773) (lf 51133398294557) (lf 1153061709118423230)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 11732417495893935505438) (lf 106993846205060452603936802) (lf 3195179)) (node (node (lf 35736342732817) (lf 17046683750) (lf 35736342732817) (lf 35736342732817)) (lf 1679555) (lf 110016824868412175078228012) (lf 3490145)) (node (lf 1925307) (lf 6107619411) (lf 2007219) (lf 9664512016))))) (node (node (node (node (node (lf 155655) (lf 86871619387416) (lf 155655) (lf 155655)) (lf 4094009381) (lf 14698569875) (lf 1728691)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996881045) (lf 68725987057741) (lf 141304359002337)) (node (node (lf 10256524826167014998022) (lf 1597547) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 17114325167) (lf 13134568226422340206660) (lf 3522861)) (node (node (lf 53330676293657) (lf 16912449643) (lf 53330676293657) (lf 53330676293657)) (lf 1925327) (lf 139104396091565) (lf 3424613))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 1540282755446358086) (lf 140754200461544)) (node (node (lf 6493974569610265067656) (lf 1376363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 171531867521076) (lf 139103053652125) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 1925320) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1614019) (lf 61029808365639) (lf 3350935)) (node (lf 1351717) (lf 14832738501) (lf 110621361578709332567638062) (lf 3441009))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 15101239449) (lf 1711436586065690716)) (node (node (lf 29139004465171) (lf 15772057652) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860085) (lf 69825364418591) (lf 3326229)) (node (node (lf 8117414157133615939732) (lf 125358687682646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7822338331541218279556) (lf 136904835899561) (lf 3260747)) (node (lf 1026919682631049348) (lf 14027448519) (lf 13577312605488510795824) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 125354929586206) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 8255168603) (lf 1720444884832075870)) (node (node (lf 117110136283283) (lf 16643981376) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 1843297) (lf 3408159)) (node (node (lf 1318945) (lf 15301656676) (lf 1318945) (lf 1318945)) (lf 114912455598217) (lf 1941613) (lf 3473751)) (node (lf 1044931881915957384) (lf 114912858284177) (lf 9445818464106941382832) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 10201071640) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 1531274456545771588) (lf 16712114389)) (node (node (lf 9961593097067841052678) (lf 16912449571) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1098977826827436180) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 2214797335) (lf 16643981379) (lf 2214797335) (lf 2214797335)) (lf 4362592317) (lf 130307497435301) (lf 3309873)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 5436448837) (lf 8855504637150434525356) (lf 3408231))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 122060220809414) (lf 8389615675)) (node (node (lf 7674638256168252850312) (lf 16912810108) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341811) (lf 69825498701915) (lf 3350935)) (node (node (lf 102814874558611) (lf 17047289982) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 13208337187768711561254) (lf 3522881)) (node (lf 10773348923200854310916) (lf 14832738445) (lf 1080995317913600174) (lf 3391859))) (node (node (node (lf 891803995215036551) (lf 138548935098396) (lf 891803995215036551) (lf 891803995215036551)) (lf 35737416622097) (lf 16711950537) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311925) (lf 123710025195679) (lf 3326231)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (lf 56630687948871) (lf 132506789159081) (lf 3178833)) (node (lf 96218610196615) (lf 13893165199) (lf 141303419363565) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 131951999451166) (lf 110511187435657) (lf 110511187435657)) (lf 1482931) (lf 14967070931) (lf 14093884496544365527102)) (node (node (lf 99516071190661) (lf 1638595) (lf 99516071190661) (lf 99516071190661)) (lf 1564735) (lf 12986944728738600452128) (lf 3309861)) (node (node (lf 35736342749209) (lf 138553766936676) (lf 35736342749209) (lf 35736342749209)) (lf 14027399305) (lf 68727060930637) (lf 3277149)) (node (lf 876603) (lf 132506252353737) (lf 1007667) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 1531274456545656852) (lf 16980549813)) (node (node (lf 113811198713999) (lf 1376323) (lf 113811198713999) (lf 113811198713999)) (lf 1556658) (lf 139103322218715) (lf 1157564759124410592)) (node (node (lf 10805780617) (lf 17046683715) (lf 10805780617) (lf 10805780617)) (lf 4362592289) (lf 8707908163813707907236) (lf 3391797)) (node (node (lf 88521223381137) (lf 139654620758136) (lf 88521223381137) (lf 88521223381137)) (lf 6241755205) (lf 69826572574823) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468943) (lf 15101255881) (lf 17114833147)) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (lf 12685107355) (lf 53332690001951) (lf 3547567)) (node (node (lf 1286173) (lf 14227914836) (lf 1286173) (lf 1286173)) (lf 11953940561512599404548) (lf 62129454243941) (lf 3293509)) (node (lf 99517145063557) (lf 7449747535) (lf 62129856913489) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 98966650126366) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 1117015867253227720) (lf 9445872513900345131228)) (node (node (lf 29139004465157) (lf 14227767360) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810925) (lf 140202833862815) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 125359358771296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 118211393167559) (lf 893035) (lf 3391829)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 141303419347153) (lf 3539325))) (node (node (node (lf 1155085) (lf 1376291) (lf 1155085) (lf 1155085)) (lf 1466515) (lf 68725987057755) (lf 140204578693311)) (node (node (lf 117110136283269) (lf 14362894422) (lf 117110136283269) (lf 117110136283269)) (lf 69823350956079) (lf 1585320401323032608) (lf 3309863)) (node (node (lf 53330676293663) (lf 16107044966) (lf 53330676293663) (lf 53330676293663)) (lf 745539) (lf 110016824881924623630630988) (lf 3408225)) (node (lf 1925293) (lf 5839167571) (lf 2056437) (lf 116557896908816)))) (node (node (node (node (lf 2483134469) (lf 10201382936) (lf 2483134469) (lf 2483134469)) (lf 12684992653) (lf 14295802005) (lf 9298276040562678857908)) (node (node (lf 26939175854089) (lf 14362673238) (lf 26939175854089) (lf 26939175854089)) (lf 4362510361) (lf 123709890863261) (lf 3162371)) (node (node (lf 32437673631771) (lf 15034024032) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 57731273482311) (lf 3227961)) (node (lf 303139) (lf 7315496973) (lf 69826572574767) (lf 3309935))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 14430052505) (lf 17114816699)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029082) (lf 69825364451415) (lf 3326221)) (node (node (lf 85837127663781805736280084) (lf 136353669906516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 117111478853765) (lf 136905372803301) (lf 3293511)) (node (lf 125906229502117) (lf 5302181903) (lf 62129722499121) (lf 3473785))) (node (node (node (lf 110511187370119) (lf 13423067166) (lf 110511187370119) (lf 110511187370119)) (lf 97318390276241) (lf 1117015867253129368) (lf 9335178535360133824700)) (node (node (lf 83417800140907063963435012) (lf 835648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399665309) (lf 140202699514015) (lf 3391773)) (node (node (lf 999887088878043278) (lf 131956428636256) (lf 999887088878043278) (lf 999887088878043278)) (lf 963883583311200390) (lf 1941739) (lf 3539285)) (node (lf 792726454291169416) (lf 62128917192781) (lf 9445818464107210014928) (lf 3441023))) (node (node (node (lf 86321394720901) (lf 1638435) (lf 86321394720901) (lf 86321394720901)) (lf 4094074901) (lf 68725718605853) (lf 1153061708313116862)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 128658163130562) (lf 3244331)) (node (node (lf 53328528777233) (lf 16107044971) (lf 53328528777233) (lf 53328528777233)) (lf 1794253) (lf 139104396091621) (lf 3514795)) (node (lf 128655344124076) (lf 5839151123) (lf 2056419) (lf 9664552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200834072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 8043744303020015894674) (lf 1126034062429536434)) (node (node (lf 918828892453732493) (lf 1925155) (lf 918828892453732493) (lf 918828892453732493)) (lf 846776247694688404) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 1253401) (lf 1925315) (lf 1253401) (lf 1253401)) (lf 17114325151) (lf 13134568226422340206628) (lf 3457327)) (node (node (lf 53330676293649) (lf 16913358972) (lf 53330676293649) (lf 53330676293649)) (lf 1794243) (lf 132507057627309) (lf 3457381))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 1540282755446358038) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 1925288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1531963) (lf 8265136760400524181660) (lf 3260675)) (node (node (lf 87421711769747) (lf 16107765872) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 61029808136231) (lf 3375425)) (node (lf 55528894341157) (lf 15906480325) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 11208351879) (lf 15771861020) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 16711852233) (lf 1711436586065690684)) (node (node (lf 46731190509587) (lf 131953475846196) (lf 46731190509587) (lf 46731190509587)) (lf 68723570860061) (lf 105785658228184424664121374) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 14362132566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8412634141899923931268) (lf 128108474212521) (lf 3293515)) (node (lf 1368103) (lf 16040730831) (lf 13577312605488242360368) (lf 3309947))) (node (node (node (lf 110511187370117) (lf 10604036126) (lf 110511187370117) (lf 110511187370117)) (lf 3959857203) (lf 6376087579) (lf 1720444884832075838)) (node (node (lf 86321931657349) (lf 16912449600) (lf 86321931657349) (lf 86321931657349)) (lf 139100905971869) (lf 53332690051153) (lf 3440927)) (node (node (lf 18144022470673) (lf 15772450916) (lf 18144022470673) (lf 18144022470673)) (lf 15638012101) (lf 68727060930661) (lf 3490135)) (node (lf 1044931881915941000) (lf 132506252353743) (lf 9445818463007429755056) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 10201096216) (lf 1597575) (lf 1597575)) (lf 90673421238059478307602444) (lf 1531274456545771540) (lf 16712114357)) (node (node (lf 9961593105863934074886) (lf 17046683683) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 9002857884217955877012) (lf 68725718491165) (lf 141304224751841)) (node (node (lf 10330320810210796666888) (lf 16644595832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738356260913) (lf 134705543946405) (lf 3227955)) (node (node (lf 88521357598865) (lf 138554572243056) (lf 88521357598865) (lf 88521357598865)) (lf 6241787981) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 11074183301) (lf 11275567132) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 14430150857) (lf 8523833435)) (node (node (lf 7674638256168252833928) (lf 17047027838) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254873627) (lf 53332690034719) (lf 3416479)) (node (node (lf 102815008776339) (lf 117661971955796) (lf 102815008776339) (lf 102815008776339)) (lf 55531042086981) (lf 13208364209916567142438) (lf 3547567)) (node (lf 99517413531813) (lf 15906480269) (lf 1144045712696787118) (lf 3424627))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 15101141145) (lf 141304224768237)) (node (node (lf 46731190542357) (lf 548928) (lf 46731190542357) (lf 46731190542357)) (lf 35738221912093) (lf 140202833862871) (lf 3375385)) (node (node (lf 34636831121431) (lf 136353804124246) (lf 34636831121431) (lf 34636831121431)) (lf 56630687883271) (lf 136904835670185) (lf 3211601)) (node (lf 11342766215) (lf 16040845519) (lf 132507192107217) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 136350046027806) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 14967070875) (lf 141304358985919)) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (lf 35738356244511) (lf 1585320401457348640) (lf 3326245)) (node (node (lf 53328528793625) (lf 139653278580836) (lf 53328528793625) (lf 53328528793625)) (lf 8560226109437932765320) (lf 68727060930605) (lf 3211615)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 811091) (lf 9664200720)))) (node (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (lf 12684992677) (lf 14295916693) (lf 16443547861)) (node (node (lf 113810124955783) (lf 1597608) (lf 113810124955783) (lf 113810124955783)) (lf 1458342) (lf 121510733455517) (lf 1157564759124345056)) (node (node (lf 87971199090824) (lf 17047249022) (lf 87971199090824) (lf 87971199090824)) (lf 4362575921) (lf 9003056068993060733092) (lf 3424565)) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (lf 7315497029) (lf 62129856897103) (lf 3309933))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 91277957943850287122137102) (lf 16711950551) (lf 16980599003)) (node (node (lf 1812127763) (lf 13423247412) (lf 1812127763) (lf 1812127763)) (lf 16845873339) (lf 69825498701903) (lf 3383707)) (node (node (lf 51129237069845) (lf 14227955796) (lf 51129237069845) (lf 51129237069845)) (lf 125907840344261) (lf 66527500755045) (lf 3342661)) (node (lf 125906229469349) (lf 5436465167) (lf 62129856716849) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 10603724830) (lf 92918464454791) (lf 92918464454791)) (lf 11216124826914795126800) (lf 1008923978503880856) (lf 9445872513900345131196)) (node (node (lf 46731190509573) (lf 14362001472) (lf 46731190509573) (lf 46731190509573)) (lf 68723570810909) (lf 140202699612375) (lf 3277083)) (node (node (lf 86441664369572614550798350) (lf 15033221216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 963883583378350274) (lf 909419) (lf 3424597)) (node (lf 92919941079177) (lf 1712209) (lf 141303419347121) (lf 3359103))) (node (node (node (lf 15944059559941) (lf 12080021539) (lf 15944059559941) (lf 15944059559941)) (lf 12550824083) (lf 53332555816989) (lf 1153061709118554334)) (node (node (lf 7822122132367603810436) (lf 15033172035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823350956063) (lf 9445746397716005126304) (lf 3326247)) (node (node (lf 35736342732825) (lf 16643981414) (lf 35736342732825) (lf 35736342732825)) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 3440993)) (node (lf 1532079) (lf 6107603027) (lf 2007267) (lf 117657408552976)))) (node (node (node (node (lf 2483200005) (lf 10201423896) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 9003002017000365523092) (lf 2039929)) (node (node (lf 44533509398543) (lf 15033761888) (lf 44533509398543) (lf 44533509398543)) (lf 8120705077) (lf 139103322218653) (lf 3187075)) (node (node (lf 50029859676187) (lf 15302459492) (lf 50029859676187) (lf 50029859676187)) (lf 581699) (lf 61029942616135) (lf 3391803)) (node (lf 319523) (lf 14027432133) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 16711868569) (lf 9372081034554964132026)) (node (node (lf 945853788618653843) (lf 125356405981236) (lf 945853788618653843) (lf 945853788618653843)) (lf 1548349) (lf 52232909938719) (lf 3244303)) (node (node (lf 85837127663781805736230924) (lf 138552693194836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 125907571875973) (lf 132506789388489) (lf 3162443)) (node (lf 125905692565637) (lf 7449862223) (lf 62129454063665) (lf 3506553))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 1794139) (lf 9445872510601273245884)) (node (node (lf 86321931657363) (lf 876608) (lf 86321931657363) (lf 86321931657363)) (lf 139100906021045) (lf 8265145767599913156766) (lf 3440925)) (node (node (lf 999903581619609754) (lf 136354475212896) (lf 999903581619609754) (lf 999903581619609754)) (lf 13490512069) (lf 1958123) (lf 3359063)) (node (lf 1044931881915957412) (lf 62128917192721) (lf 9445818464107210014896) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 3557072917) (lf 53332555767885) (lf 1148555359906676926)) (node (node (lf 47830433718279) (lf 835651) (lf 47830433718279) (lf 47830433718279)) (lf 17114325179) (lf 1876069) (lf 3260715)) (node (node (lf 53330676293661) (lf 16108052592) (lf 53330676293661) (lf 53330676293661)) (lf 1925325) (lf 132507057823949) (lf 3539297)) (node (lf 1417261) (lf 14295916691) (lf 2056371) (lf 15771762704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092319c55b0c65 0xa424ccc34d0962 0xb8c143c2870bf6 0xa520ddc0f10376) (w 0x6d4143429184da 0x18a4334499b81e2 0x267e1fa8426933b 0x268632285eb0819)) (q (w 0x1e0a4d1c5eb0cd1 0x17d432d49a58f9a 0x1f643af465b8cbe 0x269e3e687ca8cbf) (w 0x13bc32289a98eea 0x26b62b884851357 0x5261d483a50291 0x19e41d2c2430535))) (q (q (w 0xba40fe89af860a 0x146a4d8c65b05c2 0x26228ac5150bee 0x165433340998492) (w 0x22404980a88a37 0xfd420740938716 0x26d63ec87d69367 0x26e633489b78f92)) (q (w 0x26ee31484c50c92 0x19143d1c9a70f45 0x9cc09949bd8b82 0x18544c949bf84ea) (w 0x1a3c46c49c18c1e 0x14a24e2c8e71387 0x111c45c49c789f2 0x272e46489c9916e)))) (q (q (q (w 0x273622584531231 0x273449484491279 0x204c2238814939f 0x24724e8c9cf104a) (w 0x24a24e9c45308a2 0x275e4af89d5889e 0x113440c49d393a6 0x27664e988251026)) (q (w 0x1ed236ec7cd0db9 0x1d4a4edc7d70fb2 0x277e3af89dd8fb2 0x1eae35b87ab0be5) (w 0x1a0447349e18ea6 0x1f143a049e391d2 0x279e31a865893cb 0x1f5c4f4c7d90ee5))) (q (q (w 0x19624f6c4f313d7 0x27be342863505ca 0x27c648e84491261 0x27c422784451231) (w 0x1acc3bd84f293e3 0x113c48d49f38e56 0x27de2f7842493eb 0x1d924fcc9e311c9)) (q (w 0xa624fdc7910f52 0xc1c14a49fd860e 0x28063e6875493ff 0x151446d4a038eea) (w 0x236a502c89311ca 0x281e44988d30a8e 0x2826469844911a9 0x2014505c9ff1051))))) (q (q (q (q (w 0x27a64f4875e941b 0x1d54357877509e9 0x28464f48424941f 0xc623bdc77d0ef5) (w 0xabc09249f393e6 0x27fc474446988d2 0x285631486649427 0x1d5a50bc7d30c91)) (q (w 0x104c36f8a198f76 0x27b433446df827e 0x234c22788d89437 0x24b42278962943b) (w 0x21742278862943f 0x288e31486669443 0x7f2512c6350cad 0x289e0d781b712ce))) (q (q (w 0x279a514c7d90e4d 0x14dc4aa4a2b8d0a 0x28be3638104945b 0x28c641880ef1075) (w 0x28ce45b84531191 0x197251ac18902b9 0x113c41f4a37875e 0x3bc45b4a399072)) (q (w 0x1f643d04a3b9232 0x232a51fc78b147b 0x196a520c60f0c12 0x1dc43a34a438afa) (w 0x29160f783770e02 0x22da523c1cf052d 0xa2a524c9290c1e 0x29360728a4b84e2)))) (q (q (q (w 0xa52527c1af050d 0x1ab43814a5185da 0x73c14c470383de 0x29560e7804c94a7) (w 0x295e17386150cb1 0x1b2252cc63903f9 0x3ac45c46c98f66 0x19aa518ca3101d2)) (q (w 0x17ec14b4a5b8b2a 0x297e136828a94bb 0x7f2366c6ad0d99 0x1f3438a4a618422) (w 0x243e48780128e2b 0x298e25285830cb5 0x299621e8453129d 0x2994494843f1235))) (q (q (w 0x1e1c3d4875894cb 0x29a6284841114cf 0x29ae411853b1035 0xa62536c2e70515) (w 0xbfc0fe4a6f8396 0x28a651487d694e3 0x1892539c77d0eb5 0x65c46c4a758d02)) (q (w 0x65c0c4886294ef 0x29ee3dd87b894f3 0x1e2a53eca010f6d 0x18bc334478b8fb2) (w 0x2a06302829694ff 0x1f5a380c70103dd 0x2a0e3338a3d947a 0x26c64d885fb0ca9)))))) (q (q (q (q (q (w 0x19aa542ca7d0c41 0x97c0f34a878a3e 0x2a2e12f85e69513 0x17d433d4a8d8b0a) (w 0x216e42d8012951f 0x15340f3821b0bbd 0x9b430a8a6c9523 0x2a4e3dd87ce94db)) (q (w 0x191a54ac5670c99 0xe9c2c74a97936e 0x2a6e19d85169533 0x1d8a54ec1751009) (w 0x2a863ee8a9f8f76 0x18d433b4aa3884a 0x2a9e3d986a2954b 0x163a554c0070dfa))) (q (q (w 0x2aae28885170436 0x163c10a821b03cd 0xb7c17281fc955b 0x1c5538742955f) (w 0x62c4df4aa786ee 0x26fe14a816102c6 0x13d4558c9a90c91 0x2ad63d987429567)) (q (w 0xa3255bc5e90a0d 0x12cc2124ab984da 0x2af6501840c9577 0xb8617082e903f9) (w 0x286a55fc9eb0cd1 0x1aaa50dc2f70976 0x9c405f46ab8d5a 0x8542eb8a988d5b)))) (q (q (q (w 0x6dc28981e70a2e 0x2b0631d86069533 0x1e0c20685ef0a09 0x7f23c1c6af0eaa) (w 0xa3414582fd042e 0x13aa561c26d0522 0x1f22562c7e10ef6 0x1df43b34ac78cbe)) (q (w 0x1df60718a4a8ecf 0x7f2525c0e314d9 0x3c45364ac984e6 0x1924188899c9597) (w 0x1dcc3e487dd09de 0x1d7c3b186b70d62 0x120431483f5084a 0x1ade31486448623))) (q (q (w 0x103a3afc6370c0d 0x18923b1c48301b2 0x18a43244acd8c1e 0x26a64d484f4959f) (w 0x13ba568c6090c49 0x280c2774a119422 0x2ac655884ee95a7 0x7f256ac9e909dd)) (q (w 0x1ad43694ad78c7a 0x2b661ef84f28da7 0x1f3a56dc0cf1061 0x17ac2074add9432) (w 0x1f3c3ad8adf8c92 0x1c5c38c86b10d66 0x1a9435180068e2f 0x1ac43ab840e8d47))))) (q (q (q (q (w 0x1ac630585108d4b 0xfd420789df1575 0x2b861eb85dc8eaf 0x1642571c60b0c49) (w 0x16462ef85e50746 0x2b9648f8567124d 0x1912573c5650bc1 0x9b41444ae9872e)) (q (w 0x2bb615d860695d7 0x7ba35ac6b50e35 0x6f4575471b9552 0x2bbe14e88d29553) (w 0x103a37ec6fd03dd 0x2bce3228af195ba 0xdda57ac5e90a09 0xb740fe47438e86))) (q (q (w 0x23844198af785c6 0x2bee2f5864895f3 0x1abc3aa87cb081a 0x1e9e3d487a68d5f) (w 0x13d42e487cb8ef2 0x25b4340896e95fb 0x1a04343898e95ff 0x2c0e06788389603)) (q (w 0xa2a582c02f0515 0x1a343124b07842e 0x2c2e01281e69613 0x144a56dc0d315b5) (w 0x5e44194b0d8b16 0x17b43344b0f830a 0x1b4650086d09623 0x1a7634f869d000d)))) (q (q (q (w 0xc4234fc48309dd 0xbb414843118966 0x2b5e2b18ad69627 0x2aea368c6d1081d) (w 0x19e256ac4b315aa 0xfd455d4b158c6a 0xd0e1a18516962f 0x2b02359c6b30fa5)) (q (w 0xc1c33f4ac1880a 0x2c6e2fd82949633 0x27a621589e909e5 0x2c7644e84b3115d) (w 0x2c7e1ff82750c0d 0x1d5a590c127017d 0xc2a591c0d90906 0x2b2592c127025a))) (q (q (w 0x283c3b14b2780d6 0x1912507c3f50906 0x5d45084b298ace 0x27943b74b2b896a) (w 0x215a264c4c906ee 0x1f4c59449e5860e 0x2cbe10b82ea965b 0x170a593c261164d)) (q (w 0x181a598c665147a 0xbdc3344b338806 0x2b743244b35898a 0x2ce6120809a966f) (w 0x19b2541ca830b85 0x26ca336c5290bd2 0x10a259dc0cf091a 0x16543324b3d8216))))))) (q (q (q (q (q (q (w 0x2d06246840e967f 0x2d0e08e811f1489 0x1f7251eca3d0b8d 0x7cc1854b458f76) (w 0x2a4c3c24b4783e2 0x2c165828aea9693 0x277c2074b4b84da 0x1b4c08749df933e)) (q (w 0x1b46368810e969b 0x19225a7ca1310ad 0x2d462468af195e2 0x27ec2144b538c52) (w 0x3f45a7452f8a5e 0x2d560678b52969f 0xa5a5abc7cd0f19 0x6941434b598096))) (q (q (w 0x167c2d08a4496b7 0x170c3dd87a496bb 0x71c29547a58f1e 0x1e963d2852a96bf) (w 0x192a5b0c5e90a51 0x1e125b1c41315ba 0x299c28247858f76 0x2d9608f813c94cf)) (q (w 0x1f5a5a2cb450f1d 0x1ea43c847d793ba 0x1d565ab87548f23 0xa5a4eec5670c8d) (w 0x1ea43c34b57838e 0xa2c1598b2e8f0f 0x17fc1454b2f851a 0x11c4060865916cf)))) (q (q (q (w 0x1ee25b4c40d0822 0x1ee631086491526 0x197c3da4a938c52 0x276e4ed862096d7) (w 0x2dae3108b6b084d 0x4a415e4b6d87ea 0x2dc6550899e96df 0x103a5b9c9db1339)) (q (w 0x195a53ec62114fa 0x165449a4b758afa 0x13145b94b779276 0x298611d8a6096f3) (w 0xa225bdcadd0c89 0xa325bec5f70c06 0x17925bfc5f70c06 0x1a5c0c53f07da))) (q (q (w 0x24405646ab8d56 0x2e16159830a9707 0x19e414985a903a5 0x26ee17b89ba970f) (w 0x1922538c30514e1 0x7dc1754b89891a 0x18640e0828c83ef 0x26be31a89ae9717)) (q (w 0x9b4148823f052d 0xc64514866a847f 0x8fc0fe4a298b2a 0x13e42954b8d8c72) (w 0xa4411f8b84971f 0x2e4e5428b409723 0x2c1c1464b9587ea 0x2e5e3db8620960f))))) (q (q (q (q (w 0x2e660e382ed0531 0x16542e14b9b8cd6 0x2d6e15f8b5a973b 0x26ee169848d1375) (w 0xa4a396c72f0e59 0x9040b04b9f85da 0xa42120c3030532 0x13e42964ba194e2)) (q (w 0x2cd455084269747 0x2e425d2c629098a 0x9b4145823f1586 0x2ea62a188d2974f) (w 0x2eae13689af155d 0x2925aac3f516a9 0x181a5d6c043008e 0x2d143354baf817a))) (q (q (w 0x1e3e3dd878e9763 0x277a5d9c0d91681 0x1acc32649df87ea 0x1cbc37446b38eb6) (w 0x1d6e54b899c8dd3 0x2b5a54bc6291669 0x2ed633e867b0b52 0x2ede4bc82d31085)) (q (w 0x2ee649582d31071 0xcd41bb8ab50e65 0x2eee13689fe956b 0x2b5c0fe83010cf5) (w 0xac10c81c28603 0x2661e980988057 0x18fa023c0471671 0x157c2d7463f8ac6)))) (q (q (q (w 0xd76193835c8b5f 0xd5a2d6c55f0b59 0xc9c1ac4357864e 0x13f619584fc86b3) (w 0xd22203c329080d 0xc941a24349864a 0xd1e1928346868b 0x16321adc32706b5)) (q (w 0x15742c7458d8aba 0x2ce63078aea8b1f 0x15d255cc60f1571 0x15542bd45758aaa) (w 0x15e62aa85788af7 0x7222bbc5550aed 0x684135419f833e 0x9ae18e83348393))) (q (q (w 0xd4a19ac31f06a1 0x6740d54351863e 0xd4e2ab85a48357 0x168a199c31d0665) (w 0x156427d45a38aae 0x6b60ce81ac89f7 0x2a6a2d2c61513dd 0x184458649ef8c2e)) (q (w 0xd0e30b83429537 0x2ab2548c25f1521 0x155c5ae4aad8aba 0x2b0e11f8ac2961b) (w 0x26c254cc60f1531 0x3c04949b18c6a 0x2d7630a8b688127 0x1a354c6a9000d)))))) (q (q (q (q (q (w 0x1a9c00346a18d42 0x1a9e37c81ee800f 0x7ba37cc6fb03dd 0x1c1410741ef8dfe) (w 0x1bee3838236841f 0x72211bc709046d 0x1c440e446ff8e1e 0x72638981c88e0b)) (q (w 0xdda158c71f0561 0x1d041bb47078e7e 0x1c3e3a283768e13 0xdda388c74706ed) (w 0x1d2c1e143778e92 0x13ee3c084fa8787 0x17ca389c7ad0be5 0x1ec42f9471f8f5e))) (q (q (w 0x18ce3e386328be7 0xac2371c7d90dc5 0x1f3438942b18f9a 0x1bee3d486fa8e27) (w 0x1b8238fc7bb0e3d 0x1cbc10746e18e5e 0x8de3978236841f 0x1c1a353c7c30d4d)) (q (w 0x1f1435047078f86 0x1be63e286f88d43 0x1baa384c7c50e11 0x1ecc37946eb8f66) (w 0x1c763d9871c8de7 0x1cea397c7b30e65 0x1ecc37f47338f66 0x1e3cd80068dff)))) (q (q (q (w 0x1c3a0f7c79b03dd 0x1dc436c470f8f36 0x1cd63b887348db3 0x1d4239dc7710e79) (w 0x1dc4354473d8ee2 0x1c463b887108d53 0x1bba360c7250d81 0x1c9436d46ef8e4a)) (q (w 0x1bde39286f68db7 0x1af2362c7250d89 0x241c00946bd8e4a 0xe061c080128e4b) (w 0x4a194c3290025 0x21ec0094325864a 0x1d0648280128e7f 0x4a18dc31b0025))) (q (q (w 0xcac0094327864e 0xdee1bd80128657 0x4a1c3c3870025 0x23f40094745912e) (w 0x1d2647680128e8f 0x4a3a5c8f10025 0x244c009475191a2 0x1e0648b80128ee3)) (q (w 0x4a3cdc90b0025 0x240400947a991ea 0x1ebe40880128f5b 0x4a3d8c8f90025) (w 0x1fc400947b3916a 0x4e41b80128f77 0xe2a008c0110715 0x3c1c5400b8016))))) (q (q (q (q (w 0xe2e3078b4a801f 0x286a27dc1a309f5 0x151454c47c382ea 0x24e00480928f8b) (w 0x2c0078011121d 0x2e6c5c747c79306 0x87c32c47cd8b2a 0xbac14547d98b1a)) (q (w 0x1fc62ff863d160e 0x20460db82710519 0x291241bca710529 0x14242aa8203072e) (w 0x12fc388487b8a0e 0x165446048978986 0x6d414648b5918e 0x23b630a826d11a3))) (q (q (w 0x1fc2478c5371241 0x14ec49d47f18bea 0x14ec4ba48f59266 0xb4c41848f98a6e) (w 0x73c19448fd859a 0x1f6432a49019502 0xcc403b86de8fb3 0x249c12a87f28dbf)) (q (w 0x241e3c38506920b 0xcca485cbad052d 0xac0a549138e62 0x17a43224917850e) (w 0x286e4d289a70a0e 0xfde1fc83f7154d 0x17bc14381a50a11 0x269420a840d0182)))) (q (q (q (w 0x85452c4a819402 0x19ea52cc65b0cb2 0x86c0e14a998c6a 0x17fc144828b005e) (w 0x29fa5a5c65b0cb2 0xf741bb4a7f895a 0x38c3a54b6987b2 0x12be25784ee9737)) (q (w 0x2ef61388403017d 0x15ea5dfc0e3024e 0x13ba2bdc7110f2e 0x12b453f8bc193d6) (w 0x12b42774bc388e6 0x12ba5e3c473178b 0x268c2074bc988e6 0x1dd43b98a01136a))) (q (q (w 0x14043d54bcb89de 0x2f3e31c8658979b 0x70a5e2c4771789 0xea40444bd18422) (w 0xea62ca8b8e8113 0x14a25e9c3ab0cb1 0x1d425eac4f90b2a 0x2f5e005800f0022)) (q (w 0x18e03e8063015d 0x170202cc0591705 0x1fc0524b838aca 0xf7427a4bd98122) (w 0xbe617c866897b7 0x6740d185071109 0x2f760d28aea833b 0x14125efc5950b81)))))))) (q (q (q (q (q (q (q (w 0xc8c47d89110ace 0x120427a4be1863a 0x2f9631489dc97c7 0x286a16dc72105b5) (w 0x1912390c5670902 0x18b43244be78ab6 0x243a5f5c2c717d3 0x199a02cc06300b2)) (q (w 0x10325f6c2270456 0x15e25f7c321063a 0x80c2aa87070f2a 0xf84383874c97e3) (w 0xccc35587368e9b 0x2a92199c31d0042 0xc1c54c4bf38d06 0xab437f86fc97eb))) (q (q (w 0x157c1218aae8dff 0x2f9e2aa8be697ef 0x1e0a5fcc4f90e25 0x2fa25fdc571065e) (w 0x2bd43224bfd8586 0x14b25ffc571071a 0x8945c74c01807e 0xefc29442258456)) (q (w 0x3002601c3b9077f 0x13e42824c01807a 0x301e0918156980b 0x19925f8c39b17e1) (w 0x19a2604c55b0aae 0x238a605c2f10c62 0x303e4748c0d8d06 0x239a199c40b0665)))) (q (q (q (w 0xe6c2824c0f981e 0x304630d893e8737 0xdba609c4f91801 0xcc1924c1587de) (w 0x306627c87aa982f 0x1d1a114c229180d 0x301e0058011001e 0x19a2608c6151821)) (q (w 0x23845eb4c1b85da 0xe341c8878297af 0x307631886668f07 0x289260fc7910f79) (w 0x308630a82e50b0a 0x279a611c0630691 0x2682612c6150d06 0x15da613c38d0722))) (q (q (w 0x1c6a614c7110f2e 0x1a0c6104c2b85a2 0x2c00787a8985b 0x162617c94b0022) (w 0x159457040598316 0x29c433d4ae18b26 0x308631a86831842 0x1f1a618cc0b1489)) (q (w 0x1972619c4a50932 0x2d242824c358c72 0xf8c1f487c6986f 0x30ee53187c69873) (w 0x191261ec6390cad 0x2672281c40d0a06 0xe2c0e14bc19782 0x195a61fc60f15d6))))) (q (q (q (q (w 0x31060fe8aaf0b0a 0x13ba621c4030859 0x18a45584bf197e2 0x181a623c4bb188b) (w 0x2d1c61f46758cea 0x1c425c8c2911722 0x1d0a624c4b7095a 0x2f2a625c4b7095a)) (q (w 0x2892626c483019e 0x12042774c4f8d02 0x314e24384ee98a3 0x157c2b186771315) (w 0x3cc07a801298ab 0x31665b484f498af 0x191262dc0e5064d 0x39462b4c5d8c56))) (q (q (w 0x13f62b084fc98af 0x103a62fc2bf0c99 0x318e2778c619406 0x2ae457582e701ed) (w 0x91c2d64c658c1e 0x31a65e98c4e98cf 0x31ae27789eb0cc9 0x31b62d483090cf1)) (q (w 0xa2a637cbab187d 0x2aba638c0f315ee 0x86c59c4c73847e 0x18d45d58c6f0cae) (w 0x2d02637c60f0d02 0x2fbc4774c75819e 0x300e60184f298ef 0x1e5a19ac0410669)))) (q (q (q (w 0x15de2bb826b0e6a 0x1cd63c48a730819 0x28042b8832f1341 0xec429449a1934e) (w 0x300e6018c79876a 0x6aa63dc1cb0525 0x34420a42098412 0x164c2954c7d8662)) (q (w 0x192431385e90cfe 0x1edc3da89a70f16 0x17ac3dc4c7f8c42 0x1ddc53d86208f73) (w 0x191a641c4ef1903 0xaec31f4c85859a 0x3a45364c878cde 0x322e0bf869e9913))) (q (q (w 0x2cc62ca86291661 0x2772646c5ad0cf1 0x2a0a647c7db134e 0x29f2541c5670c52) (w 0x14dc4514a7d87ea 0x15f434886549923 0x325613682969927 0x195264bc44f1131)) (q (w 0xa7c4494c998afa 0x327659782909937 0x2d8e2f485ef16c5 0x17ac3c48a730825) (w 0x104e5b1864b0a0a 0x179a325c9a5172d 0x10c14b47898afe 0x327e32f842696c7)))))) (q (q (q (q (q (w 0x30dc3264ca18ee6 0x13ba61bc2cd0ace 0x17ac5584ca19942 0x1dd45008bb305ae) (w 0x22ba651c48109de 0x1722652c2ed1796 0x1af403d4ca787be 0x9541ef8afc8d7b)) (q (w 0xbdc25d8a5a95fb 0x1aee37586ba9953 0x32ae2e387cb09e9 0x2282656cc810d3d) (w 0x320427a4caf91e2 0x32ce5a4864c9963 0x32d655885eb1941 0x12d465bcbbb10a5))) (q (q (w 0x32466488c829973 0x145a65cccb91639 0x19c08b4cbb96fe 0x14ec1f788a8997b) (w 0x2e2c0a688a10336 0x37409a826d020a 0x1a741b786c70d86 0xcb405985330d42)) (q (w 0x29ec206840f0c42 0x1ddc1a5803f1402 0x32842778a110eea 0xfd4083889510ea) (w 0x10f444e84491136 0x227c22988ab04f2 0x5940338015192e 0x325c44f8cb9197a)))) (q (q (q (w 0x20ba65ec43d113a 0x120424188ad14da 0x325c44f8cbd197f 0x226a65ec4491136) (w 0x325c44f8449197e 0x33061eb836e997f 0x9aa02ec05d022d 0x1932661c69d0e62)) (q (w 0x26433f49a99352 0x9ac1b88350998b 0xfbc454853b0a72 0x3740a681350336) (w 0x1ce43618731020a 0x1a8434e836f0d8e 0xcb401080b30a66 0x29ec206840f0c42))) (q (q (w 0x1ddc1a5803f1402 0x32842778a110eea 0xfd444f889510ea 0x32e444e437182ca) (w 0x41c08a83709973 0x114c45584491136 0x228208ac43d113a 0x2e8458386191922)) (q (w 0x2e9a1b8c26d114e 0x22bc54b88ad0c2a 0x1a84363810506e2 0x26d4206840f0042) (w 0x1dd43b9803f1402 0x61c65084ef1422 0x1d1403680b10fd6 0x32e408a805d022e))))) (q (q (q (q (w 0x229c65e8cbf1126 0xfd4083889510ea 0x10f444e84491136 0x227c22988ab04f2) (w 0x32e4277405d992e 0x103c500877502fe 0x227c074882f0906 0x10f444e83f5192e)) (q (w 0x17406084491136 0x9cc14a405d9126 0x16743188a44822b 0x109433586690776) (w 0x22421b8c65f136a 0x114c455805d1936 0x1b1e2ff8cc480bb 0xa2a648c61b0515))) (q (q (w 0x283a64bc26d0c2a 0x9fc2844c9b82fe 0x32e650089a50822 0x32f60ba84b509e5) (w 0x19ea121c2430531 0x1ed43104cbf860e 0x1a1c29e8624998b 0x17602e8898998f)) (q (w 0x33260738061022d 0x332e417823f18e1 0x13bc24084871136 0x183c1368185114e) (w 0xa8c455829d1122 0x33363ba805d1012 0x332a1d2c2470749 0x183c13688a7090e)))) (q (q (q (w 0xa8c455829d1122 0x2242665c05d1012 0x174404829d047e 0x22a43438b86999f) (w 0x2b3c32688af0ace 0x2e2c0fe88a1056e 0xe2c07a8b07165e 0x20bc16986410012)) (q (w 0x183c453826d18e2 0x43c04e87ea856f 0x66407e8159175a 0x92c45789ff10a6) (w 0x1ba44da8319133a 0x1dfc3b9872d0da6 0xbb414b84e509de 0x269c15b80e50e8a))) (q (q (w 0x2cbc060813f00ea 0xb4c0c286410522 0x9b46678c71105e 0xa74448860f114e) (w 0x17440482a31156 0x27666686dd1996 0x22ac04e84311139 0x27602e88090546)) (q (w 0x2400680f7165d 0x10b427e8674856f 0xfd4538889d037a 0x2f2c20788af07e6) (w 0x2bdc1458b390182 0xa4411f82ed056e 0x19043078185114e 0x226c2408ccd1402))))))) (q (q (q (q (q (q (w 0x22441368b59013a 0x202415188ab053a 0x38c3a242b780ba 0xafc169838b105e) (w 0x30420785eb0c92 0xa2c57b8b2e8ceb 0xadc148823f0cea 0x269c04e889b0902)) (q (w 0x229c3208ccd1402 0xa74448860f04da 0x17440482a31156 0x9b4639828a813b) (w 0x27445688a70c1e 0xa7444882a31156 0xa5a15bc05d1012 0x2244136823f03a6))) (q (q (w 0x19d602e8809053a 0x229c1488ba11949 0xbc438d46dd837a 0x103c5e583f905ea) (w 0x31bc63e81ff115e 0x280436e88a1187e 0x21d445384ef0eea 0xdc0c288a5112a)) (q (w 0x102463282850182 0xa8c455809d115a 0x224433a800d0012 0x1b7602e8809053a) (w 0x14d428d8b450a55 0x71c45184f90b2a 0x19744548627052e 0x2d2c10d88af0d1a)))) (q (q (q (w 0x229c4508c3f18de 0xa44176860f04da 0xf5c1b788988e37 0x32a43f0877b09e6) (w 0x142c2be850d1152 0xaec17e865d10a6 0x8fc14b81fd0086 0x29c4457826d16b2)) (q (w 0x1c6c45188a7037a 0xa1436e84710e37 0x3194148860f030a 0x22b414e88910812) (w 0x202415188ab013a 0x19d4006800900ba 0x17ac64f46dd856e 0x228627987c30ee6))) (q (q (w 0x8fc557871b1671 0x22b43078185114e 0x22ac33a8291013a 0x202414e88910546) (w 0x226c15b841b00ba 0x2afc277409d8dba 0x10ac4fd8528856f 0x27604e88928ceb)) (q (w 0x227436ec43b1131 0xa8c455809d096a 0x1c6e02e88091126 0x19f433d83a515ad) (w 0x1c6c65b489b94e2 0x2024449829d1122 0x1b7458e471b80ba 0x224c15188ab0e36))))) (q (q (q (q (w 0x27604e805d1012 0x2aa236ec3ed0bcd 0x113444c471b85c6 0xa8c455809d113e) (w 0x17602e88091126 0x2e2a04ec2bf17b9 0x14d4283480981e2 0x118c207489989f2)) (q (w 0x192c5f0446388c2 0x23fa44ec8fb0a76 0x5e427a48a38a6e 0x22a62408bee914b) (w 0xa1c1458271182d 0x120c20a49fb883e 0x12cc6454aa9819e 0x2b5e0db8286957f))) (q (q (w 0x2c762d384d10cf9 0x23fa5a5c6191021 0x137433e4b878a52 0x1ac08b4bdd8b4e) (w 0x1a0454c4be1831e 0x31960ba84ee987f 0x1632637c60b198d 0x319c33d4c73874e)) (q (w 0x184464c46778cee 0x2ef60708bbc98cf 0x30f2645c5370c41 0x8ec2f14c3d8afa) (w 0x163e110858e9933 0x19aa5bac61116e9 0x2040574c9f93da 0xb9c5ba43eb87d6)))) (q (q (q (w 0x12d42774ca58c6a 0x1204542840c998f 0x186407088109997 0x333613a82969023) (w 0x233a667c29f1165 0x23aa668c8b3053e 0x6dc6674cd3889e 0xd4a667c1e3119e)) (q (w 0xc1c42c4cd58462 0x12d42c986350cfe 0x14a448889150952 0x1e2c4548abb084a) (w 0x1edc3da8a010cbe 0xc8c190831f0c42 0x19fc2e6851099af 0x17fc2fd86030cf6))) (q (q (w 0x12d442c830713fe 0x2aec21289150952 0x33422e6c321063e 0x304488883514da) (w 0x31dc20888a90906 0x17343b08a01106b 0x335c29985391212 0x112447b88f311de)) (q (w 0xc84475844f087a 0x23aa2e6c8ff063a 0x244648688a988a6 0x27f442c45cd8b9a) (w 0x2e8c48a84b5038e 0x197c3c58abb084a 0x331429b8321063e 0x2c2242cc8ff0a6e)))))) (q (q (q (q (q (w 0x216448848ff8c12 0x23ca42cc5cd11f6 0x20d2488c8590866 0xc7419088a3150a) (w 0x307c310483591de 0x23ec48888349147 0x10fc48645cd8b9a 0x173642c88f30b9a)) (q (w 0x2166077861b0519 0x17362e68cd311ed 0x23be14f844b1219 0x186c5838ba1174d) (w 0x23bc459826d01de 0xa32477c903119e 0xa32488c26d0c32 0x334430c81b701c2))) (q (q (w 0x79a18dc31b04ea 0xc6c4864b098426 0x23aa18dc8951152 0x333a2e6c5cd067e) (w 0x173418d81cf00b6 0xc6e454890d112a 0x225418d854711d5 0x243447788348637)) (q (w 0xc6e18d88fb1152 0xc6e18d844f11ed 0x23aa2e6c197022d 0x4bc15e431b8636) (w 0x22560db8910906b 0x22a618d82a3101d 0x233a477c41d0a2d 0x1a40f148a99152)))) (q (q (q (w 0x2c008874a91f7 0x1d2a60fc939001e 0xa2263bc0e101da 0x2c5a667c1b704de) (w 0x5ac5694cd1869a 0x26aa669c4830ec6 0x20ca66bc4810c52 0x8c40cf4cd985ce)) (q (w 0x31aa66dc5290a5a 0x1fa266ec4810c52 0x2a7266fc18702ea 0xb8461a4a9d830a) (w 0x36c3554ce183fa 0x12043574ce38192 0x3c00887ae99cb 0x1ab2673c8210016))) (q (q (w 0x4ca674c3ff01ca 0x29c458a4ceb8572 0x33be15981fc99db 0x33c632c8655043e) (w 0x33ce017802503b9 0x11520aecceb02b9 0x16b2675c11700da 0x267a124c24907a6)) (q (w 0xfd425985f30ece 0x32820d0c1a30342 0x33d61fa81a38902 0x21f267bc44d10f9) (w 0x220c0d0887f088e 0x2ac20d0c62919ee 0x20b267bc48705a6 0x2ce427782e3090e))))) (q (q (q (q (w 0x7f43f081af0ef6 0x214417682fd133a 0x221c07e8291047e 0x68402e81850966) (w 0x33e60768b8a8343 0x13f415dc2bb175d 0x6bc0e781fd0e7e 0x2ebe307826d110e)) (q (w 0xa2c1c5829710ea 0x221c11f8aaf0512 0x3da67dc26d0c1e 0x6dc43a4cfd817a) (w 0x8fc557828919f6 0xa44307826d110e 0x33fe2a7887c99f7 0x10dc4478b551101))) (q (q (w 0x27fc4284d018d12 0x684368888f01fa 0x30443c817707ea 0x183c148826d165e) (w 0x20b467d888d091a 0x686443823f15ee 0x684440843b10f9 0x79c0278d011106)) (q (w 0x39443f8cff0c4a 0x85c10982bf111a 0x2cbc41682b303fa 0x8fc443829115ee) (w 0x6861368cfb0c1e 0x1cfc0128cff03cd 0x2cbc14b81cf0342 0x33ec307826d15ee)))) (q (q (q (w 0xacc0fe82170426 0x21d4443823f0522 0x21d40db8bae8343 0x6841c5828b0512) (w 0x9b4148823f052e 0x114c43e41a18c1e 0x6860d08807105b 0x2342428c2d31525)) (q (w 0x1cfa43fc61b01ea 0x29c41494881948e 0x221c1468b0703b2 0x192c0ce488384da) (w 0x153444288890ace 0x222c29988750a8e 0x73c39f419d8342 0x21f2325c29701da))) (q (q (w 0xa8c403419d833a 0x220c070864a910b 0x674446861504da 0x220e07688ec8c97) (w 0x192c30a8887174d 0x201c0ce888d10ea 0x21e40d0888b0546 0x192c07088808c97)) (q (w 0xa8c40388751106 0x9b40ce888d10f2 0x33ba0cec1a11116 0x19414381e70426) (w 0x21f2325c887036a 0xbac10981e700e2 0xa1c30a8af70566 0x8fc0ce8887051a))))))))) (q (q (q (q (q (q (q (q (w 0x2fa43ec26d0522 0xae45d388818bf2 0x21f40d78ba103fa 0x674443864b0e7e) (w 0xa5c0e78291047e 0x3b439f419d84da 0xa5c0e7819d01c2 0x8ec0ef419d84da)) (q (w 0x222c0ce88848c97 0x67643a88790342 0xaf20d0c6050519 0x3b4143473f8176) (w 0x21f65d8852a90eb 0x152c442c6870c49 0x22261d38344910f 0x1992446c6890c49))) (q (q (w 0x26ca447c6290966 0xe9c55648d18902 0x45a4d9c5130a2e 0xa7443b4baf80b6) (w 0x201e4038879033a 0x21da5d8c16f198d 0x79a0cec19d053e 0x67443c48778362)) (q (w 0x21e61398292833b 0x201c0ce882d1115 0xebc110858c833b 0x20b60388454900f) (w 0x11fc5ed488b822e 0x331e24f865897b7 0x124a67dc62f0e25 0x9cc5b74493871e)))) (q (q (q (w 0x33fe019834496df 0x203a680cb45167d 0xc8c27d431b8636 0xebe1d7858e8647) (w 0x31da27dc609189d 0x14dc5d1458f81de 0x2e8e29b8b8e901f 0x1c6a627c5371825)) (q (w 0x184461e471b8c32 0x31de3418ca4987b 0x2f52652c619199d 0x18d43f84bd58a6a) (w 0x268624489a08fe3 0x15ea634c63518d1 0x186c638457b8aaa 0x27ee30d89fa98e3))) (q (q (w 0x310236fc0d70dbd 0x5e46264c418c2a 0x228625988a0989b 0x1386270838309c5) (w 0x2fea271c68118d1 0xe3c3c14bfb8912 0x2ffe1c78bfe8f07 0x2002613c489184d)) (q (w 0x243a634c8ab00de 0xdda667c8ab00be 0x295a681c47308fe 0x128c07982e716ce) (w 0x201c0a54a578c26 0x67466148078cb6 0x2a963428aa496cf 0x23fa661c49f1065))))) (q (q (q (q (w 0x152c4494d058a96 0x181a683c68d159a 0x152c3124d0989fa 0x13dc1f6845a9a17) (w 0x192456e8b4088b7 0x301a686c5ed0be2 0x18d43034c0792ce 0x1614172865a9a1f)) (q (w 0x344e5dd88709a23 0x78a68ac8cb132e 0x2a9a68bc05b039e 0x267c21280fb069a) (w 0x1dbc2634aa7833a 0x15a428244c78e12 0x316e07a8c5a8edf 0xd7e62d835f083d))) (q (q (w 0x5840b181890265 0xddc23c840c8267 0x58e0ce86ab16ce 0x28042448ae90819) (w 0x846154ae9934e 0x2804207840d0c92 0x3725b3c19d134e 0x1b0e0ce869d0d86)) (q (w 0x21a615c26d10fd 0x21e20c8035075a 0xeb625d84b512a5 0xeb443084b310e5) (w 0x10662f78426875b 0x226255bcab713b9 0x5f44154cb39966 0x5cc3f34d198fd2)))) (q (q (q (w 0x15ea68ccd1902d6 0x80e2e085c70406 0x19224f6c9ed167d 0x8746774d1b85a2) (w 0x28d40a18145048a 0x28f4335414382be 0x18bc25e8664946b 0x12f42608a44947b)) (q (w 0x1a145fa4cef833a 0x17dc300841e9a3b 0x13cc1c784ee8bef 0x2d0e0ce8b429a3f) (w 0x21ea586c19d1619 0x67434e487b833a 0x1e0ce80068d3b 0xfda350c19d0d41))) (q (q (w 0x67435543f7833a 0x1a8e0ce86a28d57 0x1c02354c19d0d51 0x6743814701833a) (w 0x1bf60ce86fc8e07 0x1be2353c19d0d4d 0x6740f746f9833a 0x30c60ce8c3083df)) (q (w 0x1bfa522c19d1489 0x67419946ff833a 0xdc60ce83708667 0x253a0cec19d19c5) (w 0x205a671c8250866 0x338e67184310896 0x29143a7825107c1 0x16dc1da8d218e12)))))) (q (q (q (q (q (w 0xc6c2ab84f31a3e 0x340c2784d238456 0x94c2db859b0e06 0x792692c22b0aae) (w 0x712693c05b039e 0x348c18c4d29968e 0x1c6438a877b0e52 0x18c453f866b02ea)) (q (w 0x1c5617b84bb0cd2 0x32a440e806b0ff5 0x1c6602e829d04aa 0x1d8c497843f1029) (w 0x2aec05b8ce30246 0x280432f815902ae 0x1dfc3ba87730dd2 0xf6c1dd83c109e6))) (q (q (w 0x29fc33589a30b46 0x2de25d86690c62 0x27441edcd031795 0x1c6412b80b70b3e) (w 0xc6c14f817503ce 0x1c0c125805d053a 0x1b5c37c87990e16 0x19ac2ab822b03de)) (q (w 0xbdc25d86690c62 0x168e20489d0816f 0x1c2e2cd859f12e9 0x1c2c1ed85a316ed) (w 0x80438180b70a96 0x18c433585570456 0x1c5414181a50636 0x5d414f829d00ba)))) (q (q (q (w 0xbdc25d86691622 0xf6e5148920816f 0x1c2e14e829f13a1 0x209c38cc4531255) (w 0x28a622989268f33 0x1e6447f8ce39046 0x9aa691c99d053a 0x2914011872f034e)) (q (w 0x166c68f84110e86 0x155c4d18d230b3a 0xc6c3188a7f0cd6 0x1ca45008669053a) (w 0x1cbe18c872b0ef6 0x25d44b481a71619 0x1cac3bd8d1f07b6 0x152c2a2854f0632))) (q (q (w 0x19ac05b870b0e5e 0xa0c18d863114fe 0x5d414e805d0e2a 0xbdc25d86691622) (w 0x26342a68928816f 0xf6c654897687b7 0xf6e14f80b700ba 0x79c385c0711251)) (q (w 0x348e412824b0e5f 0xfc08080230d45 0x2aec21384110e86 0x167c53289d11a3e) (w 0x209418d85570976 0x197c500877b12ee 0xc6439387290e56 0x69405b83db1a46))))) (q (q (q (q (w 0xa7402e87150506 0x2c444d18175053e 0xbdc25d8a7f0cd6 0x55c01d86aa816f) (w 0x35409b80c502aa 0x55401d8156818b 0x3560ce803b8246 0x1dac06284930192)) (q (w 0xed41bb87070db6 0x155c27784f31a3e 0x1cac3bd87270dc6 0x1bf4128880087b7) (w 0x40c08b86a3032a 0x1c2c4258a65084e 0x30406c80c901b6 0xf6c18c822b13a2))) (q (q (w 0x5d454f829f104a 0x267433585571346 0xc6c05b863114fe 0xbdc25d8669053a) (w 0x299408181548dc7 0x124c064819d0246 0xddc3b586d7018a 0x347c1da87070e1e)) (q (w 0xa7c41284ef09e6 0xc6c37186e70eee 0x19ac2ab8175053a 0x19a43188a7f133a) (w 0x17405b82f70976 0x124e3548700818b 0x3561bb86db01a9 0x1b8e2a5854f124d)))) (q (q (q (w 0x13cc68f83b501a9 0x1da432f86e90ee6 0x35606480d90aae 0xed62798d1f1a41) (w 0x2992373c8ff104d 0x267467186e70c3e 0x55a385c2f70976 0x1ba40918251011e)) (q (w 0x1dfc35f86d50dfa 0xeec01f83b50d46 0x1b8c3858abb084e 0x36411585571346) (w 0xc6c06a80db0192 0x19ac53f86690c62 0x23e17b84bb02ea 0x1ba436c803b0d51))) (q (q (w 0x3494129877f0e02 0x36406480db011e 0x18c453f855702ea 0x19ac115831b0cd2) (w 0x109a01dc4bb05ee 0x187c4e8408f8206 0x1741ed83190076 0x19ac0ba829d0636)) (q (w 0x19a43188a7f133a 0x31405b82f70976 0xa0c09083328077 0x18c413382b109e2) (w 0x142437c85bd0ad2 0x67c0d286f10a0e 0x2e3c0e3804103ba 0x93c129859500d6))))))) (q (q (q (q (q (q (w 0x249c48284f917aa 0x12ec4918921123e 0x1e3c3ed89a50d6a 0x92c3f0877b0fba) (w 0x15142a585330632 0x1f8c396805d0a9e 0x204c0ba82f70076 0x2de02e829d0a9e)) (q (w 0x6740d282670505 0x2c5c1a781e70e06 0x13cc40b806f16d2 0x94c12a843b0fca) (w 0x11cc3738823049e 0x204c22388150902 0x1f7454f86b50976 0xc6412587e10ef6))) (q (q (w 0x207c05b831b00ba 0xec3f1872d053a 0x13bc40e817505ee 0xec3f0877b053a) (w 0xc2a062c4bb02ea 0x11cc14a8a45054e 0x248c3a489d104ea 0x338c127825307b2)) (q (w 0x114c18d892b11fe 0x7940e581cf0cc2 0x13e443e40d58496 0x16dc2df8921123e) (w 0x338c47f892a8243 0x71c06a81b90242 0x13bc14f81e703ca 0x114c68f814d053a)))) (q (q (q (w 0x12ec3f0877b09e6 0x92c02e80b7018a 0xec3f1872d0632 0x241206ac17505ee) (w 0x354035892b11fe 0x17405b80c508a6 0xec3f1872d0632 0x246205bc17505ee)) (q (w 0x13bc22980b70902 0x112c25d87e10ef6 0x2de0ba803b018a 0x1044062c19d06ed) (w 0x2c5c1fa8cd1069e 0xdbc4e8832d1786 0xc6c21e894f06ba 0x3564bb88251302))) (q (q (w 0x14344c98ce11095 0x120424181b30a1e 0x11244e880330692 0x1c4238898306de) (w 0x2c5c4e74033904a 0xcc1a58355129e 0x7940e580d506f2 0x2094693807103ce)) (q (w 0x3562d785e08067 0x347c1eb80331251 0x280425d84ef09e6 0x1dec3ee8a9f0fb6) (w 0x17418c824b0fc2 0x1cb414e829f016e 0x5d417b803b0fc6 0x4862a389288067))))) (q (q (q (q (w 0x25dc4c685bd1131 0x1f6c4d289290a9a 0xea2128c12112d6 0x25dc0ee898d038e) (w 0x24a429980710a9a 0x4844b58251034a 0x13cc12587dd0f1e 0x17405b88250066)) (q (w 0x1dec18c829f053a 0xec3f187e10e5a 0xce0ba84bb05ee 0x33842ff81cb052d) (w 0x72c0fe403b8cba 0x2de2ff8639052e 0xec32c857d0d31 0x1782128c0b70c22))) (q (q (w 0x21f2133c21b0422 0xa9e27c85950a6a 0x14e029869d0d71 0x1a8c38086d50451) (w 0x1bcc0cf42298d52 0x12cc5e542b18dfa 0x12ac2398c628667 0x2c00787b086ab)) (q (w 0x17721d4c95b0022 0xdda1edc58307d2 0x126467344f18d56 0x5fc629450f894a) (w 0x196c31b84a68b5f 0xecc2e045b78cae 0x1ed44da859b0cca 0x28ba2cdc7bd0f4e)))) (q (q (q (w 0x2cc36146a18d42 0x12c425587428d73 0x1b560e58ac88d7f 0x20da36cc299052a) (w 0x19fa36ac2990daa 0x120463246e394e2 0x186c07a841e8de3 0x131407e84268df3)) (q (w 0x144467f85128e17 0xdfe2b0855d06fe 0x229a38ac4170c0d 0x2f4392472783b6) (w 0x158c582828b0c0e 0x1ccc1a8472b8ac2 0x2c34333476b8e86 0x23fe1ef8cb08eef))) (q (q (w 0x2a0a482c6290a35 0x39c08b4a2f8b2a 0x38407687249507 0x19fc183886a8e4b) (w 0x157c2b184a9096a 0x314e14f88c49593 0x144a670c26d10b1 0x7ec0fc8967144e)) (q (w 0x20820fdc5610aba 0x176c1b74cff8546 0x349614f88e09a47 0x3494695cc951189) (w 0x259c30c81fa9a4b 0x81410585069a5b 0x29d63048a749a5f 0x29120adc15b0289)))))) (q (q (q (q (q (w 0xa744104d318466 0x238414e8d2a9a67 0x34d622989249a57 0x260c6958d379042) (w 0x11344924d259a4a 0xa744624d2b92b6 0x14d45174d398c1e 0x123468689e0945f)) (q (w 0x29124f0c2d31682 0x153c4924d3b85a2 0x34fe06f8be09a7b 0x350631584790c89) (w 0x10f44ad81851041 0x112467f4d43886a 0xd626a2c8e1124a 0xa8c4704d478096))) (q (q (w 0x229c6968c529a93 0x25cc29985371a5b 0x353622789249a97 0x7d40ed853f04c5) (w 0x34920edcd2503f2 0x353467f41f58e4e 0x314a131c8e112b6 0x35140fa837f0c32)) (q (w 0x76c69641f591c2 0x76e47084ff03ea 0x13aa0fac5991489 0x3a4445437f8d7e) (w 0x5fc6a18821108e 0x139430f8165030a 0x23841318d45124a 0x15cc69883188e4f)))) (q (q (q (w 0x192432687270c56 0x261c24089a117fa 0xa1c14682bf0c2a 0x20840e7826d0e4a) (w 0xa7c15181d5118a 0x2e3c40783bb00ba 0x1ed439689a70f16 0x14dc31087c10f6e)) (q (w 0x24e413181db12ce 0x92c48185531a8a 0x34940e3897311c2 0x98e21d892483b7) (w 0x181c20b80bd080e 0xe242b1826d1572 0x260c30781d50ac2 0x260a20bcd2503b6))) (q (q (w 0x238469981db1a6a 0x76e4538417118a 0x34da20bc6290c8d 0x189430788c5053a) (w 0xa9c0fd455391c2 0xa4400682ed03a6 0x325430381c7080e 0xe240fc856304da)) (q (w 0x25fc340898b0c12 0x15842a989730d1a 0x101e223892483f3 0x256c21084b303f1) (w 0x154c340898b0d1e 0x2084470829d118a 0x252a0fcc4071a6a 0x24020fcc1f904c6))))) (q (q (q (q (w 0x9b4303887f163e 0x3142131c5610ac6 0x10ec3bd894b1592 0x61432689250fa6) (w 0x159c69a882111c2 0x256c240868712fe 0x7e44c385530d12 0xafc523872a8e4b)) (q (w 0x7ec13189390e4a 0xa7445388c504da 0x98e69a882111c2 0x346c1868bc30eed) (w 0x26844da8bfd159e 0x13d43ba8773134e 0x120434b85e107ae 0x15742af84e5030a))) (q (q (w 0x262c31481db1206 0x34ac4c388e112e6 0x23140fd84071272 0x23842a9829d114e) (w 0x98c69a882103f2 0x34d441088e11a72 0x7ee23a8b0c83f3 0x16543148c8f0ccd)) (q (w 0x170c187851a84c7 0x269c3d087df13ba 0x159c3c6878b0f22 0x7e2187c6290b2a) (w 0x29120fcc8a71a7a 0x2cfa203c56b0ad2 0x1241ac451b9546 0x154e02781e48093)))) (q (q (q (w 0x199e28482090a09 0x1c9625b859f0cc9 0x203a376c6ed0355 0x7c2844727869e) (w 0x7e46a489828e57 0x1e0c2e447779042 0x42453e45698ad2 0x3fc355482196da)) (q (w 0x18a459f487f81f6 0x315418384de918b 0xe142af85630cf2 0x320a1c2c98b0712) (w 0x93c38043898902 0x12cc564898a9207 0xbd4178870092cf 0x261e1fa8ae88e03))) (q (q (w 0x256e4ad8d4d0eed 0xfbc27981870ffd 0x1ffe2f0895b07ae 0x2cfc551c5e90a55) (w 0x71c4b98ac98b2a 0x1e2c4ad84b30532 0x296c4b94ae9936a 0x256c2598ae905da)) (q (w 0x15343ff4973936a 0x24940ed855d0abe 0x12cc4b9897f03b7 0x1efc3bd87b512b6) (w 0x260c470805d0c42 0x177a2aec98b03f2 0x32b449c455f8a9a 0x240452583ff108e)))))))) (q (q (q (q (q (q (q (w 0x158c44186150c0e 0x259c0fc89830ac2 0x1586136877712b6 0x18843df877b03b5) (w 0x21ac0ba85610d36 0x259c0fc89831776 0x15743308421070a 0x229c470895b09ca)) (q (w 0x7e44c188e118a6 0xe160328a8283b7 0x157611682330a55 0x45a2b0c0290689) (w 0x9d4590456380ca 0x1ddc21e89248fff 0x260c6a581db1296 0x1ae20edc8e103f2))) (q (q (w 0x135468e41f9807e 0x1dde1698b8889ab 0x21fc355834f0851 0x1a441738cc6908f) (w 0xcbc1cd840c90d7 0x7b438287aa8737 0xd341df41ed8ab6 0x1a8c0f68743154e)) (q (w 0x1e2c32f83f5000e 0x1c3c3b6849083db 0xf34048835c877f 0x1d0a056c36f015a) (w 0x347c27783b108e6 0x12461fa84f3084a 0x238a387c5730c8d 0x18d4612865d1706)))) (q (q (q (w 0x7223b6c61511d2 0x18b432348a7855a 0x21544ff88cc91c3 0x24e635481c8924b) (w 0x1304314898706ed 0x614658494b897a 0x1c3e168870e92b7 0x1ccc05c8c1906a1)) (q (w 0xeec1bb87430d56 0xfc4da8a150c52 0x25ce5dd886292cf 0x21724bfc1db1741) (w 0xb8c48b49839776 0x15f429f85e6922f 0x239c64488329317 0x2c86644884e95d3))) (q (q (w 0x1db64738cd90ed9 0x2ad436680030209 0x11cc1ca831b1a06 0x2b245cc8a5a9707) (w 0x2ba6574880c9733 0xa525c6c1db1719 0x13c25d0c6271836 0x306e06b847b0916)) (q (w 0x314e2ad85590f55 0xbe262acb211051 0x18bc1bb42f98c62 0x323e33586690776) (w 0xd342ca8a3d1569 0x18bc1dd83be99ff 0x1a8268dc6690cd6 0xc6c34f80d702d6))))) (q (q (q (q (w 0x2ba4458416b8166 0x229c1dd87108d3f 0x30242f68b110cca 0xec40a784f2914f) (w 0xaa43344ae9991e 0x2ba46814d1d8c62 0x33b2574cc0908fe 0x76c5384ced83b6)) (q (w 0x122423c874294e3 0x15f429f85149a4b 0x330e66188d89a57 0xbbe17782f30df9) (w 0x4dc60d83bd02ad 0xe5c32641378276 0x1a8c6928163081a 0x109401081f88277))) (q (q (w 0x1ed4500865f081a 0xfd43108b6d0f6e 0xfc0b541f98636 0x1efc32f877b084a) (w 0xfd43108b6d0f6a 0xbce0ba86a082d7 0x19fa0b5c16b03f1 0x20aa1dec16107a6)) (q (w 0x2c9405f43d38322 0x306e34888d8964b 0x34b6474868511b1 0x34c631a8b1910ad) (w 0x10a2699cbf510ad 0x1b2c1dc84c3020a 0xfd40ce800706ee 0x1b2e06480db0636)))) (q (q (q (w 0x215a69ac5fd0a21 0x7f269bc8e91776 0x76c4d841fd83b6 0x24e0ed80929363) (w 0x1f12561c1db1585 0x76c2c847c583b6 0xb860ed82e08b23 0x2aaa57bc1db15ed)) (q (w 0x76c5304aab83b6 0x2abe0ed8aae94c3 0x2e9a180c1db0601 0x76c5d54ba783b6) (w 0x20de0ed88369757 0x2962005c1db0015 0x76c0074a5983b6 0x460ed8010801f))) (q (q (w 0x3102610c1db1841 0x76c6384c4183b6 0x226e0ed889a98e3 0x50a678c1db19e1) (w 0x76c36c414383b6 0xee0ed803a8db3 0x1b52371c1db0dc5 0x76c05b46d583b6)) (q (w 0x76e0ed8250816f 0x5fc1bb838d09e9 0x8418d86c30d56 0xc6c05986a084a3) (w 0x8418d8ab49a73 0x350e2408a7c9a7b 0x351645e897312c5 0x213a6a4c00b0f65)))))) (q (q (q (q (q (w 0x1ae26a5c82b1776 0x297a6a6c31b0206 0x19326a7c9550c32 0x2f325adca1b16b6) (w 0x1a9c16d46438c86 0x1a9e1d286e285b7 0xa1c2fa82e315ee 0x20fc13680e9051a)) (q (w 0x2f3640c88bd12c6 0xa2c37183a5155d 0x9b431a8d51960e 0x355630a89631aa7) (w 0x25846abc44f1255 0x19ea6adc8271ab3 0x18d42d28d5d94e2 0x20a44138d5f8d0a))) (q (q (w 0x1dc26b0c80b1032 0x3c3d64d638022 0xdda6b2c00b0022 0x2fbc061832f108e) (w 0xfd463e840f081a 0x280432f88dd1acf 0x12c431087b70f6a 0x2cf26b4c80d0956)) (q (w 0x103419784c70772 0x2804467865f081e 0xfd431087b70f6a 0x1bd40f4819e898f) (w 0x14ac1a786a91272 0x24e259ec4f9138e 0xd4c0f482310e4e 0x2d4423879f167a)))) (q (q (q (w 0x1c4c3c58c7d081e 0xfd43db87b51402 0x18843da865f09f2 0x2ca447341e984f2) (w 0x7a431087b7134e 0xdcc1ba846511ba 0x7a66b4880d098e 0x35c063834f0d45)) (q (w 0x197c20787430852 0x1edc3da8a0117f6 0x269c5ad423187ea 0x33c57c828686a7) (w 0x164c5af43738182 0xfb42a685e503be 0x1d4c3c584f911a6 0xdcc46e83f5081e))) (q (q (w 0x226c0f881af04be 0xdce13688e30d16 0x193444b82050dd9 0x3444d38bfb1436) (w 0x159c3108a7d0f6e 0x233c47388d906e6 0x9e402e84a9101a 0x7a647481e9096a)) (q (w 0x22c4102c2a11019 0x316062840e86e7 0x1eda0f4c1e906e5 0xd4e2b3862106a6) (w 0x45a1bac0c114f9 0x22c406c88330312 0x234c06080711a6e 0x239c44981e91a86))))) (q (q (q (q (w 0x113c469446590ae 0x7a42328a1c898f 0x119425a8a1c88cb 0x186465d41e983d2) (w 0x1bb60db854108cb 0x3522393c5a91701 0x144a3cfc011001e 0x225e2a081b30b02)) (q (w 0x2194665832d0dd9 0x2cf61fa84b510e2 0x14525adc1651115 0x15040d98b5f8b02) (w 0x224c06088949703 0x2fee0f488db06e6 0x29f265dc6dd11a5 0xc1c36a4bfb97f6))) (q (q (w 0x352642b88931a6f 0xc1c4ff85ff0cf5 0x35245c0869b1ad3 0x12d46658857065a) (w 0x12a430f83f509ca 0x332e46d88e71126 0x5826a4ca711769 0xc1c4ff8be10d8e)) (q (w 0x35ae42b86c7975e 0x7a44748ccb1439 0x29b441941e997f6 0x203406080cf17f7) (w 0x332e0f48a7d06e6 0xc026b6c8ff181d 0x31b631a8c2d18da 0x35b463688ff11c5)))) (q (q (q (w 0x19040b2818f0fde 0x187c210888b11d2 0x6243634c6d89ca 0x22c406c88331adb) (w 0x224c20480c118da 0x12d442b8a7d11d2 0x31b666581e90952 0x35be30a8bab14bd)) (q (w 0x173c4034d718182 0x196432d8611154a 0x357227bc4f70c6a 0x330c53b84f705d2) (w 0x35c445880d91066 0x236431a84a90182 0x25c0ae816089ef 0x23a427b8a7c812f))) (q (q (w 0x31b40f48d2d1996 0x2014069885482bb 0x2304061884683d3 0x25fa27bc3f51016) (w 0x201e14385cf835e 0x102430f842108b1 0x300466d445989ca 0xd2c27c8429154b)) (q (w 0x1c42a6836f10ce 0x2eec4298b3d1306 0xf5c1c686bf0de6 0x197c53e80c1096a) (w 0xcb45f787b50f16 0x18843db8a01081a 0x139430f869b07ea 0x33ac3f546bf88b2))))))) (q (q (q (q (q (q (w 0x214e03e80348fd7 0x5940c3888b0fd5 0x108420486bf09ea 0x18843df877b0182) (w 0x1164272861f14fa 0x31fc46046bf82ba 0x6244fe88fd038e 0x232c42a86c7060e)) (q (w 0x12d425487eb853e 0x2cf653e805d0182 0x2cf2600c2cd0c99 0x1afe0ae84590d7e) (w 0x226c1838a8f160d 0x12a4151826d100a 0x57453e80c1096a 0x151c2324a8f8d7e))) (q (q (w 0x6bc5444465836e 0x21b4038854d1136 0x345443283531306 0x2a3c1368bbb112a) (w 0x12d4254827900ba 0x2a3e35f8a7d0182 0x13dc41382cd0c91 0x256c41344f78546)) (q (w 0x13dc1bb838d130e 0x7a4183867b0c4e 0x2fbc3da865f134e 0x1edc500840d0042) (w 0x1fac53e83f50c42 0x12d42548a8f00ba 0x29f406084ab0962 0x94227bc6bf02ba)))) (q (q (q (w 0x213c0638231189e 0x25bc445818912f6 0x22bc41483ad112a 0x102413c8d1509ee) (w 0x12d4272861f0842 0x1ed43c58a7d0182 0xfd420687bf0ef6 0x18843db8a0117de)) (q (w 0x57425884ab0546 0x1afe14f88cc84a3 0x9460ae825109ee 0x1fca27bc2a3104d) (w 0x1bc1b747eb80d6 0x2c0078d6292b7 0xa1c10f86dc951f 0x1a2c44d81af04be))) (q (q (w 0xd4c40988230a9a 0x9b440c88291036 0xa8c0ae4b3d912a 0x12a402e8b3d18db) (w 0x332e53e80c104a2 0x8c45e681af106d 0x9b413c8bef12ae 0x34b63db8a01020e)) (q (w 0x2ebc3a481bb1135 0x37441c80b1032e 0x41c13682790182 0x357411889209abb) (w 0x34b422789270d16 0xee421183770d8a 0x845f782510952 0xfd4665805d081a))))) (q (q (q (q (w 0xd4c31087b71402 0x2482118ca7d0182 0x203c696c957089e 0x9441188297038e) (w 0x332c13687b50f16 0x332c1288a1f0c42 0x21942618d3c8463 0x2254118896f1776)) (q (w 0x280420680c100ba 0x29f41fa86210f6e 0x247a118cccb020e 0xa2c30c84c3889e) (w 0xe5c32682bf1a9e 0x9446658231065e 0x10344d38a7d0182 0xfd431087b71402))) (q (q (w 0xa8c59e423184da 0x2cf653e80c100ba 0x351422789831259 0x9e411884bf167a) (w 0x8c60ae82510952 0x2cf640c80d31179 0x332e151829f1015 0x202a69ec23102ba)) (q (w 0x113c45b4d458546 0x8c46aec8bd1a9f 0x57414f8d3d04a2 0x34f66ab88268463) (w 0x944118896118da 0x9462d48aae8463 0x31b62a0857d0a29 0x18d453e80c11aa1)))) (q (q (q (w 0xa8c13686151052 0x3546118815d0952 0x14226b1c44f1071 0x32dc4574d7189f2) (w 0x1a9e31a86a6996f 0xeb46b9c3030531 0x2abc65b81cb0d4e 0x29f4060828b160e)) (q (w 0x18542548421096a 0x1a146b74cb784da 0x32dc50f83751aaa 0x32de11884a91aa2) (w 0x354641180d3118d 0x2b6c40180d91015 0x22fc069881a95b7 0x1fc040858c9aab))) (q (q (w 0x20fa040c14b0cba 0x1f921e9ca7907a6 0x5940c58cb107be 0x586124816094f3) (w 0x1a0c33f8d5114f2 0x2b6c0f48bf5060e 0x29f425a86350952 0x231c3418d6894f3)) (q (w 0x12d4254829f10aa 0x59447f87ec9aeb 0x224442a86c7031e 0x30453c8d75053e) (w 0x12a425a82a314fa 0x1b1c6ae8cca8d8f 0xa7c0ae8231196e 0x57465b86bf02ba)))))) (q (q (q (q (q (w 0x8c63538aae82bb 0x34c2363c6151aa5 0xa4a3b6c76d0b26 0x1634538837b039e) (w 0x2bac32e81af036e 0xb9c5258acb184a 0x23fe30a863504da 0x1db447f82a31005)) (q (w 0x11c4254805d1a26 0x139c2418481096a 0x57431087bd0f4e 0x352c6448d148edb) (w 0x12d424084830eda 0xa8c46c476d82ba 0x8c253cc76d1032 0x258430a8aeb05ca))) (q (q (w 0x41c2e78bcd091a 0x574254889f14f2 0x245a118c26d0eda 0xa8c41949178e36) (w 0xa8c3a84a799006 0x1b5653886d4979b 0x2be4612ca7118f5 0x1d4265bc26d05c6)) (q (w 0x201c0718d15948e 0x34c61368cb71336 0x201c1718c2515ed 0x34c402e480784da) (w 0x1eba698c15d091a 0x34c41518d53948e 0x17440380e301e2 0x5742468a7904da)))) (q (q (q (w 0x29c457b8a4e94f3 0x3a44034a4f860a 0x17453c8a391a63 0x29e63b6815d091a) (w 0x28aa6bac2a311cd 0x28ae30a86851756 0x35866b08d5f1ae9 0x29e46b08d5f1aad)) (q (w 0x574238876d0462 0x62c0b042318952 0x164c2e382550fda 0x1a0c33f87a7118e) (w 0x2fd418386350f7a 0x232c45886211062 0x120424184e710aa 0x8c40ae84a9096a))) (q (q (w 0x202c15188b082c3 0x22f46a782310edb 0x35120b0c23102c2 0xa7c53b42319a9e) (w 0x353e14f88d894f3 0x357e12d825f03f9 0x20320f0c54d03c2 0x35de1508d61853e)) (q (w 0x62442b4d7982c2 0x35ec6b588929af7 0x1d441838a529ad7 0x37c073889310ae) (w 0x120c14f88331ad6 0x12a46bc84b502ba 0xe0c0994d6b82c2 0x35ee12481338b5a))))) (q (q (q (q (w 0x35ae6b58d4f02c1 0x35e26bec18d10ad 0x58414f8d6b098e 0x18640db8aea82c3) (w 0xc0c17e81fc9ad7 0x336a6bfc71b1af3 0x113c4964d8189f2 0x258c47482a31052)) (q (w 0x360e0b0815d0902 0x23a26c2c29f11d1 0x58441482a302c2 0x120c59086be9b0f) (w 0x360c4cb8d8711d2 0x361c50f815d02c2 0x6dc040415d82c2 0xb9c14582870bfe))) (q (q (w 0x3f45b640818c2a 0xe24410816a82c3 0x2d3c4ef416b9a86 0x336464b80c10713) (w 0x325e0b08d129643 0xe22590c26d1642 0xdcc1368b21019e 0xbca0b5c16b101a)) (q (w 0x13bc010803f1042 0x1dec2068bef084a 0x1efc0598a010cbe 0x2db453e87b70f6a) (w 0x5ae1fa816b0c42 0x17464b88ff1065 0x22c4241848108e2 0x200a179c16b101a)))) (q (q (q (w 0x174405882711fe 0x120424182f30546 0x5ae0ae816b08e2 0x36c69c42f3840a) (w 0x5ac14f82f28713 0x13bc0bf81f882d7 0xdba179c3f5081e 0x234c03888218a9a)) (q (w 0x2c861eb832d0696 0x3043bd8b5b09dd 0x10243108a7d0f7e 0x2d6e272861f0842) (w 0x2a6458a83cf09bd 0x2c5624c8bd69533 0x26c264bcb5b00b9 0x30344718d138b0a))) (q (q (w 0x13cc1ef87ee981b 0x7726a1c165032a 0x17ec32e821b042a 0x37c3a881cf052e) (w 0x20b4174811701ce 0x1dec36a8c0d1a86 0x108420486210f7e 0x20cc31a84e50c3e)) (q (w 0x1204241889311ce 0x5740b58c9708e2 0x179c11e8aae905b 0x160c1f483db0cae) (w 0x16a42f1423d8c2a 0xe8416f8aaf1abe 0x18d42c186550cae 0xa7c17943db8c2a)))))))))) (q (q (w 0x1efc3bd87b71402 0x34c446542f38c42 0x2242606c8ad109a 0x2a3264bc82f1912) (w 0x231c45b86830a9a 0x13cc3f683d707be 0x344a6a1c165032a 0xcc445f4d138d06)) (q (w 0x197424886a30b16 0x21542fd81750202 0x1ecc0e789fd052e 0x30407380df0822) (w 0x1b541748d431116 0x187c210840911fe 0xfc083831b09ca 0x23fe31a83f5084a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(21,125355601207437),(25,4685909879624235917343),(29,626471413061253009553180926109),(35,113260906135695),(36,113263121064079),(41,2435051291319650533380),(44,5030552625516973389041000359534712),(46,168),(49,62871559003799854209179781),(64,5132043907440328161146202114654353),(67,4482939936853616213817596201468037),(68,887303695062114436),(71,12617996332616565121031),(73,4422080338314117699579800034803847),(75,549711271537550549223010877575),(76,131401304367238),(78,134152565792805),(86,38551952828461553868751357334133022856),(91,139105066647721),(98,462801633149624998881229773164897578164230),(106,628946386445513113324024627374),(138,1556667),(144,1117020816061833336),(153,39881687919145557218458581319036321934),(155,26125523834747035747821853432657438059536396206086),(157,34714455183451492273136392673824199585133949403140),(161,549711874266461908909627220116),(164,7564052382712138514580),(173,552187755488861408068214431892),(174,38085627907365398196707413),(176,36573843389496063554740249),(177,3791296842547965798877896812522907600360095748),(181,5172390820788746621075516742623317),(206,15089819494550180372486),(207,161631296610310),(208,1098994319703179412),(209,309514329740850469241991987222),(213,1315079681447600132),(214,1315106069726666756),(221,99517413433477),(228,1819486138784964626),(237,42208120929888281591166926994231599261),(240,72845197060661489580671112),(244,6641539518845151330325),(246,309052791132707841708386536293634101717952687639674884),(247,1806001728584532012),(250,18777597050402363529304283675741339692),(251,1135011021691650204),(252,20106683039606168241013103835897593877),(253,21104030009139818081447655068085469228),(254,12483674284),(257,500916249433740747871160036878566971506754),(258,83571004407861),(260,1315111018065862660),(263,130870204740245898366582796),(274,13208337187768912715823),(276,1753254225954763819422961832527388271059811970501207703556),(280,1013408880325566516),(283,130870278536229392593764366),(286,633901773896662857965731651765),(287,1482927),(288,122057536045215),(289,16040575151),(292,16108085391),(296,9408979020804787773621),(305,38388006967746293205024828),(307,8892402627796626940069),(309,1459221259950268420),(323,103366241058964),(328,1556661),(339,38387564200851427920691238),(344,3910970977696532979718),(347,38387896215219308503482400),(349,73752813785104041485967507),(365,262462633392378466706752110620),(368,139100905914525),(375,14610298723676822274079),(377,2454429082889943008314411484454936),(380,1720444882952609823),(384,9445881505701738938527),(391,888879336213870784220666568769),(392,38388006895679902000398401),(397,548888),(401,222108194734179),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,314466089824205014045408100372),(410,1468220762757849127),(417,8560320698775009263749),(418,954875284611965060),(419,1026932878649892996),(420,1026937276964839556),(424,1468229558850871302),(425,448179029088864416904633950300),(426,29319808824936074953621524),(427,117661570236615),(428,113263121064070),(429,117661167575174),(430,117661570228358),(431,604181237950603220591672991878),(440,4605276765716465124106420426129301742576713772),(441,98966248038464),(442,5497674726701137584213),(443,15053020595190753755202),(445,112709740839044),(447,8032705744873831698113613118668866),(448,113809252466820),(450,761196308493181061),(451,120406322233476),(452,25691629156803867679301638),(453,136901815607429),(461,881516070503235683983752314957),(466,16040476847),(468,1008926177124515936),(470,1144031963700273247),(471,138554573168781),(474,32154285007306824286073148460228420721737407512608),(478,77078245372382394145046687),(479,2515281263158786803703400460992540),(481,126941269766614630185615374),(489,725163659088871452),(493,77380661434357069687201961),(501,72845344589573134576918664),(507,262468981064678267941168398340),(515,2292182188181463838263381710028846),(521,63140865368410444705342629295335899156),(523,1711437685778645052),(524,1540285504695230486),(556,684613670324068437),(557,42540326499454122751438858546780045464),(561,1531276106215890964),(562,8449514117048363720852),(564,1270082716897075218),(584,65803926046316848081239311119546859552),(585,262463237744553761983627837444),(599,12986944727639021322271),(609,125359426314340),(611,15100747840),(612,2555846082063747991168796903096350),(618,140204712927391),(624,1144037465621446814),(625,9408979025203169960124),(632,262470492037476332790507159556),(635,1134990677303566401),(637,1148557009912430780),(638,1868003),(641,7708157486397782161131526119137362),(647,9335047910074916995096),(650,1062977070777794724),(653,314473646385412919117069566022),(663,272378244514514778272773226518),(681,1044931881915957257),(686,13208337187768711503919),(687,77380144857966262361653417),(688,954875284611965065),(689,761196308224704645),(692,1032553218108844285700589854768),(698,13429788193594314358860),(699,33853944789819434383802372),(700,13429788193594314162220),(701,307042076661112988414421516332),(710,1080994217999302828),(711,815235655193903188),(712,633901471333153050184327233708),(717,113945944521174806136946767),(721,14295171096),(722,9408979012007419617453),(726,131957436039342),(727,12987070831177568362525),(731,5192923329947888899567644306800796),(742,1013396238090010760),(743,140199880630437),(761,1927607717301207090),(763,1022438075987951764),(793,14905536733288342437946),(799,1144052860663316666),(801,1022576255403432186992227033138),(805,8560149533948669903012),(813,1153060608667254972),(815,3383639),(819,881501563393400308432514744324),(822,7748766872050519959116362566647870),(826,272378244514564324466885181462),(827,9445881521099331322062),(846,1751936540138848260),(847,558481541655920664),(848,19948382936384840604368900),(849,1787965337157812228),(850,1896066026362781716),(851,9408979010355333554348),(852,1823994134176776196),(853,1842008532686258180),(854,945855437886095507),(855,15385147558010427047996),(856,9187541525778134745284),(857,1535796199658586172),(858,3547445),(859,1711437685778645084),(860,163423802254450953630540414980),(861,2400525),(862,15089778950056423038980),(863,1144013269855313985),(864,3350799),(865,163423802254450952530827460612),(866,3350805),(867,1148557008100040852),(868,3252503),(869,465523892145839736004465362548103865081862),(870,3350807),(872,227806659927586938473215590408),(873,3547417),(874,17114169513),(876,12752093353),(877,3350811),(878,77380144848956865694474416),(879,2048751176628746425861783922286597),(880,3547421),(881,1148555359906676908),(883,9187564043771103379480),(884,3547423),(885,3252517),(886,8892362075606959333524),(887,3350821),(888,106390084249006641368277023),(889,3252519),(891,3350823),(892,8117526774614708363397),(893,128452426897000134244352014),(894,1783483730447679532),(895,32038858743756181790359570),(896,14905541226988472623148),(897,1842030525603495980),(898,1801471740275482642),(899,14352044320389790793794),(900,14499618272979467206722),(901,12618144951404268347417),(903,14020088513049668362285),(904,14942340130748496445506),(905,1878068121400131634),(906,9224471039422963794069),(907,11400650838089163833364),(908,138555176460412),(909,125906229502109),(910,3252537),(911,1896082519909613618),(912,1032479775865302696979031826468),(914,14093884496543895789647),(915,633902378027477224909459292335),(917,107598235323386771133341701),(918,3547457),(919,74961960898083664220594296),(921,3252551),(922,1607835650211070020),(925,3318087),(926,3318097),(927,75564874335441879278198931),(928,80273342496875),(929,14610298737421724516418),(930,92368775725188),(931,1026900988382969956),(932,109960961769604),(933,954843394345042004),(934,277330608654923736974124138512),(936,80273342496832),(938,2941269),(939,38386973855493776128655380),(941,38388007008281438160666684),(943,9335151503865624019122),(945,12544222866021097578525),(947,3514711),(949,262474119257666047147430658054),(950,98966248038452),(951,107598567378292548068548676),(952,1134987379439861884),(955,14020088513048594620445),(957,3514721),(958,1098981675319402643),(960,1143994578694602878),(961,15385052987366054699085),(962,3449189),(963,3481957),(964,77380144830940816776732848),(965,3383655),(967,3449191),(968,3481959),(972,138555176222744),(973,1080944183911415920),(975,981897982156111924),(977,3121521),(978,279807698323500495343442067494),(979,3481969),(980,963850593599782998),(981,1860053722890649650),(982,80273342496870),(983,684627416702812184),(984,1008886589873487968),(985,810728206269186100),(988,4612231011163079073852),(989,657604719426961424),(993,4686022487208448499743),(994,636377351706831180215142916232),(995,1117012568181407864),(997,3023201),(998,945894393560867997995703771230),(1003,3137877),(1004,633901773896676373164203933900),(1013,900812844475424784),(1016,1148555905836744852),(1023,945843343459516563),(1027,1148517422124474516),(1028,1031423832416821381),(1031,13208413748962578186278),(1032,1031423831812808851),(1040,72845455382648460856860808),(1046,5172326446394993095449676016689216),(1050,75564874335441879278280851),(1051,17114218668),(1059,8296352310013454361379438493581316),(1064,38388007003775639375847453),(1065,59243416400319521383055493),(1068,959366238378950809),(1069,711649014467035166),(1077,76473782561672965406498973),(1082,846776246755074181),(1083,8560081978854747472005),(1084,12752216230),(1085,484579372508127609298420768501293839138852),(1086,314470019275912684102266372134),(1087,15089828501747556081668),(1088,1103479775576621203),(1089,1139510222869700741),(1090,1148554810553671912),(1091,1148554810553671849),(1092,1067469673342738564),(1093,614085967227608355171911016596),(1094,1148554810553598177),(1095,14093884498193632993367),(1098,125906229469332),(1099,9003096601389706879145),(1100,13134590746619634556964),(1101,1153061707239014572),(1102,1135032458544029763),(1104,314466089639706037113791438870),(1105,24093073512),(1106,12986944727638283100185),(1107,63473212897509327714118340331534966802),(1108,991299),(1114,1080962875139153972),(1122,14093884498193834369118),(1128,12544348973408069525524),(1136,1711436585125773371),(1142,1139510222869659781),(1143,73753035317191154666340501),(1144,109959283810405),(1146,8855464092651978825812),(1148,131949516365925),(1149,8560194566646207381637),(1150,810733703222796349),(1151,1186378361069559169122581423398677501962433738849643613644960909656087),(1152,116009819324548),(1153,122105677222655503525879852),(1154,14093884498193834369086),(1155,15680218908594258329636),(1157,6567833611745679736967),(1159,1116972980930379896),(1160,125906229428372),(1161,1747442840008957956),(1163,66497598579374392717058196),(1170,810745797917704222),(1180,19949416080169151068422148),(1189,8458775002182810373307018299220034),(1197,70125372288515545213771921),(1203,37726427281082836050871614029663561755464193728516),(1209,1148541062429278238),(1215,17114243244),(1217,140201155797022),(1219,15385147574503235821645),(1221,77380587593330982452273328),(1228,12618036870511105556559),(1229,846776247090651269),(1230,1720444885033271358),(1231,1540282755446382614),(1232,1878069770868924493),(1233,1720444882952806462),(1234,3416421),(1235,3416445),(1236,37782916796576829731733536),(1237,37783433354953239219109920),(1238,37783433323428041827393568),(1239,1153061709319389359),(1240,9445881522748330311837),(1241,5111771407403501709985380635541640),(1242,3383679),(1243,3137917),(1244,1715941285204574270),(1245,38388006850642804872568861),(1246,309521886228302930912586989648),(1247,8191336257910083821710),(1248,134702322122872),(1249,1157564209166024768),(1250,1157562001754161216),(1251,13208364209916567396422),(1252,136901277941812),(1253,98964100251700),(1254,16711360596),(1255,10268639316),(1256,8053751832),(1257,10268639328),(1258,136354542592120),(1259,136349710483552),(1260,8053850136),(1261,25703686248),(1262,14020088513050473963580),(1263,3468402264857574031380),(1264,309521885674788004414347255828),(1265,1157562001888608320),(1266,140200550858782),(1267,9445881522748867182780),(1268,29319919505397767626555414),(1269,3137889),(1270,314473646385412920766806753312),(1271,8560320698775009566884),(1272,10268442708),(1273,240188780329896536974230421536),(1274,123709420675158),(1275,1540285504695230534),(1276,1157494381789249600),(1277,66498779337639292866560134),(1278,17114120351),(1279,17114218655),(1280,3416405),(1281,2892117),(1282,128101158518848),(1283,15637184576),(1284,10268344384),(1285,801728155047936024),(1286,801724305011621912),(1287,29319661241973535297241117),(1288,29319919527919614859722784),(1289,97867206213696),(1290,1720444885033402462),(1291,1927609368179343420),(1292,3449173),(1293,126035128867289459990429732),(1294,10268442688),(1295,139648245416032),(1296,86871687036958),(1297,1720444885033402430),(1298,9445881522748867313852),(1299,6863004042621361627236),(1300,136905305038960),(1301,1148557008301686965),(1302,8412724170455587283040),(1303,38388006967746293205024816),(1304,689132662241525788),(1305,98966315139124),(1306,314470926191642825358326612016),(1307,76473782561661419192287373),(1308,85772175409180),(1309,900804048113532980),(1310,1720444884026613847),(1311,3023207),(1312,136905640345652),(1313,9445872508951536042172),(1314,262470492037476332793191841836),(1315,11946762375),(1316,134703597158452),(1317,139100368904339),(1318,1098995419684708499),(1319,9408699764637844086932),(1320,1458239),(1321,12752068743),(1322,891805644482478215),(1323,1153060607123431581),(1324,77380587606836832189685934),(1325,14093884491596093440062),(1326,2007206),(1327,134153036538004),(1328,105015844151461),(1329,9445872508949925167261),(1330,10268639318),(1331,12581165904211053658180),(1332,257522057164249056065618214932),(1333,8855464059666629992472),(1334,139100368904340),(1335,12752117929),(1336,17114325164),(1337,3514709),(1338,140204713124072),(1339,725165861937872960),(1340,5940558740996733272117),(1341,3449209),(1342,4464580490782332067860),(1343,1720444883154198590),(1344,1032498818955718821412696924228),(1345,720662262310830213),(1346,22885113960),(1347,115457101719126400442097726),(1348,8892375573760652378248),(1349,77380144848956864553394345),(1350,77380587593332631719485609),(1351,1135026966690889852),(1352,77380144857947019029061768),(1353,4686036011203080978492),(1354,14020088508101866258492),(1355,14093884498192089227295),(1356,633902378470176560832933511326),(1357,9335097462319832473764),(1358,711652310518341665),(1359,3449175),(1360,3137879),(1361,13208422760010325221414),(1362,108209708009455645025157143),(1363,31240779577655527425639675988981227375052806209540),(1364,12544222866020157857817),(1365,623995533130310267332200071364),(1366,76171182140357687318487176),(1367,139100905971886),(1368,37783433305411993916112928),(1369,37783433305410893599178784),(1370,262473514794756239832709087236),(1371,7708197100478707265419444872511524),(1372,136901345706132),(1373,12618144956902162448454),(1374,1589821251701588036),(1375,106390158035979087915786269),(1376,9408938480160461963411),(1377,134152566595732),(1378,1724931989905834064),(1379,3121495),(1380,945894393560867997995703713830),(1381,139100368904325),(1382,140754200363189),(1383,1711437685778513980),(1384,140754468937960),(1385,1535780805556273184),(1386,38386973855493775927328800),(1387,1031427680908943508),(1388,12987016787982039646225),(1389,810733705034899477),(1390,3121493),(1391,114860497212360430753120276),(1392,9445818460800285515857),(1393,140754200363237),(1394,1080989268317282413),(1395,8892402627796626964589),(1396,4549872030445510235590201543533733273726607383),(1397,134153036538020),(1398,9003029036947587162290),(1399,13422207001),(1400,37783433282889047305846804),(1401,37783433354950489835978772),(1402,13134635782615975370820),(1403,103915996954781),(1404,851279847052804124),(1405,1711436584052219964),(1406,279807093712985204192258031633),(1407,9482747975546707083364),(1408,1157565308677881968),(1409,900805693085523989),(1410,1098981675319574661),(1411,1098977826827509908),(1412,8560140525649903517832),(1413,8560081976655388778629),(1414,314470321470415540720478142508),(1415,85768416796697),(1416,1720444882952634419),(1417,1482815),(1418,9335047910078071152704),(1419,12618144956902162473030),(1420,1148555359906676895),(1421,2007230),(1422,9445881516150522241214),(1423,1126034062429560979),(1424,72844016320373599578398784),(1425,38386973832974677473402909),(1426,628937015609960920239196766355),(1427,72845455238512379174199438),(1428,14020088513050473963612),(1429,29319845718422572300247071),(1430,15790975944126590918748),(1431,76171329507116654844412052),(1432,314474553079800153585719427120),(1433,9224471039423098011795),(1434,14093884496542821785631),(1435,1535796200598110268),(1436,136901815607460),(1437,12544348967910376710169),(1438,8264952076524132671509),(1439,14093884496544566927454),(1440,12544348966810663755796),(1441,2150128559605231334346751075393563),(1442,3137895),(1443,139650795937950),(1444,3121509),(1445,1031423831812767891),(1446,15975024496765919461384),(1447,6567608391626700038167),(1448,37783433251362199170162708),(1449,38388006841633956014825492),(1450,38388006850642804537008153),(1451,1458215),(1452,13356122247),(1453,3428106069242997031021915797119061),(1454,841876607301413200737071677508),(1455,8892375604548789969060),(1456,13208422760010325221446),(1457,11946500231),(1458,703177750965524787600768081940),(1459,38091780385586974664184160368549709326000882597894),(1460,123314603042287727034376258),(1461,4464580491881843671062),(1462,4464580491881843695638),(1463,9224227824150619873437),(1464,1724930340168572950),(1465,4686036011203080994878),(1466,9445872513900143747260),(1467,1080980467325198420),(1468,38388007003775639040278559),(1469,1535796200598241372),(1470,124807187701924),(1471,124806717800596),(1472,1085493417432424617),(1473,144296340892049234050952912644575064154118),(1474,1144019321397559454),(1475,13208364209916231598147),(1476,14020088513048594579485),(1477,1031423832416747653),(1478,139105066721452),(1479,13208364209916567396390),(1480,9372067511108141121694),(1481,37783396443444095414935572),(1482,37783396443445195127889940),(1483,27918278760),(1484,115465624213973144286584926),(1485,64079746868077093224218708),(1486,111225861386506744800010288),(1487,11946737727),(1488,1720513058311233630),(1489,13208413752811003355174),(1490,38388006850641155605127190),(1491,139654352773268),(1492,136904835899456),(1493,1153061709319479477),(1494,6494006103054195196039),(1495,761196308224704647),(1496,12986944727638752878617),(1497,12544348966810663952413),(1498,9445881516150320775340),(1499,1134992874849968189),(1500,1135017067729657917),(1501,17114243231),(1502,968373436022988947),(1503,968373436358566035),(1504,38388006895683750760792096),(1505,4685909893919564873760),(1506,12987079838376621506589),(1507,12987079838376621940768),(1508,12986944727088862855199),(1509,314466089898014508338383159316),(1510,657599221734514713),(1511,9445872510600199241915),(1512,1026918033095172228),(1513,77380587633871627382005948),(1514,13208440776058035019846),(1515,119860593524800),(1516,435807185773826451725500874887),(1517,12987016787981436035104),(1518,9445881516149314142367),(1519,111225861386506744800010320),(1520,761195758468890769),(1521,12987070831176964505632),(1522,14020097521898996146236),(1523,208915598762076),(1524,1711436584052031547),(1525,1711436584052023325),(1526,1720444884831576111),(1527,186923151433795),(1528,479138177930515798609932275562850868928544),(1529,1148557009375576286),(1530,1153061709319749791),(1531,1139542110049312935),(1532,15385134053259932745778),(1533,1139510221459685404),(1534,1711436584052072507),(1535,114861087508177387602452557),(1536,14020088505352482988085),(1537,886471457437845056170932953120),(1538,13134568226422474448964),(1539,1026940575633997924),(1540,210015244607582),(1541,1720444882952659003),(1542,9408974468818930139164),(1543,1157494381789184064),(1544,134702322122836),(1545,13208337187768912502791),(1546,72846340826363998915141768),(1547,108312969494662),(1548,15237560100670256332850),(1549,1157564208629153856),(1550,1720444884026376251),(1551,981901280825409620),(1552,1148557009375445173),(1553,37887298265750795507885342006801834129),(1554,1148515773259808937),(1555,14021056788617746849869),(1556,2271899778577775274351287710793772),(1557,117110136447109),(1558,1148557009375109293),(1559,981902380337037398),(1560,519972560299795235629690440237428496515116),(1561,9335169515514481582200),(1562,9335151509363249086651),(1563,2535581006341135292622127065735221),(1564,9150670547930928717944),(1565,5192923331156999159598113203921016),(1566,9445872508951535780027),(1567,1148557009912316094),(1568,77380587633869974691815598),(1569,122060220711059),(1570,38388006895683750760775712),(1571,38388006895682649101434911),(1572,122408425186410819356295234),(1573,119688342092277903713206338),(1574,38386973864499874327928857),(1575,13208413748962577801223),(1576,12987070831177568526368),(1577,227056332455986),(1578,9372085499664435216408),(1579,959366236432547868),(1580,8276094662233603991440655548694560),(1581,959376134184804486),(1582,1711436585126035547),(1583,1711471770639106140),(1584,1589821251701587988),(1585,29319919527918515347783700),(1586,12986944728738600329247),(1587,9445872513900143747292),(1588,1117003217701371920),(1589,38387896273767753061204000),(1590,9335137994714465509540),(1591,140204444623077),(1592,959366238379032733),(1593,1080994217999245484),(1594,12544348966810663755801),(1595,9408979020804116619421),(1596,13208337187768711651407),(1597,104465551450281),(1598,12544240884268098854917),(1599,42373645531031202444530924789579612198),(1600,23690420328),(1601,4464580493531580956704),(1602,14020088513050138124341),(1603,1157563659545428159),(1604,139100368904345),(1605,206716307038309),(1606,77380661420845721116459182),(1607,8276168942867201469388755357417534),(1608,959370086871089300),(1609,76473782561672965675294940),(1610,1482918),(1611,1139503074969550876),(1612,77380144857966262831538351),(1613,29319661241973536102719517),(1614,9298257990976441385108),(1615,38387453493361538668937248),(1616,29319919527919614859411478),(1617,37782510954692559136620573),(1618,1031427681311695017),(1619,111225344855152483302244369),(1620,115457101755155197662339103),(1621,279807698175895011507852148768),(1622,36573843403010710727557149),(1623,1026930677478531177),(1624,4464580493531446640672),(1625,309519165960709828213360525348),(1626,309514329740872988338164072470),(1627,77075994684936923921252380),(1628,1032473428562000832011971362869),(1629,77380144848956865694269504),(1630,12986944724889504325663),(1631,1153061709118423199),(1632,8560194582591139020881),(1633,1139532208202579996),(1634,27649843304),(1635,77380587633871626576560285),(1636,720662262310903941),(1637,98966248038465),(1638,1360019),(1639,9150490364358582894712),(1640,103367843513969610435764303),(1641,29319919496391666742583325),(1642,13503584177088541343783),(1643,38388006945224996063715360),(1644,1139514621720789020),(1645,108209708009455645025157126),(1646,38388006954232195318456352),(1647,711647912471830561),(1648,117110136406169),(1649,136905304703000),(1650,15385147560759206117436),(1651,981897982155882520),(1652,117110136324243),(1653,614085967227608350223638888593),(1654,1153061709319880876),(1655,2576128491667288936085707345477676),(1656,77380587633871626241040558),(1657,792726454291046533),(1658,37782510954693660795731990),(1659,37783433305411992103944221),(1660,1031423832416788613),(1661,15385156568508619440178),(1662,7822369832546333794436),(1663,4259615215139240487698559814562109314013085700),(1664,13245334269153927553118),(1665,123314344747336099095494722),(1666,139104932995241),(1667,1139547611097112640),(1668,1126034062563754162),(1669,1153058410181042345),(1670,37782326446705681365180436),(1671,9408979022453182972082),(1672,9445872508950931742893),(1673,9408979020803512574109),(1674,801733652203470912),(1675,1044928033289609351),(1676,711654512695975969),(1677,4259615216966928964569845422441027113862021148),(1678,1720444882952626235),(1679,1585320401457225760),(1680,152464114477142015958780054190553332850734),(1681,636374026533511825297065255048),(1682,119688268305299409180672066),(1683,1044931881915850887),(1684,76775202121113060097900676),(1685,9335137994714801275044),(1686,10268491872),(1687,13134550210374361653293),(1688,1148517422124474521),(1689,9445881522747389509662),(1690,9261364533069216522436),(1691,140199276650655),(1692,1106912743459423043588),(1693,20771337592410081520240230993746149422),(1694,138553565610008),(1695,6235715655576511996049),(1696,1711436585126027349),(1698,810731503931105332),(1699,113263121064103),(1700,1153061708514443436),(1701,815237302916988956),(1702,215417284015135404566960578564),(1703,123153423269941),(1704,8855247886883912065045),(1705,6567802082150308675608),(1706,8412526029114077519893),(1707,138553565847676),(1708,138548733771872),(1709,138546787385368),(1710,98966314942516),(1711,132503634845865),(1712,83571004317720),(1713,123705528360988),(1714,119860593524838),(1715,465562772287855141106436279592508826697753),(1716,140754602934431),(1717,125906699329705),(1718,77077212115997095665803412),(1719,1153061709319413908),(1720,13134550211474074664996),(1721,11745411231),(1722,138546787590169),(1723,10201538613),(1724,12819202207),(1725,4868370107317572902643869789921426),(1726,1013398437381013534),(1727,1031429330176303261),(1728,108209708009455645226483718),(1730,139646433435701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb946a1c1af15d5 0x20c46c1c97f0c2a 0x23fe6068c9711fe 0xdbc0c383ef0fd9) (w 0x440078012981b 0x280447f4c978016 0x197c3df877b0f6e 0x11c45b686210f6a)) (q (w 0x20b417984830902 0x5ae0ae816b020e 0x35a42ff84dd1919 0x2b6247fc30713fe) (w 0x85c32d4c8d830e 0x153412f858503ce 0xa7c0b54d878d06 0x22544aa416b905a))) (q (q (w 0x5745b6482d917a 0x362e1368b4e9b13 0x20326c6c80d1162 0x36346c44d8b9b16) (w 0x50e09381429b13 0x36260b58a1d1b11 0x25ce40c80fd12e5 0x7e407e88071055)) (q (w 0x363653e80c116da 0x1746c684d509ed 0x209a26acb6d12e6 0x30426a80cf1ade) (w 0x89418c44f794fa 0x34e440d881d02d2 0xbb437e80cf05a6 0x27fc14881ff1b1a)))) (q (q (q (w 0x2ff413686d5112a 0x1cb4060805d1b12 0x1a8c3c589a70f82 0x1ed432f8425007e) (w 0xfd420680210166 0x1edc5008bef14fa 0x2fbe0ae8b6d0c42 0x13dc0678685104d)) (q (w 0x29f44b98bef09aa 0x36240b5815d16da 0x13de151881889ab 0x21c643880fd104d) (w 0x200c07180f10f5d 0x2fbe4018a4f12e7 0x6ec52780e310b5 0x73c5f780fd1056))) (q (q (w 0x1b544ff8291052e 0x2db402e848d04da 0x27fc2d2887097df 0x2db45f7826d0daa) (w 0x135423884f700ba 0x35146c4816b02ba 0xd3469644d59b12 0x19241cb862b06ee)) (q (w 0x35c16986ab0c9a 0x103c20680b303f2 0x269c50081070636 0x197c212803f0f6e) (w 0x2db41fa86210f6a 0x227c698883e83f3 0x113c69888388b4b 0x3a40cb891690e3))))) (q (q (q (q (w 0x65e438882f12fe 0x65a417c26d148d 0x12342d2848d08e2 0x25820cbcd5d03f2) (w 0x24aa0fcc89f1b06 0x9b44bf8b070c2a 0x7e41ba85a5889e 0x5ac6c484d5032e)) (q (w 0x5ac26a8d5d02ba 0xfb42a685e486eb 0x227e0e7877090e3 0x7e248bc7670849) (w 0x5ac6c481970b4a 0x32522d2c4d502ba 0x3840768a2b113e 0x7e4238805d0b4a))) (q (q (w 0x362426a819706ea 0x13546ae815d02d6 0xba432e419782d6 0x5ac6a741f98b16) (w 0x8140cb416b832e 0x5ac2638197053e 0x23a40b5c197053e 0x8162408b5a832f)) (q (w 0x213a1bac483109d 0x135606080cf14da 0x65c0b582a31051 0x5741028a1e8b4b) (w 0x227e0b588af0b4a 0x65c0ae82f3143d 0x5760b585a5020e 0x31540ae8483143d)))) (q (q (q (w 0x1694083889f132e 0x330465e415d82d6 0x1afa2d2cb830a8e 0x5760b5819702ba) (w 0x347c43f83b106ed 0x42406884f3178e 0x239a0b5c31f0966 0x17fc51b419797f6)) (q (w 0xa2c04081af010a 0x266c30a82870296 0x21643f894a8103 0x30c068884711b9) (w 0xfd4467880d1296 0x18843da865f0f6e 0x8fc0fe46bf82ba 0xa1c0a281af0252))) (q (q (w 0x23741348846913f 0x88c321857319de 0x227c15f8af90c8e 0xfd444a88db0662) (w 0x11c418e865f0c52 0x9a641984c510ae 0x191e07180f11a29 0x20cc6be826d04d2)) (q (w 0xc744a588d9101a 0x1afc208840f172a 0x131422c805d07ea 0x1edc4c389a71402) (w 0x57431087b50c52 0x21ac04042699162 0x20cc1458d7d0bfe 0x33c30a8cd91986)))))) (q (q (q (q (q (w 0x30446c880d11ce 0x227e0e58d728d7f 0x185452f88af955e 0x1da40288b4c943f) (w 0xddc43f88470d56 0x13e4534832f0662 0x69407b80b111ba 0x35ac5758b0511b6)) (q (w 0x130425e83f50812 0x233c406826d02ba 0x6340c987ef115e 0x215c50f861502ca) (w 0x57a028c15d098a 0x35e452987510176 0x9b45758b05035e 0x2abc6bc8a6e8327))) (q (q (w 0x14445781929457 0x239c42b8615143e 0x116402e86bf11b2 0x9a40ae84c50952) (w 0x2c4c5b940519162 0x1eac29283228327 0x347447082ad0c86 0x9a631489b50cca)) (q (w 0x229c3d585250ed5 0x8cc01f82fb0202 0xeec18e87110e46 0x197c21289b50cca) (w 0xeec388826907ea 0x10442128665063a 0x28044d3865f136a 0x1edc3da848908f2)))) (q (q (q (w 0x2dcc3108a7d16da 0x9a60ae83f50c52 0x3040678193032d 0x65e15e81fc8327) (w 0xa643a881cb0176 0x6bc6bc80b714a6 0x18541368aeb160a 0x154a156c8af143e)) (q (w 0xc8e08781cb04b6 0x239c156816110ad 0x574406819304d2 0x146458805100ba) (w 0x1440ae84b31439 0x1a7c2418b5a82c3 0x131c08388d9040a 0x1460b0805100ba))) (q (q (w 0x58621084091115 0x7740f285410389 0x9a652d88c08327 0x154e57b8d7918f5) (w 0x190e136899b0376 0x1a7e52f8b071455 0x13dc02846bf8c2a 0x1aaa27bc15d0966)) (q (w 0x722470c0c301a2 0x1adc28087ab016a 0x842058ab517fa 0x200a0e4c7110c52) (w 0x210a280c7af0c86 0x34442387ad0c86 0x103424685010186 0x12f432f83f50392))))) (q (q (q (q (w 0x822321c31f0982 0x13e42848505003e 0x2bda104c81b103a 0x49c0c681450482) (w 0xdc1a786431086 0x11c4246820911c2 0x1ed41fa81c9081a 0x12a44d389a51402)) (q (w 0x261c27b84c1097a 0xc7c4a586ef0c52 0x57402886210f6e 0x1402282c05d112a) (w 0xd3c35580b1148e 0xc7c40d881d0662 0x2e54151889504da 0x17450085050822))) (q (q (w 0x197c214831f1296 0x18843db83f50f6a 0x142280c15d00a2 0x131428088050546) (w 0x1a445ae450182ba 0x206173849f0102 0x141613686bf104d 0x190e4bc8a6d1085)) (q (w 0x1afe4b68a6d1081 0xa8c282c5051009 0x1740288501108f 0x822280c15d098a) (w 0xc6c4a581c90dde 0x269c4d287b507ea 0x1edc4c384c1097a 0x57431480510c42)))) (q (q (q (w 0x34445480848413 0x57431087b70412 0x82602e8501112a 0x206c40e8c4f1b01) (w 0xa1c0948a269153 0x6341208af7028a 0xcc444a884110ca 0x252c37b88a9010a)) (q (w 0x10445ca8471063a 0x28041fa820914fa 0x18843da878b0f6e 0x13dc0ae84c50952) (w 0x17428088950846 0x131402e8051108e 0x2f7c40e408582ba 0x206c0db8d2b1046))) (q (q (w 0xddc197838d072e 0xcb401086ab1026 0xa8c41789728253 0x208a0a2c0c1172a) (w 0x67c0f08ba30b2a 0xb7c55782230396 0x3dc0da8025160a 0x9b41a886ab0162)) (q (w 0xddc55a88130c2a 0x1c2439c87110dea 0x22bc6b54209863a 0x13de198881b071b) (w 0x12f4104834f1039 0xfd420484290982 0x201427b878b0cbe 0xe344544501898a))))))) (q (q (q (q (q (q (w 0x201441385010846 0x1c4437a84c50f16 0xc740ae84c1097a 0x5141df81350546) (w 0x29f41ca84b30f6a 0x104418e84c1097a 0x1edc50083f50182 0x144042815d0c42)) (q (w 0xfd40e4408580ba 0x5163148987134e 0xd420e4c4c31059 0x1600280b517f2) (w 0x400f8d7106a1 0x22540e4800501ba 0x197c2148107134a 0x130438487390c52))) (q (q (w 0x12cc25e81070636 0x41400080dc800b 0x103424680050166 0x28043da83f5028a) (w 0x130425e84c500ba 0x1b343628629130e 0x214083831b1296 0x57402886210f6e)) (q (w 0x21740a187488003 0x45c032805b1ac6 0x11c41e9888b089e 0x10240008a7d172a) (w 0x12cc254861f0842 0x21402e815d098a 0x29bc1818a208003 0x1630a8a5f155e)))) (q (q (q (w 0x57426284b31ab6 0x402e8085020e 0x2d66bc82988003 0x35e206ecb951471) (w 0x2abc5298aeb035e 0x113c3d841438c2a 0xc0c0a141458e92 0x28846ac814514a6)) (q (w 0x38407680dd0287 0x12cc00080c101d2 0x21402e815d098a 0x247c22789548003) (w 0x1b246928b66810b 0x18a45b9810505ea 0x26d460587b7152e 0xfd4212803f063e))) (q (q (w 0x2db431087b50cbe 0x35641a680dd82ba 0xf4c44580811a5a 0x1a8401080d71472) (w 0x280430f84210812 0x109401f831f0f6e 0x18843da865f07ea 0x2065b680b3020e)) (q (w 0x1caa042c8950109 0xe6c1bb86ab0042 0x18bc33583bb010a 0x20459a82f70bd2) (w 0x26d43db89a51402 0x109401f831f00ba 0x18843da865f07ea 0x1440008b6d0166))))) (q (q (q (q (w 0x2b5c35f408182ba 0x27c0a2c319057e 0xf842f481570a12 0x32a459a82f70246) (w 0x1dac08286db0e9e 0xec43648d030e12 0x59400f84f30922 0x11cc44586b90816)) (q (w 0x2afc179820508fe 0x1024059808109ca 0x1ba4396861f0842 0x1dec3db89a50f82) (w 0xc7c4da8c0b0f7e 0x197c1fa8425007e 0x45b686210f6a 0x174083815d00a2))) (q (q (w 0xc7c23c89668103 0x160028d588393 0xbdc08086ab191d 0x21419881c9000a) (w 0x109401f831f136a 0x161ca865f07ea 0x2c341da8d2f0631 0x21627c866b0b42)) (q (w 0xbd4331819f171d 0x72452d80848393 0x2e0c05c84f90e26 0x11cc1ca89a5020a) (w 0x16841da81448393 0x32a417b866b010a 0x1b24379876b0392 0x59427984910762)))) (q (q (q (w 0x2afc10284731116 0x10441ca800509ca 0x1084204808114fa 0x28043e0872d0c3e) (w 0x1dec3c587b7134a 0xc7c4da8c0b0f7e 0x197c1fa8425007e 0x45b686210f6a)) (q (w 0x174083815d00a2 0x28e42468142800b 0x247c30a8c928103 0x50e2278d57124e) (w 0x25543d885471a4d 0xc641258143123a 0xcc452d8b0d059e 0xeec0b486ab0ed6))) (q (q (w 0x18bc3358d1b191e 0x2cd417b81010c4e 0x1f043968081152e 0xfc18f89b51816) (w 0x1ed432f83f5084a 0x11c40ae8b6d0c42 0x17544104081872a 0x2abc67888490cba)) (q (w 0x2e84176824514b6 0x18545298a551086 0x2134009807104da 0x20455f82051072) (w 0x29f42088471065a 0x30407480e101da 0x26d43db8a01000a 0xd2c02e87bf0ef6)))))) (q (q (q (q (q (w 0x197c1fa8001084a 0x57402886210f6a 0xddc068887e800b 0x18a44c380dd08f2) (w 0x1ed432f8425063e 0xfd420880b3081a 0x2db431087b71402 0x26d450a83bb02ba)) (q (w 0x1ed432f83f5084a 0x211a040c15d0c42 0x28041fa84110182 0xe6a06ec6210f6e) (w 0x50e4d28a0109f2 0x4dc40e881b1a36 0x225406e82a305ee 0x26d402e87c10dd2))) (q (q (w 0x197c212803f063e 0x30420680050f6a 0x28041fa84110166 0x5745b686210f6e) (w 0x37602880010102 0x5ac4018a6d104d 0x30404080dd157e 0x1dec3db8a010822)) (q (w 0x42128b6d0f7e 0x18843da865f07ea 0x376002815d00a2 0x4de059840b16cd) (w 0x149438980b9114d 0x4dc53e84790ed6 0x28544c382f50776 0x302c3db862916e6)))) (q (q (q (w 0x109401f831f136a 0x18843da865f07ea 0x4de0ae805116da 0xd3427c8cfb1acd) (w 0xfd444a86430d7e 0x1ed432f87b71402 0x30401f8d39019e 0x18bc1a68128828b)) (q (w 0xa8c59a8827103a 0x1ef43d387b5136a 0x4a618f815d0c42 0x4a4010840b0289) (w 0x197c1fa8425007e 0x18843da8b6d0166 0x2cc010893902ba 0xc7c4da8c0b00ba))) (q (q (w 0x197c1fa8425007e 0x1445b686210f6a 0x37409b800502ba 0x13dc40241298002) (w 0x1a820a2c2a3104e 0x109401f831f0546 0x8163da865f07ea 0x814002814500b9)) (q (w 0x18840008b6d026e 0x206a0a2c0dd00a2 0x208c198869118ce 0x189c6478a5b0d56) (w 0xbdc40c8827103a 0x26d40a282a3166a 0xfd4212803f063e 0x2db431087b50cbe))))) (q (q (q (q (w 0x11c40008137000a 0x1440948a7d072a 0x8220a2c0dd02ba 0x208c389886b0c5e) (w 0x2e8430a87cd09f2 0x6dc695420584da 0x81467f881b1046 0x20744098505069a)) (q (w 0x40405c8819104e 0x10240a2800301f6 0x1744da878b0f6e 0xfd4212803f063e) (w 0x2db431087b50cbe 0x409b832d000a 0x5740948a7d072a 0x6002845901ba))) (q (q (w 0x12cc45e823100a1 0x76a001c00102ba 0x22fc0ff820f057e 0x2142ba8b0d013e) (w 0xbdc654866b02ae 0x1e5c09181050fda 0x1b340ca801f0036 0x20c435c87110db6)) (q (w 0x11fc2398d0309e6 0x22f40b28cd1157e 0x1c422781171182 0x198430f8107116e) (w 0x26943e086e90e5a 0x224445987bf0ef6 0x109401f89b51816 0x2cc06087b50cbe)))) (q (q (q (w 0x10342388b6d0822 0x57431087b71402 0xc04088cb07ea 0x46a2800100a2) (w 0x2d6c45e400580a2 0x6e448840b089e 0x4042a68c0d0391 0xcc43e686ab118e)) (q (w 0x1dec3e0872d0f6e 0x41c01f8c0b0f7e 0x340c36686f700e2 0x26d4196844f117a) (w 0xd2c460834d0f16 0x6c53e88b316da 0x197c1fa8425116e 0x1444886210f6a))) (q (q (w 0x57402880010006 0x2042d288be8103 0x6c53e844f117a 0x41c03888c1069a) (w 0xfc1a587bf0ef6 0x109445b832d16da 0x18843da865f07ea 0x14000889100a2)) (q (w 0x1440008d450006 0x2034001c29f0003 0x1edc500841101a6 0x1600083f50c42) (w 0x234a00dc5951039 0x2062278051853e 0x57425980031439 0x27e1508000810b)))))))) (q (q (q (q (q (q (q (w 0x170a05cc2a10f5d 0x2146bb40dd8b3a 0x27c40640858002 0xb840a540038006) (w 0x41608a81fc813f 0x20fa040c0810001 0x1aac574811594f2 0x36c01f888b0d42)) (q (w 0x109406080c901b2 0x197c4da877b0822 0x1edc3da87bf1402 0x1084204862116da) (w 0x40ae861f07ea 0x204083831b010a 0x4a60698d608247 0xa002c1230009))) (q (q (w 0xbf453040038102 0x48e5298d171a4e 0x37c0b9838710ae 0x222c3f78bd701ce) (w 0x5941f783e307d2 0x2c842a684f306de 0xcb446c88e31066 0x102446980710696)) (q (w 0x236209bc61f0842 0x4de1fa81370ec6 0x4dc0a2cb9911b9 0x26d43bd8425053e) (w 0x1efc500865f0f16 0xfd431087b70f6a 0x14042800102ba 0xe0008d770006)))) (q (q (q (w 0x160cf86f30e85 0x30406c81151115 0x10842048a7d16b6 0x21404080010c3e) (w 0x4a453e40818006 0x17404080010006 0xe29589708003 0xa040c2a311bd)) (q (w 0xa5c2ac8557038e 0x431087b50f16 0x18843db871304ca 0x42ac83f50ab6) (w 0xe3078ac28003 0x183c1458b070aa5 0x35e4148408584da 0x90457b8287035e))) (q (q (w 0x4a622688b6822b 0x63408a81379192 0x52e00080c10952 0x21540aec60f174d) (w 0x20920e4c66110de 0xc0edc84b019e 0x274c0e4814b15b6 0x406084b3098a)) (q (w 0x214067883e8007 0x257c45e88631032 0x406089d30006 0x2652001c4c50966) (w 0x8fc57b414b900e 0x9b40a5860f0516 0x182c44642058002 0x81409b42098a8a))))) (q (q (q (q (w 0xeb44b1420f8002 0x2bdc0e58293060a 0x52c30780850516 0xcb41b7408584da) (w 0x14541d780348483 0xe363e585c685e7 0x1fb412a83df1955 0x16b41248383137e)) (q (w 0x1a1c2c988c714de 0x24942ff867b0cfe 0x30fc0c288cb0902 0x21546b683071016) (w 0x232446688bd096a 0x4210820f010a 0x84c53840858952 0x76a1cac29303ba))) (q (q (w 0xebe000839b93aa 0xed6136860f1939 0x114436384d51051 0xebe06083af076a) (w 0x257c5dd84b510dd 0x33c41443bf932a 0x3045d343d3909e 0x183c583897f0817)) (q (w 0x9b41d783bf0847 0xebe25480c10002 0x2b6c00084511191 0x19fc04c8132877f) (w 0x2f8434385ff04ea 0x35a414a8a6f03e6 0x21541838d3714a6 0x2b6c1df88bd096a)))) (q (q (q (w 0x2141d788c9119a 0x406084a90006 0x2660c681148007 0x7c4d28d7112ed) (w 0x3f46a687db0662 0x25ac1fa8ba5166a 0x264c3148135112a 0x45600080c114da)) (q (w 0x8fc1488af702b5 0x134c26687c7093a 0x2660e4818d0132 0x1dd405982c316cd) (w 0x31446508ab10b42 0x120431483f519ba 0x2092099c311069e 0x4cc0b281851116))) (q (q (w 0x45404c895f12ee 0x10842048a6d1326 0x448680030182 0x56e00089d4822b) (w 0x34e435582f7191d 0x284401f8143136a 0x120c65087750ee6 0x222c4af8165157e)) (q (w 0x35c063897702b6 0x45442581db019e 0x1084204890d12d6 0x2254001800107ea) (w 0x1984060815d0182 0x4de0008137022b 0x6140e4c4531015 0x22cc46088b70266)))))) (q (q (q (q (q (w 0xebe22988b68267 0x10921dfc0011465 0x1d9c3bd899f02d6 0x1e4c5cc416b87ea) (w 0x202c460816b0fc2 0x232c68288c7077e 0xc09b88bd0266 0x45600081151192)) (q (w 0xe6a099c3af15b5 0x3040008641076a 0x11664bf8994826f 0xed4205868f1add) (w 0x4dc4e08b0708b2 0x4de13680c10002 0x1aac4bb899906ed 0xb4c324862b011e))) (q (q (w 0x197c3ba89a7121a 0xed60bf84ef0ee6 0xed44e08b0708b1 0x1dd4500840d065e) (w 0x120c0bf886f09de 0x257c06b80c71776 0xfd44ca896b1096 0x108c060889504da)) (q (w 0x41368205026e 0x30410741378182 0xed60ba8ca0841f 0x197c4cf80fd1249) (w 0x17ec5208c510ee6 0x108420484568817 0x232c0858cf48847 0x108c2a786250d02)))) (q (q (q (w 0xefc40581850816 0x2324466820f117a 0x40018115026e 0x45409b88c90266) (w 0x2e9a001c0010006 0x574472410b8cc2 0xb6a08ac6610182 0x4de11981338416)) (q (w 0x22c20aeca410c49 0x32dc4744115822a 0x25fc474420b826a 0x9b4472860f160e) (w 0xc08a88b10182 0xbdc43740038002 0x12040b281890666 0x10240ad895f1116))) (q (q (w 0x453689930842 0x83e07e8ba4822b 0x26b417a82f11a75 0xd341aa83331562) (w 0xc440c2848112ee 0x83c04c895f0966 0x264c3148115104a 0xfd444a8a6d12d6)) (q (w 0x266000890d0006 0xc0c6bc8af71a85 0xb6e523890e822b 0x2641dfc0e301e2) (w 0x318204cc00104da 0x108e1fa8abf0906 0x264a22cc62913c1 0x13e422c89c10d3e))))) (q (q (q (q (w 0x22544b5826d12ee 0xf042f4887a88b3 0x56459a82f90cd6 0x1ba44d287e10632) (w 0xafc0d282230e5a 0x11ec3b487610ece 0x267c145828d155e 0x3f44e0899313be)) (q (w 0x21bc26282f71376 0x56c412817708b2 0x9b41fa889512d6 0x212c211895f121a) (w 0x38416d415b8002 0x413682db81da 0x18a41698b5088b3 0x2e3453781968923))) (q (q (w 0x3dc0d780bb1af2 0x10244578b0515d6 0x264c4e0845904da 0x41fa884b0922) (w 0xf0401c84f08177 0x104433580190236 0x1f84087815502b2 0x1d9c36986e91402)) (q (w 0x122c23d87690ec2 0xbdc07e89df133e 0x5dc05d886f098a 0x212c0ad8459104a) (w 0x243400183f50132 0xefc0a540398002 0x266000803904da 0x8ac1ce834d1685)))) (q (q (q (w 0x4fc5c7852d0c9a 0x1e2c3e98319027a 0x1d4c539872d0dc2 0x13e42468b410eba) (w 0x25dc0e382ed1382 0xa5c14a81ff160e 0x9b41fa82bf0daa 0x2eec4378169121a)) (q (w 0xa1c000889512d6 0xb6c00085cf1096 0x7b205dc26d0002 0x46c1ce8017069e) (w 0x4f409f84290c9a 0x12fc370865f0fa6 0x277c3ae875314e6 0xfd42468b410da2))) (q (q (w 0x29cc2f48a16802f 0x264c2468b41002e 0x24341fa82bf155e 0x5a0a5c0fd0002) (w 0x25ac4e084f905a6 0x3f40a58d6b0512 0x8fc0d7897710de 0x20940bb86d513fe)) (q (w 0x265404c884b0176 0xc000890d0072 0x1204199401784da 0xcac5764039830a) (w 0x38c078830b1202 0xa5c0e78ba7022a 0x9b43308291047e 0x2ce204cc0170c1e))))))) (q (q (q (q (q (q (w 0x73c57b87810b9e 0x38c078823f052e 0x5c1368099040a 0x108c22883a88133) (w 0x4c1c3837b0702 0x342a05dc0ed01c2 0x113441c41158d26 0x12444018039107e)) (q (w 0x1134495414b87ea 0x108c0cbc96102b7 0x181a0a5c14b109a 0x6bc27e80bd171a) (w 0xe2c59c8d6b01ee 0x2e9c05d814b155e 0x8fc14b82ed039e 0xc20486610522))) (q (q (w 0x26400b860f04da 0x1a5c1a58d228177 0x1134214862503ce 0x1d4c496865f0a9e) (w 0xfd442789971682 0xa2c5578b2e8297 0x14ac11581ee83db 0x2ff423485e90dae)) (q (w 0x1f4c18c813d0c92 0x29cc39686e10f16 0x2d040a6875d0ea6 0x2d1c4bd8177091a) (w 0xfd4414884f132e 0x24820f7c1ff05da 0x12d40d142058a9e 0x5b441c844d107e)))) (q (q (q (w 0xfd4415880301fa 0xb6e1b484568457 0x1514104851503ce 0xfd45a8822a8413) (w 0x19bc566854f1256 0x82427e86070c4e 0x38405e81ef060e 0x9b421084090162)) (q (w 0x189c60c40b18c1e 0x181c6038d0d0ea6 0x1dc42468b410a32 0xdec1c083250f5a) (w 0x2404009832b070e 0xe7614b81cf07ea 0x20a40f780fb0295 0x1f4c572864c8297))) (q (q (w 0x8ac2468b4114e6 0x52c183892b07ea 0x79c2a585450a9e 0xe7407680250062) (w 0x7f4109821f0162 0xafc14282b3155e 0x8fc14b81ed038e 0x2c6136860f0522)) (q (w 0x1b540fe82bb0f01 0x2ce46b581af09fa 0x73c0f680b10716 0x2ec148823f052e) (w 0xc00b860f0132 0x4472401784da 0xa2c085820a8133 0x264323860f04da))))) (q (q (q (q (w 0x2362058c01704da 0x114c226880d1762 0x18a4509885711a6 0x29cc3ba87d30c92) (w 0x239c2468b411402 0x2ee1fa82bf155e 0x13f405e8aed03f9 0x2ce46b58751035e)) (q (w 0x20cc0f680bb0716 0x73c11f82910c1e 0x2c41368099052e 0x277a00bc003002e) (w 0x2c645e84b30902 0x19aa05dc54f116d 0x267c3b387e1116a 0x23244658d05098a))) (q (q (w 0x153c47d40bd8002 0x232c34089e68217 0x11c409488bd0902 0x6245d7414b93be) (w 0x232409480b083df 0x1a3c66340b18002 0x12cc5b88a5a8417 0xc0c170820b117a)) (q (w 0x2f46828855118e 0xc46080b11196 0x232414b85ff14ba 0xa641768001002e) (w 0x2f609488bc8163 0xc0f7880b0072 0x5c464829905da 0x42c45b420b8002)))) (q (q (q (w 0x35e410587b30362 0x232414c829704ea 0x202a085c001002e 0x2154107820b875e) (w 0x5c46483f50216 0x256c3f6410b8002 0xd2c2798ad907ae 0x10442128185065a)) (q (w 0x280454f877b1016 0x1f743f0854f08a6 0x12cc52d88b70fb6 0xc0c42a422b87ea) (w 0x127c4058cf101fa 0x8ac45e84510d1e 0xaee1768d05118e 0x15144638a2f117d))) (q (q (w 0x33cc0f1824b1abe 0x3e2017c025005e 0x232c085802f075e 0x102446080b10576) (w 0x9d42ff8a5d0006 0x5c464829704e6 0xbe14c82ed0002 0x85c10980bb03bd)) (q (w 0x12d405e40b18296 0x215400088c90162 0x2c407e820a8163 0x215446680011192) (w 0xbc46686d513fa 0xbe00b800314ba 0x113445e80390391 0x290414a82ed116e)))))) (q (q (q (q (q (w 0x2c600088c90bf6 0x22f40c284b30345 0x22dc229844d1016 0x42e00088c907ea) (w 0x1dd20a5c017116d 0x314417a82f116ce 0x3fc25980390902 0x202c45e818501f6)) (q (w 0x42c0a58453089a 0x22cc00183f50c52 0xe600080171192 0x11fc36c81ff1489) (w 0xd5417682f505e2 0x614259822b1942 0xd34347880b117a 0x2ec29786251466))) (q (q (w 0x231c46088b307ea 0xe44658d05116a 0x232400181c70162 0x2c600b802f0002) (w 0x1ecc38080150d51 0xa5436c827503fe 0x3ec07f822b05da 0x114c226880b117a)) (q (w 0x341446380b1116e 0x22cc00180391196 0x23040e780011192 0x1bc2017c017005e) (w 0x22f425a848118c2 0x290449288b7089a 0x29a01cc3f50bf6 0x20c034818b0492)))) (q (q (q (w 0x9d407c87ed0cfe 0xf5c1ef83070bfe 0x215449284a9010a 0x1dd45d884ef09ea) (w 0x231c240840f1402 0x1a0434381851196 0x1134312880b117a 0xe445b854f08a6)) (q (w 0x102401788cd0daa 0x5c464800307ea 0x108c05e402f8002 0x12a465f88548073) (w 0x5dc45e840b1762 0x28cc45b880b089a 0x19342b388c70d0e 0x280453987750fa6))) (q (q (w 0x22fc47e848d1682 0xfd42fa860b1482 0x23244188039119a 0x157418c40858002) (w 0x83452285bd0bd2 0x2f6c5fe86490c9a 0x1f4c09f899909ea 0x1b8432f878b0eea)) (q (w 0x1d4c5008a730e5a 0xd5420788fd0eba 0x5dc24188cb118e 0x202c45e86810d0e) (w 0x153c229844d0c4a 0x22cc1fa88c1116e 0x23244188039119a 0x5c01780850002))))) (q (q (q (q (w 0xe00b88b10006 0x151c0ef823b0531 0x2ce200bc1cb036e 0x2bfc5578acd03b2) (w 0x44c104402f92da 0x265c109821f03ce 0xacc5578af705d6 0x151444a81b71ad6)) (q (w 0xa4411f8297005e 0x5c557402f84da 0x264c4b589291ad6 0xe659f88c0802f) (w 0x2772042c1b31535 0x12d41da40b18f46 0x49c440828a8177 0x79205ec27101c6))) (q (q (w 0x30ea07cc25b039a 0x1a4422d863709a6 0x264c17389c110d6 0x16ac2f1410b831a) (w 0x52e557865304b6 0x2f620c6c1430ee9 0x1a4463341a380ae 0x7362ca8b608393)) (q (w 0x7662be85410a25 0x32945be8a9b03f9 0x78c0f38239155e 0x6dc03885470413) (w 0x8ae57a8b288417 0x9263e489b51209 0xaee0748af7050d 0x8221c5c7350a11)))) (q (q (q (w 0x2fb406e4209836e 0xe2e197838a873b 0x145c28980311111 0xed63408acc875f) (w 0xa1c13781af03f9 0x9740d143bf8516 0xf641a689e88783 0x38c3b8440b8962)) (q (w 0x5bc650445981e2 0x1bdc1a58cda88b7 0xcb41eb8d0306de 0x1dcc20884f31806) (w 0x1d9432f8a010f22 0x299c20644698ec2 0x29cc2f48b2c88f7 0x122e2b3840d08f6))) (q (q (w 0x21c222dc4b508b5 0x357c0fe87c70b56 0x196c31c86370b06 0x15341f68a8d0cb2) (w 0x127c085449d8d22 0x17a43e986448217 0xcbc206847b14e6 0x1f84336447b8ae2)) (q (w 0x10943b287670f22 0x12f61a684c10b3e 0x12fe07e88af10dd 0x12720a5c3e70295) (w 0x264c4e082e7093e 0x15fc19b851487cf 0x132c26887c6893f 0x13562a784568987))))))))) (q (q (q (q (q (q (q (q (w 0x300227bc0011251 0x2ecc2468a730fa6 0x37612780dc8a03 0xa9a297c29d1045) (w 0xd3433a455396ae 0xa7441345598982 0x15d614e80028abb 0x151c0dc833f0a29)) (q (w 0x414e89d88aff 0x35e436c459d8006 0x16ae14e88288b4b 0x30e22dec4e50b39) (w 0x19c43038267080a 0x243c13a82950cde 0x349c0f384fd0362 0x97c49480710a9a))) (q (q (w 0x61c1f042678daa 0x102430e826687c3 0x209434d869504f2 0x42de8003053a) (w 0x97c0d9872e84cf 0x10162a080010daa 0x1a5414e882504ce 0x16f400180010d36)) (q (w 0x2b3c563899e84cf 0x24b22eac4810966 0x274c2ea85e388a6 0x44ec4637859a) (w 0x1a92323c1070c87 0x2b3c01f87cf0712 0xb341fa83110066 0x191c2f186638902)))) (q (q (q (w 0x41c00180010c6e 0x175633185d48c6f 0x248231bc63704cd 0x1b2c1a7866388a6) (w 0x10a44cf840f0956 0x1f243e7865f1432 0xc51485671802 0x120423d8687020e)) (q (w 0x3192336c3f50c8e 0x35b44214671896a 0x10942548c1310ce 0x32433886a1007e) (w 0x28643bd840f0182 0x1f3c3e9865f0f16 0x140460083310f92 0x19b451485670916))) (q (q (w 0x41c18d800307ea 0x140632384810d0e 0x1404323c453123d 0x19b60c38afc8a03) (w 0x140613385010c6d 0x16f431bc29d1031 0x175233ac5010006 0x69444c45d5859a)) (q (w 0x9740f3881d0d3f 0x1f942a7878500de 0x300433688130f9e 0x1a1c36a88230ace) (w 0xa7424085d51052 0x2da41bf46a58006 0xa74352881a86ff 0x99c00185010cea))))) (q (q (q (q (w 0x19d65ac83268a03 0x1c62352c0d90845 0x209a35cc2670a02 0x140628086b90aea) (w 0x2ab235cc1890709 0x144c19283a700ca 0x345c30182750a2e 0x103c01082288d8b)) (q (w 0x1ba45008ce50632 0x40c315862d0e5a 0x2ac43bf87750202 0x5d437880bb1946) (w 0x27fc176885d096a 0x7fc0d986c5052a 0x114c4968c6f0daa 0xb34305854507ea))) (q (q (w 0x99c280831b0902 0xc2ce829d0baa 0x145c19f87ae8453 0x27fc529860304ea) (w 0x1b1636a81b3060e 0x339420780210275 0x40c1a68a01134e 0x2ec50887750202)) (q (w 0x2a7440284b50de2 0x115c414881d0d8a 0x108420485d50452 0x151416684ff07ea) (w 0xa7418d84810c16 0x16f413385010b3a 0x99c38c813b8006 0x4ee09d80030aba)))) (q (q (q (w 0x2912114c0df1065 0x234a133c48908f2 0x4ec04c8489889a 0xdfa04cc13b11b2) (w 0xcc431586a30d56 0xfd4245847b1652 0x9d4487437f8902 0x409d88e48a03)) (q (w 0x16f622988d28abb 0x97c2f046c5901a 0x13ac2d2859307ae 0x26d43ba8857111e) (w 0x1d4c500856501fa 0x34c2078af313be 0x152c31484b30d8a 0xc1fa869711d2))) (q (q (w 0x239c240855d09ca 0x1572363c0990276 0x16b2364c13b0d8a 0x1c0c33f8223078e) (w 0x189c31682d506de 0x2ca4326832d06ee 0x1a42b3848b08f6 0xf1c4d988da878f)) (q (w 0xd2c469854f00d2 0x267c21484a90956 0x1f4c34388e3119e 0x26643018b1b14e6) (w 0x6c43a9865f11ba 0x294c4ff82750ea2 0x1dd45d88857060e 0xfd4069840f1402)))))) (q (q (q (q (q (w 0x26447384810006 0x157409d86d50d92 0xb6c4d943c78d8e 0xdfc50288db0a2e) (w 0x6c41e380fb01fe 0x294c30182750ea2 0x1b5418389ff1636 0x139400084210812)) (q (w 0x1b1c34388e3119e 0x29cc3e981070aba 0x28043ba8bb110ae 0xc1fa80d3081e) (w 0x1b2404c88e70902 0x114c3f540998276 0x16cc579413b822e 0x12041fa8629111e))) (q (q (w 0x28044da877509d6 0x12041fa840f0ea6 0xf7c27a42db8966 0x1f845cc437f8306) (w 0xf1e3b287670f22 0x1d8c241817915a5 0x44eb88248917 0x16b62ea89948abb)) (q (w 0x179c13a8ac11871 0x349c0d8821b121e 0x97c30e84fd03ce 0x420486d5080a) (w 0x26413c854d00e2 0x101600089290006 0x15b42b3873704d5 0x103c60080db033a)))) (q (q (q (w 0x40c50089a719ca 0x12d437880bb0eea 0x67624082cd07ea 0x1b1e36a81f111fd) (w 0x10144c6819d10de 0x264412855d0b5a 0x44c988e5121a 0xc0c14d44058006)) (q (w 0x239414e84048b5b 0x13aa202c0030002 0x179a364c40f1406 0x2bbc32146cb87d2) (w 0xc20284e5089a 0x1b5e14e88328d9b 0x31236cc54515c5 0x1dd41a6862b1402))) (q (q (w 0x19c40818a111562 0x12d40ba80c58176 0x175449689ff10ba 0xb3418d83f51242) (w 0x1bd62408d0b0bf6 0x31238cc5fb13fd 0x1c644028a9d096a 0x114c2ea8829103a)) (q (w 0x2764240847b0dea 0xb3418d800107ea 0x2642028d0b0006 0x11ee323881a818b) (w 0x26420286d9018a 0x2174363892c818b 0x249c48e819d0baa 0x31418d80990006))))) (q (q (q (q (w 0x201438c88288c8f 0x2764411819d0baa 0x191c2a784530c4a 0x101404c80030002) (w 0x1b3436280c50636 0x2b8427540c5880a 0x18a4259888f15e6 0x215a0cec48107ea)) (q (w 0x2d3c38c89df096a 0x238a2eac5fb11d2 0x1754314819d1652 0x236c469854f0c4a) (w 0x1dd43a989b50db2 0x103c53987d31402 0x15d41fa88d90902 0x26400180c501a6))) (q (q (w 0x101204cc6cd080a 0x239c14e80990f32 0x207204cc0030132 0x69414140c58cc6) (w 0xd3c1a684f0833b 0x37c091890e880b 0x48e0c4888b070a 0x19ac1db82351861)) (q (w 0x1d9c37487e102b2 0x2ec4cf838f0ed2 0x2f0c25983f51142 0x345a11ac2f702ea) (w 0x37c4878a531a52 0xe3e091888b070a 0xdbc09681490691 0x79c48785db1abe)))) (q (q (q (w 0x4b62a680711a2e 0x21f4586847f0715 0x7145a38299038e 0x13e427f8661034a) (w 0x284423f8b0c8293 0x4b40e3834b10fa 0xfd4204814903c6 0x13fc0388001121a)) (q (w 0x13e45e1854d0966 0xddc0c684ee825b 0x4b400a86ab1a06 0xfd44bb84bd0222) (w 0xbdc0ba8bc30966 0x40408182c1057e 0xcc1648235071e 0x1534486812310de))) (q (q (w 0x257c352884b0d32 0x9e433084ff089e 0x102421080010006 0xd3c11680048223) (w 0x296c5648559147a 0x13e42ca814317aa 0x1d943c8876107ea 0x164cf87670fc2)) (q (w 0x446000811111c9 0x12642068c390481 0x17f4042412d88e2 0x526308865d0076) (w 0xd2c3ba8a010259 0x52423884ef15aa 0x21bc0ba8033057e 0xfd421084090246))))))) (q (q (q (q (q (q (w 0x15f4259854700e2 0x6364af86a51096 0x113c33088e50d32 0x26d45cc41c592d6) (w 0x4440e2422d8f16 0x44600080990006 0x18c12c807d013d 0xf5c1ef8801032a)) (q (w 0x11c432f8773197a 0x12d41fa80bb133e 0xabc319406381ce 0x1eac388813d00fb) (w 0x1d4c1ee83d90dc2 0x120c0bf83550eba 0x36416587631936 0x243c27c86b91096))) (q (q (w 0x294c132827512ee 0x24341fa830713fe 0x1f40aa409f932a 0x1d8438886e90e26) (w 0x267c205847f0ed2 0xfd41aa84b513be 0x165c54f83c280fb 0x10145b48377084a)) (q (w 0x50c20883310d56 0x20020e2c3f51402 0xf7c238814700fe 0x55c65e84ef0232) (w 0x24340e286e50eea 0xfd41aa84b50002 0x11a4508411982ea 0x29541a58363084a)))) (q (q (q (w 0x1f408081190116 0xa5c4bb826509f2 0xdc52981cf05da 0x222c06080df121e) (w 0x1c448684210812 0x334c42582e902ea 0x190404f886f096a 0x1b5404c800307ea)) (q (w 0x1f6000895f132a 0xb0413e83551489 0x5d425a83f513e6 0x294c28082948233) (w 0x25dc2cc811905da 0x10942b485c70776 0x1dcc3bc865f0f4e 0xf7c12a8cbd0eea))) (q (q (w 0x243403e81951002 0x212c4ca86d503fe 0x27c43784b519a6 0x257c1fa80990c82) (w 0x32e203ec0010006 0x32f44bb877509f2 0xd4400832d07be 0xe140738083032a)) (q (w 0x334c425807d0362 0xfd404f886f096a 0x263436a80710006 0x2654342895f0d06) (w 0x264320800113f2 0x2af465e40838222 0x197443783df08e2 0x97410989ff1002))))) (q (q (q (q (w 0x14540f38603065a 0x1b542c581b30a26 0x27e308863507ea 0x2634041896b0a8e) (w 0x1a144af80710d06 0x190408889f9132a 0x209427b80010132 0x9640fe40838002)) (q (w 0xa74472411184ba 0xc04180010233 0x641ec8ab48107 0x265200cc10f09e6) (w 0x21bc04c84b317ea 0x42548083096a 0x17ec67841578aba 0x8d20e2c299052e))) (q (q (w 0x21bc11ac0330592 0x5862728160855f 0x212c4868189055d 0x2632157c9950d4a) (w 0xe3c2a68977078e 0x1a9442582af08aa 0x10842048995133e 0x13fc00182790002)) (q (w 0x10144e342af89ca 0x361c67689770b26 0x117c54c4349921a 0x4b46c3834914e2) (w 0x1d9450087910286 0xfd4210899f0ec2 0x36c06480830132 0x153400180d91096)))) (q (q (q (w 0x582096c00112ee 0xd8454641438182 0x20c04c854d025a 0x2634031807c825b) (w 0x2644948071025a 0x624437866109ca 0xc06c884b0286 0x18e00082af0daa)) (q (w 0x243c0f881cf0389 0x222c1c286d501be 0x108420489df08e2 0x4b631a84e50002) (w 0x26340b0c255194d 0x1b544d88d870aca 0x11c43d3892900e2 0x20044cf89df0eca))) (q (q (w 0x20c000812d032a 0x18e0318099055e 0x1d8c241817f15a5 0x41fa80631096) (w 0x441288e50006 0xca031c55d02ae 0x624437812d84fa 0x222c4ca86a51096)) (q (w 0x108420481c58182 0x400184e5055f 0x9e42a6838e8693 0x1a94425845509fe) (w 0x13940008003132a 0x67a1b0c4090842 0x196c37b856501ba 0x1e9c20784711a06)))))) (q (q (q (q (q (w 0x1f6c3ef82e11402 0x13452d82a7048a 0xf1c1b182ed1332 0xfd41c78a53039e) (w 0xdc041890d0132 0x243c02d845512ee 0x1084272888b01be 0x1a9442583850812)) (q (w 0x13fc0018279132a 0xde0008361131a 0x71c27c8b0d10f9 0x24342fd829712ee) (w 0xa540f8830a809b 0x19642ff8639016e 0x2f2c238847f009a 0xbdc15f82c90582))) (q (q (w 0x6241aa886f0066 0x212c1a4803702ca 0xc1fa89950d4a 0xde04180010132) (w 0x1f1c2d3855f1251 0x161412f8a630932 0x27ca026c2e91a26 0x263412a83df04fa)) (q (w 0xbbc06c884b009a 0x40c35186d503fe 0x6540c4880110de 0x36c425814302ca) (w 0x26400180c901b2 0xdc0418001121a 0x326c24c884a809b 0x361c54683d71872)))) (q (q (q (w 0x50e49480710a9a 0x212c1c2807d08a9 0x2634363886f19a6 0x108420486d50286) (w 0x404c800307ea 0xdc33084e50106 0x103c3aa8b8e80fb 0x7942388593038e)) (q (w 0x1c42a68d871522 0x1b5412f89771252 0x20c04c800107ea 0x26c20a1c04d006e) (w 0x103c2e484710aca 0x1dd43bc8a010f4e 0x200412a83df09e6 0x21bc669884b032a))) (q (q (w 0x1f40b2898d0d8e 0xfd401b804d0286 0x20c04c80030002 0x55c2ae806311ca) (w 0x76201bc001104a 0x13630881c90bfa 0x48a031c2f714b5 0x1c0a03ec4210242)) (q (w 0x1f0c0fe8b690446 0x189c31c898d0b16 0x243432c8a430cb6 0x71419941218c22) (w 0xb24160812108e2 0xcc17b8bc3057e 0x212c03e886f02ea 0x108420486610d4a))))) (q (q (q (q (w 0x25ac04180990006 0x209432184e5006e 0x180c0ec407d8002 0x34dc36389ff0366) (w 0xba436a41438c22 0x12645388a98838b 0x71451286590b16 0x7160a186350c22)) (q (w 0x21bc0e28cd31095 0x108403e89950286 0x20c04c800307ea 0x1394000803712d6) (w 0x447281570c86 0xcdc69a8654806f 0xda03ec6110b12 0x239401bc003053a))) (q (q (w 0x114c48e40838002 0x271400186370287 0x20c04c868f0c82 0x7162f1882882af) (w 0xc14e84b30d02 0x190404184b313c6 0x1fea0e4c1570132 0x1d943c88b9917c2)) (q (w 0x2072177c7670fc2 0x3041778337878e 0x21721a4c1c9133e 0xd24402836188a6) (w 0x20c04c868d19c6 0x9f40198ce3191a 0x55c04c80830d1a 0x267c32f87730006)))) (q (q (q (w 0xd2604186c50392 0x197c17787731919 0x5341c4803f084a 0x20741b080c107ea) (w 0x1d9c3c887e11592 0xfc01e84250eca 0xfd4671812d0712 0x55c04c80830d1a)) (q (w 0x1b141a480030392 0x1a34671403d8106 0x2482177c0990106 0xbbc19b8453078e) (w 0xbbe0e4899f0106 0x188c69382111a2d 0xcde33180828423 0x95413a8a511469))) (q (q (w 0x7bc09d874907be 0x1d220f7c6b90312 0x1ae40f780df0422 0xcdc2ca88390b4a) (w 0xc0ab86a50392 0x3720f7c08308a6 0x1aac38183310af6 0x10442798b6907b2)) (q (w 0xdc43a987730f42 0x2f2c16482c108fe 0xbdc081810106aa 0xc1fa81750066) (w 0x7240ab80990c82 0x114c0f7885c81bb 0xe3464641ef8106 0x51a108c3df04aa)))))))) (q (q (q (w 0xf943d7850f024e 0x68c0f380af0362 0x62c037807f04ba 0xba42ca82110fca) (w 0x204c2d2854f103a 0x2640f78803100a 0x55c35281c90106 0x1a3467180dd0006)) (q (w 0xf418d80990106 0x37604186c505de 0x712093c58b0291 0x20c04c868101ba) (w 0x51e001829d01bb 0x5163c589b50289 0x1410185e90ab1 0x233c46e8595167e))) (q (w 0x103c239847f0f42 0x1a3447181450ea6 0xfd406e80d30106 0x1d9c3f081570006) (w 0x51c4fc81c9133e 0x68e04c86410002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,172882219891470142024914011651442376982550),(3,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,9150400305009546690660),(12,2157963252736936660084995841918911473769792297135868395540),(13,684616969932890136),(21,125355601207437),(23,616558824917703491263203868772),(25,4685909879624235917343),(27,74959636293042663605313601),(28,115459057173087852092440628),(29,626471413061253009553180926109),(30,5212997730259063708417657913147413),(35,113260906135695),(36,113263121064079),(38,76473450452716847795347620),(40,13422764085),(41,2435051291319650533380),(44,5030552625516973389041000359534712),(46,168),(49,115457101755155197461012511),(62,77380587552798586611278025),(64,8121049113),(65,9150346227178059522133),(66,9335097462319832473769),(67,4482939936853616213817596201468037),(68,887303695062114436),(71,12617996332616565121031),(73,4422080338314117699579800034803847),(75,549711271537550549223010877575),(76,9297920179767735935061),(78,134152565792805),(79,23295503726827539625237613683175651672567854047297),(86,38551952828461553868751357334133022856),(88,13614260143428863828028),(90,11544084639),(91,139105066647721),(92,5608467797629438206005),(93,29319845718422571964424214),(94,846776246419562643),(98,16710942744),(106,628946386445513113324024627374),(110,77679719387175579248402456),(124,8892375574860163776647),(130,12752109740),(133,2821381867769666843443852887193012215615553656),(136,102266461036689),(138,1121530463808921769),(140,136347495342105),(144,1569464773578592600233309101317178771394250664879868706847),(145,41210773943022262200936803458230722680),(147,626467786025539748633790193821),(148,136904298627124),(150,4685909879623765975061),(153,269902967459890680502558244892),(155,2251617368972795316747496375877660),(157,9187239745015581409296),(161,136904231297120),(162,15237582624166152749120),(163,77679719387175579248402497),(164,626468995062080377695061221533),(165,5192923329040788692973502147764393),(171,77679719387175579852398677),(173,138555177050236),(174,1153058409374777396),(176,111225344855152483302383633),(177,3791296842547965798877896812522907600360095748),(181,8701468188776658409987367395074069),(198,189339732056226001701165408571187846749568685159489589),(201,596741507091464576815783280772),(203,138555176222816),(206,11363937476332505939988),(207,161631296610310),(208,1098994319703179412),(209,636352261219742345202913378326),(213,1315079681447600132),(214,1315106069726666756),(221,99517413433477),(226,139654687866904),(228,77679719387175579785289813),(230,108203546882508916916019270),(236,76473561187226685007012004),(237,9150287705672744869909),(240,72845197060661489580671112),(244,6641539518845151330325),(246,73751522467977937472946324),(250,18777597050402363529304283675741339692),(251,1135011021691650204),(252,76473782561666368001122461),(253,21104030009139818081447655068085469228),(254,12483674284),(258,136904835407974),(260,9335097462316812542088),(261,9335083936124767641753),(263,38388006850641155605127193),(264,34156213156237184156049425),(274,13208337187768912715823),(276,689132666469482524),(277,7708197100478707265419444872773700),(278,15237582624166152822878),(280,1013408880325566516),(282,21103644608690191453597032849281900566),(283,130870278536229392593764366),(286,633901773896662857965731651765),(287,1482927),(288,8560226109437932273733),(289,16040575151),(292,14056991010046415265854),(296,9408979020804787773621),(305,38388006967746293205024828),(307,2535563671855448907461402672087084),(308,115459057173082903014785076),(309,1459221259950268420),(323,103366241058964),(328,1556661),(339,38387564200851427920691238),(342,1139510222869749824),(343,2832532237543186697977376836820172193856397333),(344,3910970977696532979718),(347,38387896215219308503482400),(349,815247201072816281),(365,38388006967742993730805780),(368,139100905914525),(377,5111761501465224958596606862622853),(380,1720444882952609823),(384,9445881505701738938527),(391,888879336213870784220666568769),(392,38388006895679902000398401),(397,548888),(401,5679671446245557931197953103544340),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,314466089824205014045408100372),(410,1468220762757849127),(417,8560320698775009263749),(418,954875284611965060),(419,1026932878649892996),(424,1468229558850871302),(425,448179029088864416904633950300),(426,29319808824936074953621524),(427,117661570236615),(428,113263121064070),(429,117661167575174),(430,117661570228358),(431,604181237950603220591672991878),(440,4605276765716465124106420426129301742576713772),(441,98966248038464),(442,9371648620262064889941),(443,15053020595190753755202),(445,112709740839044),(447,12987016787981905371153),(448,113809252466820),(450,761196308493181061),(451,120406322233476),(454,13023910283276955811888),(458,77075994671426125643939976),(461,9150598456246056689685),(462,945897415875457571913424764975),(466,16040476847),(468,1008926177124515936),(470,1144031963700273247),(471,604184865318429938479321612437),(474,1148557009912398005),(478,77078245372382394145046687),(479,9002857884217687482516),(480,52292277418492987725455495),(483,12655038453846815596638),(489,9371648634557662142485),(493,77380661434357069687201961),(496,831929559901757939104627564577),(499,5030634336814043578116393837494392),(501,72845344589573134576918664),(507,262468981064678267941168398340),(514,2150190460839210870385628521054212),(515,2292182188181463838263381710028846),(521,63140865368410444705342629295335899156),(523,1711437685778645052),(524,1540285504695230486),(529,38386973832974677137661972),(556,9297974251003831173244),(557,29319845718422569682673686),(561,1531276106215890964),(562,8449514117048363720852),(573,136904499298328),(580,16711950400),(581,29319919496391666742566937),(584,38388006841633956350369812),(585,262463237744553761983627837444),(590,42041866008467255348771128359089676408),(591,8892375604549394178212),(599,12986944727639021322271),(607,5132063705111781625195229465485335),(609,9408956494009484279928),(611,15100747840),(612,2555846082063747991168796903096350),(618,75264229462672993280139416),(624,1144037465621446814),(625,9408979025203169960124),(637,1148557009912430780),(638,1868003),(641,7708157486397782161131526119137362),(642,54710129021687399526416408),(647,9335047910074916995096),(650,1062977070777794724),(653,314473646385412919117069566022),(663,1080947480969355317),(681,53801884954809110020997182),(688,954875284611965065),(689,761196308224704645),(699,33853944789819434383802372),(700,13429788193594314162220),(703,1062975419631083653),(710,1080994217999302828),(711,815235655193903188),(712,633901471333153050184327233708),(717,113945944521174806136946767),(718,51081027056888852700110913),(721,14295171096),(722,11544109215),(725,1143997876692066357),(726,97868280283295),(727,12987070831177568362525),(731,5192923329947888899567644306800796),(734,16711360576),(742,1013396238090010760),(743,140199880630437),(753,139654688088190),(761,1927607717301207090),(763,1022438075987951764),(799,1144052860663316666),(805,8560149533948669903012),(813,1153060608667254972),(815,3383639),(819,881501563393400308432514744324),(822,34156139369260889183625233),(824,12986944727638753157151),(826,109413353537668),(827,9445881521099331322062),(846,1751936540138848260),(847,13134824936549372452965),(848,19948382936384840604368900),(849,1787965337157812228),(850,38386973832974677137858589),(851,9408979010355333554348),(852,1823994134176776196),(854,945855437886095507),(855,15385147558010427047996),(856,9187541525778134745284),(857,1535796199658586172),(858,3547445),(859,1711437685778645084),(860,761195758737367173),(861,2400525),(862,15089778950056423038980),(863,8412530530516292370460),(864,3350799),(865,163423802254450952530827460612),(866,16710631448),(867,1153061708446900383),(868,29319919527918515348176916),(869,77380144848956864352297136),(872,227806659927586938473215590408),(873,3547417),(874,17114169513),(875,85765463965721),(876,140754200338601),(877,3350811),(878,77380144848956865694474416),(879,2048751176628746425861783922286597),(880,3547421),(881,1148555359906676908),(883,9187564043771103379480),(884,3547423),(885,3252517),(886,8892362075606959333524),(887,3350821),(888,106390084249006641368277023),(889,3252519),(891,3350823),(892,8117526774614708363397),(893,128452426897000134244352014),(894,1783483730447679532),(895,32038858743756181790359570),(896,14905541226988472623148),(897,1842030525603495980),(898,1801471740275482642),(899,14352044320389790793794),(900,14499618272979467206722),(901,12618144951404268347417),(903,14020088513049668362285),(904,14942340130748496445506),(905,1878068121400131634),(906,9224471039422963794069),(907,11400650838089163833364),(909,125906229502109),(910,3252537),(911,1896082519909613618),(912,1032479775865302696979031826468),(914,14093884496543895789647),(915,633902378027477224909459292335),(918,3547457),(921,3252551),(925,3318087),(926,3318097),(927,75564874335441879278198931),(928,80273342496875),(929,14610298737421724516418),(930,92368775725188),(931,1026900988382969956),(932,109960961769604),(933,954843394345042004),(934,277330608654923736974124138512),(936,80273342496832),(939,38386973855493776128655380),(941,38388007008281438160666684),(943,9335151503865624019122),(945,12544222866021097578525),(947,3514711),(950,98966248038452),(951,107598567378292548068548676),(952,1134987379439861884),(955,14020088513048594620445),(957,3514721),(958,1098981675319402643),(960,1143994578694602878),(961,15385052987366054699085),(962,3449189),(963,3481957),(964,77380144830940816776732848),(965,3383655),(967,3449191),(968,3481959),(972,138555176222744),(973,1080944183911415920),(975,981897982156111924),(978,279807698323500495343442067494),(979,3481969),(980,963850593599782998),(981,1860053722890649650),(982,80273342496870),(983,684627416702812184),(984,1008886589873487968),(985,810728206269186100),(988,4612231011163079073852),(989,657604719426961424),(994,636377351706831180215142916232),(995,1117012568181407864),(997,3023201),(1003,3137877),(1004,633901773896676373164203933900),(1016,1148555905836744852),(1023,945843343459516563),(1028,1031423832416821381),(1031,13208413748962578186278),(1032,1031423831812808851),(1047,12148088967),(1050,75564874335441879278280851),(1051,17114218668),(1064,38388007003775639375847453),(1065,59243416400319521383055493),(1068,959366238378950809),(1069,711649014467035166),(1082,846776246755074181),(1083,8560081978854747472005),(1084,12752216230),(1085,484579372508127609298420768501293839138852),(1087,15089828501747556081668),(1089,1139510222869700741),(1090,1148554810553671912),(1091,1148554810553671849),(1093,614085967227608355171911016596),(1094,1148554810553598177),(1095,14093884498193632993367),(1098,125906229469332),(1099,9003096601389706879145),(1100,13134590746619634556964),(1101,1153061707239014572),(1102,1135032458544029763),(1103,11745435807),(1104,314466089639706037113791438870),(1105,24093073512),(1106,12986944727638283100185),(1111,1139514621721649311),(1122,14093884498193834369118),(1128,12544348973408069525524),(1142,1139510222869659781),(1143,73753035317191154666340501),(1144,109959283810405),(1146,8855464092651978825812),(1148,131949516365925),(1152,116009819324548),(1153,122105677222655503525879852),(1154,14093884498193834369086),(1155,15680218908594258329636),(1157,6567833611745679736967),(1159,1116972980930379896),(1160,125906229428372),(1161,1747442840008957956),(1163,1932095923027591238),(1170,810745797917704222),(1180,19949416080169151068422148),(1209,6678405983748827086872),(1215,17114243244),(1217,140201155797022),(1221,77380587593330982452273328),(1228,12618036870511105556559),(1229,846776247090651269),(1230,1720444885033271358),(1231,1540282755446382614),(1232,1878069770868924493),(1233,1720444882952806462),(1234,3416421),(1235,3416445),(1236,37782916796576829731733536),(1237,37783433354953239219109920),(1238,37783433323428041827393568),(1239,1153061709319389359),(1242,3383679),(1243,3137917),(1244,1715941285204574270),(1245,38388006850642804872568861),(1246,309521886228302930912586989648),(1249,1157564209166024768),(1251,13208364209916567396422),(1252,136901277941812),(1253,98964100251700),(1254,16711360596),(1255,10268639316),(1256,8053751832),(1258,136354542592120),(1259,136349710483552),(1260,8053850136),(1261,25703686248),(1262,14020088513050473963580),(1263,3468402264857574031380),(1265,1157562001888608320),(1266,140200550858782),(1269,3137889),(1270,314473646385412920766806753312),(1271,8560320698775009566884),(1272,10268442708),(1274,123709420675158),(1275,1540285504695230534),(1276,1157494381789249600),(1277,66498779337639292866560134),(1278,17114120351),(1279,17114218655),(1280,3416405),(1283,15637184576),(1284,10268344384),(1285,801728155047936024),(1286,801724305011621912),(1287,29319661241973535297241117),(1288,29319919527919614859722784),(1290,1720444885033402462),(1292,3449173),(1293,126035128867289459990429732),(1295,1139510222869749908),(1297,1720444885033402430),(1298,9445881522748867313852),(1302,8412724170455587283040),(1303,38388006967746293205024816),(1304,689132662241525788),(1305,98966315139124),(1309,900804048113532980),(1310,1720444884026613847),(1311,3023207),(1312,136905640345652),(1313,9445872508951536042172),(1314,262470492037476332793191841836),(1315,11946762375),(1316,134703597158452),(1317,139100368904339),(1318,1098995419684708499),(1319,9408699764637844086932),(1320,1458239),(1321,12752068743),(1322,891805644482478215),(1323,1153060607123431581),(1324,77380587606836832189685934),(1325,14093884491596093440062),(1327,134153036538004),(1328,105015844151461),(1330,10268639318),(1333,8855464059666629992472),(1334,139100368904340),(1335,12752117929),(1336,17114325164),(1337,3514709),(1338,140204713124072),(1339,725165861937872960),(1341,3449209),(1343,1720444883154198590),(1344,1032498818955718821412696924228),(1345,720662262310830213),(1346,22885113960),(1347,115457101719126400442097726),(1348,8892375573760652378248),(1349,77380144848956864553394345),(1350,77380587593332631719485609),(1351,1135026966690889852),(1352,77380144857947019029061768),(1353,4686036011203080978492),(1354,14020088508101866258492),(1355,14093884498192089227295),(1356,633902378470176560832933511326),(1358,711652310518341665),(1359,3449175),(1360,3137879),(1361,13208422760010325221414),(1362,108209708009455645025157143),(1363,31240779577655527425639675988981227375052806209540),(1364,12544222866020157857817),(1365,623995533130310267332200071364),(1366,76171182140357687318487176),(1367,139100905971886),(1368,37783433305411993916112928),(1369,37783433305410893599178784),(1370,262473514794756239832709087236),(1371,7708197100478707265419444872511524),(1372,136901345706132),(1373,12618144956902162448454),(1375,106390158035979087915786269),(1377,134152566595732),(1378,1724931989905834064),(1380,945894393560867997995703713830),(1381,139100368904325),(1382,140754200363189),(1383,1711437685778513980),(1384,140754468937960),(1386,38386973855493775927328800),(1389,810733705034899477),(1390,3121493),(1391,114860497212360430753120276),(1392,9445818460800285515857),(1393,140754200363237),(1394,1080989268317282413),(1395,8892402627796626964589),(1397,134153036538020),(1399,13422207001),(1400,37783433282889047305846804),(1401,37783433354950489835978772),(1403,103915996954781),(1404,851279847052804124),(1405,1711436584052219964),(1408,1157565308677881968),(1409,900805693085523989),(1410,1098981675319574661),(1411,1098977826827509908),(1412,8560140525649903517832),(1413,8560081976655388778629),(1414,314470321470415540720478142508),(1415,85768416796697),(1416,1720444882952634419),(1418,9335047910078071152704),(1419,12618144956902162473030),(1420,1148555359906676895),(1422,9445881516150522241214),(1423,1126034062429560979),(1425,38386973832974677473402909),(1426,628937015609960920239196766355),(1427,72845455238512379174199438),(1428,14020088513050473963612),(1429,29319845718422572300247071),(1432,314474553079800153585719427120),(1433,9224471039423098011795),(1435,1535796200598110268),(1436,136901815607460),(1437,12544348967910376710169),(1438,8264952076524132671509),(1439,14093884496544566927454),(1440,12544348966810663755796),(1442,3137895),(1444,3121509),(1445,1031423831812767891),(1447,6567608391626700038167),(1449,38388006841633956014825492),(1450,38388006850642804537008153),(1455,8892375604548789969060),(1457,11946500231),(1458,703177750965524787600768081940),(1460,123314603042287727034376258),(1461,4464580491881843671062),(1463,9224227824150619873437),(1464,1724930340168572950),(1465,4686036011203080994878),(1466,9445872513900143747260),(1467,1080980467325198420),(1468,38388007003775639040278559),(1469,1535796200598241372),(1470,124807187701924),(1471,124806717800596),(1472,1085493417432424617),(1474,1144019321397559454),(1475,13208364209916231598147),(1476,14020088513048594579485),(1477,1031423832416747653),(1478,139105066721452),(1479,13208364209916567396390),(1480,9372067511108141121694),(1481,37783396443444095414935572),(1483,27918278760),(1485,64079746868077093224218708),(1486,111225861386506744800010288),(1487,11946737727),(1488,1720513058311233630),(1491,139654352773268),(1492,136904835899456),(1493,1153061709319479477),(1494,6494006103054195196039),(1495,761196308224704647),(1498,9445881516150320775340),(1499,1134992874849968189),(1500,1135017067729657917),(1501,17114243231),(1502,968373436022988947),(1503,968373436358566035),(1504,38388006895683750760792096),(1505,4685909893919564873760),(1506,12987079838376621506589),(1508,12986944727088862855199),(1509,314466089898014508338383159316),(1510,657599221734514713),(1511,9445872510600199241915),(1512,1026918033095172228),(1513,77380587633871627382005948),(1514,13208440776058035019846),(1515,119860593524800),(1517,12987016787981436035104),(1518,9445881516149314142367),(1520,761195758468890769),(1521,12987070831176964505632),(1522,14020097521898996146236),(1523,208915598762076),(1524,1711436584052031547),(1525,1711436584052023325),(1528,479138177930515798609932275562850868928544),(1529,1148557009375576286),(1530,1153061709319749791),(1531,1139542110049312935),(1534,1711436584052072507),(1535,114861087508177387602452557),(1536,14020088505352482988085),(1537,886471457437845056170932953120),(1538,13134568226422474448964),(1539,1026940575633997924),(1540,210015244607582),(1541,1720444882952659003),(1543,1157494381789184064),(1544,134702322122836),(1546,72846340826363998915141768),(1547,108312969494662),(1549,1157564208629153856),(1550,1720444884026376251),(1551,981901280825409620),(1552,1148557009375445173),(1553,37887298265750795507885342006801834129),(1554,1148515773259808937),(1555,14021056788617746849869),(1556,2271899778577775274351287710793772),(1557,117110136447109),(1558,1148557009375109293),(1559,981902380337037398),(1561,9335169515514481582200),(1562,9335151509363249086651),(1563,2535581006341135292622127065735221),(1566,9445872508951535780027),(1567,1148557009912316094),(1568,77380587633869974691815598),(1569,122060220711059),(1570,38388006895683750760775712),(1571,38388006895682649101434911),(1572,122408425186410819356295234),(1573,119688342092277903713206338),(1574,38386973864499874327928857),(1576,12987070831177568526368),(1577,227056332455986),(1579,959366236432547868),(1580,8276094662233603991440655548694560),(1581,959376134184804486),(1582,1711436585126035547),(1583,1711471770639106140),(1585,29319919527918515347783700),(1587,9445872513900143747292),(1588,1117003217701371920),(1589,38387896273767753061204000),(1590,9335137994714465509540),(1591,140204444623077),(1592,959366238379032733),(1593,1080994217999245484),(1594,12544348966810663755801),(1595,9408979020804116619421),(1596,13208337187768711651407),(1598,12544240884268098854917),(1599,42373645531031202444530924789579612198),(1600,23690420328),(1601,4464580493531580956704),(1602,14020088513050138124341),(1603,1157563659545428159),(1604,139100368904345),(1605,206716307038309),(1606,12987016787982039916561),(1608,959370086871089300),(1610,1482918),(1611,981897982155915292),(1612,77380144857966262831538351),(1615,38387453493361538668937248),(1616,29319919527919614859411478),(1617,37782510954692559136620573),(1620,115457101755155197662339103),(1622,36573843403010710727557149),(1623,1026930677478531177),(1624,4464580493531446640672),(1625,309519165960709828213360525348),(1626,309514329740872988338164072470),(1629,77380144848956865694269504),(1630,12986944724889504325663),(1634,27649843304),(1636,720662262310903941),(1637,98966248038465),(1638,1360019),(1639,9150490364358582894712),(1641,29319919496391666742583325),(1642,13503584177088541343783),(1643,38388006945224996063715360),(1644,1139514621720789020),(1646,38388006954232195318456352),(1647,711647912471830561),(1648,117110136406169),(1649,136905304703000),(1650,15385147560759206117436),(1651,981897982155882520),(1652,117110136324243),(1653,614085967227608350223638888593),(1654,1153061709319880876),(1659,37783433305411992103944221),(1660,1031423832416788613),(1662,7822369832546333794436),(1664,13245334269153927553118),(1666,139104932995241),(1667,1139547611097112640),(1668,1126034062563754162),(1671,9408979022453182972082),(1672,9445872508950931742893),(1675,1044928033289609351),(1676,711654512695975969),(1678,1720444882952626235),(1679,1585320401457225760),(1680,152464114477142015958780054190553332850734),(1682,119688268305299409180672066),(1685,9335137994714801275044),(1687,13134550210374361653293),(1689,9445881522747389509662),(1691,140199276650655),(1694,138553565610008),(1695,6235715655576511996049),(1696,1711436585126027349),(1698,810731503931105332),(1699,113263121064103),(1700,1153061708514443436),(1701,815237302916988956),(1703,123153423269941),(1704,8855247886883912065045),(1705,6567802082150308675608),(1706,8412526029114077519893),(1711,132503634845865),(1712,83571004317720),(1714,119860593524838),(1716,140754602934431),(1717,125906699329705),(1720,13134550211474074664996),(1721,11745411231),(1722,138546787590169),(1723,10201538613),(1724,12819202207),(1725,4868370107317572902643869789921426),(1727,1031429330176303261),(1730,139646433435701),(1731,631425893485956111452408717448),(1733,6678405971101289545751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a400c800511b9 0x1dcc36788cf0346 0x103c239847f0822 0x1a3447181450ea6) (w 0x51c320800113f2 0x34c04180990392 0x55c00183f501ba 0xcc409388da800b)) (q (w 0x16941e38aa705d2 0x3fc07e885711ba 0x11c423f8473000a 0x5143a98411081e) (w 0x122c41988cf01a6 0x238c469854f07ea 0x190400089f90d1a 0xc0ab81c901ba))) (q (q (w 0x1604181470132 0x257406ec44d124d 0x341467141279a0a 0x264041829d028b) (w 0x9cc18541478006 0x295414b82450122 0x37c3a48a53039e 0x6541a5813b070a)) (q (w 0xf1c3f98b1700d6 0x115c41c85950422 0x1024312854f040a 0x26404186090842) (w 0x13940a38661000a 0xc2ce86a50966 0x2f6c5e484048277 0xfd43b08775084a)))) (q (q (q (w 0x9fc44c4147896a 0x1b5417486570aca 0x32406d8147134a 0x26430486350006) (w 0x51e0ba80050106 0xde41be84df0ced 0x51c63184710fb2 0x12d40ba8cd31072)) (q (w 0x24b431a86c710ba 0x139423d854f040a 0x276468286d90c4a 0xfd4210831b028a) (w 0x20c30480030002 0xa7409d80050132 0x137418040998006 0x17043e584f28277))) (q (q (w 0x143c2c5813a828f 0x18d417086590cae 0x339c287807c8277 0xc2461f84d909ba) (w 0x234a03ec6090276 0x1430486250a9e 0x4ee2528b14800b 0x18920abc2bf0339)) (q (w 0x1402e419d89aa 0x68e5398762800b 0x1ac20d8c5ff1741 0x2804208832d1752) (w 0x17f432781b10fb6 0x23720d8c4b307ea 0x267c3b387e1167e 0x1b6402e41c98966))))) (q (q (q (q (w 0x1646f800483df 0x80e002853315a1 0x19aa102c19d1125 0x162c2d242558fae) (w 0x19740ab851484ff 0x640b7885704fe 0x28043b98411065a 0x17b431386d30d6a)) (q (w 0x197c238847f08e6 0x277c0e487690ec2 0x14cc30483f5133e 0x224c06984b3119e) (w 0x1a34471853511b6 0x7e42d24019800a 0x318c0d8885708e2 0x236c00c810d01fa))) (q (q (w 0x238c41985351126 0x2374101868d0916 0x1430483f501a6 0x2df200cc4b30d8a) (w 0xda428b85150ca2 0x236c56681b70412 0x237429a889311a6 0x644588d0711c6)) (q (w 0x6600285330c12 0x182421084090409 0x644f1810709ca 0x189200cc6410d8a) (w 0x14cc30480191386 0x1f1a002c8df000a 0x19c541401988d6 0x4361eb8a8c80cf)))) (q (q (q (w 0x2b220abc77509d5 0x179a0d8c78b136a 0x15f452185b70742 0xfb44c541c98c22) (w 0x80e23782bc83f3 0x44005800f0e91 0x9fe2418c62840b 0xaf646385391181)) (q (w 0x14e44b242ef8542 0x14dc46e430192d2 0x4ea185c0010613 0x7e42f381c907c6) (w 0x30f42be8a431abe 0x1024471830b11b6 0x446988930a66 0x237209dc00511ca))) (q (q (w 0x409d81c98a72 0x239209dc00511ca 0x64a0fcc0050616 0xb84174825b0396) (w 0xf5c13085e68327 0x1dd40be84eb0fde 0x1d8c2418a0118c6 0x36426388d90966)) (q (w 0x15f42bf81931066 0x4ec458853307ea 0x203403881f911b6 0x1447280011126) (w 0x724471413b91a6 0x2394000813b0393 0x239445882a1000a 0x85c584413b800a)))))) (q (q (q (q (q (w 0x14dc46d8b750daa 0x14cc406807111ba 0x23a431a88d31126 0x1447280010276) (w 0x1447288b10542 0x1447280010392 0x2fdc1b281e08277 0x96c46985df0bce)) (q (w 0x17f45ba8aaf05be 0x224c0db8c6d0a26 0x14cc0fc88db0afa 0x185400288e50002) (w 0x82c406413b8276 0x4ec0e441e19126 0x4ee00288e50002 0x2de2fe8085016d))) (q (q (w 0x7f419282771069 0x53c5378a5310ae 0x13bc28f866b05da 0x26d43ba8abb133e) (w 0x10343a98a010cbe 0x12cc00083f5065a 0x334c11480be829f 0x7f43a888570572)) (q (w 0xa540e581cf1af2 0x14443018601052e 0x429983f5029e 0x6cc544414f8966) (w 0x1974238814f0417 0x42998071016e 0x1844458800511ca 0x4ec2d88c0f1836)))) (q (q (q (w 0x15f4469857f0c82 0x7e446e889311b6 0xdbc10e8088829f 0x1fbc13083ef015e) (w 0x318c1a5816502fa 0x20cc06c84831646 0x2034038814f0326 0xfd4469857f0542)) (q (w 0x1447280010a66 0x7e446d857d1162 0x16c46078c1b0966 0x72444986410276) (w 0x53e00288e50002 0x40fcc30911b5 0x9fa10bc00511ca 0xb9c66c80c1161e))) (q (q (w 0x6dc0f08aeb112a 0x18541fa88d3042e 0x306c2598893029e 0x190409d85b1181e) (w 0x1447280010392 0x4ee2c281fc800b 0x33b20a7cb6f03f9 0x78617082e90b52)) (q (w 0x29c42d380190cf5 0x19642c2858319da 0x663418635144a 0x20fa10bc5cb19d9) (w 0x161410b422982ee 0x9de2298822842f 0x19742c58d79029d 0xba64da8c08829f))))) (q (q (q (q (w 0x7d2082cd790209 0xb404441f58b2e 0x22630484e2805b 0x127a184c26d19f1) (w 0x18440ec430b8a7e 0xc8619083f683b3 0x2e7219bc31b0d85 0x14d418743498a72)) (q (w 0xd8618d86a0861f 0x7821b2c68307b5 0x174c10b41e18d06 0xdf60ba88a0842f) (w 0x2ad21afc61b06bd 0x3404b4389863a 0xe2e3308d8a812f 0x101a1c7c1f10d4d))) (q (q (w 0xc7c20243b78aaa 0x7d62ab81f48777 0xd52043c41b010d 0x1a440a5435587f6) (w 0x1f62a1807c8297 0x58a0a7c611029d 0x3e42c641638642 0xe9c1a3836906ce)) (q (w 0x86c0e1826f03fa 0x107c28689fb0012 0xa2c2ff865d0c0a 0x3cc14386150946) (w 0x62c1e041c385ce 0x25e1c180968317 0x1f2190c0fd08b5 0xb840a7407d8d02)))) (q (q (q (w 0xd1e29d8352829f 0x255a1a9c4231071 0x210a1e0c921089a 0x2621e1c9570846) (w 0x31429a83c79246 0x140a2847b08a6 0x29d42f140c5820e 0x2332062c0c50a8a)) (q (w 0x3140ce86810b56 0x1430484210812 0x248c2998098828b 0x514347844d0c4a) (w 0x51602e80050c12 0xf1a1edc29d1199 0x121e3c5330a9e 0x18e409d43db87b6))) (q (q (w 0x4ee17086590cb6 0x1ff4208806f0481 0xf5c1ef834b1402 0x25f44f6851b0fb6) (w 0xfd42ad89711812 0x2140fe42418966 0x53e0a785fd0c72 0x1892170c29d0009)) (q (w 0x53a1f2c6090d1e 0x3f45b843f7913e 0x20c21fdc4b31952 0xfec241885507ee) (w 0x14d463188bf08e2 0xc68288c71182 0x22f446184b3030a 0xf1c1f283f505c2))))))) (q (q (q (q (q (q (w 0xc5412a4405800a 0xfda12acc63081e 0x14d440d825508e2 0x12cc1fa881d0b2a) (w 0x207c04c8d051046 0x2c5a203c00508a6 0x19ac1a587dd153e 0xf5c2da806f06de)) (q (w 0x323465e832d0fca 0xdc43a987730822 0xd5463182c908fe 0x201454e803305ee) (w 0x200c4118099080e 0xc6c1fa8453103e 0x341400286a50966 0x12941a28514880f))) (q (q (w 0x247c0a781b30b16 0x169449081f10a6a 0xd1668289270d72 0x37c0458a550e91) (w 0x148c08b83850df6 0x2aec047834b06a2 0x1ce43ee87df153e 0x2914335806b032a)) (q (w 0x16d42df87f30e12 0x1dcc65e8c8d07b2 0xd54631847f06e2 0x5d417b82c90582) (w 0x2641a2885d0066 0x248c4098839124e 0xfd42048d05080e 0x12cc202831b078e)))) (q (q (q (w 0x202a045c0050d4a 0x10144ec808b1466 0x25ea045c14500ba 0xc4c8802f0a6a) (w 0x102432089891a0a 0xf1c1da82790842 0x291c3cd402f800a 0x23e1368acb1496)) (q (w 0xfd4047827f1091 0x1eb2047cd050966 0x292c565826d148e 0x9fe2d28864828b) (w 0x9fc29a82410005 0x35ac0d7814507f6 0x9e430482e715d6 0x21020a2c005030a))) (q (q (w 0xf0c29a8c630906 0x1452120c4b307ea 0x6dc328827f86d2 0x21121a8cd6b0412) (w 0x9040018c630906 0xfd4312814506a2 0x61425982790c12 0x614682808f000a)) (q (w 0x14d41e0408f800a 0x49c001835112aa 0x115c047819d12b2 0x10842048107005e) (w 0xf1c1f282790c12 0x114c414402f800a 0x49e29a881c811f 0x208c00183511036))))) (q (q (q (q (w 0x1904373881f0c4a 0x51622982790c12 0x5144098c8906a5 0xed401789d9038a) (w 0x1740458005078e 0x22e2628062805f 0xbc46482e11049 0x79c12f898c828b)) (q (w 0x6944b580650a6a 0xa0c042890f12ee 0x294c132860304ea 0xc1c69b89ff0d6a) (w 0x1d8c16589950eba 0x257c091884b0d4a 0x23241fa84210812 0x260400280370a66))) (q (q (w 0x27540a2805d005e 0x1972042c02f028a 0xcc41dd41238bfa 0x280454f84111576) (w 0x2c3433587db0fba 0x243411a810112ee 0xb241aa82f71302 0x318c23f80330582)) (q (w 0x265426283f502ea 0x90629a8976846b 0x8d44af42cb931a 0x21443780051192) (w 0xbc0a289d5005e 0x1a640c68928846b 0xb0416484710242 0xcc5e18bcb057e)))) (q (q (q (w 0x13144c0895f02ea 0x25ac02e814505ee 0x2144378995046a 0xce01788c9000a) (w 0xcc01789d50289 0x361c2d38c328067 0x2a62090c6831522 0x29c444d81fd0406)) (q (w 0x642fd89af0242 0x636341863503c2 0x1dd436a810d09d9 0x212c24187631402) (w 0xfd42108071031a 0x260401b85331192 0x144af8175096a 0x514017808510de))) (q (q (w 0x24a4019868300ba 0xdc1658085805e 0xbc4c0800500ba 0x14cc038809e821b) (w 0x27e0028981006e 0x25ac042898d1252 0x1740a2895f021a 0x5144ea8033005e)) (q (w 0x108c4254033805e 0xbc4ca80331912 0x175c09d4085800a 0x73c07c803b03ca) (w 0x2bac667890f035e 0x11c4173899b0efa 0xfd42118c631096 0x14cc01984b30c2a)))))) (q (q (q (q (q (w 0x260400288ab006e 0xbc494403b805e 0xec1658016821b 0x6144558037021a) (w 0x19044af8085104a 0x265401980051302 0x1904085403b805e 0x42e01788aa810b)) (q (w 0x2c14620873f01ed 0x3de5c68a6f14be 0x20941368615097e 0x1b4c1918aae821b) (w 0x109c2388769093a 0x185401783f513be 0x21ba09dc54d0066 0x4ec07e810d1af2))) (q (q (w 0x42c2a683e7151a 0x1a4401984090c82 0xbc412803b07da 0x21bc042884a821b) (w 0x4ee412816d02ee 0x2a346bc88af01ed 0x21bc042810b0a9a 0x108409d810d098a)) (q (w 0x265430a80050812 0x1a44019802f04da 0xec227803b07da 0xda01dc02f1252) (w 0x144c0810b0482 0xee017803b131a 0xcc32080171155 0x33b201dc02f0076)))) (q (q (q (w 0x1a0c30a801904a2 0x2f4c5124019985a 0x19041208016810b 0xcc4c08005006e) (w 0x644c64017805e 0xec019810b002e 0x4ac0af4017805e 0x5fc0c288028033)) (q (w 0x8ec235867c805f 0x14fc11e85df094e 0x16a463b8c670afa 0x1a0c31a8b75155e) (w 0xde58188128067 0xee41c80d9116d 0xf1c53a83db1051 0x2b4207bc05d000a))) (q (q (w 0x42e02e8005078e 0x230c00185351181 0x49c01e410d81a6 0x354402e810d103e) (w 0x3dc08580170d1a 0x1bf201ec0171aaa 0xbd42d286a303fe 0x32843188a5b01fe)) (q (w 0x1f8423880391182 0x3544259816b07ee 0x7bc340868d119a 0x61406188b31186) (w 0x2b6c1fa80d101a6 0x1742a28005002e 0x267c1a783608073 0x3de25983f51576))))) (q (q (q (q (w 0xa4c0f282730221 0x11c41ee84ea8217 0x72c298814f0776 0xbb4037810b038e) (w 0x296c51e87e50bd2 0x1dcc3f08c8d0cca 0x1d9432f87670f22 0x354440e801b01ee)) (q (w 0x36c41484b31a0a 0x207c405807d0192 0x1400b8adb0072 0x115c02e8545029a) (w 0x2cf42048421007a 0x14cc53a401b802e 0x34c461805d0006 0x4b44144039802e))) (q (q (w 0x202c04c853314ea 0x7a4002805d103e 0xf600b8b3d0036 0xbdc6a887e104d1) (w 0xe44668d0502d6 0x6c0f484b5000a 0x34c461805d167a 0x189200dc017007a)) (q (w 0x230c00180398a66 0x1a3c304805d01a6 0x26201ec0170036 0x1a3c01e881f0072) (w 0x182402e80050036 0x6a01cc4530037 0x217201ec05d018a 0xf1c04c8345025a)))) (q (q (q (w 0x102448e803b1246 0xe4002801b00ba 0xe445b803d002e 0x2e9a00dc01b08a2) (w 0xed400b80c10c12 0x17400283c70036 0xcfc02f83248037 0xe62328b4b0412)) (q (w 0x1dcc56a89b5150d 0x207406788428077 0x48469b818c807b 0x212c02e842100e2) (w 0x5c069882501b2 0xabc412407d8036 0x1f4062c95f01a6 0x2324494805d000a))) (q (q (w 0x25aa03ec01b002e 0x20c04f810b8482 0x34c412895f1302 0x6c4c6805d002e) (w 0x1f4062801b1192 0x17400280171192 0x76a03ec01b1252 0x6c00b80c114da)) (q (w 0x357c0e581e4813f 0x185452f82df155e 0x30404f8071018b 0x1740418533002e) (w 0x1f400d89291302 0x94c1278702813f 0x44655783be821b 0x27c4c680390215)))))))) (q (q (q (q (q (q (q (w 0x5c060892900fa 0x260402e80830a66 0x20944ea80398036 0x6c464801701a6) (w 0x5c0608a6c80fb 0x5c01c839b00fa 0x16a42ee40178036 0xcc5ba83ed155e)) (q (w 0x6e2be86350d06 0x25ea019c6030529 0x230201cc96f0a6e 0xa7c03ec8bf0a6e) (w 0x42e5168956813f 0x48600b829f0009 0x5c002809f0001 0x4ae10586d4824f))) (q (q (w 0x233445b8d4500e2 0x429980050242 0x4b602e8127002e 0x1d5a09dc51f0849) (w 0x52423882550a3e 0xfd421188310326 0x1c445e84b30a66 0x15f42bf82a31016)) (q (w 0x22dc0028127025a 0x48400b80011182 0x197c07b414580ba 0x2afc06b80c70ee6) (w 0x202c0a681891062 0x12cc01d84ee818f 0x19740c988308077 0xbdc01d84710906)))) (q (q (q (w 0x222c0b280c710aa 0x1c405b81450182 0x102421082a31016 0x1844299861f07ea) (w 0x15fc45e8005025a 0x5c00088c1116e 0x174093857d0242 0xec09082308077)) (q (w 0x359201dc017000a 0xd9467683cf08da 0x2de61686831842 0x33b41e7846d180d) (w 0x2dc29b8c2106ca 0xe46878683185a 0x2de30a826d09fa 0x2072063c6150221))) (q (q (w 0x206bc81b0a6e 0xec02e8017016e 0xf0c29b8840816f 0x108c15180d71912) (w 0x5c000810b000a 0x33c29b86be81ef 0xf606080d7007a 0x2d4035819b1115)) (q (w 0xa3406281d7007a 0x3dc0608a6d160e 0x1024320842104da 0x185402e85330c3e) (w 0x5c00080b70076 0x35ac11f8aae807b 0xf601d805d007a 0x18545578bcf03f9))))) (q (q (q (q (w 0x3de15180d6816f 0x44600b80050002 0x113c090c8f1123d 0xf400b80010222) (w 0x44005832a8223 0x17f45ba814b001e 0x1340ec84950936 0xf43488111036e)) (q (w 0xc0201dc05d0076 0x401d803d91f2 0xa7c15e404d802e 0x5c002803b0002) (w 0x72c32582928223 0x14543288653016e 0x35ac172826d036e 0x208c0388926824f))) (q (q (w 0x2484038881c825b 0x824151812d0a72 0x13402e8533000a 0x5c01d80010222) (w 0x249c29c8920800b 0xee1c684f2802f 0x2352026c23b03f9 0xa8408c4111853e)) (q (w 0x4b61db85c28233 0x24a053c091014d 0xa8c3d74045808a 0x51652987508127) (w 0x2541ea804506b5 0x2da022c38306f2 0xcf437c40959a22 0x52e02a81168293)))) (q (q (q (w 0x53e255847709dd 0x13cc277847716d1 0x6364c188b682bf 0x2f82062c0ef0189) (w 0x11243f9883901d6 0x1f9c5f0882a81d7 0x75e22488d28327 0x300c17c887b0631)) (q (w 0x24b442e82ed09f2 0xa640a781a51242 0xafc42c897f016a 0x7c411181cb1072) (w 0x31c0e18a5f04da 0x1448f88b71476 0xa7c083831b0c26 0x1cb44da878b03ae))) (q (q (w 0x1dec3db89a50f82 0x112402e86210f7e 0x28ec44a41d9998a 0xa7c0ec8449116e) (w 0x76602e800503ae 0x5fc0c380eb10b9 0x7642248a0902ea 0x31a075c05d000a)) (q (w 0x21520ecc85501de 0x7863418bf51842 0x21540ec826d071d 0x12a402e8857053e) (w 0x34ca0ecc0eb096a 0x78634181e1053e 0x29bc58f82731af5 0xc1c58c8033052a)))))) (q (q (q (q (q (w 0x184c31a81d903c2 0x3ac25a84a900ba 0x764224892c83b3 0x1eba075c0eb0966) (w 0x20320ecc0e514a6 0x7a614f81e181d6 0x343a101c5470411 0x184c27e8b1f1202)) (q (w 0x2aba104c63500ba 0x82e13682e5184a 0x30ac1058d6b0411 0x1eba104c26d00ba) (w 0x29bc0e780c701ca 0xc62118cc2b0532 0x347c6908b0d059e 0x1efc396877b09e6))) (q (q (w 0x26642d086210f82 0xbb453f89a30cd6 0x197c4da8c0b0462 0x200c0f0881f0636) (w 0x824414805d0386 0x331407581e91016 0x3312118c0eb103a 0x8c440e8235845a)) (q (w 0x7a440582091052 0x332c0f041e981d6 0x764282420981d6 0x201418382091856) (w 0x7a425984b51052 0x766075805d0c82 0x5fc40181c30411 0x76607581e103b2)))) (q (q (q (w 0x76415188b10542 0x343c1f98b6a83c3 0x82c1c58d6b09fa 0x17430982a304da) (w 0x3ae0f081d901d6 0x7a607e82ad10ad 0xeec02780cb021d 0x197c2a6842b03ca)) (q (w 0x1ed446983fd0da6 0x32e3108b6b0f82 0xb7c5578d5f0396 0x175c32e420983d2) (w 0x96c6af8a590c72 0x3943a881cf0196 0x2f140f4820914be 0x76430988e91066))) (q (q (w 0x1740f081c31856 0x238c27784711a3e 0x8d447440cb9902 0xa8c46f80eb0196) (w 0x3940a240cb83b2 0x215c6158a1f060e 0x12cc25a82a311d2 0x76402e81e10196)) (q (w 0x32e0ec82a311ba 0x32c0f081c3161d 0x14e441140cb83b2 0x5c22480eb903a) (w 0x7660fc80ca828b 0x234c19d812706e5 0x14cc02e81d703b2 0x32c04f81d78196))))) (q (q (q (q (w 0x14cc02e8071018a 0x32c07b80cb0242 0xa7c45b409f83ae 0x112466540c583ae) (w 0x3160eb80c501ef 0x357c0ebc1cb03bd 0x6dc6b582df155e 0x14cc02e809f018a)) (q (w 0x49c177409f8196 0xf400b81450676 0x27c065853300ba 0x238c29d88da813f) (w 0x32e04f88d8818b 0x32c093c44111a5 0x27c00289f08197 0x1eba04fc09f1032))) (q (q (w 0x1104409414581ea 0x2a04fc09f088a 0x10aa0ecc3e307d2 0x27a0f0c0ff069e) (w 0x170a04fc0cb0546 0x61c3f340cb84a6 0x153443b41e982fe 0x3d45c5420980d2)) (q (w 0x86c10b858c8417 0x2ce427d80890a16 0x248a044cacd1756 0x252404089810876) (w 0x10f44914081903e 0x237a040c9490102 0x17210bc8c3190a 0x153402e42318a82)))) (q (q (q (w 0x8f617487c88477 0x90624382d71561 0x94663c83b313ed 0x205412ac2a311a9) (w 0xab600288d684d3 0xabe46a809f11ad 0xa6a160c2a31029 0x1445d404b8096)) (q (w 0x143a542c99172 0x1460f42cb813e 0x151c02e42cf985e 0xb860ee805c85bf) (w 0x1d22173c05f00b9 0x20440db83091a2e 0x2742174c5330242 0x2dfc1a142ef8c42))) (q (q (w 0x4bc17542f98382 0x50415a82ea825f 0x934127874c8283 0x2fe13a80be849b) (w 0xa2a175c00111ad 0x9e415f82d31462 0xa60148aac8603 0x3561bc839f01a9)) (q (w 0xc8e002809f1261 0xcf645d809f0591 0xd621a2c53d15c5 0x1ee42074351878a) (w 0xd664ed8a1486a7 0x14a21adc3830c7d 0x317219ac52b066a 0x17a4483436188ea))))))) (q (q (q (q (q (q (w 0x18a405885c286cb 0x2c62b385350b2a 0x2e4a1b8c2a3121d 0x1d221bcc48d0f72) (w 0x19221c6cce7087a 0xa8c1c6438f88f2 0xe361c3837b0702 0x1f1c1cdc43b0e91)) (q (w 0xdec1c38381071a 0xe7e5e48c58871b 0xc9e19483270859 0xed606180d10d51) (w 0xdec1c0838d17ad 0x2aac603438d870e 0xefe2d885330a76 0x14ec1df8619180d))) (q (q (w 0xf0e13686068783 0x2aaa1e3c5390f59 0x1d621e7c5430c16 0xd962078af306ca) (w 0x111c22480b9121d 0xdec1c08387040a 0xf5614f8bd68173 0xf3c48783c70105)) (q (w 0x1d0419585b1180e 0x1d2c3a28205064a 0xe3405c82cf185e 0xf1e1c0837b070e) (w 0x243c041861d077d 0x30bc19287410656 0xe1c1c682cf0e96 0x2f5a041c38106f6)))) (q (q (q (w 0x20c22987af053a 0x9e410283c709fe 0xdec1c380b90e8a 0xa743a840838702) (w 0x14d43d640b98f5e 0xb3c00183cf0e8e 0xcac2d884470e96 0xe3461783250e82)) (q (w 0xdec1c08387040a 0x315c20f43bf8106 0xf1e30d8471090e 0x159c50d809d0c99) (w 0x16c4555809d8e8e 0xf1c3db89a70c36 0x1d2c22083a90652 0xf0431087410006))) (q (q (w 0xcac19280830f66 0xe3461782cb0ee2 0xe1c10283bf121e 0x2721e7c37b0702) (w 0x269c1e383cf0a8e 0x110431083a90f6e 0x186c3b882050652 0xb2c1e080030e96)) (q (w 0xcac19283bf121e 0xdec1c0838d185e 0x20c3d98741070e 0xe7452240838e8a) (w 0x123c23e82c705b2 0xdec1c083d4813b 0x64404b4205870e 0x73c0ee409789a6))))) (q (q (q (q (w 0x166c04e89dc8323 0x269c2b386290d6e 0x1e9c3da89b50f6e 0x12341a3409d8f7a) (w 0xbfc63f42cb925e 0x113c4a18c830952 0x25342a681e71abe 0x12340b4891b0596)) (q (w 0x71c0e582bb107a 0xa1c4a882bf072a 0x6d40328883125e 0x2eec430826d1856) (w 0x251c44a89450a6e 0xa8c40b829f1176 0x153448d42cb80ba 0xaec0cd806b03ce))) (q (q (w 0x8fc44581af04be 0x9b430f80e1106e 0x291c3d4438d9776 0x1bc21c6c26d071a) (w 0x18544a8899d13d6 0xeb443082f7174e 0x24bc4a1829f1176 0x120442843958cc2)) (q (w 0x6244a88537107a 0x227c44580c7128e 0x187c44a8945072a 0x22ec151881700ba) (w 0xe564978943053e 0xea607080ed0f51 0x22ec1518817072a 0x22ec1368a47053e)))) (q (q (q (w 0xb2a1cac05d053e 0x22ec151881701da 0xd1c4a842cb853e 0xaec41e8483018e) (w 0x9b441b823f035e 0x384408894d128a 0x20bc16587a9071a 0x174497839512a6)) (q (w 0xa7c45d82a3102e 0x173c42c40c79286 0x1140cd42cb84da 0x29546448357078a) (w 0x2dcc122824712a2 0xeb422481fd14c2 0x2d417682b309c2 0x73c02d8a53175e))) (q (q (w 0x6bc30d828b1286 0xb2c4a9826d10b2 0x22544a289470a6e 0x29fc5f8404581de) (w 0xc642838c031952 0x26943c589b50ef6 0x1edc3da87bf0e5a 0x13e43108b730f82)) (q (w 0xeb443081750a6e 0x7f4537889f05da 0x1143d48ce9056a 0xafc1658953128e) (w 0xa2c0d281af128a 0x216430d8c2b112a 0x23cc4a180c701de 0x205c14f88bb04da)))))) (q (q (q (q (q (w 0x3242022c05d0546 0x3a42e640b581de 0xa8c4fa8816818f 0x1943d44045808a) (w 0x17c4578424580b6 0xa0e38b82830bda 0x292165c481132d 0x2a1c6c0af0792)) (q (w 0x19321cac4a1092e 0xb216cc2d90ade 0x161c365402d8432 0xf062598c44877f) (w 0x2722032c06500b9 0x152c02e43c58812 0xf3e12381fc8793 0x232c164843b116d))) (q (q (w 0x18bc59f42c9878a 0x1ce439987091896 0x179410f83ce878b 0x22621e7c2b30bce) (w 0xd262b583490402 0x144c28b83a70051 0x12cc4ef40298372 0x159c29a8c0487ab)) (q (w 0x12041fa8c6287b7 0xfd4240832087cb 0x26ac2f58c6287cf 0xf161e2833487ef) (w 0x1e221fdc78b136a 0x17640f343e987d2 0x101621e876c87fb 0x101e07e830710a9)))) (q (q (q (w 0x22da1a9ca8506a5 0x332a07bc8b901ee 0x101419e440b887a 0x101632082c91192) (w 0x172208c0210711 0x1044207406f80de 0x1041584411881a 0x169c26d8bf28083)) (q (w 0x191409b8a148563 0x1ed415489a7136a 0x18845b98a930f6e 0x12ac20841378c52) (w 0x1ac02e441187ea 0x116e51f85c0883f 0x13bc0c28179026d 0x4de31087bf0ef6))) (q (q (w 0x347452282d105f5 0x18a43348a150466 0x4da17dc7110e46 0x18ec33b4137890e) (w 0x906314824088bf 0x22dc41c80e91025 0x18c5a28bd488cb 0x11a6151893c80c7)) (q (w 0x24ca128c3b104a1 0x84c02643b19916 0x7760ee804d8566 0xbba235c17f19ed) (w 0x29ec2938521162e 0xaac49c446d953e 0x1924140801f0166 0x12041a7840f0e3e))))) (q (q (q (q (w 0xbbc29483f5133e 0x280425986290636 0x2a7c53d87db134e 0x7e3ee846d0f1e) (w 0x14dc2918b1713a1 0xaac13d89388503 0x1c7c32483310166 0x12041a78509081e)) (q (w 0x14a400f83f5133e 0xc6c236828105de 0x269450084b30c52 0x2a7c53d87db134e) (w 0x7e27c87dd0f1e 0x9ec1988139066d 0x1c7c20686490166 0x267c240834f081e))) (q (q (w 0xbbc29683f518a2 0x29ec3ed89a71402 0x1dec3ee878f153e 0x140a09cc4f90fc2) (w 0x14dc4e883f50902 0x12cc314801f0272 0x7e3ed89a71402 0x10ac21285ef1549)) (q (w 0x20ea09cc78b0cbe 0xc9213dc8d505a6 0x1e6a140c5170686 0xa040e082ab8106) (w 0x10043af41c18c32 0x2c1c41b8ba68503 0x3c415542ef84da 0x5c4431433781c6)))) (q (q (q (w 0x29c443c43438ff2 0x232400088ba8803 0x144a744259172 0x2a40cd442b927a) (w 0x66e1398a608153 0x4ca0a2c0e50289 0x33544e341338552 0x186c526446d901e)) (q (w 0x516077814488df 0xfa217cc0f505f1 0x1a0404443e98a7e 0x11ce29d86208113) (w 0x4ca1e7c04d079d 0x14fc00d41338aaa 0x3561d380d48037 0xc9a0f5c1eb0499))) (q (q (w 0x14ec04e424d8952 0x4ae2a0812a813b 0xbea0f5c1eb1a41 0xba445b42fb9812) (w 0x4193c44f05d3 0x25cc02f8a54874f 0x20144dd88951026 0xe9c665882901ae)) (q (w 0xa7c151805d0002 0x13441e883cb09a6 0xe9e15180051a7a 0x402e829f064d) (w 0x2bdc02f80f8864f 0x22546b580f992e6 0x26ec40180eb01ae 0x1441380010a66))))))))) (q (q (q (q (q (q (q (q (w 0x6dc18580ea8797 0x132c1e8cce701ae 0x17400083cb1052 0xc9c66583a70546) (w 0x201426683d08797 0xa8c02e80010796 0x204c1938ccb074e 0x204a1d3c2a3064e)) (q (w 0xba614f82e90546 0xf2e433853710c9 0xf464bc853712d9 0x1a2c44d85811515) (w 0x3e4401447780ba 0xfb423b882916a6 0x35ac06080eb057e 0xa8c02e8533112a))) (q (q (w 0x209c06b8ccb04da 0xa8c1d382e9064e 0x17400083f5000a 0x2cea174c80d01f3) (w 0x75a193c48d166e 0xafc1938af904b6 0x239c3148d6b0392 0x6dc0008533000a)) (q (w 0xba40fc80f900ba 0x3120ebc0f90002 0x31612f82131ad6 0x7e434585811975) (w 0xa4453880c50392 0x75c02e853311d2 0x3e41b980f90002 0x85a062c0f9098e)))) (q (q (q (w 0x4ec50a40f98aaa 0x24e462983768277 0x3ee07f80fb10fe 0x192207fc1f103ed) (w 0x24ca0ebc62b08c2 0x2a7c21341f7800a 0x2cfc63587dd0212 0x235a10bc4b30b2a)) (q (w 0xba647288d5018a 0x145a193c6291651 0x27c49a4373867e 0xa7c46e43a7800a) (w 0x9cc44b81fc88c3 0x72c57b44778c06 0x11e61368d6b0526 0x6626c81890031))) (q (q (w 0x11ee0ad80c51325 0x45a23ecd751325 0x345c3b8447f8182 0x232c1848811036e) (w 0x14cc1e888ad053e 0x264c23e88270002 0x108c42643d191ce 0x11ec4b080c101d2)) (q (w 0x18ec26c867a8847 0xa743cc83d08917 0x134019448f91ce 0x6dc0f387c516fa) (w 0x263c4bc853512da 0xc29983d10592 0x12564c288ad091e 0xc299815d07a1))))) (q (q (q (q (w 0x5764c288ad091e 0x1454144821f12fd 0x17c041836904e2 0x57434b849500d2) (w 0x25e429a896d036e 0xc299898f1256 0xb2423d8a41130a 0x17e1e888ad091e)) (q (w 0xccc24184591099 0xa4414b82ed039e 0x221c4cb847b12c2 0x9b452088ad00be) (w 0x3041e8848f0592 0x11ec4b088e7030a 0xb2402f8887174e 0x22b41e8848f1482))) (q (q (w 0x209c2118ba68107 0x221c4cb88e70106 0x290445682c900be 0x2e9a02fc3d1091e) (w 0x2c1c41b861b01de 0x20e30d80ef04da 0x24fc02f843d12a1 0x682041c92b0106)) (q (w 0xeb4277415d8bf2 0xafc0d28cb28343 0xcce2b3828b051a 0x26942b98d2f082d) (w 0x5cc27a43d1934e 0x1c1c489441787be 0x11660c28be28847 0x18ac31680fb084d)))) (q (q (q (w 0x1e7a07dc65f0bd6 0x2ed4245825f077e 0xefe2a7868717ba 0xbdc0ba84bb056d) (w 0x123e443805c88f7 0x12cc188851f19b9 0xa44d088be892b 0x1eac44387b301f6)) (q (w 0x2ff438285fb04ea 0x1c4928a530066 0x3440618407134e 0xf9465087750ee6) (w 0x120432088b318a2 0x23341f3854f07ea 0xd341a78185092a 0x202c44880030a3a))) (q (q (w 0x22f416488b108a6 0x22ec30f89cb0252 0x1e46188b70876 0x103c2e283b51205) (w 0x1de41688a010f4e 0x15b45ed89a90eea 0x3460c2848107ba 0xb4418682371489)) (q (w 0x16e42df808d0c9a 0x1dd43e9845906fe 0x1b043ae8a0114e6 0x120406883770822) (w 0x1042046c4ab07ea 0x2acc3e783dd1432 0x23431682c317fa 0xf9c0c284810a6a)))))) (q (q (q (q (q (w 0x34618383be811b 0x1c254808d118e 0xd3c1a685230a3e 0x23341f388551166) (w 0x230c4488003092a 0x22ec229880b030a 0x22f445b89cb0876 0xb2430f88b10252)) (q (w 0xf9c0688854800f 0x22440018495119a 0x1c50884a91186 0x114c405818507ea) (w 0x120421d88bb1162 0xb2430f88b71396 0x1042046c129117a 0x197c500877317b6))) (q (q (w 0x1eca068c4b10ec2 0xcc52982750052 0x3442148407124a 0x231c29a88bf0c16) (w 0x23340038a11011a 0x120432083e7092a 0xc2a7818507ea 0x22c4229880b1122)) (q (w 0x272c09488bd0592 0x22dc21d88bb0c3e 0x1062003c8c11186 0x11da014c0fd098a) (w 0x121c452408d8bf6 0x1c20588c881a3 0x1c409540fb916e 0xf9c24a880b119a)))) (q (q (q (w 0x1f445e889102ea 0x1094062805f116e 0x230407d88bb067a 0x3ee20480071192) (w 0x1024212840b116d 0x3ec00388c9057a 0x109421e88b681f7 0x230420485390253)) (q (w 0x4a2095c0071192 0x172094c0070812 0x34fc60b423784c2 0x2bc0f380ad005a) (w 0x2c9c130843d0122 0xb6038818f07de 0x249424a843d1175 0xb43f68187011a))) (q (q (w 0x232c227889f117a 0x22dc03e84051122 0x4ac46381290a66 0x215446080071192) (w 0x1c4648ccb01f6 0x1e00388c901ee 0x1912016cbe100b9 0x1f624284eb0722)) (q (w 0x117a003c0071161 0xf34024408d8706 0x2df447782868093 0x120c49f40af8c36) (w 0x3ee2fc82ee81ef 0x1a094c09f03ed 0x16cc0ab412b853a 0x12042078af31402))))) (q (q (q (q (w 0x7360e68b3e82af 0x26720fbc7f1000d 0x17c49f401f803e 0x135c046426192a2) (w 0xaf6240840e811b 0xf92164c6290eb5 0xfc249433d8966 0xadc16a82c50466)) (q (w 0x337465080c901b6 0xcf456a86290782 0xfe24083f50966 0x12cc65085eb056d) (w 0x27c002893a856f 0xdfe1cb857685ab 0x1a1dac82f000d 0x133c6a442918522))) (q (q (w 0x20f4062883a877f 0x30bc0628c1e879b 0x101e0218298880b 0x102e4a380c51269) (w 0x209a208ca5300b9 0x121c41d44198106 0xe9c4a344258902 0xc8e1918942874f)) (q (w 0x7ea22fc1291289 0x273440a41fb890a 0x6e60dc805c88ef 0x223a249c0d311a1) (w 0xd040054497936a 0x126600289428683 0x2bca24dc29d102d 0x12043148cd70212)))) (q (q (q (w 0x18ac25589aa8213 0x20ec002883c893b 0x1d4c0ab8496893f 0x12cc1fa849301a6) (w 0x269c55b41578c52 0x1a24bc567134a 0xf5446b44a1959a 0x120414e80d311d2)) (q (w 0x23443eb888e87ab 0xa7406988e911ae 0x1b2457081088947 0x34c1fa83d50946) (w 0x12cc33084210902 0x20ec0788b9a8213 0x14468805e87ab 0x9c4072828e894b))) (q (q (w 0x26944d3822a851f 0x1264498422b8ace 0x11ee314847a8933 0x2a04253c2bf19c9) (w 0x33c57944bd8902 0xb4c5aa44bf891a 0x235c169883c898f 0xab615688d4899b)) (q (w 0x133e130843b1255 0x134622384311235 0x134448c843b125d 0x134e223892a89a3) (w 0xa7446b44cf899e 0x113457789d889ab 0x2b3400384e50c3e 0x26448c44d78d12))))))) (q (q (q (q (q (q (w 0x14cc21b84431236 0x234c26b854f1246 0x2f9226bc4d70a9e 0x292226cc8c5136e) (w 0x27644698115053a 0x11e226dc4e50c3e 0x20e448f812b1afe 0x83c263853510ba)) (q (w 0xfd449089230132 0x249c469892d1232 0x2464002815b09b6 0x10dc22189d91236) (w 0x26626b84e50c3e 0x170c39d82010e01 0x1e9c19a89051132 0x1f4463c89b50f0a))) (q (q (w 0xc9c4de87c90f9e 0x159c2ca830f09f2 0x262095c6290a6a 0x14d461b4099889a) (w 0x26d409d415b89f2 0x8063a9813b8cbe 0x26f43e483dd07f5 0x16542b385351652)) (q (w 0xf1219ac62909f2 0xcd424284e708b6 0x14d427c88c50e4a 0xb6a19ac5670c52) (w 0x18a424083f5042e 0xcd62ca8334842f 0xf161fa84810819 0x2312163c2c71619)))) (q (q (q (w 0x26dc19343fb958a 0x17ac6354335866a 0xf1e1e38006881b 0xef2221cb05000d) (w 0x3cc00343bd89ba 0x16a464c867881e7 0xcce199800688b7 0x26a2074c0e9000d)) (q (w 0x1a23cc3dd0ada 0x11d4558427184e2 0x1a1c5ee44d78c56 0x122e183848a89b7) (w 0x13764c2809f126d 0x325c54782d317ad 0x1d743ea8ade89bf 0x138e2a388aa89c3))) (q (q (w 0x123427086e1027d 0xb8e171800689cf 0x1a0d7c1af000d 0xa3400342898512) (w 0x6ee0dd8006851b 0x1a145c28b000d 0xa1c00340ef81de 0x3c60788006850f)) (q (w 0x1a071c0e3000d 0x39400340e181c2 0x3b6076800681cb 0x1a07ac0f5000d) (w 0x185400344e98c1e 0x13c630d800689db 0x1a27bc619000d 0x9b400341b5836a))))) (q (q (q (q (w 0x9be137800684db 0x1a16ec2dd000d 0x6f400341b7836e 0xa161428006837b) (w 0x1a172c2e5000d 0x2ce400344fb95d6 0x140e56180068a03 0x1a282cacb000d)) (q (w 0x2ae4003450995ee 0x14365dd80068a17 0x1a287cb07000d 0x2e9c003451d955e) (w 0x14864bf80068a3f 0x1a11fc23f000d 0x2dfc003452396fa 0x14b65df80068a4f))) (q (q (w 0x1a298c8ed000d 0x3044003453d9696 0x152e63880068a87 0x1a2accc57000d) (w 0x1c6c003455d9722 0x15a65de80068abf 0x1a2bac809000d 0x216400345778b1e)) (q (w 0x15fe35680068af7 0x1a2c2cce9000d 0x24440034587912a 0xd7e1af80068b13) (w 0x1a2c5ca57000d 0x30ac003458d98b6 0xc2618480068b1f 0x1a2cbcb8d000d)))) (q (q (q (w 0x325400345999912 0xd1e1a380068b3b 0x1a1c5c38b000d 0x1bb400345a592e6) (w 0x7b60f680068b4f 0x1a05ec0bd000d 0x293c00345a99ad6 0x16d66a580068b57)) (q (w 0x1a15dc2bb000d 0x292c00341c38386 0x2d605a80068b6f 0x1a00dc01b000d) (w 0x80c00340b7816e 0x25604a80068407 0x1a180c301000d 0x22400342f985f2))) (q (q (w 0x31e06380068113 0x1a1e1c3c3000d 0x9e407c446f88de 0x9e6177800681f3) (w 0x1a0e0c1c1000d 0xcdc0034145828a 0x82e105800685df 0x1a041c083000d)) (q (w 0x21d4003415d82ba 0x16fe6708006866f 0x1a20cc419000d 0x3ec00343a98752) (w 0x2be057800681f7 0x1a147c28f000d 0xf5400341498292 0x1e25e800687ab)))))) (q (q (q (q (q (w 0x217a25ec5ef0a55 0x1722e0c09f000a 0xcbc11545c58132 0x269c6a08267148a) (w 0x16ac148422b8ace 0x149e293851684cf 0x104a23cc48508f1 0x11aa209cc051692)) (q (w 0x46441244858bd6 0x17e002805e8233 0x212a2e3c2d71711 0x6dc28a43cd879a) (w 0x92464245c98a8e 0xa5c14c826d05da 0x18a41878b8f038e 0xcd2124c5670b2a))) (q (q (w 0x114532430f8902 0x88401a45cb91ae 0x235a0dfc1bf0a32 0x11246b04221853e) (w 0x112408c45198542 0x173e0db805c8b9b 0x174e02e8519036d 0x14fc2e983fd0a29)) (q (w 0xff619d805d06da 0xa6e1b780430535 0x6f62c081bd0a29 0x106c28c85a700b9) (w 0x12c14d441b8676 0xa6e2c3805c8097 0xa1409145a78a32 0x185c2be8d2b0a22)))) (q (q (q (w 0x146420d853f0676 0x16a402e41238b4e 0x29c434a83cf0837 0x174c4f7832b0096) (w 0x169c07280f50246 0xff428c81bd04da 0x1104223853f0676 0x1a541e780ae8247)) (q (w 0x6f4220804b14e2 0x180c223833b0c82 0x1612025c53f13de 0xa3c07285f70282) (w 0xa32057c641121e 0x243a0a0c60301ca 0x185c025814105f2 0x14fc4f784470246))) (q (q (w 0x5241ca80868097 0x43c0608588810f 0x2bc0c888aa821f 0xf8c1b685d9010e) (w 0x1454300804b07de 0x111c091861713de 0x12e19d853f037a 0x111c02581b71155)) (q (w 0x1724455404b8246 0xcec02589930afa 0xa52025c4470246 0x48c2e640878566) (w 0x172025c04b088e 0x14f445540af80d2 0x2bc66785cd01ca 0x2413686748247))))) (q (q (q (q (w 0xd8c0e0400d801a 0x16341af85f707fe 0x36025833b001a 0x172410183a31559) (w 0xdbc455804b0676 0x34091833b09c6 0x80c1d58aac801b 0x3445585470b92)) (q (w 0x1734091804b0676 0x48e3458b1c801b 0x94c0a0c2c30455 0x1720a4c7db049e) (w 0x34045ea41bd8daa 0x80e0da805c8383 0xdb42f0422b866e 0x207406b8b8f0b26))) (q (q (w 0x97c0ef81e7038e 0x153440d829f035e 0x1ebc2cb8b3284a7 0x13ec22184fd035e) (w 0x291c276851d0b52 0xd4a147c23f04da 0xbe6060882701ae 0x7f45c083691025)) (q (w 0x1504159804d03ce 0x123417c85a9036e 0x5142d2881505a6 0x9b414a8a4704f2) (w 0xa7c1478827047e 0xde217cc80d00ba 0x3042d2833785a6 0x94a1afc29f0677)))) (q (q (q (w 0xa1c10f88131146 0x15fc15c81fd035e 0x13dc40a80d706be 0x291c20182f909e2) (w 0x209c11f826d052a 0x203402e829f051e 0x7f4104881284a7 0xa1a104c2b3009a)) (q (w 0x6d406b82090676 0x15040268b0a8413 0x205410485a90b0e 0x94c3d7858f036a) (w 0xa5411f828f104e 0xa7c136805d148e 0x2b3c5064209901a 0x29cc3ba87d30ce2))) (q (q (w 0x206424088d11402 0xa7c136805f018a 0x77c026829884a7 0x94c40a8145039e) (w 0x6dc2a082bf0182 0x6de14f85a90b0e 0x1340ef854d1025 0x51414281cf0532)) (q (w 0x6dc06b8001102a 0x82440b829f00ba 0x2de44024253901a 0x9e2142c2ed1af2) (w 0x440a84f104a6 0x205c02e81b701ae 0x94e406829f0412 0x73c41482850531)))))))) (q (q (q (q (q (q (w 0xa2c0d78145106e 0x13c4413825309f6 0x35c0008815013e 0x1741048817036e) (w 0x35e406829f04da 0x14740e58ccd1aa5 0x6de14f858f04da 0x1141bc828f104d)) (q (w 0x16a415f80eb0002 0x30440a80d700ba 0x826406829f0b4a 0x1141478337104d) (w 0x16941048a6b0002 0x35c406829f00ba 0xa4a104c0c1102a 0x12341a341dd83ba))) (q (q (w 0x7740e585091006 0xa1c413881300d2 0x206c13681b50a62 0x10d434d40698b0e) (w 0x282c2d58131011a 0xae412488131052 0xa54201857f104e 0x207403487af051e)) (q (w 0x291c10485871036 0x17440a8001008a 0x3ac411826d0c3e 0x1a6406829f01ae) (w 0x6944138497172d 0xa3440d82bf036e 0x208c13685870516 0x1a427880d701d6)))) (q (q (q (w 0x6d602e880d053e 0x6de5f289b7152d 0x1a40da83b50289 0x1a6406805d053e) (w 0x1720a2c1d10b59 0x341402e41b38366 0x746315838e836b 0x3de21280f71099)) (q (w 0x7764a0800512a5 0x5f61ef817d09e9 0x126a104c40d18c5 0x235c30f824994ca) (w 0x111c48d42538112 0x2994304819c850b 0x676142805d0c3e 0x672142c23f0a39))) (q (q (w 0xa420cec05d0132 0xeb42a9428f85da 0x25140d782911af2 0x25342d4826d0a02) (w 0x250c4a9828f128e 0x6d402e82530d1e 0x205c26a8285033a 0x1720cec61f14ca)) (q (w 0x6bc02e425383ce 0x16e02d805c850b 0xa32147c54500b9 0x24b2138c0e104e2) (w 0x120c41c42f99526 0xf1402f43379232 0x24c425a885e8677 0x20fc0b387f8868f))))) (q (q (q (q (w 0x25aa0b3cd1910c6 0x14e4000400d801a 0xd8e2a7805c86bf 0xdb616b84870c99) (w 0x30720f1c1e300b9 0x52c48742a98552 0x52e66480e90a5a 0xa321bcc0cf06f1)) (q (w 0x5e4559438f8e2a 0xb8c2904395890e 0x218421e885c8747 0x13dc42f83cb0002) (w 0x9b41d1828b016a 0x9e21d1c0e90a1a 0x3a41d1886f09d2 0xe8e330850d0b6a))) (q (q (w 0x5d41d1850d1539 0x169413343a382fe 0x6bc0c842679006 0x15c1498a7104ba) (w 0x1f9402e8267039e 0x1434402816902e2 0x10e441e405784da 0x20ec422883f0006)) (q (w 0xc21c88608323 0x5a4431886910be 0x15ec15d85330322 0x7c412e81af03ce) (w 0xe8c290806b04da 0x158a001c0570a1a 0x216a0c8c16501da 0x11520d7c7bb02e2)))) (q (q (q (w 0x16ac27484f1079a 0xa4408b827900e2 0x79c21c816683cf 0x6bc14880e10b56) (w 0xed428681650322 0x5ec0b487e882cf 0x15c286800302ce 0x217c062886e8007)) (q (w 0xc02e405790c2 0x5b4286882a8007 0x216a0b3c00302ee 0x16ac0e781bb01c6) (w 0xa444ff82970a42 0x5b4136816700ba 0x5b440c40038006 0x4a0b3ca9d10c6))) (q (q (w 0x20aa009c7b102fe 0x20620c8c17f02ea 0x15a0d7c02f0452 0x114421c83cd02d2) (w 0x3143fa4057888a 0x2d8a0f3c7f71002 0xfd4248422984da 0x24452a805c84cf)) (q (w 0x3bc1e6817b03ce 0xd5c114811708a2 0x59404b844f0872 0x3141d4409180ae) (w 0x3842bb8439121e 0x25e08b845101da 0xf340bd802d03cd 0x44c22284510872)))))) (q (q (q (q (q (w 0x59402b8091012e 0x3145d7874a80af 0x59402e8245070a 0x1ffc21c8445018e) (w 0x24602b80e901f6 0x6ec04bcd790521 0x1ffc0488229121e 0x3a422880c701f6)) (q (w 0x5c442e409180ae 0x1144048806b03ce 0x17421c844f088a 0x59402b80e9022e) (w 0x24666f834280af 0x7a43fc817b107d 0x184013823f0576 0x15c0b280ed022e))) (q (q (w 0x8a43ff87b0804f 0x186074811701f6 0x1fe2063c4e90a3d 0x18441f817b005a) (w 0xb602b8165004e 0x172089c2191215 0x3840098171948e 0x9b44318061005a)) (q (w 0xb6013805702ca 0xbf427d8a610225 0x514148851d1af2 0x1192030c26d09da) (w 0x1292089c107087a 0x41fa84b30402 0x28c40608113107a 0x1192089c0e91086)))) (q (q (q (w 0x20c089884b08a6 0x7a4427801300c2 0x59407480e10322 0x9c02b81070006) (w 0x64c02e401382fe 0xb4009818702fe 0x9b411f854a80c3 0x52c675411380c2)) (q (w 0x2dca0a5c86f1002 0x2c946578781049a 0x8fc14884f705da 0x1540358ceb0a3e) (w 0x3ec08b826d00da 0x1562cc8083018e 0x24411487ff0f75 0x184089814b00aa))) (q (q (w 0x4c08b80fb018e 0xc0b2802d030e 0x45a009c02700ae 0x24441f80e9083e) (w 0x4c0a6816902ea 0x5c2009c16500ae 0x29bc02e402784da 0x35e40c5805c805b)) (q (w 0x10e02180a680ab 0x4c02bc2a300d1 0x1f940c287f880c3 0x6040c3881880d7) (w 0x14045308bac80db 0x38c284807f0f62 0x8fc6bc82fd01e2 0x257c14880c7052e))))) (q (q (q (q (w 0x2f44280409184da 0x157c03f818b175a 0x35e407885a50a12 0xa440638297047e) (w 0x9b40488185104a 0x18409a800302ca 0x4c036806b02ce 0x2460e7805c80ff)) (q (w 0xa5c07880e30f76 0x9b40c08801018e 0x1692053c0610006 0x209406382970122) (w 0xc13680a70227 0x29e03081350026 0x4c001826d0225 0xaaa089c061026a))) (q (q (w 0x52e07180f10122 0x74c2ae802b0085 0xfc43498115068a 0x8fc28485010296) (w 0x9b427480c7052e 0x29c03f800302ca 0x6ec05e890e8007 0xa441818d790a12)) (q (w 0xac02a82908057 0x44c0b6800310de 0x2092001c061014e 0x13ea015c84b02ee) (w 0x15628e8043850a 0xa5c11f809903a5 0xac01381af04da 0xe009800300c2)))) (q (q (w 0x1f1a009c6350109 0x10cc3d4809f0896 0x1dc41bd83870702 0x17468282aa8057) (w 0xe1c04f87c700c3 0x1fe3b8837b0702 0xac3d7843106e1 0xae03f87a90ea2)) (w 0xe1c015843d059d 0xae3b8838106f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,4362502177),(2,16979255381),(3,1032479775533247790653549084724),(5,119860593524869),(6,1117009819066105956),(7,119860593524871),(8,119860593524883),(9,9445881522748867059900),(11,131954818097257),(12,9408825870374541697177),(13,77078356138427325427032116),(15,2576175535807150023190463012913176),(19,1105972),(20,12618144958001673658393),(21,7416280248647569932412),(22,1556655),(23,702645111263600673),(25,1859774),(27,900805697582309397),(28,1144039658134380649),(29,279807698175895012607363776544),(30,131956697145449),(31,2576175536713696768907899732140064),(32,3911029531088892821543),(33,134153036472372),(34,117655865049153),(35,113260906135695),(36,13423403151),(37,132506520821961),(38,12819341489),(40,13422764085),(41,2435051291319650533380),(42,1139544857821683764),(43,10201538625),(44,5030552625516973389041000359534712),(45,10268778631),(46,168),(47,8322211925),(48,1139547604721385604),(49,314470925933374897526839713823),(50,10268778629),(51,905311496569036933),(52,10201538584),(53,8264825971334438985744),(54,1008889883777048593),(55,13490069641),(62,114860939934234693262360653),(64,876630),(65,138548733771828),(67,12685107378),(68,140204713123892),(69,115457101755155196991250463),(70,1153061708447310039),(71,1144051208039677976),(72,1368199),(73,5608467797629438206017),(74,9445872508950931685428),(75,11544027188),(78,7646782895130054720405976321114141),(79,139102516093015),(84,4543774787472993519448473048547464),(86,38551952828461553868751357334133022856),(87,13490004101),(88,38388006967746293205008432),(90,959370086669557812),(91,9445872497402972569652),(92,684627416702812213),(93,29319845718422571964424214),(95,115459056894099),(98,123703179010133),(101,111225344864161882050142253),(104,12987070831176628543513),(106,76775681921120307311411374),(107,132501352685592),(110,136905305628784),(112,84122639949876),(113,86321663205428),(114,117107988783156),(116,86321931657268),(117,1080947481573662744),(118,84122639835188),(119,117108257234996),(120,86321663090740),(121,117108525670452),(122,117107988668468),(123,1135023664799686749),(124,1711436586065682485),(125,14161182772),(127,138551150108828),(130,11678351519),(132,42540184500274354220806124671724855321),(133,1026943868463816800),(134,15089945617330784911409),(135,693315639053752152414981636104),(136,116556353404981),(140,136349643374645),(144,125357748330601),(145,1148550411231813822),(147,15101239360),(148,1139536058171293783),(149,2576175538829649066693219435855937),(150,500914421684384458613345004665379018375214),(151,76169300279688057769386131),(153,32945590051500394952376348),(155,21104030033899525819792412863057076249),(156,124832438029156795909070918),(157,1022576860456655824562393112658),(160,38091780373336809698458905916082491790810849591340),(161,136904231297120),(162,97868280225927),(163,279807698323500492044639010848),(164,4270762865479570434237802202949266403081297969),(167,12986944727088997072925),(171,314474553079750604642761220121),(173,309519165776233375327597371445),(174,116009483796532),(175,8276094662233603991441753449431069),(176,111225344855152483302383633),(177,462804790350093481308189430282135533568004),(181,8701468188776658409987367395074069),(184,1458311),(190,12987016787981905403921),(198,140201154740254),(203,138555176222816),(205,105015374389413),(206,139104932773974),(207,161631296610310),(208,106394844035934000012558368),(209,15827743311141397766173),(213,1315079681447600132),(214,1315106069726666756),(216,124826276857169123925016614),(217,15369347237),(218,16980582641),(219,314474553079768619039928582175),(220,15369281669),(221,95118292983860),(222,2089132),(223,604183958513249633632395526277),(224,38387896287281850947977286),(225,139102516387892),(226,139654687866904),(228,131949516365888),(230,945894393560867997995703713862),(232,1711436583985127484),(235,1711436584253612092),(236,1085487370991116421),(237,9150287705672744869909),(238,1144053407936053374),(240,12618036868861837647879),(241,127554490237064),(245,18611342099260499994968268333807779889),(246,73751522454464938359554100),(247,17181909221),(250,279808000370424893023302664236),(251,1148555904158957620),(252,125352446599232),(253,2576175538225075449395465035399212),(254,12483674284),(257,11074052148),(258,657599221734514741),(260,314470019017617731374547206164),(261,1031441424602669108),(263,38388006850641155605127193),(264,34156213156237184156049425),(267,314474553079777631738218061849),(272,117655865049141),(274,13208337187768912715823),(277,103364361756724),(278,15237582624166152822878),(280,16175145189),(282,4686017992406525075550),(283,16174686353),(285,16175145161),(286,209465488793694),(287,1433652),(288,38388006895683748143300637),(289,16040575151),(292,963836296726847541),(296,108211478896886720404004943),(297,127555161325704),(298,116556353404953),(304,138552828133500),(305,38388006967746293205024828),(307,38388006850642804872552468),(308,116558434082900),(309,1459221259950268420),(310,1466420),(311,12550823988),(312,1098968479300739124),(315,1121528262100385816),(316,16375775284),(317,954848891298807869),(319,8707908163812029923465),(320,9335151503865624060082),(321,37782326446705681499455508),(322,11611185204),(323,103365100077108),(324,1098981675118133300),(325,1098981675118002228),(326,1098976176620339252),(327,16712016101),(328,1556532),(333,15369142324),(339,38387564200851427920691238),(340,1720444884026368059),(341,131951194325124),(342,139102583947328),(343,1139528361589768256),(344,1148557009375387855),(347,38386973855493774584840214),(349,783716505653289012),(350,12544348973407935283220),(352,954846692007116865),(355,21104030009139817823116671344592650269),(356,4686036004055584063548),(357,9372080965826292457557),(362,1139542655241158743),(364,14020088508101261893661),(365,38388006967742993730805780),(366,103916399468596),(367,15638241481),(368,96768164659336),(369,103915459944500),(370,139100905906228),(371,13490004103),(372,1117016417009041472),(373,963836847690784832),(375,1080950232232017972),(377,5111761501465224958596606862622853),(380,76774168806174917269356604),(381,63473212974262819592171896764212158494),(384,604168542015505107841442095156),(388,125904350126132),(389,1085493418036633764),(391,21104030014092485154350856367311069250),(392,38388006895679902000398401),(397,548888),(400,3579082729299630088217),(401,1139533865389334624),(402,108311694327940),(403,14020097521898996146268),(404,116008275722372),(405,124804368744580),(409,4949348694679860699544089774489652),(410,21104030014092485154350856367713730626),(411,954873082635100253),(413,1531277205459083332),(414,38388006895679902000087060),(416,1031444175261311109),(419,8265096195010676318292),(420,911231467998003576728762228781),(424,114912388505734),(425,37783396443447943907213332),(426,3579078225700204052500),(428,4686036011203483730014),(429,1144052860663226554),(430,117661570228358),(431,544997684231725141),(432,1711436585126076507),(433,16712016073),(434,2535568626940742411793932958859284),(438,14020088505352818434077),(441,73753035317191153861034117),(442,9371648620262064889941),(443,15053020595190753755202),(444,37783396443444093938540569),(445,112709740839044),(446,38386973832971928358608918),(447,4132561619850535206916),(448,113809252466820),(451,120406322233476),(452,32040223973969267557703684),(453,9408524072568282841111),(454,7637744768020833730696),(455,75566866754952919401136180),(458,37783433305404295186980889),(461,1121514514514231428),(462,945897415875457571913424764975),(463,67797767473017683897881847506126766111),(465,1148471235655925793),(466,16040476847),(467,139102583201894),(471,604184865318429938479321612437),(472,13872978480700976848980),(475,279807395833728110513388732462),(477,262474421489161483201370275844),(478,9408965491310919418015),(479,9445881516150522306732),(480,38388006895682650913603616),(481,1126034062429536308),(483,527425932572828993108897931316),(484,16712081641),(486,9150598488138068492316),(487,9445818460806795747517),(488,126035202730826948493983789),(489,9371648634557662142485),(490,7822090597270244720668),(493,13134644792563942072388),(496,831929559901757939104627564577),(498,37782510954693660795731988),(499,4612122915425703157785),(500,9445818459157327061168),(501,72845344589573134576918664),(507,309517654397566402960363356180),(509,314474553079777631738687881296),(512,140200283308198),(514,68010121097625910757654649),(515,12751806599),(517,1013427578130604134),(520,1556615),(521,20771378191899166632398626289141383188),(523,12987016787981905420305),(524,138546787024920),(525,15369470004),(527,10268844169),(529,262470492258846274375257702404),(530,954848891298914397),(533,1139547059529613432),(545,1098981675117879348),(556,106390084249001693230407705),(557,77380661420846272885686447),(559,1139536064412590180),(560,8121008181),(561,1531276106215890964),(564,1117009261458104345),(565,4612235510914549817373),(566,60819442221795472521859221434713882694),(567,117110606028852),(569,206716307120229),(571,136903425425432),(572,4612194978516762591264),(573,4686035998008135917599),(574,138555109113881),(575,87971198992405),(578,4612122919273859915805),(580,16711950400),(581,140754602909855),(583,140204444647665),(584,38388006841633956350369812),(585,102763306790158905553362969),(586,2576175536411686719970224013582368),(587,126035128889807458127020068),(588,1139533865390080096),(590,37782916796576830470152224),(591,1139528367697264668),(592,140754200363060),(593,628938222100504030028019179545),(594,1531277205459083284),(595,15385435806529326063684),(599,12986944727639021322271),(606,13208364209916567248934),(607,37783433354946641343520793),(609,9408956494009484279928),(611,38388006850642804872552473),(612,2555846082063747991168796903096350),(614,963856090553565245),(615,16913473660),(616,16710811732),(617,138555176951932),(619,4612122919274396745760),(620,38388006967746293205286972),(621,9408961006404130816159),(622,558512881428783188),(623,9298140911131769929789),(624,15938549880221713530900),(627,37782068079683264107937804),(628,16712114228),(630,16980549684),(632,16443416628),(635,16443547700),(638,1868003),(640,136901815468084),(641,134151090110516),(642,139098758094900),(644,103915527053364),(645,136900204724276),(646,17114062900),(647,1098976177224319028),(650,1062977070777794724),(653,314473646385412919117069566022),(654,139100905914420),(655,139654352502836),(656,17114169396),(657,124807187562548),(659,73753035317174658703458356),(662,968361341596360756),(663,1080947480969355317),(673,134698496589876),(677,959364588843016244),(684,959348643239198748),(687,125905692500020),(688,954875284611965065),(692,968358592548855860),(698,1031422181739896884),(699,689132665597231156),(700,13429788193594314162220),(706,117108324327476),(709,1153060607123234868),(712,633901471333153050184327233708),(715,139105066647604),(716,139098758258740),(717,113945944521174806136946767),(718,1359924),(721,14295171096),(722,5608481308422950846488),(727,12987070831177568362525),(731,139098758209588),(734,16711360576),(735,117108995465268),(736,1139497575264215070),(738,2040033),(739,14020088513048594522141),(741,14362550358),(743,15369281588),(753,139654688088190),(761,1927607717301207090),(815,3383639),(819,881501563393400308432514744324),(822,34156139369260889183625233),(824,12986944727638753157151),(846,1751936540138848260),(847,13134824936549372452965),(855,15385147558010427047996),(857,1535796199658586172),(861,2400525),(862,15089778950056423038980),(866,16710631448),(872,227806659927586938473215590408),(873,3547417),(875,85765463965721),(877,3350811),(878,77380144848956865694474416),(879,2048751176628746425861783922286597),(880,3547421),(881,1148555359906676908),(884,3547423),(885,3252517),(887,3350821),(888,106390084249006641368277023),(889,3252519),(891,3350823),(895,32038858743756181790359570),(896,14905541226988472623148),(899,14352044320389790793794),(901,12618144951404268347417),(903,14020088513049668362285),(904,14942340130748496445506),(905,1878068121400131634),(910,3252537),(912,1032479775865302696979031826468),(914,14093884496543895789647),(915,633902378027477224909459292335),(918,3547457),(926,3318097),(929,14610298737421724516418),(931,1026900988382969956),(932,109960961769604),(933,954843394345042004),(934,277330608654923736974124138512),(936,80273342496832),(939,38386973855493776128655380),(947,3514711),(951,107598567378292548068548676),(952,1134987379439861884),(955,14020088513048594620445),(957,3514721),(960,1143994578694602878),(961,15385052987366054699085),(962,3449189),(963,3481957),(965,3383655),(978,279807698323500495343442067494),(979,3481969),(980,963850593599782998),(981,1860053722890649650),(982,80273342496870),(983,684627416702812184),(984,1008886589873487968),(1065,59243416400319521383055493),(1087,15089828501747556081668),(1090,1148554810553671912),(1094,1148554810553598177),(1095,14093884498193632993367),(1100,13134590746619634556964),(1101,1153061707239014572),(1102,1135032458544029763),(1122,14093884498193834369118),(1146,8855464092651978825812),(1154,14093884498193834369086),(1159,1116972980930379896),(1163,1932095923027591238),(1228,12618036870511105556559),(1230,1720444885033271358),(1231,1540282755446382614),(1232,1878069770868924493),(1234,3416421),(1235,3416445),(1236,37782916796576829731733536),(1238,37783433323428041827393568),(1242,3383679),(1244,1715941285204574270),(1254,16711360596),(1255,10268639316),(1256,8053751832),(1259,136349710483552),(1262,14020088513050473963580),(1263,3468402264857574031380),(1266,140200550858782),(1270,314473646385412920766806753312),(1272,10268442708),(1278,17114120351),(1279,17114218655),(1280,3416405),(1283,15637184576),(1284,10268344384),(1287,29319661241973535297241117),(1288,29319919527919614859722784),(1292,3449173),(1297,1720444885033402430),(1303,38388006967746293205024816),(1314,262470492037476332793191841836),(1320,1458239),(1325,14093884491596093440062),(1330,10268639318),(1336,17114325164),(1337,3514709),(1339,725165861937872960),(1354,14020088508101866258492),(1358,711652310518341665),(1359,3449175),(1360,3137879),(1361,13208422760010325221414),(1364,12544222866020157857817),(1368,37783433305411993916112928),(1369,37783433305410893599178784),(1383,1711437685778513980),(1390,3121493),(1394,1080989268317282413),(1395,8892402627796626964589),(1399,13422207001),(1405,1711436584052219964),(1408,1157565308677881968),(1415,85768416796697),(1416,1720444882952634419),(1420,1148555359906676895),(1423,1126034062429560979),(1426,628937015609960920239196766355),(1429,29319845718422572300247071),(1432,314474553079800153585719427120),(1437,12544348967910376710169),(1439,14093884496544566927454),(1440,12544348966810663755796),(1447,6567608391626700038167),(1450,38388006850642804537008153),(1455,8892375604548789969060),(1458,703177750965524787600768081940),(1460,123314603042287727034376258),(1465,4686036011203080994878),(1467,1080980467325198420),(1469,1535796200598241372),(1474,1144019321397559454),(1475,13208364209916231598147),(1487,11946737727),(1499,1134992874849968189),(1500,1135017067729657917),(1504,38388006895683750760792096),(1506,12987079838376621506589),(1508,12986944727088862855199),(1510,657599221734514713),(1517,12987016787981436035104),(1521,12987070831176964505632),(1522,14020097521898996146236),(1523,208915598762076),(1524,1711436584052031547),(1525,1711436584052023325),(1534,1711436584052072507),(1535,114861087508177387602452557),(1536,14020088505352482988085),(1538,13134568226422474448964),(1546,72846340826363998915141768),(1553,37887298265750795507885342006801834129),(1555,14021056788617746849869),(1556,2271899778577775274351287710793772),(1562,9335151509363249086651),(1569,122060220711059),(1571,38388006895682649101434911),(1572,122408425186410819356295234),(1574,38386973864499874327928857),(1576,12987070831177568526368),(1583,1711471770639106140),(1588,1117003217701371920),(1591,140204444623077),(1593,1080994217999245484),(1594,12544348966810663755801),(1598,12544240884268098854917),(1601,4464580493531580956704),(1603,1157563659545428159),(1615,38387453493361538668937248),(1616,29319919527919614859411478),(1617,37782510954692559136620573),(1622,36573843403010710727557149),(1624,4464580493531446640672),(1626,309514329740872988338164072470),(1643,38388006945224996063715360),(1646,38388006954232195318456352),(1649,136905304703000),(1650,15385147560759206117436),(1662,7822369832546333794436),(1668,1126034062563754162),(1678,1720444882952626235),(1679,1585320401457225760),(1682,119688268305299409180672066),(1699,113263121064103),(1700,1153061708514443436),(1703,123153423269941),(1716,140754602934431),(1720,13134550211474074664996),(1721,11745411231),(1722,138546787590169),(1723,10201538613),(1724,12819202207),(1725,4868370107317572902643869789921426),(1730,139646433435701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1372030c0610ee1 0x15641ea407f80be 0x26659d805e810b 0x17a035c06d00d5) (w 0x156c07c406d8622 0x2f6249805e814f 0x17a063c33d00bd 0x314402f40f996aa)) (q (w 0x6e025801a8227 0x17a025c3e500bd 0x55c02f411587ce 0x53634583be8297) (w 0x149a0abc4c700bd 0xb34180416789ee 0x5b62aa8c2882d3 0x5aa0bbc31d0845))) (q (q (w 0xa8409b416b8966 0x5ee29b846c826f 0x127201fc03f00bd 0x9d4592418188ea) (w 0x646278838e8317 0x68a0c9c5390469 0x18a42e387d307ea 0x97402e41a380be)) (q (w 0x73e12f805c835f 0x1720e9c1d500b9 0x96402e41d584b6 0x1c6038805c83cf) (w 0x1720e5c1cb00b9 0x79402e41df83be 0x24c015874880bb 0xae3a88061121e)))) (q (q (q (w 0x145a030c475095d 0x2d7a049c4f70b9e 0x1bc60a41e58366 0x2f343d741e98476) (w 0x8a604887508403 0xaac1e4860d0c49 0x137c1e04235921e 0xc94136854b078e)) (q (w 0xdec194802b0c82 0x72c14e8381070e 0x1ec43a88781030a 0x1ea411a86930d0e) (w 0x8d6155890f0862 0x916000843d0f51 0x14cc29b80930e8d 0xcac3d68325048a))) (q (q (w 0x11243a54093840a 0x9b405a40938126 0x24e0498748816b 0x24c48784530e91) (w 0x128205cc0b90127 0xaac34982058792 0xafc14542458172 0x1e0406383c10182)) (q (w 0x2e4274826d110a 0x1d242a4802b0902 0x1ec43a881850556 0x91604987af048a) (w 0x81615580b90409 0x181c64382350525 0x9b41028329070e 0x190419582450e96))))) (q (q (q (q (w 0x13a404987af0056 0x243a015c0b9121e 0xae01587a90736 0x24e01580930401) (w 0x2e606082bf06a5 0x24a100c07100b9 0x76c5b242058122 0x7540fe42359096)) (q (w 0x1e4c0e64245839e 0x120460041cd8fc2 0x15b42b3826a849b 0x6e419f82f284b3) (w 0x976048829284b7 0x3d407281710055 0x209c04f881484bf 0xa8604f891884d7))) (q (q (w 0x172155c2030b7d 0x66e14c82970336 0xaa167c1cf04a5 0x27fc4fe82750122) (w 0x257c00089f08057 0x124446c42f38286 0x50c4af832312c2 0xa6a17ec3f50842)) (q (w 0x24c417e80c101b2 0xbcc085891d0892 0x3a217ec14312be 0x29dc08b43019a9e) (w 0x20fc180829b053e 0x42c48e807105fa 0xbf60a1895f05e6 0x3b407080270125)))) (q (q (q (w 0x10a41dc84268603 0x50c14f895e8607 0x6cc0de431191b2 0x42c48e807104a6) (w 0x50c4af82f30a66 0x258a085c2fd12c6 0x42c0e782fd037a 0xbce180829a8217)) (q (w 0x125a17ec9550622 0x9b42df8169034a 0x24c43db829f09e2 0xbf429d80010c42) (w 0x258446c810b12ba 0x10840a1895f0646 0x5a614285208287 0x27744b186270322))) (q (q (w 0x141c3c387d117ca 0x13fc27e84f904da 0x6462b389570a6a 0x6440d2825f0a15) (w 0xf0a0c8c26d12be 0xc14337850919fa 0x140428584e90522 0x81c1cc81f484bf)) (q (w 0x18ac31683650826 0x12fc24684e70f4a 0x94c41f81c70496 0x97c05780f103c6) (w 0x206447b850b0182 0x13fc27e84f90286 0xfd42b389570a6a 0x5a41b184a11262)))))) (q (q (q (q (q (w 0x24741b184a10d2e 0x16c44af86410322 0xa4453889628323 0xc5c2808a2f050a) (w 0xc0c882bf061a 0xa8c4af8957053a 0x24720c8c1431032 0xfd4498824b888e)) (q (w 0xf244428963041e 0xa74151895f09d2 0x25a12fc1431032 0x99c4984097850a) (w 0x1424049883f01ca 0x9b414b823f0122 0x13a41e4888512c6 0x25c28580c10a02))) (q (q (w 0x257c14e825f10c6 0xbf60a188190546 0x24c4180c267107d 0x30417e80f501e2) (w 0x97c43180970a16 0x13a41e4888512c6 0x206414e82a312be 0x107422b425f8286)) (q (w 0x94c10f851506d2 0x1a5c148804d14e2 0xa6c2e7841b0942 0x25740c88955051e) (w 0x257c210864104be 0x50c40c829d0546 0x258412584988323 0x1084151895f0322)))) (q (q (q (w 0x78a0c8c1431032 0x66e04882e70336 0x92e149804d03bd 0x97e17a85a11445) (w 0x69e2b981a70a0d 0x195428e83a108b5 0x13b431a85830026 0x74c20082448027)) (q (w 0x3c008809283a7 0x73c2f3400b8016 0x1452007c2310b02 0x1ca008c2310b9e) (w 0x86c12942fd804a 0x11c0524215842a 0x94c02e8219071a 0x1482023c41f035e))) (q (q (w 0x156276823f00aa 0x812052c0e104f1 0x29413c859d01da 0x1a6c02884ed014b) (w 0x10a10ccd770c3e 0x152021c4ed05ca 0x86630f869b0432 0x250a10dc2eb11a9)) (q (w 0x84c12942e58286 0x15a404980650456 0x13dc15d85510262 0x9c05281f3050a) (w 0x2342868521047e 0x14602882190c3e 0x14448c80011235 0x4341bb4017802e))))) (q (q (q (q (w 0x5c02b88d280a3 0x23614282ba802f 0xc645ff84b903d5 0x247c5f585af03ae) (w 0x1cb44d289a70ef6 0xbb427b88391772 0xaec3e087b70f7e 0x32c414a80a5050a)) (q (w 0x9b4290823f0c42 0x1540418481031a 0x41c18d85b1053e 0x5e00b80010102) (w 0x5e00b829f0745 0x5c090829f05e5 0xa1c19684a6802f 0x20e11885cf02ce))) (q (q (w 0x5e48c801700ad 0x120420d80b90105 0x247400b88d28107 0x15c21c891a802f) (w 0x246400b80c511a6 0x35dc05cc43d002f 0x19c06f8204821b 0x1c418381170532)) (q (w 0x7fc0de40678312 0x1294326802106fe 0x120450089a719ca 0x6f402387ee8043) (w 0x1dd4089816502e6 0x1292023c857096a 0x2804010817384fa 0x6cc2fd85128043)))) (q (q (q (w 0x6f44ff80330b02 0x35dc0108047060e 0x72429c853704c2 0x235c46c853303f2) (w 0x2374174821b055a 0x444086861f053e 0x11e16f825a8043 0x10141f481d30615)) (q (w 0x29c46a481230996 0x4361f6868b001e 0x44600b843d00ad 0x13f4005826d0501) (w 0xac4341801b0026 0xa14167401389da 0x1c8463e81aa8037 0xa140d78253140e))) (q (q (w 0x12a4377889b03fe 0x1fbc0378c51073e 0x239c34d8481082e 0x233c30f85b100aa) (w 0x215c0b78a0104da 0x2f3202ac8d90a1a 0xd2c1b78c43015e 0x1c44196879d02f6)) (q (w 0x309c25484b9000e 0x2f8c62888db07ae 0x8ec00988e70106 0x5bc5e4805511c6) (w 0x1e2c3bd843d101a 0x1ed43df8a01134e 0x143431088570f6e 0x233c46e88d9004e))))))) (q (q (q (q (q (q (w 0x5c33080810222 0x1dba003c0010042 0x11410d4055865e 0x1e00080070107) (w 0x7443a1856d0c99 0x10d400b41239a4a 0x72c2844007800e 0xb7c2e7841b0496)) (q (w 0x1c041417b84da 0x4440e440078002 0x3aa041c0070b62 0x35a05cc0070172) (w 0x2e600b80b9087a 0xaf2075c2a30391 0x120450089a715f6 0x1d34050810e831b))) (q (q (w 0x2f8c25c81510726 0x47c0c6877518a2 0x138436986e1027a 0x2c3c15f80c109ce) (w 0x106c14d88571066 0x12042e7850d02f6 0x237c46c88e703f2 0x3ac0098111119e)) (q (w 0x8400b80830172 0xbcc02b4013800e 0x10d4009403d807a 0x8401e4013802e) (w 0x234290403d800e 0x20e0108057047e 0x14cc038801b0379 0x8400b803d00ae)))) (q (q (q (w 0x2843a6403d800e 0x12c43ba8be30726 0xd540c684e70da2 0xafc06089df161e) (w 0x106c14d838b101a 0x12040bd883305e6 0x239c0fc853907ea 0x237415688d711b2)) (q (w 0x5c01e88cf11be 0xf600980070042 0x14dc4a6810d1289 0xf4062840b0a72) (w 0x1e00b80070026 0x1c00b843d04d1 0x1c04188d48027 0x20e01082f2807b))) (q (q (w 0x150a046c17f029d 0x14341a380a50b5e 0x20c1d887bf0ef6 0x24bc46a80211262) (w 0xf441d89350026 0x1341704013800e 0x5c22780128043 0x1e00388d500ae)) (q (w 0xba2009c2e51031 0x9bc1444017853e 0xc1412186e2807b 0xb145f4408383e2) (w 0x15c2198006814b 0x2e6003842f11a6 0x2092075c3751281 0x204a086c43b087a))))) (q (q (q (q (w 0xa740868929087e 0x14d40068928821b 0x6e41b9400d92ee 0x239a087c60b051e) (w 0x2354088c8d90902 0x35e40168104829f 0x54621d88d2805b 0x120449d417b821a)) (q (w 0x120449a41af931e 0x1040e641b992f2 0xb2c4a041b18362 0x15ac11381b083a7) (w 0x327c3b9877b0c62 0x13cc4f681470076 0x239201dc5350b2a 0x11a086c17b021a))) (q (q (w 0x10f44944047815e 0x9945288b10828f 0x12ec0b7820882f7 0x75e57788128363) (w 0x94c28a80d50ac1 0x7c40e785810366 0x17ac3b3899881ab 0x12cc1a681c1039a)) (q (w 0xd34260851a8367 0xd3426081c083e3 0x2a8446242098c52 0x8661fa84c50e16) (w 0x7040e685eb122d 0x8e01181768383 0x8ec0e782150db9 0x1620bbc68b1a92)))) (q (q (q (w 0x273a02cc3ef046e 0x24340c381cd807e 0x253c4ca88e51302 0x1620c3c119021a) (w 0x68c4c6884b01be 0x3044e7805f05b6 0x61c400818f022e 0x1c44ca810d129e)) (q (w 0x73202cc1191252 0x243402c886f02ea 0x464086894f1302 0x94a02cc99511ca) (w 0x2c646bd81cf0ba2 0x9cc2ff81bd1ad2 0x72c183829504ea 0x121450840df93fa))) (q (q (w 0x328a0c3c17f090e 0x1cc412c418f82fe 0x269c357869d049a 0x1dd406480db0206) (w 0x5d4378804b196a 0x40e02f82cd0902 0x4640d1c4491251 0x69406f886e839b)) (q (w 0x63c14184a9096a 0xb34240805901b2 0x253c0e6893d00be 0x24a403888e5021a) (w 0xe5c12640df8232 0x36c1dd89a70d5e 0x135c50887750202 0x12d437880bb0096)))))) (q (q (q (q (q (w 0x212c033886f02ea 0x4644c0897701be 0x12041fa892900b2 0x73449e805f059a) (w 0x275c472810d129e 0x64446c40598232 0x20e4120892c80cf 0x19e033894281bf)) (q (w 0x246c25980df1255 0x273a06fc92d021a 0x5fc06f8a65000a 0x29940a1883911a6) (w 0x27340eb40df83ae 0x164086819d000a 0x19fc0418d7a8233 0xc1c2ff827304ea))) (q (q (w 0x12a425a885d13fe 0x5fc65189ce8107 0x20e40eb808311a6 0x37c086891b1256) (w 0x43403340df8232 0xd8c31240df81be 0x235c08682488233 0x111c46a4143821a)) (q (w 0xa7402c805f031f 0x73e2238476839b 0x73602c805f039a 0x37a0ebc4531019) (w 0x1af20e6c143039a 0xf745b4801d040e 0xd54273828307be 0x121c16b80d9141e)))) (q (q (q (w 0x16cc18f8b86803b 0xdb400e85e90b72 0x1e343e98be70b8e 0x2f4507818d14e6) (w 0x63c066848705ae 0x29a066c29d11c6 0x129400e8a730fa6 0x9dc18d81cf01b2)) (q (w 0x50c06f8059019a 0x5fc0eb401d839a 0x37c02c801d02f2 0x1b5c2298802803b) (w 0x19c00e80df00b2 0x43446b401d821a 0x29e532881680cf 0x74066c5c500b1))) (q (q (w 0x3660ce8950803b 0x17c06fc18f11a5 0xa74086805901b2 0x36402f89d08287) (w 0x50e086814300b2 0x1640bcc44711a5 0x20120bfc5a3053a 0x15bc126418f8056)) (q (w 0xa0c53981ad0fa6 0x6b624082cd094a 0x1940738341037d 0x180c0de8019077a) (w 0x27fc183802b0bfe 0x20c081885d0312 0x182c14786250d2e 0x16448c891f1026))))) (q (q (q (q (w 0x234c0bf8641003a 0x29c009831b0286 0x129200cc10d15de 0x286420f819508fe) (w 0x93433687cf0fe6 0x14d448c88130902 0x7449080190ace 0x4c0a188d302fe)) (q (w 0x660868aef014e 0xc1c019810f0055 0x291411285c28067 0xd840d3805503ea) (w 0x236c2b384f90a6a 0x233c47488570066 0x1f4c4cc8be7014a 0x197c3c587870f4e))) (q (q (w 0x4543a9875914e6 0xfd40a580bd0902 0x5fc02c88dd11aa 0x236403381430032) (w 0x269c19381628067 0x1f6c1ee834f1402 0x32406d83fb0a36 0xb6c25981f1111e)) (q (w 0x12041fa86290b2a 0xcc0eb805880ab 0x20e14e80338032 0x2960bf847700b1) (w 0x20a205ec4531039 0x542298083031e 0x48c2b386eb035a 0x1f4c4cc8671049a)))) (q (q (q (w 0x63453987610eea 0x12041fa82cd094a 0x29402c80bd00aa 0x43400980a70066) (w 0x50c00c80830636 0x214c3c2869e8193 0x19b419687cf0fca 0x159c29a815b1802)) (q (w 0xac05780471036 0x12043208829100a 0x2f406480c100aa 0x29402c801d0286) (w 0xc6c0868013014e 0x114c00c80330106 0x40a00ec01900b2 0x114c40f4047896a))) (q (q (w 0x11c02c801d00ab 0x43400980a7014a 0x6401980830636 0x249a00ec8e30033) (w 0x14bc02c84530032 0x660668019003a 0x16200ec29d00cd 0x279433d403381be)) (q (w 0x2d3c4cf84a9096a 0x197c24785f50bf6 0x103c084875311d2 0x641e4811111b2) (w 0x34c1fa805f000a 0x122402c8033003a 0x5ec3d5404780b2 0x128c3a98525136a)))))))) (q (q (q (q (q (q (q (w 0x18a420787570966 0x23a408888d911ba 0x34c02386870d26 0xcc002805f07ea) (w 0x7400c8059021a 0xd7419c836e800b 0x136c00480af0016 0x122c183802b03b2)) (q (w 0xa74002400b8792 0x7625584d6800b 0xce22584471025 0x7ba023c0050149) (w 0xcb419d40678d26 0x1ac3e781e91432 0x1b401f8acf0696 0x207c18d80130902))) (q (q (w 0x6440682cd1026 0x14053804700be 0x204c035c44d021a 0x20a2041c00500b2) (w 0x206c00c808318de 0x20a2041c059000a 0x164002881300d6 0x13bc1f084ea80d7)) (q (w 0xcec56e824c814b 0x2be02f832f0ae2 0x12c08080db0775 0x7425a80bb1656) (w 0x2c54e88050177 0xfd40098481015e 0xb3440e8813103e 0x29c023805f101a)))) (q (q (q (w 0x1a1c041810d000a 0x113402c801900d6 0x2e00280591026 0x1ae00585bd00b1) (w 0x20e2298c6f123d 0xfc56783151371 0x120418d86290966 0x29c023805f059a)) (q (w 0x248a01fc10d000a 0x20c0e2803f00aa 0x2c002801900b2 0x2c00c810b00d6) (w 0x1560868005014e 0x64085803f00d5 0x43400280a70016 0x2c2f18058807f))) (q (q (w 0x2b3c11e803e8107 0xb3424080830966 0x2c00c810b00d6 0x14053804700be) (w 0x5d405d403f821a 0x248c2fd89ff10ba 0xf2422988851242 0x17c166848107ea)) (q (w 0x2c085806b015e 0x14053804700aa 0x16400c803f021a 0x1602c800b08a2) (w 0x12005c3a712f1 0x1042954019853e 0x72c149403f8a52 0x23a405c88d6808f))))) (q (q (q (q (w 0x250c05c896280ab 0x1ae6bb800480b3 0x246203fc07f0101 0x246a041c91b00be) (w 0x2e449640af8542 0x1c4a040bb9236 0x12c412884f2817b 0x33602f826a8193)) (q (w 0x12069c4610009 0xa7c15640db8442 0x5cc32440df84c2 0x234a073c7c90ea6) (w 0x1ac22480198032 0xfd409d80e68203 0x4040038d8481cf 0x4440734103800a))) (q (q (w 0x18a432088d50436 0xa7c259800509ca 0x40c080800501a6 0x34c00b82e481a7) (w 0x1ac08080050c3e 0x36c080800501be 0x1421e806a800b 0x39404940058032)) (q (w 0x9b4013829b0416 0x172c40b4017800a 0x1ae29185128033 0x77c0f1804d080d) (w 0x1428640d38122 0x37e61a81fc81b7 0x13dc109821500d5 0x1ae00285cf04a6)))) (q (q (q (w 0xf2073c70d04ad 0x17ca01ec00505ba 0xb4429282f50dfe 0x2f0466e80c302d6) (w 0x12cc06383c100da 0x141fa81850c52 0xda4177816680db 0x30e00285cf05ce)) (q (w 0x1ac0f1823903f9 0x13dc01e80c304a6 0x36201ec0050b9e 0x1417140c380be) (w 0x40e002828c8203 0xa42084c0050375 0x14145410b800a 0x43e0028286821b))) (q (q (w 0x382079c00501e5 0x1407240e1800a 0x3b600280ec81cb 0x6aa07ac00501e9) (w 0x141524111800a 0x50e00284e88277 0x13c20a5c00509d9 0x1427b415b800a)) (q (w 0x59e002826c82c7 0x14020b5c00505b9 0x142814173800a 0x5ee002850482eb) (w 0x12820bfc0050a11 0x142874189800a 0x656002851c831f 0x14b20d3c005047d)))))) (q (q (q (q (q (w 0x140fb41ab800a 0x6ee0028542835b 0x152a0dfc0050dfd 0x1422141c5800a) (w 0x73e002855e839b 0x15d20ebc0050ad1 0x142c241d9800a 0x78e002858a83bf)) (q (w 0x165a0f4c0050611 0x142cc41ef800a 0x7de002859c83e3 0x1692105c0050a3d) (w 0x140f64215800a 0x88600282ba83db 0x2da112c0050b6d 0x1404a40b7800a))) (q (q (w 0x2260028088812b 0x11ba0e1c0050385 0x1413c4227800a 0x4ce00281328473) (w 0xcca11ec0050ccd 0x140ae423f800a 0x906002841882bb 0x21207dc00501f5)) (q (w 0x140714085800a 0x90e002857681c7 0x3ba074c00501d1 0x1417740ef800a) (w 0x3c600280f08493 0x80a126c0050b9d 0x140014203800a 0x94600282848007)))) (q (q (q (w 0x106a12bc00504e1 0x1414d4259800a 0x2d600280b484b7 0x10a115c0050455) (w 0x1400d4043800a 0x5a600281688037 0x4204bc005012d 0x140134011800a)) (q (w 0x1600282aa804f 0x7f2078c0f10125 0x1a2c00782450e4e 0x12f463a426587da) (w 0x1edc3da8a010f16 0x9ae00b845684d3 0x9b640984511251 0x24f20cbc1971325))) (q (q (w 0x9be00b8919089a 0x9c613080c30855 0x257a05ec0bd1279 0x1c4a9405980b2) (w 0x1c4144273929e 0x1544724275904a 0x9de11880d280ab 0x5c49d88150486)) (q (w 0x9e612d8259049a 0x9040ca81cb052d 0x92a13ec25902ce 0xa0611881950396) (w 0x59c00b893b127e 0x264a141c259049a 0x9340b3898d0502 0xacc085428584b2))))) (q (q (q (q (w 0x263c143c0d503fa 0x92c58081cb032a 0xa1414781890876 0x9340b380170546) (w 0x9c2142c27d04b2 0x9f414182850546 0x95c049427d802e 0xa0e126816303d2)) (q (w 0xa0c142c0691049 0x10ec1434289804e 0x3fc144828798de 0x208c10a8231026a) (w 0x96400b80270506 0xa2e13e864104b6 0x31c069828304e9 0x31400080130a66))) (q (q (w 0x96412680170c3e 0xa3600c825b0182 0x20944c682770505 0x115a13bc259049a) (w 0x19c6378491011e 0x34c1418823042a 0xfd41468277051e 0x5c13c828b0032)) (q (w 0x96c0608259049a 0x217a047c27d0006 0x2504212847b020a 0x10ec637893101aa) (w 0x5c151893d086e 0x34c042813501fe 0x96412d824d0462 0xbb408540d58c82)))) (q (q (q (w 0x12cc13ccbc104ef 0x31bc4988941084a 0x24bc151893d00ce 0x34c042813501aa) (w 0x93400b893b0462 0x9f4001825904b6 0xa8c04740d5811e 0x21bc00781048517)) (q (w 0x1904330847b0d2a 0x934118824b0396 0x4164af816704b2 0x54c08e81eb0631) (w 0xe4c23381050992 0x314409e83d70766 0x1ca43ba86e101a2 0x12040c684e709c2))) (q (q (w 0xafc486895f1096 0x23c001825b0182 0x204145827d01aa 0x92c0e5817f0842) (w 0x9640b3824d0462 0x8c412581cb050e 0x9641268167002e 0x263421d892681a3)) (q (w 0x7f2068c28b01a2 0x105419681e5010e 0xafc56787cf1432 0x212c246825b0182) (w 0x8c412581cb02fe 0x21e12c8167049a 0x6c13283f105f9 0x1a2c0a681f3001e))))))) (q (q (q (q (q (q (w 0x26341188087132a 0x96c01380d1086e 0x354047810704fa 0x1594008400f8516) (w 0x1f4c015864d0062 0xc844ca8a7310de 0xfd40638481094a 0x96415f894f12be)) (q (w 0x46001825b0182 0x1d3455480770711 0x139c3e783931432 0x20f456783b3095a) (w 0x2acc558808111e6 0xafc27f80c70902 0xc12d80c104b2 0x18a400780d5011e))) (q (q (w 0xc044a1401b84fa 0x5fc12d80c10036 0x354007824b0396 0x8c40b3824d04fa) (w 0x8340b6401b84b2 0x1f4c1c9864d0063 0x1dd453984b108b2 0x129400e804b09ce)) (q (w 0x254c075884f031a 0x5fc00d891512c6 0x44637824b0396 0x59c00b84ff0462) (w 0x30412c82bf049a 0xa2c13e800304b6 0x4604780d5001e 0x193427383910061)))) (q (q (q (w 0x12c422c87d31092 0x12c3ba8a73007a 0x129400e828f04d6 0x26344a681af031a) (w 0x13fc008895d1212 0x30412c82bf002e 0x41c320800304b6 0xa2c13e80d5011e)) (q (w 0x38c0494011801e 0x6e12d816703b2 0xf3c261863d0cf5 0x9341f6830b04ca) (w 0x24a4345823104b2 0x6c1e68491132a 0x26341fa823101a6 0x9641268017129e))) (q (q (w 0x4413e825b0182 0x7606a828b001e 0x9241fa84911091 0x2234069894d1322) (w 0x4400e828f00ce 0x58c13e80d5001e 0x96c0608259049a 0x4600b88d4801f)) (q (w 0xa04473401d801e 0x964126816711c6 0xf3c14a4031801e 0x18a434a8ab307ae) (w 0x5c4728055000e 0x108432082bf02ce 0x20cc24688e30462 0x2364587801d0062))))) (q (q (q (q (w 0xa0c12c880d0036 0x5c143800f004e 0x238c118864101fe 0x3c12c80270036) (w 0x10d446940318062 0xc60078031007b 0x1c025c0c711d1 0x5c40688e5161e)) (q (w 0xa0c00e825b0182 0xc446b80d30036 0x93412c823111b2 0x31bc0254055801e) (w 0x236402a880d161e 0x34c141801b11ae 0x30412c824d0462 0xc400e800f04b6))) (q (q (w 0xba200ec00f11c6 0xc4007801700ce 0x3e00788e3003a 0x5c01382830581) (w 0x74268893c803b 0x15a00ec421002e 0x652018c0270506 0xc44c9804b834e)) (q (w 0x13414a405584b2 0xb7c0be8c6904a6 0x120c0c689290eea 0xa24151895f1096) (w 0xafc126816700aa 0x3c12d80c104b2 0x7402ac0270036 0x72c0ca84ce80cf)))) (q (q (q (w 0x9640b3824d0496 0xc6203bc067051e 0x18408e815300a2 0x23ac41c885d027a) (w 0x1b8422c8c5107b2 0x11e427087290eea 0x1dda030c481031a 0x28044d38b410bd6)) (q (w 0x1241a880aa810f 0x1ac216802500e6 0x42c0de804d0ce6 0x624013828304b2) (w 0x96c21d83af0c02 0x934147801702c6 0x18441f84e700ea 0x27fc0cc80771026))) (q (q (w 0x92c0e581950d2e 0x19c14781890876 0xafc1268167003a 0x16c412d80c104b2) (w 0x10840408003001e 0x76013801b0506 0xa0c00b84691029 0x10d44944025804e)) (q (w 0x10dc14482a30093 0x12c12c401d803a 0x14e42598c8280c3 0x24c4497893d017a) (w 0x1ac10f827e80cf 0x1ae0de8259049a 0xa3c0c484570d2e 0x5fc2128067139a)))))) (q (q (q (q (q (w 0x16c412c8931034e 0x24d400e8003001e 0x19e00b8061127e 0x19c012861f04dd) (w 0x17c0228270804b 0x19e012801d002e 0x97202ac0550049 0xa0c02d80910042)) (q (w 0x8612c824d02ce 0x21bc0bf81450491 0x5c0ab8219079a 0x16c412c825b02ce) (w 0x1540338025001e 0x209400e894f12ee 0x97202dc0310042 0x59c0e7824914e2))) (q (q (w 0x265400785b104b6 0x2a8a02dc03100b6 0xbb40e383190b76 0x15b40fa8295052e) (w 0x2ff4324864d05b2 0x1ca43c687d303a2 0x264246808714e6 0x84412805b079a)) (q (w 0xc44868977129e 0xafc0b3801700aa 0xc12d80c104b2 0x94033800f003a) (w 0x1a5c035826a8043 0x190400e800f0b62 0x34c141818900ce 0x8412c824d051e)))) (q (q (q (w 0x85413388288063 0x7412d80c10032 0x34c1418067004a 0xc4446824d04b2) (w 0x66010828f02c6 0x246c49681571071 0xc4226888d0032 0x8414780d30036)) (q (w 0x9340b1801d004a 0x7241bc401984b2 0x6540a888e711ca 0x203446a8833034e) (w 0x5c01382830036 0x3c2d88259057e 0x64008401d8032 0x95c11481f68023))) (q (q (w 0x4c16d827503d2 0x304126816311ae 0x98400c800f04b6 0x4400b801d00c2) (w 0x257c10b89948027 0xb6c4bd402186be 0x8646b802112ae 0x5c012c00711c9)) (q (w 0x8400940318032 0x64007825b0182 0x5c00e806104c2 0x5c17480310022) (w 0x4ea009c01d0032 0x1f4c18181230e3a 0x1d4c5398b4f0cbe 0x2034419809901f2))))) (q (q (q (q (w 0x235c141801b07ea 0xa3c06988cf11be 0x98400880130c3e 0x3c00c801d00c2) (w 0x5c1268259057e 0x1244425400f82ce 0x4e240806c8023 0x24a008c1db0021)) (q (w 0x5e0ad8227039a 0x24a00cc22b0125 0x8e400dc0e501ea 0x246200ec15b004e) (w 0x8600e8057087a 0x56c07a82030205 0x24c07282388063 0x24f40ad80270062))) (q (q (w 0x5a010c1670042 0xa640e58091032a 0x5e0b380431af2 0x8402ac045129d) (w 0x8400e88d48043 0x15602a88d68043 0x3ec0c5817f0031 0x15c08581a701d2)) (q (w 0x7f200cc0270cc2 0x75c08782b904a2 0x16e115809301c2 0x65412080f705f1) (w 0x10f4090805b057e 0x6402b810b034e 0x3c2048661004e 0x24c0848d788033)))) (q (q (q (w 0x9c0b381ab052a 0x84151801880c3 0x206421e891c8033 0x8940bd809280cf) (w 0x64151806680d7 0x203421e88d28033 0x2f04119813280cf 0x12ec6238cdd19ae)) (q (w 0x215c0a788e702de 0x102409a806100d6 0x32b2039c02711b2 0x9a203ac00f03f2) (w 0x1edc3c18379058e 0x10c3108cb111ce 0x35e446e81f903fe 0x215c0fb8295038e))) (q (q (w 0x120c03a84bb095a 0x19c0398b0f1066 0x6446d88cf11b2 0x6600781670042) (w 0x2f02033c1471049 0x264c17b84bb0902 0xc030806b10de 0x28c0734061804e)) (q (w 0xe4c18c825f1892 0x139c55987290fb6 0xc3c31482d3031a 0x7fc02189771326) (w 0x12ec43782951af2 0x76c2418277189a 0x19c08380611096 0x24344b5895f0006))))))))) (q (q (q (q (q (q (q (q (w 0x59c040801911ca 0x6602a800f0042 0x24c07a8203021d 0x3041054021844e) (w 0x1ae07180f080c3 0xcbc2b88b7b1551 0x1ac1054073890e 0x1d63308143004e)) (q (w 0xfac61140778032 0x3cc1054087815a 0x5ca047c1430cc2 0x10ec4094097812e) (w 0xacc1ad8d468157 0x10b4303810b03ee 0x12a443283f3012e 0x59c235847b0922))) (q (q (w 0x19844998841019e 0x18a407b84fd0286 0x11ac41c4097801e 0xbb40518318815b) (w 0x1cc085874d0e5a 0x20e41ca84e709c2 0xc4758bb9006e 0x2b425684b709a2)) (q (w 0x10ec07b80ab012e 0x24ac46986290102 0x16c4218843f0876 0x6a040c0770032) (w 0x5d4068c2970122 0xbc418c40d382ce 0xfe436d81250146 0xddc273813d0e9a)))) (q (q (q (w 0x24bc03980cf18ea 0x311c5e281a101a6 0x28643bd8725072a 0x1f4c39686e1136a) (w 0x2b3c3ea87c90f9e 0xbc31484cd090e 0x25144a48817107a 0x23cc06c8a65128e)) (q (w 0x16c403b808111ae 0x640a1861f0cc2 0x4ac493402f801e 0x2ac04b89231242) (w 0x10ec46980f71256 0x1ce03a8431087e 0x20f44a684870669 0x3644a389451292))) (q (q (w 0xbc03a807311e6 0x2472017c00f0032 0x644a180738876 0x35e45c2402f805e) (w 0x10c08581a700b6 0x198421d8813004e 0x16e00c802f033a 0x6c442e80430059)) (q (w 0xcdc49080370b2a 0x10ec49381071232 0x67400e805b036a 0x1cc03b8019005e) (w 0x6600c802f033a 0x35c460281a90af1 0xd2c1b7832d047a 0x1bac37987950272))))) (q (q (q (q (w 0x1c43a1870707ae 0x23468f84f30476 0x1e2c3bd80c9015e 0x1ed43df89a50cbe) (w 0x14dc1d884f90f6e 0xb5403f805f0966 0x7c424f81290006 0x2c0078421013e)) (q (w 0xc6c21080cd055e 0x2d2016c24100be 0x209449e802f8096 0x64120805f005a) (w 0x75411d8200805b 0x59c0e2891f0396 0x1cf40524037801e 0x1dec03e870103f6))) (q (q (w 0x155c2cf89a707a2 0xd643db87bf05e2 0x14dc27c862116e6 0x202dc6290966) (w 0xdc4994073892a 0x210400180731036 0x11ac18d805b12d2 0xde00786290966)) (q (w 0x71202dc00f12c9 0x11ac4218167034e 0xf02039c6290966 0x12cc0dc8bc1061a) (w 0xdc03980030c82 0x14dc0008a08806f 0x203446e800f11b6 0xbb400f4037806e)))) (q (q (q (w 0x7e25981cb0532 0xad414c81df0409 0x7c0fe81c503da 0x3bc00280b5031e) (w 0x1c4a002c16702b6 0x1dd42d08573037e 0x335c5e08ca10166 0x1204063811319ba)) (q (w 0x13e4002893d07ea 0x20944c086290966 0x3c472800312d6 0x64016803712ee) (w 0x7e0e58d72800b 0x17c12a809f1ae9 0xb9c2eb805c805b 0x65404a80210cba))) (q (q (w 0x194401040378476 0x1742f085e505ce 0x8ec01b81d5048e 0x10ac083829908ba) (w 0xde02181ef0842 0x72c04881950041 0xf5c238803680e7 0xbb407e837d056e)) (q (w 0x61400b829910de 0x1084215807311ca 0xb44c689930032 0x64002805f0376) (w 0x63c0ea8590805b 0x20cc2c980f3038a 0x234c09b83590476 0x59c32084b30a6e)))))) (q (q (q (q (q (w 0x3c0ad88df11b6 0x86a01bc01911ba 0xa8c471803703f2 0x1a5400c80050842) (w 0x3c330802d0c82 0x8ec1d28590806f 0x59c0ad818f0c82 0x71422e800f03aa)) (q (w 0x59c00c842101e6 0x1204036897680eb 0x11ac4258075127a 0xdc4c0898d11ca) (w 0xb432086290d2a 0x12cc3308005020e 0x6d426940058032 0x59c0398296805b))) (q (q (w 0x14016898f006f 0x9840da893a805b 0x6421080c3005a 0x23c056402d800a) (w 0x5e431484b3088e 0x1b601680050032 0x1204259800304f1 0x2b9a039c6c508ee)) (q (w 0x5fc1648245074a 0x1d60b382bf02d6 0x1d4086819b0109 0x1f843bd84f307ae) (w 0x50c00c84b3133a 0x9dc41d81670792 0x198403080c680eb 0x18403a891880c3)))) (q (q (q (w 0x50c259846b030a 0x1d600c80730c52 0x8dc1f7806f010d 0x59458781830fde) (w 0x454030845710ae 0x1cc083807511aa 0x50c00c84210792 0x4c6714061801e)) (q (w 0x25f44ba88e31276 0x14016806d00c2 0x27c47340058032 0x334412401391ca) (w 0xb40178240805b 0x117c4b6402f8032 0x782030c00f12d6 0x296c0cf87dd153e))) (q (q (w 0xc4c096406d854e 0x2dc111806d05e2 0x2f1427786f708e2 0x6cc3b987a102be) (w 0x12cc29a8595045a 0x212c4bb80430006 0x27c0f1890d1302 0x16c434c802f08fa)) (q (w 0x4c0308661000a 0x2a017c0190842 0xbc49e84210326 0x1400c84b300be) (w 0x25ac0c9805a805f 0x2032030c00f0966 0x1f4522870f1412 0x155c5f283611a3a))))) (q (q (q (q (w 0x269c4da877b0466 0x1efc2cd8b7306b2 0x11cc29d87b70f6a 0xc6c20486290966) (w 0x68c412406d8ace 0x1400c806100da 0xa8c46d4061805e 0x1d6007896b00db)) (q (w 0x291417d802907a1 0x2f941b08d1d00fa 0x26d43bd82330aae 0x2dcc1ac89a70cbe) (w 0x1edc3da87bf0b36 0x12cc44e84730a76 0x3c2b386290c82 0xafc5cf82c88053))) (q (q (w 0x71407981cb021a 0x239423581671096 0x18403a85670052 0x18a400280190966) (w 0x16a014c15b005e 0x3c4b5893306be 0x45bb835880b7 0x1862d884b30a76)) (q (w 0x239449e800319ad 0x12cc02d856700c2 0x1400c802f0052 0x3c223891e8053) (w 0x16e29a81c0805f 0xde0148037099d 0x2cc449182c300a1 0x23ac26c85350412)))) (q (q (q (w 0x60449085670966 0x111c4698185135a 0x18a4259802f0ace 0x1400c80370066) (w 0x65406f402f8052 0x72c0f3805c8067 0xdbc2388c730066 0x1fd43b9806f09de)) (q (w 0x84411683d70696 0x10c001803b00b6 0x9840a184b306c6 0x16c45bb893711aa) (w 0x24d404189330a6a 0x108400280290186 0xce007802f0032 0x1cc083811908ad))) (q (q (w 0xa40a180190842 0xcc3208697005e 0x1633080050b62 0x236400281910031) (w 0x3441054005800a 0x1200cc16702b6 0x15c46d40298872 0xbe00789450052)) (q (w 0x2514017843712d5 0x206a017c00f000a 0x140628933088a 0x712017c00f005e) (w 0xba019c167003e 0x622017c00f00da 0x342201bc6930792 0x734049840303de))))))) (q (q (q (q (q (q (w 0x52c0b380270086 0x35c412403b801e 0xf601e800480b7 0x12e0cb804b0075) (w 0x1421c80570079 0xdc02a80050092 0xa44a64049800a 0xa8c47140298092)) (q (w 0xa602480291046 0x253401484371319 0x90a014c0050092 0x6546bc810d0822) (w 0x59c13081bb0086 0x4c46a401f803e 0x49c0024013818a 0x434079884a8087))) (q (q (w 0x1260ad82bf05a6 0x24c0c7812f03bd 0xc40ad80210036 0x43c0b8806a8043) (w 0x42c6bc82510202 0x176330801880ab 0x16e02d844f0009 0x1401480c51231)) (q (w 0x174002805b04da 0x83c02a886e80b7 0x24f402f83f50022 0x17402d81070546) (w 0x1401b81670052 0x108417480430023 0xdc00880050052 0x111449d4011800a)))) (q (q (q (w 0xa4002898d018a 0x444c680570022 0x12014c01111c6 0x46008802901ba) (w 0x29a014c4370009 0x10e41424037808a 0x98a021c037000a 0x1160088a2f062e)) (q (w 0xa601b80290085 0xa8c00284e50095 0xdc06c894e806f 0x25da01bc0290546) (w 0xa8c13b896b008a 0xc4c0584043801e 0x10a025c011008a 0x12a021c005086e))) (q (q (w 0x251c022c045061a 0xa401b8043128a 0x235c01e8029801e 0x13140c940298052) (w 0xb404f801f0b82 0x4400280c50482 0xa8c01484210c3e 0x187c01480050026)) (q (w 0x2e01484210016 0x56c08680f31065 0x1114499401382ce 0x15c0028029018a) (w 0x1114002401f801e 0x1142058057006f 0x2c0148421003e 0x274009401f800a))))) (q (q (q (q (w 0x269c5f282bf11be 0x14ec44e86210f6e 0x2c3208011005e 0xfa009c00f003e) (w 0x165427c83490552 0x2f943c589a5126e 0x1e9c1ce87b7134e 0x24cc2b386290f7a)) (q (w 0x2c31087b5136a 0x442d8801311ea 0x3c0148005018a 0x108400280130816) (w 0x32c020400b8052 0x47c08e822f076e 0x1ba43d3815502b2 0xa9c3f187df069a))) (q (q (w 0x342ca808b00c6 0x24344c0801112ee 0x70c425800312d6 0x3f447282f7098a) (w 0x5c4378037005a 0x13940cb805f127a 0x3c014800b000a 0x10441768262801b)) (q (w 0x21bc019802112ee 0xa40088049036e 0x34320800b12d6 0x2c472800f02ce) (w 0x2cc40a488e48027 0x260426284d9167e 0x8242b38629121a 0x25ac29a800d0052)))) (q (q (q (w 0x5e00780110016 0x7fc3ed824f0281 0x24141318a2f11ca 0x21bc08582ed1af2) (w 0x26041048535002e 0x25ac008800d121a 0xa40058013127a 0x2e0058977001e)) (q (w 0x12006c44d1231 0x20a2002c00b0b8a 0x2e00288170172 0x46258834d030d) (w 0x74139843d0175 0x2c7a005c0050016 0x8e2009c093035a 0x5e0ad806901de))) (q (q (w 0x2f400380390001 0x14007800b002e 0x59c18280468003 0x56c00d8012800f) (w 0x615180008017 0xc40e281710015 0xea005c00702ce 0x40334013832a)) (q (w 0x140b48994802f 0x1ac0bf810e8037 0x474028874c803b 0x4f425c83930146) (w 0xc643788bc908b2 0x139c39487750dc2 0x1234169818d09c2 0x7c21a8058803f)))))) (q (q (q (q (q (w 0x42c1768929000a 0x21bc48689810006 0x5c08381db01b6 0x9c00d801d1096) (w 0x1c13980131326 0x44ca800b017a 0x4e007800509fa 0x94c227836b0151)) (q (w 0x26c4948071022e 0x84c10e81310706 0x384087815d017e 0x24412880930442) (w 0x42c0fb81bd05fe 0x144ca80db000e 0x94c1b38034802f 0x42c0de804d043a))) (q (q (w 0x80c115806501da 0x44ca8825002e 0x5e0008929000a 0xa5c12880910039) (w 0x26540038167037a 0x263200dc0050002 0x13c3e98177152a 0x277c3688a730952)) (q (w 0x76c169848d0132 0x257c494801b1096 0xac437811501fa 0xfd402f896b0006) (w 0x2c05e8017020e 0x4c27e8001132a 0x14a00dc00f000a 0x10a41dd834f00f2)))) (q (q (q (w 0x3f411a811b0da2 0x197c1fa890d1302 0x1b8409f813d0ea6 0x212c24680990eba) (w 0x7e08381db00be 0x59c00f89ff10dd 0x17c16980150006 0x24101801d1096)) (q (w 0x2c05e80070036 0x4c27e8001132a 0x260078005002e 0x4e5ed89a10ee9) (w 0x6004800112ed 0x3043e78a190949 0x8fc49340098c9a 0x56007891f1242))) (q (q (w 0x25a200bc1911285 0x3c0a1896f091e 0x111c496401b800a 0x7600280011282) (w 0x74247800b1275 0x3c00084fd0286 0x5d40cd806a803f 0x8600083630286)) (q (w 0x1b7c050887f0da1 0x11641c9874d06ee 0xd5450084e70eea 0xf4c04c82d30022) (w 0x4544398021109e 0x254c41481d307ea 0x10ec22981b50186 0x25ec48a892d1322))))) (q (q (q (q (w 0x7c20480031312 0x6e00280010036 0x208c08a89ff10d9 0x249c21d8453129a) (w 0x50c00f801b091e 0x5ca00dc00102ce 0x1c000817f02d2 0xf6c0118506800f)) (q (w 0x11e432687cf0f0a 0x20ec13d80f70022 0x10ec4978181000e 0x246427c85350ace) (w 0x24fc49a89371266 0x13f400e80890016 0x3c00d80010006 0x77434b81888023))) (q (q (w 0x4496843b06c6 0x159c004401d800a 0x207440d82d3047e 0x2600780a71006) (w 0x1d0c10386eb0221 0x28643c284630a0e 0x104c1ec87cf0662 0x26a432683f709ce)) (q (w 0x4c27c8535019e 0x251c41e84cd0ace 0xc47989451292 0x10ec22980c30012) (w 0x74003808901ee 0x4427285b10812 0x187c0a181670036 0x2192009c00f0002)))) (q (q (q (w 0x7e007811501b6 0x6943e98c5f02e5 0x304252836514e6 0x59c0a18535047e) (w 0x262010c56707ea 0x210c5db80238d66 0x4c00f85670042 0x10ec22980c30012)) (q (w 0x3dc0b381430c3e 0x16c400e8089000e 0x102400084e50036 0x1aec03d40098022) (w 0x22640b082070222 0x1b843c287a7027e 0x1f3c3e8832f0662 0x30432684130faa))) (q (q (w 0x2b9441c8bb90a6a 0x24ac48f8921002a 0x22400380f70012 0x16c40088409003a) (w 0x59c00081430036 0xe00784e50006 0x2600280191281 0x24005800d1261)) (q (w 0x3c001800109fa 0x258c2e280008013 0x5a006c0050006 0xc000843b089a) (w 0x1234011891a8023 0x2b9441c8bb9086e 0x24008891d04da 0x65c0038143091e)))))))) (q (q (w 0x430f800d0112 0x23a4000c00f0006 0x13f40054003800a 0x140078003017a) (w 0x1c2048024800f 0x235a001c0010006 0x2354469843b0042 0x22400588e7029e)) (w 0x237446d84fd11b2 0x50c474848f11c6 0x3c00280010006 0x180010912))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h75 h81 h91 h96 h108 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,Z1305,Z2341,Z3291⟩,⟨⟨Z525,(R Z4090 u115 115),Z525,Z525⟩,Z1595,Z2547,Z3524⟩,⟨⟨Z794,Z4156,Z794,Z794⟩,(R u101 Z1894 101),Z2792,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),Z2170,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z366,(R Z4026 u20 20),Z366,Z366⟩,(R u28 Z1410 28),Z2373,Z3319⟩,⟨⟨Z630,(R (R Z4107 u36 36) u115 115),Z630,Z630⟩,(R u37 (R u1 Z1677 1) 37),Z2601,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2824,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u108 Z2260 108),Z3158⟩,⟨⟨Z459,(R Z4043 u115 115),Z459,Z459⟩,Z1501,Z2399,Z3390⟩,⟨⟨Z707,Z4123,Z707,Z707⟩,Z1757,Z2686,Z3663⟩,⟨Z929,(R u37 Z1974 37),(R Z2880 u64 64),Z3864⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,Z1227,(R u37 Z2278 37),Z3211⟩,⟨⟨Z488,(R Z4074 u96 96),Z488,Z488⟩,Z1536,Z2431,Z3458⟩,⟨⟨(R Z775 u75 75),Z4139,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u108 Z1849 108),(R u101 (R u85 Z2745 85) 101),Z3718⟩,⟨Z1038,(R Z2034 u36 36),Z2908,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3922 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2117,(R u121 Z2973 121)⟩,⟨⟨(R Z298 u69 69),Z4009,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1336 u92 92),Z2346,Z3296⟩,⟨⟨Z566,Z4095,Z566,Z566⟩,Z1599,(R Z2565 u58 58),Z3543⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,(R u101 Z1901 101),Z2796,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1132 21),(R (R Z2194 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z402,(R Z4030 u20 20),Z402,Z402⟩,(R u21 Z1449 21),Z2382,Z3325⟩,⟨⟨Z647,(R Z4111 u36 36),Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3615⟩,⟨Z902,(R u101 Z1938 101),Z2841,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u108 Z2264 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,Z1511,Z2408,Z3425⟩,⟨⟨Z722,Z4127,Z722,Z722⟩,Z1763,Z2690,Z3670⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1988 101),(R Z2885 u64 64),Z3873⟩⟩,⟨⟨⟨Z183,Z3975,Z183,Z183⟩,(R u57 Z1254 57),(R u37 Z2296 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4078 u96 96),Z497,Z497⟩,Z1546,Z2450,Z3467⟩,⟨⟨Z780,Z4144,Z780,Z780⟩,(R u108 Z1859 108),Z2765,Z3724⟩,⟨(R u21 Z1050 21),Z2049,(R u57 Z2923 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),(R u121 Z2977 121)⟩,⟨⟨Z331,(R Z4017 u20 20),Z331,Z331⟩,(R Z1340 u92 92),Z2353,Z3304⟩,⟨⟨(R u108 Z604 108),Z4099,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1609,Z2588,Z3559⟩,⟨⟨Z810,Z4164,Z810,Z810⟩,(R u37 Z1908 37),Z2804,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u108 Z2252 108),(R u57 Z3118 57)⟩,⟨⟨Z406,(R Z4035 u96 96),Z406,Z406⟩,Z1470,Z2387,Z3333⟩,⟨⟨(R Z668 u69 69),Z4115,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1732,(R Z2620 u59 59),Z3632⟩,⟨Z921,(R u37 Z1959 37),Z2859,Z3840⟩⟩,⟨⟨⟨Z146,Z3961,Z146,Z146⟩,Z1196,(R u108 Z2268 108),Z3199⟩,⟨⟨Z474,(R Z4066 u96 96),Z474,Z474⟩,Z1515,Z2416,Z3433⟩,⟨⟨Z737,Z4131,Z737,Z737⟩,(R Z1787 u36 36),(R Z2694 u115 115),Z3694⟩,⟨(R u91 Z979 91),(R u101 Z1999 101),Z2890,Z3877⟩⟩,⟨⟨⟨Z187,Z3979,Z187,Z187⟩,(R u121 Z1271 121),Z2329,Z3246⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,Z1557,(R Z2459 u64 64),Z3500⟩,⟨⟨Z785,(R Z4148 u115 115),Z785,Z785⟩,(R u37 Z1873 37),Z2770,Z3756⟩,⟨(R u85 Z1060 85),Z2057,(R u57 Z2928 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u108 Z2154 108),(R u121 Z2981 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4022 u20 20) u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2365,(R Z3315 u96 96)⟩,⟨⟨Z618,(R Z4103 u36 36),Z618,Z618⟩,(R Z1630 u64 64),Z2592,Z3569⟩,⟨(R Z826 u96 96),(R u37 Z1912 37),Z2813,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3949 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1156 85),(R u108 Z2256 108),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1487 85),Z2391,Z3351⟩,⟨⟨Z683,Z4119,Z683,Z683⟩,Z1751,Z2652,Z3644⟩,⟨Z925,(R u37 Z1969 37),Z2871,Z3860⟩⟩,⟨⟨⟨Z174,Z3967,Z174,Z174⟩,Z1214,(R u108 Z2272 108),Z3207⟩,⟨⟨Z478,(R Z4070 u96 96),Z478,Z478⟩,Z1520,Z2424,Z3447⟩,⟨⟨Z749,Z4135,Z749,Z749⟩,(R Z1814 u115 115),(R u37 (R u21 Z2719 21) 37),Z3712⟩,⟨Z1019,Z2019,Z2901,Z3881⟩⟩,⟨⟨⟨Z262,(R Z3987 u96 96),Z262,Z262⟩,Z1288,Z2335,(R Z3259 u123 123)⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,Z1569,(R u57 Z2490 57),Z3517⟩,⟨⟨Z790,(R Z4152 u115 115),Z790,Z790⟩,(R u101 Z1889 101),Z2777,Z3761⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R u121 Z2933 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3918,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z290,Z3999,Z290,Z290⟩,(R Z1313 u58 58),Z2342,Z3292⟩,⟨⟨Z530,Z4092,Z530,Z530⟩,(R u91 Z1596 91),Z2553,Z3525⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,(R u101 Z1895 101),Z2793,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2188,(R u108 Z3095 108)⟩,⟨⟨Z369,(R (R Z4027 u20 20) u115 115),Z369,Z369⟩,(R u28 Z1413 28),Z2374,Z3321⟩,⟨⟨(R Z643 u5 5),(R Z4108 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2604,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z2829,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3954 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u108 Z2261 108),Z3166⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,Z1504,Z2400,Z3412⟩,⟨⟨Z719,Z4124,Z719,Z719⟩,Z1758,Z2687,Z3665⟩,⟨(R Z932 u81 81),Z1983,(R Z2881 u64 64),Z3866⟩⟩,⟨⟨⟨Z180,Z3972,Z180,Z180⟩,(R Z1230 u96 96),(R u37 Z2287 37),Z3226⟩,⟨⟨Z491,(R Z4075 u96 96),Z491,Z491⟩,Z1543,Z2433,Z3460⟩,⟨⟨(R Z776 u75 75),Z4140,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u108 Z1852 108),(R u101 (R u85 Z2746 85) 101),Z3719⟩,⟨(R Z1039 u92 92),Z2043,Z2909,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2135,(R u121 Z2974 121)⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,(R Z1337 u92 92),Z2347,Z3298⟩,⟨⟨(R u28 Z568 28),Z4096,(R u28 Z568 28),(R u28 Z568 28)⟩,(R Z1603 u96 96),Z2580,Z3546⟩,⟨⟨Z805,Z4161,Z805,Z805⟩,(R u101 (R Z1904 u69 69) 101),Z2797,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z403,(R Z4031 u20 20),Z403,Z403⟩,(R u21 Z1452 21),Z2383,Z3327⟩,⟨⟨Z648,(R Z4112 u36 36),Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3618⟩,⟨(R Z904 u20 20),(R u101 Z1939 101),Z2842,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u108 Z2265 108),(R Z3183 u58 58)⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,Z1512,Z2411,Z3427⟩,⟨⟨Z723,Z4128,Z723,Z723⟩,Z1765,Z2691,Z3683⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),Z2886,Z3874⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R Z1256 u27 27),(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z498,(R Z4079 u36 36),Z498,Z498⟩,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3491⟩,⟨⟨Z781,Z4145,Z781,Z781⟩,(R u108 Z1861 108),Z2766,Z3742⟩,⟨(R u21 Z1052 21),Z2053,(R u57 Z2924 57),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3928 u36 36),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1104 85),(R Z2142 u58 58),(R u121 Z2978 121)⟩,⟨⟨Z333,(R (R Z4019 u20 20) u96 96),Z333,Z333⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2354,Z3307⟩,⟨⟨(R u108 Z606 108),Z4100,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u28 Z1611 28),Z2589,Z3560⟩,⟨⟨Z812,Z4165,Z812,Z812⟩,(R u37 Z1909 37),Z2806,Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3946 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u108 Z2253 108),Z3129⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2388,Z3337⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1734 u36 36),Z2647,Z3635⟩,⟨Z922,(R u37 Z1960 37),Z2862,Z3854⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3963 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1197,(R u108 Z2269 108),Z3204⟩,⟨⟨Z475,(R (R Z4067 u36 36) u96 96),Z475,Z475⟩,Z1516,Z2417,Z3439⟩,⟨⟨Z740,Z4132,Z740,Z740⟩,(R Z1788 u36 36),Z2700,Z3707⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z2000 101),Z2896,Z3878⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,(R u121 (R u91 Z1274 91) 121),Z2330,Z3247⟩,⟨⟨Z504,Z4083,Z504,Z504⟩,Z1561,(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨⟨Z786,(R Z4149 u115 115),Z786,Z786⟩,(R u37 Z1879 37),Z2771,Z3758⟩,⟨(R u85 Z1062 85),Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3906 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3932,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1109 85),(R u108 Z2156 108),(R u121 Z2982 121)⟩,⟨⟨(R Z352 u69 69),(R Z4023 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2369,(R Z3316 u96 96)⟩,⟨⟨Z619,(R Z4104 u36 36),Z619,Z619⟩,Z1659,Z2593,Z3570⟩,⟨(R Z827 u96 96),(R u37 Z1913 37),Z2814,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),(R u108 Z2257 108),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1488 85),Z2392,Z3375⟩,⟨⟨Z684,Z4120,Z684,Z684⟩,Z1752,Z2658,Z3645⟩,⟨Z926,(R u37 Z1970 37),Z2872,Z3861⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,Z1215,(R u108 Z2273 108),Z3208⟩,⟨⟨Z479,(R Z4071 u96 96),Z479,Z479⟩,Z1521,Z2425,Z3449⟩,⟨⟨Z766,Z4136,Z766,Z766⟩,(R Z1815 u115 115),(R u37 (R u21 Z2720 21) 37),Z3713⟩,⟨Z1022,Z2020,Z2905,Z3882⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3990,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1294,Z2336,(R Z3260 u123 123)⟩,⟨⟨Z516,Z4087,Z516,Z516⟩,(R Z1574 u27 27),Z2511,Z3519⟩,⟨⟨Z791,(R Z4153 u115 115),Z791,Z791⟩,(R u101 Z1890 101),Z2778,Z3762⟩,⟨(R u85 Z1073 85),(R u57 Z2076 57),(R u121 Z2934 121),(R Z3911 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3919,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1331,Z2343,Z3293⟩,⟨⟨(R Z533 u27 27),Z4093,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u91 Z1597 91),(R Z2562 u58 58),Z3534⟩,⟨⟨Z796,Z4158,Z796,Z796⟩,(R u101 Z1896 101),Z2794,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z400,(R Z4028 u20 20),Z400,Z400⟩,(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2375,Z3322⟩,⟨⟨(R Z644 u5 5),(R Z4109 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2606,Z3613⟩,⟨Z883,(R u101 Z1936 101),Z2830,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R u108 Z2262 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z465,Z4045,Z465,Z465⟩,Z1507,Z2401,Z3420⟩,⟨⟨Z720,Z4125,Z720,Z720⟩,Z1760,Z2688,Z3666⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R Z2883 u64 64),Z3868⟩⟩,⟨⟨⟨Z181,Z3973,Z181,Z181⟩,Z1235,(R u37 Z2290 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z495,(R Z4076 u96 96),Z495,Z495⟩,Z1544,Z2435,Z3462⟩,⟨⟨Z777,(R Z4141 u115 115),Z777,Z777⟩,Z1857,Z2753,Z3721⟩,⟨(R Z1040 u92 92),Z2044,Z2910,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3925 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2975 121)⟩,⟨⟨(R Z322 u5 5),Z4013,(R Z322 u5 5),(R Z322 u5 5)⟩,(R Z1338 u92 92),Z2348,Z3301⟩,⟨⟨(R u28 Z571 28),Z4097,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u28 Z1607 28),Z2586,Z3550⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,(R u37 Z1906 37),Z2802,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R (R Z2222 u75 75) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z404,(R Z4032 u20 20),Z404,Z404⟩,(R u21 Z1458 21),Z2385,Z3328⟩,⟨⟨Z650,(R Z4113 u36 36),Z650,Z650⟩,Z1712,(R Z2618 u59 59),Z3619⟩,⟨(R Z906 u20 20),(R u101 Z1940 101),(R Z2855 u115 115),Z3835⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3959,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1190,(R u108 Z2266 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4049,Z471,Z471⟩,Z1513,Z2412,Z3430⟩,⟨⟨Z724,Z4129,Z724,Z724⟩,Z1782,Z2692,Z3689⟩,⟨Z968,(R u101 Z1997 101),Z2887,Z3875⟩⟩,⟨⟨⟨Z185,Z3977,Z185,Z185⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2313 101),(R Z3237 u59 59)⟩,⟨⟨Z499,(R Z4080 u36 36),Z499,Z499⟩,Z1553,(R Z2457 u44 44),Z3495⟩,⟨⟨Z783,Z4146,Z783,Z783⟩,(R u108 Z1862 108),Z2767,Z3746⟩,⟨(R u21 Z1057 21),Z2054,(R u57 Z2925 57),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),(R u121 Z2979 121)⟩,⟨⟨Z336,(R Z4020 u20 20),Z336,Z336⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2358,(R Z3313 u96 96)⟩,⟨⟨(R u108 Z609 108),Z4101,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u28 Z1612 28),Z2590,Z3564⟩,⟨⟨Z814,Z4166,Z814,Z814⟩,(R u37 Z1910 37),Z2811,Z3810⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R u21 Z1145 21),(R u108 Z2254 108),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z414 1),Z4037,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1481 85),Z2389,Z3339⟩,⟨⟨Z671,(R Z4117 u115 115),Z671,Z671⟩,(R Z1735 u36 36),Z2648,Z3639⟩,⟨Z923,(R u37 Z1961 37),Z2865,Z3858⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,Z1202,(R u108 Z2270 108),Z3205⟩,⟨⟨Z476,(R Z4068 u96 96),Z476,Z476⟩,Z1518,Z2418,Z3445⟩,⟨⟨Z747,Z4133,Z747,Z747⟩,Z1796,(R u37 (R u21 Z2710 21) 37),Z3708⟩,⟨Z1016,Z2009,Z2899,Z3879⟩⟩,⟨⟨⟨Z247,(R Z3981 u20 20),Z247,Z247⟩,(R u121 (R u91 Z1277 91) 121),Z2332,Z3253⟩,⟨⟨Z505,Z4084,Z505,Z505⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨⟨Z787,(R Z4150 u115 115),Z787,Z787⟩,(R u37 Z1882 37),Z2774,Z3759⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z2931 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3933 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1110 85),(R u108 Z2158 108),Z2998⟩,⟨⟨Z359,(R Z4024 u20 20),Z359,Z359⟩,(R u28 Z1406 28),Z2370,Z3317⟩,⟨⟨Z621,(R Z4105 u36 36),Z621,Z621⟩,(R u37 (R u1 Z1666 1) 37),Z2597,Z3583⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),Z2815,Z3824⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u108 Z2258 108),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1496,Z2394,Z3380⟩,⟨⟨Z694,Z4121,Z694,Z694⟩,Z1753,Z2684,Z3649⟩,⟨Z927,(R u37 Z1971 37),Z2875,Z3862⟩⟩,⟨⟨⟨Z176,(R Z3969 u36 36),Z176,Z176⟩,Z1220,(R u108 Z2274 108),Z3209⟩,⟨⟨Z480,(R (R Z4072 u96 96) u115 115),Z480,Z480⟩,Z1532,Z2428,Z3452⟩,⟨⟨(R Z772 u75 75),Z4137,(R Z772 u75 75),(R Z772 u75 75)⟩,(R Z1817 u115 115),(R u101 (R u85 Z2736 85) 101),Z3715⟩,⟨(R Z1036 u92 92),Z2025,Z2906,Z3883⟩⟩,⟨⟨⟨Z284,(R Z3993 u36 36),Z284,Z284⟩,(R u28 Z1300 28),Z2339,(R Z3262 u123 123)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R u91 Z1591 91),(R (R Z2537 u81 81) u115 115),Z3521⟩,⟨⟨Z792,Z4154,Z792,Z792⟩,(R u101 Z1891 101),Z2790,Z3763⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2080 57),(R u121 Z2939 121),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),Z2112,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z297 u69 69),Z4006,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1335 u92 92),Z2345,Z3295⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,(R u91 Z1598 91),(R Z2563 u58 58),Z3540⟩,⟨⟨Z797,Z4159,Z797,Z797⟩,(R u101 Z1898 101),Z2795,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨⟨Z401,(R Z4029 u20 20),Z401,Z401⟩,Z1447,Z2377,Z3323⟩,⟨⟨Z645,(R Z4110 u36 36),Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),Z2613,Z3614⟩,⟨Z901,(R u101 Z1937 101),Z2840,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u108 Z2263 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z466,Z4046,Z466,Z466⟩,Z1510,Z2406,Z3424⟩,⟨⟨Z721,(R Z4126 u115 115),Z721,Z721⟩,Z1761,Z2689,Z3668⟩,⟨Z936,(R u101 Z1987 101),(R Z2884 u64 64),Z3871⟩⟩,⟨⟨⟨Z182,(R Z3974 u115 115),Z182,Z182⟩,(R u57 Z1242 57),(R u37 Z2291 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z496,(R Z4077 u96 96),Z496,Z496⟩,Z1545,Z2437,Z3463⟩,⟨⟨Z779,Z4143,Z779,Z779⟩,(R u108 Z1858 108),Z2764,Z3722⟩,⟨(R Z1041 u92 92),Z2045,Z2911,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1102,(R (R Z2140 u44 44) u58 58),(R u121 Z2976 121)⟩,⟨⟨(R Z323 u5 5),Z4015,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1339,Z2349,Z3302⟩,⟨⟨(R Z587 u44 44),Z4098,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1608,Z2587,Z3557⟩,⟨⟨Z808,Z4163,Z808,Z808⟩,(R u37 Z1907 37),Z2803,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),(R u108 Z2251 108),(R u57 Z3117 57)⟩,⟨⟨Z405,(R Z4033 u20 20),Z405,Z405⟩,(R u21 Z1467 21),Z2386,Z3331⟩,⟨⟨Z656,Z4114,Z656,Z656⟩,Z1729,(R Z2619 u59 59),Z3620⟩,⟨Z920,(R u101 Z1941 101),(R Z2858 u115 115),Z3837⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z1191,(R u108 Z2267 108),Z3186⟩,⟨⟨Z472,(R Z4065 u96 96),Z472,Z472⟩,Z1514,Z2414,Z3432⟩,⟨⟨Z730,Z4130,Z730,Z730⟩,Z1785,Z2693,Z3690⟩,⟨(R u91 Z970 91),(R u101 Z1998 101),Z2888,Z3876⟩⟩,⟨⟨⟨Z186,Z3978,Z186,Z186⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3241⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,Z1556,(R (R Z2458 u44 44) u64 64),Z3496⟩,⟨⟨Z784,Z4147,Z784,Z784⟩,Z1867,Z2768,Z3752⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,(R u57 Z2926 57),(R Z3903 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3930,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1107 85),(R u108 Z2147 108),(R u121 Z2980 121)⟩,⟨⟨Z344,(R Z4021 u20 20),Z344,Z344⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2362,(R Z3314 u96 96)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4102,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u28 Z1617 28),Z2591,Z3566⟩,⟨⟨Z816,Z4167,Z816,Z816⟩,(R u37 Z1911 37),Z2812,Z3816⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z1154,(R u108 Z2255 108),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),(R Z4038 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1482 85),Z2390,Z3341⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,Z1750,Z2649,Z3641⟩,⟨Z924,(R u37 Z1962 37),Z2869,Z3859⟩⟩,⟨⟨⟨Z173,(R Z3966 u96 96),Z173,Z173⟩,(R Z1205 u20 20),(R u108 Z2271 108),Z3206⟩,⟨⟨Z477,(R Z4069 u96 96),Z477,Z477⟩,Z1519,Z2420,Z3446⟩,⟨⟨Z748,(R Z4134 u115 115),Z748,Z748⟩,(R Z1812 u115 115),(R u37 (R u21 Z2716 21) 37),Z3710⟩,⟨Z1018,Z2011,Z2900,Z3880⟩⟩,⟨⟨⟨Z258,Z3983,Z258,Z258⟩,(R u121 Z1280 121),Z2333,(R Z3258 u123 123)⟩,⟨⟨Z507,Z4085,Z507,Z507⟩,Z1563,Z2485,Z3506⟩,⟨⟨Z789,(R Z4151 u115 115),Z789,Z789⟩,(R u37 (R Z1888 u5 5) 37),Z2776,Z3760⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R u121 Z2932 121),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3934,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),Z2168,Z3052⟩,⟨⟨Z363,(R Z4025 u20 20),Z363,Z363⟩,(R u28 Z1407 28),Z2371,Z3318⟩,⟨⟨Z622,(R Z4106 u36 36),Z622,Z622⟩,(R u37 (R u1 Z1672 1) 37),Z2600,Z3591⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2823,Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u108 Z2259 108),Z3155⟩,⟨⟨(R Z455 u75 75),Z4042,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1500,Z2395,Z3385⟩,⟨⟨Z697,Z4122,Z697,Z697⟩,Z1754,Z2685,Z3661⟩,⟨Z928,(R u37 Z1972 37),Z2878,Z3863⟩⟩,⟨⟨⟨Z177,Z3970,Z177,Z177⟩,Z1221,Z2276,Z3210⟩,⟨⟨Z486,(R Z4073 u96 96),Z486,Z486⟩,Z1533,Z2430,Z3454⟩,⟨⟨(R Z773 u75 75),Z4138,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u108 Z1846 108),(R u101 (R u85 Z2742 85) 101),Z3716⟩,⟨(R Z1037 u92 92),Z2031,Z2907,Z3884⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,(R u28 Z1302 28),Z2340,(R Z3263 u123 123)⟩,⟨⟨Z521,(R Z4089 u115 115),Z521,Z521⟩,(R u91 Z1592 91),Z2541,Z3522⟩,⟨⟨Z793,Z4155,Z793,Z793⟩,(R u101 Z1892 101),Z2791,Z3764⟩,⟨Z1076,(R u121 Z2100 121),(R u121 Z2941 121),Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
