import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658348077086) (lf 57349) (lf 57349)) (lf 1044928033423917192) (lf 1794243) (lf 16712130775)) (node (node (lf 86321394720901) (lf 138550679928886) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 1761367) (lf 3383707)) (node (node (lf 17044108140551) (lf 15435915366) (lf 17044108140551) (lf 17044108140551)) (lf 35738221977629) (lf 140202699579599) (lf 3375445)) (node (lf 86441664369572614550765582) (lf 106115691421873) (lf 909419) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 15906480269) (lf 8523849851)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 9076798001593970114710) (lf 3227941)) (node (lf 100615985504407) (lf 106115557138589) (lf 57731139018789) (lf 3514795)) (node (lf 303139) (lf 1613893) (lf 16980484269) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 15302197348) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 139105000063164)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 846776247694688404) (lf 2056411) (lf 3424565)) (node (lf 1261025489527685140) (lf 69823350956091) (lf 57731273252903) (lf 3309933)) (node (lf 125906229502117) (lf 47834058006599) (lf 140203773452463) (lf 10201423896))) (node (node (node (lf 40133852209157) (lf 12080472116) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 5839151123) (lf 8523817025)) (node (node (lf 99516339658901) (lf 136353669906516) (lf 99516339658901) (lf 99516339658901)) (lf 1107989974220161174) (lf 52232909938719) (lf 3506497)) (node (lf 10404369013426366930962) (lf 140200686117039) (lf 57731273498697) (lf 3506553)) (node (lf 127005875364007) (lf 57729259986953) (lf 811059) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 15771877406) (lf 1597573) (lf 1597573)) (lf 483375) (lf 5436448837) (lf 17114783927)) (node (node (lf 918828891648401540) (lf 12885491776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 1540278906820018198) (lf 3277079)) (node (node (lf 47830433718279) (lf 139653412798566) (lf 47830433718279) (lf 47830433718279)) (lf 33538661785629) (lf 1827033) (lf 3490133)) (node (lf 999886538786652302) (lf 106115624304816) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 7449747535) (lf 17114833147)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14564384921) (lf 3309863)) (node (lf 118209782161559) (lf 139101174472861) (lf 13134550210374361710628) (lf 3391845)) (node (lf 1351717) (lf 46734143692805) (lf 1957999) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 16644374648) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 1712335) (lf 8523604031)) (node (node (lf 46730922074117) (lf 15301640264) (lf 46730922074117) (lf 46730922074117)) (lf 30239992635415) (lf 1794205) (lf 3359031)) (node (lf 84122774184073) (lf 69823350956079) (lf 13208337187768711561254) (lf 3285391)) (node (lf 1026919682631049348) (lf 56629748359175) (lf 16040927409) (lf 139648178307096))) (node (node (node (lf 92918464454791) (lf 139650057355316) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 14698602707) (lf 3162371)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 12913288357382577569822) (lf 3211591)) (node (lf 120407194837147) (lf 140200551866527) (lf 136904835916005) (lf 3375485)) (node (lf 1035923583082487942) (lf 12101532526851584983048) (lf 2023651) (lf 136349911810076)))) (node (node (node (node (lf 106662426886276) (lf 1376291) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 14027432133) (lf 2039929)) (node (node (lf 96217938927759) (lf 126456722931776) (lf 96217938927759) (lf 96217938927759)) (lf 12953460881) (lf 122610110881991) (lf 3490073)) (node (node (lf 47830836371463) (lf 16913358972) (lf 47830836371463) (lf 47830836371463)) (lf 95509714830349899919622172) (lf 1859683) (lf 3473751)) (node (lf 35736342749213) (lf 565315) (lf 68726792429645) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 12080971828) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 14966989007) (lf 17114816699)) (node (node (lf 14161207443) (lf 876611) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125460) (lf 136903762026649) (lf 3260715)) (node (lf 100615985488007) (lf 139100905906333) (lf 1062977070778040484) (lf 3539301)) (node (lf 10773348923200854310916) (lf 55531042021381) (lf 13503584176538449985582) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 14027432081) (lf 1148555360443678942)) (node (node (lf 46732801122309) (lf 16643981384) (lf 46732801122309) (lf 46732801122309)) (lf 1396146124410372118) (lf 1745053) (lf 3522871)) (node (lf 118757524684948) (lf 96114251527134608856825886) (lf 9076870068535266394310) (lf 3359091)) (node (lf 10846928735012479320070) (lf 127008023109831) (lf 1071986469257216176) (lf 98966515908636))) (node (node (node (lf 92919001325701) (lf 12214403126) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 1744981) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 138552827412566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845873339) (lf 14967038159) (lf 3457353)) (node (lf 33537051025429) (lf 140200551768223) (lf 136904835915945) (lf 3506557)) (node (lf 128104984289447) (lf 745549) (lf 2056403) (lf 11275583518)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 15906480325) (lf 16712122584)) (node (node (lf 783713206245908614) (lf 138551351017536) (lf 783713206245908614) (lf 783713206245908614)) (lf 3557187603) (lf 8191327264458147414166) (lf 3522845)) (node (node (lf 87421443301523) (lf 139654620758136) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 1053968771944571074) (lf 3277151)) (node (lf 18143888220177) (lf 1614019) (lf 16980484325) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 1597608) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 13893165199) (lf 8389615725)) (node (node (lf 29138736029715) (lf 16643981379) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 6376087635) (lf 3211569)) (node (lf 6715326495144419672198) (lf 9298010295745849426076) (lf 1892455) (lf 3506535)) (node (lf 99517145063557) (lf 125908377182341) (lf 17114718415) (lf 116558433779736))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 5839167571) (lf 1148553160883421374)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 14295867549) (lf 3277119)) (node (lf 1269787) (lf 106115691372719) (lf 9076870068535266164902) (lf 3375481)) (node (lf 127005338443943) (lf 963883583311200390) (lf 1007715) (lf 13087506460))) (node (node (node (lf 756688309476966532) (lf 126456051843126) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751783057) (lf 1531270608053633044) (lf 3350935)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 14966972575) (lf 3244363)) (node (lf 1302559) (lf 1581121) (lf 16712016041) (lf 3539327)) (node (lf 128104984289417) (lf 1925325) (lf 1728691) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354929586206) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 1925339) (lf 16712130743)) (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 52232641372183) (lf 3178761)) (node (node (lf 30238650343447) (lf 15772467302) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311925) (lf 122609976598687) (lf 3391829)) (node (lf 86441664369572064459407374) (lf 106115624304816) (lf 876643) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 15301640227) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 1695823) (lf 8389615707)) (node (node (lf 936845489248256140) (lf 14228676692) (lf 936845489248256140) (lf 936845489248256140)) (lf 12148170899) (lf 14564384981) (lf 3309861)) (node (lf 118208171548823) (lf 139101174472885) (lf 59930162274341) (lf 3309923)) (node (lf 319523) (lf 46734412161093) (lf 15906480301) (lf 139647641436176))) (node (node (node (lf 79187223900077411688054791) (lf 15436415078) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433647) (lf 1712209) (lf 2089087)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 103366241058964) (lf 1794203) (lf 3473717)) (node (lf 1261021641035644936) (lf 35738356211759) (lf 61029808365607) (lf 3162479)) (node (lf 125906229436549) (lf 56630151028807) (lf 9372022478413690945710) (lf 15771828248))) (node (node (node (lf 40133852274697) (lf 15772057652) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 14430150867) (lf 8389599297)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 1107986125593821334) (lf 69825364418639) (lf 3522881)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 66527500755017) (lf 3539321)) (node (lf 127005338427527) (lf 57729259970569) (lf 679987) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 876591) (lf 7315529805) (lf 16577781975)) (node (node (lf 1171471) (lf 116561118134336) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 1540282755446259734) (lf 3375385)) (node (node (lf 47832447000599) (lf 16643981419) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810925) (lf 14967054545) (lf 3539285)) (node (lf 999903581552459926) (lf 12953567408) (lf 1925347) (lf 100065222246416))) (node (node (node (lf 11074117765) (lf 16643981347) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 6375989319) (lf 16980599003)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 136903762043033) (lf 3326247)) (node (lf 100615985488019) (lf 103915996946589) (lf 13134568226422339960868) (lf 3424613)) (node (lf 55528894341157) (lf 55530236715013) (lf 69826438291535) (lf 11275534360))) (node (node (node (lf 13355786375) (lf 16912810108) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 14027448465) (lf 69826438225983)) (node (node (lf 46732801155093) (lf 15435874376) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 14698586269) (lf 3408183)) (node (lf 119307280507017) (lf 69823216672815) (lf 13208364209916567142438) (lf 3309935)) (node (lf 1368103) (lf 56630687948871) (lf 15906709681) (lf 86871887822876))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 14430134419) (lf 3187075)) (node (node (lf 99516339626117) (lf 14362173526) (lf 99516339626117) (lf 99516339626117)) (lf 4094124083) (lf 14967070935) (lf 3342663)) (node (lf 981886983818403986) (lf 105015642808479) (lf 128108608659625) (lf 3391869)) (node (lf 1035927981531652230) (lf 12101532530700077023240) (lf 2023635) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 1712333) (lf 25233924200)) (node (node (lf 113810124972175) (lf 12885778496) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 118211661586583) (lf 3522841)) (node (node (lf 47832447049751) (lf 17046683755) (lf 47832447049751) (lf 47832447049751)) (lf 106115557187765) (lf 6913040483) (lf 3490135)) (node (lf 18144022437905) (lf 581699) (lf 68726792429613) (lf 9664266256))) (node (node (node (lf 13221798021) (lf 12215189558) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 16040730831) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387137825643986964) (lf 16711884953) (lf 3309867)) (node (lf 118208171532423) (lf 9298023808194401697964) (lf 1044961022799544484) (lf 3359079)) (node (lf 99517413531813) (lf 97926681079912863791333380) (lf 17114718439) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 7449468943) (lf 14027432081) (lf 1148555360443678910)) (node (node (lf 83418980840616371454885892) (lf 16912449608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973036613654) (lf 2072781) (lf 3522875)) (node (lf 972861642219094152) (lf 106115691405495) (lf 9076870068535266394278) (lf 3391859)) (node (lf 10847144907794593103878) (lf 118211393151111) (lf 130857723101360) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 1369121227842879504) (lf 186922681647172) (lf 3260675)) (node (node (lf 7822122132367603810436) (lf 139652339056726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325083) (lf 17114587351) (lf 3490121)) (node (lf 10478020867438799962132) (lf 7084410014100092207262) (lf 16712016101) (lf 3539325)) (node (lf 128104447402121) (lf 12175328519692063703106) (lf 2056371) (lf 98966650126366)))) (node (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 13758931085) (lf 136905708339416)) (node (node (lf 927837190414786694) (lf 139650862661696) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 9076798002144061571222) (lf 3490079)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021045) (lf 1876069) (lf 3293535)) (node (lf 35736342732825) (lf 1630403) (lf 15906676941) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 1376328) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 16040845519) (lf 8389615677)) (node (node (lf 46730922074131) (lf 16644595832) (lf 46730922074131) (lf 46730922074131)) (lf 103366241173668) (lf 8255168603) (lf 3309873)) (node (lf 7896026205551422750854) (lf 9298023808193998979228) (lf 61029942616163) (lf 3539303)) (node (lf 125906229469349) (lf 954875284410613892) (lf 17114718383) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 6107603027) (lf 9408965512754617893054)) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 135801968320663) (lf 1135026967093543068) (lf 3350935)) (node (lf 17044376608787) (lf 106115691372703) (lf 9076870067985174806694) (lf 3408249)) (node (lf 100616656707719) (lf 1035941177349128326) (lf 1007699) (lf 10469572636))) (node (node (node (lf 1155085) (lf 12214689846) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 17044108140563) (lf 136354743648356) (lf 17044108140563) (lf 17044108140563)) (lf 33539064504349) (lf 17114587295) (lf 3260747)) (node (lf 52231030448159) (lf 35738356260897) (lf 1117020816129425576) (lf 3178881)) (node (lf 792726454291169416) (lf 1695939) (lf 1126035161941164210) (lf 13087522846))))) (node (node (node (node (node (lf 1106053) (lf 126454441230366) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 17114783975)) (node (node (lf 112710479126669) (lf 12885450816) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 1540282755446358086) (lf 3244301)) (node (node (lf 47830836387863) (lf 136354877866086) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311917) (lf 140202699579551) (lf 3424597)) (node (lf 87421577519247) (lf 106115624304816) (lf 1007723) (lf 86871082516496))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 5436465223) (lf 8389615675)) (node (node (lf 936845489248256136) (lf 14362001475) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550856883) (lf 136903762043093) (lf 3162407)) (node (lf 100615582834823) (lf 106115557073053) (lf 13134568226422340206660) (lf 3342691)) (node (lf 417827) (lf 55530505183301) (lf 139104127590573) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 1376363) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 44535523123217) (lf 8523735135)) (node (node (lf 46731190542357) (lf 14227767368) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 1794261) (lf 3506485)) (node (lf 1261025489527685128) (lf 35738356211743) (lf 13208364209916567371846) (lf 3211631)) (node (lf 810742502202318980) (lf 56630687899719) (lf 16040960177) (lf 136349643374616))) (node (node (node (lf 9739988966106397196292) (lf 136351522422836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226767) (lf 14698586323) (lf 211114689265728)) (node (node (lf 99516071190661) (lf 139652204838996) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220062870) (lf 52232641437727) (lf 3547567)) (node (lf 87421711769747) (lf 105015911309471) (lf 66527500738633) (lf 3187075)) (node (lf 127005875298439) (lf 12101532530700077023300) (lf 1666398938913718322) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 138549069316126) (lf 1597575) (lf 1597575)) (lf 483363) (lf 7315497029) (lf 16577781943)) (node (node (lf 43433863667727) (lf 117660629778496) (lf 43433863667727) (lf 43433863667727)) (lf 12953460905) (lf 12617996332616565440534) (lf 3408153)) (node (node (lf 47830836371475) (lf 16644923512) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810909) (lf 1777873) (lf 3359063)) (node (lf 999903581552427150) (lf 12953551024) (lf 2056427) (lf 105562780467216))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 7449862223) (lf 16980598971)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 16711885013) (lf 3162411)) (node (lf 118208171532435) (lf 139100905971885) (lf 128108474179749) (lf 3457381)) (node (lf 55528894275589) (lf 55531042086981) (lf 69826438291503) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 17047027838) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 14027448465) (lf 14093884496544365527102)) (node (node (lf 46731190509573) (lf 876616) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711974) (lf 1745101) (lf 3473719)) (node (lf 119307280490633) (lf 69823216672799) (lf 13208364209366475784230) (lf 3342703)) (node (lf 56628540203047) (lf 56630687883271) (lf 130857723298000) (lf 10469269532))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 14698569875) (lf 3195139)) (node (node (lf 117110136348821) (lf 15772336214) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550665754) (lf 17114587355) (lf 3375433)) (node (lf 981886983952621714) (lf 140200551833775) (lf 16712016103) (lf 3416479)) (node (lf 97318121824421) (lf 12101532530700077006856) (lf 2023603) (lf 139648446742556)))) (node (node (node (node (lf 872488965) (lf 12214255651) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 15906513101) (lf 136905708339416)) (node (node (lf 113811198713999) (lf 15772155968) (lf 113811198713999) (lf 113811198713999)) (lf 3691421747) (lf 122609976533143) (lf 3244315)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 35736342749209) (lf 680003) (lf 13429720636300764741676) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 12886278208) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 14966972615) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 1117012018962530456) (lf 3326251)) (node (lf 118209782210711) (lf 9298023808194401697948) (lf 1062975421309026468) (lf 3408231)) (node (lf 95119098552453) (lf 125908377247941) (lf 16040911055) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 1712273) (lf 1148555360443547838)) (node (node (lf 86321931657363) (lf 17046683720) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 1679517) (lf 3178813)) (node (lf 118757524684936) (lf 106115691405471) (lf 8781695141208057757862) (lf 3506547)) (node (lf 100617059377319) (lf 127008023044231) (lf 130857454665904) (lf 105563585773596))) (node (node (node (lf 684626317392527492) (lf 117659958689846) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751783081) (lf 1531270608053633044) (lf 3293443)) (node (node (lf 7822230218758660702340) (lf 126459138850916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16845889723) (lf 14967038111) (lf 3162443)) (node (lf 10478020867438799912972) (lf 9371810785588751483038) (lf 15638241449) (lf 3383707)) (node (lf 97318121808009) (lf 1695949) (lf 1859795) (lf 100066161770526)))) (node (node (node (node (lf 2483200005) (lf 589859) (lf 2483200005) (lf 2483200005)) (lf 128655344124076) (lf 1941709) (lf 16712007896)) (node (node (lf 927837191354310790) (lf 589891) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 9076770979996205891734) (lf 3522847)) (node (lf 118207768879251) (lf 139100906021021) (lf 59930162520101) (lf 3318163)) (node (lf 35736342732817) (lf 1728707) (lf 15906676909) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 14228455508) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 14966972559) (lf 1711436586065690684)) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (lf 103366241173652) (lf 1827035) (lf 3375413)) (node (lf 1253401) (lf 1564735) (lf 57731273482279) (lf 3178861)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 16040714415) (lf 125354526933016))) (node (node (node (lf 40133852209159) (lf 125356405981236) (lf 40133852209159) (lf 40133852209159)) (lf 16040468655) (lf 5704933395) (lf 8523849849)) (node (node (lf 117110136283283) (lf 14227955796) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 1826911) (lf 3375425)) (node (lf 32437673631771) (lf 140200686117047) (lf 1908841) (lf 3449251)) (node (lf 127005875314855) (lf 1035945575395639430) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 42333143965709) (lf 15772074038) (lf 42333143965709) (lf 42333143965709)) (lf 11879702673) (lf 186922681532436) (lf 3547567)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860085) (lf 140202699612375) (lf 3293515)) (node (lf 52228882915351) (lf 4362575905) (lf 1925227) (lf 3211649)) (node (lf 1044931881915957412) (lf 1794255) (lf 17114800375) (lf 10603790366))))) (node (node (node (node (node (lf 1204357) (lf 10604077086) (lf 1204357) (lf 1204357)) (lf 385059) (lf 1679437) (lf 17114783959)) (node (node (lf 112711552868493) (lf 13087801408) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 1540282755446358038) (lf 3277077)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 68723839311901) (lf 140202699514015) (lf 3473749)) (node (lf 855771350710796430) (lf 12953567420) (lf 1941739) (lf 11275468816))) (node (node (node (lf 11074084997) (lf 876579) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 6376005711) (lf 8523833435)) (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388627) (lf 16711885015) (lf 3260711)) (node (lf 118207768879239) (lf 139101174472877) (lf 13134568226422340206628) (lf 3375461)) (node (lf 811043) (lf 55531042054213) (lf 9298226494919463764140) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 1925288) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 44535388905489) (lf 8523735103)) (node (node (lf 29138736029701) (lf 14362001480) (lf 29138736029701) (lf 29138736029701)) (lf 34638307680295) (lf 2072795) (lf 3522869)) (node (lf 1261025489527668744) (lf 69823350956087) (lf 13208364209916567371814) (lf 3244399)) (node (lf 1026915284316102788) (lf 47833655336967) (lf 16040927441) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 138550545711156) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 14295916691) (lf 211114689232960)) (node (node (lf 117108257235077) (lf 125358687682646) (lf 117108257235077) (lf 117108257235077)) (lf 9076653868811560468630) (lf 69825364418591) (lf 3342661)) (node (lf 102815008792731) (lf 140200551866551) (lf 15638257893) (lf 3219847)) (node (lf 819750800968704134) (lf 12101424440460528091144) (lf 2056439) (lf 15771861020)))) (node (node (node (node (lf 1597587) (lf 139648580960286) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 7315496973) (lf 16577650871)) (node (node (lf 87420906365063) (lf 125357211287616) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 119311441748119) (lf 3473689)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 95507501207548606221221916) (lf 14899937488) (lf 3408215)) (node (lf 18144022470681) (lf 1597507) (lf 1941613) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 14027448519) (lf 17114816731)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 14564368537) (lf 3244331)) (node (lf 118209782145171) (lf 139100905971869) (lf 1062977070778040516) (lf 3506533)) (node (lf 10773132750418740527108) (lf 46734412128261) (lf 13503516619794991923246) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 1712333) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 1925192) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036711958) (lf 2072789) (lf 3506487)) (node (lf 84122707067016) (lf 69823216607263) (lf 131407143297191) (lf 3482023)) (node (lf 56628540137479) (lf 98531217785703672605851654) (lf 130857723297968) (lf 11275567132))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622097) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 117110136283269) (lf 136353804124246) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 14967070879) (lf 3408201)) (node (lf 1286173) (lf 140200551833759) (lf 15638257833) (lf 3441021)) (node (lf 92919941079177) (lf 647245) (lf 2056419) (lf 10603487262)))) (node (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 1679557) (lf 16712122600)) (node (node (lf 113810124955783) (lf 136352327729216) (lf 113810124955783) (lf 113810124955783)) (lf 3959857203) (lf 9076798002144061571270) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 138555109113976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139101174472891) (lf 15504023779) (lf 3211615)) (node (lf 35736342749201) (lf 811075) (lf 13429788191944845393964) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 1376323) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 16040714439) (lf 2072701)) (node (node (lf 15944596496403) (lf 1925315) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136010772) (lf 1794139) (lf 3457327)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 1062977070777794724) (lf 3457383)) (node (lf 125905692598437) (lf 125907840311429) (lf 16040911023) (lf 10201137176))) (node (node (node (lf 13356032135) (lf 12080185396) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1728595) (lf 1148555359906676926)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 2072733) (lf 3277117)) (node (lf 118757524668552) (lf 140200686117051) (lf 9076843046387410583718) (lf 3252619)) (node (lf 96218610196615) (lf 1035945575865442498) (lf 129757943038128) (lf 10469531676))) (node (node (node (lf 756683911430455428) (lf 125356540198966) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 186922681647124) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 15301697636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9224227824150620029082) (lf 17114587343) (lf 3195211)) (node (lf 846763051944411276) (lf 9371806279240076607646) (lf 136904835899561) (lf 3506559)) (node (lf 128104447385737) (lf 1679555) (lf 1859763) (lf 105563719991326)))) (node (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1679501) (lf 2056315)) (node (node (lf 936828446616682632) (lf 1597512) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282405043) (lf 9076798002144061472918) (lf 3178789)) (node (lf 87421443301511) (lf 106115557138605) (lf 55531981545509) (lf 3342687)) (node (lf 35736342700049) (lf 1859779) (lf 16980484301) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 14362673238) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 16040714383) (lf 16980484285)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 99517749035156) (lf 1794259) (lf 3391797)) (node (lf 10330320810210796666888) (lf 35738356244535) (lf 61029942616103) (lf 3195245)) (node (lf 99517413499013) (lf 1630279) (lf 140203773452495) (lf 126454038577176))) (node (node (node (lf 13745036271621) (lf 126455917625396) (lf 13745036271621) (lf 13745036271621)) (lf 12819226791) (lf 6107619411) (lf 8523849793)) (node (node (lf 86321931657349) (lf 15772319828) (lf 86321931657349) (lf 86321931657349)) (lf 1107989974220161190) (lf 69825364451415) (lf 3408193)) (node (lf 50029859676187) (lf 106115691307167) (lf 66527500755045) (lf 3473785)) (node (lf 127004935774343) (lf 40136939708425) (lf 811091) (lf 117658213859356))) (node (node (node (lf 9887797121270329483268) (lf 136351656640566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 972894631594852500) (lf 3358983)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977645) (lf 140202699612319) (lf 3342667)) (node (lf 86440483642843358226989070) (lf 11806208975238779502624) (lf 893035) (lf 3309953)) (node (lf 8560081976655523119240) (lf 1925327) (lf 16712130791) (lf 116558836432926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7616e85ed05c9 0x3ac0df832b0585 0x247614f82e085cb 0x247e07581b90585) (w 0x5da490c459090d 0x872491c235046e 0x1ca2492c35706c2 0x1c3424549278eda)) (q (w 0x24a60a2868b0d02 0xa54495c0cb0561 0x181c2808496925b 0x24c63ba870c925f) (w 0x1dd436449338dda 0xb3c49bc68b126b 0x24ee14a81411273 0x1db43b5493d8196))) (q (q (w 0x19ac34f81b08ed7 0x26a49fc0030cd2 0x17dc2a9494184d2 0x42c0a049438bda) (w 0x17ac2f88650928b 0x2526498868a928f 0x252e0318145090e 0xb3a4a6c5e3090d)) (q (w 0x2546089894f852a 0x126a4a9c45908ed 0x44c24449558c0e 0x127a4acc45912af) (w 0xac224cc4990bd6 0x178c180849f8186 0x1a9e3a486a692b7 0x2576433859910b9)))) (q (q (q (w 0x257e471859911b1 0xd561aa835f0439 0x23421afc5130a89 0x258e3db89618966) (w 0x259638687750e01 0x1164242847588ea 0x1b7e3b686de92cf 0x17924b4c4af1079)) (q (w 0x8723a8c6810ea2 0x1d74360496b86e2 0x1cdc3a787108d83 0x25be49a86bc92db) (w 0x177c2944971859a 0x18241b782e092e7 0x25de3b6870292eb 0x20d444b8577111d))) (q (q (w 0x25ee2cc852e92f3 0x1b7e1bf86df0d7d 0x21aa4bec60f05c1 0x1c124bfc89b12ea) (w 0x260e34b89818eba 0x19024c2c17508f6 0x23e410e49878c52 0x8724c4c1b30376)) (q (w 0x3a43ee498b8366 0x9fc10e498d8fa2 0x93c12582cc931f 0x93e146838c8497) (w 0x23ca4c8c2950565 0x23824c9c5fd0c02 0x18624cac86501d2 0x76c17149978c02))))) (q (q (q (q (w 0x266e30186189333 0x3744cec2a30579 0x26861468384933f 0x173a4d1c1b30585) (w 0xe2a4d2c5990b76 0x19e435a49a786c6 0x25c44c846b5841e 0x1afc3b6875a92e3)) (q (w 0x25c614a89709353 0xb724d5c60905c1 0x26be1ad89ad83b6 0x1624d8c3630319) (w 0x44c3f8405983b6 0x38407188589367 0x8bc10e40e3931a 0x26d63b686be931b))) (q (q (w 0x1b1245dc8bb0021 0x26e638489b78e42 0x26ee14a84790566 0x26f6396874f0e0d) (w 0x270629489bf88f2 0xb724e1c32f0579 0xd9c10e49c583aa 0x1c263908708938f)) (q (w 0x1d6a4e4c5fd0c2d 0x13d424c49cb92ee 0x273e3ba8732939b 0x17e417149d18e4e) (w 0x16642e749d38bd6 0x275e30482e293ab 0x83a4ecc5e308f1 0x17f430c46b38d66)))) (q (q (q (w 0x277627d850e93b7 0x277e177825f06ed 0xe2a4f0c4d70f49 0xa0c2eb49e3851a) (w 0x13ec4d849e58b42 0xb3c33d86ca9363 0x279e4c882950d7e 0xb8a3fdc7fb0021)) (q (w 0xa7c4e149e98c1e 0x49408d80109387 0xe324f5c8c31106 0x1b043b749ed8652) (w 0x27be3ae876e8d83 0x55a4f8c3470599 0x18cc2fd49f381be 0x27d62f182b08c67))) (q (q (w 0x19ba4fbc6290ca1 0xc35789f98eae 0xc6c196821c93f7 0xc4fc86f893fb) (w 0x262c15f49f987e6 0x27fe14a82ae9317 0x1bba500c29f057d 0xb32501c7030eda)) (q (w 0xcc410e4a05852a 0x19e433b4331863a 0x11cc2ef85248cef 0x19e633d87030e52) (w 0xaf41b282350439 0x1ca614f891d057e 0x1b3c503c7210e25 0x267606d899c9413)))))) (q (q (q (q (q (w 0x2812505c2a50439 0x18ac2fd4a0d868e 0x28462ff8616941f 0x2222509c353070d) (w 0xe2250ac88f074e 0x11642424a1785f2 0x10bc2d184049433 0x168e1cd85d50b9e)) (q (w 0x286e2ea82330b99 0x122a50ec4a50c29 0x286c2d34a1f9412 0x18c410e4a218b9a) (w 0x289650482d09447 0x1a4a379c7210de5 0xc941aa46938cfa 0x11ca513c38d0716))) (q (q (w 0x3143e84a29874e 0x26064c0876e9457 0x19be338866f0005 0xe12338c68d028d) (w 0x11da516c25f04ae 0x1732517c2b30bc6 0x10542d34a318886 0x62a519c5cf0baa)) (q (w 0x11a43194a3582ce 0x215c1d3885c946f 0x21dc1d388709473 0x78450582e09477) (w 0x28fe14f82ba947b 0x1b42520c2f50bf5 0x76410e46d18cfa 0x291606589909487)))) (q (q (q (w 0xe0a33ec67d0d8d 0x27ec10746c78516 0x291e0e08a3e93f7 0xb32357c6af041d) (w 0x1be41f94a498bc2 0x292e189821c8df3 0x293619583190439 0x262a527c8950faa)) (q (w 0x262e2c685f305e2 0x1a32528c05b028d 0x1bba35fc6bf0eda 0xbc15e4a53924e) (w 0x295e013807894ab 0xaca52cc2350579 0xd3449e4a5b8196 0x1d3c3784a5d8206))) (q (q (w 0x28aa52fc68f0de3 0x280c23c4a2b8196 0x298e031878694c3 0x1a32532c5a50a61) (w 0x19a40014a6792ee 0x1c0c23b46698cd6 0x24c435e466b8cf6 0x25144a484888cf7)) (q (w 0x1222534c4590216 0xd743294a25944a 0x288e2c68a2294d7 0x29b623b8a670281) (w 0x296a537ca6708ed 0x20d2538c1a1034a 0xd141694a7383ba 0x29de314865294eb))))) (q (q (q (q (w 0x1fd253cc33d05a5 0xe841f34a7b820a 0x29fe1dc853294fb 0xb42540c5e30911) (w 0xac2340c6810d92 0x512364c691136e 0xa2405149b794be 0x2a0e07c818c94bf)) (q (w 0x119c542c2a70bf5 0x2a260b280b2950f 0x21aa545c3690cb5 0x1dd43764a7394e6) (w 0x2a3602d83ea8ddb 0x126a547c0b508ed 0x18c45454a9188c6 0x2a4e18687d49517))) (q (q (w 0x2a5616a8a090911 0xcda525c31f1495 0x2c42374a97846a 0xcd4109833a88df) (w 0xcee259861c866b 0x29a254cc96f0561 0x1c9a54dc0c50336 0x44c54a4a9d8eea)) (q (w 0x10542e74a9f869a 0x98404e44158baa 0x15142ec864c9543 0x22dc23785fa9547) (w 0x11be2c684030b16 0x2a961e284e70915 0x2a9e24485df0a89 0xe2c1c382791495)))) (q (q (q (w 0x2aae06287d29553 0x2492556c0c512a5 0x2abe1c3838d050a 0xaea4cbc4a7132d) (w 0x8cc32085f3045e 0x2ace533813e9563 0x185a55ac4ad0c31 0x2ae62ff8ab78ada)) (q (w 0x2aee108821306e9 0x17fc2b485170aad 0x2af62e0821c8ad3 0x2afe1c58231070d) (w 0x11e2501ca0307d9 0x2b060c780c51566 0x28fa4f7c9ef0e55 0x127252ac29f14aa))) (q (q (w 0x4bc45d4ac388d6 0xe3411782c2958b 0xd742798654958f 0x139c48c4ac98c1e) (w 0x2b364b284769597 0x24445254acf9242 0xc9410e4ad18646 0x13ec32a4315862a)) (q (w 0x5dc264816c95a7 0x29be537813e95ab 0x1fda56bca1508f1 0x25fe07c810512fe) (w 0x84c15081c70575 0x2b6e3b6873495b3 0x2b7602a805705c5 0x152256fca5307d1))))))) (q (q (q (q (q (q (w 0x24cc1f44ae18bbe 0x2b8e02481549267 0xf144a989650911 0x9c15f4ae588b2) (w 0xe2a573c0e502ae 0x1ce42a44ae984f6 0x1c4e38985e10e42 0xe2c1c683590629)) (q (w 0x87418a8a1295d7 0x284e575828704f6 0x1c4e24487131529 0x11ec4c0c9810c79) (w 0x1cae3ae872a95db 0x5ca577c9bd0a49 0x163c320415f82be 0xe34143835495e3))) (q (q (w 0x1d3c39b4af3870e 0x2b6e56d87028e6f 0x143a57ac4490a1d 0x13c42874af789ea) (w 0x4940f44af98892 0x2bee16f82e104ae 0x203257ec96508e5 0x2bfe478891b09ce)) (q (w 0x72c580c0f905c5 0x1cb63a7872c9607 0x2c160aa802502a1 0x2a5a583c56d0c39) (w 0x2a5e15f82bd05de 0xd54584c2570715 0xd52585c31f1496 0x2c361c3838d050a)))) (q (q (q (w 0xd5413c809104d5 0x2c3418f8a4b1616 0x17cc578852a9617 0x2bc616182bd0352) (w 0xd4c1ac82870439 0xb7a587c387071a 0x2b842444b119612 0x2c4e498875895c3)) (q (w 0xbda58ac3530439 0xd7416f4b1782ce 0x128c5484b198c12 0x9401382c29523) (w 0x2c764e584769637 0x55258fc5990c81 0x19744714b218952 0x14a454e870c9647))) (q (q (w 0x144c1e283a70912 0x263612c898c8e1b 0x263254ec04b0aad 0xe3415e82c30542) (w 0x2c9e074847e964b 0xaea594c3770705 0x17dc15f4b2b8bee 0xe2c12e8652965b)) (q (w 0x19dc0014b2f924a 0x2cc627584988cef 0xe1a599c4f30931 0x292a59ac2f9067a) (w 0x19744414b3784f6 0x2c461ac8b109673 0x292a59dc1e505c5 0x2cf61c6838b06b2))))) (q (q (q (q (w 0x63259fc3c50e25 0xbbc1ba4b418122 0x12140be817286eb 0x1db43ae870f0d2e) (w 0x271a34bc7030e0a 0x85c19b470386da 0x1d760e182be8e0b 0x121a4e3c5a90ca5)) (q (w 0x2d0e22c83a715fa 0x194c5a2c26305bd 0x2d1e304862906da 0xa7c48e825f05c5) (w 0x2d2e22485d49693 0x179c3168b490439 0x2d3e2898546969b 0xdd25a8c60d1239))) (q (q (w 0xafa1bac91d1692 0x13cc4aa4a5994b2 0x1c002813a92ab 0x298653083e896a7) (w 0x632371c6e50dc5 0x2d561b582dd04c2 0x24725abc25705b9 0x11540534b598e06)) (q (w 0x2d76289854896b7 0x14342e94b5f878a 0x2d24394837496c3 0x2d62394c29f057a) (w 0x182448e4b598c12 0x2d1c4fe4b6386ba 0x288c3294b65853e 0x2da60628ae496cf)))) (q (q (q (w 0xe2a559cab308f9 0x1bb41f44b6b86aa 0x1407946ed8e66 0x14c16f47338016) (w 0x2dbe12e8a2296db 0x2dc619383170439 0xce25b9c0cf08ed 0x29da5bac211042e)) (q (w 0x15425bbcb7104ba 0x2d5c1c54b798a2e 0x11645674b5786b2 0x2dee014847e959f) (w 0x2df62f580e702ae 0xb725bfc3c50909 0x1b9434e4b8186b6 0x19542dd8a228d3b))) (q (q (w 0xcf432a4b838cb2 0x2e162ee861f059e 0x2e1e14f812112e9 0x16cc545896b1705) (w 0x44c440496b8c0a 0x2cdc5874b89901a 0xa1c1c64b37967a 0x17bc29a4b3d863e)) (q (w 0x8741b486549717 0x161c3204b8d9446 0xe1c15e8b250be6 0x179c32c4b258646) (w 0x44c43c46578cae 0xe9c47e4659900a 0xa8c09d4b8f91a6 0x8dc0e34b91853e)))))) (q (q (q (q (q (w 0x10fc4a04b938056 0x2a860278aa09283 0x170a31ac58d0c69 0xe6c1eb45c38b12) (w 0xf6e1cd83da87af 0xf6228cc39f0a31 0xe641dd43d98736 0xef61cc83bc8777)) (q (w 0x169a1eec39b07b9 0x180c48e45a78b0e 0x28763008a1c972b 0x165a5cbc6030c2d) (w 0x15fc2ca45978afe 0x7460d181d08b2b 0xeca0e9c1a303a5 0xe4c1e743b38722))) (q (q (w 0x6be0d081ae879f 0x16ba2d8c5810b61 0x160c28a45af8b02 0x6c60d081b08a2b) (w 0x2d7a4d7c131135d 0x4145524b5f8ac2 0x2e660898a74954b 0x28f2558c32d1561)) (q (w 0x8542d14a3d8c1a 0x168e085897e842b 0xa49fc1a1127d 0x19b400146758cea) (w 0xe33980028cdb 0x83a021c67f0085 0x1ac410746738d5a 0x95635b8254841f)))) (q (q (q (w 0xfca176c6d305d9 0x1bdc1f9467f8dea 0x1ac637d83f28d5b 0xfca35bc6fd07e5) (w 0x1c9428a43f38dfe 0x145639185148da7 0x179237ac7530bc9 0x1dd402145e58eaa)) (q (w 0x1bd63b686f48087 0x1a4212ac74f04a9 0x1c8434d46918e42 0x1a6637286988d37) (w 0x1a92176c6e505d9 0x1d943a146a58eca 0x19ce3b286728dcb 0x1cfa33fc7650cfd))) (q (q (w 0x1d9c33646f78ece 0x1ab63b386ac8cdb 0xa350c7570d41 0x1d2410740038e92) (w 0x1ac63a486b0841f 0x19d237dc71d0e35 0x1c7435b46758e3a 0x1aae36d86aa8d6f)) (q (w 0x4236dc8b70021 0xe7400843fb87f6 0xe661cc8010873b 0x4237ec81b0021) (w 0xe3c00846ff916a 0xe6e1cd8010871f 0x421cfc39f0021 0x100400843f787ee))))) (q (q (q (q (w 0x1c6e41c80108803 0x4238ec8ab0021 0x228c0084721913e 0x1c9644380108e47) (w 0x4239fc8bf0021 0x229c00847439186 0x1d3e43780108e93 0x423a9c8af0021)) (q (w 0x215400847558f6a 0x1d963c880108eaf 0x1012008c7d90021 0x24202400f801e) (w 0x3600684048013 0x1452202c1a70da5 0x28f416e4515834e 0x1d9e1c08b768da7))) (q (q (w 0x1faa386c5610e19 0x71a3b6c3010606 0x1dd615f8a59004e 0x24006800f1175) (w 0x46c45d4791921a 0x44c16747b5824a 0x18342ab47d9868a 0xb3a41cc1dd1037)) (q (w 0x167419b48558da2 0xb0c15f85310542 0x21be2ba81bb165a 0xc345b9869715c9) (w 0x1a5e1e28459019e 0x221e2cd844f0b99 0x227e27684f70019 0xaf2451c34d12a1)))) (q (q (q (w 0x17cc3188a59066e 0x22ae4d482b0914f 0x22be0dd82a3057d 0x217a45ac7031355) (w 0x173a45bc857078a 0x230e2b788bf8b66 0x27dc32a826706e5 0xf1c337497f8c52)) (q (w 0x28f6243848b08c2 0x2dde47f83a711a9 0xa7c5cdc1b9057d 0x23542b288fe973b) (w 0x200c2b287fc973f 0x2e8e330891a9743 0x76c1ce4ba58cc6 0x159442e4ba793a6))) (q (q (w 0x15944694ba990ae 0xd9c4c64bab91fa 0x250c101820105be 0x77430485b30ade) (w 0x16cc2b78942975b 0xa5454c8950975f 0x288a5d9c3451763 0x194c2a9859d03b2)) (q (w 0x145c30285b31186 0x8c45b74bb58aea 0xe1c32a865716df 0x14141b1838b176f) (w 0xd841c54bb98c0e 0x2c523b3cb710ece 0xe341c38279050a 0x2ef61ac838a9777)))))))) (q (q (q (q (q (q (q (w 0x2efe5dd8b7104f2 0xaea3b3c767070d 0x2b641508bc1805e 0x2ac412c821d15b3) (w 0x2f0e592838d070e 0x27e622e845b13f1 0x11f25e2c0c508f9 0x2f260a38bc794ce)) (q (w 0x26d44bb89d90561 0x180425286189797 0x2f3e3148654979b 0xaf25e1c3231785) (w 0x87256cc2a115b2 0x19ba13cc28504f2 0xa8458b428581fa 0x27ee14d89fa97a3))) (q (q (w 0xa8c235812d0165 0xb3a059c0db02ca 0x2f4e07e812d853a 0x11f25eac607179d) (w 0xd8c3fa4bd78042 0xd744074bd99106 0x5025eccbd906b6 0xb3a07dc0bb01f6)) (q (w 0x24d423b8bdb8bc6 0x504346868b12ee 0xc3434bdd8206 0x2f7e05b86748d0f) (w 0x24006800f0e49 0x24006874297c3 0xd8c1c44be3922a 0x2f9e1ad838297cb)))) (q (q (q (w 0xb3a142c1070509 0x83c36c4be98206 0xe225f5c2e906a2 0x4dc5624bed867a) (w 0xe541c88472958b 0x2fc62d0898697df 0x15fc33f873d0b2d 0x1cf614f82bc8b2f)) (q (w 0x27da5f9c36f179d 0xc7c5c14bf58b66 0x1cfa5fbc35d070a 0x19e25fcc137025e) (w 0x34a5fdc591075a 0xfc2a440d38d0e 0x11f41d689f8807f 0x1512343cbef08ee))) (q (q (w 0xc843f54bfd885a 0xc8c39e4bff8646 0xfe01e803e9803 0x514601c6930ec5) (w 0x16cc2ea4c058c26 0x30262898524980f 0xfa605c5b30cad 0x16840e34c0d8a26)) (q (w 0x304606287e0981f 0x24007800d0e39 0x3056077873e9827 0x2f8260bc6f30ec1) (w 0x102c33c4be1912a 0x160c292440b8812 0x16e44fb4c198afe 0x30761968bf09837))))) (q (q (q (q (w 0x307e049844d0145 0x30865c182870711 0x1d042ca4c2386c6 0x7842a947418d6e) (w 0x2edc5fb4c258b6e 0x1d225dbc60906ba 0x23b40078009001a 0x309e1ac838497ef)) (q (w 0x18a460e87030ca9 0x30ae22d84729853 0xfb2616c9251705 0x2d9a617c68f0de2) (w 0x2d9e143827b124a 0x1cf2618c3ab07d1 0xe0a619c32101da 0x105c1de4c358522))) (q (q (w 0x1c06e8c3788fe 0x30ee31686409873 0x2f544fb82671719 0x29540e34c3d983a) (w 0x16843204c3f947e 0x30fa620c21d13fa 0xdd65ca83751576 0x154255dc5ef0aa5)) (q (w 0x1cea621c6510bde 0xdc45c14c458da2 0x31261958a4d188f 0x24de0a2893705a5) (w 0x2f8e48a800f17c5 0x3062625c103126d 0xd146254c4d924e 0x313e09a89749897)))) (q (q (q (w 0x2c2c55482671495 0x9ec10e4b0b961a 0x194448a4c51850e 0x195a629c5890b1a) (w 0xefc2504c558b82 0x17d42ab4c5781f2 0x2c2c3c94c598942 0xe32585c8cf0ffa)) (q (w 0x2e4c0bb4c5b8522 0x162c28c4c5d8582 0x2f065e082bc8a33 0xe7262fc5a9169d) (w 0xa7c6274c6188d6 0x8741b48652989f 0x318e144827d1446 0x28a632c5b91441))) (q (q (w 0x194a633c27d0122 0x30fa634c5bb06e2 0x293415e4c6b96ca 0x8e451f4c6d81da) (w 0x18a45b28c6b0c82 0x318e63185d498d7 0x2002637c5fd0c29 0x303c15d4c718206)) (q (w 0x179c2f686411782 0x31ce0628476981f 0x14925fec3c317f9 0x22821d2c3a50b22) (w 0x9dc10e4c7597de 0x31de2e88a8b0506 0x31e60818345059d 0x11ca63bc5b318ed)))))) (q (q (q (q (q (w 0x7fa397c72f0e12 0x73c1684c7b83d6 0x1abc33a828518fb 0x10942a242858d66) (w 0x15bc63b44298852 0x31fe1df83e498ef 0xb7a640c7450b61 0x28a641c1d506da)) (q (w 0xb7a642c0a50046 0x13f424b4c8783aa 0x322e11481ae9913 0x11f253ac10314e9) (w 0xf6a646c3b10192 0x12541ec4c8f886e 0x18d224ac055086a 0x12ac30c463585ea))) (q (q (w 0x15cc42044ab8c02 0x166417a86409923 0x964558821d1927 0x32564238323071a) (w 0x2b1e492831f158d 0x314264bc60914ed 0x198c4254c99862e 0x32762d385d29937)) (q (w 0x266a64fc65f1099 0x2c03b4ca18966 0x2c140a8815501ee 0xd7430487669947) (w 0x2dc46288bbc994b 0xe1a653cb0f062e 0x211c1918bc3192a 0x327e4ed8c9e992b)))) (q (q (q (w 0x2cea654c77502ad 0x12cc30c4b3b8c1a 0x17642ef8aec9957 0x32b62ed863c95db) (w 0x18f429285db137d 0x4a40a849bf95da 0x32c621783d8995f 0x173c1c5859d1249)) (q (w 0x18142d98b669967 0x32de25989da996b 0x1f3a65cc65d1095 0x265c41f4cbb8642) (w 0x32fe2c8863c997b 0xf6a660c3a707d1 0x126c24e84f10096 0x2a760248a9c9987))) (q (q (w 0x32ca662c59b0bad 0x19f415a4cb38b66 0x17ac30c4cc78352 0x332e094849a9993) (w 0x1272666c06d02ad 0xc52667c12913a6 0xe1a597c325165e 0x2482668cb3d124a)) (q (w 0x158c4214cd38226 0x14b40e34cd59076 0x11c0ab4cd78066 0x2cb42994cd982a2) (w 0x33764a0865a99b7 0x19520e3ca59038d 0x17cc66e4cdf89ba 0x16740e0853099bb))))) (q (q (q (q (w 0x338e498892099c3 0x14c2672c5991081 0x15cc30b4ce78a2e 0x2d161338b4499d3) (w 0x1c6a675c4630939 0x72c5af4ced81b6 0x180c5b68b9499df 0xe9c5e24b6d853e)) (q (w 0x2f161e2848a972b 0x165a678c05303d1 0x25b42a245978452 0x1a8437c4cf38916) (w 0x33d64b685488df3 0xe1c32b825d0629 0x288a67bca2706c6 0x1c0c32b8655168a))) (q (q (w 0x335e52c8cd699f3 0x158467dc3a71381 0x5640b94cfd8a26 0x24c44e78aa682b3) (w 0x33fe671868a954f 0x340651f83531319 0x2962681caef08f1 0xcac5234d05816a)) (q (w 0x341e55c8842948f 0x33aa684c0eb0eb9 0x3ac6764ceb826e 0x2f4c0e689fa99db) (w 0xb324fdc2d3059e 0x1222685c1a3034a 0x18c3c74d0d8216 0xe4c221845507ce)))) (q (q (q (w 0x309c58a478f8722 0x24d43ac4b15870a 0x2f1e5e38140984f 0x185a687c0c30281) (w 0x15e441b4d118aba 0x343268ac6171a27 0xac268bc3950726 0x16ec32b4d199372)) (q (w 0x195c134818c9a37 0x347e0c78bdc9a3b 0x24c4690c7590c25 0x34962b2889c9a47) (w 0x15942924d279152 0xe442c785991152 0x25644524d29872e 0x255a695c3930952))) (q (q (w 0xb0a4abc3950726 0x16cc3284d2d8376 0x198c45e4d2f8c0a 0x34a43028c769a63) (w 0x230445e8837115a 0x1fe433086630ac6 0x1cb43ad8d2b0c26 0x1c0438389771262)) (q (w 0x1434450889d17de 0x31de45984af0a12 0x230c29881ed0aa5 0x22b428b86050b66) (w 0x15942b188a9106e 0x1d6c69486130aba 0x2fbc38389770e5a 0x16e427b86569a57))))))) (q (q (q (q (q (q (w 0x2284695889c9a67 0x198c46088bd099e 0x25945f74d2b8cc2 0x241c7495792ae) (w 0x104c2248d35801e 0x33c1584d379166 0x305e60b86129a73 0x269a69dc28d13d9)) (q (w 0x13ec32b4d3d851a 0x16e428386569a7f 0x349669286129a83 0x350e31483270c81) (w 0x350a6a2c3db0941 0x1a840d84d438b4a 0x1e3e3c7889c9a8f 0x1f5a42ac8550e29))) (q (q (w 0x187c3a84d4989ae 0x31a26a5c397072a 0x353e2fe8d4d8c52 0x42c0cd80c5178d) (w 0x354e225850e9aa3 0x502398c67d0e61 0x10d424e49499292 0x12cc0a84d558936)) (q (w 0x25264a484889aaf 0xac26acc0cb14d1 0x2fa26adc7510d7a 0x1cc0a74d5d852a) (w 0x35862ff86149abf 0x80a6b1c41708fd 0x1bc41f44d65851e 0x35a6689861c9acf)))) (q (q (q (w 0xcea6b5c33d0715 0x25dc63a4d6d9a26 0x35c61a68d5c9adf 0x126a6b9c4ad0c39) (w 0x12626bac49700aa 0x180430b4d7787a6 0x14c2689cd131af3 0xeec2994d7b8b32)) (q (w 0x34562ff8d149afb 0xe441ca80cb08f1 0x6ec38688a89aff 0x185c2f682bf0352) (w 0xe5423c80b50af2 0x214c41b810b0722 0x345c38789771afe 0x12cc3d984ad1142))) (q (q (w 0x15cc30e4d17913a 0x22b468b8d689aff 0x35a603181449a2f 0x344c68a8d171149) (w 0xa541584d1390da 0x345e03582029a2b 0xac21e9c3d30941 0x1ac0a74d81861a)) (q (w 0x30f63038c3c9b07 0x36162f385f11ae9 0x36026c3c2950de9 0x19744604d81852a) (w 0x362e2688c749b13 0x12d26c6c4c302d9 0x133c45e4d8f89a2 0xa342eb4d918cc6))))) (q (q (q (q (w 0x184c2ae88371a52 0x1cb43ad8d298f1e 0x227438389770de2 0x1bc43ac8d289b27) (w 0x1c3c3888931124e 0x31d425188a51a1a 0x21b41ca83931b26 0x34a66958885113a)) (q (w 0x22b46c9c28d180d 0x184c2ae8563106e 0x24c437887590f1e 0x197468688c10e22) (w 0xe541c984a3114a 0x364c4604d95913a 0x158c32e8837115a 0x1d6c3c786130aba))) (q (q (w 0x31d438389770de2 0x21b469488bd1b2a 0x1e3e6958885113a 0x93a694cd6f0eb5) (w 0x99c5b84d2b8646 0xa342e7838d0716 0x159445488370b32 0x227445986130aba)) (q (w 0x32ca6b7c4af1a52 0x22b41468d891166 0x15942b188a9106e 0x35bc45e86130aba) (w 0x22b6257889d1a52 0x1ecc4568c771109 0x34da3c7c86d0f1e 0x15d441b48ad801a)))) (q (q (q (w 0x80413b81ea98ef 0x364463a4cb3840a 0x34d263ac75b12ee 0x107421d8d35801a) (w 0x12f445985d70baa 0x7f412f838a9a6f 0x93c5258d6f84ee 0x31dc45988370376)) (q (w 0x22cc4fe8d309b23 0x36562cc8c3a9b27 0x8746c98663117a 0x364e459828304ee) (w 0x22b269bcd370a1d 0x34c2456c4491166 0x104c4564d31898e 0x1e3c6c98d36915b))) (q (q (w 0x221469888ad18ee 0x3492698c8371b22 0x362445e4c7598ea 0x2cf41c58323124a) (w 0x20dc459828d049e 0x34c44548c75110a 0x1fe4089848c98eb 0xe4c57c84f9114a)) (q (w 0x34d2246c4dd072a 0x123428747f99166 0x174a246c8ad0ff2 0x49c6bb4d2584b2) (w 0x34d628b85329a63 0x22742b28b1f1151 0x35260678d489a6f 0x1d6c3098d4b1a6d)))))) (q (q (q (q (q (w 0x352423c870112ee 0x214c14a8391072a 0x34de4368c751142 0xe546a5cd1908f1) (w 0xbe46a48d778722 0x214c43682951a6e 0x123269bc8a118ea 0x362c26487011262)) (q (w 0x123606787d709aa 0x35dc380863b0ea1 0x34dc45e848d08f2 0x1e3c1cb8391072a) (w 0x31d4429886d052a 0x19ec158448d9142 0x230427b850e8faf 0x22b445e87f90cba))) (q (q (w 0x1e3c26784c5099a 0xd1c167448d891a 0x21b62348d748f1f 0x186a63ac5790c39) (w 0x344c45c461b8ae2 0xc0c157448d891a 0x114c04280a69a27 0x34de533814288a7)) (q (w 0x8126a4c5790c2d 0x10cc2e74d778352 0x16f42e74d898bae 0x36462dc85cc9b17) (w 0xe3a6c9c5b90ba9 0x125a6cbc06b00e2 0x11a424d4d9987b6 0x367615382e29b37)))) (q (q (q (w 0x11ac17181dd1985 0x4a43078d97054e 0xa9457d4cc3891a 0xe2c65a8c51051a) (w 0x1974460860906ba 0x12344598ca7117a 0x22b46c887f895f7 0x22f42cc84d3098e)) (q (w 0x221433086631182 0x180c30a48ad95f6 0x31dc24688ad1172 0x184c5898488915b) (w 0x33a2589c3950726 0x329c4424c778c06 0x22cc32e8661117a 0x16e43fc4d97891a))) (q (q (w 0x142426984c70ca2 0x221433188bd0c52 0x2304246860915f6 0x9342d847f99b2e) (w 0x25d42f9865495f7 0x1fe44564d9786de 0x22e463b848c8ff3 0x22e469387f98ff2)) (q (w 0x17e417048ad9ada 0x20dc66181549a4f 0xfa2661c48d0252 0xe4c02d889d182e) (w 0x22b46b688b90722 0x3e45894d9f82aa 0x22b466188a51b3e 0x34a2452cd6d1172))))) (q (q (q (q (w 0x159430988a5095e 0x22a46b688b9113a 0x77417147f98ff2 0x229607482be913b) (w 0x54e014803102a5 0x183c024804b199d 0x22b63018ab49153 0xafa589c5f705c5)) (q (w 0x1942661c1bb01ae 0x13dc60d4ccf89e6 0x34a60e5854c9837 0x35b6304836f05cd) (w 0x25126cfc1bb1401 0x11246324da18196 0x32642e74c6587ea 0xb4264cc599163e))) (q (q (w 0x3c3914da3929a 0x369646f800d0012 0x29345e8c36917a1 0xa2413e821d1446) (w 0x35c072872284fb 0x126c1ea8c609b4f 0xaea630c60b0932 0x263a6d4c1bb0542)) (q (w 0x9dc101498f84ea 0x183416f4dab83b2 0x36be30285509b5b 0x154c2aa860b07b1) (w 0x16cc30285589b63 0x71601981c49b67 0x7426dac32f0fa9 0x36de2a28549049a)))) (q (q (q (w 0x19da6dcc5171071 0x1d526ddc0bf01a2 0x1f0c004800d001e 0x5ae179816a9b7b) (w 0xb3a64bc703192d 0x24d40858dbf929a 0x63c6874dc19262 0xac01181fa9b87)) (q (w 0xbc01281fa8047 0x181c2348c888057 0x5ae0b581889913 0x12626e2c0e514b1) (w 0x36e26e3c1290952 0x351c3574db98ad6 0x2cbc2f98b109a8f 0x18241ae8387062a))) (q (q (w 0xb440208488965f 0x1d8c3ac86d11262 0x11646864dc9822a 0x1b3c3d4881f140e) (w 0x27c41e284b3095a 0x17f42ff882f104a 0x344a6e5c1a50346 0x2482689c1a1034a)) (q (w 0x254408986cf140e 0x373e60186129b9b 0x11643864dd18282 0x2d7c4b6848a8e1b) (w 0x8c40fd4dd3878a 0x375e3018d489bab 0xd646434dd99022 0x34166828476990f))))))))) (q (q (q (q (q (q (q (q (w 0x69c0d183c50a91 0x3776094849c9bb7 0x377e452852d164d 0x11fc67580ef0df9) (w 0x2e6a675c60f1872 0x4dc4cc4de181de 0x378e32e882a9333 0x20aa6e3c4f31b8d)) (q (w 0xe9c2944de58cc6 0x37a60d381a11bcf 0x15746ec86131055 0x118c2518cea9bd7) (w 0xe8440f8821077e 0x14a46f48b5f0a92 0x15bc411881d104a 0x69c0d081a30aea))) (q (q (w 0x273c3ad89270aba 0x33ae4088deb0eb2 0x20ba6f5c0e51739 0x46c37e4ded8cc2) (w 0x198440b4def824a 0x80415c8d011be3 0x76c03582dd0406 0x20a406b80e50dfa)) (q (w 0x20bc6758dd91056 0x30044164df38c12 0x37cc330865d102e 0x18244178dd91056) (w 0x37bc0728b9a9be7 0x205a5cdc29f1be6 0x37ac6f74df38cc6 0x292c6f9882c9bdf)))) (q (q (q (w 0x8741a987289be7 0x20a450081b316b2 0x2e6c6f7891d1692 0x35c07286fc9beb) (w 0xb8c0ed8df51bef 0x2e6e14f8b9b1bde 0x6ec10e85191481 0xaea520c8290366)) (q (w 0x20ba6f7c29f05de 0x300c0a34df58cba 0xaec1968df29807 0x2b45208def043a) (w 0x77448e8b491052 0x3764415829f05c6 0x8741188bc09483 0x6e401282051bde))) (q (q (w 0x24740ed8a410dfa 0xa7c41482e31692 0x941004a4199d6 0x37b440b4def8372) (w 0xae40d98d010e06 0x1bf402382010406 0x20ac41482d91bde 0x37b60548ceb1bb2)) (q (w 0x16646f9c6631059 0x37442af88230a6e 0xa3440b4df98336 0x1f341028df91bf7) (w 0x6e401880eb004a 0x14c0ee86fd104a 0x3e40548ded05be 0x3764415829f1482))))) (q (q (q (q (w 0x2d45cd87a919d6 0x80c3308dfa9483 0xb6c6f786fd008e 0x18244178ceb0152) (w 0xb6e6ec882b1482 0xae40d9828d1629 0xd644e24b159052 0x2c5415d8a4b1737)) (q (w 0x37c416d829f1052 0x20ac5208609105e 0x159440e42db9bb2 0x20a44fe8df29483) (w 0xa7c15e8dd91056 0x20bc3048c8305b6 0x3764415829f0cc2 0x20a452582bc962b))) (q (q (w 0x2c5440b82db053e 0x75458c8df49907 0x205c600882d1906 0x20ac14f82db162a) (w 0x29216dc8111bb2 0x2c3c40b4b1588aa 0x552600c8290cc6 0x324c56c48a99152)) (q (w 0x49c0aa821d00d6 0xe1c6fb8ab104b2 0x20a41918b25071a 0x320e2cf89869563) (w 0x339a649c4ab1055 0x208c41281bb0b32 0x33ae2ae85650ac6 0x37b64088dd9903a)))) (q (q (q (w 0x37c630384f3179d 0x27c4685882f067a 0x34826f9c1a50346 0x37b46f98df5926a) (w 0xb6c40a8ab1102e 0x376c40e4ab19926 0x37a440f4c938aba 0x15cc2678823103a)) (q (w 0x324c39a89270aba 0x186430e85ff104a 0x552558cab11042 0x309c1684c9381f2) (w 0x37e60d281a30c26 0x324c0358df702a1 0x37e440a4c9381f2 0x324c558882b05b6))) (q (q (w 0x34ac40b4c939022 0x2ac46ec882a9bef 0x1bf2558c8111926 0x1bf6004800d001e) (w 0x20bc412860515a5 0x27c430f8ddb067a 0x1b4437a89cf1a16 0x1d8c3ad87590fde)) (q (w 0x68c6fc86130226 0x37dc22c81a7034a 0xb6c40a881119d6 0x207c40e84b31056) (w 0x2ac42548821095e 0xb4408588208fdf 0x2ac60d281a31be6 0x24d43ac8ded0c25)))))) (q (q (q (q (q (w 0x20543f787a91562 0x93c4084ab185b6 0x2ac440b83231927 0xcf41e28a949563) (w 0x207c1c3881d08b2 0x208441284ad0216 0x185c30085ff0c3a 0x20540d281a30646)) (q (w 0x20ac3f787a905b6 0x372c40e4ceb9562 0x265c30e86171042 0xb6c40a8ceb102e) (w 0xb42675cab11056 0x133c40f4dcb8216 0x1ce45038d0d08b2 0x20944108b5f078a))) (q (q (w 0x15c44cb881d1046 0x20ac67588110aee 0x68c3f787a91562 0x35ea3f7c2db102a) (w 0x181453b4ab18376 0x10641dd4ceb8b66 0x37b62bc88109bb3 0x185a6f9c4a713b5)) (q (w 0x37e63008df79bda 0x116437a870f1a19 0x12b4417881f0c42 0x185c30e87a90bfa) (w 0x20540d381a50676 0xf143f7882d05b6 0x208455c8825103a 0x1bd216dcded1bf2)))) (q (q (q (w 0x37e60d381a508b2 0x16a42d9854d1049 0x37f630286549bf7 0x1fbc41682db1bc9) (w 0x15542178db09bff 0x38061898da89b63 0x2ba2701c199028d 0x334459e8a4b124a)) (q (w 0x20a432e882f15d3 0xb6c41587ef105a 0x278a16dcdff102e 0x10dc1ec47ef86ba) (w 0x4946c14cd18aa6 0xbe464988169b07 0x26d40d08d13055e 0x324e0d282db1026))) (q (q (w 0x344e16d8d131025 0x37da668ccd11071 0x20746ed88250bfe 0x37fe31d82ae9bef) (w 0x154c22481df07b1 0x16cc65a85d51b5e 0x198c41788170c0a 0x204441185170cba)) (q (w 0x20742b18565104a 0x38162ae84811052 0x381e649875b0c26 0x20ac64987351bed) (w 0x68c6e54df79c0e 0x2e5c40a4dcb834a 0x20ac64986cb1b96 0x324e6fb855d1c0e))))) (q (q (q (q (w 0x324c3d484b10c39 0x381c4158df70aba 0x27446f44c93903e 0x208c4128b5f13a3) (w 0x68c2b9856d103a 0x37b419d4df78aba 0xf0466f84849bdb 0x181436c83a30d62)) (q (w 0x20bc1a8882508e6 0x187c31086231bb6 0x37e449889cf1a26 0x1d6c3ac867d12ee) (w 0x207470286130ec6 0x342c168833d0226 0x6940d18ded1056 0x209c40c820d040e))) (q (q (w 0xcea103cc9308b2 0x37b4415420d8af2 0x26d46ff8df886a3 0x6840d282070d96) (w 0x81e64982db1026 0x69415782f91801 0x205416d88130342 0x2cbc40b46b1840e)) (q (w 0x2dcc41787cd0cc6 0x1b143a887090c42 0x20a40d286b10d7a 0x116416d8813034e) (w 0xd446498207102a 0x29144b78dca840f 0xd4616d88130342 0x1ac6362870908ed)))) (q (q (q (w 0x81c3d480cb14e2 0xb6c4098c9308b2 0x33c26b87cc840f 0x329a40cc2b30db3) (w 0x1b6423b48279052 0xb6c4098207105a 0x290441146d988b2 0xabc30982f9163e)) (q (w 0xb6c40981a1034a 0x19f43a8875b0c3e 0x1b64385870112ee 0x20b40d381a51056) (w 0x28a236cc459040e 0x27446ed4a41937a 0x15dc4128823103a 0x180c30b855d0ae2))) (q (q (w 0x20624e8c8151022 0xb6c40981a1034a 0x12cc6fb861c9033 0x27441a887a90db2) (w 0x16ec5b843518db2 0x81c267882c8db3 0x35e2103c351103e 0x81c41083518af2)) (q (w 0x1c40ab49d19022 0x1bf641486fc9803 0x274441585651bd1 0x4a416888149927) (w 0x20840d281a301f2 0x206440f4cdf840e 0x10cc2e14819899e 0x542685c5cf0bae))))))) (q (q (q (q (q (q (w 0x35ac4b84d13816a 0x6840d1828d1a26 0x209c40a82db1026 0x26d440c48119022) (w 0x68c50288278d96 0x37ea689c2db1026 0x1af41df8651139e 0x18a440c8b3309e6)) (q (w 0x20543078661105e 0x20840d381a31a26 0x205c4e8882b040e 0x37c44174d139022) (w 0x20ac10388210cc2 0x205c689833d13a2 0x209c66f48119022 0x81c41084a91022))) (q (q (w 0x209e01983ba9023 0x337e2cf844f0bad 0x17542d085bd0439 0x337c37e84490bae) (w 0x20a4330881718a2 0x18ac31689d11056 0x208c2da8c988c57 0x20742b18565104a)) (q (w 0x205c26984c70dfa 0x20a431586130cc2 0x30c15989b50eb6 0x20443d484d70f9a) (w 0x204c0d289d11056 0x2072315c1a105b6 0x20942a6854707c2 0x205c0cd81470b66)))) (q (q (q (w 0x16a44b888151592 0x13cc5e78651067a 0x1af44e781a70346 0x30c15986c50d22) (w 0x20443d484d70f9a 0x68416d8813034a 0x18a410388210c0e 0x143a0d2c62b105e)) (q (w 0x1d6c309462b88aa 0x20ac40c89b50f9b 0x20b40d2855d13a2 0x6944e88de4834b) (w 0x6944e88de29023 0x19442d983da834b 0x1bf43178c8910da 0x1bf62878af9089e))) (q (q (w 0x20bc30384f30952 0x20661038821034a 0x208427986070df9 0xcf44b846fd840e) (w 0x68c5648655102a 0x181c16d88130342 0x20ae103882109e6 0x14c4412855d0a8d)) (q (w 0x195c11a85a90b66 0xa1c0d381a30712 0x181c4148c2d0b3a 0x204440b82071042) (w 0xd744b88814834f 0x20ac2f781a7067a 0x273c3968c931046 0x32c53886bd0d86))))) (q (q (q (q (w 0x207437e84a3103e 0x20840d081a309e6 0x20bc4088817040e 0x204c40c87a9034a) (w 0xbe41c641a185b6 0x6963fc87b28347 0x10120d3c3970a29 0x3a46d34207872e)) (q (w 0xe5e3028ab685b7 0x3032202c55f16b9 0x17f432a45158abe 0x1bf630789988d87) (w 0x229a3d4c56f1b55 0xffc63247b38c52 0x20463048c288ff3 0x1562409c60919f1))) (q (q (w 0x33a22aac5550bd2 0xa8c66145598bfa 0x119e2338c38902b 0x2b0a1bac60306e9) (w 0x3045ef48178152 0x2f2c3ad48198342 0x207e4558612903b 0xe9c410ca0308e5)) (q (w 0xa242eb482388b2 0x26e415b48258b42 0x20a632082f908ee 0x20d2415c4d70fa9) (w 0x14642fd482d8af2 0x229e56d8b5e905f 0x17b45938cd71149 0x12c407486190bd6)))) (q (q (q (w 0x24d44988da29157 0x27464168d729333 0x1c3c4bb8ab115ad 0x22241e284591a1a) (w 0x17fc3008891111a 0x2e5c43586170bd2 0x274444580c5105a 0x20d43d884d70faa)) (q (w 0x14c420b882693a3 0x2ac62cc8a718a5e 0x20b6416833b13a1 0xf1423080ff0911) (w 0xacc398852893a3 0x2b0e3048bf28e63 0x2b9256dccff0281 0x29242a34b5d8216))) (q (q (w 0xef2122c247048a 0xce6b180330a5a 0x144c123c3c50a89 0x292608581428a5b) (w 0x304a5efc6291bf9 0x18242fd4bf391f2 0x134c5f94c0d8c52 0x18aa609cc1b098e)) (q (w 0x742614c4f30952 0x3fc24341d18072 0x2c00280f69873 0x1ab438b84e898cb) (w 0x324e1e284888e2f 0x32665af8c4505a1 0x542661c0e51999 0x2482666c11d01ae)))))) (q (q (q (q (q (w 0x71c4524cd79a46 0x12bc0ab41c781d2 0x33fe0eb81fa99f3 0x18142ad85891579) (w 0x181c27984a0957b 0x368e1b18ad29a27 0x45a6d3c1dd1631 0x45e16782cd007a)) (q (w 0x119e06e88af08cd 0x36ae08284e1090d 0x19dc6e5c6eb079d 0x5140a0803b0192) (w 0x11e26edc1a101f6 0x1ab433680c9075e 0x2f4c02083cf0dd2 0x34346ed817b05a6))) (q (q (w 0x1b4434989771262 0x1d8c3ad875909c2 0x41422c861319ae 0xa5c49543af8342) (w 0x114422580088dd3 0x376e0ca81449257 0x19e43ad4de3820a 0x19a60d086689bcb)) (q (w 0x19b2001c1a10005 0x6844fc466d8342 0x19de0d0867693f3 0x19d2337c1a10cdd) (w 0x68435946758342 0x1ad60d086b48d67 0x19ca357c1a10d5d 0x68410746738342)))) (q (q (q (w 0x28f60d08a3c841f 0x34a343c1a10d0d 0x6845f540d38342 0xa160d0828497d7) (w 0x36ea4fdc1a113f5 0x6846a34dbb8342 0x351e22185d68343 0x37a603581db0405)) (q (w 0x37b62b8857711e9 0x22ea6fbcdd70f5d 0x74a6fcc0d501be 0xb8a6fdc6750d52) (w 0x15ac2a94dfd9286 0xfca6ffc51703ba 0x170c2e84e059b76 0xb8c0ea821c8b87))) (q (q (w 0x381e2f385f30c5a 0x220a704c6750d45 0x382e5cb86170bfa 0x242267dc51319f5) (w 0x2b6a706c5fd0bfe 0x19dc1f94e0f8216 0x384e18a838c9c23 0x178415a851d15d9)) (q (w 0xb442f0854695db 0x1d8c3ac86d1139e 0x1ebc4a887a69c2b 0x385e19e835d06c6) (w 0x11ac307812f0935 0x1b6636c8a769c33 0x386e101802703f9 0x231470ec18f14b9))))) (q (q (q (q (w 0x215c3fe87db11aa 0x30c3ee4e1f90e2 0x388e40f8e218196 0x1492712ca430aa9) (w 0xf6c24c4adf95be 0x7449f4c6198c2 0xe2200ec2af0562 0x81a119c23d0466)) (q (w 0x389e1e283c71b76 0x38a60ca810515b5 0xb7445a81d51415 0x38ae072875c9417) (w 0x3842716c3011a71 0x33405e8e2f8746 0xf0422c895308e6 0x183444e40bd878e))) (q (q (w 0xa5408582ce819b 0x139c0828486913b 0x38ce14688469c63 0x1d6c33e8977145d) (w 0x19744884a2f8ec6 0x14bc41385309c6b 0x209e2c5858707f2 0x314e48a860518a5)) (q (w 0xf626ffc60d1bfd 0x159c2a94e378096 0x38ee09482e29c73 0x38f62c3858d0c81) (w 0x55a71fccd31011 0x51a720c1550152 0x32c0a14e438326 0x391e34981429c8b)))) (q (q (q (w 0x21f2724c97708e5 0x137427d88ed1c7e 0x194c32b86070c12 0x91a71fc5890b1a) (w 0x17f43294e4b8bc2 0xb7c67882e09c9b 0x393e32582d299e3 0x370a728c0e719f1)) (q (w 0x39563628e538d22 0x8644888ad11c79 0x395e07381569c7b 0x266272cc6050ca5) (w 0x19dc6e54e5b8216 0xb442f18d0c9b97 0x14c40e2852e9cbb 0x37e06f814e838b))) (q (q (w 0x1b6a72fc10f090d 0x2b8a36dc0d701ca 0x198448a4ae380a6 0x398e33189109cc3) (w 0x14c2732c4591451 0x86c10c88f91312 0x34324c4c58b0b0e 0x1b440858bdb97b6)) (q (w 0x399e3ac89310ec6 0x38cc44a866118a5 0x39a62b88a1098a7 0x314e4238c53121a) (w 0x211a735c9d30935 0x19844864e6d8ade 0x39c62ff89151cdf 0x15c73685530c0a)))))))) (q (q (q (q (q (q (q (w 0x38cc44a858b0b12 0x39842798c529ce7 0x2432730ce33112a 0x12447368e610c3a) (w 0xffc73983d918a6 0x1624736855487ff 0x15446d78e708923 0x162c2c4849103e2)) (q (w 0xffc4238e33112a 0xffe090815483e3 0x11f2248c12105b9 0xa7c16f42ad855a) (w 0x894115852698a7 0x16343038cce8457 0x209c47c4ccf8b12 0x1d8437983e5074e))) (q (q (w 0x133c30988df119e 0x158c66788ed078a 0x24442e688cf0886 0x16243308663122a) (w 0x240c71988950b0e 0x2724486482783e2 0x2e5c4864911904e 0x28c41f24e61904e)) (q (w 0x218c4c48561074e 0x1c4436886f1113a 0x21f41a38d0d0e2a 0x233c22c83c51cc2) (w 0x129c46f87c311da 0x161c2c484ad0966 0x209c4868e33112a 0x7c44818911122a)))) (q (q (q (w 0x7c6413890d0c3a 0x209e1e6811515c1 0x15d40f8c1f1108d 0x18241b78ad29223) (w 0x244648888469313 0x38cc44a84cf1cc5 0x237c73288ce95c3 0x184c3ad897715c2)) (q (w 0x333c47681f10aba 0x211a488c91111f2 0x24444868ae18af2 0x274c250491183e2) (w 0x2b840f84e61826a 0x2b862f682ba83e3 0x39ba732c575108d 0x2254488891503e2))) (q (q (w 0x198444a41f19c66 0x38ce66788ec9223 0xaba736c05707b5 0xf1454d4e6f8352) (w 0x161c2c485ce9537 0x24c46494e7183e2 0x39d633a86a89ce7 0x32c5e54e779b6e)) (q (w 0x39ee2bc8e709cf3 0x294e2928a5307c9 0x211a73dce7b108d 0x39f60f885871186) (w 0xf140318c1707d5 0x333c22a88ed0f3a 0x39f448188cf0886 0x173c2ae8e7b121a))))) (q (q (q (q (w 0x7c42c385890ba6 0x16343048a6a982f 0x133c71a4a6b8b12 0x39ec48683a711be) (w 0x333c73288f8999f 0x184c3b086f307da 0x173c2ae8c17122a 0x18c73d890d0886)) (q (w 0x174c46784550f3a 0x1f0c0f885870b12 0x14a402d8d768f3b 0x322c29247c387da) (w 0xe9c5e548f98a52 0xe9c6154c178196 0x120c0858db69917 0x19da28ac5130a2a))) (q (q (w 0xf62667c0ff0212 0xe472e4d7780aa 0x19da72ec10b0076 0xd043594e658082) (w 0xd6c1c543418692 0x243471e89109cfb 0x39ec486865d1cf6 0x39ec488890c9cff)) (q (w 0x2c7658e86129223 0x39ec4868e8188b2 0x2a12742c0cf1d07 0x2c140a880f708d6) (w 0x23b4254860f0252 0x16344f687e71d0a 0x39fc43181f10b16 0x162e26788df0f3a)))) (q (q (q (w 0xa5473d881f1219 0x1902476ce7f10c6 0x1f9c06788ed05f2 0x237c2c5887d09ae) (w 0x218c2c3858d099e 0x24344888e351cfe 0x16245b0458b9cf6 0x1b6a2c6c1f10b0e)) (q (w 0x1e740a8815500d6 0x182423781508db7 0x11be267879d053e 0x324c42380f90db5) (w 0x27dc3028903119e 0x2d4237837309f6 0x25dc49884771c7e 0x1164309875b0eb2))) (q (q (w 0x8642c484cf11be 0x39ec48684810436 0x162c48a858d1cc6 0x86644a8e7b121a) (w 0x25dc49880bd0911 0x335c3ad875909c2 0x2434459857d0c26 0x233c46f84591cf6)) (q (w 0x269c4048113095e 0xc843f38a6b10fa 0x2f63ce81f1071a 0x100c1fc80e909b5) (w 0x11c426d421b8f3a 0x173a1fcc40307f2 0x161c2c481c71bbe 0x237c233879d03e2)))))) (q (q (q (q (q (w 0xe34190863707f2 0x110c41041c783e2 0x2d4c05881c687f3 0x33640a8813b1722) (w 0xe3419080bd0436 0x38f45358637134e 0x24543ce81f10432 0x1f9a05ec4810b16)) (q (w 0x254440441c789ae 0x174a10cc33d06c6 0x33c0e3421b88aa 0x398c26788df1d06) (w 0x243405e8863112a 0x37d410c41c79cf6 0x71c535887d0716 0x24340f880bd10c6))) (q (q (w 0x38cc2c589151cf6 0x39c205ec58b122a 0x37a05ec0bd0aba 0x73c41340df80e2) (w 0x45c0018688838f 0x45e01483ba8007 0x7c60e581a903f5 0x2a2210cc3a712e5)) (q (w 0x13ec5614403854e 0x19dc1e6848888df 0xecc615457d999e 0x7a21d9c6e707e6) (w 0xdbc0c6804f04c2 0xeb423945879ada 0x161e27d85868b13 0x16cc2c5c60513ed)))) (q (q (q (w 0x11e41d3883a8b1b 0x184c3ad897708b2 0x1b6e1b786568d13 0xf3a373c5b309f6) (w 0x19dc37583f31916 0x1f3c26b8c9a879f 0x36d2344c689018a 0x13545f046eb8646)) (q (w 0x32ec39e479d8992 0x20d44a980b5018a 0x184c3ad89770d12 0x25dc4a947e79066) (w 0x288c58b821c9013 0x2d3c0e686b3043e 0xe2432b825d0b52 0x2134149829b06c6))) (q (q (w 0x12ec26f87f10ea2 0x16241f986751b56 0x20dc289857d079a 0x343421589cf108a) (w 0x42c49084dd08b2 0x2f7a2c4c0bd1262 0x1814611482186c6 0x1fc432e884d104f)) (q (w 0x10ac1e783c7075e 0x212c26e84591a1a 0x2ec2c4884309ae 0x254c06287cf0192) (w 0x20dc422875b12ee 0x1d64498810b1242 0x135c4258bfb0c26 0x254c06287cf0642))))) (q (q (q (q (w 0x184c3ad89770fce 0xe322c4c689106a 0x135c48746898646 0x137c1f987e50cba) (w 0x1f4c5db87ec8fcf 0x8740b38186908f 0x291c6768257009e 0x1cf41ad8be705ba)) (q (w 0x42c08288330fe2 0x61e05e832101f2 0x1984426846f1935 0x61c41a87f11066) (w 0x1624420810b020a 0x61e74080c50f9e 0xa4c15e832f1935 0x69c1f984bb0ea2))) (q (q (w 0xf141e386750cee 0x211441b84591076 0x20ea0d3c8350856 0x24840d388638746) (w 0x162422c89310912 0x1f3c05d80c9016a 0x1d640c38e81018a 0x1d6c4bb84730c26)) (q (w 0x1fc20d3c4590c26 0x1f9c6d5884d104e 0xf1c421867707e6 0x211441b883b078a) (w 0x10ac26e80bb0192 0x61c49084590912 0xc8430987591262 0x3a0406287cf034e)))) (q (q (q (w 0x69e0e1871a830f 0x11642398863030d 0x61e309875b12ee 0x16263f9897510d1) (w 0x1fcc433846f10d1 0x83c36b47e7909e 0x3c3ab420f8622 0x308c1928b828623)) (q (w 0x2400683108daf 0xbfc0d582b68623 0x20c406584768357 0x184c3ad897708b2) (w 0x135c3e34187830e 0x2d3a431c7a5104f 0x3844e1425184a2 0xea41e08e1090fb))) (q (q (w 0x22ce05e8b4c912b 0x872467c1e50aad 0x2f4170835306b2 0x23b626b87d291bf) (w 0x1d42481c29f13ad 0x1d42486c5850b06 0xe8c44a8e270c4e 0x244605f8459074e)) (q (w 0x2456330865d1131 0x25ce2d985171b5d 0x2f464b4a478ace 0x1c0e05e870294d7) (w 0x244c3f28b2f1125 0x1f82542c0bd10f6 0x135c3ed4a8989ae 0x1f84597888e962f))))))) (q (q (q (q (q (q (w 0x1f2a5a6c0bd10ee 0x284c4414b6189ae 0x22525c8c0bd0fda 0x36ea44ac3a3078e) (w 0x22541f984890222 0x2f7e05f84590746 0x226a5f3c4e509c2 0xd745e74b919722)) (q (w 0x329443d4c238c12 0x2f44898893121e 0x220459787ea992f 0x326e05e891b1132) (w 0x2a125a6cb4d11fd 0x16cc71c4a858cba 0x195265dc6050a2e 0x244a676c60906ba))) (q (q (w 0x306c1884d6d9022 0x2f443484c709a6 0x2f46b6887a8623 0x36d62b3852e9adb) (w 0x226a096c10f0259 0x2b1c1c34ddf964a 0x377c4344e11817a 0x36d628b8db49bbf)) (q (w 0x872492c0bd1249 0x2f41aa421d817a 0x1b4e05e86d286ab 0x28ca513c0bd144d) (w 0x2f41984a33817a 0x293605e8a4c8663 0xc52525c0bd1495 0x2f45104315817a)))) (q (q (q (w 0x2bae05e8aea9443 0x25aa579c0bd15e5 0x2f459b496b817a 0x263605e898c966f) (w 0x2c32587c0bd161d 0x2f45b54b0d817a 0x2dc605e8b7096d7 0x2e324fec0bd13f9)) (q (w 0x2f43944b8d817a 0x2d9605e8b648e53 0x2aa25acc0bd16b1 0x2f445a4aa9817a) (w 0x2eb605e8bac916b 0x2f0a004c0bd0011 0x2f45dd4bc3817a 0x2abe05e8aae9777))) (q (q (w 0x3213cc0bd04f1 0x2f4007400d817a 0x227e05e889e801f 0x30f2408c0bd1021) (w 0x2f45b34c3d817a 0x310605e8c4096cf 0x3122616c0bd1859 0x2f46364c49817a)) (q (w 0x2b1e05e8ac698db 0x31423b3c0bd0ecd 0x2f46314c51817a 0x31ae05e8c6a98c7) (w 0x32d2574c0bd15d1 0x2f46534cb5817a 0x329605e8ca4994f 0x204a509c0bd1425))))) (q (q (q (q (w 0x2f467b4813817a 0x2efe05e8bbe99ef 0x2cba680c0bd1a01 0x2f44c74b2f817a) (w 0x9f605e827c931f 0x384a495c0bd1255 0x2f47124e13817a 0x290e05e8a429c4b)) (q (w 0x282a36cc0bd0db1 0x2f47034a0b817a 0x381e14d8750817b 0x2144434882110bd) (w 0x97452548218fe6 0x381a12ece110716 0x97432b46258c4a 0x3e46494ac7958e))) (q (q (w 0x1d5a703c14f1112 0x4c416e4e118012 0x1f2c5c387ec9c67 0xd0c3594e358fa6) (w 0x8ae115830e9c73 0x1efa187c321070d 0x38f63e487a712d6 0x1d3a410c82110cd)) (q (w 0x217a71fc009001e 0x3c39f4e638b66 0x3c00687529ce3 0x61c3d54e7b8012) (w 0xeb42be83f2830f 0x11dc2398bef0176 0x224273fc459191a 0x310a741c879176e)))) (q (q (q (w 0x3a16302856f0b66 0xe1a743c5bb1495 0x18245888e899496 0x1e9c3d78363053e) (w 0x3482588c7b10f92 0x10b41af8d21939e 0x2fbc1d687170856 0x19925f7c45908e6)) (q (w 0x1c5c1d685250b22 0x1dfc28a84890726 0x13a438c86fb0d4e 0xd7a28ac51308b2) (w 0x1cb428a842b085a 0x1c043838931139e 0xd8c187451597de 0x1a9e5ec8c0a861f))) (q (q (w 0x29cc14f836f1b59 0x3a0c35387f710d6 0x145626e85150d4f 0x1f4c37dc28d1cf9) (w 0xc841274719861e 0x1c6638c87cb0eff 0x182462489a31025 0x1fdc43587d5053e)) (q (w 0x1c6605a80c50e32 0x317a539cbd913c5 0xdbc16f86570396 0x29cc3fb886b0c12) (w 0x1c044e787510526 0x144c22c871908ee 0x137428a84bb0d4e 0x220c59b889a8a2b)))))) (q (q (q (q (q (w 0x14560c38b110a2a 0xe2c1c38313131d 0x1f243d383630d4f 0xc3c3f547198f62) (w 0xb1c128430f901a 0x18f42c989fb0d66 0x19d414d86d50456 0x144c1e686f50cd2)) (q (w 0x249c08582c5091a 0xcf4353422b8ed6 0x8ac1e7804105a6 0xb1424682a9061e) (w 0x273c3b186d10216 0x1d644988d0d191a 0xeb423b80bb018a 0x184c3ad897708e6))) (q (q (w 0x25dc514888908b2 0x94622c86130eb6 0x226c3f6832115e5 0x1c5c25d8251101e) (w 0x343406283ad0856 0x25dc498847708e6 0x1c64309875b0eb2 0x116428a82c5091a)) (q (w 0xc7c51f4251830e 0xb1e14f88130366 0x1e2a187cae90f61 0x21c425a80630c56) (w 0x211c062818f14de 0x12042388bb70efe 0xc3c082861108b2 0x39fc1d743cf830e)))) (q (q (q (w 0x1d644bb89311452 0x11644ab86130eb6 0x31452782c2875f 0x2b944444515816a) (w 0x1b562b78db28d4f 0x1a9c741871983ba 0x1c044988489077e 0x8440d9851508ee)) (q (w 0x21ac14f84591026 0xc3c08283af079e 0x1384272818709ba 0x2cdc441430f84a2) (w 0xc3c3e4889b075e 0x94612884e509c2 0x36f2187ca73030d 0x13542dc83cf8992))) (q (q (w 0x25dc5b987a50a2b 0xd8c30986570eb6 0x137422c87a70f5a 0x195c1158e628d4f) (w 0x1fcc38b83630976 0x2ec1d6842b10ce 0x11cc68680cb018a 0x24c44e78c8d08ee)) (q (w 0x1d6c3ac86d112ee 0x123435386130ec6 0x137422c830f058a 0x32c58e422b84a2) (w 0x12ee42887b1061f 0x1a9e434830f0f91 0x1e9439a897716e5 0x1efc0e58e13169e))))) (q (q (q (q (w 0x369c58c8b45131e 0x195c2f986310b52 0x1ebc304835d19da 0x2fec7028476908f) (w 0x184c6e4875b12ee 0x1f1c3d68847052a 0x116425d8187034a 0x255e13a8314908f)) (q (w 0x213c1ae838b070e 0x1f324fdc0cb1456 0x27ec58e4a4f92ee 0x13942708847075e) (w 0x94425d86a70456 0x8ae26e8459030e 0x1f3a128c2951b91 0x1fc441880cf19ee))) (q (q (w 0x211e4bb8a28875f 0x269c30987fd0eb6 0x137422c83af051a 0x34f43f943af95d2) (w 0x11641d78b1c94e7 0x16cc2968890875f 0x17b452c4b118b52 0x6cc161898b0ca2)) (q (w 0x195c1b88369043a 0x28a438089cf1622 0x262e41a84591112 0x1164588ca4f1451) (w 0xebe1d78b4f9112 0x2daa5f7c2511b75 0x235262fc28d167a 0xebc67bc4591622)))) (q (q (q (w 0x2b1c4bb8a8e875f 0x2b1e22c86130eb6 0x249269ece870709 0xe2c1c68da7863e) (w 0x292c49283869cc7 0x398e731827504fe 0x36ec59782511065 0x11dc5b983f30f9e)) (q (w 0x184c3ad897717f6 0x69422c884b1062 0xc944924dbb827a 0xc96146838b071a) (w 0x44c4b2c9651925 0x215c427885f08e6 0x1f6a73fc4591472 0x230c73f80cf1622))) (q (q (w 0x11647098925047a 0xd841ae828d0a36 0x2c74146838b071a 0x13745638dbb08b2) (w 0x8ac1d784e509c2 0x28cc2b789088457 0x44c13389311926 0xe2c4418a4b0e02)) (q (w 0x2cdc1278b3d1452 0x146c22c88d5051a 0x8ac67b43af909a 0x2c4651488888457) (w 0x2d3a6ddca590e05 0x15d466d422b8456 0x17b46164b4f8376 0x6ec69682bf063e)))))))))) (q (q (q (q (q (w 0x1f8273fc7bd19b7 0x1dfc73f80c519b6 0x336e0c380b509ba 0x31469683210fd9) (w 0x336c05a87c911fe 0x292a66dc1870456 0x336c58e4e7f83aa 0x16ec18a4cdb88b2)) (q (w 0xd8c146865717ca 0x3a1e2ce89249d07 0xa342ba86570b9e 0x1eb406787a50a2a) (w 0x1a9c0c384dd0f7a 0x14561158cdb08b2 0x3a2e007800d1c21 0x1fcc270889510ad))) (q (q (w 0x3a0e42984dd1d06 0xe1c1c6827f1249 0x11cc7418d0c9d1b 0x1d6c3ac89771262) (w 0x27ec05d80cb0c26 0x1a9c0c385151456 0x14c228ac45919b6 0x1a9e2ba81b70b3a)) (q (w 0x145622c85151639 0x14ba4fdc4dd158d 0xc545f285c50b92 0x1b5c32b85e90b76) (w 0x2f9c41d45c986c6 0x69426e85c90fe2 0x33c3e783a1027a 0x11dc23989fb1062)))) (q (q (q (w 0x1d6c3ac89771262 0x116442688410c26 0x2d3a2e4c5150456 0x1ac0f549fb8742) (w 0x2b1e10281fd1186 0x15d449281b70b3a 0xd841ae828d10ba 0x16742ba8ac697cb)) (q (w 0xc5449287e1036e 0x33c1b0835d051a 0xa341c6838b17ca 0x8ac28a85c915d2) (w 0x2b1e2ce85368a2b 0x292a66dc575036e 0x2542741c1bb1ade 0x3a463b18e8f8da2))) (q (q (w 0x2e445138613101e 0x3a0c43480cf0fda 0x15d41c5838d067a 0x8ac28a88ff051a) (w 0x16c1fc45158b92 0x336c10285d70742 0x116428a8b1c87f3 0xb0417c863c8a2b)) (q (w 0x17a42fb858f170a 0x6ec2ba85330a6e 0x25dc3b584730742 0x184c3b1875b0da2) (w 0x2d46cf886b0216 0x1ec444d889909ba 0x223c22c84bb106a 0x116458e822b0a2a))))) (q (q (q (q (w 0x18240908d968977 0x5dc17783328b93 0x1c9404481650316 0x1c4039806b01f2) (w 0x25ac4488e071926 0x2f9c3ea87f709aa 0x2d3c4288889019e 0x2d444284dd08b2)) (q (w 0x24c423983a119b6 0x11643ad875912ee 0x8ac25d888f106a 0x2e0a115c5151136) (w 0x812199c6090e06 0x184a25dc3bb00e2 0x33740c6422b8456 0x4841b789751abe))) (q (q (w 0x13a228ac6091b06 0x2c721f7c3ef07e2 0x28aa115c4590456 0xc8c74644e989ae) (w 0xd544c7838299bb 0x381e18b898e9b2f 0x3a4e004800f0e35 0x1d6c4bb8a291075)) (q (w 0xe2a74ac4590c26 0xc9c18b8925131e 0x8ac74a8e8d9d1a 0x3a5e26b87ce9d2b) (w 0x2d412e8831019e 0x24944bb865708ee 0x21043098d430eb6 0x137474a8e8d08b2)))) (w 0x135c3f6425d8456 0x377c74cc0cf1d2b 0xddf816a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421964425521710937570674693505602948218884),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,6247229765882061438279230744051718),(17,792726454290980997),(21,792726454291046533),(25,70427898945374174525563028),(31,13208337187768711176199),(33,124824173590529663033212935),(44,59848580340445931772117127),(89,968373436358566035),(94,9335183005420361162902),(102,1040432131183288470),(105,207993875794555023565875363844),(111,761194658957279365),(113,689132662241525788),(125,10330559504839942021139),(139,116561924366473),(150,1396163717401862163),(169,972885831676248197),(172,10478448724796764299284),(175,85837090770293658451419156),(181,549711270947250233615007760526),(195,6198790622437203173461),(208,32040223829836485148057604),(209,12953452605),(210,548888),(211,8449424029661579591814),(213,11363649248705133256724),(215,1315079681447600132),(216,1315106069726666756),(226,71335183677961894102401192),(227,108211478896886720403791879),(232,1324087980348203017),(233,1324114368627269638),(248,792726452276879397),(259,224307217989731),(262,16711491737),(263,307041168638452088749129302044),(266,8781695134059420057773),(268,107598235323379625314820132),(269,130857722839185),(270,12483674284),(277,5111479217584038084176734751203392),(281,130305081458861),(290,886458763716739078921877053478),(291,108202919607636519910301769),(293,1396146124410445839),(295,12953551017),(296,13909236889828251312135),(298,128452426897000134244352014),(302,42373057182695162038338013893361311808),(316,106115355779217),(318,9408654726441876037777),(322,3456759802610970293228846808983953707041439748),(342,12544168813478311010341),(355,9408839382824302059689),(365,815235655193903188),(366,104465886920854),(370,99517413433477),(374,130870721258093759498174490),(391,4464580486933705564185),(392,1139545957735579700),(394,106115557081245),(402,140200685936797),(408,139100905914525),(409,140202632208556),(410,1135012671898681500),(413,16712007833),(416,14905541226988472623148),(424,16711868585),(426,106115691282591),(431,13208364209916567396422),(442,5152348602382944499075917903282326),(455,80273342496835),(459,17114800359),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(471,5152356019444673204610775747567647),(473,67797524066769465696327101235549716484),(477,116561924366468),(478,125358017388676),(487,927853683961692184),(489,74357129229057803783684231),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,126458200121478),(503,1576329145188196382),(505,15053020595190753755202),(507,112709740839044),(508,321265106630351278492078257238167190650953),(509,113809252466820),(511,972878135497531528),(512,120406322233476),(513,63475357754257671850197139),(514,13208413748962578186278),(517,15385052987366054699085),(522,130857454641328),(532,13208337187768711651407),(553,923334691171475592),(563,972894629648474259),(567,140204712583327),(570,1544781406935744532),(582,1491011),(584,855784545655709849),(586,14966907031),(588,999917878962077846),(591,11363464594523139842073),(597,16711868569),(605,574468258824014910867908100249),(628,1139509667475693589),(650,77077212179052988141346964),(652,15436906723),(662,108202919607636520111628361),(682,1071984270166769830),(684,17114800357),(692,1121523316177813670),(702,8296352310013454361379438493581316),(707,77077507326963115900526742),(708,55314997876959025681563678),(709,1148557009174192350),(710,140204712976606),(714,1639370194458083372),(715,37480722203628425615786021),(721,58035006949893827085934615),(723,1135037413527748780),(727,1648378493358686254),(728,1648386740299874350),(737,628944875140655635248625090734),(740,1148539963052384409),(754,1927607717301207090),(781,1121531562649387177),(786,15237573608719084118071),(789,14899937425),(793,9076816018191502762162),(794,1144052860663316671),(811,140203706269886),(812,8486322015906839584791),(820,1751936540138848260),(821,229253879316500),(822,1769950938648330244),(823,1787965337157812228),(824,1873515038850056200),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,15385071003414905397316),(829,2810165),(830,3547445),(831,14352044320389790793794),(832,1860016886029533206),(835,841831266974903526344485814276),(836,139101174407344),(840,3514649),(841,3547417),(843,2535556242401824443232662807896093),(844,3547421),(845,3514655),(846,3547423),(848,3252517),(850,3186983),(851,125909249401001),(853,3350823),(854,14499618272979467206722),(855,1783483730447679532),(856,169880251416596),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(863,2531609),(864,3121461),(865,1148555360644874430),(867,869299194304995473),(868,1265544484197122068),(872,3547447),(873,1040435979809554582),(874,1148544911861424294),(875,77078097798422107887231133),(876,9408979023550479843517),(877,1148548761762848927),(879,11400380605617169367072),(881,3547457),(882,3187055),(883,140203236188319),(884,11363577188362718978073),(885,1139514621720789020),(886,13245230659421577183240),(888,3481929),(889,3514697),(890,1878068121400131634),(891,3219821),(892,10810269458237556883522),(893,106115154387103),(894,968374537145360519),(895,80273342496875),(897,140200551833772),(898,9298023808193663434908),(900,3514709),(902,31133566489239492302766102),(905,2109625640725028670359478737354774),(907,311992929939422357805041467422),(908,1148544911861538985),(909,92368775725188),(910,1026900988382969956),(912,80273342496840),(913,954843394345042004),(914,864771401797632064),(916,76775866208404963610247316),(917,3449189),(918,3481957),(919,196268530483268),(920,257522057164172478927826354196),(921,954848893111279751),(923,3481959),(926,103366375415956),(927,1134987379439861884),(928,269902968788186869195566759980),(929,1143994578694602878),(932,963850593599782998),(935,819735405523927094),(936,1860053722890649650),(937,1035908187637710950),(938,684627416702812184),(939,810728206269186100),(942,1031423832416747653),(946,657604719426961424),(947,1148557009710751934),(949,3416445),(950,1134992872366907445),(954,8412530547011919970441),(959,106115020169373),(967,11437553318590417354774),(968,1117012568181407864),(974,113262583849024),(980,127005338443912),(985,9408969986663605567636),(986,9150409303414520447096),(993,484616593549198387544603745687694238883908),(998,27918278760),(1003,1544767661094092820),(1004,11437373174605322534943),(1011,6641395388261832491038),(1015,140200686051497),(1020,1148556459015700687),(1021,711649014467035166),(1028,229254013558804),(1032,1148557008100057269),(1033,1148539963052540076),(1034,1031423831812808851),(1035,9076770979995400183955),(1036,14942159953224739758086),(1037,8560329705973257527462),(1038,13909227874932750721044),(1039,4464580473187864035348),(1040,549699783753729509376062291998),(1041,31435797944143150066507784),(1042,1139538263033618577),(1043,86321864343576),(1044,626473226449374387265144651796),(1045,139101106339868),(1046,1139547607808778304),(1047,9224480048822248685746),(1052,8560329705973257527465),(1059,1878056575655624777),(1066,1544768760739938326),(1073,83571205439512),(1078,9076798003793396162695),(1079,76170776109298042581254292),(1086,1139511323186667673),(1091,130857454837965),(1098,2150158273491421285300415744196626),(1102,11437373172956055117849),(1103,140202699489415),(1105,11437553330685045284895),(1106,959366238378950809),(1107,12581143384562709635110),(1108,7969961814377993781383),(1109,9187528004530670469273),(1110,16711852215),(1111,1031423831812767891),(1113,9335183005420965167254),(1114,1148518522240204950),(1115,1035926876180766772),(1117,1116972980930379896),(1119,1148547662922703024),(1121,1148547662855143593),(1127,74357498236005667501957255),(1135,9076667379610442629270),(1142,139100435169308),(1148,881501563393400308432514744324),(1153,1148518522441482390),(1158,227056332455986),(1160,37726427255218218923819748748294928732881879736326),(1162,138551351042169),(1166,1107989974220185750),(1167,846776247090651269),(1168,1540282755446382614),(1169,779213455781740692),(1170,140200686117036),(1171,3416421),(1172,28412966809682178847457288),(1173,119860794368133),(1174,11363577188362450542617),(1175,9408812373322977894598),(1176,3383639),(1177,12654934849062871531528),(1178,3383607),(1179,18740379517029239962648584),(1180,1265545583842967574),(1181,18740379584583234373206036),(1182,25691961310803128658108438),(1183,30225580658762184805892100),(1184,131401304367238),(1185,1071984270166614182),(1186,10330568524683647590420),(1187,140203706269907),(1188,26297162157915840696205332),(1189,232759024547822918320613670929),(1190,1540282755446104086),(1191,1396149973036736534),(1192,11437373172956055117855),(1193,186922815889428),(1194,1148536666665402518),(1195,869298643810984093),(1196,12617964806318856790047),(1197,11363568183911840456729),(1198,1067452076055625780),(1199,1067469668241670228),(1200,119307280253000),(1201,119305065267224),(1202,12581143376865792696342),(1203,3468379745758919294996),(1204,119308287156308),(1205,1148544913472061599),(1206,2941271),(1207,2548021),(1208,2287643992259098345492),(1209,1148545463832322246),(1210,1148518522240098454),(1211,3416405),(1212,1049444274347475008),(1213,1139538264443338948),(1214,968378385771675798),(1215,631425893670432554441829171358),(1216,1535796200598241340),(1217,2793757),(1218,210474592166844174227206209548),(1219,140204713017532),(1220,140204511256735),(1221,347124904230911090403719243640932229881920),(1222,105015844151461),(1223,106115355779241),(1224,1387138925356941332),(1225,136905774579798),(1226,9150274193224595308596),(1227,2040023),(1228,15237433991081509568534),(1229,16711876791),(1230,103366241001619),(1231,117110606307475),(1232,106115624304809),(1233,846776247359185044),(1234,9408979015856314253487),(1235,140200685994143),(1236,3088693),(1237,1148522370866495638),(1238,855784545856962695),(1239,869295344739147911),(1240,1148524018523095182),(1241,756691604655759383),(1242,3416373),(1243,1481701871268839432),(1244,2793781),(1245,25692699239113973116993556),(1246,2924885),(1247,7707625167042290613441295746039828),(1248,257522057164249056065618214932),(1249,1139511323186667668),(1250,855784546259771542),(1251,1148555360443285615),(1252,17114800360),(1253,3088725),(1254,972895730300870806),(1255,3383655),(1256,12618036865012607426579),(1257,116010759012502),(1258,1139541563179573424),(1259,1148518522240155798),(1260,1531270607113969684),(1261,17114800344),(1262,140202229760159),(1263,9371806280889343991966),(1264,139098421690392),(1265,12953567401),(1266,1139538263033618601),(1267,2287643992258964013076),(1268,968374537145335958),(1269,9371635123209427206198),(1270,139101174366365),(1271,3121509),(1272,11437553318590417354790),(1273,972863841443577989),(1274,1387154318989631508),(1275,1148557009711120606),(1276,262468981064678267941168398340),(1277,1031423831812767813),(1278,139100905971886),(1279,1387141674270367780),(1280,100617461989524),(1281,12581147876616525348872),(1282,1396149973036736550),(1283,3514711),(1284,2810167),(1285,9408695262137929769110),(1286,11437553318590417379366),(1287,9335160511064878760114),(1288,16712007911),(1289,12953510045),(1290,1026926273861558336),(1291,106115624206397),(1292,1540282755446382662),(1293,130857454665901),(1294,136904768676053),(1295,1400671166997774358),(1296,9298230997419579539660),(1297,140204578291884),(1298,26297162157928486757777430),(1299,106114684543133),(1300,1531279404348096585),(1301,810733700538114069),(1302,106115489980583),(1303,1697903792319922196),(1304,130857723297873),(1305,9298230997419579277484),(1306,8191210155471250104470),(1307,9076816018191838306482),(1308,1026919676791791668),(1309,1026920776303419446),(1310,983027757818548728225922727940),(1311,103366375415972),(1312,1607840598013395017),(1313,1040433780048076967),(1314,11363577185613537116185),(1315,140203236565190),(1316,10330568524683177787400),(1317,106115557138606),(1318,103915996954781),(1319,22885113960),(1320,1261083214357930004),(1321,267426484283635819374929559620),(1322,103366375415941),(1323,756695457309204614),(1324,99517749108884),(1325,11363577184513824161817),(1326,38386530966984125631946777),(1327,936843839980814476),(1328,257517220870620737397615394824),(1329,756683907134595081),(1330,9335097462319832473764),(1331,2793753),(1332,26297272838392927807021076),(1333,1148557009173799084),(1334,3136315805293932101652),(1335,25692699076967891776733192),(1336,1062977070778040532),(1337,9408708771287342153758),(1338,11437274089914821238809),(1339,1148557009711120574),(1340,1396220891536605206),(1341,6715326459403781218327),(1342,12101951365465422479368),(1343,8560320698775009263749),(1344,1540278906014556182),(1345,999903581552361495),(1346,4612231012810467229724),(1347,9224480046622218576019),(1348,139103522553884),(1349,9408947493956987871391),(1350,12101681162682389569606),(1351,186926976639058),(1352,1108007568553975958),(1353,7084252354570109820981),(1354,215426352397781691466688806934),(1355,76169411045732989051043988),(1356,1400652473018236948),(1357,255041945365640245855010398233),(1358,9076843046387410083975),(1359,314463067140644518311135330335),(1360,113260906135695),(1361,7748766872050519959116362566647870),(1362,103367843513964111937658905),(1363,124825649627337670324174870),(1364,106115624247441),(1365,6715317451105014849557),(1366,1531271707766267929),(1367,140200686092433),(1368,1139538264443338964),(1369,25692182568133827909287944),(1370,16712122581),(1371,16712122599),(1372,2040039),(1373,9261373541367982907558),(1374,77077544414117043620905126),(1375,12953567405),(1376,210474592166713568188476604424),(1377,1148557008100057247),(1378,9150553435095270719608),(1379,1044961020786090148),(1380,1148555358362935479),(1381,9372062948129113825311),(1382,188571949088788),(1383,423386199433068564),(1384,869298644079460476),(1385,1148555360443285663),(1386,56826376422338053885018252),(1387,102767107247278954608328724),(1388,1026924081684324520),(1389,28412966877236173258014740),(1390,1107994922022486151),(1391,267426484283635815526437519368),(1392,135802303979684),(1393,118758464233607),(1394,3800421139085892173844),(1395,972877037260972165),(1396,17114341557),(1397,106115154444445),(1398,6247291673463565619083815078502420),(1399,12581165904211053658180),(1400,881489779466072385641662685252),(1401,12953551007),(1402,14899937487),(1403,118761685909663),(1404,14497276111),(1405,1648386740299874343),(1406,188571949088836),(1407,9372081014208897974367),(1408,1107986125593821207),(1409,1107986125592780823),(1410,118757524684933),(1411,16711999704),(1412,106115624198311),(1413,869294238716903440),(1414,106115489849489),(1415,12953551031),(1416,12544650716781992362048),(1417,1108010315185176726),(1418,96766755192968),(1419,16979132444),(1420,1148524020133937318),(1421,103366240837765),(1422,544992735221399572),(1423,139105000005820),(1424,118207768871048),(1425,1135023662853726292),(1426,139101174407316),(1427,7969952822025031950489),(1428,628931877564583126819287711902),(1429,124807187701924),(1430,124806717800596),(1431,140200686051485),(1432,986407080079966358),(1433,1148536666665304214),(1434,12952526909),(1435,12953510069),(1436,1144014369299832886),(1437,1040432131183132807),(1438,12953493677),(1439,2109625640725028683870277619466262),(1440,8191210148874180280465),(1441,3726665689088762912790),(1442,1108016912255041711),(1443,1148557005482770607),(1444,1107986125795221654),(1445,130857454657712),(1446,8412282806144481017884),(1447,1031432078955454612),(1448,1040435979809628310),(1449,963870386419851397),(1450,999899734335545494),(1451,106115154436246),(1452,1148518522441531542),(1453,96766755176584),(1454,31133049971391630902763540),(1455,13208332683068834390054),(1456,139098824359964),(1457,1148524020133961878),(1458,1148557005885464757),(1459,1148553160883183793),(1460,31133049971391629157933078),(1461,106114684649631),(1462,1121500773102297223),(1463,1148555909729329329),(1464,139101174472878),(1465,1531270608053510173),(1466,1135011022027219100),(1467,1144039658134085701),(1468,9076870068535266418886),(1469,7969952822021810364549),(1470,1112507869511753861),(1471,12618036868861838114889),(1472,869295344537821334),(1473,1148553159809417388),(1474,93701159967618915289718806),(1475,1148518522441425049),(1476,9297978755151536250903),(1477,1130533264211607716),(1478,9408947485157673500831),(1479,1135032458745126981),(1480,1143983578880065564),(1481,125355601207437),(1482,12544240880419002884121),(1483,16712007863),(1484,11437373174605322436639),(1485,869295345141883030),(1486,824258248953725061),(1487,1144039658134380649),(1488,1026907584580100126),(1489,1144052852139696193),(1490,139654889152577),(1491,7785350250756039655556),(1492,1026919679208005684),(1493,1135032458745421929),(1494,1148544910854791304),(1495,1148544910586355878),(1496,26296424243129542303277076),(1497,26296534923593984560586772),(1498,9408879935012627415209),(1499,1148539963723669685),(1500,140202162528415),(1501,106115490046097),(1502,106115154444463),(1503,139101174423697),(1504,103366241173637),(1505,1139536063003795624),(1506,12618036868861838041110),(1507,3136252754899148914708),(1508,3136252754899148898312),(1509,15384967400829514850324),(1510,16711868629),(1511,1148557009710989502),(1512,77078245219249011094184093),(1513,1396149973036507155),(1514,1148557008100319422),(1515,1531270605033340933),(1516,869299739899117598),(1517,846844681832268996679970267158),(1518,25691961310791583718907924),(1519,3813571723627890767800320986483685151341797397),(1520,981897982156210240),(1521,1144034165945630846),(1522,631407757753807323065209356340),(1523,465523892145832307759323987083322233970709),(1524,11437260579116744433689),(1525,311992928795602618697247981598),(1526,106115489988671),(1527,8296438960980427272563871908798485),(1528,140204712624301),(1529,1026940575633997924),(1530,1148557009711063262),(1531,981902380337037398),(1532,9298127387684947132540),(1533,15385147564608570695757),(1534,108202698242201286787850313),(1535,869298644079050780),(1536,972870438513442949),(1537,1697874653382606856),(1538,4464580457792821968904),(1539,1148545463832150192),(1540,13134568226422474448964),(1541,140203236507838),(1542,9408979012556504359090),(1543,9335165015761937146024),(1544,8412417914134711181333),(1545,1148557009711038564),(1546,76170185763930494244798588),(1547,126034243319974085320417305),(1548,1603340298196131908),(1549,140204713099471),(1550,140204712566957),(1551,932341890560434316),(1552,9408947485158948716732),(1553,1148557008100139191),(1554,9076843046387410460847),(1555,3088695),(1556,140202162200721),(1557,186923084324932),(1558,1148553159809441964),(1559,10367538587771379154952),(1560,99135754586070623149162501),(1561,959372835784401053),(1562,106115624304785),(1563,8412688192243149996164),(1564,12617996332616565071891),(1565,139104060145851),(1566,9408979010357816631455),(1567,8412562074958963245224),(1568,1139548157161939118),(1569,77078097870501145153880262),(1570,2941239),(1571,9408947485157740609695),(1572,77078097798419908259995805),(1573,19647073881740212246355976),(1574,1878059875465732164),(1575,1148536114761867423),(1576,12953534641),(1577,1107989974220185766),(1578,1148544913472209071),(1579,9076798001593969074199),(1580,609136625549340423124380074134),(1581,12953550993),(1582,564557484106178380711255556244),(1583,106115020169375),(1584,67103352950438941372235908),(1585,77078097870501143609860241),(1586,954862087519248519),(1587,936844940431990924),(1588,1148555360443162783),(1589,9408979013654204031144),(1590,959366238379032733),(1591,140204444549336),(1592,7895918079571503816727),(1593,1531270608053313561),(1594,16711876777),(1595,16711983287),(1596,11437274089915626545177),(1597,4706088535477877643381044008779910),(1598,11437445226701466550279),(1599,12101960385859286540356),(1600,1765480330611507246),(1601,140204712763580),(1602,936845489248256133),(1603,9076667379610442653865),(1604,1148538315999994054),(1605,1531279404750774345),(1606,1531279404347629573),(1607,131407076188294),(1608,136904835399780),(1609,12618036865013211799574),(1610,139101174407336),(1611,567521729950777398),(1612,255046176679795867854066466838),(1613,9297726534876679028764),(1614,76171108312835801694470316),(1615,1121515065746366529),(1616,16711606425),(1617,534854176681308411147693768848),(1618,140204712665271),(1619,16980123831),(1620,68916741526723105849024660),(1621,16712122521),(1622,1711436585125961788),(1623,972895729294188692),(1624,117661771554950),(1625,70126183859670450447646854),(1626,140203236270257),(1627,17114800281),(1628,138549740429433),(1629,140203236565158),(1630,16711483478),(1631,14020088513049668460604),(1632,99135754586077220420763656),(1633,972877035583185029),(1634,1044961021591658672),(1635,15975623494759893843988),(1636,16711876819),(1637,74357129233564152391721113),(1638,972895729159970963),(1639,15089828501747556081668),(1640,4990047236500344315675665480597638),(1641,12617996332616766644255),(1642,126455112474729),(1643,4464580491881843695638),(1644,118757524668551),(1645,125907236135081),(1646,1148557006153883817),(1647,139103791849648),(1648,1044961022799421613),(1649,1860038328989687830),(1650,139104127090788),(1651,1062977070912282788),(1652,16712122597),(1653,140204712976574),(1654,1148555358832697527),(1655,13208620914545437368393),(1656,74357424264358147099312296),(1657,272378244514564324466885181462),(1658,12654934865557425012774),(1659,76771438670028263696031829),(1660,117108257226888),(1661,257522661737839327822798422036),(1662,31133566480230643780583444),(1663,6494042136800291520647),(1664,7121303503347090104497),(1665,267426484283635822124312592404),(1666,12544601219523194560594),(1667,16711483494),(1668,1031423832416821381),(1669,9372008966515296960686),(1670,12617964804669589348377),(1671,10330415389651731947542),(1672,16712122473),(1673,1148536116573946006),(1674,1387141674270367764),(1675,8560081976655523029127),(1676,1535760461839351828),(1677,140202632265903),(1678,9408839381174497566870),(1679,25691961310791033828876308),(1680,24093073512),(1681,23019331688),(1682,1071986467646464175),(1683,1108001519562055830),(1684,13208620918393862373446),(1685,139101174407337),(1686,1031427680908943508),(1687,140204511650014),(1688,8191327264457945718919),(1689,17114456254),(1690,1044962122512498852),(1691,1535741218305245192),(1692,11363577188362316300317),(1693,139101174309021),(1694,9408915944018437120176),(1695,140203706007711),(1696,140201625632927),(1697,1148557008569901229),(1698,609136020754357694537386868870),(1699,129757942775889),(1700,16712122537),(1701,25692699239116721896177684),(1702,1148557009710604447),(1703,1148557009911931039),(1704,26297272829391227653955609),(1705,122060287893649),(1706,9076770979996205965462),(1707,136899466543252),(1708,26297272838392929216364569),(1709,36875853429412795251048468),(1710,11437260579116945760281),(1711,761192459732680849),(1712,136904768807128),(1713,972894631594926228),(1714,1044928033423761544),(1715,15680200877151237996552),(1716,10330505461644010897425),(1717,12953452607),(1718,9335052399928568274998),(1719,1044941228167471268),(1720,11437553313092724842521),(1721,16712007893),(1722,9076798002144061571207),(1723,117661570228375),(1724,16712007895),(1725,1139538264443338916),(1726,70126147164364328817426564),(1727,16711983320),(1728,11363757329598631878676),(1729,824251650810216583),(1730,1130525566757953671),(1731,15385134050509878386741),(1732,129757943029936),(1733,1062977069301235887),(1734,102265185853586),(1735,1117012018962079896),(1736,1148547662922514639),(1737,1148545462288638128),(1738,139103590383803),(1739,7121289991447958069407),(1740,609136020754362200886062203014),(1741,9076798003793396162710),(1742,1107986124788383891),(1743,1031424932129874068),(1744,84628017489329076144701465),(1745,1148555360443310239),(1746,981901280825409620),(1747,1148524020670898357),(1748,1031427681311695017),(1749,12617982821817683009561),(1750,1040435979809603750),(1751,9408911461862038323398),(1752,71939646596776409890603142),(1753,1148545463832068262),(1754,129757876101316),(1755,886453928013460644046087569414),(1756,1040457421293019305),(1757,9408699765738161193108),(1758,981897982155882520),(1759,103374594981762692249214998),(1760,15237433991081979469849),(1761,10330415389101976133654),(1762,815249400700018821),(1763,1148536115768516761),(1764,13909236889828251287559),(1765,252563344724350999821138575364),(1766,28412966877252667945951263),(1767,18858582120),(1768,4464580457792821968916),(1769,31133566520765789206003734),(1770,6973648475517619568776),(1771,16711606441),(1772,130306356584580),(1773,10330469432297236119560),(1774,74356907868128918665355417),(1775,9372085469425114284053),(1776,959366238378991749),(1777,10330568530181138620424),(1778,13909331477518141268036),(1779,107598235323386772274618404),(1780,8560113505701406646407),(1781,824258248953766021),(1782,1121524411662123108),(1783,8560104494653659848837),(1784,140204712845502),(1785,17114800343),(1786,20871848040),(1787,1121489226148790296),(1788,9150292209824074612856),(1789,30830043577577798159613956),(1790,74357719601440899416244374),(1791,1071983720276615337),(1792,1031430430090764457),(1793,10330307299411780313096),(1794,2150158272886700134584118252052486),(1795,1139516821281841321),(1796,1319590975911280644),(1797,136904767946806),(1798,136905774579814),(1799,28412966877248818111520788),(1800,65894058146388948185825332),(1801,106114684666013),(1802,113945317250806005604073494),(1803,767599900499239686596781842456),(1804,999917878961954963),(1805,1044931881915957381),(1806,38386530966984125564821529),(1807,628937619740838332630106177561),(1808,954848886466486293),(1809,524933729228546680282906247193),(1810,71939646596761015184359593),(1811,2028486098790218399601680219283477),(1812,28412966877254315602550804),(1813,1031423832416788613),(1814,11363577191111095369757),(1815,17614096571487847391846150224063021060),(1816,12618144951404268347417),(1817,855784545655709831),(1818,54709649410832983379918876),(1819,117661570228361),(1820,122105418783589787358388268),(1821,9076766458802244731033),(1822,67101729353189694720163864),(1823,8043708269823003770934),(1824,118757524660360),(1825,10330316306611035054088),(1826,10330559516384411435016),(1827,1950072384023330824),(1828,229253879316548),(1829,108202919607636519171989555),(1830,1148555360645005502),(1831,93696436993080272397582358),(1832,117108257128581),(1833,15827545123067422515222),(1834,11400326545377130127382),(1835,972894627769155717),(1836,1148555359906750654),(1837,15237433991081509568537),(1838,103374594950219900188172295),(1839,12617996332616565317651),(1840,74357129229051205103435935),(1841,140200686035113),(1842,15089756444154457636868),(1843,13909236883231651323929),(1844,16711999657),(1845,74357129233564150579642518),(1846,126457663250599),(1847,1387199398966370354),(1848,76170370343991457789018236),(1849,15237474523479968129046),(1850,1328598175166021636),(1851,59485062437019034444379789088444694532),(1852,15384967400829514850329),(1853,1035947774888738918),(1854,106115154444447),(1855,7121294493398921978023),(1856,544992735355641876),(1857,8560320680631456932009),(1858,1148544913472274601),(1859,1148548212476879039),(1860,106115624247470),(1861,981897982156111924),(1862,140204712665257),(1863,15975272215088604815391),(1864,13909236878833135034399),(1865,981897982156013702),(1866,139654956302364),(1867,16979918876),(1868,9372085469425114193941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe341c38353131d 0x2dc44c78bbc9d37 0x2c725dece9b062e 0x8ac22c825d1bbe) (w 0x3a766348b8c84bb 0x27f474fc3711a35 0x307474e85ed057a 0x2d9439e4ea18c52)) (q (w 0x17b4150897e9d47 0x6cc6a68b8c9d4b 0xaf416185ed1d4a 0x1c344474d4d9d46) (w 0x6a40dd80f91d4f 0x9a415f8891031a 0x2f3c32b85ed0c0a 0x3a9c4484ea986e2))) (q (q (w 0xafc30281a90376 0x1fdc752897f0226 0x353418d89fd1d52 0x1374751886b1112) (w 0x20aa6a6c0b5106a 0x35366a68851019e 0x47c04b816b0319 0x11646a68b1c812f)) (q (w 0x5ae12e822b1136 0x2fba115c0cb0f5d 0xfc6db425d88b2 0x353601d848897df) (w 0x1222753c5b31441 0x44c5cc812d1cca 0x1c5e38b83f3068a 0x39c269ac56b1a69)))) (q (q (q (w 0x143a732c009001a 0x2e3a738c449096a 0x11cc05a83a1169e 0x184c3ad897708ee) (w 0x5ac22c86631096 0x108c2648e649d53 0x872755c4590e2e 0x195c756c37106d2)) (q (w 0x3aac25b8e650b72 0xfbc26a8b8f19b6 0x1fac38f87d9101a 0x219c067825d052a) (w 0x198c5d2884b1102 0x11dc23983a1003e 0x1d6436889771262 0x3aa430987630eb6))) (q (q (w 0x5ac26e8459091a 0xfbe18387ce84bb 0x241a38fc66302d5 0x234c1df83c50e32) (w 0x3aae05a8b1c8e33 0x14544068be711a5 0x11cc05a80cb0f8e 0x1d644bb893108ee)) (q (w 0x3aa430988670eb6 0x1c7c42588bd1236 0x97626e845904ba 0x27dc2df84d31b79) (w 0x16ec4fe45158c0a 0x13941af8e3c8e3f 0x38f626e842b085a 0x1c5c2708ea10f4d))))) (q (q (q (q (w 0x7c1d68c1d1c7a 0x273c23b8473016a 0x1d6436889771262 0x1f2430987630eb6) (w 0x5ac26e84590f5e 0x2b4a71ec48d04ba 0x372c302804114f2 0x28a458b4a798fc6)) (q (w 0x25dc23b80c51b97 0x38f422c86130eb6 0x166429b4e3d84ba 0xe84757c5751d53) (w 0x184c3ad897708e6 0x97422c87bd0376 0x1bd2758ce3d030e 0x15f453c4eb38526))) (q (q (w 0x42c22c8d0d0766 0xf1469a87e28767 0x1f843e581bb0766 0x25dc1f884e109ae) (w 0xece22c8d0d0c52 0x34341d98895162d 0x1b44246825d11da 0x7c3ac89310ec6)) (q (w 0xe8423b80bb018a 0x184c3ad897708e6 0x324c46a43b388b2 0x19d41a186a903a6) (w 0xa4c6e482cf05a2 0x42c0dd832f0582 0x123444188ff0fda 0x1d6449887630da2)))) (q (q (q (w 0xecc2158d0c87e3 0x31405d83f111da 0x11dc23980b5003e 0x1d6c3ac89771262) (w 0x116471e8eb10c26 0x7e0c3825d02d6 0x1fb21d9c8110f91 0x3144e18a591026)) (q (w 0x1d6c4bb8477016a 0x7c14f83b30c26 0x7e12e84dd08b2 0x1c821d9c3c70911) (w 0xfc60068009001e 0xe9c21184c709a6 0x2ddc75087fc8857 0x24c4215871709c2))) (q (q (w 0x184c3b187590da2 0x137422c80b51476 0x4f40d2825d02d6 0x146c1d383ad0762) (w 0x10ae22c8b1d003e 0x11ca38bc5130a51 0x11642158a79949e 0x3a941b88bce8857)) (q (w 0x34b415f89fd0bda 0x75c1004b1d8376 0x1ac58f857513fa 0x205458e80e50e9e) (w 0x20cc43b86290376 0x34726e4c3791106 0x110c5464d1d86e2 0x324c1b889b2951b)))))) (q (q (q (q (q (w 0x16342dd88430cae 0x18a458f89fd1076 0x324a2c6c84d1082 0x232440188f50226) (w 0x2c746098ea10c0a 0x26cc5a788fe9367 0x11cc05a83a10b1a 0x1d644bb893108ee)) (q (w 0x10ac6e486130eb6 0x5ac1bc84dd08b2 0x34120b5c01f04ba 0x184c3ad881312ee) (w 0x10ae14f8459109a 0x14a22c6cb7708e5 0x1634383872d16ee 0x367c0d488ff0a26))) (q (q (w 0x3344848459057e 0x20444f58eab053e 0x5ac162842b1bd6 0x97426e8459003e) (w 0x1e9406787ac803f 0x33c476416b9456 0x1d6c4bb8477109e 0x97422c801f0c26)) (q (w 0x5bc6e5825c8857 0x184c22c875b12ee 0x26ce12e816f1512 0x33c3f08a290fb5) (w 0x11dc23989b31472 0x7c309875b12ee 0x15d429749b388b2 0x18dc188895d0bd2)))) (q (q (q (w 0x16a432b4b1d8a36 0xece08a83b29827 0xe8412e8b1d1061 0x184c3ad897708e6) (w 0x2c764d98459003e 0x2c7c75782f91cdd 0x2c7414a80cf1d2e 0x974314842b1366)) (q (w 0x11cc1d087630cfa 0x184c3ad897708ee 0x3a64434442b88b2 0x1d6c4bb84770856) (w 0x7c12e84590c26 0x26ce26b816a8857 0x184c3ad897708ee 0x18241884b1d88b2))) (q (q (w 0x2d845f38b169a0b 0x24c423b8473019e 0x184c3ad875912ee 0x69422c8ac31a0a) (w 0x7c2158b1d027a 0x11da215c4dd04ba 0x184c3ad89771d32 0x97400f842b10d2)) (q (w 0x198c3d8401f88b2 0x10ae0dd8d3484bb 0x1c92561c6630fed 0xa0c0fd4b1d8cc6) (w 0x29344d14b618366 0x275a5f3c36d0e06 0x198c4284d0583b6 0x26b609289ac9a6b))))) (q (q (q (q (w 0x372613b82830439 0x1f526e5c1051b85 0x1ec271ec7eb1d1a 0x17cc6764e6f864a) (w 0x39be73787a49d33 0x3ac6082818f1ba1 0x20cc3e9832510d5 0x1f3c59788349d6b)) (q (w 0x3ae669787e29d6f 0x3aee3ed83251111 0x87275ec1bb147d 0x24221b2c36b06ca) (w 0xca474d4ebf9b72 0x381e7038e7c9d83 0x226a761c26d06fd 0x6ec7574ec59a56))) (q (q (w 0x3b2617c8af29d8f 0x335a765cb630b45 0x3e45b14ecd8216 0x20c4419883519ae) (w 0x282e3818a0a9d9f 0x27f46e485bb0ba5 0x167c32084130636 0x6cc51f4ed18c52)) (q (w 0x3b560b78eb49da7 0x1eba76bc32510a1 0x39fc58c4aab9556 0x39fe1ae828d070a) (w 0x285276cc29f0faa 0x3b5476b8d9f0efe 0x39fc3d84ed5816a 0x2aac14f8ed9018a)))) (q (q (q (w 0x2b3c0c38ed502d6 0x2484387897708e6 0x3b2a73fc459003e 0x213a765c0f9053e) (w 0x1ec276ac86b1cc6 0x3b2e07c8b631d96 0x16243f985f315a5 0x1eb4428810506ba)) (q (w 0x3e476a86091d96 0x2b5a2c4c1871cfe 0x398c3d84e7f9d7a 0x61c2c48ecd0f5a) (w 0x2c444474589803e 0x25dc6cf8e631623 0x2484567870f016a 0x3b2e7678ed508b2))) (q (q (w 0xa7c3048dbb1239 0x35c07287249b77 0x275c5b181db1b76 0x3b5414f8ecb01f2) (w 0x1fbc42849d79d9e 0x275e4eb8ecf1daa 0x13ec1b18d1d1d11 0x335c07c81130fe2)) (q (w 0x2c426ddc8351062 0x2c4623983a1169e 0x1c3c05a89771cc6 0x3a2622c8921159e) (w 0x1c9440a898b111d 0x13ec0a7807100d6 0x77c5b08b8c9317 0x12141e288910c0a))))))) (q (q (q (q (q (q (w 0x1c94380806b1262 0x2d406b80e508ee 0x13ec4448d1d1316 0x3e40898e630fee) (w 0x7ea4c5c4591d12 0x27f415c81d704ee 0x275c4c58dba96c3 0x11ca4c5c01f0b12)) (q (w 0x2f944bb851b1472 0xa34669838b0e1e 0x36ec4c5885114e6 0x7c22c858913ae) (w 0x262e27d8ea08b13 0x1ebc44081050fea 0x203408287c693af 0x275c14f89751d46))) (q (q (w 0x198c66b8eab01f2 0x275e00f858908b2 0x1e9406d80eb0ea9 0x41433187e694e7) (w 0x7c4eb87ad19ae 0x2a3c75047e78b12 0x1eb422c86630f8e 0x13ec309875b12ee)) (q (w 0x162466b81130f4e 0x1f9e00f87e71d9a 0x28ea4ebc29f1a09 0x2e3a5f2c3a1169e) (w 0x2f965f28d9f1d46 0x134c06b800d0e35 0x29646e284f709da 0x212c14f8b591022)))) (q (q (q (w 0x15ac2994dbb9066 0x38fa744cb2d1b8b 0x34bc60d84ed113e 0xf1476888790c0a) (w 0x3a8644088710c52 0x12147508ea30e31 0x2f9423987011262 0x307439f4be588b2)) (q (w 0xa7c5ac82e303b6 0x24c42428ea10c12 0x35c07284770e02 0x11646dd8be5016a) (w 0x33925f2ccd701f2 0x27f44c3883b1452 0x212c3f884fb1a3a 0x1ff4514880299cb))) (q (q (w 0x2cb46e289069b77 0x2e3c46981bb078a 0x3a2432c4dc58742 0x1ff46dd83c50376) (w 0x33946e2898b08b2 0x11cc24280b50742 0x1d644bb893108ee 0xb1408986130eb6)) (q (w 0x116466b80f917ca 0x7c2c487e70cc6 0x181418888668cb3 0x1d644988485116e) (w 0x198c22c86590c26 0x39ba188c01f0b12 0xe2a2c4c0cb019e 0x2f644d5465984fe))))) (q (q (q (q (w 0x168e08280f90b46 0xc440c385891d01 0x1f9e69184848b13 0xaa4065882702d5) (w 0x11dc18885890cc6 0x184c3ad897708b2 0x224459787e28b13 0xf145148b4d1b72)) (q (w 0x271a413c459077e 0x209c3f349ab9446 0x116475a8eb71d76 0x1f9e18880cf003e) (w 0x9e404d84d50019 0xc540b381690712 0x34740c58657087e 0x1f3c27d83631362))) (q (q (w 0x1bd204dc8350fe2 0x2254311ce270c46 0x26c75d84731452 0x3e40898931090a) (w 0x184c66b875b0eb2 0x7c22c87e7052a 0x33c05f813d034a 0x1f9e52785890622)) (q (w 0x3ad464d8ca51055 0xc944158898904f 0x3e4089809b1c7a 0x33c3f3882719ae) (w 0x196204dc311003e 0x26c740465986ba 0x116444a84728137 0x209e74b884a8fcf)))) (q (q (q (w 0x26c606788ed1101 0xf1415380cd0fc5 0x1c6426b87db0022 0x26c46c1814f00e2) (w 0x2d433180f9104e 0xa0c2e74719819e 0x241a4d8c56f0b66 0x234c27d83c51d0a)) (q (w 0x135c16283bf1712 0x121438c8663104e 0x116430987591262 0x33c00f809b19ae) (w 0x3ae2413c5890622 0x1f6c31484fb078a 0x44c41387eb0f96 0x121433180cf0e32))) (q (q (w 0x116430987591262 0x162404d801f19ae 0x34749409b8622 0x16260068e3e8623) (w 0x1c6601082ff127d 0x1d6c4bb809b08ed 0x87204dc4590c26 0x27ec47f482786a6)) (q (w 0x254c1d780b508e6 0x1c3c62f8977101e 0xebe42684591242 0x220c0898c5f101d) (w 0x21a476283af166e 0x26c44d884d003e 0x271e5b98b90875f 0x3342fb856f1071)))))) (q (q (q (q (q (w 0xefc1e2890913f7 0x25dc4e34b2f909a 0x220c59784850e1e 0x33dc31149c788b2) (w 0x43c14a88c10fce 0x24c4242875b12ee 0x11644e386130eb2 0xebc66b80f911aa)) (q (w 0x25dc23b809b003e 0x188e22c86130eb6 0x1f9e74d8b5716e1 0x8411283a7127d) (w 0x25dc4c882b108f2 0x43c3b1875b0cfa 0x220c14a861304a2 0x188c48d8ddf0fce))) (q (q (w 0xebc66b80f911aa 0x213400f84591136 0x2dda1d7c09b1182 0x188e1df83c51d7e) (w 0x23524e3c29f0199 0x10ac5bb4b2f8136 0x1d6c4bb84730742 0x213459783c51212)) (q (w 0x184c3ac8931090a 0x2d3604d801f08b2 0x1fb433184d71235 0x2d3443483af019e) (w 0x6a429943af8136 0x15ac28b89911723 0x188c5bb89091106 0x11e41d08b2f078a)))) (q (q (q (w 0x25dc4988485075e 0x1d8c3ad87590cfa 0x21345a688690c26 0x7e22c801f0136) (w 0xfa204dc24903a5 0x2c9465c41d38752 0x25dc23b801f016a 0x20d441886130eb6)) (q (w 0x270c3ea43af88b2 0x149a311c86b1132 0x7746d649c38b1e 0x59e0b38d96965f) (w 0x2225a6c65d003d 0x5dc1c1841f0516 0x2bfa0b3c16706aa 0x1faa20fc16709ae))) (q (q (w 0x6cc0dc841f164a 0x1f1a20fcbff0586 0x2d420f80c5164a 0x2264062882a883f) (w 0x1f1a20fc41f0f62 0x34ac4404be59a56 0x326e1d78b4d166e 0xebc5a6841f1d01)) (q (w 0x107e240801f0c86 0xb74098812b0e49 0x1cf44fe81d506d6 0x76c7194ca5973a) (w 0x13a627487ac99cb 0x3a0267bce071d35 0x2d3420f886709d2 0x326c7668be4883f))))) (q (q (q (q (w 0x13a620f83af169a 0x2d4062865d0c45 0xbdc10e46239d9a 0xb7439281d50156) (w 0x6cc1b280bd19ca 0x329414f8a3f1782 0x27f41b289c48157 0x3e40558be5865a)) (q (w 0x367c56b40ab959e 0x16c0fd4c9b90d6 0x63c0ea8277027e 0x39fc37589fd0572) (w 0x1c3c34989771936 0x1fdc08289210e2a 0x188c5a688990156 0x13a43d88ecd10d6))) (q (q (w 0x107c1d7801f08b2 0x197476088668157 0x3b34427885102d6 0x18c42b44e98f5a) (w 0x248438a8693027e 0x66467b87f3020a 0x2efc76087890fa2 0x213c2748b4d10ce)) (q (w 0x2ac42887ad1d9a 0x2ae1d7801f083e 0x12046958c5f15fd 0x2d3400f8643083f) (w 0x47c0a744e9875e 0xa8c392462380d6 0x1bae16182bd0372 0x1cb42eb858f0a55)))) (q (q (q (w 0x2c4441187070886 0x208e0fb81a908b2 0x223c50a82bf00b6 0x46440a82a3029e) (w 0x22440e58b3e9623 0x53c3d481fb01f2 0x2cfe13b80710372 0x9dc59f8b110e49)) (q (w 0x21ac37589fd0c92 0x11643118ca51112 0x226400f84e70fee 0x3b1c50a4b11969a) (w 0x18b410e4b3f8742 0x22442c787a90c82 0x6ec447852d0a56 0x33fa295c1a90366))) (q (q (w 0x17cc1508c411b92 0x1cb45b0852b0576 0x11e43808707139e 0x1ac4448645167e) (w 0x2d406b80e50e4a 0x13a45a688991622 0x7c05583af08b2 0xe3413f835489d3)) (q (w 0x263c5b5427f870e 0x18b619383170a57 0x19744334b1184fe 0x21443f98b1116c3) (w 0xebc00f84e709d2 0x209e1ac882689d3 0x6ec483870d11f9 0x326e0fd87a90352)))))))) (q (q (q (q (q (q (q (w 0x23f403888150e7d 0x2e2464d806b1686 0x2cdc1c58b6b04be 0xc4c56888d3131e) (w 0x2d341278323063e 0x326e1d780ab09d2 0x21ac3fb8afd19a5 0x1bac39e8a150c46)) (q (w 0xafa375c4591a5a 0x2054151888f1046 0x16c038806b0e4a 0x372466b80f9029e) (w 0x2264375831b167e 0x13a464d8889169a 0x30ea375c3af0156 0x27f41018dc90b8a))) (q (q (w 0x77c3d4856f0aaa 0xefc44483c51122 0x22640358b3f12ce 0x35c0728b4d0e4a) (w 0xebc64d86eb016a 0x722055c4e90156 0x1bae0fd82030aea 0x21744ae85750b9d)) (q (w 0x334c38789771452 0xe2c4278b7104ce 0xa3465387f3071a 0x215c32e88671622) (w 0x13a4055885108b2 0x38ba055c01f075e 0x32433b43af8752 0xd9424844e98176)))) (q (q (q (w 0x208e1b589c48923 0x27164fe825903f5 0x2cfe0ef856b0401 0x2ae00f86610155) (w 0x30ee4068ca70fed 0x326e4488cf7120d 0x326a652cb1110d5 0x33fe1df83c513f6)) (q (w 0x53a53cc45914f1 0x1bec4444d97816a 0x1f1c67b87b09b77 0xd9451a821c9b8b) (w 0x381e330801e9bbf 0x389e50a8cf7171d 0x336c0b283650315 0xe8426b8b8f0e7e))) (q (q (w 0x1242717cd830242 0x1f8466d8eaf03de 0x1c41d08e2f0fd6 0x2ac05a80cf1b2e) (w 0x4841d38b4d09ba 0x152c64d4e2f94f2 0xd9424886d30396 0x1c044e7812119b6)) (q (w 0x389c67f8e2f08ee 0xe8422c86610c8a 0x7c53c8121169a 0x29e43308dba94f3) (w 0x198461d4a79803e 0x7c2738a79169a 0x30ee1468a2694f3 0x2d3444086611949))))) (q (q (q (q (w 0x7c2738a790fea 0x1e9c3308dc494f3 0x2ac187801f09ce 0x32965a68a7908b2) (w 0x29e4652830f0f5d 0xe1a187c0ab08b2 0x2d541ad8a7996e2 0x381c4198121106a)) (q (w 0x61c3f88b4d1096 0x7c26e84e7061e 0x329c50987ea830f 0x1bee37d880c861f) (w 0x2d564358d3b1101 0x1984187882b1229 0x7c5278477019e 0xc3e22c80ab169a))) (q (q (w 0xefc43c856f1c49 0x24c44388485078a 0x2dc423b82670e02 0xe2c0678327062e) (w 0x2d5414687d3071a 0xc3c440866110d6 0x2ac00f8459169a 0x8940d84187830e)) (q (w 0x20d4653884a861f 0x61c41986610cba 0x2c444694187803e 0x2d3641d87fd1112) (w 0x19240968473075e 0x116412884df09c6 0x1d6c4bb82c5091a 0x184c3b186d11146)))) (q (q (q (w 0x197433081870156 0x24445a64b55803e 0x2d5450c847308ee 0x24c445186610cba) (w 0x1d6c3ac86d112ee 0x184c128848d0ec6 0x2ac0c382c5052a 0x243a00fc459003e)) (q (w 0x198432e88931a56 0x7c430801f108a 0x7742a389008157 0x61e2c185810396) (w 0x224c3318d6d121d 0x137443d8913058e 0x7c43080ab108a 0x25340c38b0084a3))) (q (q (w 0x1d6437a8931139e 0xb1e2c185850eb6 0x228e3318c1d121d 0x2c6416f88930e06) (w 0x224a488c29f0c12 0x3e45b18b591146 0x61c39c8a071242 0x211443d82511222)) (q (w 0x7c055891310c2 0x198c731889284a3 0x2ac4898861108a 0x91c4664739803e) (w 0x1d6469789cf1202 0x160c2c086131147 0x243c05589130c52 0x1374488c01f0e72)))))) (q (q (q (q (q (w 0x44c4c588069603 0x243c055891319ae 0x21841288b010e72 0x3b4444f498b803e) (w 0x243c05589131222 0x35c37f88450e72 0x1f04430898b01ca 0x7c1288b011d9a)) (q (w 0x3a6c4ab8aea8157 0x184c486875884a3 0x18a44514739852a 0x198c4898613121e) (w 0x7c2c185810cc2 0x201c67b890e9147 0x2a12486c4e70cba 0x61c39a897716e6))) (q (q (w 0x224c611890f1632 0x33b42f9873910f6 0x228c449890d1226 0x1ce443d884509ba) (w 0x61e00f84590156 0x18243ad8eb3058d 0x161433089130c26 0x1ce443d88450b06)) (q (w 0x61c00f84590156 0x1974653890e830f 0x2dcc1868980858f 0xc943f28c971147) (w 0xb1c48985850afe 0x1ce443d81871126 0x7c42280ab08b2 0x2ae0fb8156803f)))) (q (q (q (w 0x22ea0c3c12102a1 0x2d7a163c1310256 0xfa22c2cc9312da 0x3143e247398dde) (w 0x293439e490d8fd2 0x18245f382df03aa 0x2422488c29f1232 0x23fc46a870d1572)) (q (w 0x2d2416f80f906da 0xaf40d48a4d03aa 0x367c48886031402 0x155a488c01f053e) (w 0x15dc4e4495795ba 0x26063da8b5892db 0x217a0e8ce7503a1 0x237c394498b872e))) (q (q (w 0x292a542c29f14b2 0x29347694b01990e 0x6cc6ea8ae0969b 0xae615c89c496ab) (w 0x1f61d6807d1309 0xeb60d981b91301 0x35c3da8d051175 0x494079498181ca)) (q (w 0x2a5a4e2c0a9000a 0x2c02611c2bd13fa 0x144c56f4b01853e 0x15e413b8e1a95bf) (w 0x325e71b8202990f 0x22ea4c0c29f1301 0x2702652c119023e 0xaec15e81a9016a))))) (q (q (q (q (w 0x247c4d1816699af 0x16dc2a941678642 0x33de26487909347 0x33fe28784d50892) (w 0x1e42682cd3708f1 0xfa269bc44b08a2 0x36ee3788d6d80b6 0x6a40e5871103f6)) (q (w 0xf1438685851926 0x9dc519856f120a 0x146c00f84590b76 0x9dc5194dc5874e) (w 0x288c5e84dd58b76 0x13543c84bd1843a 0x381e67f84f709da 0x11e4533ca671289))) (q (q (w 0x286c5114e2788b2 0x33d667a8d0c9c5f 0x299a719c19b14d9 0x1f14533c4770336) (w 0x38f63f48459121a 0x34f61468d3d0cad 0x1612737c4f90f21 0x1ea4482870d03e2)) (q (w 0x17520f8c27708b2 0x24142db8e251962 0xafc0d481f70e1a 0x1ac45d82a301ae) (w 0xc6c13b81f100e2 0x7c6468848113fa 0x7c415081ed0575 0x279471285d50aaa)))) (q (q (q (w 0xefc482856f0b6a 0x1c0449884891926 0x1e4422488d11452 0x7c622c84c709a6) (w 0x9dc0fbc5bd0ba5 0x22ea658c9fd0c7e 0x39d606b80e5012e 0x13e42248cb115e2)) (q (w 0x135c26384d30f22 0x24347194af1922e 0x1e4273fc7c50fd2 0x25945144e8189fe) (w 0x9dc25d496588b2 0x2d3c52685310832 0x6ec07082c3165a 0xf144684b4f8aea))) (q (q (w 0x3a2602488ba9d0b 0x2412749c8090d95 0x24c459f84891d0a 0x2a3c45d870100d6) (w 0x11c45a7886f01ca 0x205431b81bb08b2 0x53c03888ba967f 0x15d42984ea18c46)) (q (w 0x299410e4eab8b32 0x3ace20b83ba94cb 0x27f46d48b2b14c9 0x2996100820504ae) (w 0x382a75ac3c514d1 0x1ac3a14eb78af2 0x1c4035873e9d73 0x3afe6ec85309d77))))))) (q (q (q (q (q (q (w 0x3b060708a4d0585 0x2992294c72f0a51 0x72c100472f8376 0xf942d48a3094cb) (w 0xfca518c3c50a5a 0x391c38a44e989d2 0x8143498a509c8f 0x37240d4870b0336)) (q (w 0xc6c67d847910d6 0x335c55587d30646 0x15e46a485ed09ae 0x144c3d783a708b2) (w 0x186a528ce6910f2 0x31458b461b8bfe 0x42c22c8e3299af 0x3b1469588889d8b))) (q (q (w 0x3b1666b84d70fb6 0x3522544c0c51511 0x3b1e0dd82bf0bda 0x14cc29880311bb1) (w 0x17a42f682bf0063 0xf340e787129bb3 0xa840d9821c8e27 0x2934765c2bd0586)) (q (w 0x2dac11a838c9d9b 0x22dc4998c929d9f 0x2992499c85710be 0x116438685850352) (w 0x299626a800e8b0b 0x2bbc2394ed38992 0x14bc0de8eb295df 0x17a476bceab1dab)))) (q (q (q (w 0x146c31b895d19d2 0x12d4703495d8aee 0x38f448c848108e2 0x30bc0a24e3d803e) (w 0x3b660de83ba985f 0x22da76dc6f107d5 0x34340e583bf0ad2 0x1c04368893105a6)) (q (w 0x2e322b4c10b0e16 0x197c44b4c47988e 0x1cdc3bb8aa29dbb 0x16ac2428711140e) (w 0x3a8a1e5c3cb09c6 0xeb415f4ea39302 0x7c32f89191302 0x2cdc44b43ad853e))) (q (q (w 0xeb600f83ad1303 0x6a428983a70a51 0xa7c6cf82bf11f6 0x23ec1d389668a53) (w 0xae44058ebd09ce 0x1ac1718b550922 0x35c45d89ad03b6 0x11641e28529016a)) (q (w 0x1ed44e38905053e 0x2464468801f1bd6 0x1f141d689171d46 0x37da15cc01f10fe) (w 0xae615c83ad841a 0x1c0a294c3a711a1 0x26b616f836d169a 0x202a4c0c65f1301))))) (q (q (q (q (w 0x2d3607c810512ea 0x3ac45d81db1359 0x182414f891101b6 0x2342488c01f1232) (w 0x16c5d6890515ca 0x1fa4486819b14de 0x398c44b8b4d1222 0x4f422c89811232)) (q (w 0x270a488c29f003e 0x2414320872d0a26 0x11dc4e388b30e0e 0x6a40d980f30152) (w 0x1cf451f8bc111f6 0x243414f84711d7a 0x26b62248cb09303 0x131c26987911302))) (q (q (w 0x21fc488891709ae 0x244609e801f08b2 0x197c75b49819bae 0x41462f87f49387) (w 0x4f43bf8aab15ca 0x21e443889c310d6 0x26064888e691302 0x15dc0dd8dd90c2d)) (q (w 0x21c452888771387 0x24444c08dd71102 0xae623882b9027a 0x17cc0898c691015) (w 0xafc1088dc50bda 0x244600f80e11d82 0x273c2f282c916bd 0x2bbc38087090c72)))) (q (q (q (w 0xe9c2898a2912ca 0x15d42b788fb120a 0xb2615c801f08b2 0x244476681b31ba9) (w 0x244600f88fb01c2 0x144c518858f15dd 0x1bc438089cf074e 0x260622c8a290e0e)) (q (w 0xa845d781d906e5 0x194c6978a9709f6 0x29462d986050f66 0x17346d9844318fd) (w 0x26fc45d858f03be 0x294405a80e501ae 0x1dc44c089050b66 0x28a438387090de2))) (q (q (w 0xe9c48887e9060e 0xb1400f845911f6 0x8123b8c3790c6e 0x1ac56983691b92) (w 0x3942f7839f1016 0x21bc6ec80310226 0x6ec40a8b4f167e 0xde423882c90ee2)) (q (w 0xae432f89190c6e 0xae471e801f11a2 0x15d474142c98cbe 0x1c3c4bb8a2911f6) (w 0x202c27381131242 0x398c1278c5f1232 0xb2444b845911a2 0x2bc2164c01f0572)))))) (q (q (q (q (q (w 0x7c4089880b1482 0x7c48b8459074e 0x1c4035839e8ee3 0x20542ba872f1d56) (w 0x34bc48248158376 0x23ec5a1896509ba 0x23ea437c629102a 0x7c48b88150ee2)) (q (w 0x244626b87e88ee3 0x290600f83a71aa2 0x3abc01484d30775 0x23ec0dd85750e5e) (w 0x23443b887c51482 0x1cbe00f891708e2 0x162a0a9cb5302a5 0x34ac44b458b8b7e))) (q (q (w 0xae416489170e5e 0x135467b42c9803e 0x13b427b87908e5f 0x29062838e808ee3) (w 0xc2528c2770ba9 0x1612578cd2d1656 0xf1447e8b8f1ada 0x234c64987110de2)) (q (w 0xc47634b3f88b2 0x17a459f8b4f8376 0x241c6a4810b0af2 0x39a4238865f0f8e) (w 0x2d3c2c64b3f841a 0x2354649870f12ee 0x17f470687c90216 0x116423886170bd2)))) (q (q (q (w 0x83459f85790b1b 0x2d3e10682c8967f 0x1c425a9c9810f7d 0xf1464985851b76) (w 0x11645a98d510fc6 0x42c5a94b55874e 0x3b143db4b5396aa 0x135c2bc8e6916a6)) (q (w 0x23d454d87e096a7 0x135c5a988c90f7a 0x6ec7554a9b9cd2 0x35242f48a9b16a7) (w 0xae41648b3f169e 0x2cfe0cd8eb49537 0x2b3c2738c5f1009 0x42c3bf87e3018a))) (q (q (w 0x2d3e4c087bf1122 0x1dfc0858b690fc1 0x2d3c44787bd11ea 0x2c2c0cc8a6c969f) (w 0x1f6c0628acf09ce 0x1edc444810b0efe 0x116423889c3169e 0x8342c685791cd2)) (q (w 0xe9c577458d8af2 0xb242c682b88eff 0x18c56042b99536 0x2a6e2fe8d488b1b) (w 0x2b0600f8dd710c9 0x217c499805b0b09 0x28e442e885708b2 0x1bac54685d48b0b))))) (q (q (q (q (w 0x844133825f190e 0x2ab43e88e130716 0x1c3c38889770de2 0x39a442f88b71926) (w 0x1eb4560884f0216 0xa342bc833b10ae 0x219422c865f10a2 0x2a6c4344933803e)) (q (w 0x219c00f88651266 0x18c3c449338572 0x25740858584951b 0x11c4734820d0f5a) (w 0x21946eb884f0af2 0x392c1674585803e 0x1c5438886d10e6e 0x1614499495d9926))) (q (q (w 0x134c74542b98572 0x16941aa4585898e 0x18b4499c641070e 0x37a470d88ba8c5b) (w 0x12440668283054e 0x325a248c1dd0242 0xa944a184371b92 0x2b060ee80cd13f6)) (q (w 0x50a577c1ad1375 0x67c3cf4b0b80ba 0x2d560c88696969f 0x254a5b4c4e3075d) (w 0x2ebe36289538e12 0x17a42994c5f925a 0x47c08c874298d3 0x7745af890498ff)))) (q (q (q (w 0x15c44654c878396 0x2b7656e839a992f 0x7aa658c9b91c59 0x4c439f4cf784ae) (w 0xd146e64d2d8256 0x35b6368889c9aa3 0x11e26ddc5770c29 0x9245f5451f8a3e)) (q (w 0x28826e2c89d05a2 0xeec286894119b6 0x28860b284d50312 0x7c6eac65f122d) (w 0xa0c4d5854a9bd7 0x8140e581d505b2 0x23ec2ba81bd0402 0x324c388873712ca))) (q (q (w 0x11645d68905078a 0x234407c8609003e 0x37ac48c87b500e2 0x26ae00f87c5112e) (w 0x23ea2e4c4fb0b91 0x7ec2ba81a919f6 0x35445d81db1bd2 0x1fa406f814f016a)) (q (w 0x11645d6890516aa 0x2d5600f8a0b0506 0x7c1d386ed190d 0x175c22783ba8ddb) (w 0x1bb447d859d19b6 0xb8c48281f3078a 0x1ac45d82a7019a 0xa0c5aa805b00e2))))))))) (q (q (q (q (q (q (q (q (w 0x202c505860908e2 0x245c15c801f0b92 0x7c44b8deb1232 0x7c3e289ab11a2) (w 0x17bc1ec85508ddb 0x15bc69785b30ff2 0x146c4b289050c0a 0x25aa4d5c01f0902)) (q (w 0x6f465982050506 0x1c44d588fb0aea 0x7c27d8ca5023e 0x2f7c23949ab81f2) (w 0x13942708977140e 0x25446e686cb0d9e 0xc0c22c8bb3068a 0x282c4d5880a9417))) (q (q (w 0x246448b88b90572 0x7c43f88971bd6 0x2d566588b729357 0x26ac4684bdf852a) (w 0x26ae00f87c50dda 0x359a51ac3691469 0x28a44828707078a 0x188c02d8a210ade)) (q (w 0x2d46cb8ea11abe 0x336c47d83a71a96 0x116423880df0776 0x33fc00f84d51016) (w 0x13ec68e8a35043a 0x22e4505801f1016 0xa546f589190606 0x1bb443f8bdf0fd2)))) (q (q (q (w 0x116415c8917112e 0x23444d5801f0f8a 0x197c48c4623803e 0x1fa24d5c01f0ddb) (w 0x32c22c8e331c0e 0x11c409e8481096a 0x19542f98b4c9443 0x41440584fb06de)) (q (w 0x38f443f86091442 0x26ac32182b9027a 0x225c3118917003e 0x15d41fc4623803e) (w 0x19f415a851d11f6 0xa5438587010ea2 0x8f40678b731146 0x2dac76787e910fe))) (q (q (w 0xe3417c8c3b1cfa 0x27ec48243f9851a 0x26ae24283bf078a 0x1c04567893101f2) (w 0x284c3f480cf16e6 0x112471b49fb88b2 0x15bc3d48e250baa 0xb543268543120a)) (q (w 0x281c36886f50eee 0x99c49087150e1e 0xddc14a81130422 0x202c27389fb10fe) (w 0x120448c862107f2 0xe34177801f08b2 0xb56146838b067a 0x26c41fccae51209))))) (q (q (q (q (w 0x1fa411e8113019e 0xc94492880b10fe 0xe2c16a89a70fde 0x2344146801f071a) (w 0x7c48b82b9003e 0x13e439742d58c46 0x19246b6462399fe 0x1c2c0bd8e8e93f7)) (q (w 0x116423b8acf14da 0xb52510c1050196 0x197c4444b4d9bae 0x365e32f87b09967) (w 0x11dc38589fb159d 0x116432f886b0216 0x8346cb82b90196 0x317a4fdcb4d05aa))) (q (q (w 0x226c44180cb0606 0xae45a689fb0f92 0xf3a4fdc2d5041a 0x25ca1e7c4d50ff2) (w 0x12243df8973877e 0x8a40d04de99926 0xabc31e833f0686 0x19f43b582cf170a)) (q (w 0x37a438a870f0da2 0x146c181829508b2 0xa463d41a181a2 0x16741dd89b1000a) (w 0x2e346e48cdb036e 0x1f5a1a1cd1d146a 0xd0c07c8de90342 0x17f42bc8471079e)))) (q (q (q (w 0x1e9426a8303052a 0xae46eb87af17be 0x13ec16a820d08b2 0xb5410687b10f6e) (w 0x26c44b541a193f6 0x340c2c78a3110f2 0x352c37787350bc2 0x116443b8a3b182e)) (q (w 0x25cc43c43438196 0x2b341e7cc930912 0x1cd412347d788b2 0x21e42d48e790a22) (w 0x26c42e783a10a62 0xa0c66d81b70b3a 0x1f5c07c8d1d171a 0x15e427d83430196))) (q (q (w 0xb5462f8dd70bfa 0x24b21a1c2b90196 0xc0c1a188710d62 0xae40658dd708b2) (w 0x32c62f434385aa 0xc2c7498dc48faf 0x21ac14a810b0fae 0x375c0d080cb0686)) (q (w 0x190c16a82b902f2 0x282c3db41a193f6 0x1ec43d38b4d0f5e 0xb5410682b9034a) (w 0x6540a043438342 0x24c41e78a3a92e7 0x504346868b1cf2 0x1f5c3fa8105032a)))))) (q (q (q (q (q (w 0x1ff21e7c0cb08b2 0xf3c06588711766 0x288415c43cf8606 0x2d341e7886b0fee) (w 0xae44fd81a10686 0x340a0d0c2d50af2 0xd0e2898a310b1e 0xd1c1e7ce931139)) (q (w 0x282e33586ca93f7 0x11641bd8a3b913a 0x11643eb8a6d0196 0x22045a6c10b0196) (w 0x2e1610687c71bae 0x226262fc2950fb1 0xb5415c81a1170a 0x256450487d88343))) (q (q (w 0x1c2c1bd8d6c9413 0xe9c3eb84791c4e 0x24f25c2c0cb08b2 0x28c249ec195068a) (w 0x15dc30b4a318af2 0x37162ce85d69adb 0x26026f4c20d0f7d 0x258c63a49818af2)) (q (w 0x26047348de89bd7 0x37a61338a329303 0x55405a805b14c1 0xb526fbc4b31aae) (w 0x7c4c0896318ea 0x163c6a3498185aa 0x228c57687c31a8f 0x1bc4385867d061a)))) (q (q (q (w 0xe9c23c87070e5a 0x39a412887e28f87 0xe2c1088de895db 0x39a43f14de99c26) (w 0x32c22c86210f86 0x35223e1c579051a 0x37a41a187c31c1a 0x273c28d8579051a)) (q (w 0x11e438386f10e02 0xd0e0658459074e 0x9240bd830b17d5 0x3684496892105a2) (w 0x1b4414a810b113a 0x24c4385867d0d26 0xd0c0d047c38e02 0xd0e15c898105aa))) (q (q (w 0x24b4703cb9710e1 0x2dcc186870b0cfa 0xa3422c8de90fb6 0x146c16a81a10af2) (w 0xd0e1a182b91302 0x3b6a4c0c20d0f79 0x1754388805b0886 0x99c4ac8de98406)) (q (w 0x384c1c587a704be 0xad24acc28d1876 0x163c33e85310352 0x2dcc18688a30e16) (w 0xf144ac816b0f4a 0x8343d787bf052a 0x39a46eb82a908b2 0x258c2bc86170bd2))))) (q (q (q (q (w 0x25662bc861d003e 0x2564310833b0f91 0xae42bc89810ab2 0x25661a182d50342) (w 0xb3a4c0c33b0f79 0x42c74987d7166a 0x375c43b8e3d852a 0x37a45524e4b8196)) (q (w 0xe2c3fa825f04ce 0xf141468c3b1c26 0x14c476787f49bd3 0x228c572858f020a) (w 0x116443c8de90fa6 0x37a614686210196 0x3a4c17c8bed1139 0xa346f48bed8fae))) (q (q (w 0x185c2f482b90196 0x392c2bb8dd71cd2 0x25641a182d50342 0x32c5f64de98572) (w 0x375c71e88709c97 0x32c16a81a11bd2 0x3a626f4c2b912b2 0x324c24285a309ba)) (q (w 0x21dc73488f5078a 0x2dcc38087c31262 0x116447f83250fc2 0x38f470545a386f2) (w 0x168e06585a30aee 0x15dc30b85fd11a9 0xae46f485a31192 0x25641a182d50342)))) (q (q (q (w 0xb5410687c68687 0x2a9437d45a38686 0x1f0e4698e69120e 0x220444e8b351259) (w 0x1b4433e89310f86 0x296a3e1c70b0e02 0x31a414a81a9175e 0x15dc6eb86171102)) (q (w 0x1f0c23c83a1171e 0xd0c16a81a108b2 0x168e15c85a30196 0x241c37d81051925) (w 0x1f0e46984591cd2 0xb44124822517d5 0x24b45228dc312b3 0x220414a810b113a))) (q (q (w 0x1a4c33e89310f86 0x11e438587010da2 0x11641928b8f0fd6 0x32dc3e380cb06f2) (w 0x168c48d85fd1ada 0xae41a182d50342 0x24fc00c83e88343 0x352c38382ff0de2)) (q (w 0xb5614a89bb08f2 0x6c21a1c0930149 0xbfe15882b305fe 0x11642d1ca0b059d) (w 0xec457747c3852a 0x282e42a89209377 0x1a343878d4d0285 0x36e44824aef8212))))))) (q (q (q (q (q (q (w 0x35362448c93077e 0x32c158871914b5 0x1c45d689188e33 0x2b0440587b509ce) (w 0x324c482856f0922 0xe9c23c87011262 0x2eb622c848111a2 0x27064e085e10569)) (q (w 0xa5422c83470b45 0x37a606789108b47 0x382e00f81a10572 0x39f626384d30f21) (w 0x382c00f8bad0f89 0x1fa43588e2c975b 0x21fc740c29509ae 0xae422c8e0b175a))) (q (q (w 0x202a5d6c01f0342 0x225c5888e8d1596 0x3a0e00f8de89597 0x172c05e82ef0c81) (w 0x7ec10082831b92 0x1fa418089c10352 0xfa416e805b09ae 0x19f44e786f1190e)) (q (w 0x11e438587010e0e 0x3e422c88d1074e 0x7c5658e830906 0x352c1808910817b) (w 0x21fc14a85290b97 0x2eb474180bd1383 0x68415c84591596 0xa543c740bd803e)))) (q (q (q (w 0x2eb626b81a08f1f 0x14a64bb852908f1 0x7c22c89210e1e 0x26aa643c0bd1c16) (w 0xe9c23c87011262 0x3e446889ab88b2 0xae422c89c1003e 0x321c00f80bd0342)) (q (w 0x306c3c840bd9c16 0x270630484c709a6 0x1f9c405811310fd 0x3e405e88971622) (w 0x2f600f81a1190e 0x29da19fc33f1c71 0xdc630285c106e2 0x35323e1c3450f85))) (q (q (w 0x234400f8459159a 0x2f447d801f10fe 0x11647058e81003e 0x1f9e00f81a10572) (w 0x17341b2843f0319 0x15d42cc844913ca 0x134c53bc79113cb 0x2464273880b098e)) (q (w 0x321e00f84dd11f6 0x5f40b9898308ed 0x1fa440583010322 0x37a464384d70b92) (w 0x3e400f845910fe 0x1a8c35882fe9307 0x172c46883a90cea 0xa5408a810f1c16))))) (q (q (q (q (w 0xae422c87e71306 0x68405e87c51172 0x33c3f445cb803e 0x241474284848fcf) (w 0x173438085b51262 0x1e44067844908ee 0x135c26384d30fd2 0x7c22c85750b32)) (q (w 0x321e1d08d4a9307 0x2d5626b8b550fd1 0x172c4c14d4d852a 0x68405e88fb0572) (w 0x1f9c56740bd803e 0x2ef443f811309ae 0x225c5658b111016 0x7c0d082b9017a))) (q (q (w 0xcc46e48d8a817b 0x37246c4431d863a 0x15d42cc831d1b2a 0xcc625a8622863b) (w 0x2f409e848108e2 0x139c71445cb803e 0x504294868c8c47 0x172c4058105032a)) (q (w 0xae405e80cb08b2 0x9bc1bf4529803e 0x6ac37483410d6a 0x1a3434889b50dc2) (w 0x6ae0cd83010196 0x5040a3805f199d 0x1f41f986b70356 0x66c18080cb08b2)))) (q (q (q (w 0x62202fc4df09c6 0x1c2c049869902b2 0x39fc23b879101f2 0x17c3cf84c709a6) (w 0x4f445c845909ba 0x1fa40cd83010196 0x1e4427c8e7080bf 0x120423884c709a6)) (q (w 0x39e4031867080fb 0x66c18080cb074e 0x4f403e81a082b3 0x234203ec0bd003e) (w 0x4146e1868d182e 0x1fa4180807d1016 0xae405e801f0a52 0xa944d1821c80fb))) (q (q (w 0x18341b282e70bee 0x4f422c8e7e8357 0x58c337869484df 0x51c0ba8173002a) (w 0xa5c38586930d32 0x3fc0848b5508ee 0x22e422c84df04de 0x66c15c83010196)) (q (w 0x5e405e8bad0fd2 0x21fc0d0846f1232 0x89c49f4015803e 0x51c15b81750032) (w 0x1c2c349867d0d32 0x2b6c07f810908ee 0x32c45c8459002a 0x66c15c830100fa)))))) (q (q (q (q (q (w 0x2f400f8bad0fd2 0x202c0828e7e802b 0x4f422c8bad002a 0x24b200ac01f017a) (w 0x282c1bd87150cfa 0xa540658e0f1242 0x1afc6d0407d8216 0x58e14a819b1c5a)) (q (w 0x68400a82279222 0x5615c80bd003e 0x5444b8bbd0341 0xcf450b426f803e) (w 0x2274496828b0683 0x664368867d0f3e 0x29b423b87e90e16 0x42c065845909ae))) (q (q (w 0x83e112820e86f7 0x684137837b10fd 0x5444b82b9017a 0x5840c140bd803e) (w 0x60e10687ae82c3 0x11643c78e490d95 0x9be0658dd70306 0x27841bdc0b51aad)) (q (w 0x684067826f01f2 0x9be05e82b90196 0x45438a86d10f1d 0x116413783af0766) (w 0x137c27181a5017e 0xae40658dd70306 0x2f400f8deb017a 0x143a137c2b90196)))) (q (q (q (w 0x33c4f045298966 0xd1c50580f906f6 0x375c0c1829504de 0xae40d080bd0196) (w 0x15e45cb887884df 0xf94223806486f7 0x1bbc34183f307d2 0x26ec33586690cee)) (q (w 0x1960d283af05aa 0x168c08a810f0906 0xae422c84e309be 0x150c50642d584de) (w 0x1b443bb86f50c9a 0x1c543878a070c4e 0xf141e58a1900ca 0xf2e10680bc80cb))) (q (q (w 0x2f46eb82d50305 0x5040cd88ec85ab 0x16d40478e3e888f 0x17540528cdf098e) (w 0x16c031878b051e 0xebc1f283e90886 0x2bbc22380ff0906 0x1fd4335868d0dde)) (q (w 0x15e41bd8b97091a 0x9bc0d080bd08b2 0xb5426f84e309ce 0x178428982fe86f7) (w 0x19d435186a91b6e 0x273c37883e900c2 0x1c2c38087070cfa 0x123217fc3af08f2))))) (q (q (q (q (w 0x42417f44479bae 0xdec1e28ae501fe 0x111c13782b908b2 0xb5426f84e3017a) (w 0x9bc15c82d513f6 0xbfe18089e085ab 0xdee14a83af1a96 0xea41d38677040d)) (q (w 0x189c17f8d4b1ab6 0x120e5668a1885ff 0x116417f837b0782 0x43c08a826f0342) (w 0xae41a382951416 0x282c08a810f00ca 0x375c0c18295068e 0x111c13782b908b2))) (q (q (w 0x19616a83cb017a 0x29c1ef807b1309 0x18c3c5828f08aa 0xc040cd814700b6) (w 0x1c3c24284d70fa6 0x15e45cb866b0d1a 0x120a087c07d08b2 0x43c0324183878a)) (q (w 0x2f40d082b905aa 0x7c6f5406584de 0x21c2087c065017a 0x43c4fd82d59bae) (w 0x2f413782b900ca 0x43e64b8e0680cb 0x9be26384d30b11 0x19d439a86a917dd)))) (q (q (q (w 0x6b472480ff0212 0x33ec1d3851312ca 0x3fe1e280cb08b2 0x2f217fc10512e5) (w 0x1f221bdc0651d6e 0xaa44d943cb9956 0x1424263851487bf 0x32dc3df85710c2a)) (q (w 0x1fb21e5ce0d0796 0x8343e44447819e 0x13742d489f68907 0x1c3c39a8a190a5a) (w 0x17f422c83a71c92 0x32dc4d944e3878a 0x258c30c45158552 0x14dc1808c868b47))) (q (q (w 0x15dc2d281b70f4a 0x353c27d8b8d09ae 0x282465b87a70f7a 0x168c1e284e30a2a) (w 0x11641e584830bfa 0x24221e5c295003e 0x163c51844839cd2 0x392468186ef0e6a)) (q (w 0x138e22c8513074e 0x68405e80650795 0x3a521e5c2b906f6 0xcf451d416382c6) (w 0x13740b185fd179e 0xdec1e580cb00fa 0x68415c845900ca 0x18446f54065817a)))))))) (q (q (q (q (q (q (w 0x1e9c0898ae480fb 0x1ef46b685e70c5a 0xae4154816b09c6 0x1ec469d8e690f7e) (w 0x1f610683ad00fa 0x1ff20b1c0cb159d 0x38f20d0c4e71622 0xeb615c837b8196)) (q (w 0x32c1d68b5d1111 0x23521d6c2b900fa 0x288440243cb9d1a 0x22443eb82f904fe) (w 0x39a415c807d075a 0x138e6eb87f4875b 0x145606584590305 0x138a2d1c5e71a91))) (q (q (w 0xb5428a84e71622 0xb5603e82b9075a 0x22245cb80ff12f1 0x184416a886b110a) (w 0xb5603e82b9075a 0x1e6c08283a70b19 0x2e5c5df88051bda 0x21e40878c9b15da)) (q (w 0x39a431b84591122 0x43c16a8eb6821f 0xeea03ec07d075a 0x1f441d410f800a) (w 0xe9c07c8df685ab 0x32441e2845912ca 0x1f416a87ab0676 0xb5403e8d0685ab)))) (q (q (q (w 0xeb602883d885ab 0x185c508860310f1 0x14565ab8a7889c7 0x2f3a2c6cd431249) (w 0x10ee31486530876 0x20c22e5c3231061 0xb8a30acce91786 0x18b60f486278152)) (q (w 0x81a335ce471241 0x391c64942078d56 0x20cc5ae883a8d07 0x1aa655b80cb1086) (w 0x1b8608284e70cd5 0xeba28ac35b0a29 0x14543f843af8722 0x18c34186e101f2))) (q (q (w 0x210c5df87871076 0x11640658ab70d52 0x145616a807d0c2a 0x414273818f15b5) (w 0x42c4b2883a8c2b 0x1f5c17c89328d53 0x139c3f886a91082 0x20cc421810b02c6)) (q (w 0x17fc2f382d500fa 0x303a354c5150c06 0xd3450546e18646 0x18543f846e989ce) (w 0x1b843e780b51266 0x20c419184d7057a 0x14542f385ed0d52 0x33c228ac2d500fa))))) (q (q (q (q (w 0x1a32354c2df145a 0x3140c781411012 0x1fc408284d70f9e 0x213431485fd1b46) (w 0x20d416a807d0a2a 0xe9c681407d80fa 0x249228ac8f705ab 0x344403e46e18b42)) (q (w 0x291429084788deb 0x1c54387867d12ee 0x32c22c810b1242 0x50c1f08d0c8a43) (w 0x20262b0883a8fcf 0x722476c6bf0285 0xcec3df4933864e 0x258e4b1861c92e7))) (q (q (w 0x157430889730ac2 0x25ce37a85ff00fa 0x11c44b98ab11301 0x1bd42f4807d0aba) (w 0x1a4c49887e692e7 0xe9c23c870b0e02 0x135c3f180c51196 0x1f422c88790216)) (q (w 0x25cc37a86030bfe 0x14840d083ca8fcf 0x215a0d0c8090ac2 0x202443881a11a56) (w 0x180c03e87e70ac2 0x21da0d0c9730dea 0x17a4238837b1562 0x25cc0d0855d0c06)))) (q (q (q (w 0x2c7a1bdc07d0dea 0x179c42088310646 0x2ac4695885c8a43 0x1f42ae84710a42) (w 0x1bd40d0837b0bd2 0xdee2ae8ab08343 0x2222290c82d10a1 0x17fc448807d0ac2)) (q (w 0x223a2ffc1a10dea 0x17a40d085ff06f6 0x1f603e84710dea 0x1e420d0c5b50b99) (w 0x44c374437b897a 0x16642b38a708bff 0xa542ff46e98a2e 0x7c05e88488deb))) (q (q (w 0x44c40547e780fa 0x33ac37085ce9013 0x1c52370ccb50b66 0x24840678d6f198e) (w 0x44c3f482f916e2 0xa3440589ed071a 0xa544248b111596 0x1f42ae8ca710fe)) (q (w 0x70c759482d8fce 0x219469588489243 0x25e603e882d12e7 0x386c2e785990391) (w 0x2dc452185b703fa 0xa341278327062e 0x1f9c2ae883b0552 0x1bd45de88789303)))))) (q (q (q (w 0x26044218b11100a 0x1574370884c9303 0x26162e085529307 0x72428b88d50c0a) (w 0x263c5218e1b03fa 0x93c193831716e2 0x260e154855d1306 0x260c4848e8d1085)) (q (w 0xe324c0c7e71302 0x260e4188ad918a2 0x14c4297892110ad 0x11c44c185170b32) (w 0x172c4c087e70aba 0x215a2e5c24f1302 0x172e4c085cb0646 0x172c42f8d2b1085))) (w 0x248429745cb9302 0x335437488409243 0x1303 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421964425521710937570674693505602948218884),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,74959636293042663605313601),(14,6247229765882061438279230744051718),(15,66527433515093),(17,792726454290980997),(21,792726454291046533),(24,8560320698774942154901),(25,70427898945374174525563028),(31,13208337187768711176199),(33,124824173590529663033212935),(44,59848580340445931772117127),(47,189339731141796069991736465670729181569470031313936409),(50,6235476935654773530689),(62,1139547600761561152),(75,549711271537546043973914738823),(77,1324114369768120326),(85,8597155608787969843348),(89,968373436358566035),(94,9150346227178059522133),(102,1040432131183288470),(105,207993875794555023565875363844),(111,761194658957279365),(113,689132662241525788),(125,10330559504839942021139),(127,17282053283483267678301883655629742105),(135,116561924366471),(139,116561924366473),(150,1396163717401862163),(169,65289890352962715876794501),(172,250089580302831024275963715601),(175,85837090770293658451419156),(176,389329884951174371177438964367626783047694),(177,3468379745757778092054),(179,7121258456903845126292),(181,810733705034899477),(193,31133308234822460973326356),(195,972878135497531540),(208,1062977070912110799),(209,12953452605),(210,548888),(211,8449424029661579591814),(213,70126220757663846895968406),(215,1315079681447600132),(216,1315106069726666756),(226,71335183677961894102401192),(227,108211478896886720403791879),(232,163424407381511098843497807876),(233,99135754514013029111234565),(248,42041865852465047077278588837382758422),(251,1062963875161702575),(259,162184811020387),(262,16711491737),(263,307041168638452088749129244700),(266,8781695134059420057773),(268,107598235323379625314820132),(269,130857722839185),(270,12483674284),(275,5132063684254342870624411389960217),(277,6715299436706505596949),(281,130305081458861),(290,886458763716739078921877053478),(291,108202919607636519910301769),(293,1396146124410445839),(295,12953551017),(296,106115154387101),(298,128452426897000134244352014),(302,864774699728445464),(311,139102046830646),(316,106115355779217),(318,9408654726441876037777),(319,106115489931423),(322,3456759802610970293228846808983953707041439748),(342,12544168813478311010341),(348,761165517469425716),(355,9150409306713055330424),(356,9150400305008204243029),(362,267426484283635822124312633364),(365,815235655193903188),(366,104465886920854),(370,99517413433477),(374,130870721258093759498174490),(383,10330568530181138620436),(391,1315106070867517444),(392,119860593524904),(394,106115557081245),(398,1139536613699035293),(402,140200685936797),(408,74961296977421099234164856),(409,140202632208556),(410,1135012671898681500),(413,16712007833),(415,14905446628856175190060),(416,106114683756605),(417,7674777876553733906568),(424,16711868585),(426,106115691282591),(431,13208364209916567396422),(434,105015642783903),(440,1148557008703971487),(442,5152348602382944499075917903282326),(445,1117015316960477304),(455,80273342496835),(459,17114800359),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(470,117661570228367),(471,262470492295739760873408970758),(473,12617964804669790674951),(477,116561924366468),(478,125358017388676),(485,1139516819939246152),(487,26297272802364132197343252),(489,74357129229057803783684231),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,126458200121478),(495,1139494274313134101),(503,756690507694350397),(504,119860593524808),(505,15053020595190753755202),(507,112709740839044),(508,614087777147786895119528149012),(509,113809252466820),(511,972878135497531528),(512,120406322233476),(513,63475357754257671850197139),(514,13208413748962578186278),(517,15385052987366054699085),(522,130857454641328),(527,76773910803985854089650263),(532,13208337187768711651407),(533,1040457421158785193),(541,1148557009710866622),(547,9371648620261259255829),(553,923334691171475592),(563,972894629648474259),(567,140204712583327),(570,1544781406935744532),(577,1144051205892194406),(582,1491011),(584,614088385706306278547124330616),(586,14966907031),(588,999917878962077846),(591,11363464594523139842073),(597,16711868569),(605,574468258824014910867908100249),(625,136904767750198),(628,2150158272886700134584116373004294),(650,4624656817023669537657511744184340),(652,15436906723),(655,102762421355449467036540948),(656,1139547607807819828),(660,136904097530009),(661,869296994207998111),(662,108202919607636520111628361),(682,1071984270166769830),(684,17114800357),(692,56663394207354291213149961110138814489),(702,8296352310013454361379438493581316),(706,139102046814260),(707,77077507326963115900526742),(708,981897982156128310),(709,1148557008704356559),(710,1148557008569901247),(714,1639370194458083372),(715,37480722203628425615786021),(721,16846364841),(723,1135037413527748780),(727,1648378493358686254),(728,1648386740299874350),(737,628944875140655635248625090734),(740,140200014766233),(741,626455994460367983579513815104),(754,1927607717301207090),(767,4685864854622742921247),(778,38386604889056314461986836),(781,136904701575337),(785,38386604889075006293876756),(786,15237573608719084118071),(787,9076622340864584360083),(789,14899937425),(790,4990042270231306271195706896310406),(793,9076816018191502762162),(794,1144052860663316671),(811,140203706269886),(812,1148524020133896361),(820,1751936540138848260),(821,28412966877232324765974536),(822,1769950938648330244),(823,1787965337157812228),(824,1873515038850056200),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,15385071003414905397316),(829,2810165),(830,3547445),(831,14352044320389790793794),(832,1860016886029533206),(833,255041945254959759420305866760),(835,841831266974903526344485814276),(836,139101174407344),(840,3514649),(841,3547417),(843,2535556242401824443232662807896093),(844,3547421),(845,3514655),(846,3547423),(848,3252517),(850,3186983),(851,125909249401001),(852,609136019684333936175377432744),(853,3350823),(854,14499618272979467206722),(855,1783483730447679532),(856,169880251416596),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(863,2531609),(864,3121461),(865,1148555360644874430),(867,869299194304995473),(868,1265544484197122068),(872,3547447),(873,1040435979809554582),(874,1148544911861424294),(875,77078097798422107887231133),(876,9408979023550479843517),(877,1148548761762848927),(879,11400380605617169367072),(880,1148557008771539137),(881,3547457),(882,3187055),(883,140203236188319),(884,139103724937428),(885,54408155911284314405404804),(886,1144050653183541313),(888,3481929),(889,3514697),(890,4685864854622742945823),(891,3219821),(892,10810269458237556883522),(893,9298028308494352875550),(894,968374537145360519),(895,80273342496875),(897,140200551833772),(898,9298023808193663434908),(900,3514709),(902,31133566489239492302766102),(905,257522661221316971963724513287),(907,13134550211474074664996),(908,419244493120719170420776521546877722836998),(909,92368775725188),(910,1026900988382969956),(911,1148557009240957109),(912,80273342496840),(913,954843394345042004),(914,864771401797632064),(916,76775866208404963610247316),(917,3449189),(918,3481957),(919,136353267556472),(920,257522057164172478927826354196),(921,954848893111279751),(923,3481959),(924,15348159483824466067464),(926,103366375415956),(927,1134987379439861884),(928,269902968788186869195566759980),(929,1143994578694602878),(932,963850593599782998),(935,819735405523927094),(936,1860053722890649650),(937,1035908187637710950),(938,684627416702812184),(939,810728206269186100),(942,1031423832416747653),(946,657604719426961424),(947,1148557009710751934),(949,3416445),(950,1134992872366907445),(952,1148554259388268664),(954,8412530547011919970441),(959,32644834507279763442909257),(967,11437553318590417379350),(968,1117012568181407864),(974,113262583849024),(980,127005338443912),(985,9408969986663605567636),(986,9150409303414520447096),(993,215427258907647435403295899668),(998,27918278760),(1003,3210116307782828728345),(1004,11437373174605322534943),(1011,9334529940037978202176),(1015,140200686051497),(1020,1148556459015700687),(1021,711649014467035166),(1028,9150296695277598728215),(1032,1148557008100057269),(1033,1148539963052540076),(1034,1139536611954204825),(1035,9076770979995400183955),(1036,14942159953224739758086),(1037,8560329705973257527462),(1038,13909227874932750721044),(1039,4464580473187864035348),(1040,549699783753729509376062291998),(1041,824254950418931862),(1042,1139538263033618577),(1043,106115691372716),(1044,626473226449374387265144651796),(1045,139101106339868),(1046,626455994976894832041890676789),(1047,9224480048822248685746),(1052,8560329705973257527465),(1059,1878056575655624777),(1066,1544768760739938326),(1073,83571205439512),(1078,9076798003793396162695),(1079,347130056125209697779719378161544242733078),(1086,1139511323186667673),(1091,130857454837965),(1098,2150158273491421285300415744196626),(1102,11437373172956055117849),(1103,140202699489415),(1105,37783433354946641343717405),(1106,959366238378950809),(1107,12581143384562709635110),(1108,7969961814377993781383),(1109,9187528004530670469273),(1110,16711852215),(1111,1031423831812767891),(1113,9335183005420965167254),(1114,1148518522240204950),(1115,1035926876180766772),(1117,1116972980930379896),(1119,1148547662922703024),(1121,1148547662855143593),(1127,74357498236005667501957255),(1135,9076667379610442629270),(1142,1391626030229389320),(1148,881501563393400308432514744324),(1153,1148518522441482390),(1158,9150287705672744869909),(1160,139104864895004),(1162,138551351042169),(1166,1107989974220185750),(1167,846776247090651269),(1168,71335183677961896249958565),(1169,779213455781740692),(1170,140200686117036),(1171,3416421),(1172,28412966809682178847457288),(1173,119860794368133),(1174,11363577188362450542617),(1175,9408812373322977894598),(1176,3383639),(1177,76472970675221550867980420),(1178,3383607),(1179,18740379517029239962648584),(1180,1265545583842967574),(1181,18740379584583234373206036),(1182,25692071991267570848309270),(1183,30225580658762184805892100),(1184,131401304367238),(1185,1071984270166614182),(1186,10330568524683647590420),(1187,140203706269907),(1188,26297162157915840696205332),(1189,232759024547822918320613670929),(1190,1540282755446104086),(1191,1396149973036736534),(1192,11437373172956055117855),(1193,235851083325460),(1194,1148536666665402518),(1195,609136625549358419929361334407),(1196,421971072472991200474520751223059568115734),(1197,11363568183911840456729),(1198,2231322579062905063612209149960214),(1199,1067469668241670228),(1200,119307280253000),(1201,1121523858617729048),(1202,3800484190580992712726),(1203,3468379745758919294996),(1204,119308287156308),(1205,1148544913472061599),(1206,140204444524713),(1207,2548021),(1208,2287643992259098345492),(1209,1139547058119573556),(1210,1148518522240098454),(1211,3416405),(1212,76471679074327982426988608),(1213,1139538264443338948),(1214,968378385771675798),(1215,631425893670432554441829171358),(1216,9335007356785133428836),(1218,77078097843478997297914022),(1219,140204713017532),(1220,140204511256735),(1221,1148554806257565748),(1222,105015844151461),(1223,106115355779241),(1224,1387138925356941332),(1225,136905774579798),(1226,9150274193224595308596),(1227,2040023),(1228,15237433991081509568534),(1229,16711876791),(1230,103366241001619),(1231,117110606307475),(1232,106115624304809),(1233,9076843046387410395302),(1234,9408979015856314253487),(1235,140200685994143),(1236,3088693),(1237,337590517504073177006679455016337187348500),(1238,1139524517863268521),(1239,869295344739147911),(1240,1148547662855119017),(1241,1139509671972478997),(1242,3416373),(1243,1481701871268839432),(1244,2793781),(1246,2924885),(1247,7707625167042290613441295746039828),(1248,1148557009844887672),(1249,1121522215525195945),(1250,7822243731756700311687),(1251,1040432131384615062),(1252,17114800360),(1253,3088725),(1254,972895730300870806),(1255,3383655),(1256,12618036865012607426579),(1257,116010759012502),(1258,1139541563179573424),(1259,9408663735840825065607),(1260,1531270607113969684),(1261,17114800344),(1262,140202229760159),(1263,9371806280889343991966),(1264,139098421690392),(1265,12953567401),(1266,626466879072862071085772038294),(1267,2287643992258964013076),(1268,968374537145335958),(1269,9371635123209427206198),(1270,139101174366365),(1271,3121509),(1272,11437553318590417354790),(1273,972863841443577989),(1274,1387154318989631508),(1275,1148557009711120606),(1276,262468981064678267941168398340),(1277,314463067251302464755457007636),(1278,139100905971886),(1279,1387141674270367780),(1280,100617461989524),(1281,12581147876616525348872),(1282,1396149973036736550),(1283,3514711),(1284,26297272838398426908868639),(1287,9335160511064878760114),(1288,16712007911),(1289,12953510045),(1290,1026926273861558336),(1293,130857454665901),(1294,136904768676053),(1295,1400671166997774358),(1296,3210116305033915260953),(1297,140204578291884),(1298,26297162157928486757777430),(1299,106114684543133),(1300,1531279404348096585),(1301,810733700538114069),(1303,1697903792319922196),(1305,9298230997419579277484),(1306,9408839379524156366998),(1307,9076816018191838306482),(1308,1026919676791791668),(1310,983027757818548728225922727940),(1311,103366375415972),(1312,9408956492908697215096),(1313,1040433780048076967),(1314,11363577185613537116185),(1315,140203236565190),(1316,10330568524683177787400),(1317,106115557138606),(1318,103915996954781),(1319,22885113960),(1320,1071984268623077545),(1321,267426484283635819374929559620),(1322,103366375415941),(1323,756695457309204614),(1324,99517749108884),(1325,11363577184513824161817),(1326,38386530966984125631946777),(1327,936843839980814476),(1328,257517220870620737397615394824),(1329,756683907134595081),(1330,119860593139859),(1331,215427259534881771005071794196),(1332,26297272838392927807021076),(1333,1148557009173799084),(1334,3136315805293932101652),(1335,25692699076967891776733192),(1336,1062977070778040532),(1337,6678405983748827086872),(1338,11437274089914821238809),(1339,344406966037080567924654621496808607760504),(1341,6715326459403781218327),(1342,12101951365465422479368),(1343,8560320698775009263749),(1344,1540278906014556182),(1345,999903581552361495),(1346,9372053975570247237780),(1347,9224480046622218576019),(1348,9335079376993359437845),(1349,9408947493956987871391),(1350,6641476425017444212745),(1351,186926976639058),(1352,1108007568553975958),(1353,7084252354570109820981),(1354,215426352397781691466688806934),(1355,76169411045732989051043988),(1356,1400652473018236948),(1357,17114800297),(1358,9076843046387410083975),(1359,314463067140644518311135330335),(1360,113260906135695),(1361,7748766872050519959116362566647870),(1362,103367843513964111937658905),(1363,124825649627337670324174870),(1364,106115624247441),(1365,6715317487940734992405),(1366,1531271707766267929),(1367,140200686092433),(1368,1139538264443338964),(1369,25692182568133827909287944),(1370,16712122581),(1372,2040039),(1373,9261373541367982907558),(1374,77077544414117043620905126),(1375,12953567405),(1376,8560329699375181013142),(1377,864777998263328798),(1378,9150553435095270719608),(1379,1044961020786090148),(1380,1148555358362935479),(1383,423386199433068564),(1384,869298644079460476),(1385,1148555360443285663),(1386,56826376422338053885018252),(1387,102767107247278954608328724),(1389,28412966877236173258014740),(1390,9076694401208206639236),(1391,267426484357436302620157837320),(1392,135802303979684),(1393,118758464233607),(1394,3800421139085892173844),(1395,972877037260972165),(1396,17114341557),(1397,106115154444445),(1400,70126147101300738351243428),(1401,12953551007),(1402,14899937487),(1403,118761685909663),(1404,14497276111),(1405,1648386740299874343),(1406,188571949088836),(1407,9372081014208897974367),(1408,9076667382909313130665),(1409,1107986125592780823),(1410,118757524684933),(1411,16711999704),(1412,106115624198311),(1413,10330505457795518857223),(1414,106115489849489),(1415,12953551031),(1416,139101174309023),(1417,1108010315185176726),(1418,96766755192968),(1419,16979132444),(1420,1148524020133937318),(1421,103366240837765),(1422,7084207323526202368121),(1423,139105000005820),(1424,118207768871048),(1425,1135023662853726292),(1426,139101174407316),(1427,7969952822025031950489),(1428,628931877564583126819287711902),(1429,124807187701924),(1430,124806717800596),(1431,1040435979809603753),(1432,986407080079966358),(1433,1148536666665304214),(1434,12952526909),(1435,12953510069),(1436,1144014369299832886),(1437,1040432131183132807),(1438,12953493677),(1439,2089303616435324894044245182324756),(1440,8191210148874180280465),(1441,3726665689088762912790),(1442,1108016912255041711),(1443,1148557005482770607),(1444,1107986125795221654),(1445,130857454657712),(1446,3210116310531607797785),(1447,9150233644881338966041),(1448,1040435979809628310),(1449,1139536614974202025),(1451,106115154436246),(1452,1148518522441531542),(1453,96766755176584),(1454,31133049971391630902763540),(1455,13208332683068834390054),(1456,1135006070667681844),(1457,1148524020133961878),(1458,1148557005885464757),(1459,1148553160883183793),(1460,172881056593832657425963186654783232688134),(1461,106114684649631),(1462,1121500773102297223),(1463,1148555909729329329),(1464,139101174472878),(1465,1531270608053510173),(1466,1135011022027219100),(1467,1144039658134085701),(1468,9076870068535266418886),(1469,7969952822021810364549),(1470,1112507869511753861),(1471,12618036868861838114889),(1472,869295344537821334),(1473,1148553159809417388),(1474,250090185208498724755414097945),(1475,1148518522441425049),(1476,9297978755151536250903),(1477,1130533264211607716),(1478,9408947485157673500831),(1479,1135032458745126981),(1480,1044961022799544357),(1481,125355601207437),(1482,12544240880419002884121),(1483,16712007863),(1484,11437373174605322436639),(1485,869295345141883030),(1486,824258248953725061),(1487,1144039658134380649),(1488,1026907584580100126),(1489,1144052852139696193),(1490,139654889152577),(1491,7785350250756039655556),(1492,1026919679208005684),(1493,1135032458745421929),(1495,169880385658900),(1496,26296424243129542303277076),(1497,26296534923593984560586772),(1498,9408879935012627415209),(1499,1148539963723669685),(1500,140202162528415),(1501,106115490046097),(1502,139101174423721),(1504,103366241173637),(1505,1139536063003795624),(1506,12618036868861838041110),(1507,3136252754899148914708),(1508,3136252754899148898312),(1509,15384967400829514850324),(1510,16711868629),(1511,1148557009710989502),(1512,77075957791451526288629917),(1513,1396149973036507155),(1514,1148557008100319422),(1515,1531270605033340933),(1516,869299739899117598),(1517,846844681832268996679970267158),(1518,25691961310791583718907924),(1519,3136315823437887479837),(1520,981897982156210240),(1521,1144034165945630846),(1522,76471531784143406464491670),(1523,77076068480927015890034836),(1524,11437260579116744433689),(1525,311992928795602618697247981598),(1526,477898051110336134828664234004),(1527,886453928013460644046087569431),(1528,140204712624301),(1529,1026940575633997924),(1530,1148557009711063262),(1531,981902380337037398),(1532,9298127387684947132540),(1533,15385147564608570695757),(1534,108202698242201286787850313),(1535,869298644079050780),(1536,972870438513442949),(1537,1697874653382606856),(1538,4464580457792821968904),(1539,1148545463832150192),(1540,13134568226422474448964),(1541,140203236507838),(1542,9408979012556504359090),(1544,8412417914134711181333),(1545,140202632265839),(1546,76170185763930494244798588),(1547,126034243319974085320417305),(1548,1603340298196131908),(1549,140204713099471),(1550,140204712566957),(1551,932341890560434316),(1552,9408947485158948716732),(1553,58035486812987758201766036),(1554,9076843046387410460847),(1555,3088695),(1556,140202162200721),(1557,186923084324932),(1558,1148553159809441964),(1559,257515709381282286892631638024),(1560,99135754586070623149162501),(1561,959372835784401053),(1562,106115624304785),(1563,8412688192243149996164),(1564,12617996332616565071891),(1565,106114214781085),(1566,9408979010357816631455),(1567,8412562074958963245224),(1568,1139548157161939118),(1569,77078097870501145153880262),(1570,2941239),(1571,1148553159809269919),(1572,77078097798419908259995805),(1573,19647073881740212246355976),(1574,1878059875465732164),(1575,1148536114761867423),(1576,12953534641),(1577,1107989974220185766),(1578,1148544913472209071),(1579,9076798001593969074199),(1580,609136625549340423124380074134),(1581,12953550993),(1582,564557484106178380711255556244),(1583,11437373174605322559519),(1584,67103352950438941372235908),(1585,77078097870501143609860241),(1586,954862087519248519),(1587,936844940431990924),(1588,1112516666678870180),(1589,9408979013654204031144),(1590,959366238379032733),(1591,140204444549336),(1592,7895918079571503816727),(1593,1531270608053313561),(1594,16711876777),(1595,16711983287),(1596,11437274089915626545177),(1597,4706088535477877643381044008779910),(1598,11437445226701466550279),(1599,9371662145907978174590),(1600,1765480330611507246),(1601,140204712763580),(1602,936845489248256133),(1604,1148538315999994054),(1605,1531279404750774345),(1606,1531279404347629573),(1607,131407076188294),(1609,12618036865013211799574),(1610,139101174407336),(1612,255046176679795867854066466838),(1614,76171108312835801694470316),(1615,1121515065746366529),(1616,16711606425),(1617,534854176681308411147693768848),(1618,9150301217023463555192),(1619,16980123831),(1620,68916741526723105849024660),(1621,16712122521),(1622,1711436585125961788),(1623,972895729294188692),(1624,12581062299975925776413),(1625,105561640116296),(1626,140203236270257),(1627,17114800281),(1628,138549740429433),(1629,140203236565158),(1630,16711483478),(1631,14020088513049668460604),(1632,99135754586077220420763656),(1633,972877035583185029),(1634,1044961021591658672),(1636,16711876819),(1637,74357129233564152391721113),(1638,972895729159970963),(1640,4990047236500344315675665480597638),(1641,12617996332616766644255),(1642,126455112474729),(1643,1139457439800958997),(1644,118757524668551),(1645,125907236135081),(1646,1148557006153883817),(1647,139103791849648),(1648,1044961022799421613),(1649,1860038328989687830),(1650,855784545857036423),(1651,1062977070912282788),(1652,16712122597),(1653,140204712976574),(1654,1148555358832697527),(1655,13208620914545437368393),(1656,74357424264358147099312296),(1657,272378244514564324466885181462),(1658,2109625644049759195788039638269977),(1659,1035927981732978822),(1660,117108257226888),(1662,31133566480230643780583444),(1663,1117014767875367032),(1664,7121303503347090104497),(1666,25692699239097478362071048),(1668,1031423832416821381),(1669,9372008966515296960686),(1670,12617964804669589348377),(1671,10330415389651731947542),(1673,1148536116573946006),(1674,1387141674270367764),(1675,8560081976655523029127),(1676,1535760461839351828),(1677,140202632265903),(1678,1148539962515513494),(1679,25691961310791033828876308),(1680,24093073512),(1681,23019331688),(1682,1071986467646464175),(1683,1108001519562055830),(1684,13208620918393862373446),(1685,139101174407337),(1686,9297983259302731743356),(1687,140204511650014),(1688,8191327264457945718919),(1689,17114456254),(1690,864790092891234356),(1691,1117012568382251128),(1692,11363577188362316300317),(1694,9408839382824771821737),(1695,140203706007711),(1696,140201625632927),(1698,609136020754357694537386868870),(1699,127555160875089),(1700,16712122537),(1702,626472617706819954850746785845),(1704,28412966877254317213392927),(1705,122060287893649),(1706,9076770979996205965462),(1707,136899466543252),(1708,26297272838392929216364569),(1710,11437260579116945760281),(1711,761192459732680849),(1712,136904768807128),(1713,972894631594926228),(1714,1044928033423761544),(1715,15680200877151237996552),(1716,10330505461644010897425),(1717,12953452607),(1719,1044941228167471268),(1720,11437553313092724842521),(1721,16712007893),(1722,9076798002144061571207),(1723,117661570228375),(1724,16712007895),(1725,1139538264443338916),(1726,70126147164364328817426564),(1727,16711983320),(1728,11363757329598631878676),(1729,824251650810216583),(1730,1130525566757953671),(1731,15385134050509878386741),(1733,1062977069301235887),(1734,102265185853586),(1735,1117012018962079896),(1736,1148547662922514639),(1737,1148545462288638128),(1738,139103590383803),(1739,864774699862695960),(1740,609136020754362200886062203014),(1741,9076798003793396162710),(1742,1107986124788383891),(1743,1031424932129874068),(1746,981901280825409620),(1747,1148524020670898357),(1748,1031427681311695017),(1749,12617982821817683009561),(1750,1040435979809603750),(1751,9408911461862038323398),(1752,71939646596776409890603142),(1753,1148545463832068262),(1754,129757876101316),(1756,1040457421293019305),(1757,1121531562515169449),(1758,981897982155882520),(1759,103374594981762692249214998),(1760,15237433991081979469849),(1762,1044961021591421101),(1763,1148536115768516761),(1764,12483698857),(1765,10330568523584068886553),(1766,28412966877252667945951263),(1767,18858582120),(1768,4464580457792821968916),(1769,31133566520765789206003734),(1770,1135043454063018049),(1771,16711606441),(1772,9113736533434378395812),(1773,10330469432297236119560),(1774,74356907868128918665355417),(1775,67102135280663800726134934),(1776,959366238378991749),(1777,10330568530181138620424),(1778,13909331477518141268036),(1779,107598235323386772274618404),(1780,9335169459981023354901),(1783,8560104494653659848837),(1784,140204712845502),(1785,17114800343),(1786,20871848040),(1788,9150292209824074612856),(1789,30830043577577798159613956),(1790,74357719601440899416244374),(1791,1071983720276615337),(1792,1031430430090764457),(1793,10330307299411780313096),(1794,2150158272886700134584118252052486),(1795,136904767504438),(1796,1319590975911280644),(1798,136905774579814),(1799,28412966877248818111520788),(1800,65894058146388948185825332),(1801,106114684666013),(1802,113945317250806005604073494),(1803,767599900499239686596781842456),(1804,999917878961954963),(1805,1044931881915957381),(1806,38386530966984125564821529),(1807,628937619740838332630106177561),(1808,954848886466486293),(1809,524933729228546680282906247193),(1810,71939646596761015184359593),(1811,26297272829385728552280084),(1812,28412966877254315602550804),(1813,1031423832416788613),(1814,11363577191111095369757),(1815,9408970011955795984558),(1816,12618144951404268347417),(1817,25692699225588878704558100),(1818,54709649410832983379918876),(1819,117661570228361),(1821,9076766458802244731033),(1822,58333880912710891594784788),(1824,118757524660360),(1825,10330316306611035054088),(1826,10330559516384411435016),(1828,229253879316548),(1829,58337164442179703958577177),(1830,1148555360645005502),(1831,93696436993080272397582358),(1832,117108257128581),(1833,15827545123067422515222),(1834,11400326545377130127382),(1835,972894627769155717),(1836,1148555359906750654),(1837,15237433991081509568537),(1838,103374594950219900188172295),(1839,12617996332616565317651),(1840,74357129229051205103435935),(1841,140200686035113),(1842,1135026966690889852),(1843,13909236883231651323929),(1844,16711999657),(1845,74357129233564150579642518),(1846,126457663250599),(1847,9150589483137300160632),(1849,15237474523479968129046),(1850,41210571104068828448880504870070820984),(1851,59485062437019034444379789088444694532),(1853,1035947774888738918),(1854,139104865599608),(1855,614065413200864263985514946582),(1859,1148548212476879039),(1860,9150337241971252297848),(1861,981897982156111924),(1864,13909236878833135034399),(1865,170979897286676),(1867,16979918876),(1869,106115490046121),(1870,9408965512753543741599),(1871,140202632143007),(1874,631425892784853725417055871134),(1875,77078319204407881947021516),(1876,1139538264443093156),(1877,1139536614974103716),(1878,140200551743647),(1880,36573843357940076079423508),(1884,76773025234156882953797758),(1885,9297920205609078169724),(1886,1031427681043259561),(1887,70126147164364328347664516),(1888,815247201072816281),(1889,11806713380046446755872),(1892,12953313341),(1893,846776247426293908),(1895,106114684592287),(1896,1148557006959190185),(1897,13825712275),(1898,71335183677961896249860261),(1899,76473265998789109008203945),(1900,8449563661043385049253),(1902,1116998269227999352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c75585991da9 0x26ee12789809307 0xf62505c4710aca 0x166421787bd1a2e) (w 0x16dc2ea85cf1c4a 0xc9c521828d16e2 0xe2a506c481062e 0x2dc42cc85cf04ce)) (q (w 0x282c50688f5051a 0x11c42e585651302 0x172e4bc87e70aba 0x260c47b47e7919a) (w 0x15743f38565108a 0x172c4858901003e 0x23422e5c07d08e2 0x93c41d47e780fa))) (q (q (w 0x1bd45de887092f3 0x282e41d8b110ffa 0xf2c42089a51099 0x7c2af855d18a2) (w 0x25e4505831716e2 0xc8c42b85cb0fce 0x93c42443cb92f2 0x99c4ea47e780fa)) (q (w 0x15742b0838b11f6 0x2dc442480bd131e 0xf2c2e587e7062e 0x7a3f3c07d1216) (w 0x172c1e587e70ac6 0x172e485882c8797 0xd6c40547e780fa 0x1f43f38972905b)))) (q (q (q (w 0x18142c68bce8fcf 0x2914187892c92e7 0x22724d2c69f061f 0x3a4c3eb8a4512b2) (w 0x256614a810b175e 0x240447b89731225 0x20864ac882092e7 0x215a4accca710e1)) (q (w 0xada4acc9590fae 0xbe44ac49d58d7e 0x25661e589790646 0x172e03e85cb10c9) (w 0x19ac1f183e112cd 0xf3a335c10b003e 0xf3e065866b0c92 0x15745d4898310bd))) (q (q (w 0x21dc4c1887892f3 0x15742388a0b977a 0x15944c08563003e 0x25e41e78471003e) (w 0x7c2b285631302 0x25641e584710b96 0x172e6ca8c50879f 0xf3a506c1bb15e1)) (q (w 0x285e03e88491a56 0x159419184711375 0x25641e78a17003e 0x25cc5108820879f) (w 0x25e4065866b09ba 0x7c2b289810ac6 0x256431b83cf0fce 0x282a1e5c3cb08e2))))) (q (q (q (q (w 0x26042b183cb0aba 0x1f9c00f89590aca 0x337447f43cb88e2 0x26041e58323141a) (w 0x1f9c00f85650aba 0xf2e2388959079e 0xf3e26384d317c1 0x3b5a335c28f0bad)) (q (w 0x260c44847e78a2e 0x15742b28563111e 0x16844d84821906a 0x7c410888892b3) (w 0xf2c238807d112e 0x874521898480fb 0x159444443cb8c0a 0x16cc2da8be29043))) (q (q (w 0x25e63068dfc92e7 0x17324c0c2570b9d 0x98c4c049838b7a 0x16e41bd86549303) (w 0x16842cf8a6b0e06 0xdee3048629130e 0x14c24c2cec30ba5 0x17a458f81c5046a)) (q (w 0x26c62b985990bce 0x7160e2822f0a61 0x294a4d8c9b119d1 0x26ee221858f077e) (w 0x2da2505cc250439 0x116424484850212 0x6842c24109912a 0x29c20d0c63f0a1a)))) (q (q (q (w 0x15cc2cc8b1f0bde 0xd940498a82912b 0x66c50d87870282 0xc443e785b502b2) (w 0x131c26b850d0a12 0xbfc3f880cb09a6 0x11e403e870b0d26 0x56622c83a70196)) (q (w 0x358207fc56101fd 0x3fc421856d02b2 0x20dc1628ca10f56 0x110c26e852881ff) (w 0x1bbc38783e5090a 0x210c2b083c5108e 0x20cc5c287ab1572 0x1f422c83a701fe))) (q (q (w 0x26c442040ff9062 0x339a07fc83b01fe 0x3fc42441598ace 0x142611a853481ff) (w 0x1a2a294c2951c59 0xa7c6f045359b82 0x1bbe14f8e2a8adb 0x27e2423c60d1849)) (q (w 0x141461e49b1872a 0xe061c08d0093f3 0x3162506c45f1b55 0x183c7304a178c16) (w 0x28863078e6a9433 0x3a92516ca4d17a1 0x2c04b4a31853e 0x24f6081893c812f)))))) (q (q (q (q (q (w 0x2ac2389c1150e25 0x7341224a3b8ae6 0x1b5e1b186d6848b 0x2b02529c0c31d61) (w 0xff473a4a718ade 0x14b62b0852c94f3 0x185204bc3fd012d 0x38453c4615818a)) (q (w 0x2a0e1d3847894f3 0x261a558c3971099 0x31ac5b287030b4a 0xa7c3018b4719e2) (w 0x169655880ff109a 0x28ee67485e91475 0x2a0a55bc3691881 0x3a5a453c459114e))) (q (q (w 0x1f4534ca690336 0x2b0465b87aa9583 0x20ec4218833078a 0x169655885a5109a) (w 0x3cc108800b0c59 0x180c52a82bd187e 0xd9416f40f3853e 0x229c07981cb065a)) (q (w 0x180c238884109ae 0x28ec6508843053e 0x32843d586230fe2 0x1f423888331572) (w 0xf1403e8a690c47 0x6ba316cab91086 0x1b44114812d1c12 0x2984385801905aa)))) (q (q (q (w 0xe9c5418cfd0a26 0xb5622c8713078a 0x157416a8a3b1081 0x18b43d584b30c3a) (w 0x188c1a38ab91086 0xaa42d2883b106e 0xb5603e847101fe 0x1922d2c8cd00c9)) (q (w 0x15742d246238aba 0x18b61dd85368b4b 0x1f416a85a51c0d 0x229e5cb87ae8e27) (w 0x42c26b8e330fb5 0x1c4c4b1807d08b2 0x1c4e16a807d0b4a 0x1452137cc1b04dd))) (q (q (w 0x1456032857f0b06 0xf842bfcc1900c9 0x1c1c498872d1a1a 0xe9c5418d050e02) (w 0x15fa4b1c10b08b2 0x23dc0324a558aba 0x29a62b0806494c3 0x1f44e489130906)) (q (w 0x1cb452a82d50e26 0x11641d38a830e0e 0x120e38982d500fa 0x11c44e48a3b11fd) (w 0x15dc5304a558906 0x1f42418a550aba 0x18c0a3448385aa 0x15842714a55833e))))) (q (q (q (q (w 0x2ac603e806514c3 0x21da335c4550cd5 0x11c45588b971476 0x2ac45cb887a9563) (w 0x15742bb85149563 0x6846b0451588b2 0x1a0c1f184788343 0x22522bbc10b08b2)) (q (w 0x15dc42f885d0342 0xd1c15c885d0ad2 0x11c455889fb12c6 0x68603e851508b2) (w 0x15a603e851514c1 0x145463a84b3114d 0x27822bbc1a100fa 0x19f43d682951c5a))) (q (q (w 0x1164541870b0676 0x15dc0d0807d0a2a 0xbe45d782b08d07 0x1eb43de8295112a) (w 0x15dc19d868308e2 0x1c4c28a84830342 0x1efa0d0c07d05aa 0x1f42b4856112c6)) (q (w 0x2a0c383872d0afe 0x120e03e8459074e 0x1ef447a8b3f0fc1 0x39a426b848310ee) (w 0x6844e18b970676 0x1f416a87130a2a 0x13bc73741a188e2 0x2b6c07c81aa85ab)))) (q (q (q (w 0x17c22a88250336 0x2954198879f0fd2 0x1c2c482869303ba 0x12042388a830ac2) (w 0x1f400a855d08b2 0x11bc48c890b0f8a 0x3e44f2405f8342 0x134c73f82d50f22)) (q (w 0x17c47d8331098e 0x219422c848108e2 0x684468807d01fe 0x1f40d0822680bf) (w 0x4140ca8a6c8357 0x1f422c805f1016 0x21943e281ab10fe 0x1244482405f8342))) (q (q (w 0x29da0d5c55d0ac2 0x23ec26384d305aa 0x17c09088d10356 0x242c03e80ff002a) (w 0x353443f405f8342 0x1f4432845900be 0x3e4671405f8342 0x116454189ab0e02)) (q (w 0x3fc43f88d10357 0x17c405891909ce 0x10dc6bb42278342 0xcc66ff8db914e2) (w 0x234419881831209 0x21fc27384590902 0x1bd411388fb01fe 0x219402f880b1232))))))) (q (q (q (q (q (q (w 0x270443f41838342 0x89c08987c2844f 0x219402f880b0306 0x212202fc07d0342) (w 0x66c48841838342 0x386c16342278f8a 0x27f45f281d504ee 0x271c40582c71782)) (q (w 0x15840d5890509ce 0x1f448580150aba 0x17c14f81a11232 0x684468887f1092) (w 0x3af44d68e7c8357 0x17c0d588fb0306 0x377a0c1c1a110fe 0x383a0d5c3651682))) (q (q (w 0x60c03e87c5044e 0x205442444838342 0x424713449191f6 0x1a2c49a893117a6) (w 0x120c11384df128a 0xd1c45c890b0f8a 0x234448c807d0306 0x24840ac41098342)) (q (w 0x89e2cc85670a2e 0x16d453c8a511d95 0xb543c88449135a 0x241440584d3098e) (w 0x15742b084838226 0x242c424801503e2 0x23440c1805f00fa 0x17c24881a10212)))) (q (q (q (w 0x1522084c1a10212 0x120c0f84183988a 0x157440a88fb0ac2 0x120e485807d002a) (w 0x30741bd871f14d5 0xdc455b8cea86f7 0x68446843718c52 0x24142b088fa8923)) (q (w 0x202c3e28371102a 0xdec43f81130216 0x15845a988fa86f7 0x290474e89050bd2) (w 0x3b4460e862906e2 0x38a443787c486e3 0x12441b8880b06f6 0x2124485807d002a))) (q (q (w 0xdc60d0805f0212 0xdc426e8d2f07f1 0x212400a849106f6 0x17c03e81a11216) (w 0x50200ac1090c52 0x1a04345405f8336 0x68606287ce8213 0x42c67a85e11449)) (q (w 0xdee12f8cba86e3 0x32a21fcca890f79 0x124625986190bda 0x12440d0c1a10f55) (w 0x3fc00a80b509ae 0x215a07fc4711476 0x2122248c7db019e 0x3c70840ff81fe))))) (q (q (q (q (w 0x137e27b84ed113e 0x3fc10689b30029 0x335c19d87b689df 0x3fc03e80150b4a) (w 0x1efc06287e28a2b 0x19408587c08a93 0x15241fc85610e1a 0x135c15f8aab0352)) (q (w 0xcec30b8b970bda 0x270c03e8015016a 0x3fc2778e6908e2 0x313439a43f98a2a) (w 0x240447b852d074e 0xfe42ae80650b02 0x1f44e18e690a2a 0xfe607f84ef08e2))) (q (q (w 0x21941fc8de90029 0x3e44e344ef87f2 0x241424181f110fe 0x242c05e88d10ac2) (w 0x243407f881511f6 0xfe4277801509ae 0x20ec2b28840802b 0x7c600a801f01ff)) (q (w 0x15740e288bf1099 0x145c2cc8015003e 0x11c466a822703e2 0x19840f88015003e) (w 0x1c0a0e2c01500fa 0xf2a0f8cceb12b2 0x7a113cdc9042a 0x1d5a1e5c015173e)))) (q (q (q (w 0x2400787fb1b9a 0x13ec26e8589113e 0x167c2e643f989da 0xcf40f883f9089e) (w 0x16cc69786051836 0x15741e5862919d6 0x7c60e28015003e 0xf2e2b2855f1195)) (q (w 0x23221fcc015003e 0xfe4241c8f50ac6 0x7c600a801f03e2 0x7c21e5c3cb0905) (w 0x7c600a807d0cc2 0x1f9a1fcc66110d1 0x5400f855d08e2 0x120e0f88599038a))) (q (q (w 0xe8415789b908e5 0x1664755852f0352 0x134c60d8e7a89df 0x14564848609098e) (w 0x14542a4c56311a9 0x15a600a801f0906 0x34007839f1d55 0x134c60d81a90012)) (q (w 0x18a43048829098e 0x16640e284590ad2 0x33c58b456983e2 0x7c28a85630ad2) (w 0x306a28ac483002a 0xbe42778e7b0bd2 0x261c14a84c709a6 0x13be2cc890910f2)))))) (q (q (q (q (q (w 0x7c424185150a92 0x7c22c855d038a 0x34541374569802a 0x1c2c755867d0bd2) (w 0x18a441484770352 0x12442cc898705f2 0x13bc2b1856909ae 0x7c2ae84590a2a)) (q (w 0x5424181f1038a 0x7c600a807d0cc2 0x9be42f856310ad 0x5400f848303e2) (w 0xe7c1cd8dae83e3 0x13dc44f800f0012 0x16cc6978ed109da 0x19842ae8b9f0c52))) (q (q (w 0x1f40f881c5003e 0x38dc712407d802a 0x120e10b85b70f52 0x5400f807d0795) (w 0x3c004839e80fb 0x17bc58f89ad001a 0x6ec75584c709a6 0x1f60e281f100fa)) (q (w 0x9e405141c5907a 0x614495809e83e3 0x24c0c6416982d2 0x369213cc4f9030b) (w 0x722248c4c709a6 0x13be0fe8e1b0472 0x334212cc2590439 0x1f7228ac1dd0c1a)))) (q (q (q (w 0x20e22b4c4cf09ae 0x5a22bbc39f0736 0xa5c15841698102 0xd2c2308dfa8aff) (w 0x24c46e08999090e 0x121e08582c5091a 0xed4006800f0731 0x10241f443b58772)) (q (w 0x121c020848a8773 0x1026498810b1332 0x29ea243c19f1ad1 0x44451e45898216) (w 0x118472f41118cde 0x1a06047809e8b4b 0x20ea341c8270da5 0x22ac30e46d398ea))) (q (q (w 0x50435f8d148e27 0x1c7e05a8d148d7f 0xac221ac43507b1 0x1a2c4da8931129a) (w 0x30c39ac1410d1a 0x3a4430947a9820a 0x173c2cc84ee8f87 0x1b3a3f3c56f1486)) (q (w 0x2056089889d1ca6 0xd340898a1f12a1 0x1b444988dbe904b 0x20a630987630eb2) (w 0x184a1d5c3ab0cd9 0x6cc15d48399c2a 0x1e7c03188d090df 0x8441098376912b))))) (q (q (q (q (w 0xc9c49286d8913f 0x1b645f889248db3 0x42c3d346d98bfa 0x84c1b948ab8226) (w 0xd3440a43738422 0x72c07c8dd2917f 0x2c7a170c2df05c2 0x27540a348c98bde)) (q (w 0x386c49986409197 0xfaa277c4ef03fa 0x177c0c148f5936e 0x1c4a0c1ca2505a2) (w 0x178c0c144b18962 0x63c3d4418386e2 0x31440fb437189ce 0x34ba0fbc31716e2))) (q (q (w 0xd34414471389da 0x2d7a3d4c11309ce 0x24c44e7848b1606 0xd8c6a04921878a) (w 0xa346c58b709257 0x25660cc8d689267 0x20924b1c0c31a29 0x42c0c1482589ce)) (q (w 0x2a9c19e8c128307 0x261e08587591cce 0x22724d5c0a901e1 0x191424549ad9532) (w 0x1b3439b83c50a5a 0x7124d9c6cf140e 0x15bc37041c5899e 0x13e428746e191b6)))) (q (q (q (w 0x44c41449b78892 0x12424e0c33d0ffe 0x278630489d59836 0xf922c5c4f70b15) (w 0x2ff421485a50756 0x2d7c0e3824d0b62 0x1b841e285130a5a 0x1d8449889cf0de6)) (q (w 0x1dec30986e50eb2 0x18dc1bc86650efa 0x159403e84cf1142 0x16842e941c78c86) (w 0x12446e4821d0892 0x13ec74f865706d2 0x1f642f18c9286d3 0xda43ff83ab8226))) (q (q (w 0x133c03e852d0b52 0xda426e89c08b43 0x236c2d98d2f19d6 0x1b4449889cf0b42) (w 0x222c30987630eb2 0x133c03e8629038e 0x2c443ff41c78aca 0x198444587a906d3)) (q (w 0x1f426781c711ca 0x278443941c78aca 0x1686267807d038e 0x23943308ca71115) (w 0x133c0e388730b42 0x231447081c500fa 0x71e03e84cf11b2 0x24d449883bf17b5)))))))) (q (q (q (q (q (q (q (w 0x5140e5868b0aaa 0x13ba2d0c10b126e 0x15e41468d490bce 0x179e2fe89d489df) (w 0x13bc44589b30f1d 0xaa446c8c990396 0x1f46eb8873052a 0x2ae446d44ef899e)) (q (w 0x179c47284ef0ccb 0x83443987b90216 0x13be03e84cf1bae 0x252c02d8d650f29) (w 0x178c4ae86451252 0x222c1a3819b059e 0x26cc0e587dd1a56 0x2394085818309ae))) (q (q (w 0x8342f388730f72 0xf142b085791bae 0x133c03e8e6911b6 0x133c46c84ef10b2) (w 0x23140e381c500fa 0x23820e3c07d099e 0x112424844ef9476 0x16642ba828d0bae)) (q (w 0x24c426e848a8bcf 0x19160858759130e 0x7140e3807d0bcd 0x11246c845e7899e) (w 0x23944af85750922 0x18dc2f3888b0cc2 0x71c28d84cf00fa 0x1f40e384ef038a)))) (q (q (q (w 0x9ec5b841c5899e 0xe4c1ca8484838f 0x28f408681108727 0x16042968900821b) (w 0x1ab41268c808223 0x446088852d16be 0x343a1cac3c50c89 0x3b40b344ef8216)) (q (w 0x26642a0848a82cf 0x208444745419262 0x1b86004839c8bcf 0x19122a4c5491211) (w 0x30c6e846e5916e 0x1e3e06c8eb88ef7 0x30c23d4cb0502aa 0x118461c47d980c2))) (q (q (w 0xf144e88e769043 0x2a9c165854a9143 0x63c0a242cb939e 0x314a4a5c105126f) (w 0x1d9a4aec1dd0c1a 0x273c45046d98db2 0x85410e47679262 0x18bc31888470aa2)) (q (w 0x16cc65a8e590bde 0x15bc42248a186ba 0x21ec475860f1142 0x243a4afc9011226) (w 0x224c279866317ea 0x21ec475860f12be 0x21124afc9011226 0x242c4808a110ae2))))) (q (q (q (q (w 0x34842a2457192be 0x125c1df88cd0ac6 0x13cc30785830b02 0x184c2b188cc9203) (w 0x72c2a689cf0eb2 0x16041df84931442 0x22249c4f30b06 0x194448785b909a6)) (q (w 0x2ccc09b86ff0cc6 0x11a456488930926 0x183c70c89010be2 0x274a2a6c4f310f6) (w 0x3240e8448f891e 0x128407c8dd1028a 0x201c0ca80fb091e 0xefc1e481cb1432))) (q (q (w 0x1a4c4e785450a8e 0x82c30987630eb2 0x183c45885830b02 0x33c207dc56310f6) (w 0x17cc40982110cb2 0x3ec449835d1592 0x153425188dd119a 0x14e443d860f09e6)) (q (w 0x746077875c81f7 0x15c448980fb11d5 0x3ec6f9890a81f7 0x125a07dc91311d6) (w 0x1f02105c4630946 0x124c4aa40fb81f6 0x37cc2548dc71216 0x244c2b880fb0252)))) (q (q (q (w 0x126a07dc8eb10f6 0x1974487448f9a4e 0x198465388928927 0x31d442244938926) (w 0x300c3094545894e 0x1514249890a8a8f 0x15162da8b788927 0x21ec475849301f5)) (q (w 0x124e4fa847681f7 0x165203fc40f00fd 0x177c242440d881a 0x79a207c429084e) (w 0x79e2a9855100ae 0x33c15886c10c79 0x139c6694485861a 0x15c61898c508a9b))) (q (q (w 0x160659e8af316d6 0x6ec29d8d8710c9 0x120c6b78a33120a 0x17541bb823d0892) (w 0xe342ae82ef0b9e 0x212414680bd0716 0x225c3bb864d0b52 0x153432f870f140e)) (q (w 0x242c405834d09ce 0x1884321848108b2 0x5600a891710fe 0x2f60678d1916e5) (w 0x374229dc25f1611 0x83441f45838206 0x71446b459591de 0x1b060e2888c8cb3)))))) (q (q (q (q (q (w 0x1bcc0a28c5707d5 0x1bfe3b187610d26 0x21ee0cf81950f09 0x33b2458c05705cd) (w 0xe9c60448eb89da 0x257e21b85d29203 0x20ea4c3c07d107d 0x261c41e499994c6)) (q (w 0x26ce3078ddc930f 0x27065fb807d1b49 0x274e07b807702ad 0x182c24b85f50ab5) (w 0x17d66138a048ab7 0x224eac60713ed 0x49c08e89d315f2 0x135c26984a91946))) (q (q (w 0x341ed49d3898e 0x134c18849e1885e 0x27d622584c713cb 0x12a428784f10621) (w 0x274a4fbc4c709a6 0x274e4fb847113ea 0x274e4e984cf1079 0x172a4fac4f11aa5)) (q (w 0x274a4fbcbc30646 0x2cc400749d3992a 0x319407b814907b6 0x12a426786eb0fce) (w 0x14ec10b82111a56 0x9d41c5826713da 0x34520a4c4d313a6 0x1c8c36580cf136a)))) (q (q (q (w 0x1d5c2678295059e 0x3e408e874f0022 0x329c0a4815119b2 0xbe44f68d2b0952) (w 0x9d41c5833d071a 0xac600414993a6 0x12a413a853b0292 0x2dc4127402b93a6)) (q (w 0x12a457c89d30056 0x16fc1e88dae8057 0x85e18689628293 0x1f9e52384350cad) (w 0x5e0a280170281 0xf360e783cd0305 0x6f4299802903fd 0xc9e193835492c7))) (q (q (w 0x32ea4e9c35b12f9 0x29fa4f6ca4700ae 0x125a4fdc1c3165a 0x125a508c5ed0bf2) (w 0x1d0a50cc39b073a 0x2c4c54e4a1f8cc2 0x28f61528c509477 0x20f2520ccf10716)) (q (w 0x12e40884a519bae 0x24c44e783a51926 0x1a343458427124e 0x14e4494814511ea) (w 0x109e1e285610a26 0xc841c3838115d5 0xfd420885c28703 0x170e14a89ac8973))))) (q (q (q (q (w 0x26d4498895b1925 0x30c02f868d0d16 0x26b65258eca91eb 0x562530c1c510b5) (w 0x12a42874a6b8b32 0x29de27989d494db 0x10a621483c307c9 0xa5405f80d10005)) (q (w 0x73c1e4854a8007 0x152e22e8476817f 0x29b253cc42f07b5 0x19ec6864a6d89e6) (w 0x4e453c8af68cf7 0x195a24dc49b092e 0xf6c24d843706ba 0x273224dc4f30c0e))) (q (q (w 0x30324e6c4a90246 0x32433a4a7b853e 0x128c23f40bb8176 0xa7c52582bc9513) (w 0xe1c4c6838c9533 0xe2c5b78386953b 0x398c38d4ab18cae 0xd8c36347578eae)) (q (w 0x276e25689da956f 0x35d204bc4f9012d 0x89c6d74ac189d6 0x15bc2f7862f0c62) (w 0x1222113cd2f0b66 0x71448b4acb8bb6 0x2b660ed81fa959b 0x17662ed85d90efd)))) (q (q (q (w 0xa7c5b180531631 0x35c07287488eff 0x275e09289d695b7 0x2bae08d81250e91) (w 0x53a576c0e90579 0x1c43a44aef81c2 0x33c4ec4af180d6 0x27664bb89b51c5a)) (q (w 0x34a336c0b90cd9 0xb14246812d113a 0x116433d892c81a7 0x2f618680bc825b) (w 0x25dc493821908e5 0x18402e87668433 0x31d425688e48cf7 0xf442a247679232))) (q (q (w 0xce019847e8a8b 0x14ba3b3c7671099 0x1e3c0a84b038b36 0x55a3c7cc7f02aa) (w 0x1e3e3c780e7004e 0x84410982351651 0x73c08481449613 0xa2c767410980ba)) (q (w 0x2ca62568c749627 0x2cc646f82a50439 0x30c4c881031ca9 0x13342628be2967f) (w 0x226a5a0c8e515f2 0x128c5a04b47974a 0x1ea40a84b4191ca 0x206e28b881a8f53))))))) (q (q (q (q (q (q (w 0x2d4e05480af02ed 0x8d441389e31099 0x2d5474d884c96ab 0x3b475887ec96ab) (w 0xb3c14982bd016a 0x42c30987630da2 0xcf41aa880f173e 0x2d0447987671342)) (q (w 0x6ec4728b551106 0x15745194b658366 0xfcc2ee8cbe96d3 0x1dac01d8677059e) (w 0x138406080b70da2 0x1d8c3ad8e6709ca 0x184c4148eb1180a 0x99c407818f16d2))) (q (q (w 0x2304489833d06aa 0xbe447f810b1236 0x9d419087ed0716 0x6ec0d98b651496) (w 0x23cc0e28b551106 0x27fa01dc7671682 0x1b4433e889d0682 0x13443f640b7851a)) (q (w 0x17521f9c30d0683 0xd42db86779b62 0x31c3f68dfb062a 0x72c46080c30172) (w 0x37ec2308d0c96cb 0x50c72e806107c2 0xcf4124838916ca 0x24d4348889d05a2)))) (q (q (q (w 0xfcc4ff86bd0d8a 0x23542a485630a2e 0x42c0e2891b1182 0x2dc38a855d052a) (w 0x21a45cf81a9051a 0x30140bd848a816f 0xa146fd8e5d0082 0x31c18582fd17d6)) (q (w 0x26444ff82490172 0x19f4498889d05a2 0x184c3b187590da2 0xec4348295016e) (w 0x246c0d488c11226 0x42c1bc88e5038a 0x2d544418b4111e6 0x7145a3884d0ece))) (q (q (w 0xee3b38b4111e6 0x2d0447981c51749 0xbc60040b78ece 0x5ee4f587a8805f) (w 0x1af449a8d6b12a1 0x13443f6830d13fe 0x7d409d846710d2 0x246c0d48cf919b2)) (q (w 0x1e3c40788f3038a 0x12bc017817b058a 0x6dc14686ea87e7 0x2c22230c4af005e) (w 0xfcc0a8422f845e 0x11840e443f3895e 0x1d0c0358ae301d2 0xb1411783f301b2))))) (q (q (q (q (w 0x12bc3c7802f02f6 0x2dc44d8b4111ca 0xbe426803b0f92 0xee5358ed91b69) (w 0x7f205bc4eb1b35 0x178c451417b851a 0x176c24241c98bba 0x31820e4c1c9017a)) (q (w 0x834425422f89ea 0x166c2ba85d687e7 0x12162098e8a88c3 0x3a2a218c4bd0862) (w 0x83441844bd898a 0x9a6134809c8ecf 0xdda3c7c65f10d1 0x99c10e437785de))) (q (q (w 0x27ae0e288668f53 0x27ac584c35110b5 0x2be42c249eb9062 0x121622484849683) (w 0x20c230dc61b1061 0x15e44184b5586a2 0xa7401a83ae96cb 0x2a7c1f38075096e)) (q (w 0x16ac2218455090a 0x19342ea805b0a7e 0x139c13381bd0dd6 0x8446b7853b069a) (w 0x30ec70987f30716 0x1ddc1468aad0fa2 0x281c42e89770de2 0x34342b0870f0e22)))) (q (q (q (w 0x12b442c84590572 0x215c45b861d109e 0x188442f8861172e 0x216c3b387ad13d6) (w 0xd64188b6516aa 0x175c2ea823d0f51 0x4d4548429d85de 0x133425e43e78c1e)) (q (w 0x12f62518af9096f 0xd64348ab90069 0x1b5a29fc3150711 0x28f41c245ab8a0a) (w 0x219454d88308daf 0xd6c09a848e8f53 0x2bcc13d8314891f 0x1ea401a4a27944e))) (q (q (w 0x14242bd403590ca 0x172a284c5d7082e 0x151213dc27b16e2 0x21b41ed45458c16) (w 0x183c250457b9912 0x10fc13445cb826a 0x18402e866e84d3 0x29842868b40887f)) (q (w 0x1ea63078cca8cdf 0x2ea42cc803b1061 0x27b41ec4a3d84de 0x198c4334a91948e) (w 0x2d5632e8868953f 0x10c41378831044e 0x12125b2c66f10ce 0x34bc5aa4b69898a)))))) (q (q (q (q (q (w 0x219c21884850982 0x2b0453c4b558cde 0x12143038c89097e 0x219c32e88690a1a) (w 0x24ba25fcb550cde 0x2da442c466f928e 0x2d9425f885b003e 0xd432f8850897f)) (q (w 0x12fc432892f93d6 0xdbc17f87f29583 0x1d9c3d68d0d109e 0x1c04498870b0d26) (w 0x22da5aac45908ee 0x21640b58b55160e 0x130426284c90caa 0x1d9c01a88510862))) (q (q (w 0x2b0443485fd0a1a 0x121624284bf10ca 0x1306219842f0cdd 0x21b4644861b14f1) (w 0x121442d84c11d16 0x143456088690bfa 0x12fc43284130862 0xfe01f8c7c8863)) (q (w 0x10ee303858d0875 0xb5e2fc82d70941 0x12162dc850113a9 0x143a25fc5670a89) (w 0x26c423945458862 0x181c616458d8192 0xa9c09782e28c37 0xa4410d466f8c1e)))) (q (q (q (w 0x39e0738b7a8437 0x17424eac4f30a89 0x10e40c645d18aea 0xd6c4d781dd07b6) (w 0x128c4ea49af9702 0xbcc12c49d590d2 0x235c242849085e7 0x198447188e5038a)) (q (w 0x106c1dd4ac18cc6 0x31c336402d805a 0x19443188dc88837 0x1094207466d8baa) (w 0x49408d8722881f 0xbbc1188258884b 0x155424a82e68463 0x18342b781dd1286))) (q (q (w 0x12564cc814284b3 0x26663dd80c30fbd 0x18ca088c5390221 0xbbc39e446d88da) (w 0x18cc0588b508c67 0x2a45a840ad815a 0x17ec17882f50e7a 0xa7c28b860d015a)) (q (w 0x784670821c815b 0x189a058c0ad0a2e 0x189e30680b1053e 0x704298823d0581) (w 0x18cc5a2821c8c67 0x2b405885530c4e 0x2b614f85170c1a 0x2c60e180310eb9))))) (q (q (q (q (w 0x2262313c65d11c9 0xc4319473d8cc2 0x18ce14f85170382 0x145c30681e512ad) (w 0x15dc38d4957853e 0x145c05880ad12ae 0x2c0c00640b1853e 0xbd42fd8465076a)) (q (w 0x153c1ec805505ce 0x211c670821d053e 0x16d430680b10a2e 0x14cc53f839885cf) (w 0x70c6dc871a85eb 0xb9c2ab81e505ea 0x18340588517015a 0xe6c0e182f485cf))) (q (q (w 0x145c2a9855103ca 0xb9c30680b1015a 0xbd40dd81a68163 0x233a0f2c517015a) (w 0x22173c60d07aa 0xbd61cc83b70b6a 0x28dc17a81a70a65 0x15440f08633043a)) (q (w 0xa7c30685571b72 0x2c417381e5015a 0x28dc50541a78a2e 0x70c29983b70012) (w 0xa7c30686330736 0x145c17381e5015a 0x159c05881a707a2 0x2c62348a0e815b)))) (q (q (q (w 0x1f2a0d3c6311579 0x49459d41c3832a 0x296445a872883c3 0x1f43dd41e5853e) (w 0x2a4c44c42e78f72 0x2f2157c2af0eda 0x1f447742f588b2 0x133418843b591c2)) (q (w 0xa944c643b7898a 0x11960618e0287ab 0xd7a2a7c2271069 0x34a2bbc40515f6) (w 0x251416980170082 0x1a4c368810b1cce 0x26c16840178ec6 0x1174541409b859e))) (q (q (w 0x1a7c35186690176 0x1272069c05d00c2 0x1bf430780cd07b6 0x12762c6847c819b) (w 0x1e421ffc4b307fd 0x12422c6c4c5099a 0x8b403f4491899e 0x8b60948aea80ff)) (q (w 0x21ba1f3c4f507cd 0x3bc4fd4633863e 0x1ca631788ea8e37 0x2a22423c13513a5) (w 0x1404260486f88c6 0x1bee65386fa8983 0x2282467c5651981 0x8c414e48a18c12))))))))) (q (q (q (q (q (q (q (q (w 0x22a609288a8853b 0x12e20d3c5ef034d 0x166401d44198832 0x8661d382188077) (w 0x432241c2110905 0x27b43f3410d8726 0x42608381088727 0xf721c8c3910e31)) (q (w 0x694001449b8936 0x27c12d809c8007 0x158c483425b814e 0x12ec66d44b991a6) (w 0x158c43c44bb836e 0x32c433471990e2 0x290c0bd47e78f8e 0x145c67081bb1c02))) (q (q (w 0x255e32e87c691d7 0x26363e3865d0f91 0x2cba4e9c65d1101 0xe6c52349fb904e) (w 0x2f8c007800d0012 0x1c4e31787129417 0x22420bdc1bb02f5 0x32d46034a0f8cc6)) (q (w 0x288c12b85529487 0x2fca53fc6050bde 0x113c1f88a0b0aca 0x16cc3898a1b0892) (w 0x812505c6430aba 0x175c22783bb0052 0xa0c2ce8cdb036e 0x15745058cd50796)))) (q (q (q (w 0x11841468a0e9417 0x283e4838e7b089e 0x3fa544ccd50796 0x9662d982590726) (w 0x118414686631111 0x158c46983f1089e 0x33541e58a890727 0x1c0c27b84ed04b2)) (q (w 0x282c03e84810666 0x7a12cc471003e 0xf2c507807d0726 0xe4e03e801f19aa) (w 0x28cc65a86630bcd 0xe4c2d98a911756 0x1f424084f709da 0x11c400f8a0b0aba))) (q (q (w 0x3fc1bd8a228727 0x16cc1138d2f0cae 0x179e224844086f7 0x17542cd81ed1af9) (w 0x5ac4b841ed8b9a 0x6a40dd854502aa 0xeec299850d0992 0x179c0f6844f001a)) (q (w 0x15c02786510bd2 0x288c002804900a6 0x11c40e5825f03d6 0x1f2a027c657067a) (w 0x1c244a88477019e 0xabc35e86c5126a 0xa5422c807d0992 0x6a40dd826f00a7))))) (q (q (q (q (w 0x18bc3288c6900af 0x1124227800d0776 0x1c641e58cd50aba 0x249419e825906f6) (w 0x282c1c986571d5a 0x7b60028471003e 0x5da358c6b11321 0x11c426d86b1016a)) (q (w 0x25445618b8892e3 0x14c4b84951859e 0x14cc0d481bb04de 0xbcc2f483bb0112) (w 0x19b414e859b051e 0x140f685cd0baa 0x33542ae845900fa 0x9641bd87190796))) (q (q (w 0x195c7568925067a 0x11c400f8a0b0726 0x39ec2b183f080a7 0x99414780988113) (w 0x7b622484410baa 0x1c641e5805719a9 0x254202bc01f0112 0xa54239870b0da2)) (q (w 0x258c11882c104de 0x14cc01883a10776 0x19442f480570bda 0x221c0f680890c5e) (w 0x3ab4027805307ba 0x120432b833d124a 0x33542ae845900fa 0xe4c1bd87190796)))) (q (q (q (w 0x7c12c84711416 0x1f6c2b187e2809f 0x198c5d9880c80a7 0x15e067807d0eda) (w 0x14c02b80bd1131 0xa5422c807d003e 0x15c6d4826e80af 0x1c641e58cd50992)) (q (w 0xdec2dc808904b2 0xbbc75689250726 0x282c02785bb043a 0x14a02bc01f08e2) (w 0x9bc26486b1019e 0x335422c81a90376 0x22412c87190796 0x282c1bd804f0b72))) (q (q (w 0x22600f839308e2 0xa42e2800518f5 0x22463485310776 0x157402b8b830bd2) (w 0xdec1e58cd504b2 0x7c2388a0b0726 0x1ac2027c04f0b76 0x6a40dd826f019e)) (q (w 0x135420b80530a6e 0xf2c38c804f0b36 0x9641c9837b19aa 0x157422c84711416) (w 0x6ec75f404f803e 0x220a029c5170856 0xcc202bc4810662 0x1f402b89d30902)))))) (q (q (q (q (q (w 0x1f9c5f687c680af 0x197448a828d1a2e 0x1402981df00fa 0x15c238801f0aba) (w 0x392c3e44089809e 0x1f45a3828d1a2e 0x224027801f0aba 0x15e0ef804f00ae)) (q (w 0x15c044cb6110d1 0x157403e847100a6 0x16002804f003e 0x14426807d1972) (w 0x19745cf4005809e 0x1f400280539756 0x7a002c04f003e 0x14e027807d00a6))) (q (q (w 0xecc14a833d10a9 0x220c434838b022a 0x213428a88eb051a 0x2e9432e889b11aa) (w 0x157422c807d0902 0x145c002804f003e 0x81c2f2405780a6 0x3a4c4a9863b0136)) (q (w 0x42c06587d7052a 0x1454475888310d2 0x2e9432e889b109a 0x157422c807d0902) (w 0x1429c804f003e 0x15c02985170a36 0x120c25d821c80af 0xa741778449089e)))) (q (q (q (w 0x2134146838d0716 0x2e9432e889b0f92 0x11c424080570aba 0x14c027807d003e) (w 0xa7422784ba80af 0x1f1c13f838b16d6 0x219c37a880d1c96 0x220448a88eb051a)) (q (w 0x15c48d884b0a2a 0x120400280530a2e 0x7c2ae807d08e2 0x197425c4005809e) (w 0x13c00280538a92 0x3fa002c01f00fa 0x844382404f851a 0xe744d9874e80af))) (q (q (w 0x1f446c41ed8736 0x884293420791ce 0x2c0978d4484b3 0x2c03c427f8c1e) (w 0x144464007800e 0x127a179c8971116 0xba41674331861a 0x2e2c58f42e985d6)) (q (w 0x11441f842eb8b32 0x13cc6ba437b8896 0x15cc6bc43938c0e 0x2f473188568767) (w 0x234c22c83250fb6 0x2d424a43dd80fa 0x10ae2098af6882f 0x2c140aa804b045d))))) (q (q (q (q (w 0x48e09189cd0952 0x1faa117c1c511d1 0x7144254441838a 0x238c00288f08897) (w 0x125625784a90907 0xa541678b350561 0x12ee260850e893f 0x324a28ac4130a1d)) (q (w 0x2a0a23ac45908ea 0x2e5c440451b88b2 0x23c419d87c70216 0x50a293c84b0af2) (w 0x270c3f3847507c6 0x1a4c3e3856111fa 0x238c22c8c930e2a 0x32c24f453191a6))) (q (q (w 0x14c403282b91132 0x324c38a86d10cfa 0x375c55c8881120e 0x11641f987c711a6) (w 0x23c4425890f11c6 0x265c4258b290a4e 0x127e03187a087e7 0x5ea293c19b0fd5)) (q (w 0x10cc05045318aea 0x1364732809504d6 0x6d4011821d0996 0x171c050402383f6) (w 0x1bac48d82370ca6 0x134330820303f6 0x13616e873f008e 0xabc52d802311c5)))) (q (q (q (w 0x6a430987630cfa 0x386c037855d03f6 0xa9c1528867009a 0x17b414985f3053e) (w 0x18245d140239132 0xa3c44c802305be 0x8c145838a8047 0x8e16f8603122e)) (q (w 0x3aec2338ccd0905 0x1448b404d892a 0x3a1c5da406f87e6 0x195204ac28d1186) (w 0xc52050c62f09fe 0x6d6101838d0a76 0x78c2aa805104d5 0x17e457340518ace))) (q (q (w 0x2b4451f40e781ce 0x49c08e873e83c7 0x212c0268156846f 0x3a41f984af122e) (w 0x39406b8adc809b 0x333475d42af853e 0x238c03788f102ae 0x1bc47884a9009a)) (q (w 0xeba219c04d11c6 0x2c821d7c45b08ba 0x39406b82371d76 0x238c03788f10866) (w 0xebc23b404d809a 0xa7c4f4423788fa 0x10ce026884a875f 0x2e6c39f804715b1))))))) (q (q (q (q (q (q (w 0x132e1d3847c8907 0x144c1e483a509d1 0x8fc21085a689b3 0x29c0228268847f) (w 0x15dc3a042698146 0xfaa210c6b70e96 0x1d1c356843f0772 0x15121dcc5b10e8a)) (q (w 0xb3a26fc4cd09be 0x13a649a89311502 0x1e3a27fcb4519e1 0x21444f584ad18de) (w 0x16c62bc8611006a 0x215a2e3c611125d 0x3a2a2f2c98b078a 0x175423085b90992))) (q (q (w 0x121c3c4828f08aa 0x1584556885d0fa2 0xd442882b90af2 0x25dc349810b0c22) (w 0x1c54734885f0e1e 0x171c43485e51a1a 0x1eb42d8885908b2 0x375c42b884f0ece)) (q (w 0xd64188b091062 0x31ba2d8c0bb0d65 0x20c52f45c78af2 0x298424285848bcb) (w 0x198c330886710d2 0x90231dc03510ca 0x16742e8466d805a 0x22dc105885a8ba3)))) (q (q (q (w 0x1fbc41846ad877e 0x12f625e88588d63 0x21a2359c1050915 0x329c433865d0d62) (w 0x18ec428803510ca 0xa342b78c068c77 0x137e25784de8d63 0x216c27984a90a89)) (q (w 0x219426f8859000a 0x12a45a044df806a 0x29dc530454594c2 0x16e42c288668d6f) (w 0xd469a88648dd7 0x1d0602481ea8e0b 0x15d40db81fd040a 0x1c1437547458506))) (q (q (w 0x1bac35b8a9e8dd7 0x1ade01a886510a2 0x110c22a8a8d07d9 0x28e4480858f0ba6) (w 0xfe2375c85710ba 0xd443288510d6e 0x219413786e487f3 0x217c31d884f006a)) (q (w 0x108426c84ca8d6f 0x28e44808c8b0852 0x215c1d2885310c2 0x9bc42f885d0a26) (w 0x87c25e803510ca 0xfe443484f30c36 0x13cc30d82871b8a 0x1272210c3f910d2))))) (q (q (q (q (w 0x1ab41e188591472 0x217428983a506be 0x18ec42780bf10c2 0x215c01a886504de) (w 0x5c40bf40bf90be 0x1dac2f3863d0116 0x1d8c3ad83bf0d3a 0x63c3098eb11cce)) (q (w 0x157430f833d0b1e 0x194432b85d30fe6 0x13dc3e88b670baa 0x12dc26885b91256) (w 0xd443283f90862 0x216c31d884f0216 0x21a44ea8a6110ce 0xd4137886482e3))) (q (q (w 0x5fc35b861282ff 0x5c4302803510ca 0x5c643489d510b6 0x219c2108575017d) (w 0x181c2d485b90b0a 0x1d6c49389770862 0x1d644e787610de6 0x216c27982270c26)) (q (w 0x21a401a8865000a 0x2fe0b888591062 0x1bcc05f85d10dd5 0x184c3ad8761124e) (w 0x89c42f828d0c36 0x2194002885b09e6 0x21644188869006a 0x2fe21883f902e2)))) (q (q (q (w 0x13cc1fc8a0b0c35 0x219442c800510b6 0x21a40b880bf006a 0x5c62278460817f) (w 0x8dc0bfc1071615 0x1d6c349897704df 0x28ac51e86130ec6 0x161426b84d30846)) (q (w 0x215c31d884f10c2 0x2d8401a886510b2 0xd7e01a8865017e 0x2fc1af84cf16c1) (w 0x22205fc03510ca 0x2fc3d684df0a8a 0x301201ac03510ca 0x396a044c0630326))) (q (q (w 0x1d8c36887591c9e 0x15c41c540bf8216 0xa344fb435f870e 0x108627b8af487f3) (w 0x1902218c563118d 0x163c32b85d30462 0x240427b85b90892 0x131c26988d717ee)) (q (w 0x184c3ad8927099e 0x231c218862911ce 0x195c11885d28863 0x2fdc27b85b90892) (w 0x166458f84c709a6 0x134c5fb44b78c52 0x10c447487130b16 0x2ba401a4431896e)))))) (q (q (q (q (q (w 0x33c186881c896f 0x20fc73180350c26 0x132446b87df074e 0x231c5fb8565098a) (w 0x1eea25ec4490826 0x13dc198850f095e 0x13142688bf70fbe 0xc9426d44d9899a)) (q (w 0x15160678d8089bf 0x1f7c26a84c909bd 0x19f426c88d70a8a 0x157c14a86130ec6) (w 0x1fbc474803510ea 0x23c425e86b11cc6 0x198c44688e7107e 0x302a25ec43111e2))) (q (q (w 0x10d652389ed086a 0x16cc28b856703cd 0x1d1449241e78c0a 0x20fc04a89e306c2) (w 0x1fbc41f4095858a 0x223425e809510ea 0x25621888f10cc6 0x184a218ca4b0069)) (q (w 0x131c5fb44bd8bea 0x16642ba81711266 0x235a0b8c31718a2 0xc5e3ef80cf099e) (w 0x5c44738565118d 0x26d43ad8613107e 0xbe419483171a2a 0x20fa0b8cca710ea)))) (q (q (q (w 0x20fa0b8c171049e 0x23c40b880351a56 0x23cc330865d111a 0x1b7c1584095812a) (w 0x5c606782950602 0x2fda18bc3230069 0x120a194c4ed09ee 0x367c2b681e301ba)) (q (w 0x195a0f1ce01131e 0xaec48d8ad104c6 0x1374149833d0c92 0x72c72d82d105a6) (w 0x1d8c36887590216 0x6ec02687c70a62 0x22ba131c1c50c26 0x814024873f01ba))) (q (q (w 0x98c2ae871b02f6 0x7140dd8e01131e 0x26b44cf8c1484c7 0x78c44044839496) (w 0x78e0e281bb04c6 0x604568808b04d5 0x191c34e89a1051a 0x2a9467987150b52)) (q (w 0x1e844068aff0332 0xb7401180f91a5a 0x18cc220891b104e 0xa7c2b68c331632) (w 0x12e402687c70902 0x23f428988d3078a 0x8e0e2890703c6 0x10b4325845f0771))))) (q (q (q (q (w 0x1bcc245848913a2 0x1d847338931154e 0x60c30981cd0eb2 0xf1401188810216) (w 0x243c48388d30972 0x71402687c7117a 0x1362b5817a8047 0x78c045cbab0c25)) (q (w 0x6644a286910ec2 0x26b455b80b50f42 0x1fac21987c71496 0x8a0b3c1c502ce) (w 0x764241404d809a 0x59c20f417b83be 0x3ac43ac880d1cb6 0x2eac21987c70116))) (q (q (w 0x26b407687eb016a 0x18cc4fd4181838a 0xcf441441df853e 0x1e840b386c7083e) (w 0x37447588199101a 0x26b405a80ed0fd6 0x5ec0268bab1496 0x1f1c0ef88810216)) (q (w 0x29220b3c1c50866 0x2ffc06088d300c2 0xcf40208dfb0706 0x20a42458e5b0b4a) (w 0x1f1c0858539117a 0xeb2060c9310866 0x196c13581a70872 0x107c30283610b82)))) (q (q (q (w 0x90c13a80c109ba 0x1d6434981670422 0x77c440808b0ec6 0x12040bd804d1756) (w 0x137469e404d838a 0x1d6405f8e5b1236 0x241c5d5808b1072 0x10cc3e3810b0396)) (q (w 0x134011825f038a 0x78c0c0408b83c6 0x13401181cb0116 0x7540ed84828117) (w 0x134011808b1102 0x159c6704023838a 0x17ac0f2404d8a2e 0x2fe3d980348117))) (q (q (w 0x2582060c14b01cd 0x292a073c6d30c22 0x270c1278a3304ce 0x1f441d828d0af2) (w 0x2cf44628997118e 0x59e36984ad06be 0x5ee478806f11c5 0x60619183f90719)) (q (w 0x11f20b3c1670069 0x17f436c41a7881a 0x78e5ba8a4083bf 0x129c46383dd1075) (w 0xa5446286d311aa 0x12b42e3883a84c7 0x98e0b3826311aa 0x1fbc1ae839703c5)))))))) (q (q (q (q (q (q (w 0x17f40ef8a13161e 0xaa413188d510e2 0x289c3ed41df82ce 0x1bd446980bd0ffa) (w 0x2314463807d08b2 0x1b4c14a84ad094e 0x342a05ec1df02ce 0x20ec14685791cd2)) (q (w 0x231c22c88a30b1e 0x231431086d3094e 0x2ad446987db16ea 0x180c6538a13161e) (w 0x77c32180bd10e2 0x239205ec1670552 0x35244e4899300fa 0x734122825482cf))) (q (q (w 0x77e1a5824b0b5a 0xb3c1748249041d 0x13cc19941e385a2 0x91636b86a8841f) (w 0x28ba125c41d0b4d 0x1447242558196 0x99e32e826391e6 0x143ee426b82f6)) (q (w 0x146d242758fbe 0x2cdc01a42e997ee 0x12402382dc8647 0x23a400288da86bf) (w 0xe5e14880a48707 0x26ba1d6c235104d 0x8c42543b9826a 0x1f1a011c8f102f6)))) (q (q (q (w 0x71404a43dd8866 0x10760e288e6881b 0x1f7a20fc46d001d 0xfca216c7dd00fa) (w 0x1324004446d8cbe 0xf442aa448389aa 0x8f42d344d98b6a 0x14c633e833089bf)) (q (w 0x45608a83c70915 0x138427283c71c09 0x12346a88a091766 0xa1e3c295058a) (w 0xa5416782cd007a 0x1b2c1d18e488007 0xb3e22c8c5f078e 0xf1e5578da71551))) (q (q (w 0x23f2272c2bd0069 0xe9c41e441d883a 0x42c63845719076 0xfbe1f7884a8b0b) (w 0x20d22c5c5070ca1 0xcc16043ef87de 0xce32889470be6 0x22322d2c1031bb5)) (q (w 0x1b822d3c88b00fa 0x2f7220fc41f001a 0x4b441f45ad868a 0x2f444445c7907a) (w 0x30c47683308ba3 0x18ce0c786be8beb 0x11b231dc0bd1965 0x31d425388c700fa))))) (q (q (q (q (w 0x23544448b29118a 0xfca325ca9b017a 0x129c463807d0c76 0x2a6c46a84ad118a) (w 0x1a76067851a8c77 0x1fc42c385f31311 0x161e55c80f9020a 0x1aa655c884315ca)) (q (w 0x295c12d80850621 0x13b428584fb0f0e 0x204c2438b6d09ee 0xa7c52c88350e06) (w 0xd44cd83811402 0x1a4c35480b50196 0x11642c384890e2a 0x1eac55c8843078a))) (q (q (w 0x2d5c55f8b3084b7 0x20cc07c860306b6 0xe060658b5d15ca 0x393426e85f305c1) (w 0xb861ae85fd0cae 0x1cec01a85310f9d 0x91c149829f062a 0xb842d484ff0b76)) (q (w 0x9144218513017a 0x1b644258ab906ba 0xc8401a42458bfa 0x1b1433989a4848f) (w 0x254c0e685710752 0xbf41858a2508ea 0x171c22c806f0196 0xa54422883d130e)))) (q (q (q (w 0xb8641f83c50216 0xb8218ac3c70069 0x17f455c8843156a 0x9121e3c4b7017a) (w 0x20cc63b88410ac2 0x2f455c8843078e 0xe940884245907e 0x91465587aa878f)) (q (w 0xc42122cdf30bfa 0x1fc426284cd136e 0x16c1cb8a6288eb 0x2ec2244c18f1252) (w 0xd461b830d016a 0x12243d584b116fa 0x143c268843d0f9e 0xd3455a85eb0892))) (q (q (w 0x2ae442180bd078a 0x44c122884d09ce 0x22b44198bcd107e 0x212c2568d7f08ea) (w 0x2dfa21ec3b7099e 0x210c273845915fa 0x213465e83a71572 0x20f46bf8841048a)) (q (w 0x48a23ac0bd087a 0x1a7441f848995f2 0xa5415886c50e12 0x2bcc17c8ca11066) (w 0xd451387cf019e 0x210423a87f10b02 0x2f421e883d1afe 0x265c1c0883e8563)))))) (q (q (q (q (q (w 0x160401a82b10f56 0x2ae442184750fe2 0xac621e883d017a 0x210c2c083810069) (w 0x12cc3d580bd1572 0x20f415884a7107e 0x105c15e4381887a 0xd4149832118b6)) (q (w 0x1a4c41986f50bfe 0x4143e787151426 0x2ae44218615154a 0x20f4122884d017a) (w 0x20fc25987ab087a 0x1fc2122c2b1094e 0xc3a122c2450702 0x1cc2158c6750d46))) (q (q (w 0x33520d6c3b1035a 0xd215ec55d1142 0x141c0c243219782 0xe062f8847e830b) (w 0xec603080c70285 0x105e28784f7076d 0xeda21ec1050111 0x213421e87f11256)) (q (w 0x91442484a3107e 0x11c44b487ab0f0e 0x79c12f8434887b 0x335407f82bd1976) (w 0x5dc4a587ce83cf 0xd8c11e816d0fe2 0xeda0b6c92506ae 0x940b682bd9a66)))) (q (q (q (w 0x16c003804500f2 0x159c11f80a70146 0x1c4c2d98a430436 0x11540e289690f56) (w 0x1a4c41d843d0522 0x21340f386130ec6 0x212423884a3107e 0xd7415e4007848a)) (q (w 0x210c1e286451066 0x1eac0f38613000e 0x21242518969107e 0x11c441d884d048a) (w 0x105c22483b6800f 0x2260818088808b 0x1e42680070089 0x2edc01a80cb0a8d))) (q (q (w 0x18c0c980891066 0x13cc30d8a0b1076 0x212441e8005107e 0x116003884d048a) (w 0x8cc2f785090621 0x2b246998c0b0712 0x186c143872906ba 0x1441f84f308aa)) (q (w 0x9144248007107a 0x73c2d840a3909a 0x32ec421416d839a 0x28a40b681cb1082) (w 0xb4c2f1829b08ee 0x25dc1c5833d17d2 0x184c3b1875b0da2 0x1e1c05188330206))))) (q (q (q (q (w 0x20ec4228837008a 0x186c5058287043e 0x20f4002883f09e6 0x1c42682451092) (w 0x1145dc87f0808b 0x1c41e8005107e 0x11642682451092 0x1c4c4368a791911)) (q (w 0x29b457c844f0622 0x181c02287ab0952 0x20f4002883f09e6 0x21341228849000e) (w 0xe2c0e38386800f 0x35744b78216808b 0x177c28f8a5a8147 0x25dc3b1867d0bc2))) (q (q (w 0x3fa0e3c0cb0eb6 0x1e207fccd5097e 0xd203cc0a5190a 0x2be44f240ed81da) (w 0x212c64f883483cf 0x86e41f8245038a 0xc141bf82230c79 0xbfc2ee829b02da)) (q (w 0x65450483451732 0x1c5434986d10dc6 0xf14686870f0ed6 0x307c188416d88b2) (w 0x9f426484d50106 0x1fc427d8e9f145a 0x31cc3c387cf02da 0x1c3c3498977090e)))) (q (q (q (w 0x42c68680350e2a 0x20d4422883705c2 0x2ae442183c5048a 0x5b641f883d08b2) (w 0x16c03d828916b5 0x13ec74f8b8d0f0e 0x1fc452a814702ea 0x1c2c08286930d32)) (q (w 0xfbc0cd8aad15ca 0x20cc12d87cf0342 0x20ec41e87ab02da 0x17f410d84ad0966) (w 0x714425865f109a 0x20d455c8843107e 0x279203dc997048a 0x5b642684c7090a))) (q (w 0x212433186611096 0x131c0f3421b80f6 0x20d4003865d1096 0x79e03d88490436) (w 0x1eac42281a104dd 0x1a4c4bb84d70846 0x3fc30987630eb6 0x3fe65388331076))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6287759928510736227634059071914005),(2,8120885333),(3,12953387134),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,74960116142588407275249749),(11,933433086857085603257308643353),(14,6247229765882061438279230744051718),(15,66527433515093),(17,9298122889584891101305),(21,139102650900633),(22,14228693133),(23,139649050722388),(24,8560320698774942154901),(25,42374132427736578579893967428821360788),(26,1474612),(29,9335092958719265833129),(31,886458763716739102561779728391),(33,124824173590529663033212935),(34,16980123838),(38,127008962420909),(39,1026926829791813737),(40,71939609694261269792940167),(41,1144052859253235817),(43,1135012671898640540),(44,59848580340445931772117127),(47,10330469431197724491796),(50,6235476935654773530689),(55,138546787311701),(60,62870636630562972860792966),(61,2039976),(62,16979255381),(63,1207024624592855044),(68,36573843294902875569987601),(69,7785390790851347792020),(74,14362288214),(75,932332544510337159),(77,93702598165046504173256710),(80,1148553159608090783),(81,37781219506949420338094105),(85,8597155608787969843348),(86,127008962437301),(88,9335160511064878801074),(89,968373436358566035),(91,1108005919353659542),(93,14942245541958624911366),(94,16711688264),(95,9408969986661927780404),(96,7859128211055597133957),(102,534855084482648918173072826518),(105,841887784256970507512711421961),(111,761194658957279365),(113,689132662241525788),(115,16711360584),(118,117108525670452),(121,41376886887579084347701513282959671448),(125,7181353014),(127,626462647279028039030112460885),(132,31132533327436932286980103),(134,119998505593084561550729220),(135,116561924366471),(136,59485508650031222213458178638443257922),(138,12617996332615961337863),(139,116561924366473),(145,118211325714585),(150,26297272838395678129823769),(164,9408884439714182652111),(169,65289890352962715876794501),(172,129757876101284),(175,85837090770293658451419156),(176,389329884951174371177438964367626783047694),(177,3468379745757778092054),(179,9335174025161825656958),(180,48060594305461619596001413),(181,810733705034899477),(182,139102650695806),(184,210469454010727376716709494813),(189,138552828133500),(191,10330505474288394600455),(192,16980123829),(193,31435871731111196889497625),(194,9408771827179013193873),(195,972878135497531540),(209,12953452605),(210,548888),(211,110024793861848718062747668),(213,67102135271649454511538321),(214,257522057164249040121491521541),(215,1315079681447600132),(216,1315106069726666756),(218,8560158541697680384136),(225,5829873724570430832665),(226,2072663),(227,13909299949570896601113),(228,563009332753899549),(232,1031441424804364421),(233,99135754514013029111234565),(239,8620910540316525224013882622099503),(240,1040432131183157383),(241,51510100117918976274520047852777078806),(242,9076662876011016405140),(243,14497276072),(246,65289927048272686871511094),(248,7674714831655569309836),(251,9335115465172194959549),(259,1139536064413335652),(261,1108007568553976006),(262,16711491737),(263,140202162446508),(266,8781695134059420057773),(267,11363757329598631878681),(268,15385052987366054633508),(270,12483674284),(275,140203236507817),(277,6715299436706505596949),(278,824242854582845526),(279,139103657705574),(280,12819341489),(283,102762605759835960454053894),(287,138554371768461),(291,106115556941876),(293,138554371768492),(295,12953551017),(296,106115154387101),(298,1697903792319922201),(300,107598382910851810972803117),(302,864774699728445464),(305,1144031967324389497),(307,1144031967324381305),(308,8818480512723286368396),(309,1144052858180239481),(311,6896712543703238274697119500804116),(314,963886878959804444),(316,932349587141869713),(317,139103590424753),(319,69521425950599287018021011),(322,3456759802610970293228846808983953707041439748),(334,127557309030589),(342,12544168813478311010341),(343,9076694401208408023189),(344,51177306289149382257757807293560307716),(348,761165517469425716),(355,9150409306713055330424),(356,9150400305008204243029),(357,1022571721747150195295640870967),(359,2150150845246279905318837460312095),(362,1117015316825890936),(363,74357129229051205103542439),(365,815235655193903188),(366,104465886920854),(370,99517413433477),(371,1139528367697231896),(372,8043744303019680432249),(373,1139536612960993444),(374,130870721258093759498174490),(377,1117010369560707136),(378,4612077878327770497053),(383,10330568530181138620436),(391,762659319474357768217977626628),(392,119860593524904),(394,140200685740084),(395,139101174472756),(398,1139536613699035293),(400,103366039478324),(401,12953509940),(402,140200685936797),(403,1139516821416157343),(404,1148540514888941654),(408,11363757328498918924313),(409,140202632208556),(410,1135012671898681500),(413,16712007833),(415,14905446628856175190060),(416,139652271947804),(417,7674777876553733906568),(424,16711868585),(426,106115691282591),(431,104465886683271),(434,105015642783903),(436,9335007370532249829406),(440,38386604776478418539880473),(441,864796144030818462),(442,5152348602382944499075917903282326),(443,9371806280889344049310),(445,119860794368072),(448,1130522268021588116),(449,1035945576267456614),(455,80273342496835),(456,51177306289150289321057413483997577222),(457,1148536666665402503),(458,933483862479563845810688286745),(459,936854835097092232),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(469,846844682422641374280326504479),(470,869299744128032933),(471,968374537346662550),(472,10330505473188882989061),(473,16711983319),(474,1139547059529613432),(476,67103315984886055304503455),(477,116561924366468),(478,125358017388676),(483,32705068839447375470939411342793713010855155146818),(485,126459139006569),(486,3837386685925652897799),(487,139102046912576),(489,74357129229057803783684231),(490,860288146155643045),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,138550612819992),(495,1139494274313134101),(499,118211795673247),(504,119860593524808),(505,16913473660),(507,112709740839044),(508,139101174407345),(509,113809252466820),(511,1121496923200757896),(512,120406322233476),(513,63475357754257671850197139),(514,13208413748962578186278),(516,1022576859608056048777141886980),(517,15385052987366054699085),(518,16980295801),(519,108211478896886720404004943),(522,130857454641328),(524,76775349870719781284741294),(525,14499438108649850052614),(526,125358687879268),(527,609134811680946110720869097650),(528,17114529999),(530,7822243730107432730708),(531,171523084204925404256942723121139979304968),(532,886464203882927368394676707396),(533,118761685885087),(534,1139528367697264668),(536,106115557081140),(537,138550613057660),(541,9408979014206107541697),(543,14647043593583743614985),(544,85770229178396),(547,9371648620261259255829),(549,11275305047),(553,923334691171475592),(560,1031438677635891369),(562,10330415388002196004872),(563,972894629648474259),(566,138555176247361),(567,140204712583327),(577,13825712261),(578,140204712845519),(579,10330505479785952755729),(580,118761685508249),(582,1491011),(583,74357129233564151250870431),(584,16980230228),(585,12545173125540996358164),(586,1135026413377650809),(588,999917878962077846),(589,5172583966638990021056375041441926),(590,841831266384576189692098322438),(591,9297807599670575439881),(597,16711868569),(603,17114341428),(604,1135033558257049705),(605,1148539965267435727),(606,4464580474287509905446),(607,127008962699471),(608,1148536666665394383),(613,1531279404348022804),(620,1044962121573064870),(623,1135037413527748797),(625,136904767750198),(626,103366039601204),(628,15237402456538739040278),(631,84628017354219986402648089),(639,74357756485899307592335528),(650,14899937485),(652,15436906723),(653,12544240881519320178708),(656,1139547607807819828),(659,9297861642865567080473),(660,11363577191111229612061),(661,869296994207998111),(662,13208364209366677250121),(666,10367493555622657843225),(669,12953444519),(671,869299193499730077),(672,124825465155388385798840342),(674,11363757346091440709661),(675,4464580457792821952520),(676,1144040757646008425),(677,186922681139219),(678,12618144951404469870623),(679,1148544913472225344),(682,1071984270166769830),(684,17114800357),(685,71939609662750368669941926),(692,16979230748),(694,959367338091946117),(699,7424248318090267605799171332358214),(701,631423777459952433327488295118),(702,8296352310013454361379438493581316),(703,1387141674538803220),(704,12953493663),(705,36573843213825437893599252),(706,963857185367072791),(708,819741999438700567),(709,9408965512754617770143),(710,136353737719928),(714,117658012811350),(715,37480722203628425615786021),(720,4827787959666002072814074915397640),(721,16846364841),(722,10330469445491778330632),(723,1139528367697559616),(725,9408947481310657765533),(726,25692071991256025976217620),(727,1648378493358686254),(737,26296424243129542303227924),(740,140200014766233),(741,8191322758108935544991),(744,16710697024),(748,4538385488073689047113),(754,936843840786145422),(755,1071978770998018190),(762,37780887443024900887068680),(778,4685864854621132136473),(785,8596943904965632106561),(786,15237573608719084118071),(787,1144030861974249556),(789,14899937425),(790,71335183677954199131553924),(793,148569429399759833485304578068),(794,1144052860663316671),(797,136903761666120),(802,933483862479563845810486960153),(805,16711491656),(811,140203706269886),(812,139102583947348),(818,136903425572948),(820,1751936540138848260),(821,129757942718609),(822,71334445664062866655125668),(823,118209782268051),(824,1873515038850056200),(825,1751958533056086060),(826,1823994134176776196),(827,71939646596776407676010630),(828,15385071003414905397316),(829,68623504908040331697814292930874253321),(830,3547445),(831,14352044320389790793794),(832,7674561686727914750087),(833,1040437629076996246),(835,841831266974903526344485814276),(836,139101174407344),(840,3514649),(841,3547417),(843,2535556242401824443232662807896093),(844,3547421),(845,3514655),(848,3252517),(850,3186983),(851,125909249401001),(853,3350823),(855,1783483730447679532),(857,12617996332615759814681),(858,1842030525603495980),(863,18135916674775919785852948),(864,139102583783488),(865,1148555360644874430),(868,1265544484197122068),(872,3547447),(874,1148544911861424294),(876,1148557009912512705),(877,1148548761762848927),(881,3547457),(883,140203236188319),(884,139103724937428),(886,1144050653183541313),(887,1031424932129742981),(888,3481929),(889,3514697),(891,3219821),(892,10810269458237556883522),(893,869295344738861086),(894,968374537145360519),(895,513186687580872898765867060572174262935560),(897,140200551833772),(900,3514709),(902,31133566489239492302766102),(905,17114652891),(907,13134550211474074664996),(908,1035927977974374454),(909,1044961021927006341),(910,1026900988382969956),(911,1387190602873364533),(912,80273342496840),(913,954843394345042004),(914,864771401797632064),(917,3449189),(918,3481957),(919,136353267556472),(921,954848893111279751),(922,232759023736076107084845989908),(923,3481959),(924,15348159483824466067464),(926,1135012667737473145),(927,1134987379439861884),(928,1035927981531652233),(929,1143994578694602878),(932,963850593599782998),(935,819735405523927094),(936,1860053722890649650),(937,1035908187637710950),(938,684627416702812184),(939,9408708752593296326708),(942,1031423832416747653),(946,657604719426961424),(950,1134992872366907445),(952,1148554259388268664),(954,8412530547011919970441),(957,36573843204818238504640534),(959,1148524020133961863),(968,1117012568181407864),(974,113262583849024),(980,8191327264458147291289),(986,9150409303414520447096),(993,36573843357957120254713887),(998,27918278760),(1004,99135754586070623149301765),(1011,9297969744653746610197),(1020,1148556459015700687),(1021,711649014467035166),(1028,9150296695277598728215),(1032,1148557008100057269),(1034,26296424220610443178385433),(1035,9076770979995400183955),(1036,14942159953224739758086),(1037,8560329707622524969126),(1039,4464580473187864035348),(1040,1540282755445891091),(1041,824254950418931862),(1042,4685864846376405737503),(1043,106115691372716),(1044,36573843389496062011432982),(1045,139101106339868),(1046,9150454360303662465054),(1047,9224480048822248685746),(1059,968380035039117471),(1073,83571205439512),(1079,118211795779732),(1085,711647910324084761),(1086,1139511323186667673),(1091,130857454837965),(1098,1116971880478351369),(1102,11437373172956055117849),(1103,1144019320927789214),(1105,37783433354946641343717405),(1106,959366238378950809),(1107,1121523860765065240),(1108,972895729294188679),(1109,711652309847171095),(1110,16711852215),(1112,74356280566225577106915463),(1113,9335183005420965167254),(1114,1148518522240204950),(1117,1116972980930379896),(1119,38386604753960420403027993),(1124,139103590703292),(1125,18135842811238431282331656),(1127,99136381775375726545518600),(1135,9076667379610442629270),(1146,255041944922882352690147565590),(1148,881501563393400308432514744324),(1152,107598382910852910686052425),(1153,1148518522441482390),(1158,9150287705672744869909),(1160,139104864895004),(1162,138551351042169),(1166,1107989974220185750),(1167,846776247090651269),(1168,8377244288122392044371283758735433),(1169,779213455781740692),(1170,140200686117036),(1171,3416421),(1172,28412966809682178847457288),(1173,140201625657503),(1174,11363577188362450542617),(1176,3383639),(1178,3383607),(1179,10330316308810393894920),(1180,1265545583842967574),(1181,18740379584583234373206036),(1182,3136239256746529644569),(1183,30225580658762184805892100),(1184,131401304367238),(1185,1071984270166614182),(1187,140203706269907),(1188,26297162157915840696205332),(1190,1540282755446104086),(1191,1396149973036736534),(1194,1148536666665402518),(1195,1134990677504892952),(1196,10330505459994743455761),(1197,11363568183911840456729),(1198,1040435979809628329),(1199,1062963875161890992),(1202,3800484190580992712726),(1203,3468379745758919294996),(1205,1148544913472061599),(1206,140204444524713),(1209,1076487319165960318),(1210,1148518522240098454),(1211,3416405),(1212,8781695141205171814550),(1213,1139538264443338948),(1214,968378385771675798),(1215,631425893670432554441829171358),(1216,129757942767783),(1217,1062977069368598703),(1218,792353564936710433623025090592),(1220,140204511256735),(1222,1144052854018744344),(1223,106115355779241),(1224,1387138925356941332),(1225,136905774579798),(1226,9150274193224595308596),(1227,2040023),(1228,7895909108658213396501),(1229,16711876791),(1230,103366241001619),(1232,106115624304809),(1233,9076843046387410395302),(1235,140200685994143),(1236,3088693),(1237,6641530511650326749316),(1240,32039670540121858879045636),(1242,3416373),(1244,2793781),(1245,586846752337617685906125824068),(1246,2924885),(1247,7707625167042290613441295746039828),(1248,9335034403677772824780),(1249,1121522215525195945),(1250,7822243731756700311687),(1251,1040432131384615062),(1252,17114800360),(1253,3088725),(1254,118210788843673),(1255,3383655),(1256,12618036865012607426579),(1259,9408663735840825090183),(1260,15384967400829850394653),(1261,17114800341),(1262,140202229760159),(1263,9371806280889343991966),(1264,1035947775090065607),(1265,12953567401),(1267,2287643992258964013076),(1270,140203236565127),(1271,3121509),(1272,11437553318590417354790),(1273,972863841443577989),(1274,118761685901457),(1276,1148557007630278815),(1278,139100905971886),(1279,1387141674270367780),(1280,100617461989524),(1281,12581147876616525348872),(1282,1396149973036736550),(1283,3514711),(1285,1148534464822845545),(1286,1540281106178498585),(1288,999917878962077875),(1289,12953510045),(1290,1026926273861558336),(1291,70126220933327874010955926),(1292,74357129233564148096352388),(1293,130857454665901),(1294,136904768676053),(1295,9371603588666186735681),(1296,8191327264456335212694),(1297,140204578291884),(1299,12953313437),(1300,1531279404348096585),(1302,9408654724793481027741),(1304,77078356052838589461323934),(1305,9298230997419579277484),(1306,9408839379524156366998),(1307,9076816018191838306482),(1309,609136625549164755797656281223),(1311,103366375415972),(1314,11363577185613537116185),(1315,140203236565190),(1318,103915996954781),(1319,22885113960),(1320,136903426236500),(1321,36573843357952170841579545),(1322,10330505479785952739345),(1324,99517749108884),(1325,11363577184513824161817),(1326,38386530966984125631946777),(1330,119860593139859),(1331,215427259534881771005071794196),(1332,418455773613162511170026414145),(1333,139103724937380),(1334,140202162651289),(1335,25692699076967891776733192),(1336,1040449173949063318),(1337,6678405983748827086872),(1338,11437274089914821238809),(1339,140204713033943),(1341,9408979012556504359093),(1342,12101951365465422479368),(1343,77078282337941882249027756),(1345,12544240880419607224340),(1346,9372053975570247237780),(1347,9224480046622218576019),(1349,9408947493956987871391),(1351,186926976639058),(1352,1148544913942167758),(1354,215426352397781691466688806934),(1355,76169411045732989051043988),(1356,869295345544577172),(1357,17114800297),(1358,106115490070693),(1360,113260906135695),(1361,7748766872050519959116362566647870),(1362,103367843513964111937658905),(1365,6715317487940734992405),(1366,1531271707766267929),(1368,1148555908588511422),(1369,25692182568133827909287944),(1370,16712122581),(1372,2040039),(1373,9261373541367982907558),(1376,116556353404993),(1378,9150553435095270719608),(1379,1044961020786090148),(1381,1540298698364862486),(1382,136347764326487),(1383,423386199433068564),(1385,1148555360443285663),(1386,56826376422338053885018252),(1387,102767107247278954608328724),(1388,6752301057431852613767),(1389,7896021699202881994838),(1390,9076694401208206639236),(1391,267426484357436302620157837320),(1392,135802303979684),(1393,118758464233607),(1394,3800421139085892173844),(1398,959370086871089305),(1399,815237854485725320),(1400,7895967656007152246870),(1401,12953551007),(1402,14899937487),(1404,14497276111),(1408,9076667382909313130665),(1410,118757524684933),(1414,106115489849489),(1415,12953551031),(1416,139101174309023),(1417,869287647889318033),(1418,96766755192968),(1419,16979132444),(1420,1148524020133937318),(1421,103366240837765),(1422,7084207323526202368121),(1424,118207768871048),(1425,1135023662853726292),(1426,139101174407316),(1427,7969952822025031950489),(1429,124807187701924),(1430,124806717800596),(1433,1148536666665304214),(1436,1144014369299832886),(1437,1040432131183132807),(1438,12953493677),(1439,2029380558681591226393),(1441,3726665689088762912790),(1443,1144052856703139961),(1444,1107986125795221654),(1445,130857454657712),(1446,3210116310531607797785),(1447,9150233644881338966041),(1448,1040435979809628310),(1449,846763051743076492),(1452,1148518522441531542),(1453,96766755176584),(1454,31133049971391630902763540),(1455,13208332683068834390054),(1457,1148524020133961878),(1461,106114684649631),(1464,139101174472878),(1465,1531270608053510173),(1466,1135011022027219100),(1467,1144039658134085701),(1471,12618036868861838114889),(1472,869295344537821334),(1473,1148553159809417388),(1475,1148518522441425049),(1478,9408947485157673500831),(1479,1135032458745126981),(1480,1044961022799544357),(1481,125355601207437),(1482,12544240880419002884121),(1483,16712007863),(1486,824258248953725061),(1487,1144039658134380649),(1488,1026907584580100126),(1490,139654889152577),(1491,7785350250756039655556),(1493,1135032458745421929),(1501,106115490046097),(1506,12618036868861838041110),(1507,3136252754899148914708),(1508,3136252754899148898312),(1509,15384967400829514850324),(1510,16711868629),(1513,1396149973036507155),(1514,1148557008100319422),(1515,1531270605033340933),(1516,869299739899117598),(1518,25691961310791583718907924),(1519,3136315823437887479837),(1520,981897982156210240),(1521,1144034165945630846),(1523,77076068480927015890034836),(1524,11437260579116744433689),(1527,886453928013460644046087569431),(1529,1026940575633997924),(1532,9298127387684947132540),(1533,15385147564608570695757),(1536,972870438513442949),(1539,1148545463832150192),(1540,13134568226422474448964),(1544,8412417914134711181333),(1547,126034243319974085320417305),(1549,140204713099471),(1551,932341890560434316),(1552,9408947485158948716732),(1553,58035486812987758201766036),(1556,140202162200721),(1557,186923084324932),(1558,1148553159809441964),(1559,257515709381282286892631638024),(1562,106115624304785),(1563,8412688192243149996164),(1569,77078097870501145153880262),(1571,1148553159809269919),(1572,77078097798419908259995805),(1573,19647073881740212246355976),(1575,1148536114761867423),(1578,1148544913472209071),(1582,564557484106178380711255556244),(1583,11437373174605322559519),(1585,77078097870501143609860241),(1587,936844940431990924),(1590,959366238379032733),(1591,140204444549336),(1593,1531270608053313561),(1594,16711876777),(1595,16711983287),(1596,11437274089915626545177),(1601,140204712763580),(1606,1531279404347629573),(1607,131407076188294),(1609,12618036865013211799574),(1614,76171108312835801694470316),(1616,16711606425),(1618,9150301217023463555192),(1619,16980123831),(1622,1711436585125961788),(1623,972895729294188692),(1624,12581062299975925776413),(1626,140203236270257),(1627,17114800281),(1629,140203236565158),(1633,972877035583185029),(1634,1044961021591658672),(1636,16711876819),(1638,972895729159970963),(1644,118757524668551),(1647,139103791849648),(1648,1044961022799421613),(1650,855784545857036423),(1652,16712122597),(1654,1148555358832697527),(1655,13208620914545437368393),(1656,74357424264358147099312296),(1657,272378244514564324466885181462),(1659,1035927981732978822),(1662,31133566480230643780583444),(1663,1117014767875367032),(1668,1031423832416821381),(1673,1148536116573946006),(1674,1387141674270367764),(1677,140202632265903),(1678,1148539962515513494),(1679,25691961310791033828876308),(1681,23019331688),(1682,1071986467646464175),(1684,13208620918393862373446),(1687,140204511650014),(1688,8191327264457945718919),(1689,17114456254),(1691,1117012568382251128),(1692,11363577188362316300317),(1695,140203706007711),(1699,127555160875089),(1700,16712122537),(1706,9076770979996205965462),(1707,136899466543252),(1708,26297272838392929216364569),(1710,11437260579116945760281),(1711,761192459732680849),(1713,972894631594926228),(1715,15680200877151237996552),(1717,12953452607),(1719,1044941228167471268),(1720,11437553313092724842521),(1721,16712007893),(1724,16712007895),(1725,1139538264443338916),(1727,16711983320),(1729,824251650810216583),(1730,1130525566757953671),(1731,15385134050509878386741),(1734,102265185853586),(1735,1117012018962079896),(1737,1148545462288638128),(1738,139103590383803),(1739,864774699862695960),(1740,609136020754362200886062203014),(1742,1107986124788383891),(1743,1031424932129874068),(1746,981901280825409620),(1750,1040435979809603750),(1752,71939646596776409890603142),(1753,1148545463832068262),(1757,1121531562515169449),(1758,981897982155882520),(1760,15237433991081979469849),(1763,1148536115768516761),(1764,12483698857),(1765,10330568523584068886553),(1767,18858582120),(1768,4464580457792821968916),(1769,31133566520765789206003734),(1770,1135043454063018049),(1771,16711606441),(1772,9113736533434378395812),(1777,10330568530181138620424),(1778,13909331477518141268036),(1779,107598235323386772274618404),(1783,8560104494653659848837),(1784,140204712845502),(1786,20871848040),(1788,9150292209824074612856),(1789,30830043577577798159613956),(1798,136905774579814),(1801,106114684666013),(1803,767599900499239686596781842456),(1806,38386530966984125564821529),(1807,628937619740838332630106177561),(1808,954848886466486293),(1809,524933729228546680282906247193),(1814,11363577191111095369757),(1815,9408970011955795984558),(1816,12618144951404268347417),(1818,54709649410832983379918876),(1821,9076766458802244731033),(1822,58333880912710891594784788),(1824,118757524660360),(1825,10330316306611035054088),(1826,10330559516384411435016),(1829,58337164442179703958577177),(1832,117108257128581),(1835,972894627769155717),(1841,140200686035113),(1842,1135026966690889852),(1846,126457663250599),(1849,15237474523479968129046),(1853,1035947774888738918),(1854,139104865599608),(1860,9150337241971252297848),(1871,140202632143007),(1875,77078319204407881947021516),(1876,1139538264443093156),(1886,1031427681043259561),(1888,815247201072816281),(1892,12953313341),(1895,106114684592287),(1897,13825712275),(1902,1116998269227999352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c07f84c70621 0x20f42548661106a 0x1ec42481e70946 0x1c41a40ff82da) (w 0x20fa003c6630cba 0x1c42581c501fe 0x194a003c07b1092 0x311a03dc5bb1a4a)) (q (w 0x38401a40ff8a0a 0xff427e857a81c3 0x686151803482db 0x13442418ed301e9) (w 0x79e2608a6c81eb 0xd210dc32b0069 0x6cc01a41bf837e 0x8ce15d80348367))) (q (q (w 0xd2122c2bf0069 0x247401a425b85ca 0xa26189803484fb 0xd214dc31f0069) (w 0xb0401a40e981d2 0xaee16180348547 0x3c215ec91f0069 0x3ac01a40f18552)) (q (w 0x3de15480f681d7 0xd206dc0db0069 0x37401a40d781ae 0x396072803481bb) (w 0xd2077c0ef0069 0xa7c01a41b98372 0xafe1548338853f 0xd2150c2a10069)))) (q (q (q (w 0xc6c01a42c18632 0x6ee0dd80348587 0xcd20e0c1c10069 0xcbc01a42d38552) (w 0xb96196803485c3 0xd2182ca3f0069 0x280401a4311949a 0xc6659e80348627)) (q (w 0xd218dcb630069 0x2e1c01a431f9636 0xcb659380348657 0xd2197ca590069) (w 0x27f401a4335952e 0xd5e5ac80348673 0xd21c3cb490069 0x2cac01a43b78eba))) (q (q (w 0xff6596803487df 0xd220bc2a916e9 0x2e7401a40b38166 0x10f63ba8034886b) (w 0xd223ac8110069 0x312401a44a793f2 0x130663680348963 0xd21bac3750069)) (q (w 0x313c01a450598ba 0x142668480348a0f 0xd216dc2db0069 0x229401a450b9bde) (w 0x14c66cf80348a3f 0xd22b8cccd0069 0x119c01a457b9986 0x15b62b6803488cf))))) (q (q (q (q (w 0xd22c3c2a91c3d 0x1bbc01a45b195c2 0x177645980348b8f 0xd22f5c87d0069) (w 0x240c01a45ff8d12 0x1a2654280348c37 0xd234ecb510069 0x2c0401a46a99462)) (q (w 0x5ae154816a8d5b 0xd2358ca730069 0x28b401a46b7938e 0x1b4e61180348d8f) (w 0xd236bc99d0069 0x398c01a46df9d7a 0x1b9659280348dc3 0xd2375cbe70069))) (q (q (w 0xb2401a46ef9c6a 0x1bd676080348593 0xd2382cdd90069 0x3cc01a47299386) (w 0x1cc64ae803481e7 0xd238dc71b0069 0xaa44d545818b02 0x1d1657780348e77)) (q (w 0xd23a5caed0069 0x2a6401a475d93ae 0x1dae3bf80348ecf 0x1f9a3baca7b0069) (w 0x79401a477f8552 0x1e1e670803483cb 0xd20e8c1d10069 0xebc01a40ad815a)))) (q (q (q (w 0x10ce2198034875f 0xd2157c2af0069 0x60401a43dd87ba 0x1e2656d80348303) (w 0xd2011c0230069 0x30401a408b8116 0xfe61fc80348183 0xd2026c04d0069)) (q (w 0xaa407a40338066 0x11e42f18a5a806b 0x23ba00dc01b0032 0x199447040f5812a) (w 0x11e6254816c8553 0x5647780151231 0x1192332c2951a71 0x104429b446580c6))) (q (q (w 0x2e52208c59b0bae 0x163c480878f937a 0x387440046418c82 0xcf44f147ab9622) (w 0x1af449a883f140a 0x7f458987968f5b 0x1eb434881cb08ca 0x20fc2bc828d0d8a)) (q (w 0x2c4447847ad918e 0x20fc14a87ad0662 0x63c49d47ad8fbe 0x1eb44008585069a) (w 0x264c09e87df1332 0x50c02d81b48f5b 0x32c25688d6836b 0x35c43678691036a)))))) (q (q (q (q (q (w 0xa3440085850c3a 0x1eb441f8a270af2 0x1eac41f41b59326 0x23ca30ec4d70fbe) (w 0x2ad446b861d0db2 0x6d467488e68c3b 0x1ffc03e88008db3 0xaa403e88e88f57)) (q (w 0x18c415085fa8f67 0x1f4632580068f9f 0xa8a3ebc6eb0e61 0x19a2160c2a10582) (w 0x225a3edc69f02b6 0x27bc4df42ff85fe 0x7b43aa47e79812 0x1fc6267873e8fdf))) (q (q (w 0x1d0a3f9cb391101 0x88c12c48118cba 0x18bc27e86508447 0xa5416842598c0e) (w 0x23c41f3888085a3 0x1b0227ec8e3101a 0x329c44587f707ce 0x204e267887287cf)) (q (w 0x112a1f3c4fd07ce 0x71444088990df6 0x1f403743e787ce 0x211c1dc82d680df) (w 0x13d409a860f1702 0x226440688811096 0x20ca16bc47102f6 0x2dc44d043b9994e)))) (q (q (q (w 0xee61f382d70772 0xf3a225c97d10d5 0x112c2fc84a10872 0x4d427a818d0c1e) (w 0x11c416b886b0b4e 0xd2c1f383b90fee 0xcf41218349069e 0x13342628be0831b)) (q (w 0xb5e07c8e448487 0x22a1a4ca110489 0x9121a5c7a90252 0x13cc25d434f8bda) (w 0xf3e05a82448773 0x212213ac2750fd1 0x120456780f914e2 0x24c45bf8905019e))) (q (q (w 0x1fa422c8b730e02 0x2ac467643e79426 0x1374273891906ba 0x1443f832307ce) (w 0x114404381f087cf 0x274066879100ee 0x12a405b81551aaa 0x237c109821108d6)) (q (w 0x4a430788bb054e 0x360c424407782f2 0x2c238816f01ee 0x1fa412888488017) (w 0x2e03b800b013b 0x2c09484a91609 0x1de36481408017 0x124a03cc45500f1))))) (q (q (q (q (w 0x23ba05bc9b512ee 0x2e1f3887f0016 0x1c243b98cad08ed 0x29b2066c6c50cfa) (w 0xc9c57941f18826 0xd3c30c4045808a 0x1f7c26b88f084a3 0x1652193c3010606)) (q (w 0x2a6c41f43e7812a 0x1db221cc09511de 0x24545a3444b89a2 0x16242c2887488a3) (w 0x128608586be8927 0x14da02ac0551161 0x91225dc59d0382 0x260c19c44fd81ba))) (q (q (w 0x169e0e288ee8b0b 0xa8a2f6c7710a1d 0xa8a0dfc21b037e 0x32c52a41c18382) (w 0x88611089fe8c33 0xa364c4a90f51 0x33c05b40038196 0x1ea632f806e8df7)) (q (w 0x6c422d83a30df1 0x95423b847d0042 0x863ad89770196 0xf6502803d129d) (w 0xab64bb82ad0431 0xe8e22c80c514cd 0x107a22dc67d0cc9 0x14643e78a3709a6)))) (q (q (q (w 0x129c35485b312fe 0x181c60d8a7708ea 0x26a44c8441f89e6 0x1b440f144758c26) (w 0x160c40f8763031e 0xa54081861308ea 0x160e03e809483c7 0x187237cc07d0b2a)) (q (w 0x10342d3461d836a 0x23445e288ee903b 0x1036015840c9063 0xb9a1efc3df0995) (w 0x20ce267840d090a 0x1a7c0d88001046d 0x11d417d83090ce6 0x1f043d2816b0cca))) (q (q (w 0x1d6c4bb87630cfa 0x1ef418e80018c26 0x108c14a81df07be 0x1d6c4bb87630da2) (w 0x1c3af8759139e 0x1ee430988330f92 0x6c620687b7099e 0x135c166818d0001)) (q (w 0x145c2b585570396 0x108c14a86370f7a 0xf7c30987630da2 0x6c43df860b07a2) (w 0x25dc00388330f92 0x1ee43db86130eb6 0x6267840d05ce 0x158c3de84bf0f7d))))))) (q (q (q (q (q (q (w 0x1edc17380010aca 0x1f12000c4cf081a 0x133c173818d932e 0x7142ca41b18002) (w 0x600081b10056 0xed400081c50db1 0x63c48841b1899e 0x11440541df94ba)) (q (w 0x10ec48c81df059b 0x133c0d8899711c2 0x265c47d41b18002 0x133c0d8820705f7) (w 0x1b2c4bb847c8363 0xcf45f483a70196 0xb340ef891917aa 0xed447088d109e2))) (q (q (w 0x6c400084cf052a 0x1f44cb861c8363 0x18a427b86c283bf 0x22fc40a88e5067a) (w 0x235c2168001099e 0x133c0ef899709ae 0x1ffa166c0010362 0x77c166831d808a)) (q (w 0x6c600084cf0362 0x77e00384cf06d1 0x77c0f184d71c41 0x41bc86370aca) (w 0x77e26788dd0362 0x158c0d48a6b11b5 0x38843ee81e3167e 0x41bc863709ae)))) (q (q (q (w 0x77c46c88dd0362 0x77e267831d099e 0x166413d81f70719 0xe9c15641f78892) (w 0x23dc137427b8eb6 0x1d6c349897704f6 0xa54309881f0ec6 0x108c00081f70196)) (q (w 0x2d2a0efc1b103be 0x15741e5804f0b6a 0x6c40fb81df009f 0x1e4a0fbcb1703bf) (w 0x207c17c8199161a 0x23340f187fd052a 0x18dc1bc80010196 0x77c0d884cf118a))) (q (q (w 0x1a1c49f41e383ee 0x1dec01b801b01fa 0x25dc0fb81e30a8e 0x1d8c3ad82250cfa) (w 0x1234309881f08ea 0x23342118295058a 0x77c46280cb0362 0x161a01bc001099e)) (q (w 0x13c21d804509ae 0x77c4628583006e 0xb1426780010362 0x115455083968003) (w 0x16c003828b03fe 0x1e4c34881a91c8a 0xd340c986cf13ce 0x32c2ae8a5d1ae2))))) (q (q (q (q (w 0x249201bc7fd0206 0x23542798bd51416 0x231c2388001006e 0x15746bc403780fa) (w 0x234402280368363 0x1edc03e88c70362 0x231403e88c70056 0x131c5f94037899e)) (q (w 0x1c1468cdf0aca 0xec000855d006e 0x1574003828d19be 0xec2638e7a8077) (w 0x1574000828d19be 0x133c01b80070ac6 0x1e4455c8e7a8077 0xec2b084c7008b))) (q (q (w 0xa3466f8001006e 0x35e447d40378aba 0x6c401b80068363 0x39f201bc03b0aba) (w 0x401d80370766 0x1eac45f87ac806f 0x3524173842d02ce 0xcec2678b1109ae)) (q (w 0xdc2d380370aba 0x352201bc0070076 0x23bc2ca87bb036a 0x39f201dc1c5000e) (w 0xee01d89970002 0x1d8c3dc845b0f49 0x59e14a86131c46 0x1c720d8c4c71b49)))) (q (q (q (w 0x341d083a705d6 0x11f41f88009001e 0x291417c81a9098e 0x19f4000892d0196) (w 0x184c3ad89770ec6 0x36f201bc03b006e 0x6c40008037098e 0xec206800109a6)) (q (w 0x3a432c4001899e 0x401586f90dca 0x60008180806f 0x1ef201dc1b90575) (w 0x60651484771822 0x158426b86410859 0x168c55c86110f66 0x6c626781c511ae))) (q (q (w 0x81c0d8820d05cd 0x7f20d8c81d099e 0x6a46e485791302 0x1e3c4808de70b1e) (w 0x23a446b85610a26 0xce407a8ab9099e 0x71447387df0f76 0xf9c0d882e10586)) (q (w 0x32c43ef41b1838a 0xe9c06584d708fa 0x83417381c511ae 0x1b042678207076a) (w 0x6c60d882950002 0x6d63ad827b182d 0x233a0d8c0950361 0x6c2020c0390082)))))) (q (q (q (q (q (w 0x16543dd41b1838a 0x78e0d8800683bf 0xc4436b83211175 0x7de672829f1046) (w 0x7dc16380eb0869 0x182437582de83ef 0x1cc40034207853e 0x9be33087c8844b)) (q (w 0x6dc003427b8f62 0xa2e6a48006836f 0xd743e48ca712ad 0xb3645687c5055b) (w 0xb9e28b86a7000d 0x1a175c65d0f89 0x31dc3e2431d8aea 0xf144b342ad855a))) (q (q (w 0x1efc1a887bb09ce 0xe9c0b580071572 0x10c46a480f286a3 0x180c05e8a1306a2) (w 0xbac3de87b91572 0x329c3e382cd055a 0xd641ad87c90f4e 0x1adc00340f386ba)) (q (w 0x3ce079825c855b 0x1a12ec6df000d 0x89c00342cd83ba 0x1584480422789e6) (w 0x3f4083866885d7 0x391401c809a81fb 0x1a7c35280fd05a2 0x1443a4039861e)))) (q (q (q (w 0x13cc2a7409b90e6 0xd662548c0086a3 0x231a1b4c073000d 0x1e5a1efc57303c6) (w 0x1b1434886190cd6 0x235c3948327125a 0x192c0d88599099e 0x41ef888d000e)) (q (w 0x6c630885950f76 0x21d4193cdd7000d 0x32c03b41b18362 0xfc605b875a87bf) (w 0x1a206c1b101e9 0x10ee2ea842d8ade 0x1a0dcc1b9000d 0xec003445b840a))) (q (q (w 0x3941ac80068077 0x1974219435987ce 0x265c45d802b0aaf 0x1d5a2b5c4a90ae2) (w 0x1d0a2b9c4a90ae2 0x12a42b885730ad6 0x15ce12382ba8ad7 0x15aa2c1c1b3000d)) (q (w 0x1a1acc3e706b2 0x15ae0aa806b80d6 0x1a2c3c9a1000d 0x93c00341bb8376) (w 0x49c254856a849f 0x9121acc3e706b2 0x1e7a2cac0d70342 0x49c45d45a38af6))))) (q (q (q (q (w 0xa8417b4127823a 0x7ee0fd800685ef 0x13920ecc1d9000d 0x2a6c003461d8be6) (w 0x19666dd80068c97 0x2382332c48104cd 0x19962408665002a 0xaec54e82a109c9)) (q (w 0x1204002801489cb 0x189e31388e0802b 0xa2414d852b0029 0x2ac128452b86b2) (w 0x189a055c33b0966 0x7d45b5813b08ce 0x10c20fac29b0902 0x119c33242519ade))) (q (q (w 0x10cc1ac84810276 0x7e41c58355062e 0x55c0a881f504a2 0x10cc14d835919b2) (w 0x1c055852b062e 0x2dac332413b89ca 0xd6409d84af131e 0xc5c21982890536)) (q (w 0x1b8400380ab09ca 0xae400340ab800e 0x7d635680068277 0x155a055c3230155) (w 0x141918873006e 0xde05580e906b2 0x120401b84b704c5 0xde1ac80ab01d2)))) (q (q (q (w 0x3a44ca8cb711c9 0xcec2ae813a83f3 0x7e425b891906b2 0x1a09dc0ab006e) (w 0x31d400341f9841a 0x16041918014841b 0x2ac1ac81f9132a 0xde09d8643006e)) (q (w 0x1a055c579000d 0x2ac4361413b864a 0xa264f1800684a3 0x1ddc2a1853d1545) (w 0x1c445038d870e6e 0x54c1de43178e1e 0xc962ce85d282a7 0xcee003828d08c1))) (q (q (w 0x1752100c201000d 0x16cc5488cb5085e 0x34ba1acc567148e 0x52628081490bde) (w 0x79a120c2870481 0x75418841e78952 0x1a143c29f05be 0x19427f43bd8ada)) (q (w 0x1f144e48d3f0aba 0x1f04304829f000a 0x15c678406586de 0x1f1202bc29f0642) (w 0x1943dc89db0cc6 0x11bc1ee81350f76 0x196304836f04fa 0x86c0418b5315a9)))))))) (q (q (q (q (q (q (q (w 0x2bc17b42138426 0xaf430e821d0eaa 0x9f414381d50426 0x182435886eb040e) (w 0x6cc56c42bd8f4a 0x1a416f87030502 0x1e0400382bd03b6 0x1943d38191032e)) (q (w 0x2c82032c609053e 0xae43ef80698252 0x1a440042bd8fba 0xaf40c887ff0572) (w 0x81428f86f50aba 0xa7c10882810366 0x2a8458a406980e6 0x81603983fb051e))) (q (q (w 0x814140c0e50869 0x1c0c1ab82df0236 0xcac304829f00d2 0x1fea034c0650eba) (w 0x792102c765032e 0x81408d80d70c12 0x1d7419583790502 0x6740c88784840b)) (q (w 0x19403482048503 0x1ffc002880a80cb 0x19400340699002 0x8162d188ba80cb) (w 0x49400884d10849 0x3043ca42b98236 0x38c0ab82b90af6 0x1e5c2bd874881c7)))) (q (q (q (w 0x266c10280e3000a 0x38e08d81250252 0x18243e5836f04f9 0xaf6032819b032a) (w 0x76c12d80db0ff5 0x25d417183570dd6 0xa7c15e800704fa 0xaf603281950c12)) (q (w 0x75436381b30609 0x182414f828705be 0x200a0d9c00706de 0x25b431d8a5114d2) (w 0x2004403899b13b6 0x13040ea8206850f 0x202c00287ff01da 0xa7c4008007050e))) (q (q (w 0x34cc2414207900a 0x1fec07582130e06 0x21ec103812f026e 0x1940ca82bd0366) (w 0x272431180568367 0x18241bc87dd04ea 0x441de87df0fca 0x11bc09a81310256)) (q (w 0xaf40d987cb06de 0x15e03281950336 0x19602b836f0449 0x15bc56e850b0869) (w 0x774304829f0daa 0xaea0d9c057000e 0xdb438183111246 0x13b427b8a6483bb))))) (q (q (q (q (w 0x141418885c10cae 0x2a405787d703ba 0x15c056829f0366 0x66c0c887a6815f) (w 0x6cc0e187a48367 0x9d425780e28387 0x15c55c8191032e 0x38e03280af0386)) (q (w 0x1e143ff84af0af5 0x20043fd819d000a 0x38c0e186ef1016 0x2bc0e181e10236) (w 0x2ae4321829f058a 0x196a057c06500ae 0x120c6c685bf0c62 0xc42071c08102ee))) (q (q (w 0x3cc071c0e318aa 0x1d5443186b10f02 0x18240ca81970f8a 0x4bc27980571572) (w 0x4a40e181b3026e 0x38a079c065015e 0x21ec07582130e06 0x70c07987a70ff6)) (q (w 0x4a4279812f026e 0x15c3048065015e 0x1fea02bc057055a 0x39406b80110322) (w 0x1ffc002880080cb 0x9d40c88068815f 0x1a625784b30952 0x1fec0ce806d0f09)))) (q (q (q (w 0x1b43c140e38f96 0x38c0c881970022 0x54466c81570236 0x180c140827481c7) (w 0x55417183af00ce 0x3a403289c515c6 0x19614f806901c6 0x1e5c3cf80050f29)) (q (w 0x3a413a819d00d3 0xdac17186030da6 0xa7c033835f0092 0x25c1bc81230242) (w 0x164003406780ca 0x9d40ce8069011e 0x19c0a783ff01d2 0x25c59d812307ae))) (q (q (w 0x1660328121053e 0x12a445d80050f11 0xffc07280d705b6 0x19e090814f02aa) (w 0x32843c480050f21 0xfdc1fd87ef0802 0x39406b814d05b6 0x1a04bc13d058a)) (q (w 0x9d40ce80691abe 0x61c25784b30952 0x48402c8067012e 0x360c391405980ca) (w 0x1c57880df000a 0x61c25484af0e8a 0x3841bc808b0806 0xd92032c0590242)))))) (q (q (q (q (q (w 0x19e14f835f065e 0x9c1b2834f04f9 0x19403388bb04b6 0x355c3a2808b0806) (w 0x16407083790242 0x20045d082c880cb 0x1a40cb880b0ffe 0x355c032853100e6)) (q (w 0x3840a884a9095e 0x812033c00700b2 0xae2039c80b032e 0x2ba045c22d000a) (w 0x1b40608069032e 0x52c65080730116 0x19c09481250236 0x196032805902de))) (q (q (w 0x1642f580571749 0x1940ab84b30dda 0x1642f580e10866 0x180c344405980ae) (w 0x19e37e800680cb 0x65402c805704dd 0x19e14f806680d3 0x1a402b8661101d)) (q (w 0x1344330826280d3 0x1ce307806d80ae 0x20418f816902ed 0x25e02486808117) (w 0x2b742e58ba7000d 0x2cc13e836504b6 0x1cc036813509ea 0x1e2034c29f00d2)))) (q (q (q (w 0x24409881d504ae 0x20421e809e80db 0x34dc0fb80eb076e 0xb7c30184c9058e) (w 0xa7c1b5809100da 0x1ce075808a80db 0x17ec4e0863519e1 0xe7c55c86031bae)) (q (w 0x10041ce83f707f6 0x13041888073058e 0x4ac0988135053e 0x6543e2406d80da) (w 0x1b419380739016 0x1b602c806900ae 0x1ac43aa8435000d 0x65c3d381310256))) (q (q (w 0x1b40b780590f02 0x2ad43868a5080f3 0xc4c3cc81a90f26 0x1d943cd80eb076e) (w 0x4ac55c86030f2e 0x21ec3cf81350262 0x3e40368079033e 0x1a036c069053e)) (q (w 0x36c3b2807983b6 0x180c03282e301d6 0x15c14f819f0f3e 0x1ac2040c06d00d2) (w 0x180c03282e300f2 0xa7c04080658f8a 0x1a40b7805900ae 0xa7c032408180da))))) (q (q (q (q (w 0x1a40b7805900ae 0x2e4c04b406580da 0x375c67481e906ea 0xe1c188830508aa) (w 0xa7c55c860305c6 0x204036805706f2 0xb5404286808117 0x17941b281ab06be)) (q (w 0x1e42047c455011e 0x7a42648c67010a 0x1a7416e827903ee 0x22ea042c08f08aa) (w 0xd94188825b0dae 0x202c047808506d6 0x20403281950116 0x1f12032c06900da))) (q (q (w 0x1fb2034c7e90336 0x19402b819b0cc2 0x16402b837904f6 0x1b62c1830480af) (w 0x19402b832700d1 0x37d46ae405780b2 0x1752032c88300b3 0x13443e9408188aa)) (q (w 0x15d44bd408594a6 0x329c000874e8117 0x2460ff8006811f 0x1c7204bca1f0e49) (w 0xe7c2b280070116 0x135c008408b8732 0x1d540658dd10336 0x344c50c80f90952)))) (q (q (q (w 0xe741cd860709e6 0xfec1fb84011382 0x1c8404587f10e46 0x287c39f808f0e4a) (w 0x22e39f808f0e4a 0x270404589970f21 0xfdc39f84010fe2 0x265c4e0408b87f6)) (q (w 0xfec1fb873f0802 0x7140d8408f8fe2 0x2be2798328813f 0x5b2060c455072d) (w 0x11ac13f40d78c0e 0x1462db805081bf 0x3fa071c60708f1 0xdc1a540f38c0e))) (q (q (w 0x4ae34b806e81ff 0x15da068c0d10359 0x18fc2c241318abe 0x6e064801a826b) (w 0x1a064c65d0115 0xa3400341378506 0x5a61478006829b 0x1a0b6c277000d)) (q (w 0x7cc003407180e2 0x61e0ea800682ef 0x1a0cbc1d7000d 0x7bc00341ab837a) (w 0x6ce0fe8006835b 0x1902003c203000d 0x107c04b41bd8ac2 0x10044e0808b0002))))))) (q (q (q (q (q (q (w 0x1fc439f83f707f6 0x287a04bc08f1176 0xe7c04b874f0eea 0x22ec39f808b073a) (w 0xc8c392408f811e 0x22c04b874f011e 0x166418e852e8117 0x1cfc1cc839f0116)) (q (w 0x21bc01a80f08117 0x23e0dd8532806b 0x1c8c0658b9108e9 0x172c3aa80350e9e) (w 0xe7c04784f5139a 0xfec1ce839b0732 0x204201ac7fb063a 0x1c842b18753148e))) (q (q (w 0xd601a839b0116 0xd404bcd791175 0x12a409c4035863a 0x83c0578d13092e) (w 0x22a09cc4810c0e 0x53400341c38cba 0x4e40db8ac683ab 0xe6c1cc81c30e86)) (q (w 0x5e418e83f7073a 0xc7404b4035806a 0xc742994035806a 0x4e6331808a812f) (w 0xe2c0ebc2ef057d 0x5340edc4d1071a 0x25c0db86630e4a 0x22c31b839f0732)))) (q (q (q (w 0x22c0a68b1c812f 0x1d3c1ae881083bb 0x78619e808b0f86 0x7843fd83631021) (w 0x181c10541e18116 0x2734162889f015e 0xe2c0f0874903da 0x77409c872503b6)) (q (w 0xfdc3908565095e 0x18dc04b871d0736 0xdc58e40978116 0x23a04bc08b012e) (w 0x2c74045408f863a 0x13cc3a140af806e 0xd344a740c98192 0x1b4430380f90e86))) (q (q (w 0x3243b18a190932 0x1fec0f685650c26 0xd44e684a90e3a 0x10041fd82e90e42) (w 0x25c057839b07ee 0x25c0fc88ba812f 0x1c742b28720812f 0x32601a8613015f)) (q (w 0x76e4bb80cb0995 0x32c12a852308f9 0x1c820eec75b12ee 0x249c0ee8525074e) (w 0x2bc064875b038e 0xd438e80970eaa 0xd44cb88ba806b 0xd45e68722806b))))) (q (q (q (q (w 0x2bc09c88ba815f 0x2bc0e188ba8193 0x134439d83808273 0x1d0c27989551a5e) (w 0x118c04b83990272 0x4e601a87230946 0x181c279849b0415 0x4e440884a308c6)) (q (w 0xd439180c90e4a 0x2bc45d808b012e 0x4140c78734806b 0x19743a184fb0ff6) (w 0x30c26e80350e92 0x22c18680970eaa 0x326664847e815f 0x2bc45d41398732))) (q (q (w 0x134407880110272 0xdec3b240af812e 0x207c0cc85630a1e 0x1d4c3a782950942) (w 0x19743a18d2f19da 0x30c18684c51176 0x3c400883810272 0xe6404580af09a2)) (q (w 0xd43a480970eaa 0x198c06488ba815f 0x25c1cc808b01e2 0x2be26880af0e4a) (w 0x1d3c064c35b0511 0x22743a740f19a2a 0x25c3aa833d06b6 0x161a09cc0350e92)))) (q (q (q (w 0x4e433e80f105f2 0xd6438e40f18da2 0x1d0c2b185650ea6 0x1c84045865d0c26) (w 0x3c43fd4139806a 0x4e43b186931b96 0x4406186630e4a 0x2bc25688bb09a2)) (q (w 0x1d2404580970eaa 0x68c0964011806a 0x2f41e28b970e9e 0x1c8c01a8749029a) (w 0x2ac04b87550022 0x1c82057cab90ea6 0x2ae43a9812d078a 0x1c8c18180350e92))) (q (q (w 0x22c04b87550022 0x1c0433d873881e3 0x144c1d381db078a 0x1c7439085610a36) (w 0x3c43a7860319d2 0x2ae43a980af0e4a 0x4439180cb071e 0x25c3aa80350e92)) (q (w 0xd40028748815f 0x22ea008c0110e46 0x2592008c011015e 0x1c743a780358216) (w 0x1c84055808f172e 0x25c3aa839f0732 0x23e55c87530022 0x173c51982390365)))))) (q (q (q (q (q (w 0x83204bc5a90396 0x23c39180af895a 0x265c3a4408f9176 0x1d0a047c8bb011e) (w 0x198c32e8725096e 0x22e04780110116 0x4c422f857d0e99 0x27441e289cf0222)) (q (w 0x8fc2e9408f9262 0x175414887a081e3 0x1fac22485b512b2 0x133426284d11cca) (w 0x44626885271132 0x16d414880f1183d 0x256473285670f42 0x1fac26684c50222))) (q (q (w 0x131473240f189a2 0x22640788449089e 0x3c65918907101a 0x3c2088c16916b5) (w 0x245c03784e71b9e 0x4b6478810b07e6 0x3c6478806f01e1 0x31c0a180190565)) (q (w 0x23c41e288d28273 0x208445e848b1bf6 0x1d64498894d0272 0x373c30987630cfa) (w 0x10b4048413991e2 0x206c25c41c3859a 0x53439e41c79756 0x4dc0db809083bb)))) (q (q (q (w 0x154413873c83c3 0x268c0f0821d054a 0x32ec28b804b1236 0x2eac25c81c70c1a) (w 0xa94171405580f2 0x145c4d181e1043a 0x77404841e98c1a 0x246c0f48bf90356)) (q (w 0x17140d941dd9976 0x2fe401380290a6e 0x1a0c0db81b283d3 0x7740f48451029a) (w 0x145c2a9843707b2 0x12e40e3860d1976 0x183c71d41c79756 0x19f400d81d283bb))) (q (q (w 0x1bcc3ad89770ec6 0x1540e3401b8ec2 0x17cc07581be80ab 0x2ec2a58674837f) (w 0x1fa4486815e8177 0x2ae40fc87be82bf 0x74e09b845a838f 0x7a609b816d0439)) (q (w 0x22a0f6c3031a29 0x1c403581771b3a 0x7be1d387e682ef 0x7ce3cf81690bad) (w 0x7de0a6831d0bad 0x15ca0fec44f0675 0x1c40ab40ed81da 0x80e06c815083ff))))) (q (q (q (q (w 0x22a102c0711ca1 0x4967208155024a 0x22a101c11b0405 0x814092820780d6) (w 0x8960e287c68427 0x22a06cc0d90115 0x7a208cc11f0232 0x7760ee8007054a)) (q (w 0xea092ce570249 0x33dc100403b81ca 0x644095422d88b6 0xb8c1ea80068257) (w 0x61c10e423985ba 0x22d438182a505ba 0x95e0dd8312847f 0x1a12dc1ab0401))) (q (q (w 0x15fa131c2cd085a 0x8e4100426f85fa 0x9de0d482328473 0x209a13cc42f12bd) (w 0x181c2d5427b8b06 0xce4209807a84fb 0x1ee314859f1906 0x165a13fc5bb04b1)) (q (w 0x144c17587170852 0xa0e1f886128503 0x12410e858308b5 0x160c0d94049832e) (w 0x25cc1e88550850f 0x7644d1428d97c6 0x3c045428f885a 0x131c152c009001a)))) (q (q (q (w 0x25424282ad89a6 0x152430942b3838a 0x111c05b875b0dd2 0x7a46ca82c305f2) (w 0x135c15684490bae 0x166433082b311ca 0x30ac14042b9863a 0x25dc49389cf0de6)) (q (w 0xaf63ad87590ec2 0xf9405a83bf0691 0x1bcc205847d0352 0xaf44bb821913b2) (w 0xaf6309875b0ec2 0xaf207fc2af01fd 0x242446086370952 0x13c433084d70fda))) (q (q (w 0xabe0e28095055a 0x1f2430989cb1729 0x198426b87ed055e 0x23545cf8b7711fe) (w 0x26ec2ea42af8cc2 0x5b42aa85110b9e 0x10b40ec85b7051e 0x163c33c87cc857b)) (q (w 0x262163c42d0b9a 0x34c44e6855b04c2 0xf442f384a90c56 0x1124163409989e2) (w 0x134c26382ad12e6 0x23fc5bb8b9f055e 0xacc47282b90cc2 0x329c43942618cc2))))))))) (q (q (q (q (q (q (q (q (w 0x174a157c88b0002 0x12a457c42b383d2 0xae60e28095055a 0xb0c19c85bd0565) (w 0x2e5401042c78c7e 0xa0c3ad830912ee 0x3142b182c98c26 0x4d44648d7a85ab)) (q (w 0x1c5a09ac31d0376 0x1c1c2f9872d04ee 0x28541638b95037a 0x1ec416a8135111e) (w 0x224441585630572 0xabc44288931112 0xab4224842304c2 0x9de13c8496837b))) (q (q (w 0x2aac0a682c90bfd 0x1ebc43887190fa6 0xac65380fb091a 0xab421181bd0002) (w 0xabc0e2809509ae 0x159416441bd84c2 0x2224415888f0f62 0x1f4a15cc8851126)) (q (w 0x12343d788710592 0x4653804f01f6 0x984157816b0572 0x26421186e909ae) (w 0x2540de82ad0b6a 0x1594527404f838a 0x20ac44787b1172a 0xfe421d40fb9112)))) (q (q (q (w 0x16d404c804f01f6 0x6f415686e90892 0x98415781c5012a 0x4dc2eb404f899e) (w 0x1bfa04cc31d0b3a 0x1e842348063033e 0x110c22784551cca 0x26419940fb8892)) (q (w 0x1fac3b686fa837b 0x13541dc8e6484c3 0x38c309875b04c2 0x198c25c84a90866) (w 0x1741c84261809e 0xdf415583a70a8e 0xa0c12a847d0a96 0x25dc3b1867d0efe))) (q (q (w 0x13c3e386130eb6 0x5a404842558cc6 0x2240e5805b0f42 0x22044068a750b4a) (w 0x6ec04c820f01e6 0x198c0278451063a 0x184c3b186930da2 0xfb406981ae8557)) (q (w 0x30ac11482810816 0x2e3c10c8679191a 0x25dc46988bd11fa 0x3ec15540d3924e) (w 0x273c379825501a6 0x184c3ad87590ec2 0x234c25c82610f8e 0x13cc3318ac1120e))))) (q (q (q (q (w 0x34e02784510c0e 0x181c27983931b31 0x2bd428a8be081f7 0x114427984a901c6) (w 0x8210cc0d3009e 0x76c3ea879d0846 0xa0c3ad830d0616 0x224c44280cb0c26)) (q (w 0x2a3c15140218ac6 0xa745f482930bc6 0x2e0c43587f7067a 0x6ec04c820f01e6) (w 0x114430384f3063a 0x1b4402788990042 0x184c3ad89770ec6 0x1012010c7b10ac6))) (q (q (w 0x10a424e80410792 0x2854447851317f6 0x25dc44485631126 0x35c3ce84da8083) (w 0x842868449089e 0x1d844e786f30082 0x1ec4309875b0eb2 0x226444885630432)) (q (w 0x1144069888b1112 0x198c1794021809e 0x13c308802102f6 0x128c1dc80fa8043) (w 0x13c228804188c6 0xc9419940d38042 0x1f0c1bf888104da 0x6744ee833d101a)))) (q (q (q (w 0x11042248d330b72 0x1334268844b1cca 0x114431587a1098a 0x184c3b186e3095e) (w 0x34c3318433012a 0x399210cc021009e 0x13dc2768229899a 0x84228821904ab)) (q (w 0xbb210cc04f0cc6 0x2fbc14b815d1596 0x9c435586b50756 0x27741bf874d101a) (w 0x108c224819d0262 0x13442258e650882 0x1e8419e84c5099a 0x2454228862b0cae))) (q (q (w 0xf144878021095e 0x24c43b186d10dc6 0x16a45af824d0a26 0x273c10c88fd0a5a) (w 0x10cc25c86130eb2 0x241c46980d3012a 0x198c12a804f0cc6 0x4c6010804f08a2)) (q (w 0x6f63e181bd10d5 0xc740dd829d0575 0x34c04a81bd01d2 0x1fdc19e88910ac6) (w 0x12bc027845113ba 0x13841e341bd8042 0x1dbc4e789210e56 0x187c2c7863d0ed2)))))) (q (q (q (q (q (w 0xd9c32882b30be6 0xc343e1886b0c12 0x22242b1813d034a 0x22444478513067a) (w 0x54c14f8334834b 0x6f40d2832d01d2 0x1f544ee89470fee 0x108c2248d330b72)) (q (w 0x114412184cd09a2 0x226401084af122a 0x22240698095009e 0x13345f041538262) (w 0x4c40a984f709da 0x86010804f08a2 0x110c22a849f07d5 0x220419980990263))) (q (q (w 0x184c3b083950de6 0x34c04a83c508a2 0x54e0278663120e 0x11440d2c3950c25) (w 0x198c48380d3012a 0x1b6c40641bd809e 0x19ec2968de30b52 0x1d8c3ac8693139e)) (q (w 0x54c47e86130a26 0x22f4069809508a2 0x13c0de8881120e 0x348c35941538cc6) (w 0x137427d880d037b 0x12e411283c502a6 0x1144331890711a6 0x34c04a8021009e)))) (q (q (q (w 0xfac031878c82a7 0xccc04c844308aa 0x1d841ca86f310d6 0x1ec402784510c26) (w 0x34c04a83c50042 0x54c44488910ac6 0x158c0d2886a8433 0xfac207808e834b)) (q (w 0x19ec37983a50fb2 0x1d844938931139e 0x158c1e2875b0eb2 0x86444786130a26) (w 0xb142b18885122a 0x22443d88899034a 0x25401081531112 0x23e027845101a6))) (q (q (w 0x137427d81bd0fed 0x1ec41e28563011e 0x840a988891122 0x34c04a804f08a2) (w 0x12fc4438e648043 0x854511408f8ace 0x10b415e81e90aa2 0x18c42f786050b66)) (q (w 0x23c5c788fd1756 0x5ec2798d2f0b66 0x1c4c33188d311c6 0x34e02784510042) (w 0xf64217825f1c5d 0x27b45238cbb011e 0x195c69787130ace 0x1c4c114408f8b66))))) (q (q (q (q (w 0x1144010866301a6 0x10b43fc4153809e 0x84331808f02a6 0x34a047c04f08a2) (w 0x23c27b8e65099a 0x114401087130cc6 0x159c443408f809e 0x23c1a882f281a7)) (q (w 0x13c22886110042 0x301c50d8a7e82a7 0x153c22841a58b66 0x86047804f0042) (w 0x8427b824302a5 0x860278451011e 0x8da012c02500e9 0x164406408f8196))) (q (q (w 0x184a0a9c7c71102 0x45409c41bd8c8a 0x227412487591262 0x1d8c368810b05a2) (w 0xe2c01041158c26 0x38c4f08b328273 0x3e42548a6d03e2 0xcf41b1894f02a6)) (q (w 0x184c3b186d10272 0x13c0bd84b91102 0x4210cc021029a 0x26004800f001a) (w 0x1bcc01f84291361 0x1d846c386d1139e 0x3443b1875b0eb2 0xa5430983a70a26)))) (q (q (q (w 0x1ee43df87af0f7a 0x76c3e6400d8f82 0x82007c87310ee 0x38c004403f8512) (w 0x163c17540d183ce 0x16e404c85d30f7a 0x1e9426480090892 0x1d6c33e89270a8a)) (q (w 0x1efc3d786130ec6 0x282c10c814d0f72 0x84068803f124a 0x2f2c17c824083b7) (w 0x14dc3ad83a1005a 0xc740db859d0c26 0x3e439822b001e 0x9bc1e1801b0509))) (q (q (w 0x2014001808f039a 0x2fa45e988070ffe 0x1b4433e8977007a 0x12f430987630eb6) (w 0x3440ed800f052a 0xd8c19e8219091a 0xfc4928a0b043e 0x3792001c4810042)) (q (w 0x1ef43098639074e 0x200a006c7b9001a 0x1b445f487ff036a 0x3c14a86130ec6) (w 0x101c0f881fd001a 0xd8c19e82190006 0x8401f89251416 0x143e187fe8007))))))) (q (q (q (q (q (q (w 0x1eda006c0950136 0x7c4068400f80b2 0x21c43fe800f0037 0xd8c505800d0006) (w 0x8401f833d124a 0x3627d87fe8007 0x3e68d84310709 0x7ac0fd831f00e9)) (q (w 0xc5470982bb0e66 0x24941b085830536 0xc010814d006e 0x84001814d001e) (w 0x158c0de400f89e6 0x1446287b9078a 0x3c04a83830136 0xe0108003006e))) (q (q (w 0x1084004400f8082 0x12bc01b84cd098a 0x22740428bd8805b 0x184c3b186d11c2e) (w 0x3c04a80030c86 0x22007c021067a 0x7f404c8449098a 0xfc492800f0796)) (q (w 0xe0108003005a 0x2492004c0490365 0x84001803f0632 0x3e22482a48007) (w 0x10b40a68c07082a 0xc01ec5b30e26 0x12bc28740038042 0xc1ae82888083)))) (q (q (q (w 0x13c02940038042 0x99c24a40498006 0x9aa029c04f0952 0x2c8c4724059809e) (w 0x19744694085809e 0x23e001804f11aa 0xa9444f84c9057d 0x2be428a848905de)) (q (w 0x1640278053071a 0x346010814d0006 0x840278a2702a5 0x6d601f833d0092) (w 0x9bc1858bd70509 0x32c522892d039a 0x1f2414a84bd17a6 0x197448988831212))) (q (q (w 0x3b240b341bd891a 0x6f44408153036a 0x1d6c368867d12ee 0x13c06886130ec6) (w 0xc04280490042 0xafa0b3c03f067a 0x5341c682ef09aa 0x13d444f8021009e)) (q (w 0x13c427582a5007e 0x59e001805902ce 0x119417c8c350f41 0x1fac14a80c3103e) (w 0x8402788810f8e 0x184c3b18693011e 0x85c3f641b58092 0x6d432e88830f92))))) (q (q (q (q (w 0x12430987630cfa 0x6d60b384d10006 0xa920dec04f1319 0x13c427581db899a) (w 0x7c626282a483cf 0x10426682198892 0x131457c82a48083 0x203a112c4a30856)) (q (w 0x13c0a9865d00ca 0x19600181bd0092 0x2274440865d17b1 0x1940bc8225012a) (w 0x6f430987630da2 0x1240018021009e 0x542032c33d02ce 0x1d8c07c867d0e3e))) (q (q (w 0x1fca0a9c6131052 0x1940da4225809e 0x54a0dac1670082 0x2540a6838d05f2) (w 0xcf403284af03ce 0x59c0da84dd007e 0xc11280490042 0x203404487a080cb)) (q (w 0x91c18e81808113 0x11542f1838d053a 0x1604406808917d2 0x25dc3b186d1010a) (w 0x23c02786130eb6 0x89401b81bd0092 0x53401f833d0006 0x1fb2044c0650042)))) (q (q (q (w 0x178c639838d048e 0x19742c0880f17d2 0x1b44042814d0112 0x184c3ad89770ec6) (w 0x19401b81bd0092 0xcf400182250042 0x27d40f84089807e 0x256405a87a11ac6)) (q (w 0x40c0c78dcf0282 0x128c268880d0fd6 0x13c011858108c6 0xc01b81bd011e) (w 0xf3c0a040238042 0x2fa4081818f0526 0x1b44349880f0fda 0xbc3b1858101da))) (q (q (w 0xcf4011865d0c26 0x6f40448471007e 0x841128065006e 0x3da011c0490006) (w 0x32bc58283db102e 0x14c09488a915f2 0x284c00180590c1e 0x29a01fc0230042)) (q (w 0x1e8422a8bbb0476 0x63c2a3805b00c6 0x13c3f5880d019e 0x84509808f0092) (w 0xc3405b40658046 0x1940b5865d0fda 0xfc0de86130eb6 0x284c09c882706b6)))))) (q (q (q (q (q (w 0x8c0248021029a 0x84a01fc003010a 0x1f1c032c4af0406 0x226027803f0046) (w 0x8f411d82690565 0xe2c1a9882706b6 0x1e84076c4551776 0x53450987eb08ca)) (q (w 0x2be426281da81ef 0x1a4c07b41398946 0x13c04486130ec6 0x8c024808f0042) (w 0x8c03287c88113 0xc044865d007e 0x2545298bd881ef 0x284c3f681390716))) (q (q (w 0x8c1628021029a 0x124044865d007e 0x8a01fc00301ee 0x8e010803f0646) (w 0x7d41c2827b0609 0x1b24068403f829a 0x113c15284eb08d2 0x5341c6838b053a)) (q (w 0x1640118021085a 0x164024caf90006 0xc0de804f092a 0xe2c10c829c8113) (w 0x8c216814d071a 0xa92068c021099a 0x22207bc4c509f2 0x14c024408981a2)))) (q (q (q (w 0x12600181bd00b2 0x1940d989df0715 0x3dc216814d071a 0x11c40178041099a) (w 0x6f4044865d0092 0x10601180030042 0x4c4467809911f9 0x24450b805b077e)) (q (w 0x13d41aa81cb01f2 0xcf440684bd129e 0x1b4437983891ae2 0x1d8c3b082f90352) (w 0x23c309881f08ea 0x2143bf80591236 0x10409e804f0006 0x840a68023085a))) (q (q (w 0xf8c16b4049852a 0x2034261847d0316 0x24d434887091ae2 0xbe449686bd0d8a) (w 0x246c04780210712 0x4f4027877f0006 0x13243f540538082 0x116a044ca5d031e)) (q (w 0x34629b83bb0052 0x3de1aa81b70b3a 0x13ac0298089101a 0x2eac0fe84bf054a) (w 0x13c48d80410092 0x10b40018059010a 0x126010814d0046 0x2c3c1c583ad0365))))) (q (q (q (q (w 0x13c0248881059a 0x840a68023085a 0x5c6e784ee8093 0x4543098649025a) (w 0x8c29c802106f2 0xc027891b011e 0x10404a804908e2 0x16dc0ec8554802f)) (q (w 0x20943f583bf0a7e 0x13c48d804106e2 0x534011842d0006 0x14433b40538042) (w 0x145c21685b703b2 0x1b1434880f080a3 0x1fac0618d150d7e 0xbe402980510a7e))) (q (q (w 0x8c29c83790712 0x534001891b011e 0x2eac02080950216 0x13c0248139002e) (w 0x2043d040518042 0x51432681930b52 0x139c71883e10bb6 0x281c348810b104a)) (q (w 0x227436887790d9e 0x2034173835480a7 0x2eac028833d00a6 0x23c09c8095002e) (w 0xc027891b0082 0x534011842d0092 0x63c2a340178042 0x1fac76780c3101a)))) (q (q (q (w 0x284c0d9805500b6 0x5c44082cd04c6 0x8c010842d029a 0xe200bc04f0082) (w 0x25dc23e83a70752 0x1d6c36886930cfa 0x8c29c86130ec6 0x5c32e88c1011e)) (q (w 0x32c0018225052a 0x18cc3f640398082 0x40c1c4853f05f2 0x28c26487ec8093) (w 0x19740108049067a 0x11543d14049844a 0x163c34881f708ca 0x1fb449681c90d8a))) (q (q (w 0xc1c4853f05f2 0x5c32e8041011e 0x203c07b8021029a 0x145c146828f0092) (w 0x32c01c8b9f03fa 0x10402c80850c16 0x8c21680170cba 0xc1128021029a)) (q (w 0x2440e582d08073 0x17d435e805b126a 0x42c1a08295042e 0x11c409c802f012a) (w 0x5c32e80410072 0x840a68023085a 0x232a01cc003044a 0xc34061880f031e)))))))) (q (q (q (q (q (q (w 0x16c3f681a91d9e 0xb340ea8a130366 0x84216814d0072 0x197402080230006) (w 0x145c5194003802e 0xe3421885b7051e 0x5e0a6842d0632 0x36c42aa804b000d)) (q (w 0xa742f485b703b2 0xe2c1c680170862 0x8c027814d085a 0x42001c0210006) (w 0xa9c003c06b00e2 0x5e172806c8023 0x125a010c5830de9 0x195c2f88d85191e))) (q (q (w 0x3ca011c6070caa 0x22a01cc31d0976 0x5b4004845b00e2 0xc7407086f50582) (w 0xa92020c1bb0b2a 0xa92024cd330142 0x11246c9404b8126 0xc740dd8411054a)) (q (w 0x1462dc85d2809f 0x18b2010c0210d8d 0x160c0e940538b3a 0x181c07f8dc680ab) (w 0x8c40fd405989e6 0x4a4510406d85b2 0x7a413140818952 0x36b408d8367000e)))) (q (q (q (w 0x10b4166894312f2 0x52415240858b66 0xa92044c5b304b2 0x23e242807b04b2) (w 0xc410e82a10489 0x145c02681bb051e 0x1814621404d885a 0x10b420a80888123)) (q (w 0x132044c14d0b66 0x13cc04040958c0a 0x2440f482148103 0x181427d8a8b12d6) (w 0x246389842d0b66 0xd9c38181e9050d 0x10b414f82cd1b5a 0x28e10d81c08143))) (q (q (w 0x162070c2a1146d 0xdc3d740598952 0x18bc15240f190d6 0x13cc3038d330caa) (w 0x223c01b87bc81ef 0x1c4c06982a481ff 0x4cc1e940d38b66 0x4a60818936822b)) (q (w 0x3312096c2cd1b65 0x19bc0034131863a 0x4ce21682cd03ba 0x12e229804b0149) (w 0x114c025844d0549 0x51c3c5805b02d2 0xc74754404b94aa 0xadc47d83a10352))))) (q (q (q (q (w 0x26d40658c171796 0x6dc3368536828b 0x23820a4c1370b3a 0x2b1411f41538272) (w 0x4653887e82cf 0x36610280d88303 0x202a098c13111f5 0x2254721418b8b5a)) (q (w 0x41c49c41b58f3e 0xea461082b1067a 0x11f417c845d074e 0x26d44bb80b708ee) (w 0x41e06582950d1a 0x6f630784f5091d 0x20c0a1805b0221 0x20e40581b50206))) (q (q (w 0x23ec3cf845503ed 0x4e44708b9508ca 0xc34310863d0b1e 0x1dcc36287090d22) (w 0x245c14a83310cfa 0x4463e288970302 0x23845ca81a70199 0x30b409c86f7043e)) (q (w 0x199c30384f30efa 0x1b1438481111232 0x245c061830d0662 0x1f1414a88970302) (w 0x44651387e8819b 0x50e44b88d1019a 0x11f435183a7061d 0x26d44bb817f0176)))) (q (q (q (w 0xd3436589390762 0x50c4058d710206 0x32c14a88b91232 0x1f14468813911c2) (w 0x41c0418c2c8177 0x2ec30384f304fa 0x1fa409c88e10196 0x225c3e288b9019a)) (q (w 0x1a34232408391a2 0x234409c88e1016e 0x1fa418687c50186 0x1e7c0c089171426) (w 0x534041887f01da 0x18640f94083912e 0x51473e868d0892 0x20c2cc84cf11c2))) (q (q (w 0x2ee18e88d10f8a 0x3cc43f893d1015 0x52432f8919041e 0x245c169813911c2) (w 0xde43e2831d0176 0x2ee04187e90602 0x241403f85611811 0x6a421f81c30d0a)) (q (w 0x5d40b4887f0532 0x18c2948e2d056e 0x1cb402d889500c2 0x1c1c5e4867d0d32) (w 0x22e45ca83a70e16 0xc043e280c311a2 0x1a405d88fb02a6 0x1cba03fc0830fd2)))))) (q (q (q (q (q (w 0x11540b485d50b72 0x1a3448c86190f3e 0x238406580b70cbe 0x135c48b830309a2) (w 0x23443e28083063a 0x163c02840bb80fe 0x5a42b087e70e5e 0x89c3cf890508aa)) (q (w 0x197c34689190c32 0x238406583a7182e 0x135c48b830309a2 0x20c03f80bb11f6) (w 0x7aa028c8d10f8a 0x1fe0d9845b00d6 0x48c1c6889f03ad 0x2be4015814d0716))) (q (q (w 0x14400d802b8952 0x2c405401b912e 0x14425482c5037a 0x6c044802a8107) (w 0x225c09c88e10106 0x39f200dc8d100a2 0x144254802b95f2 0x9b41d381308107)) (q (w 0x113c22b817108f6 0x136c07d833d033a 0x38c57a80230f3e 0x197c48c84f31852) (w 0x1b143848083122e 0x4e447080cf0a52 0x12a400d88d10fd2 0x2bd4736402380a2)))) (q (q (q (w 0x24642798dc70102 0x6c04189170cbe 0x144254802310fe 0x6c2678dd48047) (w 0x20601182271232 0x72c48b84d91cf9 0x1af449a89f10cbe 0xa5404088e10a52)) (q (w 0x10b4113887f1232 0x6c02880230266 0x354003401b8fd2 0x27ca011c15502a2) (w 0x8c08e8127000e 0x14425480510036 0x8e501847c8037 0x19c2028c6010cb1))) (q (q (w 0x32c180819b016e 0x14dc20c81168103 0x4dc2ce81b708b6 0x265c00d40838422) (w 0x6cc3a0845a8037 0x12e346804a8113 0x1e7c44a8199027d 0x6c56688ee8177)) (q (w 0x3560618632819b 0x38e34585e31ce5 0xc0c1bc82ff00ee 0x1de00d88ef020a) (w 0x17d2083c01b0b4d 0x23bc44a80bb01c6 0x38e061801b11a2 0x1f14071829101d9))))) (q (w 0xb2a04ec87f013a 0x1af432386490a82 0x30c18683310b86 0x13443f440e3852a) (w 0xf143e280e3022f 0x27400d88ef11a2 0x41c48b88971232 0x9d920a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980123703),(1,121),(2,8120885333),(3,84122438541365),(4,8560127016499953066036),(5,5030515472806618623608389731000351),(6,1148540514753740830),(7,14631444684),(8,824257148368265269),(10,9372062982218202144853),(11,139100503253044),(13,14429388853),(14,6247229765882061438279230744051718),(15,66527433515093),(16,9408623191348745543732),(17,31435207616800996093755400),(18,684629066641383558),(21,1139547059663855736),(22,140202028310681),(23,139649050722388),(24,8560320698774942154901),(25,42374132427736578579893967428821090356),(26,31133566489239492302921753),(27,12953264180),(28,9408870920117193793588),(29,103364361756724),(30,17114652865),(31,135252883726388),(32,125904618725428),(33,124824173590529663033212935),(34,981897982155620454),(36,1148553158601457823),(37,566266083711119002410720680867294041284628),(38,1108012517295816756),(39,1148543813692031028),(40,136904567357655),(41,70126147101309533907353732),(42,127554959769652),(43,100609676443681),(44,1148536114761637940),(47,10330469431197724491796),(50,14295687321),(51,118209782014004),(52,9150287705672744706081),(53,10268778631),(54,7047507517102942773384),(55,8322211925),(56,10268778629),(57,9150296712871999447073),(59,337580879607149285217769495172869517418516),(60,12282290311),(61,1148557009710850100),(62,16979255381),(63,70126183859674299409662105),(64,3136239255645407354888),(65,9371990951017209036973),(66,1148544910854660149),(68,8560325178182897877156),(69,9798992004),(71,9408979023553499947060),(72,17114652831),(74,1148544913942151220),(75,9298203973619301605415),(76,15369633965),(77,963886880704634934),(78,5152346127108103461728647960240150),(79,16980582614),(80,140203236188212),(81,8449410521610939695156),(85,2040041),(86,127008962437172),(87,2040021),(88,9335160511064878801074),(89,968361341596360756),(91,1878047777884643348),(93,693321380713831802080573177876),(94,16711688264),(95,9408969986661927780404),(96,106112604029064),(100,12953510047),(102,136347764326453),(104,71335183677954199131652260),(105,140203236565198),(106,18135916674775370298499094),(107,1148544363515281623),(108,117108257235078),(109,86321663205428),(110,117107988783156),(111,8486502191234995904659),(112,9076816018191838306356),(114,84122639835188),(115,16711360584),(116,117108257234996),(117,86321663090740),(118,106115154444433),(119,117107988668468),(120,819690320177823768),(121,140202162356383),(122,16644751446),(123,140202162618558),(125,9408875424267852464334),(126,14351864157159685283844),(127,1026875694917255192),(132,31132533327436932286980103),(134,119998505593084561550729220),(135,116561924366471),(136,1116998821131255836),(138,74357129229057803783757959),(139,136353737015324),(140,87421443301508),(146,972894629782560904),(147,9150553418602596302968),(148,10330424396301230874632),(149,255041945365640245854876196893),(150,1148545463832068279),(154,1139536613766455348),(155,1450157),(156,1761493),(157,17114341533),(164,1044961021859954861),(166,1581233),(172,129757876101284),(175,47192624274229454968162743225090834463),(176,389329884951174371177438964367626783047694),(177,3468379745757778092054),(179,77078171553867706567524472),(180,1450129),(181,702645110458195989),(182,1450159),(187,9076847523593859547273),(189,138552828133500),(192,139104865493112),(193,31435871731111196889497625),(194,9408771827179013193873),(195,12282355879),(197,5030428807028939273001406803681300),(198,118207701516312),(203,11745419399),(208,12013690932),(209,12953452605),(210,1148555909259911376),(213,15369281669),(214,11208532105),(215,1315079681447600132),(216,139104932773974),(217,127555161342116),(219,15369347237),(220,11074052148),(221,15369281588),(223,1130498624762978356),(226,2072663),(227,16710942744),(232,1031441424602669108),(239,117655797940248),(240,1044961019242528904),(241,1139536064412196919),(242,9076662876008936013876),(244,1523889),(246,11363757335096324431892),(247,2535568626940816239302623839617044),(250,1107991623890296884),(252,2039961),(253,96768164659336),(254,15369609409),(255,118757524668549),(256,127554490237064),(257,972894629782560915),(258,14295441541),(259,84122438541444),(261,1108007568553976006),(262,2040024),(263,140202162446508),(266,8781695134059420057773),(270,12483674284),(272,11363464595622852960301),(273,13134550210374361554989),(275,17114652887),(278,8560325178182092259462),(279,139103657705574),(280,12819341489),(281,103366039732276),(284,9076843019995104592008),(287,140200014872726),(290,97867541938228),(291,106115556941876),(293,138554371768492),(295,1581244),(296,1148554809076883646),(299,125906363514932),(301,1044961018772521093),(302,125906699345972),(305,127005875372168),(314,1117010369560412188),(315,609137834143091622829824270512),(316,129756265242800),(319,140202431144111),(324,1581246),(325,2040054),(327,135255434215599),(334,127557309030589),(335,12282388532),(336,12550823988),(338,14631420108),(340,116556286443604),(342,2072782),(343,139102448681024),(345,130857723101370),(349,103365100077108),(351,9298010295745312423989),(352,842263300809064500),(353,139100906020916),(358,15503646887),(359,2150150845246279905318837460312095),(361,1135012671898484789),(368,139100905775156),(371,15504023725),(373,13134568225872584286281),(377,1117010369560707136),(378,4612077878327770497053),(381,125358754955364),(386,103366375276596),(392,103915527053364),(395,466888511384669673117611231649598252949543),(397,1148524020133707828),(398,1908965),(400,103366039478324),(401,12953509940),(403,2039991),(408,11363757328498918924313),(409,140202632208556),(412,139100905914420),(415,14905446628856175190060),(416,139652271947804),(417,7674777876553733906568),(423,135800693096500),(431,104465886683271),(436,10268844169),(441,864796144030818462),(443,9371806280889344049310),(451,1107986125392363572),(457,1148536666665402503),(465,3210116310531607601177),(471,968374536339898420),(472,10330505473188882989061),(473,16711983319),(474,1139547059529613432),(486,3837386685925652897799),(494,138546787024920),(495,25691887514817985297719318),(499,14362550358),(503,124807187562548),(505,16913473660),(510,124805576818740),(516,1022576859608056048777141886980),(518,16980295766),(520,1044961021390094500),(522,130857454641328),(523,1135011021691519029),(525,14499438108649850052614),(526,125358687879268),(531,171523084204925404256942723121139979304968),(534,1908967),(536,106115557081140),(540,17114513494),(553,923334691171475592),(557,127555161325704),(562,10330505473189151449105),(566,138555176247361),(578,140204712845519),(579,10330505479785952755729),(582,1491011),(584,16980230228),(585,963870386418819095),(590,841831266384576189692098322438),(592,26296350433634148407255060),(595,1148557007630098484),(597,16711868569),(600,77078097798419906783584308),(603,17114341428),(607,127008962699471),(608,959364588843016244),(623,1135037413527748797),(625,136904767750198),(628,15237402456538739040278),(638,959364588171845684),(643,1148536114761687092),(644,1031422181739896884),(652,15436906723),(653,12544240881519320178708),(655,959364588171894836),(656,1139547607807819828),(662,13208364209366677250121),(666,10367493555622657843225),(669,12953444519),(678,12618144951404469870623),(684,17114800357),(692,16979230748),(693,118757524684935),(696,972895727280873524),(704,12953313332),(705,11611185204),(708,819741999438700567),(709,9408965512754617770143),(710,136353737719928),(714,90170222338100),(720,4827787959666002072814074915397640),(723,139104865665144),(727,1648378493358686254),(728,135802303840308),(737,26296424243129542303227924),(739,1031424930250530868),(740,140200014766233),(744,16710697024),(748,4538385488073689047113),(750,9335183005420361007156),(758,9408956489060675321976),(762,37780887443024900887068680),(778,4685864854621132136473),(781,1148518521434718260),(786,15237573608719084118071),(805,2089209),(811,140203706269886),(820,1751936540138848260),(823,118209782268051),(825,1751958533056086060),(826,1823994134176776196),(829,68623504908040331697814292930874253321),(830,3547445),(831,14352044320389790793794),(841,3547417),(844,3547421),(845,3514655),(848,3252517),(852,77078356052838589326934068),(855,1783483730447679532),(863,18135916674775919785852948),(867,9408623198495705374772),(872,3547447),(883,140203236188319),(886,1144050653183541313),(888,3481929),(897,140200551833772),(898,9113736533434378256436),(905,17114652891),(909,1044961021926613044),(918,3481957),(919,136353267556472),(922,232759023736076107084845989908),(923,3481959),(933,959370086669557812),(936,1860053722890649650),(947,869295345074602036),(949,1148524020133584948),(952,1148554259388268664),(963,1044961022799355956),(967,13171430178925127639065),(980,69824827531329),(986,9150409303414520447096),(999,9408947487359112798260),(1000,2039880),(1005,88556251396616849887117316),(1020,1148556459015700687),(1028,9150296695277598728215),(1033,139100435415094),(1036,14942159953224739758086),(1040,1540282755445891091),(1042,4685864846376405737503),(1046,9150454360303662465054),(1047,9224480048822248685746),(1048,103372308125947652242915350),(1098,1116971880478351369),(1102,11437373172956055117849),(1103,1144019320927789214),(1105,37783433354946641343717405),(1107,1121523860765065240),(1109,711652309847171095),(1110,16711852215),(1117,1116972980930379896),(1146,255041944922882352690147565590),(1148,881501563393400308432514744324),(1158,9150287705672744869909),(1172,28412966809682178847457288),(1173,140201625657503),(1174,11363577188362450542617),(1176,3383639),(1178,3383607),(1184,131401304367238),(1187,140203706269907),(1188,26297162157915840696205332),(1197,11363568183911840456729),(1202,3800484190580992712726),(1211,3416405),(1218,792353564936710433623025090592),(1220,140204511256735),(1227,2040023),(1235,140200685994143),(1242,3416373),(1244,2793781),(1255,3383655),(1261,17114800341),(1262,140202229760159),(1283,3514711),(1286,1540281106178498585),(1289,12953510045),(1290,1026926273861558336),(1294,136904768676053),(1299,12953313437),(1300,1531279404348096585),(1306,9408839379524156366998),(1309,609136625549164755797656281223),(1320,136903426236500),(1335,25692699076967891776733192),(1342,12101951365465422479368),(1345,12544240880419607224340),(1347,9224480046622218576019),(1354,215426352397781691466688806934),(1362,103367843513964111937658905),(1366,1531271707766267929),(1369,25692182568133827909287944),(1372,2040039),(1373,9261373541367982907558),(1378,9150553435095270719608),(1385,1148555360443285663),(1387,102767107247278954608328724),(1391,267426484357436302620157837320),(1393,118758464233607),(1394,3800421139085892173844),(1410,118757524684933),(1420,1148524020133937318),(1441,3726665689088762912790),(1446,3210116310531607797785),(1447,9150233644881338966041),(1454,31133049971391630902763540),(1455,13208332683068834390054),(1461,106114684649631),(1465,1531270608053510173),(1471,12618036868861838114889),(1473,1148553159809417388),(1478,9408947485157673500831),(1482,12544240880419002884121),(1483,16712007863),(1507,3136252754899148914708),(1508,3136252754899148898312),(1518,25691961310791583718907924),(1519,3136315823437887479837),(1533,15385147564608570695757),(1559,257515709381282286892631638024),(1563,8412688192243149996164),(1573,19647073881740212246355976),(1583,11437373174605322559519),(1585,77078097870501143609860241),(1591,140204444549336),(1595,16711983287),(1596,11437274089915626545177),(1609,12618036865013211799574),(1614,76171108312835801694470316),(1618,9150301217023463555192),(1652,16712122597),(1654,1148555358832697527),(1655,13208620914545437368393),(1657,272378244514564324466885181462),(1662,31133566480230643780583444),(1663,1117014767875367032),(1673,1148536116573946006),(1678,1148539962515513494),(1679,25691961310791033828876308),(1684,13208620918393862373446),(1687,140204511650014),(1689,17114456254),(1699,127555160875089),(1708,26297272838392929216364569),(1715,15680200877151237996552),(1717,12953452607),(1720,11437553313092724842521),(1721,16712007893),(1724,16712007895),(1727,16711983320),(1735,1117012018962079896),(1739,864774699862695960),(1753,1148545463832068262),(1760,15237433991081979469849),(1769,31133566520765789206003734),(1777,10330568530181138620424),(1779,107598235323386772274618404),(1784,140204712845502),(1788,9150292209824074612856),(1798,136905774579814),(1808,954848886466486293),(1822,58333880912710891594784788),(1829,58337164442179703958577177),(1860,9150337241971252297848),(1871,140202632143007),(1875,77078319204407881947021516),(1895,106114684592287),(1902,1116998269227999352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x225c04e892b0b19 0x1843248408813b 0xcc42fa85c30d7a 0x234408b8295061a) (w 0x23bc0e289170a72 0x38e3e2887f0036 0x41e3e280c30221 0x41c01e80e31231)) (q (w 0x27644b809d0192 0x32c44b8e3d10fd 0x32400d88ef0f8a 0x27644b809d11c2) (w 0x27408580c910fd 0x225c00d88ef0f8a 0x32618680d4813b 0x6c4778105022e))) (q (q (w 0x60448b809d1016 0x238206ac8970f8a 0x23441e280d51ab2 0x38e3e2801b11de) (w 0x35425a84d50bd9 0x38c0c9879f08aa 0x209448c80c90fd2 0x1f1404e880b020a)) (q (w 0xf1444b8181122e 0x356468801b11de 0x17cc2d48d291631 0x13741ae8ced0cae) (w 0x324c41889190bbe 0x1a2c49889cf154a 0x3b43f480c30176 0xf1406a887f1426)))) (q (q (q (w 0x2744058105120a 0x23443e2801b11de 0x58205dc897029a 0x1d1c2d7820904a6) (w 0x2084326810d0d2a 0x281c3bc83b1141a 0x1b3c368868b0d36 0xd346b883c11b82)) (q (w 0x188408288250192 0x11c51d40c989ce 0x3b40d9802700ea 0x21fc30682cd04c6) (w 0xf421689190192 0x23bc0a680bb0a72 0x27440587c50036 0x234444b8181122e))) (q (q (w 0x63c1868734804f 0x23ea03ac1050186 0x113c2d480990a5a 0xdbc48280490cae) (w 0x246404883330c12 0x234434589cf0cbe 0x30c250887f09ba 0x6c03488ef0fd2)) (q (w 0x9c06683030f8a 0xdbc0438048813b 0x197c48c83330c12 0x16c22a8169014e) (w 0x27423281470f3e 0x128443f84dd11a2 0x1a447787e90186 0x33418187c50036))))) (q (q (q (q (w 0xb3455d4087804e 0x16cc3028d2f085a 0x197c03b8919120a 0x128443f80871016) (w 0x23bc3f480690186 0xc0c3e2801b11a2 0x1de26e8027019a 0x42c1ef84d111c1)) (q (w 0x6c477887f052a 0x9c06683030f8a 0x9c32f80cc810f 0xdbc26a8048813b) (w 0x27448c40498c12 0x1dc0438049014f 0x11546c789dc8177 0x67c3cf80a70193))) (q (q (w 0x9c3e2801b0176 0x110c53e40a780ee 0x2642ce81b70a6e 0xf1421388fb063a) (w 0x8546d940bb9172 0x10b416685b30e26 0xccc09b80bb120a 0x24d43788c5f10fe)) (q (w 0x23446f1868b0d1e 0x1f1432f8919020a 0x33400d88ef004e 0x3566c7850e8177) (w 0x1cc05d889508aa 0x6c03b80a71016 0x1de26e80270f8a 0x1240648b4f010d)))) (q (q (q (w 0x241437386ec8093 0x26d4498895b16fe 0x202c43f868d0d16 0x30c03a84a1028e) (w 0x234447787e900d2 0x33418187c50036 0x2462043c077004e 0x1f1400d809d0092)) (q (w 0x21fa024c087004e 0x241462f842d025a 0x1a2c1df83c5126a 0x197c6f189291232) (w 0x1244058073020a 0x1f1400d88d111de 0x12603b8027019a 0xdbc0c2858d0969))) (q (q (w 0x202c43f80f913ba 0x30c03a84a10e6a 0x6c47787e900d2 0x1dc01380cd0606) (w 0x1f14024889508aa 0x352013c09d1232 0x246401384530ee2 0x225422a8169013a)) (q (w 0x1f1400d804900b6 0xb8c0088238804f 0x46306842d059a 0x32942b580d902a1) (w 0x52024c205095e 0xc7406840158276 0xad428e88fb03fa 0x1c2c380867d0ea2)))))) (q (q (q (q (q (w 0x116406788a316e6 0x227c310804911c2 0xa5400d88ef1232 0x1fa417c891710fe) (w 0xbbc15f8235047a 0x5341c681810716 0x23ea024c897004e 0x202c18e811312ca)) (q (w 0x269c482807f11c2 0x8d4024803d005a 0x6c4778417057e 0xbbc468818110fe) (w 0x9c0a6838d0716 0x54470402d912e 0x225c01684d1144e 0x163200ac01b11de))) (q (q (w 0x13343b8850f0892 0x71448b865f1232 0x12bc00a801b11de 0x43c29b402d804e) (w 0x7840db859d03d6 0x26e428d403d863a 0x1d42024c06f03da 0xacc380858f0bb2)) (q (w 0x1cbc2868a290b72 0xf447d85130ac2 0x241422c8a35043a 0x13ec26a8e9f0122) (w 0xb3c40587a91232 0xbd43f483031216 0x21fc14a801511a2 0x23bc01688e100de)))) (q (q (q (w 0xc7412d40758036 0x47c4b281eb11f6 0x241403a80f9194a 0x246427d8e9f0122) (w 0xb3c40580270f52 0x23bc03783031216 0x21fc00a88d10036 0x2b7a03ac02d11c2)) (q (w 0x23ec2c7855d074e 0x250404c82b30baa 0x62428681e9043a 0xda40a58165146a) (w 0x1d402d800700d6 0x3a7c14a82f50fd2 0x24448283c509f6 0x202c01387a91232))) (q (q (w 0x1bc181890b059e 0xb4470887f002a 0x33fc468801b11de 0x246440587e909f6) (w 0x1ea418182cf05ea 0x234401688e100de 0xa5400d88ef1216 0x20b200ac87f002a)) (q (w 0x19447082890016 0x2e00a82c5004e 0x9c00a84af0249 0xb41018006805b) (w 0xb60138015095e 0x3b72032ccfd11f5 0xb4470806f0016 0x1d6468801b11de))))) (q (q (q (q (w 0x7ec18e81a900c9 0x2d46fc80790472 0x4dc09587e9029e 0x18242e4823f1016) (w 0x4448280751232 0x2c44b8027002a 0x234401688e108b2 0xcca032c01b11de)) (q (w 0x135422d8771026e 0x23ec3f4831d0356 0x21448289650256 0x1ed4405865f1232) (w 0x5403280f90242 0x1bc0058897004e 0x23bc468802d11c2 0x104402940658036))) (q (q (w 0x14c3fc872e80a7 0x4dc0d6812b0fd2 0x8fc0bb82e31016 0x1d448c86090b92) (w 0x46c1538011120a 0xed4032800700e2 0x2c44b802d11c2 0x5400d88ef11a2)) (q (w 0x6c04f4007804e 0x7e43e4400b800e 0x560fc87b88023 0xfca013c4cf055d) (w 0xb600d8007013e 0x1a032c1b111e1 0x6c46b8075815e 0x2dac108808880ef)))) (q (q (q (w 0x35c4400807f9d9e 0xb1449686bd126a 0x10e447980ab1572 0x6c003888d029a) (w 0x53443a81a300ee 0x8a042c01b111a 0xc340f780631a8e 0x1f7c3cb83a70ac2)) (q (w 0x31dc50980ed11ce 0x223405e814d010a 0x6c0328ab911d2 0x1c05580770196) (w 0x1c00d80650cbe 0x8c32588f28047 0xfca011c0070036 0x170a013c007004e))) (q (q (w 0x289c71040779ad6 0x20940d187ff00ee 0x2ae446d83c5029a 0x21600380bd0046) (w 0x38843ee830d00ed 0x21cc04288e50276 0x8340a684ad14a2 0x222a042c0070046)) (q (w 0x2ac01380851ae6 0x139c0b14027800e 0x2ae403f87f50b12 0x5340038e4b0156) (w 0x1c0558b970046 0x1dc5728878810b 0x1de065806f061a 0x392c441813b0fa5))))))) (q (q (q (q (q (q (w 0x2ae403f858900ee 0x2f40a68085172e 0x1de01180070156 0x224444480cb16b9) (w 0x8c43580071572 0x359a042c02700ee 0x1c0438383c50cf6 0x2b5c44485130ac2)) (q (w 0x180c674888f142a 0x22144488085058a 0x11640038ab900ee 0x9e01180270196) (w 0x745af81cd04e5 0x1af439b837f090e 0x13a436686dd0d16 0xf14085833f113a))) (q (q (w 0x15a200ec2950212 0x2ae400d822f11ea 0x8c0858027000e 0x383447a834080ef) (w 0x12b430b8c6f0cbe 0x8c08580070156 0x8841bf4085804e 0x21e27486dd0d7a)) (q (w 0xcf41a2800d1705 0x1ae400e821f010e 0x31c05c841b0cea 0x42c14a81090d7e) (w 0x361e288dd0606 0x175400ec5b90549 0x135422a81690992 0x17f4006819f0f2a)))) (q (q (q (w 0x23d432f87dd11ca 0x1dc1f9808511b6 0x2ae424680270156 0x36011810b000e) (w 0x12b4637865f11a9 0x231401380070156 0x11b2006c00d005a 0x31bc44180270016)) (q (w 0x21cc00384ad0156 0x1c0558b97001a 0x9c3d480228017 0x158443b400d8016) (w 0x178438081490cf6 0xbd455682d30102 0x1f4238837902de 0x12a016c48d00de))) (q (q (w 0xb43e984c9016e 0x32c27d8e9f171a 0x2524249806f0606 0x1164055801b078a) (w 0x220c2fe88790196 0x9c0058ab9169a 0x21c4003800d0046 0x8c013800b169a)) (q (w 0x318c26a801c805b 0x1fd43c584550992 0x66c0ca819f0fa6 0x2d3444185fd005a) (w 0x1c0558023001a 0x2ac5cb800b004e 0x204c1f9400b800e 0x133c462400d80de))))) (q (q (q (q (w 0x5200ec06f07e6 0x8e005800700ea 0xd342a683171529 0x1e9c455829509ce) (w 0x445b587af0c42 0x11c42ac808318ee 0x2ac011845900de 0x77c55c87bf078a)) (q (w 0x6c0fc87b1029a 0x22aa013c00b000e 0x229c016c2c500fe 0x53401387bd12ca) (w 0x2ac01181df0f62 0x2ae400d81f90f7e 0x14da013c00b000e 0x167401e80530052))) (q (q (w 0x3a7c5c68137036e 0x1e9c2fe84fb09aa 0x2f7c16787c90f4a 0x116423882c50f52) (w 0x2ae40fc87c10156 0x1bc0138303000e 0x6c00581df0046 0x12c63b87ae8097)) (q (w 0x12e003800b03f2 0x1fe426a84c90549 0x1ea402487c902d6 0x1ef401380ab00fa) (w 0x6c0fc81df0096 0x229c011800b000e 0x1c00581f90156 0x1c0fc800b0f6e)))) (q (q (q (w 0x2e2818114800f 0xb7a003c003000d 0x5a40d9401b830e 0x3a011c1cb0f46) (w 0x13c413b400f889e 0x34ba013c2a509be 0x34c22484f7034a 0x12e04982ac8093)) (q (w 0x14203ac00701c1 0x133c0018917094a 0xc48b85a700a3 0x27a03fc3f300ef) (w 0x14603f807700a2 0xcda03bc3e70f75 0x1c18e80410f0e 0x1fe00187c48083))) (q (q (w 0xdc28f82a10081 0xff415d80510c6e 0x1fc00380e90376 0x2060d084fc8083) (w 0x20e001813911dd 0x6ca040c0070101 0x53438d845b1d12 0x1c0dd8081063a)) (q (w 0x34cc2c64085912e 0x21e19e83471232 0x24e48c85b90b19 0x5a422a865f0baa) (w 0x13a434584870f3e 0x42c4688051078a 0xc7404380410106 0x12437640418006)))))) (q (q (q (q (q (w 0xc7402089050093 0xc042800300a2 0x139c29a81288083 0x8c41af4051869a) (w 0x20e03c81b30402 0x74445d8085863a 0xa7c0dd825d0102 0x1c001804110fe)) (q (w 0x20600383228083 0x1042568d7f0081 0x22c038822c8083 0x1eec01b888c810f) (w 0x17dc051409d800e 0xc204fc0070f0e 0x10412382bb07de 0x28e003831d0376))) (q (q (w 0x192053c5b90b15 0x12cc6bf406580de 0x2e602087b9016f 0x2e405dc00311c1) (w 0x112409a40b98082 0x8ca05ec007055a 0x1c12240c3800e 0x32600382ba818f)) (q (w 0x392065c00701b9 0x1c07740cd800e 0x34600381ae819f 0xa82069c007053d) (w 0x1c16140d5800e 0x37600382e081b3 0xc42070c0070609 0x1c21840e3800e)))) (q (q (q (w 0x3b6003831a81cb 0xe1a077c0070671 0x1c0594105800e 0x2fe00380be8167) (w 0x12c2083c007094d 0x1c2604109800e 0x43e00384b6821b 0x141a088c0070641)) (q (w 0x1c2844115800e 0x46e0038570822f 0x16c208ec0070a41 0x1c2e3411f800e) (w 0x48e00385dc8243 0x1aa2092c0070c35 0x1c3634129800e 0x4b600387048257))) (q (q (w 0x1d9a098c0070e95 0x1c3b54133800e 0x4fe00381e48277 0x2b20a1c00711f1) (w 0x1c1d740ad800e 0x51e00383dc828b 0xca06dc00701b5 0x1c0744033800e)) (q (w 0x52e003824681d3 0x1602075c00701d5 0x1c160414f800e 0x58600387ce82a7) (w 0x6ea0b1c007069d 0x1c01b4165800e 0x5ae00381b8806f 0x160a02bc00700ad))))) (q (q (q (q (w 0x1c2ca416f800e 0x1ee003807a82e3 0x972027c007009d 0x1c12b4175800e) (w 0xee003803a82ef 0x5a010c0070041 0x1c02a4017800e 0x26003800880ab)) (q (w 0x4d201cc0070071 0x1c01f4135800e 0x19e0038066807f 0x6fa0bfc00703e9) (w 0x1c07f4185800e 0x23e003808e81ff 0x132078c00701e1 0x1c02c404d800e))) (q (q (w 0x28600380a080b3 0x51a003c0070129 0x12a45714095817a 0x5c4043806b0402) (w 0x2024572418982ca 0x246409688d115a6 0x1dc17980050cbe 0xbc405a81f90312)) (q (w 0x35406180c705de 0x21c035845b03d2 0x14e4020803702e2 0x1fa035c31d02ca) (w 0x254035831d1af2 0x4b467440878172 0x1eec00287c50187 0x59418e806b010e)))) (q (q (q (w 0x1604a80b90082 0x25405b85670091 0xc05b8005120a 0xdc00180b7112e) (w 0x1efc55c807e8093 0x4d2002c0050092 0x10447184910892 0x2f400189168093)) (q (w 0x21e32f806b8766 0x10407981090291 0x13a04ac607063a 0x54c0f4821d04fe) (w 0x27e18e8165013e 0x27c1a280b517b9 0x4f404a880b00e6 0x13cc1d9804111c2))) (q (q (w 0x1044014803c812b 0xe474f813700a6 0xc740b2804101e6 0x25448680690316) (w 0xc470891909e6 0x4f40208539010e 0x112014c3b3000a 0x56410e859b00ea)) (q (w 0xb9c25f860b051e 0xe60b289050a2e 0xa61d980290006 0x12201ec0eb0115) (w 0x1040bd840d00fa 0x10406140458cbe 0x112029c31d02ca 0x3a7c09540458052)))))))) (q (q (q (q (q (q (q (w 0x5a4264804e80eb 0x1c5434984870f3e 0xe8c48282751926 0x24640858459000e) (w 0x14c47088ef11a2 0xa400180450082 0x14ec0444007800a 0xe40a685390366)) (q (w 0x59418e8003112e 0x347a014c3b3000e 0x14c1794039869a 0x63c53740458082) (w 0x243422c880b00b6 0x53c016845b04ea 0x53405188ef11c2 0x4f40b2831d00a6))) (q (q (w 0x14e4022802d8082 0x1400380290006 0x224455c82f2808b 0xb4096804c809f) (w 0x13c0208165063a 0xa40018041008a 0x21fa002c005000e 0x1e00283b30006)) (q (w 0x1c04d805310fd 0x2342002c0050082 0x245a003c7b701ce 0x1941da402987e6) (w 0xc44b402d82f6 0x13ec1b18250808b 0x1ac001802c809b 0x22a016c0410092)))) (q (q (q (w 0x140b2812102e2 0x19c032c07f0093 0x192035c3b3000a 0x184400f855d0106) (w 0x1dc002817502ca 0x1f140428048803f 0x14c002817502ca 0x7e05c806b003e)) (q (w 0xc740018b9711c1 0x92024c0050082 0x83c04c805508aa 0xecc18e865f1232) (w 0xb4002817700ce 0x96001801f027a 0x34c08b80db0115 0x202a02ac00502ee))) (q (q (w 0x2dfc2f7817d1312 0x5cc468803115ca 0x1c0448c86991262 0x9d4556865f0e16) (w 0x116418e808300aa 0x2b402088ef120a 0x2d40ba82f902ca 0xb4002805702ee)) (q (w 0x7c0248003004a 0x61c0d9401f80a6 0x112012c14d01ca 0x5d4307817f0766) (w 0xbca016c01f000a 0x10418e8053004a 0x7c002817502ca 0x33c0454005805a))))) (q (q (q (q (w 0x5ac063401f8196 0x4bc09f4025819e 0x19c012808b0196 0xf2016c60f01a6) (w 0x2c045403181b6 0x88c139400b830a 0x10632f8146807b 0x33ca022c5f9186d)) (q (w 0x144c2b08dd3012e 0x1072024c005078a 0xc17d4053800a 0x23ea02ac00511ce) (w 0x120402940658006 0x462029c65f00aa 0x1ae0a8815700e2 0x1c600281f90f79))) (q (q (w 0x1f8403bc14b049d 0x200c05788d90c2a 0x1c4029888f029e 0x1400188fb00aa) (w 0x554582820680a7 0x12a44cb802a80ab 0x77c0c6865f028e 0x12ac44b402b8006)) (q (w 0x274001818d006e 0xb34417402b8056 0x11ac097866f0246 0x19c00b81110116) (w 0x5e00280d30c1e 0x31e2038c4d70051 0x25dc49a8a830bc6 0x243402f868d0d16)))) (q (q (q (w 0x4e447080710fd2 0x265c468813d0206 0x5a402580a480bf 0x265c02d889508aa) (w 0x238406283a71792 0x135c26787e900d2 0x265c468805f1016 0xac0298029027a)) (q (w 0x47444b404b8006 0xa4000804b00bf 0x3e45e340018006 0x2384082890d074e) (w 0x5c01680ef01ba 0x234443f860f00ae 0xa409e8053132e 0x265c0c0402d86f2))) (q (q (w 0xac000802d00be 0x23ba000c0030052 0xe9c5e4402d8362 0x4016404b921a) (w 0x197c000c0030052 0x23844868038805b 0x1dc40587e90272 0x127202fc13d029e)) (q (w 0x225a038c97717f6 0xc015802d00be 0x12c470405f932e 0x20444b404b827a) (w 0x4001887f0cbe 0x223202fc99700be 0xb602f802d00ee 0x1f60a7865f1119)))))) (q (q (q (q (q (w 0x12b446b80c50071 0xc9c43a8801041a 0x1f7c015800311de 0x403e805f005a) (w 0xe9c559400180be 0xae09e88e1121a 0xb625780e900d5 0x225c24085a70081)) (q (w 0x400187c5006e 0x197c0e280288073 0xdda014c0010006 0x3041c5838d04ca) (w 0xb14028805b112a 0x53c405814d0c86 0x21fa020c0770fd2 0xa444b80410102))) (q (q (w 0xe600080390006 0x1bc455814f1b2d 0x1ee400387af12ca 0x2ae400080530f7e) (w 0x83425681f90c22 0x1e01c80ab172e 0x341f981e30039 0x140558b970902)) (q (w 0x21cc4b28870801b 0x12200ecb9709c6 0x106154888b029a 0x2ab444880770fc5) (w 0x3704380804112ca 0x1ffc4b288048083 0x139c1a680408093 0x7432f85d10092)))) (q (q (q (w 0x184455c80530b12 0x2ac5cb820d095a 0xe40068637000e 0xd4435400d8002) (w 0xa42e8804f1116 0x12b4003800d029e 0x14c055820d172e 0x601c80010902)) (q (w 0x15409380cd03fd 0x1a7c06840078236 0x14032400d8ce6 0x4c401d8044803b) (w 0x4a40584029800a 0x121403d864f054a 0xde4303808f1be2 0x245c48c85390a32))) (q (q (w 0x41c002800111de 0xc47789171232 0xc48b81c50002 0x23bc25480068073) (w 0xca003c0030f8a 0xfd40f487f9004e 0x181c279820b086e 0x128c2318393003e)) (q (w 0x58407d80d7000a 0x14e428c84630946 0x23bc30380390c6e 0x1400080031232) (w 0x73c2228070804f 0x121c6258c2f0d1a 0x40c1d3856100c6 0xdcc64e4033832a))))) (q (q (q (q (w 0x135439780f70b72 0xcc3cf845502d2 0x18dc00e837902f2 0x23bc01c887f1216) (w 0x9c05d88d1000e 0x400280031232 0x29c4a3800a8067 0x135403a82a50b72)) (q (w 0xcc40580b30992 0x246447784f30c0e 0x1a7a005c0010006 0x1845e3814301fa) (w 0x1a4025890d0f1e 0x2ec1d3800b0fd2 0x21fc4688561004e 0x1234003813d0006))) (q (q (w 0x92a003c01d0a26 0x24a005c005047a 0x347401040278002 0x3e4089880b09f6) (w 0x7426880bb12ca 0x1f1443f8919000e 0x86000800311a2 0x1b7400780271309)) (q (w 0x44c1a2819109d2 0xb4014880b0016 0x18dc07484af098a 0xc1c1e287c510fe) (w 0xc46880210fd2 0x32005c039000e 0xbac0e680190b26 0x1cb45af83e91bce)))) (q (q (q (w 0x1c1c4e786250de2 0x11641d384730e02 0x15841e2800b0176 0x7401c851311a2) (w 0xc43f890b000e 0xdfc35d803c8017 0x13443f483071032 0x1a2c39384870282)) (q (w 0x6541a284e90dba 0xf3401c8513091a 0x73408589650176 0x1c00583c50306) (w 0x21fc00e88d10ac2 0x18c213400d8006 0x1a200cc001033e 0xd0a010c13d09a2))) (q (q (w 0x5a4213858d00b6 0x643cf802108aa 0x259405d800d1016 0x21fc005810b11a2) (w 0x7401c80070006 0x2a1a003c001091a 0x6a005c08b017e 0x3630480d306da)) (q (w 0x2e304801f0015 0x1c0c0b7806d01c1 0x1e417182df008e 0x34c012810d0016) (w 0x5a005c00d0c12 0x1643e2401781de 0x400180071232 0x5bc0b581668037))))))) (q (q (q (q (q (w 0x32200ec0011232 0x37a010c03101c6 0x13cc689813704f2 0x23442b081ef0b1e) (w 0x2b14045823f08d6 0x6c09e890d11f6 0x7401087e9060e 0x3d400b891700ce)) (q (w 0x246400580bb001a 0x14e428c80070006 0x96002800106f2 0xf0c080805d0085) (w 0x1abc33f8669011a 0x56c0ae869f0d42 0x1cb40af81730286 0x1c0438385910d32))) (q (q (w 0xe9c5ca81ef0e16 0x72c10f88d10ac2 0x242c02b8145047e 0x202c47d85131172) (w 0x6c09e890d022a 0x7401087e9060e 0x3d400b891700ce 0x246400580bb001a)) (q (w 0x14e428c80070006 0x4012801306f2 0x1f6c0a14027800a 0x17434c872d02e6) (w 0x2e54015870b0e0e 0x3e44688561074e 0xc1c0128013004e 0x7401087e9121a)))) (q (q (q (w 0x5c48b801b027a 0x3d408a80671016 0x3428988b900ae 0x1c48c800b0176) (w 0x23ec1bc85390a32 0x4e00280010006 0x1c0409289cf19dd 0x23444b28a2901f2)) (q (w 0x2ec009845911f6 0x1c00189190016 0x41bc85390a32 0x10547534007800a) (w 0x10b42d98713001e 0x89c482400b800a 0xc4778919000e 0xa7401440138002))) (q (q (w 0x10b42d9800f0ca6 0x131425780e90c0a 0x1f1426880e9017e 0x1c482891906f2) (w 0x168200bc0010006 0x202c0398895068a 0x10b42d9809102d2 0x5c09e81c50016)) (q (w 0x1c482887f1232 0x2e00080030026 0x34bc26e8b4311a1 0x3c40581a50226) (w 0x23ec21680910e26 0xaa443f8919120a 0xc009800b000e 0x2412005c001000a))))) (q (q (q (q (w 0x2c00189190142 0x7e4003c001000e 0x1c32580010f92 0x3640b680088017) (w 0x58c08f801f01de 0x1c48d80ab0516 0x446a40098002 0x60c00c8022801f)) (q (w 0x42c0078561078a 0x12340558a1d11e6 0x23fc0038ab91212 0xbc004800b1106) (w 0x192c002800111ca 0x192c47f4009800e 0x1a007c001000a 0xd447940138fa2))) (q (q (w 0x455c8909132e 0x220a007c00f0c96 0x3e000800f0c96 0x1c00580090026) (w 0x2462003c007064e 0x225a004c0010006 0x240038003021e 0xc325889a8007)) (q (w 0x7a004c001000e 0x58c04481b3032e 0x2ae4055828b029a 0x239401780090006) (w 0x2a4045400b8002 0x4ec0bf81110266 0x24069800d01da 0xa006c0030bfa)))) (q (q (w 0x1f4400140138c96 0x22ac4b28014802f 0x3402689db01e2 0x4407f809d038e) (w 0x244cb8037000e 0x400280170006 0x2394456800a800b 0x600080030026)) (w 0xc0078603007d 0x400280170012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h80 h81 h92 h100 h110 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3971,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u121 Z3028 121)⟩,⟨⟨Z284,Z4063,Z284,Z284⟩,Z1220,Z2170,Z3341⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,Z1512,Z2425,Z3707⟩,⟨Z749,Z1634,(R u37 (R u21 Z2716 21) 37),Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R u121 Z1268 121),Z2222,Z3491⟩,⟨Z544,Z1538,Z2557,Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u120 Z2794 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,Z2009,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R Z1339 u122 122),(R u110 (R u101 Z2310 101) 110),Z3566⟩,⟨(R (R Z588 u28 28) u44 44),Z1557,Z2604,Z3816⟩,⟨Z927,Z1770,Z2850,Z3934⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u64 Z3271 64)⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R Z1390 u92 92),Z2395,Z3618⟩,⟨(R Z643 u5 5),Z1588,Z2650,Z3863⟩,⟨Z980,Z1828,(R u57 Z2927 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u37 Z1906 37),(R u121 Z3038 121)⟩,⟨⟨(R Z296 u69 69),(R Z4067 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,Z1517,(R u112 (R u110 Z2462 110) 112),Z3713⟩,⟨(R Z772 u80 80),(R (R Z1656 u80 80) u128 128),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u112 Z2256 112),Z3505⟩,⟨Z548,Z1542,(R Z2565 u58 58),Z3776⟩,⟨Z883,Z1727,Z2806,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R u120 (R u112 Z2045 112) 120),(R u64 Z3221 64)⟩,⟨⟨Z474,(R Z4106 u100 100),Z474,Z474⟩,Z1355,(R u112 (R u110 Z2359 110) 112),Z3572⟩,⟨Z593,Z1562,(R Z2618 u59 59),Z3823⟩,⟨(R Z934 u81 81),Z1775,(R u120 Z2892 120),Z3939⟩⟩,⟨⟨⟨Z173,Z4049,Z173,Z173⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3317⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,(R u21 Z1449 21),(R Z2406 u48 48),Z3644⟩,⟨Z648,Z1595,Z2675,Z3873⟩,⟨(R Z985 u81 81),(R Z1842 u44 44),(R u121 Z2936 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3981 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z3052⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,(R u120 Z1228 120),Z2201,Z3437⟩,⟨⟨Z530,Z4159,Z530,Z530⟩,Z1524,Z2488,Z3721⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2770,Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4017 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1311 u28 28) u58 58),Z2265,Z3522⟩,⟨Z555,Z1546,(R Z2589 u122 122),Z3783⟩,⟨(R Z906 u20 20),Z1732,(R Z2830 u56 56),Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u112 Z2052 112),(R Z3258 u128 128)⟩,⟨⟨Z479,(R Z4111 u100 100),Z479,Z479⟩,(R (R Z1365 u28 28) u59 59),(R u112 (R u110 Z2368 110) 112),Z3579⟩,⟨(R (R Z614 u80 80) u92 92),Z1577,Z2641,Z3833⟩,⟨(R Z957 u20 20),Z1808,(R u120 Z2908 120),Z3944⟩⟩,⟨⟨⟨Z181,(R Z4053 u100 100),Z181,Z181⟩,Z1196,Z2117,Z3322⟩,⟨⟨Z506,Z4131,Z506,Z506⟩,(R u85 Z1482 85),(R u112 Z2413 112),Z3656⟩,⟨Z677,Z1599,Z2682,Z3878⟩,⟨Z1022,(R u37 Z1875 37),(R u121 Z2940 121),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z347 u69 69),Z4077,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1245 57),Z2218,Z3458⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,Z1532,(R Z2537 u81 81),Z3754⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u120 Z2790 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4021 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u64 Z3160 64)⟩,⟨⟨Z462,Z4097,Z462,Z462⟩,Z1331,(R u37 Z2287 37),Z3546⟩,⟨Z559,Z1551,Z2594,Z3791⟩,⟨Z923,Z1758,(R u120 Z2840 120),Z3929⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R Z3262 u128 128)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1384,(R u110 Z2373 110),Z3610⟩,⟨Z618,Z1584,Z2645,Z3858⟩,⟨Z969,(R Z1813 u100 100),(R u57 Z2923 57),Z3948⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4058,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1216,(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1500,(R u112 Z2417 112),Z3665⟩,⟨Z724,Z1606,(R u120 Z2691 120),Z3886⟩,⟨Z1034,(R u101 Z1892 101),(R u121 Z2944 121),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3973,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u121 Z3029 121)⟩,⟨⟨Z287,Z4064,Z287,Z287⟩,(R u120 Z1221 120),Z2188,Z3351⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,Z1513,Z2426,Z3708⟩,⟨Z750,(R (R Z1653 u80 80) u92 92),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4001,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R Z403 u80 80),Z4082,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1271 121),(R u112 Z2250 112),Z3495⟩,⟨Z545,Z1539,Z2560,Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,(R u120 Z2795 120),Z3917⟩⟩,⟨⟨⟨Z113,(R Z4027 u20 20),Z113,Z113⟩,Z1129,Z2011,Z3211⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R (R Z1340 u92 92) u122 122),(R u110 (R u101 Z2311 101) 110),Z3568⟩,⟨(R (R Z589 u28 28) u44 44),Z1558,Z2607,Z3818⟩,⟨Z929,Z1771,Z2858,Z3935⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u64 Z3277 64)⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,(R Z1391 u92 92),Z2399,Z3619⟩,⟨(R Z644 u5 5),Z1589,Z2655,Z3864⟩,⟨Z981,Z1834,(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R u121 Z3039 121)⟩,⟨⟨Z300,Z4068,Z300,Z300⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1518,(R u112 Z2466 112),Z3715⟩,⟨(R Z773 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1293,Z2259,Z3506⟩,⟨Z550,Z1543,(R Z2567 u58 58),Z3778⟩,⟨Z901,Z1728,Z2823,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u112 Z2046 112),Z3231⟩,⟨⟨Z475,(R Z4107 u100 100),Z475,Z475⟩,Z1358,(R u110 Z2362 110),Z3574⟩,⟨Z600,Z1571,(R Z2619 u59 59),Z3824⟩,⟨Z936,Z1782,(R u120 Z2898 120),Z3940⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z1180,(R u121 Z2106 121),Z3318⟩,⟨⟨Z502,Z4127,Z502,Z502⟩,(R u21 Z1452 21),(R u112 Z2409 112),Z3651⟩,⟨(R Z669 u69 69),Z1596,Z2677,Z3874⟩,⟨(R Z988 u81 81),(R Z1843 u44 44),(R u121 Z2937 121),Z3959⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u85 Z1062 85),(R u110 (R u101 Z1933 101) 110),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z335,Z4073,Z335,Z335⟩,Z1235,Z2211,Z3439⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,Z1527,(R u57 Z2490 57),Z3722⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),Z2771,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4018 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z3150 121)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2268 112),Z3524⟩,⟨Z556,Z1548,(R Z2591 u122 122),Z3784⟩,⟨Z920,Z1735,(R u120 Z2837 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1145 21),(R u120 Z2053 120),(R Z3259 u128 128)⟩,⟨⟨Z484,(R Z4112 u100 100),Z484,Z484⟩,(R (R Z1366 u28 28) u59 59),(R u112 (R u110 Z2369 110) 112),Z3596⟩,⟨(R Z615 u92 92),Z1580,Z2642,Z3835⟩,⟨(R Z959 u20 20),Z1809,(R (R u120 Z2909 120) u128 128),Z3945⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3323⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,(R u85 Z1487 85),(R u112 Z2414 112),Z3658⟩,⟨(R Z694 u46 46),Z1600,(R u120 Z2684 120),Z3879⟩,⟨Z1025,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4078,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z2219,Z3465⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1533,Z2541,Z3755⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),(R u120 Z2791 120),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4022 u20 20) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u64 Z3162 64)⟩,⟨⟨Z463,Z4098,Z463,Z463⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2290 37),Z3550⟩,⟨Z564,Z1552,Z2595,Z3792⟩,⟨Z924,(R Z1760 u100 100),(R u120 Z2841 120),Z3930⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u85 Z1158 85),(R u57 Z2070 57),Z3263⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1387,(R u110 Z2380 110),Z3613⟩,⟨Z619,Z1585,Z2646,Z3859⟩,⟨Z970,(R Z1814 u100 100),(R u57 Z2924 57),(R Z3949 u100 100)⟩⟩,⟨⟨⟨Z247,Z4059,Z247,Z247⟩,(R u120 Z1217 120),(R (R Z2142 u46 46) u58 58),Z3331⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,Z1506,(R u112 Z2418 112),Z3666⟩,⟨Z734,Z1609,(R Z2697 u100 100),Z3887⟩,⟨(R Z1036 u92 92),(R u101 Z1894 101),(R (R u121 Z2945 121) u122 122),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121)⟩,⟨⟨Z288,Z4065,Z288,Z288⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z3375⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,Z1515,Z2427,Z3710⟩,⟨Z761,(R (R Z1654 u92 92) u128 128),(R u37 (R u21 Z2720 21) 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R Z404 u80 80),Z4083,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1274 121),Z2252,Z3498⟩,⟨Z546,Z1540,(R Z2562 u58 58),Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,Z2797,Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2018,(R u64 Z3219 64)⟩,⟨⟨Z472,(R Z4103 u100 100),Z472,Z472⟩,Z1341,(R u112 (R u110 Z2356 110) 112),Z3569⟩,⟨(R (R Z590 u28 28) u44 44),Z1559,(R Z2615 u59 59),Z3820⟩,⟨(R Z930 u81 81),Z1773,(R u120 Z2889 120),Z3937⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4047,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,(R Z1392 u92 92),Z2400,Z3620⟩,⟨Z645,Z1591,Z2661,Z3866⟩,⟨Z982,(R Z1839 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1053 21),(R u37 Z1911 37),(R u121 Z3040 121)⟩,⟨⟨Z320,Z4069,Z320,Z320⟩,(R u120 Z1226 120),(R Z2196 u59 59),Z3433⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,Z1519,(R u112 (R u110 Z2472 110) 112),Z3716⟩,⟨(R Z775 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u101 (R u85 Z2746 85) 101),Z3903⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),(R u37 Z1972 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),Z4089,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,(R u112 Z2261 112),Z3517⟩,⟨Z551,Z1544,Z2583,Z3780⟩,⟨Z903,Z1729,Z2824,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R Z3237 u59 59)⟩,⟨⟨Z477,(R Z4108 u100 100),Z477,Z477⟩,(R (R Z1363 u28 28) u59 59),(R u112 (R u110 Z2366 110) 112),Z3577⟩,⟨Z606,Z1572,(R Z2620 u59 59),Z3825⟩,⟨Z954,Z1785,(R (R u120 Z2906 120) u128 128),Z3941⟩⟩,⟨⟨⟨Z178,Z4051,Z178,Z178⟩,Z1182,(R u121 Z2109 121),Z3319⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,Z1470,(R u112 Z2411 112),Z3652⟩,⟨(R Z670 u69 69),Z1597,(R u120 Z2678 120),Z3875⟩,⟨Z1016,(R Z1844 u44 44),(R u121 Z2938 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3985,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z336,Z4074,Z336,Z336⟩,(R u57 Z1239 57),Z2214,Z3445⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1529,Z2511,Z3724⟩,⟨Z783,(R u37 (R u1 Z1677 1) 37),(R Z2776 u56 56),Z3907⟩⟩,⟨⟨⟨Z88,(R Z4019 u20 20),Z88,Z88⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z3155⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R Z1313 u58 58),(R Z2273 u100 100),Z3525⟩,⟨Z557,Z1549,(R Z2592 u122 122),Z3786⟩,⟨Z921,Z1755,(R u120 Z2838 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,(R u120 (R u112 Z2057 112) 120),(R Z3260 u128 128)⟩,⟨⟨Z486,(R Z4113 u100 100),Z486,Z486⟩,(R Z1367 u59 59),(R u112 (R u110 Z2370 110) 112),Z3598⟩,⟨(R (R Z616 u80 80) u92 92),Z1582,Z2643,Z3840⟩,⟨Z967,Z1811,(R (R u120 Z2910 120) u128 128),Z3946⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4055,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1213,(R (R Z2139 u44 44) u46 46),Z3325⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,(R u85 Z1488 85),(R u112 Z2415 112),Z3661⟩,⟨(R Z697 u46 46),Z1603,(R u120 Z2686 120),Z3881⟩,⟨Z1027,(R u101 Z1889 101),(R u121 Z2942 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3993 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u110 (R u101 Z1939 101) 110),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z352 u69 69),(R Z4079 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2220,Z3467⟩,⟨Z542,Z1536,Z2548,Z3756⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R u120 Z2792 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4023 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z466,Z4099,Z466,Z466⟩,(R (R Z1337 u92 92) u122 122),(R u110 (R u101 Z2304 101) 110),Z3563⟩,⟨Z565,Z1553,Z2598,Z3810⟩,⟨Z925,(R Z1761 u100 100),(R u120 Z2842 120),Z3932⟩⟩,⟨⟨⟨Z150,Z4042,Z150,Z150⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u64 Z3265 64)⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,(R Z1388 u92 92),Z2382,Z3614⟩,⟨Z621,Z1586,Z2647,Z3861⟩,⟨Z971,(R Z1815 u100 100),(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨Z262,Z4060,Z262,Z262⟩,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3339⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1507,Z2420,Z3668⟩,⟨Z737,(R u64 Z1622 64),Z2700,Z3888⟩,⟨(R Z1037 u92 92),(R u101 Z1895 101),(R u121 Z3026 121),(R Z3969 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),Z1905,(R u121 Z3037 121)⟩,⟨⟨Z289,Z4066,Z289,Z289⟩,(R u120 Z1223 120),(R (R Z2193 u44 44) u59 59),Z3417⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,Z1516,Z2428,Z3712⟩,⟨(R Z771 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),(R u101 (R u85 Z2736 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨⟨(R Z405 u80 80),Z4084,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1277 121),(R u112 Z2255 112),Z3503⟩,⟨Z547,Z1541,(R Z2563 u58 58),Z3775⟩,⟨(R u21 (R u1 Z849 1) 21),Z1726,Z2804,Z3919⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4029 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2024,(R u64 Z3220 64)⟩,⟨⟨Z473,(R Z4104 u100 100),Z473,Z473⟩,Z1352,(R u112 (R u110 Z2358 110) 112),Z3570⟩,⟨(R (R Z591 u28 28) u44 44),Z1560,(R Z2616 u59 59),Z3821⟩,⟨(R Z932 u81 81),Z1774,(R u120 Z2891 120),Z3938⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,Z1393,Z2401,Z3641⟩,⟨Z647,Z1592,(R u120 Z2674 120),Z3868⟩,⟨(R Z983 u81 81),(R Z1840 u44 44),(R u121 Z2935 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1915 37),(R u121 Z3041 121)⟩,⟨⟨Z331,Z4071,Z331,Z331⟩,(R u120 Z1227 120),Z2200,Z3436⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,Z1521,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3718⟩,⟨Z778,Z1659,Z2753,Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2262 112),Z3521⟩,⟨Z554,Z1545,(R Z2588 u122 122),Z3782⟩,⟨(R Z904 u20 20),Z1730,(R Z2829 u56 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u120 (R u112 Z2051 112) 120),Z3257⟩,⟨⟨Z478,(R Z4109 u100 100),Z478,Z478⟩,(R (R Z1364 u28 28) u59 59),(R u112 (R u110 Z2367 110) 112),Z3578⟩,⟨(R (R Z612 u80 80) u92 92),Z1573,Z2639,Z3830⟩,⟨Z956,Z1788,(R (R u120 Z2907 120) u128 128),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,Z1190,Z2112,Z3321⟩,⟨⟨Z505,Z4130,Z505,Z505⟩,(R u85 Z1475 85),(R u112 Z2412 112),Z3653⟩,⟨Z671,Z1598,(R u120 Z2680 120),Z3876⟩,⟨Z1018,(R u37 Z1873 37),(R u121 Z2939 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u110 (R u101 Z1936 101) 110),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,(R u57 Z1242 57),Z2217,Z3454⟩,⟨⟨Z534,Z4165,Z534,Z534⟩,Z1530,(R u121 Z2516 121),Z3752⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R Z2777 u56 56),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4020 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z3158⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,(R (R Z1314 u28 28) u58 58),Z2276,Z3540⟩,⟨Z558,Z1550,(R Z2593 u122 122),Z3789⟩,⟨Z922,Z1757,(R u120 Z2839 120),(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2064,(R Z3261 u128 128)⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,Z1381,(R u112 (R u110 Z2371 110) 112),Z3602⟩,⟨(R (R Z617 u80 80) u92 92),Z1583,Z2644,Z3854⟩,⟨Z968,(R Z1812 u100 100),(R (R u120 Z2911 120) u128 128),Z3947⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4057,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1215 120),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3327⟩,⟨⟨Z510,Z4142,Z510,Z510⟩,Z1496,(R u112 Z2416 112),Z3663⟩,⟨(R Z718 u80 80),Z1605,Z2688,Z3885⟩,⟨Z1031,(R u101 Z1890 101),(R u121 Z2943 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u110 (R u101 Z1940 101) 110),Z3105⟩,⟨⟨(R Z401 u80 80),(R Z4080 u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1265 121),Z2221,Z3488⟩,⟨Z543,Z1537,Z2551,Z3757⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R u120 Z2793 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4024 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u110 Z3204 110)⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R (R Z1338 u92 92) u122 122),(R u110 (R u101 Z2307 101) 110),Z3564⟩,⟨(R Z587 u44 44),Z1554,Z2601,Z3811⟩,⟨Z926,Z1765,Z2849,Z3933⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u64 Z3268 64)⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,(R Z1389 u92 92),Z2394,Z3615⟩,⟨Z622,Z1587,Z2649,Z3862⟩,⟨Z972,Z1822,(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4062,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R Z2167 u122 122),Z3340⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,Z1511,Z2424,Z3670⟩,⟨Z745,(R Z1627 u28 28),(R u37 (R u21 Z2710 21) 37),Z3891⟩,⟨Z1038,(R u101 Z1896 101),(R u121 Z3027 121),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
