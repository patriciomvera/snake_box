import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 127005338443943) (lf 14966972559) (lf 3277117)) (node (lf 110512261243017) (lf 8781505959783715618958) (lf 14832853149) (lf 105562780467216)) (node (lf 7822230220957683957892) (lf 139101174472877) (lf 16712016101) (lf 15301640227)) (node (lf 85837127663780156267462668) (lf 127008023060679) (lf 8523817025) (lf 16913031292))) (node (node (lf 9463472261) (lf 97318121808009) (lf 1712329) (lf 3342667)) (node (lf 43432789811215) (lf 11879653521) (lf 14967038111) (lf 109961363914776)) (node (lf 47832447049751) (lf 106115691372719) (lf 16980484325) (lf 15771959336)) (node (lf 105014031999119) (lf 119310502125765) (lf 3457297) (lf 136353669906516))) (node (node (lf 10134560903) (lf 128655344124076) (lf 119311441649815) (lf 3506533)) (node (lf 7674638247921714299016) (lf 12752183462) (lf 1062977070777794724) (lf 13087506460)) (node (lf 118209782145159) (lf 1614019) (lf 15638077617) (lf 12080627764)) (node (lf 1351717) (lf 1794255) (lf 3522847) (lf 15772467302))) (node (node (lf 40134925950981) (lf 15906349229) (lf 14564368537) (lf 3506553)) (node (lf 46730922074117) (lf 35738221977645) (lf 57731273498665) (lf 116558836432926)) (node (lf 118757524684936) (lf 125907571875973) (lf 1745077) (lf 117660629778496)) (node (lf 810742502202318980) (lf 13758931085) (lf 3244331) (lf 810742502202318980)))) (node (node (node (lf 1204359) (lf 127005875364007) (lf 44535523123217) (lf 3547567)) (node (lf 15944059559941) (lf 35737416572945) (lf 16980353237) (lf 117657408552976)) (node (lf 47830433718291) (lf 9298010295745849426076) (lf 16712016041) (lf 16912449571)) (node (lf 990895282651873428) (lf 127008023044231) (lf 3195139) (lf 125357748158536))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 745557) (lf 3490133)) (node (lf 113811198828687) (lf 169328817643556) (lf 14967087313) (lf 126454038577176)) (node (lf 100615582834835) (lf 105015642808479) (lf 16980484269) (lf 100067638165556)) (node (lf 999903581552427150) (lf 114912455598217) (lf 3375385) (lf 126458199326806))) (node (node (lf 11208351879) (lf 7315267629) (lf 118761685827734) (lf 3424615)) (node (lf 1543675923) (lf 1531963) (lf 1612349146718330918) (lf 125354795368476)) (node (lf 1253401) (lf 55530505183301) (lf 130857723101360) (lf 116560447045686)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 3309861) (lf 16643981419))) (node (node (lf 40134926082057) (lf 7449485359) (lf 16711884953) (lf 3391869)) (node (lf 46732801122309) (lf 68723570810925) (lf 66527500738633) (lf 15771877406)) (node (lf 32437673631771) (lf 8412670172895966150788) (lf 16712007896) (lf 15772155968)) (node (lf 1368103) (lf 1695823) (lf 3375413) (lf 1368103)))) (node (node (node (lf 1089541) (lf 1035927981531652230) (lf 1712335) (lf 3227975)) (node (lf 95118293082253) (lf 106114751783057) (lf 16980353181) (lf 9664708624)) (node (lf 30238247673863) (lf 34638576148511) (lf 893035) (lf 105564391079976)) (node (lf 34636831121435) (lf 1646665) (lf 3293443) (lf 136352864600136))) (node (node (lf 13221798021) (lf 483375) (lf 745491) (lf 3490135)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 14899970256) (lf 138548666662936)) (node (lf 118208171548823) (lf 11806208975238779502624) (lf 69826438291535) (lf 116560312827956)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 3490073) (lf 138552827412566))) (node (node (lf 13356032135) (lf 7315234829) (lf 14564384969) (lf 3244399)) (node (lf 1220629) (lf 12819341499) (lf 130857454854342) (lf 138548935098396)) (node (lf 10330320810210796666888) (lf 55531042086981) (lf 2040037) (lf 12214689846)) (node (lf 55528894275589) (lf 7315497029) (lf 3309863) (lf 1032299))) (node (node (lf 110512261111943) (lf 11879702695) (lf 14832853147) (lf 3359103)) (node (lf 117108257235091) (lf 106115557187765) (lf 15638257893) (lf 11274616867)) (node (lf 102815008792731) (lf 56630687899719) (lf 68726792364093) (lf 13423370312)) (node (lf 56628540153895) (lf 5302181903) (lf 3506485) (lf 56628540153895)))) (node (node (node (lf 4630618117) (lf 10920940888539839889416) (lf 14027432137) (lf 3490121)) (node (lf 918828891648401540) (lf 106114751766673) (lf 69825364418591) (lf 98966247473176)) (node (lf 47830836371475) (lf 69823216672799) (lf 1941613) (lf 117659019165736)) (node (lf 86441664369572614550798358) (lf 99135754491495030974873608) (lf 3514795) (lf 125358553464916))) (node (node (lf 2617434119) (lf 1925293) (lf 990910679573102740) (lf 3375461)) (node (lf 82209907356971112272592904) (lf 170428463505430) (lf 1603340847951945796) (lf 92369446043676)) (node (lf 100615985488019) (lf 12953567420) (lf 16040911023) (lf 12080472116)) (node (lf 35736342700049) (lf 1679555) (lf 3440925) (lf 15772450916))) (node (node (lf 40133852209159) (lf 12684992677) (lf 119311441666201) (lf 3375481)) (node (lf 15944596496389) (lf 1548349) (lf 130857387475110) (lf 100066161770526)) (node (lf 1261025489527668744) (lf 125907840344261) (lf 2072789) (lf 12214845494)) (node (lf 95119098552453) (lf 14832771277) (lf 3457321) (lf 16912466044))) (node (node (lf 110511187370117) (lf 16040452263) (lf 51132995575837) (lf 85771570872336)) (node (lf 99516071190661) (lf 106115557138605) (lf 15638257833) (lf 1597475)) (node (lf 981886983952621714) (lf 56630687883271) (lf 8523604031) (lf 15436636262)) (node (lf 88858040197222780681601030) (lf 14966972615) (lf 3473719) (lf 88858040197222780681601030))))) (node (node (node (node (lf 1106053) (lf 100616656707719) (lf 16040714383) (lf 3277119)) (node (lf 6198790635083801870468) (lf 1450033) (lf 121510733455517) (lf 13087408144)) (node (lf 1237015) (lf 139101174472861) (lf 15638241481) (lf 15435874339)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 8389599297) (lf 1597566))) (node (node (lf 10000343173) (lf 128104984289417) (lf 14027399313) (lf 3178833)) (node (lf 96217938927759) (lf 12953460881) (lf 14966972575) (lf 116558433779736)) (node (lf 47832446984199) (lf 106115691372703) (lf 15906676941) (lf 136350717116456)) (node (lf 855771350710796430) (lf 119311039013063) (lf 3522833) (lf 138552693194836))) (node (node (lf 11208302727) (lf 1417261) (lf 122060287959238) (lf 3539301)) (node (lf 936845489248256140) (lf 12752183446) (lf 1892455) (lf 109961632350236)) (node (lf 6715326495144419672198) (lf 1630403) (lf 130857723298000) (lf 105565330604086)) (node (lf 29140078370853) (lf 1925327) (lf 3326241) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 15906218125) (lf 119311307448473) (lf 3539321)) (node (lf 46732801155093) (lf 35738221977629) (lf 66527500755017) (lf 117658348077086)) (node (lf 118757524668552) (lf 125908377247941) (lf 2039929) (lf 125357211287616)) (node (lf 1026919682631073957) (lf 15906611405) (lf 3260715) (lf 1026919682631073957)))) (node (node (node (lf 1597575) (lf 127005875298439) (lf 1513254010252525584) (lf 3178821)) (node (lf 24740957921293) (lf 11215908654132681342992) (lf 14832803997) (lf 15771762704)) (node (lf 17044108140551) (lf 1564735) (lf 15638012073) (lf 1032227)) (node (lf 990895282651824268) (lf 7896134315035445444742) (lf 3227907) (lf 126457259802696))) (node (node (lf 13221601413) (lf 1044928033423917192) (lf 696339) (lf 3539285)) (node (lf 783713206245908614) (lf 169328817643540) (lf 14832836817) (lf 10201423896)) (node (lf 118207768879251) (lf 864796144299262110) (lf 15906480301) (lf 105565196386356)) (node (lf 18144022470681) (lf 8560262142083443769540) (lf 3408153) (lf 14362173526))) (node (node (lf 13355835527) (lf 4094009381) (lf 122060220711062) (lf 3457383)) (node (lf 10134659219) (lf 4228358203) (lf 1612345848116068390) (lf 126454307012636)) (node (lf 13745439023113) (lf 55531042054213) (lf 130857454665904) (lf 117659958689846)) (node (lf 55528894308389) (lf 1679437) (lf 3162407) (lf 16644923512))) (node (node (lf 84122371432583) (lf 4228243495) (lf 136903761928345) (lf 3416479)) (node (lf 83418980840616371454885892) (lf 68723570810909) (lf 66527500738601) (lf 136350046027806)) (node (lf 50029859676187) (lf 1630279) (lf 2072701) (lf 136352327729216)) (node (lf 30239724216359) (lf 5436465223) (lf 3391797) (lf 30239724216359)))) (node (node (node (lf 1409359877) (lf 1384489) (lf 14027448465) (lf 3342663)) (node (lf 112710479126669) (lf 12953460911) (lf 139103053652125) (lf 85772107743256)) (node (lf 47830433718279) (lf 69823216705591) (lf 909419) (lf 13087604776)) (node (lf 52231030448159) (lf 40136939708425) (lf 3326211) (lf 138551887888456))) (node (node (lf 1105927) (lf 10994736881380318609442) (lf 1744981) (lf 3539287)) (node (lf 1187857) (lf 103366241058964) (lf 14899937488) (lf 10201579544)) (node (lf 100615582834823) (lf 106115691421873) (lf 69826438291503) (lf 117659824472116)) (node (lf 35736342749201) (lf 8560262142083443753096) (lf 3522841) (lf 14362329174))) (node (node (lf 1122313) (lf 11879686309) (lf 16711885015) (lf 3285391)) (node (lf 29138736029715) (lf 12685107355) (lf 130857454854310) (lf 10470015004)) (node (lf 1261025489527685140) (lf 55531042021381) (lf 2040021) (lf 15772074038)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 3375401) (lf 1925246))) (node (node (lf 84122371432581) (lf 12819243183) (lf 122060556427418) (lf 3383707)) (node (lf 86321931657349) (lf 106115557187741) (lf 128108608659657) (lf 12080021539)) (node (lf 120407194837147) (lf 47833655336967) (lf 1711436585126035516) (lf 14228676692)) (node (lf 56627600613383) (lf 14027448519) (lf 3522869) (lf 56627600613383)))) (node (node (node (lf 2483200005) (lf 10920940892388331929608) (lf 1712333) (lf 3162443)) (node (lf 918828892453707908) (lf 12953460909) (lf 14967070935) (lf 100065759117336)) (node (lf 47832446984211) (lf 96114251527134608856825886) (lf 68726792429645) (lf 125355600674856)) (node (lf 86441664369572614550798350) (lf 12101532526851584983048) (lf 3547567) (lf 126458065109076))) (node (node (lf 4764917767) (lf 1532079) (lf 1761367) (lf 3391845)) (node (lf 82209907429036952849072136) (lf 170427993604118) (lf 1603340847951945764) (lf 98966515908636)) (node (lf 118209782145171) (lf 106115624304816) (lf 1076488969238724782) (lf 15772057652)) (node (lf 10625612834976808796176) (lf 1794253) (lf 3490077) (lf 136354743648356))) (node (node (lf 40134925950983) (lf 11611185293) (lf 136903762043033) (lf 3408249)) (node (lf 29139004497941) (lf 35738222026805) (lf 1908841) (lf 105563719991326)) (node (lf 84122774184073) (lf 112713432342661) (lf 2072757) (lf 13087801408)) (node (lf 125905692598437) (lf 15906513101) (lf 3506473) (lf 125905692598437))) (node (node (lf 110512261111941) (lf 12819226767) (lf 68725718556701) (lf 86871082516496)) (node (lf 117108257235077) (lf 106115557138589) (lf 136904835915977) (lf 13422362659)) (node (lf 1286173) (lf 12027736550504854511622) (lf 1720444884026638398) (lf 1597547)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 3506487) (lf 88859811084653856798556166))))) (node (node (node (node (lf 1204357) (lf 127005875314855) (lf 8781650092566125265038) (lf 3350935)) (node (lf 7379382255801213173892) (lf 26941189333009) (lf 139103053766813) (lf 109960827043856)) (node (lf 17044108140563) (lf 139100905971869) (lf 15638241449) (lf 1925155)) (node (lf 846763051944411276) (lf 127007083520135) (lf 3162371) (lf 116561655005256))) (node (node (lf 11074084997) (lf 792726454291169416) (lf 1712273) (lf 3293521)) (node (lf 113810124972175) (lf 1482805) (lf 122610245099679) (lf 117657945423896)) (node (lf 84023517438318590189256710) (lf 106115691307167) (lf 15906676909) (lf 138549740404776)) (node (lf 999886538786652302) (lf 128107668906183) (lf 3277077) (lf 14228111444))) (node (node (lf 13355786375) (lf 3288703013) (lf 999917878962077846) (lf 3359079)) (node (lf 936845489248256136) (lf 12282282134) (lf 57731273252903) (lf 116558702215196)) (node (lf 7895918115861830975622) (lf 1613893) (lf 130857723297968) (lf 13087719478)) (node (lf 24741763391493) (lf 1794243) (lf 3178789) (lf 138553901154406))) (node (node (lf 40133852274697) (lf 3288719399) (lf 16711885001) (lf 3187075)) (node (lf 29139004465157) (lf 68723839311925) (lf 66527500754985) (lf 125354929586206)) (node (lf 1269787) (lf 7822338331541218279556) (lf 25233924200) (lf 126456722931776)) (node (lf 1026915284316102788) (lf 14832738445) (lf 3309867) (lf 1026915284316102788)))) (node (node (node (lf 1597587) (lf 819750800968704134) (lf 14027448521) (lf 3227973)) (node (lf 9887797121270329483268) (lf 106114751783081) (lf 16980353229) (lf 136349106503696)) (node (lf 30238650343447) (lf 69823350956087) (lf 136904835670185) (lf 98967321215016)) (node (lf 1302559) (lf 8486430125394151096454) (lf 3252619) (lf 13422649416))) (node (node (lf 11074183301) (lf 1044931881915957384) (lf 745559) (lf 3359063)) (node (lf 927828394321764486) (lf 169328347742228) (lf 122060556402896) (lf 15771828248)) (node (lf 87421443301511) (lf 860289795624386718) (lf 9298226494919463764140) (lf 13087703092)) (node (lf 18144022470673) (lf 7969930299079227113608) (lf 3424537) (lf 15772336214))) (node (node (lf 11208417415) (lf 7315234853) (lf 14564384981) (lf 3539303)) (node (lf 10403094675) (lf 4228341787) (lf 13208364209916567142438) (lf 15771861020)) (node (lf 18143619768329) (lf 46734143692805) (lf 129757943038128) (lf 125356540198966)) (node (lf 55528088969221) (lf 5436448837) (lf 3211559) (lf 16912449643))) (node (node (lf 92919001325703) (lf 7449600047) (lf 9150562459341049888920) (lf 3441021)) (node (lf 86321931657363) (lf 68723570745373) (lf 57731139051561) (lf 138549069316126)) (node (lf 10404369013426366930962) (lf 47834058006599) (lf 8389500989) (lf 138551351017536)) (node (lf 56628003282983) (lf 7449747535) (lf 3424565) (lf 56628003282983)))) (node (node (node (lf 2483101701) (lf 57727112224777) (lf 14027448465) (lf 3408201)) (node (lf 112711552868493) (lf 106114751766697) (lf 9298154428528259072156) (lf 10200834072)) (node (lf 47832447000599) (lf 34638307647519) (lf 1941739) (lf 109962437656616)) (node (lf 17044242358287) (lf 57729259970569) (lf 3350935) (lf 13422805064))) (node (node (lf 2617319431) (lf 1433773) (lf 1531274456545656852) (lf 3318163)) (node (lf 44533509398541) (lf 1499191) (lf 14765719760) (lf 86871887822876)) (node (lf 118207768879239) (lf 106115624304816) (lf 13503516619794991923246) (lf 125356405981236)) (node (lf 18143888220177) (lf 1486246157188972620) (lf 3244315) (lf 126459138850916))) (node (node (lf 22541129293831) (lf 12685025453) (lf 14564384921) (lf 3482023)) (node (lf 46730922074131) (lf 12819325083) (lf 1071984270166769830) (lf 92369580261406)) (node (lf 1261021641035644936) (lf 11953868503918762827780) (lf 2039989) (lf 136351656640566)) (node (lf 88255274378863047984037892) (lf 7315496973) (lf 3408169) (lf 138555109113976))) (node (node (lf 110510650499205) (lf 12819226791) (lf 1810525) (lf 3539327)) (node (lf 99516339658901) (lf 139101174472891) (lf 16712016103) (lf 12214255651)) (node (lf 120409073885339) (lf 56629748359175) (lf 139104060407996) (lf 14362894422)) (node (lf 56628540203047) (lf 14966989007) (lf 3359031) (lf 56628540203047)))) (node (node (node (lf 4630683653) (lf 10920940892388331913224) (lf 14027432081) (lf 3244363)) (node (lf 17043571204103) (lf 106114751733905) (lf 14967070879) (lf 105563317338136)) (node (lf 30238650327047) (lf 106115691405495) (lf 68726792429613) (lf 126455112319016)) (node (lf 86441664369572614550765582) (lf 12101532530700077023240) (lf 3383707) (lf 14227955796))) (node (node (lf 4765048839) (lf 1925295) (lf 1540282755446259734) (lf 3424613)) (node (lf 792713258540826760) (lf 1396149973036613654) (lf 1603338648727093284) (lf 100066027552796)) (node (lf 100615985488007) (lf 12953567408) (lf 16040960177) (lf 136351522422836)) (node (lf 303139) (lf 1925325) (lf 3440927) (lf 138553766936676))) (node (node (lf 22541666164741) (lf 15906218149) (lf 14564368585) (lf 3449251)) (node (lf 46731190542357) (lf 33539064504349) (lf 66527500755045) (lf 13087522846)) (node (lf 84122707067016) (lf 125908377215173) (lf 1876181) (lf 109964048269376)) (node (lf 99517145063557) (lf 14832738501) (lf 3522857) (lf 99517145063557))) (node (node (lf 110511187435657) (lf 16040583343) (lf 14832853205) (lf 98965710602256)) (node (lf 117110136316053) (lf 139101174472885) (lf 136904835915945) (lf 14227767331)) (node (lf 51129237069837) (lf 118211393167559) (lf 8523849849) (lf 1925315)) (node (lf 88859811120685952352403462) (lf 13893165199) (lf 3522871) (lf 88859811120685952352403462))))) (node (node (node (node (lf 1597573) (lf 127004935774343) (lf 1712209) (lf 3440961)) (node (lf 7379454313395251101828) (lf 26941055115281) (lf 14832804045) (lf 116557896908816)) (node (lf 30238247673875) (lf 7084401006900703232156) (lf 16712016073) (lf 16643981347)) (node (lf 990878240020267148) (lf 127008023109831) (lf 3187075) (lf 117661166649416))) (node (node (lf 13221568645) (lf 1044931881915957412) (lf 712789) (lf 3391829)) (node (lf 96217938911367) (lf 33538661720085) (lf 1004422578034032798) (lf 125354526933016)) (node (lf 87421443301523) (lf 105015911309471) (lf 16980484301) (lf 11275321384)) (node (lf 999903581552459926) (lf 128106595147913) (lf 3277079) (lf 125358687682646))) (node (node (lf 10134610055) (lf 4094042157) (lf 122060287959190) (lf 3408231)) (node (lf 936845489248239752) (lf 104465886920854) (lf 1612349146718330950) (lf 117658213859356)) (node (lf 7896026205551422750854) (lf 46734412161093) (lf 1071986469257216176) (lf 109963377180726)) (node (lf 55528357437477) (lf 1925339) (lf 3227941) (lf 15436071014))) (node (node (lf 40134926016521) (lf 4228259887) (lf 14564270233) (lf 3219847)) (node (lf 46732801187861) (lf 33538661785629) (lf 57731273269289) (lf 126454441230366)) (node (lf 17044376608787) (lf 8412634141899923931268) (lf 16712016089) (lf 12885778496)) (node (lf 1026919682631049348) (lf 15906480269) (lf 3178801) (lf 1026919682631049348)))) (node (node (node (lf 106662426886276) (lf 1035923583082487942) (lf 14027448521) (lf 3293509)) (node (lf 95117487743109) (lf 11879702697) (lf 14832738461) (lf 138548129792016)) (node (lf 47830836387863) (lf 69823350956063) (lf 9150634525732254580904) (lf 100066832859176)) (node (lf 18144022454295) (lf 8486466157489704943750) (lf 3260675) (lf 15772221512))) (node (node (lf 13221666949) (lf 1044931881915941000) (lf 712723) (lf 3473751)) (node (lf 927837190414786694) (lf 1387141674136010772) (lf 14899970264) (lf 136349643374616)) (node (lf 100615985504407) (lf 1581121) (lf 1957999) (lf 109963242962996)) (node (lf 18144022437905) (lf 8560226109437932765320) (lf 3473689) (lf 136353804124246))) (node (node (lf 13355901063) (lf 7315365933) (lf 119311441764505) (lf 3178861)) (node (lf 10403111059) (lf 1414164371881811994) (lf 128108608413863) (lf 136349911810076)) (node (lf 10330320810210796666888) (lf 55530236715013) (lf 2072825) (lf 126456051843126)) (node (lf 55528894341157) (lf 7315529805) (lf 3227943) (lf 16913358972))) (node (node (lf 110511187370119) (lf 7449468943) (lf 14967087323) (lf 3539325)) (node (lf 99516071190675) (lf 95509714830349899919622172) (lf 66527500509225) (lf 10604232734)) (node (lf 10404369013426501148690) (lf 56630151028807) (lf 8389369917) (lf 12885934144)) (node (lf 30239321546759) (lf 7449731143) (lf 3473717) (lf 30239321546759)))) (node (node (node (lf 4630585349) (lf 10920940892388331929636) (lf 14027432137) (lf 3457353)) (node (lf 112710479093893) (lf 11879686313) (lf 1826911) (lf 92369177608216)) (node (lf 30238650327059) (lf 69823216672815) (lf 1958123) (lf 116559507521576)) (node (lf 34636696870935) (lf 12101532530700077023300) (lf 3416479) (lf 117661971955796))) (node (node (lf 4764803079) (lf 1532077) (lf 121510330671253) (lf 3514795)) (node (lf 44533509529617) (lf 170428463505446) (lf 1876069) (lf 10469269532)) (node (lf 118209782161559) (lf 106115624304816) (lf 16040911055) (lf 126455917625396)) (node (lf 35736342732825) (lf 1695949) (lf 3391773) (lf 15301697636))) (node (node (lf 22541666164743) (lf 15906250925) (lf 136903762043081) (lf 3252619)) (node (lf 29139004465171) (lf 104466222637210) (lf 127558852591782) (lf 98966650126366)) (node (lf 1261025489527685128) (lf 11953940565911115702276) (lf 2072805) (lf 138550679928886)) (node (lf 88255274414894044026257412) (lf 14027432133) (lf 3424553) (lf 16644030584))) (node (node (lf 92919001325701) (lf 11745419407) (lf 51133398294557) (lf 83572547584016)) (node (lf 117108525703317) (lf 139100906021021) (lf 15638257865) (lf 12885426211)) (node (lf 120409073901723) (lf 56630687948871) (lf 8523735103) (lf 15302418532)) (node (lf 56628540137479) (lf 14027448463) (lf 3408183) (lf 56628540137479)))) (node (node (node (lf 4630814725) (lf 128104984289447) (lf 14027432081) (lf 3293515)) (node (lf 25840603766799) (lf 12953460905) (lf 14967038159) (lf 13087473688)) (node (lf 47830836371463) (lf 106115691405471) (lf 13429788191944845393964) (lf 11275165736)) (node (lf 86441664369572064459407374) (lf 12101532530700077006856) (lf 3244301) (lf 15772319828))) (node (node (lf 9597689991) (lf 1925307) (lf 122610110881943) (lf 3457381)) (node (lf 936828446616682632) (lf 104465886920854) (lf 13134568226422339960868) (lf 105563585773596)) (node (lf 118209782210711) (lf 12953551024) (lf 15906513073) (lf 138550545711156)) (node (lf 319523) (lf 1695939) (lf 3490079) (lf 15301853284))) (node (node (lf 40133852209157) (lf 12684992653) (lf 16711885013) (lf 3473785)) (node (lf 29138736029701) (lf 68723570860085) (lf 57731273498697) (lf 109961766567966)) (node (lf 118757524684948) (lf 117111478853765) (lf 1876149) (lf 116561118134336)) (node (lf 125905424130181) (lf 15906480325) (lf 3162411) (lf 125905424130181))) (node (node (lf 110512261177481) (lf 16040452239) (lf 16980353243) (lf 100065222246416)) (node (lf 117108525670533) (lf 106115557073053) (lf 128108608430249) (lf 14362001443)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 8523849793) (lf 16644595832)) (node (lf 96218610196615) (lf 16040845519) (lf 3359035) (lf 96218610196615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10f23edc66b0c75 0x16a43eec59d0c5a 0x38c15547df82ae 0x18b6339862c8fc3) (w 0x16a43f1c6730be9 0x54c3f3c2b90fcb 0x19a23f5c0e30fd3 0x7ac15b46698cd6)) (q (w 0x75411987ed862e 0x161c2c685c50bc2 0x1fbe00085850b16 0x61c0c582d302f1) (w 0x61e09082b882f3 0x1112338c6730ce1 0xaaa3f8c49f06fa 0x156c3ea47f381b6))) (q (q (w 0xc9412047f58aaa 0x119c3c84325863e 0x119435047f788d2 0x16da3fcc7f70d5e) (w 0x19742f645b78cd6 0x192c32a862e8bdb 0x1fee3f185e88c5f 0x189a3fec50d0ad1)) (q (w 0xe0422447ff8cd6 0x200e25084469003 0x15a2402c4670f29 0xa5412048078a0e) (w 0x202e14f833e9013 0x12d2406c5f5056d 0x153c39f480f8842 0x15d2409c5551023)))) (q (q (q (w 0x16642dd48158a42 0x153c2ac87a08b33 0x205e2ac87308b77 0x20663a080fd0f49) (w 0x187a40bc55b102d 0x8cc1da85e50c6a 0x206e10182c48c3f 0x196a40ec5550e5d)) (q (w 0x90240fc5eb0cd6 0x19ac2f5482184a6 0x1dfe3bf800e9047 0x124c412c5270ae9) (w 0x18a631b86288927 0x196a413c5190ae9 0x128422248298ffe 0x20b633986449057))) (q (q (w 0x68a417c4cb0c72 0x123425640cd819a 0x17962f282329063 0x20ce16882750659) (w 0x150a41ac3fb0a75 0x814162483787be 0x11bc1ee83c89073 0x20ee25984b507f2)) (q (w 0x17da41ec29f0679 0xab42f582b90b2e 0x1b7636e800e907f 0x21060998129001d) (w 0x210e285829f0459 0x21063c188410eb1 0x19b2422c303067d 0x197433645ed8bda))))) (q (q (q (q (w 0x211e03e81608cdb 0x212613a82710669 0x212e2f5866b0ba9 0x181a426c0f302c5) (w 0x19da2ebc5d70cba 0x195c2c5460780ce 0x213e00085e10cef 0xed400086770c39)) (q (w 0x189c33586148cef 0x5cc24284728c4f 0x21460e584bc890b 0x12e22c9c5950b25) (w 0x18c22cac5970c76 0x18c62fd85978c6e 0x12f231dc1cb042d 0xce2429c1cb09da))) (q (q (w 0xd2c3ae4855863a 0xb6419d48578ec6 0x152c12b854290b3 0x18c6318843c84af) (w 0x95e2a182570a59 0x176c30cc6370c31 0x16ca2edc21b073a 0xbfc19245b38b36)) (q (w 0x1aea42dc33f067a 0x162c000485d81ba 0x1674406458b8b1a 0x16762d581588b1b) (w 0xe6a406c4070a85 0x1cd242fc06909da 0x1d1a430c72f0696 0x1772431c74d0696)))) (q (q (q (w 0x166c2fe45dd8b36 0x219610082408bfb 0x17ca433c0e30559 0xd343c4459b8b36) (w 0x213c11945f386a6 0x17862f08232909f 0xed2434c0690735 0xbc4120461d8c3a)) (q (w 0x21b60b9847290d7 0x16aa437c05302b1 0x18522f5c5eb0cd6 0x1f6c2ea46158fb6) (w 0x43418c87ea8cd7 0x185e32a86168fd7 0x38c42e48718b5e 0x21ce08682bc90bb))) (q (q (w 0x243ac7ff0b55 0x21ca2c2c5870b0a 0x19542ec45878632 0x219a43bc5af0bb3) (w 0x19742d64879837a 0x21ee08786d88b5b 0x86243ec5eb0559 0x30a43fc1cb09da)) (q (w 0x16dc2d540918122 0x21c40ab45b782fe 0x2fe03980be90e3 0x17d4440c6730ba5) (w 0x220e22d85688beb 0x21aa442c277015d 0x11a42b4486b85f2 0x22263fd82aa910f)))))) (q (q (q (q (q (w 0x222e2a583db0a89 0x10f2446c2770161 0x1af2447c3710932 0x5ac30f489181ba) (w 0x8dc195489382d2 0xc0a2432b846a 0x189c1cf4145800a 0x18f6336863c8c4f)) (q (w 0x110a336c49f0885 0x4ec22448958936 0x22661a584bc912f 0x1a1244dc13b0efd) (w 0x1cc244ec06900c6 0x90244fc553084e 0x902179c2f305fe 0xa6c19f42ff8536))) (q (q (w 0x13c02882c49143 0x185630a839a9147 0x229629885330c3d 0x201a453c4210765) (w 0x13d42b448a988ca 0x22b613a820e9157 0x22b2457c04302c1 0x112416282c31146)) (q (w 0xbac15748ad826e 0xbca458c0e7055f 0x22ce19e833f0642 0xa4c12082f310a9) (w 0x21aa42ac8b30536 0xbe445048b58526 0x123420b84b49143 0x15cc31e84ba916f)))) (q (q (q (w 0x1e3a0e3c51d038e 0x5ac0bf48b98a0e 0x22f6280874c9177 0xce419f829b0649) (w 0x192e32a864a917f 0x12ca460c4110965 0xbb40e348c38942 0x104424f84b2838f)) (q (w 0x106c24784b4918b 0x232624084ae918f 0x220432248cb8936 0x213603c884c8c8b) (w 0x59c04e809f109d 0x6b40cc819d02d2 0x22062f788b0813b 0x22c622484cf0589))) (q (q (w 0x40c16248cd826e 0x195431f48cf83d2 0x584011815e8c7f 0x234e23488aa91a3) (w 0xc9246ac2710679 0x235e19c833f0532 0xcfc18e832105fd 0xc7412042ff8672)) (q (w 0x236e0b882d691b3 0x237601180250565 0x1e2a46fc1710311 0x1e8a470c4ef09ca) (w 0x9cc41048e38afa 0x239602284d69043 0x12d2473c32d0669 0xf9c04d43db87b6))))) (q (q (q (q (w 0x164e2c9800091d3 0x5fc0c1808b1125 0x126c222408b835a 0xcf413e854891d7) (w 0xbb404548ed8526 0x664050809f1126 0x6b42dc85bd033a 0x27e033839e8117)) (q (w 0xb02050c57d0eb1 0xb120ccc32111aa 0xc84435419d8416 0x152a176c33f067a) (w 0xc0a345b98822 0x9c415f4147800a 0x16f61b884ca84e3 0xec2477c4250185))) (q (q (w 0xcf2478c42109ee 0x197432448f3864a 0xbd40cc82408c93 0xbd4120465d8602) (w 0x8ec18448f58602 0x9c419e48f7846a 0xd141d542718642 0x170630485c091f3)) (q (w 0x23c247dc12f02bd 0x22d417f4385870a 0xd2c3de42ed85da 0x96c0f248b58f26) (w 0x12444648f18052 0x1260248884911b 0xe3a29dc5170a75 0xd0c1c6438f8686)))) (q (q (q (w 0xe2e1a1838a871b 0xd921b4c34106d1 0xd041b343658682 0x1fc622887f086cf) (w 0x20d2296c5150a59 0x144428f48358a2e 0x7e60df81f88a3f 0x7ea0fec1bf03f9)) (q (w 0x6f40e941fb837e 0x14d6289853483a7 0x75a0eac1bd03a9 0x137c2de41d7837a) (w 0x2216087888e8b7b 0x229241dc3411075 0x6f43f7488f8a26 0x16462c880008fdf))) (q (q (w 0x22c4c5890001 0x177c11940018b1e 0x8ce2f182328b1f 0xed2167c5ff059d) (w 0x18841da45df8c36 0xb3e33982ce876b 0x16c22d0c6550b41 0x18dc2df45b18c6e)) (q (w 0x168e30485a28b7f 0x163a2e5c6650b95 0x19942ef458f8cca 0x162633385888bbf) (w 0x173a2e3c6570b8d 0x195c30645cf8cae 0x17fe32b86108bc7 0x8ca000c6530001))))))) (q (q (q (q (q (q (w 0x18d430742338ca6 0x183631a86248c13 0x170a2c8c6350b21 0x1df400745c38c0a) (w 0xefe1df800e8c0b 0x3a1a0c341001d 0x1dec007460f8df2 0xd0e1a1800e8c23)) (q (w 0x3a1dcc3b9001d 0x1c4c00743c5878a 0x18863bb800e8c37 0x3a312c771001d) (w 0x1d6c00746358ee6 0x194e3c0800e8c6f 0x3a32ac783001d 0x1d1400746578eea))) (q (q (w 0x199e3bc800e8ccb 0x3a339c69f001d 0x1a0c007469f8e5a 0x3e360800e8d07) (w 0xf22006c00d0791 0x2c1e44007800e 0xf260e582ac8017 0xaa2360c1cb097d)) (q (w 0x1bc1c246f98396 0x13bc2758788870b 0x140c1ae83b28e27 0x208c37c472d8842) (w 0x2c006877e8e8b 0xeca3adc7cb000e 0xd86281842106c2 0x1dc609981290efd)))) (q (q (q (w 0xae23b9c20509ad 0x207c15547758bfa 0x108428583b08eef 0x10bc1b9858a8ef3) (w 0xd2c3ca477b887a 0x13a43df477d8f7e 0x13a436f47818f2a 0x13a43a347838dca)) (q (w 0x13a43c2481f8e9a 0x16043ec48a58f32 0x104425645838b06 0x1cbc274873491fb) (w 0x1ef4274879291ff 0x240e44481869203 0x241609981290d3d 0xce4148829911b1))) (q (q (w 0xc8419e48d9867e 0x236447a8291120f 0x182e30583549213 0x19de21584290ced) (w 0x10d2485c0dd0869 0xaaa43ac15910ea 0x7cc427490d9046 0xa44120490f83da)) (q (w 0x41c2c542998532 0x244e0f884c89223 0x24560df81bd042d 0xae2242c4a50909) (w 0xc8c1614917820e 0x246e2ec865e9233 0x1bba48ec01f0869 0xae248fc7590646))))) (q (q (q (q (w 0x4343f449218fc6 0x169600085a48fd3 0x18da491c1f10995 0x2496003800b001a) (w 0x249e034834b073d 0x1952494c1ef0575 0x24ae3e980070016 0x24b60de84bb0e01)) (q (w 0xae2488c1111221 0x8cc301492f821a 0xd9a18dc2cb0636 0x226a015c3e10056) (w 0x193c28f43e18282 0xcea28fc5110bbe 0x163c2f34603864a 0x177c311428b8516))) (q (q (w 0x177e1c084428b1f 0x179e0a0813b0ca5 0x862311c267056d 0x1652327c1bf037a) (w 0x3aa44dc51b06a2 0xec26540eb8b4a 0x9a413284c88077 0xbf417d86d084d3)) (q (w 0xee01c803a8b4b 0x55c498c5b30cc5 0xf4c28f49338aca 0xf4e1e984b8926b) (w 0xe7249bc38109a1 0x1a40ac493980d2 0x6e00d82189277 0x1c006800b0c41)))) (q (q (q (w 0x73402e821c927b 0x16bc2ec821a927f 0x21dc10e45af83d2 0xa4c120487782b2) (w 0x250e09f82c69283 0x1652492c7691249 0x15924a2c3cd079e 0xa8c348465f8cbe)) (q (w 0x252628884b8928f 0x30a4a5c10d0575 0xd0a20ac0a5082a 0x824269494d801a) (w 0x2c32b494f8a72 0x25463d6800d000e 0x11224a9c321066d 0xe6a4aac3830282))) (q (q (w 0x19ac10c4957869e 0x8624acc1f1097a 0xa8c19a495b83e2 0x244c1f784ca92bb) (w 0xec24afc1f109c2 0x258e27b89618702 0x19324b2c4190eb5 0x16342e949678bfa)) (q (w 0xcc62eb83308b1b 0x6f4327866b0979 0x1f4c006892a8baf 0x19ae2d8814e8c9f) (w 0x2502495c5ad029d 0xdac22549418536 0xa8c34549698206 0xdf41c1894c92d7)))))) (q (q (q (q (q (w 0xd6e1ad83b2929b 0x135c26882790419 0xec401383aa84f3 0x25b61b483aa8767) (w 0xdea4b7c10d0dc5 0x146c25c46138c26 0x7dc15d49718692 0x17842c8891112e7)) (q (w 0xfac26349758bca 0xf5c3ad43ed87da 0x74e12681d292ef 0x30c06280210135) (w 0x128c20684b28043 0x25e61fc838e8137 0x25ee03c80f902c5 0x5840808009010d))) (q (q (w 0xbfa4bec8d102be 0x4dc0af465d8cba 0x26061a5839a92ff 0x127c4c1c0450719) (w 0x200a4c2c4470892 0x21a4c3c4550262 0x109420d800b000e 0x239602188e49313)) (q (w 0x111a4c5c5230a99 0x14a42ba498d826e 0x264609b8448931f 0x111c4c9c3f90719) (w 0x14042b449958892 0x1c54271871c932f 0x57c02081629333 0x146420385489337)))) (q (q (q (w 0x242e1a5890a933b 0x83a4cfc3710879 0x93428f49a1809a 0x4240898592849b) (w 0x268e30e83b50ef6 0x269621e862f098d 0x131a4d3c5c70c39 0x10842a649a9905a)) (q (w 0x127c20684ac9357 0x26be21084b2935b 0x6fc15b49b188a2 0xce416a88209367) (w 0x1f8c32c4821867e 0x143427e838c936b 0x26e606d8152936f 0x15924ddc469095d))) (q (q (w 0x114425649bd8cb2 0xd7c21c49bf8842 0x109425849c181fe 0xd8603c83609387) (w 0xaca04bc09702f1 0x39c15541799042 0x27161c082789043 0x1f6c4e3c65b0ac9)) (q (w 0x272e18185749393 0x27361c084210765 0x149c4b6c3b312d9 0x273e4d5842108a2) (w 0x190a4e8c4130965 0xfe422449d38b36 0x114c40149d5888e 0x275e185833c9007))))) (q (q (q (q (w 0x111a4ecc319125d 0x11224edc443009e 0x15a24eec161008a 0x115c22449df88a6) (w 0x13422449e1809a 0x279620d84b493c7 0xaaa4f3c06502ad 0x13bc2b249e985d6)) (q (w 0xf6e1ed857493d7 0x15924f6c2fd1015 0x101c25a49ef89d6 0x27ce24d847293e3) (w 0x15a2414c8290ac9 0xc3415c49f58a12 0x27e617282a893ef 0xe0413c89e109ad))) (q (q (w 0x115c403427989f6 0x27ee04980c693c3 0x84c28749fd883e 0x28061c6844293ff) (w 0x4cc501c06f02c1 0x281e0228990940b 0x58227dc4fb0ad1 0x96c0f04a098102)) (q (w 0x1d603a83ac84b7 0xeac1d983df06d1 0x1c00686349417 0x2022506c79f0016) (w 0x10dc1b44809851a 0xc5c30f4437805e 0x34339461f8626 0x283e35680070016)))) (q (q (q (w 0x2a4f9c47f13e5 0xae2206c40d082e 0x28463f18417822a 0x2b24dcc1ab1371) (w 0x12415f8047025e 0xb40118224808f 0x48c49481d4815b 0x17942f085910b8e)) (q (w 0x27e60de89f89427 0x54c50ac9310ac9 0x16f4317843c942f 0x2334456462f86e2) (w 0x206e0a0881a919b 0x155450cc57d0e0d 0x28760de88989437 0x1c2250dca1b0e15))) (q (q (w 0x197a50dca1b0ab6 0x15f4385465f8bb2 0x28864988158943f 0xdac1c084cb0e05) (w 0x287c3834a23837e 0x28965038160943f 0x139437d89c50e05 0x271626d86f109de)) (q (w 0xaea4dec7e31379 0x6fc513c565136a 0x2c006860e9453 0x6d40ac4a2b800e) (w 0x134c1fd838a945b 0x286c4fc86f2945f 0x1bf42a98a1e93f3 0x28c622f8568943f)))))))) (q (q (q (q (q (q (q (w 0x1174519c48b0969 0x7641174a358842 0x28de15d86f483b3 0x287a51cc5530df9) (w 0x155c3804a1f884e 0x28f6233880e9477 0xaa4185828310b1 0x17742cd89b3122a)) (q (w 0x286c37981bd0bfa 0x26ce2ac86fc922b 0x287e50f8709084e 0x12d251fc823138d) (w 0x117425a4a4187ea 0x277c37f4a438842 0x274c4fc4a45943e 0x136c28386fb143a))) (q (q (w 0x154438085530dfa 0x27e6522854f0e12 0x277a522c4ed1439 0x287c37f8a478a12) (w 0x13b403485d69493 0x1c0434a86fb0696 0x15a42a8845b08ae 0x29243788a1f0dfe)) (q (w 0x286c43c86f28baf 0x1a5422d88ac9497 0x166c48a86f51496 0x1c0437d8a450c86) (w 0x136c280850709ea 0x1bdc50f86ff0bae 0x28e452486f113f2 0x245603b81628baf)))) (q (q (q (w 0x1bd43078a29138a 0x40c09b81350256 0x1c1c50f86ff02be 0x6f415680d10bae) (w 0x28aa307ca1b0de6 0x13a450e46f58e0a 0x28da382c5d70e0e 0x6fc4008103026e)) (q (w 0x23e20dfca1f0dfe 0x1c0c26e84bd1446 0x1bfc0de8421037e 0x1bec2eb8707143e) (w 0x1f8c416863f0e0a 0x1c0430785e90bde 0x6fe2ac86fd0aae 0x6fa37ec12b1001))) (q (q (w 0x6fe50f86ff08aa 0x286c37988791365 0x290c14f89ce8e0b 0x1bec38186f10702) (w 0x24b427484dd09d6 0x272c2ab85190e02 0x1bfc2c086f70922 0x1c2c2eb8707143e)) (q (w 0x190c2cd87048de3 0x1bc60df86950de2 0x1bde293841b0a99 0x1bec381c451101d) (w 0x1bfc2ab870109d2 0x208c32d8565143e 0x1adc06d81bd055a 0x1bcc0df86950de2))))) (q (q (q (q (w 0x1c062eb87071436 0x203e50f88c50dfd 0x114437d84e91475 0x123423f86f5101e) (w 0x287c37f85650e02 0x36c15688230cb6 0x6fc34a86f10d6e 0x286c37985d70e0e)) (q (w 0x12341ed41bd837a 0x198c2cd860e837f 0x136c2eb87070aca 0x287c37f8455037a) (w 0xf6c382869487b7 0x136c2eb8707147e 0xc0c24941bd837a 0x6f60de870887b7))) (q (q (w 0x62c21c855d0055 0x6f42eb8a188057 0xb6419f41bd8e16 0x10de1ee84368baf) (w 0x1cb2307c4590df9 0x119c1c2469588ba 0x1ade26e84c8870b 0x26521b0c46706c1)) (q (w 0x11444d646f18012 0x1bd627689268de7 0x256237dc4111311 0x138448946fd89c2) (w 0x1bee21086fa8dff 0x2662380c0cb0891 0x181c350470591c2 0x27244284607913a)))) (q (q (q (w 0x1ddc2b2470789ba 0x32401d884e8e13 0xab415482670596 0x166c15b82bb042e) (w 0x6f40f885fd0bba 0x85c12382a884cf 0x7c42ee859b04ce 0x9b42c68216848f)) (q (w 0x1bfc0f884e104d2 0xec064859084cf 0xab425e82bb003a 0x174c41187db0fc6) (w 0x7c427081cb0baa 0x4c156401d837a 0xd52064c59b048e 0xe4c1e885910856))) (q (q (w 0x190c25e84bb002e 0x7410c80370192 0x138426585e50c12 0x144c0e5826703e2) (w 0xd5200ec1bd0dfe 0xf4430e85e30cee 0x10a43054247837a 0xf4412384310b0a)) (q (w 0x190c25e84bb0726 0x1bfc289895f0192 0x13842658219006e 0xab201bc1bd03e2) (w 0x124435f424783a2 0x9a63f182ba84cf 0x12f2136c2831339 0x11b21aac2ad13a6)))))) (q (q (q (q (q (w 0xe4e25784b10842 0x131a218c2cb056d 0x4540aa451386e2 0x18263dc893c8b1b) (w 0x182e09a812b0ca9 0x402385c4eb0e4d 0xaea396c0090006 0x75a407c5bd12ce)) (q (w 0x3bc0af41d7848a 0x11840b142458256 0x21e62be864e909f 0x22763e5857d0fa5) (w 0x1a0a470c57d0ddd 0x1a2c0058007001a 0x23e652084ae8d07 0x244e20d848f0961))) (q (q (w 0x249e02680510889 0x24b602080450889 0xaf249ec3811129 0x1d24acc3190242) (w 0x104c003407586be 0x6f404e495f883a 0x224e0de8892813b 0x223a045c1bd0115)) (q (w 0x6f4487488f837a 0x16160de8584921f 0x1622000c1bd0001 0x6f433b4589837a) (w 0x164e0de85928cef 0x16422c5c1bd0b15 0x6f42f24591837a 0x17860de85e08bcb)))) (q (q (q (w 0x1dea119c1bd0465 0x6f4145477b837a 0x3ae0de80ea8517 0x244218dc1bd0635) (w 0x6f44ba4911837a 0x26260de89a292eb 0x284a30fc1bd0c3d 0x101c2a641bd837a)) (q (w 0x16442e881fa9333 0x1e9c0e58718933b 0x26ce29d85469347 0x151e12e82530a8d) (w 0xcfa4e2c5930769 0x9411349c985e6 0x6ac3f549cf845a 0x1b0c3ca878513f3))) (q (q (w 0x284e3a3872f0dbe 0x1ad60d781b50d69 0x38c50cc0db0d89 0x12d250ec7091437) (w 0x185425c4a1f88aa 0xa6404780bc8c2b 0xe2426b408f80e6 0xb8c41040bd840e)) (q (w 0x28a61a389c49447 0xd7c21c80230759 0x28de2a887b89457 0x114c51cc4270f59) (w 0x28ec2a9879e9477 0x19c4b54a3b9156 0x13a414185dd043a 0x198c2b24a418396))))) (q (q (q (q (w 0x1c82520c4e91482 0x1f2c5208a45853e 0x24dc51c4a419476 0xab227fc51709fe) (w 0x159449bc6630b36 0x13fc39081cb1473 0x13ac52244ff8f96 0x292e2be87ce9493)) (q (w 0x2640c24a4d8fa6 0x57c302807d019e 0x1b34426899b02c6 0x34407180e70d5a) (w 0x13fa067c3bd0472 0x33c51d87cb1492 0x33e1998a410f1e 0x145428b84210a85))) (q (q (w 0x33c3dc84f309ff 0x7a41b585da89e7 0x19c28b84d309a2 0x150c390840709de) (w 0xa0c34184f1053e 0xf1c1e183bd0a2e 0x1e3c51d87cb0a2a 0xa8c06787b909e6)) (q (w 0x13ce2778a44819f 0x22722edc9bd030d 0x1e7c2ac87cf1476 0xe8c26840cf819e) (w 0x136c279878f0a86 0x1ee21d1c5150a2e 0x85c0e081cb0982 0x134c26881e90742)))) (q (q (q (w 0x198c2ee85150a2e 0x1f2c39084f70aca 0x33c1d18283053e 0x134a1d0ca3b0f96) (w 0x72c0f487b909e2 0x198c2ee821d0436 0x872426c5170aca 0x19c426489d8396)) (q (w 0xa7c39082a30d06 0x33c1d183a10f1e 0xf1c1e183bd0506 0x1342067ca3b0f96) (w 0xe8628b84d300a2 0x29321d1c9bd056d 0x1cec426c7cb0ab6 0x83610f820c9483))) (q (q (w 0x33e51d80cf1481 0x1584520c4270f3d 0x4c409b832c9493 0x3e40ae8a4912a2) (w 0xef411f823d11ba 0x29020aec3c70786 0x11a44264a4981fa 0x58c11081e4949f)) (q (w 0x57411c8a490566 0x7962af8333149e 0x8e62b2891b0435 0x1d4c390870503e2) (w 0x14c503806f00da 0x914302813502c2 0x15543e581e512a2 0xef4141815d149e))))))) (q (q (q (q (q (q (w 0x1f0419983c70786 0x7c41d1415d819e 0x72c30441e589ca 0x1f3c2ee8557043a) (w 0x14c4f5857d0cc6 0x4cc3e9878f02c2 0x13940f28753140a 0xc2c1e383c3077a)) (q (w 0x33c3e08283148a 0xb120f2c15d0e76 0x32c0b14a498252 0x86c02980cb82c2) (w 0x7c415b85f90bb2 0x83c2728a490ea6 0x794302829f0e42 0x1f04185823d0506))) (q (q (w 0x17d410d41e5819e 0x1c840f882b70beb 0x136c14180530446 0x7c42fa82b89493) (w 0x1814096832c8beb 0xad452481610196 0x1f04185823f047a 0x7943e58569019e)) (q (w 0x4a40998604847f 0x10c111820e8c0b 0x1d4c3028161058a 0x7943e58569047e) (w 0x29020f2c0cf047a 0x156452542238aa6 0x88c3e584270f3e 0x234409b87d30f5a)))) (q (q (q (w 0x27a43e7422383ca 0x3cc3dc86cd0aae 0x85c0b181cb01a2 0x7c414184db1492) (w 0x17e42ec85f71046 0x8fe46881030572 0x58c3dc802f0981 0x85c02981c10396)) (q (w 0x15a43e584e50bea 0xae42fc85d9047e 0x1d4c14f872103e2 0x79446881030446) (w 0x1f0418585150506 0xbe0ae873b019e 0xada0aec5571495 0x12ac2ba41e583e2))) (q (q (w 0x145c2be87cf0a86 0xbc19987d30a2a 0x8fe234802e8447 0x88e11f82230f95) (w 0x1f4c233815d0a1d 0x11a43e5415d8ac6 0xbc067829f02ba 0x72c49b402f8446)) (q (w 0xef42ab860902bb 0x21ca111c3c70786 0x18c4b5423f83e2 0x88c52244ab8436) (w 0x1cec07184dd0aca 0x155c2ad879f0c12 0xf1c0178a0f0ab2 0x33c3e083bd0786))))) (q (q (q (q (w 0x15b425d4223949a 0x175441187db0562 0x1e7c0e580e3043a 0x18c2aa85530e76) (w 0xa8c14f86830e42 0xf1c0178a0f0506 0x153c3e783bd0786 0x2912017c2230f96)) (q (w 0x33c3e0802f09c2 0xbe11187cb146e 0x40c067c0e302a9 0x1f2c2ab8a4c8447) (w 0x86a287c7b90aa2 0x93c00e456d83e2 0x208c0f282a90626 0x12ec2e9882d0fc6))) (q (q (w 0x13840e585d50fb6 0xb044d082c2803b 0x18162ad87ce8beb 0x155442648738afa) (w 0x25ae07d884e909b 0x17c44d0c5b11371 0xbc11e85f4946f 0x7410b4a418986)) (q (w 0x29043a981f1148b 0xa0c426873b0396 0x1f4c390850f09c2 0x213607d81628a1f) (w 0x1f02287c29f0a1d 0xb02520c50f09f6 0x1f02524c21b03d2 0xe2a526c50f09ea)))) (q (q (q (w 0x293426883a113be 0x143c3e083c30a2e 0xe842328a408743 0x7a41b584d48743) (w 0x19414e868a89ab 0x13cc49c839d0e42 0x1f02520c3a10f96 0x293628b850f09a2)) (q (w 0x198430c880d1481 0x13cc28b85150aca 0xdac1d087cb0f1e 0xf1c50784ff149a) (w 0x1c82406c3bd0786 0xa0c0f4821f0956 0x198c2ee84d909b6 0x145c28787c10aca))) (q (q (w 0xe843e5880d09b6 0xef41e183c7141e 0x10bc0da80ea843f 0x1eb408a858d02ae) (w 0x7bc0e5879f089a 0x217c10d821d0696 0x1c843048065127e 0xa8c14f84f10d06)) (q (w 0xf1c1e183bd0506 0x1e3c26d850f0f82 0x16cc10f836b074a 0x198430c86630bba) (w 0x203426d87530aca 0xf1c50783a10f96 0x292a075c3bd0786 0x158439d421f8912)))))) (q (q (q (q (q (w 0x8741a581cb0f3e 0x1c84304806510be 0xa8c14f84f10d06 0x198c2ee82830f1e) (w 0x1f042b286610c32 0x1f2c40684db0a1e 0xf0c1e38a0f0742 0x1f041b584f7077a)) (q (w 0x161a1d2c80d0a1e 0x128426c86e903d2 0x87c25a44ab8a2e 0x15043e984270f3e) (w 0x83210fc3a10f96 0x254425584d9124e 0x17f411e83a5043e 0x1f4c3a985650cc6))) (q (q (w 0x136c28b850f0f82 0x283c1d087cb101a 0x3ac1de83c3078e 0x13dc3038a4881d7) (w 0xbc14187210546 0x203426d850f0f82 0x159448d829f01d6 0xe843e5880d09b6)) (q (w 0x13cc27f878e805f 0x1f2a075c56509b6 0x143c3e080eb11a6 0x19c44e40eb805e) (w 0x13dc278878f0c12 0xf1c1e183bd09b6 0x86c26a839c841b 0x101c3c784f300ce)))) (q (q (q (w 0x1cec106854309fe 0xa7c34187210c0a 0x234c3e5857d0546 0xef428b82830fa6) (w 0x1f0428a83c70786 0x198c2ee802f0a1e 0xbe07586610c32 0x12ba075c0f102bd)) (q (w 0x134457420d892a 0x1da42c087d2809b 0x122c258421f805e 0x198c2fe8416847b) (w 0xa9e15384348743 0xe96125824f0975 0x13840f881cb1489 0xf0e4ed8a00877b))) (q (q (w 0x8721e3c34b10a1 0x1444f144ab80d2 0x13ce2c0876889ab 0x153c3e7857f0fa5) (w 0xbc3b4821f0f96 0x145428b8544805f 0x26443d6421f805e 0xdac1b887530d5a)) (q (w 0x18641cc86fd0dea 0x72c345864100ce 0x1c84203842510a2 0x22e428485490696) (w 0x136c01785150a2e 0x1cec51d87c1043e 0x154c3cf85550ace 0x14043dc44ff843e))))) (q (q (q (q (w 0x243227fc21f09fe 0x3dc0af450f81c6 0x145e09884468a2b 0x1782025c04b0719) (w 0xb6415545419222 0x12f40e984b88acf 0x163e2c7840a83a7 0x18160e683530979)) (q (w 0x19062f081ef0b15 0x1a2e08481130b25 0xaea356c2d90ae9 0xcf2374c115006a) (w 0x21cc3e547218646 0x9c21c475389fe 0x13fc27987ca8ed3 0xb64073870889e7))) (q (q (w 0xbc422833f0d9a 0x13fc3e587530e76 0x272a017c5590f3e 0xbc52546cd8922) (w 0xbe27f87cb09e6 0x1522279c0810ef1 0xbc3e944ff884a 0xbc26d821e805f)) (q (w 0x87e28281e6805f 0x3260e580c90431 0x86410e826503f9 0x1204247892484cb) (w 0x1d4e02b81548e77 0xacc47881790309 0x5e601784b705f6 0x1db20c2c57d0e4d)))) (q (q (q (w 0x75c10c42b38afa 0x1d020ebc1f10ada 0x8cc30047798afa 0x16043a0423385de) (w 0x18063bc873e85df 0x1de627b84210755 0x9023c7c20b09ad 0xbc161831d0642)) (q (w 0x6e009801a8f3f 0xaca3d6c5cd04c9 0xa142f042b38b02 0x1ee62be87cc850b) (w 0x119c21085030755 0x1f2e2ab86a68f83 0x1f3e0e581c30fdd 0x57a3e9c57d0e7d))) (q (q (w 0xa12402c6b3100a 0x18342054285850e 0x1b4c42a87588817 0x119c4d7460d805e) (w 0x217e2488a3c901b 0x1322014c02904b5 0x7c4266425b921e 0x21ce0998652899b)) (q (w 0x20ea120c02f0481 0xbc192483b805e 0x216e017885a864b 0xbca435c02f10d5) (w 0xbc12b42f3805e 0x22be01788b284af 0xbb2459c02f117d 0xbc17f42ed805e))))))))) (q (q (q (q (q (q (q (q (w 0x22e601788d685ff 0x23d245fc02f11e5 0xbc00348d7805e 0x236601788d8800f) (w 0x2a14cc02f0531 0xbc006400b805e 0x1bee01786fa801b 0x1972478c02f1281)) (q (w 0xbc42a465d805e 0x23ce017894c90ab 0x202247ac02f1211 0xbc2064809805e) (w 0x2426017895e881b 0x2722301c02f0c05 0xbc047491b805e 0xbe0178864811f))) (q (q (w 0xafa432c0070d3d 0x343324927827a 0x34329493f800e 0x3400586669283) (w 0xa7c390494d800e 0xa7c45088be8e43 0x20428588a692a3 0x2196005886492bf)) (q (w 0x3430d49c9801a 0xc7440449cb800e 0x241a4f1c33f0672 0x278c17a88d71012) (w 0x1c0058940920f 0xb6c17085e49283 0xb8623384f285b7 0x1a62279c46712bd)))) (q (q (q (w 0x257e42e869301ce 0x26aa507c0e30d4d 0x43c4dc4a3b8a16 0x43c0d58a169373) (w 0x291616c88b29483 0x1c006800b001d 0x2246448869a9493 0x292e210850b0a95)) (q (w 0x272a439c8730ead 0x2c49f49cb8016 0x293618e8240927f 0x7ea4a9c33712a6) (w 0xa541924a4f84d6 0x22fa528c339067e 0x294418082f51012 0x29361908a4c9013))) (q (q (w 0x87e112821f0459 0x28a2112c4671409 0x3842c94a05869a 0x128c4e440d581aa) (w 0x10442584a29893a 0x294e14f885a94a3 0x75252ac8550da1 0x4e43bf4a578496)) (q (w 0x22a43974a59827a 0x13f451784d694b7 0x1b3c06e86ae945f 0x297e23287fc94bb) (w 0x298636980dd0d65 0x1dfa504c46b1411 0x134a531c127025a 0x12043ad4a658a72))))) (q (q (q (q (w 0x29a621284b494cf 0x2942535c4a30eb5 0x11a44fa4a6d8946 0x29c6036865494df) (w 0x29ce03b806d0ca5 0x29d645f8259067d 0x94c517800303cd 0x3253bc22b045a)) (q (w 0x8aa53cc481091e 0x5cc3ad422b8a12 0x29f62bf876a94f7 0x1dac53fc57f0fad) (w 0xb84210883a9503 0x123c53342e189e6 0x148c1ac84c094cf 0x120453c88649507))) (q (q (w 0x29e6032839c90cb 0x2a16120802f14c9 0x2a1e23f848d1391 0x28ba544c05902a9) (w 0x49c32a4a2f840a 0x15fc3ea4127825a 0x2a2e20d875a825b 0x12d425788f9093a)) (q (w 0xca619482c6951b 0x1d72547c4190a99 0x15fc3694a918afe 0x2a564118a229527) (w 0x29da54bc4fd0ad1 0x13f41028a2f11ca 0x221c34d4a778aa2 0x266628c89989533)))) (q (q (q (w 0x1efa54dc9cf03cd 0xbcc3684a9d8aa2 0xde41bb89c4953f 0xde654a85f686ef) (w 0x1d6a4e2ca7b034d 0x136253dc47f091a 0x155c3dd44d98716 0x21661858858952b)) (q (w 0x254a119c24b0465 0x67a4a9c29f0a52 0x11a4259416d82da 0x2a8607386d2833f) (w 0xda235c46b100d 0x17a41a98aa3905a 0x72c00e82ad06aa 0x1f3e0e487ce954b))) (q (q (w 0x2a9e27a85010f69 0x2a8a554c8a90e8d 0x12ec32186390bba 0x21242fa4aa38396) (w 0x17ac0aa48498582 0x2ab629b854a9557 0xcec46dc8db11e1 0x2ac632e8754955f)) (q (w 0x1efa037c06f0efd 0x181401b470b8e16 0x17e43ed85d90c96 0x1baa559c1cb0bee) (w 0x2c3124ab58646 0x1f1a55bc00d000e 0x295c3f04ab989ba 0x14e45254a5790ce)))))) (q (q (q (q (q (w 0x2af62f582b09577 0x2ab255fc55711fd 0x14dc327440f881e 0x13d427b8790955b) (w 0x1be03c806e9583 0x1e52561c17508e5 0x2acc0f24ac59152 0x2b2627084ba958f)) (q (w 0x21da552c4e11549 0xb6a43bc0630372 0x15c0ab42db8b22 0x2b2e23484b480af) (w 0xca2183c2d1060d 0x70c15443298412 0x16e02d821a959b 0x2a4053827f09b1))) (q (q (w 0x2a6228893c814f 0x2a0a26cc44f1319 0x1384428493d8a06 0x15b6272856c90a3) (w 0xb821e3c4ed078d 0x9dc05342e188ce 0x9de06d8a40814f 0xda520c4e11545)) (q (w 0x137c28940378396 0x2a8e2708ab29507 0x5622c6c0690b19 0xda559c1b900ca) (w 0x1a12567c82d0bb2 0x12745354ad18826 0x2b4e4b384ca94d7 0xab256ac1b702a5)))) (q (q (q (w 0x10dc1d64ad78392 0x37435c443782c6 0x104c2584ad98d2e 0x1cd407386c895b7) (w 0x2b7e53584b095bb 0x1c6a570c7130e29 0x1c4e3898ae109d2 0x2b8639384e50f8d)) (q (w 0x2b8e27484ef0e35 0x1e2a55ccab90f7d 0x1ed2572c4e909ba 0x2b96572878909c6) (w 0xf22573c00d0db9 0xb421c4ae99046 0xa6614c80c295d7 0x29625180a50351))) (q (q (w 0x2bb623f848d1419 0x1dca577c3f50189 0x1dce27e8a2f009e 0x89c4e7825d03cd) (w 0x9ce1398240939f 0x28be24484910d89 0x2bc6506849d0725 0x2bce16e82e70bc9)) (q (w 0xc5c57ac42f1339 0xc5e08a8a1104d2 0x1eb257bc03d0879 0x44c02b47ad8b12) (w 0x72c0e181bc80af 0x9a457b8316837b 0x22fa18bc62d022a 0x2bde18082f511e2))))) (q (q (q (q (w 0x1dea43dc11510f5 0x24a208fc58b023e 0x3942c849298246 0x212c1584af981ae) (w 0x2bee0b98a0c9097 0x622579caf915e5 0x1b1453683db15f6 0x1e740688af3145e)) (q (w 0x14a45264a2f85b2 0x91a536c3370a9a 0x39401b424781ca 0x208c2ec864b0792) (w 0xaaa57cc5f70bf2 0x289a57dc1530bd6 0x1f72513c4e503e2 0xaaa3eec65906e2))) (q (q (w 0x7a44e74afd81a2 0x151429089ce95ff 0x17ea017c4f9005e 0x268609084171342) (w 0xc640908631030d 0x15943ba86628c63 0x1a3403287908eeb 0x8d411b832c9603)) (q (w 0x268618c89a09607 0x17742cd801b0791 0x72c5208ac90c86 0x21fa520c1f109c2) (w 0x562322c5bd0c8a 0x21c41ce4abd957a 0x2b4e56982ba90e3 0x22ca4e9c9d30561)))) (q (q (q (w 0xffc2a44af795ee 0x2c1e0f885bc960b 0x484584c3190ee9 0x7341a784bc9617) (w 0x10f446785bc961b 0x16f61b8862d105a 0x279a467c577082d 0x126431849e7836a)) (q (w 0xdc408a8ad28c63 0x222420b4ad383e2 0x21f643e858c9113 0x28ba587c53b0a91) (w 0x1fb415682a91252 0x2c2c37084270396 0x166c2fe84270e2e 0x1d22494c5650cc6))) (q (q (w 0x205c4948a2f8cba 0x1e643c284e90f4a 0x2c462ac84270f42 0x2c4e3af85810f49) (w 0x156421387a11622 0x202640486e09623 0x1e942c0875f1616 0x2c5627484270ab2)) (q (w 0x1d7a58bc41b1419 0x1d243d285810cba 0x2c442138559162a 0x15643cc87850f42) (w 0x2b4a588c54f084e 0x155c5884ad389ce 0x17740f880c89623 0x13ac49487a48193))))))) (q (q (q (q (q (q (w 0x156421387170f32 0x109c2dd8427102e 0x155c2ac8427145e 0x24a621385591626) (w 0x2c4449488a90f41 0x1ada494c4270ab2 0x159432c882d15fe 0x1374285829f054a)) (q (w 0x2c2c3a446b78f32 0xbf44a88a6d0dc2 0x1e6426e86b70e62 0x14bc28589ab0842) (w 0x16043af829f1496 0x156458889290f4a 0x246c36246b7884e 0x1d2457886e11342))) (q (q (w 0x1cc457688d712a6 0x1e6c2ad840f0a72 0x1bdc17086a30d6e 0xa7c28589ab1496) (w 0x158c3d285810ebe 0x2c4421385590876 0x297c3d046b79252 0x2c442ac84270d6e)) (q (w 0x8235bc5571252 0x47a494c0c304be 0x1a2a08cc77b0232 0x34c2c9405d80ba) (w 0x131421e411f81be 0x1e52134c62d04d2 0x21a2262c7c709c6 0x4544fb468b86e2)))) (q (q (q (w 0x206640c86b290d3 0x147a4a8c0db142d 0x3c453843cf879e 0x254e46881610a3f) (w 0x55a4abc05f12ad 0xb5a4d0c10f0356 0x82c49342d7863a 0x13b41a58354924f)) (q (w 0x343084a4b8396 0x1eda308c00b000e 0x11342214a5f9496 0x160432e876694db) (w 0x29c63a887b98f72 0x112426a83f9136d 0x4dc2b488cd088e 0x26de09b82c508b6))) (q (q (w 0x1d444db8a710f91 0x140452f8738936f 0x1e743c6871f12be 0x27d442a85690aaa) (w 0x1d9c22985531152 0x1d9e2a787cd0afe 0x1f22510ca210ac9 0x25223b3c7670f72)) (q (w 0x14dc26847b98696 0x11fc246861094bf 0x1f444db87668c23 0x159a3a8c7510f56) (w 0x14ec2a347679046 0x106611a83b70832 0x2322a3c1eb0c81 0x228c1c5464187aa))))) (q (q (q (q (w 0x135c16285370882 0x244415d444189a6 0x1eae06980df0a8e 0x11ec15585ed0ae5) (w 0x23c22f6c2eb01ce 0x228445988bf05e2 0x228e13a88d49143 0x285a46ac47f095d)) (q (w 0x153c3d749b7821a 0x1d541bc89f6942f 0x27de35b879686f3 0x25a41ce4a718ab2) (w 0x19842d9861902ae 0x1e1403285650cc6 0x158c20384210726 0x1a8c34381af08fe))) (q (q (w 0x1b844e1847f0962 0x12141c9496988fe 0xe4e23f856312d2 0x1144242c5571149) (w 0x23541c986b70f2e 0x155c3d343938ab2 0x25a62ac8796914b 0x194578c9c30d0d)) (q (w 0x156c39880db1442 0x2bc257fc4850f0a 0x1a8c3628aff036a 0xe4c5388451089a) (w 0x27da1c9c8d508fe 0x23541c9846108aa 0x29c60da8a208727 0x19ee0dc81b10cf5)))) (q (q (q (w 0x19ec36d81af0d01 0x14602882c68cf7 0x16ea180c301131d 0x1e12340c7af084e) (w 0x22924c7c68700ca 0x197c10c48a589d6 0x18c27582c503d2 0x1c5c0e586a30d0e)) (q (w 0xdf4221465f8f32 0x21544a886c495e3 0x40c09f86e1035e 0x1c5c3cc84eb0cbe) (w 0x205c3cb86a30d0e 0x23d435b85590b76 0x12e232fc9070aae 0x156c39948178696))) (q (q (w 0x15924a8c42701c6 0x1c642d88661114a 0x23d434448a5884e 0x22940ac806311eb) (w 0x241c38c854f0f5e 0x197c21386a512a2 0x1b1c0da88f4914b 0x197c21386a50d9a)) (q (w 0x14843d348a5914a 0x23d257fc4eb11eb 0x241c38c865b15d2 0x1a944a8855b0e66) (w 0x159432f8427114a 0x109c483871915fe 0x109c50b88a50cbe 0x1144578465f8cbe)))))) (q (q (q (q (q (w 0x114425a48a5893e 0x241e414890a91eb 0x25341a088f30ef1 0x1144005800d000e) (w 0x285e22888b692a3 0x1c643d784eb0f4d 0x404043816295d3 0x2bc4462800695e3)) (q (w 0x11544be81350256 0x25f623f8491091a 0x182c31080e71549 0x199434f800f0cce) (w 0x182e09581350c36 0x126c47c8b17143d 0x2b7230dc455095e 0x39c35c86f90aae))) (q (q (w 0x2b7616c83030556 0x148404f834b0c11 0x6fc55b89cb0d06 0x166c30c8add0aea) (w 0x23e42b286630cc2 0x155c38941bf880e 0x287c2a78a8b037e 0x1154257849b11f2)) (q (w 0x106c4e441bf8c36 0x23e424d81bf0a43 0x11544be8a1f095e 0x287c4e4841d0d07) (w 0x1154257849b11f2 0x25f453481be92fb 0x110a0dfc43308aa 0x2424005800d0686)))) (q (q (q (w 0x123422a84130952 0xb743f7441388fe 0xae415581ef022e 0x7240e581c3056e) (w 0x198c49b85fd0b36 0x13bc07383190aca 0x24fc524864f0dba 0x2c00680071396)) (q (w 0x127c53d8611156e 0x115432e84b31186 0x11fc248848d0a9e 0x10cc20986828fdf) (w 0x127c5434413837e 0x6fc20984b30fde 0x274434141bf88aa 0x11542448aed093e))) (q (q (w 0x156430d4413837e 0x27420dfc1bf0826 0x156c0df4413893e 0xe34475800c837f) (w 0xbc396810102b6 0x27b422a8559043e 0x2114451823b046a 0x6fc146833d04fa)) (q (w 0x56e20d8a1e805f 0x2432017c02f091a 0x18d42fb823b81ce 0x3c34f85590572) (w 0x266c081812b0cca 0x115432e802f02be 0xcfc16c884513da 0x6fc146833d0616))))) (q (q (q (q (w 0x3c0568914801f 0x6fc22a828d1146 0xbe24d88d4801f 0x6fc00788d71015) (w 0xada007c455118a 0x1b744e48af90632 0x12842ad860903e2 0x1f044a88a491396)) (q (w 0x193c42f82e1101a 0x2c49f88f30682 0x22dc4528007001a 0x197422a802f001e) (w 0x2b625089b0801f 0x110c22484a10285 0xbc479800f0cba 0x140c1b4414388a2))) (q (q (w 0x122449683ad0762 0x103400589ad093e 0x114401788f30286 0x50e0068007142e) (w 0x2b320dfc2eb0fe5 0x160432a440d85d2 0x1a0e21387488c37 0x12741c946dd8e96)) (q (w 0x1fbe2a787a28f83 0xa2403383310439 0x1fce2bf87a28663 0x217e3d288458a9e) (w 0x243c2988893059d 0x132c263897103da 0x17a42f7882d0c7e 0x293412182eb0df2)))) (q (q (q (w 0x23dc2fa842f0616 0x140438b82ff0f32 0x221c53786c509b6 0x18d4008879d10aa) (w 0xdc43af81290266 0x1e6c42f88a90f0a 0x1554398856b11a6 0x4bc37081370f2e)) (q (w 0x83a167c7ef0f4a 0xb0c1628275009a 0xb3c13ac46914de 0x17a437c42cf91a6) (w 0x1fbe17983388997 0x1fca42fc55514ed 0x212c43f47f38d6e 0x1b140f480db05d6))) (q (q (w 0x13d442a88ab0882 0x1cc40e587f30ebe 0xe442a785550f46 0xb3c35180690f4a) (w 0x14bc13644418f32 0x2a0c10e89391592 0x20b42ec86170c7e 0xbac15885e90bde)) (q (w 0x13b403481cb01b6 0x1554398426d86e2 0x1e64362826d0fe7 0x1e8c220879b0d46) (w 0x2154167843b0cbe 0x14c421683b484db 0x10bc54183490b26 0x1f6c4168851161a)))))))) (q (q (q (q (q (q (q (w 0xd2627685d50ba6 0x1be416dc42f05b5 0x2b241a786430b36 0x72c1b884ed0c2a) (w 0x1a432281ed03e6 0x132c58682da8b27 0x2a0c323882d0fb6 0x164c28c85490a5e)) (q (w 0xa0c1448687084a 0x7cc0f68349043a 0x1a43ce81cb0c8a 0x9b43af87f309da) (w 0x1a8c3cc84410f36 0x8aa0f6c7a5059e 0x7ce3cd862f03d2 0x1a1c4c781b902ad))) (q (q (w 0x6e614f82a10ebe 0x1e8c390857f0ebd 0x10ec0a2821d8a9e 0x1424116422b859e) (w 0x12640f981e7052e 0x80c09e80410dc2 0x1e943cc822b0c6a 0x40c2aa81ed0e2e)) (q (w 0x1c5c21d839110be 0x874370413d83da 0x7a4317849903e7 0x7ca10ec79b058a) (w 0x4f441c821d021e 0x1e9416786a30f32 0x1d7a09ec1ed0e2e 0x4e609c8919108a)))) (q (q (q (w 0x16a40dc89cf0a89 0x16f428481e90a5e 0x43c24c862f134a 0xe441b881390dc2) (w 0x1e9416786a30f32 0x4f42aa81ed0e2e 0x4f621d885e8273 0x4f43cd84df0271)) (q (w 0x1e641c881ed0e2e 0xedc1eb89b28273 0x6e635b8732827b 0x11220f6c967160d) (w 0x113c09b84d91326 0xfb41b7839683e7 0x8ae2728564843b 0x292a136c3f30719))) (q (q (w 0x2b3c2f742db81c6 0x122c21c43498bd2 0x113e1ec84ae8883 0x126c265c47d095d) (w 0x164e41384b889b3 0x16f616c843508ea 0x174e22a81311055 0x110230ac069019d)) (q (w 0x126c4ed444188c2 0x191e35b87d48c5f 0x197e07780f90cad 0x1c8609481330cad) (w 0x1fce039806b0cad 0x1e92413c7db1131 0x21163eb882b8aa6 0xaea42fc38714bd))))) (q (q (q (q (w 0xc4575487f83e2 0x224e25284468063 0x49c0b0851f02bd 0x3ec01281628a3f) (w 0x964473451f8a3e 0xaa244cc235046e 0x43451b48a38b36 0x256a46ac0db055a)) (q (w 0x7943e348e780d2 0x19b61c3866c91d7 0xc4243847d000d 0x24260348a208063) (w 0x1d02487c49b088d 0x121c4f249198ac2 0x256c26c864e92b7 0x25f63d28967918a))) (q (q (w 0x24ca4c9c5830edd 0x25f24d6c0590222 0x57a4bec7a5089a 0x15843d2495392a6) (w 0xabe06d82ae9363 0x293441e855d03c5 0x239404141e384b2 0x25743858695004a)) (q (w 0x247c3ca84db15c2 0x196c4dc89eb0aca 0xabc2f888230b62 0x52435b87d90382) (w 0x247a34ac727056a 0x16cc19d8155021e 0x27ac0f0866304a6 0x1e54068802d00d2)))) (q (q (q (w 0x1b4c2458a350316 0xad439380290d2a 0x1ecc0f189e30e82 0x25f442287a50ac2) (w 0x103c22e80308053 0x97451d4031853e 0x2ae414f803103ce 0x262018c4db0f02)) (q (w 0x14e42a5888b084a 0x62c0c482d50482 0xcec185883f01a2 0xb6417586d30916) (w 0x1b4c53282f28133 0x2bd20c4c1e901b6 0x6240aa86e900be 0xaec185826b0676))) (q (q (w 0x17c43f185b1082e 0x138c04c82a90bd2 0x1adc3ec8795098a 0x1bba04cc4db022a) (w 0x28d436988bf11aa 0x84c0e0829f0132 0x1d0401881db03be 0x24cc0c9843c8063)) (q (w 0x25d44ce86e9007a 0x37c17482df0636 0xab4154826b01a6 0x166c31684170576) (w 0x159433186590bfa 0x84c4d887410062 0x1adc3ec81c10fa2 0x1ecc08a832f0f4a)))))) (q (q (q (q (q (w 0x2114014875912fa 0x37c16f85468063 0xab4154840d01a6 0xf62fe859b0576) (w 0x159404cc55d0e15 0x1d0401e866301a7 0x1adc3ec81c10fa2 0x1ecc2b08727022a)) (q (w 0x1e9401487590062 0x12aa014c84512fa 0xa44c9403189de 0x21144be87b30d6e) (w 0x34415888188053 0x160a01ec0290382 0x21144be87b30d6e 0xb601689148313))) (q (q (w 0x79a0c9c84112a5 0x8842b088990aba 0x64c15a851f109e 0x87a0f1c461005a) (w 0x118401681db053e 0x8861298898843f 0x13407e821f03cd 0x78c078865500da)) (q (w 0xb40c982b50442 0x1dbc3d284610a3e 0xb601486b30312 0xcb2026c9190f49) (w 0xcd40938841056a 0x8dc129825902be 0xa9423081e1046a 0x3f4012884e81fb)))) (q (q (q (w 0x26451f803c81fb 0x3f407b86d305d6 0x6243b7802d009a 0x1adc3ec80290d66) (w 0x1e94422897d0f66 0xbac3bb80d28053 0x34440c80f70da6 0x1e9435b87d90292)) (q (w 0xf62ae87be805b 0x1c9c04cc7a50df2 0x49e1e6835681fb 0x1adc3ec82eb0131) (w 0x118425a40998e4e 0x15741b341898916 0x10e40c483d70327 0x166c04c86d30916))) (q (q (w 0xe4427785650cc6 0x1e94230802d0e4e 0x198c2cd80fc805b 0x28d436982eb01a6) (w 0x1adc3ec802d0f2a 0xb63d289190f4a 0x118401689670f65 0x72c1aa402d8f4a)) (q (w 0x143c16c85928133 0xe043bc40d38fb6 0x21440f8882e81fb 0xd3c1a4418989c2) (w 0x11020c4c6f90312 0x153c54a41e381ee 0x87e2958a8e83cf 0x886479837d000d))))) (q (q (q (q (w 0x11bc1fa83d91391 0x104423e89c884a7 0x256c514819f095e 0x109c399425d88d2) (w 0x97612e8731130e 0x25a18dc501110d 0x2c204bc3bb091e 0x25c432427f84fe)) (q (w 0x204a04bc00501e6 0x19f2079c7410afe 0x2c42df80bf013a 0xaf40e388ed0bf6) (w 0xc6435d83e507c6 0x1ca404b89c903e2 0xc39c88ad093e 0x40c44384db0022))) (q (q (w 0x97436b846911a2 0x1cdc537870d0e56 0x1d0418d873511a6 0x125c409847501e6) (w 0x1cc2008c46f04a6 0x227c39940978aa6 0x23140088a00817f 0x11a400188d3017e)) (q (w 0x2fa008c8870a0e 0x27944e440f38936 0x109c399849f038f 0x25c234801101e6) (w 0x127c24d81c681e7 0x4407989ba84a7 0x25640f68a5a8023 0x26140b040f383e2)))) (q (q (q (w 0x13d4283860b03db 0x4415a846914de 0xc6c2b484870e62 0x11bc24f89c9091e) (w 0xcd644f873308d2 0x23344588a0903d9 0x15a419a8729026e 0x7b6234889f0e66)) (q (w 0x1ccc46980f30e6d 0x23e420d89c90936 0x1d0418d8735096a 0x97436b8a6f0e1a) (w 0x9d2079c46903da 0x1ca448281ed91a6 0x1a7a079c01101e6 0x11a422389db0256))) (q (q (w 0x4605f80f30022 0x71a079c27d0481 0x71e01788c5150e 0x272212ec4110a41) (w 0x21942574275891e 0x12ba19ac8c51226 0x11ec04b425384a6 0x9d204bc6bb1022)) (q (w 0x231419a82530936 0x9d618c87e884a7 0x1b5c33e84251185 0x1a443a81ab036a) (w 0x218435d809712be 0x141c1298a5b0e1a 0x114c0088699148e 0x15a42a987310aa2))))))) (q (q (q (q (q (q (w 0x3ca008c0bf08a6 0xb442a6854b04c2 0x2fe0dc87d2812f 0x14ea079c3750735) (w 0xcea129c5430526 0x115c3fe433585e6 0x94e129854c86af 0x111a1b3c36b0999)) (q (w 0xa4c1794375827e 0x1cf21bec85b1166 0x119427d439b8022 0x4fe09f844a8777) (w 0x162a13fc40304fd 0x64a1fac05f00b2 0xea621c83d70752 0x103e21585470575))) (q (q (w 0x25ca220c45b0a2d 0xbbc39e44478076 0xa44051892885df 0x6e422881c688af) (w 0x1336278885e8957 0x13fa070c0e10ced 0x15f41cd44fb8546 0x1f4a1cdc4ab0e7e)) (q (w 0x3ec3b444ab8956 0x145e15180c689ff 0x21b2125c24b097d 0x9ec05844838906) (w 0xb4412a827284f7 0x11241d3898284ab 0x1240d1427393aa 0x2502024c171058e)))) (q (q (q (w 0x42c2c54171893a 0xacc3ec4105820a 0xe9e2be87a48217 0x1db225fc57d0ca9) (w 0xe243c7451f8b02 0x148621386a48713 0x109c38c45838d46 0x1e8421387ae8c17)) (q (w 0x3c407d83be8d2b 0x1aee06d8a2c8d3f 0x1ba615c8a4f0575 0x17c2e2842b0b09) (w 0xe34224405980b2 0x10d2224c81b1072 0x121c3ad40e181c2 0x153c340470b88fa))) (q (q (w 0x190612886408e1b 0x1102390c1370e41 0x8dc0474441894a 0x129624889c2811f) (w 0x3f239ac4f114bd 0x13a44c040fd88a2 0x1a2e273868a8e6f 0x289204bc255012d)) (q (w 0xf7c09e47698266 0x1dde27388e6827b 0x21da04cc4e10131 0x138406442898512) (w 0x1e4c27187c48193 0x1f1426e87bc8f1f 0x1d1c271874e8fd3 0x1ac4071873e8ffb))))) (q (q (q (q (w 0x204615989928e7f 0x2066358857d0d65 0x5d6179817505ad 0xb5e406846f1479) (w 0x12c240dc4e50f89 0x15f43e3482f8902 0x1ef427587249083 0x20de41b8256908b)) (q (w 0x1c92202c4110809 0x1e3a42fc79309de 0x1c4a262c4c50afa 0xd644a84865853e) (w 0x130c07e84cd0152 0xd0c4c886648153 0x1c9c42887be8687 0x1044304486d8f8e))) (q (q (w 0x188c10b48778836 0xb2e16582b8842f 0xd2400b801306a9 0x7c400e82a90432) (w 0x113c46140138396 0x127c47e444f8942 0x22662ab8ae48c47 0x1ec2016c02d0d65)) (q (w 0x22c63d1889f884e 0x132a459c46108aa 0x10444a044cb893a 0x19ae33585f091ab) (w 0x12ca473c5530f45 0x3ca1ecc4af07b2 0x87430e867707ea 0x1ec2079c4290856)))) (q (q (q (w 0x154c3d18427148e 0x114c54b48f38e4a 0x154c21387a291fb 0x19434749058f62) (w 0x2276276889c9233 0x1b42494c48f14d1 0x122c2574951836e 0x230c1f9894092a7)) (q (w 0x11a42e98441089e 0x235620d88d48883 0x11063d18441113d 0x227e23488d50996) (w 0x128c4a084870881 0x227c25a819f093a 0x13d43e2419f88d2 0x1ef43ab8319158e))) (q (q (w 0x84c4098551119a 0x67c37687d911e6 0x15a426d85530f46 0x25b20cfc90508d2) (w 0xda220c3ab07ba 0x17dc41183c901be 0x227e2fc864b0bb2 0xb6c40948cd8576)) (q (w 0x67c35888f30f26 0x28ca0cfc8e70f7a 0x15440cf4813884a 0x20ee41d88a6833f) (w 0x27020cfc8a9033d 0x120423948d58916 0x1bb20b9c17308e7 0x1ec0ec44818632)))))) (q (q (q (q (q (w 0x3e4077865283b3 0x25660ef822e91e7 0x21ca4b3c3530691 0x22cc0af48738252) (w 0xf961f280c292e7 0xab2439c8730ead 0x194a4bec2a915e6 0x1ec2035c07300d6)) (q (w 0x15743d149818152 0x1f144c08845084e 0x1c94422885f09ca 0x4d40958652908b) (w 0x58c1228a7290bf 0x15843d184270f62 0x1e8c21387b108aa 0x15543ea49818ac2))) (q (q (w 0x10a42158a049307 0x264622a8160930b 0x3e4077885f14e6 0x1e8c21387b11302) (w 0x261421a40ef8ac2 0x15ec1f7839c90bf 0x1bb442f83190812 0x1a3c3ff86710c32)) (q (w 0x19843ab84970942 0x1ac068865b0cb2 0x15940298a07125a 0x1e4c22a816102be) (w 0x1f6407788450f9a 0x1ec409a80330012 0xfbe2b087a3084e 0x102609a84591405)))) (q (q (q (w 0x1e8c21389910f61 0x75c1bd49818ac2 0x27c1ce834b069a 0x27e30e85c70bfe) (w 0xfc405c817d0335 0x6b44f8839d013e 0xc64368847908ee 0x24b437680f5092e)) (q (w 0x17042d1861902be 0x198422a85d30bba 0xb143ab85650cc6 0x1ac02280430d1e) (w 0xfbc23a898100a6 0xa943e684090f26 0x1f6407788450e4a 0x1ec409a80330012))) (q (q (w 0x262b087a3084e 0x25cc37681031611 0x3bc42282b31142 0xce00488f30fb2) (w 0x1d5c09b845502bd 0x1ec400488f30066 0x260c2b087a3084e 0xce2ad87b08013)) (q (w 0x1cca035c8a10dc5 0x52423682db0aaa 0x19da04fc3910866 0x84c0bc40b98c0a) (w 0x1b1c071873301a2 0x1eca077c76101ba 0x1ccc01980f58afe 0x15543d7403385b6))))) (q (q (q (q (w 0x27c437a41798aca 0x1864330817882fb 0x13b421a847502fa 0x27c16d87330696) (w 0x13b44b880b8813f 0x1d2c086806a8173 0x18ac2d9815505da 0x1a40198761013e)) (q (w 0x3ba035c2db0e66 0x35430940338066 0xce019806a813f 0x562035c503086d) (w 0x14b202ec15300ba 0x9fa077c26307ce 0x54e06180c7007e 0x24aa0bcc07b06b5))) (q (q (w 0x13bc49c417d80a6 0x17c02c81d28337 0x44177405982b2 0x106427981e083a7) (w 0x140c49e835906c2 0x1ee03d895883af 0x4439e865d0c01 0x23a20e9c1d30e56)) (q (w 0x11540e341e184c6 0x6dc02c41b98372 0x71e021821080b3 0x12c425089d90dad) (w 0x1ca42b286630bfa 0x4439e874103a6 0x4439e8741017e 0x1cf424d80be8423)))) (q (q (q (w 0x155c43040bf8022 0x1f4c008873d0726 0x15943308619073e 0x97433e8065017e) (w 0x1cbc1088407084a 0x12ac3a080110e7a 0x2fe3a080110e7a 0x1f4a108c39b0e81)) (q (w 0x4439e88ff0aae 0x2fe10880bf0e82 0x217c12ec1111511 0x198c32d85b30ffe) (w 0xfa442e8abf0aca 0x1ca439c8a870922 0x1cbc05f847503a6 0x4439e87310422))) (q (q (w 0x4439e87410fa6 0x74c24487d283a7 0x4439e8741017e 0x1cf40dc87d2817f) (w 0x2fc34c87410022 0x1940d789328023 0x12e1fe804a817f 0x7ac2fe85dd042d)) (q (w 0x74e07389e88373 0x8aa108c86b0021 0x25a210bc23f136a 0x1e1a131c6c701ce) (w 0x137427487a91576 0x23c446b85570f4e 0x155c57442b385ea 0x208c32d85650566)))))))))) (q (q (q (q (q (w 0xb6418182630556 0x28f435242b38ac6 0x1e5c1a588670f0e 0x1b3428c86c10ab2) (w 0x1f6c1e482630922 0x27bc331865b0b36 0x155c3d38ae91346 0xacc40585630e32)) (q (w 0xace2ad801084c7 0x15f43b087b104c6 0x1e5a131c7b30b02 0xa8c34740338066) (w 0xc0e22684d885df 0x1fda1acc46b0f29 0x109c3c3435b8ac6 0x154c16788ad06c3))) (q (q (w 0xd6c2b485091156 0xa0c2eb801286f7 0x1e2c40e8393877a 0x142438a84db1156) (w 0xd642b485010f12 0x11ac1ad837b0e8e 0xd6e2aa801086b3 0x2661e489670131)) (q (w 0x23321bdc0630515 0x10c41bd439b83e2 0x86428882490fda 0xef400e889f0026) (w 0x7c40e584e11482 0x92644f81e48027 0xdee0df85eb0d75 0x201a1dec5530f09)))) (q (q (q (w 0xf9e2b186a10ff2 0x1e121f7c1af029d 0xfc622f845306c2 0xff645484270779) (w 0x232c0a781b50d85 0x2adc08186850c0e 0x230c2278803084a 0x1f8c2d889d90dbe)) (q (w 0x1e241e485e90be2 0x1e1c0718551118a 0x27d438a83fd077a 0xd641ad83e707e2) (w 0x15ea1dec8a9158a 0x5ac1e1888f092e 0x5fc46283d502d2 0x16643c381831592))) (q (q (w 0x109c0d586710c7e 0x1b7c2f485ef0be2 0x293419182af0486 0x17d43c581cb0616) (w 0x1e244fa88ab0e2a 0xbfc47b82d90aa2 0x1b0c23d80db054a 0x1e1432e879310aa)) (q (w 0x114c1b043d58aa6 0x1d1c2a9878507aa 0xf9c56288a9077a 0x8621b0c35906b6) (w 0x166c3e782ad0296 0x41c08885fd0bba 0xe8c51386630626 0x5ca0a5c1f10aca))))) (q (q (w 0x9ac1194173893a 0x8ce15d82b90596 0x68e0d384010345 0x1ec0bc81d90a59) (w 0x197414f850b1356 0xf8c296407b8842 0x13dc1c083b282f3 0x1bcc536849483b3)) (w 0x20d41db83c1093e 0xccc13085490a76 0x108432e8a4d0642 0x667))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(3,119860593524869),(4,138550613057660),(5,119860593524871),(6,119860593524883),(7,139102650900633),(8,1474612),(9,314467903544872230031234244633),(13,10920940888539839766533),(14,89767428043307229095829545),(16,62871669684270893469147278),(20,11073994836),(21,66498890031621131545583764),(22,6198700553194575659032),(23,139102919524567),(24,89464975092337560468619289),(25,64685353223780759960363033),(27,886454532439467932373360123908),(29,1612345848115683335),(30,14295220324),(35,7600914342913118437519),(36,510088727061914897865130557584),(37,126457260597391),(38,8456405044),(40,896320791733518471),(43,10330568516987066195975),(44,32521533676514632084014564002419611156809597001748),(45,89464347903039054343880711),(46,123622995624112820179902484),(53,576946859428451215444121165960),(55,9150490368207477612664),(58,65289853509024612403519621),(61,7969898769482782154885),(69,4683326650489069047411050204173707599283388433),(71,7121222419309793493125),(72,7674638263315883761806),(75,127557309030589),(76,31133566480215799031472148),(77,118761148981407),(78,47522051017480196892684665266186100740),(79,252565763055637102942576877574),(80,100063947726902),(82,932349587141869713),(83,8523359642336978264207),(84,127008962699465),(86,14430052511),(92,7220847335950076860933362877276166),(94,1044962121572753543),(95,36573843294889681027776529),(100,1072164276793168497290850508841),(101,118757524660360),(102,7010478902823754031246),(103,10330559516384411435016),(105,8458391268877382425687335111139353),(106,1842018978516606982),(112,6896281736338326593711902633959430),(117,972894627769270419),(119,138554371768461),(121,487338849928804001878566061850291517726724),(122,117656133484609),(126,127008023060676),(130,1787946096174227460),(133,138551351017593),(140,119998505593084561550729220),(143,1842001386330562566),(147,11953940565911451246596),(150,1135043454063018049),(156,75264044941172009836642377),(158,8560325190828690899118),(159,999917328065290399),(161,76472601839428615938842817),(162,963857191877664901),(163,963870386419851397),(165,2576165633193640812323832963866649),(169,8818480512723286368396),(173,120960709140633),(174,1697912588412985364),(182,389329884951174371177438964367626783047694),(184,9298163429129906806908),(185,14698143901),(186,8080543201829485658269),(188,1135037413527888044),(190,15532775520806256164884),(194,92367366332456),(195,1396163717401862175),(196,255046176163273525740431646761),(201,959378884239335556),(204,12953510063),(205,99136381680793537099407385),(206,127005875159175),(207,16913473660),(209,932349587141902486),(220,15975348772433442447396),(222,421967749017621098016838501415330152333316),(223,1387177408263856153),(227,1035927981531652233),(233,1387177410411536413),(234,10773348923201055662084),(235,8486533710934493790361),(236,8523368657784785150085),(240,130302598029444),(241,117111142981785),(242,1396172513494884393),(243,16979525732),(246,136901479833750),(249,69521167687169556727668870),(252,10846928735012546469894),(253,10847144907794660253702),(254,10847144912193109417990),(262,76170517971993845298725020),(264,106115557081140),(267,36573806351875132920946713),(270,108210962388052655999623236),(271,1044947826982125741),(272,981902929958609095),(273,10330856771553883004936),(274,110513200767111),(277,206716307038249),(281,6287854018300656283510747156414486),(284,4464580466589988864008),(285,1878047777884643357),(286,122060086575261),(287,93695551328666361425813529),(288,12483674284),(290,972895729159970963),(291,1387164214124322821),(292,31133566376633007601950745),(293,107598382910851808959635501),(294,4575283472122610548773),(297,8707908164362255843521),(298,12819341489),(299,9298230997419579539660),(301,59485184138906111196293110936906121220),(302,10330505474288394600455),(305,14362288214),(306,6004321182859828938078344638955526),(307,1139532214645030940),(308,124825465155388385798840342),(310,1035942826683719814),(312,106115154436246),(313,8597218685024631701641),(314,4685720710295998111764),(315,36573843357952170841579545),(316,9187518998432269648040),(317,927846537203146886),(319,131402243891334),(322,14610298719827592028177),(324,31434469571377318393446417),(325,32038895664264827462058000),(332,7674714831655569309836),(339,102762089250996398223433765),(343,11363757328497979400217),(345,2072628),(357,1396149423549374486),(359,1121512867729973332),(363,14698487961),(365,3726625148993387438105),(368,13490266265),(374,12953510069),(375,1135013220848730128),(377,106115557081245),(383,12953551031),(384,139102986444973),(385,14698602709),(387,7084410015749225414812),(395,8376949633909195151582347344945156),(397,16711983257),(402,106115691282591),(404,1040432130981879958),(405,105565935476894),(408,2109551357672841624852033526038545),(409,569517405250539630147105382556),(410,869299193499730077),(416,108311694327940),(417,65289927048272686871511094),(420,93393320049403090404974596),(426,3837377668280903565332),(427,136903627710633),(428,136902150922312),(429,2039860),(432,16711688264),(434,954875284611965060),(435,108206203155103788065808425),(436,1026937276964839556),(442,999917878961954975),(443,262474421489161483201370275844),(444,5030488230267736517742854200860694),(445,4611924725152235003912),(446,12953313437),(450,127007083143303),(452,1044962121572868231),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(457,477883242396316244209593393193),(461,31133566345106709893292054),(464,1697904892435685401),(465,544992733677674534),(466,1603338648727035949),(467,116556622143572),(468,66498890031626076663390340),(473,8560262142083443769477),(474,1837526928123871308),(476,112709740839044),(477,16711999689),(479,113809252466820),(481,8486502191785355886792),(482,120406322233476),(483,13134536690777708732457),(484,1387164214124421140),(487,4575283472122811891756),(489,13134550210374026240068),(492,14899937485),(493,139101979811997),(496,9150553435095270719608),(498,8154397742013869072526),(502,1612345848116158543),(503,84625951183758698876117000),(506,1787969185918369801),(514,1071978770998018190),(517,1824002384541089808),(518,1387177408263987241),(519,6287809446112160068887518296326148),(521,118761685901457),(522,932341890560434316),(523,1396163717401862169),(544,574473095154568256077478568134),(547,13209264929842041118727),(548,65289927286993157224734870),(551,118761685885087),(555,515044718680813029445344657553),(569,122060488810650),(576,9297870651718048931895),(577,999919528094982301),(578,9335007374377319473236),(585,139101979771037),(594,139103120367761),(607,657599221734547577),(610,1135033563357323369),(613,120411020501151),(614,127008962699471),(618,118761685573767),(637,130857722978449),(639,8117540287059971874949),(647,1878047777884643353),(649,13208364209916567281737),(650,972894628037730454),(651,936854835097075848),(655,1135012667737473145),(656,117657945415704),(662,1135037413527748780),(666,1648378493358686254),(669,131407076245678),(672,262460819782234068283491016708),(675,262460819782225059435908317188),(691,169337474686996),(694,89464975227449398050234376),(705,117661972496408),(706,213856219611140),(707,11437553313091718209561),(708,216055242866692),(709,218254266122244),(710,84628017435285879810891796),(711,3911115112128344326160),(712,222652312633348),(713,107603732989098572676636740),(714,1878060425221546052),(715,3514711),(716,3514653),(717,3547445),(718,1873515038850056200),(720,3481873),(722,869298644079050780),(726,3449113),(727,10367822327740365086728),(728,3514649),(729,3547417),(731,84930433299070833855250452),(732,130857454657712),(733,16979525716),(734,7221379694595104197815075921698836),(735,3514655),(737,3350817),(741,3186983),(743,3252519),(745,118210788843673),(747,12953452605),(748,3481897),(749,4464580488031875031071),(750,3547433),(751,1040453574210543817),(752,1783483730447679532),(753,3252549),(754,1819512527466643500),(755,9298127387684947132540),(758,563009332753899549),(761,1026930671908069381),(762,1035932380182200488),(766,3547447),(769,869298093988085919),(772,1026940575633997924),(773,117659019157544),(774,106111328239644),(775,1040449724912705683),(776,139103053660267),(778,84627943648308485461057558),(779,3481929),(780,3514697),(781,657599221734514753),(782,1783483732595425356),(783,314468809833471633321831620652),(784,1026900988382969956),(785,120960776331471),(786,900800198816596040),(787,12581147876616525348872),(788,3514709),(790,3383639),(791,120411020517511),(792,572004986129932319),(794,954843394345042004),(795,864771401797632064),(797,89464348029142593159110694),(798,3121509),(799,3481957),(800,1207024624592855044),(802,255046176679795866753950859272),(803,136347764326487),(804,3449191),(805,3481959),(807,119860593524862),(809,1134987379439861884),(810,80273342496894),(811,963850593599782998),(814,16980123831),(815,7896021699202881994838),(818,819735405523927094),(819,1035908187637710950),(820,3416445),(821,11400231966485950660616),(822,127008090284239),(824,3383679),(825,684627416702812184),(827,3911092592480805240836),(829,864777999537676313),(832,139104865665144),(833,116560447070262),(837,99135717629532080812924953),(842,136353804877944),(847,959380530352267398),(854,139104060407869),(858,711654505246302225),(859,2072663),(861,10330415388002196004872),(870,139104060186781),(878,117661972742198),(884,93702598165046503502168070),(888,8486475169636828758163),(890,99135643833552435346219033),(891,139103791849648),(892,1387164214594281513),(893,119860794556553),(894,31133566403654604560826376),(895,13208364209366676987945),(896,972895730300788883),(897,14765711561),(898,1035937876733272169),(899,4464575992129231691817),(900,544992733543440404),(901,1117014217918627960),(902,16980295800),(905,1026930677478531177),(912,824242854582845526),(918,954862087519248519),(922,127008962633926),(923,99136381775375726545518600),(925,995408780232728640),(927,9297969744653746610197),(930,1878056573977665577),(936,7181353014),(937,10330361342607443001351),(941,1117012568181407864),(947,229260858400788),(948,972895729294188679),(952,9150409303414520447096),(953,75264155630653003640676503),(954,544992733677674518),(955,89464311009554755215458329),(956,1040450274668888260),(957,119998505593084561550655492),(958,1026930674659663941),(959,1116972980930379896),(960,1026930674659958889),(961,8412616104406569263134),(967,9298194951023394496617),(975,106115154411670),(981,65969227100264401992948442496267132949),(982,49183545467196757096742478844696510468),(988,13134563722822712729673),(992,1139531112919277652),(997,139098422280216),(999,51510160965145973619431956719197110278),(1005,3416421),(1006,13909308954021506654230),(1007,28412966809682178847457288),(1008,1387155418501259289),(1009,3383607),(1010,2547993),(1011,154485544902678),(1012,9298194966416557285481),(1013,38386530966984125631946777),(1014,1396185707164590121),(1015,106115624190109),(1016,118211393167510),(1017,7895895594564756512854),(1018,12147720312),(1021,2548021),(1022,8486403093895547002934),(1023,3416405),(1024,1040450275608436886),(1025,136903627366550),(1026,675621316422336536),(1028,9335007370532249829406),(1030,14899814553),(1031,31133566489232894025056278),(1032,16913006713),(1033,118761551274129),(1034,139103590645948),(1035,13134568226422340100169),(1036,138548666638360),(1037,9298194909241751183401),(1039,8412616117600708796470),(1040,1387155418501259293),(1041,3416373),(1042,139102986543292),(1043,15385052987366054633508),(1044,22885113960),(1045,16711139412),(1046,3383655),(1047,122060489228445),(1048,1139532766012637389),(1049,860291444891771038),(1051,9298230997419579539653),(1052,127005875314838),(1053,8560262142083443777672),(1054,12953567401),(1055,2287643992258964013076),(1056,126452226793574),(1057,905329639316308104),(1059,972888030699503761),(1060,8486371573100698853544),(1061,1337602078234935316),(1062,972894627769155717),(1063,117108257226888),(1064,13134545706772720951337),(1065,13134536684180303421481),(1066,12953510045),(1067,8412616123095850721344),(1068,106114683756605),(1069,106114684543133),(1070,810733700538114069),(1071,841831266642862133021270769670),(1073,8412616117598292582454),(1074,8412616123651780976745),(1075,1387155418031357977),(1076,11437553330685716389913),(1078,107602884474888985416073269),(1079,1261083214357930004),(1080,257515709381291294091886379016),(1081,9297848146914588983350),(1082,27808430103891370167140360),(1083,125358957011044),(1084,981897982155661433),(1085,819741999438700567),(1086,215423631761244696245591810068),(1087,1396172513025007638),(1088,15643401971191922327581),(1089,136904768675993),(1090,103367843513964111937658905),(1091,16712007833),(1092,26296424243129542303227924),(1093,130857454641328),(1094,113260906135695),(1095,38387490413869084560539692),(1096,6715317487940734992405),(1097,986407080079646870),(1098,120411020517574),(1099,972895730301067411),(1100,1139537162984693865),(1101,15385147564608570695757),(1102,89464237222577361335427080),(1104,12953493663),(1105,238048294379556),(1106,14430101705),(1107,1044953874296242312),(1108,2040009),(1109,16711999704),(1110,8486475169635688054937),(1111,106115154444445),(1112,138552828133500),(1113,138553028976764),(1114,9298185943824139460677),(1115,139102718107849),(1116,106115489849489),(1117,703177750965524787600768081940),(1118,1121524412534521910),(1119,106114684649631),(1120,14899937487),(1121,118761685909663),(1122,14497276111),(1123,14497194141),(1124,122060489293981),(1125,120411020517533),(1127,11437553343881332318233),(1128,118757524684933),(1129,16711999641),(1130,972894630990553221),(1132,106115490046097),(1133,7121298999747059900573),(1134,103366240837765),(1135,8117414171977157157012),(1136,86869808193566),(1137,1135023662853726292),(1138,127558852092039),(1139,138555176222804),(1141,11438017222887610966057),(1142,129756332302511),(1143,96766755192972),(1144,12953534641),(1146,120960709165257),(1147,1135011022027219100),(1148,14765719759),(1149,972878135497531540),(1150,136904701567145),(1152,9298185943824139755625),(1153,26296424243129542303277076),(1154,138555176960124),(1155,299612925305028687673321299993),(1156,36573843294895179055702036),(1157,102762421323924269040902169),(1158,229252201357332),(1159,120411020517526),(1160,1787959290313760772),(1161,14899847325),(1162,972870438513442949),(1163,1396149973036507155),(1164,9297807599670575439881),(1165,106114684666013),(1166,12544200348019940556805),(1167,869299739899117598),(1168,227053312335894),(1169,13208337187766832390185),(1170,981897982156210240),(1171,1040435979809448071),(1172,118761014403217),(1175,1396149973036556313),(1176,3088665),(1177,4464580457792821968904),(1178,4575283473772683313196),(1179,207261498900500),(1181,10330505466592283009044),(1183,981897982156128310),(1184,1135026966690889852),(1185,968378385771577503),(1186,1878058225996800077),(1187,106114751381520),(1188,1603340298196131908),(1189,1396146123605008409),(1190,1035947774888738918),(1191,127558852468911),(1192,9297861642865567080473),(1193,122060287942813),(1194,972895730502393991),(1195,99135754586070623149301765),(1197,14497259725),(1198,106115624304785),(1199,810733705034899477),(1200,70126220906306276918108296),(1201,8523368657784785150088),(1202,9150566960191495544952),(1205,117108257128581),(1206,574473094970082798742581878982),(1207,7895918079571503816727),(1210,51509735027116656698609248628595900420),(1211,9150566960191495512184),(1212,1035950524204638342),(1213,972888032578576517),(1214,93091199058786144311549958),(1215,972895729294188692),(1219,14429708441),(1220,56826646987983072070380302455825178628),(1221,1044961021591658672),(1222,999917878961954969),(1223,7822320286348798533641),(1226,8486475169636828758150),(1227,16711983320),(1228,127555160875089),(1229,118757524668551),(1230,30829305680793252013326340),(1231,12618036868861838041110),(1232,10330568511489306730504),(1233,8412679160296561352741),(1234,33249297426092078395867158),(1235,1319612970976264268),(1236,1860047126223708230),(1237,129757942980784),(1238,36573843294902875637096455),(1239,14899937481),(1243,36573843213825437893599252),(1244,10330568523584068886553),(1246,20871848040),(1247,122060556394697),(1249,14899970193),(1250,5030587289350263811487800436637816),(1251,27918278760),(1253,981897982156013608),(1254,8560329700476840386693),(1257,1607818055877165076),(1258,118761685901462),(1259,12953452607),(1260,1396185707164459033),(1262,972895727280898183),(1263,16712007895),(1264,16711868617),(1266,14765719757),(1267,10330505459994743455761),(1269,206716306792489),(1271,206716307021865),(1273,139102919516314),(1274,16711876777),(1275,139102583947348),(1276,38386530966984125564821529),(1277,7674768869354344947848),(1278,923334691171475592),(1279,9150634525732254580777),(1285,586853704731496090487578239174),(1286,981901280825409620),(1287,8412399899736201928725),(1288,1860034479021023257),(1289,524947029663407545651055624217),(1290,18858582120),(1292,7822122094977765023765),(1293,954848886466486293),(1294,64078824368719077182971929),(1295,120960709165209),(1296,4464580457792821952520),(1297,1387155418836803613),(1299,544992183451983894),(1301,66498890031625530464845957),(1303,1139527266909978678),(1304,16712007893),(1306,14295834781),(1308,544992733073539092),(1310,14765596825),(1312,3984960646211910934569),(1313,14765695177),(1314,12953313341),(1315,16711868585),(1318,106115691372716),(1319,10847144917140509089798),(1320,14899970255),(1321,106114214781085),(1322,1135013221251383324),(1323,762659319474357767117593583620),(1324,9150409306713055330424),(1326,9150287705672744869909),(1328,702645113209921557),(1329,9150301217023463555192),(1330,127558852403366),(1331,1117014217448464504),(1332,14765719697),(1333,1117015316825890936),(1335,16711491737),(1336,36573843096727998553006088),(1338,106114684592287),(1340,99135754491495030974521361),(1341,1139547059999326328),(1342,1116998269227999352),(1343,136347831435329),(1344,136352327770232),(1346,1044962119626621097),(1350,1117013668363755640),(1351,1062977069167222960),(1352,900825487114215496),(1353,85770296107036),(1354,139104864895076),(1356,1121523862778331160),(1357,574473093641755076055350427813),(1358,16711139428),(1359,9298028311793223303196),(1360,702630816807034901),(1361,93997782959226897801060393),(1362,314467903544966805623409025044),(1363,136904834859108),(1364,136901412061238),(1365,1391626030229389320),(1366,1076487319165960318),(1367,869299194304913565),(1368,1139547058119573558),(1369,10330505479785952739345),(1370,9150454360303662465054),(1371,981897982156275784),(1374,18135842811238431282331656),(1376,128108607766600),(1377,999920078253678749),(1380,13134568225872583925796),(1381,136903963312281),(1384,941366134996271120),(1385,3800421132487614603289),(1386,10330469431197724491796),(1387,1387137825039876101),(1388,6198808653876867432469),(1389,122060556329105),(1391,9150575966840859910264),(1393,1026913082138239049),(1394,1035953272043544681),(1395,65894058146376852752597022),(1399,8228180198764080906376),(1403,16980123807),(1404,93997782959210404992327709),(1405,2213847997219260776468),(1406,169334790389813),(1408,9150485859658302169097),(1409,105015575683230),(1410,1062972121566273712),(1411,108202661339699891323461673),(1413,4686017987457581506591),(1415,8707899145068238733486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc19e82930be9 0x10840ec884910aa 0xbfa03dc45100f6 0x76442a807b0666) (w 0x286203dc42108a2 0x87a199c01110ba 0x109c1d3421f8536 0x22c41dec263074f)) (q (w 0x1ec1f3c65d07ab 0xff62438a4287e3 0x13dc45343f187e2 0x28ac21c838f0046) (w 0xc210800708fa 0x1de21c7c35f08ba 0x15f4376437f86fe 0x10844bc84b28813))) (q (q (w 0xd7c1c7837f0006 0x15f4402437f88ba 0x1ad433c44198d62 0x10c608789a102ae) (w 0x16cc21884090ddd 0x106402985650cc6 0x19741318023028a 0xeb426d80790136)) (q (w 0xe3c1bf83b300ea 0x108422e88d506be 0x12cc23784b480eb 0xd7e0718936828b) (w 0xdfe3d984270f49 0x1ec1f8807507cd 0x1ee4dc801080eb 0x19741c7c8791281)))) (q (q (q (w 0xfc64d088e08767 0x42204c57d0da5 0xfc420442ed85da 0xfc62b286630b66) (w 0x1584376807b0da1 0x159433185b307e2 0xeac1d684db00a6 0x28d422e84210cba)) (q (w 0x1ef4383801080f7 0xeae2b087250f8a 0xeac176857d10d9 0x13dc2b2865b0fb6) (w 0xd7441b84db0a16 0xffc1fc807b068a 0x108432e84b30136 0x10415f407b88ba))) (q (q (w 0x1ec1d940418086 0x1a7c0af404387ce 0x15f43588873044a 0x10cc32e82b5005a) (w 0xb8440c402d88ba 0x19741d98043005a 0x1174210814507ce 0xb603a826307ce)) (q (w 0x882021c4bf0ca5 0x114409d8897121e 0x18bc3f8800a80f7 0x10a110c4510282) (w 0x10e110865d00f6 0xb203dc49b137d 0x2552016c0750086 0x14ac587404388a2))))) (q (q (q (q (w 0xc74526832111e2 0x4ec1618221876e 0x108426180430772 0x197442087c48087) (w 0xee2112c4511002 0x10c11281410276 0x31615180c48087 0xb402183fd07cd)) (q (w 0x15f43ca402d80ea 0x197403ac7930087 0x964526402d805a 0x23c417988de8277) (w 0x158445841418526 0xb8635b8262844b 0x1e92179c2cf0d45 0x4e43c243458afe))) (q (q (w 0x1d3443184b88273 0xeae20e84b486bb 0x1d721d6c4910ae9 0xece3b1875f05b6) (w 0x1b221f3c1b710e9 0x1ef21f8c6c305b6 0x15fc0cf441985b6 0xece1d9869c8863)) (q (w 0x1a9209cc1390f2d 0x10de3d3878705b6 0x72c440863f10a5 0x11ae210883a8873) (w 0x1aca236c54f033d 0x1c9c3df879505b6 0x11de213874a88df 0x13d44ef85530db9)))) (q (q (q (w 0x22a4213813888f3 0x10dc38c449d88a6 0x114c3b98139093a 0x4446988ab1152) (w 0x154c2a884790aaa 0x127616d86de88f3 0x114c09c8427086d 0x22a42a981ed1156)) (q (w 0x11e42a885550022 0x114c09c88390c16 0x11e42a888ab1152 0x127436a44798aa6) (w 0xe44554449d8dca 0x291c23b44ab88f2 0x1d3400882db0e1e 0x1d2425587470aa2))) (q (q (w 0x2a642aa855308f2 0x1eca23bc4f508f2 0x116c4554479884e 0x84c23c84b708de) (w 0x23f4393446f953a 0x11be1ad847908de 0xad413c847906ae 0x9e623c846f08ee)) (q (w 0x89a1abc2610a59 0x20aa237c201051a 0xdcc21e427984f2 0x15fc13c41238246) (w 0x11e644386a486e7 0x1482255c4531155 0x12ae25588ab08d2 0x13d444385530d45)))))) (q (q (q (q (q (w 0x106c49244ab8956 0x13662b08010896f 0x137638a834b0e2d 0x1e9a279c11512dd) (w 0x16c40aa40338066 0x1f9430a45118bf6 0x151c48882bb0a43 0x14844ec452b8bc2)) (q (w 0x104c5064521821a 0x1a1c229890f089e 0x1272209c7970dc2 0x7ec10984371006) (w 0x5bc11882cd056e 0x16d42e686410302 0x17cc48885890b3e 0x10d421485ed0aa2))) (q (q (w 0x41c088841308f6 0xdec0aa8103021a 0x36c1dd81490986 0x16c42f487e305d6) (w 0x6fc2f886290b32 0x11dc1ad854f033e 0x267415b41fb8956 0x190411882cd00c6)) (q (w 0x60c2cf85b502de 0x4440a6891102fe 0x1f8c17580db021a 0x6fc2f885990bd2) (w 0x26740348360829b 0xae442b803504d6 0x15440a68ad50576 0x10a421580170bda)))) (q (q (q (w 0xeec261847b086a 0x16c42f487e301b6 0xd6c0df85f10c52 0x1c5a0a6c4ab08ee) (w 0x1e5c3c2806911fa 0x67c1dd81fb029a 0x5362a984ab0a9e 0x8041468a9b08dd)) (q (w 0xfcc304416f846a 0x128422788c3088a 0x7ee081810d0dca 0x113c37289d904f1) (w 0x16a43f1866d0c12 0x11dc16d81fb0c2a 0x114c46584ab06b6 0x231c33689ca83f7))) (q (q (w 0x7ee22988cb03f6 0xeec0fd83f10d71 0x23f41ad84ab06c2 0x231c50641fb8aa2) (w 0x114c46585530cda 0xb342a986c4859b 0xdcc35f41fb83f6 0x1fac1d5867a859b)) (q (w 0x128424d86db124a 0x1d7c39d84af0e76 0x12ac23b866d0afe 0x67c166845306b6) (w 0x2aca0fdc1fb0a9e 0x9e2166c0e30b56 0x7ee0a6855303f6 0x13f40b7829f1235))))) (q (q (q (q (w 0x1b1c15280330e32 0x12ac2a9835b029a 0x15441dd81fb0f0e 0x153c1b987b0829b) (w 0x5360fd814d0ec2 0x21f40e4842f0379 0xaec0f585e10f56 0x6fa0b7c1150fc6)) (q (w 0x2bea0f5c0db1556 0x153c48241fb8356 0x1e721b9c14d0876 0xeae0a68553084e) (w 0x1534063855101dd 0x1c5c4c782a1084a 0x154c1dd854f0956 0x16340aa842700a6))) (q (q (w 0x12ac0a68477022a 0x15fc1be875e87e7 0xa941f980e30666 0xdcc13c84ab06b6) (w 0x10340b743338aa6 0x1d7c529871682df 0xc4c0b784270d8a 0x1f8c0df841710d2)) (q (w 0xccc2d585a91046 0x12ac23b835b0aa6 0x5341b982790756 0xd84548416f89ea) (w 0x9e41b983bb02de 0xcce213878482df 0x19d42bd852f09a1 0x126431885fd06d6)))) (q (q (q (w 0x154c37089d90632 0x12ac0a6827902de 0x13d40a6842708ee 0x5be17d8010829b) (w 0x14642b885750e49 0x10d440b82d908ea 0x137c3ff87db0a1e 0x8842fa427981c6)) (q (w 0x276420d870f0332 0x9e424d85f71396 0x155446280110786 0xd2c393814d0e3a) (w 0x154c38b89970e36 0x1c5c30583610722 0x223c2bd41998aa6 0x10a42f482c90ce2))) (q (q (w 0x1524155851d11e2 0x14ec07382eb0bda 0xf8c24788ed0d72 0x272c1e5841b096a) (w 0x1c3c24b849b0632 0x4439288ad0786 0x1c642aa854f118a 0xe440cc8697084e)) (q (w 0x1c6c0a6871d0e4e 0xd842a98717132e 0x128446283c28333 0x1b543058221829a) (w 0x1c5c1b083910332 0x114c30541998aa6 0x6662a987170332 0x9e61a981d106a9))))))) (q (q (q (q (q (q (w 0x27ea164c13102bd 0x37c0aa42fb8546 0x43405f435380be 0x24bc3fd81be86ab) (w 0x1c14266871286e7 0x272c24689e48757 0x15fc39343bb918a 0x664388854f0e4a)) (q (w 0xf0e20d88308333 0x15f4392802f0775 0xeee0cc87230e4e 0x23c438484db0ded) (w 0xb6417e82f50022 0x12342938ad90aea 0x11d452842f587b6 0x2b6417ec25d10be))) (q (q (w 0xfce1f486970e3e 0x1ffc1f984910961 0x1594331865b0b66 0x1c5424f83ab0822) (w 0x164a1d5c65d0e1e 0x1c2432d82d90fb6 0x2b8c071856509ba 0x156c2ab80110e36)) (q (w 0xbd41d589cb08fe 0x114438a85810e22 0x113438b84550d2e 0x1c9c0cc87230776) (w 0x61439286b70e32 0x15320c2c1990e46 0xbac26c419989e2 0xbc6178801085eb)))) (q (q (q (w 0x40217cc2f90021 0x3e40084101854a 0xeae2af801081f3 0xc220eec1dd0021) (w 0xc140084309854a 0xeee3fa8010860b 0x23da1f9c8dd0021 0x16940084413854a)) (q (w 0x9161228010886f 0x42222c2a50e59 0xa94509446f92f6 0x1276152895e88ef) (w 0x42183c2a5060d 0xa9439f44ab9142 0x75e15281d689bb 0x42004c0090021))) (q (q (w 0x89400842a58cbe 0x1e840a6879a8023 0x6860d0827a844b 0x108451e806b0761) (w 0x9ee222899a80d7 0x17921d8c1110ea5 0x169c0928311062a 0x1aea000c0010b22)) (q (w 0x1fb42a0412580ca 0xf5c26044458576 0xaea1ebc5230a9a 0x37c56b44f58a22) (w 0xadc189844489fb 0x1ddc0e1c1c90386 0x17a42f787e30bb2 0xd2c21c86c6888b))))) (q (q (q (q (w 0x142438c836110aa 0xd6c17985510f4e 0x98c3d784790aa6 0xbce32e87b10292) (w 0x1446005800715cd 0x12d22a0c45112c1 0x114453388cb12ca 0x115c1084555914a)) (q (w 0x156e49d879088af 0x16e2a3805b0b21 0x12e625c863d0ae5 0x194a2afc12d0fad) (w 0x154c3bf857d0ab2 0x2843ab45618caa 0x22941c7870a8143 0x122423e84870aa6))) (q (q (w 0x153c3d0438f9486 0x198c2fe82b68913 0xd6c1c987a48ae3 0x5343cd836109be) (w 0x16342a887988b1b 0x15c22c6ca470e2e 0xeac3dd457183e2 0x107404a82988b27)) (q (w 0x2c4224875b010e 0x1154487816113aa 0x4dc3cf8237046a 0x1da204ac18d0722) (w 0x234204ac09508aa 0x1ebc04a813708aa 0xada04ac4270eaa 0x5a42a3840f032e)))) (q (q (q (w 0x60c0bf82510032 0x20842f8859901ce 0x64415c41978856 0x47415d418f831e) (w 0x162c2cf419183de 0x6040c88251011a 0xd341a381ad031e 0x10ac2b98435032e)) (q (w 0x11ec073890d0bee 0x19bc2f886290b32 0x23e2046c8210b36 0x6061db83c1092a) (w 0x63e4628a7b0969 0x1e9c04c8a6f0e31 0x1d2c0a687a90aa2 0x3ec152879705e6))) (q (q (w 0x11a43b0816301a2 0xd2c21c41978006 0x1b1c1d687b0846f 0xa6616c82e305ca) (w 0x153c3d880f5032d 0xcc418787b281eb 0x1b8c4d182e50366 0x23ec1ad87610f62)) (q (w 0x8c23482f30a9e 0xc6c00287f30d12 0x1c6403c878709ce 0x5343d480f500ee) (w 0x268c1a586fc800b 0x1d2c2a9835b0f2e 0x14c0a687a9000a 0x1e43c380770e32)))))) (q (q (q (q (q (w 0x1607a831b0f4e 0x18fc10c801710a1 0x1be42f783490bb2 0x7c452085190532) (w 0x1c840f6401789c2 0x1c644d180170e96 0x1e9c002814d0f52 0x1ebc1ad87af14de)) (q (w 0x29bc1c98718800b 0x1e9c0a687a906b6 0x11e426d82f30e96 0x1ebc0a480050ec2) (w 0x163d7831b0f66 0x1ec200bc13d06d1 0x13cc3a540238a9e 0x13c028407990f6))) (q (q (w 0x1460f080c0809f 0x115c14880a307c9 0x15c08f40a38422 0x38c559405780ba) (w 0x30622a898c80bb 0x114c44a862f0719 0x269a07ac14d0782 0x7c0ea8429068e)) (q (w 0x1ffc071835f086a 0xe415c401f8cb6 0x93c1254039856e 0x1ffc1538826823f) (w 0x55400a80f2827b 0xe7c1f5873681e7 0x6ce1828574832f 0x1620eac59b1041)))) (q (q (q (w 0x45c3e7405981ba 0xab415c803905ba 0x209201cc3191042 0x17f411941e1891a) (w 0x26dc38486630356 0x7b608685651472 0xbc45288b70c9d 0x109c131423388a2)) (q (w 0x93e21380050497 0x50a148c649098d 0x229445b8451005e 0xa66170814388a2) (w 0x50c14c83610d29 0x1eba0a1c5590722 0xb8214cc791133e 0x16f441042a5801e))) (q (q (w 0xa9e1a58693093a 0x1f2c153849114a1 0x196c2cd87ff0fb6 0x50c35085650cc6) (w 0xa942c1849f0d46 0x133435442e18ab2 0xb8427484e30d4e 0x50c15286a10b06)) (q (w 0x153c35742e18ab2 0x93c4fb42e185c2 0x93e2ac82e1001e 0x2b6a0e1c1c310cd) (w 0x6bc367868d0922 0x1baa170c7eb0356 0x1f5c17082f395ee 0x156434a87a1093e))))) (q (q (q (q (w 0x2022170c54f049e 0x216c50d43058ab2 0x1a444e83c90506 0x15643708305030a) (w 0x1594331859b0bba 0xc1612782e109d2 0xc14187c9d90f49 0x13a42b286630bfa)) (q (w 0xc162ac82e1049e 0x156418285570f31 0x25241e98676860b 0x1f6c1a581d1027a) (w 0x1edc17e413d8cb6 0x16cc3ff825d027a 0x1c2451c86630cb6 0x155c24f80e30aca))) (q (q (w 0xc1412583e9049e 0x14dc2dc41d185c2 0xbf626d8ae510ca 0xb840a1855703a2) (w 0x6bc56884b083a3 0x1b7c23b87eb0922 0x92c24f879515ee 0x93c17081d10f0a)) (q (w 0x7460a182b50ab2 0x8a4212888d0189 0x14c10a8185053a 0x1a142d881c1019e) (w 0xc640d785fb107e 0x38c26d87eb13b2 0x7443ca86df021a 0x1bda062caf70286)))) (q (q (q (w 0xbc2ae8ab710ca 0x136c35b8787089a 0x8542a78790842b 0x3c06286a0842b) (w 0x8543c284270f0e 0x1e0a062c1d10286 0x2b0c0bb86c913f2 0x27cc3c08301150a)) (q (w 0x155c304847f0936 0x1bdc27481d10286 0x136c2778185053e 0x12140a18899018a) (w 0x13a40a1800f0f96 0x92c4fb4215818a 0x253210ac559042a 0x1baa127c75b029a))) (q (q (w 0x2b0c0bb86cf13f2 0x1abc3e187d7150a 0x126c07a89f30602 0x137c112824f08fe) (w 0x31410a8559001e 0xa7c37b814303a2 0x79c276818509b6 0x8543868215018a)) (q (w 0x5de24d875a818b 0x1b3c34683db094a 0x7443f581ab035e 0x1c3400786af0f42) (w 0x153c2ac87d705e6 0x1a8c0ea869283cf 0x7562b28a1d0cc6 0x85650d849d0d45)))))))) (q (q (q (q (q (q (q (w 0xf6c2ba82d90556 0x198c2cd848d0a4e 0xb860f380c50aca 0x1a8c3e0830f0dc1) (w 0x205c37242f3941a 0xc1632d87db0dbe 0xc3e3c687b90f6d 0x205428c830503da)) (q (w 0x50c197856b0aea 0xb64071865b0fb6 0x1594331859b0fc2 0x1442182c1e7018a) (w 0xc1423f861103da 0x3140e8832f0ad6 0x18820f6c0e303ce 0x34005834b0aae))) (q (q (w 0x11fc21a8ab7000e 0x14fc301430588ea 0xc1418085750962 0x38c16c81ed0942) (w 0x166c0e881430fc2 0x159432d87ff0cc6 0x205a0f6c1e7018a 0x1a9c15386cd0a32)) (q (w 0x50c0f686a10aae 0x1f6c3ff86630b36 0x79c06285650cb6 0x17f417082f30496) (w 0x3140e885650cc6 0x15640f382a503ce 0x50e1a587ba818b 0x9d2062c0c50565)))) (q (q (q (w 0xf3c1cf41d18356 0x79e1a585950852 0x4f202dc05b0bc9 0xd2c2878867043a) (w 0x198430c859b0cb6 0x20b433185fd088e 0xc440c3413d8cb2 0x13b405e818483db)) (q (w 0x137c40b40bd89b6 0x41c08885848497 0x33c01a86e88223 0x17142e581110576) (w 0x4c40d3403594ae 0x44622a8914819f 0x12019c5510065 0x8bc0c2427584c6))) (q (q (w 0x1efc0cb80b8845f 0xeac3e884ef0efa 0x15f43ac86ef0322 0x196c3ed86630bfa) (w 0x13bc2b286610c32 0x64627685928173 0x9b41cc84f10285 0x9f444a854506d6)) (q (w 0x23b419e84070df6 0x185c2b9851911e2 0xae42fb85f90cd2 0x1d5418c847b0322) (w 0x2e43eb86eb0d9e 0xb64029818506b6 0xfcc10882f102de 0x2e402187908173))))) (q (q (q (q (w 0x15f43d040b986b6 0xb2408180b90f4a 0x25fc0af81630012 0x444159845508de) (w 0x136413a80f906b6 0x2425f877e8173 0xd6c0078455048a 0x61205cc2750172)) (q (w 0xa4c19f40f9853e 0x115409a89dc8223 0x1a5205cc2750172 0x136405c843b074e) (w 0x26159800906b6 0x612036c06d0309 0x9cc06540b98a12 0xbac04641358256))) (q (q (w 0xc2c55181e4811b 0xcf430681850f7e 0x1f1c4a389f50aa2 0x1422d814d0012) (w 0x50e0598563084e 0x23c28b83f70341 0x199a039c8d100e6 0x1cc31083430132)) (q (w 0x9ec09a824104be 0x5ec073841305a2 0x15a40c2833f067a 0x27d42a882a30286) (w 0x15ac219814d0012 0x158c213800508b6 0x72c03386fc80e7 0x1efc3be86910eb2)))) (q (q (q (w 0x1cc0c288ad0f8e 0x240a6855113ea 0x158c213800508b6 0xda039c3590722) (w 0x7431c80e9105a 0x56a00ec3c7154a 0x23141278037891e 0x10e400e86cb01ea)) (q (w 0x1cc1c88009029a 0x1422d89f5030a 0xd641a58563084e 0x24fc01b86bc811f) (w 0x23c07a88c50872 0xd641c880090696 0x5344fa88ad030a 0x158c213800508b6))) (q (q (w 0x17dc175823a811f 0xc6424781e50d92 0x182443b86e5096a 0x22f407a8221118a) (w 0xe44004808f154e 0x15a42a8807306b2 0x5344fa88ad030a 0x158c213800508b6)) (q (w 0x53409586f080e7 0x20b4064408f88b6 0x21443ab86430c72 0x22d40c288ad0f7a) (w 0xd641c889f50aa2 0x116c2a787c50f9a 0x240398427000a 0x239a039c563029a)))))) (q (q (q (q (q (w 0x16a095c0730a9e 0xb7c2ee81b90516 0x193408d806100ce 0x2c1c40786450312) (w 0x72c0f884df06e2 0x1202dca410a3a 0xb3c3a485630b1a 0x16c0c2406180e6)) (q (w 0x4ac004832f14de 0x1d242b182250f3a 0x1cc0308359059e 0x16c18d879880b7) (w 0x1da40f9405b80e6 0x72c425889c80c3 0x16e2a9805a80e7 0x61208dc5250a91))) (q (q (w 0x20f40c2412b9086 0x1bac0d886ae826b 0x1b3c0db86ae8287 0x58e29b840482b7) (w 0x1d640c4c9bd125d 0x68652981848323 0x19920d8c61b0c6d 0x6c60d8865d018a)) (q (w 0x34a0dbc50b0309 0x6c432941f38696 0x6c42a7875a8363 0xefc1dc8653078a) (w 0x88620f82fa8363 0x9e20d9c4910365 0x5bc05140e981d2 0x12619380488147)))) (q (q (q (w 0x6f20cbc4e9032d 0x15f40d841bd8392 0x8ee14a8184844b 0x612122c2970309) (w 0xa740c2424f851a 0x9d6286818484db 0x61213cc5050309 0xa840c2427d89f2)) (q (w 0xa3e1478184851b 0x61203fc07f0309 0x1dc0c240818102 0x1c6038818480ef) (w 0x6120eec1dd0309 0x8040c241ff83fe 0x81e10381848403 0x612102c2050309))) (q (q (w 0x77c0c241db83b6 0x80e101818483bf 0x612113c2270309 0x8a40c2422d845a) (w 0x83e109820e830b 0x20a043c213010d 0x12fc0d840838426 0x198c2fe894a8427)) (q (w 0x15443bf42298aca 0x3e411642958426 0xa764518662852f 0x6c214fc2d10611) (w 0x1dfc02d86370afe 0x1892150c6550426 0x15943bf42a593c2 0xa96411865b054a))))) (q (q (q (q (w 0xd843bf835f0ac9 0xa9415882e50c6e 0x6c427081cb05b6 0x6c6150867301c6) (w 0x6c414ac2950c41 0xb6c07e86248363 0x19cc0d886670682 0x277a0d8c2950542)) (q (w 0x1dfc0d882958172 0x154c31a41b18426 0x8943bf41b18362 0x3e2112c6550362) (w 0x195a152c283113a 0x158431a8225084e 0x2e42b4422586b6 0x84c112877e854f))) (q (q (w 0x86c0f780e08427 0x163c25880b708ea 0x10a437a8197080e 0x1774034834b1136) (w 0x186432d87ff0cc6 0x1522070c5650cc2 0x128c0b840ef81de 0x279c177854a82e3)) (q (w 0x250436884110a6e 0x1db4243847d0916 0x6ea0f7c48b12a2 0x55401880d9050e) (w 0x159433185b30bba 0x293c0e284ef1266 0xdc418683190c3e 0x10f4508877b07ea)))) (q (q (q (w 0x173c21781230576 0x10b41da85c30c3a 0xae206cc7e3022a 0x3643f181150af2) (w 0xa8c077841481b3 0x2504278868f0a6e 0x121c23e81ef13ce 0x3be11e84b10da2)) (q (w 0x1a3c4f381730da1 0x104420d84251282 0x1f14376876d01de 0x45449940ef91c6) (w 0x126450a80ee82e7 0x67c3ea8427092e 0x3ba0ddc7b1022a 0x1bb43d8842702e2))) (q (q (w 0xc341b680d90796 0x18b4508843d0632 0x1f3456985650cb2 0x196206cc7b1142a) (w 0x28542b28353062e 0x36400885650fba 0x5415640118f62 0x1f6200ac0df02aa)) (q (w 0x16443e685e50626 0x1594331859b002a 0x37e2ae87bc81b3 0x1dd2077c8b1039e) (w 0x285421780ef01b2 0x72c06f40d98f62 0x173445880d903f2 0x166c00a842f0b12))))))) (q (q (q (q (q (q (w 0x1ec450a85650cc6 0x12f41e884ba81b3 0x1f341bb855d0f7a 0x37a077c8b10f62) (w 0x7f416585e1074a 0x22c43e682a901de 0x10f432d87db0bfa 0x16242e6858b085a)) (q (w 0x19643168015085e 0x28542b286630b36 0x1e3a00ac0d90f62 0x3e408540d989ae) (w 0x1f142728071045a 0x3e428f40ef89ae 0x1f64102822d0217 0x1ef43f484eb00e2))) (q (q (w 0x80c105881a82e3 0x3bc1c188b0838b 0x3be0e281710aba 0x5c612281db0309) (w 0x5c40278a4d0a3d 0x36427780450fb2 0x71407787931202 0x77c0858184808b)) (q (w 0x13e3ec82c50bce 0x9c260853d044d 0x89a077c5e7004a 0x204407c879f03b6) (w 0xfec1c5804f01de 0x1e3c06c84ef09a6 0x2042027c7931202 0x13e0278391005a)))) (q (q (q (w 0x29c206cc4210a81 0x11402740ef81ba 0x13e2158590808b 0x42e3678a5d1175) (w 0x1d920b8c531098d 0x7160a686a900b6 0x73e122828f0481 0x77e23d834b0971)) (q (w 0x188a0bbc49f02ed 0xd8c26041ef88a6 0x9e42a641f98a46 0x22143eb41fd81f2) (w 0x148c0fe42038c5a 0xfc061420b8836 0x3fc52c403f818e 0x118416c802a81ff))) (q (q (w 0x25aa015c0f70916 0x4cc109407780ee 0x3aa065c0cb02c2 0x10410940eb8252) (w 0x1b410940418196 0x3b410941298196 0x3b64bf88d10ed2 0x4dc15f84d51329)) (q (w 0x1e8c03087568267 0xc34124421b8d62 0x83c16040138026 0x89608a839a841f) (w 0x32a036c06d02c1 0x9f411640cb909a 0xb7c155422d840a 0x86402a828a8493))))) (q (q (q (q (w 0x25f406b85470c76 0xf240dc82e705ba 0x91c2ee86f90396 0x6c51c40558b36) (w 0x79420680010392 0x166c2ee85fd03e2 0x45c08e85650cc6 0x12f410e824c8003)) (q (w 0xa742b2401b8496 0x27bc02a866281af 0xe1c268405589d6 0x299208bc64f155a) (w 0x2a3a08ec27d0402 0x3410941b9836e 0x11fc003c0070016 0x10a400d400b891a))) (q (q (w 0x19843ed882d0c32 0x193a006c65b0cb2 0x98c22a802f13ca 0x6ca00dc5810d6e) (w 0x16412586d30a32 0x196c2d987db01a6 0x16043e385650cc6 0x1154311801a80b3)) (q (w 0x98c02c801b8d66 0x110a02cc5810d6e 0x18644a2839706d6 0x159432d8661001a) (w 0x16043e3856b08aa 0x1adc131800b093e 0x6cc48386b28367 0x160423a84910da6)))) (q (q (q (w 0x16438382b28367 0x1df43df87c70366 0x1662c087950f02 0x6c0d9c0d3138d) (w 0x1adc13185810566 0x14642ca89c68037 0x110a100c27d0a86 0x84e24f838708aa)) (q (w 0x1acc530806907cd 0x2ab420882010426 0x124423f800b0da6 0x16400d8475091a) (w 0x98c3ca877d0f02 0x8cc2c087bf0d6e 0x98c2c087a50aae 0x314517401b8d6e))) (q (q (w 0x12dc25a40598ebe 0x3c0178201918a 0x6c35b826308aa 0x87408f89348433) (w 0x143c12584350852 0x18642ab876310ae 0x19843ff87db105a 0x38c2b2865b0cb2)) (q (w 0x47e3ae84e30ad6 0x150c2a489ff039d 0x1a7408f82b28467 0x86400d80590eca) (w 0x1464356850e823f 0x196c3ed855706ba 0x91e159869b0aca 0x47c062865d0ffa)))))) (q (q (q (q (q (w 0x47e00d80590432 0x98c00584551189 0xc642b842198d6e 0x86610c811e8497) (w 0x20b40aa803b10bd 0x196c32c85b30ffe 0x138c034822b0cc6 0x155c48387628077)) (q (w 0x99c27182190d3a 0x6c02c875d0eca 0x7a10cc11f08ea 0x1ffc486890b05ce) (w 0xec15985650cb6 0x1ff43a786bd1122 0x19743a8869b0e8e 0xfa410c80c5001e))) (q (q (w 0x47c23a84910016 0x6c02c86b704c6 0xbc00d8200803f 0x47e35b826308aa) (w 0x1d8c42b84e90365 0x1a7402c875d0aae 0x47e159801b023e 0x19742ab881f048d)) (q (w 0x16408f80c5001e 0x47e35b82630036 0x1a7448584e91051 0x11d43ae82670ec6) (w 0x1af4483874c8367 0x197417e869b0e8e 0x155c10981b3018a 0x47c23a84910016)))) (q (q (q (w 0x16435b8263003e 0x23d4131401b8036 0x7e00d84210d6e 0x6c00f88a50015) (w 0x2e2ac86b704c6 0x9e429282450a99 0x109448c839c8037 0x1094347401f880e)) (q (w 0x47e005881080b3 0x1ac43ab82170dd9 0x106435841b38f8a 0x62437642018f46) (w 0x18520c4c6b10eae 0x1e8c358822b1262 0x2b4c3ab42138f8a 0x48c00a42178f8a))) (q (q (w 0x105c13586590c5a 0x198c2fe81150576 0x87433b40158aca 0x17f44168619088e) (w 0x3a433186590cc2 0x1a6c35385650696 0x3a635586a30d52 0x131210cc4610965)) (q (w 0xef4459422b8016 0x1bb2122c00b08aa 0x1f643e287570496 0x1b4c04686ee848f) (w 0x15f43e887590f4a 0x2362b2800b048e 0x159400582470086 0xf52021c0cf0456))))) (q (q (q (q (w 0x238c3d240cf8016 0x2c03a42478016 0x2324238804280eb 0x231425783d9000e) (w 0xcf408f4043848a 0x3e402180ce8497 0xce2021c11f0496 0x10c3f7849d0ece)) (q (w 0x3e414989eb0cb6 0x1d4123811f0496 0x93609a811e8087 0x1d5c376831903c9) (w 0x2133c7d90f8a 0x1bbc0f8887f1296 0x15f43e887590f8e 0x27ac33185fd04ce))) (q (q (w 0x2c02184a1049a 0x1d4067843b0456 0x2c0c46483088003 0xf644c382d1000e) (w 0x2c122833f118a 0x10e08f80f9019e 0x47c005837d0311 0x9ae000830b0456)) (q (w 0xba42b7891d12e9 0x219c3f081f50492 0x1acc1d1891701c6 0x15f43e887590f8e) (w 0x9ac52281d483eb 0x166c3ff81f50312 0x1594331865b0bfa 0x8ac08f800b0086)))) (q (q (q (w 0x756000830b048e 0x174c098804b0349 0x1c4648471011a 0x91446284af07b2) (w 0x75403a80cf0456 0x1d5c0a586b0811b 0x7d43ec87cd0f8a 0x17f42cd87ff011a)) (q (w 0x7544f586630cb6 0x1d4123822b0016 0xc22046c0010616 0xcfc50f82d1091e) (w 0x1f1c09e87be8297 0x15942be80e90eb2 0x3e4105814b0312 0x91c115811f0016))) (q (q (w 0x1284581830b00ea 0x1c20d83cb0002 0x33c046849f0936 0x15f4475875881d3) (w 0x27ac33185fd04ce 0xc2c04684a101d2 0x1d400580cf0002 0xb644ae868e8003)) (q (w 0x1b4406d8709024a 0x1d408f800b0d62 0x8ac2b286630b66 0x3a60df86d2811b) (w 0x166c046857d0d66 0x23611585650cc6 0x1f143588371003d 0x1a441b88a78827b))))))))) (q (q (q (q (q (q (q (q (w 0x4f42be87c70d66 0x270c226840704c6 0x23424589530962 0x2c2b286610c32) (w 0x236000822b00ea 0x1a09ec00b1031 0x127c24d814b92b6 0x11f400341a5889a)) (q (w 0x8644ad84af0822 0x231400341d588c2 0x7d6226844f0996 0x6242be81910ddd) (w 0x62609e822b0016 0x105c3ab857d123d 0x6240c681f504c6 0x4f42b286630bfa))) (q (q (w 0x4115811f0016 0x2bf40af41898616 0x198c081859b0433 0x282135c5650eea) (w 0x62404640a18016 0x144a046c00103aa 0x1f643e281e50aee 0x1f1c1b88922850f)) (q (w 0x17f441682870afa 0x2c2b286630cb2 0x98a143c22b00ea 0x2841268287034a) (w 0x9aa145c08d0002 0xa1c07c833f05b2 0x62423081a504c6 0x4046828b0616)))) (q (q (q (w 0x6050822b023e 0x23637683550d1d 0x1a3c21280a31385 0x1bb419d843701de) (w 0x7c42b685870506 0x17f412387d90f8a 0x2c2b286630bba 0x8ac050824d00d2)) (q (w 0x4004813d00ea 0xdbc49140a3823e 0x2984369847b0076 0x15b4141833b02de) (w 0x28c2be87d10f8e 0x1774123824d00d2 0x159432c882d0cc6 0x2409e822b00ea))) (q (q (w 0xee050811f0002 0x17f4255892f0dd9 0x8ac00585650cc6 0xc2c0508009027a) (w 0x28e000811f0076 0x15f4255892f0ddd 0x159433185fd0146 0x4004813d0456)) (q (w 0xec18580a1023e 0x1f6424081b28077 0x1bbc0f882288147 0x2c051857d0f8e) (w 0x4004813d0456 0xec25080a1023e 0x22d40064189819e 0x159412387c50f7a))))) (q (q (q (q (w 0xf2c11580750016 0x1c08f81890416 0x33c01d849f0936 0xed40fb80d4801b) (w 0x12f410e82bd01e6 0x1efc3be810d0852 0x342be87c70dde 0x934105830b061e)) (q (w 0x128400383cb0312 0x186401d849f0936 0x17f42d987db105a 0x198c32d86590cc2) (w 0x8ac06782470aca 0x4004813d00ea 0x426c80a1023e 0xe3438081008003))) (q (q (w 0x1da4462897f11a2 0x21540678245026e 0x31a006c001023e 0x1a3c21288d904be) (w 0x6ac510805300ca 0x2c36886ed01ce 0x47c42a80750456 0xbac486403b8002)) (q (w 0xec24e857d0da6 0x3409e85650cb6 0x21541258a4d0646 0x4115811f01f2) (w 0x91409940c7848e 0x257206ac0cf0002 0x6bc34780f38ace 0x12e025813e8203)))) (q (q (q (w 0x1bb4099c4a10352 0x84c48481030202 0x8ac08f800b09ba 0x198c2cd8001019e) (w 0x35409e824713d6 0x1a420c4c0c700ea 0x1bba079c1af01e6 0x15f408180f30266)) (q (w 0x62407186151442 0x47c06a813d00d2 0x16cc00080cf0456 0x31c4f586630b36) (w 0x14ea06ac075048e 0x109427d80910806 0x293401d82468123 0x35418e88f10646))) (q (q (w 0x3409e811f0002 0x1a4404886d28077 0x247c29281af0356 0xb6c510857d0f7e) (w 0x4f4034803b01c6 0xc7452688f1001a 0x91c06380d50642 0xad41158075023e)) (q (w 0xc107400d8002 0x3ac19e804101f2 0x3ac03b81288077 0x40c10c409188c2) (w 0x19642cd862d087a 0x244063c9eb0cc6 0x125c13182d906e2 0x11840ea821b05fe)))))) (q (q (q (q (q (w 0xad403a811f0d62 0x1f1400684330002 0x54c11940d58016 0xc8c13c826104be) (w 0xcf404b831d149a 0x494347842511b2 0x3ce07c88550da2 0x113446283030295)) (q (w 0x22740e481268253 0x15c2f180b70062 0xfb41da861d0b1e 0x10b4345819b079a) (w 0x1a4094826306e2 0x1774416861901e6 0x198c32c86610b66 0x1f343e280d50aca))) (q (q (w 0x1d408f800b0ac6 0x3421980010456 0x98c1b880c68063 0xbd40488061092e) (w 0x1acc306846103aa 0x415a8075023e 0xc42be87c7001a 0x98c13b891e80af)) (q (w 0x21543698129067a 0x415a811f01f2 0x8ac018857d001a 0x13f44c4406180ae) (w 0x8f407440b7885a 0x101c1f680b7092e 0xdc4345819b079a 0x1f44006812904c6)))) (q (q (q (w 0x166c018857d0f8e 0x1964416862d0cc6 0x8ac2b286610c32 0x36030807500ae) (w 0x47c00682ed0001 0x126c06080428003 0xcf404b841b000e 0x47c13e80f9067e)) (q (w 0x2a7a006c0cf0002 0xcf416c82931042 0x27ac331859b0672 0x23140068075048e) (w 0x47c00588b3019e 0x39c01c4031827a 0x287c376848f0da2 0x243c003841b089e))) (q (q (w 0xc418582b90206 0x166c2fe87cd0142 0x231400689eb0cc6 0x91c09e88b3019e) (w 0xc600587d900ea 0x21c14d825f11dd 0x23443cf82710162 0x1da44c382ff02c2)) (q (w 0x23140068031026e 0x2c459811f019e 0x15744804031827a 0x284185826b0073) (w 0xcfc048833d05b2 0x47c00588b301f2 0x132c25180068087 0x15743a287bc80af))))) (q (q (q (q (w 0x2c2c3ab82ff05b2 0x27ac32d80570dda 0x256c131804309de 0x22cc01881d50252) (w 0x4f403a800b0fb2 0xdc0034031823e 0x1c2201bc8c51196 0xdc3698aa105d6)) (q (w 0x914462800d09de 0x4f403a80cf048e 0xcf2006c0310afa 0xcfc04882271066) (w 0x256c02b827d01f2 0x1b4a021c46103aa 0x6f406b897d0056 0x7b4091842f062a))) (q (q (w 0x17f427787d10bb6 0x196431686630b36 0x1d143df402b93d6 0xac30682eb0aba) (w 0x1bbc02189eb0cb6 0xa424b826300ae 0x11840ea812912b6 0xc42be800d0866)) (q (w 0x403a811f027a 0x1cdc00d87bc801b 0x112c029836b003e 0xc940f48103030a) (w 0x1bb41d182b90942 0x186419d89d90616 0x198416c81c10bfa 0x15943848a390cc6)))) (q (q (q (w 0x137406787d900ea 0x340a4800b048e 0x47c07c800104fa 0x69c1ca82228037) (w 0x270c23a8471086a 0x276409286ed0d1e 0x17c43f185b10c52 0xb6436887e10bd2)) (q (w 0x1d408f833b066a 0x52400584dd0fb2 0x1094417401f801a 0x6bc0d5868f0da2) (w 0x9c11740298fd6 0x76c29284c106ca 0xa43768027864a 0x1c08e849b003e))) (q (q (w 0x6c480820b099a 0x91c00587d9001a 0x3e4000827d019e 0x4ec113401b823e) (w 0x1d5c10282ff067a 0x413e800b0036 0x1bb200dc11f01f2 0x28429087e1148a)) (q (w 0x198c2cd8247023e 0x1d4006801b13d6 0x257200fc00b0fb2 0x12840d480af0ece) (w 0x52426e81010dda 0x1642a640298206 0x1bb44788525035e 0xa4191831d149a))))))) (q (q (q (q (q (q (w 0x185400f894f0712 0x198c32d85b30b36 0x27ac48484f1099a 0x137400d84ef0402) (w 0x408f80cf048e 0x2c00680750292 0x15942bc83a08037 0x2c3ec8075002a)) (q (w 0xe400ac00d04c6 0x7e00d800b0252 0x36c37681ab1441 0x11402986d114ea) (w 0x8141168855044e 0x9f407c801f0eae 0x2c0068001023e 0x47c13b8a54803f))) (q (q (w 0x4a400a875704c6 0x7c277801b001a 0xa02014c00b00ea 0xcd429c8209014e) (w 0x57406f402b8646 0x4a401586d101b6 0xa9406f40318eae 0x177401486ed0062)) (q (w 0x27ac0948663002a 0x6c00f84ef00d2 0x1d4000811f0016 0xd3401a4015801a) (w 0x166c3ff84350696 0x196c2b785fd0b66 0x130c2b287090cc6 0x28400a80750002)))) (q (q (q (w 0x1b4a00dc00d01c6 0xcec19a82d903f6 0x11cc369401f821a 0xc2c196837305aa) (w 0x15f408f818d003e 0x1094348401f8142 0x16c40fe8029824a 0x1f842f685f10a32)) (q (w 0xcec19a82d90da6 0x542be800d00ea 0x1bbc013811f01f2 0x45c08e849b003e) (w 0x38c00d87810416 0x15f400680cf048e 0x3e4000827d002a 0x275c20b401b823e))) (q (q (w 0x1e0200fc0f90bfa 0x7c33185650aba 0x3400d812904c6 0x28408f80150afa) (w 0x1bbc0d58abc8037 0x70453a82eb01b6 0x215411380530da6 0x3e400d8205052e)) (q (w 0x34000811f04fa 0x275a00dc0150afa 0x1bbc1aa8191128e 0x166c0df86d306fa) (w 0x47c05089eb0cc6 0x13bc00a857d001a 0xa200fc0750036 0x1464486854d0b56))))) (q (q (q (q (w 0x215436982eb0bda 0x38c16d87bf09e2 0x34000811f048e 0x1d400d80150afa) (w 0x215408f4027803e 0x57401e4029803e 0x27ac01486d301b6 0x6c00a857d004e)) (q (w 0x562013c00d00ea 0x10fc0d782c70b5e 0x123c25084b50dde 0x5d4003841b1226) (w 0xa407786d28053 0x38c16d87bf099a 0x13bc00080cf048e 0x3403a801b00d2))) (q (q (w 0x251c47882930506 0xa6c52680150afa 0xa608f801f004e 0x122c06881410ddd) (w 0x40c3698155017e 0x7a42d982c7024a 0xa44f582390cc6 0xa0c14d8947149a)) (q (w 0x542be811f004e 0x1d400d806909de 0x842006c01f001a 0x5607c833f023a) (w 0x6e006811f0002 0x17f417689d90141 0x2c3ec85650cc6 0x2409e801b09de)))) (q (q (q (w 0x7e03a811f001a 0x91c45a819703cd 0x196c3de806903ea 0x13bc2b286610c32) (w 0x34004813d0036 0x1bb4192824300ea 0x98a013c11f0016 0x196418580271422)) (q (w 0x4f400d84ef0aca 0x1d408f800d0012 0x25140e68676804f 0x1bd41d88827032e) (w 0x1a427780dd116a 0x42014c7bd0f9a 0x98c08a81730376 0x13bc00084c3065e))) (q (q (w 0x4f403a801b00d2 0x1f6408f800d0012 0x10dc19d40118016 0x91c00f8029004e) (w 0x186433185b30cb6 0x4409485650cc2 0x13bc00582ed0142 0x34004813d0036)) (q (w 0x341d58075023e 0x3bc55786d0803f 0x844347808d063e 0x7c14982a311e2) (w 0x2840088129048e 0x6c03484ef05da 0x34004813d00ea 0x24ba008c00b023e)))))) (q (q (q (q (q (w 0x26b404f401f8616 0x1cdc07081971212 0x12841d587bf0efa 0x4a4123801f0dde) (w 0x1a400084c30876 0x198c2fe80a10fa2 0xbb42b286610c32 0x6c27780110afa)) (q (w 0x47c0068009027a 0x13641bf400180ea 0x1b4c0b7833b0002 0x47c00680110afa) (w 0x6ac25586ee8003 0x15f40348a611442 0x4f400d84ef0022 0x1d408f800d0012))) (q (q (w 0x15f4000804d02f6 0x236a000c00d0022 0x1bbc19282930422 0x2409e894706aa) (w 0x28403a801b09de 0x414d800d05da 0x7e008857d023e 0x7c36980ef0099)) (q (w 0x1a42778001128e 0x2409e80750036 0x442be811f001a 0x3622e89ae8003) (w 0x51425a83e3000d 0x1a008c451114a 0xff4006814507fe 0x26ac00880cf08ba)))) (q (q (q (w 0x47c0db80f90a96 0x1ef200dc0010842 0x7e13387c51546 0x2a843df80990f8d) (w 0x94c281801f0afa 0x1c24783dd01fa 0x22940088145096a 0x33c1238451015a)) (q (w 0x2c01680a10842 0x6c08f80010722 0x1f1457c87bc803f 0x1efa013c6d104ce) (w 0x15f420487d100aa 0xffc12b84f7004e 0x15740a28057000e 0x11741fe800d146a))) (q (q (w 0xb4050801b003e 0x47c197800b0842 0x289a006c0010722 0x15f437787c7021a) (w 0x28406780ad0146 0x41c8800b005a 0x47c0068009027a 0x2394041400b8036)) (q (w 0xe0406c844114d2 0x2c27b81d90152 0x33c21084510036 0x47c00680090002) (w 0x400684d88003 0x9b403f822e8003 0xcf412787ee8017 0x119c235806a801b))))) (q (q (q (q (w 0x1a00dc1b70102 0x2344020401f8836 0xa607d82a0804f 0x1efa016c2791315) (w 0x2142018c795078e 0x1eea01ac1cb13a6 0x116c07640398aba 0x10e03d80f48083)) (q (w 0x7a022c5530689 0x7e0f78acb0086 0x1162a78045033d 0xa22026c45b054d) (w 0x1acc27081cb01c6 0x15fc3e387bf0d22 0x7bc02180071252 0x114c0a684750aa2))) (q (q (w 0x7c022854f033e 0x2a4a02ac29508ea 0x154022846d08f6 0x1562a78430808b) (w 0x1e8402cc5590259 0x18602287d7008a 0x188c3ad841b031d 0x2944003406b805e)) (q (w 0x2a5203ac4a11226 0x1ac228879105b6 0x7cc166407b8d5e 0x6e426d87bb0f22) (w 0x1a340e786f7005a 0x149c20d892905ee 0xbc311875b0926 0x27f40a1886e805b)))) (q (q (q (w 0x129414684a102ee 0x1abc071805d0d1a 0x2ac1c381628103 0x9045618075000e) (w 0x14a408e80bd094a 0x7842ba87c302ee 0x143c06982d909be 0x1eec1a580810b56)) (q (w 0xb422887910aae 0x11d4016c6af00f6 0x114096804500c2 0x157a030c0450fae) (w 0x11d4030845500d6 0xcac1834061808a 0x1e843f587550586 0x1ac0f08129087e))) (q (q (w 0x128437587d702ee 0xcbc357855f02b6 0xbc311800680eb 0x18403a855f0786) (w 0x1a32017c475008a 0x143c2d5805d1386 0x113422887a10f22 0x1b3c35782e3005e)) (q (w 0x11d4022806100ea 0x40c09b8378805f 0x18622a806a80bb 0x4b4022802f08ea) (w 0xbe02287d7008a 0x15a2022c1f10889 0x1004577406b84ea 0x14c1108b0080f7)))))))) (q (q (q (q (q (w 0x20e0628ab08103 0x23623d81290f41 0x1dac04187d50d9e 0x6bc3f54097805e) (w 0x27c42d86ea813f 0x1a343d088550eaa 0x11d404b89c30252 0xbc3b580f90d5e)) (q (w 0xdec346409f8fae 0x1e842268a691602 0x20c3ea86cf08f6 0x1dac357839108ea) (w 0x15bc48640a1805e 0x1e844ec80e30bee 0x28442a81290eaa 0x1f5c04f84a10dd6))) (q (q (w 0x1dac04187d50d5e 0x11d4381409f805e 0x148442a87548143 0x1e843eb837d0dd6) (w 0x25c3c886af0252 0x1dac0508791013e 0x8ec5264097805e 0x2794003409f915e)) (q (w 0x114c23a81ef0086 0x2343ea4043812e 0xbc3b58043001e 0xde22a8036805f) (w 0x7c021802f0d9e 0x2ea00fc4750086 0x53c0828195050a 0xbe0b480630112)))) (q (q (q (w 0xbac06d866b0555 0x4fc26789428087 0x185418587e68113 0x1abc3aa810d0672) (w 0x43430a85ab0ece 0x23635780e30eaa 0xfba04bc4a106e9 0x434021406380c6)) (q (w 0x1a3421281fc8087 0x1e8448581250f76 0x7c2b985190252 0x17c431485b105d6) (w 0x1f540df859b0cde 0x286357876b0106 0x1e4405081a10d9d 0xd2c52b40a18ed6))) (q (q (w 0x97402784350b92 0x1f9c1a988230ffe 0x276408683190bee 0x7c3eb80a10dd6) (w 0x1e4409487a101c6 0x9fc27d404f8d5e 0x97c130803f0186 0x236419e8323149a)) (q (w 0x16ac092403f884a 0x1abc06d8791121a 0x1f5442a86cf05d6 0x1d5401f868d0106) (w 0x13e3b580f9009e 0x3e40db80111355 0x13e3b5804f0842 0x1f0a050c21f0f3d))))) (q (q (q (q (w 0x146421282a30332 0x6fc2f6868d008a 0xdf43eb86cf06f6 0xb6c04687bb0dd6) (w 0x1f243aa81290f42 0x1a43b580830faa 0xba046c6af009e 0x16640bf8183016a)) (q (w 0x17bc2f885a10b62 0x1a40e58073055e 0xf5a017c2eb01b6 0x904003808904b2) (w 0x104c16984710096 0x12c405281a70352 0xa8c25083231172 0x6ac34686eb084a))) (q (q (w 0x18542ad81250206 0x5ec175890d0b56 0x2343b580830faa 0x1e8416d87bb01c6) (w 0x13c35787910252 0x2261be86ce8097 0x1b3c3c888550119 0x21fa025c76b0096)) (q (w 0x23608681d30ff6 0x2294210801104a5 0x12c281876b0152 0x14c4b187c28147) (w 0x10e0d58043011a 0x1384447801904b5 0xf84050401990a2 0xe0456081d912da)))) (q (q (q (w 0x147428d80190f86 0xe443e4801f0ae6 0xbac2108451071e 0x1eec04187d50d9e) (w 0x59c02187550fae 0x5fc0c1810b02d2 0x20b431f85990cde 0x17a42f785f10b36)) (q (w 0x28c3dd81cb055e 0x7c36782eb0356 0x114402780830faa 0x1dac05686eb0842) (w 0x12c1c787a101c6 0x10e02585550d5e 0x13e3eb804b8afe 0x23602185570abd))) (w 0x242c315859b1445 0x50c6af0f22 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(2,117658012811350),(3,14631420108),(4,12953264180),(5,8560194579840212541480),(6,106115624050728),(7,139102650900633),(8,130306558001353),(9,38387195256937462955843609),(10,127006545444904),(11,574473699875714457777005248644),(12,267919923943877410831120886434057815166252713464971277),(13,13490135080),(14,314467903544966815519147991081),(15,118205553811509),(16,62871669684270893469147278),(17,136903559970902),(19,7969849224387309518994),(20,959350843269857414),(21,571992983060761994493271728285),(22,42041865949038272936181896738001920053),(23,1393940871415108033477855227516201195475771409),(24,107602810561788808515723305),(25,75263528432284618715373593),(26,31133566403657354145243156),(27,14429692057),(28,136353737015396),(29,569517707924716391023269757081),(30,14295220324),(31,106115154444433),(32,9187446923243092648086),(33,9150553418050759557173),(34,6267579036338679225449395247194137),(35,7600914342913118437519),(36,62266579616683123390202000),(37,74961333600675674677248053),(38,136903627317288),(39,9150553418051095560245),(40,586846449257846766231025156228),(42,16711147585),(43,1004421478455279775),(44,1117009814100049985),(45,16711688345),(46,41210428966252470826189457309311606813),(48,9335169514965329715320),(49,84626320145663420233056273),(53,136903694819368),(54,972861642218987560),(55,9150490368207477612664),(56,110510113611816),(57,250085953045702788528489005064),(58,5030589769461988426142935851474997),(59,117108257103912),(60,963870386418819095),(61,1004416528169443464),(63,110510650499112),(64,614080224313370776626788507657),(65,139104865493112),(67,7379346223155702169641),(68,1116998821131255836),(69,4683326650489069047411050204173707599283388433),(70,9150616503082306961461),(71,1121514518138265747),(72,117110270533672),(74,614076595801589187452196012063),(75,118761685704863),(76,31133566480215799031472148),(77,118761148981407),(78,47522051017480196892684665266186100740),(79,869299743725166632),(80,41210124727623165838103531552177037341),(82,932349587141869713),(86,14430052511),(91,465557455375849714290480586975960029798425),(92,16712015912),(100,1072164276793168497290850508841),(101,972894629782560904),(102,7010478902823754031246),(108,1044962121573015688),(117,972894629782560915),(124,12953460776),(126,127008023060676),(127,614082641537667584993763958904),(136,12953551023),(140,119998505593084561550729220),(141,1071982619355644077),(146,10330505473189151449105),(148,1761493),(149,905329639114735656),(150,1135043454063018049),(154,12953567272),(156,75264044950195159594098772),(160,8117436684477735870612),(163,963870386419851397),(166,2040039),(182,389329884951174371177438964367626783047694),(183,106115556941876),(184,13208440771110232514630),(187,1117015317564457080),(188,1135037413527888044),(190,15532775520806256164884),(192,1135025867581939868),(195,1396163717401862175),(201,959378884239335556),(206,127005875159175),(207,16913473660),(208,106113543675944),(209,932349587141902486),(216,9187446902900583858229),(219,15638011944),(223,1387177408263856153),(225,51513832133292224438413696486705774617),(226,136896043286552),(227,1035927981531652233),(232,4685720709746108080148),(234,14899912857),(235,8486533710934493569077),(236,8523368657784785150085),(238,90718635196456),(239,309517654655852341340592898077),(241,117111142981785),(242,1396172513494884393),(245,4611924725152235044872),(252,1044961021927202980),(253,18135842788718783878053908),(255,96218475716648),(257,1022613430278222710361074950169),(258,127005875298344),(259,127004801294376),(261,125907840278568),(262,76170517971993845298725020),(266,954848893110493205),(267,623991299749632836744430034969),(274,31133566489222998286213145),(275,1044931881714614312),(278,1040432131048800296),(279,1044931881580167208),(283,37782658488106155097006109),(287,93695551328666361425813529),(292,1387177408666705940),(297,8707908164362255843521),(298,12819341489),(306,6004321182859828938078344638955526),(308,124825465155388385798840342),(313,8597218685024631701641),(317,7969948288735704571957),(318,15638257704),(319,131402243891334),(328,1896075923242672198),(330,16711868456),(332,846825948168123464490605592598),(335,9298019304593834606645),(338,89467631891887675096342536),(339,16711876648),(343,11363757328497979400217),(363,14698487961),(365,3726625148993387438105),(374,12953509940),(380,106115557072948),(383,12953551031),(388,9298010295745312423989),(395,8376949633909195151582347344945156),(404,1040432130981879958),(409,116561655029832),(418,116556621840449),(425,10330505473188882989061),(427,1135037413527748797),(429,2039860),(432,16711688264),(435,108206203155103788065808425),(436,1026937276964839556),(445,4611924725152235003912),(450,127007083143303),(455,14430150857),(468,66498890031626076663390340),(469,1876020),(473,564564738362135384879714967593),(477,8322482228),(492,14899937485),(504,564561109960881122918252380185),(517,1824002384541089808),(518,1387177408263987241),(521,1135011021691519029),(544,574473095154568256077478568134),(551,118761685885087),(577,999919528094982301),(580,139102448975956),(597,12953313332),(613,120411020501151),(620,1744948),(634,2029312998639262662664),(637,130857722978449),(638,1387137825039917061),(639,8117540287059971874949),(650,972894628037730454),(661,1182055203657258123062764038749078108659400708),(662,1135037413527748780),(666,1648378493358686254),(669,131407076245678),(682,1117010918578036856),(687,138555109081153),(715,3514711),(716,3514653),(717,3547445),(718,1873515038850056200),(726,3449113),(728,3514649),(731,84930433299070833855250452),(733,16979525716),(735,3514655),(745,118210788843673),(747,12953452605),(748,3481897),(751,1040453574210543817),(766,3547447),(775,1040449724912705683),(779,3481929),(787,12581147876616525348872),(790,3383639),(792,572004986129932319),(799,3481957),(803,136347764326487),(805,3481959),(824,3383679),(832,139104865665144),(833,116560447070262),(842,136353804877944),(859,2072663),(892,1387164214594281513),(895,13208364209366676987945),(901,1117014217918627960),(922,127008962633926),(930,1878056573977665577),(936,7181353014),(941,1117012568181407864),(952,9150409303414520447096),(959,1116972980930379896),(982,49183545467196757096742478844696510468),(1007,28412966809682178847457288),(1008,1387155418501259289),(1009,3383607),(1016,118211393167510),(1030,14899814553),(1033,118761551274129),(1040,1387155418501259293),(1041,3416373),(1045,16711139412),(1046,3383655),(1059,972888030699503761),(1063,117108257226888),(1066,12953510045),(1068,106114683756605),(1080,257515709381291294091886379016),(1089,136904768675993),(1092,26296424243129542303227924),(1093,130857454641328),(1097,986407080079646870),(1106,14430101705),(1107,1044953874296242312),(1108,2040009),(1119,106114684649631),(1120,14899937487),(1122,14497276111),(1127,11437553343881332318233),(1128,118757524684933),(1138,127558852092039),(1144,12953534641),(1148,14765719759),(1153,26296424243129542303277076),(1158,229252201357332),(1159,120411020517526),(1161,14899847325),(1165,106114684666013),(1168,227053312335894),(1171,1040435979809448071),(1193,122060287942813),(1195,99135754586070623149301765),(1197,14497259725),(1198,106115624304785),(1206,574473094970082798742581878982),(1211,9150566960191495512184),(1219,14429708441),(1228,127555160875089),(1234,33249297426092078395867158),(1236,1860047126223708230),(1237,129757942980784),(1247,122060556394697),(1249,14899970193),(1250,5030587289350263811487800436637816),(1254,8560329700476840386693),(1259,12953452607),(1260,1396185707164459033),(1263,16712007895),(1264,16711868617),(1279,9150634525732254580777),(1285,586853704731496090487578239174),(1287,8412399899736201928725),(1288,1860034479021023257),(1293,954848886466486293),(1304,16712007893),(1306,14295834781),(1310,14765596825),(1313,14765695177),(1318,106115691372716),(1326,9150287705672744869909),(1329,9150301217023463555192),(1331,1117014217448464504),(1332,14765719697),(1333,1117015316825890936),(1338,106114684592287),(1341,1139547059999326328),(1342,1116998269227999352),(1343,136347831435329),(1344,136352327770232),(1350,1117013668363755640),(1370,9150454360303662465054),(1374,18135842811238431282331656),(1376,128108607766600),(1380,13134568225872583925796),(1385,3800421132487614603289),(1391,9150575966840859910264),(1408,9150485859658302169097),(1409,105015575683230),(1410,1062972121566273712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2842dd804f0fa9 0x7c367808d0f76 0xb43d0404f8086 0x13c02184910ab2) (w 0x26fa027c0430abe 0x13c4528a7b00ea 0x12c3ea40758086 0xb2025c7d700ea)) (q (w 0xe3c3d080430922 0x1f5c096804f0096 0xd9c2e9402d8086 0xcfc581829e8087) (w 0x3c07c833d130e 0x15dc02186ea8097 0x1f8c41681e50632 0x12c27388210bd2))) (q (q (w 0x1b3c17587910eaa 0x1f5c3e181290f42 0x1dac016800f0faa 0x13e04a86ea8087) (w 0xb422a82b5012e 0x113c449820c80eb 0x3c22a84a10262 0x15ec24b83d8811b)) (q (w 0x134c487852f000e 0xadc15c81e90206 0x1f5c04686eb0632 0x1eec3f1867109e2) (w 0x12c41082370bd2 0x1e8403a87550086 0x1f54462812905d6 0xb43b58455001e)))) (q (q (q (w 0x29ea021c7910d9e 0xb422a8061118a 0x182021c0430abe 0x59c00c404b94f6) (w 0x60c128816b02d2 0x18fc2cc8ac902fe 0x17bc2f88351105a 0x39c15880350bd2)) (q (w 0x211c34640198396 0x643aa81ad026e 0x75c17587bb0132 0x1bac3ad801b0faa) (w 0x2b416b800f118a 0xb422c87c9003e 0x10c1c787a101ce 0x3e3eb87c30d9e))) (q (q (w 0xb402e87f10095 0x10c1c787a10d9e 0x1f5c007876b025a 0xe140ec877e801f) (w 0x1164210800f0c1e 0x1e82007c02d0086 0xdc0074019809e 0x189c21a400f805a)) (q (w 0x17f40f881c2805b 0x27c00640358b36 0x7c432684c8801b 0x24342ce4035806a) (w 0x13f4083852a806f 0x13d4299840d0492 0x1a40f88035008a 0xa54007403581c6))))) (q (q (q (q (w 0x89c0e3822e8087 0x12e2a9800e808b 0x7143da82db0f35 0x4c3d2404f829a) (w 0xd43cc401385b6 0x153c0cf87b70f7e 0x4e1b0804f0026 0x1cc3438283007d)) (q (w 0x1b140d582eb005e 0x25c42a86e1042a 0xd8403487990e92 0xbe229843b0ea2) (w 0xfc40d582eb006d 0x1d3404b88550dca 0x67c01782db141e 0x1a400984530a9e))) (q (q (w 0x14042a984db06c2 0x1a6c42a86928027 0x153c0cf801d046e 0x4c35986a70d46) (w 0xd842808553009e 0x10c007801f13be 0x15442a983b28027 0x4e021800f0026)) (q (w 0x1e543d282db0f7d 0xa542a8804b00aa 0x1ac200fc013001e 0x7c359854f0afe) (w 0x3c4f0800f0026 0x15a413981608027 0x1d8c00e8743026e 0x1d943b7875f0aa2)))) (q (q (q (w 0x16c22d814d0eba 0x76026855300aa 0x10413d88d10361 0x20b40648759026e) (w 0xc43df86430c72 0x1f1c3e887a50aa2 0x5340268553003a 0x220a00ec08f08b6)) (q (w 0x3c009801d0a0e 0x2c040da8150801f 0x36c0fd40138d1a 0x3c32387ae803b) (w 0x248442c82aa803f 0x5542d585a91046 0xedc2088ade805f 0xd658081ea8063))) (q (q (w 0xd401bc2a3007d 0x215436740358d5e 0x26a201ac755006a 0x17a42bb857904d2) (w 0x36c17581bf1112 0x20453589c28083 0x233c4d240439602 0x1eec31984df0bfa)) (q (w 0x2b7c24b820b0532 0x1abc56983710962 0x12e00787af0f22 0x106c53584830eb5) (w 0x1b3c24580310096 0x1e441b886af0082 0x1f5c01a800f0f5e 0x1f0c2ac87d50ed6)))))) (q (q (q (q (q (w 0x17c2bc8316806b 0x6fc0f588890bd2 0x10c017404185d6 0x3e402086cf0916) (w 0x1adc3ea84c30f22 0x1abc3aa800f0f5e 0x1a40f58088805f 0x222020c6af0f22)) (q (w 0x1f5a021c6af01b6 0x1f540208043005e 0xbe00787af0d6e 0x1abc15781cb0071) (w 0x3c3d786b70faa 0x12201cc5ab1046 0x23c40a0803101fe 0x3c015848b0546))) (q (q (w 0x36c01c81548057 0x4d4034802b0d9e 0x1dac01a802f0646 0x1e82017c6af0f22) (w 0x1ebc0178035884e 0x1a41bd402f801e 0x104c29d888a8073 0x1574151895d13fe)) (q (w 0x29438589c314d6 0x1abc36780390d1a 0xe63c880830faa 0x2da020c9131389) (w 0x166c316882d02e2 0x146425d86430c72 0x1eec4ff81cb04a6 0x1f5c1e5841b0aba)))) (q (q (q (w 0xc4020849714d6 0xdc427380390916 0x1e443d787c90f86 0x492018c6af001e) (w 0x59423a81b50b6e 0x2940d184b10d1a 0x1abc06d84110946 0x6a40fc8a6a8073)) (q (w 0xca43dd80af09e2 0x2af40e081cb124e 0x1abc06d868d036a 0xdb4205404185d6) (w 0xd3c4ab85d1073e 0x176430b87ad04ca 0x72c27682af0bde 0x29ac1e5855d0f76))) (q (q (w 0x1c2c02080b31386 0xac36782eb0072 0x4d403480310986 0x40c3c880830faa) (w 0x1d5419181090226 0x1ebc357802f022a 0x3c34a876b001e 0xbe00786948057)) (q (w 0x290c22e809b0e15 0x1f5a015c02b005e 0xdc401586eb0c62 0x72018c00f0f5e) (w 0xc43c8401d85d6 0x4c10185a88063 0x215401f86cf01b6 0x43c3e180310eaa))))) (q (q (q (q (w 0x3c3d7802b0dd6 0x1dac07c87910d5e 0x8c4137816c8027 0x4642da86510a6a) (w 0xd4c216842f0af6 0x16a42df85970cea 0xdb450885fb0bfa 0x18c400e831913b2)) (q (w 0x212018c499021e 0xfc113802511ca 0xc43aa8205045a 0x4c261827d0fae) (w 0x1abc00787af01f2 0x20c3ea802b0dd6 0x1f5a009c7910ed6 0x1bac3aa8ad30062))) (q (q (w 0x1abc00787af0056 0x1e443b580830faa 0x43c00e40138026 0x3c3d7802b0dd6) (w 0x1abc3b580830faa 0x4c42a876a804b 0xd2009c0250d9e 0x743678025946a)) (q (w 0x1ebc01586eb021e 0x20c3ea86af001e 0x1c2a009c0130ed6 0x3c340401d8802) (w 0x7e53f801e8057 0x1bc06540138026 0xa201cc46301d6 0x298c036815f01e2)))) (q (q (q (w 0x12d2014c07708c2 0x1dc07b884f0752 0xd2020c4610916 0x3c3d78b030052) (w 0x20c19e82d10612 0x1dac00980f9067e 0xa402080348053 0xa6009800f0f5e)) (q (w 0x132c25a88f912ed 0x7e00f80288083 0x1e8409a80951569 0x7c15a80130122) (w 0x1e4401587d51502 0x7c00d8012803f 0x46c00e80208037 0x14bc151842514d2))) (q (q (w 0x2742bd87bb0d1a 0x16fc33a86f9081a 0x17ec2fe80e51046 0xc640c389030bee) (w 0x125c53586eb0242 0x256c3ea81d505d6 0x3c3d787c90106 0x1b3c00984610036)) (q (w 0x7e02c876a803b 0x14543aa8021803a 0x64a014c01308c2 0x11844ad8041028e) (w 0xa401081e30916 0x1f5c0098755001e 0xa600787af006a 0x3c3d784610069))))))) (q (q (q (q (q (q (w 0x15744ff40418026 0x293412a82610a8a 0x14ec04a87a10076 0xad454688f90dd6) (w 0x4c17f801b0082 0xd2021c7910052 0xa400787af0076 0x12a4582403b8026)) (q (w 0x2543d081d50e16 0x293412a86eb04c2 0x104c021803b0646 0x1f542bf876b05fe) (w 0x4c00787af0d6e 0x1f5c0208029056a 0x674043403b8f22 0x6406584ff0ee2))) (q (q (w 0xad43c8801b151a 0x175200cc0130052 0xd5c2a482a50e8a 0xffc1fc87350f76) (w 0x7544ad870b0952 0xa417f87910036 0x10400c802f0026 0x1ebc35b87d505d6)) (q (w 0x6c3468067001e 0x1adc3ea8a7d0f22 0x663eb800f0f5e 0x6400dc03714f9) (w 0x1f5c01d86b70faa 0x1b3c014800f0f5e 0x6442a801e8033 0x3c3d780350052)))) (q (q (q (w 0x33401340198fae 0x4bc191815f008e 0x1dac00e8034803f 0x1a043ea87af0afe) (w 0x29f2013c7d7001e 0x1d5440684a3003e 0x3c34087d5004e 0x1f5c009801908ce)) (q (w 0xe400e8754803f 0x1dac16b84a70302 0x203401587d50afe 0x4c00c8467003e) (w 0x64012800f0fae 0xd200ec00f0f5e 0x1ebc3eb87550042 0x1a043ea801b001e))) (q (q (w 0x6e3eb800f003a 0x28f4151807b14cd 0x1f42bf876b101a 0x7434087d50032) (w 0x3c3eb801b0026 0x71408a874e8027 0x16c3af4019829a 0x14352401b8d46)) (q (w 0x76232806a800b 0x4c00785530f2d 0x22fc11a8044803f 0x1f8c4ec86e314ea) (w 0x53415a87e10bd2 0x1d8407c87b30172 0x175c00f800f0026 0x3c3b080f90e96))))) (q (q (q (q (w 0x1944cc802c8043 0x137c17581df08f6 0x1e9c36386890696 0x842a8800d007e) (w 0x1ea43b0836101f2 0x38c0078023029a 0x15fc00980b9003e 0x1ecc009800f0046)) (q (w 0xcc1b0400d801e 0x10cc00780130ec2 0x8c2bf800d003e 0x3c3d98013001e) (w 0x7e2a78012801b 0x286a010c9d71111 0x175c37080210342 0x1e6c1b880f90c62))) (q (q (w 0x4c1b0800d029a 0x8e2a881388043 0x8c3a480210f49 0x3c153801d08be) (w 0x28c43af401d8026 0x109c00980b9003a 0x154c009401d801a 0x7c0cf83450043)) (q (w 0x3200ec013003a 0x7600e8025884e 0x117c4ad805712a5 0x7ac3cd86e70d96) (w 0x1d3c00c84270062 0x3400f821700d2 0x6600e8013029a 0x125c203845f0965)))) (q (q (q (w 0x109c3ef88710e92 0x2b4c1b884e700d2 0x15c4608006803f 0x1e22f895b0996) (w 0x3c00f80790d06 0x4c006801d15a6 0x1af4409867e803f 0x1c36c81ab035e)) (q (w 0x2b4c00f868308be 0x4c006801d0032 0xd84454875c800f 0x4a003c013000e) (w 0x1e003801980aa 0x1c009814d0f8d 0x7c5698758803f 0x9e003801d001a))) (q (q (w 0x3401e82250eb1 0x1e00f801d000e 0x9c00388a90665 0x8a003c00d0026) (w 0x1c0098391084e 0x1e010800f001a 0x1c1b084270ebd 0x64010800d0026)) (q (w 0x1c4158012800f 0xd140cf4007804a 0x4c010801b0912 0x109c002400d800e) (w 0x4003800f001a 0x1e07c854a800b 0xeaa006c00506b5 0x43eb400f800a)))))) (q (q (q (q (q (w 0x6600282f88027 0xeea00dc00509b1 0x14176401d800a 0x86002816e803f) (w 0x22011c0050955 0x140ee4009800a 0x160028014804b 0x1f0a00ac00d0d5d)) (q (w 0x7fc0954027801a 0x14dc4ff402980e2 0x1c4103812a8057 0xa400b83ae805b) (w 0xc0388383005a 0xe00781b701f2 0x1534012827f00a1 0x108c005854b0006))) (q (q (w 0xe07c81b700fe 0x3c000800d0f75 0x42bf801c8017 0x10840db8006802f) (w 0x645818336800f 0x24006876a8033 0x2600b8001002a 0x3e401081111235)) (q (w 0x76000801c802b 0x125c3e182910115 0x26fc1e5836b0702 0x1a340bc852d1416) (w 0xc00c89ab0a5e 0x15ac07c81b7000e 0x108422887c9056a 0x1e842aa86cf08f6)))) (q (q (q (w 0x2b43758319071e 0x4427d4007801e 0x1bfc031852f0d1a 0x17e42fd864b0b62) (w 0x155452e8421047e 0x4340a4838f0f42 0x22a008c0ad0dd6 0x53c24b868d0b5a)) (q (w 0x177c012c3cb14d2 0x3644b6844100a6 0x440138ac10702 0x6ac0868319000e) (w 0x1b3c52e86eb08f6 0x15fc3b58555015a 0xe3c22884210f42 0x3c3e481490722))) (q (q (w 0x1e8452e81d0800f 0x5437586cf0036 0x2762008c1490046 0x55c014c5a90fc6) (w 0x552016c10d00d2 0x5da014c10d0052 0x1094258818b0126 0xac2a6402f8042)) (q (w 0xbc533817909f6 0x1094010895d1606 0x34452e800f0546 0xb40d7868d0052) (w 0x524375801b0f42 0x4403482b50ad6 0x1c3c880170ed6 0x40058009003a))))) (q (q (q (q (w 0x400b876b0046 0x7c3b54007801a 0x43aa80118afe 0x1e0068007003a) (w 0x542aa84ed0f21 0x1c005801d14fa 0x5f404540158002 0xf2c1ef8497114e)) (q (w 0x297423d868d095a 0x1e8400181790a5a 0xe3c22884211356 0x6ac3e4856b0292) (w 0x3c07c86cf0dd6 0x137c00280268007 0x3e400c80030f22 0x1dac18c810d09b6))) (q (q (w 0xe37587550afe 0x177c52e847b0049 0x1e841b4844100a6 0x27341c080d901fa) (w 0x9c1c784510842 0xc27684e10f22 0x5243aa810d0632 0x1bac0d587c909b6)) (q (w 0xe008800f0d9e 0x54001802314f9 0x2c00e80010012 0x1c26d89df000e) (w 0x400687ae8007 0x6c3d040038006 0x340018001084e 0xd0026)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z969,(R u101 Z1999 101),Z3602⟩,⟨Z187,Z1180,(R u112 Z2359 112),Z3903⟩,⟨Z510,Z1541,(R u120 Z2684 120),Z4001⟩,⟨Z696,Z1799,(R u64 Z3271 64),Z4100⟩⟩,⟨⟨(R u65 Z62 65),Z1027,(R u120 (R u112 Z2054 112) 120),Z3670⟩,⟨Z309,(R u120 Z1227 120),(R u112 Z2415 112),Z3928⟩,⟨Z531,Z1584,(R u120 Z2790 120),Z4029⟩,⟨Z767,Z1846,Z3395,Z4121⟩⟩,⟨⟨(R u65 Z116 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2205,Z3782⟩,⟨Z402,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2590 u113 113),Z3948⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),(R u120 Z2904 120),(R Z4049 u127 127)⟩,⟨Z883,(R u101 Z1895 101),Z3467,Z4149⟩⟩,⟨⟨Z157,(R u85 Z1111 85),(R u112 Z2262 112),Z3863⟩,⟨Z474,Z1511,Z2651,Z3970⟩,⟨(R (R Z616 u80 80) u92 92),Z1754,(R u122 (R u121 Z2982 121) 122),Z4069⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),Z3521,(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z980,Z2018,Z3620⟩,⟨Z258,Z1199,(R u112 Z2367 112),Z3908⟩,⟨Z516,Z1551,(R u120 Z2691 120),Z4013⟩,⟨(R Z720 u80 80),Z1811,Z3319,Z4106⟩⟩,⟨⟨(R u65 Z67 65),Z1038,(R u57 (R u41 Z2070 41) 57),Z3713⟩,⟨Z346,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u112 Z2463 112),Z3933⟩,⟨Z541,Z1596,(R u120 Z2794 120),Z4034⟩,⟨(R Z775 u80 80),Z1857,Z3432,Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1080 21),(R (R Z2220 u105 105) u123 123),Z3787⟩,⟨(R u1 Z408 1),Z1447,(R (R Z2616 u49 49) u59 59),Z3953⟩,⟨Z565,Z1724,(R (R u120 Z2909 120) u128 128),Z4054⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z3495,Z4156⟩⟩,⟨⟨Z161,(R u21 Z1133 21),(R u112 Z2268 112),Z3874⟩,⟨Z479,Z1518,Z2661,Z3976⟩,⟨Z621,Z1763,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4074⟩,⟨Z936,Z1958,Z3563,Z936⟩⟩⟩,⟨⟨⟨Z35,(R Z988 u81 81),(R u120 (R u112 Z2045 112) 120),Z3645⟩,⟨Z287,Z1216,(R u112 Z2371 112),(R Z3917 u127 127)⟩,⟨Z520,Z1565,(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨Z727,Z1818,Z3325,Z4111⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1050 21),(R u57 (R u41 Z2083 41) 57),Z3722⟩,⟨(R Z352 u69 69),(R (R Z1314 u28 28) u58 58),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3938⟩,⟨Z545,(R Z1627 u28 28),Z2823,Z4039⟩,⟨Z783,Z1869,Z3437,Z4131⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1086 21),(R u112 Z2254 112),Z3821⟩,⟨Z459,(R u85 Z1475 85),(R (R Z2641 u113 113) u123 123),Z3959⟩,⟨(R Z587 u44 44),Z1729,(R u122 (R u121 Z2974 121) 122),Z4059⟩,⟨Z903,(R u37 Z1911 37),Z3505,(R Z4160 u127 127)⟩⟩,⟨⟨Z177,(R u85 Z1156 85),(R u101 Z2311 101),Z3880⟩,⟨Z489,Z1527,(R u120 Z2674 120),Z3981⟩,⟨Z647,Z1773,Z3178,Z4080⟩,⟨Z945,(R u37 Z1971 37),Z3569,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1013 u28 28),(R u120 Z2049 120),Z3658⟩,⟨(R Z296 u69 69),Z1222,Z2401,Z3923⟩,⟨Z525,Z1572,Z2753,Z4024⟩,⟨Z747,Z1841,Z3337,Z4116⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1064 85),(R Z2165 u105 105),Z3775⟩,⟨Z375,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2562 u49 49) u58 58),Z3943⟩,⟨Z550,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2839 120),Z4044⟩,⟨Z794,(R u101 Z1890 101),Z3454,Z4143⟩⟩,⟨⟨Z150,(R u85 Z1107 85),Z2258,Z3858⟩,⟨Z470,Z1500,(R (R Z2646 u113 113) u123 123),Z3965⟩,⟨(R (R Z591 u28 28) u44 44),Z1750,(R u122 (R u121 Z2978 121) 122),(R Z4064 u127 127)⟩,⟨Z921,(R u101 Z1933 101),Z3512,(R Z4167 u127 127)⟩⟩,⟨⟨Z182,(R u85 Z1168 85),Z2347,Z3896⟩,⟨Z499,Z1537,(R u120 Z2680 120),Z3990⟩,⟨(R Z670 u69 69),Z1785,(R u64 Z3221 64),Z4090⟩,⟨Z957,(R u101 Z1995 101),Z3577,Z957⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z970,(R u101 Z2000 101),Z3610⟩,⟨Z188,Z1182,Z2362,Z3905⟩,⟨Z512,Z1542,(R u120 Z2685 120),Z4003⟩,⟨Z697,Z1800,(R u64 Z3277 64),(R Z4102 u127 127)⟩⟩,⟨⟨(R u65 Z63 65),Z1034,(R u120 Z2056 120),Z3689⟩,⟨Z334,(R u120 Z1228 120),(R u112 Z2417 112),Z3929⟩,⟨Z532,Z1585,(R u120 Z2791 120),Z4031⟩,⟨(R Z771 u80 80),Z1849,Z3399,Z4122⟩⟩,⟨⟨(R u65 Z117 65),Z1076,(R (R Z2217 u105 105) u123 123),Z3783⟩,⟨(R Z403 u80 80),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2594,Z3949⟩,⟨Z559,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2906 120) u128 128),Z4050⟩,⟨Z894,(R u101 Z1896 101),Z3475,Z4151⟩⟩,⟨⟨Z158,(R u85 Z1112 85),Z2264,Z3864⟩,⟨Z475,Z1512,Z2655,Z3971⟩,⟨(R (R Z617 u80 80) u92 92),Z1755,Z3052,Z4071⟩,⟨(R Z931 u81 81),(R u101 Z1939 101),Z3522,(R Z931 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z982,(R (R Z2035 u48 48) u56 56),Z3632⟩,⟨Z261,(R Z1206 u56 56),(R u112 Z2368 112),Z3913⟩,⟨Z517,Z1553,(R u120 Z2692 120),(R Z4015 u127 127)⟩,⟨(R Z723 u80 80),Z1813,Z3321,Z4107⟩⟩,⟨⟨(R u65 Z68 65),(R Z1039 u92 92),(R u57 (R u41 Z2074 41) 57),Z3715⟩,⟨(R Z347 u69 69),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u112 Z2472 112),Z3934⟩,⟨Z542,(R Z1603 u127 127),(R u120 Z2795 120),Z4035⟩,⟨Z778,Z1865,Z3433,Z4127⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1081 21),(R (R Z2222 u105 105) u123 123),Z3789⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R (R Z2618 u49 49) u59 59),Z3954⟩,⟨Z567,Z1726,(R (R u120 Z2910 120) u128 128),Z4055⟩,⟨Z898,Z1905,Z3498,Z4157⟩⟩,⟨⟨Z172,(R u21 Z1140 21),Z2269,Z3875⟩,⟨Z484,Z1519,Z2662,Z3978⟩,⟨Z622,Z1765,Z3158,Z4076⟩,⟨Z941,(R u37 Z1959 37),Z3564,Z941⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z989,(R u112 Z2046 112),Z3651⟩,⟨Z288,(R u120 Z1217 120),Z2375,Z3918⟩,⟨Z521,Z1566,(R u37 (R u21 Z2716 21) 37),Z4021⟩,⟨Z734,Z1822,Z3327,Z4112⟩⟩,⟨⟨Z88,(R u21 (R Z1059 u5 5) 21),Z2117,Z3724⟩,⟨Z353,(R (R Z1335 u89 89) u92 92),(R (R u112 (R Z2486 u80 80) 112) u128 128),(R Z3939 u127 127)⟩,⟨Z546,Z1634,Z2824,Z4040⟩,⟨Z785,Z1870,Z3439,(R Z4132 u127 127)⟩⟩,⟨⟨Z141,(R u85 Z1103 85),(R u112 Z2255 112),Z3823⟩,⟨Z462,(R u85 Z1481 85),(R (R Z2642 u113 113) u123 123),(R Z3960 u127 127)⟩,⟨(R (R Z588 u28 28) u44 44),Z1732,(R u122 (R u121 Z2975 121) 122),Z4060⟩,⟨Z904,(R u37 Z1913 37),Z3508,(R Z4161 u127 127)⟩⟩,⟨⟨Z178,(R u85 Z1157 85),(R (R Z2325 u105 105) u125 125),Z3881⟩,⟨Z496,Z1529,Z2676,Z3983⟩,⟨Z648,Z1774,(R (R Z3183 u58 58) u61 61),Z4082⟩,⟨Z946,(R u101 Z1985 101),Z3570,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1014 u28 28),(R u120 (R u112 Z2051 112) 120),Z3661⟩,⟨(R Z298 u69 69),(R u120 Z1223 120),(R u112 Z2409 112),Z3924⟩,⟨Z528,Z1577,Z2770,Z4026⟩,⟨Z748,(R Z1842 u44 44),Z3339,Z4117⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1066 85),Z2170,Z3776⟩,⟨Z378,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2563 u49 49) u58 58),Z3944⟩,⟨Z554,(R (R Z1656 u80 80) u128 128),(R Z2858 u127 127),Z4045⟩,⟨(R Z801 u48 48),(R u101 Z1891 101),Z3456,Z4145⟩⟩,⟨⟨Z151,(R u85 Z1108 85),Z2259,Z3859⟩,⟨Z471,Z1501,Z2647,Z3966⟩,⟨Z593,Z1751,(R u122 (R u121 Z2979 121) 122),Z4066⟩,⟨Z922,(R u101 Z1934 101),Z3514,Z922⟩⟩,⟨⟨Z183,(R u85 Z1169 85),Z2348,Z3897⟩,⟨Z500,Z1538,Z2681,Z3993⟩,⟨Z671,(R Z1791 u33 33),(R (R Z3237 u59 59) u61 61),Z4093⟩,⟨Z959,(R u101 Z1996 101),Z3578,Z959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z971,Z2009,Z3613⟩,⟨Z189,Z1188,Z2365,Z3906⟩,⟨Z513,Z1545,(R u120 Z2686 120),Z4006⟩,⟨(R Z718 u80 80),Z1801,Z3317,Z4103⟩⟩,⟨⟨(R u65 Z64 65),(R Z1036 u92 92),(R u120 (R u112 Z2057 112) 120),Z3694⟩,⟨Z335,Z1288,Z2421,Z3930⟩,⟨Z534,Z1587,(R u120 Z2792 120),Z4032⟩,⟨(R Z772 u80 80),Z1852,Z3417,(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1077 21),(R Z2218 u105 105),Z3784⟩,⟨(R Z404 u80 80),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2604,Z3950⟩,⟨Z560,Z1712,(R (R u120 Z2907 120) u128 128),Z4052⟩,⟨Z895,(R u101 Z1898 101),Z3488,Z4152⟩⟩,⟨⟨Z159,(R u21 Z1130 21),(R u112 Z2266 112),Z3866⟩,⟨Z476,Z1513,Z2656,Z3973⟩,⟨Z618,Z1760,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4072⟩,⟨(R Z932 u81 81),(R u101 Z1940 101),Z3524,(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z983 u81 81),(R u112 Z2042 112),Z3635⟩,⟨(R Z270 u5 5),Z1213,(R u112 Z2369 112),Z3915⟩,⟨Z518,Z1560,Z2693,Z4017⟩,⟨Z724,Z1814,Z3322,Z4108⟩⟩,⟨⟨(R u65 Z69 65),(R Z1040 u92 92),(R u57 (R u41 Z2076 41) 57),Z3716⟩,⟨(R Z348 u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R u112 Z2482 112) u128 128),Z3935⟩,⟨Z543,(R Z1605 u127 127),Z2804,Z4037⟩,⟨Z779,Z1866,Z3434,Z4128⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R u112 Z2250 112),Z3792⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),(R Z2619 u59 59),Z3956⟩,⟨Z570,Z1727,(R (R u120 Z2911 120) u128 128),Z4057⟩,⟨Z899,(R u37 Z1906 37),Z3500,Z4158⟩⟩,⟨⟨Z175,(R u21 Z1144 21),Z2273,Z3876⟩,⟨Z486,Z1520,Z2663,Z3979⟩,⟨(R Z643 u5 5),Z1770,(R u64 Z3173 64),Z4077⟩,⟨Z943,(R u37 Z1961 37),Z3566,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1005,(R u120 Z2047 120),Z3653⟩,⟨Z289,Z1219,Z2380,Z3920⟩,⟨Z522,Z1570,(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨Z735,Z1834,Z3328,(R Z4113 u127 127)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),Z3756⟩,⟨Z369,Z1341,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3940⟩,⟨Z547,(R (R Z1653 u80 80) u92 92),(R Z2829 u56 56),Z4042⟩,⟨Z788,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3445,Z4141⟩⟩,⟨⟨Z147,(R u85 Z1104 85),(R u112 Z2256 112),Z3830⟩,⟨Z463,(R u85 Z1487 85),(R Z2643 u113 113),Z3963⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1734 u33 33),(R u122 (R u121 Z2976 121) 122),Z4062⟩,⟨Z906,(R u37 Z1915 37),Z3509,Z4165⟩⟩,⟨⟨Z180,(R u85 Z1166 85),Z2329,Z3886⟩,⟨Z497,Z1530,(R u120 Z2678 120),Z3985⟩,⟨Z654,Z1775,(R (R Z3208 u125 125) u128 128),Z4084⟩,⟨Z954,(R u101 Z1986 101),Z3572,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1015 u28 28),(R u112 Z2052 112),Z3665⟩,⟨Z305,Z1225,(R u112 Z2412 112),Z3925⟩,⟨Z529,Z1580,Z2771,Z4027⟩,⟨Z749,(R Z1843 u44 44),Z3341,Z4118⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3778⟩,⟨(R Z400 u80 80),(R (R Z1366 u28 28) u59 59),(R (R Z2565 u49 49) u58 58),Z3945⟩,⟨Z555,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2889 120),Z4047⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z3463,Z4146⟩⟩,⟨⟨Z155,(R u85 Z1109 85),(R u112 Z2260 112),Z3861⟩,⟨Z472,Z1506,Z2649,Z3968⟩,⟨(R (R Z612 u80 80) u92 92),Z1752,(R u122 (R u121 Z2980 121) 122),Z4067⟩,⟨Z923,(R u101 Z1936 101),Z3515,Z923⟩⟩,⟨⟨Z185,(R u85 Z1170 85),(R u112 Z2356 112),Z3901⟩,⟨Z501,Z1539,Z2682,Z3995⟩,⟨Z680,Z1796,(R u64 Z3265 64),Z4094⟩,⟨Z962,(R u101 Z1997 101),Z3579,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z972,Z2011,Z3616⟩,⟨Z190,Z1194,(R u112 Z2366 112),Z3907⟩,⟨Z515,Z1547,(R u120 Z2690 120),Z4011⟩,⟨(R Z719 u80 80),Z1808,Z3318,Z4104⟩⟩,⟨⟨(R u65 Z65 65),(R Z1037 u92 92),(R u57 (R u41 Z2067 41) 57),Z3708⟩,⟨Z343,Z1305,(R Z2434 u127 127),Z3932⟩,⟨Z539,Z1591,(R u120 Z2793 120),(R Z4033 u127 127)⟩,⟨(R Z773 u80 80),Z1854,Z3427,Z4125⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1078 21),(R (R Z2219 u105 105) u123 123),Z3786⟩,⟨(R Z405 u80 80),(R (R Z1393 u89 89) u123 123),(R (R Z2615 u49 49) u59 59),Z3951⟩,⟨Z564,Z1723,(R u120 Z2908 120),Z4053⟩,⟨Z896,(R u101 Z1901 101),Z3491,(R Z4153 u127 127)⟩⟩,⟨⟨Z160,(R u21 Z1131 21),(R u112 Z2267 112),Z3868⟩,⟨Z478,Z1517,Z2657,Z3974⟩,⟨Z619,Z1761,(R u122 Z3092 122),Z4073⟩,⟨(R Z934 u81 81),(R u101 Z1941 101),Z3545,(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z985 u81 81),(R u120 Z2043 120),Z3639⟩,⟨Z285,(R u120 Z1215 120),(R u112 Z2370 112),Z3916⟩,⟨Z519,Z1563,Z2697,Z4018⟩,⟨Z725,Z1817,Z3323,Z4109⟩⟩,⟨⟨(R u65 Z70 65),(R Z1041 u92 92),(R u57 (R u41 Z2080 41) 57),Z3721⟩,⟨(R Z349 u69 69),(R (R Z1313 u25 25) u58 58),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3937⟩,⟨Z544,Z1606,Z2806,Z4038⟩,⟨Z782,Z1867,Z3436,Z4130⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1085 21),Z2253,Z3810⟩,⟨(R u65 Z443 65),(R (R Z1470 u25 25) u61 61),Z2630,Z3958⟩,⟨(R Z586 u28 28),Z1728,(R u122 (R u121 Z2973 121) 122),Z4058⟩,⟨Z901,(R u37 Z1908 37),Z3501,Z4159⟩⟩,⟨⟨Z176,(R u21 Z1145 21),(R u101 Z2304 101),Z3879⟩,⟨Z488,Z1524,Z2667,(R Z3980 u127 127)⟩,⟨(R Z644 u5 5),Z1771,(R u64 Z3174 64),(R Z4078 u127 127)⟩,⟨Z944,(R u37 Z1970 37),Z3568,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1011 u28 28),(R u112 Z2048 112),Z3656⟩,⟨Z291,(R u120 Z1221 120),Z2382,Z3922⟩,⟨Z524,Z1571,(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨Z736,(R Z1839 u44 44),Z3331,Z4114⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1062 85),Z2161,Z3763⟩,⟨Z373,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2541,Z3941⟩,⟨Z548,(R (R Z1654 u92 92) u128 128),(R u120 Z2838 120),Z4043⟩,⟨Z789,(R u101 Z1889 101),Z3452,Z4142⟩⟩,⟨⟨Z149,(R u85 Z1106 85),Z2257,Z3854⟩,⟨Z465,(R (R Z1496 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3964⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1737 u33 33),(R u122 (R u121 Z2977 121) 122),Z4063⟩,⟨Z908,(R u101 Z1932 101),Z3510,(R Z4166 u127 127)⟩⟩,⟨⟨Z181,(R u85 Z1167 85),Z2336,Z3895⟩,⟨Z498,Z1536,(R u120 Z2679 120),Z3987⟩,⟨Z660,Z1782,(R u64 Z3220 64),Z4088⟩,⟨Z956,(R u101 Z1988 101),Z3574,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1022,(R u120 Z2053 120),Z3668⟩,⟨Z308,(R u120 Z1226 120),(R u112 Z2413 112),Z3927⟩,⟨Z530,Z1582,(R Z2777 u56 56),Z4028⟩,⟨Z750,(R Z1844 u44 44),Z3375,Z4119⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1073 85),Z2203,Z3780⟩,⟨(R Z401 u80 80),(R (R Z1388 u89 89) u92 92),(R Z2567 u58 58),Z3946⟩,⟨Z557,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2901 120),Z4048⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),Z3465,(R Z4147 u127 127)⟩⟩,⟨⟨Z156,(R u85 Z1110 85),(R u112 Z2261 112),Z3862⟩,⟨Z473,Z1507,Z2650,Z3969⟩,⟨(R (R Z614 u80 80) u92 92),Z1753,(R u122 (R u121 Z2981 121) 122),Z4068⟩,⟨Z925,(R u101 Z1937 101),Z3517,Z925⟩⟩,⟨⟨Z186,(R u85 Z1171 85),(R u112 Z2358 112),Z3902⟩,⟨Z503,Z1540,Z2683,Z3997⟩,⟨Z694,Z1797,(R u64 Z3268 64),Z4098⟩,⟨Z968,(R u101 Z1998 101),Z3589,Z968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
