import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2733146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981419) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 6376005711) (lf 2105593)) (node (lf 756688309476966532) (lf 7449468967) (lf 14698569883) (lf 3350935)) (node (lf 12147925139) (lf 101717107875993) (lf 1062975421309026468) (lf 98965710602256)) (node (lf 1286173) (lf 565315) (lf 16040911023) (lf 13087604776))) (node (node (lf 1409392645) (lf 1035927981531660455) (lf 6510223439) (lf 3514795)) (node (lf 9961593105864873598982) (lf 3288703017) (lf 15101305037) (lf 3539273)) (node (lf 30238650343447) (lf 12685107355) (lf 1908841) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 5839052807) (lf 1153051262549885104) (lf 12080472116))) (node (node (lf 2617319431) (lf 8560118009301034123428) (lf 14430134419) (lf 3473689)) (node (lf 10035389090457605750792) (lf 12550824083) (lf 52232909938719) (lf 3375457)) (node (lf 118207768879239) (lf 8389107757) (lf 16712016101) (lf 125354795368476)) (node (lf 8191210140627843104918) (lf 1477237857080344584) (lf 17249018089) (lf 15033983072))) (node (node (lf 22541666164743) (lf 3288702989) (lf 999917328870719638) (lf 3506473)) (node (lf 14161207443) (lf 170428463505446) (lf 1843297) (lf 3252619)) (node (lf 12416393367) (lf 4228243487) (lf 16980484301) (lf 138549069316126)) (node (lf 29139809902597) (lf 5436448837) (lf 1153060609606779068) (lf 136353804124246)))) (node (node (node (node (lf 9518817198302440767492) (lf 138555109113976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 5302181903) (lf 141304224751841)) (node (lf 9887797121270329483268) (lf 12819243183) (lf 68725987057755) (lf 3473729)) (node (lf 99516071190661) (lf 136901614280873) (lf 1612349146718330950) (lf 125353990062096)) (node (lf 10478164980977407000588) (lf 1728707) (lf 17248936169) (lf 126455112319016))) (node (node (lf 9463472261) (lf 57727649128487) (lf 12396644407632502292496) (lf 3211535)) (node (lf 96217938927759) (lf 97318524493969) (lf 123709890863261) (lf 3260747)) (node (lf 47832447000599) (lf 16845889723) (lf 66527500754985) (lf 15771828248)) (node (lf 52228882882575) (lf 127008023109831) (lf 1859795) (lf 12214362166))) (node (node (lf 4765048839) (lf 8560118009301034107016) (lf 1810581) (lf 3522845)) (node (lf 7674638247921714299016) (lf 101716973740181) (lf 15101321431) (lf 3539297)) (node (lf 118209782145171) (lf 139100906021021) (lf 1117020816129425576) (lf 138548935098396)) (node (lf 88521357631633) (lf 647235) (lf 16980599003) (lf 15436636262))) (node (node (lf 22541666164741) (lf 11879686285) (lf 16711950551) (lf 3244331)) (node (lf 1220629) (lf 105015777091751) (lf 193520556818512) (lf 3473785)) (node (lf 1269787) (lf 105015642808479) (lf 139104127590573) (lf 548899)) (node (lf 125905692598437) (lf 7315497029) (lf 17248805055) (lf 15772418144)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 16040730831) (lf 3195139)) (node (lf 95118293082253) (lf 16040452263) (lf 53332555702301) (lf 3178821)) (node (lf 10537312389) (lf 1116994424628740264) (lf 1612349146650951718) (lf 86871619387416)) (node (lf 103914654638235) (lf 11953940561512599404548) (lf 15906709681) (lf 138549740404776))) (node (node (lf 11074117765) (lf 10920940892388331913224) (lf 123709085556881) (lf 3457297)) (node (lf 113810124955783) (lf 11879686289) (lf 16980353181) (lf 3359063)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 7047258153) (lf 10469269532)) (node (lf 10551960982613777367054) (lf 1035945575865442498) (lf 1024121) (lf 125356540198966))) (node (node (lf 13355786375) (lf 1925293) (lf 188022797295686) (lf 3178789)) (node (lf 1204243) (lf 846777897163571364) (lf 14967070935) (lf 3539303)) (node (lf 118209782145159) (lf 139100905906333) (lf 1958123) (lf 100066161770526)) (node (lf 88521223381137) (lf 1794253) (lf 16846119099) (lf 16644595832))) (node (node (lf 1677860873) (lf 15906218149) (lf 2039961) (lf 3375413)) (node (lf 29139004497941) (lf 855785096552530086) (lf 1053968771944571074) (lf 3219847)) (node (lf 120407194837147) (lf 860289795624386718) (lf 1648378493627121710) (lf 15301640227)) (node (lf 99517413499013) (lf 14832738501) (lf 140754267521246) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 100617059360903) (lf 16040845519) (lf 3293443)) (node (lf 112711552966797) (lf 8781505959783715618958) (lf 139103322218715) (lf 3375433)) (node (lf 17044108140563) (lf 4228358203) (lf 1071984270166999206) (lf 100065759117336)) (node (lf 121508719763613) (lf 1026932878448541828) (lf 1153052362330144944) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 101716168335497) (lf 1761491) (lf 3277079)) (node (lf 44533509398543) (lf 12550840499) (lf 53332690034719) (lf 3539287)) (node (lf 87421443301511) (lf 4094074925) (lf 128108608659625) (lf 10469531676)) (node (lf 122606218076303) (lf 7047012361) (lf 1024053) (lf 138550679928886))) (node (node (lf 13355901063) (lf 128655344124076) (lf 1540282755446259734) (lf 3375401)) (node (lf 10403094675) (lf 846777897163456660) (lf 122609976598687) (lf 3244399)) (node (lf 153933305790484) (lf 4228341815) (lf 13429720636300764741676) (lf 123155906297886)) (node (lf 303139) (lf 1794243) (lf 141304224522429) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 3288719399) (lf 14967087323) (lf 3359031)) (node (lf 99516071190675) (lf 855784546461073558) (lf 130307497435301) (lf 3539325)) (node (lf 981871590655615122) (lf 21475344444) (lf 1958095) (lf 16912449571)) (node (lf 810742502202318980) (lf 14832738445) (lf 137454927200446) (lf 15435915366))))) (node (node (node (node (node (lf 548869) (lf 16644923512) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 7449747535) (lf 17249018081)) (node (lf 756688309946753158) (lf 4228243471) (lf 16846119067) (lf 3375425)) (node (lf 86321931657349) (lf 136901614297257) (lf 1062977070777794724) (lf 100065222246416)) (node (lf 51131384569877) (lf 581699) (lf 16040714415) (lf 117659019165736))) (node (node (lf 2483200005) (lf 1035923583082487942) (lf 6510223437) (lf 3547567)) (node (lf 87420906365063) (lf 3288702993) (lf 16980386013) (lf 3162443)) (node (lf 47830836387863) (lf 16845873339) (lf 7047274597) (lf 125354526933016)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 2056419) (lf 15772057652))) (node (node (lf 4764852231) (lf 8560081976655523119240) (lf 14698569875) (lf 3490073)) (node (lf 10035389090457605734408) (lf 837769598330101906) (lf 12913148743045081579550) (lf 3440993)) (node (lf 118209782161559) (lf 8389107741) (lf 15638241449) (lf 126454307012636)) (node (lf 8191210140627843072142) (lf 1477237857751449608) (lf 17249018041) (lf 15301640259))) (node (node (lf 1677795335) (lf 7315267629) (lf 1843415) (lf 3522857)) (node (lf 12013756563) (lf 170428463505430) (lf 1585320401457348688) (lf 3375481)) (node (lf 12416458905) (lf 105015911309471) (lf 16980484269) (lf 11274616867)) (node (lf 55528894308389) (lf 6241787981) (lf 1139548160517701820) (lf 138552827412566)))) (node (node (node (lf 1106053) (lf 88859811084653856798556166) (lf 7449862223) (lf 17249050849)) (node (lf 86321394720901) (lf 16040468655) (lf 53332555816989) (lf 3506497)) (node (lf 10268876933) (lf 136901614280857) (lf 1612349146718330918) (lf 136349106503696)) (node (lf 10478164998020038606860) (lf 1859779) (lf 16040927409) (lf 11275165736))) (node (node (lf 10000343173) (lf 10920940892388331929636) (lf 15101206735) (lf 3293455)) (node (lf 113810124972175) (lf 11879702697) (lf 139103322218653) (lf 3293515)) (node (lf 47832446984211) (lf 12550824091) (lf 7047274537) (lf 136349643374616)) (node (lf 10551960965571011592206) (lf 118211393151111) (lf 1859763) (lf 13087719478))) (node (node (lf 9597689991) (lf 10994736881380318609442) (lf 1613973) (lf 3359007)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 15101321423) (lf 3359079)) (node (lf 100615985488007) (lf 103915996946589) (lf 893035) (lf 10603487262)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 16980598971) (lf 876611))) (node (node (lf 1677795333) (lf 15906250925) (lf 16711868569) (lf 3309867)) (node (lf 15944596496403) (lf 105015777091735) (lf 193520556802128) (lf 3506553)) (node (lf 32437673631771) (lf 12819292335) (lf 130307497500845) (lf 1597475)) (node (lf 99517145063557) (lf 14027432133) (lf 16846282943) (lf 136354475212896)))) (node (node (node (lf 1597575) (lf 100616656707719) (lf 14966972615) (lf 3227907)) (node (lf 112710479126669) (lf 12819226767) (lf 68725987057693) (lf 3227973)) (node (lf 12147990677) (lf 1116994424628641944) (lf 128108608413863) (lf 10200834072)) (node (lf 103914386186389) (lf 15369609413) (lf 17248886993) (lf 100067638165556))) (node (node (lf 13221601413) (lf 97318121824421) (lf 14027432081) (lf 3522833)) (node (lf 113811198828687) (lf 11879653521) (lf 9298167940976811278492) (lf 3424599)) (node (lf 87421443301523) (lf 4094124085) (lf 8121032745) (lf 92369446043676)) (node (lf 105014166282395) (lf 963883583311200390) (lf 991333) (lf 126456051843126))) (node (node (lf 11208351879) (lf 1532079) (lf 188022797295638) (lf 3326245)) (node (lf 1543675923) (lf 846777897163571348) (lf 122610245099679) (lf 3178861)) (node (lf 7895918115861830975622) (lf 851282596235411612) (lf 1925347) (lf 10603749406)) (node (lf 123705863938193) (lf 1695939) (lf 2072701) (lf 16912449603))) (node (node (lf 2751602697) (lf 12684992653) (lf 136354475983000) (lf 3391797)) (node (lf 29138736029701) (lf 855785096552530070) (lf 1876069) (lf 3375485)) (node (lf 120409073885339) (lf 4228358193) (lf 1958119) (lf 15435874339)) (node (lf 125906229502117) (lf 15906480325) (lf 140754267521214) (lf 15772450916)))) (node (node (node (lf 872488965) (lf 127005875364007) (lf 14966972559) (lf 3326211)) (node (lf 918828892453707908) (lf 1450033) (lf 16980353243) (lf 3424585)) (node (lf 30238247673875) (lf 4094124059) (lf 1044962122311188646) (lf 10201096216)) (node (lf 103914386137229) (lf 1630279) (lf 1071986469257216176) (lf 123157382692916))) (node (node (lf 1105927) (lf 101716705222821) (lf 1794259) (lf 3375385)) (node (lf 44533509398537) (lf 12148170899) (lf 53332690001999) (lf 3277149)) (node (lf 100615985504407) (lf 4094074909) (lf 16712016103) (lf 13087506460)) (node (lf 122606218043535) (lf 7047094281) (lf 827445) (lf 14362001475))) (node (node (lf 13356032135) (lf 1417261) (lf 14967038163) (lf 3408169)) (node (lf 12013707411) (lf 1499191) (lf 14967038111) (lf 3285391)) (node (lf 153933305790472) (lf 4228341791) (lf 16980484325) (lf 125354929586206)) (node (lf 319523) (lf 1925339) (lf 139104127525053) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 4228259887) (lf 14832853203) (lf 3473719)) (node (lf 10268876947) (lf 101717107974313) (lf 1062977070778040516) (lf 3383707)) (node (lf 981886983952629915) (lf 21475344432) (lf 1958063) (lf 98967321215016)) (node (lf 1026915284316102788) (lf 8707854109071898083468) (lf 17249050873) (lf 15772467302))))) (node (node (node (node (node (lf 548871) (lf 16912449643) (lf 548871) (lf 548871)) (lf 56627600613383) (lf 5436465167) (lf 2105569)) (node (lf 756688309946753156) (lf 7449468943) (lf 9224371956933029675162) (lf 3408193)) (node (lf 99516339658901) (lf 136901614297241) (lf 1892455) (lf 9664225296)) (node (lf 51131384569869) (lf 1614019) (lf 16040960233) (lf 123156577386536))) (node (node (lf 4630683653) (lf 1035927981531652230) (lf 53331750395921) (lf 3383707)) (node (lf 96216999387271) (lf 3288670225) (lf 15101304989) (lf 3195211)) (node (lf 30238247673863) (lf 12819325107) (lf 57731273498665) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 2056403) (lf 136351522422836))) (node (node (lf 2617434119) (lf 8560118005452542083208) (lf 1728709) (lf 3522841)) (node (lf 6493974569610265067656) (lf 1482805) (lf 15101321435) (lf 3490145)) (node (lf 100615985488019) (lf 103916399665309) (lf 136904835899561) (lf 10469859356)) (node (lf 8191210140077751713934) (lf 1477237857751433224) (lf 140754200363192) (lf 15302418532))) (node (node (lf 2751537159) (lf 11879686309) (lf 2040023) (lf 3162411)) (node (lf 14161240211) (lf 170427993604118) (lf 1585320401457348688) (lf 3424633)) (node (lf 12416393353) (lf 12819325111) (lf 15906480301) (lf 12080021539)) (node (lf 88255274414894044026257412) (lf 5436448781) (lf 1153060608667254972) (lf 125359358771296)))) (node (node (node (lf 1204357) (lf 100617059377319) (lf 14027448519) (lf 3162371)) (node (lf 95117487743109) (lf 12819226791) (lf 68725718605853) (lf 3522881)) (node (lf 12147957909) (lf 136901614182553) (lf 1612345848116068390) (lf 138548129792016)) (node (lf 10478164998020038557708) (lf 1613893) (lf 17248919785) (lf 15771959336))) (node (node (lf 11074084997) (lf 10920940888539839889416) (lf 14027448465) (lf 3326223)) (node (lf 113811198713999) (lf 11879702673) (lf 16980353229) (lf 3342667)) (node (lf 47832447049751) (lf 16845856923) (lf 8121032805) (lf 138548666662936)) (node (lf 10551960982613777399830) (lf 127007486173319) (lf 1728691) (lf 117659958689846))) (node (node (lf 10134560903) (lf 1433773) (lf 120960373522580) (lf 3490079)) (node (lf 7674638256168252850312) (lf 103916265447573) (lf 123710025097375) (lf 3457383)) (node (lf 118208171532423) (lf 139100905971885) (lf 909419) (lf 92369580261406)) (node (lf 88521357598865) (lf 1695949) (lf 2056411) (lf 1925187))) (node (node (lf 2751537157) (lf 12684992677) (lf 2040033) (lf 3326251)) (node (lf 29138736029715) (lf 101717107859607) (lf 9445746397716005126304) (lf 3539321)) (node (lf 87421711769747) (lf 12819292319) (lf 9298226494919463764140) (lf 14362001443)) (node (lf 125906229469349) (lf 14832771277) (lf 16846151871) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 127005875314855) (lf 16040714439) (lf 3252619)) (node (lf 112711552868493) (lf 16040583343) (lf 12839492372788972978204) (lf 3342661)) (node (lf 12147925125) (lf 1116994424494424216) (lf 131407143297191) (lf 92369177608216)) (node (lf 103914386186381) (lf 13758931077) (lf 17248886961) (lf 12080144436))) (node (node (lf 11074183301) (lf 92919941079177) (lf 15101206673) (lf 3277077)) (node (lf 927837190414786694) (lf 797232803100295312) (lf 1826911) (lf 3473751)) (node (lf 100615582834835) (lf 4094124061) (lf 15638257893) (lf 98966515908636)) (node (lf 122606352326807) (lf 1035941177349128326) (lf 991285) (lf 15772074038))) (node (node (lf 13355835527) (lf 1925295) (lf 188022327394326) (lf 3211559)) (node (lf 1812111379) (lf 828761849185206420) (lf 14967070879) (lf 3309933)) (node (lf 1253401) (lf 1135011022429847708) (lf 2056427) (lf 13087522846)) (node (lf 1008894837821505688) (lf 1794255) (lf 1711436585126035516) (lf 16913031292))) (node (node (lf 2751668233) (lf 15906349229) (lf 1794139) (lf 3506485)) (node (lf 10182836929063844724740) (lf 828762948696850582) (lf 130307766132901) (lf 3391869)) (node (lf 102815008776339) (lf 175926021685296) (lf 16040911055) (lf 1925155)) (node (lf 125905692565637) (lf 13758931085) (lf 140754267390142) (lf 136354743648356)))) (node (node (node (lf 1409359877) (lf 127005875298439) (lf 16040714383) (lf 3350935)) (node (lf 1171471) (lf 3288719401) (lf 14832853149) (lf 3457353)) (node (lf 47830433718291) (lf 12819341499) (lf 1071984270166769830) (lf 13087473688)) (node (lf 6936696433977169445004) (lf 5839118407) (lf 1153052362329948336) (lf 125356405981236))) (node (node (lf 1006706695) (lf 97318121808009) (lf 1728659) (lf 3408153)) (node (lf 10035244958226898321416) (lf 12550856883) (lf 53332690001951) (lf 3211615)) (node (lf 118208171548823) (lf 8389107765) (lf 15638257833) (lf 117658213859356)) (node (lf 7010483411371519295630) (lf 1477237857751449668) (lf 2039929) (lf 14362894422))) (node (node (lf 7305658333200028598407) (lf 3288703013) (lf 14967038151) (lf 3424553)) (node (lf 14161191059) (lf 34638307581975) (lf 14966972575) (lf 3342703)) (node (lf 153933305774088) (lf 4228309039) (lf 15906676941) (lf 126454441230366)) (node (lf 1351717) (lf 1053962173398220994) (lf 1153060609606910172) (lf 14362173526))) (node (node (lf 84122371432581) (lf 3288719375) (lf 14832853147) (lf 3506487)) (node (lf 99516339626131) (lf 101717107974297) (lf 1062977070778040484) (lf 83572547584016)) (node (lf 981886983818403986) (lf 21475328048) (lf 16040714415) (lf 100066832859176)) (node (lf 1368103) (lf 1695823) (lf 2105597) (lf 136354877866086))))) (node (node (node (node (node (lf 548883) (lf 16913358972) (lf 548883) (lf 548883)) (lf 56628540203047) (lf 6375989319) (lf 17249050873)) (node (lf 1155085) (lf 11879702695) (lf 1810525) (lf 3440961)) (node (lf 10537345173) (lf 101716973658265) (lf 61029808136231) (lf 117657408552976)) (node (lf 10478020865789331144716) (lf 1630403) (lf 17248936173) (lf 125355600674856))) (node (node (lf 4630814725) (lf 1384489) (lf 6510223377) (lf 3293453)) (node (lf 113809185431687) (lf 11215841098488869093392) (lf 139103322218701) (lf 3244363)) (node (lf 47830433718279) (lf 12819325083) (lf 8121032807) (lf 10201423896)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 2056371) (lf 138550545711156))) (node (node (lf 4764917767) (lf 8560118009301034123400) (lf 1810629) (lf 3391773)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 123710025195679) (lf 3514795)) (node (lf 118208171532435) (lf 139100906021045) (lf 16712016041) (lf 136349911810076)) (node (lf 88521357631641) (lf 630851) (lf 2072827) (lf 15435874371))) (node (node (lf 13745036271621) (lf 12685025453) (lf 1761433) (lf 3195179)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 193520556818524) (lf 3449251)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 139104127590605) (lf 12214255651)) (node (lf 99517413531813) (lf 6241755205) (lf 17248936127) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 96218610196615) (lf 14966989007) (lf 3187075)) (node (lf 112709673787525) (lf 11745419407) (lf 68725987057741) (lf 3547567)) (node (lf 99516339626117) (lf 833265998702641304) (lf 13208364209916567142438) (lf 85772107743256)) (node (lf 88521223397525) (lf 6778560517) (lf 15906709713) (lf 136350717116456))) (node (node (lf 13221568645) (lf 10920940892388331929608) (lf 15101206733) (lf 3440913)) (node (lf 96217938911367) (lf 11879686313) (lf 14832738461) (lf 3178833)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 66527500738601) (lf 86871887822876)) (node (lf 10551960982613777399822) (lf 127008023044231) (lf 137454121795762) (lf 123157516910646))) (node (node (lf 11208302727) (lf 1532077) (lf 1761367) (lf 3522847)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 15101321375) (lf 3506535)) (node (lf 118209782210711) (lf 139100905971869) (lf 1941739) (lf 98966650126366)) (node (lf 123705863954577) (lf 1679555) (lf 2056379) (lf 16643981379))) (node (node (lf 22541666230281) (lf 11611185293) (lf 1843353) (lf 3309873)) (node (lf 15944596496389) (lf 105015642742935) (lf 15504023779) (lf 3187075)) (node (lf 102815008792731) (lf 12819226783) (lf 1957999) (lf 15033172003)) (node (lf 125905424130181) (lf 15906513101) (lf 16040845503) (lf 126459138850916)))) (node (node (node (lf 106662426886276) (lf 127004935774343) (lf 13893165199) (lf 3260675)) (node (lf 112710479093893) (lf 16040452239) (lf 15101305051) (lf 3227975)) (node (lf 1237015) (lf 1531963) (lf 1071984270166999238) (lf 98966247473176)) (node (lf 103914654638229) (lf 15369543813) (lf 1153052362330144976) (lf 13087703092))) (node (node (lf 13221798021) (lf 101716705222823) (lf 1008921229322190992) (lf 3293461)) (node (lf 1187857) (lf 12282405043) (lf 53332690034775) (lf 3490135)) (node (lf 118207768879251) (lf 8389107771) (lf 136904835916005) (lf 100066027552796)) (node (lf 122606218076311) (lf 5436399625) (lf 1024101) (lf 136351656640566))) (node (node (lf 11208417415) (lf 1925307) (lf 1540282755446259734) (lf 3309863)) (node (lf 10134659219) (lf 846776247694688404) (lf 14967038159) (lf 3211631)) (node (lf 13745439023113) (lf 1564735) (lf 1941613) (lf 117658348077086)) (node (lf 1008894837687255184) (lf 1925327) (lf 141304224653501) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 1433647) (lf 6376104027) (lf 3522869)) (node (lf 10182836931262867980292) (lf 855785096552431766) (lf 128108474179749) (lf 3416479)) (node (lf 837756402579759250) (lf 175926021685296) (lf 16040911023) (lf 16643981347)) (node (lf 125906229436549) (lf 15906611405) (lf 140753462083774) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 819750800968704134) (lf 1712209) (lf 3482023)) (node (lf 9961593105863934074886) (lf 3288719377) (lf 139103053766813) (lf 3490121)) (node (lf 17044108140551) (lf 12685107379) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 8117288054694580748428) (lf 6912925767) (lf 1153052362061512880) (lf 126455917625396))) (node (node (lf 1543577607) (lf 6789194545579406164104) (lf 14698602707) (lf 3424537)) (node (lf 10035389073414974177288) (lf 12282388627) (lf 53332689936415) (lf 3318163)) (node (lf 100615582834823) (lf 4094009373) (lf 136904835915945) (lf 123155772080156)) (node (lf 8191075032088930599054) (lf 1477224662940811272) (lf 25233924200) (lf 15033172035))) (node (node (lf 1122313) (lf 4094042157) (lf 14967038103) (lf 3457321)) (node (lf 10403111059) (lf 1396149973036613654) (lf 8265145767599913156766) (lf 3482023)) (node (lf 10805780631) (lf 4228309023) (lf 15906676909) (lf 136350046027806)) (node (lf 55528357437477) (lf 1679437) (lf 1153060609606910140) (lf 15772336214))) (node (node (lf 92919001325701) (lf 4228243495) (lf 14967070875) (lf 3522871)) (node (lf 10537312403) (lf 136901614297269) (lf 1044961022799544484) (lf 92368640737296)) (node (lf 981886983952621714) (lf 1597507) (lf 16040911055) (lf 11274838056)) (node (lf 30239724216359) (lf 5436465223) (lf 17249050849) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1142405c35f06f1 0x1b9c361480d873e 0x139c408c63f101f 0x205615b82f29027) (w 0x205e08781eb05b1 0x2066136826f0339 0x18ec31286b108ad 0x207625e881b82b6)) (q (w 0x1ac240fc4bd08ad 0x1b3428648218df6 0x115c30fc6b50c3e 0x208e1cf852b0406) (w 0x18ec412c6fb0cf1 0x564414c2e3104f 0x1bd637b86f49057 0x20b603080690011))) (q (q (w 0x1462417c2970169 0x4a40ac48318b56 0x26c05380c89067 0x208431d40a787ba) (w 0xb8a41bc453106b 0x171c2ee4839825a 0x5b407e819c9077 0x4cc09c8016907b)) (q (w 0x21060968454907f 0x191a40fc123103d 0x1bc435246478dee 0x18a61e586291087) (w 0x1b02422c5c70bc1 0xd342f048478df6 0x212e2ff88498b8e 0x1ad2426c36f04b1)))) (q (q (q (w 0xbca427c6cd0dbe 0x156c27d485186da 0x211e42386b090a7 0x85428d485588a2) (w 0x1b1636386c490af 0x171c2ef48598d16 0x217615b885090b7 0x79c0f687f304b1)) (q (w 0x21862ff884490bf 0x6f2431c8250d05 0x79c12c4865838e 0x21a6086877a90cf) (w 0x1792435c10d0f49 0x7b4124486d8ab6 0x19ac35f86aa90df 0x962438c24b0796))) (q (q (w 0xbd2439c5510af6 0xaec16948758426 0x166243cc10110ef 0x19b243dc55b0af6) (w 0x1782336c24b0c3a 0xd5c1bd487d869e 0x13a442c837a90ff 0x1dec18087929103)) (q (w 0xc1c17e877c9107 0x99412c48839106 0x221e37b8672910b 0x17923e8c7d1002d) (w 0x171c43e48898ac2 0xd9412c488b8962 0x223e2fd85c4911b 0x1b92448c3090b89))))) (q (q (q (q (w 0x224e34386e58dce 0xbd244ac6fb0d95 0x121c2f048978b5a 0x19ae335824a9133) (w 0x5a44dc4a310c1 0x50409b87558eaa 0x20fc3ab4137827a 0xde209bc1370f7a)) (q (w 0xa6c1be414190c6 0xb7e43182de907f 0x1cb244ec5b70e45 0x504170489f8b72) (w 0x197437386869143 0x116431186b89147 0x17442d748a58cfe 0x22a62dc8716914f))) (q (q (w 0x1aca455c5bb0e45 0x1ac422846b38dce 0x1b9c34d48ad8c4a 0xf0c361c6c30d37) (w 0x22a2458c4e9115f 0xa34396821f0612 0x17c42fb85c705d2 0x22ce2e385f09153)) (q (w 0x962454c5c31151 0x176422648b5869a 0x176616a82d90b5a 0x22d245bc6e70cb9) (w 0x219c16a48b5868e 0x189433c82e490cf 0x22ee15b82d49173 0x22a445ec6010b89)))) (q (q (q (w 0xe1c23283b30826 0x22a628a851300b6 0x22fe16085cb0b5d 0x962460c33105a5) (w 0x694461c34906a2 0x186e30e861a918b 0x96230ec2bb01cd 0xb54169836304da)) (q (w 0x16ba463c2b7102a 0x1b1c35b48c9857a 0x21de07e88769197 0x16ba466c2bd04b1) (w 0x21641bc48cf8b92 0x215427348d189ce 0x167c135859690ab 0xc242dc879891a7))) (q (q (w 0x17dc14682e9043e 0x11942e283b30826 0x32246ac05b070e 0xd0c38087350122) (w 0x1a0c0ad837900e2 0xb9c33c86250c76 0x8e42dc87930252 0x96410f8309046e)) (q (w 0x173c1ab828d05d2 0x103420985f10bee 0xe1c1d983d7082e 0x2354227805b03fa) (w 0x1adc22a42398b8a 0x19e6173867d0c42 0x1adc310867d05c9 0x144c28a82388c43)))))) (q (q (q (q (q (w 0xc9619285ae8473 0x15b62cb88d30ad9 0x8de1438237043d 0x96211cc2391151) (w 0x48c40e46b78b9e 0x1c140e48738903b 0x1a7e363869e91ab 0x235e11783c30cc2)) (q (w 0x56a322c6230c89 0x107c27548d9822e 0x1854309800891b7 0x204e409815c91bb) (w 0x70246fc5310781 0x1bc0ad41c182de 0x229e21f88a691c3 0x56246fc07511bd))) (q (q (w 0x233417948e3822e 0xadc16848e58436 0x1976407865c91cf 0x19fa331c6230cc5) (w 0x84412c467f8c46 0x188e3118676901f 0x13aa33bc2ff1175 0xe3427f48e98d86)) (q (w 0xb042d748eb83ba 0x19a412542c18b9e 0x23b603a83c08cd3 0x962353c6a70795) (w 0x219a477c34b068a 0x219e2aa85a70646 0x1354478c1710909 0x1bdc31e48f38b9a)))) (q (q (q (w 0x72406746738ce6 0x23d601a82d28def 0xb4a47bc02d0101 0x1b7c34e48f984da) (w 0x23ee17f88e68d3b 0x23f603a80710dfd 0x184e30a86131059 0x13f230ac2ff1029)) (q (w 0x484173482d8ad2 0x209e413815a91ff 0x1834004490185ce 0x188422a460d8c1e) (w 0x1ee4310c1290c1f 0x241607085ae9207 0x190432fc6df0cbd 0x242641a8454920f))) (q (q (w 0x1ada485c11708ad 0x13542fc46b78aaa 0x4940ad490d8b9a 0x18fe373863e921f) (w 0xd7c17346e78d0e 0x244e2e385f29223 0x1d4248ac35705cd 0xe1c1d949178246)) (q (w 0x57248dc4651233 0x10341d9491d80d6 0x22ca48fc3870b3e 0x11941c383b30826) (w 0x6921d9c51500b6 0x16ec3d849218392 0xece2fd83b29247 0x1152492c39709fd))))) (q (q (q (q (w 0x1d40ad46b18d62 0x1ac4312863b124f 0xdf4373815a8c4b 0x14c411646b180ea) (w 0x5b40d0492983c6 0x24b604880ca9257 0x13a2497c0751035 0x32a498c457108e)) (q (w 0xafc2d749338562 0x5b40734935887a 0x24e61b385f8926f 0x240e3f181fd1205) (w 0x171448182e90bed 0x104c1d486010472 0x22a428a85130736 0x8e602d891b0766))) (q (q (w 0x8e2174c5b70f39 0x2164275423988e2 0x1962289c37b0767 0x181c2cf48a98df6) (w 0x24ee1af82e09207 0x24f6196832b0b5d 0x130c1e588430d79 0x1af62e789388987)) (q (w 0xdf205ac28f0169 0x9b41aa4843854a 0xb7e16f837a9273 0xdf249fc2ff0b89) (w 0xfbc2cc49418686 0x209c47f43ef8b3e 0x241c0ae48278242 0x250e03a822e91ff)))) (q (q (q (w 0x177c2d3826505a1 0x2a4066426584d6 0x34005815284d7 0x25162c0825882a7) (w 0x23d615b88f511f5 0x17d24a3c1490fa1 0x7ec1684949899e 0x14624a5c24f0572)) (q (w 0x1b7c366494d89de 0x1b2e45486ca8d9b 0x24e2454c39b0a3d 0x24e616a82d3063a) (w 0xcba4a7c8210dc5 0xb416c432f82de 0x156c2ef49518056 0x2216144888492a7))) (q (q (w 0x17ca4aac0510a35 0x16ac16849578b46 0x256e2d582d492b3 0x146a30dc61b0011) (w 0x70a4aec4ef0a6a 0xdac446495f8152 0x25861298354911b 0xbc24b1c1f705a9)) (q (w 0x171c1b585f30522 0x205414682f492cb 0x172c12c8967856e 0x23e647c82d492d3) (w 0x2052346c68f0d19 0xc40d2496b911a 0x25be1cf850c92db 0x25c615b89651169))))))) (q (q (q (q (q (q (w 0x1c8a4b9c05705e1 0x13bc28b49758a6e 0x193e347864e92ef 0x17dc2fa857b0d6d) (w 0x1ffc1a1874292f3 0x25f61ab85f492f7 0x4ee15b813b10a1 0x1402426c84d12f1)) (q (w 0xd9c2fa497f8b46 0x7ea4c0c6b704b2 0x20ba4c1c03104de 0x14c05a482f883a) (w 0xec61c383b0816b 0x13c21dac3870769 0xe141cc44f18716 0x4ee17e813a8733))) (q (q (w 0x82a2acc54b0ab1 0xe041c8420b83b6 0xe9e1c183a68723 0x7922b8c54d0ae1) (w 0xbfc47a41e583b2 0x2616291896e91eb 0x992488c12d1221 0x259c4634265869a)) (q (w 0x29e00980a6918f 0x2230cc6190011 0x185c00446118c22 0x185e332824a8013) (w 0xf2a125c6670495 0x1a941e546658d46 0x1a8e35483ca8ccf 0xf2a352c6ab0795)))) (q (q (q (w 0x1bec32543cb8d5a 0x18c636f86308c97 0x1932321c6c70c85 0x1a3c324464d8d8e) (w 0x18ce34786328c93 0x199230bc6ef0c2d 0x1bc430846658dde 0x92e378824a8c23)) (q (w 0x1a4a333c6f10ccd 0x1b8434b468f8dc2 0x2636d80088d27 0x189a34bc6db0d45) (w 0x1afc31546278d7e 0x18de35f86368c57 0x1a9230cc6bf0c31 0x1a0431646a38d7e))) (q (q (w 0x194e34086528c5b 0x5a1e9c3d3002d 0xe1400b43898712 0x1a063b58016870b) (w 0x5a1bfc37f002d 0xe2c00b4387870e 0xf3e1e780168717 0x5a1ecc3d9002d)) (q (w 0x1f1400b46a58f02 0x1aae3ea80168d53 0x5a356c7bd002d 0x1f2400b46bf8f56) (w 0x1b6e38e80168d8f 0x5a36fc7c1002d 0x1cec00b46e18f2e 0x5600a83dc802f))))) (q (q (q (q (w 0xf72007c00f07b9 0x239417b40138026 0x29e00580a687bb 0xb5447c802d03f5) (w 0x4c00a87d08ddf 0xe12378c803001e 0x1f4237dc13f026a 0x20e238ec13f026a)) (q (w 0x19fc171473b86be 0xae42af83548ed7 0x256c16c82d509fa 0x165a3c0c54303da) (w 0x17823cbc55d085e 0xd5416947ab84ea 0x1ef62d385cf11f2 0x1f060f682bb05a9))) (q (q (w 0xde23e2c88d05e5 0xe7c3cf47c99126 0x14f42b985988fab 0x17d414a83709127) (w 0xb52472c5c71166 0x262615b898783d6 0x1ec24c5c52d0eb5 0xd0c39a498d8a5a)) (q (w 0x84c1c4498f867a 0x16cc3fb4897912e 0x1e724c9c5b11323 0x1e724cac5b30b6a) (w 0x14b43fb49978a5a 0x266e25885e49333 0x267614482930189 0xae401ac03505a1)))) (q (q (q (w 0x23a41e2494b9296 0x267e2db87e291d3 0xb4a4d0c5c70be9 0x23724a5c2b91296) (w 0x80c28549a38236 0x269e077815c934b 0xcba4d4c4b909cd 0xb74117432f8572)) (q (w 0x76411549ab82b6 0x51c073422b83b6 0x3f40b682bb0882 0x198c32289aa81fb) (w 0x4c400486389357 0x18e608d82e28263 0x26824d6c65f0dd1 0x134437849af89b6))) (q (q (w 0x244c4d084191363 0x26d62e585e09367 0x26a004c0090c69 0xdc1cc463587ea) (w 0x11342d383f305ae 0x12c408985e10bca 0x3ac0ac49b78872 0x184c33449b98236)) (q (w 0xdec1ac835d1356 0x8ac346837d067e 0x184e32289b90cc6 0xdfa4dcc2030a19) (w 0x1f0a4ddc101022a 0x16cc3ec49bd8b66 0x27061fb85e0937f 0x26ce2e3885b1366)))))) (q (q (q (q (q (w 0x17841fb849b0de1 0x18624e1c5c710b6 0x1a341be49c581d6 0x56a4e3c5bf0dda) (w 0x268a4e4c061023e 0x193c0d649a3824a 0xfd401983989397 0x273608981a5089a)) (q (w 0x1f424e7c3430e8d 0x251a0a3c147029a 0x16dc3fa494782a2 0xc4a4e9c80913a3) (w 0x275616c82d7056e 0x1840ad80450459 0x1aba4ebc6630c8a 0x17f445946af8cca))) (q (q (w 0x276e1b689a093b3 0x26824eec02502b9 0xd6433549df8bfa 0x5440a486aa93c3) (w 0x76c0ec822c93c7 0x2600480f693cb 0x142207bc0470a19 0x27724f3c4070816)) (q (w 0x11407b49dd80d2 0x27a632286ec81ef 0x167a4f5c4db0ec1 0x1d411649ed8ae6) (w 0x1aec075849493df 0x27c6353869711ba 0x9f613d827d0361 0x1d824f4c9e90b7d)))) (q (q (q (w 0x10e422649f386da 0xde418d81ae93eb 0x272446e866906b6 0x272603a83c28637) (w 0x224fbc4210785 0x101427449f981a6 0x4c41e584bf0636 0xdc1c2431b8c36)) (q (w 0xcdc1ad837893f7 0x27fe21383c493fb 0x166c15b85e705f1 0x80c2a487b10b42) (w 0x8b428283f303fa 0x6401183a70732 0x45c02389f90d26 0x10840ad815d0d4e))) (q (q (w 0x1d41e283c1083e 0x198c34f89f5071a 0x1bb437581130c8a 0x122424985bf0e82) (w 0xa6c11382c5091e 0x16cc3e187710fe2 0x17f44db4019890e 0x3bc18d4023869e)) (q (w 0x1fc403a815d01a6 0x199218dc7c30ee2 0x7941e186510842 0x4030804713ae) (w 0x122c24889270636 0x1a7c36280230e82 0x1bac34686450c9e 0xa7415085bf0dda))))) (q (q (q (q (w 0x63e187f1058a 0x10e41a781c91399 0x18644f083788047 0x1d40ae80ef0306) (w 0x4943ad80230e82 0x191449381210236 0x16fc38486ed0d1a 0x1fc4152829d0542)) (q (w 0x424387c30ee2 0x8e030890e8003 0x16cc00c80010fed 0xf044ee83908003) (w 0x11841cd80750846 0x45c49340198872 0x7944eb861a808f 0x56c0ae89dd01a6))) (q (q (w 0x1a5403a83c10ca6 0x11c23080190736 0x19143e18771058a 0x1a7c37682a10872) (w 0x13ac25a85bf0dd6 0x16fc37586c509ce 0x5400986a88033 0x400c4047801e)) (q (w 0x15cc2fc40018b66 0xc6e1c689f48033 0x56c0ae804513f1 0x1aaa022c22b045e) (w 0x1ba42df422b822a 0x1a7c37543a78cbe 0x19962b9851c8ca3 0x1a4e21c81130899)))) (q (q (q (w 0x1ba632286630089 0xb92384c14f05f1 0x15e445947f18242 0x26de2b1885a921f) (w 0xfc401c49d7869a 0x27764a5825887e3 0x2786055842d0195 0x264c500c5fd1089)) (q (w 0x1fda501c9c70662 0x139c25a85b113be 0x1bac3628a03090e 0x1bb4346837b06ae) (w 0x62d980010b7e 0x280e35186d50ab1 0x56a000c5330001 0x15ec45a4a059022))) (q (q (w 0xa74150866a940f 0x15dc10d85189413 0x28362fe89d69417 0x1ab2000c001137d) (w 0x1f7c00a800f0026 0x13a436183c4941f 0xdec451822e8d87 0x198c30980449423)) (q (w 0x23a4364838f0c8a 0x17e2022c07509d6 0x44e846138b46 0x275c44685f493a3) (w 0x1182509c5c70bfa 0x22bc2754a158872 0x244c50389b2915f 0x200c2fe89d7111a)))))))) (q (q (q (q (q (q (q (w 0x27443f087b71012 0x22d44ee49b38002 0x16741f685dc93bb 0x135c14486f10ac2) (w 0x15ec45985f309a2 0x171c2fe89d713ba 0xde2503c8091006 0x281a50bc63f0d0e)) (q (w 0x5544d982db0626 0x44e887e1044e 0x26ce373815c8003 0x8b24e8c5cb0bc5) (w 0x80c11646cb8d96 0x286641282e2940f 0x146c28b829104b1 0x17842b185a30b96))) (q (q (w 0x172c2ef4a1b8bca 0x22cc14a8980943b 0x7ea50fc9d71342 0x288617f88e711ea) (w 0x177a511c5770a39 0x289612c88b50ac6 0x16ba513c4650001 0x117c27886150bda)) (q (w 0x180449f853b08b6 0x116c2d745ed856e 0xadc2f685550aa6 0x17b6007839888b7) (w 0x15cc2f885a30a31 0x145a514c53b0c02 0x15cc11c85f10b46 0x28a6300853b1452)))) (q (q (q (w 0x28ae170867f0da1 0x28b62f8856f0a16 0x23bc517c36f12f1 0xd7c4134a318696) (w 0x28ce42c84e6904f 0x56a51ac5fb10b5 0x28de1178907920e 0x17e251cc5fb1341)) (q (w 0x10942754a3b882a 0x28f624984e6884b 0x28fe08b839b08c1 0x29060898115002d) (w 0x1fba521ca190d05 0x4041c34a458b6e 0x29060808a40948f 0x13c2524c5b7100d))) (q (q (w 0x197411744f18aa6 0xd601a82d28cbb 0x27a4e0c9c11469 0x108421184750c52) (w 0x104c1e184df084e 0x12d428e81b10736 0x1a743ed8a290ae6 0x80c0ff82010c96)) (q (w 0x240431d864103fa 0x1d5c090835f02b6 0x1d43ee87bb09c2 0x9641b385f283ff) (w 0x80615882ad0d6e 0xe3c36484930dd1 0x1d436184e9008a 0xdbc15a40458a62))))) (q (q (q (q (w 0x1143f189d71226 0xa6c1008707084e 0x137426a8a0f07de 0xb145148573096a) (w 0x1f743dd87df044e 0x180449f87ad03fe 0x15e42b640458a62 0xe3e4be8a2c8403)) (q (w 0x15b6513899f0fb1 0x20ea1c7c5c7071d 0x283c314c561095a 0x15b41c784dd09aa) (w 0x7fc02287db0406 0x14c4300893f0f5a 0x11651380010fb2 0x7fe2bd836f0be5))) (q (q (w 0xe3e17f89711441 0xd9c51a85850be5 0x1d5c0ff8a25116a 0xe3c3d68203104e) (w 0x1f6c2b685c713ae 0x1d43ef82270a76 0x451380450c02 0x44c47782d28003)) (q (w 0x177c13888fa808b 0x17ec2e38971071e 0x16b416b438f85fe 0x4843ab456d9306) (w 0x1ba603889fe8d87 0x10841de840709d1 0x4841af82e2880f 0x267e1f9839892fb)))) (q (q (q (w 0x6c24f3c9e709d1 0xb824ffc12106be 0x1422510c35d040e 0x279c201c40307fe) (w 0x289e36b857093cf 0x28b606680290195 0x13a2151c2a306f9 0x8341784a4b897e)) (q (w 0x145c11c8518949b 0x37e06f817e8473 0x1562527c6c50dd5 0x109c2744a518da6) (w 0x334014809a94a7 0x45c17b40298196 0x295e30585dc94ab 0x255252cc55b0bb9))) (q (q (w 0x211c2294955809e 0xe7c42a4a5b89ce 0x297e410880c94bb 0x13de01b84f703f5) (w 0x7ea530c95b09fd 0x299616a8a6391f2 0x1132533c091019d 0x16d43bd4a698876)) (q (w 0x157c0f984fc94d7 0x29be29d85c494db 0x13f2538c4bd09d1 0x15042e24a7389de) (w 0x13ea53bc60114eb 0x1a9253cc53709de 0x1a9253dc1450296 0x185253ec1150202)))))) (q (q (q (q (q (w 0x29d24b9c2b712e6 0x25c42f04a7f8c0e 0x1672540c5c70bf6 0xe7c22b4a83883e) (w 0x2a1e02b8222950b 0x2a2629b84ef0471 0x2a2e22b884f0a11 0x88a546c82108a9)) (q (w 0x6dc0cf4a8f850e 0x12dc52d41b5836a 0x76c1704a918912 0x2a5609484549527) (w 0x16ba54bc8250dc5 0xaec4fd4a9989de 0xe6254dc2d905a6 0x92254ec00d0f82))) (q (q (w 0xaa454e89fb0a8e 0xf443e68a9b116a 0x1ce40b88752953f 0x2a7a550c0f10e76) (w 0x113455087950612 0x1c4074877f0e0a 0x56c0ac805f00ea 0x19fc094847d0902)) (q (w 0xe0c54a86b90c8a 0x2a8e0788158953f 0x19fc0948aa102b1 0xe0c54a86b90c8a) (w 0x2a6e54d844c954b 0x2a9e0ad80750efd 0x16dc3e14aa98612 0x1dfc54e837f072e)))) (q (q (q (w 0x2aa44dd815b00ea 0xe0c54a86b90c8a 0x1e544dd844d0252 0xf4454f87d3154a) (w 0x12063dd847d0902 0xdfa54ec46d0f7d 0x26e43bf4a9f81b2 0x148429d85470f8e)) (q (w 0x1e52552c6cd0706 0x11c438d4aab8b72 0x1ea42328481155b 0x2abe1c18a948903) (w 0x2a7a558c57b0bed 0x12f452d4a9f8216 0x1e5255ac12d1567 0x17f42ee4ab78b6a))) (q (q (w 0x2aee2ad89bc9573 0x11f42418abd9572 0x2aec2ee4abf8fa6 0x11f4241860b1577) (w 0x253e4a785be9583 0x10d42764ac3952a 0x1f3a563c60b158b 0x210255fc481157e)) (q (w 0x16c455f48418706 0x2312240c4810f9e 0x23163e6808b0152 0x20ba55fc5c70bf1) (w 0x5842ec482f918a 0x21f43e1839703ee 0x70c2da87950b66 0x12c41bf8abf105e))))) (q (q (q (q (w 0x2a7c1ab81c702da 0x7dc3e145d98b8e 0x16d43ca85b305ae 0x5f41958321105f) (w 0x2ac4512487d801a 0x23162e387cd0bfa 0xdfc0ba85b50f2a 0x176454f835710fa)) (q (w 0x2af22ecc5b10fa6 0x21f63e68015095a 0x12d442a84871579 0x1f4c2e385d9157f) (w 0x6222ecc3830b62 0x189c31b808901ea 0x1f2c3b48a09054a 0xe1e380070006))) (q (q (w 0xb4c15c82bb02f9 0x1e54001877f060e 0x12c439c833b066a 0xcc412f8a01090e) (w 0x1a34324837906f6 0x2a7c0aa81690dda 0xc1c0f682d88007 0x2262b985f0800f)) (q (w 0x171c29487c70bfa 0xc841a7817c81eb 0xc1c00387c10313 0x16cc3e180f50efe) (w 0xc2da85bf0f2a 0x171c1c18abf153e 0x1f4a001c4810bb2 0xe00180f58b62)))) (q (q (q (w 0x4b41e3c9cb0d71 0xd7c2ecc841097a 0x1ea40b480030ea6 0xa9c315866e8007) (w 0x9e405c8229013e 0x6bc27485bf04be 0x1b8c1bc837b05c2 0x1a3433f864f0d82)) (q (w 0x141e486b91042 0x119c3dd400586be 0x1162001c7bf0006 0xf0205cc383078e) (w 0x11bc00141af8ca2 0x8a626585f68007 0x3c1bf425f8af2 0x14cc1e04279802a))) (q (q (w 0x1dfa1e3c3810706 0x9c40fc43c98a66 0x18de2bf851e8c4f 0x16fa3b4c3831371) (w 0x1d429983c70ca2 0x194626785f6878f 0x1f062bc84dd0bed 0x17823e5c8211529)) (q (w 0x2a7e19089cb895a 0x2afe06c811106fd 0xb5c18981ed1379 0x16f41a78ac985a6) (w 0x2312565c0e301b2 0x171c3e68a2506de 0x5ec1908ac8959b 0x2b3e07180d90b7a))))))) (q (q (q (q (q (q (w 0x16f41bc83311591 0x21f426e88c49593 0x21f60ba83570b8e 0x13f427785270f8d) (w 0x14841e481ed0ab6 0x2b2434386e50b7e 0x2b3c2d987c310fa 0x3d400184811596)) (q (w 0x38e55b80e301b2 0x16d441781890f29 0xb5c0f583128313 0x169c0c4431385a6) (w 0x1ce455f84b1157a 0x26ec189418986fe 0x5f41958321156e 0xdfc2de84810302))) (q (q (w 0x38c0c4800301c6 0x5fa001c48101ea 0x178419088c303fe 0x171c2fd87cd0962) (w 0x270426e800e81c7 0x93c12983211302 0x17ec3e6817d02f2 0x38e1bf80e30b8e)) (q (w 0x1e520c4c4650f75 0x171c0ff43138b76 0x1f3c24080e28657 0x20d40ac40e38006) (w 0xfdc51a43c988aa 0x178c1f9844c8dcb 0x13742fa46e58dca 0xd5c1af87530bf6)))) (q (q (q (w 0x1dac0948aac905f 0x2a54556476b8d72 0x5441783830ed6 0x1f3406c80e50dca) (w 0x3662e384650f76 0x1e52072c5fb0655 0x56407880e5116a 0x1ae409487cd0c8a)) (q (w 0xe0c39c817b152a 0x17643df40e58642 0x5b43a9835f08da 0x5a423287bb01ca) (w 0x38c06c84710e36 0xc3e784810f52 0x1dfc41f824681b3 0x17c5528aa900ea))) (q (q (w 0x1a3435a81fd02b6 0x2a5435c81290c8a 0x1e5423287bb0706 0x4a430787d30b72) (w 0xd0c23287bb0706 0x38e55687390fa6 0xc072c4710f9d 0x92414388ee82f7)) (q (w 0x2aa40f58817048a 0x1d43bf8aab0f9a 0x1914552815b00be 0x4a454a86b90d6a) (w 0x5ec38d84650f76 0x38c3e9838306fe 0x1ea400187cf01b2 0x12f41af80b882f7))))) (q (q (q (q (w 0x11c43dd871b0252 0x5b43a987bf08ca 0x5a43d480e302f6 0x2e606c80030f9e) (w 0xde206cc52b0ed1 0x1f3442640e39486 0x1206152837a82f7 0x1dfc3e1830d14ed)) (q (w 0x17d22ecc0d90a46 0x202a196c32d064e 0x229441c46e58d06 0x2aaa3b5c35f025a) (w 0x11b405c48178612 0x19f2001c0030f9e 0xd7c0d680b98c9a 0x1182417c12112fa))) (q (q (w 0x156c27e4835829a 0x17cc2d18238907f 0xd5c552884d8ae6 0x1ae435a867f05c6) (w 0x11c438d8129152a 0x119430087bb0706 0x15142e2487d8f52 0x231616584fc914b)) (q (w 0x1cea4ddc07102b5 0x12f422c86b90cfe 0x80c3074459825a 0xcb4134817a8c1f) (w 0x28c0e680c7019a 0x12d43a9871b0e0a 0x2abc20f842700be 0xef41e0880d1082)))) (q (q (q (w 0x364367869f1196 0x3661c083830a56 0x167a0bdcaaf1559 0x109c2b787050566) (w 0xe0c1de8509083e 0x4a40ad46cf8702 0x7f4123830d0e36 0x1e42cf856f0a22)) (q (w 0xeec21387050566 0x1ae43228383083e 0x1a743668aa50d9e 0x91a1ddc17b0d6a) (w 0x14443e981fd102e 0x167c2d0856f0ab6 0x176438d45118706 0x205e159870500e2))) (q (q (w 0x2a843ca8aa910dd 0x10cc216801302b2 0x1c6c09480710e0a 0x17c40b85110bb2) (w 0x148c3e183bb077e 0x1a743668aa50d9e 0x1ae435a867f0c8a 0xe0c06c877f02f6)) (q (w 0x1eec00183810f9a 0x21f43e387a908ca 0x3d206cc601153a 0x5ee06c87cf0bfa) (w 0x5f21ddc3ab08c1 0x21021dfc5cb0906 0x163a984bd000a 0x5f4241ca9f0025)))))) (q (q (q (q (q (w 0x171c008847f09ba 0x177c1908acc8a23 0x171c445855b0a22 0x1f4c3e187950f9a) (w 0x142d885b30b6a 0xc0b484670f76 0x5ec3d480d90f9e 0x176607a87ce800b)) (q (w 0xfcc00946cf81b2 0x64c0bf84d913ea 0x12c42f085dd0642 0x5fe23f80110f9a) (w 0x5e40be84d90905 0x443e6847f02fe 0xacc21680a682ff 0x75c1e3877f00f2))) (q (q (w 0x93c19380b10386 0x5e40be8013029a 0x17842ef847d07ee 0x1c6c27080110f9a) (w 0x5f423e8aba80f3 0x5fc00880790642 0x5ec00286cf0b8e 0x1e600180d90f9e)) (q (w 0x171c03c84b11575 0x1b3c06c87cf02f6 0xd5c28889a080f3 0x1cec171888b0ea6) (w 0x1ae42da867f0f2a 0x1e43dd8129155e 0x5ec002871b0d9e 0x3643e780030f9a)))) (q (q (q (w 0x2b040be40058f52 0x128c1df85e10642 0x1f3c00180110bfe 0xe00287bf01b2) (w 0x17fc2da888b0f29 0x1efc06c87cf0006 0x19fc4be4003800a 0x1f3c00180f4800b)) (q (w 0x4c13c400381b2 0x29e2ad8a1c80f3 0x167203cc7cd00f1 0x13bc27f40d98512) (w 0x13142e6848482f3 0x103c20885f682f7 0x3ee07d837e82ff 0x3ea0c9c8950a19))) (q (q (w 0x112c16a40fb8216 0x10cc04980ce84f3 0x137426a8079077f 0xacc121881912f2) (w 0x1c439c870511aa 0x3a4078875300be 0xd5c0ac897d02b6 0x1e5431082e303fa)) (q (w 0x180400183831122 0x1ae4322867f0252 0x1c6c55786b5154a 0x191455387a908e2) (w 0x1ea455781290d72 0x254a001c4710e36 0x2a221e3c5c7069e 0xc0c443f38ae6))))) (q (q (q (q (w 0x6262fe832a8007 0x1f3a208c5fd143d 0x144600184838b66 0x1da2367c57d0b31) (w 0x1dfc3e386e3112a 0x14842a185350b7e 0x1c1600187cf0f52 0x26f22a4c2270a91)) (q (w 0x1c1600187cf0e0a 0x107c2fe85790b2d 0x16fc375869f077a 0xc3e783810706) (w 0x1ce628887c30ab6 0x13bc27e81ed156d 0x14cc293877f0f8e 0x14443e1855b0e72))) (q (q (w 0x1e438280030f9e 0x1f3c07a84ad0936 0x12f427340798006 0x14460bf859c81eb) (w 0x1f3a2ecc0030bb1 0x17642e38003157a 0x189c27d400380f2 0x4ec3a9407989fe)) (q (w 0x258a09dc003097a 0x16d43ca810b056e 0x4d41bf81610006 0x42e0728003027e) (w 0xc3e6888d07b9 0x4ee09d8ab687bb 0x13bc2d888530fa5 0x9c427f45d98a6a)))) (q (q (q (w 0xc1429b8a7907ba 0x42c00185d90f9e 0x182c436410b89de 0x171c2ad8ab887bb) (w 0x253c09d84508bb3 0x1efc3dd85270706 0x42c3e3846f08ce 0x11c4241410b81ca)) (q (w 0x8c2085c10b0f86 0x17fc41d413b854a 0x85417a44838946 0x1c1608682d48c4f) (w 0x23e401b86fb12d5 0x42c3e6810d0e0a 0xc17e8003056e 0x23e44b54739956e))) (q (q (w 0x1e5415b82fd021a 0x39400187cd0b6a 0x1f3c33b831281cb 0x3ec1cb87c30e72) (w 0x4fc09a86fb13f6 0x396085800301ca 0xb5207dc53b111d 0x243a085c1ed01f2)) (q (w 0xdb417c43138996 0xbec0f688ba8df7 0x1da622584fe8e73 0x18141e6842b0401) (w 0xcbe1b3832e8403 0xab412c86b711de 0xae416847a98562 0xaac2cc47bf83da))))))))) (q (q (q (q (q (q (q (q (w 0x1f0e2f288c30aee 0x13ec136803703f1 0x17742d184fd0f8f 0x1f36303855b10da) (w 0xb5240bc4ef10ad 0x206615b82ff0226 0x25c42ef84f511f5 0x274227ac93f0b8e)) (q (w 0x1b6a420c2591186 0x1ca40078013002a 0x10f4080861c90df 0x2356446891290fb) (w 0x209447dc12905c5 0x9d418e8258921f 0xb0a4a7c5e10bba 0x140206dc0db0592))) (q (q (w 0x14e440b42c98ad6 0x205e2dc87648ad7 0x115a4dec5b70ee1 0x27461cf8985109e) (w 0x23d416980d70d01 0x25cc178820d116a 0xbfc15b87750c2a 0x14fc4e8877291eb)) (q (w 0x4244b14a1d83b6 0xadc09f81350d02 0x22340f3838e943f 0x1dd41b588b505a2) (w 0xbfc53f82ff056e 0x1dd42fd84f49487 0x23d43ba838f05fe 0x285c0ac44f59486)))) (q (q (q (w 0xd0c074811711eb 0x13d43bc81130e62 0x285e17f897306ae 0x1a02521c5451379) (w 0x285e06b8a17022a 0x232254ec88d05e1 0x1a0412c80e10646 0xbc40fb84ef0436)) (q (w 0xd5c3b8877312e6 0x8b41bc85310a56 0x1904321865f0d16 0x1dd40ed807502b6) (w 0xb4c19888f903b2 0x285c17f8677056e 0x1dd454e40e1822e 0x241254ec2ff056e))) (q (q (w 0x854340886709e2 0x7ac54e8057041a 0xb4c07087630e72 0xbfc50b867711f2) (w 0xe7c40e40e1856e 0x40449c486780ea 0x259c3ba861511de 0xbfc15b80e109ea)) (q (w 0xac5218248920b 0x1de410989050d02 0xadc477893905ea 0x964136826709ea) (w 0x3844b38615063a 0x1a0a482c77505fe 0xde4295839f0326 0x1dcc0ed84650eda))))) (q (q (q (q (w 0x40408a8681043a 0x23bc49c89050ec6 0x259c27a87750662 0xd5c17f82b705ea) (w 0x25aa0c9c0e10c2a 0x64c168877503e6 0x26f407082ff056e 0x1c4a070c4f50ef2)) (q (w 0x386070819388e2 0x27ba27ac1db12dd 0x261a30ac1d903b6 0x54443a4905822a) (w 0x25be2d8877690eb 0x16cc3b8498781c2 0x3843bb8543142f 0x275c4a989dc9487))) (q (q (w 0x1dd42fe897112ca 0x1c4c17e85c7056e 0x261e52189870ef2 0x16fc37686630c29) (w 0x290c3b1852113af 0x261e0708777130e 0x1a024eec739142d 0x84c0808a43920a)) (q (w 0x2a7617d82b705ea 0x2a7e0f5802b0489 0x13412281e71119 0x1dd41778a9f0d02) (w 0x1a0606b82fb130e 0x1a0417880571485 0xbec15b8a9d01ae 0x1a06070877713ba)))) (q (q (q (w 0x25324c3ca1f142d 0x27a40ac494d8436 0x285e299876293bb 0x287e07087770d02) (w 0xd5c08688c106f1 0x1bb434682b7102a 0x287c07087770b7e 0x1ddc17e898705fa)) (q (w 0x142c3b948c181c2 0x23044eb8712930f 0x1a043b180e10eee 0x1bc0ae40e1943e) (w 0x7b42ad8a7280df 0x14b429387710ee6 0x13244d046818a42 0x142a460ca9306ae))) (q (q (w 0xb524ebc67b0d9a 0x4a43b64a1f8b5a 0x23060ed88c105ca 0x285e2df8681142d) (w 0x2304521c8250dc6 0x1d9c23787130bfe 0x11b43bb48c181c2 0x4a417248c19182)) (q (w 0x28e433f8914953b 0x1dcc25a89850da2 0x76c2e2853f143a 0x24544528770922b) (w 0xc2407087670252 0x2456232876c914b 0x20b2452c193114a 0x190c4934a1d83e6)))))) (q (q (q (q (q (w 0x245409482e50cfa 0x76c2e2830b0e26 0x22943b180e10ece 0x19ec32f89ee953f) (w 0x7640ed812905ca 0x2a7c29088a50ec6 0x64e0c980e10ece 0x2a4c2b783571225)) (q (w 0x1dcc41288950a16 0x44f285370cb2 0x76c235871300ea 0x23043b780e10ece) (w 0x2a7c29088a50ec6 0x2a4a0c9c1930eda 0x15cc48941d99486 0x225429484f48a17))) (q (q (w 0x107c274476f8dc6 0x1b8c44a84f4914b 0x1db43b787630d02 0xd5c1af874b135e) (w 0x3843b381930eee 0x7640c98777142e 0x3843b381930eee 0x142c1ab81d889eb)) (q (w 0x64c3bb84f50ee6 0x261a0c9c0e10ece 0x7660ed856f0b02 0x17da0c9c5fd0325) (w 0x151c45e44f5896a 0x17e42d284608d03 0x1de42a089bc8edf 0x76c54e48c18326)))) (q (q (q (w 0x1d8c3008890930f 0x19f4321815b00ea 0x11c43898129130e 0x1d9c232876d1182) (w 0x26b411640e181c2 0x1de4070896e8edb 0x109c27540e18326 0x23061088a228327)) (q (w 0x25be28c84151231 0x1dca40bc0e1102d 0x1dce295877107e6 0x17c24d6c5730471) (w 0x114c1dc84b503b2 0x171c2f088c30c42 0x56c07887310962 0x1b3432188cb02b2))) (q (q (w 0x261c094867b0cfa 0x3843b2877503b6 0x230a0ecc8170ef2 0x1cc425885e10656) (w 0x57409180f10e96 0x1d943ba864302b6 0x1de42e3807501c2 0x24a43b9432b902e)) (q (w 0x76c19586610c2a 0x76e03a80e10eca 0x1d8a195c44714f1 0x7643b3830303b6) (w 0x7662e284710e26 0x1d920edc5a50899 0x7621dcc0e10b76 0x150440b87790bf6))))) (q (q (q (q (w 0x7641dc877083b3 0xee625885e083b3 0x1252154c2a904d5 0x16d43bb461587c6) (w 0x3843b281d90c43 0x1c4e3008a6e83b3 0x2452398c53b1359 0x15ec48941d983b2)) (q (w 0x1d940ec86208e97 0x39438d40e181c2 0x76617f897281cb 0x2622285c5fd0a15) (w 0x17f41e3462185f6 0x42e183810a878f 0x1ef238dc53d1181 0x171c4e047638b8e))) (q (q (w 0x8061eb82008ecb 0x1f0a3b3c2ff1501 0x2c04247718a7a 0xaec08540838106) (w 0x42e29289a4810b 0x1f323b2c5fb0ec9 0x3bc4e247738a82 0x184116477581c2)) (q (w 0x17fc4594061840a 0x1de63028ac48eef 0x11523dec3030b89 0x1ef23e1c39f023a) (w 0x20dc0ac47cd8a8e 0x20de1cf8508902f 0x11a460c8ad0dc5 0x171c2d740478fe6)))) (q (q (q (w 0x12642538046922b 0x9d44a789789253 0x11c26288b30af6 0x24a443085dd0ac2) (w 0x24a62e387f30626 0xb8a4b9c11d08a5 0xe7c22a4987952e 0x269608a8a469313)) (q (w 0xb924d6c43f08c1 0x9740f249af8256 0x434531870483cb 0x27061cc844c937b) (w 0x115a4e2c5810bf1 0x15444a249e5908e 0x17ec45949458a3e 0x10bc25484ec93df))) (q (q (w 0x48c26084528953 0x285e2ff89da8983 0x56a521c5a90899 0xf8c2734a478246) (w 0x3843064a6389d2 0x184607086108c1b 0x237230dc0e10c35 0x38430c48dd81c2)) (q (w 0x19ae070866a8c33 0x19a2336c0e10cd9 0x38430b466981c2 0x92e070824a8c2f) (w 0x21c2098c0e10261 0x384504487181c2 0x27c607089f09413 0x27e2004c0e10011))))))) (q (q (q (q (q (q (w 0x3844d149f981c2 0x268e20f85a081c3 0x10844384a818536 0x1cac23387e09527) (w 0x1194238871e952f 0x1f3254bca97153b 0x1a5c35d4a9f8c0e 0x146230ac6150d2f)) (q (w 0x1aee27782150a72 0x2a863ec81e30f05 0x1ee2552c4270e19 0x4c36f4aa793de) (w 0x2aa63f48015001e 0x2822555c61b0795 0x2ab61bc837d06b2 0x1472557c5a70bb9))) (q (q (w 0x7d42814ab7901e 0x2ae6091881683eb 0x2aee126825306a5 0x146a55ec2fb11cd) (w 0x233255fc217075e 0xc0c17b82f3041a 0x42417e8962919b 0x2b1644685f89583)) (q (w 0x2412564c8631015 0x4542264acb85f6 0x2b3e0fe88a8959b 0x1462568c0511231) (w 0x14e427e4ad38a6a 0x146402d851695ab 0x20d256bc5530aa2 0x80c1704835875e)))) (q (q (q (w 0x2b6e251883a95b3 0xbca56ec203045d 0x2032543c2f1150e 0x24ba427c985109e) (w 0x190c551492f873e 0xbe41cd890a9547 0x16cc023490b8a3e 0x40e081816695bf)) (q (w 0x8e2229c12b08a5 0x201a570c5530aa2 0x119c3944ae38b62 0x1bb4331822f00ea) (w 0x2462572c5330b7e 0x1e3414d8ae507ae 0x2b5c0fe8ae11006 0x2b5e2a885530a32))) (q (q (w 0x145a570c5fd15c5 0x2b5e56b85530aa2 0x26f21d3c3a70461 0x1fca572c2b705fa) (w 0x14d4573c8030b66 0x2b9a56bcad70a76 0x2b9e56b853f0a72 0x9543f9885f09f9)) (q (w 0x1e8c2a9854f04ae 0x2b5c42fc5b50b66 0x154457382391006 0xe7c54645538aa6) (w 0x2b9e1ae887095af 0x177444884b106a5 0x15541288a350bf6 0x1ed2574c54f04ae))))) (q (q (q (q (w 0x1ef43ef872911f6 0x1a0c412846508e2 0x1e8c1ab833d06ee 0x15442aa88910be6) (w 0x180457488070536 0x1fa21bbc85f1006 0x11b4401485f88da 0x284603a8a1095d3)) (q (w 0x21fa575c34110e1 0x2b842f9487f8536 0x16fc376868d10fe 0x1e3429485510aaa) (w 0x2b862a987fb06ee 0x154421a86050b2d 0x4bc22a44358a9e 0x20343ef4aed874a))) (q (q (w 0x95c12a837109b6 0x20842a987fb096a 0x21fe346887e95df 0xd5c25a841f1101) (w 0x18042f985f10b2e 0x10d43f48ae11006 0x15541288377056a 0xa6c2a782550aa2)) (q (w 0xdb423584de84a3 0x17c42f983db07ae 0x1f7a15ac5510aaa 0xdc410184db109e) (w 0x1fec12b82b50f6a 0x1fcc2f984e10aa6 0x12d412a82510a82 0x9562a885550be2)))) (q (q (q (w 0x137c0f1845b0f45 0x2bbc45b836d0462 0xf6c1eb86830d0e 0x1d43f984e10536) (w 0x95e1ab829b06f6 0x17c412b82550e51 0x15442aa85410be6 0x1bb212ac2510a42)) (q (w 0x17ca12bc5bf10fe 0x95e12b85510aaa 0x94429082551006 0x944290825684ab) (w 0x95c2a3880284af 0x165412882550f1a 0x2b8c401425184a2 0x9443f486030bfe))) (q (q (w 0xdb44a4425584ae 0xad6096882284af 0x9443f4825515d1 0x95603a823084a3) (w 0x1b721bbc35714a9 0x16c1da44358cda 0x5060a088fa88b7 0x153c2a882510b31)) (q (w 0x154e08682d288d7 0x151c235c60108d5 0x28ac4c246038f1a 0x137c1b687b50406) (w 0x15542f985f106ae 0x180c1ed83d70aa2 0x1fec3ef85410fe6 0x217c270846b0a76)))))) (q (q (q (q (q (w 0x181c52443d788ca 0x11ac2a087f307ae 0xf6e519837c87af 0x11ae1be88a30461) (w 0x200a301c0550769 0x27e236ec3d70b62 0xe6c4e44729804a 0x1b4e30b86d28f1b)) (q (w 0x77e0ef82a10461 0x13aa214c6af0851 0xf9e21183c507ce 0x1abe36e85fd100d) (w 0x1abc36e8adb100d 0x121c2ee47a38a9e 0x16fc37586c509d6 0x148420f87a30fd2))) (q (q (w 0x155435785990b3a 0x200c128854f0aa2 0x94636e880707ae 0x186a1e2c0750789) (w 0x246208ec11d024e 0xd5c1bc43d780b2 0x40e03f81028a9f 0x154625d84b710e1)) (q (w 0x13d2212c48f0849 0x1f242df44f586ae 0x1abe2678a168aab 0x115236ec5ff1341) (w 0x1e8e08e861b074a 0x1ed63f289290fed 0x17da3e4c4cf0ef1 0x15cc267836d0c0a)))) (q (q (q (w 0x1fa612889688fbf 0x1ee23f9c21d0a35 0x1723fdc72d05fa 0x15cc4bb48038146) (w 0xd8433448078a6a 0x176c280484f86b6 0x21fe2ec87a690bf 0x2b4a440c5730be5)) (q (w 0x1aaa451c4ef0ae6 0x23e44b58135027e 0x1ee43fd82b712c6 0x9443d3872d0fee) (w 0x25262d184fa9253 0x13ea3bbc5810eed 0x228c3cf49698a6a 0x15a40fc49c98f3a))) (q (q (w 0x60e0c18378942f 0x9624b4c4ef12d1 0x944463425984a2 0x230e12888c2918f) (w 0x2212477c25111dd 0x944446488584a2 0x22d612888b4911b 0x25c24c0c2511301)) (q (w 0x9444b5497184a2 0x1f1612887c492d7 0x4a007c251001d 0x94400a401384a2) (w 0x284e1288a12802b 0x286a208c2510821 0x9445124a1b84a2 0x28ae1288a30944b))))) (q (q (q (q (w 0x1122f6c2510bd9 0x9441c7404584a2 0x1d9e1288766871f 0x23524a7c251129d) (w 0x9443b848d584a2 0x1ea612887a88ee3 0x2332420c2511081 0x94456248cd84a2)) (q (w 0x28ce1288ab69463 0x1aaa128c251101d 0x3c370480f8266 0x29561ae866a9493) (w 0x2ade00780150d7d 0x1b1a562c0150d55 0x2b4e00780150026 0x298222ac39b08a9))) (q (q (w 0x2922530c1ed0a86 0x13f2524c0150026 0x140a56dc1e90abe 0x2b862a181e90abe) (w 0x2b8e00780150d49 0x2ac2574c1ff1301 0x2bc645a8aef86de 0x2392579c36f04b1)) (q (w 0x22c01c4af58572 0x5e629c817895ef 0x2b1600780131589 0xcce19983390cd5) (w 0x22d257cc3430e65 0x156c2814afb8af6 0xdbc4e24afd8a86 0x17f45788a00938b)))) (q (q (q (w 0x2bfe0f6817895e3 0x312526c88d1499 0xdac4a74b018152 0xaac15782589607) (w 0x2af60f68abc960b 0xd8e1b4836304b1 0x2684489841909bd 0x540098016960f)) (q (w 0x1ce43f24017801e 0x22d42f04b098f36 0x135426e8aa89617 0x2c3e15f8626961b) (w 0x2ada571c01315c5 0xadc3134ab78026 0x189c2d588569623 0x82e13f820a9627))) (q (q (w 0x8fa13fc3570385 0x91258ac20f00f6 0x1eba10bc2170a72 0x10ac2764b099612) (w 0xd8c0e08258962f 0x2c4e29e8b128383 0x29642a1855b1291 0x2c6613882589293)) (q (w 0x25be29f896f0a35 0x211238ec71d12d5 0x2b4412348458bf6 0x2c7629f85c49637) (w 0x1f420f4c1e91059 0x146258fc1330272 0x1adc1974b218aee 0x187c54a432f84b2)))))))) (q (q (q (q (q (q (q (w 0x133626686f08c3f 0x176c155857d0b39 0x13543784b23916a 0x2c9e3058a58964b) (w 0x2ca62ad854309f9 0x1efc4ac882d04b1 0x9141248287116a 0x1fc03d86aa8f7f)) (q (w 0x41447782d89657 0x1efe0f687be965b 0x17cc597c35705c5 0x79c12c4b318b8e) (w 0x2cce16982d90572 0xe6c54a4b3591de 0x160e2c185f8966f 0x20aa59bc821166d))) (q (q (w 0x1a741e1482b8252 0x28be51789809673 0xe2a56bcad70c75 0x1efc594807f00f6) (w 0x1efe0f680850a86 0x2cee26284cb0de1 0x2c9259ec4ef1651 0x9445904b2589ba)) (q (w 0x2c1458d4b3f84b2 0x2c4c15e8831082a 0x203a589c2150c4e 0x8544b7480f8272) (w 0xbdc2f3883092df 0x179e29f82150c4e 0x892081c1c70205 0x52c3554627850e)))) (q (q (q (w 0x1b4c2ac4b1b828a 0x2d0621586f08da7 0xde2427c8dd109d 0x15143de49b39366) (w 0x67e0b8819e8a8b 0x2ae23dec3031639 0x1c4c3d94b43897a 0xe941d18aaa968b)) (q (w 0x2aae48c851e8747 0x244a52ac35914a9 0x276a5a3c58106de 0x2d2625e875f096a) (w 0x1c6e38d88c31435 0x2ada50dc12302b1 0x207a5a5c4d509ba 0x230c2f04b4d8736))) (q (q (w 0x14ec2a087ee969f 0x17cc20c89a096a3 0x9b40fc4b538b8e 0x2d5623c86f084db) (w 0x285e27d8a1709fd 0x1e1a59ec1ed1679 0x48c3af487b90f6 0x275e4eb82e496af)) (q (w 0x962339c673058d 0xd9c12c4b598ac6 0x2d76156890296b7 0x2d7e2b182670b31) (w 0x1662135c2ad04d5 0x15ec46a4b61850e 0x2d96461835116c7 0x223a148c29116c1))))) (q (q (q (q (w 0x2d542fa4b61861e 0x158446a888d0af2 0x171c42d85e10ac6 0x2c944ed4b558bfa) (w 0x16162c288d496cf 0x127e2e4849f0bc5 0x2bca2c2c5630b09 0xd8c0e14af386ce)) (q (w 0x29ce29a8a7296d3 0x2b4a4edcb0d13b5 0xc741a94b0d89aa 0x2db6487863a96d7) (w 0x2dbe0918ad7148d 0x2aaa032c065045d 0x2be05980af052e 0x26b2019c0330c69))) (q (q (w 0xadc56540b389a2 0x18d615b8ac0852f 0xc4a4d6c2fb1621 0x73c3e443138bfe) (w 0x1f2626d8410839f 0xcba555c52915b9 0xc0c2f3432f91de 0x1efe18387be8bcf)) (q (w 0x1612560c5fd16c9 0x1abc4ed45858b1a 0x276e15b8af48b1b 0x2ba1d1c3830745) (w 0x14f458940af851e 0x1c6e29e871a9597 0x2a6c56ec00b133d 0x178c2d6844d09f2)))) (q (q (q (w 0xb6425882d30b4e 0x20da27cc34f0226 0x48c55945e38a46 0x26843bb894e9537) (w 0x2ace4128b2e8eef 0xc2c1ab890f0e29 0x28d2185c7130a16 0xe3c4b8888d0ad2)) (q (w 0xbfc2fd8965150e 0x22e431d4569856e 0x2bd65a58ae8950f 0xdbc588c3671449) (w 0x2d62589c5c70eb6 0x230c2f085e50b96 0x230e0f68b288bcb 0x2ca618683030e31))) (q (q (w 0xbe2597c07102b9 0x131c2664b598b4e 0x133657785e4898f 0x15ac565841507ad) (w 0x257c0e043d78d76 0x2bec46a41c186c6 0x1aee50685fd16aa 0x142a4afc4cf15e1)) (q (w 0x17f42e38b471622 0x171c4e58b669597 0x216c4a58b1895f7 0xbf44b2897105a2) (w 0x26043aa494b856e 0x15ec00780150026 0x25962fd88b30af2 0x160a58cc4b5097a)))))) (q (q (q (q (q (w 0x228a2c1c4dd06de 0x1c725b2c50b051a 0xbf415b863511f2 0x15a429b893e8e3b) (w 0x15fc11c4b718bf6 0x187a5b9c4ef0a6e 0xdc25bac203073e 0x131c2764b77863a)) (q (w 0x243c34144ed8396 0x2cca5bdc37b16f3 0x14bc3ad4b33916a 0x14b43c3452f8e9a) (w 0x2d7c2ef4b7d8a66 0x142c2b9888d0ac6 0x29ca2efc5c70bfa 0x224a3e3c4ef0f8e))) (q (q (w 0x29cc2fe88a30466 0xc041eb42338ab6 0x224e565875087af 0x26d645a89b504b1) (w 0x29ce29685270fdd 0x4c00a800f0715 0x2e0615e8b3e96ff 0x1fd25c1c36305f1)) (q (w 0x2e1e3d28b858b76 0x3ea5c4c5df0a76 0x2e265c487b7061e 0x1e1249bc43d126d) (w 0xcac3b94b8b88da 0x177a5c6cb890ab6 0x2e245c687b70a6a 0x126c2568ae29713)))) (q (q (q (w 0x27a64f4815c971b 0x1e4a5c7c0750a66 0x1eac41d4b918b6a 0x16ec35447ab8b8e) (w 0x29ac5c78b889727 0x14cc2df4a6b9712 0xee61dc870e972b 0x21ba5cbc5b50e2d)) (q (w 0x2e5a5ccc49b095a 0x692535cb8914d6 0x14025c4c08b0222 0x2d222b3c5670726) (w 0x16442b4b9b8f7a 0x1d7a4b7c53f12de 0x2e6c3de8ab915f6 0x126c25686f095f7))) (q (q (w 0xd8c5c082f8973b 0x85408b81230ebe 0x15ac0f4839b0792 0x17ec3fa84ef0a72) (w 0xf2653585bb15f6 0x1d7c277856716cd 0x1ef42dd8ab90fea 0x2e0616381dd1736)) (q (w 0xc745cfc28904b1 0x25bc13385ab05e2 0x14fc18185e70482 0x13bc56a496f842a) (w 0x175c4b785bb0fea 0xcc416381dd1702 0xf26535844f0792 0x9641a981c90551))))) (q (q (q (q (w 0xbe415e8aaf04ea 0xde405d83570e16 0x107c57d833106fa 0x1d7c02f8117090e) (w 0x5740ac84e709d2 0x8545cd87bd1436 0x11cc47185e68553 0x190c36286850552)) (q (w 0x113c1e48675110e 0xc0c44742a994d6 0xaa43f583c98a7e 0xf243d242a994d6) (w 0x2ada154ca6b0552 0x15fc4a7849b095a 0x171c2e98aa71342 0x12b42b085dc8793))) (q (q (w 0x171c5a383c91696 0x142a2ebc1230ea2 0x179e2738487129e 0xf261e485c7096a) (w 0x2d1c5118b4d0ea1 0x208436483c90422 0x175c0ac863b0c8a 0x1edc3d785fb0a7e)) (q (w 0x1ef2154ca6b0552 0x1abc3af43c98c12 0x205a1e4c3c90246 0xd5c2e385f5096a) (w 0xf2444d833111ea 0x175e59c86408793 0x1eda1e4c5ff0791 0xaa41e4860988da)))) (q (q (q (w 0x12b400b42a994d6 0x1a1625883c98936 0x24923dec5b30f39 0x1e74471c4ef03de) (w 0x52c0a285b30dc2 0x2cfc0f48994828b 0x51437d85ab057a 0x16d43cd8b430e9e)) (q (w 0x51653582a9042a 0xaf61c5838710ad 0x1e7441084550ad5 0x48c50d85b30c76) (w 0xaa42da86af0e9e 0x3120a2c14514d6 0xcfc3354455832a 0x14e44ca456b866a))) (q (q (w 0x516154814514d6 0x171c2ff84cf0eed 0xaa40a28b908a73 0x223a154cb97028b) (w 0xaa4395853f1652 0x26520a2ca6b028a 0x3fc37042338466 0x1dde07f892a8553)) (q (w 0xce4163825d06f9 0x1260248a9484bb 0x142a19cc35f0281 0x215e0a2882b06ae) (w 0x23d638b85b50e55 0xcec1dc492b90ae 0x2e644a743b98662 0x27bc388836f0afe))))))) (q (q (q (q (q (q (w 0x171c25a84bd1472 0xc7c54c496f8bf6 0x2cfc22384450bc2 0x1c8c277882d02f2) (w 0xee416381dd0b76 0xee629f85c70bf6 0x179a222c4b1169d 0x1b1439d8711168e)) (q (w 0x171c3388675104a 0x16ec4ba8b608bcf 0x1c5c16d85e70772 0x11b4390896f0bf6) (w 0x51642b892b028a 0x11ca1dcc5b50fd5 0x74c56345e7889e 0x4c00a8384905b))) (q (q (w 0x113242bc3970726 0x3c2f680150712 0x13842f345ed8026 0x25d603a8a469257) (w 0x206a1c1c38308a1 0x11ca1d0c0630742 0xf841e0445189c2 0x29ae495879a9447)) (q (w 0x23c2093c1270741 0x23c625885c90876 0x246a54acb4109d9 0x290c20683990016) (w 0x2c842b0855b1206 0x1dc438d82110556 0x12c42f285770a76 0x11122bbc30f0c0e)))) (q (q (q (w 0x5a38dc5c7168e 0x2241898561098a 0x17f439f85c70906 0x158426285ec802f) (w 0x1dc604483130bb2 0x17f407485c70906 0x51407880170962 0x245a00bc92b0772)) (q (w 0xcc437249178252 0x15de2bb80fa9237 0x27ba553c53b0bbd 0x2b562bf8ac789ba) (w 0x142c4a7871b0791 0x171c0788b4715aa 0x193413e471b8bf6 0x2dec0a0867d0666))) (q (q (w 0x186428583571072 0x1cbc39b84bd0742 0x245c00187450e7e 0x11b4553871b0aee) (w 0x3b407980f101d2 0x14e200bc017028a 0xe8600b8a6b0946 0x137429cc4ad1491)) (q (w 0x2240ff894f09aa 0x1c6e2e385fd0a16 0x120c25185ff0ee1 0x120e2e3814501d2) (w 0x1e4a3b8c4871535 0x178446a83310282 0x15cc2fe85c70f56 0x1dc400b850b06ae))))) (q (q (q (q (w 0xe843a784830f36 0x126c29c43a1802e 0x1b040c180f48907 0x15dc48787350d06) (w 0x142c2ef83570f26 0x1e6c38d874f0a76 0x3a400b83a108da 0x14e647a83a1828a)) (q (w 0x121c2f08abb129d 0xd5c387833b11a2 0x17ec2e3850b0aee 0x11b4390896f154e) (w 0x1c5c29c814501d2 0x11bc1dc41458742 0x4d458743a1828a 0x11bc0a243018602))) (q (q (w 0x31a1d0c3a10f36 0x11c41d043b98146 0x17645c243a1828a 0x177e0fd82d68a73) (w 0x2ae23b8c2031171 0x103c2ce483981e2 0x99c5ce85791166 0x171c446894f0ac6)) (q (w 0x2a0c27248b996aa 0x205a47ac4870bb6 0x25be094881781e2 0x1f1e2ad85350f8d) (w 0x19f23b8c12d0ee1 0x29ae09688fb1546 0x245215ac2b50f6d 0x1eac2788353063e)))) (q (q (q (w 0x245624d843b0bb2 0x22e4583849b0a71 0x1e3c15a8ac11576 0x12f416284e1089e) (w 0x1f0215ac7fd0ebe 0x18ac504453986ce 0x5ac2048043013e 0xa940d681b108ae)) (q (w 0x19f41ba864d1196 0x80c3b889110d06 0x1cea021c35f025a 0xcc4ce4409904a) (w 0x10ec226816302ca 0x103c0b180288ee3 0x22e43b886f09173 0x22450686291116))) (q (q (w 0x142c14982890b8e 0x163c28c4771821a 0xbc01b80c912b6 0x4342268033133e) (w 0xc42c780c8805f 0x26f438286ef0a32 0x1dc401785ad0b52 0x15ec506888b021a)) (q (w 0xa4c146828916ca 0x1caa017c83b0a16 0xa94385802f124e 0x142c144837511ea) (w 0x9dc2bd80430ffa 0x12f44008331116a 0xd7c096888b0e8e 0x1024360863b0d06)))))) (q (q (q (q (q (w 0x1d7c35d87b70f1e 0x15c419f8434805f 0x6c40b582850086 0x1b34326810b035a) (w 0x80c488867b0cfa 0xdc2021c35f025a 0x16ac15c851f051a 0x164411b86648217)) (q (w 0xb4213870b0192 0xb4c4c181fb0016 0x1caa0b5c41f05ae 0x5ac074886b1066) (w 0x22420d84130216 0x139402187fd0a16 0xff42bc84870fea 0x270c42d8a0112a6))) (q (q (w 0x102431d86c1005e 0x1d7c25e88010f1e 0x28342e3888b0e8e 0xbe3d286bb0f6e) (w 0x962021c0710e15 0x2bc45778b9d0a72 0x42e3148a0d164a 0x4c47283890649)) (q (w 0x171c26f8015001e 0xe7c3b5416b960e 0x16ec5a841ad8e9a 0x3fc4cf844c84ef) (w 0xc7c1618353001a 0x10ec3d5883b0b5e 0x29dc278816b0936 0x18a42e3830f01f6)))) (q (q (q (w 0x142c48a8b0681ff 0x1d540788b4282d7 0x54007801310de 0x5ac4a7849b0792) (w 0x113c07f8ac11576 0x171c314847109c2 0xa1618f85ae81ff 0xc9655d8b7702d5)) (q (w 0xb0c226800d133d 0x65c06240db81b6 0x28cc2bb8ad10336 0x10ec06d85af09e2) (w 0x167c26f8293086e 0x15ec15588e51226 0xd441a485d91076 0x1a0419284b10bca))) (q (q (w 0x113c07f85470f9a 0x171c314847109c2 0x259453586be81b7 0x4c4378357111a) (w 0x2c1c26f8015001e 0x158c258849b0792 0x113c06d8a350bc2 0x11c431485c709c2)) (q (w 0x158c133859c81b7 0x19f4465880c81ff 0x151c13b81ad15b2 0x1df4091892e832f) (w 0x65c5a287510e32 0xa242cf8547061e 0xd4c560835706e2 0x2d4c238831d01fe))))) (q (q (q (q (w 0x15e44f7840f096a 0xcec39b419781b6 0x1784222816a8337 0x2c1c489849b0af6) (w 0x103c07f416b8b8e 0x6b606a882e81ff 0x9de399896f0e29 0xa4e397896f0e21)) (q (w 0x208c3a1896f0e49 0x9de13b8293025a 0xa4e09681290e21 0xdc2192c847103d) (w 0xa121a4c24d049e 0x3c00982590712 0x1f0426a84f1002a 0x6242e38a390a16))) (q (q (w 0x17643d585e1129e 0xa160c486290b8e 0x16ec0238541142d 0x3c00983850716) (w 0x126c31487c1002a 0x15e45634353850a 0xd9c1b682c286e3 0x2adc4b7886e8587)) (q (w 0xf241a987cd08e2 0xb0c51c84b50962 0x4c1c583890b5e 0xdc400a85c7001e) (w 0xb0e31482850936 0xd4e2e3836f129d 0xbcc0fe811713a1 0x219c3a842f385e2)))) (q (q (q (w 0xff62eb815c8793 0x3c420dc67302b9 0x172442b44358676 0x296221bca591292) (w 0x15d422388570b92 0x137e2ad8a8914f2 0x1c52272c39f0c1d 0x126c437451f88e2)) (q (w 0x18a4388828506e2 0x112400585de8aef 0xa3445a89b5043e 0x267c1668a428893) (w 0x126c005883b1402 0x1994209886f1232 0x142c26f85ab0892 0x28a4389853b0e62))) (q (q (w 0xb6c09688230e4a 0x147c5068629089e 0xb362388577097a 0xb3438c8b71071d) (w 0x19fc59842cd88e2 0x115c54586b90ade 0x1e1c291839f0252 0x12f4574874c8aef)) (q (w 0xa2443d458f896a 0x254c5c688b516a6 0x15dc27985d90a82 0x28342e384e50b1e) (w 0x11322bbc2cd0252 0x2e3448c883b15ba 0x56433280e90826 0x16ac2d4863b0892)))))))))) (q (q (q (q (w 0x14ec398850b0616 0x283422787891452 0x1d72185c12905b6 0x28e42858b53161a) (w 0x163c1ab890e8b1f 0x1d40ad863b0812 0xc2e09486290616 0xb2c2c7c4470a05)) (q (w 0x17642ad854112a6 0xc2a2c8ca770b8e 0x15de2c882cd0aee 0x15a43be8af50791) (w 0xf2650685c70a0a 0x16ac1cd84490cc9 0x1cc42858893103a 0x1df43d980750a76))) (q (q (w 0x16442bb83c9071e 0xf261668629141a 0x22ca0b5c88d02d5 0x3fe2bc88d501fe) (w 0x1762224c4c50111 0x80c4c244c58946 0x15de2d987e48ad3 0x26d22c8c4dd15dd)) (q (w 0x167e251884916c6 0x16a62e985b30f69 0x4a403a8b6d02b5 0x175e2da879a8b93) (w 0x177e24d84ad1551 0x7a458286cf04b1 0x150c2ad85a30b96 0x3408089c083d3)))) (w 0x2b7c21d817b02ee 0x94c445862912be 0x362518849136a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,1491011),(2,238047958655001),(3,8449455562006065258644),(4,19949194611137382822494212),(6,77380587534781988138819705),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,76473081297118850762317849),(12,137454457438398),(17,1261038134985170951),(20,515044718053547161499015979150),(23,5192923331154305664700088859680820),(25,108313439338637),(26,846777897163571333),(33,1116971880478351369),(34,828761849185288349),(35,1026940575633997924),(36,12617964789824101752839),(48,89464348038143194538647559),(50,10920940892388331929607),(55,1261030437329993745),(60,70126147164355531113824388),(65,92369178460297),(66,1031423831812808851),(68,140754267463902),(83,1153060608197230779),(87,8523413693229088104591),(89,120410953269398),(90,113260906021007),(92,2547999),(108,9445804952206936891567),(109,5192923331457939171253430602358837),(111,981886983952621719),(112,14647012062339038109700),(113,34088887443478),(114,548888),(122,1585320401323089951),(123,1612345848115683335),(125,139104932913336),(126,968373436358566035),(127,1153060606720843959),(129,55616823417928518548504709),(133,9445872512796605014136),(142,15089828501747556081668),(147,51682885181447),(152,212945636025492529259076435972),(155,689133764974657566),(157,10920940888539705516040),(160,391847256468676633),(162,1139537711398584407),(163,9150553421901131186296),(169,963857191877664901),(181,633901772937310542003183124638),(188,1040457421158686884),(191,140751515803838),(193,1441203012210237461),(196,16979976351),(201,193520556802065),(203,5192923331457311981954924477603893),(205,819740898182479925),(207,66499000473372251483439244),(214,3468235600881009205267),(215,1697914238821498888),(218,67405731727066671241920652),(224,549700692145356836058130727057),(231,123709823377553),(236,1121500773102297223),(237,138003474841748),(239,10920940921525658525704),(242,10773348927599706152964),(244,9445872514449094074537),(250,8707908163811694452869),(255,140754267005087),(256,1135034664748851407),(261,10847144917140509089798),(267,69823915520285844989608071),(276,1153052361591742654),(277,9297974246605583335548),(281,1139537711398723705),(283,833265998501306502),(284,1121527164670107874),(293,1769972931565568044),(296,1040433780048076967),(298,10920940892388331913241),(299,1153058958661312671),(300,12483674284),(302,1441321209106374676),(303,140752589545662),(306,9445872477612233072813),(309,7674633752569565028488),(310,851279296895164548),(315,4665370204451410028807909928263733),(316,887310293809905828),(318,10551960975468025602070),(319,8191075032088662097983),(322,1153060609539670175),(328,1153051262549614759),(329,711652309847171095),(331,100617462030469),(337,175925887344657),(340,6641535013599545688116),(346,348491185593014775802605515408497177190453),(350,70126220757662196286144644),(352,124258908332179),(353,77380587629332838147088437),(356,8449626711987856973988),(358,633901773859499118649049538584),(367,279253416688271382),(372,125356406186036),(377,470472832268456805746699124823),(384,1040432130579177619),(389,42540427931310086819854510847456370713),(393,16980385999),(397,120960708673605),(402,13023838213036252061721),(405,1121526065091354845),(406,140752388055195),(407,815247201609703581),(409,1819512527668027438),(412,391846156621307929),(420,105015575683230),(425,1153060607593275551),(433,105015642783903),(440,139104932716703),(443,828762947890700311),(447,80273342496835),(449,188022797295683),(450,108311694327940),(451,109411205955716),(452,116008275722372),(453,124804368744580),(455,9335174022960856342696),(456,1459221259950268420),(460,125358017388676),(464,1139537711398125655),(465,262474421489161483201370275844),(467,4464580466589988847624),(472,126458200178887),(473,176478126571600),(474,126457663250566),(476,62870046294216368882516103),(477,8191322758109539254407),(479,7563957791726800871560),(482,12101532530699741241369),(483,139103590326429),(484,77380587629333388506964055),(485,15053020595190753755202),(487,112709740839044),(489,113809252466820),(491,8523427204028507168921),(492,120406322233476),(493,436900847075950640),(494,1139536614907412668),(499,12987985065750416695304),(503,1153052362061488304),(504,66800715437450194964250757),(505,16711999717),(510,3837283093786361233416),(513,1612345848116158543),(515,12987985065750416711748),(516,227054990057503),(520,139103120564383),(525,2213847999418284015624),(530,1585335794821341201),(532,262472305868950137102397882384),(538,238710573406298120),(539,9445872502353862181033),(546,1153060609606402205),(548,1153058959064309979),(552,136353804386401),(553,1540282755446136851),(554,467994533489602041545992814728),(556,436896997308817439),(557,126457663250599),(565,3837193009700259790856),(576,175926021529617),(577,1139532215585505332),(591,1139540462795194525),(596,9445746397714998100125),(608,1540281106178498585),(609,262472003637517751443241058334),(610,16980418785),(611,9150598493085333971064),(614,9445872498505571098781),(623,1153060609539760357),(626,463918594066292758),(630,5192910944804508034723052925460600),(632,15436906723),(634,140753461043263),(635,1049447026616762533),(636,139100570427549),(645,16980435134),(648,9445804952206869774512),(649,436899746759032880),(655,136900472274968),(663,8412471989218493407262),(668,140751381422239),(674,1153058409173934249),(676,1117020816129425449),(679,21476401212),(680,2150175607069896720337866884235308),(681,846777897163571353),(682,66527433310268),(684,1639370194458083372),(691,1139536614974398628),(692,13208332683068834242601),(693,1819512527667970077),(694,68916557090809215412502669),(696,201218077605934),(699,125359358943328),(705,137452846440607),(706,139104127623351),(710,9445872488607483420768),(711,1062977070777999524),(712,140751381323935),(719,1153060607928754357),(724,1153060608129572960),(740,391847256133017625),(747,123157382897760),(748,16980418780),(751,1139533865859792992),(753,1612349146651205719),(754,1153060607593136285),(755,136354475475031),(758,8412706209390170570900),(769,126457663250575),(772,123707272921142),(774,1751936540138848260),(776,1769950938648330244),(777,130857119236286),(778,2515281262251981717995589676318748),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,7748447747163028619411),(783,31435871731111196889497625),(784,824258248953725061),(785,3547445),(786,391851653239873558),(787,1035927981732978822),(788,17181941965),(789,3318031),(790,3350799),(792,3481873),(793,3547409),(794,1031424932129742981),(795,1040455772629680294),(796,1396149973036507155),(799,3449113),(801,3514649),(802,3547417),(803,3416349),(804,3547421),(805,3383583),(807,3547423),(808,1153052361591603359),(809,3350821),(814,13023869716791220813832),(815,3481897),(817,3547433),(818,127558852591782),(819,14499618272979467206722),(820,1783483730447679532),(821,1819512527466643500),(822,1842030525603495980),(827,1121496924677243028),(828,3210048754887929675798),(831,3547447),(834,139103053660188),(838,3547457),(839,3252549),(841,990910128676315293),(843,12876304794493026664514),(845,3449161),(846,3481929),(847,3514697),(849,14942340130748496445506),(850,756685010740740136),(851,14610298737421724516418),(852,1026900988382969956),(853,1134987379439861884),(854,963850593599782998),(855,139103321907359),(856,270242368672964630),(857,3449175),(859,16845750444),(861,1139547057448984696),(862,130856783405215),(863,819735405523927094),(865,7895918079571503816727),(866,3514721),(867,1035908187637710950),(869,13245230641827243393032),(870,3481959),(873,32947139744644019507281964),(877,684627416702812184),(878,139103322226878),(879,1008886589873487968),(880,810728206269186100),(882,226503422304287),(883,2629913),(884,12101532540045589946385),(888,1117012568181407864),(890,3416445),(891,62870636590033324993511560),(893,824256599485046934),(898,828761849185206425),(900,7932955736241568268447),(905,16711999672),(909,1139537711398641716),(910,74961850249151015686406264),(916,20856405592772658254225414),(920,16711999714),(924,1031424932129874068),(925,170430141227039),(933,140754468454575),(938,711649014467035166),(945,1130504673687732372),(946,139104932700348),(947,1139547609687842997),(948,1044961022799282325),(949,423386198426705951),(950,13909313428480787251208),(951,8781650096413811916950),(953,9335174023513095176360),(954,14942159953224739758086),(955,8117414157133750182035),(956,1013431976714305681),(960,76170776073269245562290324),(966,12101960385859286278169),(971,9445804950009323200717),(977,1012738319093439244299231444996),(980,815248850004713617),(981,140754468700333),(990,125356406153268),(991,1139536611954204825),(992,140751381446815),(993,1540287703248216083),(994,828762948696899734),(995,9335092958717722132648),(996,139102650802335),(997,1860034479557894169),(998,140754199961769),(1000,1116972980930379896),(1002,1035926876180766772),(1007,127008694001823),(1012,76473819184913246393303190),(1016,1396146123605008409),(1017,8560329705973257527431),(1021,9297992278594801811480),(1025,59847953106111429574983815),(1027,15504023750),(1029,175925887426591),(1030,188023401332823),(1031,9297875169613139968124),(1032,2892057),(1033,3579091739243838603272),(1034,855785096552554646),(1035,3468379728163981434902),(1036,1121496924677243037),(1037,3468379737509561810952),(1040,3383639),(1042,3383607),(1043,247718872306884616),(1044,154485544902678),(1045,391847256132886548),(1046,9335065933273747398801),(1048,1071984270166614182),(1049,1261055728110739476),(1050,8523395679382683246727),(1051,1612349146718330967),(1052,3468379728164115685401),(1054,56826191963905616159858828),(1055,1139538264443338916),(1056,9335115471767049961629),(1057,175925887311889),(1058,139104932823228),(1060,1153060607593193645),(1061,1139534415548293293),(1062,1153058409375654078),(1063,262463237929012188374643032068),(1064,828762948696793238),(1065,1139538264443338948),(1066,436900847076171846),(1067,125908712800453),(1068,2892097),(1069,140754468831420),(1070,828762948898119830),(1071,76473007717346079250292900),(1072,139103322210492),(1073,2629943),(1074,57429843203460139597349006),(1075,3800466176179530096665),(1076,756688860037414952),(1078,1153060608197492924),(1079,981897982155882520),(1080,262470492037476332793191841836),(1081,16040542380),(1082,7932928714643804070023),(1083,846777897163399315),(1084,103366442524819),(1086,99516138307731),(1087,1031445273027510324),(1088,140754267463870),(1089,833250047327371304),(1090,105015844151461),(1091,3416373),(1092,1153060607593390268),(1093,140754468380829),(1094,12819292332),(1095,139104932921528),(1096,1153058409375244457),(1098,3383655),(1099,63777626210742464689619076),(1100,1153060609606516829),(1101,16980385980),(1102,125354527137816),(1103,138548666081304),(1104,34088887443494),(1105,15504023718),(1106,193528073035870),(1107,1017933926738911410),(1108,1071983720075149383),(1109,125354526547992),(1110,227055460081734),(1111,3837359667078345834504),(1112,3837359668177857462280),(1113,140754468847838),(1114,139100905971886),(1115,3449129),(1117,828762948898160788),(1118,16712007864),(1119,1139534964633067667),(1120,207264250781766),(1121,1139536614974202025),(1122,71335183677961894706487477),(1123,6789226077373397647508),(1124,1126024165750956215),(1125,3514711),(1126,9187334333253415149718),(1127,1139534965237235890),(1128,436900847075967036),(1129,1153052362061512877),(1130,1153060608801169580),(1131,31435023104310517017395208),(1132,153941761531912),(1133,193528073035868),(1134,1787965337157812228),(1135,12101519014403300991001),(1136,1261030437330010129),(1137,1044962122512277637),(1138,9445872498503289585822),(1139,846777897297813668),(1140,3837359667078345818120),(1141,1044961022798503973),(1142,12101532525202183102489),(1143,103915996954781),(1144,1139532766213562525),(1145,990912328638914717),(1147,756695457309204614),(1148,828761849185280148),(1149,1396163717401862169),(1150,92368640614409),(1151,163279154610184),(1152,2287643984011888607240),(1153,9335174028461703037104),(1154,828761849185247365),(1155,163279154626568),(1156,154487222747158),(1157,56829324605287432133439569433671221335),(1158,130856582103199),(1159,1860034479021023257),(1160,1396163716931960863),(1161,140754468847806),(1163,819741999438700567),(1164,117661570228358),(1165,226512079347743),(1166,153933305774085),(1167,77380034150468127577997446),(1168,66497856770734981748236428),(1169,125356539822133),(1170,1044961022799282309),(1171,153934379556886),(1172,76167787430468789033402392),(1173,136349643186263),(1174,62870636653085369849487502),(1176,3579091736498750930966),(1177,7674624745369370738828),(1178,137454121574547),(1179,6567757048903082606739),(1180,76169374120719644240347284),(1181,170427993604127),(1182,124258908332187),(1183,1153058409375260853),(1184,175930249445405),(1185,10920940892388331929625),(1186,8523413684433733386406),(1187,9150553435095270719608),(1189,77380587534758896716808345),(1190,8781695141208258961583),(1191,9445872513898734149806),(1192,846777897163235461),(1193,1153060609606852796),(1194,1044962122310688903),(1195,140753462124734),(1196,1022420481855627428),(1197,1022418282630906004),(1198,127008962560166),(1199,1139534415548293279),(1200,1135011021691650204),(1201,8449437547608159715461),(1203,828762948898250902),(1204,129757876101316),(1205,828762948898226326),(1206,66497856797758229383905413),(1208,9445872480361213518005),(1209,1540282755445891091),(1210,1261055727171264537),(1211,1071984270167023814),(1212,140752388079788),(1213,1135033560404377661),(1214,170427993546777),(1215,1130533264211607716),(1216,1153043562075881631),(1218,1612345298226176038),(1219,207262103035926),(1220,188023401275414),(1221,1026907584580100126),(1222,1026920778719633462),(1223,98966516506685),(1224,138553766936697),(1225,16913301625),(1226,15302295673),(1227,1026919679208005684),(1228,1135032458745421929),(1229,1153060608666992797),(1230,7047444454062500708488),(1232,140754468716734),(1233,1153051262549622865),(1234,109413554888838),(1235,1261023840260128773),(1236,1585320401323122719),(1237,1072087508416986776079123554312),(1238,1040432131384615062),(1239,1396163716931960851),(1240,9150589481488167305336),(1241,279256163923689480),(1242,9445872497403442348204),(1243,140754468438189),(1244,13208337187766832390185),(1245,153933305790481),(1247,125358687854678),(1250,1126026915335233695),(1251,66527433293872),(1252,810739199237718068),(1253,1153060609606656188),(1254,68916889231285583149793437),(1255,1116978477884440637),(1256,3800484194429417340950),(1257,138555109965944),(1258,74960337607122626161082516),(1259,4058752127205888016406),(1260,16980492510),(1261,9445872498502954016926),(1262,544992731194376212),(1263,16980361406),(1264,7637744768021773295756),(1265,9298127387684947132540),(1266,1589822351347335190),(1267,13209454081026391023695),(1268,544992731194359816),(1269,1135029716073283614),(1270,1153049063459520688),(1271,139104932970718),(1272,168797668150216573936684183442075429158916),(1273,1135012121739755550),(1274,120960709066900),(1275,12101532540046328512520),(1276,19949194611138482535448580),(1277,108312969494662),(1278,175930249535519),(1279,10551960978765486694414),(1280,16980345020),(1281,269902968788186869195566759980),(1282,194065480204296),(1283,89464348038150891455676424),(1284,1819512527466668073),(1285,1044962122311065775),(1286,16980025517),(1287,981902380337037398),(1288,3837202016899514548249),(1289,139103120580789),(1290,122060220711062),(1292,227053312335894),(1293,1261055726500126740),(1294,9335097462319832539309),(1295,950360688592978068),(1296,170431214968879),(1297,12101532531250101272584),(1298,9445872513896452366510),(1299,215511728767022),(1300,16711999710),(1301,9445732868772563509405),(1302,7674638256168252850309),(1303,140752387932319),(1304,1126030763625996460),(1306,139104932954300),(1307,31433842382079911780335624),(1308,139104932839614),(1309,1126021966526472382),(1310,1585335794821480477),(1311,999917328869679127),(1312,99515802632220),(1313,124809335308436),(1314,126459139039334),(1315,1261055726500126728),(1316,981897982156111924),(1317,1585320400517718047),(1318,6789226075725204127913),(1319,3088737),(1320,1747456585514975276),(1321,193520556818449),(1322,1819512527802261548),(1323,1139548160517742812),(1324,1153060609606852828),(1325,436900847076171798),(1326,463924094242095191),(1327,227056064118871),(1328,8449491592453157101716),(1329,193520556818509),(1330,68915560935102388437680260),(1331,62870636653085369849487496),(1332,120960977502356),(1334,1044961022799421613),(1335,140754200355000),(1336,1585320400987488287),(1337,126459139006569),(1338,140754200338616),(1339,16711983288),(1341,6752265023136403062824),(1342,815243901531111464),(1343,139104932896952),(1344,1153051262548844593),(1346,1540287703718486038),(1347,154485075001366),(1348,136905171460325),(1349,33249297426092078395867158),(1350,227054990180374),(1351,1035925232349929606),(1352,563003285842878486),(1353,2150175605558518084890695901233196),(1354,5192910944804508079759049199165560),(1355,8053768216),(1356,1126026915805282482),(1357,436899747228540953),(1358,16710811672),(1359,139104932520105),(1360,8412679160296561352741),(1362,1134986279256858705),(1364,1008926177124515936),(1365,89464975227449398050234376),(1366,14906410421716219519017),(1367,1153060608667254963),(1368,140752388079791),(1369,227061969379350),(1370,436899747228737567),(1374,1031427681043259561),(1375,8560329705974398263431),(1376,139100905988253),(1377,4464580488032411901977),(1378,1135026966690889852),(1380,170978085101599),(1381,139103724544159),(1382,990907379897245829),(1383,1071983720074371111),(1385,1035947774888738918),(1387,154488296628246),(1389,1044961022799356073),(1392,125907236135081),(1393,981897982156013608),(1394,8412539555860442194052),(1395,2150158270771006118244577152786476),(1397,2535563670948496279326199804018734),(1398,1540287703248461831),(1399,140752387956895),(1400,1139532766280851615),(1401,12819202207),(1403,59243416400319521383055493),(1404,756690507694317608),(1406,1139536612960837796),(1407,1040457421158785193),(1408,53199193144132843315757192),(1409,9445872513898734149815),(1410,12483698857),(1412,67706081564503874487107636),(1413,9445872513898734067886),(1414,8486506689886686535782),(1416,77380587633842486565519519),(1417,77380587534763294762762270),(1418,55617081744409742328144007),(1419,9445746397716005118112),(1420,626472923554372674790940729431),(1421,9297983259302731743356),(1422,1153058409308160169),(1423,9150301217023463555192),(1424,1044962122311000230),(1425,633901772826603069157905178793),(1426,1117015316825890936),(1427,1139548160047980764),(1429,9297920205609078169724),(1430,6789217066326187810969),(1431,153933305774097),(1433,9334881263145949929620),(1434,6789217066326523355284),(1435,1860096053349900313),(1437,1117016417612955768),(1438,1139537714687156393),(1439,8560329705972452130985),(1441,436896994691325972),(1443,1153060608331341983),(1444,633901773822614611312606175319),(1445,1004414879304769590),(1449,140754468593854),(1450,1139547057784545400),(1451,9150296695277598482455),(1452,1130507972356915350),(1453,105015038804127),(1454,76473745641158271279947921),(1455,9445872507302469673133),(1458,139103724937391),(1459,77380587624842434270453880),(1460,67102135271650004401569934),(1461,860291444757594268),(1462,1265559328208117785),(1463,463918592455548936),(1465,136904701681871),(1466,3837386685925653028889),(1468,1445703313302937625),(1469,391847256133074969),(1470,125355600846953),(1471,124809201172684),(1473,6752310066280509202582),(1474,136354743648309),(1475,136354744139896),(1476,8117414157133615865989),(1477,136900472733736),(1478,1139532215585407016),(1479,66523205148692),(1481,1026900988382969909),(1482,25233924137),(1486,1139547059999326328),(1487,105015844151468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733146,get4 s2733146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da0bbc39f1515 0x80c30f417b83d2 0x10de2dd879a83d3 0x172e487863b148d) (w 0x10da307c2030fcd 0x78c21a44378ece 0x1dcc2d188c483c7 0x156c52c8a7f10da)) (q (w 0x2db450d44358a82 0x2cdc28e464d86be 0x24040ad81fd0c76 0x21244da46738252) (w 0x1a062958b748cf7 0x2d6a367c57b16b9 0x11a377c7c10b22 0x23540cd476789aa))) (q (q (w 0x216c2f085630962 0x28020cdc5c70662 0x155424385638662 0x142c25a835709ce) (w 0x171c3ae898b0112 0x1ed626e8b0c8ee3 0x126c512853915a5 0x1e7c3da8af115de)) (q (w 0x2bc229cc6290b8e 0x11c24d881d89aa 0x10243ad8b130f82 0x1e745be85bf0dc6) (w 0x11ca023c6290b66 0x16cc3d8879d1296 0x16f422785b5008e 0x207e3518a08808f)))) (q (q (q (w 0x13aa411c56b1559 0xdea417c4230922 0x208c41dc35d053a 0x774039813a9047) (w 0x1f042c88b108277 0x2e3440e48478b8e 0x1d34314884715c6 0x5ac3c9481d8ef6)) (q (w 0x211c3b38af082d7 0x212620486e48ecf 0xa606582730051 0xa6c36288a50b39) (w 0x21ae2df89c70dd6 0x3d43be84090d81 0x121c40e8b8d01fe 0xa6c1ab8510903b))) (q (q (w 0x1e7c29489c70aaa 0x156c52487c70af2 0x13d443545118662 0x13ec2bd85210aaa) (w 0x3c00a838b116a 0xcc42ad88570026 0x1b1446d859c89eb 0x16fc4e386eb0536)) (q (w 0x22d4144817e8f8f 0x1f1c29085990b2e 0x156c28884f50af2 0xcc4256849b090e) (w 0x216c2ec85b5103a 0x1d620bfc0470ab6 0x1ebc19888471092 0x216c2ef85d701fe))))) (q (q (q (q (w 0x5fc023855b0bb2 0x5fe1568258808f 0x215c00a838b10bd 0x12b424d8013001e) (w 0x13d610189d6855b 0x61a288c10d0899 0x1914077815d0036 0x15b40d2401b8c92)) (q (w 0x1a5c24a4187939a 0x15b603b8166892b 0xdf234bc069134d 0x11a19fc33f0542) (w 0x1f1e27080478bfa 0x176240ec60d0d21 0x122c2734847890e 0x16f4495485f896e))) (q (q (w 0x2d1c33d871a90d7 0x10243b8867b8a72 0x121c3718a5f0b6a 0x16fc37586c509ce) (w 0x1dc61838b328e37 0x1eca38dc5fd0e35 0xde41ab850b101a 0x17840b5833112e2)) (q (w 0x220c22785c70f56 0x5ae24384e1044e 0x20840b58a5f0cf5 0x16d427385fd090e) (w 0x1b8c376868d0f8e 0x1c6c2df86eb0d8a 0x1b1442384e682d7 0x5ae0b585bf0dd6)))) (q (q (q (w 0x1fe233dc04111b9 0x1dc238dc54d0bc6 0x211e3a78771821a 0x14e42f187670f39) (w 0x17dc2b7857b108e 0x2804198837906ae 0x17f431485c70112 0x12f42d9875a8ecf)) (q (w 0x199c1408a26908f 0xa0638d85e3130a 0x14e414087710f39 0x121c275842315de) (w 0x171c2fe80890ece 0x1f1c423815501ca 0x12f425b84bb096a 0x2254376868d02d6))) (q (q (w 0x16fc37586c50dc6 0xa6c2d0416b8b6a 0x13ac54089c68a73 0x17f44a984870662) (w 0x178e2ad85c70bb2 0xf0c1de801f0721 0x1c6e52785be803f 0x1f1c0b585430bc6)) (q (w 0x13362fe84cc82d7 0x1c8a0b5c16b10d5 0x293445a45e38b66 0x1d9e15b82fb069a) (w 0x29223b8c5b50f3d 0x149c0b548478936 0x1f1c119877090db 0x103c459423390da)))))) (q (q (q (q (q (w 0x254c1568b230af2 0x17f42e381ed0bb2 0x1dc620486e2855b 0x226243dc5b30fdd) (w 0x1b041bc84e70662 0x10244c548838d06 0xd5c56584b51106 0xab443d850b0112)) (q (w 0x5ac3e385c70bfa 0x2632449c86d0466 0x1f1c44987190f7e 0x21ea3dfc23302d6) (w 0x220a449c7c7055a 0x2241ab84b5121e 0x224c2e385fd0a16 0x16cc59e87b09107))) (q (q (w 0x21b43df88830f66 0x512119c2330f8e 0x5aa1ebcb3d07ae 0x149c3cf47bf94e6) (w 0x220e0b585b510db 0x22d4582820d0481 0xbec0f68abd068e 0x14843e387bf1106)) (q (w 0x265a1a3c23302d6 0xaf23dfc16b0b6a 0x11cc2908301027e 0x113c3df8297135a) (w 0xd1c0b584e10b7a 0xd1c1eb87c70466 0x5ae11987c7089e 0x8ce023860b0b52)))) (q (q (q (w 0x8ca14bc16b0aed 0x23b2119c047098a 0x5ac2eb42bd873e 0xd1e08e86948603) (w 0x321ebc43b11e5 0xa5c4ca860b0626 0xa5e01283c0801b 0xc4e251817b164d)) (q (w 0x15de2bc8b5f16d5 0x225454682dd0a1d 0xc4e30583128a1f 0x17e436f828b1629) (w 0x2aa422684d5072e 0x1d641b785830bbe 0x16fc376868d1016 0x2ccc19885a70b5a))) (q (q (w 0xb642b38b0905aa 0x7b4086830712b6 0x13cc390879b010a 0x8cc00685270b6a) (w 0x1d9c55e456782d6 0x8cc18985668b53 0xe7c5614567801a 0x16d43cd85a90f5e)) (q (w 0x24722d4c52702d6 0x195432b86110eea 0x159c18985a88baf 0x21ec2b3c233001a) (w 0x8cc0b587e70626 0x5ac1d042338ace 0x247430c416b8466 0x16cc35443138eea))))) (q (q (q (q (w 0x90c16582468743 0x11c59e83008acf 0x1402023c233001a 0xa445904301872e) (w 0x182c27785350ab6 0x5ac0068233116a 0x7dc180416b808e 0x128c0b583dc8467)) (q (w 0x90a006c00d008e 0x9644aa88310516 0xaec15c838504a2 0x5ae2dd87ee808f) (w 0x9460068471170d 0xad2145c00d170d 0x343148b5516ce 0x1c5c340877a8523))) (q (q (w 0x2c6413b42b58f3e 0x2d4c50083490962 0xb0c06d819707aa 0x1c8213bc62905b6) (w 0x9dc3f3878516ea 0xb6c187888f0a42 0xad42fe82510516 0xa443db427784a2)) (q (w 0x66c4684291801a 0xd5c4598487096a 0x65c5a985791402 0x9dc14882c301b6) (w 0x1cfc258843681b7 0x1ebc390807503c6 0x36c3f287850fd6 0x36e13b8251001a)))) (q (q (q (w 0x36c00686071709 0xa141b8884681b7 0x21520cbc6070c52 0x3bc08e83cb0916) (w 0x57452f863a823b 0x65c3d2411d823a 0x1dec433874f001a 0x36c3cf879b0e2e)) (q (w 0x11b45c240db84a2 0x66e06d800d032f 0x36c0cd846d0f49 0x42c01740db801a) (w 0x1fac017c2c5001a 0x1c820cdc00d01b6 0x36c0cd8471059a 0x108c08e881a8337))) (q (q (w 0x1edc5a488b10842 0x1d1c292807503d2 0x1f3c40087f50f1e 0x222c1cf800d0fd6) (w 0x1e1208ec19b01b6 0xf2406d41e38792 0x9441c787ae84a3 0x78c1cf852b03d2)) (q (w 0x17f406d811d0336 0x11c41858724823b 0x1eca0cdc00d0ffa 0x343fe819b071e) (w 0x1ff42fd811d01b6 0x1eda08ec00d023a 0x12d40bb419b8d76 0x1d7c4d0856f0246))))))) (q (q (q (q (q (q (w 0x212c357888d11aa 0x11bc3958b750f6e 0x1fd43c787fd0a4a 0x36c08e84a3001a) (w 0x4742ff811d08da 0x1fac017828a81b7 0x19ca017c5fd001a 0x15cc285807506ae)) (q (w 0x24fc3c287210f5e 0xf24303853b028a 0xbc3038471028a 0x476236802f81b6) (w 0x226c198880b0335 0x5de4ba86430d16 0x11bc0a2800d0215 0x1cac3c781770ebe))) (q (q (w 0x47406d846f028a 0xbc2ff802f001a 0x36e08a8962805f 0x24fc4b885851469) (w 0x5de2ba89768217 0x1e620cdc60709bd 0x16e43c841e388ca 0x94615b82f483d3)) (q (w 0x146428b805b043d 0x56c51f83c284ef 0x1bb437586450d3e 0xa2e02d82f8850b) (w 0x28120c2c1850185 0x12741eb429180ea 0x56c00e8158856b 0x8241d2861e803b)))) (q (q (q (w 0xa841a0846a8587 0x27fc05c8910859b 0x2401ec03d0082 0x18ec0d6801d02b6) (w 0x4a425e84090c9a 0x56c05d84e88083 0x4a4487863b0d82 0x7433d815a8173)) (q (w 0x19fc322863905ce 0x12ec1e584250d92 0xa7c334866d0172 0xde41bd8341066e) (w 0x2e65bc81291522 0x1b7205dc5b91011 0x16c451429f8992 0x256c49242e7900e))) (q (q (w 0xc841aa430183ee 0xc8624483ca8617 0x110415f814901cd 0x1b1c59e86a481cf) (w 0x1b8429385330d56 0xafe2da85bf0b62 0xd2625e849311a1 0x231a1c7cad702b5)) (q (w 0x56c0ae811701d2 0x3c456b8158874b 0xf5e00087828793 0xf7626b84d11491) (w 0x1e2212c00d0f31 0x17f44a940798a82 0x10743b744378b8e 0x118220ec1c3082e))))) (q (q (q (q (w 0x17dc2d28579076a 0x10341da446b8bea 0x138e25f84e289bf 0x702292c14f0df5) (w 0x16c43e84585829e 0x124c520844c8b53 0x129422645df890e 0x56c394815c8c3f)) (q (w 0x342d8872c8c73 0x4d409f86ac8caf 0x1ec03f86ac826b 0x19a625d86a2827f) (w 0x206a33dc9070461 0x13aa36ec4bb073a 0x5da394c423091e 0x10b406341778752))) (q (q (w 0x157427d43a98156 0x210a3dfc5410edf 0x24c21d9c4270766 0x56a3e3c4bb0842) (w 0x8260318209150e 0x4a4103835d0cf1 0x20c603a8a068cf3 0x3a423c0750509)) (q (w 0x208a425c4af093a 0x14cc12a487b8eea 0x1dd63ba8a0884ab 0x215a1f0c3e10721) (w 0xe5c57b488389a6 0x226630289ec9127 0x1094452c5b10f4d 0x12ca45cc44f084b)))) (q (q (q (w 0x13a21eac3cd07aa 0x23343c942918522 0x148c54581170252 0x1c5c0a2879f0faa) (w 0x120c3d58471023a 0x244c5a984b50ade 0x1e643d385fb1472 0x1b9208ec79d08ca)) (q (w 0xcc43a787930f96 0x1eac2f08353111a 0xc943a743538b8e 0xc9625a84dd09ce) (w 0x120c192857913dd 0x5143ea8353090e 0x11b4238879b0e2e 0x1e9c23287990bf6))) (q (q (w 0x1b0407a411d823a 0x21fc08e4325921e 0x15042bb895286a7 0xd4c258848316a6) (w 0x4743d385fb0b8e 0xd4e2338716823b 0x8da174c2e90239 0x8de28b851900b6)) (q (w 0x25a2059c39b0165 0x2cfa2bbc8570aba 0x1b8456d82c18582 0x13bc3bd8abf11c6) (w 0x10e443689970a66 0x10e416045e18a42 0x2b6c55f88e30dc2 0xf02160c4ef0a6a)))))) (q (q (q (q (q (w 0x198c34f822d11d6 0x1d42df86ed0dd6 0x272440381fd0736 0x14d4277850509e6) (w 0xd4c2f082c10ef6 0xd4e0a784608583 0x1b96035806311b9 0x246238dc71b09d5)) (q (w 0x1e4a3e5c80705ce 0x48c094874f06da 0x2fc010815c90db 0x1a3c00f402180ce) (w 0x19e16087bc803f 0x2fe2bc84d713b1 0xee20bbc53502ed 0xd7c2aa42c180ee))) (q (q (w 0x16160e485848773 0x1ba22c9c593019d 0x1e54321869f0c72 0x21c231cc0710076) (w 0x444154468f8972 0x67e24e819e8553 0x19e23280670f49 0x1a8c1a0856b0c29)) (q (w 0x21fe1cb89f48f7b 0x23162f089870b7d 0xdec1be836115d5 0x15741fd48c793fa) (w 0x24c2db879d10ae 0x13a4529841f0e02 0x17842df86eb0d8a 0x124c39a84650f4a)))) (q (q (q (w 0x1e6c26884d7096a 0x233624383dd0992 0x1e9c46ac5fd0c51 0xf761ee88cd11b7) (w 0x17d44a782951165 0x15406448b38b8e 0xacc23084330126 0x1dec08b805f0e02)) (q (w 0x2e3c4ee89e9165e 0x124c39a80e90552 0x1e6c2df86ed0c8a 0x119c38b843908c6) (w 0x11943d285e111b6 0xacc3bd48cd87ba 0x14402a88df0192 0xd7c46248df8736))) (q (q (w 0x5443a78793118b 0x1184471c117029a 0x1ba4380843911be 0x1e942f084670e2e) (w 0xf0246fc3dd08ca 0x23ae372815b147e 0x1a9c46f86e101a2 0xfd41f584070f3a)) (q (w 0x27d41c68393072a 0x191434f86c5119a 0x12242df86ed0dd6 0x1e843ca84630f36) (w 0x119c38b85e10872 0xf7423287a507be 0x292a466c8db090e 0x16cc3d248db8842))))) (q (q (q (q (w 0x22ca476c46511bf 0x23ac35348f38bfa 0x1b841c680d1080e 0x1e54154887f13ea) (w 0x1bb432284390f42 0x16fc37586c50d3e 0x1e942f084670e2e 0xaa624383dd08ca)) (q (w 0x101e23288e30f49 0x107c0c7831b0779 0x28c20c7c0c9018a 0xac40c7431b90e6) (w 0x484462418f8122 0x5cc0c7831b0f26 0xad42e684850e9e 0xeac02880551492))) (q (q (w 0x1c0420384610736 0x23b43ce82a90c72 0x1bac34f848f0912 0x178421c879b0b7e) (w 0x11943d28181119a 0x23cc3d384670e2e 0x156231848707ba 0x1e6c24988f30f4d)) (q (w 0x15439a848707ba 0x1b94353405588c6 0x63e1938b9e82e7 0x26a154c45d0bf1) (w 0xc6e06480cd03a2 0xf763c8830d0e59 0x101e18e8267173d 0x3c439e45e1847e)))) (q (q (q (w 0x195c39546398e3e 0x11bc23684630e3e 0xa0628282808caf 0x24a43dc84f315c9) (w 0x434162815506be 0x24642098a3a8dc3 0xe5404783fa8e03 0x46408f884e8e6b)) (q (w 0x46408f88dc8f43 0xb4c176861c909f 0xa5417c42ed856e 0x2462439c21b129a) (w 0xbe420a88c58292 0xca4008851b0a32 0x13bc15b843d0b5e 0x233408082ec919b))) (q (q (w 0x10f42d7893d0646 0xb5a176c2b709de 0x13f413a83238202 0x13bc10d825903e6) (w 0x16ba466c2ed056e 0x35c06e82f90bd6 0x13bc4668519056e 0x13f413a82d681af)) (q (w 0x231443945eb83e6 0x105406b85eb04b2 0xbb4466851b0a32 0x35e15b84ef0022) (w 0x1aaa176c5b10fc5 0x1dbc00944158b52 0xca42d7843b10ae 0x145448c805905f2)))))))) (q (q (q (q (q (q (q (w 0x282c5368259056e 0x1052194c57509de 0xe1220ac21d03ee 0x105228ac4ff124a) (w 0x14542ad8587127e 0x35c194851b043a 0x14544fd84fb09de 0x13bc194851b043a)) (q (w 0x7dc28a432981ae 0x146428b821d070e 0xca619480d709de 0x1f44299876d057d) (w 0x161c0fe8075127e 0x13ec4ae85170db6 0x27ec352838708ce 0x14540ee81ed03ee))) (q (q (w 0x35e277832901ae 0x1d429981af1729 0x35c1d787f2835f 0x233a06bc4ef0652) (w 0x14d406b42bf887e 0x342d8879081af 0x7cc1a682d68653 0xb260f982c8870f)) (q (w 0xebe15b88f90f89 0x1f8a20ac85709f5 0xeb431b45158b72 0xa944a0421d843a) (w 0x145e09c856c875b 0x2a4a28dc1d30ef1 0x298c27384e90912 0xb8c10582e48adb)))) (q (q (q (w 0x15d62ff88b28417 0x125e24b84a10de1 0x20b209ac1430269 0x45418044ab8956) (w 0x16a62fe89b68603 0x3fa2cfc5fd0b3d 0x17ec08540ff8bfa 0x107626e841c8217)) (q (w 0xaf22f5c1111125 0x7240e042bd8a56 0x17fe1ce87c68383 0x185231bc52b1061) (w 0xd0c1a443e387c6 0x61e08981868693 0x1ffa104c1250411 0x173422446158a4e))) (q (q (w 0x22344bc44498c0a 0xa8e1a082a28edb 0x168c35b82870a31 0x1dbe29987908a33) (w 0x5623bcc24d12c1 0xfea070c0e113e2 0x1ec23e2c0990aca 0xf841e047b18b6e)) (q (w 0x12ec24a43e18786 0x1d42e54495896e 0x20741f045cb86be 0x1fce17f83ae8f8f) (w 0x16d44c981ed0f4d 0x1e9c0fb8992903b 0x99c13980c4905b 0x1c0400c89450376))))) (q (q (q (q (w 0x13940fe83570ffe 0x169c15c82e505c6 0x45c09e87e30e0a 0x210c38681cd02ce) (w 0x20b44ad82d90662 0x1bb433f868d0f22 0x4f608482c50016 0x254438683311085)) (q (w 0x1a343c8813d00fa 0x4cc30e413d8dda 0x2b14355816f0886 0x2a405580a304b2) (w 0x6ee0498091020a 0x2a40ca836f10c9 0x200c1cd88c0832b 0x12d44f586ab0fc6))) (q (q (w 0xa1c0de81c302da 0x2a40ca80c5133a 0x1d840e6880f11de 0x6541658038832b) (w 0x7341f683eb034a 0x10b456241958ec2 0x6742038864837b 0xc440ca81bd02e2)) (q (w 0x31416d85bd02ce 0x16fc3b081cd018e 0x7c41f84107820e 0x5bc0b88259158a) (w 0x20f40ce81a50d56 0x16d43d3416f91de 0x2a40e6816f032b 0x5be3b080a30156)))) (q (q (q (w 0x5b40ce88ef0329 0x7340b7807d0d56 0x5be3b080a30152 0x21320cac5a314d9) (w 0x13542fa419d8c02 0x1e044c941bd8b9a 0x99e2388809060e 0x187443c88f90615)) (q (w 0x1c6a165c43d0576 0x18cc1528843030a 0x1bb43868aa50d1a 0x1dbc35585bf00ee) (w 0x1d2413382cb0f22 0xf9c24a418580be 0x201455284e90e36 0x1bac362869f0fa6))) (q (q (w 0x1552165c76f0b7e 0xcc40b687610dc2 0x1aac21e88770c3a 0x17c3b782cb00ee) (w 0x264a0c2c1850302 0x6160c28b2b010a 0xb8e3b787710b7d 0x19a2188c46f0fd9)) (q (w 0x1c6c27484770922 0xfae2df86eb0d8a 0xa74210885f10e1 0x20bc1bd833507d6) (w 0x1a341bc833f1046 0x2e5437586c50dda 0x1dbc0b78106866b 0x1b41508aaa820f)))))) (q (q (q (q (q (w 0x15c436b86110496 0x143c52f89af0816 0x19fc1cf820315da 0x1b8c41086ed0cc6) (w 0x5be1ac835d172a 0x15cc13b85351321 0x642d188090ffe 0x168c05783570ffe)) (q (w 0x70c0b787ff0032 0x1dbc3e9880506ae 0x1e443f182e30ec2 0x103440140199012) (w 0x2b14355831b051a 0x5c40b6818f04b2 0x6ec0df81c3064e 0x41c049808b0122))) (q (q (w 0x120419a870d0e92 0x4343e988050032 0x58c0b2816105fa 0x1fec17187610ede) (w 0x1a3423387e302aa 0x1e441888b950dda 0x662388809060e 0x219423f84dd1589)) (q (w 0x22c04881bb15e6 0x1c343a481070126 0x1f4c4028481066a 0x1dbc0b28161021a) (w 0x5543fd82e30ec2 0x1bb434684670fc6 0xc1c3c88311172a 0x2be00c84711012)))) (q (q (q (w 0x21c2083c093020d 0xcfc27384210916 0xb2a0b6c82307d6 0x1d24083870d00e6) (w 0x135456283df02da 0x2bc1ae835909ba 0x1a343628019096a 0xb8c37686eb0ec2)) (q (w 0x5943c8876f172a 0x20143fd830702c2 0xc4408681550fa6 0x119c3f184711012) (w 0x2be0c281668033 0x1d8409e81c7101e 0x4343c882e3172a 0xc4400c84670fc6))) (q (q (w 0x2ba083c4711012 0x2024188810d0206 0x6423387e308e2 0x16b428840af838e) (w 0x246a081c905072a 0x37c3b081a10812 0x1c3206fc15f101e 0x12f40e886c114a6)) (q (w 0x6143b081670812 0x94c08180df015e 0x4342578107166a 0xc4400c84670fc6) (w 0x37e1e884711012 0x1b140b6833f0aa1 0x1bac1ae83590d1a 0x1dbc5ca83350dda))))) (q (q (q (q (w 0x37c3a482670f22 0x4343e9880507be 0x202418884670fc6 0x73455240df88e2) (w 0x614411816707d6 0x1bb409e880f0d1a 0x1dbc1718b950ec2 0x20143a482670f22)) (q (w 0x119c3f1810d0fa6 0x11c440483110032 0xad42c18ac48207 0x2bc40789050b4e) (w 0x119c3f184090ec2 0x4340838b3501be 0x11a057c0190206 0x13bc0bc82d50602))) (q (q (w 0x264c40e85210c2a 0x93405786e30b7e 0x4340818107166a 0x6600c84711012) (w 0xb140aa85b31251 0x43400c84711012 0x11e0e685168033 0x204a057c4b10d25)) (q (w 0x288c1e140df80ea 0x1b5c36c86670dca 0x47446f41038ae2 0xe744fb41078b6e) (w 0x41e083879c827b 0x5fa0afc33701c5 0x279407a41618562 0x2dcc3e540f5897a)))) (q (q (q (w 0x1cc4277810682db 0x10841ce88b0820f 0x5c625b885482df 0x124c3e680410f25) (w 0x48c43380f50ef6 0x11b43cd811d0f2a 0x1514312877a81eb 0x268c49841798c02)) (q (w 0x25e428184b50476 0x215c5248ae10aba 0x11b43cd87c1037a 0x5fe300854114ee) (w 0x15e44c782b510ad 0x2b84341859906f2 0x2bcc50c8b050abe 0xc3c0bf835706ce))) (q (q (w 0x150408e81790f26 0x180453b80f50e9e 0x1b2c41b411d8e2e 0x17cc37d856f03fa) (w 0x140c2d185ab03ba 0x15743df80750a56 0x151442b8a490ef6 0x21b43c987c1037a)) (q (w 0x1d3c08e81170252 0x1c5c2a0860101ea 0x41c3cf84710faa 0x24ca07ac1e305d2) (w 0x2d642fc41078122 0x3d421287a4823b 0x96435b88c882f3 0x19e033817882ff))))))) (q (q (q (q (q (q (w 0x10920bcc42109d1 0x1bac36284e700aa 0x3d43d285270b7e 0x23cc05f848280ab) (w 0x12d43cc85b10f4e 0x1e6c07a87a500aa 0x1e9445c80670f3e 0x128c2ba405581ea)) (q (w 0x3540d54067914a 0x1324033409f813e 0x15607a87a500aa 0x14342b781fd0239) (w 0x741d140678a12 0x15421240d588ae 0x185a02ac0f50f4a 0x105c30140f586ba))) (q (q (w 0x18d409a8814823b 0x17dc203859c826b 0x283c26585790856 0x156c4a98499094e) (w 0x2c5a0c2c5c7164e 0x16cc3f0418f8996 0x6ee2dd80548357 0x29b20f1c1010455)) (q (w 0xa42115c4ef0a6a 0x1da416c423b897a 0x16c43fb425392b2 0x135c4d84267801a) (w 0xa463b1805484ef 0xb2e1118a8f1601 0xb8e027804d05ed 0x29610c80a50531)))) (q (q (q (w 0x1cb210cc4b90795 0x343ed42998032 0xc0600687d685d3 0x1fb2188c00d0fb1) (w 0x11ec54c431b88da 0x16e418d43278ba2 0xd9e1f987b0866b 0xc3a1cec4650f59)) (q (w 0xd0433643a3858a 0xfc62dd87d887d7 0x514396440b828a 0x402a440d8b72) (w 0x8ee091823a884b 0x255a221c5b70fc9 0x51223bc7310ae6 0xfcc01784710612))) (q (q (w 0xd9c3dc853b111e 0xfcc2054367873a 0xc1429d893f00aa 0x1fda182c36714de) (w 0x24fc18283f30376 0x16e41b384650a76 0x14ec1b3893f00aa 0xc1620f89308377)) (q (w 0xc8a0ddc6010375 0xd5c0ce43238576 0x6ec29f814106cf 0x6ec1b38b7a873b) (w 0x6940d981a28817 0x28a20d1c4af0132 0x2bcc0d18ac509ba 0xf8a0d1c2b5033a))))) (q (q (q (q (w 0x1dac53884c107fe 0x68c3b08ab5097a 0x23ec33e88cb0d8a 0xe74198840b06e6) (w 0x3a429f82db0006 0x6ec2dc8749100a 0x554162801701e2 0x1954024820a8347)) (q (w 0x89c28288050496 0x20840aa82c5002e 0x23ec1ac835d05ca 0x4a40ac863b104a) (w 0x1a2c12e85b90376 0x56431e8643110e 0x1260dd81290346 0x1a2c2ea826306f9))) (q (q (w 0xd0431e86430dea 0x57e1ac815e8347 0x6ce02a83090e25 0x7b412940498092) (w 0x223c2db82988497 0x161c27e42538a7e 0x1c8c2778a8903da 0x94e58e853f04a6)) (q (w 0x1c7c129840d00a9 0x51454e425388ca 0x98c2dc83dc84c7 0x89c1848055061a) (w 0x98c238825284c7 0x8a62bf822884a7 0x1c8a131c5b70eb5 0xc3623885b707e6)))) (q (q (q (w 0x62a160c1cd0581 0xc9c437418b82d2 0x2c2c12c87650572 0x16041878a1d116a) (w 0x2dcc2e385fb111e 0x1cb427785371512 0x6ec16d84710e46 0x1cf2193c30d04a6)) (q (w 0xbc54b43418962 0x94c2de84710e5a 0x94e19384f3061a 0xe22186c1290d85) (w 0x110c18d4327801e 0xe7657c879086e7 0x17fc5488ae70171 0x1e2c3c886ff02be))) (q (q (w 0x2e609482db0006 0x26a1eec3430e79 0x26e06680c704d2 0x1f5a063c8291375) (w 0x98c3b0426987ae 0xf8e090815a84c7 0x19ca1ffc35708ed 0xffc03a853b0ae6)) (q (w 0x6ec23287d70f0a 0xffe300846d04a6 0x7b459f831f04f1 0x13bc115824b15fe) (w 0x11b42e983728497 0x15429d83090496 0xcac21a424b87fe 0x181c184802f0ab6)))))) (q (q (q (q (q (w 0x154125831b01f6 0x3ee23684650fae 0x67623b85c10339 0x152125c1131669) (w 0xa5412542798226 0x18fc1f182628497 0xde402f868706de 0xa24198834f0ace)) (q (w 0x16ac59a82d30422 0x92c544823904f2 0x94c0dd853f0612 0x8e60ce835700aa) (w 0x2433e88cb08a5 0x18ec035815911f6 0x4a44878673024e 0xb7a093c2db0006))) (q (q (w 0x7f41f781210536 0x136c3328ae30e9a 0x9a422e84d109ae 0x6042708055024e) (w 0x94c11c819d06ae 0xfcc300853b0376 0x3ec51484b50ae6 0x49c2e48000824f)) (q (w 0xd5c07d805507e6 0x60dd8253033a 0x6ea093c013064d 0x14ec1b38253121e) (w 0x4a4493863b033b 0x1b9211cc1bb04a6 0x18ec419815b01d6 0xb6c00186a7033a)))) (q (q (q (w 0x1e2c0dd82530252 0x296a0cec0010e66 0x82a125c4b70916 0x56c07580630bae) (w 0x1b2433f86451066 0x17fc125819d105e 0x141409482390e66 0x40dd82db0006)) (q (w 0xf5a000c0fb04a6 0x154129800102da 0x60d9846501f6 0xfc207dc68d0a9d) (w 0x94c0aa82c5002e 0x5e232819b0002 0x5c00084650a29 0x1c4c024830e82db))) (q (q (w 0x4162815505b6 0x94c18d816d0376 0x600085b9002e 0x3d200bc30900a9) (w 0x16e4434404986b2 0x22c16582f081eb 0x52c53d836311ee 0x433b83af11f2)) (q (w 0x28b20a5c1c9056e 0x1344571416d82c2 0x21a441987148337 0x177c02a419d81d2) (w 0xd601a80548367 0x24b4062805109bd 0x1a92028c11d0122 0x27a048cb890eee))))) (q (q (q (q (w 0x1b94427815904fa 0x17b204fc06b00c6 0x27d443f8395033e 0x3160e4884b0116) (w 0x2fc47988d50335 0xa9c19b837c8337 0x11941d8419f8ada 0xd5c30089790826)) (q (w 0x67c12d87bd06f2 0x1a8c33784270002 0x1e2c247877f0842 0xcf413c419f8912) (w 0x17ca0ddc5d3073a 0x28ba06cc57b01b2 0xbfc42e420b89b6 0x5643a6877d022e))) (q (q (w 0x1a1c31f8a1b1066 0x12ec51e42398f06 0x19140d188710d92 0x4a41ac819d0496) (w 0xd5c13d81d90efa 0x124c11c837906fa 0x44c53e87150e66 0x1dfc07481bb10d2)) (q (w 0x67602a87830f16 0x206c02f87a90ded 0x1dfc09480410e9a 0x2992129c73300aa) (w 0xebc0a5815314ee 0x94c3be82ff056e 0xe7c52986ff0126 0x28f42748733083e)))) (q (q (q (w 0x67402a80010f12 0x94e3c1815507be 0x45c09487f30ef9 0x20844b980d484c7) (w 0x94c36486c10c8a 0x6741318a910f16 0x43c4805507be 0x18042fa40d58f06)) (q (w 0xe743b1837906ae 0xe3c0e488fc84a7 0x180453b8a2b030e 0x1e241318253095e) (w 0x12d425e874d0002 0x1e441ef819d01aa 0x61e232878300aa 0x96c04c89210171))) (q (q (w 0x18045778a2b065e 0x12bc232878307be 0x35425e874d096a 0x6740c382ff0efa) (w 0x1e0c02a879107be 0x96c4bc409988ca 0xde41ab8a550c02 0xbfc3be8099073a)) (q (w 0x12d425d86a3030e 0x1dfc1318a9101aa 0x67402a87830f16 0x147c3c883df08ca) (w 0x17fc3e181728133 0x147c1318a9102b6 0x1a0c34388210c7e 0x1dfc02a819d0132))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c1ef87910f16 0x266000878908ca 0x5e205cc48902e1 0x16e404c40d58976) (w 0x41402a40998f22 0x3d607a8790820b 0x5c60748b430f05 0xde41ab86010379)) (q (w 0x1d340dd80550472 0x5ce2dc80e902e2 0x7140be86010659 0x2c411c837906ae) (w 0x1540898a7d0202 0x5cc57184dd0b72 0x3a40dd81710e9a 0x13ac1f2819c82e3))) (q (q (w 0x6ec24985b9031a 0x1b2431e864701d2 0x15408987330c8a 0x45c0b841138b72) (w 0x1194074811302b2 0x2643c880f50e2a 0xadc47c876c81eb 0x2b8a089c60105fe)) (q (w 0x1520b8c7c1037a 0x29743c441738576 0x1e0c24381798002 0x5c20c3c4b508ca) (w 0x10447d874d06ae 0x1dfc17f85c30efa 0x6e402e417180aa 0x684048819f036e)))) (q (q (q (w 0x1df411088ef1442 0x1e240e4814b04d6 0x124c39984b50002 0x27c4634091883e) (w 0x1b040b880910e9a 0x1a3433f86450c9e 0x23f435c88210c5a 0xf2c353842700be)) (q (w 0x123c498881b08ae 0x5e41cf85ff0926 0x11c438a82631522 0x1e243c5877f00aa) (w 0x61c2dc84b50002 0x1e0c07a80990f22 0x44c3be409188ca 0x1c5454d84930082))) (q (q (w 0x16e43bf805508e2 0xad457140418e9a 0x1f0204fc7830082 0x654579414b8c02) (w 0x15e4300814b0be2 0x5c62db87870a82 0x26404f81e900aa 0x11943c180910082)) (q (w 0x38a04fc79101ea 0x44c2fa877d06ae 0x5c457185cd0c02 0x147c3c1804104c6) (w 0x27c1ce85b900aa 0x26407a84650122 0xdb40de40418f22 0xe7c2938ac28123))))) (q (q (q (q (w 0x27e1a580548133 0x15207ac1f100a9 0xb4402a411383ce 0x5e616a805482e3) (w 0x1520c3c2d300a9 0x43402a419585fe 0x67616b8054821b 0x1520cfc2d900a9)) (q (w 0x3e402a410f821e 0x406080805481f3 0x152084c10900a9 0xc1c02a4115822a) (w 0x6de0f580548343 0x1520dcc2fb00a9 0xadc02a41bb85fa 0x7a615c805483cf))) (q (q (w 0x1520f5c34500a9 0x7cc02a41ed83da 0x7ce0fb805483e3 0x7e20fbc2c50629) (w 0xb3c02a41f9858a 0x8e61a780548443 0x152129c34d00a9 0x239c02a42639122)) (q (w 0x9ee477805484d3 0x15213ec93f00a9 0x23e402a426584ca 0xa5649c80548513) (w 0x152153c8b500a9 0x25ac02a42b792e2 0xaee4b380548573 0x152165c95b00a9)))) (q (q (q (w 0x188402a40fd81fa 0xb465098054859f 0x152169ca0d00a9 0x275402a42d58f92) (w 0xb664e6805485af 0x152022c04500a9 0x1c02a41d983b2 0xb7e1e38054800f)) (q (w 0x1dca17dc70500a9 0x21f402a42fd858a 0xc1e39c805485ff 0x152184c8bb00a9) (w 0x206402a4085810a 0xc563d48054861f 0x15218fc88b00a9 0x2b3402a4327934a))) (q (q (w 0xcb63f480548657 0x1521a2c9db00a9 0x104402a434b95e2 0xd3e4d68054869b) (w 0x1521b3ca6100a9 0x2af402a432f865e 0xdce596805486df 0x1521bec6bb00a9)) (q (w 0x257c02a439d89f2 0xf1e38e80548763 0x1521ebc8c300a9 0x1d9c02a43e58b3e) (w 0xab6156805487df 0x152119c23300a9 0x42c02a43a5874a 0x1e616280788217)))))) (q (q (q (q (q (w 0x1520a2c2c50289 0xb1413643f38aa6 0xb1643c805484db 0x1521d7c3af00a9) (w 0x29b402a42c98592 0xe1e1c3805487ff 0x15206dc0db00a9 0x94402a40d781ae)) (q (w 0x6600c805484a3 0x152057c0af00a9 0x4d402a440b943e 0xa6614c8054826b) (w 0x152191c32300a9 0x8ac02a41e383c6 0x8bc56783c280ab 0x173c0f485ae8457))) (q (q (w 0x7a40f5819c881b 0xcde19b83ea83d7 0x20221f5c5e30e55 0x72c25444118b6e) (w 0x173426885f08887 0x4b425e89d088a7 0x1fb423187e288af 0x11de06b842488bb)) (q (w 0x1f8a23dc33b01c5 0xd0619e833b0682 0x11fe40588631275 0x1662240c4710fc1) (w 0x1f62241c913080e 0x16c43f185b3086e 0x11fc3ab448b8902 0x1f6c50782030b22)))) (q (q (q (w 0xab45b2849b0f06 0xa9c2fe85d911aa 0x1f643f1848b0662 0xab624085b30b62) (w 0xbb223fc173126d 0x4d2245c481073a 0xee42aa87ad06ae 0xe9a09ac5330902)) (q (w 0x1c1c29982a500e6 0x7740f986ad008e 0x1204086819f058a 0xbdc15687ac874f) (w 0x8b41bc81fd06ae 0x1c1c0e6816700be 0x1bb434686631086 0x7cc09b8533172a))) (q (q (w 0xcc4240810d03ba 0x120209bc757074e 0x1c1c15282ad938e 0x14cc3ab86ad008e) (w 0x176c17640478902 0x11c1cb82330656 0xb2c205817902e6 0x12041d38331026e)) (q (w 0xd9a023c757021a 0x2c541534137872e 0x16c415687e30536 0x1ab410b87db0a4e) (w 0x214198813f026e 0x11c3c181ed000e 0x1552023c10d0902 0x1ab410b87db0a4e))))) (q (q (q (q (w 0xcc409b813f06be 0x7b400380850f5a 0x11c240810d060e 0x11c09a8480800f) (w 0xcc4003c0070f06 0xf7421b87e2808f 0x11c003848b010b 0x11e1988084800f)) (q (w 0x12cc5bf855b0829 0x4d62d887ec810b 0x4de48b830d0f59 0x4fe258849b0109) (w 0x49e21e843b024d 0xa2a10bc3010269 0x7c4281405980b2 0x161c2fc428b8abe))) (q (q (w 0x171c2f48b02855b 0x42e0ca810a85db 0x67212fc60504bd 0x22c4f042f783e2) (w 0x2fc5c6408b862a 0x1e4419487830336 0x11943c7419b8b62 0x4b423d43078336)) (q (w 0x11b43c7430d86be 0x15e45c643298336 0x1042fd89ef1166 0x66c3c783290f0a) (w 0x103c20c85968653 0x15042ad8435171a 0x66c3c786070652 0xc1e1838783005e)))) (q (q (q (w 0x1e3c18380411715 0x181c21a40418336 0x19629980648337 0x1f82183c4a71111) (w 0xec43af4329950a 0xcae40584a308da 0x20941d8873b0ebd 0xcac341846d0946)) (q (w 0xcae44d800d0662 0xcac3ec846d0355 0xc462d983108357 0x26220cbc1970355) (w 0x16d40cb42dd85ba 0x11b43f041978356 0x31608880c48357 0x7a195c5e105e1))) (q (q (w 0x10200fc6a70852 0x236c347436786de 0xfc421243a78ada 0x1c7c23687d70a82) (w 0xfc21d8c5bd0902 0x106a205c331086e 0xfc2034c0f300d2 0x89c31c84b105fa)) (q (w 0x106a17ec5bd0902 0x16f4240871f00ea 0x66a17ec2fd0816 0x2a84205c55b0b1e) (w 0xec411382fd03ba 0x1c7c205842485fb 0x11b43eb85bd0902 0x102e1d882fd044e))))))) (q (q (q (q (q (q (w 0x103e03a88ff0c6d 0x8c258887b0e79 0x198432f86430d12 0x102c0ee8637081e) (w 0x109413e819b0f5a 0x1f7411383b105fa 0x181c00087db0f76 0x1f5c2de84810e3e)) (q (w 0x181c13142fd88da 0xbf402083b18a8e 0xcc41a088448817 0xfc420543418816) (w 0x103c0bd8a58881f 0xbf4020860702f7 0x25f41b88756881f 0x283c1638671104a))) (q (q (w 0x12c4256849b0c72 0x7742058341081e 0xbf40208a9f0f5a 0xd062de84810e3e) (w 0xd041f8844715f9 0x181c13182fd0082 0x5ec17e80410a8e 0x5ee17e80410c0e)) (q (w 0x1020c2c60b0309 0x7b402042498492 0x3e40b9817883db 0xc54533832e81f3) (w 0x1ec020426384d6 0xbf610188d680f7 0xae2122c2450081 0x2aa20a1c1430376)))) (q (q (q (w 0xfdc50742b98ac2 0x834195434188f2 0xb3c01a802b054e 0xae0db81b903ce) (w 0xb3e26e884b0369 0x1d72195c5b10531 0x104294852f01ae 0x1d5c234875887e3)) (q (w 0x29fc020802f084a 0x21021fbc195153e 0x107c14d859b0afa 0x215c27b83c504aa) (w 0x77425880af071a 0x10411c849f05ae 0x1bb4331855b01d2 0x1d5c2df86eb0d3e))) (q (q (w 0x2be3af8155001a 0x3ac49380f70261 0x2254057872f0d2e 0x1d7437686e30c8a) (w 0x109423b83870b7e 0xb6c07484630eb2 0x343ab875303ce 0xfdc3af83f10082)) (q (w 0xfdc3af8041171e 0x22fc12c40af8ec2 0x9a41b7811309e2 0x110415d834f054e) (w 0x21d401587550292 0x343ab80af0372 0x79c3b083f70ebe 0x16bc06e8896815f))))) (q (q (q (q (w 0xd41a7832d09e2 0x44c1b781e7030e 0xe8206ec1b904d2 0xd41b780dd0292) (w 0x3760f381b910ea 0xe2c07bc3d70741 0x79c0dc88750056 0x37415382bb0292)) (q (w 0xdbc188402b8372 0xd02015c02b07de 0x17f4168885b16a6 0x34169888d1402) (w 0x22342fe874a81bb 0x374098c253054e 0x134421282b881bb 0x277c21b885b053e))) (q (q (w 0xb4c05f888d0bfa 0x4c402080dd089e 0x182c183402b8056 0x4c62e389ca81bb) (w 0x214a0c3c00d0f59 0x343e842398a86 0x1aac23384710d5a 0x66c2a0808484a7)) (q (w 0xc7c23683b1005e 0xf6400686f10c0e 0x21635583cf07a6 0x2e4a017c079005d) (w 0x1bc4042802f0472 0xf4c1c2838b001a 0xbe35583cf07b2 0xe2c5c780f70081)))) (q (q (q (w 0x94c36d84650fa2 0x1e601786ad0d56 0xb4420682d511c9 0x1b1427384b50bfa) (w 0x1f441c585bf0dd6 0x1ab423186df08ca 0x3a42268487005e 0xe141c486ab00f2)) (q (w 0x14b409f86a8810b 0x3a422680850a42 0x1f441e783d300f2 0xbc356846308ca) (w 0xbe1c286ab0712 0x156c280826d086d 0x2e4c1c2838b0472 0x63a017c6ab005e))) (q (q (w 0xf342bb40798c0a 0x3de2a586d2810b 0x5ba0c7c54b1405 0x128c09f416f8976) (w 0x66e08882ce827f 0x10211cc5fd0905 0xabc02042538a8e 0x44e089804084ab)) (q (w 0x102136c5430081 0xc0c020429f8a7a 0xace1598040855f 0x102155c2ab0081) (w 0x1fc020423d847a 0x6de0db804080ff 0x1020dcc1b90081 0x83c020420d841a)))))) (q (q (q (q (q (w 0x8461088040841f 0x10210ac2150081 0x8d402041ef83de 0x84e1098040846b) (w 0x1020d0c1a10081 0x9040204017802e 0x8fe11f80408483 0x102123c2470081)) (q (w 0x89c10f40418486 0x88e1138222843f 0x7e20fdc22703f5 0x89c04141f9844e) (w 0x20611380808107 0xe8a0fbc22703ed 0x15340814227844e 0x90e2d8802e8207))) (q (q (w 0x285215cc4891351 0x7b427f42bb89b6 0xb462dc802e859f 0xb5e12184650fa1) (w 0xfca146c28d043d 0xb3a181c1e70376 0xb5c356430784da 0x90c23887d085af)) (q (w 0x94c00b88bc8487 0x1b6c34082d10623 0xcb600086c70486 0x18ec21188950501) (w 0x1d540d983a5115e 0x2e40b788670712 0x1b7c017838506fe 0x29d4354852108da)))) (q (q (q (w 0x1d400086c7073e 0x1afc13e8253032a 0x90c36d82d1065a 0x90e16b87d10c02) (w 0x187a017c02f0b62 0x9b42cd42d1887a 0x200400087f885af 0x9541558258865b)) (q (w 0x15741c985028683 0xd3c2da81ec869f 0x2121b7c5330a42 0x73c385437f87a2) (w 0x190c50d8b2f0ebe 0x1cac19e82c70cea 0xb1e52b880901d2 0x7b420a85a31486))) (q (q (w 0x14ac1a7855d03ba 0xdbc3f0837f0ffa 0x118c1e883cd0a42 0x11b423784a10726) (w 0x1234201801e86df 0x1a741a1818d0786 0x19044048647112a 0x57406e863d0c76)) (q (w 0x13841ef80e90442 0x1d41cf87cf1002 0x1234200801e8443 0x1a740c6880d0786) (w 0x18ec32086471042 0x7e1cf815d0c7a 0x1d7c08b81fd1705 0x198c4ba815b045a))))) (q (q (q (q (w 0x1a541f086a10c8a 0x7c07780eb0c36 0xe24404803b0686 0x76c2268a57087a) (w 0x7740fc81e70442 0xdbc27984e107be 0x1d41cf87cf1002 0x11bc39586810f6e)) (q (w 0xe4c23187e10ffa 0x7a075c46d0942 0x295c07488090686 0x3ac280897f1486) (w 0x21c04980950e8e 0x13841ef873507f6 0x1f3c400836f09e6 0xe4c23187e10ffa))) (q (q (w 0x11bc39580750942 0x7e21880b708da 0x8c410280270f8d 0x1acc45b87c31286) (w 0x1a6c15e8075073e 0x7e2ae801e8127 0xec33d81230141 0xb440ce824303ba)) (q (w 0x79c13c80970c56 0xa8c19e87470cd6 0xa0c06e8809075a 0x210c1bd83310632) (w 0x206a050c2a51002 0x12d426780b796ae 0x30c20280a081bb 0x15741fd8087017a)))) (q (q (q (w 0x24c343862f085e 0x1edc00f870b054a 0xdbc27980750d02 0x1ff4237872b0f9e) (w 0x12841c984630fc2 0xb1c0f6401f88da 0x140c2d18a4303ba 0xf342ae826d082a)) (q (w 0x118c3f0846f07a2 0x7c23684a10726 0x32a00fc3d1010a 0x1cb2025c0cf0096) (w 0x4cc0174087801a 0x141c03340a18272 0x2f644a89b880cf 0x30e08481b7033d))) (q (q (w 0x32e12486270489 0x22f2075c2550491 0x7b418440ef84a6 0x1fac22782168213) (w 0x16542f9413388e2 0x184c45441398b16 0x2954170418d86ae 0x235455442178542)) (q (w 0x1eba110c301017e 0x114c3b6856f09ea 0xb4c180822109a2 0x15cc22982208463) (w 0x88618082310fce 0x884090802b0f5d 0x1fb418082d50eb2 0xa9c1f680d88057)))))))) (q (q (q (q (q (q (q (w 0x171c2b081310bba 0xc7405384f081b3 0xd1447282bf1342 0x36455484d10112) (w 0xb4c01587210286 0xc0405f85c705aa 0x2852015c5b50fda 0x44c12440a7876a)) (q (w 0x13e107804f04b2 0x4c642b84af13e9 0x50e14f82111641 0x140a01bc03703f1) (w 0x1574110c26d03da 0x14d43cb423190ae 0x226446985188487 0x1a043dc42558ae6))) (q (q (w 0x13c12042838ffe 0x4c007802e809f 0x4e215800f802a 0x5621785650b39) (w 0x942150c1b702f1 0x9460dc821302a2 0x2bca151c1330fad 0xefc00742c780a2)) (q (w 0x82c57982ac85a3 0xb3c110828b0b46 0xba105c26d09b6 0xaac027824900fe) (w 0x9b4082837303d6 0x13e0f681a101f2 0x1a082c42109c5 0x6f400742218342)))) (q (q (q (w 0xb3e302825f055b 0x3aa170c0ab001d 0x101c11f40eb8226 0x1344007423f85de) (w 0xc06151872085df 0x17f406c8453001d 0x7a40b84309817e 0xaac10882468633)) (q (w 0x8140324247853e 0x816147822280cb 0x67218ec40d04b1 0xbda087c10f12da) (w 0x7a445342f7813e 0xdbe39483a6867b 0x3a0dac1b51389 0x14c102437389aa))) (q (q (w 0x2fc06c82ee80a7 0x1ee206cc5fd13be 0xb9c146420593e6 0x17f43f6428d9146) (w 0x15ec153402b8056 0xb42177c4370612 0x3a168c08b00fa 0x15cc30284490486)) (q (w 0xdfe0a683ba8487 0x2852070c0e10d4d 0xe161cd83b711b2 0x23cc1c3c49b001d) (w 0xcac1c4c8d5017e 0xe5c105432b8b6a 0x15ac00d80e08717 0x130c351816909ce))))) (q (q (q (q (w 0x1d24223882f090a 0x113c23a85cd056a 0x1d8432288050872 0xc8c07e83548037) (w 0x1af416b802f0abe 0x3c2bc837f085a 0x1ba438682b30036 0x82c1cb834f071a)) (q (w 0x8244f381ed04da 0x25f43b089931442 0x19fc44a869f0d8a 0x16fc37686e30dd6) (w 0x10e430a87ff0f72 0xcac1c485b50006 0x116c02b84608037 0x7b4136804081c3))) (q (q (w 0x118402b804d0083 0xe1414b40578756 0x56c4f4828513f2 0x1a7c37686450872) (w 0x16c400d41698dd6 0x4d61c481348037 0x7bc2f5401b8036 0x714008817c83df)) (q (w 0x16fc00286ec8023 0x1614c87b90ec2 0x13bc02a82110639 0x6c2da89931146) (w 0x278a00dc3890872 0x78c1d78179036e 0x5f612881b903ce 0x10e41d7832708c1)))) (q (q (q (w 0xbc08a82a0850b 0x6e412882850292 0x118c00d85b503ce 0x14602883528037) (w 0x2e3c011887b02d1 0x1bb4322868d0a66 0x1ee400d8075172a 0x16d41c48299100a)) (q (w 0x79403040238006 0x1a54306865300ca 0x6bc01283910d22 0x198c0ad838501a6) (w 0x211c37684230c8a 0x2e5427987ff171e 0x1f4c212807508ee 0x113c29983890532))) (q (q (w 0x16d4011801b0872 0xb2418e401b8b62 0x2a442b800f09de 0x11840e1841d023a) (w 0x22c06240238872 0xb1c01140618392 0xbc41a814d08c2 0x10e418a81c900c2)) (q (w 0xcda011c2b501fa 0x28244e3837b06c2 0x27f446d83cb0d46 0x1bb434685330572) (w 0x2e5437586c50e52 0x118c00d813480c3 0x19642b89f48037 0x135c26888d5001d)))))) (q (q (q (q (q (w 0x2664002408b8036 0x3c26d808b0462 0x16d400d84d709a2 0x14045817c800b) (w 0x7441df40058b6a 0x162d880048117 0x1439380e500c1 0xa6426d84670e22)) (q (w 0x134400788d50b6a 0x1092030c01b09ae 0x16d4074848700ca 0x1bac3628b8f09ce) (w 0x12d422780610b7e 0x14cc00d84d109ae 0x16c40154061800a 0x132403080050a66))) (q (q (w 0xb8406640058036 0x3a00dc1c9077e 0xefc00d802b885a 0x2da2030c2b30037) (w 0x10b4055810709b2 0x972032c1c9029e 0x182054c68d0c46 0x235413b40618392)) (q (w 0x119424380c591e6 0x1bc2083c4650176 0x2d62042c177010a 0x17d423585a501c2) (w 0x41b6814f0296 0x136444141358c02 0x5362278a968293 0x168c41f803709f5)))) (q (q (q (w 0x181c2a0855b14b2 0x4d626d8134806f 0x1be03786e71085 0x10fc26980510b09) (w 0x118c3f540518392 0x1814221800e82d3 0x53203cc1cb00f2 0x1a74115414d82aa)) (q (w 0x1274007417d8cbe 0xe2405d41af895e 0x3120e5c75f09b6 0xe220e8c0bf173a) (w 0x1b2440484e7096a 0x79608386450b72 0x139c41781050431 0x2a43d08378820b))) (q (q (w 0x186c08286c90d1a 0xfc03581cb0232 0x41c0f2815902ba 0x3c419d87cf1002) (w 0xfe3f5872b0e8e 0xfc05d84b10189 0x1ae098800e807f 0xd4c2d6805305f1)) (q (w 0x118c01f4053823a 0x2a602981c2807f 0x2a201fc14d007d 0x119401f40a9829e) (w 0x3162dc87fe807f 0x134c02882b10381 0xf3421584ec80a3 0x26ec4088a52820b))))) (q (q (q (q (w 0x46659284cc820f 0x2802098c03f08e5 0x1abc3db414d9582 0x1ff40e0c3c90252) (w 0x4c401f87e1028a 0x110c54a41cb8e56 0x128c0e5874711e2 0x72e25a81310c16)) (q (w 0x176456081970f6d 0x48c1e4874710c2 0x128c39581cb0ebe 0x20240a287fd0262) (w 0x18ea0e5c03f0fc2 0x7043a341e5915a 0x5143fe81310e56 0x70601f87e11012))) (q (q (w 0x86626388f10de1 0x128c0e0810511aa 0x70640481310c16 0x74c15983bf1675) (w 0x1d1c02f80430956 0x1d7c09188391036 0xe7c098872b0382 0x1f8440481450ffa)) (q (w 0x5720e0c1cb007e 0x1f843a380f103ca 0x1fd20e9c72b007e 0x1584557801f05e6) (w 0x128c08283690432 0x74c2f280b70c16 0x1d40fb86810f6e 0x1ff41cf81cb0382)))) (q (q (q (w 0x20240a284a30c16 0x4c4395803f0fc2 0xad403c401f8b72 0x110c1674079894a) (w 0x238205bc60506da 0x26a082c8430dce 0x108c140409b8156 0x92c35a89310d9a)) (q (w 0x1f3c19485ff073e 0x216442141318fc2 0x3ec364414594a6 0x121c5ce81930f82) (w 0x33a07dc5fd11e6 0xa42d44095812a 0x23441ab87c08383 0x2c944798487173a))) (q (q (w 0x72e05d85fd11aa 0x10b405582b10381 0x1c2c5ce81cd0dde 0x17f446a80fb11e6) (w 0x60400f84b50176 0x3ee19d81cb0676 0x2e720e0c49310a9 0x171c47985f10af2)) (q (w 0x232412c41cb8bfa 0x15ec2ec87ab09e2 0x2d4c4898b9d024e 0x23542fe85c70a16) (w 0xbb424388d0824f 0x202409381cb06ae 0x12f418687b70b72 0x1f8419d80fb0ebe))))))) (q (q (q (q (w 0x21243af40fb807e 0x235450083310232 0x1d1c05d87e10962 0x4663db803f01f6) (w 0x302093c4b10299 0x1a240e18631013a 0xa940a28843096a 0x2ea060c073084e)) (q (w 0x46407d8747024e 0x1fac237801e8177 0xe7c17e401f8176 0x133c05b40bb8a56) (w 0xfc0bd8514816f 0x78403440fb803e 0x466240871e80d3 0x1f8a0a6c46d003d))) (q (q (w 0x11c4392417b82f6 0x24c34341cb8002 0x215c52187be8127 0x2441b6814b001e) (w 0xabc2e241d38c02 0x277c3da875c83c3 0x28020f2c35706be 0x5043a183310962)) (q (w 0x1ffc46a81e508f6 0x3ec094801f0002 0x7de16e82e483cb 0x20ac31d88251042) (w 0x3ec09481e502b2 0xd5c1b882ac8433 0xccc19c81410e5e 0x50600f80fb0e8a)))) (q (w 0xaac25a83051205 0x12c422288f30af6 0x19e410486190282 0x4a41e4839f04a6) (w 0x23542e3801f01f6 0x283 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,1761401),(3,8449572657244570042420),(4,19949194611137382822494212),(6,16979533911),(7,14631420108),(8,4503234731298638596564564281770119),(9,123709689569484),(10,9445804946159421489325),(11,136901613223976),(12,138548733771828),(13,65892951143574597874622600),(14,153933305790469),(15,16643981365),(16,84634842762101855451463685),(17,69219194495667588889190452),(20,515044718533180521813973803150),(21,119860794851473),(23,9798992004),(25,108313439338637),(26,846777896961876020),(27,76473745600619275146928169),(30,28412966742127634680979463),(31,14429388853),(32,8449401510561984184360),(33,1116971880478351369),(34,828760199649271860),(35,1031441972881702973),(36,1751958533391704108),(37,7674638256168252833927),(39,1031410636598706216),(40,569518614692823025249540030609),(41,4665503919204100297630403827720233),(42,127008962355252),(43,4645221509601186605065140856848424),(44,896320791733747847),(48,8043496574799511093288),(50,7933032297433958424721),(51,7261652340915469336242008647065639),(52,270245117452034053),(53,8449590688689067106452),(55,270238519308484625),(60,123709957595293),(61,84121834545192),(63,84121834528808),(64,684622468900487209),(65,83572548509737),(66,9150625517982573060216),(67,684615321202122776),(68,140754267463902),(69,7563957790077264994440),(72,140752186695839),(73,6510911005433887160925144526168089),(74,62871706577759590912499848),(76,544992185599582233),(77,4219253766396932070222623862227076),(79,103915459944500),(80,87421443301508),(82,71938096854073946101915783),(83,8486502191234995634310),(84,569519521387219274613153587241),(87,6752219967892031258649),(89,120410952876103),(90,113260906021007),(91,123707340349597),(92,563003285842878534),(93,31133049948863736691630088),(94,15237479035874883067945),(95,16980304079),(96,470465577827969298342739255313),(97,6936804518167793008680),(98,138553900974133),(99,279253415144636433),(101,574473698252265853157117050920),(106,193520556761167),(107,127008962437172),(108,139102650875956),(109,1031425481684066356),(110,614086269790690275904240951304),(111,3579091739244912386068),(112,69521425950599287017889927),(113,34088887443478),(114,548888),(115,968374535534575763),(117,8560118007649551155240),(119,16711614504),(122,95118829854772),(123,4021840609816753848364),(124,828752501658509364),(125,8053768245),(126,968361341596360756),(127,139102113996983),(128,10000425012),(129,54500599432166288004780937711412518930),(130,270238519308501009),(131,436900842579345425),(132,8449437548705657290792),(133,139104932519988),(134,10268876852),(135,66497856856305024539598900),(137,95118829191208),(138,10000310324),(140,117655797940248),(142,15436669071),(147,16980041885),(152,5030567456314003480531529539756054),(153,123155570753623),(154,136903627563167),(155,963870386418819095),(156,137454591393969),(157,1333156206390616081),(158,12101532540046865457160),(159,9335097462319497199820),(160,2854839771107753016984828016380459285307604996),(161,127008761045032),(162,436900844928311313),(163,9150553421901131186296),(164,1031446924644360351),(165,136903090749599),(166,15100477493),(169,963857191877664901),(175,68723436609558),(176,12483698833),(180,136353871233120),(181,126459138850869),(182,7674683292164526555269),(183,468427693399597064),(184,846777896962129972),(185,12013690932),(187,127008962699471),(188,828760198978109492),(189,136903559970902),(190,8620613410834464250672930269503496),(191,1017928976788996268),(193,1441203012210237461),(194,1139536614907363414),(195,1139528365683712054),(196,16979976351),(197,10478448742390829391884),(198,8781690632656600490047),(199,32946918338680239438708780),(201,193520556802065),(202,136901614297140),(203,1139536065151549495),(205,8227964015537009295493),(206,846774597487591476),(207,846777896022474804),(208,101715093651496),(209,154489773064237),(213,123709420404822),(214,3468235600881009205267),(215,14832746653),(217,63475837256996001871011892),(218,5071174395708444607062881718141068),(219,90718635196456),(220,101717106917416),(221,101717107744820),(222,140752186753183),(224,4612122919274128392221),(229,16710942744),(231,123709823377553),(232,139104865673336),(233,9187509993980585828500),(236,1121500773101920308),(237,138003474841748),(239,10920940921525658525704),(240,1153058409375260712),(241,1134989028707237940),(242,4575333018314037698585),(243,12282388532),(244,12550823988),(245,842263300809064500),(246,125905154768936),(247,8449315930624192716840),(248,125905692565556),(249,125905155432500),(250,8707908163811694452869),(251,103374595022295088962658326),(252,774709854475821097),(253,1026915284114505769),(255,140754267005087),(256,1135034664748851407),(258,1135012117779759134),(261,8449577167441669554216),(262,100617059360808),(263,96218475716648),(264,127005338427432),(265,100616522227752),(266,127005875298344),(267,122112945239815046927032358),(268,4575332992475379998740),(270,1040455772629557383),(271,819750800901324841),(272,8449572640197643239464),(273,1035923583015108649),(275,833265996822650921),(276,1153048513301045438),(281,1062975421308510260),(282,91820295004200),(283,71939646596776408280121521),(284,1139541563448033469),(285,3579060207450451075097),(286,97317853143080),(287,472950223541218124266982146088),(288,8560118009300832780328),(289,127008962781390),(290,8560118003803140194344),(291,1040432680737505320),(292,8560118009300698333224),(297,16712015912),(298,9445863496804613234896),(299,1153058958661312671),(300,12483674284),(303,15101190334),(305,62870046294222966287826996),(306,9445872477611964604468),(307,125352446558295),(308,846777897297674292),(309,7674633752569565028488),(310,15638241320),(315,1117015317564457080),(316,10537312308),(317,103915527053364),(318,1153058409375260724),(319,8191075032088662097983),(321,76170812957718852141391897),(324,828760199582089268),(325,1044961020786090036),(326,1040457420823248937),(328,1130504672009945140),(329,711652309847171095),(330,76169374120717993496444980),(332,138546787024920),(335,15638257704),(337,123159664861280),(339,139100905914420),(340,1126030763156365502),(345,11879456808),(346,14698143901),(347,9445872480361213517876),(348,1585335794821455903),(349,118210788843670),(350,12101528030948404568089),(351,1139534965237276850),(352,7674561691126296838279),(353,3837386685925652897799),(354,103366442246196),(357,1022418281489924148),(358,4612154417530397818888),(359,123708749889695),(360,4422001096852792162627135766306868),(361,16979959860),(362,139102650622004),(364,68916889231285581740482612),(367,139103590129716),(369,855785096552194183),(371,15504023687),(372,1139537163924217958),(375,139103590604852),(379,8449410521610939695156),(381,828760198978150452),(383,84672462872628),(384,123159664394264),(385,103366375186484),(387,1031448572635545640),(388,139104194584628),(389,1135011021490192539),(391,1121496923536334900),(392,16710533160),(393,122414069709916001290829830),(394,797224555756265524),(396,846779546632224820),(397,138555176222816),(399,140754468184116),(400,1010196854899879905402200621122),(401,103365100068916),(402,29319845718411576177057817),(403,109411407282228),(406,8053940326),(407,783720903834050612),(410,138555175993397),(414,1017933926738911284),(415,175924880678941),(416,12483698728),(418,9445872498502819627060),(419,11990775497364351410180),(420,4612122915424159653917),(421,1139532766280671284),(422,139103120384052),(423,127558718431396),(425,8191322758108935544991),(433,105015642783903),(435,1031427681042202664),(439,7139717697535322519705594347487263),(440,139104932716703),(441,122609372594335),(443,828762947890700311),(446,1139547057448484916),(447,8191322758109539328135),(449,188022797295683),(451,139103053660364),(453,8449577147098959609896),(455,463918592052871176),(460,125358017388676),(462,139100570230836),(468,7637672709877039988872),(470,1441220602986995729),(471,828762946817654836),(473,436899745416683537),(474,126457663250566),(476,544992733543456799),(483,74961850249135622187843636),(484,3800421121490753363990),(490,1135030266232430748),(493,436900847075950640),(494,963856090553565245),(496,99143871166988697640960004),(497,1261038134314082312),(498,139103321907252),(499,12987985065750416695304),(501,136354743910424),(505,846777896962039860),(510,3837283093786361233416),(511,1044961022799355956),(515,12819341489),(516,227054990057503),(520,138555109081189),(530,8412152194057900466201),(539,16980418748),(546,1153060609606402205),(548,15503991003),(552,136353804386401),(554,467994533489602041545992814728),(555,31133566534276586880155679),(556,436896997308817439),(558,138546787385430),(575,5866771763054439981108),(576,117658012811350),(587,1117016417478754424),(610,16980418785),(623,126457864577158),(626,463918594066292758),(632,15436906723),(649,436899746759032880),(653,1013431976714281105),(658,968374537145335967),(668,1153051262549884977),(676,1117020816129425449),(684,1639370194458083372),(689,16980344893),(692,13208332683068834242601),(710,9445872488607483420768),(712,140751381323935),(713,77682080885699778205286536),(741,391843406902714393),(748,16980418780),(753,125354527105048),(755,136354475475031),(772,123707272921142),(775,8486511133003174191143),(777,130857119236286),(778,1135033558257049705),(780,1823994134176776196),(781,1842008532686258180),(788,17181941965),(792,3481873),(799,3449113),(801,3514649),(802,3547417),(804,3547421),(805,3383583),(806,391843406231576596),(808,1153052361591603359),(811,1843224),(814,13023869716791220813832),(815,3481897),(817,3547433),(818,127558852591782),(831,3547447),(832,463918594066292761),(834,139103053660188),(838,3547457),(846,3481929),(847,3514697),(849,14942340130748496445506),(856,270242368672964630),(859,16845750444),(862,130856783405215),(866,3514721),(871,9335174025161557270673),(878,3579060206899621445640),(887,140751381299359),(888,1117012568181407864),(890,3416445),(893,824256599485046934),(896,1126017567943016582),(900,7932955736241568268447),(916,193522435891277),(949,423386198426705951),(950,140752388022444),(954,2150098843603495085129571208699910),(956,138551150108828),(966,12101960385859286278169),(977,1012738319093439244299231444996),(984,125356540403766),(991,1121522216464916676),(993,1540287703248216083),(994,8117504253867792375965),(997,127008962691278),(1000,1116972980930379896),(1007,127008694001823),(1016,1396146123605008409),(1027,15504023750),(1029,175925887426591),(1035,3468379728163981434902),(1037,3468379737509561810952),(1039,262470492037476332793191866409),(1040,3383639),(1041,14906410421715883859997),(1042,3383607),(1043,247718872306884616),(1053,175925551816745),(1057,175925887311889),(1064,828762948696793238),(1067,125908712800453),(1075,3800466176179530096665),(1077,83571004678231),(1080,262470492037476332793191841836),(1087,1031445275376517253),(1088,140754267463870),(1090,105015844151461),(1094,12819292332),(1098,3383655),(1102,125354527137816),(1103,138548666081304),(1104,34088887443494),(1109,125354526547992),(1111,3837359667078345834504),(1113,140754468716764),(1123,6490680590218210865775342847918111),(1128,436900847075967036),(1129,1153052362061512877),(1130,2072781),(1133,193520556695583),(1140,3837359667078345818120),(1145,16980361436),(1152,2287643984011888607240),(1156,154487222747158),(1157,56829324605287432133439569433671221335),(1158,130856582103199),(1163,819741999438700567),(1164,117661570228358),(1167,77380034150468127577997446),(1169,125356539822133),(1170,1044961022799282309),(1171,153934379556886),(1176,3579091736498750930966),(1178,137454121574547),(1184,175930249445405),(1187,9150553435095270719608),(1210,1261055727171264537),(1212,140752388079788),(1213,1135033560404377661),(1215,1130533264211607716),(1216,1153043562075881631),(1225,16913301625),(1229,1153060608666992797),(1237,1072087508416986776079123554312),(1241,279256163923689480),(1247,125358687854678),(1250,1126026915335233695),(1255,1116978477884440637),(1257,138555109965944),(1262,544992731194376212),(1271,139104932970718),(1274,120960709066900),(1278,175930249535519),(1287,981902380337037398),(1288,3837202016899514548249),(1290,122060220711062),(1292,227053312335894),(1307,31433842382079911780335624),(1313,124809335308436),(1314,126459139039334),(1315,1261055726500126728),(1320,1747456585514975276),(1322,1819512527802261548),(1329,193520556818509),(1332,120960977502356),(1339,16711983288),(1352,563003285842878486),(1355,8053768216),(1358,16710811672),(1368,140752388079791),(1369,227061969379350),(1370,436899747228737567),(1380,170978085101599),(1397,2535563670948496279326199804018734),(1399,140752387956895),(1401,12819202207),(1421,9297983259302731743356),(1423,9150301217023463555192),(1426,1117015316825890936),(1437,1117016417612955768),(1445,1004414879304769590),(1463,463918592455548936),(1479,66523205148692),(1482,25233924137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x62425a876b0eb1 0x1cfc258844511e6 0xf241cf85c70282 0x1c320a0c0fb0252) (w 0x18602f807100c2 0x209441081f71431 0xad4030815b0c76 0x11643b040618252)) (q (w 0x50418d874900c2 0xc10c80f301da 0x7c0f283c9073e 0x1862dc80fb0252) (w 0x27bc4598579070d 0x1b3c222407191aa 0x24c439b8703083e 0x2d2c48b8817020e))) (q (q (w 0x23541cf8071096a 0x1ecc12987b90b8e 0x1843d7801f0002 0x7840a685b901f6) (w 0x7c300801f04a6 0x3c42b87be80c3 0x453b816a81db 0x5540308227003e)) (q (w 0x1a0453b892281e7 0x89c07d801f01e6 0x1f9a079c15500c2 0xd4401b410788da) (w 0x7c30384b11336 0x1e8c34a40378ab6 0x208434e87c307c2 0x1a40ae863b0c82)))) (q (q (q (w 0x14ac03a80f10b76 0x23540624069873e 0xdb40a58091001e 0x7c000860101e6) (w 0x1d0c01b80c481e3 0x1d7409184bd102e 0x18407d87ef01e2 0x3162dd801f0002)) (q (w 0x184062833b00d1 0xdc4342406981f6 0x3c639787490bb2 0xff40fc841f0f89) (w 0x74c1a780e90222 0x52c42b81af001e 0xdc3b082050122 0x3cc16d854101e2))) (q (q (w 0x7c300806100ea 0x1fdc0938740806f 0x219c03480f3006e 0x314295839f0b72) (w 0xde2dd80fb00c2 0x143408b84b500cd 0x225449383830a12 0x1a8434c86451042)) (q (w 0xe043a982bd06da 0x14ac1cf8867006e 0x3cc03080fb018a 0x7c0008106806f) (w 0x11b43ac4067806e 0x163425a881b0246 0xcd430088d500e2 0x19c1cf806100ea))))) (q (q (q (q (w 0x7c079803701f6 0x48c4848974806f 0x15e4469888c80c3 0x78438c406784be) (w 0xdc41b9406988e2 0x1c425a876b0e22 0xfc01b811911aa 0x1a444f801f0c02)) (q (w 0xfc08c81cb073e 0xdc300825308e2 0x29dc391403f803e 0x7c16d85bb044e) (w 0x3fc09f4069806e 0x227c46a85d9086e 0x1a438c801f0a82 0x11c401b88ab006e))) (q (q (w 0x7e2da801f007e 0xbc201bc2e90ffd 0xd1c1f0403f841a 0x143f1406982ae) (w 0x3c600287d6818b 0x1ee2009c42f0025 0xfa42ea40f3830e 0x3ee211848f077a)) (q (w 0xa3207fc4ad070d 0x14d4215822900ce 0x1f62033c6050f96 0xd8c3844107800a) (w 0x5241bf802e8223 0x49e21c885710fe 0xc8209fc0a3005d 0x133c03c4141891e)))) (q (q (q (w 0x5362d9810680f3 0x2220abc4bd0e21 0x90c21584cb04aa 0x16443ab416b8c0a) (w 0x17641dc82a701fe 0xb7c2fe8047086e 0x6ec07982210a66 0x119c00c800d000e)) (q (w 0x11bc1514007803e 0x2ad42c8875e808f 0x1edc153848701fe 0xf1c2fe84370bb2) (w 0x120400f810d08e2 0x642338007008e 0x7c19e4007803e 0x50c183885704b2))) (q (q (w 0x7c277805502ee 0x194028806a8033 0x11e00f814f01ae 0x79c42880db1635) (w 0x21ac0624051803e 0x19622e8055800e 0x9b40b58099006d 0x19422780550fda)) (q (w 0xa0a035c0070e5a 0x113c02a87ed00ce 0xb6c003872d00ca 0x84c1bb405580d6) (w 0x3a40f1837913ba 0x6e41b381090662 0x18542df86ed0d1a 0x113c02a80f301ae)))))) (q (q (q (q (q (w 0x7c003872d00ca 0x56c012806880d7 0x1d415e8b8f073e 0x1bac34f86ed0c8a) (w 0xdc30a806b0b7e 0x113c02a80f301ae 0x1c39684f300ca 0x75a012c01f0fa6)) (q (w 0x3f414380330192 0x137c01780810446 0xd4c054805300b2 0x53c21c83970292) (w 0x7c0f3811106c6 0x16f400284728067 0x1f5a01bc4e1000e 0x940068037030a))) (q (q (w 0x11944044025800a 0x7c1774037804a 0x1c2284037806e 0x13143f54053806e) (w 0x96012880900a6 0x9400f801714ed 0x654028876080a7 0xdc0bd828310ce)) (q (w 0x1ffc18d80070e5a 0x7c02980250002 0x8e420c80fe800f 0x150421b85d900e2) (w 0x1c01285fb0ab6 0x13c1ff8354800f 0x1a012c01f04da 0x7c23f40378b62)))) (q (q (q (w 0x67c0f48024809f 0x7b40d082fb0596 0x7c08680070ba6 0x98c045802a804b) (w 0x284027802f00ee 0x71c086831505a2 0xdea015c01f056a 0x298c4fe80d5103e)) (q (w 0x12f454886830d82 0xb6c00182a30812 0x1461af812d089e 0x14e003880108de) (w 0x109c03982a50175 0x19610188a080ab 0x1a61cf852b0179 0x1a6419f80fb10e1))) (q (q (w 0xd6403486830de6 0x2e425d806506ba 0xac3a383430382 0x14ac1cf80550e16) (w 0x1a640082db0006 0x1ae00f81f31249 0x70c02781630521 0x1c040358b1f0fa2)) (q (w 0x1f2c29a8413082e 0x13bc40382e7051a 0xb6c00380690ffa 0xa8c029875f021a) (w 0x2a5c237801f089e 0x1caa012c025006e 0x5e2012c025006e 0xffa029c1730202))))) (q (q (q (q (w 0x111c093406b8b56 0x1d7c07e820b056a 0x7c13c80250242 0x1f4402b80e080e3) (w 0x240f7804101a2 0x7402f80630086 0xb6c001815b02b2 0xd0400c8439004a)) (q (w 0xdc3a3827903d6 0x2baa031c01f03da 0x202c15c88db040e 0x1ca416d80030fe2) (w 0x1f4402b86f08117 0x1d7c07e838b056a 0x209434586c90116 0x18c31d86430c8a))) (q (q (w 0x7ac1a0807102be 0x10e4400874704f2 0xd3c13b80190ffa 0x1c01b81ed04da) (w 0x62a02bc01f004a 0xd5c52a81c504c2 0x1a3432483791282 0x712031c3430926)) (q (w 0x16ac579819d0616 0x155c2ac84fd04b6 0x1b2437c87290baa 0x82c36a844b00c6) (w 0x11843af8313023a 0x45c08d8121024a 0xb6c00185d309e6 0x9dc00c84391002)))) (q (q (q (w 0x940f6826d069e 0x15c1a184930302 0x18e00f8007006e 0xc8a038cac90fe1) (w 0x16c3e882250ef2 0x1d7c1c5814708c2 0xb6c2e981fd00e2 0x9dc00c8439004a)) (q (w 0xdc0f6826d069e 0x7c00383430302 0x10c15980408033 0x56a020c01f00be) (w 0x15c00c804100c6 0x3da00cc025006e 0xde4394835906ba 0x1bd434586c90baa))) (q (q (w 0x18f432186450346 0x15c24983430032 0xdc3f5800709e6 0x6601b87e108c6) (w 0x9400c81550bcd 0x10e00f80528083 0x1d7c385835f018d 0x129459d80790a36)) (q (w 0xb3c3af40538252 0x38a02bc35706be 0x1c0948053139e 0xd3c02b80250032) (w 0xdc020826d03da 0x1e342304019803e 0x28444d581170d42 0x1c2c21382a5146e))))))) (q (q (q (q (q (q (w 0x209c3af84db0046 0x6403a82030a56 0x9423187eb0872 0xaa2011c01f006e) (w 0x201c2b9828d0b9a 0x8c020c7fd010a 0x1d1c01b801905b6 0xc4c4114023806e)) (q (w 0xb6c00186830c76 0xe6c05e81250236 0x14e29581170576 0x1242ea872914a1) (w 0x19140d186f50d92 0x14c0ad89010c7a 0x20041a188270ebe 0x13cc101849300ea))) (q (q (w 0xdc0128023000e 0x6416d80410032 0x1f840b480370fc2 0x5542284023806e) (w 0x940118041889e 0x1fac22780668093 0x8c34087fd0092 0x6601b8019004a)) (q (w 0x904122840705c5 0x8e00f82130372 0x643db810d078d 0x9600f80370e56) (w 0x36c3e8826d0045 0x7b40dc83670086 0xdc00c87b703ce 0x8430d4023803e)))) (q (q (q (w 0x47c0d4863f0c62 0x1a2425f814101a6 0xecc082806f0d0e 0x862138843028a) (w 0x66421680ad02d9 0x7c13c887f035e 0xa3c0c884548093 0x1f4404082f901ce)) (q (w 0x5840528049128e 0xcc42bd80210e16 0x1c0f5819d04b2 0x8c0aa87cf1002) (w 0x223401284630fd6 0x1edc13c81e705ee 0x8600f8019006e 0x236c4fe881f118d))) (q (q (w 0x1b1434483e70572 0x8b4330865f0d3e 0x7cc4a382f903fa 0x1f3c400802103ba) (w 0x1ff4011852b00ea 0x118c3f5802501ae 0x79c17b888d000e 0x6401b87b704f2)) (q (w 0x109c4574021803e 0x1c2c1cd80590366 0x53c02382bb0066 0xbdc44680210ebe) (w 0x1d40aa81e704f2 0x35c3fe80230a56 0x118c3f580250872 0x1c01b80190f6e))))) (q (q (q (q (w 0x1dd41ed4021803e 0xc5c50a84b501be 0x79c446835500b2 0xee00f81510076) (w 0x10cc45780b30de1 0x9cc025841f085a 0x20040a8803b0562 0x1c2c3a380750f9e)) (q (w 0x1b241b7403b8766 0x19140d1829d008f 0xc5c08b89270d62 0x174c446835505f2) (w 0xa2024c01f03ce 0x29c08e84df079a 0xd5c46884b508c2 0xa600f81e705f2))) (q (q (w 0x25fc30985890be9 0xe5c0fa823308be 0xac4014894705d6 0xec11180490abe) (w 0x1f3c40085d30ef2 0x10e406b87fd0a56 0xd0c24983b30e16 0x1fac01180070e8e)) (q (w 0x118c01081a703aa 0x55400c80370f6e 0x11a014c01f004a 0x19140d1836106b6) (w 0x124c1a1815d1366 0x79c014819c8077 0x843a3803b01d2 0x643db84630fd6)))) (q (q (q (w 0x1f3c012802300ea 0x7c00380371002 0xae446d818e8053 0x1a7c36285d507ce) (w 0x8b432d86610dea 0x22344a382f903fa 0x7740f881f3059a 0x79c3e784f30052)) (q (w 0x1ff4011852b00ea 0x124c1a1802501ae 0x1fac00380210e8e 0xdc00c87b708c6) (w 0xcc4fa4029803e 0xc9c11183d5049a 0x149415d8059076a 0x1c2e9814f06da))) (q (q (w 0x940aa81e701ae 0x6401b87b708c6 0x251c1d74033803e 0xec01480e901b6) (w 0x843a380330ebe 0x79c3e78801000e 0x118c3f5802300ea 0xdc3db80250fc2)) (q (w 0x92010c01f0032 0xeb2014c0210082 0xce29582a50126 0xee00f827905ed) (w 0xb3a020c39f00c1 0x95c1b6897f0726 0x7c42af80410ebe 0x1d406e86050eda)))))) (q (q (q (q (q (w 0x841cf80250046 0x643db80d70ffa 0x7c01b80290fd6 0x62010ca9d0033) (w 0xc4400c402388ca 0x1ac01d4025803e 0xa600f80190a82 0x1bbc0ff85a301d9)) (q (w 0x180415a8029065e 0x23a2014c01f0032 0xac41c685a1083e 0xde00f855f0516) (w 0x10cc2ae853907b5 0x25e40de8a0f096a 0x1c1c01b8af30dde 0x1cf41ee84930766))) (q (q (w 0x1c2a086010052 0x6400087db0a56 0x80c03a88270eae 0x1f6c23687d7004a) (w 0x6400080230f5a 0x215c14540218042 0xd5c4bc814b037a 0xd0c0e08065096a)) (q (w 0x150430080290e1e 0x113c2368301073e 0x1c942728293000e 0x642388001004a) (w 0x1a04011c01f0042 0x1d0a01dc021004a 0x1ca401486a31046 0x102434586c90eba)))) (q (q (q (w 0x2a4431d86430c8a 0x1f9c03a86dd02b6 0x1c236803b065a 0x6400080030b7a) (w 0x840118129004a 0x8c23887188047 0xdc4c0403b8032 0xcc25a870315de)) (q (w 0xa439b84930382 0x18043d788670ea2 0x1d41cf852b08da 0xc00384f30a82) (w 0x8c3d980250042 0x1e01d80190002 0x1b411680270781 0x29da010c6990cb2))) (q (q (w 0x7c0038019032a 0xbc03f80ca800f 0xa9c18c82588033 0x9241228265041e) (w 0xa9a011c01f00f6 0x1fc06182450422 0x3e4011802f0032 0x19740c94019803e)) (q (w 0x27a011c073054a 0x7c07a4025803e 0xa600f8170804f 0x672019c01f02f1) (w 0x7c13c4037803e 0x10600f81008077 0x5ca023c01f0229 0x7c0f34049803e))))) (q (q (q (q (w 0x14e00f81e88097 0x9ea02bc01f04d1 0x7c13e4059803e 0x18600f828880b7) (w 0xa9a031c01f0529 0x7c15b4065803e 0x1ae00f829080cf 0xb52036c01f05a5)) (q (w 0x7c16c406f803e 0x2600f800880e3 0x11203cc01f0849 0x7c0ec4045803e) (w 0xd600f803480ff 0xc3a040c01f05fd 0x7c18a4085803e 0x24e00f831e8117))) (q (q (w 0xd2a04cc01f0689 0x7c1a6409f803e 0x29e00f837c814b 0x42a054c01f07c9) (w 0x7c1f940ad803e 0x2ee00f82c48167 0xa6205ec01f075d 0x7c1ce40c3803e)) (q (w 0x31e00f81ba818b 0x432064c01f0329 0x7c00b40cb803e 0x34600f81a0802f) (w 0x6da057c01f015d 0x7c0dc40d3803e 0x35e00f811281ab 0x3aa06dc01f0605)))) (q (q (q (w 0x7c06c40df803e 0x38600f830881b3 0x1d6200fc01f021d 0xc6c40440e3904e) (w 0x126024802e81cf 0x1c8409980f10fd5 0x3b63bc822281d7 0xfaa078c9bf0231)) (q (w 0x1c078800708ce 0x3d6003899281e3 0xd605d8035005d 0x1060208047005d) (w 0x11e02380d30065 0x19412c80530165 0x14e14f824701be 0x7ea032c00d1325))) (q (q (w 0x21c395406180c2 0x2ce07987b6810f 0x7c01b826f03f5 0x16b4003803b034a) (w 0x184019401f80e2 0x3b401a4061800e 0x12c000807f05e2 0x34439540358192)) (q (w 0x99c0834071802e 0x46203fc0070fea 0x1fc2d980bb83a2 0x1d1c25e813081a7) (w 0x11bc09680c501d6 0x3405980d10ebe 0x1fc069844f010e 0x16cc03f40878186)))))))) (q (q (q (q (q (q (w 0x29446a8b248167 0x30c04380f1001a 0x3c04c82be801b 0x17f405f86290bde) (w 0x27a043c0e101b2 0x1bbc07f800f09aa 0x1b646a85fd00da 0x2cc3f081d11011)) (q (w 0x1be03780868133 0x102432686830305 0x22043c35f064a 0x193431d81ad003a) (w 0x4a425e80870812 0x24036875e8013 0x65c29182c30fd6 0x1edc4048099089e))) (q (q (w 0x1fc001800d0166 0x3603f85b7000e 0x76017806b1269 0x354025836b007d) (w 0x76020801c807f 0x223406b823f00ad 0x84c17a82f1009a 0x12c0238045003a)) (q (w 0x3400ec03f01aa 0x36003850509e2 0x1c03280070299 0x15cc0708410807f) (w 0x1f8400687fd0fea 0x202a023c007007e 0x1a0c24388090ac6 0xd7c2048ab50692)))) (q (q (q (w 0x8f448f866480cb 0x14c00c807b046a 0x10442b9829f0bfa 0x113c00687fd0fea) (w 0xfc3958071008e 0xf41f1400d800e 0x12f400484090c76 0x6600389d28013)) (q (w 0x55427085e7008d 0x65c208400d801a 0x343f58047089e 0x1c01f87f50f6e) (w 0x1c278801c801b 0x8fc0268040803b 0x223406b80290066 0x7410a82f505e2))) (q (q (w 0x3600680d50096 0x3ba00ec5b70185 0x6a006c00d002e 0x5e15a81c90116) (w 0x2ac4018819b02a5 0x11403080bd06d6 0x12c30080850076 0x3200dc00d0192)) (q (w 0x10c01740299076 0xce0b2807d00ee 0x1f403b804900c1 0x8da01ec00d02ca) (w 0x3340ed8a430272 0x32c16080a307ea 0x33a021c4330ae6 0x5d4226816107ea))))) (q (q (q (q (w 0x10c017843d0102 0x10cc06580a102ce 0x5840ba80808087 0xfe416080cf005e) (w 0x243400784330086 0x252021c0a10ae6 0x6fa022c2b10866 0x29a423e8081027e)) (q (w 0x1141cc800f09aa 0x284065804315e6 0x10b404d4043800e 0xcc021c043079a) (w 0xe5404780388067 0x2342c9851c8073 0x2245798161043e 0x173448686bd138a))) (q (q (w 0x15cc48c800f09aa 0x5b2022c00d0016 0x10b426e80ab0d7a 0xcc03e8039008a) (w 0x10a019c5730196 0x147201cc0cb007a 0x33c10f86b70272 0x2464022843304d6)) (q (w 0x34579800b0ae6 0xb401880270752 0x24a005c0330072 0x14454b40278bfa) (w 0x11c440087b70ebe 0x227400680270186 0x9e00380270186 0x1d1c03280bb0039)))) (q (q (q (w 0x3ac3fa87b70ebe 0x9e003802708e2 0x115c08c806f0039 0x427887250406) (w 0x1c8438c87110e56 0x1c00680270e46 0x9457980c0804f 0x7a016c00d0662)) (q (w 0x9fa00fc00d000e 0x6bc2898b250162 0xb400f8487095e 0xec58f804f005e) (w 0x341528427038e 0xb40ed81b4805f 0x7c1ca809700b2 0xad401d81af001e))) (q (q (w 0x144c0fe818c805b 0x109c0398023115e 0x5f2011c00d054a 0x210c57986890c26) (w 0x121c00f8331004a 0xbc01684dd0046 0x14c402a87fd0ae6 0x4640398427054a)) (q (w 0x1c2c07587f50f6e 0xac0e3847108ce 0x8ba00fc007001a 0x8430c805f042e) (w 0x4ac00b867f0cc6 0x1bf43688895025e 0x1542b4839f09ca 0x43928203152e)))))) (q (q (q (q (q (w 0x1c8438c872b0a62 0x39400f87230e4e 0x2a00bc007001a 0xecc3fe870b039a) (w 0x464249834300d2 0x119c07587b70e8e 0x3403680c308e2 0x1b40618017113a)) (q (w 0x2e003803f004e 0x264c00bc5fd00cd 0x178c00380c701b6 0x743fa401f800e) (w 0x31c06d8471002e 0xdb40ab4017800e 0xe7c38780350382 0x11940618a9d0036))) (q (q (w 0x1cac00080ad0e4a 0x2c00f80170e42 0x4dc493400b801a 0x345ca86ed0c8a) (w 0x5c03680f4802f 0x243af4005800a 0x3403c80030f6e 0x1a043ae4017800e)) (q (w 0x1c00680790012 0x241c787b28013 0x1e448b80170002 0x34003800300ea) (w 0x38c000860e8013 0x1d400487af0fd6 0xa44384009801a 0x1a2c36481df07ce)))) (q (q (q (w 0x1914298865f0d3a 0xcb43f786410c86 0x249c36e815f1522 0x1e403a81290d02) (w 0xa0c3d88007001a 0x11943eb40178002 0x1fac00087e70d02 0x14004401d8f5e)) (q (w 0x5c00c40098016 0x34003800300f2 0x14004806d003a 0x231a001c00d0016) (w 0x27f415c836f053a 0x197c34586c903be 0x190432186450846 0x14c4523823b02de))) (q (q (w 0x1fd43e7875f1012 0x3403c80751002 0x40c2844005800e 0x1f0c3a980af0172) (w 0x25ec14e8867073e 0x225441089b306f6 0x4f4321868b0c76 0x1e40ae86410d3a)) (q (w 0x3a4006800700ea 0xd4290835700c6 0x1804064801b00b6 0x12c0aa80050002) (w 0x1c0068079089e 0x2605680a6800b 0x1f9c2328b6f0fad 0x143f587590002))))) (q (q (q (q (w 0x16006800900ea 0x5e003800913a5 0x5c00cc01b0069 0x240aa8079089e) (w 0x1c006800506da 0x1fac09a8018802f 0x24002836d002e 0x2c0aa8003007e)) (q (w 0x1632b8003801a 0x1d7a004c4630355 0x2912005c00d0b96 0x34340800b0002) (w 0x2acc31d4001800e 0x1ff42b9815b0ca2 0x423681290c0a 0x1384340819701ce))) (q (q (w 0x1824003800d00ea 0x1401f84630012 0xa6c00a40018006 0x2d400882228013) (w 0x2dc1b680910df6 0x1d7c0e7824d049e 0x45c09184970eda 0xe7c1c7820101ba)) (q (w 0x181403a87fd0a92 0x3423680a90096 0x240bf400b800e 0x242c0fe821b146e) (w 0x3c25a85a30b4a 0x181412f85f71102 0x3422485730096 0xdc09d870a8013)))) (q (q (q (w 0xec25280250a36 0x1c00687f50a62 0x87402080368023 0x1674007827104ea) (w 0xd0c1ba829b002a 0x2242d180110e8e 0x39c236804b0c0a 0x4c2b984e10152)) (q (w 0x174020400f8892 0x15c01b81fd05d6 0x22142038a370106 0xe6c04e829b02c2) (w 0x2cec06e81b1002a 0xd94446800f096a 0x197c345800906ae 0x1904321864b1042))) (q (w 0x1d7c0918a470c76 0x1f8400585730fbe 0xfc3fa853108c6 0x1403a815508da) (w 0x402580030c0a 0x7001a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h81 h106 h108 h120 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4156,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u37 Z1960 37),(R u127 (R u120 Z3295 120) 127)⟩,⟨(R Z191 u100 100),(R u21 Z1142 21),(R u101 Z2320 101),Z3613⟩,⟨(R u106 Z495 106),Z1428,(R Z2592 u122 122),Z3901⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127),Z4021⟩⟩,⟨⟨(R u1 Z40 1),(R Z984 u81 81),(R u36 Z2016 36),Z3337⟩,⟨(R Z326 u5 5),(R u32 Z1193 32),(R u106 Z2366 106),Z3660⟩,⟨Z518,(R u85 Z1481 85),Z2647,Z3931⟩,⟨Z720,(R u36 Z1774 36),(R u120 Z2911 120),Z4044⟩⟩,⟨⟨(R u1 Z91 1),Z1037,(R u121 Z2106 121),Z3436⟩,⟨(R Z378 u16 16),(R u121 Z1280 121),Z2395,Z3758⟩,⟨Z547,(R u32 Z1515 32),(R u120 Z2684 120),Z3953⟩,⟨Z773,(R (R u36 Z1842 36) u44 44),(R u108 Z3095 108),Z4086⟩⟩,⟨⟨Z149,(R u21 Z1079 21),(R Z2222 u123 123),Z3514⟩,⟨(R u65 Z447 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2435,Z3854⟩,⟨(R u108 Z601 108),(R u32 Z1561 32),(R u120 Z2793 120),Z3979⟩,⟨Z897,(R u37 Z1906 37),(R Z3207 u122 122),Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4165,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u37 Z1971 37),Z3302⟩,⟨(R Z270 u5 5),(R u85 Z1157 85),Z2332,Z3617⟩,⟨Z499,Z1435,(R (R Z2615 u49 49) u59 59),Z3910⟩,⟨(R Z693 u16 16),(R u101 (R u65 Z1703 65) 101),(R u120 Z2890 120),Z4027⟩⟩,⟨⟨(R u65 Z62 65),Z996,(R Z2035 u56 56),Z3384⟩,⟨Z334,Z1214,Z2370,Z3666⟩,⟨Z522,(R u85 Z1488 85),Z2656,Z3935⟩,⟨Z742,Z1808,(R u121 Z2942 121),Z4051⟩⟩,⟨⟨(R u1 Z104 1),Z1041,(R u108 (R u106 Z2156 106) 108),Z3458⟩,⟨Z402,Z1317,(R u127 Z2414 127),Z3764⟩,⟨Z554,Z1536,(R Z2697 u100 100),Z3959⟩,⟨Z805,(R u37 Z1878 37),(R u121 Z3137 121),Z4090⟩⟩,⟨⟨Z155,(R u85 Z1105 85),(R u108 Z2255 108),Z3521⟩,⟨Z459,Z1372,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3862⟩,⟨Z618,Z1596,Z2797,Z3989⟩,⟨Z922,(R u37 Z1911 37),(R u127 Z3247 127),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z969,(R u101 Z1987 101),Z3319⟩,⟨Z287,(R u85 Z1168 85),Z2344,Z3632⟩,⟨(R u106 Z503 106),(R Z1442 u96 96),(R (R Z2620 u49 49) u59 59),Z3919⟩,⟨Z700,(R Z1737 u42 42),(R u120 Z2898 120),Z4032⟩⟩,⟨⟨(R u65 Z67 65),(R Z1015 u28 28),Z2052,Z3395⟩,⟨Z344,(R u120 Z1224 120),(R u106 Z2374 106),Z3716⟩,⟨Z538,Z1500,(R u36 Z2663 36),Z3941⟩,⟨(R Z749 u16 16),(R Z1812 u100 100),(R u58 (R u57 Z2947 57) 58),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1064 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3488⟩,⟨Z406,(R Z1336 u122 122),(R u127 Z2420 127),Z3792⟩,⟨Z558,Z1546,(R u101 (R u85 Z2742 85) 101),Z3965⟩,⟨Z814,(R u101 Z1891 101),(R u121 Z3150 121),Z4098⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1109 85),(R u108 (R u106 Z2265 106) 108),Z3563⟩,⟨Z471,(R Z1389 u123 123),(R Z2537 u81 81),Z3868⟩,⟨Z648,(R Z1600 u96 96),(R (R Z2830 u56 56) u63 63),Z4001⟩,⟨Z926,(R u101 Z1936 101),(R u127 (R Z3258 u123 123) 127),Z4142⟩⟩⟩,⟨⟨⟨Z35,Z979,(R u101 Z1998 101),Z3325⟩,⟨Z293,Z1180,Z2358,Z3652⟩,⟨Z513,(R u21 Z1449 21),(R Z2642 u123 123),Z3924⟩,⟨Z713,(R Z1761 u100 100),(R u120 Z2907 120),Z4040⟩⟩,⟨⟨Z87,Z1023,(R u121 (R u106 Z2093 106) 121),Z3427⟩,⟨Z363,(R u121 Z1268 121),Z2386,Z3724⟩,⟨Z543,(R u32 Z1511 32),Z2677,Z3947⟩,⟨Z765,(R u36 Z1828 36),(R u58 (R u57 Z2953 57) 58),Z4063⟩⟩,⟨⟨(R u65 Z129 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2196 u41 41) u59 59),Z3508⟩,⟨(R u65 Z437 65),(R Z1340 u122 122),Z2426,Z3821⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1554 32),(R Z2776 u56 56),Z3972⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z3200,Z4125⟩⟩,⟨⟨Z173,(R u21 Z1130 21),(R u101 Z2304 101),Z3572⟩,⟨Z488,(R Z1393 u123 123),Z2586,Z3879⟩,⟨(R Z666 u69 69),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u127 (R u120 Z2840 120) 127),Z4013⟩,⟨(R Z930 u81 81),(R u101 Z1940 101),(R u127 (R Z3263 u123 123) 127),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4157,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,(R u37 Z1961 37),(R u127 Z3296 127)⟩,⟨(R Z192 u100 100),(R u21 Z1143 21),(R u101 Z2322 101),Z3614⟩,⟨Z496,Z1429,(R Z2593 u122 122),Z3902⟩,⟨Z690,(R u37 (R u1 Z1672 1) 37),(R u127 Z2852 127),Z4024⟩⟩,⟨⟨(R u1 Z43 1),(R Z985 u81 81),(R u36 Z2022 36),Z3339⟩,⟨Z331,(R u32 Z1196 32),(R u106 Z2367 106),Z3661⟩,⟨Z519,(R u85 Z1482 85),(R u36 Z2650 36),Z3932⟩,⟨Z722,Z1782,(R u121 Z2939 121),Z4045⟩⟩,⟨⟨(R u1 Z101 1),Z1038,(R u121 Z2109 121),Z3437⟩,⟨(R Z379 u16 16),(R Z1282 u81 81),(R Z2408 u63 63),Z3760⟩,⟨Z548,(R u32 Z1516 32),(R u120 Z2686 120),Z3954⟩,⟨Z775,(R (R u36 Z1843 36) u44 44),(R u108 Z3097 108),Z4087⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1080 21),(R u108 (R u106 Z2250 106) 108),Z3515⟩,⟨(R u65 Z449 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3858⟩,⟨(R u108 Z610 108),Z1591,(R u120 Z2794 120),Z3981⟩,⟨Z898,(R u37 Z1907 37),(R Z3209 u122 122),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z959,(R u37 Z1972 37),(R u120 Z3304 120)⟩,⟨Z284,(R u85 Z1159 85),Z2333,Z3618⟩,⟨(R u106 Z500 106),Z1436,(R (R Z2616 u49 49) u59 59),Z3915⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1704 65) 101),(R u120 Z2892 120),Z4028⟩⟩,⟨⟨(R u65 Z63 65),(R Z1011 u28 28),(R u120 Z2045 120),Z3388⟩,⟨Z335,(R u120 Z1215 120),Z2371,Z3668⟩,⟨Z528,(R u85 Z1490 85),(R u36 Z2657 36),Z3937⟩,⟨(R Z746 u16 16),Z1809,(R u121 Z2943 121),Z4052⟩⟩,⟨⟨(R u65 Z115 65),(R u21 (R Z1059 u5 5) 21),(R u108 (R u106 Z2158 106) 108),Z3460⟩,⟨Z403,Z1325,(R u127 Z2416 127),Z3784⟩,⟨Z555,Z1543,(R u37 (R u21 Z2710 21) 37),Z3961⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z4091⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1106 85),(R u108 Z2259 108),Z3524⟩,⟨Z460,Z1373,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3863⟩,⟨Z621,(R u127 Z1597 127),Z2798,Z3990⟩,⟨Z923,(R u101 Z1932 101),(R u127 Z3252 127),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z970,(R u101 Z1995 101),Z3321⟩,⟨Z288,(R u85 Z1169 85),Z2345,Z3635⟩,⟨(R u106 Z504 106),(R Z1445 u96 96),Z2630,Z3920⟩,⟨Z703,(R u106 Z1755 106),(R u120 Z2902 120),Z4034⟩⟩,⟨⟨(R u65 Z68 65),Z1016,(R u120 Z2053 120),Z3399⟩,⟨Z346,(R u120 Z1227 120),Z2379,Z3719⟩,⟨Z539,(R u32 Z1501 32),(R u36 Z2667 36),Z3943⟩,⟨Z753,(R Z1813 u100 100),(R u58 (R u57 Z2948 57) 58),Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1066 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3496⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),Z2421,Z3810⟩,⟨Z560,(R Z1547 u96 96),(R u101 (R u85 Z2745 85) 101),Z3967⟩,⟨Z818,(R u101 Z1894 101),Z3158,Z4099⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1110 85),(R u108 (R Z2274 u100 100) 108),Z3564⟩,⟨Z473,(R Z1390 u123 123),Z2541,Z3873⟩,⟨Z654,(R u32 Z1608 32),(R u127 (R u120 Z2837 120) 127),Z4003⟩,⟨Z927,(R u101 Z1937 101),(R u127 (R Z3259 u123 123) 127),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z980,(R u101 Z1999 101),Z3327⟩,⟨(R Z298 u69 69),Z1182,(R u106 Z2361 106),Z3654⟩,⟨Z515,(R u21 Z1455 21),(R Z2644 u123 123),Z3926⟩,⟨Z714,Z1765,(R u120 Z2908 120),Z4041⟩⟩,⟨⟨Z88,Z1026,(R u121 (R u106 Z2096 106) 121),Z3432⟩,⟨Z372,(R u121 Z1271 121),Z2387,Z3746⟩,⟨Z544,(R u32 Z1512 32),(R u120 Z2678 120),Z3948⟩,⟨Z768,(R u36 Z1837 36),(R u58 (R u57 Z2955 57) 58),Z4083⟩⟩,⟨⟨(R u65 Z130 65),Z1076,(R u108 Z2197 108),Z3509⟩,⟨(R u65 Z440 65),Z1341,(R u127 Z2427 127),Z3823⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1556 32),(R u120 Z2790 120),Z3973⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z3204,Z4126⟩⟩,⟨⟨Z175,(R u21 Z1131 21),(R u101 Z2307 101),Z3577⟩,⟨(R u106 Z489 106),Z1422,(R Z2588 u122 122),Z3881⟩,⟨(R Z668 u69 69),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u127 (R u120 Z2841 120) 127),Z4017⟩,⟨(R Z932 u81 81),Z1957,(R u127 Z3291 127),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4158,(R u1 Z11 1),(R u1 Z11 1)⟩,Z946,(R u37 Z1962 37),(R u127 (R u120 Z3298 120) 127)⟩,⟨(R Z193 u100 100),(R u21 Z1145 21),Z2325,Z3615⟩,⟨Z497,Z1430,Z2594,Z3904⟩,⟨Z691,(R u101 (R u65 Z1692 65) 101),(R u120 Z2886 120),Z4025⟩⟩,⟨⟨(R u1 Z44 1),(R Z988 u81 81),Z2026,Z3341⟩,⟨Z332,(R u32 Z1199 32),(R u106 Z2368 106),Z3663⟩,⟨Z520,(R u85 Z1484 85),Z2651,Z3933⟩,⟨Z723,Z1785,(R u121 Z2940 121),Z4047⟩⟩,⟨⟨(R u1 Z102 1),Z1039,(R u108 (R u106 Z2145 106) 108),Z3439⟩,⟨Z400,Z1288,(R u127 Z2411 127),Z3762⟩,⟨Z550,Z1532,Z2688,Z3955⟩,⟨Z776,(R (R u36 Z1844 36) u44 44),(R (R Z3100 u122 122) u123 123),Z4088⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1103 85),(R u108 (R u106 Z2252 106) 108),Z3517⟩,⟨(R u65 Z450 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2457 u16 16) u44 44),Z3860⟩,⟨(R u108 Z611 108),(R u127 Z1592 127),(R u120 Z2795 120),Z3983⟩,⟨Z908,(R u37 Z1909 37),(R Z3210 u122 122),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z967,(R u101 Z1985 101),Z3317⟩,⟨Z285,(R u85 Z1166 85),Z2339,Z3619⟩,⟨(R u106 Z501 106),Z1440,(R (R Z2618 u49 49) u59 59),Z3916⟩,⟨(R Z697 u16 16),Z1712,(R u120 Z2896 120),Z4029⟩⟩,⟨⟨(R u65 Z64 65),(R Z1013 u28 28),(R u120 Z2047 120),Z3390⟩,⟨Z336,(R u120 Z1218 120),(R u106 Z2372 106),Z3670⟩,⟨Z531,(R u85 Z1493 85),(R u36 Z2661 36),Z3938⟩,⟨(R Z747 u16 16),Z1810,(R u121 Z2944 121),Z4055⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1060 85),(R (R u106 Z2168 106) u122 122),Z3465⟩,⟨Z404,Z1326,Z2417,Z3789⟩,⟨Z556,Z1544,(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z808,(R u101 Z1889 101),(R u127 (R u121 Z3143 121) 127),Z4092⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1107 85),(R u108 (R u106 Z2261 106) 108),Z3525⟩,⟨Z462,Z1375,Z2485,Z3864⟩,⟨Z645,(R u127 Z1598 127),Z2804,Z3997⟩,⟨Z924,(R u101 Z1933 101),(R u127 Z3253 127),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z971,(R u101 Z1996 101),Z3322⟩,⟨Z289,(R u85 Z1170 85),(R Z2354 u42 42),Z3641⟩,⟨(R u106 Z505 106),(R Z1446 u96 96),Z2639,Z3922⟩,⟨Z705,(R u106 Z1756 106),(R u120 Z2903 120),Z4036⟩⟩,⟨⟨(R u65 Z69 65),Z1018,(R u120 Z2057 120),Z3417⟩,⟨(R Z349 u69 69),(R Z1229 u96 96),Z2382,Z3721⟩,⟨Z541,(R u32 Z1503 32),(R u120 Z2674 120),Z3944⟩,⟨Z757,(R Z1814 u100 100),(R u58 (R u57 Z2950 57) 58),Z4060⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1068 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3500⟩,⟨(R u1 Z411 1),(R Z1338 u122 122),(R u127 Z2424 127),Z3816⟩,⟨Z565,(R Z1550 u96 96),(R u101 (R u85 Z2746 85) 101),Z3968⟩,⟨(R Z826 u96 96),(R u101 Z1895 101),(R (R Z3182 u61 61) u64 64),Z4100⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1111 85),Z2276,Z3569⟩,⟨(R Z483 u42 42),(R Z1391 u123 123),Z2580,Z3874⟩,⟨Z656,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u120 Z2838 120),Z4006⟩,⟨Z928,(R u101 Z1938 101),(R u127 (R Z3260 u123 123) 127),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z982,(R u101 Z2000 101),Z3328⟩,⟨Z300,(R u32 Z1187 32),(R u106 Z2362 106),Z3656⟩,⟨Z516,(R u85 Z1475 85),(R Z2645 u123 123),Z3927⟩,⟨Z718,(R u36 Z1770 36),(R u120 Z2909 120),Z4042⟩⟩,⟨⟨(R u1 Z89 1),Z1027,(R u121 (R u106 Z2100 106) 121),Z3433⟩,⟨(R Z374 u16 16),(R u121 Z1274 121),Z2389,Z3752⟩,⟨Z545,(R u32 Z1513 32),(R u120 Z2680 120),Z3951⟩,⟨Z771,(R (R u36 Z1839 36) u44 44),Z3052,Z4084⟩⟩,⟨⟨Z139,(R u21 Z1077 21),(R u108 Z2201 108),Z3510⟩,⟨(R u65 Z441 65),Z1358,(R u127 Z2428 127),Z3825⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1558 32),(R u120 Z2791 120),Z3974⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122),Z4127⟩⟩,⟨⟨Z178,(R u21 Z1132 21),(R u101 Z2311 101),Z3578⟩,⟨Z491,Z1423,(R Z2589 u122 122),Z3895⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2842 120),Z4018⟩,⟨Z936,Z1958,(R u127 (R u120 Z3292 120) 127),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4159,(R u1 Z16 1),(R u1 Z16 1)⟩,Z954,(R u37 Z1969 37),(R u120 Z3301 120)⟩,⟨Z247,(R u85 Z1156 85),Z2329,Z3616⟩,⟨(R u106 Z498 106),Z1434,Z2613,Z3908⟩,⟨(R Z692 u16 16),(R u101 (R u65 Z1698 65) 101),(R u120 Z2887 120),Z4026⟩⟩,⟨⟨(R u1 Z45 1),Z989,(R u36 Z2029 36),Z3378⟩,⟨Z333,(R Z1205 u56 56),Z2369,Z3665⟩,⟨Z521,(R u85 Z1487 85),(R u36 Z2655 36),Z3934⟩,⟨Z724,Z1791,(R u121 Z2941 121),Z4048⟩⟩,⟨⟨(R u1 Z103 1),Z1040,(R u108 (R u106 Z2154 106) 108),Z3452⟩,⟨Z401,(R (R Z1309 u25 25) u28 28),Z2412,Z3763⟩,⟨Z551,Z1533,(R u120 Z2691 120),Z3958⟩,⟨Z804,(R u37 Z1874 37),(R u127 (R u121 Z3132 121) 127),Z4089⟩⟩,⟨⟨Z152,(R u85 Z1104 85),(R u108 (R u106 Z2253 106) 108),Z3519⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3861⟩,⟨Z612,(R u127 Z1595 127),Z2796,Z3985⟩,⟨Z920,(R u37 Z1910 37),(R u127 Z3246 127),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z968,(R u101 Z1986 101),Z3318⟩,⟨Z286,(R u85 Z1167 85),Z2343,Z3620⟩,⟨Z502,(R Z1441 u96 96),(R Z2619 u59 59),Z3918⟩,⟨Z698,(R u36 Z1728 36),(R u120 Z2897 120),Z4031⟩⟩,⟨⟨(R u65 Z65 65),(R Z1014 u28 28),(R u120 Z2051 120),Z3394⟩,⟨Z343,(R u120 Z1221 120),(R u106 Z2373 106),Z3689⟩,⟨Z532,Z1496,Z2662,Z3940⟩,⟨(R Z748 u16 16),Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4056⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),Z2170,Z3467⟩,⟨Z405,Z1331,(R u127 Z2418 127),Z3791⟩,⟨Z557,Z1545,(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨Z812,(R u101 Z1890 101),(R u127 (R u121 Z3144 121) 127),Z4097⟩⟩,⟨⟨Z158,(R u85 Z1108 85),(R u108 (R u106 Z2262 106) 108),Z3550⟩,⟨Z470,Z1384,(R u121 Z2516 121),Z3866⟩,⟨Z647,(R u127 Z1599 127),Z2806,Z3999⟩,⟨Z925,(R u101 Z1934 101),(R u127 Z3257 127),Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z972,(R u101 Z1997 101),Z3323⟩,⟨Z291,(R u85 Z1171 85),(R u106 Z2356 106),Z3645⟩,⟨Z512,Z1447,(R Z2641 u123 123),Z3923⟩,⟨Z709,(R u106 Z1758 106),(R u120 Z2906 120),Z4037⟩⟩,⟨⟨(R u65 Z71 65),Z1020,(R Z2059 u100 100),Z3418⟩,⟨Z353,(R u121 Z1265 121),Z2383,Z3722⟩,⟨Z542,(R u32 Z1504 32),Z2675,Z3945⟩,⟨Z763,(R u36 Z1825 36),(R u58 (R u57 Z2951 57) 58),Z4062⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1073 85),(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R u127 Z2425 127),Z3820⟩,⟨Z567,Z1553,Z2753,Z3971⟩,⟨(R Z829 u96 96),(R u101 Z1896 101),Z3199,Z4124⟩⟩,⟨⟨Z172,Z1129,(R u37 Z2278 37),Z3570⟩,⟨(R Z484 u42 42),(R Z1392 u123 123),Z2583,Z3875⟩,⟨(R Z665 u69 69),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2839 120),Z4011⟩,⟨Z929,(R u101 Z1939 101),(R u127 (R Z3262 u123 123) 127),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z983 u81 81),Z2011,Z3335⟩,⟨(R Z323 u5 5),(R u32 Z1190 32),Z2365,Z3658⟩,⟨Z517,(R u85 Z1478 85),(R Z2646 u123 123),Z3930⟩,⟨Z719,(R u36 Z1773 36),(R u120 Z2910 120),Z4043⟩⟩,⟨⟨(R u1 Z90 1),Z1036,(R u121 Z2102 121),Z3434⟩,⟨(R Z375 u16 16),(R u121 Z1277 121),Z2391,Z3756⟩,⟨Z546,(R u32 Z1514 32),Z2682,Z3952⟩,⟨Z772,(R (R u36 Z1840 36) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4085⟩⟩,⟨⟨Z141,(R u21 Z1078 21),(R u108 Z2203 108),Z3512⟩,⟨(R u65 Z443 65),(R (R Z1362 u25 25) u28 28),Z2430,Z3830⟩,⟨(R u108 Z598 108),(R u32 Z1559 32),(R u120 Z2792 120),Z3978⟩,⟨Z896,Z1905,(R Z3206 u122 122),Z4128⟩⟩,⟨⟨Z181,(R u21 Z1140 21),(R u101 Z2317 101),Z3579⟩,⟨(R u106 Z492 106),Z1424,(R Z2591 u122 122),Z3900⟩,⟨(R Z670 u69 69),Z1659,(R u127 Z2849 127),Z4020⟩,⟨Z941,(R u37 Z1959 37),(R u127 Z3293 127),Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
