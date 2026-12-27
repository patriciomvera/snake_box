import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2712964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 18143888220177) (lf 106115691405495) (lf 1876069)) (node (node (lf 110510650499207) (lf 10603749406) (lf 110510650499207) (lf 110510650499207)) (lf 56628540137479) (lf 118210990497927) (lf 2040023)) (node (node (lf 10182728842672787832836) (lf 16644472884) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622097) (lf 8781650092566125265038) (lf 3293455)) (node (node (lf 10404224882845128286226) (lf 15772418144) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7084382990303170461848) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 1089541) (lf 126453501706256) (lf 1089541) (lf 1089541)) (lf 106113677910169) (lf 35738356260897) (lf 843849)) (node (node (lf 9887652997286160605188) (lf 12886237248) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 792726454291169416) (lf 647235) (lf 1711436586065690684)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912544912) (lf 123709085556937) (lf 3277083)) (node (node (lf 51129237069845) (lf 2031851) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 69825498701911) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 117657945423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1335331) (lf 9445602264933595545760) (lf 8389501005)) (node (node (lf 113811198713999) (lf 2031651) (lf 113811198713999) (lf 113811198713999)) (lf 3288702989) (lf 6241755149) (lf 141304359002337)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524820) (lf 1540282755446358086) (lf 3309863)) (node (lf 103914654638229) (lf 106115557187765) (lf 140202833862815) (lf 3228003))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 95119098552453) (lf 15369576645) (lf 140203773255855)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 7449747535) (lf 3195139)) (node (node (lf 1261025489527685140) (lf 126457259802696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288719529) (lf 122060556427418) (lf 3424567)) (node (lf 7010483411371519295630) (lf 1564735) (lf 1585320401457348640) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 9663963152) (lf 548883) (lf 548883)) (lf 53328528777233) (lf 106115691372703) (lf 15839568036)) (node (node (lf 84122371432581) (lf 123155906297886) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 1646665) (lf 2089143)) (node (node (lf 10268876947) (lf 12214362166) (lf 10268876947) (lf 10268876947)) (lf 35737416572945) (lf 6510223439) (lf 3490067)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405433495704) (lf 139103322218701) (lf 3342663))) (node (node (node (lf 2483200005) (lf 139647641436176) (lf 2483200005) (lf 2483200005)) (lf 123708011454623) (lf 11806208975238779502624) (lf 827433)) (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 1679555) (lf 141304224522429)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 1008921229322191048) (lf 3440925)) (node (node (lf 33537050976269) (lf 17047576702) (lf 33537050976269) (lf 33537050976269)) (lf 33539064504349) (lf 69825364451415) (lf 3359067))) (node (node (node (lf 4764803079) (lf 10201423896) (lf 4764803079) (lf 4764803079)) (lf 811043) (lf 1597507) (lf 139104127590605)) (node (node (lf 82209907429036952849072140) (lf 17046683683) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686309) (lf 14832771277) (lf 141304358772929)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 12617996332616565440534) (lf 3244331)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 140202699579599) (lf 3457383))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 125905424130181) (lf 15369543813) (lf 909421)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 7449862223) (lf 3293443)) (node (node (lf 84122774184073) (lf 138551887888456) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 68725718605853) (lf 3440955)) (node (lf 8191210140627843072142) (lf 35738356211759) (lf 141302345490653) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 100065222246416) (lf 1335429) (lf 1335429)) (lf 53330676293657) (lf 140200686117023) (lf 1892455)) (node (node (lf 110511187370117) (lf 138549069316126) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 114362699792580) (lf 17181909176)) (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 53331750395921) (lf 3211543)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 4228341787) (lf 14832738461) (lf 3260747))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (lf 106113677893777) (lf 141300197744817) (lf 893035)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 1925293) (lf 1794243) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 16644571200) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 5839151123) (lf 3490079)) (node (lf 85835946946058649289785356) (lf 68723839311925) (lf 123710025195735) (lf 3318163))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (lf 29140078370853) (lf 811075) (lf 1957999)) (node (node (lf 114910844559503) (lf 105564391079976) (lf 114910844559503) (lf 114910844559503)) (lf 11611185293) (lf 15906480325) (lf 141303956119745)) (node (node (lf 100615985488019) (lf 2031811) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 6241869907) (lf 3244337)) (node (lf 1302559) (lf 106115557073053) (lf 9371954918371161194702) (lf 3375473))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 56630687899719) (lf 663601)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 14966989007) (lf 3449251)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 68725718491165) (lf 3309887)) (node (lf 35736342749213) (lf 69823350956063) (lf 141302345375905) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 109960827043856) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 140200551833759) (lf 130857387475110)) (node (node (lf 110512261177481) (lf 12080021539) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 114362699792520) (lf 8523833435)) (node (node (lf 12147957909) (lf 16644489270) (lf 12147957909) (lf 12147957909)) (lf 106114751766697) (lf 6510223377) (lf 3473689)) (node (node (lf 981886983952629915) (lf 16644882534) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819341499) (lf 1826911) (lf 3359055))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 141300197728417) (lf 1941739)) (node (node (lf 96216999387271) (lf 15302156388) (lf 96216999387271) (lf 96216999387271)) (lf 1925307) (lf 6241787981) (lf 1720444884831944766)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136010772) (lf 1605780) (lf 3227941)) (node (lf 88521223397525) (lf 33538661785629) (lf 140202833862871) (lf 3473761))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 55528894341157) (lf 11953940561512599404548) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 117659019165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 15906480269) (lf 1157564758855778496)) (node (node (lf 7896026205551489900678) (lf 17047249022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719541) (lf 104576584825608357357961242) (lf 3506485)) (node (lf 86441664369572614550798350) (lf 139100905971869) (lf 9371950412022486253726) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546759) (lf 98531217785703672605851654) (lf 679987)) (node (node (lf 15944596496389) (lf 125356405981236) (lf 15944596496389) (lf 15944596496389)) (lf 16040452239) (lf 16040714439) (lf 3178761)) (node (node (lf 828746454143238280) (lf 138552827412566) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288604825) (lf 139103322218715) (lf 3440961)) (node (lf 53328528793625) (lf 69823216672799) (lf 9445746397716005126304) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 35736342732825) (lf 106115691405471) (lf 13134568224772871192612)) (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 88859811084653856798556166) (lf 127007083520135) (lf 2039991)) (node (node (lf 10182836931262867980292) (lf 138550545711156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362477615) (lf 1712209) (lf 3457297)) (node (node (lf 10404369013426501156891) (lf 16644833376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9150449853405433594024) (lf 15101305037) (lf 3227973))) (node (node (node (lf 872488965) (lf 9664552976) (lf 872488965) (lf 872488965)) (lf 123705863954585) (lf 11806208975238779502624) (lf 843817)) (node (node (lf 9887797121270329483268) (lf 548899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828755251310133384) (lf 745539) (lf 1711436586065559612)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 114912724066449) (lf 3293467)) (node (node (lf 51131384569883) (lf 16912449643) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026805) (lf 53332690001951) (lf 3473751))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 303139) (lf 9445602264933595480224) (lf 8389500973)) (node (node (lf 96217938911367) (lf 2031779) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 7315496973) (lf 141304359002305)) (node (node (lf 118207768879251) (lf 15301640259) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 1540282755446358038) (lf 3424553)) (node (lf 121506572181645) (lf 106115557187741) (lf 140202699612375) (lf 3539301))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 125905692598437) (lf 13490495621) (lf 1144045712696983758)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 3288719375) (lf 6375989319) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 13422649416) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719513) (lf 1810525) (lf 3473719)) (node (lf 8191075032088930599054) (lf 35738356244535) (lf 12986944728738600452128) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293661) (lf 140200686117047) (lf 15369535652)) (node (node (lf 92918464454789) (lf 125354929586206) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707719) (lf 4899512329) (lf 1892567)) (node (node (lf 10537312403) (lf 109963377180726) (lf 10537312403) (lf 10537312403)) (lf 4362477609) (lf 53331750395977) (lf 3178773)) (node (node (lf 102815008792731) (lf 15301697636) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 123709890863261) (lf 3424585))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 1441187619047604256) (lf 6778593321)) (node (node (lf 918828891648401540) (lf 13422362659) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 1794253) (lf 140754468831452)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 941365585509941392) (lf 3490077)) (node (node (lf 51129237020685) (lf 16913465468) (lf 51129237020685) (lf 51129237020685)) (lf 68723570860085) (lf 52232909938719) (lf 3178845))) (node (node (node (lf 1543626759) (lf 15771828248) (lf 1543626759) (lf 1543626759)) (lf 1351843) (lf 565315) (lf 139104127590573)) (node (node (lf 82209907429036952849055752) (lf 17046986878) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686285) (lf 15906513101) (lf 141304224751841)) (node (node (lf 100615582834823) (lf 876611) (lf 100615582834823) (lf 100615582834823)) (lf 34638307581975) (lf 122060220711062) (lf 3260715)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 122609976598687) (lf 3228009))) (node (node (node (lf 22541666164743) (lf 10469859356) (lf 22541666164743) (lf 22541666164743)) (lf 125906229502117) (lf 8412634141899923931268) (lf 7449976881)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 7449731087) (lf 3326211)) (node (node (lf 88520954929289) (lf 139651399532616) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297241) (lf 68725987057741) (lf 3211583)) (node (lf 8191210140077751713934) (lf 35738356211743) (lf 141302345490641) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 53330676293649) (lf 105015911309471) (lf 6912794663)) (node (node (lf 110512261111941) (lf 139648580960286) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 8523849851)) (node (node (lf 10537345173) (lf 126456051843126) (lf 10537345173) (lf 10537345173)) (lf 106114751783081) (lf 6510223433) (lf 3375385)) (node (node (lf 120407194820755) (lf 139653278580836) (lf 120407194820755) (lf 120407194820755)) (lf 8254906427) (lf 16980353181) (lf 3293515))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 123705863938193) (lf 106115557171361) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 15033172003) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 1925339) (lf 2089087)) (node (node (lf 30238650327059) (lf 138551351017536) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125460) (lf 14832672917) (lf 3522847)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 140202833862875) (lf 3375457))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (lf 29139809902597) (lf 1614019) (lf 8523735143)) (node (node (lf 114909770817673) (lf 11274838056) (lf 114909770817673) (lf 114909770817673)) (lf 15906218149) (lf 13758931085) (lf 1157564759124410592)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 6241869851) (lf 3375413)) (node (lf 86440483642843358226989070) (lf 139101174472877) (lf 9371954918371161194654) (lf 3457393))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113556504708) (lf 47833655336967) (lf 1657385143260282928)) (node (node (lf 15944596496403) (lf 109963242962996) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 16040730831) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 14362173526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 12839366271999406604316) (lf 3350935)) (node (lf 53328528793629) (lf 69823216705591) (lf 1153045214564942032) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 140200551768223) (lf 843877)) (node (node (lf 110512261243017) (lf 12080930868) (lf 110512261243017) (lf 110512261243017)) (lf 97318121808009) (lf 114362699776136) (lf 8523833403)) (node (node (lf 10537312389) (lf 138550679928886) (lf 10537312389) (lf 10537312389)) (lf 97318390276241) (lf 123709085573321) (lf 3490073)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107355) (lf 53332690034775) (lf 3457359))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 123708011454617) (lf 141300197630113) (lf 1958123)) (node (node (lf 113809185431687) (lf 15435874339) (lf 113809185431687) (lf 113809185431687)) (lf 1053944579064430754) (lf 7315529805) (lf 1720444884026638398)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 103916265447573) (lf 14765555860) (lf 3309861)) (node (lf 121506840682651) (lf 68723570810925) (lf 123710025162911) (lf 3490145))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 55528894275589) (lf 13758963909) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 123156577386536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 1157563659344150720)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 14967087323) (lf 3522869)) (node (lf 86441664369572614550765582) (lf 139100905906333) (lf 1843297) (lf 3473779))) (node (node (node (lf 79791760605864921497911300) (lf 98966650126366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540153895) (lf 118211393167559) (lf 1666398938913718322)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 13893165199) (lf 3293453)) (node (node (lf 828750302635278472) (lf 139652339056726) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184553) (lf 123709890977949) (lf 3473729)) (node (lf 35736342749201) (lf 69823216607263) (lf 1153045214564843680) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 53328528777241) (lf 140200686117051) (lf 130307497435301)) (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 7896134315035445444742) (lf 2089191)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 53331750412361) (lf 3522833)) (node (node (lf 10404369013426366930962) (lf 138553498501216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9150449853405433594008) (lf 16980386013) (lf 3227975))) (node (node (node (lf 1409359877) (lf 16644177936) (lf 1409359877) (lf 1409359877)) (lf 106113677910161) (lf 1441187619047702576) (lf 6912811049)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 828759099802173576) (lf 12175328519692063703106) (lf 1711436585126035516)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 123709085556881) (lf 3326235)) (node (node (lf 51129505521685) (lf 16913358972) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026781) (lf 69825498701903) (lf 3490135))) (node (node (node (lf 1543577607) (lf 125354526933016) (lf 1543577607) (lf 1543577607)) (lf 319523) (lf 9445602264933327044768) (lf 68726792429645)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 3020201997) (lf 100344827939109294114897932) (lf 141304358969569)) (node (node (lf 87421443301511) (lf 15302418532) (lf 87421443301511) (lf 87421443301511)) (lf 103366241058964) (lf 1540278906820018198) (lf 3457321)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 122610245099679) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517145063557) (lf 125907571875973) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 16644374568) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 7449731143) (lf 3252619)) (node (node (lf 1261025489527685128) (lf 15772221512) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136902151184567) (lf 68725987057755) (lf 3506487)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 1585320401457250336) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 35736342700049) (lf 106115691307167) (lf 129757741613220)) (node (node (lf 110510650499205) (lf 126454441230366) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 12101424440460528091144) (lf 1892535)) (node (node (lf 12147925139) (lf 117659958689846) (lf 12147925139) (lf 12147925139)) (lf 3288670225) (lf 5436448841) (lf 3227925)) (node (node (lf 120407194837147) (lf 15772450916) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 139103322218653) (lf 3162443))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (lf 106113677893785) (lf 1441187618913386528) (lf 598057)) (node (node (lf 918828892453707908) (lf 13423108168) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 1695939) (lf 140754468831420)) (node (node (lf 30238247673863) (lf 12885778496) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 1008921229322190992) (lf 3522845)) (node (node (lf 51131384569877) (lf 17047683198) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 69825364418639) (lf 3277149))) (node (node (node (lf 2617434119) (lf 16644243480) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 581699) (lf 1067481769849749676)) (node (node (lf 114908697059469) (lf 98967321215016) (lf 114908697059469) (lf 114908697059469)) (lf 15906250925) (lf 14027432077) (lf 141304224751809)) (node (node (lf 118207768879239) (lf 1925187) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711974) (lf 1794139) (lf 3309867)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 15771861020) (lf 40133852209159) (lf 40133852209159)) (lf 125906229436549) (lf 1630279) (lf 7449747505)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 4228243471) (lf 100949364644900102929432590) (lf 3350935)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 53332555702301) (lf 3244351)) (node (lf 1318945) (lf 69823350956087) (lf 141302345474257) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 87046201075363972919820304) (lf 140200551866527) (lf 61029808136231)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 936859236700815496) (lf 8389615707)) (node (node (lf 99516071190661) (lf 12214689846) (lf 99516071190661) (lf 99516071190661)) (lf 97318524493969) (lf 53331750363153) (lf 3408153)) (node (node (lf 837756402579759250) (lf 15435915366) (lf 837756402579759250) (lf 837756402579759250)) (lf 8254873627) (lf 139103053652125) (lf 3342667))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (lf 123708011454621) (lf 106115557105825) (lf 876643)) (node (node (lf 9961593105864873598982) (lf 15033720928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925295) (lf 1053962173398220994) (lf 1720444884832075870)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 1387137825643986964) (lf 1802436) (lf 3277089)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 123710025195679) (lf 3408225))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 55528894308389) (lf 1630403) (lf 8523735119)) (node (node (lf 6493974569610265067656) (lf 13087604776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 15906611405) (lf 1157564759124410560)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579116744491030) (lf 6376087579) (lf 3391797)) (node (lf 86441664234464075638292494) (lf 139101174472861) (lf 9371954918371161129118) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 10603487262) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 56630687948871) (lf 1007699)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 14027448463) (lf 3547567)) (node (node (lf 720660063086346376) (lf 15772336214) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614280873) (lf 12839492372788972978204) (lf 3375425)) (node (lf 18144022437905) (lf 69823216705567) (lf 1013431976714698912) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 123705863954589) (lf 9371806279240076607646) (lf 6913040457)) (node (node (lf 7379454313395251101828) (lf 12214255651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 647245) (lf 2072701)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (lf 106114751766673) (lf 114912858284177) (lf 3522841)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 69825498701915) (lf 3359063))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 123708011454609) (lf 7121298999747529801888) (lf 1941613)) (node (node (lf 96217938927759) (lf 15436374118) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 5436448781) (lf 1153061708313116862)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973625493) (lf 14765555860) (lf 3211559)) (node (lf 103914386186381) (lf 68723570810909) (lf 140202833862863) (lf 3514795))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 88255274378863047984037892) (lf 125907840344261) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252850312) (lf 125355600674856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 1695823) (lf 3162371)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 14832853147) (lf 3359031)) (node (lf 105014166282395) (lf 9298023808194401697964) (lf 53332690051105) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 30239724199943) (lf 127007486189767) (lf 2089209)) (node (node (lf 29138736029701) (lf 12080472116) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 16040845519) (lf 3326221)) (node (node (lf 828750302635262088) (lf 125359358771296) (lf 828750302635262088) (lf 828750302635262088)) (lf 136902151184537) (lf 16980353243) (lf 3506497)) (node (lf 53328528793617) (lf 96111964126363120197550110) (lf 1153045214430625952) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 86871082516496) (lf 548871) (lf 548871)) (lf 35736342732817) (lf 106115691372719) (lf 15839568068)) (node (node (lf 110512261111943) (lf 117658348077086) (lf 110512261111943) (lf 110512261111943)) (lf 96218610196615) (lf 8486466157489704943750) (lf 2089175)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 5436465225) (lf 3391763)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9150418326558640242840) (lf 15101304989) (lf 3293511))) (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 123705863954577) (lf 1441187619047702560) (lf 827465)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802157192) (lf 1695949) (lf 141304224653501)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 123709085524113) (lf 3391773)) (node (node (lf 51131384602653) (lf 17046683755) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311931) (lf 69825498701855) (lf 3539287))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 417827) (lf 9445602263833815416992) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 16912769148) (lf 113811198828687) (lf 113811198828687)) (lf 7315234853) (lf 14027432133) (lf 141304358969537)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 1540282755446259734) (lf 3195179)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 140202699612319) (lf 3424615))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 125906229469349) (lf 15369609413) (lf 1144045712696787118)) (node (node (lf 82814444134824463330082835) (lf 138549740404776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 5302181903) (lf 3260675)) (node (node (lf 1261025489527668744) (lf 16644636744) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107875993) (lf 53332555816989) (lf 3522871)) (node (lf 8191210140627843104910) (lf 69823350956091) (lf 1585320401323032608) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 140200686117039) (lf 129757741613220)) (node (node (lf 92919001325701) (lf 16644292638) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774343) (lf 110514274869385) (lf 1761463)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 4362477585) (lf 6510223437) (lf 3277077)) (node (node (lf 102814874558611) (lf 16644866148) (lf 102814874558611) (lf 102814874558611)) (lf 4228358203) (lf 16980353229) (lf 3244363))) (node (node (node (lf 10000343173) (lf 10200834072) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 106115691421857) (lf 1621351947657871400)) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 1794255) (lf 140754468700348)) (node (node (lf 47830433718279) (lf 15772155968) (lf 47830433718279) (lf 47830433718279)) (lf 33538661834789) (lf 6107619411) (lf 3359007)) (node (node (lf 51131384569869) (lf 139654889193596) (lf 51131384569869) (lf 51131384569869)) (lf 35738221977629) (lf 69825364418591) (lf 3342685))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 1351717) (lf 680003) (lf 1135037413930401964)) (node (node (lf 114908697059465) (lf 100066832859176) (lf 114908697059465) (lf 114908697059465)) (lf 12684992677) (lf 14832738501) (lf 141304224555201)) (node (node (lf 118209782161559) (lf 2031683) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 6376104027) (lf 3326251)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 140202699514015) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 16644276252) (lf 13745036271621) (lf 13745036271621)) (lf 6641602578041397330052) (lf 47834058006599) (lf 893009)) (node (node (lf 84672462880915) (lf 12080144436) (lf 84672462880915) (lf 84672462880915)) (lf 7449600047) (lf 14027448519) (lf 3416479)) (node (node (lf 101715631349909) (lf 125358687682646) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 68725987057693) (lf 3277119)) (node (lf 18144022470681) (lf 69823350956079) (lf 141302345474209) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 105015642808479) (lf 13208364209366475784230)) (node (node (lf 110511187435657) (lf 11275624488) (lf 110511187435657) (lf 110511187435657)) (lf 10920688686960707141640) (lf 110514207752328) (lf 8389615675)) (node (node (lf 10268876933) (lf 15772074038) (lf 10268876933) (lf 10268876933)) (lf 106114751783057) (lf 5436416017) (lf 3424537)) (node (node (lf 981871590655615122) (lf 15772467302) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3457357))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 106113677861009) (lf 141300197728433) (lf 1007723)) (node (node (lf 87420906365063) (lf 15301640227) (lf 87420906365063) (lf 87420906365063)) (lf 1532067) (lf 1679437) (lf 1720444884832075838)) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (lf 11363464594523139899412) (lf 1802388) (lf 3178789)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 123710025162959) (lf 3440993))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 29140078338053) (lf 1613893) (lf 8523735087)) (node (node (lf 7674566190327676371080) (lf 109962437656616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 14832738445) (lf 1157564759124213952)) (node (node (lf 7896026205551489900690) (lf 17046683715) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 855785096552431766) (lf 8255135771) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 139100905971885) (lf 9371954918370892693662) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 10940039198) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 56630687883271) (lf 1007667)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 14966972615) (lf 3383707)) (node (node (lf 828750302635278484) (lf 16644751446) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614280857) (lf 15101305051) (lf 3408193)) (node (lf 35736342749209) (lf 69823216672815) (lf 1153045214564941984) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 125353990062096) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521357598865) (lf 1581121) (lf 6913040425)) (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (lf 828759099802173604) (lf 745549) (lf 1711436586065690716)) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (lf 106114751733905) (lf 123709085573265) (lf 3195163)) (node (node (lf 1286173) (lf 2031723) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 53332690001999) (lf 3408215))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773776) (lf 9445602264933595545776) (lf 8389501029)) (node (node (lf 113810124972175) (lf 1925283) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 7315628109) (lf 141304359002361)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524836) (lf 1761367) (lf 3227943)) (node (lf 121508719730843) (lf 68723570745373) (lf 123710025097375) (lf 3539297))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 99517413531813) (lf 112713432342661) (lf 131407143362735)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 5436465223) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 125357748158536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297269) (lf 14967070875) (lf 3408183)) (node (lf 122608365609119) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 105563719991326) (lf 92918464454791) (lf 92918464454791)) (lf 56628540203047) (lf 113812943986823) (lf 2040039)) (node (node (lf 29139004465157) (lf 15772057652) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 16040714383) (lf 3211535)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 14832853149) (lf 3522881)) (node (lf 53330676293663) (lf 96114251527134608856825886) (lf 106993846205060452603936802) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26c60f883eb084d 0x15024d9c4710a81 0x21ba4dac4750b3e 0xe841d786b10b26) (w 0x26e63f087b6936f 0x9941a349bb8e2e 0x26fe34986b8937b 0xb440e249c187f2)) (q (w 0x103c15d49c3859e 0x19d435c4405880a 0x1bdc3ce8546938b 0x27260b289c78e26) (w 0x134c05549cb8b46 0x273e2d18546939b 0x27461e6836f0681 0x1d724e9c7f70f39))) (q (q (w 0xd3c38989d58fee 0x27024ebc32302c2 0x1fac3f449d98b4e 0x1a7c4eec7b513b7) (w 0x15ac4f0c5e113bf 0x9dc1a646458c8a 0x1d2412e82ab07ee 0x1b8c36f86e50e6e)) (q (w 0x1ada13bc00b0dba 0x3ac0ca49e38ca6 0x274c38941958372 0x1ae433b834e8373) (w 0x1bcc3fd876513cb 0x279e3d087a50de2 0xd3a4f4c6790a85 0x27b609c89eb8646)))) (q (q (q (w 0x1f9c4f7c7f70fe9 0x16bc35186b913e3 0x51400f49f38d26 0x4e42a249f5827e) (w 0x27e6231853893ef 0x3ec19949fb823e 0x27fe33c83af13fb 0x23424e7c12b139d)) (q (w 0x249a500c93106fe 0x24ca501c6cd0d96 0x280e50189850da2 0xaea502c22302f5) (w 0x5ea206c403081a 0x28261bc8a078442 0x1aba393c7eb0e4d 0x46429b4a0b8d86))) (q (q (w 0x223c1148930941b 0x1f843944a0f9306 0x1fac3bb47298eae 0x284e1be8a009423) (w 0x285636386bf1265 0x28544d786cd1269 0x285e5098690942b 0x239250cc37b0d21)) (q (w 0x28065008a1306f2 0x284e11d82211111 0x282a50dc37902f6 0x1fdc3d94a1d879e) (w 0x1794510c7f5143f 0x1bdc3eb867a9447 0xdcc1bb88e48faf 0x1d5e3f08756944b))))) (q (q (q (q (w 0x286e46d8a1b124d 0x286c11d822310fd 0x1b0c4984a1b82f6 0x289e50a89ab135a) (w 0xd5a514c9d50ea5 0x1a4448c44198832 0x287e50f879c9457 0x1df43ddc7bd0f75)) (q (w 0x1d52517c5e5145b 0x1eec2f14a319422 0x155c1ca81869467 0x1bbc3aa8334872b) (w 0x20e41bd884c8aaf 0x1ad251aca011066 0x28e62a08a378cea 0x240251dc45b0a69))) (q (q (w 0x289651288cd06fe 0x97c133898d0575 0x12042a54a3d8496 0x29061f686b8947f) (w 0x17ca521c3750d21 0x1fdc3ba4a458b0a 0x292636086ae948f 0x4f238fc7e50e3d)) (q (w 0x27543ba413d8e22 0x1de43ab83388e23 0xdfc42b4a4b8846 0x46442c4a4d90de) (w 0x294618c82ba949f 0x78a529c45b0a79 0x1a044bd4a55842e 0x233252cc67d14af)))) (q (q (q (w 0x1c442154a5b8232 0x1cae379872a94bb 0x23e252fc1191205 0x1ecc2f24a6188c2) (w 0x1d343d8879294c7 0xd02532c2ab094a 0x43400f4a67821a 0x139c2758a3894d3)) (q (w 0x13ae1e786ae89cf 0x28e611084110889 0x1d3a535c3a10d5d 0x15023a7c2ab0dda) (w 0xa2c1ab4a6d938a 0xf643574a6f8812 0x178c51089c094e3 0x293e0898a4e94e7))) (q (q (w 0x10aa53ac5930a6d 0x126253bc5e5145a 0x1d5253cc497098e 0x254400f4a7b8fd6) (w 0xdfc48c49519186 0x1ef43ac4a7d86ce 0x2a06085853c94ff 0x1fd2541c28506ad)) (q (w 0x2a162158a47948e 0x249a543ca310859 0x2222544c22f045a 0xa8a545c22f042e) (w 0x5d2546c24b049a 0xb3415d4a8f845e 0x1d363a682aa9523 0x17ea524c5851491)))))) (q (q (q (q (q (w 0x278a549c2230b82 0x27142a14a95948e 0x1bdc3ce87f5152f 0x8b4088817c8f3b) (w 0x21dc441801e9533 0x21de0a4814d0286 0x22c449e89f5110d 0x15bc0db487790ee)) (q (w 0x27d638884269107 0x2a6e37b875d06a1 0x1d5c3f64a9d8ea6 0xef43518333153f) (w 0x1a8a550c0fb0ade 0x47c5344aa3953e 0xc2c543833894d3 0x18fc3524aa584aa))) (q (q (w 0x2aa62b786a2954f 0xcca555c59114a5 0x25c0ba4aad9462 0x2ac6185842c955f) (w 0x126a559c2090bc5 0x25c0bd4ab580ce 0x2ae64f886a0956f 0xd3455dc9d50fcd)) (q (w 0x2af634983ed0d46 0x2afe41a835f106d 0x2afc1b5837711d5 0x2b061f6834c957f) (w 0x2b0e1f689f50699 0x109c508ca110fd1 0x2b1e087817c958b 0x1742564c4d10c9d)))) (q (q (q (w 0x7a40f084f70abe 0x152437a87a69597 0x11843054acd8ece 0x2b4637a87f2959f) (w 0xef42b78aa30661 0x1fec3d28a6c95a7 0x1d843b286f10de6 0x1bce1f685a1069a)) (q (w 0x1fec3d0c7e10f41 0x19e4520854114db 0x1bce2d086f30cee 0x1edc3c5c7e10f15) (w 0x1d9c56886a095ab 0x1d863f0876095a3 0x1ae41a68ad78ff6 0x182c169864e95b3))) (q (q (w 0xb4c1534adb8c0e 0xaea56ec64f059a 0xa5a1e3c3c707ae 0x1bc63db86f10e86) (w 0x177a56fc7bb0bc9 0x1fa435149df93be 0x27743514ae18dde 0xcc2572c5e715c7)) (q (w 0x16842a04ae78646 0x6342c0856095d3 0x2bb61f6842a95d7 0xaea577c3230699) (w 0x1ae21edc3c907b6 0x1bb43754af19442 0x182c1668ac88dd7 0xdd41338609054e))))) (q (q (q (q (w 0x1ffc3dd85de8ddb 0x2bce4ec85a71593 0x1d943d2c7bd0f49 0x2bde1f68aee95eb) (w 0x1a8a57cc3ed15b1 0xfe456c4afb8d26 0x179a57ec6930b4e 0x18fc4884aff93ba)) (q (w 0x2c0e56286a29603 0xccc582ca31084d 0x2c2628985e6960f 0x1782585cae30bc1) (w 0xc2c2154b0d943e 0x2c4650886a0961f 0x1a8257acaf506a1 0x4ac4e54b138c86))) (q (q (w 0x2c5633586a09397 0x103238ec6f50e39 0x86c223844507a2 0x2c6628c85e4962f) (w 0x1b8e37286e30015 0x792372c62d11b9 0x1d40b24b1b8316 0x1d0e4dc8742963b)) (q (w 0x12323b3c6f50ecd 0xaea4dcc5e715aa 0x62c0e54ad58512 0x1bd637a875a963f) (w 0xaaa1afc35f0685 0x19d434f47498e92 0x1e3e3c784a48eb7 0x1a92590c3c10575)))) (q (q (q (w 0x1f543e94b239422 0x171c0c685608fa7 0x1d543f58714964b 0x2ca61678340964f) (w 0x2cae1f68a5d1581 0x2b04596c6771481 0x1ecc37b875d0fea 0x206237bc2110bca)) (q (w 0x2b0a3aec5130a32 0x2940e747f58742 0x2cc63bc842a965f 0xd4a599c64b0c11) (w 0x81442e4b358252 0x19dc35c4b378422 0x1b7c36e800a9673 0x1b7e3ea87448dbb))) (q (q (w 0x15123a2c2050bc1 0x2bd6098832315ea 0x272a59dc2250879 0x1f8438b49cb83f2) (w 0x58459ec7790e2f 0xd4a5a0c42b167f 0x2c345744b4387d6 0x4ac43e4b458b42)) (q (w 0x2d260398166968f 0xc8c1a84b4b81fa 0x2d3e2b18536969b 0x189c3724b5181e2) (w 0x2d4e314898c8dcb 0xd42336c66d0bc9 0x11a43054b558cf2 0x2d66316896896af))))))) (q (q (q (q (q (q (w 0x5925adc6790a89 0x2c0a5aec42d167a 0x59a581c69307da 0x6240e44b5f81fa) (w 0xccc33b86a296c3 0x1bbc3aa87e916c7 0x1c6c53f83328ddf 0x19a6334869e8eab)) (q (w 0x1fa62a38a1f0bc9 0x23a253fc4690a79 0x3ba5b2c8d90b42 0x2d8a5b3c10b0312) (w 0x35a5b1c7f10eb2 0x13342944b698112 0x722266c0dd01aa 0xdfc3484b6b831a))) (q (q (w 0x2dbe07581e296db 0x1a7a582cb050661 0xeec3504b718c7e 0x287c2ef4b738c86) (w 0x2da60528b6896eb 0x5f21eec39b07b9 0x2de61bf8b778136 0x2c825bdc3090859)) (q (w 0x28a41994b218796 0x10ac38883529453 0x2dfe048849a96fb 0x10b259fcb3f0859) (w 0x1ae25c0c3b70406 0x2c825c1c5af07e2 0x2e162228441062e 0x1ad25c3c2cd0d59)))) (q (q (q (w 0xf4415d4b898ca6 0x9c419f4b8b8786 0x1b443484b8d855e 0xb4616881ce971f) (w 0x196632c865b14c9 0x5ea534c45514d1 0xc41a1405780ae 0x27025c8c11502fa)) (q (w 0x101c5c54b938b5e 0xd0a5cac445088e 0x14842fe4b978232 0x17ea5cdc5891733) (w 0x1f543e44b9d8b32 0x2b1e0488ac68f93 0x22425cfc63f0d41 0x2e864bc89af0b5e))) (q (q (w 0x2e8e0bd802f02ed 0x5f45d2c0330a71 0xcc29e4ba7822e 0x2eae08c83409753) (w 0x1104223831d0819 0x2ebe2c286ae975b 0x62c1cf4bb18d9e 0x15e02f80569767)) (q (w 0x2b25dac1190a71 0x1bac0054bb789b2 0x2ee605e81e88dd7 0x27ca5ddc0b701b9) (w 0xacc1ef49f387e2 0xf7e52386ba8567 0xd0a5dec6530852 0x340ad4b299652))))) (q (q (q (q (w 0xfc45de4bbf801e 0x1e043bf4bc18b5e 0x2f0e40084290eff 0xd5a214c3f10851) (w 0xdc0e74bc585e2 0x14e42308270978f 0x540ab4bc98686 0x1034222415782b2)) (q (w 0x1f843e341598452 0x1f861258b968f8f 0xaea5e5c5850a6d 0x26625e6c3d3078a) (w 0x2f142224bcf8c46 0x10241ab4bc5880e 0x1a4c5e18b8297a3 0x1e043994bc387e2))) (q (q (w 0x2ae655c89be8e67 0x2e0a5e9c6930d6d 0xedc4344bd58d26 0xedc4304bd79336) (w 0xfc45424bd992d2 0xf3c1a04a8597aa 0x273601c89cc97b7 0x121a331c63b0cc5)) (q (w 0x18ec332448788aa 0x121622a84848ccb 0xa4a235c45308d5 0x18ec3334293849a) (w 0x193631c864c8c77 0x9c2327c6390c9d 0x92c13742718496 0x9ce125827284df)))) (q (q (q (w 0xa0a333c11113a1 0x112c22c4283848a 0x11e6226847888b3 0x17fa32ec6330cb9) (w 0x90c12e45ff8c6a 0x18d60a98a6e84bb 0x2da24e8c36f1531 0x4e45a14a6f8456)) (q (w 0xf5e1eb8b869533 0x2e3256ec63915b9 0x8945d642b7856e 0x139e2d684e696d3) (w 0x9da32cc6330cb1 0x1ba400542778486 0x1b86370800a8dd3 0x39a005c6e70015))) (q (q (w 0x1c2407346e78e0e 0x1c1e3a382aa81cf 0xe5a155c74b0555 0x1e3425243978ed2) (w 0x1d1e3c884a48e13 0x12923a5c7930949 0x1e5c26244a58f2a 0x1da63cc84ec898b)) (q (w 0x1562276c79b09d9 0x1f042ff45598f52 0x1e363ec867a8bff 0x19ea3c8c7dd0cf5) (w 0x1fdc397467b8fb6 0x1da63fb87688e5f 0x1b9a2acc7f70ab1 0x1fac3c646e78fd6)))))) (q (q (q (q (q (w 0x1c0e3ea87028f1b 0x13b2262c7d50989 0x1ef438d44ed8faa 0x1cc63de87308e37) (w 0x1cb2073c7bd01cd 0x1e04382472d8f02 0x1c263f187088e0b 0x1c1a370c7e50dc1)) (q (w 0x1f7c38647078fca 0x1ce63ef87388e1b 0x1e0a39fc7df0e7d 0x1f7c3c247818fbe) (w 0x1e163ef87ca8f07 0x2a2ffc7df0bfd 0x1f34155400b8f9a 0x1d1e3e687468557))) (q (q (w 0x1c0237dc7b10df5 0x1ec439147018f62 0x1e1e3d887868e47 0x1d2a374c7b10dd1) (w 0x1dcc392474b8f62 0x1bf63b986fc8e4b 0x7a256c4ad003d 0x229400f445388a6)) (q (w 0x1126224801e8ee7 0x7a22ac455003d 0x12c400f44a98952 0x1e4e46a801e8963) (w 0x7a3cac945003d 0x248400f47979272 0x1e6e4aa801e8f33 0x7a3d4c959003d)))) (q (q (q (w 0x252400f47b1927a 0x1f0641e801e8f7b 0x7a3e5c941003d 0x205c00f47cd91e2) (w 0x7600e84b4803f 0x12d23eac8a90969 0x6425a40138026 0x12d645f87d48033)) (q (w 0x1122120c2410ee5 0xd8431a4449914e 0x92612485fe8c6b 0x1e522ffc8970f25) (w 0x22b43cb47739172 0x1e5645087988f27 0x1ea23cbc8c70f35 0x22c43d847999196))) (q (q (w 0x1ea645e87bc8f37 0x1f2a3d8c8310f81 0x226c3e647bd916a 0x7e405801e8f83) (w 0x1f2e1d783b110e1 0x25423e6c4610935 0x26840098019003a 0x52c0a084528fab)) (q (w 0x52c0a089508fb3 0xfac09c834e8fb7 0x1f7e3b3834e8fbb 0xb5c35747e39002) (w 0x68c34f47e58c9a 0x1ccc4ed81d7173e 0xfe45c988010ff2 0x68e31f86930b5e))))) (q (q (q (q (w 0xd0a3f5c3f913d9 0x45c2ff47f784ce 0x11c447d480b8212 0x11cc371481791e6) (w 0x20c62a185470a62 0x247241ec65311f5 0x1f72450c3f107d6 0x9941a148a58646)) (q (w 0xec41db88589153 0x1f963f286aa9163 0x22d6355853509a2 0x22e61918a2913d9) (w 0xcc245fc3af1361 0x101c22248c7950e 0x23c61088b0891ab 0xadc490c03b067d))) (q (q (w 0x11041eb82f30576 0x193215bcbdb088e 0x1abc19f84d505a6 0xf3c15b43d78d5a) (w 0xc7418b82ba856f 0x24f609286e29273 0x2506284850f0949 0x17824a2c0f902cd)) (q (w 0xcac1a749499442 0x263a4acc12512ab 0x16742f04a878c52 0x2e1e26a864c8b3b) (w 0x1c3a2e1c5c30fa9 0x159c2ce4b8d8016 0x134c18e80ac8b3b 0x2eb606b80dd0926)))) (q (q (q (w 0x14da269c4d30159 0x2f762c98bdb823a 0x2f7e1fc85a70d75 0x2f86086811f0891) (w 0x28ea5f1c47f0925 0x17143ea4be58b1e 0x3cc37445c58b96 0x6400e87948b97)) (q (w 0x9e41a84be78026 0x4c00c879897d3 0x23406f4beb9352 0x2045dd4bed814a) (w 0x2dc05380d49777 0xfd61fa86b897df 0x201a49ec12d1279 0xd3a5f8c2310436))) (q (q (w 0x55451f4bf38252 0x2fde39981d697eb 0x1ecc3b389ef13c9 0x1a844d149e58f7e) (w 0x2e7a4d1c6310c6e 0xaac3b74bf98d26 0x1a7a1ffc38f07fe 0x1a5c3514bfb8c6e)) (q (w 0x2ff6231849a8d2f 0x2ffe5f68bbb12a1 0xb9617082e50d75 0xd02600c6c30d59) (w 0x18c45fd4c0386b2 0x301615f86a497f7 0x40a34bc3a70d2d 0xf3c6014b8d971a)))))))) (q (q (q (q (q (q (q (w 0x3026282878e980f 0x302e1ac83cf067d 0x1ad2205c40b087d 0x1ad2319c6370c66) (w 0x13862d285e509c2 0x109a606c03f08a5 0x1dca1f2c3a707ca 0x303e009801d0032)) (q (w 0x3032161c2c31809 0x24bc5f34c058496 0x303634d86b697cf 0x304629c84cf0b2d) (w 0x1ae2609c01d08a9 0x2ffa60ac77513de 0x2ca45e44bff8432 0x109a5e4c9fb021a))) (q (q (w 0x30542134c178efe 0x2cf659e81669833 0xd3a60dc3df0855 0x2cb64ea89ef165a) (w 0x300a60ec4110d79 0x1f5260fc3cd023a 0x2b5c4ec4c218b1e 0x14e4267846a9847)) (q (w 0x3c0868c258a6e 0x2b165628afa801f 0x2c2a4a4c949137d 0x2c442134c278d26) (w 0x26a400e8bea9623 0x28b651685e097d7 0x30a63b2871b02bd 0x1782288c5110bcd)))) (q (q (q (w 0x26ec2f24c2b8ade 0x304a617c167185b 0xd3a609c47b0902 0x19dc618c77513aa) (w 0x18a44c44c33884e 0x30de3148928986b 0x117e291845f0935 0xed43218b230859)) (q (w 0x30e6508842c9647 0x2c3a61dc0810931 0x2c3e1f68b2d0eea 0x1262596c3ed1659) (w 0x1c5c5984c3d811a 0x117e046845e9663 0x30fe24c8a790a59 0x310624c80330921))) (q (q (w 0xfb459687750855 0x310e0868538965b 0x2df2490c9210681 0x288435a4c4587d6) (w 0x31263298c478bc2 0x2a1a625c6930d69 0x2f406d4c4d8d02 0x314605b80d4989f)) (q (w 0x3136626862912dd 0x221a629c61f12e1 0x13cc31d4c558252 0x31661da842c98af) (w 0x316e09483eb069d 0x76a62ec4d108d5 0xd3262fc12907d6 0xd421a6c3e904fe))))) (q (q (q (q (w 0x1ba449e8c618502 0x1f52631c74d0e92 0x4a45a14c65898e 0x319e1d886a09687) (w 0x27820cec0ed0339 0x235a4f0c2050ade 0x14542f24c69812e 0xb40564c6b841e)) (q (w 0x5f2016c0db01ba 0x146c2fd4c6d822e 0x5da638c5bf18df 0x4e40d14c738212) (w 0x135c0e180ac8347 0x35c06e82cb006a 0x70e27b8486806b 0x5f226bc5330925))) (q (q (w 0x17fa63ac091022a 0x14f263bc13f028a 0x1ffc35d4c798b0a 0x31f64ee85e298f7) (w 0x150a63fc6750a85 0x1fe250fc5e1143e 0x26fc640c69315c2 0x2c2a641c56f077a)) (q (w 0x2240be4c858cea 0x17fa644c10f190f 0x168c50f4c8b80b2 0x323e23887e8991b) (w 0x4fc0a280890bfd 0x5ea648c17702fa 0x1f410f8c93828a 0x325e32986ba992b)))) (q (q (q (w 0x32660bb805502f9 0x2c2c64dc675143d 0x2bfe57f86a4993b 0x31ea594cb2904e1) (w 0x31ee4d986530f4a 0x327e0ff85a30bc9 0x2c5a650c4710a8d 0x282a651c3c31272)) (q (w 0x1782652c3d50b26 0x4bc3754af195e2 0x1e3c2528831024e 0x11bc2738768994f) (w 0x139e4f789d30caa 0x2da23b4c7390f1d 0x118429a4ca39946 0x32ae2978a1e9953))) (q (q (w 0x1a92656c5650b36 0x15ac3208b0913ba 0xb0e161842c995f 0x4c42a24cb1876a) (w 0x1d3439181849967 0x14d401e8536996b 0x1ccc1fc81d6807b 0x32de4ec85a71002)) (q (w 0x58265cc2050bcd 0x8440b04cbb81f6 0x16bc4f38548997b 0x33060758448997f) (w 0x330e2ae803d0a6e 0x33162d083ed13cd 0x1b3435f891f12ae 0x11342278cb30262)))))) (q (q (q (q (q (w 0x109458a86b6998f 0x1f5c3bb87f90fce 0x113c19183b10f1a 0x1f5e1f6869308a2) (w 0x330258ac6cd09d5 0x7f458c4cc1822e 0x168c0f98a1e9993 0x46c231853c9997)) (q (w 0x113c22689f6999b 0x4e45fb87a693ef 0x32fa4fbc9f70b46 0x2fde09c844f089a) (w 0x1af265fc30f0855 0x4c2244ccf8b7a 0x8840bb4cd1803a 0x5da66ac19919a7))) (q (q (w 0x8840cb4cd7845a 0x26c0bc4cd9845a 0x33760c4885e99b7 0x14e266fc3d50d5d) (w 0x164c3584ce188c2 0x192c1e986ac99c7 0x3ac08d844899cb 0x1f7e3ef87a699cf)) (q (w 0x2202674c267159d 0x1bd41994cdd99ba 0x2ba42d089e699d7 0x33b6227844d0262) (w 0x33b4677c6811275 0x33c633e895707da 0x1124679c5850079 0x33de31588d299eb)))) (q (q (q (w 0x29d267cc17d06fe 0xdfc0bc4cfb822e 0xd3c315812311a6 0xebc213877513aa) (w 0x24dc1a288ef0646 0x118c0198c051286 0x14e4224811708d2 0x82c1cd895707da)) (q (w 0x33ec42f819b0cfa 0x24fc678883b022e 0x1ac2678c44919ea 0x13bc00984c90c92) (w 0x242267ac49b092e 0x247c4a78cc319e2 0x33ee1b8892099e3 0x164c1ea86cd0d5d))) (q (q (w 0x33fe4a78cf119fb 0x180c19a86f50f85 0x112e228844b04aa 0x11a467a802f0a71) (w 0x1f0e31689368c07 0x250a301c94d0c06 0x286446986030896 0x112e36686ad0c7a)) (q (w 0x32cc0dcc1b902c1 0x33d649d81310c07 0x112e19180fb0895 0x20ec1be8cd90881) (w 0xe7467d88ef0896 0x33fc42f819b0736 0x24242248cf10d9a 0x1a42225c94f1986))))) (q (q (q (q (w 0x6e44e74cd986fa 0x1a04477893b01f6 0x7cc2268341139f 0xdc44e74cf18252) (w 0x336441d812919e2 0x11342c2893f03e6 0x63c440885f0d9a 0x2a420c7c0eb0322)) (q (w 0x229c220844705e6 0x8840cc48a7929a 0x273e1be88a7045a 0x217c07d868119e9) (w 0x229c47781ed0376 0x20ec227844d0682 0x6e42a248a7939e 0x6e6227844d040a))) (q (q (w 0x6e4548c585127d 0x217a0dcc13101f6 0x23bc67781b90b26 0x273c41d88a706e2) (w 0x1b3435786ad031e 0x87c557418f81d6 0x229e1bb83408373 0x2d144e7c67d12ad)) (q (w 0x3372557c44f089a 0x2abc5a2c1ff0416 0x1ca40da4aaf8ac6 0x2abc54847298666) (w 0x1a0449d80eb0a6e 0x63e0c78a91923e 0x24fa557c7530665 0xc8c5f94cdd9796)))) (q (q (q (w 0x1e9c3b389ec97e7 0xdf466a4cf18a92 0x3ac548839b07aa 0x273a548c18f01da) (w 0xe843bf842707da 0x217c65987a70406 0x14da66ac44f089a 0x1a0449d8cd5037e)) (q (w 0x8143014cd581d6 0x3374098844f089a 0x217c4778cef01f6 0x335448f83d5079e) (w 0x3ac0c78a911076 0x253c66189090896 0xef407d8728831f 0x133c29c444b8646))) (q (q (w 0x1ca660885368c07 0x1ca2301c6030a6d 0x5fc22588ef17c2 0x24fc10289530ade) (w 0x3304394444b90be 0x24da225c44b1076 0x118c019894319f2 0x14dc29c81bb08d2)) (q (w 0x2a462248ce7129e 0xcc43ac87bb11e1 0x276c5534c118762 0x20ec1d888f10f6a) (w 0x23bc1ba8cf6954f 0x158c2348943154e 0x24dc54889530a6e 0x112c673853908c6))))))) (q (q (q (q (q (q (w 0x253c4848cc3031e 0xa9a553c93f0892 0x1efc3bf842d05fa 0x304412a88d311e2) (w 0xd1c47783230762 0x30144a18937154e 0x6fc23484630066 0x339c29b85390ac6)) (q (w 0x20ec10889530892 0x330c0c7844b1522 0x2bd2553c93f1212 0xd0415188ef04ea) (w 0x113431588d306f6 0x6fc4a18cef089e 0xcc60289370a6e 0x247c29c846908c6))) (q (q (w 0x20ec2248ce7154e 0x253c0c7844b1522 0x24ea0dfc9091986 0x4a40fc8681191a) (w 0x27dc6774449889e 0xdf448f8b4507d6 0x5fc224883b02ee 0x6ec29b856301da)) (q (w 0x6fc0c488810a6e 0x330c484844b19ce 0x3b649f818f129e 0x335a0ddcc31084d) (w 0xc2421541bf86fa 0x112e3498a408893 0x2e3a4fbc7d711dd 0x4e46784a9186fa)))) (q (q (q (w 0x16e4440893b07d6 0x1664227844d0b82 0x2a9e09885488b73 0x188c5a2c67f128d) (w 0x113c2268aa69823 0x2fce1fc8bf2954f 0x14f2646c3710d21 0x2f846704cc18b06)) (q (w 0x188430d89371286 0x2f864a7867f128e 0xdec608cc1111a5 0x1f5c48f86d10d22) (w 0x253c4848be111de 0x273c076818f12a6 0x1cc43b240ed929e 0x1cc631188d2831f))) (q (q (w 0xdfc3984be186ea 0x335610e85f69987 0x251a66bc6271285 0x1dc0b24cdd8c42) (w 0x21c376894299cf 0x23bc31188d30c36 0x255c4a9891f0fae 0x253436286cb0da2)) (q (w 0x27dc521873099e3 0x9ec50c88d28e63 0x19ec3e486530c2e 0x1144227844d0646) (w 0x3234477467b8d26 0x19ee398891f0cf6 0x250c398c5851951 0x33c433d89530c36))))) (q (q (q (q (w 0x251c49f8cdd126e 0x273c48480ed0cfe 0x234c13d8af481db 0xdf41bd88ef1076) (w 0x19ee227844d06e2 0x20ea4fbc4610c0d 0x247c1f68ced1986 0x1a4433e89570cf6)) (q (w 0x113c2268cb28cf7 0x1a0433d893a95eb 0x3b433f89471212 0x32362d0844a8cf7) (w 0xfb44a986cd123d 0x194c5c486bb0d26 0x2ba45368cc38b42 0x113c226867d12ae))) (q (q (w 0xbf460d891e99db 0x220415281ed0442 0x4e413a834b02f6 0x1f1c2a486170246) (w 0x194c66187fb0f42 0xdfc228844f089a 0xc8c199434b8b42 0x3b4676867a8f8f)) (q (w 0x1a0449d867f128e 0xde415240ed9212 0x83c58c467b8106 0x33c60898a7499db) (w 0x125a67ac1f90bc1 0x44c29b4cf78906 0x75c0c7834e99f3 0x1b3c11d85f6831f)))) (q (q (q (w 0x33fe101842699f7 0x109a076c0ed129d 0x340e1f58d0183ee 0x3ba682c4610a79) (w 0x3342077c143020e 0xa8a668c94d0032 0x193a683c17b00be 0x16fc2fa4d0985b2)) (q (w 0x16c42db8cd09a17 0x13c427986bc9a1b 0x344604d84989a1f 0x1fae09c8acd0fd5) (w 0x121a566c4c70a69 0x126c2488681010a 0x24dc4a1845d0cfe 0x19fc4a386210c36))) (q (q (w 0x1f5c48f4d13894e 0x1b2c368895712a6 0x4c43ef4d158d8a 0xfb46778323154e) (w 0x253c41d85b912ae 0x180a2dcc5991212 0x17f40f6816101e2 0x4c43d3871d0b06)) (q (w 0x33bc689883b154e 0xba465a47df8b32 0x317c0eb83b7076a 0x7dc68183e51686) (w 0x24ec2dd88810252 0x1d9c39987a1154e 0x112c40087fb0efe 0x255c4a9891f07da)))))) (q (q (q (q (q (w 0x1f7c36286cb0da2 0x244a588a30b32 0x75e689883b0946 0x8cc174c0a90395) (w 0xc3c42f88150b16 0x340c21583a1076e 0xfb4365895301da 0x7dc48486c512ae)) (q (w 0xf964a786d1123e 0xedc56281a102c1 0x1c8405981d3030a 0x128438382ab0dfe) (w 0x24003894b1146 0x2c4a004c1f70946 0x2d4433440b3876a 0x1cfc141807502be))) (q (q (w 0xbac05987490012 0x2d0c4f186b70652 0x27bc4ed871718b6 0x1ddc3bc872f13aa) (w 0x4a40fb83e50eea 0xfb4003894b1146 0x255c36589530d26 0x253c368891f0d8a)) (q (w 0x8742fa40079212 0x278c5a240098b16 0x80c213877513de 0x2204004885f076e) (w 0x247c1f68693000e 0x1b2c368895712a6 0x75c689883b0d8a 0x17ca003c909129e)))) (q (q (q (w 0x24240eb80070b06 0xfb41a74007929e 0x4c40d0c3230013 0x20ec477891f03a7) (w 0x234c1bf837506f6 0x251c329861704f6 0x1a0433f89571276 0x75e228844d0cfa)) (q (w 0x75a1f2c67f129d 0x1e443c687670f8a 0xc8c228844f0d26 0x247c2dc8a448943) (w 0x188c469837f06f6 0x253c1f289470d22 0x242434884a112a6 0x2f8447744a3929e))) (q (q (w 0x251c4a786910946 0xf964a789cf07ca 0x16d44ab87eb1101 0x1664227844d0b66) (w 0x162e16b864e8947 0xdd41338609067e 0x188c30d88d31286 0x34544778b450b73)) (q (w 0xf943658909000e 0x15dc2b04007929e 0x334428d87c287cb 0x185c07683e48c2f) (w 0xfe45fb43e5800e 0x16cc2da89571102 0x3434278893b19a2 0xf96003890907ca))))) (q (q (q (q (w 0x1a441ba84a311dd 0x185e33f8cdc8947 0x12842b0857912a5 0x146c34888ef19a2) (w 0x242430b89371486 0xf94469800701da 0x3b64a7867d12ae 0x1b2c68a85b911dd)) (q (w 0x19fc4a3890901da 0x128c66840ed929e 0x24ec07684f10bd6 0x24241f288d30d02) (w 0x2b32076c007129e 0x181c66b43e58992 0x148426384cb126e 0x1a42003c00701da))) (q (q (w 0x1e8c3b387c903ae 0x3b64848af50f4e 0x30440768b6d1075 0x26c1a540ed99de) (w 0x234c57a883b03af 0x188431187a1126e 0x19fc4a38cc30ff6 0x1c49f86c712ae)) (q (w 0x234a1a5c90901da 0x31ec311893703ae 0x1684227867f128e 0x331c41d891f07da) (w 0x24fc1a586b30dae 0x1e48480ed000e 0x273a076c7d30ce5 0xec41984007800e)))) (q (q (q (w 0xd2e310893683af 0x33ba250ca230d75 0x48c1a74007800e 0x16e613d86f28947) (w 0x1242003c007129d 0x11f424c461788c2 0x1bce10584268cd3 0x10b237fc4f10925)) (q (w 0x1e461db872f861e 0x5e23d1c5a30bc1 0x42467047c3822e 0x52c042817a8f8b) (w 0x1c341894e8f93 0x1fae04d849a8fbf 0x175240ac5850a69 0x41c1a1483b8956))) (q (q (w 0x26c0bd488184ce 0x6460c8839e9147 0x109a484c35b0fed 0x27a41a8491f8762) (w 0x2af42ee8ad8927f 0x17761f686931586 0xcfa4a1c2f50c75 0xc4c528494b84ce)) (q (w 0xfcc1fb8a6492a7 0x291601f826e939f 0x1ec2528c3db0d61 0x212c0098019003a) (w 0x2a9e0748b6e8f63 0x620cdc39d0335 0xd3a55ec51b0a42 0x274c4ea813113d2))))))))) (q (q (q (q (q (q (q (q (w 0xe661cc82ba958b 0x78a57ac1ef1975 0x42429c419b8336 0x1a4c1de8aa89627) (w 0x14540fe85e49553 0x28ee2c18a3a9687 0x1ce409d8be904b9 0x1ce63a687490dd2)) (q (w 0x199617c84ff0cc9 0x2a5a5a2c4df08f1 0x22525b7c3ed0b42 0x91c0eb4be18c52) (w 0x41412041d78486 0x9025f4c1771746 0x32545f4813f1912 0x2fde57e889c97d3))) (q (q (w 0x9140a4814f10ea 0x1bc458c4c11848e 0x202444a81fd061a 0x5041208089011e) (w 0x91c1228afd113a 0x168402a80670486 0xa5a378cc11115e 0x316e44a86df061a)) (q (w 0x9041a8808f0ec6 0x51c09f8809113a 0x154378887517d2 0x5dc0be812300ce) (w 0x90c1238245045a 0x1d8c62d88088de3 0x19c1a88089011e 0x5140be889d0482)))) (q (q (q (w 0x9141108147027e 0x2fa60918243048e 0x300c12084391721 0x2bf444e814b0282) (w 0x22641228be910ea 0x1a4c378885515a6 0x2fda378c243048e 0x5dc11088750d06)) (q (w 0x232445988c50de2 0x1b1c36886cd06fa 0x5d2378c247048a 0xa5c215806703da) (w 0x1d8c4ea86df0eea 0x22741858ac107da 0x9141bf836b112a 0x2272569c243048e))) (q (q (w 0x1d9c5608afd8d06 0x22aa5f4c247048a 0x17944048513012e 0x7b45f487bf1632) (w 0x1684569817902ee 0x202404a889497ef 0x22ba601c30f0616 0x1bc444f868117ee)) (q (w 0x19f44644bf781e2 0x22ea5fbcbf718b7 0xfc440089e30cfe 0x5dc111887517d2) (w 0x2314464869315a6 0x2fdc45986cb0d8a 0x2b4e07886f1113e 0x278a5f4c7750849))))) (q (q (q (q (w 0x2b041f687671002 0x19fc45d8683113a 0x23243498247048a 0x7fc5424bf78d8a) (w 0x51c57c889c98bf 0x22bc2d08c5f10ea 0x91c12286931822 0x225436f829695f3)) (q (w 0x9041a8808f0ec6 0x9140a3813f113a 0x19c0918243048e 0xfac52e46df80aa) (w 0x1d0c64f47639532 0x202444a8519052e 0x5041208089011e 0x90c1228763113a))) (q (q (w 0x21d40ff805500ce 0x2be462d42978dbe 0x22723a1cbf71166 0xa5c59688af029e) (w 0x232445985a703fe 0x1d0c46286bf0d96 0x300c09186df10ea 0x215214bc6f1113e)) (q (w 0x87c10b88090f22 0x22641bb817d03da 0x232435f88c503ae 0x29ec378889f16de) (w 0x1dd43b287a50ebe 0xd443b3880113aa 0x226236fc247048a 0x23140be81d706ee)))) (q (q (q (w 0x1b7c45986cb0446 0x22bc1a8875f14f6 0x9140a38149113a 0x48c378889f048e) (w 0x7fc58746df852e 0x1b2c46488b30b4e 0x29ec0eb88c50d7e 0x22741f583530ebe)) (q (w 0x9141bf836b112a 0x8ac187880886d7 0x10ac21383af10aa 0xfac1a989d50eea) (w 0x5f457e81ed048a 0x1b7c43a836b052e 0xdae378889f0246 0x1a0c45387f51139))) (q (q (w 0x22523a1c247048a 0x1e4618583a1137a 0x232445981ff0e85 0x1bc444f86bf0d96) (w 0xdac44c86df10ea 0x109c3c8842a8e87 0xfac1a989d50eea 0x5340a1889d0482)) (q (w 0x1bc444f8245029e 0xddc36f88750246 0x21520a7c36b1132 0x2024213822b076e) (w 0x1d8c4ea830f0eea 0x7b412283eb1532 0x9945f088b68ec7 0x5041af824104da)))))) (q (q (q (q (q (w 0x22bc3b1889d0296 0x21d4378889f029e 0x23141b588990dbe 0xddc0be81ed0e86) (w 0x2b4c14b836b1132 0xedc585414f81e2 0x169c2f042418ade 0xd7e08f88a8852f)) (q (w 0x28dc2a1436b86b6 0x1d603a81668dbf 0x22da3a1c6cb0d21 0xd423b1c8ab19d2) (w 0x9ac59947918262 0x202656b86b68feb 0x16845c4487587da 0x232445d88a98d26))) (q (q (w 0x1e42455c67d0cfe 0x1ad245bc247048a 0x22524dec6930b42 0x188c310861b0ec6) (w 0x2dda3b1c67f1176 0x22ee11d88958232 0x28de1b683c11295 0x21523b1c7631181)) (q (w 0x3c40898337077a 0x1d8c44c8243048e 0x2a66047817c94bb 0x227c46086f10d21) (w 0x1bc41be88c08de3 0x1a0c46046f1913e 0x29740eb86f095a7 0x75e3b1889914f6)))) (q (q (q (w 0x161c378c8ab1165 0x215440088c10a6e 0xd4407880fb0ece 0x2b4c44e8131066a) (w 0x91c12281d7105e 0x29ec3b188990486 0x2b4c3c8889c83af 0x75c3af8247048a)) (q (w 0x22ae26586068f23 0x2bdc44f8a910de1 0x1a0c33e889d1192 0x1fe44608791105e) (w 0x226412281d70ebe 0xb6432641d78ec6 0x2a4441746f189b2 0x275457b88b7113e))) (q (q (w 0xe8407883390ea6 0x1abc29b889d1192 0x1b2c2c286830cfa 0x1d8c44c8243048a) (w 0x21523c8c1d7118a 0x3ec42ac6af0b26 0x91c19883350742 0x23143b188990486)) (q (w 0x22dc3af8a7b03ae 0xd941be889d105e 0x1a440eb88c50d9a 0x22de0eb88c50d9a) (w 0xcc41d083af10a9 0x2324560875f14f6 0x914341867d113a 0x1d8c44c8243048e))))) (q (q (q (q (w 0x22dc44f81d7118a 0x2cac33886f690ab 0x91c1228683113a 0x215435f88c90b42) (w 0x227c10881d7118a 0x19c63c888b3116e 0x91456085570ebd 0x1d8c44c8243048e)) (q (w 0x19c4417814f15fa 0x231442a86bf1192 0x53e45b889f03ae 0x17f20ebc09b02e9) (w 0xfc4213424389e2 0x91e25c8574848b 0x2ba20a7c14f1181 0x137e27084df0cea))) (q (q (w 0x1932270c5030bc9 0x1a044574557859a 0xde454c414f829e 0x53e0a788c08ce3) (w 0x14da37bc4d50c9d 0x114412447638b0e 0x114626c8d088493 0x22023c8c6c319c9)) (q (w 0xddc5cb482f86e6 0x220600d8bc890ab 0x139a44cc3071645 0x12bc2eb44e78b5a) (w 0x141c27345d38ba6 0x239404c882489cf 0x239404389508baf 0x53c07c85ca913b)))) (q (q (q (w 0x227e2c98a708b97 0x22be4ea89d3127d 0x1a42459c5270bf9 0x4c40b148b786ee) (w 0x231617a8c569183 0x150a464c98d181d 0x11c42a24a5d824e 0x4d4195835094e3)) (q (w 0x2b06175865c9533 0x2e5a569c115190d 0x5f2574c1191652 0xdbc1af4af98476) (w 0x114c2cb853a95fb 0x25ea587c4a90962 0x224a591c5a70b46 0x2c8e59188870b42))) (q (q (w 0x2ca61258119161d 0x4e42d783f9152d 0x51409f87bc9657 0x2bf433d8b288f7b) (w 0x5f233dc3cd079e 0x3a14dc4350536 0x99c152867b0136 0xa6e08c836f0536)) (q (w 0x2e5a33dc487187d 0xa2433d4b2986de 0x1ca425984af0576 0xf04587800f0286) (w 0x99c1258afd079e 0x5f411b89d104be 0x2ca414c817900be 0x4641a0836f0232))))))) (q (q (q (q (q (q (w 0xdbc5d5414386de 0x50e59481430536 0x97e19183b10bb9 0x2e22121c2430bed) (w 0x30c4212429b9446 0x19ee1f683230bbb 0x72417b82d50731 0xe660f28a55038e)) (q (w 0x3e08687f7001d 0x15602a80590a95 0x1ad634c85a90d69 0x1fde09585af0dbd) (w 0x16ae09585ab0a85 0x29923c4c78908f1 0x27460a785a90b5a 0x288e3f2864b0d55))) (q (q (w 0x295609581f702c9 0x2bf62f284b90bc1 0x1b7232cc14f0cb1 0x53c00546dd829e) (w 0x1b860a786e08017 0x1b8a375c14f0dd5 0x53c37446e3829e 0x1d360a7874c8dd3)) (q (w 0x1d223a7c14f0e9d 0x53c3834749829e 0xaae0a782aa8e0f 0x2992418c14f1061) (w 0x53c5c64a65829e 0xffe0a783fe961f 0x318a49ec14f1279 0x53c6534b29829e)))) (q (q (q (w 0x273e0a789ce96df 0x34020a7c14f0e71 0x1a0446c473987e2 0x1a0c33f8912971b) (w 0x2ce40ff8b069793 0xa0a5f0c3f10b4e 0x1eb25fbc6e90e82 0x91e12387ad8e8e)) (q (w 0x17822eac55b0ba9 0x109c3be87bb169e 0xfc40ff8be101e2 0x26c1534be18b4e) (w 0x303e60b88009807 0x2f860ff83f117c2 0x1ee03d86dd0df1 0x1be612e86e90e75))) (q (q (w 0x267239dc5a10d75 0x1292608c67d0cfe 0x82c6154c178dd6 0xfdc4048aee9857) (w 0xcd2404c27f0cb6 0xb5c0e74c3184aa 0x93456a4c5785b2 0x1c243d58572849b)) (q (w 0xccc01486f88e13 0xdbc63a46f98662 0x4f6370813c8f57 0x1e3a56ac35b067d) (w 0x26c262dc59f0b36 0x1c461f5834f0e22 0x317e23181170a79 0x318e1918131069d))))) (q (q (q (q (w 0x11e24fbc63913ed 0x5f23c1c78f0f06 0x2bba63dc17b01d2 0x9ec59a4c8784f6) (w 0x322634989e2966b 0x2992653c6390d59 0x19f44d44cb58c86 0x2ba64fd8ae89987)) (q (w 0x2bd2663c11715f1 0x16144c04cd18e36 0x22ee45d814299af 0x151a66ec131115d) (w 0x1bac3c44ce58262 0x2694671886c8f13 0x33a6127860899c7 0x33be1a886791965))) (q (q (w 0xac43048a450c0d 0x9243c642b18c72 0x1e3609a85428493 0x2cb2522c5870be9) (w 0x2cb62d082110262 0x34062d08cc50a8d 0x18221aec35d172d 0xae415a898d147a)) (q (w 0xebc67142b58c72 0xae61d086390762 0x25944fb861b1319 0x2596310896493ef) (w 0x26ca51ec2ef14c9 0x338e4e989ef138a 0x2632681ca310849 0x10aa684c2b10c3e)))) (q (q (q (w 0x4444364d0d8422 0x344e34189168223 0x182268ac68112e9 0x19fc4cb4d178c72) (w 0x346e47186231a33 0x321c68c4d1d86f6 0xdfc1bb88e311fe 0x1aec2d08d149a33)) (q (w 0x335c33f89970ca6 0xe84213877513de 0xfb431c86ab194e 0x1a0c48b8d1d125e) (w 0x335e4d2867d1352 0x238c4ea830b17d1 0x24bc1d0837f1a32 0x26042c6886c97d3))) (q (q (w 0x2fa442582110406 0x347449783ed19ae 0x329c355867d1352 0x1a0c48b8639134a) (w 0x238c1588b528c73 0x27d64fa8c628563 0x34525a9c3ed1985 0x2d4c1088be993ea)) (q (w 0xec41bf884b122e 0x3474497837511fe 0x2fa2653c6830c72 0x245c1bf884b16a6) (w 0x24bc1ba88ff0762 0x2fa634186391a3a 0xc8c19980f10ec5 0xdd447f83b1122e)))))) (q (q (q (q (q (w 0x80c4368ca71302 0x18e468e892f17d2 0x18e61bf884b0d06 0x1d4c4ea8c631a29) (w 0xdd442588ff0c72 0x34744978b5306fe 0x1a4468d8683122e 0x46433387288c73)) (q (w 0xac45bc89648ccf 0x2aa4436822d0226 0x1fe44ed866711fe 0x12cc3408975137a) (w 0x265c32986cd134a 0x26a436889810cfe 0xac642586390d8e 0x4c42a3847113ed))) (q (q (w 0x26f43fd87a11a26 0x168436689a50ca6 0x265c15886c71352 0x18e436889810cfe) (w 0x2eac47f42b19a2a 0x1dfc21383a10572 0x1aec43688010416 0x1a0c48b83ed19e2)) (q (w 0x265c32982b1125e 0x1a044ba85a10cfe 0x1b2c4c086bf1352 0x342447142b98c72) (w 0x265c15c837f06ee 0x1f8c35d42b98cfe 0x4c41f68cc513d2 0x194c68984b38b42)))) (q (q (q (w 0x1afc4d4867f132e 0xac449782b91096 0x345431c86cb1302 0x199e18588e28573) (w 0x18e42ed82b90dad 0x1be235fc67d0562 0x321c199834f01c6 0x2cc5cf82810646)) (q (w 0x1d9c34983b115ee 0x1fe44ed88010dea 0x199a394c3ed1912 0xad65cf8425056a) (w 0xe841db8111114d 0x1a0c48b872911fe 0x1b144d4867f132e 0xae44d286bf1302))) (q (q (w 0x253431c82b1125e 0x276c39488ff056a 0x322440087f90efe 0x1a0c4cb891707da) (w 0xac4497894d0cfe 0x260436289a90d26 0xae44d286390d7e 0x27a430a8ad88223)) (q (w 0x12cc2d08cc51a02 0x345a15ac13107da 0x263447f88e304ce 0xd4c30d872904f6) (w 0x4c44f188010ece 0x265c48b897507da 0x1a4c33f86830d02 0x24bc4a6867d1352))))) (q (q (q (q (w 0x212c15c89a50562 0x144c53141118222 0xae62b286588563 0x18e628985a10bbd) (w 0x10b2333c11302ed 0x2cf421646bf945a 0x21b64f487e29097 0x4c422588a793ce)) (q (w 0x95419848e387da 0x3224523842491ff 0x24be07a8b28922f 0x33924a6c3a10665) (w 0x3d460b49658b42 0x5460a88b6692eb 0x17d24c0c3e71819 0x15944a0498d8a4e))) (q (q (w 0x1baa4cbc5e10bca 0x2e224d2c127025e 0xc1c21249a98d26 0x84448f49f7876a) (w 0x1d162b78744923f 0x4c4024804719dd 0xa0c383873c945b 0xfbc1f3874c94c7)) (q (w 0x44608889a0967b 0x2dda4d0c11b14fd 0x158c0e44b538226 0x4e44f487dc96cf) (w 0x15ac28847dd8b46 0x2fa609d86e28a23 0x40636e870b0201 0x199a385c5130bbd)))) (q (q (q (w 0x84c2244667845a 0x1ac09781628893 0x13ec05b8486994f 0x1a82661c49501ba) (w 0x1b3c35746478c8e 0x33960c581e099af 0x1e5a323c3b50c8d 0xeb419c4cef810a)) (q (w 0x1a6c1fa4d0184a2 0x342632b86ba87eb 0x954191825104ed 0x9de05b806484a3) (w 0x344e34d838f0d71 0x2d268ac36302ed 0x88c42940b585da 0x39e09a80e685db))) (q (q (w 0x255268bc14b0f2d 0x192c1374955826a 0x101608884049a33 0x103215dc1110575) (w 0x44458b440d8222 0x1bb608886ec962f 0x2b6a1edc11107b5 0x4445904adb8222)) (q (w 0x2e2e0888b8a9643 0x2da25cac1111729 0x4440ac4b698222 0x2f360888bcc82b3) (w 0x2e121e3c111078d 0x4440094b858222 0xade08882b68027 0x6249cc1111271)))))))) (q (q (q (q (q (q (q (w 0x44400e40198222 0x304e0888c12803b 0x254a651c1111945 0x44455e49538222) (w 0x29460888a50957b 0x9321ccc1110731 0x38c09e41118222 0x4fc3cb40e38fbe)) (q (w 0x210c114882c827b 0x4c3e0424d9426 0x346e0a983569427 0x193268ec3e90e99) (w 0x73c35884d918ae 0x148428d8bea9a3f 0x7400c87a89a43 0x99c3054d238026))) (q (q (w 0x7400c8a129a4b 0x4c00e85fe9427 0x110420089529a4f 0x254c46a4d29888e) (w 0x235669483c5179a 0x7a220dc41b0575 0x66e0a280c50336 0x1d32694c6770661)) (q (w 0x215a695c3a3075a 0x34a43514d2d876e 0x34c610688049a5f 0xbb654582ed10c9) (w 0x352545c09502f9 0x4ac57a4d33817a 0x34de0c582ba9a6b 0xf6c0e781c9014e)))) (q (q (q (w 0x2b561338ad49a73 0x104e20b84130575 0x34ee14380c300c9 0x12521ccc1890731) (w 0x345c48d4d3d8996 0xeb412c83309a2f 0x2b041f48aee9a7f 0x64693465d8cba)) (q (w 0x100620082ba9583 0x2554693c2e70505 0x16c0f24d419532 0x28dc4a982a683cb) (w 0x4fc1cc4a3784ce 0x100620384008733 0xe62203c6570d6d 0x105c54143998036))) (q (q (w 0xb1e16383309a87 0x2c6e2098b1b0575 0x35160a3822302ed 0x1026a3c22f02ed) (w 0x223a020c60f08a2 0x19fc47d4d4983e6 0x2cca6a6cb891a97 0x5144a84d4f84c6)) (q (w 0x14943ea4d51827e 0x4c40b04d538a3e 0x355e2df87d49aab 0x20922e3c5c70fa9) (w 0x1fc5f74d5981ba 0xbc41e3894a97df 0x10f24a5c2a3054e 0x20c3cc4d5b8462))))) (q (q (q (q (w 0x23c04187969abb 0x3586268864e9abf 0x252e1338a8d1295 0xa7e1448315053d) (w 0x182c30482d71ac1 0x3586133834705af 0x1fa25f7c31b17dd 0x358e2cf850908ea)) (q (w 0x162a6b2c1f9143d 0xcfc305860908ba 0x190465a4d6784ce 0x35a609f87c0996b) (w 0x8a40ac82cf088d 0x35962d18d6482b3 0x5926b5c2eb0d6d 0x2cc603b830f1662))) (q (q (w 0x2cc26b6c3030855 0x16f43ea4b31841a 0x173c2e34d6f8b66 0x4f60a2813c8b8f) (w 0x125c24d84ef090d 0x35c632886188b9f 0x43c0828d5d02f5 0x351e1bf8d47045e)) (q (w 0x35ce13484650c15 0x35d60a2813f0f31 0xa4a6bbcb2702c1 0xa9c15182f185e2) (w 0x35ee27d84929af3 0xffa6bec451039d 0x2dd44d943ff85ce 0x14642f34b758a26)))) (q (q (q (w 0x16cc3ea4d7f841e 0x360e0fb81609b03 0x71a66ac5c119a9 0x1cfc62d4d85831a) (w 0x36265b688449b0f 0x11d623b8475182d 0x32fa6b8c46d1ae1 0x2fc06e4cbf8426)) (q (w 0xcd41d6825c9b17 0xc5415d4d8d8666 0x28bc65f4d8f8636 0x260a6c8c5190426) (w 0x24c451386cf0b42 0x1a3448c4d938d3a 0xc061808c1a9b2b 0x16262bc85890fa9))) (q (q (w 0x365e4c18b9b12cd 0x325a68ec3e31a39 0xc3c5de4d9987e2 0x366e34489ac977b) (w 0x16bc6cd4d9d8b42 0x2c661098b189b3f 0x5826d0cb6d108d 0x4ac6c14da38e26)) (q (w 0x36961ed86ae9b07 0x1212128c25304a1 0x1e44202405d80ba 0x1e465cd864c890b) (w 0x1d258ec20f1639 0x6244e14da7841e 0x94612883349387 0x182a6d4c65714c9)))))) (q (q (q (q (q (w 0x263a68cc6071a32 0x2144a84dab8c4e 0x1194136860a9b5b 0x2a344a982a49b5f) (w 0x124a088c111151b 0x643c94db189f2 0x36b26d9c01d0026 0x2ecc15d4dad8122)) (q (w 0x2ce65238b389b6b 0x36de1f68ac3084e 0x1ac26dcc20310c9 0x9d46b845818b02) (w 0x105620a841a9b77 0x34aa20dc4710b71 0x104c6da45b98dd2 0x1aaa6dac6b10c96))) (q (q (w 0x325a6dec6490b2a 0xc43054dbf95ae 0x1ae03581649b83 0x370e35584cb0fc9) (w 0x1c4a6e2c3031a55 0x16346d24dc7958a 0x148c05484da9b93 0x136e324845d0b2a)) (q (w 0x10b22cacd810bed 0x2cba6c0c213145e 0x2ce4583410f821e 0xfb46818332965f) (w 0xe42694b398646 0x134e1b788ba8073 0x263245dc37f1805 0xdfc4514d038472)))) (q (q (q (w 0x16ae29785aa9147 0x1e2244ac3731129 0xcac0734789889a 0xcae1b68a3681cf) (w 0x56251bc7431acd 0xd8446a41598496 0x35861ba8d6091ab 0x1e0a6b3c5a71991)) (q (w 0x540cd4783889a 0x32d63188cb48337 0x350223ac44d08e9 0x4741a04d41800a) (w 0x14c407343d987b2 0x28de1ba8a3681cf 0x66a5f7c21917dd 0x4141cc419b895e))) (q (q (w 0x35960958d648733 0x23026dac3db1b69 0x88c63848c180f2 0x373628f8ac09b97) (w 0x36626e7c67d10a1 0x27b456b8d998b5e 0x19f454889349ba3 0x1ab42ab84469ba7)) (q (w 0x37461f68dd08aaf 0x13126abc5b51aad 0x194c3c440a18142 0x2ee458d4dd58caa) (w 0x80c0b044138826 0x2a6e54d87129637 0x2092129c2530669 0x135c0be4bb983f6))))) (q (q (q (q (w 0x1656121859489af 0x16542c485bd18dd 0x260c36089671b2e 0x2cbe59784268b2b) (w 0x31be10582111055 0x306a6cbc51f0bf1 0x355c2fc4dd78cae 0x28b40b24dd9843a)) (q (w 0x376e4ea89d30e2e 0x25aa6eec7750ef2 0xc0c3a74ddf8cfa 0x27340e74de1860e) (w 0x15e42da85f6939b 0x342e28d8d0a9bc7 0x35a26f2c48308a9 0x250456f4d69828a))) (q (q (w 0x35de6bb833495bf 0xeb459e8dd70e99 0x271c0b04dd78746 0x375e6e28dd6938f) (w 0x150c36f85311ba9 0x379e31689669bab 0x2b3c68c803b18f1 0x147c2fa4c7988c2)) (q (w 0x37ae63c8de69bd3 0x24026f6c67f1b29 0x42c53a4def8cfe 0x37ce34188ea9be3) (w 0x17946fac9bb02c1 0x37e62d1812b1bef 0x337a6fdc68916c9 0xec5e34cdf8b26)))) (q (q (q (w 0x164c2308acf1a32 0x346601d853c978f 0x223c5cd8d570bed 0x24c44c186cf141e) (w 0x23946f58a869bfb 0x7d429388249bd7 0x1b3c2c28dfd0bfa 0x37fe0f689311306)) (q (w 0x28f226fc4df0bc9 0x371421544e589ca 0x333251ecb3d084e 0x46c0e74dc58b26) (w 0x16bc63f4e01814a 0x15f46104b839706 0xbce17982ba9843 0x2cba701c6831201))) (q (q (w 0xc1c59e4e0587e2 0x38261348b569c0f 0xece1d283b30e99 0x381e2138e070859) (w 0x382e1d483b90e99 0x19dc19384070b71 0x101e19c83350842 0xf6c21283e11765)) (q (w 0xa7c19783070576 0x1cdc1278d8d04ba 0x180414a86dd080e 0xaa4695429f9a9e) (w 0x1582197ca3d1c0e 0xc9419944078b6a 0x16e6293849a8843 0x1b7a36ec53117ed))))))) (q (q (q (q (q (q (w 0x259445787379b76 0x62c174864c947b 0xc6c18a82bb14a2 0x29460858b6085d3) (w 0xba44a880e1053d 0x380415182a7051e 0xccc19a83a1049e 0x230c2c2899f03da)) (q (w 0x42c4a8429f8cfe 0x21bc14f888e85d3 0x200433f8385104a 0x27543b38a7b0eea) (w 0x6846c18b1b0ebe 0x19c1918349000e 0x37b4098816102c6 0x2d8633f8930853f))) (q (q (w 0x1b40398077053e 0xa7e6f6813102c6 0x1c4c4ea81a116c1 0xa7e6f68131053e) (w 0x4c465e867f1305 0x150c1fb86dc9b1b 0x1c4e98ac5115e 0x2d8236ec1310692)) (q (w 0x35c436f4dbb9b1a 0x9d449385a112ca 0x274c4f783510342 0xa7c6dd871313aa) (w 0xa7e6f683230262 0xa7c6ddc6851359 0xce415e842c853f 0x19fc14f42bd875a)))) (q (q (q (w 0x126c22d8d56853f 0x259c41285270bea 0x363433f8585111e 0x58c0338d83053e) (w 0x4c40b0820d03da 0x6846dd429f9bda 0xa7c38989d51b1b 0xa7e33f8ded0262)) (q (w 0x4c44e989ef1479 0xa7c5b04a3d8b42 0x1d9c40086b8853f 0x79c0bf80e696c3) (w 0x166420680bd17ee 0x275436e888f06a2 0xb743a987591a6a 0xf4c5e6894d10de))) (q (q (w 0x230c4128bb107aa 0xa541a480070c22 0x4c40b081ed0646 0x58c036807300ee) (w 0x1aba073c67f0262 0x39c38a8a7b129a 0x39e36785850646 0x1c4c2d783f91589)) (q (w 0x259c6ff81611bfa 0x176c33f858501ce 0x79a073c41f0262 0x13cc27882fb1a6e) (w 0x18bc3c28750929b 0xce416e82bf0622 0x93c328863b0ce6 0x186430087530fa2))))) (q (q (q (q (w 0x18f43268a3d0542 0x14a42c084890906 0x2a4281894d0032 0x2dc20680d501ba) (w 0xc7c4a8828f17de 0xf542c98e0114a2 0x7e44378825111e 0x19c0f68205041e)) (q (w 0x4c4308816302c2 0x230c359841f052a 0x1c4a188c0e71306 0x39c4c18311147a) (w 0x37b414f867f1b76 0xfac0fb89f481cf 0x39e0738dee853f 0x259c63c8c31131d))) (q (q (w 0x1d9453d871b1182 0x363447283230ebe 0x250433943118262 0x1c2cf859b0cba) (w 0x151a2c0c7cf0692 0x18b42c085e5168a 0xc2c21689b70c7a 0x347413c874f0f0e)) (q (w 0x6841a883e307d2 0x1df43df8d0118c6 0x29ec4ea89d30fa6 0x1c4c38c871b0e3a) (w 0x260c1088cbd0e2a 0x267c47289310622 0x19fc19181310c22 0x942188c0e71bda)))) (q (q (q (w 0x16841f985430a62 0xd4413c8349000e 0x274c6318dbb0646 0x1c543898a7b13aa) (w 0x2592128c99f0262 0x1d4c4e989ef1baa 0x364c4c78255066a 0x32946518bc7135a)) (q (w 0x2094437888f07aa 0x7b410281f912ce 0x23046538b1d00e2 0x260c128816302c2) (w 0x230c47283871bd6 0xc8c07381310692 0x19fc188841f1bda 0x94633e890481cf))) (q (q (w 0x39e42680e71bdd 0x39a13cc0510a8d 0x7422940e78cfe 0x11a423384b50032) (w 0xe1e0788a748623 0x1136226844f0a81 0x2722227cdab12cd 0x23922c0c06d08e6)) (q (w 0x1243c4462f9bce 0x32c38287be8093 0x197653a886e8c77 0x1602035c12f00d5) (w 0x3c432e4581825e 0x1b72073c0e701f6 0x274c09888af04f2 0x39e073890084f3)))))) (q (q (q (q (q (w 0x39a32ec683121d 0x2b5c54b40e78cfe 0x16841f681a1198a 0x1c16344890a8dbb) (w 0x150c2a2859f0091 0x1d460988b468093 0x150a3c2cc2d02c9 0x1f3e2d487898a5e)) (q (w 0x1e32080c7df0201 0x39c426478d8a62 0x253610c8d388fa3 0x2bf42f2859d1811) (w 0x38c29885428b3b 0x19fc3e840e38202 0xc2c187880c8fa3 0x2d1605b80d6936f))) (q (q (w 0x24625a3c32319d5 0x5fc2034bc78f8e 0x37434d83971aa6 0x1cf44128707016e) (w 0xa0c17e830f060e 0x1ddc57b842505be 0x1d4c53d875713aa 0xa542c28611178e)) (q (w 0xfb41918043133e 0x2cac44789ad1232 0xebc5a387a71002 0x26b44a88919149a) (w 0x45c089817102de 0xa543e880f10212 0x1a345e5841f0706 0x1e9c4008b2a82df)))) (q (q (q (w 0x20c5028b47111e 0x23941858b3885bf 0x254443783af05be 0x45c08989ad1232) (w 0x5bc5e580f10212 0x3520b7c7d10d1a 0xe8445c40b98172 0x223c1fc86af05bf)) (q (w 0x33ec2fe83e51aae 0x24c448c823b0d9e 0x161434680f1135a 0x24045e5816f0fa2) (w 0xe5e1d7871082df 0x2464437888f0646 0x45c0898951028a 0x62203c1230212))) (q (q (w 0x2f2a388c4c709e6 0x5bc3e8868d080e 0x335c1fc82de880f 0x26b44988919111e) (w 0x42408b8951028a 0x101c5e5858501e2 0x24040b787d10d1a 0x114c40a416f9306)) (q (w 0xb7e009801d096a 0x23920b7c67f02dd 0x101e4268a351806 0xffa25ac57d0a69) (w 0x1f521ffc3510772 0x2c9c3e3473d8ac2 0x184c2a3475782c2 0x58245cc9d3115e))))) (q (q (q (q (w 0x4c410280fb0eaa 0x27a41994a058646 0x1c543898a7b13a6 0x4ac07d8af5149b) (w 0x18944b34af5909a 0x2936526816095ef 0x29325a3ca051231 0x1d925e3c12b01f6)) (q (w 0x300e09c8c6319a2 0x30264ea89d30fb9 0x30c6412807712cd 0x107615682af0839) (w 0x216a4e4c4711391 0x14ea63cc907075e 0xc4400e80130242 0x186c47c4ca78c92))) (q (q (w 0xf462e853499a3 0xfe46014c5d8d56 0x33ee4578da29807 0x1d5a30ec61d11b9) (w 0x103c6674d018262 0x34de1888814999f 0x2e269cc4530a69 0x8ec12140b980fa)) (q (w 0x19863308cce9b1b 0x17662f982290bb1 0x482667c51b0be5 0x2f944b34d9381d2) (w 0x16143f2898f0c4e 0x375629085f29b47 0x114a514ca2918c5 0xe408483170172)))) (q (q (q (w 0x337c29b803d179a 0x1f5425a86af1446 0x36342fe83e50a56 0xf646185850476) (w 0x235a05ccaf510dd 0x16146e14a238c3e 0xfac6e38d8295eb 0x371e31189609b07)) (q (w 0x188446f4deb8c5a 0x37f66f588d71bdb 0x37fe49186211255 0x58a205c3610815) (w 0x8144234e0781e2 0x15b42f34e0d90d2 0x10aa708c50b1c1f 0x21b454b42ff85fe))) (q (q (w 0x21b61fc813913ce 0x1ecc3d1c1ff0f45 0xfbc17f49e79812 0x36c16a802c85ff) (w 0x2a5e60487b287df 0x242a6aac2051aa9 0x1e340804e138262 0x385e04b849a9c2b)) (q (w 0x325c5c4839307f9 0x8dc1b184448727 0x2f4270cc401062e 0xd46704bd1828e) (w 0x387667888569c37 0x3472436c5af10d9 0x387e2168427060e 0x17fa707c50f1c1d)))))))))) (q (q (q (q (q (q (w 0x2eee10c8bed1776 0x347a2bac7ad0ae9 0x1c44a247ad8b26 0x27bc4e984de80e3) (w 0x251631989a689bf 0x15042a1804f0f05 0x1e0e0448792809f 0x17942f085671281)) (q (w 0x347e32986b497db 0x35b21fdc3fb0d75 0x1d2c70f83b307d2 0x14f43ec81789adb) (w 0x1fae23087ea8fb3 0x387a5f4c13517d1 0x1b0c60e43b38766 0x19a628e8668983b))) (q (q (w 0x34ae3a58d2b1c3d 0x32ea710ce0f1ad9 0x3d43754cbb8262 0x14746c54e2381fa) (w 0x1d063c387409b17 0x1ba23c3c4610929 0x1f444234b5f96be 0x11846f284969c4b)) (q (w 0x3796704809b0f8a 0x382626584c70c0d 0x3796567824b1bc9 0x389e42381431255) (w 0x13bc2438be50031 0x26c3f584b5092e 0x43429b47eb88c2 0x92e1258ace9c53)))) (q (q (q (w 0x584715c0f11a09 0x126c02c84909c5b 0x1b3c2c284ea9c5f 0x1ba45f48c609c63) (w 0x31861f18d1d0e92 0x151a6aec1091ab9 0x297223bc12f08ee 0x172c1d94a5d8a62)) (q (w 0x26321d9c2031636 0xc7c59d4e338466 0x172c5a486e89c6b 0xf1404a81108b97) (w 0x17f466b83e50a56 0x2d2631089988223 0x82c5824cd792ce 0x288c4af4e37875e))) (q (q (w 0x187446f4a2392c2 0x189431589888c3b 0x14da30eca230c3a 0x4641bb83410d52) (w 0xad46628c7e8c57 0x327a15ac5a10262 0xfb46ca4a23952e 0x84c4024a97935a)) (q (w 0x28c447f4cc58416 0x23fe10583af085a 0x38e647483ed119d 0x5f464c80330f25) (w 0x1a6c1f986b88067 0x1f0e04887c28f27 0x38ee47e8c671259 0x38f62b783bd1615))))) (q (q (q (q (w 0x1b8c3c785690201 0x19ac63347df8fbe 0x1bd44f787f30d6e 0xc8c1998b390ea6) (w 0x188c4ce4e3f8d26 0x37a62df8de89c83 0x390e25584af0a55 0x15e47218ca91b85)) (q (w 0x17dc11385f31b87 0xe6c0ca4e458af2 0x1abc2bc8bcb0ac2 0x65672285790bee) (w 0xe6e10681f7100d 0xe6c43f81f51025 0xe6e2d8819483eb 0x32a43f245b18d9e))) (q (q (w 0x391e3a189769c8b 0x1d0c4374e498b62 0x39363a1888e9c97 0x2402727c7431099) (w 0x16bc7278bc71be6 0x1abc1d08e4b1c9a 0x1b3c2bc84eb0692 0x392411d822903da)) (q (w 0x2f1c3a189ac978f 0x10cc3574bc78d12 0x2f1e3678579178e 0x391c2d8836512ed) (w 0x2e444743658b62 0x1a0c6f185991202 0xe845e384eb0bee 0x15e436783650d5e)))) (q (q (q (w 0x38645e640b982ba 0x17f4461884d1b86 0x1abc1e98bc70d06 0x2e605c85790d9e) (w 0xf6367803d1099 0x2e63678cdf0171 0xade46a8359056d 0x1abc35583d30f21)) (q (w 0x1f4436785850c3a 0xade36788d5056e 0xf3c13584010881 0x329a135cc0b06b2) (w 0x161466f86ab0486 0x1b3c05c82b704d6 0xade34188c284d7 0x1cc44b380771391))) (q (q (w 0x213471887d11332 0x1b3c6d140778d06 0x4ac6cf80770d06 0x21342ed841f141e) (w 0x9ac0f6823d104a 0x25da03bc683056e 0x1de34180770d1e 0xd842178a831799)) (q (w 0x161412182de847b 0x2e436787c91736 0x2e603b83630476 0x1dc341815d0079) (w 0xdec515403d8172 0x2c9203bc8cf1232 0xef450240b98afe 0x594012816084d7)))))) (q (q (q (w 0x1c5c4ac86eb004b 0xade3ba877913aa 0x23ca16fcd1d0bb9 0x7a1acc80f012e) (w 0x25c0488807027e 0x206409f878286cb 0x5dc64c8365110a 0xf140c8436582fa)) (q (w 0x38e70a80e28323 0x2f821e2c5650949 0xec45f044eb875e 0x16c65c584408af3) (w 0x29c22eec3231451 0x1c4c53d89d313fe 0x187607d8b1b0e2a 0x2fda398c6230f51))) (q (q (w 0xec421247838052 0x11c428987e88f23 0x201e33f88bc8f93 0x1c2246ac8b115f5) (w 0x75c1c14959897e 0x1b3466c41d782ee 0x27262c18b988707 0x1f8644d836f0fc1)) (w 0x201a44dc6210f51 0x151a514c8c30c42 0xa7188de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,11437553318590417354774),(5,1805979735667294212),(7,900821092691943571),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,1261025489527685125),(22,515044718053547161499015979150),(25,495235562099890609634571075656),(26,66800826099900788803485832),(28,108313439338637),(30,139103321989303),(32,76170776127303093832450181),(36,56826565865771390820551685318968942596),(39,56826647007791321735487001621160362056),(42,122060220211335),(43,828754151395762311),(46,963883583378350223),(53,10330568516987066195975),(56,10330361346456203501573),(58,10330361346455935025169),(59,1153027619693183016),(61,178283314408939000453610389508),(80,578524555094182224912445523076310490021892),(89,1711436586065338413),(90,9961593115210722435078),(92,140202430685341),(113,6936816843471500443858233213370372),(115,9335092931777203462169),(118,1914090322020401200),(119,968373436022988947),(128,1033125766064871882756),(135,66497856775238581711151237),(136,23386847556020356850055157143870897815214762492057),(158,9297875169613139968124),(161,1008912431551160473),(167,28317776298909169624835092882556359134184931999748),(168,100615985537171),(171,963870386419859607),(172,77379554359465331444195487),(183,9372085527155850346583),(199,232751467765222564116929134614),(200,9334921800491270922387),(202,1153060607929073883),(205,67103020661321796974485639),(206,981886983952621719),(208,11437553318590417379350),(209,314474552636983693281715281949),(220,7416307274094698725521),(221,19647332235249081641074710),(223,9187347829757370876052),(225,1035950524204638342),(233,93696436884977388666396697),(235,5030535291636561755090362555351188),(242,67102393472023290715431047),(250,864777999537676313),(286,626455997522892336470261244054),(288,37783433305411992103944221),(289,1153045214430617760),(290,11806488200064943783967),(291,2515281262251981717995589676318748),(292,126045163959114853190877234),(293,15369576611),(294,869283245211238424),(296,136901278285876),(297,11363433067675876753413),(302,10773348923201055662084),(303,38388006895667805359087654),(309,37782510923150869070585881),(311,810742502202318980),(312,1026915284316102788),(313,1026919682631049348),(315,59847953106111429574983815),(316,8376949633909195151582347344945156),(321,10847144907794660253702),(329,1035927981531652230),(331,12987079838376688615455),(333,38387896242242555669512224),(335,26296534923593984560586777),(341,1806001728584532012),(344,1855536379099422752),(345,9298023808193663434908),(346,38387195238940657437827097),(347,8296300305348318085153005750108166),(348,21104030009139818081447655068085469228),(349,102266259734690),(350,96725429056282854917668884),(353,940931148534558564588571697184),(355,11363685274753373192237),(360,66497856833789775383339156),(363,138553834578084),(367,8194355942810861777645007886712854),(370,1720444882952527919),(372,1116979029250982020),(374,725163659088871452),(376,1035927981732978822),(377,860289795288826018),(383,11806488200064071442464),(384,314470018906806646047871598609),(392,125908712800453),(405,8449478080004202184840),(407,122113314269300151913193504),(421,13422616643),(422,11437445232199360462895),(428,6641516992599805034512),(430,100617461989529),(431,101167217844357),(434,55616491349508640773226512),(437,100617462030469),(449,139104932602009),(451,16979828757),(457,7748667836847118829219899267989534),(458,1270082716897075218),(459,19647073949304102261596182),(460,67103500276667713489936531),(461,1153060607929049303),(473,435607954788752551008007783661828038639622),(482,1010196854899879905402200621122),(483,1139514621721690274),(491,9445872501801958703285),(492,139100570427549),(493,1139514621251829917),(494,9298023808193998979227),(495,1445725306757038142),(498,1712333),(503,515044718533180521813973803150),(506,1720444882952609823),(509,14093884489946221633567),(511,3456787025698743914287273994032821927711842326),(512,869299743725289634),(514,1148524020670759074),(515,74960817199948338737512472),(517,77380661164111953510400169),(518,869299742987010207),(521,4503148070054836992469201363058833),(522,1148522919883980959),(524,9408668240539762811030),(525,314467903397401870129397424169),(526,1144019320927789214),(528,1387141674538803220),(532,96718751334932020552007711),(548,11806353092076256960529),(549,14093884498192558989367),(550,188022797295683),(551,16644866248),(552,16913375373),(553,887298196832829572),(554,896305396087570564),(556,1459221259950268420),(559,112713431916677),(565,1026932878649892996),(570,262474421489161483201370275844),(571,12618036868861837647879),(572,12027736546106405347334),(578,9408979014204631015586),(579,1035945575865442438),(592,38387453493361538668937248),(593,1396198901773951026),(594,15053020595190753755202),(596,923326993851793540),(598,932334193106534532),(600,986377388634980484),(601,38387453493357689371549721),(602,16980336836),(610,128452353245149422426816524),(614,554659404659050867546205044872),(617,905329640121639065),(619,547232368923240973745765163144),(621,9335083938325132976273),(623,1022644862607760090003017424928),(624,1585381974309847072),(626,2251609936497299083896645445173292),(627,1860056470931497033),(629,4685909879623765975069),(630,128452427041132916653998094),(648,12987070831176427241489),(683,633901773084839464094680940704),(684,124826092304153396034289690),(698,307041169708493860410606764060),(700,4686035998006323879967),(704,3468379739159299039239),(708,1139547060267884750),(709,138554371571901),(714,9408979024647776108616),(718,65803925514002631188525785215066701853),(725,1540281106178498585),(728,633883637795502612615481524381),(732,1013420430231478408),(737,9408956492909435797708),(738,1117015317564457119),(739,1148554259388268703),(741,8215069157966257656968425051930630),(743,8486466154740724072582),(745,1144037465621446814),(746,9371954918371362455710),(747,1117003217700716560),(748,42540448154296152099453737660669501601),(750,26296424243129542303227924),(767,756685010740740136),(769,1679508),(779,125908041670854),(782,255041944922882352690147565590),(789,1157564209166721177),(791,16644636840),(793,210015244607582),(794,869295344739147911),(796,12987079838376689066057),(797,106690655276233193636855816),(802,37783433323428041827393568),(803,14020088513049668362285),(806,130307430383788),(807,138554371571884),(812,314470321470415540720478142508),(814,136904230830134),(816,9445881507353221144751),(817,139654017630414),(818,16040902799),(819,869295893689606294),(820,1040445326866129032),(822,12987007780782785044512),(824,7121204408760111628421),(829,38385793119740276307787798),(843,1711436584052072507),(858,1720444884026613847),(863,29319919527907518755242016),(878,38386973832963681350492182),(879,115465033918161135642271766),(880,1769950938648330244),(881,1787965337157812228),(882,15302197321),(883,126033542186047456325828627),(884,1823994134176776196),(885,1842008532686258180),(886,9298280535363058737288),(887,15385147558008749203476),(888,15906668685),(889,11806353092076257116189),(890,3547445),(891,138554371711148),(892,51177306242105847302383458256748167174),(893,3318029),(894,3350797),(895,8228180212511533465736),(896,3318031),(897,3481873),(898,140201154904118),(899,1769972931565568044),(900,262472305979671133941301526556),(901,1585320401457348681),(902,3252501),(904,1076480171736342663),(907,3449113),(909,3514649),(910,3547417),(911,3219739),(913,3318043),(914,3350811),(915,3416349),(916,38388006922689953550229557),(917,3514653),(918,3547421),(919,1441187618913255441),(920,1035908187637710889),(921,3547423),(923,7748727289401961281181636551303190),(924,11806488200064943775769),(925,14093884489946423287870),(926,9150584980637319004314),(927,3252519),(928,2679079),(929,139104932864184),(930,12987070831177568067609),(931,14794766178158820032578),(932,1783483730447679532),(933,14942340130748496445506),(934,1819512527466643500),(935,1842030525603495980),(936,819741999438700567),(938,1265544484197122068),(939,18135916674775919785852948),(941,1711436585126035539),(942,109960827248721),(944,3449143),(945,15100780692),(947,3547447),(948,10810269458237556883522),(953,1026900988382969956),(959,3547457),(960,3252549),(961,2068969201561778894193766430818310),(962,29319919473846178935914504),(963,1031438677367636104),(964,1540282755714834454),(965,3449161),(966,1540282755446136851),(967,14610298737421724516418),(968,11806479192865823432752),(969,1720444882952609847),(970,864771401797632064),(971,1134987379439861884),(972,1143994578694602878),(973,963850593599782998),(974,15237582613719651172374),(976,3449175),(977,12986944727638753157151),(978,3514711),(980,1035908187637710950),(981,7416460411875863240837),(982,9335079425376905306260),(984,981897982155882520),(989,3514721),(990,8264857501485405077600),(992,810728206269186100),(993,905324690440110213),(994,125907571515539),(995,1387141674270367764),(996,31133418946813199529541654),(997,1134992872366907445),(998,125908041670792),(999,1540300897656692758),(1000,1139537711398584407),(1001,3481969),(1002,136354073264332),(1003,4686035981513649479733),(1004,544749234625507592137553805444),(1005,1116993323170717828),(1006,103374594995273491332653087),(1007,20771337599837721755763337266649415684),(1008,106113812078644),(1009,1724912745834758166),(1010,1153060608130384076),(1012,29319919505397767626555414),(1013,76473044624341177596190873),(1018,139103590326445),(1019,115465033918161135172050969),(1027,16711442534),(1028,4686022490505305563183),(1029,756688860038086696),(1034,16980385988),(1035,8486403092793753395252),(1047,1031423831812808851),(1048,983027757818548728225922727940),(1053,9371954918370355814558),(1054,1035926878865449012),(1061,19647258394216945212882952),(1066,136901345706137),(1078,69824827285535),(1082,11474446838077608960055),(1083,689133764974657566),(1088,905324692319305875),(1089,703187724824897537175839735820),(1098,905323042246492313),(1100,563000535318634528),(1101,1035908187637710921),(1102,9150490364358582894632),(1103,140754468380829),(1104,1144014365272825887),(1105,9187383865151929393302),(1106,11437373174605322559519),(1107,115759333124481663594061846),(1108,14093884498193163231319),(1109,125908108812484),(1111,15237433991081509568534),(1112,810733703222796349),(1113,9445746396615218036881),(1114,140754468765916),(1115,140754199945369),(1116,15237474527328594223126),(1117,9187383869000824160409),(1119,11806208971390018904093),(1120,84628017435285879810891796),(1122,139654017458353),(1123,19647258416744840498020384),(1124,1026940575633997924),(1130,114854594393887676283191361),(1137,38388006882169101775986713),(1144,12986944727637813633049),(1151,250093206785087918140614320157),(1156,1031424932129874068),(1163,38388006922689403593130032),(1167,96718677692073663508422681),(1168,103366442524805),(1175,28317776302989068642130713966038496449290116964356),(1180,869296994543485073),(1182,14647012062339038109700),(1183,103374594981762691779313686),(1184,15053020599039849799746),(1185,139654017433777),(1186,210023767433310),(1188,38388006895683750760792096),(1189,9335083926778918805640),(1190,626464157218677831915835392145),(1192,136349240836228),(1193,869296994543542434),(1194,1396163717401862163),(1196,269902968640626434001976442908),(1202,103367843486942513972305945),(1210,17614096554156082120614521895129235460),(1216,1720444884026400827),(1222,8302034753246343725201),(1227,1010265462141159845005571407904),(1232,125908846616709),(1233,208924121587772),(1234,15089828501747556081668),(1236,1720444885033345118),(1240,11806208974138932191261),(1241,12618036868861838114889),(1242,12618036870511105556559),(1243,92368640942129),(1244,240188175867022762855245283336),(1245,2892057),(1246,14093884498193632993367),(1247,1720444885033271358),(1248,14093884498192558907423),(1249,52292129844540398049067155),(1250,1720444882952806462),(1251,28412966809682178847457300),(1252,1153045213423935648),(1253,3579060201952221798408),(1254,544753163818933820264635596944),(1255,2576128490155799620174094440783916),(1256,2576128491667288936085707345477676),(1257,3383639),(1258,3383607),(1259,18740379584583234373206036),(1260,14093884498192760234015),(1261,3416445),(1262,3121505),(1263,37783433354953239219109968),(1264,37783433354953239218593817),(1265,1720444884832018494),(1266,13023973324872827199510),(1267,3579082729298489434143),(1268,1540282755446104086),(1269,1396149973036736534),(1270,11437373172956055117855),(1271,3383679),(1272,3137917),(1273,38388006873161902521286687),(1274,215421214167891416914290016281),(1275,1441220604597878829),(1276,13490094213),(1277,13490364549),(1278,11363464594523139842073),(1279,11363568183911840456729),(1280,101715093749800),(1281,1157562001754161216),(1282,29319661129369800717606937),(1283,7121271962204766388360),(1284,7121204408210355830920),(1285,1148557007965921468),(1286,14765432985),(1287,1116981224716894238),(1288,3121473),(1289,981897982156111924),(1290,1157562001888608320),(1291,1153058404072685608),(1292,140754200043689),(1293,455608181404255965171851526174),(1294,1148557007965921461),(1295,29319919527919614859411478),(1296,3137889),(1297,3579060207452061884447),(1298,101715093651496),(1299,141295700901952),(1300,1335369),(1301,140749837877302),(1302,103374594950219900188172295),(1303,1445708813008764960),(1304,2629941),(1305,15827743316089871400992),(1306,101709120864280),(1307,9187509996730573037737),(1308,77380661164109754017243289),(1309,15101173961),(1310,124830113842983000930181145),(1311,999917328266346631),(1312,14093884496543291547703),(1313,140754199945385),(1314,1013431975908999325),(1315,3137857),(1316,140204712927420),(1317,160950945671151468505186172948),(1318,232759023736076107084845989908),(1319,84122639171612),(1320,8117414157133750182035),(1321,120960038019220),(1322,10330568530181138620424),(1323,139654687866966),(1324,16711139414),(1325,756688860037414952),(1326,1540282755445891091),(1327,1134991228737126452),(1328,905331839077220404),(1329,262474118076930293647676858374),(1330,262470492037476332793191841836),(1331,103366442524819),(1332,896315842521899142),(1333,140754468700221),(1334,3137879),(1335,7674552683927042113669),(1336,12617996332616364138518),(1337,2576175533993503016825790451154975),(1338,16979828884),(1339,29319919473864323361013792),(1340,112713432350856),(1341,3416373),(1342,101716168220726),(1343,125908846542981),(1344,120959433678995),(1346,38388006850631808615448607),(1347,16644866089),(1348,725165861937872960),(1349,6789163015433339699345),(1350,7121280983148990349448),(1351,8301741982433502462088),(1352,136904298733721),(1353,9445881507353287975065),(1354,1445725307562418238),(1355,1144050660296630335),(1356,1396163716931960851),(1357,1265541735216627734),(1358,1391642524783001622),(1359,3121461),(1360,37783433305389451108917273),(1361,1391681012522254396),(1362,30527775292244086355132436),(1363,8191075032088595030158),(1364,14020097521897922011165),(1365,112713432014996),(1366,1445688469291941908),(1367,1855516035382657044),(1368,1441187618913329184),(1369,106389051217826614903808017),(1370,114362699776009),(1371,7416419867933875028113),(1372,38388007008281438160666684),(1373,3121463),(1374,1013429776953188487),(1375,1121498015665127448),(1376,981897982156013608),(1377,38385793119740276106379296),(1378,15237433991081979469849),(1379,7416419867934143488133),(1380,1724931989905834064),(1381,5152286701149998147341654684778638),(1382,14765662413),(1383,15369576612),(1384,1400688211777126460),(1385,6789217058628868120709),(1386,1031427681043259561),(1387,3137847),(1388,38387896201690914952200230),(1389,138553834700996),(1390,9298226478423836270728),(1391,1062275868051603612512635338784),(1392,1878069772278267964),(1393,1589839396126556220),(1394,37783433305410893599178784),(1395,1387141674270367780),(1396,8412620622303874842777),(1397,1139532766213562525),(1398,11806488200064608370720),(1399,1396149973036736550),(1400,38387896215219308503482400),(1401,38388006895682650443800607),(1402,1153060608130425041),(1403,136352864460841),(1404,8301904129062719357064),(1405,1711437685778513980),(1406,1585320401457225760),(1407,37782916796576829731733536),(1408,1026920778988101686),(1409,38388006873149807557795872),(1410,19647332235247982129479712),(1411,19647332235247982129446932),(1412,1585320401322975264),(1413,37783433305411993916112928),(1414,1544788004811014176),(1415,19949194611137382822494212),(1416,37783433354935644885319712),(1417,13154590867),(1418,1139547609687924917),(1419,77378373727307818400473245),(1420,1585320401457127441),(1421,10330469431197724491796),(1422,10330613552982870114321),(1423,66497856896837421320347788),(1424,869298644079460514),(1425,1144031963700273247),(1427,2531609),(1428,3456759802610970293228846808983953707041439748),(1429,14094852773211485429791),(1430,38386973832963681350451225),(1431,314465182133603519358027694100),(1432,2693517402823911981073),(1433,139103590260900),(1434,93695551328666361425813529),(1435,864776896871931929),(1436,38385793119740276307787796),(1437,58337681405931764137058449),(1438,14905541226988472623148),(1439,19647258394216945212899348),(1440,19647332181193240051105812),(1441,12986944728737324982289),(1442,62870046294216368882516103),(1443,614073269189401278433554833433),(1444,16644882505),(1445,10330505473189352775685),(1446,1396146124611698710),(1447,1212509),(1448,761877),(1449,7416419872882147172505),(1450,1396161517908705302),(1451,15369273477),(1452,138551887888425),(1453,1540278906014556182),(1454,19647258394216945212899336),(1455,8215069155850157857294708054753286),(1456,1400689311288639550),(1457,15790975927630359339028),(1458,9371909852130196578344),(1459,6936696433977169444957),(1460,77378373745326614956466321),(1461,66499000599473590939918484),(1462,140754199847065),(1463,465523892125557326400555437718122614956036),(1464,1711436586065633372),(1465,1711436586065240109),(1466,31133418946815949248544841),(1467,7416419872882147139732),(1468,9187383865151929393300),(1469,11806208974137992675345),(1470,19647332212727234408218646),(1471,936859236566245509),(1472,11806479192864883712025),(1473,115465033918148489311936534),(1474,633883637795502616463772221585),(1475,130307430523052),(1476,1720444884832018526),(1477,869298643609600157),(1478,136900472651816),(1479,136904298733752),(1480,828761847977156741),(1481,14093884498192089145375),(1482,633883637574137181230851162269),(1483,101167217803417),(1486,1153045213624926303),(1487,1711436586065633340),(1488,9372081014208897974367),(1489,828750302635278469),(1490,9933234309),(1491,101165808427141),(1492,120956212289669),(1493,103366442524825),(1494,34564005145020738812721936535580115076),(1495,140754468741308),(1496,139103321989308),(1497,855787295844065437),(1498,13154820249),(1499,1067447680156934276),(1500,1116971876787429407),(1501,4219238902654275056262650025615400),(1502,314467903286622320447688278033),(1503,963870386419851397),(1504,314467903028367902315437621279),(1505,314474552120375782775898505247),(1506,77378373727311667563593878),(1508,16710942774),(1509,16980385940),(1510,1139516821281816738),(1511,16644882473),(1512,7121271975399778410649),(1513,1720444885033402430),(1514,14093884498192089227295),(1515,9298194926832661831741),(1516,9298059818841827450941),(1517,14765432989),(1518,16980025501),(1519,14093884489946423025695),(1520,4685909879624235917343),(1521,7674777890300112208007),(1522,16980222153),(1523,981897982156210240),(1524,14647106643980540108804),(1525,1144034165945630846),(1526,1010265461440143036156815343645),(1527,6383334645262242160775),(1528,869283249304879120),(1529,11437553313092724842521),(1530,999917328266420359),(1531,252559716987521837668862312452),(1532,1711437685778587708),(1533,208915598762076),(1534,114362699284613),(1535,614081131044552415654418989201),(1536,1148557009039663292),(1537,38386604753960420403027993),(1538,108312969494662),(1539,1139516820879220884),(1540,15237447501881062907935),(1542,1720444884026376251),(1543,1724914395572043808),(1544,16711139430),(1545,65894390187793823386845316),(1546,1445725307562344510),(1547,262470492037476332790507159556),(1548,38387896201692564689485856),(1549,38387453479834795660148768),(1550,9408979019154379514015),(1551,106115154485405),(1552,139104865722574),(1553,11474446839726003904543),(1554,125357748551812),(1555,38388006895683750760775712),(1556,11474018942780788867080),(1557,12987070831177568362525),(1558,1265564827913945120),(1559,29319919473846178935898120),(1560,1117002668414541833),(1561,37176867309135595300978710),(1562,126459138850857),(1563,125357210992681),(1564,1715907196182986784),(1565,936859236700397703),(1566,936859236700397701),(1567,8265069197059324772488),(1568,114362699792517),(1569,13154820243),(1570,19647073926779507122102294),(1571,38387896273767753061204000),(1572,38387896242242555669610528),(1573,1720444885033402462),(1574,15301525545),(1575,62870636662092569238446220),(1576,53198639737299335484866695),(1577,1035945568818085929),(1578,7895918079571503816727),(1579,8744747577974843482260),(1580,11806479192864883843104),(1581,119687567288493311217205314),(1582,1153060608130384072),(1583,120959769190533),(1584,28317776302992558027903688022702974432708674076676),(1585,11437373172956055117849),(1586,1117012568382750917),(1587,14020088513050138124341),(1588,6198795139233184546856),(1589,12986944728737324933137),(1590,828750302635163781),(1591,702645111263600673),(1592,9445746389468392456351),(1593,828750302635278483),(1594,7416419879479216906373),(1595,6198822165229935296552),(1596,7084369465202650300469),(1597,828750302635253896),(1598,14056855885013754445856),(1599,1540298698834763798),(1600,1724948484660625468),(1601,38388006895683748747452445),(1602,37782510954696409440813088),(1603,11437445230550093045801),(1604,1720444885033345086),(1605,7342560826347343609896),(1606,115457101809195093984813111),(1607,255044968012293734397047472150),(1608,455612715245118015638596624424),(1609,6789122482486937452679),(1610,828749752879423623),(1611,1720444883556876350),(1612,828750302635262087),(1613,37178048044889095121666070),(1614,309514329740872988338164072470),(1615,12986944724889504325663),(1616,12618036868861838041110),(1617,77378373727300121617735825),(1618,140204712665245),(1620,15369732297),(1621,29319919527921814218211350),(1622,4612122917624860639254),(1623,4612122909927339950112),(1624,114859759342597481028755488),(1625,12617964804669589348377),(1626,37782953658532082238308398),(1627,314474552489265612859512143894),(1628,12986944727638283100185),(1629,84628017354219986402648089),(1630,10330613566177009647636),(1631,1441205211435089937),(1632,123708817047700),(1633,38219645829515324900525405569062936712),(1634,702640713217089569),(1635,8301904129062719258757),(1636,1585320401456848913),(1637,29319845718422569682706454),(1638,120959769223301),(1639,9445746397716005118153),(1640,125356406005812),(1641,7121271962204766388372),(1642,9445881507354093281437),(1643,16644882632),(1645,7416419872881677353108),(1646,15237433991081509568537),(1647,140754468479133),(1648,15369576596),(1649,124826276812127629019258942),(1650,57430876234641815261855886),(1651,10330505461644010897425),(1652,15839567909),(1653,1950091627557437460),(1654,1585320401456799761),(1655,76169742915970285777748092),(1656,16979828889),(1657,16980385925),(1658,12986944728738600050713),(1659,1040442027995627655),(1660,14765236377),(1661,232759023551541112353339916308),(1662,139104932602013),(1663,11806208975238779346969),(1664,26296350433634148407255060),(1665,8302034753246343667857),(1666,125908846977172),(1667,55616823440448165952684167),(1668,1720444882952634415),(1669,8302025738900263403679),(1670,11806353092076257017881),(1671,1153061706366836926),(1672,936859236700594329),(1673,1720444882952626235),(1674,7121267459154894831764),(1675,76167972019532010070442038),(1676,120959433744517),(1677,7010591510957521100935),(1678,14905446628856175190060),(1679,1720444883556851799),(1680,9371959419221405409406),(1681,1035947774888738918),(1682,125907236200617),(1683,10847144917140509089798),(1684,1387176309222187044),(1685,435579043755355389315240166094248790573088),(1686,6198808639032118452264),(1687,114859316620739711664037924),(1688,5756032705080064180249),(1689,53199193144132843315757192),(1690,10330568523584068886553),(1691,1139536614907396302),(1692,990880988262350980),(1693,59848285192545700758487175),(1694,8744680039376146169992),(1695,11363649248705133297709),(1696,93702598165064096694992915),(1697,6789226074075533926550),(1698,8301863596116719902868),(1699,628948803891040218143136071806),(1700,1116979575516307485),(1701,136901278089268),(1702,115461603062463553644249140),(1703,139103590260905),(1704,1116980129031184516),(1705,1117016417277452433),(1706,84628386433217747979804692),(1707,1117016417612955807),(1708,74961075454363176883257360),(1709,58337681405931764137042065),(1710,76773025234158532221239422),(1711,9297920205609078169724),(1712,9298280535363058737300),(1713,3800466176182080241686),(1714,3579082729299630088217),(1715,1585336894332592145),(1716,6641544022998964535348),(1717,14093884496541143916583),(1718,53171269989667405922270528087676682269),(1719,1148554259522642124),(1720,127004733988935),(1721,125907571646597),(1722,9371662145907978174590),(1723,16020111946448387969302548),(1724,69520023849408354581545094),(1725,7674777890300112265352),(1726,76171071383307859187179668),(1727,1585320401322582033),(1728,29319919473864323226796049),(1729,28412966787176825497002004),(1730,66499000473372251483439244),(1731,89162190343223924555874370),(1732,9445854487402173464600),(1733,62569327548896197049720968),(1734,9445746396615620960409),(1735,837766848812695697),(1736,436900845264027665),(1737,6641530511650326749316),(1738,16644890678),(1739,77379554490089513927573649),(1740,14093884486097461321759),(1741,16644497534),(1742,1116993319412162647),(1744,9445854488501685108760),(1746,9445872497402972487837),(1747,10330613552982870097937),(1748,2576140874392338483305826174320684),(1749,16644866121),(1750,1117003218775326857),(1751,125907571744901),(1752,8818480529768602697864),(1753,981897982156275784),(1754,626466878998967003451604852893),(1755,38386863053417298511839264),(1756,8264843959344669401113),(1757,16644890750),(1758,1153060608197370013),(1759,1400689310013571134),(1760,125907235840133),(1762,139101711081605),(1763,126457259556905),(1764,9445872500151751557277),(1765,9445746389468392448153),(1766,68010121075103512023670824),(1767,136899399237656),(1768,38387195193892565865111583),(1769,1121520012542066752),(1770,9445746397716005101769),(1771,1000293939048493144324409040928),(1772,633900261816956547207403921565),(1773,1042470337879146586326182313991),(1774,97019507005258390101475335),(1775,136902620463176),(1776,1842030526073356337),(1778,1040457421494231193),(1779,16644636713),(1780,8302025738897511932049),(1781,15436677161),(1782,126455112081448),(1783,15503622196),(1784,16979828883),(1785,136901277696052),(1786,1589788262325731348),(1787,29319919473846178935914516),(1788,29319661219429147404869652),(1789,7896030714644983963688),(1790,15436677288),(1791,126457260539968),(1792,8117414157133615865989),(1793,12282396724),(1794,314465182133594508309072961556),(1795,1261089810957910024),(1796,15369642189),(1797,14905446626656480772125),(1798,8486204919017993150497),(1799,1585320400316006429),(1800,12986944719391476154397),(1801,7379517332449589927959),(1803,936859236566245521),(1805,567043338818988720324638523528),(1806,1139503074969452572),(1807,122113314174702019414515744),(1808,479170743894688358749754958936048268476445),(1809,15089733919008555704326),(1810,9334863232799689334808),(1811,69521499584430647556964376),(1812,14765432979),(1813,125908846977045),(1814,84633256972712222291861526),(1815,114362699776135),(1816,139103321989301),(1817,8302034753246343700625),(1818,58337681405931763667296401),(1819,29318849481636657039179805),(1820,9371765736939972976680),(1821,114855037223830736656498795),(1822,37783433305411991298637853),(1823,314474551308705532734266056724),(1824,139653412798505),(1825,120410550632592),(1826,1153060607593382089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712964,get4 s2712964 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712964 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2542541c3f31819 0x2c9600b80110036 0x92c3b9861b100d 0x5c5928a29115a) (w 0x2862008c01b0022 0x161c29e40178da2 0x201e33f889a8ee7 0x10b244dc5770bed)) (q (w 0x1d2456c30f041a 0x161c5ed4075841a 0x11e02381629453 0x2c9670f83b51a39) (w 0x2e6619183b10375 0x14d25cdc0bd1715 0x19fc3984bc78b0e 0x49c03d473192a2))) (q (q (w 0xeec12c8d289817 0x4469c4c0d96e6 0x125c04c852c994f 0x11542298cd98922) (w 0x12a425684b11b66 0x34a639885ff0022 0x161c090809b092d 0x115422985391a52)) (q (w 0x1cc42ff832d1b66 0x12c425484ad194e 0x17b429a47318022 0x114c521849119b2) (w 0x12b42588db308aa 0x1cc43e080110952 0x19fc3d4445592a2 0x11542ff86230faa)))) (q (q (q (w 0x4425484ad0962 0x232469285fe88ab 0x114c25886270c5a 0x115400884a9095a) (w 0x183416782d08953 0x201c22a42d198ae 0x66a403c9510e63 0xeca0cdc5bf0446)) (q (w 0x6521d9c77f0e3a 0x22ac56d48c98d82 0x312a653c4911157 0x34243a64cd98caa) (w 0x45c29c4d09967a 0x41c08a879a9a53 0x20c047879a9a73 0x368e3628cd49b3f))) (q (q (w 0x2af400e80130e61 0x90c2fe85b30a42 0x2d12398c6c50bee 0x28445584b458102) (w 0x370e1db82030d4a 0x118429a86f70c0d 0x2dee1098b7a8def 0x34be53d89db1a5d)) (q (w 0x1e366a08d870f19 0x2672315c62b1485 0x378e33f8d878c36 0x24141338e159326) (w 0x15ac2f34e19935a 0x1e603c87849c8f 0x23a44d6867f1c81 0x2b6a70cce190f0b))))) (q (q (q (q (w 0x9ec5a64e4988c2 0x346601f8d18969b 0x392e06f84f501a9 0x2c9c0b24e4d8462) (w 0x2c12593c13115ce 0x1a0c48e4e4f8762 0x394e18587909ca3 0x21cc4ea84a31a8d)) (q (w 0x393c57381f10ea6 0x247419183b11142 0x5ec6ae81768947 0xc40be4d479aea) (w 0x35761118d47022e 0x1d0c4d786830945 0x374c6ae889306fe 0x393a251c37f049e))) (q (q (w 0x1a0c48e88a10646 0x261c44981ff1abb 0x4e41cb88729ba7 0x24741918a5919e2) (w 0x168c3e443979126 0x26bc34183968f93 0xe5e251824f1ba6 0x44c19b83bd10e5)) (q (w 0x12bc61f4dd381e2 0x1f240cb806112d6 0x31ec0fe81130f32 0x10ec1cf882902fa) (w 0x2a3418f84370862 0x48c4498987054a 0x1f243e2896a832f 0x31ec15681ed04e6)))) (q (q (q (w 0x65c02f87990526 0x2db43408a59177e 0xdfc33f899d0246 0x65e4c388930d06) (w 0x374c2b78a330eb1 0x2db43408a271646 0x8dc4148519135a 0x5ec0bc887303da)) (q (w 0x247419181970cce 0xdfc196824f0d06 0xe5c49a84a3130e 0x323a0cbc9ad0f0a) (w 0x2c8c0fe85150272 0x20a44b5891d14b2 0x25404d86830d02 0x19fc4ce8893032e))) (q (q (w 0x26b43c284a3130e 0x11c42b189b8832f 0x296428a853708ae 0x25ac0848b1303da) (w 0x26c3cc8d471052 0x19c0418031012a 0xe5e1bf867f133a 0x5e429c803f1ae9)) (q (w 0x29ec3bb872e8a2b 0x20a466283af0672 0x21cc5038935192a 0x45c3cc81131aea) (w 0x93c28a80f10212 0x128c4c3839706fe 0x65e3c289ad032e 0x31821cbc0f11aed)))))) (q (q (q (q (q (w 0x32c40b0802501ea 0x1ddc3af87150fe6 0x2b9c69783e90dea 0x29d44d783b11c9e) (w 0xc8c1278957134e 0x128e29b85630262 0x338428ac61b1325 0x128c439861d12d6)) (q (w 0xdec49a83970262 0x247419181310d22 0x93c3418a591822 0x4c46bb44a390a2) (w 0x93c191868112f6 0x14143f4472f90a2 0xdec65145058b3e 0x83c49a88731052))) (q (q (w 0x26e64658211040a 0x90c2da8acd17d5 0x261c0f685f70bfa 0xc7c0ac4a339372) (w 0x80449a882906f6 0x28cc2c388730406 0x214425189b9130e 0x254c2188bb282b3)) (q (w 0x56449a88cb086e 0x10341318e148947 0x86c1bd88cb087a 0x9451689749373) (w 0x4c4593859f02c2 0x17942b2868112f6 0x269c2898b09195e 0x1d4c4e989d512ae)))) (q (q (q (w 0x2b9c3ac87bb0e36 0x19c13a8a8c92eb 0x29640988b2706a2 0xc8c573875313aa) (w 0xf0c7288a3386f6 0x93c25189b90742 0x264a251c93510a2 0x1fcc37b86a50c7e)) (q (w 0xccc4b582af0dea 0x3ec19189751466 0x21cc728856f077a 0x1b34428824f0946) (w 0x56449a86d1130e 0x2f45c58e34855f 0xdc13080d5081a 0x270a251c31f0062))) (q (q (w 0x1bde5f787990216 0x79c27e867f0cc5 0xbec03f87990312 0x27541a88275151a) (w 0x2f44bd87530262 0xf0c5c5868115ce 0x1bdc2068e350742 0xc7c72883230946)) (q (w 0x81410788731052 0x1b444c382af03da 0x232c49a8a2706f6 0x65c0ac8851049e) (w 0x25aa0acc9ad0f0a 0x267465482af8c42 0x346437b82730cfe 0x261c43988290b0e))))) (q (q (q (q (w 0x7b41088203041a 0x1ba470f43c3865a 0x59401280f5145a 0x274c4ea813102c2) (w 0x1ddc3ac871b0ea6 0x255c4d38ae714f6 0xf0c1278a5710a2 0x24740cb815910a2)) (q (w 0x26b470c87850d06 0xe5e1cb85368947 0x4c42c98323049e 0x1a0c48e868112f6) (w 0xec41d789af10e6 0x26b40ac83c30946 0x38640cb88510f0a 0x1c4c03d8a5482b3))) (q (q (w 0x364402180f501fa 0x22843cc8d831812 0x1a0c68c8df1123a 0x168c3e8899d0f92) (w 0xa5419689570256 0x261c42881f70b26 0x32a428a43c38d96 0xf0e1e18a588947)) (q (w 0x24744508a6b13e9 0xf0c340897b0d06 0xf0e2c9885103ee 0xf0c49a8a2719bd) (w 0x65c3c289ad0d3a 0x22e43d943c39126 0x158c1cb46f78bc2 0x24743a883230dee)))) (q (q (q (w 0x1a0c52c8c111646 0x214444981f90d02 0x93c50c86d1130e 0x7dc1278d5c872f) (w 0xe5c49a889310a2 0x1e144d683c3135e 0x1cbc48e4397832e 0x224c0f780fb0d06)) (q (w 0x5641cb887310a2 0x5664d68e19032e 0x5920cbc6ff0a95 0x4a1cbc06d009a) (w 0xf0e2c8857f1c9a 0x1bde07d83bd0671 0xe6237fc5871a09 0xf740e74399842e))) (q (q (w 0xec33843dd838e 0xedc103842c8077 0x1e162318d288e5f 0x1dca450c57f0a6d) (w 0xf3c2c547738226 0x80c07d8b068b17 0x13a435b48b98646 0x1344f787df0896)) (q (w 0x15c43ba802901ee 0x109c7278b070376 0x1a4c1918ac31606 0x13a61db83ed1172) (w 0x19f44c38743135d 0x232e30d89908fbf 0x306a4abc6831235 0x19fc4cd8653061e))))))) (q (q (q (q (q (q (w 0x24cc5d0882707da 0x7b411d82230472 0x176c3ef87430cfa 0x321c4cd49758a7e) (w 0x26463ba89d50cfe 0x1f2c18482070846 0x24ca211c87107da 0x209c21189af9522)) (q (w 0x1e5c6af807d11ce 0x2e8c0848a5f0226 0x1d0c4ba817b02ee 0x1a42211c5db0fbe) (w 0x22424bac5db1406 0xc3c0f88827192a 0xfb41918b39160e 0x45c084879701e2))) (q (q (w 0x1f2c2ed87df10e2 0x1d0c0898a5f12ea 0xc2c4c8842492eb 0x88c6af817c884b) (w 0x108c6e88891027e 0x266c2ed87df12ea 0x25e2211c7430cfe 0x1d0c21189918d02)) (q (w 0x239c3e584248847 0x25d41f684230ec6 0x255c3a185db0fbe 0x17bc52144238e86) (w 0x2ed41af846b16f2 0x240c6b086030a6e 0x108e3a1842314be 0x19fc212c6231335)))) (q (q (q (w 0x1d0c21188e70f97 0x183a211c743135e 0xe6056803909b2 0x311a26cc5a1184d) (w 0x1a0447a47df9936 0x18846a5890092af 0x304c23d801292eb 0x13c42648a12935f)) (q (w 0x119c66049b98ab6 0x245e1f689169387 0x27d64588c810895 0x2db4519c6231199) (w 0x23ea52ac67f11f6 0x28ec7244a339466 0x1b2c31088f314bf 0x23ec6688d4b14aa))) (q (q (w 0x27c45b84a558cfe 0x2c42535c6931382 0x186c47d4a759866 0x14746bd8a6e959b) (w 0x19fc5664a6f8122 0x2c4e3418380959b 0x28ca593c62311f5 0x19fc5934a339bde)) (q (w 0x2e8630f88f8964f 0x16145f5cbe51c89 0x240c609c6cb17df 0xad44764c2791e6) (w 0xa54512837b106a 0x20d43f58cd09867 0x1a4436688ed0966 0x309c47b883d1866))))) (q (q (q (q (w 0x1a0447a867f11f6 0x23cc519868311d6 0x25d433e89051206 0x25d61f688ea9207) (w 0x23cc481869d14bd 0x5c47d88cd0c4a 0x23ec00b88cd1742 0x1ecc4f78d4c919b)) (q (w 0x21408484549743 0x178a613cba302ee 0x203c2b785191742 0x7b4116823710b2) (w 0x5ea619c9030d26 0x2e82613c8f3184e 0x35a25d0c9030d26 0x82443d8859158e))) (q (q (w 0x30fe28c85e303fa 0x45c0f98d6910f5 0x16c5d64c87949e 0x178c22a850300c2) (w 0x5f46438113022e 0x30fc407835918f6 0x16846198c271742 0xd66479868111ea)) (q (w 0x293c6828acd11f1 0x23cc1ac85630ade 0x2b8c2ef43599206 0x2c7428c8c2c88ab) (w 0x19f44804a4f841e 0x24041bd8a32959b 0x2594309893e9467 0x1fec09887670f42)))) (q (q (q (w 0x16844de88351002 0x23ac31088f506b2 0x1a0c47d883d0d02 0x241448089030cfe) (w 0x13621acca33159a 0x229c4df46138742 0x229e0c681e6907b 0x24fe2d081311079)) (q (w 0xd6447b867f1199 0x62c0e243599202 0x23366fa85e6838b 0x28ce039806d0dc5) (w 0x78c0c981890b2d 0x34c03e87c11ad2 0x13244dc80cf0112 0x10f45cd81e6819f))) (q (q (w 0x64e2d38a7281a7 0x146c47986211a95 0x15dc48084c91426 0xfb435b41e391ee) (w 0x26e634089008f83 0x27bc4818c8d1be5 0x179c4ab8a138f66 0x82c2bf885894e7)) (q (w 0x140c566890514e6 0x23b448081e30ac6 0x2c9c5124a7386b2 0x85c08980cf02fa) (w 0x78c2ed8a730b2e 0x2404481869d0992 0x9465098250819f 0x24040f1835911da)))))) (q (q (q (q (q (w 0x158c28182130bce 0x284e0f1835911da 0x203c06789e710f5 0xd6447685631426) (w 0x78c41a868311d6 0x33e48089571202 0x1a0447a82510bcd 0x158c28180cf0422)) (q (w 0xd64476890103c6 0x78e4da8a64819f 0x1b5a128c62d1449 0x32a447c49e78cfa) (w 0x33c310861b11e6 0x29ce28c8ab29427 0x2ace2d381f90bc9 0x2b241dc4a71075))) (q (q (w 0x118454042d585aa 0x2b3608b8ba49503 0x2a3a571c1171751 0x169c67a4a8f8226) (w 0x29941da83fc963b 0x1ae462582ef1a26 0x1ae63a587710d26 0x36125cdc71b02cd)) (q (w 0x83c6734ba18afe 0x24e45c58b1e974b 0x1a4c71e4317862e 0xbce1ce82f2963f) (w 0x16b459e84bf0e95 0x312c35b86a10d46 0x1bd44f787f30d6a 0x137a35bc6930ea6)))) (q (q (q (w 0x148c5a244df8b42 0x24e42018ce4968b 0x3ec4314ba98432 0x82c1204bad9082) (w 0x8cc2c388b28483 0xd1608683449167 0x309e3058b5708a5 0x9b6613826d100d)) (q (w 0x362613c5af1835 0x181a06cc0bf0a3e 0x4244034c2d8622 0x9ba619c1771746) (w 0x45c4034b7f96fe 0x135456d4c3f8212 0x12ec5324c878c0e 0x10b421386a505c2))) (q (q (w 0x349a34bccb10d2e 0x174223cc4790e82 0x1b8a2e8c4a70956 0xd4a3a0c07100d6) (w 0x24f43718103008e 0x349c1a840478e1a 0xbbc625470d869e 0x160c3ea42ef937e)) (q (w 0x62c0f3493d8aee 0x79e36486608317 0x43a330c5b31191 0x160c6ea410f8456) (w 0x323e3658bae9193 0x1ca20c8c4030321 0x14423c44038fae 0x104e10c841288f3))))) (q (q (q (q (w 0x1412394cde50fd5 0x8c418b450588de 0x11362268830862f 0x37e23ebcdcf1099) (w 0x4c467d47eb83f2 0x91e25c82469063 0x388225cc6330d71 0x2fec34b46b98416)) (q (w 0x114462b83dc8d2f 0x18c63188e3a88a3 0x624009c013100d 0xab41594189831a) (w 0x1a542a786a28567 0x2f54523873897f7 0x2e9c0a2880698af 0x2234110817b18f6))) (q (q (w 0x32344ec8c9b9256 0x328e04d867f1792 0x326e1fc83ed1935 0x21a4089822d16f1) (w 0x1b3447d899b1552 0x211c2ed892b1c4e 0x4640d088fa9963 0x33064518b790246)) (q (w 0x158c4cd8c811945 0x2eac506862b0742 0x18ae340897106fe 0xec44348cf11335) (w 0x93c5254c81875e 0xa9415180f105fa 0x36dc091827519b6 0x23ec1918c810376)))) (q (q (q (w 0xdfc64d85a10c56 0x25c404d86831226 0x68c4c4462b8d02 0x108c6548869111a) (w 0x25fc2f7822f0446 0x1a0c48981ed0c56 0x108e340897106fe 0x23ec3ba88bf1119)) (q (w 0x4644ea814510d2 0x2e9c66087a90226 0x108c4518c7b16f2 0xdfc04d86831226) (w 0x328c4f88cb08847 0x1b3400b899b12fe 0x1a044b884231256 0x25844238da106fe))) (q (q (w 0x18ae3498b708847 0x2572451c3bd13f9 0x2a45a248bf8c4a 0x292e2c38da293fb) (w 0x2d1628f85251b65 0x4646b0861b12bd 0x23cc365867f12c2 0x19fc48b896096f3)) (q (w 0x1d8c5ec86831216 0x25a433e896b0232 0x248c46b830b0d96 0x22dc4798b790da2) (w 0x303c3e0491791e6 0x14da5bcc20307da 0x167c23c4c818216 0x11e60988cb30a86)))))))) (q (q (q (q (q (q (q (w 0x348a64dc61b1221 0x44c5894ca38a4a 0x147c6514b138e86 0x1fc14382a09947) (w 0xf2458986051b1e 0x323c6e48cdf0d56 0x2bd408d84b50962 0x227c64085371946)) (q (w 0x8cc4cc86cb0bfa 0x38121e4c58d117a 0x24ac1d081fb01e2 0x1abc4ce888d1796) (w 0x166433085b519be 0x163412185f71a46 0x227c47d83c91042 0x323a1e4c9990d96))) (q (q (w 0xf245e584b18382 0x17f21e4c99907ca 0x163436583c90962 0x9121e4cbcb1332) (w 0x5f2122c3f1182a 0x25e1b780970232 0x226a258c3f1184d 0x13242fd489b8b6a)) (q (w 0x18844cd48bd8bee 0x232a589c67f11f7 0x266c589896914be 0x8e45454c158cfe) (w 0x8341878aec9517 0x309e089876295db 0x1582651c5871999 0x32a22b0c18d0af6)))) (q (q (q (w 0x185436f457b8aee 0x32c60078d5e8c2b 0x1c4c38e87bf09bd 0x31861a68c609983) (w 0x25a2662c09119dd 0x50468b4cd18c42 0x33964f3869099bf 0x26ac1b98c150286)) (q (w 0x33be21c834099cf 0x33d64d588b702ee 0x33be4d58cef116d 0x1e5a66fccdf1235) (w 0x33ee4408c751932 0x33ec4b48b131355 0x1e5a589cce719de 0x181a03ec08900fa))) (q (q (w 0x2fb23cbc45d1a7a 0x2c3c37186eb18b6 0x26c41d0834099df 0xfac1a989d50eea) (w 0x266c33f89aa9363 0x224409189b104f6 0x337c67388e7027a 0x337e1bb89aa9363)) (q (w 0x15dc50649b19362 0x261460a89aa9a27 0x2ddc658817c9a2f 0x2d62658c11906e6) (w 0x32c4473811919f6 0x22046624cb199be 0x331608c817919b6 0x299c03e4cdb99be))))) (q (q (q (q (w 0x112421388270742 0x30244c8407d9a2e 0xfac4d5807d0eea 0x224465881ed1a2e) (w 0x46466f817911ce 0x112608c8cf480fb 0x337c224807d1265 0x3c6af817880fb)) (q (w 0x26aa1b9c11906e6 0xdcc03e891b0d06 0x301429c407d99b6 0x246c0a0814b172e) (w 0x32c403e816d0232 0x209c1848b7c86e7 0x21c44cd822b04f6 0x1a045df89b10cfe))) (q (q (w 0x46449983eb1356 0x1f4091889103da 0x239c1b983491962 0x1f40b681191626) (w 0x2d6203ecce71962 0x339c473813d13f2 0x2d6203ec07d0232 0x339c473807d198a)) (q (w 0x2504723407d99be 0x265c2cf859b094a 0x5b6089817c827b 0x4821b9c30f0e5d) (w 0x8dc55b4449954e 0x26462418c3a8e5f 0x2b1c63d8061100d 0x1684471499782f6)))) (q (q (q (w 0xe9c19481ba9363 0x1eec15b813c8653 0x2df43be827d156f 0x84409883031a1a) (w 0x4c455b877c84fb 0x25540128046956f 0x4f43df87670e3a 0x109c3a4874f076e)) (q (w 0x4c4108832913ee 0xd6447688eb04fa 0x11e47e88ef1206 0x1dd43bc8ddb156d) (w 0x23bc47e8211008e 0x4c41ac88ed1206 0x4c46ee404791d6 0x4c4081816084fb))) (q (q (w 0x2d6a002c001000a 0x274c1a9834f00a2 0x1c3c002871313aa 0x109c18183b70556) (w 0xca413e89f70856 0x161c39840058262 0x18444f18817120a 0x1d24119873f0506)) (q (w 0xc0c4588545101e 0x109c33b8679061e 0xd4c1a789f70856 0x27544e989ef0efa) (w 0xca447e87130e36 0x40e481835911da 0x27544e98b5b069d 0x3c43b188b08507)))))) (q (q (q (q (q (w 0x23f4002810302c2 0x240c593804711ee 0xd6447688eb0262 0x138c5fd84a48207) (w 0x2b1414189db0c82 0x1dd43bb82b71622 0x40c0dd84270cee 0x240c47788fd000a)) (q (w 0x23ac098835911da 0x17d45098d4a800b 0x166447141038b0e 0x216452589050206) (w 0x7b40fb820310f6 0x23ac02388f7000a 0x380c1ac88ed1206 0x2412002ca55106a))) (q (q (w 0x23b4701867d12ea 0x164ab800506b2 0x40e23280930935 0xfc40ff85a715e1) (w 0xaae3a08c5a8507 0x19c29e80cf0935 0x84465e816501e2 0x1447b835911da)) (q (w 0x33e4dc88f50262 0xade3a7830718b1 0x1c743be87bf027a 0xf8c1f480cf0e36) (w 0x23f434188eb008e 0x26e447a890311de 0x23b400288f70422 0x592194c45706b2)))) (q (q (q (w 0x2c243df871d0916 0xed459f442b8422 0x14f453280f1060e 0xfa421585630ad6) (w 0x1414656804707c6 0x23bc47e88eb0262 0xd6447682111206 0x26e447a800511ee)) (q (w 0x1a0c19488f308ae 0x1d2c1da80a08653 0x276c59286a50df6 0x1ed43dc877f0766) (w 0x32d42898b090f7e 0x945d283e907c6 0x286108816500da 0x15ac2b7878d161d))) (q (q (w 0x594012806d0142 0x1e8438b8761197a 0x32b428288ef11fa 0x23dc10889030262) (w 0x1b61ac88ed000a 0x2c94478856b0e95 0x28610887790f6e 0x32b4050862100d9)) (q (w 0x2c9c02381310a0a 0x23bc47e868311d6 0xd6447682111206 0x26e447a800511ee) (w 0x2d54024406d8652 0x1263b087a117ee 0x12429884791531 0x33c23088f90c36))))) (q (q (q (q (w 0xfa40b28025145a 0x23ac59380470262 0xd64476821111de 0x26e447a800511ee) (w 0x1c5c3d0806d11e6 0xada024c6830ec2 0x23ac02383e307d2 0x1de43db813d0d06)) (q (w 0x240c47788fd0092 0x23dc10889b911ea 0x11e1ac88ed000a 0xed41828c390c8d) (w 0x1b652382fe8093 0x1dd43be87bb09bd 0x11c12888348143 0x28943148a60819f))) (q (q (w 0x2dfa128c047106a 0x181c56d82d30996 0x240c34e82510c16 0x289431488f906fe) (w 0x33c4798047106a 0x1434e8ce4808f 0x1602383591206 0x11e3da867515c1)) (q (w 0x32e2067c3ed0de5 0x158c46a42518ade 0x179a15bca450bea 0xbfe2b783b70d2e) (w 0xc1600684630b9d 0x15ac2ef84bb0d3d 0xbfe10582fe8653 0x291216cc2d9176d)))) (q (q (q (w 0x24021acc5c1043a 0xece5908005800a 0x4021e7c3cf0009 0x6ec0148133026e) (w 0xfac1918e4f160e 0x2e2c18b8d328203 0x4de2bf8b6a8267 0x24e418e840d0315)) (q (w 0xc5e2e485c28317 0x120b5c16b1721 0x214649431d916e 0x119609f88068857) (w 0x42c40344798856 0x46c4fc448b8236 0x137e3498ab88977 0x1582271cc2317e5))) (q (q (w 0x2b5c4e045458b6a 0xa4071456197e6 0x170e2c18a5281c7 0x122e4c461194d) (w 0x42468a436b86d6 0x307c00246478282 0x1bee03e884e8d2f 0x1c3e66581f31909)) (q (w 0xff215cc56b0571 0x1be2383c7070ed6 0x26f237cc33301ea 0x19dc633473193de) (w 0x1d8660a89848e83 0x201a3b1cb0d0a8d 0x17f23c6cccd1902 0xed43a747b78a4a))))))) (q (q (q (q (q (q (w 0x1d063a08332901f 0x57a40bc67d11d1 0x1bac09e47558eaa 0x20d62048d1a827b) (w 0x370a42cc209163d 0x90442d487b8ade 0x235652389be916f 0x1e22475c39114c9)) (q (w 0x29c45b747898b36 0x23be1d887c691db 0x1c6c4ed877d0585 0x5da161c3b50e2a) (w 0xc3c6c043b588ca 0x159434a845488cb 0xccc09d80e288ab 0x1bd43d081a10662))) (q (q (w 0x320c40087fb0ece 0x402478cc8d17c2 0x1ba2080c3b103fe 0x34fc68e813b0052) (w 0xd4454c83310666 0x1c3b386f515de 0x25b2479c3230692 0x6ea47ac8411522)) (q (w 0xfb471f48f787d6 0x161457a85fc91f3 0x24061a0800491fb 0x169c1fc81f315e1) (w 0x241634982829207 0x87c64a8ad30769 0x46608c8004876b 0x20fa4aac5131445)))) (q (q (q (w 0x164c4314957959e 0x1ba43c98d0892eb 0x3dc3ba804d13de 0x2b0c0dd825b04b2) (w 0xebc71b8b2f084e 0x2794336404d8416 0x117c4fe879481ef 0x148428d8be688bf)) (q (w 0x1e4e0988c548cdb 0x239a3cac3b716f1 0x1e5449249b99a5a 0x23423cac69310c6) (w 0xb2c05649b99372 0x4a056c0dd01ae 0x1eda009c01d0032 0x29429540198466))) (q (q (w 0x760068189038e 0xd3a0c4c6550941 0xfb433c867510ea 0xb2e08e8004838f) (w 0xd3e2cd85671955 0x2fda3dbc3af1171 0x2c1409280fd04aa 0x1c1f681bb160e)) (q (w 0x4a12ac3230692 0x2fca4f1c57d0b1e 0x1a924fbc8010ece 0x22c431f88a3153e) (w 0x25e4492896f10c6 0x21d40d049f9865a 0x148400941a18d26 0x21d632a89ce8a43))))) (q (q (q (q (w 0x284e6d389bb1afd 0x247a47cc3b111f1 0x1a4c1f687c1148e 0x28b61f58b989447) (w 0x6ec175812d04a9 0xec4511825f07da 0x1f1a096c3230422 0x2b4212ac6a1153e)) (q (w 0x19ec0e981a10cd6 0x68634981310762 0x4a12fc3bd04a9 0x17dc12182eb8b66) (w 0x3ec12f40198032 0xeec16386a084bf 0x16ce00b8922858f 0x25ac33f89610806))) (q (q (w 0xe845bc466b8cfa 0x1a44368833f1246 0x245c1ba8267107e 0x186c4af866b000a) (w 0x1a4c32986831216 0x19fc4b0867d12d6 0x19ee1ba80048cd7 0x32a2335c66b10c1)) (q (w 0x276c3518a238ac6 0x24743498b890ff2 0x1a0c002891318f2 0x294e00b867f146e) (w 0x241c48883b717f1 0x2f2252ace510d06 0x1f9c4f78e151352 0x19ac529801714aa)))) (q (q (q (w 0x294e33e8599182a 0x26a452ac9f117f1 0x29c6341885a94c3 0x22e42114a5394a6) (w 0x100c1f688b110d2 0x24a2458c0050cfe 0x1fe44ed8bf914be 0x24ac42e89a9077a)) (q (w 0x5c33f80051162 0x186c49448b1982a 0x211254cc92b1173 0x38a400f4a9f8c36) (w 0x12646208099010e 0x4c40e3854908da 0x194c54f8aed0f2a 0x1fec3d088010efe))) (q (q (w 0x262200fc6931482 0x283400f8bd717f2 0x2a6452087f913b6 0x28dc34085eb0bd2) (w 0x19fc34988b11486 0x305433580170b32 0x28c4456401f94a6 0x26442888291146)) (q (w 0x34823cac3b70136 0xc8c3ca87cd0af6 0x378c4c98a37000a 0x19f400f893510e6) (w 0x294c60a866b002e 0x2bec0d28332803f 0x19ae1db832309d2 0x1a0c3caca5f1221)))))) (q (q (q (q (q (w 0x30543fc89db17f2 0x1f345c48bc88f9b 0x394460a86930b32 0x1a0c48547cd8cfa) (w 0x2f223e6c7cd1483 0x28dc3418a539936 0x1f341d880051482 0x1a0c48347cd982a)) (q (w 0x12623e6c7cd002e 0x26c54489970bd6 0xa5451a88390d22 0x121a2f5c0170bb6) (w 0x1174248849b010e 0x16fc2da866d0026 0x17ac5f9887f0b76 0x1d9c3e6801f1252))) (q (q (w 0x19f449a89a91002 0x305400b867f1256 0x19fc495861b0b32 0x28dc45c445d802e) (w 0x19fc495845d000a 0x17a45ed445d802e 0x112a243c0051486 0xec433f8d8714aa)) (q (w 0x16d452f89928b6b 0x30543e6845d090e 0x17ae00f867d0b32 0x38fc4c480f10dfd) (w 0x16d42f5840307da 0x19fc22e84870762 0x7c60a85990cfa 0x28a4002445d8f9a)))) (q (q (q (w 0x1f3400f8403090f 0x11744b5867f12c2 0x11742d98c150cfa 0x22142dd895a803f) (w 0x20043b38bf303a6 0x1449183ed0d76 0xdd41bd890b107e 0x194c3a1836906fe)) (q (w 0x19f433f896112d6 0x74a22ec01f0b32 0x11722dac3ed1b7e 0x7e00f86cb17de) (w 0x1d0c49184031829 0x25841bf89171522 0x242c33e896b0cfe 0x100c4b0445d8d06))) (q (q (w 0x248c1ba80050cfe 0x25ac1b4890b06f6 0x1dd457645bb8cfa 0x256c40c81d313aa) (w 0x6542f98681168a 0x16ec3b086cb0b0a 0xdec48580051246 0x7c2ed836906ea)) (q (w 0x33fa1b4c67d12d6 0x1dfc514886117b2 0x194c3e083ed1002 0x3054349867f12c2) (w 0x19f44b583690e86 0x100c52045bb9482 0x25842dd80050bd7 0xda43a18c150cfe))))) (q (q (q (q (w 0xda62d9867d12d6 0xda61b4845d107d 0x1450685ef1129 0x24444228d890806) (w 0x19fc211861b0d06 0xda434e8a5f06d2 0x232466787b08847 0x1b2c2c2819516da)) (q (w 0x7c2ed84230ec2 0xc3c214442386d2 0x1d0c52f88b88853 0x19fc211892b146a) (w 0x108e1b48017052a 0x15c03185f11a21 0x1a0c0ac82a31af2 0x2db404d837f0cfe))) (q (q (w 0xda433e842310a2 0x34842bb853480c7 0x108e33e83690936 0x38520cac6cb0329) (w 0x19f41b4842308c2 0xdd408683428847 0x16ce2c38c8088bb 0x3ec3aa813114ad)) (q (w 0xc8c2d98873075e 0x8340ac845d000a 0x26404388290f32 0x18c21180670126) (w 0x19f41b48017126a 0x3222211c67d1ca2 0x16ee1f88739148e 0x17c64c484031221)))) (q (q (q (w 0x19b612f863f1251 0x21f467081030891 0x1a0c33f89131936 0x74c3db88628207) (w 0x1d9c39c810307da 0xec415b87f30efe 0x146c2c3868102ba 0x160c2bb801309f6)) (q (w 0x19044e74103800a 0x97c2d485dd0c86 0x217445883bd01f6 0x40c4968925120e) (w 0x1a0c0038063000a 0x1a4c34e801f0d02 0x161c1b480170846 0x160c2bb801309ba))) (q (q (w 0xa4c19082a48207 0x123c15982cf015a 0x12b429c834108ba 0x40c1ba835f14d2) (w 0x1a7434180170cfe 0x11fc28d85870022 0x15dc00984fb06d2 0x19b442e41038b06)) (q (w 0x2c0c52942b3920e 0x1452f82b30762 0x40c0f685ef1486 0x1a4c34e868300c6) (w 0x158c1b480170846 0x22b440841038b0e 0xc8c0e989f8856f 0x1fcc3bf8767056e))))))))) (q (q (q (q (q (q (q (q (w 0x1a7415983b115f6 0x80c69842b38d26 0xc8664d8912859f 0xc8454c82cf1605) (w 0x141ba8a670742 0x26404384ad0566 0x19fc24c86171882 0x40c2b180110d06)) (q (w 0x160c2bb80130a36 0x108c03180170b0e 0x2c1a081c3690d02 0x244a159c32307da) (w 0x2a5421343418c36 0x26221afc69307da 0x1ddc4ed835f173e 0xd7e1f68693084e))) (q (q (w 0xb3e0f6898d059d 0xedc1bac61b10cd 0xc84167835f17ae 0x32a454c869d0cfe) (w 0xb3e00b86830cfe 0x25c21afc67f1531 0x17c41a084030342 0x32a45ed800506be)) (q (w 0x5c33f8103059e 0x1a04341842300c6 0x4a081c01f06d2 0x16140ca88c9199e) (w 0x176c08187610d96 0x178a00fc369003e 0xf34002410383fa 0xb3e1b880048343)))) (q (q (q (w 0x2b021b8c67f1bd9 0x235c638889b1392 0xdc6368822906e2 0x23721e6c4ab0fc9) (w 0x21b45c644238c36 0x233c1b8887911d2 0x26a21b8c67d0d06 0x1a045b244499592)) (q (w 0x123e5d5800488bb 0x2d940a48113037d 0x146410784491066 0xdc446d867f11be) (w 0xd20dfc67d11d2 0x185c085811b1916 0x276c5b888dd19c2 0x112446b87f90a06))) (q (q (w 0x23645b28621137a 0x1a4c33f88df0ca6 0x2fc340856311d2 0x15fc0df8ac1101a) (w 0x19f41b888db0b22 0x324201ac56303da 0x28d44068c951016 0x215c10282091066)) (q (w 0xdc446d841f006a 0x31a40be403583da 0x203422481130a26 0x169c4198a3510ae) (w 0x21e40fc81f303fa 0x237c20f8563006a 0x23a41b888db0cfe 0x108a01ac1ed0cfa))))) (q (q (q (q (w 0x188446b81bf99c2 0x108a224c67f11be 0x37f433f88df08c2 0xd601a85350cfe) (w 0x15bc22ec45d188d 0x237c32988db10ae 0x17be47486930cfe 0x194c46d856308b9)) (q (w 0x23a4349867f11be 0x11761b8867d006a 0x58446c87310e25 0x2eea0aac12302aa) (w 0x146440680b71752 0x188414d88d70a06 0x19fc46f889716ca 0x1a04474837111b6))) (q (q (w 0x19fc46f865302aa 0x44c41980f10d26 0x23a4224811b0bfe 0x17bc22e8c8111b6) (w 0x5561b8867d006a 0x138c14dc683119d 0x20cc002815510f2 0x17bc2248113023a)) (q (w 0x236c33e88e9006a 0x15f41e6403586e2 0x11264fb8bde82ab 0x118422ec62111ad) (w 0x19fc46f84b5079a 0x18845f288d6879b 0x237c4f183cd1582 0xd447386cd0cfe)))) (q (q (q (w 0x235c72288e6879b 0x15f633f88df0c42 0x168409882050fbd 0x17c64f28a728bdf) (w 0x215c2f78a171065 0x194c2be85630b26 0x1b341b888db083e 0x19fc46f8683119e)) (q (w 0xd4473868111b2 0xd640b83cd094e 0x3c452d8d551065 0x5260a48cd286e3) (w 0x121e6c1131555 0x3f40b1457d9242 0x273c25c407380e6 0xf4405544b9937e))) (q (q (w 0x12ac10d81371742 0x4de01a88e48157 0x17d41e8c8a11b99 0x1dcc2c3811308ce) (w 0x7dc40688571066 0x236c0f681fb03e2 0x17fe33e88e48957 0x1a744dc83b10595)) (q (w 0x19fc46f461791a2 0x19b647486d50ca6 0x394022802300f5 0x220c0da816102ce) (w 0x233a022c71d0e5a 0x1eec6aa87451bf6 0x23643bc877d0e2e 0x1efc2cf874480f7)))))) (q (q (q (q (q (w 0xd3c38e82c314ca 0x233c09883e306e2 0x109c21682e10d06 0x215c637856f00f6) (w 0x185c52d811d1066 0x234447088d301e2 0x1ee00288d9006a 0x1b8a161c1310535)) (q (w 0x4bc0938c5b0046 0x5840b387451106 0x2d8c38a87b50e56 0xdc62b780fb0dde) (w 0x19e419282e103c5 0xaf42b2891f085a 0x1bbc4e9877d0666 0x1c54389871b14f6))) (q (q (w 0x23aa0f1c2110762 0xb842cd859f0582 0x10b46158883036a 0x1ddc3da872b084e) (w 0xec42b786ef16c6 0x179c25e81b68583 0x1bbc5b187b50e56 0x215c2b7820b0582)) (q (w 0x234c52d86170226 0xd446888e711c2 0x1fca160cb8d01e2 0xbfc7088511008a) (w 0x1bbc24f87770f6a 0x116108856f06e2 0x6dc2f384bd00f5 0x2384469856f008a)))) (q (q (q (w 0x185c46c88d10422 0x1c54393803501e2 0x1bba022c71d0f7e 0x78e38a81e30ad6) (w 0x47424e804510ad 0x234c0f1800500f6 0x234433f88df11c2 0xd4078861711b2)) (q (w 0x1141618160808b 0x234410880f111b2 0xb044198681006a 0x190457f404591ce) (w 0x19fc6fe407b8a1e 0x19fc30d88de823b 0xb06506800483c7 0xb0e34a85651615))) (q (q (w 0x5f40bb8acd18ed 0x6fc46f42e1944a 0x19fc6fe80450cfe 0x26a44f88aa8808b) (w 0xbfe1b78004837f 0x121b7c3770009 0xd0c002433f867e 0xdc61e080048687)) (q (w 0x121bbc3cb0009 0xcb40904347868e 0x41e08380048243 0x12086c10d0009) (w 0xcec0024115822a 0x47e08f80048677 0x1219ec33d0009 0x994002436d86da))))) (q (q (q (q (w 0xd6e1ad800484cb 0xe2a133c2670009 0xcb41c0438b865a 0xe1619683848703) (w 0x9ca137c32d04dd 0x1bb40024273865a 0xf2e5da80048783 0x121e3c3c70009)) (q (w 0x2f74002449f970a 0xf5e1eb8004897b 0x12288cc070009 0x27ec00246ed9102) (w 0x1c9e50e80048dff 0x12398cc750009 0x2e5c00240ef81de 0x1d5648480048e73))) (q (q (w 0x123ccc82f0009 0x50c00247b190aa 0x1ede56980048287 0x123e0c89f0009) (w 0x134c002400f801e 0x1eae3d5800489a7 0x12195c32b0009 0x2b5400247cd9a4a)) (q (w 0x202e58a80048fbf 0x121ecc3d90009 0x36bc00247f58fea 0x39e19680e6905f) (w 0x120b7c32d02dd 0x252c002485595d2 0x22561968e249103 0x1f4244fce310009)))) (q (q (q (w 0xcb46c947d1865a 0x75e19681d69163 0xf72464ce290009 0x12a400243dd865a) (w 0x23ae19689f48953 0x122c5c58b0009 0x299c00249099886 0x18c61968630922f)) (q (w 0x1142136c26d0009 0x344c002432d865a 0x25e04b800488a3 0x1203ec07d0009) (w 0x1bec002435d86ba 0x248669c80048df7 0x121a2c3450009 0xed4002416b82d6))) (q (q (w 0xed609c8a2c800b 0x367a2d8cbc50b61 0x1644009492d8212 0x188c46c457f8afe) (w 0x19fc4b8837b1297 0x94e07e8252931b 0x265e33f862312e1 0x19fc4f2c62112e1)) (q (w 0x25c4310895a93eb 0x186c4b749f78cfe 0x186c724896e93f3 0x1a7433f89710b22) (w 0x283623089f893f7 0x19fc4b889fb0a6a 0x27ec67e897893f7 0x1a4c55049f793ee))))))) (q (q (q (q (q (q (w 0x1b444bc896d13f7 0x286446c4a178d9a 0x27dc4318a17132e 0x25424cbca590646) (w 0x1dda4fbc081187a 0x148250bcab10dde 0x15740cc451b8a36 0x126c02c826c8333)) (q (w 0x3562290c9090922 0x20922aec5030a32 0x230c28c855d1752 0xe9c407455d8436) (w 0x1ee2b5807a901f 0x313424c85f10bad 0x4a41fc856312ce 0x20ec2ea89af09e2))) (q (q (w 0x156c2cc88c3111e 0x338443785db0d66 0x17122eac97712ce 0x17564bb85d50c06) (w 0x223c0948ab502bd 0x1fcc55489ad0b9a 0x228c3ac86f50e36 0x8144bb89670646)) (q (w 0x254424084908b9b 0x26ac2e6810d0dfe 0x25dc4b38be50992 0x2cd2248c53301e2) (w 0x57c4cc871313aa 0x19c094889d0d16 0x4346148bf28b9b 0x4a4033802f0b9a)))) (q (q (q (w 0x223c278849307f2 0x17143ea89af135a 0x3c42998491062e 0x156c4bb89671186) (w 0x180c18b4491840a 0x25dc24885d5135a 0x3334174431790de 0x14ce11d87aa85d3)) (q (w 0x26b42e2c6851691 0x175608b8a7e8b9b 0x188c2f8c68d1331 0x29ec4ed87408f57) (w 0x1a2c34089988e83 0x287630d898e9077 0x20ee41d8ca90d02 0x266430d85c9131d))) (q (q (w 0x444d786810d16 0x20ec2c185770b0a 0x22bc39b85468b93 0x5da39bc9ef13a6) (w 0x1cc639884790232 0x1eda41dc2ff0442 0x7cc14b47b78472 0xc8c1d781ba852f)) (q (w 0x338469f896e935f 0xacc07880fd1652 0x24ec4b986531302 0x6ec0928ac304fe) (w 0x275433f89710646 0x1ddc53d877513de 0x25e2092c3ed084e 0x9fe1d883af12ea))))) (q (q (q (q (w 0x25d646c867f18a5 0x25ba307c2670c1d 0x27d4031497592ea 0x25d64bb897502ba) (w 0x252e33f894b12e1 0x367c1e0498192ee 0x1b2c4bc84030f32 0x23d4348890d124a)) (q (w 0xdfc33e868312f6 0x5742ed89751302 0xf064bb867f12e2 0x1e66359869d0dae) (w 0x2db247acb6d12ed 0x25dc52c89770f32 0x25d64fa89768f33 0x25d44ad872913f1))) (q (q (w 0x19fc4b8879912f2 0x1b345b6472992ee 0x5da3ccc9770e52 0x1ca41bf8a09125a) (w 0xec6bc492d92ee 0x4fc43b81451b3e 0xdfc33f81d1125a 0xee4bb86830e52)) (q (w 0x218a43bcbbf1745 0x367c49081051906 0x24860bd81770106 0x1d740fe8b4f0325) (w 0x26c04a81691036 0x243444383f91242 0x19f401d8b230d06 0xdfc52c879912f2)))) (q (q (q (w 0x5a61e0896d12ee 0x206c0bf81fd196d 0x10c421b831f073e 0x1e6c02b82a5151a) (w 0x2484091816918f6 0x221c59183f910ee 0x1e644bc88f50076 0x1ca41bf83c112da)) (q (w 0x1a0c486867d14b2 0x14640c9403b92ee 0x1e644bc41698ade 0x218c40d888702d2) (w 0x7b411682370442 0x1a0c52c890d0076 0xf044b689770e52 0x18424b403b9302))) (q (q (w 0x9fe13f892482d3 0xe7e1de856f0ddd 0x160c55e8be30025 0x21465484610af6) (w 0xf063c287c5100e 0x24aa218c51d17c5 0x278c56d47298c46 0x32a4264846109de)) (q (w 0x1f144038085092e 0x179a264c4610f0a 0x126a3ccc5190412 0x1f1440380850992) (w 0x2432042c78508c2 0x30ba264c7510f26 0x70468247858b42 0x12b40438be28f27)))))) (q (q (q (q (q (w 0x259430a8278895b 0x274c2d0813119ba 0x4344a8461593de 0x223a1b5c75506d6) (w 0x9d454d475590da 0x136c36a479b82c2 0x22cc6f483590026 0x223c2bd85870a36)) (q (w 0x7dc4c1886f104a 0x24c41088203041a 0x7de0f68085109a 0x328c2d98e2f12a1) (w 0x260c2bd851b08c2 0xd6631188e4841b 0x146c0f6808d1c35 0x32a449e80bf0af6))) (q (q (w 0x223c10088251306 0x2134106886f03de 0x2a9c67047c5810a 0x1f140568081100e) (w 0x160c49e8d57017e 0x80444788251952 0x146c106886f03de 0x21442689830af6)) (q (w 0x42c67040ad83da 0x7be04084308217 0x62c27b89f70925 0x2fe28e80bf17fe) (w 0x42c05f857f0a69 0x7dc0f684610496 0x7e4447820f104a 0x2134056820510de)))) (q (q (q (w 0x27bc36f40ad810a 0x164c56d40bf93a6 0x1faa0c5ca810b22 0x62c44e41f78a32) (w 0xc4169826f052a 0xc62308acf0c0e 0xc601882cb19c1 0x27a42eb825308e9)) (q (w 0x168c4e581f70b56 0x62e033899f0256 0xe7c4d580e7179d 0x3ec03381670e2a) (w 0x19940f541f7909a 0x16644d68c1d090a 0x175c28c8ced0f0a 0x3ac0c5888f03ee))) (q (q (w 0xbc09088b101c2 0x1c4c4e98a7b0496 0x266438e87bf1c1e 0x1c541cf89ab01ce) (w 0x3ec03380ad02ce 0x214426803110de 0x35fc2b18d048317 0x188c042884d0bae)) (q (w 0x266438e87bf0316 0x1c541cf89ab01ce 0x3ec03380ad02ce 0x214426803110de) (w 0x2ac445685d68317 0x1df40c58931075e 0x2b407d81670e36 0x2134018886f00ce))))) (q (q (q (q (w 0x4c45ae418b810a 0x22741a289190742 0x24c133836b061e 0x213447285d7010e) (w 0x7ae03380ad010a 0x6ae06581ab1afd 0x1c5c38187bb00ea 0xc2c3bc877b0efa)) (q (w 0x18ec6bf40758a32 0x6a628c81ad0352 0x1c640d787030195 0x22b40d481671426) (w 0x1d6185851900ea 0xe22065ce0f19dd 0x6a614a89170f56 0x1c40b3806b0195))) (q (q (w 0x1de43be87170f76 0x3840d483a11562 0x2094046808112a2 0x253c49881eb00ea) (w 0x21bc03380ad133e 0x62c042884d0062 0x62c230890880eb 0x146418681aa8103)) (q (w 0x204403808d104a 0x10c03587190e06 0x267c4a78e0f19de 0x3cc0c58067015a) (w 0x2134018886f01f2 0x22a44d6406b810a 0x1a3434489ab1332 0x59409889190a22)))) (q (q (q (w 0x1efc3d9871d13de 0x19c05680f100d6 0x1d40c58085109a 0x266451e8dba80d7) (w 0x59c38989190c46 0x214426806700d6 0x4da035c7ab015a 0x62c03a806b0f9a)) (q (w 0x27ec4d5406b88c2 0x1a1c23d89ad1842 0x122419184910a96 0x1a3c48c407592ee) (w 0x227448480e900ea 0x21bc042884d08c2 0x33840178ca90062 0x2f3a03ac06b12ee))) (q (q (w 0x1d403589770d16 0xbc090852080d7 0xc404284610496 0x1ac4c1857b0a36) (w 0x2e6c5b1402f99c2 0x213407d8067015a 0xef429a8563010a 0xc443788151356)) (q (w 0x260c230802f1212 0x1eac472402f80d6 0xc6017824b0656 0x1c470780f319dd) (w 0x1ae38987b31aaa 0x1c6017846102d1 0x338437f810d100d 0x162a038c07100eb)))))))) (q (q (q (q (q (q (w 0x245c0868d0509aa 0x21bc51e806a8103 0x2b6c34283d9135a 0x254402184830f2e) (w 0x118441786070102 0x2b44cf884d129e 0x239404280311232 0x2f3c017824b0656)) (q (w 0xbc125832b11ca 0xb2c18b8a3e80d7 0x25dc6708ca900ea 0x2134244807100d6) (w 0xc60188919010a 0x15ec035c51b0a41 0x92c018898300e3 0x92c038403188c2))) (q (q (w 0x1efc35c407188c2 0x367435f40818efa 0x2662046c9010742 0x24643118b2d1b76) (w 0x32a42b180ad011a 0x260c01889310616 0x236042884d00e2 0x190409387170555)) (q (w 0x21ec35f8b3f0ef2 0x278c4d583b71702 0x21bc4a888250862 0xb2c08f810d1426) (w 0x253c230808d01e2 0x260c01780ad133e 0x2134654856300e2 0xc4498830b010a)))) (q (q (q (w 0x48c622888e811b 0x124413d854b17ea 0x1a3c43789991232 0x1d4165848119ee) (w 0xc2c046897719c2 0x21442684610912 0x1c44c1802f015a 0xc665480311262)) (q (w 0x183c44084d515b9 0x1184654803111ca 0xcf46704031805e 0x126a018c031159e) (w 0x11844c1857b0a36 0x11ec24b4071805e 0x32a42308c86811b 0x19043ad8d648197))) (q (q (w 0x168c57e89dd0ad6 0x3a607e89c681c3 0x11b43c385031bed 0x3f401780ad01d2) (w 0x214426803100e2 0x106436c8da481d3 0x223c1458d430c6a 0x48c098812b1232)) (q (w 0x214426824b01d2 0x2a044a880710bb6 0x3a601080cb0b26 0x105c56587930d5d) (w 0x1b646d28d3b0186 0x1c42ed802f0496 0xd8434480cb0b26 0x4c40958919111e))))) (q (q (q (q (w 0x14fc042884d0246 0x1efc27087868187 0x944e3871d08da 0xbc05680e90186) (w 0x214426803101fa 0x164c540895100e2 0x26641ac80210196 0x2134065803101ce)) (q (w 0x1d3c5f640c3810a 0xe8450589ac81d3 0x27fc1998b891262 0x11b42a086790cea) (w 0x17942b185030f0e 0x274c4f787bf0bc2 0x1c54389871d14f6 0x2664038802f015a))) (q (q (w 0x2134065803101ce 0x102459d40f9810a 0xebc4988361063e 0x8f420541378742) (w 0x26b45138cc31262 0xe445c48d8f0de6 0x140c0c38395071a 0x2fb42f285530e4a)) (q (w 0x1eec3bb81b1036e 0x1d6453d89ef0e56 0x209409b83390ea6 0x2464013802300de) (w 0x32ec0b3888f0246 0x92c07c8d3502c2 0xbc4cf894f08c2 0x14fc07e80030d3a)))) (q (q (q (w 0x2664061886f06b2 0x1c442680cb01ce 0x8e04280ad0062 0x29ec4ea83ff0671) (w 0x182c38a8713049e 0xc8c0988d5513ae 0x267c20f86891232 0x1c7404040c3935a)) (q (w 0x2462040cd550e36 0x24c404080f98d12 0x3f44cf894f026f 0x3f405684610186) (w 0x167c042884d0062 0x16844d685a30b36 0x20920b4c0710046 0x130417e851d0192))) (q (q (w 0x4c2f382a5095a 0x12dc28788e5016a 0x34ac13a827b0e02 0x275c1f483511a3a) (w 0x24641c283230262 0x267c4a784610496 0x26640008021005e 0x2a042cd859f01ce)) (q (w 0x223c2cc8aeb0b26 0x1c0c38989d50b46 0xaf438e87bf0e32 0x1df4056871514f6) (w 0x21bc65289310e36 0x8c2d089ad02d2 0x213407e80710196 0x32f2000c031010a)))))) (q (q (q (q (q (w 0x1a2448c80010262 0x5a44378ca51262 0x1c401185a1135a 0x21442680fd0196) (w 0x22c40cb40018062 0x32a4610859308f6 0x84000897719c2 0xc4017808508c2)) (q (w 0x23461040018196 0x32c01784611952 0x26b460e81368043 0x1d8c2d185a1111e) (w 0x267c4a7846d09f2 0xbc3c3402381f6 0x164c437834f0046 0x26646b185631842))) (q (q (w 0x32c010897701ce 0x2134056803100e2 0x194c36f4023810a 0x140c466408d8b42) (w 0x164c43780fb0046 0xc403880ad0ac6 0x8e042884d0196 0x27bc4e985a10dbd)) (q (w 0x21bc0e880c2816b 0x11843448ca502ae 0x844bb80cb0062 0x2b4042884d00e2) (w 0x1c8c0c140c3935a 0x318468e85310dce 0x275c04087dd07c6 0x1e244ea8d630646)))) (q (q (q (w 0x1df415e871313a6 0x58438a8a7b0e36 0x2046cd89188103 0x266409180c31262) (w 0x844bb80cb01ce 0x2b401880710002 0x253c042884d133e 0x1c4c4e989ef011a)) (q (w 0x266403880ad02c2 0xc4010897701ce 0x48c042884d0196 0x1ffc35a8574811b) (w 0x287c3d987a515fa 0x168432980bf0a86 0x35cc25640c39ac6 0x4c1ac84610496))) (q (q (w 0x1794412850309b6 0x266403880ad19da 0xc4010897701ce 0x1ecc042884d0196) (w 0x8c715808c8193 0x1474009408d8246 0x1c4c0568e2c826f 0x32c2c98085109a)) (q (w 0x5a609880f882af 0x2134010897702ae 0x104c4124157810a 0x36946768919055a) (w 0x26b436c85a1056a 0x1c42ed824b02ae 0x844bb80e71332 0x234042884d0062))))) (q (q (w 0x32c2c989310f66 0x91c2a680c882af 0x168c3d18c9f1ac6 0x2a040ab888f0256) (w 0x267c4a7819f0b26 0x2664038869d015a 0x844bb80cb01ce 0x213401889310f66)) (w 0xc9810a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354811420677),(2,6789117975588439728180),(3,1491011),(4,11437553318590417354774),(5,1805979735667294212),(7,900821091886456884),(8,163),(9,14631420108),(11,136904298733737),(12,77380661308244732228640913),(14,36558009417785308485768611325489086597),(15,136904298537032),(16,136354811535561),(17,9150616506935228833814),(18,1261025489527685125),(22,515044718053547161499015979150),(23,136354811420809),(24,136354811420724),(25,495235562099890609634571075656),(26,136902151045160),(28,8449383495065305981060),(29,14362550358),(30,139103321989303),(32,76170776127303093832450181),(34,1135044006570106920),(35,1589839394113216572),(36,37783433323410446352719904),(38,1416241616613740120664820748619525106449137693),(39,56826647007791321735487001621160362056),(42,122060220211335),(43,828754151395762311),(46,963883583378350223),(49,1121520013615366168),(53,69219305189665922390179892),(54,14130777953351474946080),(56,136354811420768),(57,10330505473188882989061),(58,125907571359796),(59,1153027619693183016),(60,240188780329932554224498057238),(61,563003284903133216),(62,138548733771828),(64,9683596967738971218769468560946459099298009350148),(66,15369576601),(70,1117018616569077911),(75,7416460400330521321524),(80,11843381705806361255968),(85,66195809783272061550067844),(86,136354811420705),(89,1711436586065338413),(90,15237582622516415488022),(92,140202430685341),(95,15237582622516214161430),(97,172884047579961868590255391314848877084694),(100,124528510036813738881319069),(101,16913309897),(103,96718751479049958212427805),(105,302202813305305106477898385022807729979537),(108,68009715098090362155139208),(112,37782510923162962289221657),(113,6936816843471758707284663626539014),(115,9335092916379678318617),(116,58488181990143065298188617976775966749),(118,1914090322020401200),(119,968358592548855860),(123,2576140871672402891056360156561430),(124,17114791990),(128,309514328670795180183153508376),(129,106389051217826614903824401),(131,84122639949876),(133,125907571548307),(134,10000425012),(135,8117414155484079988869),(136,23386847556020356850055157143870897815214762492057),(138,84122639835188),(140,10268876852),(142,16711745704),(143,10000310324),(144,5756068780064155664437),(146,338956798379220749207388996334452790788121),(150,2576175535504918568270860653076505),(153,36557684857128993526488914619855372424),(155,981899631423725713),(158,58488567378209362856227501089109360644),(161,1008912430745722932),(164,7932969247588931018900),(167,28317776298909169624835092882556359134184931999748),(168,100615985537171),(170,140754468765915),(172,17047003262),(180,1148554250259996695),(181,6789090952890425581620),(182,828750302903738504),(183,9372085527150213128245),(196,38386973864497126689980448),(199,232751467765222564116929134614),(200,1139516821147476115),(201,314474552489432272435614580767),(202,1139547610023706843),(204,995397782834741403),(205,8301967165713808564359),(206,981886983952621719),(208,106115556941876),(209,314474552636983693281715281949),(220,7416307274094698725521),(221,19647332235249081641074710),(223,38388006922706997926600733),(225,1035950524204638342),(226,56826413324834500674486412),(227,4685968436315331944470),(233,93696436884977388666396697),(235,5030535291636561665014521515900981),(241,136900472774696),(242,67102393472023290715431047),(243,1148541613930717359),(247,932355636938809479),(250,864777999537676313),(288,4612235510914549817373),(289,1153045214430617760),(290,38387896201692564555038751),(291,307041169708493862060008423452),(292,126045163959114853190877234),(293,15369576611),(294,869283245211238424),(296,12987070831176628543513),(298,37783433354932895636430868),(302,10773348923201055662084),(303,37783433354930146722947097),(306,92919806599220),(307,125905424130100),(309,37782510923150869070585881),(310,1031413384908685364),(312,1026915284316102788),(313,1026915284114505781),(315,59847953106111429574983815),(316,8376949633909195151582347344945156),(318,11843201538727830822919),(319,8154424756458767228981),(321,4686022487209253806111),(329,1035927981531652230),(331,12987079838376688607261),(333,136900472389672),(335,26296534923593984560586777),(343,139651399532647),(344,1855536379099422752),(345,38385793119740276307656724),(346,38387195238940657437827097),(347,96720780832567248749510681),(348,2576175538225075449395465035399212),(349,102266259734690),(350,96725429056282854917668884),(352,14765203508),(353,4612122919274396745760),(355,114859316620756203868667949),(357,10537312308),(359,136902151184436),(360,69219120623130597913763988),(362,918838238302544004),(363,138553834578084),(364,130302598029444),(367,8194355942810861777645007886712854),(368,50780788098074475718148136),(370,1720444882952527919),(372,9150575962989415014534),(373,1148541615004565708),(374,725163659088871452),(375,1720444885033271343),(376,1035927981732978822),(377,860284847150874779),(383,106115288473652),(384,314470018906806646047871598609),(386,1035945575529382021),(392,125908712800453),(398,140754199715892),(400,126459139506230),(404,114860939934234693262360653),(406,623993416772075996859885322293),(407,122113314269300151913193504),(413,103916265185332),(414,101715899752500),(415,103366442385460),(416,126456051834934),(417,101166076821556),(418,103365100068916),(419,846777896022474804),(421,13422616643),(422,11437445232199360462895),(423,3579078225696647258134),(429,101717107875892),(430,100616321048628),(431,136904500052032),(434,55616491349508640773226512),(436,1121520015696535624),(438,106115288604724),(439,136901614051380),(440,106115557187636),(441,1441220604597608465),(442,125354795393052),(443,106115557072948),(448,7084382990302365024309),(449,139104932602009),(451,16979828757),(453,9150449853404493840437),(457,7748667836847118829219899267989534),(458,1270082716897075218),(459,10330505465492771381255),(460,8191345248066774179987),(461,1153060607929049303),(473,869298643609600052),(474,37782141889190203077427231),(480,125909182521497),(481,547227834528895546174341185669),(482,1010196854899879905402200621122),(483,1139514621251829812),(484,1139537164662710374),(485,13154590772),(486,112713432015001),(487,139101174472756),(488,557136191579524261211475681320),(491,9445872501801958703156),(492,139100570230836),(493,1139514621251829917),(494,5111711971772292256281481385705525),(495,1445725306757038142),(498,1712333),(503,515044718533180521813973803150),(506,1720444882952609823),(509,14093884489946221633567),(512,869299743725289634),(513,4686036001304858779701),(514,1148524020670759074),(515,74960817199948338737512472),(518,869299742987010207),(522,1148522919883980959),(525,314467903397401870129397424169),(526,1144019320927789214),(528,1387141674538803220),(529,125355600699432),(530,138553901154345),(532,96718751334932019478257681),(533,7416419867934277705863),(548,38387453493340096380002329),(549,14093884498192558989367),(550,119998505593084561550655492),(551,16644866248),(552,123709756219444),(553,887298196832829572),(554,4612122919274396909628),(556,1459221259950268420),(558,109962437910568),(559,4158391678678728175544145617756224),(562,3579091732649453518865),(565,1026932878649892996),(570,262474421489161483201370275844),(571,12618036868861837647879),(572,60755311558117602966560900),(579,15100780596),(581,10537312390),(583,103366442295348),(591,633883637795502606018277417012),(592,38387453493361538668937248),(593,1144035265121075303),(594,15053020595190753755202),(596,80273342496820),(597,567043639574231167890444525599),(600,38387453448309597328900127),(601,38387453493357689371549721),(602,16980336836),(604,4259615217133082459089990270190542307224551454),(605,13490167941),(606,16979828788),(610,128452353245149422426816524),(612,963870386418819095),(614,554659404659050867546205044872),(617,905329639316201524),(619,547232368923240973745765163144),(620,38388006895682650913603616),(621,9335083938325132976273),(623,4686036004055584063548),(625,38388006895662307666550809),(626,2251609936497299083896645445173292),(627,1860056470931497033),(628,314474552821352054828417941533),(629,4685909879623765975069),(630,128452427041132916653998094),(642,3579060206902842753046),(648,1139516820878950452),(650,139653278580839),(653,123709689569481),(656,8449545644995540959284),(665,8301940162807540523060),(674,123709756268701),(683,633901773084839464094680940704),(684,124826092304153396034289690),(686,5030515474621372704863702433407057),(688,38388006882151508784439321),(698,307041169708493860410606764060),(700,4686035998006323879967),(701,125909182669001),(702,103366442131508),(703,14832746653),(704,3468379739159299039239),(708,1139547060267884750),(714,9408979024647776108616),(718,65803925514002631188525785215066701853),(725,1540281106178498585),(728,5192774760820757443078421294063766),(729,15100780691),(730,314467903286721401288422498329),(732,1013420430231478408),(733,38388006922689403458674713),(737,123708817088660),(738,17114792009),(739,1148554259388268703),(740,15101255881),(741,8215069157966257656968425051930630),(742,16644030537),(743,8486466154740724072582),(744,1144037465621446861),(745,1144037465621446814),(746,125908846583941),(748,42540448154296152099453737660669501601),(750,26296424243129542303227924),(757,616554590541136109663827796021),(759,314470019017608721424500105241),(760,16644497510),(767,17114136616),(769,1679508),(777,57126431012789236640964640),(778,1022576859423557065249462099972),(779,7084306410963871440936),(782,255041944922882352690147565590),(789,1711437685778587740),(791,16644636840),(792,14020390255875379257397),(793,210015244607582),(796,12987079838376689066057),(802,37783433323428041827393568),(803,869295344135118995),(806,130307430383788),(807,138554371571884),(812,314470321470415540720478142508),(814,136904230830134),(816,140204712927451),(817,139654017630414),(819,869295893689606294),(820,1040445326866129032),(821,7708078258839841491549495354630173),(822,77682855991242039415922728),(824,7121204408760111628421),(829,136901614182452),(843,106115154288692),(858,1720444884026613847),(859,51344007512730298545539453113579569196),(863,29319919527907518755242016),(878,38386973832963681350492182),(880,1769950938648330244),(881,1787965337157812228),(882,15302197321),(884,1823994134176776196),(885,1842008532686258180),(886,905324691446718516),(887,15385147558008749203476),(888,15906668685),(890,3547445),(891,11363757328497979400217),(892,51177306242105847302383458256748224518),(893,138546787024920),(894,3350797),(898,140201154904118),(899,262462633466165444101101944862),(900,262472305979671133941301526556),(901,1585320401457348681),(902,767611684168060962188527058950),(903,2535541389237231520466240014622742),(904,1076480171736342663),(909,3514649),(910,3547417),(911,3219739),(913,3318043),(914,3350811),(915,1148557007965921332),(916,126456722620457),(918,3547421),(919,7416460413524660895889),(920,7416419867934277705780),(921,3547423),(923,124830113842981351662739478),(924,101166076862516),(925,14093884489946423287870),(926,9150584980637319004314),(927,3252519),(928,126035128867268016761905172),(929,139104932864184),(930,12987070831177568067609),(931,14794766178158820032578),(932,1783483730447679532),(933,14942340130748496445506),(934,1819512527466643500),(935,1842030525603495980),(936,819741999438700567),(938,1116979577530015799),(939,18135916674775919785852948),(942,109960827248721),(944,138555176222816),(945,29319919527919614054105110),(947,3547447),(948,10810269458237556883522),(953,123708212748441),(959,3547457),(960,3252549),(961,2068969201561778894193766430818310),(963,1031438677367636104),(964,1540284404982276118),(965,3449161),(966,120959769223302),(967,14610298737421724516418),(968,11806479192865823432752),(970,9298172433578905600054),(972,1585320401322614801),(973,50474682335956451327131668),(974,15237582613719651172374),(976,3449175),(978,3514711),(980,1035908187637710950),(982,9335079425376905306260),(984,136900204765236),(987,8301863579623105798196),(989,3514721),(990,8264857501485405077600),(992,140754468184116),(993,905324690440110213),(995,1387141674270367764),(996,31133418915280302805082134),(997,138555176222761),(999,1540300897656692758),(1000,1139537709519003701),(1001,3481969),(1002,136354073264332),(1003,10201579544),(1004,544749234625507592137553805444),(1005,1116993323170717828),(1007,1031427681043161140),(1008,106113812078644),(1009,1724912745834758166),(1010,1153060608130384076),(1012,29319919505397767626555414),(1018,139103590260788),(1019,115465033918161135172050969),(1027,9798992004),(1028,4686022490505305563183),(1029,1139547609687924788),(1031,15089999660526313381934),(1035,136900472979496),(1048,28412966742131483441569812),(1050,7121271975399778410631),(1053,905329638645112884),(1054,38388006882169101574660118),(1061,19647258394216945212882952),(1066,8412620622303002304564),(1068,38388006895683748143276049),(1078,69824827285535),(1082,2576140874392338474293129160089644),(1083,64684320570944889677881477),(1089,703187724824897537175839735820),(1098,9334737104521325355032),(1100,563000535318634528),(1101,1153045214363123871),(1103,139103321989172),(1104,14698127508),(1105,11363757328498918924313),(1106,11437373174605322559519),(1107,67103463518288104782012558),(1109,138553834741956),(1110,1441187618913198097),(1111,15237433991081509568534),(1112,5756068781163868618805),(1114,140754468765916),(1115,450657327019078901515644575798),(1116,125357211312192),(1117,9187383869000824160409),(1118,1153045214564819104),(1119,1008916274606768169),(1120,84628017435285879810891796),(1122,139654017458353),(1123,19647258416744840498020384),(1124,14765154356),(1125,138553766936679),(1126,29319845686869884097708052),(1130,1445725307763671102),(1137,38388006882169101775986713),(1141,386275680263920817619081814069),(1142,465523892125557326400481637227177852452868),(1143,11363757335096324431892),(1144,1416267477408951249535312181486815401545711640),(1145,8782545832198088765692615363829798),(1147,19647258425752038678978582),(1148,4686035980413466746900),(1149,138553901154377),(1150,1153060608130424992),(1151,250093206785087918140614320157),(1152,103366442254388),(1153,38387896215218206508572701),(1154,4686035998008135917599),(1163,103366442246196),(1167,96718677692073663508422681),(1175,28317776302989068642130713966038496449290116964356),(1180,869296994543485073),(1182,136354543149262),(1183,38388006895679900456771609),(1184,15053020599039849799746),(1185,139654017433777),(1186,210023767433310),(1188,38388006895683750760792096),(1189,136903560331350),(1190,626464157218677831915835392145),(1192,136349240836228),(1193,869296994543542434),(1194,3579060203603771187231),(1195,1031414484822458392),(1196,269902968640626434001976442908),(1202,103367843486942513972305945),(1222,1121513967912951894),(1224,1040445876621942919),(1227,75263528346716224587472921),(1232,125908846616709),(1233,208924121587772),(1234,15089828501747556081668),(1236,1720444885033345118),(1239,19647332212729982784610326),(1240,38388006895679900658098201),(1241,12618036868861838114889),(1242,12618036870511105556559),(1243,92368640942129),(1244,9298023796647515365416),(1245,2892057),(1246,14093884498193632993367),(1247,1720444885033271358),(1248,14093884498192558907423),(1249,125909182554260),(1250,1720444882952806462),(1252,1153045213423935648),(1254,544753163818933820264635596944),(1255,2576128490155799620174094440783916),(1256,2576128491667288936085707345477676),(1257,3383639),(1258,3383607),(1259,18740379584583234373206036),(1260,14093884498192760234015),(1261,3416445),(1262,3121505),(1263,37783433354953239219109968),(1264,37783433354953239218593817),(1266,126458199195721),(1267,1157563659411259584),(1268,1540282755446104086),(1269,1396149973036736534),(1270,11437373172956055117855),(1271,3383679),(1272,3137917),(1273,38388006873161902521286687),(1276,125358687707222),(1278,61964864567030738534408327),(1279,11363568183911840456729),(1280,101715093749800),(1281,1157562001754161216),(1282,29319661129369800717606937),(1283,7121271962204766388360),(1285,1148557007965921468),(1286,963880834397167702),(1287,1116981224716894238),(1288,3121473),(1290,1157562001888608320),(1291,309512817513543179895493099540),(1292,140754200043689),(1293,455608181404255965171851526174),(1294,16644866151),(1296,3137889),(1297,15369576541),(1298,101715093651496),(1301,140749837877302),(1303,1445708813008764960),(1304,2629941),(1305,14647043593583743614985),(1306,101709120864280),(1308,77380661164109754017243289),(1309,15101173961),(1310,124830113842983000930181145),(1312,136902620020790),(1314,1013431975908999325),(1316,140204712927420),(1317,1148554809277931677),(1318,232759023736076107084845989908),(1319,3579091711206292111377),(1320,8117414157133750182035),(1322,1724948484660699196),(1326,1540282755445891091),(1327,138553834873033),(1328,4686036001307275018300),(1329,262474118076930293647676858374),(1330,262470492037476332793191841836),(1333,38388006913698149270216735),(1334,3137879),(1335,62569327638966539927036037),(1336,136899667083292),(1337,12986944728738600034321),(1338,309517653216830649460676886550),(1339,29319919473864323361013792),(1340,112713432350856),(1341,3416373),(1342,101716168220726),(1344,1031445274437066899),(1345,1720444884026351671),(1346,38388006850631808615448607),(1347,16644866089),(1349,8301863588419735814289),(1351,1013396238090027144),(1352,136904298733721),(1353,9445881507353287975065),(1355,1144050660296630335),(1356,126459139588160),(1358,1391642524783001622),(1359,125354526957592),(1361,1391681012522254396),(1362,30527775292244086355132436),(1364,14020097521897922011165),(1365,112713432014996),(1366,1445688469291941908),(1367,1855516035382657044),(1368,1441187618913329184),(1369,12987079838375883300889),(1373,3121463),(1375,1121498015665127448),(1379,7416419867934143488133),(1381,5152286701149998147341654684778638),(1382,10268778629),(1383,15369576612),(1387,3137847),(1388,38387896201690914952200230),(1389,138553834700996),(1391,1062275868051603612512635338784),(1393,120956547833989),(1394,37783433305410893599178784),(1395,1387141674270367780),(1397,1139532766213562525),(1398,11806488200064608182289),(1399,1396149973036736550),(1401,38388006895682650443800607),(1403,136352864460841),(1404,8301904129062719357064),(1405,1711437685778513980),(1406,1585320401457225760),(1408,1026920778988101686),(1411,19647332235247982129446932),(1412,1585320401322975264),(1416,37783433354935644885319712),(1419,77378373727307818400473245),(1420,1585320401457127441),(1421,10330469431197724491796),(1422,12987079838376688607257),(1423,38388006895683748143300637),(1428,3456759802610970293228846808983953707041439748),(1429,14094852773211485429791),(1430,38386973832963681350451225),(1432,2693517402823911981073),(1433,139103590260900),(1435,864776896871931929),(1436,38385793119740276307787796),(1438,14905541226988472623148),(1439,19647258394216945212899348),(1440,19647332181193240051105812),(1441,12986944728737324982289),(1443,614073269189401278433554833433),(1444,16644882505),(1445,10330505473189352775685),(1446,11437445226701668032534),(1447,1212509),(1448,761877),(1449,7416419872882147172505),(1451,15369273477),(1455,8215069155850157857294708054753286),(1456,1400689311288639550),(1457,15790975927630359339028),(1458,9371909852130196578344),(1459,6936696433977169444957),(1460,77378373745326614956466321),(1463,465523892125557326400555437718122614956036),(1464,1711436586065633372),(1465,1711436586065240109),(1466,31133418946815949248544841),(1467,7416419872882147139732),(1468,314473646274561299195126587417),(1469,11806353092076122742801),(1472,11806479192864883712025),(1473,115465033918148489311936534),(1475,130307430523052),(1476,1720444884832018526),(1477,869298643609600157),(1479,136904298733752),(1481,14093884498192089145375),(1482,633883637574137181230851162269),(1484,37781330218940160975044630),(1486,1153045213624926303),(1487,1711436586065633340),(1490,10330613570575056158737),(1491,101165808427141),(1494,7895909108658213396501),(1495,140754468741308),(1496,139103321989308),(1497,855787295844065437),(1500,1116971876787429407),(1502,314467903286622320447688278033),(1504,314467903028367902315437621279),(1505,314474552120375782775898505247),(1507,15101100189),(1508,16710942774),(1509,16980385940),(1510,1139516821281816738),(1512,7121271975399778410649),(1513,1720444885033402430),(1514,14093884498192089227295),(1515,9298194926832661831741),(1522,16980222153),(1524,14647106643980540108804),(1525,140754468700361),(1526,1010265461440143036156815343645),(1528,869283249304879120),(1529,11437553313092724842521),(1531,252559716987521837668862312452),(1532,1711437685778587708),(1534,114362699284613),(1536,1148557009039663292),(1537,38386604753960420403027993),(1541,14456814951072598404406563834676953092),(1542,14020912673430744506413),(1543,1724914395572043808),(1544,16711139430),(1545,139104932864201),(1546,138555177050236),(1547,262470492037476332790507159556),(1548,38387896201692564689485856),(1549,38387453479834795660148768),(1552,139104865722574),(1554,125357748551812),(1555,15100780697),(1558,129757741793486),(1560,1117002668414541833),(1561,828750302635278470),(1562,126459138850857),(1563,125357210992681),(1567,10268876934),(1571,38387896273767753061204000),(1572,38387896242242555669610528),(1573,1720444885033402462),(1575,62870636662092569238446220),(1576,53198639737299335484866695),(1579,38388006850631809420746777),(1581,119687567288493311217205314),(1582,1153060608130384072),(1583,120959769190533),(1585,11437373172956055117849),(1586,1117012568382750917),(1587,14020088513050138124341),(1589,12986944728737324933137),(1590,828750302635163781),(1591,702645111263600673),(1593,828750302635278483),(1597,828750302635253896),(1598,14056855885013754445856),(1599,1540298698834763798),(1604,1720444885033345086),(1607,139104932864188),(1610,828749752879423623),(1611,1720444883556876350),(1612,828750302635262087),(1613,125356540223542),(1614,309514329740872988338164072470),(1616,12618036868861838041110),(1617,123708548292741),(1618,140204712665245),(1620,15369732297),(1622,4612122917624860639254),(1623,4612122909927339950112),(1625,12617964804669589348377),(1626,37782953658532082238308398),(1629,84628017354219986402648089),(1631,1441205211435089937),(1632,10367642179909597126688),(1635,8301904129062719258757),(1636,1585320401456848913),(1640,138551887888487),(1642,9445881507354093281437),(1643,16644882632),(1644,1720444885033271375),(1648,15369576596),(1649,124826276812127629019258942),(1652,15839567909),(1653,1950091627557437460),(1654,1585320401456799761),(1656,16979828889),(1657,16980385925),(1660,14765236377),(1662,139104932602013),(1664,26296350433634148407255060),(1665,8302034753246343667857),(1666,125908846977172),(1667,55616823440448165952684167),(1669,8302025738900263403679),(1671,1153061706366836926),(1675,16912449632),(1678,14905446628856175190060),(1679,1720444883556851799),(1689,53199193144132843315757192),(1690,10330568523584068886553),(1691,1139536614907396302),(1695,11363649248705133297709),(1696,93702598165064096694992915),(1698,8301863596116719902868),(1700,1116979575516307485),(1703,139103590260905),(1704,1116980129031184516),(1705,1117016417277452433),(1706,84628386433217747979804692),(1707,1117016417612955807),(1709,58337681405931764137042065),(1713,3800466176182080241686),(1715,1585336894332592145),(1717,14093884496541143916583),(1718,53171269989667405922270528087676682269),(1719,1148554259522642124),(1720,127004733988935),(1724,69520023849408354581545094),(1726,76171071383307859187179668),(1733,62569327548896197049720968),(1734,9445746396615620960409),(1736,436900845264027665),(1738,16644890678),(1739,77379554490089513927573649),(1740,14093884486097461321759),(1741,16644497534),(1745,9408960997608909955229),(1746,9445872497402972487837),(1748,2576140874392338483305826174320684),(1749,16644866121),(1750,1117003218775326857),(1752,8818480529768602697864),(1754,626466878998967003451604852893),(1756,8264843959344669401113),(1758,1153060608197370013),(1760,125907235840133),(1762,139101711081605),(1763,126457259556905),(1764,9445872500151751557277),(1765,9445746389468392448153),(1768,38387195193892565865111583),(1771,1000293939048493144324409040928),(1772,633900261816956547207403921565),(1775,136902620463176),(1776,1842030526073356337),(1779,16644636713),(1781,15436677161),(1784,16979828883),(1790,15436677288),(1791,126457260539968),(1792,8117414157133615865989),(1795,1261089810957910024),(1796,15369642189),(1797,14905446626656480772125),(1798,8486204919017993150497),(1799,1585320400316006429),(1801,7379517332449589927959),(1802,139654688702590),(1803,936859236566245521),(1806,1139503074969452572),(1807,122113314174702019414515744),(1809,15089733919008555704326),(1813,125908846977045),(1815,114362699776135),(1817,8302034753246343700625),(1818,58337681405931763667296401),(1820,9371765736939972976680),(1823,314474551308705532734266056724),(1824,139653412798505),(1825,120410550632592),(1829,7637744768020833730696),(1832,139654687866934),(1833,11806479192865823432745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712964 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac4456812f1815 0x3ec1d7816102ce 0x122449880c910de 0x401880ad129e) (w 0x844bb8085109a 0x582064c7130eea 0x26b42d08bed134a 0x3ec65d89190d12)) (q (w 0xc4056899f129e 0x25dc042884d0002 0x1ecc38980710042 0x2ec2ae888e82af) (w 0x380406188070256 0x8c42a6852f0026 0x2094284824709b6 0x16842f08ced0bca))) (q (q (w 0x2a0465283d5135a 0x3240ab886f0b26 0x2b44cf894f0f66 0x2664038869d005e) (w 0x2134065803101ce 0x2340108977010a 0x4c0638db48187 0x2bac10d81e91232)) (q (w 0x223c1f081310c92 0x1fdc39d80bf0d62 0xf544d685a10ca6 0x27bc4e98593194a) (w 0x15b426181b28193 0x1cb43e9878f0ce6 0x1efc3dc82e5136a 0xe4c4a08675072a)))) (q (q (q (w 0x194c35a8b8917da 0x1c8434489ad0b42 0x2c37189190ee2 0x4c409589a50dd2) (w 0x267c4a7812f024e 0x194c05f400b883e 0xe845a341578b42 0x55c4d68a0b0d12)) (q (w 0x21bc07d800b0046 0x4056824b0192 0xc4073899900e2 0x25dc042884d0196) (w 0x27bc4e9808d0042 0x1da412e400b8186 0x29ec3df83391c1e 0x1c5438e830b060e))) (q (q (w 0x3ec1d78b1b167e 0x30c0ab8d9a811b 0x25dc06580e71332 0x213401880710042) (w 0x38ac04040c9810a 0x20406489188103 0x2b44cf894f0046 0x39c4cc80710002)) (q (w 0x24c401089770196 0x21442680310016 0x844bb81690047 0x1df2040c085109a) (w 0x194c19786b515be 0x2044d685a10193 0x4bc09389a50dd2 0x27bc00589310046))))) (q (q (q (q (w 0x2b44cf894f0186 0x39c4cc80710002 0x32c018802112ee 0x2132005c085109a) (w 0x844bb808502d2 0x21bc2c98d048047 0x358c0b0808d01e2 0x17943df871d0046)) (q (w 0x2b44cf86011282 0x253c0008a5d0dd6 0x32c073899908ee 0x844bb800b0b32) (w 0x2134018893100e2 0x5a43c44023810a 0x24c406489ad0046 0x1bac4f780ad133e))) (q (q (w 0x253c0008a5d0dd2 0x39c4cc89d308ee 0x2c2cc80cb0062 0x2134038802112ee) (w 0x38d42964023810a 0x125447284f106c2 0x11b416e8bcd0c46 0x4c42a083fd1232)) (q (w 0x2fc33a869b07c2 0x194c3fb8b890e76 0x176c4d685d10ba6 0x27bc4e9859912ee) (w 0x32ec07c4081883e 0x21bc5f687bf0e3a 0x1db40118081194a 0x11dc52e86eb0dc6)))) (q (q (q (w 0x253c230824b13a6 0x401780ad133e 0xc4073899900e2 0x25dc042884d0196) (w 0x600585990042 0x136c2ba854d0025 0x3412011c69d033e 0x5400680230242)) (q (w 0x158c04281c309ee 0x209428185090f0e 0x178457e8ced0bca 0x2c2cc80010f66) (w 0x32c010897701ce 0x2b4017803100e2 0x2144a7884d133e 0x289410f87308003))) (q (q (w 0x20341d7883311ae 0x32fc21382b50c42 0x233c2ff8e3911d2 0x2344105867f11be) (w 0x3a2005c8e5006a 0xafc18187bb074a 0xfc425887ff084e 0x19f447486531b32)) (q (w 0x19fc46f88d311c2 0x239401a88d10416 0xfd200ac8790b46 0x44c5a740218b4e) (w 0xbe08e88e48047 0x2dca038c68111c9 0x1a4c37a86b70fe6 0x100c24388568103)))))) (q (q (q (q (q (w 0x20cc34188cf16f2 0x194c349803511a2 0x236472867f11be 0x233c201811905c1) (w 0x19fc46f86830446 0x234472803511a2 0x26e41d88486811b 0x239401a88d1011a)) (q (w 0x23647288170d3a 0x6542f9851b08b9 0x23460a86cb0b0a 0x236472867f11be) (w 0x6542f9851b1bf9 0x2b6472867f0d96 0x17cc2dd86c511d1 0x237c71985271372))) (q (q (w 0x239c01a88d10cfe 0x26dc54288168187 0x2b4473802f0186 0x1c446c803511a2) (w 0x7b4046887911ca 0xfac09c89ae815b 0x8bc42b829b0187 0x7b405688330582)) (q (w 0x1c446c803511a2 0x2b6046887911ca 0x185c4dc852507a1 0xfc42588427136e) (w 0x23645ea88010efe 0xd446888e700e2 0x12ac21140c991ca 0x1b1433688e90192)))) (q (q (q (w 0x2b42fa85f70d96 0xd4468867f11be 0x23443c88e50bb6 0x2f541f88c0e815b) (w 0x215c4dc81f1102e 0x2b42c2858711ce 0xd4468808d10f2 0x23603888d911ca)) (q (w 0x52056c68311c9 0x325c400877f0016 0x23a446c867f11be 0x23446d807116ca) (w 0x23442ff80ad1c72 0x11470e88e5006a 0x2e472808d11b6 0x233c00582b51065))) (q (q (w 0xd4468867f11be 0x19f4474807111b2 0x1a0c472808d11b6 0x1ac46d400b91ca) (w 0x2b446782b50b6a 0x19f425a883311d2 0x237c44b8461010a 0x236401a88d10cfe)) (q (w 0x2394005859900e2 0x239433f88df0846 0x19ac0714015805e 0x1e844f687c70662) (w 0xa043b386f513b6 0x2b6440087f90ff6 0x23a471c8693137e 0x166403888d911c2))))) (q (q (q (q (w 0xec433f88df0016 0x239c472803511a2 0x19f44678323002a 0x23940ae8683063a) (w 0x234447188e8805f 0x23940058599006a 0x20cc03888d9119e 0x19f400a88e7005e)) (q (w 0xbe472868311ca 0x236c01785e91951 0x2c4728015008a 0x560f188e48017) (w 0x5446e800b08b9 0x2e472867f11be 0x264a00ac0c500c9 0xd44ce861f1952))) (q (q (w 0x16144d6867f003e 0x28ec3ea402f8912 0x29245e6866103ce 0xbe017867d1186) (w 0x1f9201ac623108d 0x32a42c286cf094e 0x15ec69b40458b0a 0x146c2ec85fc80cb)) (q (w 0x1942c286cf02aa 0x172401786b3008a 0x7b41d08756805f 0x1abc11483490992) (w 0x1b3c2c282430b6e 0x2f343cd82fa808b 0x13245d8842f086a 0x8a40f683230692)))) (q (q (q (w 0x22c42a540658022 0x13cc277806519e6 0x363402285f309ea 0x1b3c2c28243046a) (w 0x1162c2853701e2 0x25da032c5bf1b2d 0x323a035c9671942 0x1b3c3a182430866)) (q (w 0x3634022884d0b0a 0x2a022c6cf0b0a 0xda46fe407186f2 0x23601789670cfe) (w 0x1a041cd8d371b55 0x2b6022808d0d9e 0x1b946d5837b0e85 0x28646fe40c5811a))) (q (q (w 0x32601786cf0cfe 0x353c11d8a010221 0x188431689990fa2 0x3242c4862f12ee) (w 0xbc367841f018a 0xbe056808d008a 0x30415d4045913e 0x3172016c4a7005a)) (q (w 0x36ac2c284890d96 0x209453e8a8a811b 0x2b6185830f0016 0x149416a82d90d61) (w 0x30a060c0dd01aa 0x5bc5a440c383e2 0x1ab45c386ae818b 0x4a41fc89d68193))))))) (q (q (q (q (q (q (w 0x35ac57740e383f2 0x39e1fb89d513de 0x2c045807f12a1 0x44617e830b01aa) (w 0x4765fc89f117a9 0x15ca090c6230015 0x1a8a0b4c74f0f5e 0x1f7c005416f96a2)) (q (w 0x31e06385008307 0x24320c5c67b0d21 0x62c4a54195932e 0x65e13389f88317) (w 0x27e433d8267067d 0x6a64a5867f12e2 0x65e33f819712e1 0x25c430d860912dd))) (q (q (w 0x6a435381970cfe 0x6520c5c94b0316 0x62c01d88410d06 0x65e341890c832b) (w 0x494230827f0a69 0x25b430d896f0422 0x654492895b003e 0x252c33e897b0316)) (q (w 0x19fc4b8803b1082 0x19fc4b88621032e 0x134c0428854803f 0xfc1a1412585fe) (w 0xf2c08c82ff184a 0x664077403f824a 0x240422981a106e2 0x5241e582c10fc2)))) (q (q (q (w 0x165a077c11905fe 0x1542ad8901079e 0x32640bc86670476 0x133c08c82ff029a) (w 0xfa02ac2c10796 0xf2c02a80ef08d2 0xa9c005403f8076 0x3be0d0834680ab)) (q (w 0xd0a092c2670015 0x20c4034107820e 0xbfc369849e8293 0x5361e782211186) (w 0x21bc104856f0c25 0xf3c4d581a1007e 0x534412418b935a 0x230c1bb840d0316))) (q (q (w 0xbfc480414d8bb6 0x2224436890e8317 0x21bc2b78902832b 0x65e3498919111e) (w 0x65601f8195130d 0x326429986ed100d 0x66617f823b16ee 0x180c188851f07dd)) (q (w 0x114439c82710a72 0x24e424f82f70f6e 0x14fc0ad801b0766 0xdc41bb81a1007e) (w 0xbfc0bb8c990316 0x6e17f80050476 0x2be45668c990139 0x6c0d4c23b05fe))))) (q (q (q (q (w 0x6640d4401b8332 0x17b401680128353 0x22461282c11386 0x440d48af908a2) (w 0x68417f801b086e 0x8ec0c5837106ee 0x2b340a4401b8332 0x66417f8af9001e)) (q (w 0x2144be400f8036 0x263c042862e8037 0x1ed44ed86a50c7e 0x15bc2d1802d94e6) (w 0x260c437888f104a 0x111411b8143063a 0xe8401f82ff1472 0x3c1e7807d0342))) (q (q (w 0x62c3f08377080a 0x20942b7802c8113 0xe8418e898310de 0x3c1e7807d0342) (w 0x16641b889531272 0xecc04482f50d7a 0x62c1bb87e1080a 0x5340c9888e805b)) (q (w 0x14641048919135a 0x20941e7807d0ade 0x2260d0831d10de 0x3c044831d1305) (w 0x18ba016c18b005a 0x50c11b831d012e 0x260a016c00f005a 0x44c74089829a)))) (q (q (q (w 0x3c3598194812f 0x261c36389828293 0x526007802d0292 0x168c09c856f0e1d) (w 0x1b1c447891910de 0x1f40d083a1007e 0x5240c5802d079e 0x12a43768dea8293)) (q (w 0x50c0058c9910ee 0xfc29f843905fe 0xb400786d30cfe 0xfe0c583cf0292) (w 0x32640be8acd0139 0x10e417f883b000a 0x50c016803f0316 0x1a4c6cd400f801e))) (q (q (w 0x3c0c583cf00fa 0x22414b888e805b 0x1fc43dd868902b2 0xe84437802d0d46) (w 0x1f45a7800f06ba 0xb60c581a1079e 0xb401fc683001d 0x2be2016c03f1306)) (q (w 0x52c40382ff02d6 0x5dc016800f0282 0x3e016823b05fe 0x2a016c2210855) (w 0x464007403f8106 0x25a404288ca801f 0x22633f899b0c42 0x22204ec6211225)))))) (q (q (q (q (q (w 0x8c43340898706 0x1fe44ed8aa90d3e 0x3c30d897d137a 0x21432980890d26) (w 0x8e340803b002e 0x2aa4433822d16a5 0x25f44de87f913b6 0x1a0401d80230c7e)) (q (w 0xdf40078085002e 0x40a011c6530112 0x25444288190eba 0x14dc0be813f0ac6) (w 0x8b433381130066 0x1eec554860710c2 0x257c3fc87ff13b6 0x3c31085a1137a))) (q (q (w 0x18f4011865306fa 0xea019c0890c7e 0xce01981038d02 0x50e3518b51066d) (w 0x1b440a4c62112b9 0xce01180331432 0x44c0a6c62110c1 0x1a7c1de85630a6e)) (q (w 0x3c04487e70d42 0x514548888882d7 0xec04189bd1436 0x42408b8681100e) (w 0xa54044837d083e 0x4fc00b88888107 0x19c464c8177100e 0x5e1be815d049a)))) (q (q (q (w 0x5c0c5c5a10205 0x5ac4f789a90106 0x1a4c32980230066 0x16bc08140178112) (w 0x5ac4f789a9002e 0x22434980230066 0x276c0b787c6802f 0x214485402394f6)) (q (w 0x5c09040339222 0x1cbc08b8478802f 0x12241be882106ca 0x20e33f888d0442) (w 0x2a090c56f14e5 0x25fc031c0630c52 0x1eec4e080830242 0x2fe43f387f113de))) (q (q (w 0x224007815d077a 0x262424486831226 0x20e33f8017010a 0x22343c6856314d5) (w 0x2b1c08984791932 0x20c434822d0cce 0x1a0c489808906fa 0x19fc00b80851312)) (q (w 0x18c0c5897e8107 0x122404289890106 0x20e00b867f02ba 0x1fc43dd86390205) (w 0x2240078aa90ade 0x5c33f808312c2 0x4fc5d387a88107 0xdf40898c990cce))))) (q (q (q (q (w 0x5c0418869045a 0x1f8c4ec41038cfe 0x48c081888d07f2 0xdf404188690cce) (w 0x244c00783230112 0x20e00b867f0d06 0x5c0418a9112fd 0x15bc35240178cfe)) (q (w 0x341c6bc4083877a 0x22ec348809b0876 0x5c720408992d6 0x40e005867d0cfe) (w 0x19fc090c6211339 0x22400b816b8cfa 0x5c0ac867f0692 0x226081837d0cfa))) (q (q (w 0x22433e80171ca1 0x259c3458b48802f 0x40e31089668113 0x5be35584390d61) (w 0x27aa0c5c2a30015 0x19fc4b8419396c2 0x82c0ff8852832b 0x31bc6dc88428333)) (q (w 0x21bc101884c8353 0x6b631b86308357 0x38ca0d7c21913f9 0x89c03241b18b0e) (w 0x6ce33f840680cb 0x9b20dbc67f152d 0x2941e141c38022 0x66119801883c7)))) (q (q (q (w 0x10a20f3c3b10e81 0xec471f41eb83f6 0x4ce112813283ef 0x3820fdc51908c9) (w 0x89406940e183f2 0x83610c845e81a7 0x2a10cc32305bd 0x8f6348822986fe)) (q (w 0x2a123c3190015 0x984005424b8636 0x94e189800a849b 0x2a12ec31f0015) (w 0xdb4005426186f6 0x9b618a800a84cf 0x2a04ac0950015 0x26c00540998132))) (q (q (w 0x23e047800a8137 0x2a045c08b0015 0x21c005407f80fe 0x996132800a810f) (w 0x2a137c3670015 0xa14005427186b6 0xa06143800a84ff 0x2a142c2890015)) (q (w 0xa340054287851e 0x98e131800a8513 0x2a134c2690015 0xa6400540938126) (w 0xa2e145800a851b 0x2a147c67b0015 0xa940054297853a 0x2e150800a8533)))))))) (q (q (q (q (q (q (q (w 0xe0214dc2950715 0x18cc25c4295852a 0xa86092860a853b 0xa8e49480851245) (w 0x144238807317ed 0x58c013833480a3 0x46c00e402781fa 0x37c05b8525100e)) (q (w 0x3562c380d501b2 0x19fc42380171255 0x21bc1ea893081b3 0x387a152c2090426) (w 0x9b462742a7955a 0x37c02980da8557 0x36e16580ee80a7 0x263c31e8ce90285))) (q (q (w 0x3be3498bf90d42 0x201a0a1c08f198d 0x52e63d817b0296 0xafe0a5803f100d) (w 0x24e0498087100d 0x257416ac62112fd 0x25fa16ec67f05b3 0x86216fc67f0c36)) (q (w 0x19043c7874b17d2 0xec435186a50d2a 0x1644233853c8433 0x120c143861885c3) (w 0xbd61348b5685cb 0xbfe23088ab0a41 0x1c601f80711435 0xd1a181cc6d0295)))) (q (q (q (w 0xb0208ac11504ca 0x1b5c348430d8d52 0xc4e127800a8623 0x261a18ac1250685) (w 0x21941d782b30cfa 0x201a18bc017124e 0x164c0be8c9915c6 0x219417681131be2)) (q (w 0xacc1d883af130a 0xbb600b892710da 0xbc602a82f10315 0x26c33f853f0609) (w 0x44c18b430585ba 0x5e40f680f10f62 0x243c178805f00ae 0x8a433f818b0d06))) (q (q (w 0x21416e40578136 0x26144f98888862f 0xe842b186a90f7a 0x46424782c102f2) (w 0x7b407882ec8633 0xa4c0a2842b02f2 0xb2443682991112 0x261c18c8273055a)) (q (w 0x19fc48783170cfa 0x26c1148017124e 0xb741828057047a 0x187c00d40578d06) (w 0x22fc02b867f12fe 0x6e33f897f00ae 0xc5202bc2470531 0x62a0a2c119144a))))) (q (q (q (q (w 0xeac2104293849e 0x6e00d8982855b 0xafa164c07f18a1 0x8ec32383630286) (w 0x226c2df8012857f 0x17dc2bb851a85db 0x16f417543058bf6 0x1822175c9c9060a)) (q (w 0x201a18ac64b04c6 0x25b218bc03f011e 0x378425243198036 0x2a405d80128637) (w 0x4a029c05301ba 0x14c05dc5250a3e 0x9bc563814a80a7 0x1a920a5c22f0136))) (q (q (w 0x2a18fc78f0c82 0x9746ad432b84ea 0xd0e1d088210673 0x15612e809900a9) (w 0x392c16d84cb0a51 0x210a1acc0a701be 0xe8419c435b8632 0x5f409f831686bb)) (q (w 0xd86143800a827f 0x201a1b1c5a31991 0x133203fc07f0116 0x9cc14b43678462) (w 0x21740f9887e86d3 0x3940c241998332 0x2992072c1db03b2 0x29920c2c65907f6)))) (q (q (q (w 0x862d3802119b2 0x12846d485a50311 0x1dfc37a82bc8313 0xb8c39980e483b3) (w 0x196c0c28c1b1002 0x17144b340e58552 0xaa6310883e830b 0xc6c42542bd908e)) (q (w 0x1e3c19383251466 0x186c04b896685c7 0x1a2c04bc9991692 0xace1d782b28637) (w 0x23da192c6810635 0x23ec4b441298252 0xc1c014892e86d7 0xd3457388ef07c6))) (q (q (w 0x1d9c37a891f085a 0xa619183b10efe 0x2662094c3230251 0x44c42343078c4a) (w 0x44c433434d90d2 0x32a461a436d908a 0xdde341891086e3 0x201a1bcc3c912fd)) (q (w 0x8cc7258053014a 0x2a4009405380fe 0x8cc6a9805301be 0x984348405380fe) (w 0x37e1368d328153 0x25fa119c6231869 0x3ac0e7437b8c46 0xd64053807f0396)))))) (q (q (q (q (q (w 0x97419c840104c6 0x1162075c0110462 0x21d44df402b8056 0x276c4f78b731896) (w 0x72e34987b50f66 0x3804052808b0265 0xcd2045c0110436 0xae22c802b01fa)) (q (w 0x116022803d1231 0x445ca82470801 0x1a4c2d38c488267 0xcd631389668463) (w 0x1d221becaa30f8d 0x2a1a1bfc3ab0776 0x98c16d43818002 0x4415d42db814e))) (q (q (w 0xe0e008840c8577 0xf6a1c2c011162d 0x441d943898022 0xe360088b8a8717) (w 0x2f321c9c01116d1 0x441e343958022 0xe7e0088dc88737 0x25321d2c0111b49)) (q (w 0x443ec43b38022 0x34e00880d28787 0xbca1e3c0110829 0x4429042f38022) (w 0xf2e00885b08793 0xc5a008c01105fd 0xe0c22042ff8212 0x5dc082831687a3)))) (q (q (q (w 0x71415d410582f6 0xd620e2c0df0712 0x7141c4824b049a 0xf42052c0a501be) (w 0x37e1c2821b048e 0x97419c82db0705 0x241c580881104c2 0x189c4c441c58c7a)) (q (w 0x19fc6f5424d8c42 0xd6630d897c85b7 0x2622067c3af019d 0x211c4ce899b025a) (w 0xe2604c85b8825b 0xd21e8c61b10d1 0x188c4c443db8cfe 0x2234275886887c7))) (q (q (w 0x1f9c3a980ee87d3 0x2f417d8651017e 0x110c1d0838d050a 0x33b410d882504ba) (w 0x20f40e5888f07c2 0x253c19184e30262 0x18844cc85a1133e 0x36544b3832512ee)) (q (w 0x15942b5856f10de 0x26643e889ab0da6 0x25dc4d685db0c42 0xfbe426832512ce) (w 0x1d4c32184e7139d 0x15c4451825f0bba 0xc8c34980fb0ad2 0x3f413c43f5877a))))) (q (q (q (q (w 0xe845fc82550fce 0x1a4c41e83e10886 0x34a13cc63f0262 0x38246ab40d3837a) (w 0x18620dec5fd0bee 0x390c295871109de 0x381a1fdc8ab1c12 0x355c39b82e10e26)) (q (w 0x30c41fd85f50b32 0x201c436888f0262 0x14a170c9a10b66 0xa1c170825d0a8a) (w 0x268466b85b3100e 0x21bc436888f0ac6 0x260c02289ab07ea 0xc944bb89ad12ce))) (q (q (w 0x283c227894f133e 0x2134192897710da 0xb864d6893107de 0x24644b3868d1691) (w 0x259c31682e107df 0x26ac3e8809685c3 0x9e21fac32512ee 0x33b410d882504ba)) (q (w 0x246427181cb111e 0x263c04b86110d1a 0x15bc369886f0002 0x176c2d085650ad6) (w 0xc944bb899f129e 0x32a13cc9ad0d3a 0xffe50e83fb8d3a 0x18fc349825f1b29)))) (q (q (q (w 0x151428d425f931e 0x16642d78a45111e 0xba2200c235135a 0x2ac0c688a703ca) (w 0x342c6ab87d50362 0x15840c9888f07c2 0x1a4c19289770262 0x3654055cca3046a)) (q (w 0x253c38484b70802 0x158c1928977133e 0x6364378983135a 0x7966318ad717a5) (w 0x1bd44ed8c0d02d1 0x20043fc83f707e6 0x19542d68c4b0326 0x2464098818d093a))) (q (q (w 0xfec4c7825f0d1a 0x1a4c1928977133e 0x9e41ff8999135a 0x213417083f51262) (w 0x170c71782e882d3 0x1a3448c80ab08b6 0x15a42d4851b10de 0xffc4cc81690a9a)) (q (w 0xc944bb82791306 0xfd44988563109a 0x2a1a0b4c9ad05c2 0xb841fa816907f6) (w 0x3ec17188a282d3 0xcba0c6c3b10406 0x1c24101818d1462 0x74c6ca418d8e96))))))) (q (q (q (q (q (q (w 0x12fc63387f30ece 0x253c2a785a1031a 0x25dc4d68693133e 0xcba11ac32512ce) (w 0x6342898211145e 0x33406a418d8e96 0x354c03f88a701a2 0x26fc316882507c2)) (q (w 0x37643bf89ef115a 0x1f9c6ab821d02a2 0x319c4c1886f0fe6 0x12dc25f856b0ae2) (w 0x315c44786930ac6 0x238c48c89670762 0x312a066c32512ee 0x274c4f785411ae2))) (q (q (w 0x6f44c78bf90fce 0x107c34e86d50512 0x223c4718919043a 0xf72068c9ad18ae) (w 0x11a430682d1006e 0xde2458807065a 0xd5c1f088d51ca5 0x263c01b829102a6)) (q (w 0x544068829b0c52 0x15444c1886f043a 0x3340c685650ad2 0x253c11a88e31232) (w 0x315c4478563133e 0xc944b389770762 0x1a7436a8cd7109a 0x26b40b483f5083e)))) (q (q (q (w 0x24643468096806f 0x1fcc3b381d3019b 0x32c4c78bf901a3 0x25dc4d683b10d3a) (w 0xfd44268037064a 0x18b437c403782d2 0x151c2a0804b0cf2 0x259c237850709da)) (q (w 0x32c1928977129e 0x1e840598b9f131e 0x1fe43fd87fd13b6 0x19542d680811896) (w 0x1a741d88693006e 0x267c4a7816907ea 0xc944bb89ad109a 0xab409583fc806f))) (q (q (w 0x2dbc07e80730f8e 0x1d1c3b782ef137e 0x85428b848c8097 0xac0288a33072e) (w 0xd446a0870d1146 0xc8c0988c6307ee 0x16bc316868d1232 0x1c743b389990096)) (q (w 0x27bc4e987f30dea 0x1e0439f87ed0f16 0x253c3a387350f1e 0x259c3f384e7133e) (w 0xcd41928977135a 0x1fc43dd8639109a 0x26b41fa86930d46 0xc944bb8967006e))))) (q (q (q (q (w 0x3d4162814e8057 0xfdc57383f301fa 0x1314191837d18c6 0x2b6c34684571232) (w 0xc944bb899f129e 0x1bd43b387ef0d3a 0x26b434986a30fe6 0x259c2868641096e)) (q (w 0x4c439b404b931e 0x26b44bb868d1232 0xac313804a80a3 0xdc1fa884d1332) (w 0x195c0f2402b92ce 0xeac2d689d1139e 0x29b4625404b8776 0x1cc32a837f089a))) (q (q (w 0x64c38989cf07ee 0x2464098804b00a2 0x25dc4cf894f0d1a 0x259c4cc89ad0d26) (w 0xfd442683bb064a 0x10c24540518056 0x39c1a8853714c6 0x1a3448c83230262)) (q (w 0x1a4c1928977133e 0x161c1dd83ab135a 0x18b44cc83bd10de 0x260c3f987670fce) (w 0x1a7c3f887bb0c72 0x259c4d686930c82 0xdc426832512ee 0xae015805107ea)))) (q (q (q (w 0x170c2c389d10155 0x3c44c183f304b2 0x39c51e8c6315ce 0x25dc4cf894f06fa) (w 0x32c4c78693064a 0x97c4378d950d3a 0x1bd43b387e7109a 0x32c4c78b710fe6)) (q (w 0x1464d686930d3a 0x2fcc0258cd90539 0x27bc0288d950776 0x2dc43f987e70ece) (w 0x267c4a780cb131e 0x1a741928977109a 0xfd401b89ad0d26 0x1004055404b9332))) (q (q (w 0x246451e89830b0e 0x25dc12f886f0d1a 0x32c4d6884d064a 0x1f9c25b83f50d3a) (w 0x26b434986410d3e 0x12c4cc83f5006e 0x1bda015c9310056 0x1c7c370818104ae)) (q (w 0x4bc1fe87070ed6 0x26fc17783910262 0x15643e785ab14ba 0x1f9c37a89d313de) (w 0x1a4c4cf894f0fe6 0xc944bb852f0b52 0x1e7c124837e8097 0x4c40c987cf07ee)))))) (q (q (q (q (q (w 0x14bc2d486930646 0x18ac3518d9500a3 0xdc426899f0096 0x26b44cc83f50d26) (w 0xae19289770056 0xac025c611012d 0xec40688afa8057 0x26b401b83f50056)) (q (w 0xae426832512ee 0xaa01bc6851331 0x23b2015c9990d0a 0x29ec38d87a5004e) (w 0xa62039c75f0eca 0x12c015408184ba 0x12947118a4c8057 0x2092055c5810a0a))) (q (q (w 0x14e17e830f00a6 0x2ce5d289bb18d5 0x32e10d838d0879 0x19141dd8cc114c9) (w 0x4c46808161195a 0xfcc1fb85a10d26 0x1e9423b40d1927e 0x1d3459486e90eca)) (q (w 0x18543f38753058e 0x1a4c19180fd01ea 0x24fc1f983f70b42 0x274c4ff89b281ab) (w 0x39e38a871314f6 0x1ecc0ec8b3d19c5 0x172c519859d0f7e 0x8442d080e702ce)))) (q (q (q (w 0x1874093812f01f6 0x2bec4ac86a081cf 0x196c180412f8d26 0x1b8c3748749167a) (w 0x11fc00a406f80de 0x1a6034806e802b 0xcc42988783115d 0x150c48c86570666)) (q (w 0x274c34680bf13d2 0x11cc3df87b30dea 0x16844cc87e90bca 0x25dc4a789ad0c42) (w 0x1be4b38513064a 0x104412983950881 0x2fe3618a390442 0x2fc44787c9006d))) (q (q (w 0xac500806f029f 0xc944bb89ab1262 0x201a037cde712ce 0xa1414382bb0322) (w 0x54e17a86191666 0x18646a8828d02e5 0x54e11082f502a6 0x168c4d680bf111d)) (q (w 0x1cdc55741678b42 0x26b431089990646 0x5a64b3832512ee 0x14ec43782a51399) (w 0x2542b181a5104a 0xc543d981730c72 0xac17a87371aa2 0x18844cc81ed1356))))) (q (q (q (q (w 0x36ac078832512ee 0xac4d5816702d2 0x259c1928977135a 0x24641448bd082d3) (w 0x18844cc802b02d2 0x1f6c0b9416992ce 0xf542c98095021e 0x246443788250226)) (q (w 0x223c43681f303fa 0x26ac01589ad02d2 0x43e0f6832512ee 0x329405f8d4910dd) (w 0x424143880682d3 0x54e17a81530c32 0xac4d58169021d 0x2b2c27d805c821f))) (q (q (w 0x1bc500810e80bb 0x1be6f3802b1262 0x281c0be81171aa1 0x31ec0ad410f8442) (w 0x140c11b872f1322 0x1ecc6b385e5104a 0x25dc0b380970f3a 0x43c44783f90692)) (q (w 0x152208bc9ab0136 0x271435d82751ae2 0x27544e989ef06aa 0x10ec21a86ae831b) (w 0x9cc169816e8323 0x158c62f81910366 0x8dc437882514e6 0x59c000815d045a)))) (q (q (q (w 0xac49889ab1402 0xcda0b7c32512ee 0x254407882870526 0x5bc63d817d10ee) (w 0x59c0c687530f66 0xfe4191834912ee 0x26c500810f111e 0x24c419289ab00de)) (q (w 0xe520b3c0970056 0x135c2ab8d0f081e 0x18445a8c210b1e 0x5ec63d887712a2) (w 0x1864d5810f0002 0x5be4d68685012d 0x1ba0b3c0cd02ce 0x65a037c1670702))) (q (q (w 0x36aa0b3c221045a 0x2774385418d85ea 0x2020c8c56f1552 0xd54412808184ea) (w 0x20040e587671ace 0x2bcc4e083f90ad6 0x253c0b98d51111e 0x44c0c68455133e)) (q (w 0x259c289819110de 0xd240b383230b42 0x65e015832512ee 0xe1406f82530719) (w 0x27045108b4281bf 0xac0cb8095104a 0xc944bb85a112ce 0x1f6c09983ca832f))))))))) (q (q (q (q (q (q (q (q (w 0x223c0cb822d1232 0x6340c8886f01be 0xac35985a10da6 0x176c19289770d3a) (w 0xac500816f12ce 0x1a8a099c93100de 0x1ecc4ed89d318fe 0x31f20c6c70b0f6a)) (q (w 0x20942b780830a32 0x7b4116823710de 0x35c41241978056 0x178c539809f0a06) (w 0x1fc439687bb1106 0x15bc0f980830fe6 0x44c0ad886f00b6 0xc0c0bd8c7b01e2))) (q (q (w 0x18fc2d1819702fa 0x4087898f111e 0x26c19289770056 0x280403789310266) (w 0xe046f3805b8056 0x31cc4a8405b80b6 0x43c01680911aa2 0x4e407c402d8442)) (q (w 0x1be4d580bf111e 0x110422282530729 0x7842af8c2c8107 0x1a9c17c865f03d2) (w 0x13f40f44091872a 0x24421e894309fe 0xe0c02e81530106 0x1766d58221062a)))) (q (q (q (w 0x18844cc8139111e 0x48c4d5897700de 0x259c192802b0bb6 0x27e18b81728123) (w 0x18844cc80911b29 0x280402d893112ce 0x37c43740918056 0x26b436985a10322)) (q (w 0xc944bb869d0bb6 0x177c0238b7481af 0x61406b40478a26 0xac500809112ce) (w 0x4e41f740919262 0xc944bb8091111e 0x4e4066409180b6 0xc944bb810f111e))) (q (q (w 0x24406fc02b0136 0x16c498802b1402 0xe044b3862d00b7 0x139c3d9405b80b6) (w 0x15b42b385e50e96 0x144c2d081a71c16 0xac6f38a008123 0x159c1fb818881f3)) (q (w 0xee404881a70ada 0x24628985a10752 0x27a087c2f50f59 0xac0898a511aa2) (w 0xbdc25783668267 0x5cc1ce82bb033a 0x25412e8339014e 0x1ecc6b34173845a))))) (q (q (q (q (w 0x5cc09c879d104a 0x43c099888f07f2 0x8b408981cf0392 0x253c2b1809110de) (w 0xe84498802b133e 0x3e42d085db00b6 0x259c4d6832512ee 0x11b40a98daa8123)) (q (w 0xac05a85470ca2 0x16844b386211332 0x25dc4f78b2b111e 0x172087c9d3064a) (w 0x2cac447810f0246 0x3e43d989d313de 0x176c49886211332 0x259c04886390056))) (q (q (w 0x1761928977135a 0xbcc0898b6715e5 0x111c437888f083a 0xef40b380d70882) (w 0x144c02e89ab0da6 0x16c1d089310056 0x259c1a480f90bb6 0x259c31683ef135a)) (q (w 0x1bc0b4814e80bb 0xac07c862d1356 0x24c4192897712ce 0x2ecc15d406f80ba) (w 0x104421e8253048e 0x21bc116805d0742 0x24c402d806f077a 0x752048c02b1402)))) (q (q (q (w 0x1efc53287330162 0x20940fe83630a0a 0x7240e7817f02e6 0x158c2b2856b0226) (w 0x176c4b3899f129e 0x2c644785a3045a 0x1ecc4e9806b006d 0x246409c80b10e16)) (q (w 0x1744b383a11262 0xef443783bb0756 0xac500805b00de 0x25dc048888f0b46) (w 0x18b402e8689064a 0x2ecc437405d92ce 0x94c12383bd0576 0x280405f843d1356))) (q (q (w 0x104401582210742 0xe0402e406b9262 0x168c447806b00df 0xc944bb85a1135a) (w 0xe04500406b80b6 0x1740158931005a 0x20940fe8116805b 0x37c192802d111e)) (q (w 0x24c402e802b1402 0xda2048c9ad019a 0x10f40ad841d00be 0x974397887718f6) (w 0x3341a48091046e 0xe844988a010136 0x4015802d00b6 0x4543805d064a)))))) (q (q (q (q (q (w 0x1eec539405f80ba 0xf841aa88250eca 0x18421f8275046e 0x21bc500809b052e) (w 0xb4c5058563194a 0x300400080c9059a 0x26ac36186891232 0xc8c09c8a871262)) (q (w 0x402f86891232 0x17402d83a10056 0x223c035832512ee 0x26c0b6402d805a) (w 0x21bc116805d1402 0x24c402d802d077a 0x33a016c06f0056 0x201a02dc20b145e))) (q (q (w 0x13bc27882770732 0x9b414280dd099a 0x2f410f8095014a 0x164c089862d0766) (w 0x48c412805b10de 0x1b746c88999111e 0x259c310851312aa 0x26b41f685a10056)) (q (w 0xb419289771356 0xc8c026405d8bb6 0xf343f2404d87da 0x263c026886f0b26) (w 0x253c36c805d0002 0x107c2ed802b133e 0x26ac4d685a1005a 0x305a02ec32512ee)))) (q (q (q (w 0x28428580ff0d32 0x33c02d82b31832 0xfb42d0820b075e 0x17e36e813b026a) (w 0xfb402e83b111e1 0xb4015815d0646 0xc944bb89ad0b42 0x27a030c3ef00bb)) (q (w 0x9bc0a3821702a2 0x2f9439e406b8226 0x30841ab81df03ba 0x25444d5828b002a) (w 0x5e4437810910b2 0x168403587c30606 0x9bc1928977135a 0xac0a380610136))) (q (q (w 0x5ea00ac05d1232 0x51c00a8825043e 0x26c02e891904de 0xf0a00ac02b00c2) (w 0x21bc2c981131b8a 0x223c2bc84eb1356 0xac137809b002a 0x17448c89ad005a)) (q (w 0x187c027401580c2 0x19e42b6856713a6 0x23fc35f87750142 0x82c2d0830916f6) (w 0x3c4552404f875e 0x263c02788250372 0x267c10583af0002 0x12241928977135a))))) (q (q (q (q (w 0x51c016801500c2 0x5602e89190056 0x5440898dad02e9 0x544378217028e) (w 0x18402e89190056 0x26ac678886e802b 0x54447857909d6 0x564d6802d0056)) (q (w 0x29ec4d78d3f1a39 0x316c3a5877717d2 0x166c191820b1ada 0x93c195404f8b3e) (w 0x1860c2801480bb 0x96c3dd8e0f009d 0xc8c21688c70efa 0x3fc153406b875e))) (q (q (w 0xebc191804f0e96 0x2b9a027c59f0b36 0x1efc37a88f300ba 0x1ac17e804f1c1e) (w 0xc944bb899f129e 0xac030809b1232 0xa9a027c02d075e 0x142429b874b01e2)) (q (w 0x383c2f285630ace 0x1761d783230bc2 0x2b9c13a82fd0625 0x1dfc37a88f3085a) (w 0xc944bb899f0f7e 0xebc01580610136 0x253c027805d005a 0x44c78919133e)))) (q (q (q (w 0x36c2027c02d00c2 0x118c1f086bd1a1e 0x1f540918d511732 0x75c4d586db0b8e) (w 0x33c41e682170172 0x26c027886f0226 0xb400a841f0bb6 0x18a401580611232)) (q (w 0x13e0308001131e 0x164c35886f10399 0x26ac08983a102fe 0xed443781bb031e) (w 0x168c06183eb0272 0x25dc015804f111e 0xb448c8323064a 0x5f2000c0610002))) (q (q (w 0x29ba027cc95187e 0x75c3ea8d5108c6 0x223c08983cd0172 0x82c0ff882510de) (w 0xac00081ed0426 0x18400a802d083e 0x10b450882188003 0x1a2400a402d8762)) (q (w 0x1c461940018002 0x50c11d81d11aa2 0x564988a011306 0x1fe437a89db01dd) (w 0x25dc4d68b931002 0x1144d58323064a 0x171444780011306 0xef4015801512ce))))))) (q (q (q (q (q (q (w 0x44c180451356 0x2e4a02ec9191262 0x1b24175406194aa 0xf044c78061135a) (w 0x25dc00a888f00ba 0xac11d8919064a 0x24c402289ab077a 0x5643780011306)) (q (w 0xa6202ecc271305 0x52030c499118a 0x56015800100ba 0x90c1f28d530a55) (w 0x2e7202ec5850bfa 0x69441288eb0176 0x26ac27481f7040e 0x88c4cf889b00ba))) (q (q (w 0x25dc43780c3111e 0x44c183ed064a 0x31436a406b8056 0x107c4bb896700d6) (w 0x1ae4d68001064a 0x226c6e589c90fa9 0x2dc060406f8446 0x2ce417e830f104a)) (q (w 0x14dc62f80f1187e 0xebc03786d50b0a 0x21bc061888f0446 0xac192841f12ee) (w 0x26c4d680011306 0x246400a802b00d6 0x226407f802c80d7 0x81c18783e1160e)))) (q (q (q (w 0x26ac41284dd1a1e 0x1746a987d50ac6 0x226c45e85f71526 0xebc191899f129e) (w 0x30c44785c10446 0x44c1832512ee 0x98c195405d8056 0xf841e38aef0496)) (q (w 0xdcc41280b703d2 0x1d4c53d89d50eee 0x5d40788c3f11de 0x1b044d58919002a) (w 0x17546a882230b82 0x1be01580011306 0xac03781710a6d 0x11a4134804080e3))) (q (q (w 0x1bba048c1751aa2 0x22643bb802d01fe 0x2094103830f06e6 0x66c61f8091012a) (w 0x1c42b1893d09ba 0x88c1d7899f129e 0xac4bb80c3111e 0x21bc02e86c11356)) (q (w 0x1ac48c8325002a 0xc5a016c0011306 0x17540378d5118e6 0xac00089830446) (w 0x5dc0478d5080df 0x24f40cd8c3f0122 0x1b04227802d00de 0x30c447822300ba))))) (q (q (q (q (w 0x544bb891910de 0x44c1802b064a 0x79c3bb402d80d6 0x20940eb837301e2) (w 0x88c62f8d031aa2 0x25dc48c80c3111e 0x263c31f8325083e 0xac00089830782)) (q (w 0x75c5fe8d5080bb 0x24f42f6819b187e 0x26c2e082eb00ba 0xb424485951356) (w 0x21bc061888f0446 0x5420f89771232 0x40358983064a 0x90c632402d8056))) (q (q (w 0x2a3a02ec89b0bfa 0x37c44d083171aa2 0x107c02e86d5011a 0x1dcc2c3822f002a) (w 0xac0008983005a 0x24644bb89ad0eaa 0x2446d5405d864a 0x17043608399062e)) (q (w 0x161c4b3822f19aa 0xac08980011306 0x17f42638d6e80d7 0x2284029406f8bee) (w 0x1b044d587910b66 0xfac4ea877500de 0x174035888f114a 0x25dc2c387730226)))) (q (q (q (w 0x8bc19280151232 0xac0008983005a 0x2ee41da405392ce 0x16546b789ab0362) (w 0x1224117832512ee 0x44c1802b079a 0x1745c189ac80bb 0x1d943b387a51002)) (q (w 0x48c6a8888f114a 0xac4bb8ca3151e 0x17619280011306 0x265fc8abb0011) (w 0xb4029809b00b9 0x5648c80150056 0x88c6a282ff0605 0x4062402d84de))) (q (q (w 0x259c0c2832512ee 0x2f0c0c289ac80a7 0x209418780531356 0x9bc4bb83030472) (w 0x21bc0f883af064a 0xafc498802d111e 0x44c180150056 0x26ac5e18d9a80a7)) (q (w 0xc5c08480ad1796 0x21bc1d781f100a6 0x24c41a4832512ee 0x54016888f057e) (w 0x14e01580011306 0x4141818141062d 0x44c18053045e 0x14e015801504de)))))) (q (q (q (q (q (w 0x7b44478bc10be1 0xc0c11c8825061e 0xb449883af1b36 0x9bc1928977057e) (w 0x14c0a5886f0136 0xac00a80011306 0xb64b3862d002b 0xac31483c1131d)) (q (w 0xb40008983002a 0x26ac02289308003 0xae10384e8802b 0xb61de856f15c9) (w 0x19fc06c81311225 0x36465d891280a7 0x534434405d8cfe 0x55c709883e80d7))) (q (q (w 0x1c7402e806f8c42 0x16842f287bf0f66 0x2084310881880bb 0x246157899c80e3) (w 0x244c44680fb01c5 0x221204fc67f01b2 0x1884329890b0892 0x1f2204fc09f0552)) (q (w 0x26744b588930ea2 0x19fc035809f10a2 0x243c6018888813f 0x27c1ad898710ca) (w 0x27e0008325003e 0x25ec431819112b5 0x242c07389128143 0x1c07d82b3122a)))) (q (q (q (w 0x20fc02f8836814b 0x1c6ff80a51092 0x2474098861c80bf 0x21444ce896b126a) (w 0x7c16c806b00be 0x17e000867f064a 0x2c7c4ce804712d5 0x28403583bd0ade)) (q (w 0x11e000867f064a 0x218c4ad85130059 0x1d72016c5a10d26 0x7b404f805d044a) (w 0x19fc192801f00d6 0x2440008683083e 0x17a02ec0010cfe 0x40f6805d0d06))) (q (q (w 0x28202ec00105ba 0xb64bd8979005a 0x19fc2d0804706d5 0x244192802d0002) (w 0xb64016c0010cfe 0x7b4000867f00ba 0x87c0fd8070808f 0xebc2d0862107d2)) (q (w 0x19fc03580171bfe 0x11c192803b0036 0x16c520405d8002 0x174442821f0eba) (w 0x5c2d08dff09d6 0x433f801b00d6 0x24419280470076 0x244a023c0010cfe))))) (q (q (q (q (w 0x1c7465d805d8d06 0x144c44a85e50f7e 0x7c2d0867f0c42 0x383202fc001064a) (w 0x19fc035805f0c42 0x1c4c65d405f8002 0x20fc102806f1216 0x1ac02f89610d06)) (q (w 0x433f8325003e 0x17e000867f0122 0x20c1c983d30705 0x17c16c406f84c2) (w 0xb601680010cfe 0xb410282a91c19 0xb64000867f00d6 0x172016c0010cfe))) (q (q (w 0x19fc310851300b6 0xc9401d85a10002 0x400b867f1bfe 0x433f806b0242) (w 0x2ef4114836480b7 0xacc1f6862301e2 0x168410583af0002 0x290427583250076)) (q (w 0x37fc02d896112d6 0x433f806b002e 0x11c016803b0036 0x1884434401b864a) (w 0x11e33e8000805b 0x8a4027401b8036 0xc944f2404f812a 0xb202dc0010cfe)))) (q (q (q (w 0x87c027402d8cfe 0x28c162833680bb 0x1bf40c38003064e 0x1e6470789410e4a) (w 0x15bc1de820504a2 0x32241c885550b4e 0x1eec44181b51352 0x1fc437a872d13de)) (q (w 0x25ec55487f30fce 0x19fc4b889731276 0xef401d8841040a 0xc9400f89790ade) (w 0x1a0c00040038002 0x2eb433e800280bf 0xe00083250076 0x35b449a8a150151))) (q (q (w 0x1df43df8b4d1c1e 0x1c4c38d871d13aa 0x267400381311976 0x1c648e89a70cfe) (w 0x1c442880850a29 0x166c2cf85a1133a 0x251407440718cfe 0x1c7417389ef0f7e)) (q (w 0xee441889d70e26 0x28140988cbb0752 0x55c389408381f6 0x188c03b409182c2) (w 0x19fc48989070d9a 0x19dc67540778002 0x27e2f08c470f7e 0x158c30d8ca91221)))))))) (q (q (q (q (q (w 0x1dc1d7809f0143 0x2474489891b0ca6 0x19fc00380fb0106 0x1344c440778002) (w 0x22544ce80d9010a 0x433f8007132a 0x20e430d82a2809b 0x20e51a86910d9a)) (q (w 0x20a204fc0010912 0x176428889300ba 0x194c1f683df019d 0x27c06181fb00ba) (w 0x214202ec04d0002 0x20a04fc935002e 0x134311805d075e 0xc42026c4890002))) (q (q (w 0x213c31180170452 0x1c433f804d1336 0x186c019404d8002 0x19fc0268913106e) (w 0x1c403b80010912 0x13600d80030002 0x20e40cc804f1025 0x24ca02ec1ed0d9a)) (q (w 0x1a42038c84f002e 0x1c43118a3500ba 0x814105820901b2 0x24a2026c001009a) (w 0x13202ec845002e 0x2144c4404d808e 0x18a43118077908e 0x13602f804c8107)))) (q (q (q (w 0xef413584d91239 0x16840df40a38ade 0x28c06c809f014b 0x13a2056c0010cfa) (w 0x2c642888371092 0x276c5548ce11325 0x18a455880f10eee 0x8f42b783bd142e)) (q (w 0x1a7405186d70162 0x6c0568047083e 0x11e0008003009a 0x364052867d013d) (w 0x11c102820b0002 0x172001c04d0006 0x17c00140478c36 0x19fc31188688007))) (q (q (w 0x21c406a8090809b 0x2a433e86cd10e6 0x19fc4348131009a 0x2174538886b10be) (w 0xad433e8872813f 0x27c33f886910b6 0x2141ba409f8d06 0x433f88691056)) (q (w 0x6c000809f0147 0x27e001832510c6 0x21c41a88ad71351 0x56436682750b42) (w 0x15433e86910532 0x134130809904ba 0x19fc43483230262 0x201453880171056))))) (q (q (w 0x13600b882b041e 0x27c0268b370145 0x4192800310c6 0x280c05440038036) (w 0x29ec4ea88a3169a 0x19fc4bf87150e26 0x6e0988323124e 0x1d84501862300dd)) (q (w 0x136493867f12fe 0x2d341a882610101 0x134451875313aa 0x8044448067103a) (w 0x32ec69a816303da 0x3ec19181310036 0x1974493867f12fe 0x37))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,123155772088373),(2,6789117975588439728180),(3,1491011),(4,314474552636884616840235859990),(5,792724804889280552),(7,12953264180),(8,138553834676276),(9,14631420108),(10,136354542354496),(11,16711688345),(12,9445881507354093265041),(13,616561842952184506641291649049),(14,36558009417785308485768611325489086597),(15,139104932773974),(16,519972560685190730776077933602392659820575),(17,15385147574501423636533),(18,1261025489527685125),(19,93097618525725993520513029),(20,589389830844690020983135183968880331849753),(21,314474552821352054828417916945),(22,136899667238940),(23,1139534413735321653),(24,136354811420724),(25,819739251532431414),(26,126454038077464),(27,17114792038),(28,8449383495065305981060),(29,14362550358),(30,139103321989303),(31,84121834545192),(32,76170776127303093832450181),(34,139104865755329),(35,1121521658453557272),(36,37783433323410446352719904),(37,2031719),(39,9187199212069179236392),(40,172884213733458866731502894708994072813593),(41,9187298259920470147095),(42,7416460413525399052328),(43,7121271969902220083240),(45,5771960373),(46,1121521658252230680),(47,1499189),(48,628945780691178085265613848616),(49,1121520009051963416),(50,9445746396615620681873),(52,11601851326021518975445353038336094262323702800393),(53,126457260245020),(54,14130777953351474946080),(56,1135044003617046552),(57,3467910173715340959178941938939006758993207318),(58,125907571359796),(59,1035938422059728920),(60,240188780329932554224498057238),(61,563003284903133216),(62,138548733771828),(63,80274080735272),(65,126457326411800),(66,15369576601),(67,110510113611816),(68,16644759752),(69,66498041238175718642327592),(70,139103523577929),(71,84121834528808),(72,314467903397401847586724429844),(73,110510717607976),(74,84122371432488),(75,2031846),(76,110510650499112),(77,110511187370024),(78,126456051605558),(80,905323587572572214),(84,140754200043560),(85,9683530061420486110305043533878771789551070552086),(89,3579091728798478155793),(90,15237582622516415488022),(92,140202430685341),(93,123709689569425),(97,3210026233041367851037),(99,71939277558301698171461791),(101,58337681387912967446847645),(102,2031670),(104,1416267478904474746426018125463485424181911572),(105,36889991858559263708088303513693724813),(108,136896043286552),(109,869295894159401012),(112,4612122915425166286873),(114,14161920102095138001024206787878018213646294650811763153690652),(117,311735870946086957333581693324062222327848),(118,1914090322020401200),(123,2576140871672402891056360156561430),(128,309514328670795180183153508376),(129,16644636775),(130,6789122481387425939496),(131,828752501658509364),(133,125907571548307),(134,10000425012),(136,614066621905435571060833001521),(138,6936804518167793008680),(140,10268876852),(142,38388006913694299167621151),(143,10000310324),(146,125905154768936),(148,19647258425753687946420249),(150,42208100602912531636905288088152367157),(151,63140905975320217622819762066220875804),(155,981899631423725713),(158,58488567378209362856227501089109360644),(159,55616491376532992619085864),(162,125904349462568),(164,123158724927584),(168,100615985537171),(170,140754468765915),(171,15237582618668124790806),(172,17047003262),(181,16711139401),(182,828750302903738504),(183,2031742),(193,1031427681042202664),(197,828753601908244520),(198,309514329740872988339036717078),(201,38387896201690914952224790),(202,136903559790678),(208,106115556941876),(209,314474552636983693281715281949),(212,1008892088639037473),(213,1116978479695929377),(214,1711473419906539573),(215,7564070381167729320071),(219,139653479407679),(225,125903880372276),(226,338952478002947915384581713373945257066512),(227,4685968436315331944470),(233,93696436884977388666396697),(241,66800272769640569601327237),(245,11806488200064943775761),(247,932355636938809479),(250,864777999537676313),(253,436900845264011281),(262,507616171713707430791351509056),(276,136901614051368),(280,38388006922706997792210975),(281,15436906537),(286,140754199715880),(288,4612235510914549817373),(289,1153045214430617760),(290,38387896201692564555038751),(294,15436906569),(298,37783433354932895636430868),(302,106114751537192),(304,136902151184424),(306,90718635196456),(307,106115287646248),(308,125905155432488),(310,97318524297256),(312,101717106917416),(313,1026915284114505781),(318,11843201538727830822919),(319,100617059360808),(320,96218475716648),(321,4686022487209253806111),(322,127005338427432),(323,127004801294376),(325,100616522227752),(327,136901613223976),(330,7084382990301290471465),(332,828759099600601128),(335,26296534923593984560586777),(336,125907235143720),(337,864775247806136384),(341,62870599701049876713406504),(344,1855536379099422752),(346,38387195238940657437827097),(347,96720780832567248749510681),(348,2576175538225075449395465035399212),(350,126457260212248),(352,14765203508),(353,4612122919274396745760),(356,53198639737299335484858408),(357,10537312308),(359,136902151184436),(362,126458870366281),(363,138553834578084),(365,16711745577),(367,136904230871136),(370,1071983718397173800),(374,9445746398264686805151),(375,1720444885033271343),(376,69520023849405603923410984),(378,15369019432),(386,1153045214564786336),(387,136354877481001),(390,1157564205139959860),(396,123159664861280),(397,2031831),(398,140754199715892),(399,8032775075258761363973471954550844),(400,126459139506230),(402,215),(404,114860939934234693262360653),(407,122113314269300151913193504),(412,58337681405931762861875240),(413,103916265185332),(414,101715899752500),(415,103366442385460),(416,126456051834934),(417,4665432111125813894929210455425040),(418,103365100068916),(419,846777896022474804),(421,13422616643),(422,1035909834756816920),(423,3579078225696647258134),(428,125359358795872),(429,123159664394264),(430,58337681387902520139423784),(431,136904500052032),(432,8523188485757311442984),(438,1026902635367858200),(439,136901614051380),(440,1035948874063986729),(443,136904499298358),(444,1139537160098857056),(445,126458870366249),(451,16979828757),(452,1013420430231478312),(453,106115557081140),(461,139100905914420),(463,1153060607928680605),(466,1153060607593136285),(474,37782141889190203077427231),(480,125909182521497),(482,1010196854899879905402200621122),(484,1031438677367619636),(487,139101174472756),(488,126454307004444),(491,9445872501801958703156),(492,139100570230836),(493,136899398541336),(497,126459138834473),(513,4686036001304858779701),(525,314467903397401870129397424169),(530,138553901154345),(548,38387453493340096380002329),(549,14093884498192558989367),(551,16644866248),(552,123709756219444),(554,4612122919274396909628),(565,1026932878649892996),(570,262474421489161483201370275844),(571,12618036868861837647879),(579,15100780596),(581,10537312390),(593,1144035265121075303),(594,15053020595190753755202),(601,38387453493357689371549721),(602,16980336836),(605,13490167941),(606,16979828788),(623,4686036004055584063548),(625,38388006895662307666550809),(626,2251609936497299083896645445173292),(628,314474552821352054828417941533),(642,3579060206902842753046),(648,1139516820878950452),(650,139653278580839),(653,123709689569481),(674,123709756268701),(684,124826092304153396034289690),(700,4686035998006323879967),(701,125909182669001),(702,103366442131508),(703,14832746653),(704,3468379739159299039239),(730,314467903286721401288422498329),(737,123708817088660),(742,16644030537),(743,8486466154740724072582),(757,616554590541136109663827796021),(759,314470019017608721424500105241),(760,16644497510),(778,1022576859423557065249462099972),(802,37783433323428041827393568),(806,130307430383788),(807,138554371571884),(812,314470321470415540720478142508),(814,136904230830134),(817,139654017630414),(820,1040445326866129032),(843,106115154288692),(878,38386973832963681350492182),(884,1823994134176776196),(887,15385147558008749203476),(890,3547445),(893,138546787024920),(898,140201154904118),(909,3514649),(910,3547417),(913,3318043),(914,3350811),(915,1148557007965921332),(916,126456722620457),(921,3547423),(925,14093884489946423287870),(929,139104932864184),(930,12987070831177568067609),(933,14942340130748496445506),(935,1842030525603495980),(936,819741999438700567),(944,138555176222816),(945,29319919527919614054105110),(947,3547447),(959,3547457),(964,1540284404982276118),(966,120959769223302),(970,9298172433578905600054),(976,3449175),(978,3514711),(989,3514721),(992,140754468184116),(995,1387141674270367764),(997,138555176222761),(1003,10201579544),(1018,139103590260788),(1027,9798992004),(1028,4686022490505305563183),(1029,1139547609687924788),(1031,15089999660526313381934),(1050,7121271975399778410631),(1078,69824827285535),(1104,14698127508),(1115,450657327019078901515644575798),(1116,125357211312192),(1120,84628017435285879810891796),(1124,14765154356),(1125,138553766936679),(1126,29319845686869884097708052),(1137,38388006882169101775986713),(1148,4686035980413466746900),(1150,1153060608130424992),(1152,103366442254388),(1154,4686035998008135917599),(1163,103366442246196),(1182,136354543149262),(1183,38388006895679900456771609),(1185,139654017433777),(1188,38388006895683750760792096),(1192,136349240836228),(1195,1031414484822458392),(1202,103367843486942513972305945),(1222,1121513967912951894),(1233,208924121587772),(1236,1720444885033345118),(1240,38388006895679900658098201),(1246,14093884498193632993367),(1252,1153045213423935648),(1257,3383639),(1258,3383607),(1261,3416445),(1263,37783433354953239219109968),(1264,37783433354953239218593817),(1267,1157563659411259584),(1269,1396149973036736534),(1271,3383679),(1276,125358687707222),(1281,1157562001754161216),(1286,963880834397167702),(1287,1116981224716894238),(1290,1157562001888608320),(1291,309512817513543179895493099540),(1297,15369576541),(1298,101715093651496),(1301,140749837877302),(1305,14647043593583743614985),(1310,124830113842983000930181145),(1312,136902620020790),(1317,1148554809277931677),(1319,3579091711206292111377),(1326,1540282755445891091),(1327,138553834873033),(1328,4686036001307275018300),(1336,136899667083292),(1338,309517653216830649460676886550),(1339,29319919473864323361013792),(1340,112713432350856),(1345,1720444884026351671),(1347,16644866089),(1356,126459139588160),(1358,1391642524783001622),(1359,125354526957592),(1365,112713432014996),(1369,12987079838375883300889),(1373,3121463),(1375,1121498015665127448),(1383,15369576612),(1389,138553834700996),(1397,1139532766213562525),(1398,11806488200064608182289),(1403,136352864460841),(1412,1585320401322975264),(1416,37783433354935644885319712),(1420,1585320401457127441),(1422,12987079838376688607257),(1430,38386973832963681350451225),(1432,2693517402823911981073),(1438,14905541226988472623148),(1440,19647332181193240051105812),(1445,10330505473189352775685),(1446,11437445226701668032534),(1455,8215069155850157857294708054753286),(1457,15790975927630359339028),(1465,1711436586065240109),(1472,11806479192864883712025),(1479,136904298733752),(1481,14093884498192089145375),(1494,7895909108658213396501),(1495,140754468741308),(1505,314474552120375782775898505247),(1507,15101100189),(1508,16710942774),(1509,16980385940),(1515,9298194926832661831741),(1525,140754468700361),(1528,869283249304879120),(1532,1711437685778587708),(1544,16711139430),(1545,139104932864201),(1546,138555177050236),(1548,38387896201692564689485856),(1555,15100780697),(1562,126459138850857),(1563,125357210992681),(1571,38387896273767753061204000),(1604,1720444885033345086),(1607,139104932864188),(1613,125356540223542),(1614,309514329740872988338164072470),(1620,15369732297),(1622,4612122917624860639254),(1623,4612122909927339950112),(1625,12617964804669589348377),(1626,37782953658532082238308398),(1631,1441205211435089937),(1640,138551887888487),(1643,16644882632),(1648,15369576596),(1654,1585320401456799761),(1656,16979828889),(1660,14765236377),(1662,139104932602013),(1664,26296350433634148407255060),(1669,8302025738900263403679),(1675,16912449632),(1679,1720444883556851799),(1704,1116980129031184516),(1706,84628386433217747979804692),(1707,1117016417612955807),(1726,76171071383307859187179668),(1733,62569327548896197049720968),(1736,436900845264027665),(1738,16644890678),(1745,9408960997608909955229),(1758,1153060608197370013),(1760,125907235840133),(1763,126457259556905),(1768,38387195193892565865111583),(1771,1000293939048493144324409040928),(1775,136902620463176),(1779,16644636713),(1781,15436677161),(1784,16979828883),(1791,126457260539968),(1802,139654688702590),(1803,936859236566245521),(1807,122113314174702019414515744),(1809,15089733919008555704326),(1815,114362699776135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712964 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6c1d78d010cb9 0xc941ad896d01f6 0x219400d81a90002 0xc18c835b12da) (w 0x256a001c001064a 0x37fa00dc32500b6 0x1d843a1867f04c2 0x13600080030bb6)) (q (w 0xa54017809d1215 0x1d0c0ae867f009a 0x400185db0ec2 0x16e36880a8809b) (w 0x20633f806f9bfe 0x1c6c5a688c112c1 0x1f1c3a9875913aa 0x1894489409f8262))) (q (q (w 0x3ec04f80a39216 0xef4000867f0036 0xc000804d0102 0xec420404d80be) (w 0x5c33f82bc8103 0x32d2026c04d0002 0x347c54186a10b5a 0x1bd44f787f31352)) (q (w 0xc8c40483330ea6 0x37fa04fc6930ca6 0x13602680010cfe 0x1d84201867d12f5) (w 0xc9400f8971121a 0x2962ed80010cfe 0x242a056cd011225 0x29405686211a02)))) (q (q (q (w 0xebc00180010cfe 0x1a0c026820301f6 0x8a43a140a58002 0x37ac310867f108e) (w 0x176c000867f0ec2 0x2084015899c815b 0x2234111804f0cfa 0x265442389130186)) (q (w 0x2b46f586210cfe 0x13400180010cfe 0xae19280a50102 0x1d843a18deb0451) (w 0x13e000867f0bb6 0x20fc02784031bbd 0x19fc01589611216 0x29402680030002))) (q (q (w 0x13616d80008057 0x1d82015c05f0055 0xc00085db1826 0x3ec04f404f8056) (w 0xa8a04fc007077a 0x24d404f883900c6 0x241c33f892b0cfa 0x4192805b124a)) (q (w 0x26345c7409f8912 0x2960008325124a 0x1a7433f8a5f1869 0x1f1c0988a9c815b) (w 0x1e52058c32304f6 0x3ec05680b10c36 0x172056c3bd0d3a 0x2b434e862914be))))) (q (q (q (q (w 0x17c000809f014a 0x17602780030056 0x2eb448688f912f5 0x267202fc3250076) (w 0x27e4ca891309d2 0x1ddc0af8131056d 0x2d8c37780670e36 0x146c2b183890936)) (q (w 0x2962bd8ca908c2 0x2b648884031325 0x27c05280b18c36 0x27e1de80fb0406) (w 0xf0441b84030fad 0x27c0318077015a 0x122433f867d00be 0x13c01580010006))) (q (q (w 0x17e000868300ba 0x3ec1018a23142d 0xef433f80771312 0x401586230c52) (w 0xae02f804f00ba 0xbe017803d10b5 0x18a44308a5f10cd 0x19fc434805b0c4a)) (q (w 0x2182017c001005e 0x1614365802d17d6 0xc00085db0ec2 0x100c439402d8056) (w 0x21a4341867d10b6 0xbc42e80010cfe 0xe0158003005a 0x24aa00fc01f12f1)))) (q (q (q (w 0xae33f899b19fa 0xac3108cfd12d1 0x4001867f1bfe 0x164c3668bea8057) (w 0xb633f899b1256 0xb2423080a704e5 0x362c2bf878d0a6a 0x209c04c805504ba)) (q (w 0x22443d9821b19da 0x12ec0988449016a 0x1c448d86530b42 0x98450186cd142a) (w 0xbe01686830152 0xf625a81ef0025 0x83401e84611171 0x21fc3d98ced1026))) (q (q (w 0x37c4098844902ae 0x13e2d086531266 0x24d40278cf11071 0x241c2c9867d0f1a) (w 0xb401789271266 0x7c001802b0d06 0x134015c3250002 0x40168002805f)) (q (w 0xae015802f0c46 0xcbc52e8b4b0dd1 0x1ecc3bf871d13a6 0x16842c085e50f7e) (w 0x2672016c5130422 0x244c33e81310dba 0x211a017c67f0d06 0x266c017804f99e2)))))) (q (q (q (q (q (w 0x2902017c67f12fe 0xbc0a482b50c42 0xe94136800a80ab 0xc310802e80bb) (w 0xac1928001003e 0x7c00180551bbe 0x15601583250002 0x2d7a02fc3870121)) (q (w 0xe8c6eb871d00d2 0x33b40fd87bf075a 0x118464d40698422 0x1a440881af007a) (w 0x168448a805f024e 0x8440218007056a 0x10c3a8805e8087 0x19f434182110946))) (q (q (w 0x4da021c5930f1a 0x11b440e849914f2 0x1e943ba8cb315da 0x71c3b289d515d6) (w 0x4c40e988890b32 0x243c3298dd10b6a 0x1e340438043130e 0xc9400f85930cfa)) (q (w 0x232a021c0010d06 0x140c717405f9952 0x3384078848b119a 0x17c2b188cb08c2) (w 0x1d8448d82110262 0xbc02a86830086 0xc192801f0056 0x33c441f40438002)))) (q (q (q (w 0x20da02ac0430006 0x118454f405f99e2 0x32fc40181af007a 0x20b439d88010efe) (w 0x21443298dd107da 0x1a0c3c6805f19e2 0x164c31080550cfa 0x4001801f005e)) (q (w 0xac192804306b6 0x85c09f8104805f 0x213c4f3823c807b 0x107c0008043005e) (w 0x19f44ce402f8056 0x19fc4ca8947005a 0x10c1b889608087 0xc31185930cfe))) (q (q (w 0xbc0008325003e 0x1f2c000402b8056 0x19fc1bd802f0056 0x13a015c02f0002) (w 0x188c00180010cfe 0xbc212802b005e 0x23f2015c0010cfe 0x172017cbaf0382)) (q (w 0x2f1c295860500fe 0x1aac12185fd1b7a 0x323c1cf81c10502 0x1b2c2c68beb005e) (w 0xbe5e5848b1be2 0x19fc2ed862306f1 0xc0158c15005e 0x3704020402b8002))))) (q (q (q (q (w 0xbe08d826908d2 0x164430d8adb12dd 0x6c506869d0a6a 0xc33f832512e2) (w 0xaaa020c0010056 0x198c27984fd01a6 0x1cc1a8827505f6 0x2f422a818d0ad6)) (q (w 0x97419c80cb0742 0x22341f0882117e2 0x4c4271893f0166 0x26544a386b30646) (w 0x20d2021c5130b42 0x13e0a888070516 0x27bc5b982ef0041 0x32b43da87b313b6))) (q (q (w 0x4ac0fc80e11566 0x78a010c5a10d26 0x15612e808b00fe 0x2234027802f0499) (w 0x144c02189130042 0x25fc495896104c2 0x433f8947132a 0xac020869d0006)) (q (w 0x9c3c484748043 0x2974191813112ca 0x15402740278b42 0xe84075402f82a2) (w 0x158c337895f0d42 0x7e41188ab30c36 0x9c485802f110a 0x1eec1948ced1032)))) (q (q (q (w 0x1c7437a89db0f42 0x20043fc87fb0ffe 0x18844de826112c6 0x1a4c33f85a11bfe) (w 0x401081490ca6 0x8601580410006 0x18fc107834304a9 0x1184078898901a2)) (q (w 0x1c34985350a6e 0x19fc3418913132a 0x144011402f84c2 0x277c3da863f196a) (w 0x8e2d086930bbe 0x208412e80991b15 0x15fc26e80230a32 0xfcc10d802f0ac6))) (q (q (w 0x64c44683e107ee 0x244c02985a109c6 0x19fc4ca897f1256 0x8e34180070d26) (w 0x208c4d1826106b9 0x27ac01383e1035a 0x282013c69d0262 0xe840e2402f8d06)) (q (w 0x2c7434f86a310fa 0xca46768027005e 0x1bd44ed87a10f76 0x1fec3ff87670e3a) (w 0x16844de88010ff2 0x9e32986830d26 0x25f2017c46106b1 0x14d42c8861b15b6))))))) (q (q (q (q (q (q (w 0x8c013869d005e 0x401580030042 0x40b580218082 0x8e00080211bbe) (w 0x125c2e7847f0afd 0x118408580931952 0x19f428a40278cfe 0x30441928023004e)) (q (w 0x8600080030042 0x340470f827d1c45 0x1a2448940238762 0x1d2c2528023005f) (w 0x26544ce8961195e 0xec4000867f128e 0x166c01082110056 0x10600d85a10b3e))) (q (q (w 0x1d2c25280230e09 0x167c2cd82110056 0x24dc4b185a112d6 0x1ec00d80410c42) (w 0xac01083b10422 0x4c4017899c8083 0x26544b080ab005a 0x6c000867f128e)) (q (w 0x84402082c300f6 0xb601580210762 0x3f407a84770279 0xa468087a70f7e) (w 0x1c14014c2110762 0x18844b185eb12d6 0x6c020802d0696 0x6e010802b0002)))) (q (q (q (w 0x19fc19289f912e1 0x8c252402d8002 0x2aac00984dd0e96 0x32b444680f10172) (w 0x4c409683b51a02 0x57434e89951226 0xec4108807b000e 0x12940118c9a805f)) (q (w 0x84403d80070e96 0x8e2cf859b0762 0x326a020c61b1315 0xbc02080230052) (w 0x1a0c0138007005a 0x433f83250036 0x6e01580210006 0x2574000867f05aa))) (q (q (w 0x9c1ac40218036 0xc9400d897f0042 0x6e00080030cfe 0x164456d4021809a) (w 0x18a44c484611952 0x84311869d0cfe 0x6c01580030002 0x2234114803c8037)) (q (w 0x67c33f8847069a 0xdb401e888a8043 0x362011c19f108a 0x5c49140298c42) (w 0x304200bc029107e 0xb631080210af2 0xb44b085eb1bbd 0xc000867f002e))))) (q (q (q (q (w 0xc9400d835b0056 0x8c1148844802f 0xb602380d88047 0xc00b80270036) (w 0xed2017c3250002 0x19fc010891303fe 0x244408080228043 0x84013861b033e)) (q (w 0x20400b8683005e 0xc00d832506b6 0x37ac00bc02b0002 0x5a010c0010cfe) (w 0x433f80210106 0x19fc03780178036 0x7d4094401b8002 0x1b145258019110e))) (q (q (w 0xc944b8840312f6 0x5c2c380010cfe 0x6601583b10006 0x16b40e98abb025d) (w 0x368c4ce88e30b52 0x67c33f8995111a 0xd2400383b10bb6 0xec414f86210043)) (q (w 0x368c4b540238b0e 0x842018023110a 0x641d8829f0b0e 0x4001801700b6) (w 0x2f2200dc02b0036 0x2904000801b0c42 0xaf200dc0010036 0x433f801b184e)))) (q (q (q (w 0x19fc6f580170006 0x244ce401b8002 0x6409880b11312 0xd7c1d8867f0646) (w 0xc94013805b0cfa 0xc00b801b0d06 0x9c190802b0002 0xc33f83250d06)) (q (w 0x8ca004c01b0002 0x6c33f80091952 0xc00b85870002 0x32a467c88448013) (w 0x6c244800900c6 0xc00b85870002 0xe29181368003 0x2618289c905d9))) (q (q (w 0x60200bc56b0789 0x14bc34a855914ba 0x4a00cc9d30b36 0x161c2e18d0b0a8a) (w 0x8622d80128037 0x51200dc21d0035 0x21457b40238002 0x1a0434589990046)) (q (w 0x6dc1058a76804f 0x18843e0899910de 0x259c36c830b0a26 0x176c0118085001e) (w 0xae00085a10d66 0x22346c880051041 0xfb46e3841b10da 0xca002c0010b42)))))) (q (q (q (q (q (w 0xdbc0028683013a 0x464300802b0cfe 0x160008023010a 0x2144b3862d0045) (w 0x56418683468047 0x8c1b7831d0cfa 0x401d8119000a 0x145e58318800b)) (q (w 0x248a002c0010232 0x9c00289310052 0x574007807d010a 0x21c24b40058002) (w 0x423080750902 0xa600084bc804f 0x9e01386810111 0x401380311bcd))) (q (q (w 0x40a015c681004f 0xac2017c0010062 0x26643468919147a 0x259c2d08211005e) (w 0x335a019c0010062 0xf6000803b8062 0xe44a880b70221 0x3c4165810d1682)) (q (w 0x1fd417a81251796 0xfb45988825044e 0xc44b3868d1232 0xa40d540398002) (w 0x4c4436888f0072 0x260c01e868d1232 0x25dc002884d0066 0xda019c9ab0056)))) (q (q (q (w 0x24c401989ad005e 0x401889670c5a 0x17942d089ac805f 0x1c742b187bf0e4e) (w 0x4c41028d55119a 0x246443780f10a26 0x99c0c18029068e 0xf3c0188967024a)) (q (w 0xce00080451306 0x1e44cc81311b29 0xde28985a10c42 0xdc4d68685060d) (w 0xcc014886f040a 0x25dc01780451306 0x21344d5803112ce 0xa6000802b000a))) (q (q (w 0x19fc4cd801119a1 0x255a017c0010052 0x19fc42381250c42 0xcec64740338002) (w 0xde0008bcb0e86 0xa400283db0065 0x40928ace800b 0x248c2b1880a8067)) (q (w 0x194c48582b50bde 0x19fc4b0895d10c2 0x9430a40398002 0x17943df87b30e3a) (w 0x188448981310a26 0xb542d0806b040a 0xf6401986830072 0x7c002867f051e))))) (q (q (q (q (w 0xbc01480370056 0x293c41040258002 0x12d448980030262 0x258423083c90d06) (w 0x433f85a10c46 0x18b401b867f06f6 0xac00f8005004a 0x377a002c02f0052)) (q (w 0x188460886230066 0x146088029000a 0x1a7416b40058052 0x7e0008125000a) (w 0x2132012c80f002d 0x99c06d40238046 0x7c6be40298002 0x494002869d0c12))) (q (q (w 0x25da015c0010596 0x26c42e64027804e 0xc40138967000a 0xbe00089830046) (w 0x5941d08a33063d 0x3cc38e89db068e 0x23343df87b501e2 0x144c5848cad0a0a)) (q (w 0xa443782050ade 0x260c017893104ce 0x4941a48007000a 0x9c0988967133e) (w 0xa600080230062 0x145c187865101d9 0x59441286190e32 0x2c033807f00b2)))) (q (q (q (w 0xd1416681c3050e 0xa8431e84d10c9e 0x1a7401e8609003e 0x4c44b38125000a) (w 0x401380230062 0x6ac2c3802a8017 0x8c0ae800b03da 0x7c19f400b8052)) (q (w 0x24c4000812504ce 0xc44b3862d0016 0x169c122400b8002 0x1c94072880e803f) (w 0x15ac2b28017074e 0x169c1f88283003e 0x1a3401d401f8d26 0x2e000800b1232))) (q (q (w 0x49414782d7067d 0x400580050d3a 0x9e00084868047 0x4002869d0021) (w 0x8c005867f1bd6 0x201c04782f0800b 0xa041cd833e8017 0x46000803f0316)) (q (w 0x4540c582850735 0x44403800b011e 0x2402005c001020e 0x416740118002) (w 0xa600083468047 0x432015c0010595 0x408f402f8002 0xce000833c8063)))))))) (q (q (q (q (q (q (w 0xb0201bc001079d 0x455f40398002 0xf6000838a8077 0xf5a020c0010735) (w 0x428840438002 0x11e000857c808b 0x2322026c0010639 0x448b404f8002)) (q (w 0x14e00086fa80a3 0xf6202ac0010d2d 0x422840598002 0x17e000811880bb) (w 0x682031c00106dd 0x414740678002 0x3e000800e80d3 0x99a035c0011449))) (q (q (w 0x4132406f8002 0x6000827080e3 0x1ce36880230d21 0x7a03ac19512ed) (w 0xd8200fc9050ade 0x14dc40380930066 0x11c4034033809e 0xc4403404780a2)) (q (w 0x104023402f805e 0x25da020c27f0516 0x193435840478636 0x15a027c005006e) (w 0x1c4014405780de 0x42014c8070062 0x1bc018c0670056 0xa6028802880cf)))) (q (q (q (w 0x1d2023c681008d 0x11e002804713f2 0x2132028c005131d 0x4020406b80d6) (w 0x4435480388083 0x643d94039809a 0x168432c82b90bc2 0x1b603682ee8033)) (q (w 0x1a4c4a480251831 0x5c00c8c46804b 0xf9c59e874f0e46 0x4c26e801f004a) (w 0x2aac45086450092 0x2454489819f0056 0x1a4c00388b71222 0x1684108806d1362))) (q (q (w 0x11c33f8683000a 0x5e4d880a28027 0x1d8c1c783bf09c9 0x32743228949188e) (w 0x1684102856f069e 0x8470b40198d26 0x354411f80030cd2 0x186c4cc800b00e2)) (q (w 0x259c04d817d02f2 0x213402f80510692 0x16435986d902aa 0x189c002805300d6) (w 0x3dc259400380a2 0x16841088131165a 0xa005c3ed008e 0x24c400580510c52))))) (q (q (q (q (w 0x145434003819a 0xfc115816c803f 0xe8458c8029104a 0x1ffc26f886f0f76) (w 0x24c422583ed0482 0x2134028806b0c7e 0x24c2010c6930b42 0xc02380211362)) (q (w 0xe8453085f08043 0x4437802b0022 0x14449889190482 0x1a4c02385a10042) (w 0x60028a870006 0x2114031805f0071 0x1a401c4003800a 0x19fc30d884700be))) (q (q (w 0x4600080530006 0x19fc008800b1531 0xa008c0050002 0x4400080530c52) (w 0xc00587288007 0xe000867f0022 0x2f22005c00506ed 0x4001800b0c36)) (q (w 0x4603486908007 0x19fc008804d0069 0x24ac31180108043 0x19fc02380211362) (w 0xc34e86d70002 0xec34840118d66 0x1a43418a2a8043 0x241c0098016804b)))) (q (q (q (w 0x4401080250cfe 0xc359869d0dae 0x434180470002 0x129c2b1804e8003) (w 0x15c32889430bde 0x1acc04382e50532 0x2664227828700de 0x21bc01b80290c36)) (q (w 0xe002806f00b2 0x1a3409580911331 0x11441a80f1111e 0x81400189190082) (w 0xdc02c802910de 0x11c42680511356 0xe000806f001e 0x10a008c0051195))) (q (q (w 0x44009c0370d9a 0x266a008c00500de 0x19fc03780110026 0xe0008003000a) (w 0x8cc0014011803e 0xe00280110cfe 0x21ba007c00f1099 0x19c028899f0032)) (q (w 0x4001800f0262 0x2a1c1a48007008e 0x27844374007800a 0x14431f891900aa) (w 0x11c2d0800f000e 0x1e00186930002 0x219a007c0050059 0x55c3d987450062)))))) (q (q (q (q (q (w 0x3c33f85a11312 0x46002841f0046 0x18fc4f0803107a1 0x19fc34985a10022) (w 0x107c011800f0262 0x29c401180308023 0x1684005863f13c2 0x4420f800f0d26)) (q (w 0x40238003000e 0x25f416f89828003 0x5da000c0050002 0xac00d4003827e) (w 0x2e0178bca800f 0xe111805f0005 0x144c7867f07c5 0x2ec04a80dc801f))) (q (q (w 0xbf440f80af0472 0x4e45e181eb03b6 0x222c1db85af03e2 0x309c02e800310ce) (w 0x2004399877f008e 0x1a43a18c151912 0x263c33f89890002 0x219a008c00507da)) (q (w 0xa6401382fd1702 0x9d4310895f0132 0x4c45768353103e 0x1dfc3b38011108a) (w 0x1d0c60a8c891002 0xfb44c4800f00d2 0x44c789110cfe 0x1aa007c005008e)))) (q (q (q (w 0x250c019401180d2 0x120c172849909e6 0x25c043800d0d66 0x1a404689670016) (w 0x3600280010b0a 0xa1c241806105c9 0x25c009c0870d66 0x1d0c04689670016)) (q (w 0x2e0028001001a 0xc5eb811d1119 0x11c33f8847184e 0x4400085db1a2e) (w 0x7c40d18918801b 0xc613888f10de 0x345c0078047109a 0x4400085db0016))) (q (q (w 0xc30d800c8007 0x11a001c00b001e 0x74235400d90da 0x1942fc85250a76) (w 0x2cc447188250b32 0x223c003821d12ce 0x42c3802b001a 0x14023813107da)) (q (w 0x6ac1db8b10800f 0x1b541f6800710de 0x1a4c20f86b31232 0x176c0058d170c7e) (w 0xc0ae800f0002 0x360138000800f 0x21a45eb820314e9 0x11c1f681310c36))))) (q (q (q (w 0x42ed8d170c7e 0x1c33f800d0682 0x18a4007800b0006 0x1a43a14003801e) (w 0x42ed8d17002a 0x189c0098966800f 0x26644c783a10052 0xc498806f0096)) (q (w 0xbc29b400b800a 0x11f432f80c6801b 0x346ab85ed127a 0xf401780010b86) (w 0x259c00480130052 0x2e4c507888f0c4e 0x2c5fc87e713de 0x42ed804b1332))) (q (q (w 0x11c48c898f000e 0x14001893100de 0x1400188b8800f 0x26003800100e6) (w 0xc004805b1255 0x1e00080070cfe 0x30da004c005150e 0x1cc00280070006)) (q (w 0x1a34000c0010012 0x60008683012e 0x470a800382de 0x1867d000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h64 h106 h108 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,Z788,Z1580,Z2541⟩,⟨⟨Z174,Z3967,Z174,Z174⟩,Z956,Z1800,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z481 u42 42),(R Z4047 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1190,Z2009,Z3388⟩,⟨⟨(R Z639 u5 5),Z4136,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1441,Z2365,Z3620⟩⟩,⟨⟨⟨Z35,Z3911,Z35,Z35⟩,Z809,Z1609,(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R Z268 u5 5),Z3988,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1038 u116 116),(R u37 Z1878 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,(R Z1232 u120 120),Z2048,Z3446⟩,⟨⟨Z678,(R Z4157 u60 60),Z678,Z678⟩,Z1500,Z2388,Z3719⟩⟩,⟨⟨⟨Z87,Z3930,Z87,Z87⟩,Z830,Z1655,(R u56 Z2767 56)⟩,⟨⟨Z336,(R Z4011 u60 60),Z336,Z336⟩,(R u21 Z1079 21),(R u37 Z1914 37),Z3293⟩,⟨⟨Z541,Z4086,Z541,Z541⟩,(R (R Z1337 u89 89) u122 122),(R (R Z2191 u44 44) u59 59),Z3505⟩,⟨Z709,Z1527,Z2418,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z921,(R u106 Z1752 106),Z2852⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z3319⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4107,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1425,(R (R Z2325 u105 105) u125 125),Z3575⟩,⟨Z771,Z1553,(R (R Z2458 u44 44) u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3898,(R u1 Z16 1),(R u1 Z16 1)⟩,Z792,Z1585,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z178,Z3972,Z178,Z178⟩,Z969,Z1818,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u106 Z489 106),Z4051,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1199,(R u56 Z2019 56),Z3408⟩,⟨⟨Z645,Z4141,Z645,Z645⟩,Z1445,Z2369,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3917,(R u1 Z43 1),(R u1 Z43 1)⟩,Z813,(R Z1630 u64 64),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,(R u21 Z1044 21),(R u101 Z1890 101),Z3200⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,(R u57 Z1248 57),(R Z2058 u120 120),Z3454⟩,⟨⟨Z688,Z4161,Z688,Z688⟩,Z1506,Z2394,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z849 1) 21),Z1659,Z2796⟩,⟨⟨Z377,Z4015,Z377,Z377⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z3300⟩,⟨⟨Z545,Z4090,Z545,Z545⟩,Z1341,(R Z2196 u59 59),Z3521⟩,⟨Z720,Z1536,Z2425,Z3789⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,Z925,(R u106 Z1758 106),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R u65 Z434 65),Z4033,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),(R u37 Z1972 37),Z3325⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,Z1429,Z2339,Z3593⟩,⟨Z775,Z1558,Z2464,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z796,Z1589,Z2594⟩,⟨⟨Z182,Z3979,Z182,Z182⟩,Z982,(R (R Z1865 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,Z1203,Z2026,Z3424⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,(R u21 Z1461 21),(R u106 Z2373 106),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3921,(R u65 Z64 65),(R u65 Z64 65)⟩,Z817,Z1641,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,(R u85 Z1064 85),(R u101 Z1898 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z522,(R Z4076 u60 60),Z522,Z522⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2080 57),Z3465⟩,⟨Z692,Z1513,Z2409,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,Z894,(R u37 (R u1 Z1678 1) 37),Z2806⟩,⟨⟨Z389,Z4019,Z389,Z389⟩,(R u85 Z1108 85),(R u101 Z1937 101),Z3309⟩,⟨⟨Z550,(R Z4098 u60 60),Z550,Z550⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2281 37),Z3547⟩,⟨Z724,Z1540,Z2429,Z3826⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,Z932,Z1773,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z3333⟩,⟨⟨Z605,Z4126,Z605,Z605⟩,Z1433,Z2349,Z3611⟩,⟨Z780,Z1563,Z2481,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,Z1598,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z186,Z3983,Z186,Z186⟩,Z1018,(R (R Z1869 u108 108) u116 116),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z501 106),(R Z4062 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1219,(R u56 Z2031 56),Z3436⟩,⟨⟨(R Z668 u69 69),(R Z4151 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1475 85),Z2382,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z821,Z1648,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3491⟩,⟨Z698,Z1517,Z2414,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,Z901,(R Z1737 u42 42),Z2823⟩,⟨⟨Z402,Z4024,Z402,Z402⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R Z3315 u120 120)⟩,⟨⟨Z563,Z4102,Z563,Z563⟩,Z1421,Z2299,Z3569⟩,⟨Z748,Z1545,Z2434,Z3835⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,Z944,Z1788,(R u57 Z2928 57)⟩,⟨⟨Z470,Z4042,Z470,Z470⟩,(R u85 Z1171 85),(R u101 Z1996 101),Z3351⟩,⟨⟨(R Z615 u108 108),Z4131,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1437,Z2358,Z3616⟩,⟨Z784,Z1572,Z2485,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z789,Z1582,(R Z2566 u58 58)⟩,⟨⟨Z175,Z3968,Z175,Z175⟩,Z959,Z1801,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z484 u42 42),Z4048,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u56 Z1191 56),Z2011,Z3395⟩,⟨⟨(R Z642 u5 5),(R Z4138 u60 60),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1442,(R u106 Z2366 106),Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3912,(R u1 Z36 1),(R u1 Z36 1)⟩,Z810,(R Z1627 u28 28),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1039 u116 116),(R u37 Z1882 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R u57 Z1239 57),Z2050,Z3447⟩,⟨⟨Z681,Z4158,Z681,Z681⟩,Z1501,Z2389,Z3721⟩⟩,⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R u21 (R u1 Z836 1) 21),Z1656,(R u56 Z2768 56)⟩,⟨⟨Z343,(R Z4012 u60 60),Z343,Z343⟩,(R u21 Z1080 21),(R u37 Z1915 37),Z3294⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,(R (R Z1338 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3510⟩,⟨Z715,Z1529,Z2420,Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R u106 Z1753 106),(R Z2853 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1132 21),(R u37 Z1969 37),Z3321⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4108,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1426,Z2329,Z3577⟩,⟨Z772,Z1554,(R Z2459 u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z793,Z1586,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z179,Z3973,Z179,Z179⟩,Z970,(R u52 Z1834 52),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u106 Z492 106),Z4053,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u56 Z1200 56),Z2022,Z3412⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,Z1446,Z2370,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,(R (R Z1631 u28 28) u64 64),(R u52 Z2663 52)⟩,⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u57 Z1251 57),(R Z2060 u120 120),Z3456⟩,⟨⟨Z689,(R Z4165 u60 60),Z689,Z689⟩,Z1507,Z2395,Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),Z2797⟩,⟨⟨Z379,Z4016,Z379,Z379⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z3302⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,Z1358,(R (R Z2218 u105 105) u108 108),Z3522⟩,⟨Z721,Z1537,Z2426,Z3795⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,Z927,Z1761,(R u56 Z2863 56)⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u37 Z1974 37),Z3327⟩,⟨⟨Z596,Z4113,Z596,Z596⟩,Z1430,Z2343,Z3608⟩,⟨Z776,Z1559,Z2469,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,Z797,Z1591,(R u52 Z2604 52)⟩,⟨⟨Z183,Z3980,Z183,Z183⟩,Z988,(R Z1866 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u106 Z498 106),Z4058,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1213,(R u56 Z2028 56),Z3432⟩,⟨⟨Z657,Z4147,Z657,Z657⟩,(R u21 Z1462 21),(R u106 Z2374 106),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,Z818,Z1644,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3999,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z3211⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2161 106),Z3467⟩,⟨Z693,Z1514,Z2411,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3940,(R u65 Z115 65),(R u65 Z115 65)⟩,Z897,(R u101 (R u65 Z1692 65) 101),(R u56 Z2811 56)⟩,⟨⟨Z397,Z4020,Z397,Z397⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R Z3311 u120 120)⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2285 37),Z3563⟩,⟨Z745,Z1541,Z2431,Z3829⟩⟩,⟨⟨⟨Z156,Z3960,Z156,Z156⟩,Z934,Z1774,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z3337⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,Z1434,(R Z2351 u42 42),Z3613⟩,⟨Z781,Z1566,(R Z2482 u108 108),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,Z806,Z1599,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z187,Z3984,Z187,Z187⟩,Z1027,(R (R Z1870 u108 108) u116 116),(R u57 Z3118 57)⟩,⟨⟨(R u106 Z503 106),Z4063,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1220,Z2042,Z3437⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1481 85),Z2383,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z822,Z1652,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,Z1326,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3495⟩,⟨Z701,Z1518,Z2415,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,Z903,(R u106 Z1749 106),Z2824⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,Z1128,Z1957,(R Z3316 u120 120)⟩,⟨⟨Z564,Z4104,Z564,Z564⟩,Z1422,(R u101 Z2304 101),Z3570⟩,⟨Z749,Z1546,Z2435,Z3839⟩⟩,⟨⟨⟨Z164,Z3964,Z164,Z164⟩,Z945,Z1796,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,Z1180,(R u101 Z1997 101),Z3378⟩,⟨⟨(R Z616 u108 108),Z4132,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1438,Z2359,Z3617⟩,⟨Z785,Z1573,(R Z2486 u108 108),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z790,Z1583,Z2586⟩,⟨⟨Z176,Z3969,Z176,Z176⟩,Z967,Z1813,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,Z1193,Z2016,Z3399⟩,⟨⟨(R Z643 u5 5),Z4139,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1443,(R u106 Z2367 106),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3915 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,(R (R Z1628 u28 28) u64 64),(R u52 Z2657 52)⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R Z1040 u116 116),(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z515,Z4069,Z515,Z515⟩,(R u57 Z1242 57),Z2052,Z3449⟩,⟨⟨Z684,Z4159,Z684,Z684⟩,Z1503,Z2390,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3932,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z842 1) 21),Z1657,Z2770⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,(R u21 Z1082 21),Z1931,Z3296⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨Z718,Z1530,Z2421,Z3786⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,Z923,Z1754,(R Z2855 u120 120)⟩,⟨⟨(R u1 Z417 1),(R Z4031 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1133 21),(R u37 Z1970 37),Z3322⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4109,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1427,Z2332,Z3578⟩,⟨Z773,Z1556,(R (R Z2460 u44 44) u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z794,Z1587,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z180,Z3974,Z180,Z180⟩,Z971,(R Z1840 u44 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u106 Z495 106),Z4055,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u56 Z1201 56),(R u56 Z2023 56),Z3415⟩,⟨⟨Z648,Z4143,Z648,Z648⟩,Z1447,Z2371,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3919,(R u65 Z62 65),(R u65 Z62 65)⟩,Z815,(R (R Z1632 u28 28) u64 64),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R Z298 u69 69),Z3994,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z520,Z4073,Z520,Z520⟩,Z1288,(R Z2061 u120 120),Z3458⟩,⟨⟨Z690,(R Z4166 u60 60),Z690,Z690⟩,Z1511,Z2399,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3937 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2802 u120 120)⟩,⟨⟨Z383,Z4017,Z383,Z383⟩,(R u85 Z1106 85),(R u101 Z1935 101),Z3303⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,(R (R Z1363 u28 28) u59 59),Z2276,Z3524⟩,⟨Z722,Z1538,Z2427,Z3823⟩⟩,⟨⟨⟨Z150,Z3956,Z150,Z150⟩,Z929,Z1765,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z443 65),Z4035,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1143 21),Z1983,Z3328⟩,⟨⟨Z597,Z4124,Z597,Z597⟩,Z1431,Z2344,Z3609⟩,⟨Z777,Z1560,Z2475,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z801,Z1595,Z2613⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,Z989,(R Z1867 u116 116),(R u57 Z3111 57)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1214,Z2029,Z3433⟩,⟨⟨(R Z665 u69 69),Z4148,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1467 21),Z2375,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,Z819,Z1646,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z326 u5 5),Z4000,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,(R (R Z1312 u28 28) u58 58),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3472⟩,⟨Z694,Z1515,Z2412,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,Z898,(R u101 (R u65 Z1698 65) 101),(R u56 Z2814 56)⟩,⟨⟨Z400,Z4021,Z400,Z400⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R Z3312 u120 120)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,(R Z1367 u59 59),(R u37 Z2291 37),Z3564⟩,⟨Z746,Z1542,Z2432,Z3830⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,Z936,Z1782,(R u57 Z2924 57)⟩,⟨⟨Z462,Z4040,Z462,Z462⟩,(R u85 Z1159 85),(R u101 Z1988 101),Z3339⟩,⟨⟨(R Z613 u108 108),Z4128,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1435,(R Z2354 u42 42),Z3614⟩,⟨Z782,Z1569,(R Z2483 u108 108),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z807,Z1605,(R u52 Z2650 52)⟩,⟨⟨Z190,Z3985,Z190,Z190⟩,Z1036,(R u37 Z1873 37),Z3158⟩,⟨⟨(R u106 Z504 106),Z4064,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1222,Z2044,Z3439⟩,⟨⟨(R Z670 u69 69),Z4153,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),Z2385,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z823,Z1653,Z2753⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R u21 Z1077 21),(R u37 Z1909 37),(R Z3261 u125 125)⟩,⟨⟨Z533,Z4084,Z533,Z533⟩,Z1328,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3500⟩,⟨Z705,Z1519,Z2416,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z906,Z1750,Z2832⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,Z1129,Z1958,Z3317⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,Z1423,(R u101 Z2311 101),Z3572⟩,⟨Z753,Z1548,Z2439,Z3841⟩⟩,⟨⟨⟨Z172,Z3965,Z172,Z172⟩,Z953,Z1797,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,Z1182,(R u101 Z1998 101),Z3380⟩,⟨⟨(R Z617 u108 108),Z4133,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1439,(R u106 Z2361 106),Z3618⟩,⟨Z786,Z1574,(R Z2487 u108 108),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3897,(R u1 Z11 1),(R u1 Z11 1)⟩,Z791,Z1584,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z177,Z3971,Z177,Z177⟩,Z968,Z1817,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,(R u56 Z1197 56),(R u56 Z2017 56),Z3403⟩,⟨⟨(R Z644 u5 5),Z4140,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1444,(R u106 Z2368 106),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,Z812,(R (R Z1629 u28 28) u64 64),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,(R Z1041 u116 116),(R u101 Z1889 101),Z3199⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,(R u57 Z1245 57),Z2055,Z3452⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,Z1504,Z2392,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z847 1) 21),Z1658,Z2771⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,(R u21 Z1083 21),(R u101 Z1932 101),Z3297⟩,⟨⟨Z544,Z4089,Z544,Z544⟩,(R Z1340 u122 122),(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨Z719,Z1533,Z2424,Z3787⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z924,(R u106 Z1755 106),(R Z2856 u120 120)⟩,⟨⟨Z429,Z4032,Z429,Z429⟩,(R u21 Z1140 21),(R u37 Z1971 37),Z3323⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4111 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1428,Z2333,Z3579⟩,⟨Z774,Z1557,(R (R Z2461 u44 44) u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,Z1588,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z181,(R Z3978 u60 60),Z181,Z181⟩,Z972,Z1848,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u56 Z1202 56),(R u56 Z2025 56),Z3417⟩,⟨⟨Z650,(R Z4145 u60 60),Z650,Z650⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,Z1635,(R (R u52 Z2671 52) u60 60)⟩,⟨⟨Z300,Z3997,Z300,Z300⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z521,Z4074,Z521,Z521⟩,Z1293,(R u57 Z2076 57),Z3460⟩,⟨⟨Z691,Z4167,Z691,Z691⟩,Z1512,Z2401,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,Z883,(R u37 (R u1 Z1677 1) 37),(R Z2803 u120 120)⟩,⟨⟨Z386,Z4018,Z386,Z386⟩,(R u85 Z1107 85),(R u101 Z1936 101),Z3306⟩,⟨⟨Z548,(R Z4097 u60 60),Z548,Z548⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2278 37),Z3525⟩,⟨Z723,Z1539,Z2428,Z3825⟩⟩,⟨⟨⟨Z152,(R Z3958 u60 60),Z152,Z152⟩,Z930,Z1770,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4036,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z3331⟩,⟨⟨Z603,Z4125,Z603,Z603⟩,Z1432,Z2345,Z3610⟩,⟨Z778,Z1562,Z2477,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1596,(R Z2620 u59 59)⟩,⟨⟨Z185,Z3982,Z185,Z185⟩,(R Z1010 u28 28),(R (R Z1868 u108 108) u116 116),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z500 106),Z4060,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1216,(R u56 Z2030 56),Z3434⟩,⟨⟨(R Z666 u69 69),Z4149,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1470,Z2379,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z820,Z1647,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,(R u85 Z1069 85),Z1905,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R Z1313 u58 58),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3488⟩,⟨Z697,Z1516,Z2413,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,Z900,Z1712,(R u56 Z2815 56)⟩,⟨⟨Z401,Z4022,Z401,Z401⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R Z3314 u120 120)⟩,⟨⟨Z561,Z4101,Z561,Z561⟩,(R Z1388 u89 89),(R u37 Z2296 37),Z3566⟩,⟨Z747,Z1544,Z2433,Z3833⟩⟩,⟨⟨⟨Z159,Z3962,Z159,Z159⟩,Z941,Z1785,(R u57 Z2925 57)⟩,⟨⟨Z465,Z4041,Z465,Z465⟩,(R u85 Z1169 85),(R u101 Z1995 101),Z3341⟩,⟨⟨(R Z614 u108 108),(R Z4130 u60 60),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1436,(R u106 Z2356 106),Z3615⟩,⟨Z783,Z1571,(R Z2484 u108 108),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z808,Z1606,(R u52 Z2651 52)⟩,⟨⟨Z247,Z3987,Z247,Z247⟩,(R Z1037 u116 116),(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4065,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1225,Z2046,Z3443⟩,⟨⟨Z671,(R Z4156 u60 60),Z671,Z671⟩,(R (R Z1496 u89 89) u125 125),Z2387,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,Z827,Z1654,(R u56 Z2764 56)⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z3291⟩,⟨⟨Z539,Z4085,Z539,Z539⟩,(R (R Z1336 u89 89) u122 122),Z2170,Z3501⟩,⟨Z707,Z1520,Z2417,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z920,Z1751,Z2851⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z3318⟩,⟨⟨(R Z586 u28 28),Z4106,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1424,(R u101 Z2317 101),Z3574⟩,⟨Z760,Z1550,(R (R Z2456 u44 44) u64 64),Z3854⟩⟩,⟨⟨⟨Z173,Z3966,Z173,Z173⟩,Z954,Z1798,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z476,Z4045,Z476,Z476⟩,Z1187,(R u101 Z2000 101),Z3384⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1440,(R u106 Z2362 106),Z3619⟩,⟨Z787,Z1577,Z2511,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
