import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2510315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 1695939) (lf 69826438291503)) (node (node (lf 110512261111941) (lf 1925204) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849705) (lf 132505178579145) (lf 140754603065534)) (node (lf 5838659591) (lf 106115557073053) (lf 123709890977949) (lf 3178833)) (node (lf 423372451980951566) (lf 46734412161093) (lf 486445941139456068) (lf 139648446742556))) (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 15906513101) (lf 1974385)) (node (node (lf 918828892453707908) (lf 131956428636256) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 5839151123) (lf 3187075)) (node (lf 14563860617) (lf 69823216705591) (lf 8523620447) (lf 3285391)) (node (lf 123708011454621) (lf 56630687899719) (lf 130857454854342) (lf 1335380))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 4058707078566841466894) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 983147) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34088551858198) (lf 122610110881943) (lf 3309861)) (node (lf 102265051635858) (lf 1581121) (lf 1144037465621479630) (lf 105562780467216)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 66528037642313) (lf 17046986878))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419407) (lf 62127843418185) (lf 13946306040904549089338)) (node (lf 46731190509587) (lf 12819341499) (lf 4501428942933745877018) (lf 3277117)) (node (lf 8117414157133615939732) (lf 141300197728433) (lf 123709890961617) (lf 11275567132)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 62129722662989) (lf 17047027838)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214501430) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 13490266249) (lf 123159664394326) (lf 13490266249) (lf 13490266249)) (lf 97318390276241) (lf 132505178579089) (lf 17249067249)) (node (lf 14429642899) (lf 864795044787617948) (lf 15101304989) (lf 3277149)) (node (lf 4362346513) (lf 55530236715013) (lf 486445941139210276) (lf 1335348))) (node (node (node (lf 4630683653) (lf 12885721152) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 13758931085) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 876644) (lf 113809185431687) (lf 113809185431687)) (lf 92484965266054652776169490) (lf 50583239802948) (lf 3293443)) (node (lf 14563942537) (lf 8523341879) (lf 69825364418639) (lf 3162491)) (node (lf 123708011454609) (lf 56630687883271) (lf 1071984270166769830) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 1597540) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 14027448463) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 16107110512) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015642742935) (lf 122060287959190) (lf 3309863)) (node (lf 1286173) (lf 35738221944865) (lf 53332690051105) (lf 9664364560)) (node (lf 774711505958748292) (lf 44535120453701) (lf 132506789159081) (lf 1376323))) (node (node (node (lf 1188959098322862084) (lf 13422592072) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452239) (lf 62127843385361) (lf 2089087)) (node (lf 46732801187861) (lf 1548349) (lf 122060556427418) (lf 3227973)) (node (lf 2214813719) (lf 1153027620231151776) (lf 8302034753247350751392) (lf 10469531676)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 16175177933) (lf 1597492)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 6241787981) (lf 140203907735759)) (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 106114751733905) (lf 132506252353681) (lf 141304358904001)) (node (lf 118209782145171) (lf 69823350956091) (lf 53332690034775) (lf 3309923)) (node (lf 53328528777233) (lf 112713432342661) (lf 56631493189671) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 1695823) (lf 508966138500743216)) (node (node (lf 1187857) (lf 17046683748) (lf 1187857) (lf 1187857)) (lf 32988906012708) (lf 1761367) (lf 3211529)) (node (lf 118757323341960) (lf 106115691372719) (lf 123710025195735) (lf 3309947)) (node (lf 319523) (lf 118211393167559) (lf 66527500755045) (lf 15436374118))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 14966972559) (lf 1007667)) (node (lf 1812127763) (lf 12282282134) (lf 15101272279) (lf 3244331)) (node (lf 51131384602653) (lf 292768064666468384) (lf 436900847076114464) (lf 126453501706256)) (node (lf 56628540203047) (lf 468414498119122952) (lf 1925227) (lf 14362673238))) (node (node (node (lf 11342520455) (lf 131954818023496) (lf 11342520455) (lf 11342520455)) (lf 62126769446959) (lf 101553901350691461298487312) (lf 69827176546366)) (node (lf 10537312403) (lf 35738221977645) (lf 51133398294557) (lf 3293511)) (node (lf 6375612439) (lf 1597507) (lf 9445746396616225063072) (lf 117658213859356)) (node (lf 128104447402149) (lf 647235) (lf 1080994218401956012) (lf 15033172020)))) (node (node (node (node (lf 1335443) (lf 12214796342) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 7315628109) (lf 140203773255855)) (node (node (lf 112711552868493) (lf 15033204832) (lf 112711552868493) (lf 112711552868493)) (lf 8855301943827497320616) (lf 5839167571) (lf 17248821441)) (node (lf 10134659209) (lf 4362592303) (lf 69825498701911) (lf 3309933)) (node (lf 12953329821) (lf 1630279) (lf 468430992672604198) (lf 1597603))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 6375989319) (lf 132507192074449)) (node (node (lf 2951623176328392572936) (lf 15436021862) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 32988905898004) (lf 47834259308566) (lf 3277083)) (node (lf 10404369013426366930962) (lf 140200551833775) (lf 140202833862863) (lf 10939924496)) (node (lf 1368227) (lf 127007083520135) (lf 66527500755017) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 62127843434569) (lf 67076786634802)) (node (lf 10403111059) (lf 4094124083) (lf 1794139) (lf 3178801)) (node (lf 88521223397517) (lf 106115691323553) (lf 53332488618016) (lf 9664659472)) (node (lf 10847144907794593103878) (lf 110514274869385) (lf 1007723) (lf 1376363))) (node (node (node (lf 92918464454789) (lf 15033172052) (lf 92918464454789) (lf 92918464454789)) (lf 11215908654132681342992) (lf 132506252353743) (lf 141304358887615)) (node (lf 3691175955) (lf 11658617006051033448476) (lf 51132995575837) (lf 3244363)) (node (lf 279240770828025870) (lf 811075) (lf 59930162520101) (lf 10469859356)) (node (lf 792726454291169416) (lf 1695949) (lf 62129856897071) (lf 1925172))))) (node (node (node (node (node (lf 155655) (lf 12214362166) (lf 155655) (lf 155655)) (lf 1044931881915941000) (lf 1794255) (lf 69826438094895)) (node (node (lf 11342585993) (lf 16107044948) (lf 11342585993) (lf 11342585993)) (lf 106114751783057) (lf 114912724066449) (lf 140754602934462)) (node (lf 5838921751) (lf 12953559213) (lf 14832853149) (lf 3211601)) (node (lf 1318945) (lf 55530505183301) (lf 486445941139456036) (lf 1376291))) (node (node (node (lf 2483101701) (lf 12885590080) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 14027432077) (lf 62129856946257)) (node (node (lf 1171471) (lf 15033368672) (lf 1171471) (lf 1171471)) (lf 3557187603) (lf 51132995624981) (lf 3195139)) (node (lf 10805747849) (lf 8523341883) (lf 69825364451415) (lf 3309935)) (node (lf 12953329809) (lf 47833655336967) (lf 130857454854310) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 14027448519) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 1925240) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 30239925518358) (lf 122609976533143) (lf 3326245)) (node (lf 119857237680274) (lf 35738356260913) (lf 1144036915530088654) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 8486430125394151096454) (lf 132506789404873) (lf 1376308))) (node (node (node (lf 1122313) (lf 13422461000) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 62128917192781) (lf 2105565)) (node (lf 46732801122323) (lf 12685107355) (lf 14967087323) (lf 3326269)) (node (lf 8117414157133615939724) (lf 141300197630113) (lf 141302345474257) (lf 10469408796)) (node (lf 127004935774343) (lf 7969930299079227113608) (lf 62129722662957) (lf 12214255668)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 483363) (lf 1053962173398220994) (lf 140203907735783)) (node (node (lf 7379454313395251101828) (lf 14362116182) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030833321) (lf 132506252353737) (lf 17249067233)) (node (lf 12282159239) (lf 1564735) (lf 14832738461) (lf 3293533)) (node (lf 6509830161) (lf 55531042086981) (lf 1892455) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14832738445) (lf 508967238281003088)) (node (node (lf 113811198713999) (lf 1925220) (lf 113811198713999) (lf 113811198713999)) (lf 33538661834789) (lf 50583239802900) (lf 3326211)) (node (lf 87970997764232) (lf 8523341871) (lf 6376054863) (lf 3187075)) (node (lf 1008911880453062800) (lf 98530627489893313900199942) (lf 130857387475110) (lf 819235))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 118761685827734) (lf 3326247)) (node (lf 51129237069845) (lf 292768064666468384) (lf 53332689952801) (lf 117657408552976)) (node (lf 94569074278532) (lf 468418346611163204) (lf 131957033582792) (lf 1597608))) (node (node (node (lf 1188989884648439812) (lf 126457259802696) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 8781505959783715618958) (lf 62128917192721) (lf 69827243663423)) (node (lf 46732801122309) (lf 35738222026805) (lf 1810525) (lf 3260741)) (node (lf 4228128795) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 13087506460)) (node (lf 8486322024707362447522) (lf 8560262142083443753096) (lf 16175177901) (lf 13422362676)))) (node (node (node (node (lf 1204359) (lf 12214689846) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 7315529805) (lf 140203907735727)) (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607913) (lf 8855446076609906966728) (lf 141304358772929)) (node (lf 118209782145159) (lf 35738356211759) (lf 69825498701915) (lf 3342691)) (node (lf 53330676293661) (lf 112163609419970) (lf 61029808136231) (lf 548899))) (node (node (node (lf 10000375941) (lf 12885884992) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 5436465223) (lf 132507192107241)) (node (node (lf 44533509398543) (lf 15435915366) (lf 44533509398543) (lf 44533509398543)) (lf 32988906012692) (lf 52232641372183) (lf 3326217)) (node (lf 118757994446984) (lf 140200686117047) (lf 140202833862875) (lf 3342715)) (node (lf 417827) (lf 127007486189767) (lf 57731273498697) (lf 876579))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 16040714383) (lf 811091)) (node (lf 3025491222364862709779) (lf 104465886920854) (lf 14564384969) (lf 3260715)) (node (lf 51131384569877) (lf 35738289045536) (lf 53332622934048) (lf 9664552976)) (node (lf 56628003266567) (lf 468418346611163144) (lf 893035) (lf 15033761888))) (node (node (node (lf 13490004103) (lf 13422755912) (lf 13490004103) (lf 13490004103)) (lf 35737416605713) (lf 123709085573321) (lf 69827176415294)) (node (lf 10537312389) (lf 35738221977629) (lf 53332555767885) (lf 3342663)) (node (lf 6375858209) (lf 565315) (lf 6913040483) (lf 123155772080156)) (node (lf 97318121824393) (lf 745551) (lf 1957999) (lf 819252)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 6241755149) (lf 8855513644349823500462)) (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 6107603027) (lf 141303419248833)) (node (lf 14563860629) (lf 69823350956079) (lf 6510338135) (lf 3342701)) (node (lf 15100813469) (lf 47834058006599) (lf 495453140528185382) (lf 13422362659))) (node (node (node (lf 13221666949) (lf 688195) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 7449731143) (lf 132507057856721)) (node (node (lf 2951695242168969052168) (lf 139653412798566) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1499191) (lf 51682885550102) (lf 3326235)) (node (lf 102814874558611) (lf 864796144299327662) (lf 140202699612375) (lf 11275468816)) (node (lf 1351717) (lf 127008023109831) (lf 66528037642341) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 983107) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 62128917192783) (lf 8523833435)) (node (lf 84672462880915) (lf 8254890043) (lf 6376104027) (lf 3211569)) (node (lf 103914654638235) (lf 141300197744817) (lf 123710025179345) (lf 139647641436176)) (node (lf 100617059377319) (lf 119311039013063) (lf 1941739) (lf 1925288))) (node (node (node (lf 110510650499205) (lf 819284) (lf 110510650499205) (lf 110510650499205)) (lf 11216124826914795126800) (lf 123709085573265) (lf 141304358756543)) (node (lf 5838659603) (lf 106115557187741) (lf 12839366271999406604316) (lf 3260747)) (node (lf 423355958903881742) (lf 1614019) (lf 55531981545509) (lf 15771861020)) (node (lf 1044931881915957412) (lf 1679555) (lf 69826572574799) (lf 16107044916))))) (node (node (node (node (node (lf 548871) (lf 13087719478) (lf 548871) (lf 548871)) (lf 385069) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 13490069641) (lf 983124) (lf 13490069641) (lf 13490069641)) (lf 132504104607919) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 47832446984199) (lf 12953559197) (lf 15101305037) (lf 3342673)) (node (lf 4362346525) (lf 55531042054213) (lf 468429893160960036) (lf 1376419))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14832738501) (lf 62129856716849)) (node (node (lf 1140973575) (lf 139653010145376) (lf 1140973575) (lf 1140973575)) (lf 3959873587) (lf 46734814781461) (lf 3227907)) (node (lf 14563942549) (lf 4228309039) (lf 6376087639) (lf 3342703)) (node (lf 15100813457) (lf 56629748359175) (lf 1071984270166769830) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 14966989007) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34088551759894) (lf 122060287959238) (lf 3211559)) (node (lf 119859250954395) (lf 35738356260897) (lf 1843297) (lf 13087408144)) (node (lf 10773348923200854310916) (lf 8486466157489704943750) (lf 132506789404841) (lf 12215189558))) (node (node (node (lf 40133315338247) (lf 117661166649416) (lf 40133315338247) (lf 40133315338247)) (lf 12819226767) (lf 62128917192777) (lf 1810621)) (node (lf 29139004465157) (lf 12819325083) (lf 14832853147) (lf 3350935)) (node (lf 8117414155484147122316) (lf 869299194305052832) (lf 123709890896033) (lf 100066027552796)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 13429734148749316948012) (lf 12885426228)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 1679437) (lf 132507192058063)) (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 123709085524113) (lf 17249067201)) (node (lf 14429642887) (lf 35738356244535) (lf 1008927827197264028) (lf 3342685)) (node (lf 6510092321) (lf 55531042021381) (lf 61029942616135) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 15906480269) (lf 508967238281003056)) (node (node (lf 113259362508934) (lf 16107044964) (lf 113259362508934) (lf 113259362508934)) (lf 29140480991253) (lf 46734747664404) (lf 3350935)) (node (lf 972865490509791368) (lf 106115691405495) (lf 8523604055) (lf 3219847)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 1908841) (lf 1335396))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 16040714439) (lf 1007715)) (node (node (lf 1204243) (lf 17046683768) (lf 1204243) (lf 1204243)) (lf 12752183462) (lf 122060220711062) (lf 3162411)) (node (lf 51131384569883) (lf 35738289143856) (lf 53332555735073) (lf 123154966773776)) (node (lf 1368103) (lf 360328107062231048) (lf 131957033582760) (lf 13423149128))) (node (node (node (lf 92918464454791) (lf 13422649416) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 101553310987325458780586000) (lf 69826438225983)) (node (lf 10182836931262867980292) (lf 35738222026781) (lf 53332555817045) (lf 3211591)) (node (lf 2214780943) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 109961632350236)) (node (lf 8486285992611741450374) (lf 647245) (lf 132507057627309) (lf 688180)))) (node (node (node (node (lf 1335431) (lf 15772074038) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 6241755205) (lf 140203773452495)) (node (node (lf 95118293082253) (lf 14362280022) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 8265082710607389065360) (lf 17248952545)) (node (lf 963870385950048390) (lf 4362592311) (lf 6510338139) (lf 3178861)) (node (lf 53330676293649) (lf 109964384813188) (lf 495453140528414790) (lf 1597475))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 6376005711) (lf 132507192107217)) (node (node (lf 26940249612297) (lf 15772467302) (lf 26940249612297) (lf 26940249612297)) (lf 29140413874196) (lf 51682885648454) (lf 3211535)) (node (lf 118757994430600) (lf 140200686117039) (lf 123710025162959) (lf 85771570872336)) (node (lf 811043) (lf 127008023060679) (lf 66528037642343) (lf 1335403))) (node (node (node (lf 10134610055) (lf 1925315) (lf 10134610055) (lf 10134610055)) (lf 7449600047) (lf 1712209) (lf 811059)) (node (lf 10134659219) (lf 1531963) (lf 15101272265) (lf 3309867)) (node (lf 3394471143134332092428) (lf 35738154827808) (lf 436900847076114464) (lf 15771762704)) (node (lf 56628540137479) (lf 468418346611146760) (lf 909419) (lf 1376356))) (node (node (node (lf 110512261111943) (lf 139651399532616) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 132505178595529) (lf 69826371108926)) (node (lf 85771907383428) (lf 33538661785629) (lf 53332555767837) (lf 3162443)) (node (lf 4228079639) (lf 581699) (lf 106993846205060452603936802) (lf 10469802012)) (node (lf 128104984289447) (lf 745539) (lf 69826572574823) (lf 15435874356)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 8855301943827497320592) (lf 5704933395) (lf 1157564758318907584)) (node (lf 10805764233) (lf 8523358271) (lf 69825498701903) (lf 3211631)) (node (lf 106113677893777) (lf 56630151028807) (lf 131407277777095) (lf 13423108168))) (node (node (node (lf 13221798021) (lf 1597524) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 5302181903) (lf 132507057660081)) (node (node (lf 114910844559501) (lf 16107044971) (lf 114910844559501) (lf 114910844559501)) (lf 34638307581975) (lf 423386199232135190) (lf 3178789)) (node (lf 120407060603027) (lf 1144019871287689390) (lf 140202699579599) (lf 9664102416)) (node (lf 55528894341157) (lf 118211393151111) (lf 62129454227529) (lf 983075))) (node (node (node (lf 13355901063) (lf 1597560) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 53331750412305) (lf 8523833403)) (node (lf 1220629) (lf 4228341811) (lf 6241869907) (lf 3244337)) (node (lf 6936696433977169445004) (lf 141300197744801) (lf 123710025113761) (lf 10469269532)) (node (lf 127005338443943) (lf 114912455614601) (lf 1958123) (lf 16107503728))) (node (node (node (lf 11342520453) (lf 15435874388) (lf 11342520453) (lf 11342520453)) (lf 106114751783081) (lf 132505178595473) (lf 140203773386943)) (node (lf 47832446984211) (lf 12953559227) (lf 12839352759550854397980) (lf 3293515)) (node (lf 423372451980984342) (lf 1630403) (lf 57731139018789) (lf 131951865233436)) (node (lf 8560081976655523119240) (lf 1794253) (lf 69826572574767) (lf 983092))))) (node (node (node (node (node (lf 286739) (lf 109963377180726) (lf 286739) (lf 286739)) (lf 483373) (lf 1794243) (lf 110621361578709332567638062)) (node (node (lf 110512261177481) (lf 17046683732) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766697) (lf 123709085556881) (lf 140203706269886)) (node (lf 12282159251) (lf 12684992669) (lf 123709890863261) (lf 3178845)) (node (lf 6509830173) (lf 46734143692805) (lf 486444291670442020) (lf 426019))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 15906480325) (lf 62129722695729)) (node (node (lf 9961593105863934074886) (lf 15435874404) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691405331) (lf 51132995510293) (lf 3252619)) (node (lf 14563844233) (lf 69823216672815) (lf 8523604059) (lf 3252619)) (node (lf 15101075617) (lf 56630687948871) (lf 127558852591782) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 819267) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 279253416822489110) (lf 999917878962077846) (lf 3227943)) (node (lf 119859250946194) (lf 35738356162593) (lf 53332690051153) (lf 109960827043856)) (node (lf 95119098552453) (lf 1646665) (lf 128108608430249) (lf 12886278208))) (node (node (node (lf 40133315338245) (lf 123158724870216) (lf 40133315338245) (lf 40133315338245)) (lf 16040583343) (lf 53331750363153) (lf 140753327849660)) (node (lf 46731190509573) (lf 104466222637210) (lf 14967070875) (lf 3178821)) (node (lf 8117414157133615890572) (lf 1153027620231151792) (lf 9445746397716005191888) (lf 105563585773596)) (node (lf 127005875298439) (lf 8560262138234951729288) (lf 13429720636300764741676) (lf 548916)))) (node (node (node (node (lf 1335429) (lf 12214632502) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 5436448837) (lf 132507192058031)) (node (node (lf 42333143965709) (lf 14362173526) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607917) (lf 132505178546321) (lf 141304358904033)) (node (lf 14429905047) (lf 4362592315) (lf 1826911) (lf 3318163)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 61029942616103) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 8707854109071898083468) (lf 508967238012370992)) (node (node (lf 113261375774854) (lf 983140) (lf 113261375774854) (lf 113261375774854)) (lf 33538661720085) (lf 50583239688212) (lf 3178761)) (node (lf 118757994446996) (lf 140200686117051) (lf 8523604047) (lf 3277179)) (node (lf 303139) (lf 98531217821735768159698950) (lf 62129454243941) (lf 15435874339))) (node (node (node (lf 10134560903) (lf 876611) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 16040845519) (lf 1007699)) (node (lf 1543675923) (lf 12752183446) (lf 123709622509769) (lf 3195179)) (node (lf 51129505521685) (lf 35738289143840) (lf 53332622934096) (lf 9664495632)) (node (lf 30239724199943) (lf 3837283095438648967176) (lf 131957033337000) (lf 1376340))) (node (node (node (lf 110510650499207) (lf 15772221512) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 101553901283135817486237712) (lf 69827176546398)) (node (lf 10182981046450943836164) (lf 33539064504349) (lf 53332555816989) (lf 3227975)) (node (lf 4228128791) (lf 1153027620096835744) (lf 9445746397715736690848) (lf 10469670940)) (node (lf 8486322024707295297670) (lf 630851) (lf 15906480301) (lf 14362001460)))) (node (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 7315497029) (lf 140203773452463)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 7084346957107568115856) (lf 8855378520966094717072) (lf 17248952513)) (node (lf 10805764245) (lf 69823350956087) (lf 53332690001999) (lf 3244397)) (node (lf 10805813393) (lf 112163408068740) (lf 495453140528414758) (lf 1335363))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 7449747535) (lf 132507192107185)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 270245118056103956) (lf 51682885648406) (lf 3178773)) (node (lf 1269787) (lf 140200551866551) (lf 140202833862871) (lf 9663963152)) (node (lf 1351843) (lf 118210990497927) (lf 62129454243913) (lf 1925283))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 4058562945784431820814) (lf 53331750412361) (lf 679987)) (node (lf 10403094675) (lf 4228358203) (lf 123159866687688) (lf 3326251)) (node (lf 88521223397525) (lf 106115691421873) (lf 53332622835744) (lf 131951059927056)) (node (lf 10846928735012479320070) (lf 114912455614661) (lf 876643) (lf 15436415078))) (node (node (node (lf 9731907717) (lf 14362001492) (lf 9731907717) (lf 9731907717)) (lf 62126769446929) (lf 114912858284177) (lf 572024230268092478)) (node (lf 1237015) (lf 11658630518499585654812) (lf 53332555702301) (lf 3195211)) (node (lf 6375858199) (lf 680003) (lf 59930162520133) (lf 126454307012636)) (node (lf 128104984289417) (lf 12175328519692063703106) (lf 62129856897103) (lf 876596)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 6107619411) (lf 3162371)) (node (lf 14563942551) (lf 4228341815) (lf 6510338127) (lf 3244399)) (node (lf 123705863938193) (lf 43435608825863) (lf 128108608413863) (lf 688163))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 7449862223) (lf 141303419117745)) (node (node (lf 114910844690577) (lf 16108052592) (lf 114910844690577) (lf 114910844690577)) (lf 34088551858214) (lf 122610110881991) (lf 3227941)) (node (lf 120409073885339) (lf 1144019321196298414) (lf 1008928926708973774) (lf 100065222246416)) (node (lf 55528357404677) (lf 127008023044231) (lf 66527500738633) (lf 1335416))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 53331750395977) (lf 8255135803)) (node (lf 29139004465171) (lf 4501284810151336230938) (lf 8255152219) (lf 3309875)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 141302345490593) (lf 10940022812)) (node (lf 100616656707719) (lf 128107668971721) (lf 1941613) (lf 1376376))) (node (node (node (lf 13490004101) (lf 876628) (lf 13490004101) (lf 13490004101)) (lf 97318524493969) (lf 123709085556937) (lf 140754603065566)) (node (lf 3691175943) (lf 12685107357) (lf 15101305051) (lf 3342667)) (node (lf 423372451980984334) (lf 1613893) (lf 59930162274341) (lf 10469965852)) (node (lf 1044928033423917192) (lf 1925325) (lf 69826438291535) (lf 17046683700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19821efc3df0925 0xc541a746618bb2 0x12d2468c185119f 0x145c25a48d38742) (w 0x16d440b48d5874e 0x126425b48d79022 0xcbc19a822091b3 0x2376327867291b7)) (q (w 0x131246fc5c707c9 0x195416148e18a7a 0x98c16948e38b32 0xc1c11083390d02) (w 0x712472c66705fe 0x2434f86a10d7a 0x23a62fa867091cf 0x55e0ab80d70281))) (q (q (w 0x57c0b382e3028d 0x23b632882c091d7 0x195c25b48ef8ce6 0x23ce14f82c091e3) (w 0x40c25c48f58206 0x14b425b48f78932 0x131a47cc4990206 0x165247dc5350762)) (q (w 0x135443948fd8ae6 0x1cb437b48ff9146 0x240e24c84b49203 0x18ba482c6930ad5) (w 0x134c44449078b6a 0x1354432490990ce 0x20ca484c90909a2 0x1612485c8cd0d1a)))) (q (q (q (w 0x7842d3490d8ca6 0x24461da84ca921f 0x12b2489c64f0cdd 0x135441349158932) (w 0x135445249179042 0xc5c339491990ea 0x24762d888989237 0x221a48fc2870441)) (q (w 0x24863d0888111b6 0xafa491c29f0569 0xdba129c253049e 0x122c2b849258526) (w 0x1db426a8772924f 0x24ae18583529253 0xfdc36a870f0df9 0x77c168492d841a))) (q (q (w 0x24c61498366925f 0xb3a499c3b70039 0x1ab436b49358616 0x66409946d7841a) (w 0x24e61db84ca926f 0xb2a49dc333059d 0x19542c2493d83be 0x25062fa8674927f)) (q (w 0x10761f3841d07d1 0x724a1c2310441 0x199a42ec7bf10ba 0x251e28589458bd2) (w 0x252643984d31129 0x1f924a5c3370441 0x24ca4a6c7f1034e 0x69c411493386fa))))) (q (q (q (q (w 0x69c412494f90f2 0x66441349519112 0x6e40ff49538336 0x177c3334955836e) (w 0x256618b835292af 0x1eea4adc65b0ce5 0x159a4aec9550b92 0x195c256495f8a0a)) (q (w 0x1b5636a820c92c3 0x258e2e381e30401 0x187a4b2c5f5120d 0x8c414e4967889a) (w 0x25ae0f082d092d3 0x112c27184250815 0x25a24b6c56f0ae2 0xb2c10081ff0672))) (q (q (w 0x171c4b7c1e112d3 0x25ce09e84e892e3 0x192a4bac5f30ce9 0x12da4bbc5eb0516) (w 0xb443c6497991ba 0x8ec321497b8372 0x724bec5c90406 0x155a4bfc10b020e)) (q (w 0xa4c10049818a32 0x25fc40d49838b92 0xc141b7497f90c2 0xecc43249858332) (w 0x21409649878776 0x262e04281329313 0xafa4c6c3150699 0x374098498f862e)))) (q (q (q (w 0x3cc09a499181ee 0x265632b82b29327 0x1c724cbc51b0969 0x240630283f71202) (w 0x6344ccc31d06a5 0x267639386a49337 0x1be24cfc0090da2 0x26761fb8009133a)) (q (w 0x1be24d0c29f0561 0x146425a49a38e4e 0x269e0ca8558934b 0xafa4d4c5210aad) (w 0xa7c15f49ab8caa 0xbfc1838220935b 0x98613080ae935f 0x26c618e85210ce5))) (q (q (w 0x1602355c6ad0d55 0x26b2356c4a90ca6 0x3a425549b3862e 0xca415f49b589ea) (w 0xe1441049b7853e 0x11942ac49b99052 0x26f623585569377 0x224dfc3850951)) (q (w 0x12aa352c6a70d4a 0x9641b346a78932 0xe143b649c184be 0x195c25549c38eea) (w 0xe143f949c5856a 0xe1440349c78fd6 0x77411049c9901e 0x273618586709397)))))) (q (q (q (q (q (w 0xf2a4cfc99f0419 0x1b4410649cf88ca 0x274618586868da3 0x274e3e681e1100d) (w 0xfda4eac64d0b01 0x16f41e546f98df2 0x84c19d49d7870a 0x276e4b082b493b3)) (q (w 0x263c4eec6511235 0x1194235874693bf 0x278e048816693c3 0x12a24f2c6510ce5) (w 0x1a7c00449e789e6 0x13d42a9469f8d42 0x27a619986808d43 0xb124f5c1e10f8d))) (q (q (w 0x12644d249ed862a 0x27c627a876493df 0xb0a4f9c4f50ee1 0x146c44b49f5853e) (w 0x25414480ca93ef 0x27ee04a80c693f3 0x20024fec51b0aad 0x25c24949eb93d6)) (q (w 0x27fe0cb80c10192 0x280607484f50d4d 0xcf2501c0770185 0x108c2494a058276) (w 0x26b2503c0c90182 0x3a42574a09862a 0x2836031812a9417 0x4d2501c0911405)))) (q (q (q (w 0x3dc25c4a0f8112 0x284e0c685529423 0x15a250ac5210aa5 0x60c1a74a178886) (w 0x14b418e86729433 0x192421086429437 0x16543268676943b 0x28863298594943f)) (q (w 0xa3446d4a238972 0x19ba512c36906de 0x84c19e4a278bea 0x185c1104a29841e) (w 0x28b629884c49457 0x882517c1110995 0x12b2518c2fb0602 0x17c1684a339372))) (q (q (w 0x113430e4a3580ba 0x17fc300892c946f 0x28ee32985989473 0x7b251ec4eb0acd) (w 0xb441678a3504be 0x28c251fc10f0996 0x29061b6836f0662 0x15c2521c64d0b29)) (q (w 0x12a2522c50508fe 0x271c2564a478792 0x25ea524c3c70932 0x28fe51f8a4b821e) (w 0x293623c85350add 0x293e29885010ad5 0x16aa528c07f1325 0x29562f98a538732))))) (q (q (q (q (w 0x167e265859f05a1 0x4ba52bc0f705a1 0xdb252cc133005a 0xa3c1104a5b84b2) (w 0xda41b7832d0662 0x297e0f282cc94bb 0x12ea530ca3b0971 0xcb41104a638742)) (q (w 0x299e19982cc94cb 0x21f2534c5f30b41 0x12e2535c8830bea 0x96c4a14a6d8742) (w 0x29be29688d89287 0x1a02538c46907a9 0x236c1b68a7384ba 0x29de210857094eb))) (q (q (w 0x131a355c6ab0011 0xc2c1b44a798a62 0x296c1664a7b85d2 0x29bc4484a7d8662) (w 0xb4253fc0f7021e 0x40c40b4a8183ce 0x252e19c894a9507 0xce434082630599)) (q (w 0x2a1e2b98596950b 0xd42544c5370991 0xc2c1654a8b863a 0x19d4547c1cd151b) (w 0x2a4e2fa862c9523 0x2a5618585f30d0d 0xb2a54bc30b0599 0x252c1674a9984b2)))) (q (q (q (w 0x2a762b985989537 0x170c1f44a9f8742 0xaec5254aa18916 0xc0c17e82209497) (w 0x29a61cc8a689547 0xdb2539ca731545 0x16aa54cc3311532 0xee45504aa58be6)) (q (w 0x2a9e18586829543 0xe3c1fb89a30dd1 0x15e02b82608dd3 0x187a0f5c1b903d5) (w 0xdf41e242618bba 0x186e2ee861a878b 0xf021e1c37d0785 0xdec1c943c186fa))) (q (q (w 0xe5e1bd83968727 0x23ea1cac37b0729 0x6e40f4461f899e 0x7be0dc81ee83d3) (w 0x18720f6c1b903d9 0x176c2f8461d8bba 0x7260db81c88be3 0x259a0e5c1b70395)) (q (w 0x6dc4a148fb8bba 0x259e2ee8a369287 0x17922f3c5d30bcd 0x6c40eb45e58ba6) (w 0x7660d881d883af 0xe3a154c1b30551 0xdd41d5438f86e6 0xebe1ba83ae8757))))))) (q (q (q (q (q (q (w 0x70a1d6c3750759 0x175430341c3835e 0x18262ea86088c0f 0x15d2302c5d50c09) (w 0x6bc0e245758bae 0x258e03a8962838b 0x280a4bfc7c112fd 0x16cc54f49a3832e)) (q (w 0x27b608189ec9407 0x25b24bec28b12f9 0xd84539496d86f6 0x28de2ea8a3886c3) (w 0x239a51cc2bb147d 0x1aa400448e7835e 0x2635180088d53 0x832351c6cd0419))) (q (q (w 0x1b4c10646cd8d9e 0xaa636f82a8841b 0xfda367c6f507ed 0x1bec1fb46d38dee) (w 0x1bd637e83f68dbf 0x15d21fbc6ff07ed 0x1c442ba46f78e26 0x1bee39786608aeb)) (q (w 0x198237ec7330cc1 0x1ca433046ff8e62 0x1a8e39586a28cc3 0x1982367c72b0d9d) (w 0x1cb400446618e56 0x1b3639686cc8013 0x1afa369c72d0da5 0x1c9c36346bf8e4e)))) (q (q (q (w 0x1bbe39386ee8d8f 0x832375c7210dd5 0x1c8436f420d8e42 0x1bc638786f08dbf) (w 0x1aa2385c70f0e15 0x1c3c37a46a98e1e 0x1b0e37286c28deb 0x1b2a35dc6e50d75)) (q (w 0x1b9435946cb8dca 0x1b8e37286e28d67 0x72372c8550039 0xdec00e44018802) (w 0x1c3e3ca801c86f7 0x72388c8530039 0xdf400e437186e2 0xfee1fd801c86fb))) (q (q (w 0x72203c4070039 0x212400e47138f96 0x1c9e41c801c8e43 0x72394c83d0039) (w 0x218400e472b903e 0x1cbe42c801c8e5b 0x72398c8410039 0x213400e4733900a)) (q (w 0x1f2e422801c8f2b 0x723f4c7e90039 0x1dac00e47458e8a 0x6e00d840a803b) (w 0x102a3b5c7990815 0x5c20540118022 0x102e3db876a802f 0x1c3a372c7b70dc9))))) (q (q (q (q (w 0x1ed438841ad835a 0xdc63cb83708e1f 0x15d237bc1b50ded 0x1e143894575836a) (w 0x1c4e3d687208e23 0x1ca2390c79d0e4d 0x1e4439547278f42 0x1cae3e0872c8e53)) (q (w 0x1cc2396c7bb0e5d 0x1e34399472f8f4a 0x1cce3d887948e63 0x1fa23b5c7a90f95) (w 0x1ce43a247958f12 0x763af801c8e73 0xad21b0c35706c1 0x41c39447458caa))) (q (q (w 0x24fc15847998216 0x1f2e0398aa08f6f 0x1fa615182a1133d 0x4400b801b10b9) (w 0x41c42e48059186 0x40c160481f8216 0x2a445434839862a 0x8c40e5483d8bea)) (q (w 0x78c2e3896303fe 0x211619488f49083 0xd3a424c29f0565 0xbcc1aa484d863a) (w 0x215607484ac90a7 0x216624585c907d1 0x24b2430c2f31099 0x16142e98229082e)))) (q (q (q (w 0xe843fa499f8b06 0x182c3214a3f8fd6 0x99c19d4a738b8a 0x1a92548c67f0d06) (w 0x12dc25d84a10746 0x14ac29286f4953f 0x1fec2fa87f49543 0x22c41c288749553)) (q (w 0xc7418a881a9557 0x2abe14f8838955b 0x1fca558c27706a5 0x232a559c7fb0b76) (w 0x205a55ac8b10b76 0x22c255bc80f0b76 0x21a255cc8750b7e 0x201a55dc5bb0b82))) (q (q (w 0x220a55ec80f0b7e 0x22da55fc87b0b76 0x159a560c5b10b76 0x2b1629c8ac388f2) (w 0x1fca563c315100d 0x250a564c7eb0b7e 0x8040ff82cd066e 0x1e52565c1e10b8a)) (q (w 0x1a02566c10b020e 0x7842d14acf8c16 0xdb2569c60b15a3 0x2a8c1b08335866a) (w 0xa0c1468a6486c3 0xdb2532c36f06d2 0x2a8c1418ad58662 0xd841b44a6594ca)))))) (q (q (q (q (q (w 0x96c13280c086c3 0x127424d899c95af 0x2b6623283d4933b 0xaca56dc50f0999) (w 0xa0c1104add92c2 0xc2c1b24283851a 0x2b86289895a95bf 0x2b8e22d846307ed)) (q (w 0x154a572c5e10c55 0x2ba62778ae78a2a 0x2bae2f9850f0cfd 0x2bb62e985d50c59) (w 0x1efc46182830eb1 0x1bd438c85e695df 0x2bc620b84ae8bcf 0x12b2579c2a70581))) (q (q (w 0x13b42544af581ba 0x13b4289855295ef 0x2b9e2768ae695f3 0x18ba57dc8dd0955) (w 0x8343704afd8be6 0x148433a42f985f2 0x23ba580c32915ff 0x1314265850f01ee)) (q (w 0x2c161d888e09607 0x2c1e2b985f50b29 0x4400b801b0e51 0x2c2e32882be9613) (w 0x32a586c0f70991 0x1a0a587c09100f6 0x118c2ac4b118d1a 0xc8e19186729627)))) (q (q (q (w 0x1a1a58ac14702c5 0xa9432c4b178666 0x91c12586709633 0xddc1b984a89637) (w 0x91c1258674963b 0x1b3c38a85e4963f 0x174c11484131643 0x2c862e98b209647)) (q (w 0x91c1228b0b1635 0x1b6635186d89617 0x11bc380c6cf0e01 0x2c961da84c488df) (w 0x19fa593c2290bc9 0x175c2c14b298d12 0x2cb634486829657 0xb12597c3330d05))) (q (q (w 0x1662598c247048a 0x9145434b338092 0xe2c4ce4b358496 0x2cde58e84ab095e) (w 0x10e459cc43f0b29 0x2cce0238b329677 0x2c9a59ec6a50db9 0x182c3244b3f8826)) (q (w 0x2d0e2b985809683 0x2d164008697102d 0x2d1e20a84190b11 0x2d2642b86971039) (w 0x174c59386d70e35 0x17642ea866e964f 0xc4432e86729697 0x1a243468830969b))))) (q (q (q (q (w 0x20d434b88ca969f 0x10642c04b51969e 0x2d561da85a096a7 0x2cca5abc60b0b86) (w 0x123c1f24b598ae6 0x2cae2e98b2a96b7 0x1c4a5aec03d06f5 0x2d7e008801b002e)) (q (w 0x5825b0c60b0b51 0xc2c3394b6381ba 0x2d760db8b5c96cb 0x2c225b3c50f098d) (w 0x104c3564b09905e 0xe645b34b69881e 0x2dae18c835296cf 0x2db62e985d70b01))) (q (q (w 0x19fa5b7c65d0ce1 0x7341694b718c22 0x2dce00d837c85a7 0x13325bac6ef0df1) (w 0x192a5bbc6870592 0x182c2d14b798bbe 0x1cba5bec5c316f7 0x224400d8011002e)) (q (w 0x2e061da84cc96ff 0x2e0e1db81130995 0x24b25c2c94b0d05 0x126c2544b87969a) (w 0x142c28188049713 0x27764ee82c09717 0x2e3634888db0d05 0x1a4414788db0d01)))) (q (q (q (w 0x2e4615282c0971f 0xfa25c9c399098d 0x2e5e2e18b95876a 0x2e6623a84811009) (w 0x1bd25cdc60b0cfd 0x1be25cec51d0a26 0x2bda5cfc51d0a26 0xa141104af78936)) (q (w 0x19fc4634ba1851e 0xe642664ba38bba 0xec41db8b72974b 0x6c00b872c96e7) (w 0x2b8c2ac4ba7917e 0x10741cb83e69753 0x277618b89dc9757 0x169c2d0826303d1))) (q (q (w 0xfa401883e083d3 0x2ebe1cb83e0975b 0x19fc5d8c2670c35 0x17cc5434bb38d06) (w 0xedc08984c6976b 0x2ee61cb83e2976f 0x14845ddc31d0ce9 0x2efe223861c977b)) (q (w 0x115c1e584390aad 0x2dae1378b6a9783 0x2ce25e1cb3506a5 0x2c7441d4b39873a) (w 0x2f1e18a82c0978b 0x155a5e4c1bb03f9 0x12c1d54b3b9676 0x1b6636c827a8757)))))))) (q (q (q (q (q (q (q (w 0x2f2e18981d1057d 0x16525e6c1d50585 0x2cec5e7c4370866 0x2f0e18c8bc29677) (w 0xdd41b983cb106d 0x2f4e28f855697a3 0x17241da81e116c1 0x2f5e29d84c497ab)) (q (w 0x16825ecc22d0385 0x2b4a5edc60b0b86 0x11341e14ad38b8a 0x130c1e04bdd8b3a) (w 0x1a825efc05d0896 0x193c4694be18326 0x2f96239856e97c7 0x1c425f3c61b0d01))) (q (q (w 0x4c0454be980e6 0x2964097813301ea 0x8d611a829a97d7 0x199a14dc33306c1) (w 0x2b5211ac36f046a 0x297417e8aa31742 0x2976087812e86c3 0xf425c7c60b171d)) (q (w 0x14c1e14bed870a 0x1324265853517df 0x2fce074876097e3 0x1f725fac10f0991) (w 0xa6a5fbc7d50b76 0x1a34340429b8d1a 0xd8634b836097f3 0x132a5fdc4650aad)))) (q (q (q (w 0x167430d4bfd821e 0x3006235863097ff 0x29d61808a751461 0xf0a531c51b14c5) (w 0x300e26584c90896 0x30162fb839d0b29 0x301e18e85211281 0x2362604c51b11b1)) (q (w 0x13c09a4c0b8206 0x1b9c1c74c0d825e 0x25406546e78d3e 0x30461828760981f) (w 0x234a609c52117f5 0x3745064a3b9476 0x1c42506c4ad07aa 0x27f260ac0f101e6))) (q (q (w 0x1dc0954c17831a 0x67439d4c1981e6 0x307602d81ec9837 0x2c8260fc5fb0cdd) (w 0xe142c24c21845a 0x96612c81ec9847 0x2992612c48b0c95 0x9dc31741a98352)) (q (w 0x309e1c284ae94cb 0x30a62b985af0b05 0x15aa615c48b0add 0x1f44c94c2d8d32) (w 0x30c618a8352985f 0x12ba25ec52d0979 0x14645f04c3389ea 0x30de0c589bc986b))))) (q (q (q (q (w 0x30e61b983770959 0x199c2f88ba106dd 0x217a61dc79710a2 0x2d24346846b1352) (w 0x26c3a1818b1876 0xc140b383710122 0x1da40cc813d027e 0x1f9c61c80dd01d2)) (q (w 0xd0427283fd1076 0x30e60c385528137 0xdd447b4c3b8a36 0x30fe41f8c3d9076) (w 0x69c6168c4189a2 0x139c272809b1086 0x133c2b3409b9006 0x17044e74c2d8916))) (q (q (w 0x2c9a621c37306ea 0xabc2c385850c4e 0xd3c122822705d6 0xc540c68a0906a6) (w 0x20ec42387e7095a 0xde41b9879306ee 0x83437d462787de 0x211c2df8580988b)) (q (w 0x311e1bc83730bbe 0xde41b985bb0b01 0x20dc2e08bd09893 0x1322625c455091a) (w 0x20fc07b8c4d89a2 0x207418a88390582 0x313e40184e7053e 0x1f9a628c5bf106d)))) (q (q (q (w 0x200c3138843189e 0x2f4204dc09b103a 0xc544794c4f98a2 0x1da2629c0f718a3) (w 0x324366815905da 0x29c04186b5018a 0x155c22a80b30e86 0x14427879307e2)) (q (w 0x28c1a7822704da 0xd4c09b817f0492 0x163e4818d062a 0xbac32c82451889) (w 0x89c3f3829f135a 0x142908353069e 0x1e4c1bb8315031a 0x210c1fa8379109e))) (q (q (w 0xb6c58c40a7903a 0x200a0acc37906ee 0x14d450b40a7814e 0x27604e88ea8493) (w 0x21441b881430022 0x131406c824907e3 0x211a1fac5371512 0x4b403183d10b7e)) (q (w 0x2c0c12483f101b2 0xdcc1ba83f510be 0xfd618a883709a2 0x2a2442f88610fcd) (w 0x66c3b4814301b2 0xfd626883f50306 0xfd235ac19b0285 0x20ec1b9837715ea)))))) (q (q (q (q (q (w 0x14d4239856887eb 0x50c07983f091d7 0xfc626888eb06e2 0x4b4475c0890f91) (w 0x13441f880d701b2 0x312442b40d787ea 0x199c2ef85e9108e 0x187c00d84c90abe)) (q (w 0x1ad40a280d905c6 0x13441fa80d70336 0xdd425e40d790a2 0x1f220a2c10306ee) (w 0x35c61f43f180fa 0x200c04d881d014e 0x6c00883708137 0x20ec2758b1c814f))) (q (q (w 0xaca04dc09b01af 0x23ac41b43f581d2 0x285e61e8802897b 0x50a58cc3f10269) (w 0xc143334c3d8332 0x31262698c3e988b 0x115442b869b0ad9 0x18c1e883cd0b82)) (q (w 0x69c07b850f0256 0x20fc26b84b9096a 0x20dc1b9837706ea 0x31561498984879b) (w 0x13d45a488570ed2 0xf3426888431886 0x12b406e8c49106e 0xdcc1bb883b178a)))) (q (q (q (w 0x30f21e6c7c90682 0x3126098813501b2 0x1f2462bc0890261 0x31260448c4898b3) (w 0x210c3b484f51789 0x316e41d81a70332 0x4d406c83f106e1 0x35c62d83cd025e)) (q (w 0x20ec57a809b1006 0x7ea04dc37306ee 0x20da1f8c2930b92 0x20da62ec84b1222) (w 0x2eb45d74c47988e 0x317e18582c0975f 0x56411385bb164d 0xd4c1a785850b0e))) (q (q (w 0xfbc1bc83730f26 0x26e04d885a82b3 0x132a1f7c47b0add 0x4aa630c4c90896) (w 0xb943414c638106 0x14dc557883e98cb 0x9b4185836c98cf 0x131402e84c898d3)) (q (w 0xdcc1ba89ce98d7 0xc540c68352939f 0x31be02d84ca98db 0xaca638c0710401) (w 0xef42664c7385e6 0x217c290800498eb 0xddc57a812c98ef 0x139c61e8c7986e6))))) (q (q (q (q (w 0xedc2698073098e 0x4340098c43106e 0x20745a4883b187b 0x31de41f885b18ee) (w 0x134c263850f0009 0x215c6218837076e 0x215a002c10d0d12 0x1440e8691187a)) (q (w 0x285c41f8c771076 0x16401885b0136 0xc140398c470ccd 0x3741e68769025a) (w 0x12b462d84eb09ea 0xdcc1bb883b163a 0x189c40e43cd821a 0x200c42d809b079a))) (q (q (w 0x164018c3f000a 0x516345814510bd 0x20ec3b480e90fcd 0xf361b9883b122a) (w 0x15ac22a84d5189d 0x211c25a850f0ada 0x66c284837706ea 0x216c0028843079a)) (q (w 0x144218803028a 0xf3653b8666828b 0x434265805318f1 0x4c27386b51076) (w 0x69c2b5462789a2 0xbcc4244a778d32 0x13443138c6a963b 0x210c04d8145107e)))) (q (q (q (w 0xa7c32c4005800a 0x516149864a8137 0x2452313cc411005 0x1a542b84c3d81ba) (w 0x310629b8566987f 0x29e4288017014d 0x13a2621c25b0c8d 0xdd41e84c478a62)) (q (w 0xddc57a4c4f86e6 0x30fa63bc83b06e6 0x27a63cc4850a0e 0x58411e84911632) (w 0x66c0af8c79187e 0x12b427580e90ed2 0x141b98377178a 0x189c63b883b0fce))) (q (q (w 0x1d0c13b898c847b 0x14c429a80a69633 0x15a428784b5107e 0xddc1ba8b191896) (w 0x2c6618b834c814f 0x1d0c633827710be 0x29c21180970ad2 0x66c0af816105d2)) (q (w 0x12b427580e90ed2 0x141b98377178a 0x189c63b883b0fce 0x29e11e88571006) (w 0x31dc002830502c1 0x57e06b80a7103a 0x8f61b9837710a9 0x8f43b481a102bd))))))) (q (q (q (q (q (q (w 0x1f9c41d80a7103a 0x57e29984e8814f 0xf8a211c3290581 0xed42d4462780fe) (w 0x2f1618b82c08b53 0x11a43174c3f853e 0x29c42d4c4b84ee 0x122404b80ca814f)) (q (w 0x31de23a864898cf 0x1b6642787930db1 0xd3a427c50f0aad 0xf0c2624c798326) (w 0xdcc2d8858098f7 0x18f41014c7d86f2 0x20dc04484d3172e 0x16b42dd85bf10ae))) (q (q (w 0x16043e4884b0376 0xde41b98c7d0b0e 0x177c42d8a17107e 0x31f60c6834e8b0f) (w 0x207430986810616 0xfd43b48305135e 0x1a24333883b05d2 0x29c42188510f2e)) (q (w 0x31fe401829f01ae 0x12b412882af02b1 0x63433a884d1366 0xdcc1bb883b0a42) (w 0x217c18b80a71086 0x200c42d858718fe 0x1da44da883a82b3 0x2d243338c7f860a)))) (q (q (q (w 0xddc3108159103a 0x161c06b80a71086 0x210c1bb8c7e82b3 0x2d8c3b44587814e) (w 0x20ec62d823d095a 0x141b983770b0e 0x60c467400581ae 0x2f1a11ec80301af)) (q (w 0x134c11e812d01ee 0x20dc06e82af0112 0x207441d89cf095a 0x16ec2c287c9000a) (w 0xddc14f815910ae 0x29c421837906e6 0x216c50b883f1006 0x2fc2002c8470fce))) (q (q (w 0x1408782d103c2 0x56624583ea814f 0x8f61bb8375132d 0x7840ff4587907e) (w 0x233e03981329007 0x12e441f49978216 0xddc1ba80f7021e 0xdd425c49cf800a)) (q (w 0x3740954a1786ee 0x2d8e12886069693 0x19625b2cb650595 0x16c462e4bc7855a) (w 0x313c25e4c5b8b7e 0x37409884bd80c6 0xdcc1bb8c5b095a 0x316e41d8005021e))))) (q (q (q (q (w 0x1f240f08a9d1095 0x7342df800506ea 0x134c41b800505a2 0x20fc002810f18b6) (w 0xb3a11ec847047a 0x8f442d4c5d821e 0x31fe04483ea847b 0x215c41b87c90916)) (q (w 0x210c42385bb0b7e 0x2f42640c85b047a 0x1da44298c4f016e 0x6940cd881d0e86) (w 0x8f44218183034e 0x2bd409540b7906e 0x313c05b89cf00c6 0x135441d88370b7e))) (q (q (w 0x320205bc37306ee 0x21843b447438b5a 0x60c0d3819b103a 0x29a5e8c23d1086) (w 0x1f245e8813311d6 0x210c0878a8910be 0x12f2475c005047a 0x245441d44bd8e86)) (q (w 0xdcc25e813101ba 0x285a25ec8eb107e 0x23ac41f84bd01ee 0x216c11e8843016e) (w 0x4c205bc7e7108e 0x22a25ec0310076 0x4bc1ec81a5014e 0x12f41b88a2f0262)))) (q (q (q (w 0x29e00280b7021e 0x2ff21ecc2e10ccd 0x614430474380a6 0x2f46044813291d7) (w 0x134c62d4c4f89aa 0x161e2c3884710b6 0x161c42184d518b1 0xdcc1bb8af5139e)) (q (w 0x285c41f45879076 0x2c25e80a701ee 0x2dc2c383950076 0x1da40cd812a814f) (w 0x1f9c50b885501ee 0xddc05384d1107e 0xec018883b06e6 0x29e05b8587072a))) (q (q (w 0x29e053823d1085 0x2dc205bc5370cfd 0x4f406d423d8a72 0x161e2dc8594827b) (w 0xb0a3b4c22d0bc9 0x6c393484791e2 0x273e44080170022 0x1c9a50bc2e10599)) (q (w 0x187257ac0f101e6 0xe9c4f74b7184ba 0x247e13e891e98b3 0x26bc30782810c85) (w 0x126425c4c5b8cce 0x320e01d83969903 0x321620c84db07ed 0x321e19083271259)))))) (q (q (q (q (q (w 0x16542cc825103ad 0x83437082f69913 0x3012645c25505ae 0x1a5c3334c058b6e) (w 0x3ac3554c8d860a 0x13fc6234c8f81c6 0x11cc23f8016988f 0x16e42e088b69923)) (q (w 0x32564a586809927 0x2e9e45f8011174d 0xb601c802d03f1 0x155a3f4c7e90565) (w 0x131a64bc4670316 0xda264cc10f09a2 0x29d6199869314ea 0x414161804b0971))) (q (q (w 0x327621983ac9937 0x5fa64fc6f50dfd 0x266418e81390166 0x65c37f86b90e6e) (w 0x10443ae86f50dbe 0x154c3508ae70866 0x126432c84b5182e 0x82c0da80070366)) (q (w 0x1e28d87b30f26 0x2ce296831d12f1 0xf0a39bc1e10599 0x44c4974ca18a6a) (w 0x329629b8c989947 0x329e0da81af1845 0x11ba654c185069d 0x244c25b4cab881e)))) (q (q (q (w 0xed454e87ae9227 0x4ca656c1b10732 0x119c2ac4caf8e86 0x32ce08182c29963) (w 0x32d608580710255 0x249a63bc61118ed 0x16fc653492789aa 0x1d7417982b0996f)) (q (w 0x6cc0d3819b0f1e 0x1e6a65cc787035e 0x249c65dc7ab196e 0x1d7265ec6951972) (w 0x13ac28484ab01d2 0x3a415a4cbf8f0e 0x33063c381b3035e 0x1e3c34c830506d1))) (q (q (w 0x14a433a830b063a 0x1c1c33086cf0bf6 0x12b426f841509f6 0x1ecc3c9820b0956) (w 0x32f43dc8cb90a8a 0x6d40d98659197e 0x6d6660875d0932 0x82e21682410be1)) (q (w 0x1e4e333866182ce 0x1eaa3d9c4d5141d 0x1ecc65d47b9996e 0x32e40da80dd0f06) (w 0x283e07b8c08836b 0x1ee43cd80890256 0x4ac04484d6996f 0x32ee07b8cb9825e))))) (q (q (q (q (w 0x1e0c3d38cb70f79 0x2c4e2798b12996f 0x32de3de81b5196d 0x60c0cc80070f1d) (w 0x6bc0d982b4800f 0x1c65b80dd0f0e 0x6d43d389b50eba 0x1e7c3de87870932)) (q (w 0x6d63098aa2800f 0x15c23d3c0890259 0x104427e4cb7888a 0x32fe22a8556997b) (w 0xccc5fc4cc18a1e 0x80408e82d09987 0xe641f3411d83c2 0x1e1c0d88a08998b))) (q (q (w 0x1e6c48887ae8363 0x1e2a3d7c5bf0b62 0x32b43cd41b18362 0x1ebc00387a3194e) (w 0x1e8c0d8810f0996 0x1e7c3de87ab000e 0x1e2e03e81348363 0x43408481ad0f06)) (q (w 0x66400387a3025e 0x3a43ae81b10f1e 0x6bc0d982b501ba 0x199a0d6c79f0f0e) (w 0x42448841af89d6 0x6ce087896a8363 0x190c325844704c1 0x1e6c3dc879e8ebb)))) (q (q (q (w 0x6b400387a309a6 0x17ac33340078f7a 0x17a4242864a835b 0x1e1e26989108f07) (w 0x251a1e6c5050799 0x18c1ea478f860a 0x132433d82ce8f37 0xde42ba479f821e)) (q (w 0xde61bc86f68aeb 0x2cfa37bc4251905 0x1a2456747a38c52 0x6c626981b08f57) (w 0x1f2a3c7c6970f1d 0x1a3c56247af89aa 0x1ef62d88a9c8f73 0x2d623e5c5b1150d))) (q (q (w 0x174c6424a9d8b62 0x2b3e2d78b06958b 0x2daa314c6291645 0x2c4204b078312) (w 0x179e2e985e69083 0x29d20d4c6990351 0x171462d4a758332 0x1d603a88409647)) (q (w 0x2eaa420c41116d1 0xfda59fc3e70076 0x12b25acc4ed09e6 0x2c844ce865b178e) (w 0x104c11680230086 0x2b3c3de83cb07a2 0x16c42b985810b0a 0x70415a4b69800e))))))))) (q (q (q (q (q (q (q (q (w 0x1b9e00386e696d7 0x1d9a5e3c68b0cfd 0x109c3334c5b8a12 0x12b46478b589907) (w 0x2cf2642c007137e 0x1b66003827b0db2 0x92c12389ab0b2d 0x2cf61d085949357)) (q (w 0x22ac5af4ca78ae6 0x32b63468c4496bf 0x331e0878a4b1535 0x332603881df03fd) (w 0x1caa665c4210be1 0x3d2666c10d0212 0x1602667c0130016 0x334632983830bc2))) (q (q (w 0x1c34f86b701d9 0x27de29089f699a7 0x2aec45685bf10e1 0x335e30b85a499ab) (w 0x25e266cc5731135 0x25e6081852d0652 0x336e0c3818b0e69 0x21c2515c5dd1455)) (q (w 0x160266ec46b08ce 0x1da632985850ed2 0x5c008801b0e71 0x32dc2b54cdf8eaa) (w 0x914128862e996f 0x307e3278c1e99c3 0x15ac522853316fd 0x22243468909034e)))) (q (q (q (w 0x8a42f34ce390ca 0x131a672c62b0c5e 0x24b2673c05b00be 0x16142c184170bc6) (w 0xed45164ce9800e 0x2c0378bb8945b 0x196c291866e80df 0x33ae47686709773)) (q (w 0x1c29185291259 0x33b62df83ca8a47 0x33be2ab84110aa5 0x267a51bc007146d) (w 0x1c34f499f800e 0x2600380088d3f 0x1aaa4cec0071339 0x1c35246ab800e))) (q (q (w 0x1aa600386a88d4b 0x1b5a36ac0070da9 0x1c36846d7800e 0x1a8e00386a28da3) (w 0x832366c0070d99 0x1c54f420d800e 0x2cde0038b36953f 0x24b25c3c007170d)) (q (w 0x1c17c492d800e 0x2c9e0038b2685f3 0x321a645c0071915 0x1c3f44c87800e) (w 0x1e0038c8e8fd3 0x802647c0f110b9 0x72a678c07103be 0x17fc45b4cf39452))))) (q (q (q (q (w 0x3cc42e4cf58bf6 0x207c1684cf781e2 0x33e60f0880300fa 0x33ee35486c903b1) (w 0x33f640785b11021 0x32f467fc6df0e11 0x340618e8c7c997b 0x24b2681c6a90da9)) (q (w 0x33bc682c46f04e6 0x40425b4d078aae 0x342e04181f89a13 0x1b02686c00707ed) (w 0x20c0994d0f8d52 0x1b1c0eb4d11832e 0x14a433a4d138da2 0x345e232862e9a2b))) (q (q (w 0x196459b84df193d 0x14442768552993f 0x217403881329a33 0x1daa68dcc2f103e) (w 0x227c00d8011002e 0x17a424086409a3b 0x348635583f69a3f 0x1322691c19d06d5)) (q (w 0x10946414d258222 0x6d60da8bf89907 0x349e100802f03f5 0x34a60d384d10ae1) (w 0x8fe120823f02cd 0x16944e5c1b91395 0xacc01388e69a57 0x24c0604d2d8562)))) (q (q (q (w 0x18aa697c0770506 0x34c62fd866f086a 0x34ce294839b0969 0xe841d1800706f1) (w 0x34d6269898886f3 0x1812669c0cf19a5 0x252c3434d378496 0xfd617983f49a73)) (q (w 0x348269dcba30021 0x7842d54d3d8702 0x1424505877a9a7f 0x2d5435388909a83) (w 0x1f6a6a1c5dd0b8e 0x351e45f8d458526 0x21406c809f02b9 0x303409a812f0dca))) (q (q (w 0x374074877b14a2 0x168a0aec3ff042a 0x26746424d49839a 0x194033843b0bc2) (w 0xf544eb8d170c62 0xe1423388510ba2 0x352e19988c680cf 0x337c45f80671155)) (q (w 0x9b43ed82910526 0x10241ff84051a3a 0x17046a3406790de 0x19e461886f00ce) (w 0xb1a0d7c5db035d 0x2054095829f01ee 0x3740e681e103e6 0x13ac4408d430b46)))))) (q (q (q (q (q (w 0x17742e385db0cce 0xd5c1ac830b0fb6 0xe146a042c786b6 0x13ac4408b5f00ce) (w 0x102420283ff0cce 0x21bc1ad83570bb6 0x28d42d54067858e 0x1f6a163c5dd03ce)) (q (w 0x143c5d14a3583ea 0x19e03387f89a83 0x350e37c86ef0759 0xb426a6c25103b1) (w 0x14fc5d14d4f821e 0x1f6a6a8c409080a 0x20526a9c13300e2 0x3dc0858d5591e6))) (q (q (w 0xc2c3ed80710266 0x21ba6abc7f906b2 0x12644df84ab02ba 0x132c04483c282bb) (w 0x5745bf81090266 0x199c275888116be 0x176c204840507fe 0x19c1ab835b06b2)) (q (w 0x5766ab86e50ff2 0x35609980d50269 0x1b920aec15d0fb5 0x22026abc1070216) (w 0x43c463889114de 0x57452c80f70666 0x3dc62f4d5986b2 0xa7c0ae835914b2)))) (q (q (q (w 0x5766ac88150ff2 0x6bc62fc18b0ab1 0x23dc40a4d5988d2 0x25944634d5b8666) (w 0x134444883a11ab6 0x230c2348d59113e 0x2b841d48d0c92cb 0x2d7c1c58d5113de)) (q (w 0x174435384a911aa 0x1264258830b10a2 0xffc2028d1d035e 0x135426988910812) (w 0x259466f49ef9102 0x1f6c440886f0522 0x1fe40ae8d4713de 0x102420283ff04da))) (q (q (w 0x19c45a835706b6 0x576235855880cf 0x13221abc4f50ab1 0x1c04236496589a6) (w 0x2ee428c85290826 0x17d454989130c5e 0x166a380c8510ba2 0x177434049ef9726)) (q (w 0xb3460e82ce9727 0x17740338bf8983b 0x356629f86869a8f 0x1a6468e846b120d) (w 0xda433285709ab7 0x227c43781a709aa 0x241c22a846b08d2 0xa4466f806704da))))) (q (q (q (q (w 0x17d41ff8409080a 0x231c3ed8293117e 0x337c1368d5b1a8e 0xffc20484050522) (w 0x22fc6a388c70bea 0x351e46187db0526 0x16841cc89d71101 0x11a42ee8d47116a)) (q (w 0x2d7c1488cdf10de 0xffc2048d45117e 0x17742d14d45880a 0x205414f8cb29ab7) (w 0x22446ad81cd03c2 0x351c45a8d4516aa 0x2122659c7db0bba 0x3cc0954d4581ba))) (q (q (w 0x355e6ab82ce9ab7 0x19b464581530a9d 0x3dc34c82c11a3a 0x374174812b06d2) (w 0xa7c1a089230562 0x15fc5298cec8cdb 0x10141ff85dd0cda 0x11a445a85d10812)) (q (w 0x13ac2ac466d8bc6 0xd7c68e866714a7 0x19b40c181a706c6 0x230c0fb81f50bb6) (w 0x18c45fc88c70c5e 0x337c2e3886f08d2 0x22fc13685ad0522 0x32cc3ed8b5f0526)))) (q (q (q (w 0x22d420283ff0812 0xd7e2ee80671a8e 0x16ac087810b0781 0x7d41af88150596) (w 0x177465987db0b8e 0x351c45a8067080a 0x28d42d040678ff2 0xa621afc5dd0b56)) (q (w 0x86c10a85c30b8e 0x6144cc466d80ce 0x2d7e0878132946b 0x4b407980f106f9) (w 0x6344174c8b832e 0x7844ac88149967 0x17743ed826d0b46 0x1a1a4acc067105e))) (q (q (w 0x9b44ac88c71256 0x634033882f0bba 0x275a4acc067105e 0x177466fc5ab0732) (w 0x21bc45588bf08ca 0x256433685c503ea 0x256644f87db1102 0xafa568c5dd15a1)) (q (w 0x351e0e682bf93ca 0x25646aec5dd178d 0xd4c0b882c49abf 0x357c4638317057e) (w 0x19c417826d039a 0x231a6afc5dd0b46 0x177418583170d0e 0x4ac61e88909ac3))))))) (q (q (q (q (q (q (w 0x275c22a856909a2 0x3dc2848881070a 0xa7c17982c10ef6 0x16ac1cc87f90306) (w 0x7d40fb89590bba 0x171445f866d10de 0x357c1a688ab06a6 0x20bc6b0826d0fb6)) (q (w 0x43c40a41f780ce 0x7dc40a896b03ee 0xb1c1e049598fb6 0x2b442d5866d12b2) (w 0x17740fb881503c2 0x22020fbc7db080a 0xe6428784b50932 0xefc44881f7058f))) (q (q (w 0x1b1411586cc8cdb 0x193432d81d919d2 0x246c02385fb0bfa 0x277458c8b4d0cea) (w 0x21442e88317057e 0x7dc287858b04da 0x171445f88ab0b5a 0x25663ed8067105e)) (q (w 0x227c61ec18d17f5 0x22fc4ac88c70a6e 0x1f6c033882f0b8a 0x227a4acc1f70a1e) (w 0x7dc136853718da 0x231a6afc067105e 0x19c4178d5f13be 0x168c0e681f70a1e)))) (q (q (q (w 0x2b424acc9590bba 0x12fc4ac88150b3e 0x10145ef866d0782 0x167e43781f70fb6) (w 0x2242336c5dd1a7d 0x167c0fb83b5058e 0x2f2c49641f786be 0x196c209822f179e)) (q (w 0x18bc5b786510c9a 0x16d42fa88e91526 0x22d413688510ba2 0x19c417831703ee) (w 0x16542598700858f 0x23a433a864d167a 0xa5445f85b50bea 0x7dc45a826d0eaa))) (q (q (w 0x12ce18a881486bf 0x115431f8631117d 0xabc257459f84da 0x20bc0c68b3a8e03) (w 0x25660fb88b500ce 0x2c842fc81d3150d 0x21442e8892d133a 0xc6c47449df8936)) (q (w 0x1c1c46388bf0d46 0x227c27d868b0d2a 0x106433389df12b2 0x12bc327849b09d6) (w 0x160415781c1095a 0x16c42ed85d10b0a 0xba40fb88b50ae6 0x220417582f105e6))))) (q (q (q (q (w 0x27124acc067105e 0x17e406e8ce909da 0x241c2bf81670bee 0x11542cf80bf017a) (w 0x22fc14e808707d6 0x21442e8821b042a 0x15cc2d8806704da 0x21bc1bf81f7116a)) (q (w 0x28dc2ca40bd870a 0xf840ca8af90732 0x1a2431f8755118e 0x176c33380bd052a) (w 0x16c4033882f10a2 0xdfc0fb88b50ae6 0x2f61c2886f0716 0x19043aa8455134d))) (q (q (w 0x20bc2ed85dd052a 0x2b3c6a040bf80ce 0xf9c22a83990a9e 0x22fc14e808707d6) (w 0x2f42758663017e 0x7dc45a821b042a 0xe14437837f00ce 0x177429b8686817b)) (q (w 0x19c18e882e8c7f 0x231c34586808cc7 0x198e2ee830b0cc6 0x231c14e80b106bd) (w 0x1424333868b0d2a 0xd3417482f30ef6 0x176c10d82150cc6 0xd7e033882f04da)))) (q (q (q (w 0x160a331c0fb0d55 0x227a4d3c22b045e 0x231c19d818d0c7e 0xd4c15d821f0436) (w 0x19c417826d062a 0xa540c487548c7f 0xd4c31f82c7117e 0x19c417826d062a)) (q (w 0x20bc1368315069a 0x43c165463f80ce 0x2de2ee80b693bf 0x34fe17582f10dad) (w 0x23744694d4196b2 0x358619e82cc9abf 0x31ea6b1c08507d1 0x134c6b14c7b98d6))) (q (q (w 0x28ee1d08a3a9ac7 0x29861d4810514c1 0x1b926b2c5111121 0x9b41a94d6781e2) (w 0x2a5c6b4c067105e 0x20bc25980671966 0x12ce0338cb31ad2 0x2a5e259868b113d)) (q (w 0x32ce2ee830b0d01 0x22443ed835f0ff1 0x12cc44f8a97016e 0x12ce1d0890286bf) (w 0x1f6a1afc35f1185 0x62445f8755052a 0x9b458c8353058e 0x230c1af88c7062e)))))) (q (q (q (q (q (w 0x4b2163c067105e 0x3582481c4cb17de 0xd7c033821f0436 0x7b2163c2c7102a) (w 0x31ba028c05103e6 0xd7e0f781f380be 0xb1c40a863f03d5 0x7b20f5c21b03ee)) (q (w 0xe6442c829700de 0x19c1ff82150f7a 0xb1c02881cd116a 0x1be245821b03ee) (w 0x17c1e142979156 0x22445fe81ea8c7f 0x21bc31f88ab1406 0x7dc45a8405052e))) (q (q (w 0x22aa0f5c2c7039a 0x7ac45f85f5150e 0x7dc45a82c7039a 0xa5e2d888aa83d7) (w 0x7ae0fb88b503d6 0x21ba14bc2971169 0x134426a88910742 0x22ac0f587bd152f)) (q (w 0x7dc45a82c7039a 0x12340fa83e883d7 0x854037829d0532 0xe6410d805100ce) (w 0x7340fb88b50f7a 0x32640f7406f858e 0xe84448853719ce 0xe6454b806f10de)))) (q (q (q (w 0x73410d88ab0f7a 0x231c0fb88b5058e 0x22aa037c89f03d6 0x6bc05f41eb92b2) (w 0x9b4318859f117e 0x7dc45a88ab0b62 0x24b205fc45500de 0x174459082998bf2)) (q (w 0x134c6b2459f90a2 0x2fc2cf84ed0a9e 0xe2c05e83e508aa 0xbac3bd81eb06fe) (w 0x14417489a705e6 0x10ec2b988810436 0x16c43de8399150e 0x22ac033882f00de))) (q (q (w 0xb1c0e681f7116a 0x1440c6835480a3 0x19c417806f04da 0x1ac40ca806880a3) (w 0x117c004835507aa 0x7044ce849d03d6 0xe141d28585190a 0x21442e8805110de)) (q (w 0x10ec2b9888104da 0x1bc2d887bd150e 0x22d44558067105e 0x7d416381cd03ee) (w 0x230c3fc82c70fb6 0x19e284877a80a3 0x1d52037c6a90d91 0x178449640bd8106))))) (q (q (q (q (w 0xe1425640bf8bc6 0x7d62ee89e883d7 0x1f2a0fbc2e90565 0x2f642c042c7839a) (w 0xe1456e459f8b0a 0x1a8e35187148d93 0x117c1c18b530ab1 0x1c562df88aa8707)) (q (w 0x1dea4acc31116dd 0xbc43fc49e989ea 0x2fbe3458cb297b3 0x7d205bc68b016d) (w 0x9d41a641f58d26 0x16d45aa88b498df 0x32ce46185dd0b5a 0x339e31782290c55))) (q (q (w 0x35864968ae71101 0x148a6b2c5bb1155 0x13cc2ac452384e2 0x35ae29088c69ad3) (w 0x1aaa6b6c66d1169 0x1b343624d6f8096 0x35ce20886309ae3 0xf2a6bac30b069d)) (q (w 0x7626bbc4350872 0x35e62fe8d719ae2 0x35ee18d83110da9 0x23a258bc5dd162d) (w 0x40c4ee4d7d9486 0x360640a8d7f8a5a 0x19340e68a8d11d1 0x17d454b8b3d0b36)))) (q (q (q (w 0x1f6a546c4d510de 0xf0454688b50cda 0x360e258840509aa 0x6f41a6852313c9) (w 0x13e46ab88ab0616 0xfd435382b90542 0x3c43bd888105e6 0x296409786e501ba)) (q (w 0x20bc42885d11b06 0x164c5b445238ff2 0x34cc1c28b3d1406 0x21bc24c88b50ae6) (w 0x122c44085c51156 0x1a5432186470fb6 0x21442ed85d10bba 0x2da646187f900a2))) (q (q (w 0x1c46c1c1cb03f1 0x2a3445a87db03ce 0x354c0058051042a 0x29fc44045238a46) (w 0x227c5b488bf0a46 0x1d5413b89988a47 0x4b253fc183034a 0x2c6406e8277017a)) (q (w 0xc5c16080f71092 0x148c6c040bd853e 0x20bc5b488bf14fe 0xcf46ab4523913e) (w 0x87c10d8a7f14b2 0x43c268882f0cd2 0x13445f88132951b 0xc243334b69821e)))))))) (q (q (q (q (q (q (q (w 0x17145b4819b0aca 0x190c323848b0fb6 0x85454688bf0d2a 0x1442ed821f0bba) (w 0x2b3c6bc8674951b 0x132445583990a1e 0x2f45ec82eb1606 0x11c07b84d10ba2)) (q (w 0x26cc14f83170582 0x20bc3ed8a7f0ff2 0x351205eca8d102a 0x1714333890305d2) (w 0x1dec3ed819b0a12 0x191c245888107ea 0x2f445f86950c86 0xa7c18b82c101ee))) (q (q (w 0x22442688a8d102a 0x176c20285dd0a46 0x227c3fc882f00a2 0x1aac21d83f6817b) (w 0xac20a84f10cee 0xae425584b50ca2 0x2b7408080fb0566 0x1744296849911b2)) (q (w 0x21ba291c0e910a2 0x22ac69483dd0d92 0x4bc07a8a2f0cca 0x1344087813314b2) (w 0xba407485231122 0x26141b7830b0ef6 0x69c3fc805106da 0x3112291c6991102)))) (q (q (q (w 0x1fe233bc6990a12 0xcfc1b546c99092 0x1dec07486c905d2 0x220429188150cee) (w 0x176c10f821b0d32 0x69c3fc866900a2 0x108e07b84228a47 0x2f644f85230179)) (q (w 0x35b2291c6cb03ad 0x1682364c399152e 0x2a5c36488b50b9e 0x156c25a86470732) (w 0x176c2ee8d5d0a1e 0x220424c84d500a2 0x1a2c5c9833b0d16 0x2f4463821f0436))) (q (q (w 0xc2c47a455b913e 0x1a4c40a8b930d93 0x231c44f855b03ea 0x199a2adc7f9017a) (w 0x176c17482f300ce 0x22450c813280cf 0x19b445a83a110de 0x12d41cc80670fb6)) (q (w 0x220446c849901ee 0x1a2c5f78d5d0a1e 0x2052033c7f9105e 0x227c4178067155e) (w 0x156c3fc80bd118e 0x2054364836c80cf 0x19c0d381f50d26 0x231c44f80510ff2))))) (q (q (q (q (w 0x2dc4484067817a 0x227c05e88c700ce 0x19c6b288c280cf 0x22fc34a8642816f) (w 0x1442ed85dd016e 0x19e03385ad113e 0x2de2ab84670ea9 0x289c05ec64d0b2d)) (q (w 0x10dc49641f58bea 0xbc458f8cef0ab7 0x63460b867515c2 0x2d3418e8d011336) (w 0x231c28c88510ba2 0x220244fc7f900ce 0xc143bd81870d42 0x240e033805106ca))) (q (q (w 0x60c0d189bd0ea9 0xdb2481c90300ce 0x191a50cc0510d2e 0x60c2ab84550d2e) (w 0x177448188bf1432 0x146403380510bb6 0x227c41788c700ce 0x172434b86429207)) (q (w 0x250446988bf10de 0x26941cc866d116a 0x240c185833f11ba 0x177444f882f0fb6) (w 0x1442ed821f0436 0x19b603388c70a32 0x356244fc5c90c85 0x102420285dd0616)))) (q (q (q (w 0x19c2a2866d0962 0x9c41758d609207 0xd3c677845b044e 0x22fc0c68c1706a6) (w 0x146c42885d10d12 0x19b433484b11aa2 0x19c3fc89030a8a 0x356a50cc82f1207)) (q (w 0x14fc58b4a7f80fa 0x151420484051432 0x286633680670962 0x146c08188f11071) (w 0x2a360818c0891e3 0x1a12423c103108d 0x102420285dd0a7e 0x1b2434680670a8a))) (q (q (w 0x19b42588903105e 0x19b63fc8a19102a 0x165a364c1d514c1 0x19a481c24d04aa) (w 0x29861a78a19831a 0x224408782cf0616 0x31744484a978cda 0x20ba581c30b0cda)) (q (w 0xc545304a97952e 0x2a5e4178a97102a 0x19c69a818b0ea9 0x325c3aa4b698306) (w 0x2f664378b938106 0x19c0c18b690256 0x134c62b4b6981ba 0x1d540d18c6297df)))))) (q (q (q (q (q (w 0x155c5f7886f08ce 0x2da606e806716d2 0x1b940e6807d03f1 0x3dc08681090586) (w 0xac40dd8b6900a2 0x2c0c40a829f1092 0x2a5c3ed866d1122 0x1a843bd4b038ff2)) (q (w 0x302603381830332 0x31164f28d4b059d 0x2240998c091101 0x18fc2664c5789a6) (w 0x1d5404181f903c2 0x150462b886f192e 0x102420282cf0666 0x6ec033854500a2))) (q (q (w 0x31166228b69056e 0x6ec5f78bd903f1 0x26b415880dd039a 0x311440a829f1092) (w 0x19b4448806700a2 0x2a5c3ed87f91606 0x3dc0878d54952f 0x2c0c3368891152e)) (q (w 0x34d43aa4a978ff2 0x2c0e0338183032a 0x179249cc4d31271 0x115c38b86d119c2) (w 0x12744ce85810d4a 0x2dac25684f30ca6 0x26b44558385184e 0x328c40a8315053e)))) (q (q (q (w 0x1b94020893910de 0x174406e80f301e2 0xbc4336889110a2 0x2204179877b05d6) (w 0x24b249cc82f00ce 0x13b43aa8b0708ba 0x154c2ab8cef032e 0x134c0448b03025a)) (q (w 0x2f6603388510ba2 0x63433d81af0aa5 0xb4450283c316ee 0x177437280db12d6) (w 0x19c41784050436 0x2da0d7cca31aae 0x2de0338183032e 0x2dc0d7807d0255))) (q (q (w 0x286441740b790de 0x115c122892c835f 0x155c677835309da 0x19c42885d10aa6) (w 0x205418a89ad035e 0x24e45ec886f016e 0xbc4174866d1122 0x2204179877b05d6)) (q (w 0x1f6c41787f9152e 0x43c6288814816f 0x20bc3fc80b701ee 0x18c205bc66d1122) (w 0xe1445541af845e 0x237462b84ad10de 0xd941858333118e 0x22440288b691812))))) (q (q (q (q (w 0x1f6c54b82e90cda 0x134c5e84939816e 0x3c44f4854e940b 0x1c43aa86e508ce) (w 0x248c0dd81f90106 0x19c02880dd005a 0x27a45c9812a93d3 0x26b40e68a0510de)) (q (w 0x14460483650616 0x24e440a80671122 0x1fe454b82e90cda 0x24e644080b70fb6) (w 0xb041858c0906c9 0x2dc54b82e900a2 0x43c40a829f01ee 0x1fe433688911272))) (q (q (w 0xe1448640b79102 0x24e60798d66921b 0x27a61fa86571369 0x2dc28785dd0d0d) (w 0x24e254bcd6b1433 0x119c5294b699946 0x1d540b3819514a7 0x4ac03e8083013e)) (q (w 0x85603383ff042a 0xd4c3448277117d 0x231c5d18a190616 0x60c0cb87550a42) (w 0x286603380b70a1e 0xba4530830b1aad 0x2864095821500fa 0x22445b48bef10de)))) (q (q (q (w 0x2a5a10ac7db0cda 0x19c10f821b0676 0x134c3d3421f816e 0x20bc10a821e9433) (w 0x29864f487f8842b 0x19c41782150ef6 0x19c58b8d6a842b 0x7344d64a978a1e)) (q (w 0x6ec1b281f90616 0xa7c159892305d2 0x24e40388a97102a 0x66405b805101ba) (w 0x119c5d283d2952f 0x4ac03180830eaa 0x281443787f9152e 0x143c33688910332))) (q (q (w 0x1f6c10a8067016e 0xe144b2886e842b 0x19b444884af1156 0x19c27a80b70a1e) (w 0x8543bd87f901d2 0x1a3469d42159102 0x43408486e50a1e 0x231c20483ff080a)) (q (w 0x87c03380b70a42 0x19b44488215021e 0x16b45688296816f 0x8563ed88c3016e) (w 0x85440a88f11121 0x2984033421f80ce 0x248c0388bc8852f 0x16b402880dd1272))))))) (q (q (q (q (q (q (w 0x3ac352466d816e 0x248c36880f90eab 0x6ec5e5822705d6 0x7f445a8353069e) (w 0x17740448b551606 0x16b402888510ba2 0x23cc023829f016e 0xc544d681cd0cda)) (q (w 0xa5c3bd821f0ff2 0x87e3ed8215102a 0x21bc2dc85a31169 0x1fe44d681cd043e) (w 0x177410a8815062a 0x85646180b70b5a 0x205410fc1bb1245 0x24e40388cf10406))) (q (q (w 0x2dc2d6805101ba 0x6643fc8cb9052f 0x20bc3ed80670a8a 0x26d43fc45d1842a) (w 0x174403384990ef6 0x125432245d19122 0x170409588bf0106 0x28143fc886f052e)) (q (w 0x10141ff85dd0332 0x151446180510bb6 0x1f6c05b85ad00ce 0x150469281ee852f) (w 0xe434880f5199e 0x22fc10082030c86 0x2245aa84d317de 0x101410d85dd1966)))) (q (q (q (w 0x151402885db0812 0x1f6c05b85ad00ce 0x101638a886e87ff 0x20bc2e8829707fe) (w 0x85646180b7042a 0x85407b851b096d 0x1012033c0670932 0x1b9469381ef16aa)) (q (w 0x43c08681090fb6 0x177410a80671122 0x16b446180510436 0x18ba028c881016e) (w 0x1a0a033c43f086a 0xea425c40b78d16 0xe2c5a984a8842b 0xa5e26f86588437))) (q (q (w 0xffe36f870909f5 0x12d21f9c3f309f5 0x13b437c4405993a 0x12d467785530866) (w 0x22f2204c4990aae 0xc5c338443f8c56 0x174637f8658892b 0x83617b820d0dc1)) (q (w 0x176e17881bd0571 0x249a2eec3331621 0x122c1f0466d8d2a 0x25d42d246e18b86) (w 0xe1c1cd8d208dcb 0x1c5616d86588dff 0x1dee0fa8a8f1281 0x8820f3c1e70b4d))))) (q (q (q (q (w 0xb4419683310372 0x34823edc051059e 0x39e07384f109f2 0x1fe6219843b0c55) (w 0xfda191c65d0645 0x19d4339843b0cb6 0x196c21d83fe902b 0x1962417c6730cea)) (q (w 0xe0437f83790cb6 0xde60718499070a 0x203c3d683611159 0x19d2428c1a700a2) (w 0x61c350486f8bfa 0x10cc0b785569103 0xb5c3394891902a 0x22445ac48ab8cba))) (q (q (w 0x2052448cb4b09e6 0xe3a45ac16f081e 0x1c2436786eb0736 0xe3e20a84fb0e0e) (w 0xe6c1d086f50ae9 0x15d437a85d08aeb 0x66c49346eb8736 0x1d9418288008e13)) (q (w 0xccc3c8894a917f 0x14243ba48c380a2 0x14243b648c79132 0x316c413492790ce) (w 0xc3c18c86d09273 0xfb61f683f294c3 0x93e126824f02fd 0xfce0b7816905bd)))) (q (q (q (w 0x12ac25684150dcd 0x137c16d86fc8dcf 0x1bac38a82b285b7 0x12642ba86ff0546) (w 0x13cc5ac8007095a 0x15d61cd849909da 0x1bae34586891141 0x184c31a89af0ccd)) (q (w 0x231c0cd8bc70ada 0x22643d688ad0eea 0x1de238ac0510dd6 0x1bfa463c89d0a12) (w 0x1a37fc3810746 0x1bfc1fb84b90202 0x2a5e07184990702 0x2a5a568c4d51855))) (q (q (w 0x1c2254bc52b0a4a 0x1a5c41347098a12 0x105c3184b038d2a 0x2a5c374840f082f) (w 0x1ba629280eb00ce 0x2c5e1ff84191ae5 0x126429286e90952 0x2c5a374c0e900ce)) (q (w 0xfda58bc06709b6 0x12e220bcae3082e 0x1a644524b538202 0x2dde284856a96d3) (w 0x209a5c9c1b90599 0x20d25d1c68d0d16 0x34a5b4cba316d2 0x3f425c4bc981fa)))))) (q (q (q (q (q (w 0x1c29583f697b3 0x1a543fd4c09814e 0xe8c5a94c2b8fe2 0x1f8c59787e496a7) (w 0x1a5440b4b2f8ffe 0x3840734c45901a 0x1f943468b2e81cf 0x185c5e34b2f8ffe)) (q (w 0x2bce07e8af298af 0x54e0a9814f069d 0x88246dc05111b5 0x144472422180a2) (w 0x25b6028896c91cb 0x28c24d7c051135d 0x1445204a3180a2 0x250e02889429483))) (q (q (w 0x2a8a4a5c0511295 0x14454d4aa380a2 0x2b2e0288aca9537 0x2892008c0510021) (w 0x1441414a2580a2 0x5e02880168507 0x2e3200dc0510035 0x1445d04b8d80a2)) (q (w 0x2e3e0288b8e9743 0xa6a1b0c05106c1 0x1445b9429b80a2 0x2e160288b8496e7) (w 0x29d20d4c0510351 0x14464a4a7580a2 0x247e028891e98b7 0x3242591c0511645)))) (q (q (q (w 0x1446634c6380a2 0x32560288d389923 0x34ba64ec0511a55 0x1444e54cb380a2) (w 0x14602881b49397 0x1dca0dac24b0c11 0xd92304c199034e 0x443ca4cc784da)) (q (w 0x34ae18986d499e3 0x24b2697ca670e61 0x39c2564d35863e 0x4400d87309a73) (w 0x1e6e3cd812a9a77 0x1cca5bbc4d516ed 0x3516008801b002e 0x2ed26a5c5c707c1))) (q (q (w 0x17145b04bb5839a 0x3743534d5183c2 0x355614f8c9a9aa7 0x236c1b44d57800e) (w 0x35764df87209ab3 0x358604485c902b1 0x216409883991421 0x159a508c4d50112)) (q (w 0x172424581590dee 0x6c00b8cf08def 0xdbc14388da99e3 0x3a43044d6586d2) (w 0x34ba6b5c94d1acf 0x6400780150372 0x4400d87109a5f 0x13fc2398c631adb))))) (q (q (q (q (w 0x135453b8a450ade 0x1f4c0d389bf0f9a 0x247c1b64d738932 0xc0c17e8d7991b6) (w 0x35726c0c68d1aca 0x3c00a87a90f66 0x3746b58d810032 0x1e244a68d809abb)) (q (w 0x361e0d38d809b0b 0x146c6b98d5d0955 0x3576287868d0932 0x12ac6b587ad1b01) (w 0x12646ae851b0faa 0x584172891e9abb 0xc14284898506d2 0x3743ff80e90f02))) (q (q (w 0x22940d38b690f82 0xda4196891e9ad7 0x247c56a4d7386de 0x2b566b982fd1546) (w 0x1f8428d8d6b0955 0x1e4a6aec4991aba 0x15b43338bc70c6a 0x2a4446186829b13)) (q (w 0x254c6c482ff060e 0x1f9407487671272 0x230e413850f01ba 0x18d408d896b0c35) (w 0x15b42b58667088e 0x20d446186a69b17 0x230e6ae851b16d2 0x32226abc4991aad)))) (q (q (q (w 0x17245ad4c899666 0xdfc39f89c90106 0x3576048803e96b7 0x12e26c6c0830e8d) (w 0x40c4f68af31ade 0x14944f6c3f7062a 0x13543d34af38a56 0x35be2c881d88f4f)) (q (w 0x363e17582f10da9 0x13546c8c08910b1 0x36561d184b89b27 0x16126b0c4d51ac1) (w 0x135437b4d978ae6 0x2bce1c58af28def 0x15ac26a8a97100d 0x1a2c3b2819b0a12))) (q (q (w 0x143c3f1880d01d2 0x126425584a9000a 0x66c5bb4d998a36 0x2dde3e987cd0d16) (w 0x2abc24c8af30fe5 0x12ac2548029000a 0x2bce6cc84991186 0x206a6cac1051b29)) (q (w 0x2bcc46187ff155e 0x36664d7866695e7 0x366e24c89c70951 0x366c6cec5c91849) (w 0x1fec4a585eb0516 0x1bac3e187f10f12 0x1df4508876c9b3f 0x8026d0c19b0ec2)))))))))) (q (q (q (w 0xa2c44d8899058e 0x252c30580890b92 0x1f4c3d488a110ce 0x29c24c8a971b42) (w 0x1bac33f85f30d06 0x368e07480dd0a1e 0x251c33385031a39 0x252c30889af0bd6)) (q (w 0x1bac3d488a10ee6 0x1ecc4384da58672 0xea46044da78fba 0x21ac38a838b11fa) (w 0x2a5c6d3860b15a2 0x3a46d18da50a4a 0x367c25584a901ba 0x1bac33f86830be6))) (w 0x2bcc28d80a70932 0xad18a1e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,15089819494550180372486),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,792726454291046533),(40,9408924951217691926690),(43,13825794191),(51,508963938873499696),(55,1328598175166021636),(58,127007083274375),(77,549493036112338997),(78,544759511306622050728527675525),(83,67),(89,69824827367446),(91,140202833854654),(94,554003234286264358),(95,2292182188181463838263381710028846),(106,118757994422408),(107,88515048603703),(115,262471398990104467994314973190),(142,8560329682332281020577),(158,986374640124461203),(162,77380144848956864553558185),(169,418870503634346005),(171,102265387180181),(172,72846340934460285912645768),(174,508960090381090833),(175,1148541614803345562),(212,1013416031312691345),(214,1153054010523484333),(215,4169432579004164341805),(216,127008023060627),(217,127008022913193),(218,13503584176538181550129),(225,1315079681447600132),(226,1315106069726666756),(228,94569275629700),(229,11544076420),(235,1324087980348203014),(236,1324114368627269638),(243,1044962120432017543),(244,8560329690579020873862),(245,454910297112125460),(246,1035923583082487942),(247,1035927981531652230),(249,118761685573767),(250,4685981958661636603942),(251,103907406004244),(261,16108069005),(262,32038895677780574146494492),(266,463918595878076423),(269,3837377684775725842509),(271,90713400713236),(272,102266259734690),(282,5192891136251725979851903137480848),(286,1153061708514468047),(287,8744747577974843482260),(292,68010194893611054185111712),(295,423364206113587226),(297,30239925592079),(300,1035925232349929606),(304,1144045712428351662),(321,869296994543485073),(331,441403896880578610),(332,18777597050402363529304283675741339692),(333,1148524020133806240),(340,14905230450026009223186),(351,572008833883758630),(355,752167665607172197),(361,104465886789671),(365,1837537925454864445),(380,32038784983802034472189980),(401,8523595835),(410,9445881489758954578080),(427,436895898468089885),(431,8486475169635620995239),(432,1085473625350619296),(440,80273342496835),(444,1416241614287347687134003805873288013120970758),(445,887298196832829572),(446,896305396087570564),(449,31435797993689342836023328),(455,144296340871766825958790567160883603275780),(457,13691846853),(458,13423386756),(459,13691822212),(469,12027664488512367419431),(470,12027736546106405347334),(471,12027736550504854511622),(480,963883583378350214),(481,1035941177416278150),(482,1035945575865442438),(486,9445746394416463446176),(492,1153051261744439483),(495,72544146368541726703468748),(502,1567305453124837404),(503,77379554490087314904318097),(504,8892235973167320187044),(505,4501275802401721557015),(506,382841706011574301),(507,15053020595190753755202),(509,923326993851793540),(511,262472305979671133941301526556),(512,932334193106534532),(514,807167736690847856388574085126),(515,986377388634980484),(516,980480551227332701892322541600),(517,119860593524899),(523,67792919959790646135736381902550482992),(526,8560262140434176327816),(529,83021651173426),(543,8854932610720404930640),(567,2271892346101135253292025345753104),(586,572024230267854903),(601,463922444504834121),(606,118760477474949),(657,1842001937495810054),(685,2251609936497483573855380341899308),(698,1405091243848321307151405925271752637778665478),(707,4464607518428148342854),(719,88255422209552704338296836),(724,8781695141207319584934),(744,122106156801986368461291570),(749,454899300049461268),(750,140202632290487),(754,1639371844329504812),(755,32946918338680239438708780),(760,131957301805228),(770,13503521126143398363182),(771,13503584177088541343790),(772,106113677393948),(781,1080995317645164718),(782,1144046262788145326),(783,1013428127551529110),(787,7969930299079227113605),(788,4021795576570601553969),(799,1035941177416278183),(816,72544293924463971663061140),(817,15089828501747421724676),(822,1085491220020011168),(827,129757473153181),(847,1751936540138848260),(848,436900846605959197),(849,1643872141999194156),(850,1787965337157812228),(851,50583374045204),(852,1823994134176776196),(853,1842008532686258180),(854,3984965149814021595204),(857,3350793),(858,1013429773731586194),(861,3350811),(863,3252517),(865,3350821),(867,3252519),(868,468430991934283783),(869,3350823),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(876,2271773491464582780496249394085892),(879,14794766178158820032578),(880,72846304040972138493558980),(881,3350845),(882,70126220825214540153864254),(883,2028451434957481487536541967368196),(884,1260136400722547109282750809155241308343107605),(885,141304357847136),(887,3252551),(888,3318087),(890,14942340130748496445506),(891,633898146196781224954963337352),(892,14610298737421724516418),(893,1801509128435875898),(894,1837537925454839866),(895,2150158273491421285300415744196626),(896,3394583752918373408805),(900,1153054010859135133),(901,3318109),(903,80273342496875),(904,92368775725188),(905,80273342496868),(906,9408839338288510402588),(912,900800198816596040),(915,80273342496852),(916,864771401797632064),(917,1143994578694602878),(918,1080944183911415920),(919,963850593599782998),(920,819735405523927094),(921,1035908187637710950),(923,127006345191593),(924,657604719426961424),(929,972895729294057607),(930,54429382639636),(938,119989023840511190087385094),(942,633902075796053850299794063534),(948,110016382124033657992216644),(949,1008886589873487968),(957,55313890842610679671480414),(961,9445818460807936712880),(963,127008023060630),(965,972870438983204997),(967,132504910045341),(969,77380107883386930619195540),(970,80273342496820),(972,864791743903596608),(973,48362567474397204678516804),(975,1157565306464034999),(977,200118431785009),(979,8301940149613870891156),(981,140203907670206),(983,1085494518890438791),(985,1013420428419661972),(987,3837377668281373466660),(988,9408924968811891458255),(990,544992186539229222),(997,544996034964398118),(1005,106115154411670),(1012,2150098844208105591415719610859524),(1020,508966138500735047),(1025,8560329682331811217544),(1026,119860593524856),(1034,1010197459362776192571587182654),(1039,100615448461432),(1047,21103644606216427290403542375573471260),(1052,47833118335026),(1054,453131393782666687868767608926),(1056,468429892288651341),(1058,69824827285557),(1059,51682885427238),(1060,32989040254996),(1062,69823350931488),(1063,122602056712224),(1064,1013416026547454006),(1065,292763116058705949),(1066,382851052867067933),(1068,72846082639502610793832584),(1070,80273342496888),(1072,571992890360987677),(1079,572019281391763503),(1088,53332622876701),(1096,8275537584379779551982417139482647),(1103,77380144857966262361653417),(1109,69825297096763),(1114,67793203913522074354191896891502108695),(1119,851280389426561052),(1121,4649007399122781249600),(1123,121503216304156),(1127,972888031169265799),(1128,35738154885149),(1129,463922444504809545),(1130,463924093772251215),(1131,8855473083358559150134),(1132,51682885672982),(1133,1148524020670759074),(1134,69825297276990),(1135,69823140833611887920095368),(1136,1148536666665377990),(1137,3837386676579804168214),(1138,633902377842969228683355857046),(1139,30225580658762184805892100),(1140,572024230469492798),(1141,69823350874141),(1142,67624126308374),(1143,572008833883758614),(1144,53332152950839),(1145,34088551882774),(1146,47832917008437),(1147,47834460635191),(1148,69824827531319),(1149,1144045712428294318),(1150,495453140528439366),(1151,119305065463880),(1152,2271904730338006202848682145497134),(1153,468430992672546863),(1154,77077323035185857238147232),(1155,4464621033075656753200),(1156,119303454769224),(1157,141295700869184),(1158,3837377677628765970468),(1159,1044962120432017577),(1160,1040450275608436886),(1161,572017632124526614),(1162,47834460618772),(1163,977386678698704960),(1164,1144033610820223048),(1165,572024229194113079),(1166,1008872844031746144),(1167,869296994543542434),(1168,869299742986715220),(1169,30240126828564),(1170,9445818439364976648352),(1171,995405475254698012),(1172,977366887489404956),(1173,105007722922016),(1174,262470492037476332793191841836),(1175,100616656568455),(1176,9445818439365111021737),(1177,7933005284632488460420),(1178,12282150975),(1179,972883632921428104),(1180,995401077208121372),(1181,140200686051478),(1182,855784545856962695),(1183,468429891147554852),(1184,572019281996005438),(1185,105015844151461),(1186,1153054010523623612),(1187,1153054009516851357),(1188,119305065381960),(1189,1148522920622260386),(1190,88517129011252),(1191,88517129175104),(1192,963858837386477632),(1193,88521222914112),(1194,127554691555464),(1195,140752253845613),(1196,69826370871355),(1197,69825297342526),(1198,905316444773875824),(1199,9445746397715736690893),(1200,46733808001044),(1201,1040442026653720711),(1202,122060220735638),(1203,1144046262788087982),(1204,42374010718411283269738077724578283656),(1205,127005875314838),(1206,77379554463061318557016224),(1207,42374010718423070628583765729854226568),(1208,42374010715938123606365895461245681800),(1209,999920078253432979),(1210,131400163115070),(1211,9445818460806795600041),(1212,8523538487),(1213,10939973686),(1214,77380144857947019029061768),(1215,1143997327339405366),(1216,572010484829126688),(1217,8892235973167320187016),(1218,140750441808029),(1219,1040445326731427912),(1220,7969898751338625532049),(1221,972888031169265809),(1222,35738154885168),(1223,571992890495352870),(1224,118756382793749),(1225,972865490979455109),(1226,45633759518740),(1227,972888032712851591),(1228,69823350833184),(1229,69825498456112),(1230,262468981064678267941168398340),(1231,17282012711237326575327518455906025508),(1232,32989040255012),(1233,936835043887792261),(1234,572010484829143110),(1235,468429893160902701),(1236,69825498578976),(1237,3837386668333064380454),(1238,34088551882790),(1239,103915527094429),(1240,69827176439873),(1241,571992890495377446),(1242,436895898602479645),(1243,69822679785510),(1244,900825484295184448),(1245,508960090381426720),(1246,508960090515308561),(1247,454914145604223049),(1248,1153027620096827559),(1249,900805693085884444),(1250,414377898519330836),(1251,109956867596340),(1252,900819986737045558),(1253,1040433780048076967),(1254,105011884277870),(1255,119860593524820),(1256,140203706269759),(1257,1040441476293132342),(1258,554002134774620228),(1259,4169419070955336572998),(1260,864796144030826669),(1261,382843355278901268),(1262,572008834085085206),(1263,118210252169382),(1264,900799097895395409),(1265,66497856775238581375606917),(1266,69825297104947),(1267,436895898602676292),(1268,436895897461628957),(1269,1040437078246555702),(1270,17614096576440816659306251890475851780),(1271,549710667369743584149977751590),(1272,6715317457704702353462),(1273,7895909078422113665109),(1274,30240126844950),(1275,139652338819167),(1276,62870525954606529082695816),(1277,62870636653085369849487502),(1278,53332153073696),(1279,4868332964281059952613237246247048),(1280,436896998315434013),(1281,463926292795432998),(1282,968384432145957014),(1283,4868332964281059952614886513688712),(1284,35737819324454),(1285,414377899526103069),(1286,396186151126862854947030507588),(1287,83019638169685),(1288,72846082571931020841115730),(1289,53332622934081),(1290,69825498677280),(1291,103916399681702),(1292,7933005268139679858836),(1293,69827176357953),(1294,9445818464106941358256),(1295,38387453524891684802445374),(1296,495453140528291910),(1297,4058752127208035762198),(1298,77380661164111952100982929),(1299,572024230469492830),(1300,139650863194285),(1301,9408915964908889538722),(1302,8523409192380991725769),(1303,972895730301067411),(1304,869298643609600157),(1305,7379562367347023413268),(1306,69823350833181),(1307,314470321470415540720478142508),(1308,1035946675980918952),(1309,3837386689776091471910),(1310,9445746397715736690781),(1311,1035937871297044532),(1312,77378373722804218773110941),(1313,554003234286264390),(1314,9445746394416463552672),(1315,3394583760616297144391),(1316,391859901724786708),(1317,14429905059),(1318,77380144799408473029337248),(1319,77379554476576516559077533),(1320,972888031169323141),(1321,995348848862035985),(1322,127004733988935),(1323,12282282007),(1324,118757994446981),(1325,9445602264932722991264),(1326,972895729294246036),(1327,127006345191599),(1328,1783483730917580844),(1329,463924093772177430),(1330,4169459613797343305745),(1331,140200686051494),(1332,127558851878983),(1333,1080990362929848404),(1334,463918595878494230),(1335,69824827531286),(1336,4169432575156343152648),(1337,77380661380311127124476073),(1338,9408852893623184015517),(1339,1013431976714764481),(1340,8302021240249378193558),(1341,1153027618216861757),(1342,1153027619761283232),(1343,761196308493156485),(1344,127005875159175),(1345,1080963973643952151),(1346,140754602614959),(1347,495453140528439334),(1348,1148541614534877334),(1349,571992890830880800),(1350,53332153114679),(1351,100615380787239),(1352,9445881505702947012790),(1353,4685981960860727042096),(1354,140202631618623),(1355,2150170652891814139102065022378005),(1356,9445602261084432236694),(1357,1148518521837469846),(1358,544992186538844167),(1359,119989355976491107170304004),(1360,14942340133497879494722),(1361,106115557081250),(1362,127006881923183),(1363,140754602934335),(1364,1080990362929848372),(1365,1144024264971296837),(1366,139650191073343),(1367,47833118335029),(1368,508942496181780497),(1369,131949516365876),(1370,1144046255204147305),(1371,1080963974248079414),(1372,1144024264971591785),(1373,109959283875945),(1374,900819989153259574),(1375,131949516365908),(1376,1080990362527146085),(1377,77380144799411771899838671),(1378,15053034108739421585474),(1379,900819985864597567),(1380,109959283810356),(1381,9408924972107942928520),(1382,100615448461364),(1383,572019281996062790),(1384,42371698248869596900471673763226378325),(1385,1148550411634270377),(1386,9445602261084029599904),(1387,7047444454062500708488),(1388,4169432588350818648072),(1389,118210788769887),(1390,382843355748802580),(1391,869298093987987519),(1392,69825498669118),(1393,123314603042287727034376258),(1394,4169459613798752714829),(1395,53332421550112),(1396,53332421115933),(1397,140754602025055),(1398,62129588469808),(1399,869296994543140880),(1400,490942942623146004),(1401,55010773849405995734458453),(1402,86321663098964),(1403,53332421550148),(1404,572010485097603104),(1405,4685896383670438576148),(1406,1076422440328495152),(1407,69826371133502),(1408,69826371133495),(1409,141303418191936),(1410,1148536666665377993),(1411,4362461201),(1412,981897982156210240),(1413,69822679752751),(1414,122060287959063),(1415,62871559003799854209179781),(1416,140202632290494),(1417,508960089911697440),(1418,544759510679549847462585974924),(1419,2292174759936580771259925106393116),(1420,571992890830938160),(1421,69827176046639),(1422,292764215905853460),(1423,69825296998447),(1424,33853944744784538091667500),(1425,633898146602650137418580377757),(1426,1040453574210543817),(1427,33853944681723146380099628),(1428,140203907727582),(1429,58830852235300),(1430,140203907596478),(1431,999868390804209716),(1432,30239858483222),(1433,468430992672219143),(1434,468430992873758767),(1435,262473817100029646078455365636),(1436,3837386691975651647561),(1437,3837386691975785865248),(1438,4058752127208774099017),(1439,8560262138234951344264),(1440,77380661380308928101482672),(1441,486445941273698372),(1442,1157525167309062198),(1443,468429892825489444),(1444,87970997665813),(1445,8523702366),(1446,69825297129531),(1447,141304357847104),(1448,141295700803648),(1449,47834259333127),(1450,1071984270166909129),(1451,1148550411634532553),(1452,123314344747336099095494722),(1453,596746947479000214546703368208),(1454,108312969494662),(1455,972895729294246024),(1456,9408924972660920205478),(1457,13503584177088541343783),(1458,6752256010987735302238),(1459,972895727079120967),(1460,141295700672576),(1461,454892702778163205),(1462,58830852235332),(1463,69826370846779),(1464,1144046262788145329),(1465,65894390187793823386845316),(1466,12064648055249806393410),(1467,9408839369078661185608),(1468,9445818460806795624557),(1469,1148550411701772454),(1470,1148550411634417830),(1471,981902380337037398),(1472,1040453574143320214),(1473,972895730502393991),(1474,9445881505702342918306),(1475,21103644601263457654040081686669410348),(1476,50583642480708),(1477,121509860581496),(1478,9408924967160811716770),(1479,9408924972108614082722),(1480,34088820334614),(1481,12752183459),(1482,70126220906306276918108296),(1483,72846304000439192561197192),(1484,1085487370991116408),(1485,1153061708514517214),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1085473625552068770),(1489,141304357716032),(1490,122060220317767),(1491,1080983771162443888),(1492,1010193228122421060965725913120),(1493,8560262138234951237764),(1494,8560262142083443769477),(1495,8560262142083645120710),(1496,1080995317645164735),(1497,9445881515601102094542),(1498,1076452127142633573),(1499,8191327264457543311495),(1500,69826371084375),(1501,69826371108929),(1502,69826371133505),(1503,1144046262788169902),(1504,3837359659931050475552),(1505,3837386693622905561120),(1506,571992890495352854),(1507,140203706294494),(1508,26297162090371741957390355),(1509,463906499438460975),(1510,463901001544548359),(1511,468430992672694351),(1512,972888031773327510),(1513,53331683303456),(1514,77077913371525862804349097),(1515,1148538315999994054),(1516,391858252256043027),(1517,1148550411634417862),(1518,1076488417469587590),(1519,122608969900183),(1520,436900846606229533),(1521,553999385324347465),(1522,77379554490087314904653984),(1523,77380661375804227284615342),(1524,905315893877219460),(1525,65289373713512168053457040),(1526,3837377677628094857224),(1527,968384432145875092),(1528,69521536635570077278847113),(1529,756690505009897493),(1530,122060287959223),(1531,131952670613609),(1532,140203706032318),(1533,508960090515644448),(1534,118761685827767),(1535,8855513643798457016494),(1536,4169450606599229276177),(1537,8486475169636828758150),(1538,508963389319012425),(1539,572019281996030017),(1540,2150170653798582344836374688079878),(1541,51682885673015),(1542,118757994430599),(1543,62870636653085369849487496),(1544,106115557031964),(1545,572019281593180192),(1546,92369514045574),(1547,53332153073729),(1548,720662262109577349),(1549,869287097865052176),(1550,1035932380182200488),(1551,572019281391935567),(1552,33853944744784538091667493),(1553,3837377684775725768740),(1554,77380144848956865694474416),(1555,454914145604149268),(1556,508966138433806372),(1557,141294761148468),(1558,77380144799411771899830473),(1559,972870438983278725),(1560,35737819283488),(1561,436895897662758932),(1562,4685909891720541642781),(1563,62128917299217),(1564,53332622934045),(1565,53332488675357),(1566,508960090515644481),(1567,571992890495377430),(1568,77380661308244735987212496),(1569,77380144857966262831538351),(1570,1157525167309324342),(1571,123709756727450),(1572,65894427067766771864002708),(1573,4169459613796873543697),(1574,123709958054038),(1575,1013420428419661974),(1576,35737819324438),(1577,83017490423861),(1578,1153054008711389341),(1579,1148544913673797807),(1580,4685936918815998386255),(1581,9445881514498435940514),(1582,14429962423),(1583,53332488618001),(1584,118761685901462),(1585,1013429776953188487),(1586,1153061707239088283),(1587,72845344589573134576918664),(1588,1153027618216861745),(1589,122060287959175),(1590,53330676473904),(1591,508942496182009901),(1592,1044931881915957383),(1593,292763116192899092),(1594,999917328668999815),(1595,77380661380308926490812592),(1596,436884902144081949),(1597,8486502191785355886792),(1598,53330676531260),(1599,8560262142083443753129),(1600,47834460635158),(1601,140751247286460),(1602,144296507045528899218114112860379381407750),(1603,2576128490155799620174094440783916),(1604,88859885128367218314625047),(1605,534850247008262334054359171206),(1606,1085497267333898397),(1607,707147064107106424),(1608,140202162446508),(1609,1080990362527146057),(1610,9408911456361258516642),(1611,53332622778385),(1612,1013431976379072695),(1613,391858251249369095),(1614,71939646596761015184359593),(1615,94294077202159563629329497809289752055072775804600324),(1616,69521536667095274670841990),(1617,118209782292615),(1618,1148541614467629239),(1619,4058752127208975425609),(1620,35738289143837),(1621,2271892346101135253289826121170960),(1622,1148547662117085341),(1623,7969961814378463543431),(1624,436899746289025041),(1625,477901076598071986981486837893),(1626,824251651279978631),(1627,9445746396616225054880),(1628,8265105208261607604372),(1629,8265105208261607587863),(1630,2150165702038314504837535380291612),(1631,114905475432480),(1632,122609573044256),(1633,140203706032311),(1634,8560262138234817019975),(1635,869299194304921649),(1636,1044935730206638215),(1637,131957301846188),(1638,1144032512986611838),(1639,10470203527),(1640,4169432590550513066057),(1641,19949194611138482535448580),(1642,131954818097257),(1643,9408884439712303276198),(1644,1035951066376331360),(1645,85771571437601),(1646,1080973868241920017),(1647,589329280290751750447328526409),(1648,508963937866604583),(1649,631415918851757055983403843656),(1650,2292184663457042605729569818902594),(1651,508967238012370989),(1652,153825244228829027910474014717492913881124),(1653,572017629976780822),(1654,4464566973385440542788),(1655,53332622811168),(1656,119860593524788),(1657,1144019871287517316),(1658,1080990362929848399),(1659,86321663099000),(1660,8560329682331811217528),(1661,30830043577577798159613956),(1662,1035927977974374454),(1663,12876304794493026664514),(1664,69825498456124),(1665,262463237744553761983627837444),(1666,1248986025796747394734326425294449235749904430),(1667,10231693532857021170336896545257272442292294500384),(1668,51682885648391),(1669,792726454291169425),(1670,2150158272886700134584118252052486),(1671,1319590975911280644),(1672,972870438781894801),(1673,32038674285319895036256262),(1674,572017631654699070),(1675,4169459613798484222000),(1676,436899197473169440),(1677,65288746528717261623148664),(1678,1008926177124515936),(1679,9445818464106941358281),(1680,262470492037476332790507159556),(1681,77378373754336014173970577),(1682,999917878961954963),(1683,1044931881915957381),(1684,9445746396616157954241),(1685,122105418783589787358388268),(1686,247607957346947703477347958790),(1687,140200685887542),(1688,4686022496006420889679),(1689,572004986935435337),(1690,2150158270771006118244576951386156),(1691,13503521126143398363185),(1692,2150165700527083429826656962060294),(1693,8043708269823003770934),(1694,17614096571487847391846150224063021060),(1695,15089914069593136472110),(1696,17614238568164229386743457245607403566),(1697,2150187984958800258232302042628102),(1698,1035947774888738918),(1699,752170963067977783),(1700,130857454854183),(1701,69823436013043914066395305),(1702,1324119320187691014),(1703,14429905062),(1704,9408924972108949676201),(1705,81919790997589),(1706,391858251249393671),(1707,123615875171906914477318165),(1708,77380661164111952772087968),(1709,720662262109503621),(1710,59243416400319521383055493),(1711,4685936917166730846270),(1712,1085491218744901801),(1713,8560257638483816398993),(1714,77380661164111952570761376),(1715,7121168344774156394517),(1716,436895898468458528),(1717,628931876863336588755574718485),(1718,981897982156013702),(1719,10847131410740076142598),(1720,32040297616812779986280454),(1721,77378373745326065670439072),(1722,105007723020320),(1723,468426593351049284),(1724,633902376256396109910159671456),(1725,14905541226988472623148),(1726,38387564232378275183771710),(1727,69824827367479),(1728,1148524019194282144),(1729,6494028626001543626884),(1730,9408708765235129352244),(1731,1148541612990996642),(1732,5192928275965131871057595853938836),(1733,348488858977506933645124032306963337707669),(1734,900812843401150480),(1735,14905446628856040955950),(1736,8892344072204908544169),(1737,1085491218744918185),(1738,391858252457369607),(1739,468430992873914404),(1740,9445795936209307189405),(1741,900770508848144436),(1742,77380144848953015792959657),(1744,557121682403401309339439923228),(1746,631421661618267547455279857692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510315,get4 s2510315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb455082a90ba1 0xd4420785e70aee 0x38413b862f0c5a 0x66c0d287630e7a) (w 0x12a435380a70306 0x1494295849915a2 0xc2c5e385f30576 0x1a2c341894b0446)) (q (w 0x143c461851b0fe2 0x271a070caf30f12 0x1f0c3f880e10f66 0x12a435380dd0a36) (w 0xbc449640e18932 0xc3c37483550716 0x1d345588277160e 0x1dcc0538183032e))) (q (q (w 0xaa6292852b01d2 0x169422a826d15f9 0x7842e388df1a4e 0x30241c588988ba3) (w 0xe642e8889b0752 0x3dc08384b90ed6 0x2241548cb50256 0x1f4c2928a9710ce)) (q (w 0xdfc06e80a70932 0x69455887348553 0x1d822e8c1830336 0x3c39045e796ee) (w 0x36244d786e98032 0x32d43d989270eda 0xce454b85d10bce 0xaa434586830616)))) (q (q (q (w 0x37425480e101d2 0x146c0538ad10d4e 0x2bcc461850f0932 0x1ecc54b887481c3) (w 0x1e044fb88a50336 0x12ac25480dd01d2 0x3843f0885f0ffe 0x18aa070c4990962)) (q (w 0xe3425642a98bbe 0xa542e482009187 0x22426a8130924f 0xbec1808d78952f) (w 0x2a8634982fb9aca 0x2162568c51b0fe1 0xe646c94af389aa 0x1fec5cd84b9147e))) (q (q (w 0x1cf408183151562 0x12640c181a5129a 0x1f9257ec5450f86 0x28fc47b4b779b0a) (w 0x26bc6c448f798ae 0xe1c2564c098d16 0x365426d89ed01ce 0x14ac4f6c4f90932)) (q (w 0x15145bb87e70ec6 0x15ac26a87eb0f86 0x13ac287868b15fa 0x29225bbcad101c2) (w 0x23dc5bb8c0901ba 0x2bf42b584d50fd6 0x13ac2878ad10d16 0x1e5247bc78901c2))))) (q (q (q (q (w 0x3cc5668ad1925e 0x2940bc4acd81e2 0x52e073814b0202 0x159c3fd845514c9) (w 0x12b44e384d51422 0x1f9c27584990296 0x66c3b181830f86 0x1faa0bcc1a50e7a)) (q (w 0xa2c0a58a491b3a 0x1f0c3f387fb0bd6 0x11542b3414b8d16 0x9dc0bc81250c5e) (w 0x6943b1873d0296 0x13ac28781830336 0x30220a5c52b0d16 0xce45e389af1b16))) (q (q (w 0x39a0bcc68b0d06 0x126425683cb0746 0x271c0bc876301cf 0x15b426a84550fd6) (w 0xc2c4a5814b0ad6 0x2f1c29586830be6 0x146c3f88b2f0d16 0x1f0c3c488f70fc6)) (q (w 0x384275850f0fce 0xe8e187892c8297 0x1daa47bc10b1279 0x88249ec0f101e6) (w 0xa6a508c2810516 0xbac64f4a499a5e 0x15cc35282a30566 0xa6a532c4ad071a)))) (q (q (q (w 0x2bf63d4882712a6 0x29425c80450171 0x2e6c44d40b98202 0x1c543758607150e) (w 0x9dc58b4b779142 0x1c9436281d716ee 0x2c1c05c80070012 0x106c0c181970e9a)) (q (w 0x20343b98afd0822 0x126425680e301d6 0x143c29583ff082a 0x384053851b09b6) (w 0x2e6c66c40b98296 0x228438a86eb0436 0x25418381668837 0x9dc2f9874d192a))) (q (q (w 0x2e420d8b170c56 0x13ac24c84ad01ba 0x105420884190f52 0x136c287852b07fe) (w 0x1dcc57e80e1014e 0x24b205cc51b101a 0xd3c15082250632 0x3a41fa82b906aa)) (q (w 0x209c20dc18505e6 0x14ac05c84f90bba 0x38426d850f101a 0x2e628d80a70296) (w 0x20e441389531b01 0x2bf614f87a90ee6 0x2f24352852b0df1 0xacc256802b029a)))))) (q (q (q (q (q (w 0x2bf407484f91246 0x1f4c05c8d55053e 0x136c24c80a70a36 0x200205cc14b01c2) (w 0x1e343e287651542 0x1d8453a87c69543 0x254c5504a758f0a 0x1d9a550c5450eca)) (q (w 0x208257ec1a70336 0x5e25bbc91717a2 0x2bf42ee87670f22 0x13ac2878aa114ea) (w 0x1dda53ac0b901c2 0x1df46d08ad3194e 0xc2c06e8ab10e2a 0x2f1c34184ad0be6))) (q (q (w 0x14ac1ff84150d16 0x6943b287610e6a 0x143c24c81830336 0x1c56053854509b6) (w 0xe846048c571021 0x272425683cb01ba 0x15b426a8455100e 0x12643c6868b0ad6)) (q (w 0x29d438a84eb0a1e 0x302264ac0e10172 0x1e1434586830672 0x1ba63748178993f) (w 0x111c3d88ad3092d 0x1a2c5e381790ada 0xe8435880690162 0x2d4c1e583d50012)))) (q (q (q (w 0x327c65a87b30dd2 0x12b406e80eb01c6 0xffc2068411082a 0x143c24c8c950a56) (w 0x29c2a284db09d6 0x52c05c8a750e2a 0xa2424b46e981c2 0x1ddc0f08b9b03f2)) (q (w 0x2d1c65380630376 0x103420a877507aa 0x24a422a852b07fe 0x17cc223894b09aa) (w 0x2f1c341856b0ada 0x1d943b0875f0d16 0x143c53a87150dd2 0x151407084db09d6))) (q (q (w 0x502374c0a70172 0x2c244b584e9020e 0x122c239847f0c36 0x151448b88210ace) (w 0xf1c5194715834e 0xce419b87151253 0x2004345867f0d06 0x13ac28784990f8e)) (q (w 0x1ba40a580e90292 0x1c5605c81a701c2 0x29c53ac52b0835 0x136c53a8714992b) (w 0x1ba427c814b014e 0x3604400471581c2 0x17743e34a758f1a 0x26e40734c9f8f8a))))) (q (q (q (q (w 0x15b426a891708aa 0x29d434585dd0ad6 0x13ac287852b193e 0x1ba405380b90a8a) (w 0x13e464a871501c2 0x52c07084db0dd2 0x1b146b7865881cf 0x38c6ab80090dfa)) (q (w 0xc7c20a84ad01d6 0xffc16184b9064a 0x136c295810311ea 0x355405c854501c2) (w 0xaec002829f0932 0x71205cc14b01ce 0x1bf435e86590af6 0xbd45e486ab0d3e))) (q (q (w 0x12b401582ef029a 0x2e407489230566 0xaec6aa829f000a 0x136c24c814b01ce) (w 0x25fc09940b981c2 0x246443a8c2f0112 0x52e1828d7281cf 0x69c56a414d8342)) (q (w 0x20d428d88a516d2 0x2a5a0d0c81b0f82 0x106a374c0890dee 0x1e04295841b89f2) (w 0x229442f84db0336 0x1f840d087ff0a36 0xd2a37bc0e10172 0x29840c481f904da)))) (q (q (q (w 0x6f403481bb055e 0x1a7c45886af168e 0x22ec07181e10d4a 0x29b45a984ad07aa) (w 0xffc0738411082a 0x146c42f84db0f02 0x25fc03e801f0dee 0x6843ff80f71036)) (q (w 0x126407080b90fc2 0x1ffc42f84db0836 0x38405c87e10342 0x104420a8a0c8697) (w 0x217c3c083ff01ce 0x136c24c834b0836 0x6843ff851b10be 0x1bdc07080b90fc2))) (q (q (w 0xe646c840e78a56 0x27b425c891910ea 0x2ab40818ab11196 0x20d43c0875b0a56) (w 0x60c0d3819b034a 0x217c3f080e10932 0x146c45280e70576 0x7dc1b440e18172)) (q (w 0xc2c41a8b691ad6 0x1ffc14f88f51072 0x1f84073851b01c2 0x3dc46c40b98172) (w 0x39e1c2857481c3 0xccc149805106cd 0xf920d0c7650efa 0xf2441080890b92))))))) (q (q (q (q (q (q (w 0x7de22a837f0732 0x112c1a5c44d0cfd 0x24ec3e3441b878a 0x60c65c44b98f8a) (w 0x12c435380dd0aa6 0x113c29f46f78a8a 0x2c2229fc6830d02 0x1bdc25c46fd8a06)) (q (w 0xa6a25cc8d901ee 0x1f143e387610332 0x11ac39a429b8f0a 0x6640d185570342) (w 0x34bc3468d810306 0x17ac47241a18536 0x1e445a788310e2b 0x155c2358740922f))) (q (q (w 0x1ca24bfc183032e 0x4ac07980f1125e 0x135c078812e93db 0x1f403880890e52) (w 0x2a6c48b897f13da 0x151425888d901ee 0x17241f349178f22 0x200448b876693db)) (q (w 0x13ac27a829b0342 0x68605c8c0b0972 0x12e646c80f70ded 0x1aac2bd82db0cb1) (w 0x15ee01586e705b7 0x15d41cd80e71909 0x1bde2f988fc81cf 0x248a073c49901cd)))) (q (q (q (w 0xa7c42484ad0af6 0xacc5b582da8af7 0x25da16dc4ad056a 0x1fec3f586890b92) (w 0x1cf422a846b192e 0x245e0c181970aae 0x2b4238ac6890e29 0x245c65c80f301e2)) (q (w 0x12c43f187891536 0x1f0c3b180f70a8a 0x6c00b801c922f 0x40c48b4a0d8022) (w 0x68450984f511b2 0x7644d649178172 0xd1e3178271068e 0x17cc3eb82d3150d))) (q (q (w 0x1f544a58c5b0f56 0xb4e3c286890e2a 0x165a568c1951379 0x24b409c824f0bf2) (w 0x1d1415c82a105e2 0x1c256802b056a 0x2b8c3528d430d76 0x305c07d84090866)) (q (w 0x1f1416987dd031a 0x12d402480f7014e 0x13b427588d90932 0x284c27a876109e6) (w 0x236402480e70206 0x284c48b8499096a 0x93e05380b90342 0x2d6c1f28195197d))))) (q (q (q (q (w 0x2d4e2e4808906fe 0x3ac352818d0811 0x12d402480a7019e 0x2d4c40b4b5b8932) (w 0x29944564b53900e 0x155c20484331a86 0x1c540c68499096a 0x29c044895d1536)) (q (w 0x10cc5328d429793 0x21a40ca85570812 0x2f2426b8d110e8e 0x12c45ad84ad16a6) (w 0xe6407b80a70a8a 0x2d4e24c84b50092 0x2d4a5e4c0830259 0x13cc27684eb0206))) (q (q (w 0x12d446c804901ce 0x68450989170932 0x2d4e12780a70172 0x10cc6a18a65101d) (w 0x126425a85570812 0x65c4fc8a9a985f 0x224617874f0f5a 0x10246a18a6508aa)) (q (w 0x29c25a85570866 0x34443a349f98932 0x2d6c0c689f909ae 0x13b407b85450962) (w 0x236402480e709e6 0x284c48b8499096a 0x2d4c568824f014e 0xd1a127c0b90342)))) (q (q (q (w 0x102436288d50876 0x1a940048b5915c6 0x3f42bd80eb000e 0x39c2768b53049e) (w 0x126425a88d90092 0x2e40d08a13122e 0x8dc333424f814e 0x172414585eb0406)) (q (w 0x29943ba43478d12 0x155c20484331a86 0x13cc2768b5b031a 0x12407384f5049e) (w 0x245c24c84b511b2 0x29c05c81a11426 0x40c05c88d881cf 0x93e59a83508343))) (q (q (w 0x28fa204c26d1255 0x1f8c5668a9712d6 0x40c406457b8f86 0x366c6a98a96922f) (w 0x1fc43e188d901ee 0x1922495c0b901ce 0xf8a4fcc48b0b92 0x2b3604484d51996)) (q (w 0x34e2568c089068d 0x13c424c839b0dfe 0x11cc30d867e966b 0xf9c1f185c70aba) (w 0x2d4e256837f0abb 0x2a5c26a80dd0266 0x1d8c59a87eb0112 0x126425a83990af6)))))) (q (q (q (q (q (w 0x1f8c54d820f014e 0x1faa2bdc7c30f12 0x73456887f51406 0xa2c3f98a7305a2) (w 0x40407d857b0bd6 0x1e243e187e31536 0x236407b87f10d16 0x2e4073892b09d6)) (q (w 0x15ee05c88d90206 0x2262495c02b0dcd 0xd9a568c867070a 0x2a6c143868d0606) (w 0x1f4c41387a90666 0x245e46c891701c2 0x31da617ca61069d 0x26fc68e88670b92))) (q (q (w 0x251c44c84eb0a06 0x228437587150516 0x65c183874d1562 0x1dcc3528a610306) (w 0x33c07480eb1972 0x210c24c84b101ba 0x3dc3d48a9b0446 0x24aa375c7d3101a)) (q (w 0x12b425582b505b6 0x1b4453288989257 0x7341d385970bf2 0xa844b582d11136) (w 0xd1c450892b0caa 0x88c42183c70112 0x203407b87a91536 0x12b407d841509d6)))) (q (q (q (w 0x12d402486eb0956 0x245c46c87d30932 0x2b4405c857b01ce 0x12d402486eb095a) (w 0x2e448b88d90932 0xac2375c0e70af6 0x312a48bc2f1037a 0x40c3754ad18be6)) (q (w 0x1e62375c0b911b2 0x2a6a642c107013a 0x2c2464288e5047e 0x1d9c0bc85390a66) (w 0x29245d189390f22 0x321657e829b1542 0x3212604cc571811 0x2e406e80e91816))) (q (q (w 0x315e375857b01ce 0x1a4c199828706d9 0x23942f78a9a992b 0x14e429987991612) (w 0x1e443b3817901e6 0xa6c5248ba31272 0xa6e57e8aa1190a 0x1f1c3e281a71491)) (q (w 0x83c5798b528f33 0x2240d387911536 0x171c4b44aa189aa 0x2a8420d89eb1596) (w 0x12c40448a97199e 0x69c40081a50932 0x69c5d180e11466 0x2dda4b4c7990932))))) (q (q (q (q (w 0x25ec54d8c951252 0x25a453a88d901ee 0x126414d81490f32 0x8ac16d88e68537) (w 0xacc25584ad0056 0x355446c80fd1246 0x126462b829b053e 0x1bac2bd80e70172)) (q (w 0x9cc530429b814e 0x1e660c48355069e 0x1cec0cd84d51311 0x1cd2494c7610f9a) (w 0x1f5a4b4c19b034a 0x1b541d082d51456 0x9dc13882751252 0x1f7462d85f30c5a))) (q (q (w 0x239416985df047e 0x1d8434585090336 0x1df216ac7850f8a 0xe842e887771aa2) (w 0x2a5c111876d14c2 0x66c3b2875f1536 0x363c3cc49898732 0x185c2d54799960e)) (q (w 0xbfc4d783071396 0x104423886210f26 0x1e643c6806907aa 0x204440789c9137e) (w 0x1a2c28483a10736 0xe6424c8765100e 0x1a9435480e901ba 0x2435880070e0a)))) (q (q (q (w 0xe6e07180a701d6 0x1a2c284823f11c9 0xe844b5877688e3 0x25ec54d84710eda) (w 0xb544c487a70736 0x1aa407480dd01ee 0x38c02480eb0d4a 0xa2c32142d5814e)) (q (w 0x30221cdc5c50c16 0x40c16a47058a12 0x2e446c8499096a 0x39c2bd86eb0536) (w 0x1b5413780ba85ab 0x176c0358433087a 0x1a9437386b10df2 0xae401580090d52))) (q (q (w 0xbcc2788b350542 0x1d8439d80fb07ea 0x12ac20a8049014e 0x270a035c499095a) (w 0x24d42e8877d1ac2 0x12b41bf80f70eca 0x30ba05dc19b0932 0xac35286e70bb6)) (q (w 0x13c415182b90dfe 0x1ac05d83f505e6 0x29c0c1819b034a 0x126425684ab0092) (w 0x9be00b8d6c8177 0x1f3429c84d5148a 0x6d221ec68b0bce 0x2431586310e3a)))))))) (q (q (q (q (q (q (q (w 0x10f41d083870792 0x177c3fc83ff09b2 0x1d8416988e50fba 0x13ac02480f7014e) (w 0xb5425684ab082a 0x126425a868b0f0a 0x1bac07380b911b2 0x123426a83e281cf)) (q (w 0x2cd403587cd010a 0x3ec0738149030a 0x1241cc80a70f8a 0x2ec256837f0956) (w 0x236424c84b505aa 0x15ec375829b0172 0x39e00b8d3a80d7 0x14cc0dac0f11629))) (q (q (w 0x5e423883070482 0x1a2c167833711ca 0x313c403897b1536 0x3dc24c84ab09d6) (w 0xb4e07b8c4f0eda 0xe144e4896b114d 0x3dc16983c70742 0x21aa169c499095a)) (q (w 0x1be440383a712d6 0x1bfc01586a5189e 0xbcc27882a30572 0x2ec03582d307ea) (w 0x12d402480f7014e 0x105437580b911b2 0x126416a84ad0956 0x239a035c57b0536)))) (q (q (q (w 0xacc16d802b05e2 0x1ac14f80fd1246 0x12416a84ab095a 0x29c14d88d9096a) (w 0x1ae05c84990af6 0x1e0205dc32d0441 0x1ac3ff429b89ea 0x24645e8887485a7)) (q (w 0x6644da878085ab 0x348221ec8350932 0x22ec45888d5071a 0xd6c07d84d712c6) (w 0x12403888f70266 0x12b425a8d730e56 0x1e0418280f301e2 0x1a9c27684f509e6))) (q (q (w 0x3743e0885f0932 0x236407b843d1972 0x1f8405c82d3114a 0x11c6258806b106a) (w 0x24ac25a82db0ae9 0xa7c6aa80fd0956 0x32e406e84711036 0x229446c80f7087a)) (q (w 0x217c05c84990962 0xb6e169806b0fc2 0x10f66b98a991545 0xac115838511cd) (w 0x3f449182b3095a 0x10f440d829f1aaa 0x3dc16a8b691ad6 0xb6c2a281a711b2))))) (q (q (q (q (w 0x2e424c883505a6 0x1ac3e0885f0fc2 0xc4c138835285a7 0xe844b588ba85b7) (w 0x2d6c4528a9710ea 0x1f8406e81a11036 0x1ffc25a88d901ee 0x2e424c82d300d6)) (q (w 0x1be453288b08343 0x1054024885f074e 0x126425584ed095a 0x206c4b588bb0342) (w 0x236407b8499096a 0x1f8405c82d30ffe 0x9dc429447180d6 0x69446587810eb6))) (q (q (w 0xb546c981830336 0x3dc3f08471114a 0x1ffc25a839911b2 0x21d405c849905a6) (w 0x3f449542d380d6 0x12442f82d3053e 0x1ffc46c8499096a 0x2e60d080b900d6)) (q (w 0x12b405c83c71555 0x1ae24c806b0342 0x177c2c140b98a5a 0x1a640a641a18376) (w 0x2ee19880ba829b 0x1d8c169c4f50971 0xb563f2894d0332 0x11c625880e11971)))) (q (q (q (w 0x10f42bac1030fc5 0x236407b86990af7 0xb5423887e50f12 0x1fd2238c7c30172) (w 0x25ac3fd830b1282 0x15d43c4836111ee 0x3dc07980f10f2a 0x1fc416988d90ec6)) (q (w 0x1ac3e182d50fca 0x15ea169c0b908e2 0x1a64537878901ee 0x2e43f282d505a6) (w 0x265a169c06b0f86 0xe1c69e42d589aa 0x15d62fe867088e3 0xd422bdc41107a9))) (q (q (w 0x28dc68385d1934e 0x179e2b986750c02 0x86a373cc4f100d 0x196c1ff46eb8ae6) (w 0x19ca46ac3a7144e 0xb2c2c2830b0c9a 0x334c0f087f3004e 0x1f9c1e38b35147e)) (q (w 0x12407b87e30f86 0x12b406784a9096a 0x1ac05c88d90932 0x301c2f387f291cf) (w 0x316427984ed063a 0x4ac3fa87f10306 0x1fac044896b152e 0x1f8c3e187e711ce)))))) (q (q (q (q (q (w 0x12b406e80f7169a 0x126403584a911b2 0x1fc2169c2d30172 0x3742538a970972) (w 0x179e46c80f70f86 0x20f45dc845519c9 0x13543fd8aa907c6 0x1fd404487e71b26)) (q (w 0xe3433148e792d6 0x239c3f88b590092 0x1fd41d3837f082a 0x236407b839912d6) (w 0x271c2f386a70fce 0x1f0c3f18499096a 0x1fcc03580b905a6 0x23da169c06b12f2))) (q (q (w 0x1b9c40645e78616 0x3632331c609059e 0x25a4208812b07aa 0xc743cc881500d2) (w 0x20aa373ca97014e 0x7840dc8777029a 0xe843318820829b 0x151418582cb029a)) (q (w 0x20842fa88508cc7 0x104410d83d5075a 0x19d433988150c9a 0x2bf409580630cc6) (w 0x1bb438383ed0dce 0x1aa435286ab0d62 0x12454b80090d3e 0x37407180e901d6)))) (q (q (q (w 0x236407b84ad096a 0x2e4169806b0932 0x1ec21d6c545014e 0x1e7421e466392d6) (w 0x1c1e2a28c4f16ee 0x254c0cb87990e99 0x1a9435588910ee6 0x3ac0248cb90d52)) (q (w 0x12d406e80e301d2 0x12c446c80f7095a 0x2e4169806b0932 0x27a1d6c3ad014e) (w 0x19dc0b3842d047e 0x1f40418801117e 0x66c275812b0dce 0x1a42bd409f8eca))) (q (q (w 0x1ac404f423f902a 0x2435486a50d56 0x38c07480eb0092 0x3dc25684b501ba) (w 0xb4c035849911b2 0x27e1d680a70172 0x37440081991971 0x1d9407b84ad16b6)) (q (w 0x27c40684f511b2 0xb4c24c84b1075a 0x1aac448409f8172 0x12d407180eb0092) (w 0x126405388d9095a 0xeb605c82d300d6 0x10b6475831d105d 0x15142bdc41506e6))))) (q (q (q (q (w 0x2d92373c499096a 0xdcc1c7814d0cb6 0x3ec59a414d8a8a 0xe1c1c283a1029a) (w 0x53602480f706e6 0x1514383869916ed 0x20ac41e8828871f 0x20846c9896b1062)) (q (w 0x1b9c0a6838f034e 0x236407b84b50732 0x2e4169806b0932 0x3584418414d813e) (w 0x15ec03546e79042 0xb4c05c8499096a 0x349c0e581fa8af7 0xf2460b857a8e0f))) (q (q (w 0x15ee05c8499096a 0x1bfa417c5571135 0xe1444c84ed01f6 0x12d40a6809f06e6) (w 0x20f605c88d90932 0x35ec428ca370ce9 0x22441788d009123 0x10541b983ff0dea)) (q (w 0x239e32d8a1a9123 0x20ba448c3a71121 0xacc165834503c2 0x19bc33a86510616) (w 0x22446a184330876 0xdcc5a688eb11ce 0x12407b8415094e 0x20be0cc8360868b)))) (q (q (q (w 0x25ac41588b70eee 0x1a5c62a46638cc6 0x239e41088710eda 0xf94247818b0e81) (w 0x20c40fb85c90aae 0x2241cc837f104e 0x155c0c1836083ef 0x2242e483e508aa)) (q (w 0x8841118a369233 0xcb419883230cea 0x3c439688f70616 0x1df40cc8cb901e6) (w 0x2244ae83ff1232 0x18241b088a09233 0x25740fb891909da 0x198c1d388e70112))) (q (q (w 0x10541b9837f0962 0x7c0e541f78732 0xfdc13086ab12fa 0x8041d3847503b6) (w 0x224101889b07ca 0x3ec149896b0b92 0x209c4508b0310ce 0x12640fb89b509e2)) (q (w 0x10541b9837f0cd2 0x7de024839901ee 0x3c433a85e70e65 0x350c65c843b01e6) (w 0x226c3bb84ed0332 0x226a2f3c96b1056 0x1dec2f389b512d6 0x12441e834503ee))))))) (q (q (q (q (q (q (w 0x12c446c80f7096a 0x2e4169806b0932 0x53404f841506e6 0x7de2198c16829b) (w 0x27221a2c8911a86 0x179e0a6809f078e 0x75c331c6c70df1 0x7d42b984f11206)) (q (w 0x203c1d388d51282 0x1241f385c71022 0x205c46c84b50732 0x12642a284d51ac2) (w 0xdcc1bf80b900d6 0x201c044809f082a 0xd1241ec14d0bce 0x13b420a8373169a))) (q (q (w 0x205a1a2c04909ea 0x22464008b4518aa 0x78c2188b710b49 0x20446a185c712c6) (w 0x148a46ac399100e 0x25040fa8b59049a 0x224431088d5074e 0x32e407980f10e62)) (q (w 0x1241a288010332 0x23643b280f7096a 0x20f440684ed09ea 0x19a424c84b10bce) (w 0xdcc05c82d300d6 0x27e0a6809f082a 0x10ec3178c690ce9 0x5d4270414d8866)))) (q (q (q (w 0xde423888150ca2 0x38c25483811a66 0x12ac25a8049000e 0x1e646c641758932) (w 0x1db40cd838f0256 0x12435286a902ea 0x236407b8a97096a 0x37405380b900d6)) (q (w 0x12ac07580e901c6 0xde6169809f0932 0xe3e35286a90f31 0x65c4a980490e9a) (w 0x3ac65c8773096a 0x3dc06e80e301d2 0x12c446c86a70972 0x12e624c82d3014e))) (q (q (w 0x12e2270c47504c1 0xde604f80b906f2 0x12e4291c19b0f4d 0x3a43b28175100e) (w 0x236435380f701ba 0xde405380b900d6 0x8fa04fc2d3013e 0x2418e87990d62)) (q (w 0x3ac00386a50d52 0x1ac2bd84ad01c6 0x12d402487c905a6 0x2e404f88d90932) (w 0x8d65518234847f 0x6a434c83611532 0x1e1411f87c7034e 0x27c46c80f70f8a))))) (q (q (q (q (w 0x24a211fc4eb0172 0x37407180eb071e 0x3dc3e484ad10aa 0xde420a842c86f3) (w 0x1243e482d300d6 0x2e446c8499096a 0xde604f823f0a8a 0x1f743bd814d1a85)) (q (w 0x105427886990cda 0x37407884ad0ec2 0xb540978a590e22 0x13541bc87c7034e) (w 0x1ac275823f0f9a 0x12407b87c50f92 0x27c46c8499096a 0x1354097414d8172))) (q (q (w 0x1d840ba819b0f9a 0x53425580dd01d2 0x3dc3e482d300d6 0x2e404f88d90932) (w 0xacc11581c4829b 0x2d6415186c3056a 0x34cc1c383850dfe 0x5d625384ed0932)) (q (w 0x19d4317830b198d 0x350c219843b047f 0xc141b087dd0ef6 0x5d41a287c70332) (w 0x1ac27984ed075a 0x3dc3e287850f92 0x2e446c84b50092 0x5343e989b50ec2)))) (q (q (q (w 0x5d604f82d30932 0x154c2a780071169 0x1f4c0ba84a90956 0x1f24169806b029a) (w 0x236424c84b50092 0xf2a04fc0b9013e 0x353433a40b98822 0xc9c40a414d935a)) (q (w 0x8ac35586a50da2 0xacc20a88ab0056 0x1414f84ad056a 0x211403541758576) (w 0x1cda035c09f05a6 0x2cf433888b30616 0x27e2eb85d50bb2 0x7340f085971165))) (q (q (w 0x1602151c5d70baa 0x175c2e988a9070a 0x1aa1a2c06b05a7 0xa8c16843798fee) (w 0x1ac3ec88d901ee 0x231404f886c8547 0x231c0cd81790f66 0x146c3bc87b5113a)) (q (w 0x204c3ec80dd01d2 0x175c2ec8659053e 0x143c035849906f2 0x23143458566813f) (w 0x22f4315852d08aa 0x17542e98d6109aa 0xdfc28d889d0a1e 0x27c35384ad09d6)))))) (q (q (q (q (q (w 0xd1443684990fb2 0xa7c40982a300d6 0x175c24c85d90cb2 0x5e2035c06b06f2) (w 0x52a04fc5090336 0x259c2d1414b8332 0xd1603587fc8547 0xffa1bcc465182d)) (q (w 0x24bc42e438f882a 0x13e40478154875b 0x10b630785a2811f 0x80a25cc1951961) (w 0x284a2bdc5c90502 0x12442b845e78a36 0x146446c44918d2a 0x1bfe2fa8a428d4f))) (q (q (w 0xe5c22583fd0a85 0x35846c9848b0ace 0x14141cb45438d2a 0xd922a1cd610a86) (w 0x2dc42d04737833a 0x1e9e13b8a8a8f33 0x161241ecce103b1 0x1c642f248558716)) (q (w 0x7442cb48918d52 0x1cf2463c5f9116b 0x193467448d5834a 0x1d8c18287e491cf) (w 0x24a66708cfa9233 0x12d2495c267135d 0x25b2294c3a70a52 0x35846c981a70916)))) (q (q (q (w 0x257630a8bc6925f 0x33c24b1c4e30a19 0x12d24b3c4ff0a0a 0x1b040e249898732) (w 0x265e0158adc8d83 0x37407485230efd 0x270e28c80e08a47 0x284e23283a113ad)) (q (w 0x1662515c49903d5 0x24b251fc3d10086 0x37465c4a438bf6 0x29d628c8c0a94cb) (w 0x35821adc35b0599 0x25b62458d9312da 0x1dfa202c4050a9d 0x2a660cc8a8b936a))) (q (q (w 0x21cc45188ff125d 0x2a862428570925f 0x329a555c4810c95 0xcdc4a14af38bea) (w 0x2c5628c84b29287 0xdba59ac1bd1259 0x7ea59ec1991462 0xbea5a2c1b70372)) (q (w 0xe9c69042fb8332 0x75468143a98752 0x25ac07b8a6e96a7 0x23344648af31172) (w 0x21cc451868b0d2a 0x12cc45c4a6f80d6 0x25aa579c06b10e6 0x66468d8b5b820e))))) (q (q (q (q (w 0x2bcc2e28b658d3a 0x12c42a284d70cd2 0x126428d89b50efe 0x2bce035834514de) (w 0x242c34483791191 0x1ac4398af3119a 0x119c3ac4af394de 0x63468d8981032e)) (q (w 0x1a5c4b58833020e 0x2c5445c8b6510e6 0x126433489b50efe 0x151426b806b10e6) (w 0x284c45c49818962 0x335c14e4a1380d6 0x200c25d81c70732 0x1f469381970a36))) (q (q (w 0x3dc083881f1a36 0x1dfc509896b03c2 0x1a3434488c91402 0x135c5798981119a) (w 0xd142588a6f0a8a 0x242a14ec06b10e6 0xa7440c88f9155e 0x1ac457806b068a)) (q (w 0x1d6417987a6853b 0x60c0cd81a50efe 0x14b446c80f7189e 0x1e9e03588c9068a) (w 0x20ca4c0c8f91031 0x1ac34c86950f4e 0x23dc6798cc89427 0x32e453f80f110ba)))) (q (q (q (w 0x165c42a8a3694df 0x72c51482cb039a 0x21562b986690376 0x165c2a984f3146d) (w 0x216c42a81ff039a 0x172428c808900d6 0x154a42ac57315c2 0x215400f86ab16b2)) (q (w 0x12644b588b90a52 0xbac18e818d0a32 0x1a9c07b80fb0202 0x1a7442d8d0105e2) (w 0x19a450983411146 0x1ac4c0806b068a 0x23dc18589408d3b 0x22e4078885d10ab))) (q (q (w 0x270c4b58a7f1972 0x12c44da877f0332 0x228c28c83450932 0x20cc34b88c91426) (w 0x2502579c06b0d3a 0xaf45434b158a32 0x22e42fa86a7162a 0x29fc078885d00ea)) (q (w 0x66465c89c300d6 0x20644e189b50efe 0x20cc34b88c915e6 0x12c450988a30d3a) (w 0xaf61a2806b0932 0x66465c8a7f191d 0x1ac15e88ae8d3b 0x85400382b2857b))))))))) (q (q (q (q (q (q (q (q (w 0xfdc36f86fb05d6 0xa7c24c86eb0cb2 0x206210ac573068a 0x3c41d646fb955e) (w 0x26d43bf84b11972 0x228c50783450932 0x11ac60b43ad80d6 0xeb44e1c1970eb2)) (q (w 0x228c24c89b50efe 0x29fa1d6c06b068a 0x26d43bf83ad1386 0x232450783450932) (w 0x233434588a30d12 0x270e15e806b1216 0x1bea509c1951561 0xaf448583451386))) (q (q (w 0x53214ec29d00d6 0xd1424c83f70a52 0x1b14355838b062e 0x41448a838d0012) (w 0x1a9c07e806b10b6 0x41427684aa820b 0x146445141058932 0x536419890b0d32)) (q (w 0x12aa15ec52d1199 0x8021c7c4ad071e 0x5e415e435b86b6 0x66c284850f0f7e) (w 0x136c1f682148a53 0x1c1445c8499137e 0x143c3df885b119a 0x2f14035877f1146)))) (q (q (q (w 0xa7c6ca80070e1a 0x15ac47f85291032 0x3a43bf85090336 0x216c1a2849901ba) (w 0x1ac451850f053a 0x270e0f58872842b 0xb243414af38932 0xf429681ff119a)) (q (w 0x17243748d61103e 0x1ba62878af30112 0x57c4b580d90281 0x11cc23f88050c36) (w 0x13ac43988ff0ace 0x2f1c25684ab070a 0x27c34183370672 0x14b446687bf1146))) (q (q (w 0x143c14e84990dd2 0x27e10a806b1146 0xd1404f8c511031 0x1414402409f80d6) (w 0x360415e415f89fe 0x8563df8833034e 0x14a415ec1031031 0xcde03580e90efe)) (q (w 0xce624c8c4f1385 0x14a619b80f700d6 0x3ec1fb88c30d55 0x23c292852b0202) (w 0x6943bf875905e6 0x216c24c81830336 0x14a4451408f80d6 0x27c19b808f00d6))))) (q (q (q (q (w 0x1ac1a288a3042a 0x27e46c808f8a36 0xcde4b588d31171 0x2f7c69386370b49) (w 0x25ac2e28b23103e 0x35843d345258f7e 0x14ae2e388028a53 0xaf2374c2930f25)) (q (w 0x21cc0478499066e 0x228c04f80f70a46 0x14a219bc06b068a 0x28ac439891506fe) (w 0x1ac451806b119a 0x17bc4024523866e 0x5e447285390a66 0x1efc54d85090336))) (q (q (w 0x3dc19b833882f3 0xce603588a3013e 0x157466789710835 0x23fc0448a971ac2) (w 0x24541bf838510e6 0x83c0bc8339034a 0xa743df84b11536 0x27c07b806b1146)) (q (w 0xaf42918341066e 0xaf20bcc09f00d6 0x5e441981a7087a 0x1efc451809f01ee) (w 0x2d620bcc06b053a 0x9dc60042bd800e 0x1aa458386d4866f 0x340408082f105d6)))) (q (q (q (w 0x1dfc42d81970eb2 0x3ac07188cd186a 0x12c406e83399972 0x1ac1a280f70a8a) (w 0x29bc08288188837 0x4cc26b83410b92 0x32e4078885d00e2 0x233461a877f14fe)) (q (w 0x416258854500d6 0x135c03a88551171 0x3c442e80710266 0x29fc25885451972) (w 0x23244668c350efe 0x2c5221ec06b020a 0x232421e8819062e 0x135c03a88b9020a))) (q (q (w 0x3c442e80710266 0x15142588cb914fe 0x1ac4668c350efe 0x15cc51b8596820b) (w 0x25ac16888b9039a 0x154c40c84f310b6 0x340408182f105d6 0x106c08281831a32)) (q (w 0x3dc0358345119a 0x106e1868d2a820b 0x12c42a280dd1975 0x184444f8872887b) (w 0x13ac2818805137e 0x1c542f5828b128e 0x2322291c3070f7e 0x3a43bf85231426)))))) (q (q (q (q (q (w 0x1a9454d822314c2 0x1d6408181011032 0x3ac3bf843d032e 0xd1424c80e301d2) (w 0xa7403587bf10b6 0x1dfa21ec10501ee 0x25dc5cc8a010a06 0x21cc04485c9068e)) (q (w 0xa2c53988b90966 0x29fc1d645238bd6 0x148c46489b50efe 0xd1424c88191536) (w 0x151414e806b0f7e 0xeb608280f70206 0x2241a384eb0955 0xe6c45c84b310e6))) (q (q (w 0x126440c8a9b0bd6 0xa74081806b0f7e 0x41621e810501ee 0x1dfc0cb89bd0eb1) (w 0xeb40c188c9136a 0xd140358499020a 0x20640a58a8a820b 0x40c03587bf0932)) (q (w 0x5e404f81051066 0x1ac14e8345011e 0x2502047c06b115e 0x8ac106409f863a) (w 0x17ac05d8366820b 0x1a41ea41798526 0xd1651b8a1e853b 0x23f21cdc46107fd)))) (q (q (q (w 0x3a43c043ad8c46 0x12ce28586fc887b 0x148e25b80f70ef5 0x14a6340844f0d05) (w 0x11c22aec4ff04dd 0x270460e447186e6 0xe5c1f246fd859a 0x1e9e2f588da8e2b)) (q (w 0x239a42ac07f1ab5 0x19d433985fd0bf6 0x23c3ef489f8646 0x2062473c06b1187) (w 0x1efc53a87df15aa 0xd6a4b8c4991532 0x2244c0835b83c2 0x21cc45c85ad0fbe))) (q (q (w 0x4524c0c8e712e2 0x313c56a80d500ea 0x1a640d387df0112 0x12c44c088a311fe) (w 0x45643988b90f7e 0x182c3d587a70c85 0xbec54547a7971e 0x23fe3df87df0932)) (q (w 0x23fc6c081a71145 0x45448588cd0fbe 0x85460541158f7e 0x1efc1b088190fbe) (w 0x16f44574215834e 0x8544c0c8c911ff 0x1a7210ac9711146 0x1dfc070813300e2))))) (q (q (q (q (w 0x135c54c8a010fbe 0x85434c814d1146 0x5361e384990962 0x242c46687a71301) (w 0x239c2d68115029a 0x4563fe88b90f7e 0x12ac20280070de5 0x18dc2d0414d8932)) (q (w 0x155c185818306d6 0x350c21d84331a2a 0x13ac27984ed0cce 0x23641cc8049029a) (w 0x85624c8519134a 0x16b4324848b0fa5 0xd8447c87c4880b 0x29c10a87d3034e))) (q (q (w 0x18de47387850b5a 0x183c60889b50809 0x18dc17e8aa31742 0x239c24c87cd0f0a) (w 0x60c3cc836a880b 0x10cc68a85570616 0x13b46a184310876 0xe64024814d09e6)) (q (w 0x126428c89a511b2 0x23e440646378cd2 0x239c2028bf68d3b 0x26d43b24405822a) (w 0x47410a869c8f33 0xa4c053836f034e 0xbf44e58706842b 0x85614982150606)))) (q (q (q (w 0x2ada31bc5ad0c6d 0x25546b9869d91f2 0x2262383c5ad0112 0x69c4b8c8a10b76) (w 0x23e440347078e0e 0x1e7443381a71ae6 0x85405386370e0e 0x239c2d68115080a)) (q (w 0x255448f82008c6f 0x1c1c0448cd48e0f 0x18dc18182fd1396 0x239c2d68405042a) (w 0x26d444d4215822a 0x52c202c1a70eee 0x1f5c47c881115aa 0x85624c82150f62))) (q (q (w 0x16b43c287a70fc1 0x185c5fc463797ee 0x2294546881a9387 0xdbc3d381a7023a) (w 0x2a0a50fc293168a 0x146c46c80f712d6 0x16ec4da877494c3 0x69c4b8849914c2)) (q (w 0x298655a82fb1b02 0x29be4658d871141 0x287e2d68a1f14c1 0x1e74530c08912a9) (w 0x21d430b85a294e7 0x247c4e582010112 0x287c18182fd1546 0x18de2d6863714e6))))))) (q (q (q (q (q (q (w 0x1f5c17d84051b01 0x85431b88bb0f62 0x85608a88e70932 0x2a0c46c44058f86) (w 0x287e27a8c3a8c6f 0x26141b78763129a 0x2acc20282150526 0x29d64738215022a)) (q (w 0x272c3f580890e0d 0x101453a830305fa 0x1fd410a88e70b5a 0x1e6444c4215842a) (w 0xdbc0d3811d11f2 0x16b424c8293130a 0x2ae208ec7f319aa 0x1eb466a85ad0f4e))) (q (q (w 0x16fc3ea88a7023a 0x31c41e0411d878e 0x183c3248c9d0886 0x272c1498b451546) (w 0xb3a202c2fd0606 0x29ba3ccc0bb020e 0x1e6440b88f9136a 0x247c6938c710e5a)) (q (w 0x10143dd877d0ff6 0xc0c24c84b11396 0x474453830505fa 0xf1c2e085bf0faa) (w 0x45447385ad042a 0x4545fb88e6823b 0x1a7210ac11d0d2e 0x12c40788cb9020e)))) (q (q (q (w 0x1cb40708a7e880b 0x228428c8199080a 0x10144da877c880b 0x5d2202c4991142) (w 0x53407b80fd14ca 0xa7c64d89a511b2 0x3f628c84990962 0x66407e835b156d)) (q (w 0x16ec44c8a010eea 0x335403a8089080a 0x2acc34c86970b5a 0x27dc60540758d2e) (w 0x1d455a40fd8962 0x1c1a03ac68d0d2e 0x29c03a41759396 0x239c10a811d022a))) (q (q (w 0x1d456088a680eb 0x47434b811511ce 0x1d41e38cd480eb 0x239c08a811d0d2e) (w 0x204c580889c80eb 0xdbc0f088c5034e 0x175414989830f4e 0x22a208ac7b50112)) (q (w 0x45408ec8bd0b76 0x1ac2d688b30fb2 0x45603a886d1182 0x1ac08a86970239) (w 0x5d208ac0751182 0xbf43ec811d8112 0x22cc43681150606 0x1d4460806b0b5a))))) (q (q (q (q (w 0x4542df88a8822b 0x1d603a88c100d6 0x186a08ac8c11185 0x287c3bf417584ba) (w 0x8564978293130a 0x23241adc5af115d 0x1d408a87df042a 0x23241ad8114842b)) (q (w 0x45603a82150d2e 0x1dd444c89b50fe5 0xa4c4c2836f034e 0x87a10ac8ad0932) (w 0x8543ea435b81d2 0x85434b88ac842b 0x45403585b50b62 0xc143ba421580ea))) (q (q (w 0x98c4fc8898880b 0x201a34ec0890e0e 0x219c0d388f915aa 0x2e8450087d50d3a) (w 0x235a461c06b0b5a 0x22438381db11f2 0x2a8c46188710fba 0x230e03585ad05fa)) (q (w 0x230c46bca730f09 0x16b410a858b080a 0x45403585b10b6a 0x361c43a48c380ea) (w 0x1f54500869d10ce 0x1ac2d885ad1742 0x76c28d86368d3b 0x1f740448a6f0e0e)))) (q (q (q (w 0xbf4551869d10e2 0x235c03585b50b5a 0x16b410a88c3080a 0x1d408a806b0b62) (w 0x45403585b10fe6 0x26d445042fd80ea 0x1a5c34c877d0ff6 0x45403585b505fa)) (q (w 0x1d424c8215060a 0x8562d988ae822b 0x45403a87df011e 0x16e403542fd9182) (w 0x1d603a811505fa 0x1c1a08ac2a30b4d 0x270a151c2cd065a 0xbf6551830311b6))) (q (q (w 0x1c82202c4e705cd 0x18de00d8011002e 0x1d8a34ec2931689 0x16c43eb4707833a) (w 0x248c2be89149187 0x2fdc03548d780d6 0x22b42da88a691b3 0x154c275816491cf)) (q (w 0x209c4da818b0ece 0xb34373852d05ca 0x72c01a8039007a 0x249c1458a110e82) (w 0x20ac0f088030402 0x16b43c884990b62 0x208404487e500d6 0x20043e388291062)))))) (q (q (q (q (q (w 0xd603a883311f2 0xd4373c5bb1051 0xd603a883300d6 0x20a2373c6e71061) (w 0x1ac01a891f8b7e 0x284201ac0751066 0x20044f58201142e 0x16b43c8808911f2)) (q (w 0x20c441080350f8e 0x1ac2d8882b0b76 0xae201ac0751066 0xd4414457d8afa) (w 0x2b2c400403580ea 0x1f943d5830b11ea 0x1f1c0448035106a 0x20cc035891f1042))) (q (q (w 0x16c4414403580ea 0x1ac01a88f59056 0x1ac37380751066 0x192a01ac0751066) (w 0x88203ac4810bd2 0x4fc27446e78bd6 0xc1c3098c5a923f 0x29142ae4927935e)) (q (w 0x270e0c18d74925f 0xc1c62d8617135d 0x28463548d8e9403 0x2f9a50bc2a11259) (w 0xb841844a1f8a52 0x8842f786668613 0xa7c1fa4a65935e 0x29d61388d8e94df)))) (q (q (q (w 0xf8a14cc5f70531 0x201423f83eb0b3a 0x1a0c29486810a66 0x3cc4f1459d8d16) (w 0x1c160cd870493c7 0x1332516c4cf1459 0x1a2c11e4a838a76 0x2a362de8cd0847b)) (q (w 0x1c223c1c6950f05 0xddc4ce47098d2a 0x2a5e1148b26933b 0x2922549c5b51525) (w 0x13544b64a498576 0x1e9e34887a692db 0x4723ccc0190f31 0x148461b411d8b8e))) (q (q (w 0x249e34489269533 0x350a579c00f1965 0x364c5664b1586ea 0x2fe2e980be959b) (w 0x5e21d4c3750751 0x175414c41798d2e 0x26ae0e889aa8533 0x254a40ac3751029)) (q (w 0xdcc20b497f92fe 0x105e5768b1686e7 0x329a2a1c4d50a85 0x68c5794b178b66) (w 0x20565a5881495e7 0xdca4bfc19912fd 0x11c4256437395da 0x70e68781c2964f))))) (q (q (q (q (w 0x3dc4b588511171 0x346418e885b0d4e 0x13cc68082eb05e2 0x2334296818d0aa6) (w 0x206401a87fd1146 0x26246c94b458fbe 0x3844b54b658932 0x2d9446485af1172)) (q (w 0x20645a28a2b10e6 0x14b446087df011e 0x233447c88af119a 0xd1c3088b8a81c3) (w 0x14fa1a3c68912fa 0x252c5c28221080a 0x1efc4938a85068e 0x22454583478d12))) (q (q (w 0x228c3fe84990962 0x101607087df1032 0x7845cd8bdf16c1 0x21cc2d988b912d6) (w 0x23c2d68689080a 0x1f7c40c80e11182 0x14fe507896a880b 0x101446485af1172)) (q (w 0x23043ef808f1032 0x1ff455788af1146 0x17454d4405806a 0x364c5658977078a) (w 0x8f434580890916 0x349c4a18cf880bb 0x25ac0f087ab103e 0x17443985b31172)))) (q (q (q (w 0x20642d687bf115e 0x72c01e859c80bb 0x200c10082311296 0x1efc2d788b903c2) (w 0x22426a88af0b5a 0x167602e88c91032 0x23242ce88ff10e5 0x3842028aaf00ba)) (q (w 0x12c43fe87df011e 0x18b202ec0351182 0x11cc00840e1845e 0x14e45f2440588fe) (w 0x200e53486748b3b 0x1ad42b3866505cd 0xb2411084030896 0x14ac0ff857b078a))) (q (q (w 0xf4006800b097a 0x122c6b0854312ee 0xb2604485c910b2 0x1d92295c0770259) (w 0x3a43f5454381d2 0x10f43ff457b8eda 0x1ad607487768ccb 0x2241a348598fea)) (q (w 0x1f7c01a84b10df6 0xd1e02e80e90efe 0x37425880f70671 0x233435388a31182) (w 0x1f7c01a83470673 0x1743fe88731146 0x65c4b788b8868f 0x283c4578cb90b5e)))))))) (q (q (q (q (q (w 0xd41a080dd0962 0x228c460808f0b5a 0x17404480e90efe 0xd437d88c90fbe) (w 0x1ff41a383390ffa 0x228c3ef803500ba 0x9c436b433990e6 0x14fc451434784ea)) (q (w 0x23c45785b31172 0x1bec19c88c10fbe 0x15b219cc7fd006a 0x207c2928d270c7a) (w 0x1efc591896b03c2 0x149634a85090336 0x16b429282151171 0x1bec0cd87b310e6))) (q (q (w 0x1dfc460808f006a 0x3743ef833901d2 0x1ecc439898100ba 0x1ff4074877f0336) (w 0x1f7c047805d01ba 0x1f5202ec3391182 0x16fc3ea408f9186 0x269219cc7cd042b)) (q (w 0x2c520fbc49903ee 0x1240a684f309da 0x7dc024c499096e 0x53624c8519134a) (w 0x1f4c38488eb0ee9 0x162c05388a9029a 0x1f0c10a87cd011e 0x7de02e803500d6)))) (q (q (q (w 0x3a4179857d1229 0x26942c68bba8a4b 0x14fe03584990a32 0x5322bec8d900b9) (w 0x16822c6c5191696 0x1a9e28785af9312 0x182c2d684990b5d 0x23c3448b9b0a1e)) (q (w 0x1f0a2d7c05d00d6 0x26945a58375029a 0x85424c87d30a32 0xd4035808f0b16) (w 0x14943b0414d80ba 0x1f343e1870903ee 0x1f840a68035042a 0x15f402e806b0b5e))) (q (q (w 0x7de053858c829b 0xc7429688030969 0x12210ac5ad0932 0x16fc60b84b50866) (w 0x231442f87ff13ee 0x1ac24c84b11162 0x1a9c5cd4049914a 0x12434485258c16)) (q (w 0x1ac2d680350932 0x1992024c05d0b16 0xdfc6b0457d8e12 0x2ae42be89150b1b) (w 0x149402e814d00d6 0x16b424c80490d2a 0x25b2024c05d00d6 0x22ea164c4d50592))))) (q (q (q (w 0x1fd2292c8b10b62 0x2c522bec7f30b62 0x12d46848cef0866 0x146c0c68c1715ce) (w 0x16fc2d888b31136 0x203a2d7c06b0932 0x3dc4bb8a9b11e2 0x146c60b84b708aa)) (q (w 0x12642d787ad1132 0x1494344814d0b5a 0x17401a806b0092 0x1a9e48e889a8ccb) (w 0x21ac46b870910b1 0x1ac2df85b11022 0x3dc54d46fb80ba 0x1a0c28784b71007))) (w 0x207e24589771296 0x16fc2d887b110d6 0x17403585ad0932 0x42cc689029a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,15089819494550180372486),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,792726454291046533),(26,5839167552),(36,1085494512245727317),(40,9408924951217691926690),(43,13825794191),(46,8053776469),(51,508963938873499696),(53,66527433515093),(55,1328598175166021636),(58,9445818460806594502832),(71,126455112474729),(77,549493036112338997),(78,544759511306622050728527675525),(79,572019281996005441),(83,67),(89,69824827367446),(91,140202833854654),(92,3837341644433029382212),(93,869299743725289634),(94,554003234286264358),(95,279807395833728110513388732462),(106,118757994422408),(107,88515048603703),(112,4169459613796068098093),(115,981897982156128310),(126,1143967637505220663),(130,32038895677780574146437148),(138,9372026980913873535142),(142,8523301091694270054569),(158,986374640124461203),(162,77380144848956864553558185),(165,9445602261084029599901),(166,11275001941),(169,418870503634346005),(171,102265387180181),(172,72846340934460285912645768),(174,508960090381090833),(175,123709890871416),(186,1080995317645164721),(188,72846525257770440561336482),(208,1067443828376248418),(212,1013416031312691345),(214,1153054010523484333),(215,4169432579004164341805),(216,127008023060627),(217,127008022913193),(218,544759510679549847462585999500),(225,19949194683203772953444356),(226,1315106069726666756),(228,94569275629700),(229,11544076420),(235,1324087980348203014),(236,1324114368627269638),(243,1044962120432017543),(244,8560329690579020873862),(245,454910297112125460),(246,1035923583082487942),(247,1035927981531652230),(249,118761685573767),(250,4685981958661636603942),(251,314467601165946973069643358261),(261,16108069005),(262,32038895677780574146494492),(266,8522967776936688525377),(269,3837377684775725842509),(271,90713400713236),(272,102266259734690),(282,5192891136251725916798209416757392),(286,140203907621071),(287,3914970567321262461352308795752528),(292,68010194893611054185111712),(295,257522661737749244834262409248),(297,30239925592079),(300,1035925232349929606),(304,1144045712428351662),(311,119860593524904),(321,869296994543485073),(331,441403896880578610),(332,279808000370424893023302664236),(333,9371648620262064889941),(334,653663775765798617456075390980),(337,8560158545545971155080),(340,1067415241476603984),(350,2150175606465360032561456377667590),(351,572008833883758630),(355,752167665607172197),(356,5192925804920867232205555616784546),(361,58830852104265),(362,1013420429359186055),(365,508942495712141344),(380,32038784983802034472189980),(381,9445881489758484709533),(382,1148544911526043810),(388,864796144500572316),(401,8523595835),(410,9445881489758954578080),(411,4169450606599229415441),(412,109962438058089),(418,172880724449102892452884916941992057323564),(419,15089945617330784911409),(421,1153061707239252167),(427,436895898468089885),(429,743140671451734045),(431,8486475169635620995239),(432,1085473625350619296),(440,80273342496835),(441,1010193228048634083570570797104),(444,508960090045882433),(445,887298196832829572),(446,896305396087570564),(449,31435797993689342836023328),(455,2150173129678587115110931150110740),(457,13691846853),(458,13423386756),(459,13691822212),(461,18777495613592522170709033767429226524),(465,2150158270771006118245676999884844),(468,262474421489161483201370275844),(469,12027664488512367419431),(470,34156176262752335741722694),(471,12027736550504854511622),(480,963883583378350214),(481,1035941177416278150),(482,1035945575865442438),(486,9445746394416463446176),(492,1153051261744439483),(495,72544146368541726703468748),(502,1567305453124837404),(503,77379554490087314904318097),(504,8892235973167320187044),(505,4501275802401721557015),(506,382841706011574301),(507,15053020595190753755202),(509,923326993851793540),(511,262472305979671133941301526556),(512,932334193106534532),(514,1013429776953188485),(515,986377388634980484),(516,105015239254048),(517,119860593524899),(523,279805884492008677734298812444),(525,14905446628856175190060),(526,8560262140434176327816),(529,83021651173426),(534,1085495069048692902),(542,9371648620261259255829),(543,8854932610720404930640),(567,2271892346101135253292025345753104),(568,262470492295739760873408970758),(584,8892344074404938121361),(586,572024230267854903),(601,995408780232728640),(604,436899746289295377),(606,118760477474949),(624,76775681952659249403863214),(657,453124441942654536740139360338),(658,1144040757646008425),(660,140754602811582),(661,7969714098256210960517),(671,38387859348754407780687937),(673,6715317451105015078933),(685,2251609936497483573855380341899308),(686,1013431426019328168),(698,572024230469156911),(701,900805693085909013),(702,126451958226996),(707,4464607518428148342854),(710,1085491218744680517),(718,77380661308242536359862432),(719,88255422209552704338296836),(724,8781695141207319584934),(727,69521499314177285512929345),(744,257522057164158973076612423712),(749,454899300049461268),(750,140202632290487),(754,1639371844329504812),(755,53332488675393),(760,131957301805228),(770,13503521126143398363182),(771,13503584177088541343790),(772,106113677393948),(781,1080995317645164718),(782,1144046262788145326),(783,1013428127551529110),(787,7969930299079227113605),(788,4021795576570601553969),(795,981897982156275784),(799,1035941177416278183),(816,72544293924463971663061140),(817,10884056434532395089986),(818,1085490663955030101),(822,1085491220020011168),(827,129757473153181),(846,1085495066498506915),(847,1751936540138848260),(848,436900846605959197),(849,1643872141999194156),(850,1787965337157812228),(851,1035951067718557792),(852,1823994134176776196),(853,1842008532686258180),(854,3984965149814021595204),(857,3350793),(858,8486204891529061244949),(861,3350811),(863,3252517),(864,1819509227992162308),(865,3350821),(867,3252519),(868,468430991934283783),(869,3350823),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(876,2271773491464582780496249394085892),(879,14794766178158820032578),(880,72846304040972138493558980),(881,3350845),(882,70126220825214540153864254),(883,1085497814807855266),(884,5192841610489720765259077930688660),(885,3837386693624248025165),(887,3252551),(888,3318087),(890,14942340130748496445506),(891,1076417492459233350),(892,14610298737421724516418),(893,596756620472035677511579508789),(894,77379738826909367880048808),(895,4686026999605779816518),(896,3394583752918373408805),(898,77077544409626636522332308),(899,869283248499752988),(900,132506252288157),(901,3318109),(903,80273342496875),(904,92368775725188),(905,80273342496868),(906,70125372302027993497272452),(912,900800198816596040),(915,80273342496852),(916,864771401797632064),(917,1143994578694602878),(918,1080944183911415920),(919,963850593599782998),(920,819735405523927094),(921,1035908187637710950),(923,7121298999746992775313),(924,657604719426961424),(929,972895729294057607),(930,54429382639636),(938,119989023840511190087385094),(942,633902075796053850299794063534),(948,110016382124033657992216644),(949,1008886589873487968),(957,55313890842610679671480414),(961,1085495068646285488),(963,127008023060630),(965,972870438983204997),(967,132504910045341),(969,77380107883386930619195540),(970,80273342496820),(972,106115154411667),(973,48362567474397204678516804),(975,1157565306464034999),(977,200118431785009),(979,9408924972660920164514),(981,140203907670206),(983,1085494518890438791),(985,1013420428419661972),(987,3837377668281373466660),(988,9408924968811891458255),(990,544992186539229222),(997,544996034964398118),(1005,106115154411670),(1012,2150098844208105591415719610859524),(1020,508966138500735047),(1025,1148518521837469719),(1026,119860593524856),(1034,15053115172981817532478),(1039,348491517758041817447719164171191568752722),(1047,1085473625350619293),(1052,47833118335026),(1054,88860217174266344408145926),(1056,468429892288651341),(1058,69824827285557),(1059,51682885427238),(1060,32989040254996),(1062,69823350931488),(1063,122602056712224),(1064,2576121063724932449364843182899244),(1065,292763116058705949),(1066,905311496569012357),(1068,631422266302691406040974155861),(1070,80273342496888),(1072,571992890360987677),(1079,572019281391763503),(1088,53332622876701),(1096,277331514832712041192136687620),(1103,21103786607845476247582132495257681956),(1109,69825297096763),(1114,4058752127208773836847),(1119,851280389426561052),(1123,4169432591651031146543),(1127,972888031169265799),(1128,35738154885149),(1129,463922444504809545),(1130,123705863077904),(1133,1148524020670759074),(1134,69825297276990),(1135,69823140833611887920095368),(1136,1148536666665377990),(1137,3837386676579804168214),(1138,633902377842969228683355857046),(1139,1080990362527146084),(1140,572024230469492798),(1141,69823350874141),(1142,67624126308374),(1143,572008833883758614),(1144,53332152950839),(1145,34088551882774),(1146,1035933475532513344),(1147,104465886945415),(1148,69824827531319),(1149,1144045712428294318),(1150,495453140528439366),(1152,2271904730338006202848682145497134),(1153,468430992672546863),(1154,77077323035185857238147232),(1155,4464621033075656753200),(1156,119303454769224),(1157,141295700869184),(1158,3837377677628765970468),(1159,1044962120432017577),(1160,1040450275608436886),(1161,572017632124526614),(1163,454899300049502253),(1164,103908144218140),(1165,572024229194113079),(1167,999920078253678749),(1168,869299742986715220),(1169,30240126828564),(1170,9445818439364976648352),(1171,9408924949018198687901),(1172,2292169807571370293487072987627524),(1173,1076465326986903709),(1174,262470492037476332793191841836),(1175,633893310345901795001750585504),(1176,9445818439365111021737),(1177,7933005284632488460420),(1178,12282150975),(1179,972883632921428104),(1180,995401077208121372),(1181,140200686051478),(1182,1008892638194090080),(1183,468429891147554852),(1184,572019281996005438),(1186,1153054010523623612),(1187,1153054009516851357),(1188,119305065381960),(1189,1148522920622260386),(1190,88517129011252),(1191,88517129175104),(1192,963858837386477632),(1193,88521222914112),(1194,127554691555464),(1195,140752253845613),(1196,69826370871355),(1197,69825297342526),(1198,1148544913673797839),(1199,9445746397715736690893),(1200,46733808001044),(1201,1008928926910218396),(1202,122060220735638),(1203,123709890871348),(1204,123705862881296),(1205,127005875314838),(1206,9445818456958035108000),(1208,1080987063992262752),(1209,999920078253432979),(1210,131400163115070),(1212,8523538487),(1213,10939973686),(1215,725165859253502016),(1216,131949449257033),(1217,8892235973167320187016),(1218,140750441808029),(1219,1040445326731427912),(1221,972888031169265809),(1222,35738154885168),(1223,571992890495352870),(1224,118756382793749),(1225,972865490979455109),(1226,45633759518740),(1227,3136216737647807332357),(1228,69823350833184),(1229,69825498456112),(1230,32039670540121858879045636),(1231,17282012711237326575327518455906025508),(1232,32989040255012),(1233,936835043887792261),(1235,468429893160902701),(1236,69825498578976),(1237,468430989786751023),(1238,34088551882790),(1239,103915527094429),(1240,69827176439873),(1241,571992890495377446),(1242,436895898602479645),(1243,69822679785510),(1244,900825484295184448),(1245,508960090381426720),(1246,508960090515308561),(1247,454914145604223049),(1248,1153027620096827559),(1249,105014165512252),(1250,414377898519330836),(1251,109956867596340),(1252,900819986737045558),(1253,1040433780048076967),(1254,105011884277870),(1255,119860593524820),(1256,140203706269759),(1257,1040441476293132342),(1258,554002134774620228),(1259,4169419070955336572998),(1260,864796144030826669),(1261,382843355278901268),(1262,572008834085085206),(1263,118210252169382),(1264,900799097895395409),(1265,8117414157133615865989),(1266,69825297104947),(1267,436895898602676292),(1268,436895897461628957),(1269,1040437078246555702),(1270,72845750530553640209686664),(1271,549710667369743584149977751590),(1272,6715317457704702353462),(1273,7895909078422113665109),(1274,30240126844950),(1275,139652338819167),(1276,77380144857960215047700649),(1277,62870636653085369849487502),(1278,53332153073696),(1279,4868332964281059952613237246247048),(1280,77380661335249289106178205),(1281,463926292795432998),(1282,968384432145957014),(1283,4868332964281059952614886513688712),(1284,35737819324454),(1285,414377899526103069),(1286,981897982155915292),(1288,2150098845719558045365482201071620),(1289,508960088569397265),(1290,69825498677280),(1291,2150158270771006118239079124811820),(1292,7933005268139679858836),(1293,69827176357953),(1294,9445818464106941358256),(1295,9445881515601101832366),(1296,495453140528291910),(1297,4058752127208035762198),(1298,77380661164111952100982929),(1299,572024230469492830),(1300,139650863194285),(1302,1040455223679312073),(1303,972895730301067411),(1304,869298643609600157),(1305,7379562367347023413268),(1306,69823350833181),(1307,314470321470415540720478142508),(1308,1035946675980918952),(1309,3837386689776091471910),(1310,9445746397715736690781),(1311,31435871780652443064893447),(1312,77378373722804218773110941),(1313,21103786620225480697436294949256937516),(1314,9445746394416463552672),(1315,3394583760616297144391),(1316,140200686051488),(1317,14429905059),(1318,77380144799408473029337248),(1319,77379554476576516559077533),(1320,972888031169323141),(1321,995348848862035985),(1322,127004733988935),(1323,12282282007),(1324,118757994446981),(1325,9445602264932722991264),(1326,972895729294246036),(1327,127006345191599),(1328,127556839088291),(1329,463924093772177430),(1330,77379369946068889254510749),(1331,140200686051494),(1333,1080990362929848404),(1334,463918595878494230),(1335,382841706145816605),(1336,4169432575156343152648),(1337,127554691555400),(1338,122105677222655503727239217),(1339,1013431976714764481),(1340,8302021240249378193558),(1341,1153027618216861757),(1342,1153027619761283232),(1343,761196308493156485),(1344,127005875159175),(1345,1148538315932745878),(1346,140754602614959),(1347,495453140528439334),(1348,1148541614534877334),(1350,508962288800735305),(1351,100615380787239),(1352,9445881505702947012790),(1353,4686017992406793510960),(1354,140202631618623),(1355,4132561606655657517102),(1356,69826572460049),(1357,1148518521837469846),(1358,544992186538844167),(1359,119989355976491107170304004),(1360,77380144799410672119685280),(1361,106115557081250),(1362,127006881923183),(1363,140754602934335),(1364,1080990362929848372),(1365,77380144848956864352297136),(1366,139650191073343),(1367,47833118335029),(1368,508942496181780497),(1369,131949516365876),(1370,1144046255204147305),(1371,1080963974248079414),(1372,1144024264971591785),(1373,109959283875945),(1374,900819989153259574),(1375,131949516365908),(1376,1080990362527146085),(1377,77380144799411771899838671),(1378,15053034108739421585474),(1379,900819985864597567),(1380,109959283810356),(1382,71637156752332337806934185),(1383,572019281996062790),(1384,8818052631170562662417),(1385,1148550411634270377),(1386,9445602261084029599904),(1387,7047444454062500708488),(1388,4169432588350818648072),(1389,118210788769887),(1390,382843355748802580),(1391,869298093987987519),(1392,69825498669118),(1393,123314603042287727034376258),(1394,4169459613798752714829),(1395,53332421550112),(1396,53332421115933),(1397,140754602025055),(1398,62129588469808),(1399,869296994543140880),(1400,490942942623146004),(1401,7121280977100065587333),(1402,86321663098964),(1403,53332421550148),(1404,572010485097603104),(1405,4685896383670438576148),(1406,123705863176220),(1407,69826371133502),(1408,69826371133495),(1409,141303418191936),(1410,1148536666665377993),(1411,4362461201),(1412,981897982156210240),(1413,69822679752751),(1414,122060287959063),(1415,62871559003799854209179781),(1416,140202632290494),(1417,508960089911697440),(1419,495452590638293065),(1420,571992890830938160),(1421,69827176046639),(1422,292764215905853460),(1423,69825296998447),(1424,33853944744784538091667500),(1426,1040453574210543817),(1427,2150158272886847717547753259286534),(1428,140203907727582),(1429,58830852235300),(1430,140203907596478),(1431,999868390804209716),(1432,30239858483222),(1433,468430992672219143),(1434,17614319690372888063741565640496234533),(1435,262473817100029646078455365636),(1436,3837386691975651647561),(1437,3837386691975785865248),(1438,9445602257236074447005),(1439,8560262138234951344264),(1440,77380661380308928101482672),(1441,486445941273698372),(1443,468429892825489444),(1444,87970997665813),(1445,8523702366),(1446,69825297129531),(1447,141304357847104),(1448,141295700803648),(1449,17614360195764928077432756408097587204),(1450,1071984270166909129),(1451,1148550411634532553),(1452,123314344747336099095494722),(1453,127005875314835),(1454,108312969494662),(1455,972895729294246024),(1457,13503584177088541343783),(1459,972895727079120967),(1461,454892702778163205),(1462,58830852235332),(1463,69826370846779),(1465,65894390187793823386845316),(1466,12064648055249806393410),(1468,9445818460806795624557),(1469,1148550411701772454),(1470,1148550411634417830),(1471,981902380337037398),(1472,1040453574143320214),(1473,972895730502393991),(1474,9445881505702342918306),(1475,21103644601263457654040081686669410348),(1476,50583642480708),(1478,9408924967160811716770),(1479,9408924972108614082722),(1480,34088820334614),(1481,12752183459),(1482,70126220906306276918108296),(1483,72846304000439192561197192),(1484,1085487370991116408),(1485,1153061708514517214),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1085473625552068770),(1490,122060220317767),(1491,1080983771162443888),(1492,1010193228122421060965725913120),(1493,8560262138234951237764),(1494,8560262142083443769477),(1495,8560262142083645120710),(1496,1080995317645164735),(1497,9445881515601102094542),(1498,1076452127142633573),(1499,8191327264457543311495),(1501,69826371108929),(1502,69826371133505),(1503,1144046262788169902),(1504,3837359659931050475552),(1505,3837386693622905561120),(1506,571992890495352854),(1507,140203706294494),(1508,7969754636150549676177),(1509,463906499438460975),(1510,463901001544548359),(1511,468430992672694351),(1513,53331683303456),(1514,77077913371525862804349097),(1515,1148538315999994054),(1516,391858252256043027),(1517,1148550411634417862),(1518,1076488417469587590),(1520,436900846606229533),(1521,553999385324347465),(1522,77379554490087314904653984),(1524,905315893877219460),(1525,65289373713512168053457040),(1526,3837377677628094857224),(1527,968384432145875092),(1528,69521536635570077278847113),(1529,756690505009897493),(1530,122060287959223),(1531,131952670613609),(1532,140203706032318),(1533,508960090515644448),(1534,118761685827767),(1535,8855513643798457016494),(1537,8486475169636828758150),(1538,508963389319012425),(1539,572019281996030017),(1542,118757994430599),(1543,62870636653085369849487496),(1544,106115557031964),(1545,572019281593180192),(1546,92369514045574),(1547,53332153073729),(1548,720662262109577349),(1549,869287097865052176),(1551,572019281391935567),(1552,33853944744784538091667493),(1553,3837377684775725768740),(1554,77380144848956865694474416),(1555,454914145604149268),(1556,508966138433806372),(1557,141294761148468),(1558,77380144799411771899830473),(1560,35737819283488),(1561,436895897662758932),(1563,62128917299217),(1564,53332622934045),(1565,53332488675357),(1566,508960090515644481),(1567,571992890495377430),(1568,77380661308244735987212496),(1569,77380144857966262831538351),(1570,1157525167309324342),(1571,123709756727450),(1572,65894427067766771864002708),(1573,4169459613796873543697),(1574,123709958054038),(1576,35737819324438),(1577,83017490423861),(1582,14429962423),(1583,53332488618001),(1584,118761685901462),(1585,1013429776953188487),(1586,1153061707239088283),(1587,72845344589573134576918664),(1589,122060287959175),(1590,53330676473904),(1591,508942496182009901),(1593,292763116192899092),(1594,999917328668999815),(1595,77380661380308926490812592),(1596,436884902144081949),(1597,8486502191785355886792),(1598,53330676531260),(1599,8560262142083443753129),(1600,47834460635158),(1601,140751247286460),(1603,2576128490155799620174094440783916),(1604,88859885128367218314625047),(1605,534850247008262334054359171206),(1606,1085497267333898397),(1608,140202162446508),(1609,1080990362527146057),(1611,53332622778385),(1612,1013431976379072695),(1616,69521536667095274670841990),(1617,118209782292615),(1618,1148541614467629239),(1620,35738289143837),(1621,2271892346101135253289826121170960),(1622,1148547662117085341),(1623,7969961814378463543431),(1627,9445746396616225054880),(1630,2150165702038314504837535380291612),(1631,114905475432480),(1632,122609573044256),(1633,140203706032311),(1634,8560262138234817019975),(1636,1044935730206638215),(1638,1144032512986611838),(1639,10470203527),(1642,131954818097257),(1645,85771571437601),(1646,1080973868241920017),(1647,589329280290751750447328526409),(1648,508963937866604583),(1649,631415918851757055983403843656),(1650,2292184663457042605729569818902594),(1651,508967238012370989),(1653,572017629976780822),(1654,4464566973385440542788),(1655,53332622811168),(1656,119860593524788),(1658,1080990362929848399),(1659,86321663099000),(1661,30830043577577798159613956),(1662,1035927977974374454),(1663,12876304794493026664514),(1664,69825498456124),(1665,262463237744553761983627837444),(1666,1248986025796747394734326425294449235749904430),(1669,792726454291169425),(1670,2150158272886700134584118252052486),(1673,32038674285319895036256262),(1675,4169459613798484222000),(1678,1008926177124515936),(1679,9445818464106941358281),(1680,262470492037476332790507159556),(1681,77378373754336014173970577),(1682,999917878961954963),(1683,1044931881915957381),(1684,9445746396616157954241),(1686,247607957346947703477347958790),(1687,140200685887542),(1688,4686022496006420889679),(1690,2150158270771006118244576951386156),(1691,13503521126143398363185),(1695,15089914069593136472110),(1696,17614238568164229386743457245607403566),(1698,1035947774888738918),(1699,752170963067977783),(1700,130857454854183),(1701,69823436013043914066395305),(1703,14429905062),(1708,77380661164111952772087968),(1710,59243416400319521383055493),(1711,4685936917166730846270),(1712,1085491218744901801),(1713,8560257638483816398993),(1714,77380661164111952570761376),(1715,7121168344774156394517),(1716,436895898468458528),(1720,32040297616812779986280454),(1723,468426593351049284),(1725,14905541226988472623148),(1726,38387564232378275183771710),(1727,69824827367479),(1728,1148524019194282144),(1729,6494028626001543626884),(1731,1148541612990996642),(1735,14905446628856040955950),(1737,1085491218744918185),(1739,468430992873914404),(1740,9445795936209307189405),(1742,77380144848953015792959657),(1746,631421661618267547455279857692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb42dc881f10d1 0x16b424c8859114e 0x1ac2928689029a 0x2abc407481f80ba) (w 0x1242be881f0df6 0x199402e803500d6 0x12410a806a8093 0x28f210ac05d006a)) (q (w 0xdfc25a84a90a1e 0x13546c98d610732 0x2af224cc4990916 0x1266035849911f2) (w 0x16bc453853f1131 0x17401a8049042a 0x1ec4164886a8a7f 0x12c42df85b10932))) (q (q (w 0x174334814d00d6 0xb2440744998d2a 0x1eb42dc88f910d2 0x14fc34a8499114e) (w 0x12c40248669042a 0x1260a6805d00d6 0x1ec210ac0eb1421 0x21aa164c7ad0b62)) (q (w 0x229a24cc5bf0b62 0x126624c88690b72 0x14fe0dc8b7b0f81 0x16b43d685bf14e5) (w 0x199656088e68b5f 0x1bee0f0894b0599 0x25c464084d51989 0x2ad44b581f701ee)))) (q (q (q (w 0x8c40e5803d0df6 0x7840ff82010b5e 0x19942c583c70b5a 0x1ac5598cd50112) (w 0x7dc5578ab683ef 0x1240a680351566 0x1fd201ac05d00d6 0x34b2024c7fb0b6a)) (q (w 0x30fa02ec20705d6 0x16d4435414d81ee 0xd444241f790e2 0x1bee01a87ce8b5f) (w 0x207e6bd886f0da9 0x176c15c81c10fd1 0x216619985288fd3 0x2292141c283018d))) (q (q (w 0xd4a42fc6950d12 0x35ec461c34f14ea 0x13fc28289ce91af 0x349c11d81ca91b3) (w 0x96c11048e783f6 0xa4c0bc864a84b7 0x23e613a8d7a82f3 0x243a47fc5090edd)) (q (w 0x363c3f4491586fa 0xd3c47c83548fd3 0xbbc17a86d491f3 0x2dac1c4893e923b) (w 0x8146c743898382 0x202246bc8d711f2 0xa8415948f9806a 0x12ec52a8912927f))))) (q (q (q (q (w 0xae411283549227 0x1034496494385e2 0xdd41bb84b492df 0x25de07b8a8e86eb) (w 0x1fb24bec927128d 0xc40614989806a 0x127c25b4031806e 0x1a7c35b80ee8187)) (q (w 0x40454f40ef814e 0x3dc05949a58d4a 0x283e13b873a8167 0x72508c96b0f85) (w 0x39a515c731163a 0x2ec1674a3d890a 0x37c07286a894ab 0x2cc4b587ce94d3))) (q (q (w 0x2022059c035110e 0xd444380b31afe 0x29a6534891c8167 0x1e8456a88451011) (w 0x208c3e78699006a 0x1fb444388790166 0x23ac3b740b3806a 0x1fb4059894f0336)) (q (w 0x2ce01a8879110e 0xf3447f8cb7139d 0x2a8a4a7c2e905e6 0x29ce1b6836f04be) (w 0x260a072c0e516d5 0x239c3214a758112 0x21aa4e5c5c51396 0x12ea545c75108ce)))) (q (q (q (w 0x84c19f4a8f8206 0x236c028433f841e 0xbcc3b240518606 0x83c4ec4ab59002) (w 0x2b2e2998b9a93b3 0x1c7a58ac47507d1 0x324c0fb471f8d8e 0x2c76130864683ef)) (q (w 0x2572591c1a706c1 0x195c536495d8a72 0x2a8a081c1031072 0x69c4b64285850a) (w 0x2d860d18360968b 0x30e25b2c4f70ab1 0x13bc1d14b698a1e 0x2141f143a388b6))) (q (q (w 0x2dde0c3878096e3 0x148e513864f0a45 0x155a5bdcbe3144d 0xe8e67785530746) (w 0x26925b2c46316c9 0x13f24d2ca9f01f6 0x13dc2a744fd99fe 0x2d2c4624a9f88c6)) (q (w 0x19bc12a86049697 0x1f1c34b87dc8c0b 0x6e453a879c9717 0x5440a788489747) (w 0x5461958674829f 0xdb45dcc2651545 0x20c0d180c906de 0x61c3b24bd18522)))))) (q (q (q (q (q (w 0x51634b814497bf 0x1ce25f3c26d06a9 0x540db81b91a16 0x20c2600c019001e) (w 0x175421f4c0997f6 0x12845ec443f8ba6 0x9403486b10012 0xe8436483cb07a6)) (q (w 0x37c4244025814e 0x186413489fe81bf 0x1b262e088748c33 0x2f6640b85c1100d) (w 0x302e41485bf1041 0x30763bb85b50ef9 0x2082364c6c91195 0x21d2617c82b0b72))) (q (q (w 0x1faa61ac8bb0b72 0x20aa61cc7f50b72 0x2f8a627c8310b6a 0x15a250dca1b0a5a) (w 0x23ac3b94be3834a 0x315e1798ca898ab 0x316623a84810021 0x2c6202ec2a100b9)) (q (w 0xba44264c5b84da 0x31c619682e698d3 0x16842d1805f0781 0xc44176834e80bf) (w 0xf0617988d08623 0x32063d685bf0f39 0x227a067c0cf01dd 0xbcc68040ef92b6)))) (q (q (q (w 0x19741908672913f 0x1b3417582b0990b 0x76467d86c50382 0x2f5444741d9922e) (w 0x231445988bd10da 0x1e1a362c7d91026 0x133c2624787821e 0x182c5e34bd58a6e)) (q (w 0x231429b88b3191f 0x22f4232843e9927 0xed42678d4a992b 0x115443f838510da) (w 0xdfc4598c93087e 0x21c46f4c9396da 0x11ac4368753076a 0x22f421f845508ca))) (q (q (w 0xdfc649889d15a6 0x223c46287d916da 0x1d4e45988a91026 0x23042dd85bf0d89) (w 0xb42362c7531152 0x43c2ea88a9058e 0x223c36288c11026 0x17644e68c5c8d8b)) (q (w 0x19d23a9c8130baa 0xb2c264830b0a1e 0x133c1d884c491bf 0x223c3a986c4939b) (w 0x175c2ea85868d8b 0x175e4ca84aa8b0f 0xb9e1b382e71741 0x296a3a9c1950aad))))) (q (q (q (q (w 0x1a2c5d9499584be 0xb8c0ad814094b7 0x55c01f42e381b2 0xdf410982410476) (w 0x31ac2f883d707ba 0x3641718667098a 0xfc10e8140807f 0x311c01fc4c901b2)) (q (w 0x66c2b3848b07fa 0x1fba06cc4ff0ad6 0x1dc40c1803510a6 0x224c13b80350336) (w 0x122c01a856b01b2 0x25420abc4ff0ace 0x13fc2b5854501b2 0x122c01f856a8483))) (q (q (w 0x55c120403f8ace 0xaa43334157806a 0x11542b5803f02b6 0x17d42da80350e96) (w 0x12343ab87510eb6 0x28b45d985670916 0x12340ab874b188e 0x159c1fe84030916)) (q (w 0xf0a01fc03509fe 0x2ad43f1415798d6 0x56e18e884d058a 0x56c41089b90795) (w 0x2af44fa8ac882b7 0x1ffc504881a8483 0x734120815b106a 0x199c31d86350b46)))) (q (q (q (w 0x3dc171810f0732 0x31ec5cd84c9098a 0x29dc22a8183188e 0x15ac0d284970336) (w 0xff427f84030ace 0xbcc56e415b807e 0xe143f7824181d2 0x209443287711116)) (q (w 0x15ac53b819b02b6 0xfe01f803509fe 0xfc01a80d91129 0x56e61f881881b3) (w 0x43c3fe8833119a 0x31ec5cd84c901ee 0x69406c8497112a 0x100c01a803f14ee))) (q (q (w 0x13fc2b3856b07fa 0x315c5538886807f 0x1dbc41187ed11d6 0x13fc2b58a770336) (w 0x2bc060403f807e 0xaa62d8887a81b3 0xfa171c5bf1115 0xf5e34c853109a2)) (q (w 0x17ac31dc3030ccd 0x1fb401a87ee954f 0x16be2d78894956b 0x1e945b6c0350e4d) (w 0x6400780151927 0x327637d87d09937 0x327e3d28ad50fa1 0xf5e0d383d70d32))))))) (q (q (q (q (q (q (w 0xd43d08ad50df5 0xf5e34c81a707ae 0x273264fc035193d 0xe145a149cd8a6a) (w 0x17d405e8670994f 0xcae19585749953 0x15d6267853517c9 0x1e925f2ca4504de)) (q (w 0x6c07a4cb19496 0x15d40978a591967 0x327426a81a7021e 0xf5c26a8a450a12) (w 0x1e8265ac1a70d32 0x3c07a4cb9806a 0x2243d98ad501aa 0x69c34c8509196a))) (q (q (w 0x2ff45bf4cb589aa 0x441be89cf006a 0x32d465b840b0036 0x1a6426a82d5148a) (w 0x273a16ac1a707ae 0x8d21ebcb7f006a 0x2c8c56a81a914fa 0x326a11ac1a70d32)) (q (w 0x8d611a89cf9496 0x21dc0d38699193d 0x273c34c8ad50df6 0x43c5f54a4b834e) (w 0x2b540d48a4b09a2 0xb5411a8509139e 0x4d20d4c699034e 0x131211ac0f50116)))) (q (q (q (w 0x14d416ac56f0886 0x43408482350022 0x13440d3869917d6 0x8d627f85090a0a) (w 0x292e27f850504dd 0xba41828bf31091 0x29f41e6826e94fb 0x15ac2988699196e)) (q (w 0x1f3c34c81a709a2 0x29f63e181a90f8a 0x11ec5254235846a 0x15bc29a826e9497) (w 0x141434c84d1034e 0x292c11a4ad589fe 0x8d653e8ad514fa 0x2821f7c53507dd))) (q (q (w 0x29cc56b8487005a 0x4d41818aa317a2 0xdbc1b68c01130a 0x1a6405882910106) (w 0x29e400d40a1834e 0x333c07a81190786 0x83c2688d831396 0x99c4c289950432)) (q (w 0x8d434c827d06da 0x13fc6594119834e 0x28408c84971a52 0x8d413e898509a2) (w 0x27241e741198d32 0xf3a10cc8071012 0x21243f687eb138e 0xe642d185ad0432))))) (q (q (q (q (w 0x35403184cb17e2 0x34a422a80f50212 0x6a406e81190a0a 0xba44c2899509a2) (w 0x9f41b6826706de 0x4660d382350d32 0x1cc410cc8f30f29 0x4bc60680f70212)) (q (w 0xc2c26881a90232 0x8d434c827d06da 0xb43c54119834e 0x1a6413e89950232) (w 0xb611a84d1034e 0xf3208cc531007d 0x1a6400780111546 0x1e2e0748848879f))) (q (q (w 0x1e343c4875f0f42 0xf3417483051546 0x69c34c84d10352 0x28340748afa8f1b) (w 0x15bc27585090a1e 0xa4c39384971a52 0x2a8c395836f0652 0x6c00b80e71b0e)) (q (w 0xf3c3c6840b19e2 0x1a6408c81a9005a 0x134411a80a1034e 0x14d40d382d4805b) (w 0xb634c84d1005a 0x9bc044827d03f1 0x134408c8a45132a 0x1a640d3802d0aea)))) (q (q (q (w 0x4645f2802c8143 0x39e0d3869909a2 0xa1c07a8acd0ced 0x2a8c1b780e70f66) (w 0x6c205837b16e6 0x4645228011002e 0x69c016857509a2 0x261407a40e78d32)) (q (w 0x69c34c87b304fa 0x39c10780a10392 0x15d408c80110036 0x69c34c802d148a) (w 0x108c265402d89a2 0x17ec33a40a189a2 0xeec2d040e78a3a 0x6fc2c141c98c2a))) (q (q (w 0x20846048826837f 0x2de29b80b6846b 0x9f639e80850fd5 0x131216acb3106a5) (w 0x2dc39543cf86fa 0x202a211c30b062e 0x1ac412457591f2 0x118c572478d9046)) (q (w 0x7960f282d08f67 0x12ea47ccaf50edd 0x1d324caca2315d6 0x1f448a49cb88d2) (w 0x2d6c0f081ff1992 0x288e01a8878922b 0x1e941da81b90b4d 0x14f429d8cf09497)))))) (q (q (q (q (q (w 0x1eec2fa873294e7 0x641088ba3023a 0xf1c10e8015001e 0x29e60dc85aa823b) (w 0x29f613682771801 0x5400780190e21 0x18c5f68726959b 0x6400a800f12aa)) (q (w 0x1c843898acd1902 0x6400785a70732 0x15ba4aac1b9002a 0xc543984ad589a2) (w 0x2bae18589df15cb 0x2e24aac9550f61 0x171438840b9882a 0x3c3934afb8e5a))) (q (q (w 0x2baa591c0150032 0x326c3948aeb8372 0x2cc600c8015001e 0x2bea3d6c9d70f59) (w 0x1c4c1c283cb08ca 0x16b400a800f0032 0x11543d687ba95f7 0x14242b585690d2a)) (q (w 0x102a3d6c3990336 0xc44585822712de 0x61451a88d1188e 0x149c3d6801d0282) (w 0x3c00c850f0a5e 0x1ed43cb821d002a 0x1c4a0a0c4d10776 0x11c07c879503b2)))) (q (q (q (w 0x279415f89dd04a2 0x2bec3d481410cea 0x19a419e89df0e62 0x1e5c10e82170372) (w 0x2c8c1cc87290f6a 0x255464d87b114f2 0x6400a800f0e42 0x14dc5e341419662)) (q (w 0x251c29d840a83b3 0xba439686891736 0x1ea40c68c7d17f6 0x54007801903b2) (w 0x1ea2188ca790776 0x740c281d90d42 0x5400780190622 0x1a1c648833a8623))) (q (q (w 0x143c10e82170422 0x2cc40a0872b0622 0x1ec43948c9b1646 0x6400a800f0e42) (w 0xc5c4ef87308283 0x143c5dd42118616 0x3dc18b8cea8623 0xc4464c84c70e62)) (q (w 0x54007801909a2 0xc4457f87a88623 0x17cc4aa8bdd0f82 0x3c00c87290282) (w 0x641084311802a 0xc440dc8015001e 0x5400787290f82 0x30f43d442118032))))) (q (q (q (q (w 0x102a188c50f0a6e 0x4642b7856b083e 0x1eb634584d1034a 0x1ea468b8a7d0f09) (w 0x312c39c83110f5a 0x84430586150f76 0x6400787210e52 0x50400a85f30b5a)) (q (w 0x6464987b112aa 0x1c420a0c015001e 0x3c00c82118b8e 0x2bac3974311802a) (w 0x1eb600a8019001e 0x541888a610e21 0x5043d8800f0032 0x2f3c1ce83ca8283))) (q (q (w 0x14ec29e840a8623 0x87410b833a92ab 0x251a4b7ccb91962 0xba4509872d0d12) (w 0x65c39c8849062a 0x5400787311456 0x2dc3d449e58032 0x162c16449e593ca)) (q (w 0x205457083449457 0x1f043d48317173a 0x1e5c4a386890d2a 0x24b21a2c40d0f6a) (w 0x193432d85950872 0xc5c47485f51282 0x1ce240ac7b50f2e 0xc540b18a13012e)))) (q (q (q (w 0x279405b87a9028e 0xd143dd88150e56 0x1d7c2858d8f0dae 0xba417982eb05e2) (w 0x10343da821d1092 0xa7c5158bcb07fa 0x6400a800f0e62 0x1aa40ea8a08843b)) (q (w 0xd163da87971b1e 0x7140ea8a9d0585 0x1e5c36886bf0d4a 0x25c06c46bf8f6a) (w 0x9dc39c81970106 0x2b341fc821704da 0x1ca414f83f50ebe 0x1e2465887311646))) (q (q (w 0x6400a800f1972 0x3ac1a287bb131a 0xa7c5e5821d01c6 0x32c4398896f1646) (w 0x50465c872f0f12 0x3c00c87290f7e 0x1b7413d40d9802a 0xd3c0ea86a50312)) (q (w 0x89435f830d135a 0x3ac1a289a10f2e 0xa7c5e5821d01c6 0x1ca4397814112de) (w 0x1e2465887311646 0x5400787bf1972 0x263406c86210032 0x87407180eb068a)))))))) (q (q (q (q (q (q (q (w 0x1cbc0a0896f1796 0x1cc414f8b230e52 0x3c3df8cb91962 0x3663c48019002a) (w 0x132454184d30785 0x8764aa80150816 0xb043c280f71791 0x1ce4268884901ba)) (q (w 0x60c0c681890f52 0x1ca43978315069e 0x32e46588731053e 0x1e2400c8015001e) (w 0x14c458682c084f7 0x1ca421184d10816 0x6400a800f0e62 0x131c07b88f2868b))) (q (q (w 0x66c1a285350492 0x1ca426884230a12 0x540078731053e 0x193c4d842498032) (w 0x24b438982c90dd6 0x162c3cb831715c2 0x1ea45e582eb05e2 0x2c8c179875f0492)) (q (w 0x32c4398829f0282 0x1cbc06c827b0f6a 0x6439487bf1972 0xb263c48015001e) (w 0x23ca1a2c0e30ea9 0x25543d6840b961a 0x1cc421882c90e56 0x32e439780d91962)))) (q (q (q (w 0x3c00c87290f12 0x17fc5804423802a 0x3dc10e87c10592 0x1cc42c5831511e6) (w 0xbcc3af82490f52 0x5043c48cb104f6 0x1ca465c872f01b2 0x1efc00a800f0032)) (q (w 0x156422f892c843b 0x1e5c5ac818d15ce 0x134c39087b50dae 0x2f2c10e84310846) (w 0xbc43af82490f52 0x36413d82f305d6 0x1e246588731053e 0x50465c872f1646))) (q (q (w 0x3c00c87290f7e 0x127425540d9802a 0x126c481892c8283 0x8763da87970ca6) (w 0x12ac5ac86e305ed 0xb5c115821d136a 0x1ed43cb8849056a 0x16e41e9421d853e)) (q (w 0x9ee515806a8493 0x18c0418a710e71 0xb2600a800f0032 0x224502836303f1) (w 0x6dc160878501ee 0xd8e14f80d90372 0x5ce2a781730ab1 0xd8c194868d0e55))))) (q (q (q (q (w 0x2c8c13d872f01b2 0x5400c800f10ba 0xca450f872a86c7 0x3c2c582170616) (w 0xd8e1b180150032 0x2fbc502819901e9 0xd8c160878501ee 0x9ec397829f01b2)) (q (w 0x64007885d1646 0x29d438840f5802a 0x3c06c81b901ea 0x7207ac0150032) (w 0x664424836381d2 0xa4c498836d05d2 0xca439586910f0a 0x3c59180d90616))) (q (q (w 0x2242211c0150032 0xf5420981bd0382 0x15cc1c28ca71846 0xa4c0fc871300c6) (w 0xb043c280f901fe 0x6e40db86210846 0x2c8c14f80d90f2e 0x217407a87210b72)) (q (w 0x104e00a8019001e 0x12ac346898506c5 0x26c32d84df0e56 0xe042388591133a) (w 0x18c1648249070e 0x6dc60081f908d2 0x1eec59187b50372 0x3fc07c89ad0826)))) (q (q (q (w 0x16e43c2829f0582 0x3c42e80f50e42 0x26e06c80150032 0x143c2f9868d0cfd) (w 0x2a6464b8d170e56 0x3c00c802d0f52 0xa4439c80d9002a 0x3643c2809b04da)) (q (w 0x16e4591827b0e5e 0x3c42e80f50e42 0x104c3dd80150032 0x1cac3468a1e8137) (w 0x104c04d830b0652 0x85c00a800f0032 0x2c0204dc58b01b2 0x3d606c8785023a))) (q (q (w 0x1cc208ec4430785 0x54007827b939e 0x26c13d42c98032 0x1e2400a800f0032) (w 0x1e7407a82c88137 0x28141ac81f881eb 0xb0407b87850112 0x3640dc81b70616)) (q (w 0x2e8c388427b853e 0x1a34397827b143e 0x162c10b878916da 0x3d43958d2f0f3a) (w 0x36400780150032 0x85e28f854e81eb 0xa4c3dd85f7120d 0x6e40db81f904da)))))) (q (q (q (q (q (w 0x217412480630e22 0x115c00a800f0032 0x36404d80f5073a 0x32e4016872e8137) (w 0x3c00c809b0f52 0x2b5204dc0d9002a 0x24b207ac6930a6e 0xd0406c42499aee)) (q (w 0x164c10e89ac84f7 0x16ac1fb8733000e 0x3c00c85f30876 0x1ed43cb81b9002a) (w 0x1b6c13c421d8732 0x321458582798d9a 0x178c05a8cad0f82 0x8743158d170bbe))) (q (q (w 0x2b643af80450f2a 0x275c27984f509da 0x9ec3c887b5070a 0x1c4c2a784eb17f6) (w 0x170400a800f0032 0x3c39384650592 0x2d63df80150032 0x348210ec32116dd)) (q (w 0x309c24e8a8d0042 0x2bdc3da8797137e 0x275c02280b51aee 0x1c4c1c285bd07aa) (w 0x1e8400a800f0032 0x26c1d7427b88ca 0x9ec27986f90dde 0x275c6bb83d5008a)))) (q (q (q (w 0xe1442e806b15ee 0x3c00c87130b7a 0x11943da8797002a 0x165205ac7a1016a) (w 0x292a13dc5970756 0x2db404d87b10422 0x6400780b50f3a 0x11644ce40b5802a)) (q (w 0x2d401687a88423 0x640078cb90e5e 0x255c2c040b5802a 0xb26257865309d6) (w 0x86205ac0b501b1 0x3264263873101ee 0x86626880b506fa 0x3dc08789dd0e61))) (q (q (w 0x134410c84cb0a1e 0xf3a10cc0b506fa 0x1cac1acc53709a2 0x347210cc0b50432) (w 0x10042038219031a 0x1caa10cc0b507f6 0x34721b1c219063a 0xc2c1b1818d016e)) (q (w 0xfec20084070432 0x2d41ac4219816a 0x1cc45c8892c86c7 0x43c5898ae70a3e) (w 0x2fec28784cd01ee 0x2d41be83710e1e 0x8641a9827104ea 0xfec20083631a3a))))) (q (q (q (q (w 0xf8a1d5c0b5080e 0x21c26984c51982 0xdf41bd83ab0c6e 0x8643888a130e72) (w 0xfec20083631a3a 0xeae39380b5080e 0x134c209cbfb0e41 0x43c26684cb0a1e)) (q (w 0x2ea2211c0b506fa 0x108c572459195ce 0x10041b18d1d0432 0xeac05a840707f6) (w 0x134c2098d1c86c7 0x10041fd821909a2 0x1caa10cc0b5080e 0x43c398836313ba))) (q (q (w 0x2d41be84cb01ee 0xeae28782198432 0xf3c26885211a39 0x8641fd8401080e) (w 0x2d41b1872b0756 0x100426885408433 0xd8e33480b5080e 0xeae08783290e61)) (q (w 0xeac05a837d0995 0xdf41d584cd06c6 0x1bbc13d4363816a 0xf3e2a084cc8757) (w 0x1cc2050c29f0141 0x2c241be80a10352 0xfec20384010432 0xf3a050c795016a)))) (q (q (q (w 0x1004334837d021e 0x1cca1e7c0b5080e 0x143c4a08675154a 0xb040e680f7099a) (w 0xf3c398829f135a 0x2d41be87950142 0x134c5b840a186c6 0x119423586370e72)) (q (w 0xdf41bd840708aa 0xd8e05a83fb0802 0x283434682fb0e21 0x864584854f09ea) (w 0x14dc68e83630a1e 0xfec20080a10e56 0xd8e39380b5080e 0x2ecc6c085cf03d1))) (q (q (w 0x134c087811f0d1a 0x100410c8b090c42 0x131426683fb080e 0x1cac05a837d06c6) (w 0x2db45bf40a18142 0xfec20084070142 0x143c5d940a1816a 0xd8e0d3890483d3)) (q (w 0x299a1e7c68b007d 0x71202dc93b00b6 0xa8415882b301d6 0x42c39741c585d6) (w 0xe1443b4413820e 0x15cc481824e8847 0x2e9c00880a0849f 0x11fc631801b0b57))))))) (q (q (q (q (q (q (w 0x1afe48684a888ff 0x83c118823b0eb9 0x32c22480c08db7 0x113422784c68dbb) (w 0x1876134861c889f 0x23ca390c1870ab1 0x27dc2a947338616 0xe6e22c839a8eab)) (q (w 0x1b823aec5310991 0x1a3c5a046e1876a 0x1e5e2f68aaa8ebf 0x423d6c1090995) (w 0x33c23dacb730762 0x138e2718445083e 0x1f06243847b19e1 0x2761fe85070139))) (q (q (w 0x2ba40ac0f30259 0x4243ca426984d2 0x196c5134891821a 0x1bb437786d3173e) (w 0xeae1d586d09207 0x29344b38aa119e1 0x121467849058232 0x14c43e0490788f2)) (q (w 0x33c23e0c56b0ae2 0x1f0428083ef0a0e 0xe6447e43ef833e 0x2a4c1128c288a03) (w 0x2b3c3fa45078bc6 0xd9a3e0c399076a 0x2cf20bac68102ea 0x1d8a19ac199066a)))) (q (q (q (w 0x240c13d490d830e 0x25565e785509207 0x132a4abc1891331 0x55c5eb496f9122) (w 0x9a6229826882af 0x26363f585c10ff5 0x13443f7806b0fd9 0x9dc0c789989363)) (q (w 0x1ffc3b187fb0e7a 0x1424482847b0fca 0x15842b2802d178e 0x111c55a84e30ac6) (w 0x1596290854e8ac7 0x158c3f884eb08aa 0x1f940c68558939f 0x273c3ff867f0d1a))) (q (q (w 0x158c3f884eb08aa 0x1c82271c4e3088e 0x140c3b184eb08aa 0x259c3f8841f19e2) (w 0x6442ac44e389c6 0x273e2698bf48ac7 0x12ba4f2c6911735 0x292e06e8a2b8702)) (q (w 0x2382530c18d0fc9 0x17d46be44438886 0x179430186a291c3 0x17f405f46a39642) (w 0x161411686a301ce 0xe2c3f64a798b02 0x1f042698d4a94fb 0x18c422a87ed138e))))) (q (q (q (q (w 0x29f449682250f86 0x2aa405f858106fe 0x188407785fd0bf6 0x19d464287f70fce) (w 0xca4339865b0c9a 0x172463f4a7d956a 0x2a4e3fd84550f86 0xf8c44883b71915)) (q (w 0x1cf413e89e3091e 0x6340c587631232 0x155c27584f50306 0x1e242698a930a9e) (w 0x1f92549c7fb156a 0x8944fc8b190526 0x1fd451b87c3134e 0x1fc461584cf0dc2))) (q (q (w 0x1f9c4e383851526 0x19cc32d864d190a 0x2ad419486750be6 0x1b861bf8a7d0ff6) (w 0x19044d3c5c90f85 0x1fc461585df0916 0xe143708a930b06 0x19341bf87ed138e)) (q (w 0xca433a85f30ce6 0x1a8a370ca7d0ff6 0x1b842c08585045a 0x19d464287f70fce) (w 0xca4339865b0c9a 0x86c3f646a394fa 0x19cc32688dd0d46 0x2ccc5e646a38652)))) (q (q (q (w 0x347c5398b9a8dc3 0x2acc2d686890c16 0x26a24fcc7fd156a 0x1154247873d0316) (w 0x364c04483e90fe2 0x1f0c55985ad09a6 0x27e43ff8ab5076a 0x4622bec7fd0afa)) (q (w 0x2ad43f88c2b099e 0x29f629087f093f3 0x131a549c5f304f5 0xe642ca4aa58f6a) (w 0x2b3632984c51567 0x2ad2039c07307c5 0x133c53e4ad5898a 0x1f042878ab515aa))) (q (q (w 0x29f65dd87f3156a 0x1f0a56ac04b1a25 0x2b960e685a50b8e 0x2aa41da85f3057e) (w 0x1f8c18b8ab514fa 0x2e045544aeb8c42 0x143c3108ab514fa 0x2b941624aeb95d6)) (q (w 0x1f8c18b8aeb01ee 0x29f455483b50be6 0x2844572cab50c42 0x43c3108a7d1552) (w 0xfba508cab515ca 0x1fc43b1873d0d16 0x2ad40c681850312 0x29f65ae83e687df)))))) (q (q (q (q (q (w 0x9b43e185c703fa 0xb140e683ef06a6 0x4343f1807f062a 0x134c08781b11122) (w 0x28443ff8ab5076a 0xa9c6814ae581ee 0xb1416081d5054a 0xfbc1a9827504e2)) (q (w 0x22443f1801f062a 0x1fdc3f384d3021e 0x3dc50887ff156a 0x296a153cae50fea) (w 0x259455a42c58a6e 0x9f46454a5b854e 0x1a8423587630e7a 0x143c26583b70aae))) (q (q (w 0x1fb41e3878914b6 0x296e55a84d3054e 0x134c52d8a890fe1 0xa9c50887ff156a) (w 0xa9c26983ee854f 0xa9e55a8a110ffe 0x2ad21f7c5210ffd 0xa9c3f28a11805a)) (q (w 0x1fcc2be86a294b7 0x33c458287ff0a42 0x2b9655a8a5b0fe2 0xf8c35087070061) (w 0x26f439e807b0fda 0x1314050844508a2 0x1f8c5c18a2f0a42 0x1fc415387e515ca)))) (q (q (q (w 0x1ffc3c487b514b6 0xc655a8cf1160a 0xe5c4d184510989 0x9f43b1847707c6) (w 0xc40c581870e7a 0x2ad43c48cf10f6a 0xc652d87f1078e 0x246428189e312dd)) (q (w 0x62c0c3873d0ec6 0x296c3f882a70306 0x3cc4b7407b956a 0x246428181990f26) (w 0x9f63f28ab50ec6 0x1ffa1f7cbd707dd 0xed43e087079766 0x1fcc55a850f07de))) (q (q (w 0x100c52d87f10c42 0x1ffc5398bb287df 0x25be31083b50f82 0x25bc13e807b0d41) (w 0xa9c3f98ab507de 0x188401887ed0806 0x154a018ca5b0fe2 0x13ac03dc50b121a)) (q (w 0x143c18185ef0cce 0x17cc3408bb311b6 0x1fd43e088fd0ffe 0x15f43c48399076a) (w 0xa9c3f286210fe6 0x296c3f88ab507f2 0x143c290870684fb 0xf8c04485cc87df))))) (q (q (q (q (w 0x320c333842107c2 0x22043b189190a16 0xfe4153862107de 0x1fc401887ed04fa) (w 0x348c39e43e194b6 0x18ac316846b04da 0x17bc46d8bf90be6 0x1d8c28586670bbe)) (q (w 0x143c2a0888105fa 0x15f43c483e1098a 0xff41fc82a70fca 0x296c3f88ab50fda) (w 0x1f8a018c03104fa 0x1f0413ec6a317fa 0x14843f9857d156a 0x1f94018868d0ffe))) (q (q (w 0x134c52d87f1054e 0x259c2b34031956a 0x1fc4615848b099e 0xa9e01887fb156a) (w 0x1d8c1f0c6a10fd9 0x29409c817a87df 0x16640eb8c890006 0x1ae436383ef0292)) (q (w 0x33bc30086df0df2 0x23f459d86a30646 0x15140c5854109b2 0xe642be87f70fce) (w 0xed43fa85730762 0x2ad4287873d0fe6 0x31a43f240a58cd2 0x17a4508817b8cce)))) (q (q (q (w 0x259c2b887b50306 0x1fc461589f90916 0xc43fd8789014a 0x29655a84bf0762) (w 0x15f42e486f71a3d 0xed43fa83990fe6 0x1f0c01887fb156a 0xc43fd87ff0d12)) (q (w 0x2ad405287ff14e6 0x28dc68285d0814b 0xc8c677855715c2 0x2ca43ff8521063a) (w 0x2cec2cc85f304a2 0xf1c3fb87e711fa 0xe6401887fb0afa 0x1fcc1da87f50ae6))) (q (q (w 0xec405282a70316 0x9aa1f7c73d156a 0x17cc0e687e30176 0x148447e85990d46) (w 0x2e841108b8d0ffe 0x13a4333813f0bd6 0x24643c787b50a06 0xe642be87890292)) (q (w 0x1fcc1da87f50ae6 0x29415383b7015a 0x1f9434b8ab50762 0x2b601887fb07de) (w 0x2ca43ff852107c1 0x1fcc2be88fd0be6 0x1fd41cc80310ff6 0x294153818b076a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c39e8ab50762 0x17240a240a5815a 0x6840fe40ad8f86 0x172414a80870c8a) (w 0x16642f981cd0f86 0x15cc1cc857d11fa 0x1fcc55a83b50fea 0xc43fd80a5091e)) (q (w 0x2844282817a814b 0x30ac48281830bd2 0x1fc426780310ff6 0x269c5d74145956a) (w 0x1fec24580a5028a 0x2ad43f884cf0062 0x8f429b82a6828b 0x2ad43f881450ffe))) (q (q (w 0x13120a2c0310ff6 0x5ee55a80a509a6 0x140c333891f0dcd 0x1e244d7894719e2) (w 0xc405687fa8343 0x13ac6cc8762815b 0x347c12e85530d42 0x120434487890c96)) (q (w 0x1fb401887fb0bd2 0x1f940c689a7028a 0x29cc24085e9015a 0x2ad43ff817b0a1e) (w 0xc60a280310ff6 0x19ca056c8410ac9 0x9f455a417b93aa 0xc42be80a50fe6)))) (q (q (q (w 0xc42908ab509a6 0x14f45944031828a 0x1bac61040a58c22 0x21420a2cc23194e) (w 0xe044f3425d969a 0x1f9418d86d684d7 0x19d43378c8d0cba 0x13ac27a843b0ec6)) (q (w 0x115c38d854f0796 0x1f9c59085e50a3a 0xc43f586210fee 0x1140e1427d8bbe) (w 0x12bc1ea83cb004e 0x86c2798841093a 0x308c2c0822d04fa 0x1fac2df8af70fce))) (q (q (w 0x19ca0e1c7fd0062 0xf2c2a3827d8c0a 0x1c740768003075e 0x1be436986b70dde) (w 0x10ec1e540038d9e 0x3b628e84570cde 0x401083af07a1 0x3b437c80030dde)) (q (w 0x9ac4df81eb09ea 0x70c32686530ae6 0x1fdc3f389c715ee 0x16fc3108ab50962) (w 0x1ff401887eb0fe6 0x31a433340018fda 0x1f9467881830bd2 0xb44b38119120a))))) (q (q (q (q (w 0x43f88c2b1362 0x1fcc01887eb0b7e 0x631087fd156a 0x14dc1e789070acd) (w 0x1ff455a89b112ce 0xc5463e40038d12 0x1ab2135c7e30387 0x156422f84571642)) (q (w 0x199c02887e50326 0x319411082230bd6 0x16fc3f384d909d2 0x1e2401887eb0c42) (w 0x1ff43448b290c26 0x2bdc31442a789ea 0x156422b86ad06a2 0xba402887e50326))) (q (q (w 0xa9c67885e90cce 0xc2c0d0876309ea 0x1f9c5948b2d0c26 0x1fac34485bf0f12) (w 0x2f82153c7fd0062 0x1e2402887e50a1e 0x1d8c493826a86a3 0xba402887e506a2)) (q (w 0xa9c53985e90cce 0x2ad43c487ed138e 0x1ffc00187f10d12 0xc43f585bf0002) (w 0x29ca135c7fd0fe6 0x1ffc55a850f00f6 0x47c262407b89d6 0x359428082a7899a)))) (q (q (q (w 0x1e243f280510f86 0x17cc01887eb0b7e 0x2e6c3fa8ab51652 0xd463fe87ff0d12) (w 0x1ab435f8af71841 0x154c2ac843508be 0x1d8c1a8819307c3 0x1ec59486130342)) (q (w 0x9ac27587ed138e 0x1ffc34480030fe2 0x1fac2df87e70002 0x18843fe87f30062) (w 0xf5402283ae8003 0x115c2a740038796 0x138c2b5407b8a3a 0xefc26541a18ade))) (q (q (w 0xd4608882d084d7 0xfbe2878521165d 0x162221ac0310fd5 0x89c1a9448f8456) (w 0x1406518836489c7 0x2ba2a0c45717a5 0x3cc04e426584ca 0x29f204ec19b001a)) (q (w 0x15f626981b1076a 0x166608581070e4d 0x8ce170823304b5 0x194c644425b83f2) (w 0x1cb2170c4bb096a 0xefc0f345d18142 0x181605a87ba83cf 0x1d32308c10b1501)))))) (q (q (q (q (q (w 0x1ac3e746458312 0x1ff403587ee8d6f 0xe1435646b98fda 0x1b7e4bc88868d9f) (w 0x1e122f7c5ef0c75 0x26c3d8853f0b8a 0x2d605a87bb0cd2 0x6e40db83f10f09)) (q (w 0x2d605a88da836f 0x6e63de8b6311f9 0x328c4b583c30995 0x1fcc05f817a87e3) (w 0x17f42fd865b138e 0x2d3418e86750ce6 0x5ee3f687e70a1e 0x181229fc68d10b1))) (q (q (w 0x43c209463b8d3a 0xf3e29983ce8827 0x278a34ec21315e5 0x1a6c5a246e7832e) (w 0x3d60d380f48dd7 0x2fb2377c50b14c9 0x42c65746f78b7e 0x1afe1c286be8e0f)) (q (w 0x26920bcc69702f1 0x104465e437586ea 0xb5618982d48823 0x3ba396c4d3025d) (w 0x13541f440ef9656 0x122c3af47bb8112 0x21463478aca8f83 0x2166185818906a5)))) (q (q (q (w 0x243605a80d91295 0x1dda3afcb8f0ebd 0x1cc248cc76d0b72 0x13124a5c37d17fa) (w 0xd443d496f8a6e 0x35a24d2c88b1347 0xd441249a788be 0xb5c16049b19046)) (q (w 0x1a2c2b542d785b2 0x121c6a242d98a6e 0x275601a887c937b 0x131c08e80530265) (w 0x3dc47987f480a7 0xc745fa881100a6 0x15a434c848d1056 0xb6445d8531149e))) (q (q (w 0x67c01a888d0a12 0x47623d89bc80a7 0x33d41ff89bf114d 0x19cc33a88dd0cb6) (w 0xc7420688b31096 0x11b431849bd90d6 0x24b405f870304ea 0x196c2fe8cf50da6)) (q (w 0x212c5a686730cea 0x22dc05885451166 0x19941e388bb063a 0x20ac45c89bd114e) (w 0x14d46a2840d0d32 0x4742b485710a1e 0x124416c88bb00a6 0x67c28481490a8a))))) (q (q (q (q (w 0x22342688035111a 0x14d42b44053806a 0x14c43e40b188f6 0x4764ea888c80a7) (w 0x21321e6c19b0799 0xba4182882b0312 0x1d4429b88bb079a 0x15aa1e6c11d00a6)) (q (w 0xf3628483cd0336 0xf346a2819b196d 0xf3608e85090232 0x9dc34589571175) (w 0x1a644158695116e 0x14e0298751079a 0x14e02984d10239 0xf36235818b13f9))) (q (q (w 0x11b612682550b35 0xa7c1608a7b0565 0x1246221856e88f7 0x248a381c07f1029) (w 0x2d0240ac9a114d2 0x25dc25d484b8d22 0xe8428c8d5f1476 0xb5c11382f892ef)) (q (w 0x6341a982d5069e 0x127423842d5862a 0xbe625784ab0936 0x233e08684d3119d) (w 0x2a22477c32911dd 0xeaa4dec4d10212 0x16c45a143ab92b2 0xd840c1875493c7)))) (q (q (q (w 0x7ac20c899c8eab 0xa8a4f3c385095e 0x11ac62f42a383c2 0x262e0d1898a93f3) (w 0x3264652817b0ffd 0x24b24fecab50062 0x63450a4a318a3e 0xeec29a8c989477)) (q (w 0x1f0c0d98ab4949f 0x296e0c685568367 0x43c6264a658a1e 0x29ee29a800094e7) (w 0x115c2ab4a7d94e6 0x3404113825c9503 0x212ec31d1336 0x2a263ff8001814a))) (q (q (w 0x269c57387e704ba 0x1fd401887eb031a 0x97653e87f10366 0x1fc412e85211511) (w 0xb1212ecab514fa 0x1fec0ec89fd089a 0x1f9e3fe81b30092 0x11944e3c9c70795)) (q (w 0x6cc02487f10ff6 0x2e943fe80310fd6 0x1fec2328a65021e 0x12435c87e70fe2) (w 0xc43f5825d0366 0x32643f847e78ffa 0x250460383990a1e 0xc740d987f511c2))))))) (q (q (q (q (q (q (w 0x12435c87e70ffe 0x1ff40d9825d0ff6 0x14ae079852a84bb 0x166a12ec25d0fd9) (w 0x11b41a982450496 0xc464b87ea88db 0x1ae612e82bb07de 0x29243fd877b0ffd)) (q (w 0x1fd43c48b61021e 0xc461c825d0fca 0x1cf41f781b30ffa 0x26243f782bb0d72) (w 0xfbc2a941b384ba 0x6cc0c1825d0576 0x1cf40ce876309ea 0x9743f287ed0366))) (q (q (w 0x6a43f2419d8d72 0x6760ce87f104ba 0x1a8a0d9cac90ff9 0x1fcc0ce87e30a42) (w 0x6ce01887f10366 0x64c480010fdd 0x298212ec1b30ffe 0x1fec5fd81831b02)) (q (w 0x1ffc3e1878904ba 0x1fc401887eb0366 0x1e240cc8d8087df 0x1a8e0d987ff0f86) (w 0x1ae65588a951895 0xdca3f3cba513ad 0x1a413686b300ce 0xf2c1e989ff070e)))) (q (q (q (w 0x11941cc83bd00b2 0x3e459340598082 0xb5407f847080cf 0xf2c3ca80cd0a3e) (w 0x2244266839900b2 0x1d8c1f7850f0fee 0x1ff44c6819d0fc6 0x13b43fd87eb08ca)) (q (w 0x26243f787ed0fe2 0x1663e1873d0106 0x9fc56b86190d0d 0x1643738091135e) (w 0x13ac35c873d0106 0x1fac4c684650ab2 0x6cc3ff87c30f12 0x1a8c3f283ef0a1e))) (q (q (w 0x1fec3fe87f10ec6 0xc5450940598062 0x1640cb873d019b 0x1f940ce87e30ff6) (w 0x9743f887630d46 0x1564232843480b3 0x16427a825d0ff6 0x1fc202cc7ed0fe2)) (q (w 0x60c6c0805914c2 0x1f0c0d987ff00b2 0x177c36740598f12 0x16434a86470fe6) (w 0x33aa0d9c0310fd6 0x6cc2f9844f01ee 0x241c2b384eb12ce 0x26641368695007e))))) (q (q (q (q (w 0x6743f1831700b2 0xc4564403f8fda 0x29ec01f41b38ffa 0x43ff84d10366) (w 0x2ad402c81830fca 0x1a5426889048003 0x401fc059156a 0x1642688ab48003)) (q (w 0xd044a6803e84bb 0x602c85450002 0xc5401fc1891561 0x2eca16ac73d04ff) (w 0x284402c43738806 0x6840d282d4870f 0x1f8c1c387e504ba 0x1a2c29b87fb033a))) (q (q (w 0x1ffc02c8ab50002 0x1f940bd84c48343 0x1fec02c825d005a 0xc44c681a1156a) (w 0x9e216ac0010ffa 0x8a6315862f0452 0x115423488d50ad1 0x97416a83bb12ce)) (q (w 0x68401687e502f6 0xc43f580010ff6 0x271c02c81b3156a 0x6cc01887eb0fda) (w 0x19c2018c2d50732 0x1f8c2ca864d0652 0x1fd416a8399033a 0xc402481a11552)))) (q (q (q (w 0x321a000c7fd0002 0x237433782f5086e 0x193c24d840f1092 0x153c07489b5095e) (w 0x89c2ad403189ea 0x2b841918cef0aae 0xd4c4268bbd163e 0x1f42024c31d031a)) (q (w 0x16741eb40599b02 0x67626a817b879e 0x6741fc850519c5 0x21da0cec889078e) (w 0xc14424877101d2 0x6860d4880b05d2 0x6860d089250fa1 0x1d7a0d9c4390b29))) (q (q (w 0x2dfa12ec48b0b86 0x2dfa13cc4ff0a0a 0xb7a16ac5330a72 0xa9632e82a50642) (w 0x321a16fc69512bd 0x1742190c8dd183e 0x1bfc513438784d6 0x9ae086826a877b)) (q (w 0xdca1f7c0351125 0x97c0f743738a76 0x192c270864284bf 0x10de01a8862886b) (w 0x18040e889ab04ad 0x95a227c32704a6 0x18040e882579616 0x220a270c32704a6)))))) (q (q (q (q (q (w 0xed45ea4539806a 0xb5c12681048ab7 0x1f7216bc2c30582 0xd1449145959432) (w 0xed403985d08b3b 0x1f72039c4d30362 0xc1428581611892 0x374074877d0332)) (q (w 0x22aa30cc3fd09a6 0x1a8e27081050a42 0x232c359cd810fb9 0x22f430283410d46) (w 0x22da35cc1990292 0x3dc35c86ff9222 0x22f41a0814905ae 0x1ae629c889309a6))) (q (q (w 0x134c1da8b690989 0x9345a9473d89ea 0x93614f88f30586 0x93407b8b690991) (w 0x1274015873d116e 0x13d417789b5095e 0x212411586b90efa 0x215c45e86191246)) (q (w 0x14e444984d3053e 0x1ae65a783728c33 0x232c018850f0991 0x3dc26587b50d72) (w 0x1cf401588b7049a 0x12bc24e822b05de 0x13d44da89231092 0x215c45e860501d2)))) (q (q (q (w 0x1ae629c889309a6 0x1bfc45e829f0d45 0xa7c45e82d701ee 0x23ca351c89309a6) (w 0x1cf607b86ff8652 0x37449186a31091 0x14e4449873d0b2a 0x66435945958d72)) (q (w 0x6642ca88cb0c0a 0xd0430c86b90efa 0x14ec26445959106 0x16562ca88708c33) (w 0x224a351c02d1141 0x165435186b38a72 0x143c35045958002 0x1ae629088ca8d47))) (q (q (w 0x60c3afc6a3139d 0x1acc0cc877d1142 0x21c42ca88171106 0x1e2629086a08ec7) (w 0x29642e881b11471 0x43c26988cf140a 0x205c43886b30f2b 0x1742359c7630b2a)) (q (w 0x205a3b1c1130222 0x16562ca86b30352 0x221a359c28f0f2d 0x1f9644b87e3806a) (w 0x1fae3b880350edd 0xcc45d085ed1639 0x17b61fc832d0176 0x21d23f6c5c51229))))) (q (q (q (q (w 0xd9c0c18333142a 0xc0c3b684f506de 0x24c437e47ef851e 0x43c61d88648dfb) (w 0x1a5c3f747f389ea 0x1db43f9879d14aa 0x6a43ce8867105e 0x12841d4479d8b2a)) (q (w 0x12863ce88628753 0xd9c4988b8f04b1 0x96602d8a671726 0x12043cb85c30bd9) (w 0x273c3aa45ed8666 0x13ac34b898512c6 0x2ec2f681a90fa6 0x128434b832d1742))) (q (q (w 0x2ec2f586670b2a 0x169a2f6c5950d2e 0x10d415181e107ba 0x17ac2f685c902f2) (w 0x1a5c25080bb1742 0x2a8c198832d0b2a 0x12842ca8331036e 0xa8e511888882f3)) (q (w 0x165434b81790df9 0xf7627a8876865b 0x12ec3aa84358ee2 0x27dc31e8baf0732) (w 0xff427282a30cce 0x50c07b810f023e 0x2e843cc82cf18e2 0xd840cc8367051e)))) (q (q (q (w 0x6a419685c30d2e 0x47e2ca84a102f2 0x5e60bc8c5d1939 0x2a8c0bc81db14e9) (w 0x6dc2ca84a1023e 0x15c20bcc4a10b2a 0x142433341b7890e 0xe1e3b18386865b)) (q (w 0x852061c5110185 0x30fc15882b501fe 0x85614f82bb000a 0x128661f80f70999) (w 0x1742272c1090991 0x68c5124511821a 0x21ec1fa87748bdb 0x6c10c83d68c7b))) (q (q (w 0x8662828011002e 0x144627285110991 0x1f3a3aac2450699 0x2eb23b1c7cd070a) (w 0x5c2d54405880a 0x67c0db45ab8036 0x185429e867e836f 0x1e5e66e87568c2b)) (q (w 0x1e66281850b0b55 0x19d23cec2eb1ae1 0x14cc2d546038c06 0x6de0db856b196e) (w 0xd2e262834b18f5 0x2eca299c53b04dd 0x199a3f7cb050a6e 0x1fce27584f51822)))))))) (q (q (q (q (q (q (w 0x2c023fac26d1a2d 0xc2c20547f78bea 0x61c350850f1622 0x1fee370899c8817) (w 0xd43e8840b0001 0x1f52205c7e10f9e 0x13d400080e9184e 0x1ff426987cc8ffb)) (q (w 0x102e20587cf193a 0x1cec0cb828d13f5 0x19fc4fc8453088e 0x14a429e87dd11b6) (w 0x142c281826f014a 0x3274346878509d6 0x3dc4b287cc88a7 0xc2c31588f308ca))) (q (q (w 0x1a3433f8b110be6 0x11ac60d836a8ffb 0x17cc316862b04da 0x9bc2f780b517f2) (w 0x16ec3fe853d0a76 0x177c3ef8001193a 0x1f54182868d0cce 0x14cc5c6436b88a6)) (q (w 0x1f7405285eb0bd2 0x1e14229866706d6 0xdae64e83050d1a 0x23ca220c39d0881) (w 0x302229c17302e2 0xdac3b0426984d2 0x24ea1b5c7e10816 0xdac64e87c5021e)))) (q (q (q (w 0x3d43e8436b8fc2 0xdac3e987cf006a 0x110c2ae440b8fc2 0x1f442058561083e) (w 0x1f841b587d3006a 0x102c268856a8817 0x1a4c01a87d10a6e 0x1f3c3f0836b0fa6)) (q (w 0xdae1b587d3034e 0x1f141b589790fa1 0x24bc2b8440b8352 0x102c34d848b099e) (w 0x69c5264533834e 0x102c267869b0a66 0x12a40c58caa8817 0x1f52299c5530a9e))) (q (q (w 0x6fe35585df037e 0x16b42c785a90fad 0x16a22aec1cd0be6 0x6fc51b45618b86) (w 0x14cc2798b590fe6 0x15742b087d70bfe 0x23b40e6804701f2 0x237415f85f30c9a)) (q (w 0xca4580867315c2 0x32745c581790f8a 0x1f2429087cf0646 0xf1c33483410fb2) (w 0xdac20587d30c42 0xdb41428368837f 0xdb625287ce850b 0x188c3e784a30a9d))))) (q (q (q (q (w 0x4159836d0b02 0xb7432c81a90fa6 0xdac32e88ab0ce6 0x13b405f8c870f8a) (w 0x17f42fd86230a9e 0x1f643e486730cde 0x178c2f0836b0b76 0x19ac53c42dd8fbe)) (q (w 0x15fc11f865d0cb6 0x17843ec87c90562 0x26d43b083050ca2 0x155c0c182dd0c9e) (w 0x8fe3ef836b0b76 0x8342fe8b1f0c5d 0x178c1a087d9047e 0xb7432789b50cba))) (q (q (w 0x8fe3ef836b0b76 0x116c3118151017d 0xb7432d865d047e 0x1f4a11fc36b0f92) (w 0x1f3c64e823f005a 0x1b4c38e827c847f 0x12216ec4570a8e 0x170c3e040498a42)) (q (w 0x9bc2828aa086db 0x121416f44a3949a 0x14dc052826f05bf 0x184c6218680894b) (w 0x157628b8a808a67 0x55e201853b02ad 0x91c4a18a170565 0x18ba123c34f06aa)))) (q (q (q (w 0x221a2b0c5fd1636 0x12c415189791b0e 0x146c64b45a98f42 0x1e846c081a30e92) (w 0x1b7c03586b70b52 0x1a5c55345a980d6 0x110e22180f48c5b 0xe361c6896116d5)) (q (w 0x55a335c4130255 0x1bac205469b89a2 0x1ade07480008817 0x13ac43b88dd0956) (w 0x15bc28785090fd6 0x15d413c832908e6 0x1a640bd87e50352 0x2574446417b8a0a))) (q (q (w 0xb0c19481d50fca 0x12ac32b80ff0582 0x10c40bd886505f2 0x223c2ba84eb04f2) (w 0x21dc35b81a910ee 0x5ee26a85090fd6 0xe141c086f50d81 0x12bc015883f111e)) (q (w 0x21922b7c4ab0936 0x1e2c115856f02f6 0x10c400080e9138a 0x13ac28482790fd6) (w 0x5ee0d488770aea 0x2cd22b7c4d5196d 0x23742dd80ef0436 0x17f42fd86730c9a)))))) (q (q (q (q (q (w 0xca444580ef8cea 0x143c1eb8c8509b2 0x224c26a8a77148a 0x15bc41f888f0342) (w 0x6a42ba887702f6 0x6743f241a18d32 0x434c85450342 0xdbc37487ea833b)) (q (w 0x1f440f580dd01d2 0x16fc1c285810ca6 0x44328877134a 0x1a6433385df033a) (w 0x1e2c3f5417b82f6 0x40bd82e9060a 0x69c0d4857510ee 0xc7c19286d482f7))) (q (q (w 0x265c15c419d8d52 0x133c3f741a181d6 0x11cc23f421b8d16 0x15be2678b9488ff) (w 0x1ce1da862700e5 0x2fa2fec41f1009 0x165441846278a5e 0x13fc28287b48d33)) (q (w 0x1b0646988628d6f 0x221c490868d06cd 0x1b7e29d867e8dab 0x2c22248c5370921) (w 0x1ba63c887b5162a 0xa0a375c1871429 0x201404584870132 0x4cc63080af07e2)))) (q (q (q (w 0x1efc0d384d10eba 0x43c3ed8213041e 0x33dc440877e8507 0xa0c4518521025e) (w 0xfc6087893b119a 0x27ea243c5211101 0x17f610780af0bfa 0x1334222845113f5)) (q (w 0x2540b385fd0776 0x43c093808b027a 0x33dc095408b90ba 0x121c3bf83010116) (w 0xa0c451893b119a 0x83c1a881ed07e2 0x22e087885d0fb6 0x84c0458c9715dd))) (q (q (w 0xa0c45185210fb6 0x43c49d88cd078e 0x17d434b88c88117 0x121c3bf814b0cea) (w 0x1efc045896b1172 0x228c29082cf0616 0x24ec46683c70506 0x1a843bf408b821e)) (q (w 0x148404581830332 0x24ec46682831146 0x1f7a045c10f078e 0x1f7a045c08b1946) (w 0x2fec464413d94fe 0x2924466852106c2 0x228c09e877f030e 0x43c3df8a5909a2))))) (w 0x8b8116 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,807168341448901064183173947460),(2,1491011),(3,15089819494550180372486),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,31435871731116695655735312),(22,15101255873),(24,2576128492272010140842450311618589),(26,712789),(31,62126769553425),(36,572015433302425665),(40,1148550409084182690),(41,126458937974886),(43,13825794191),(44,9408803354025873637462),(45,140200686051463),(46,30225580753349873957486598),(47,8781695141207252517064),(51,17614096571489056502151213941864431622),(53,66527433515093),(55,1328598175166021636),(57,72544072545535535267520708),(58,9445818460806594502832),(61,572010485164662857),(69,64986884071745470820163657),(71,126455112474729),(77,1335399),(78,123708816728197),(79,572019281996005441),(80,80273342496881),(82,140203907539151),(83,67),(86,38387232150448702736736333),(88,68010194893611054184792209),(89,139653479661655),(90,140200686117036),(91,140202833797310),(92,468425493705203782),(93,869299743725289634),(94,554003234286264358),(95,279807395833728110513388732462),(97,53332421566486),(102,508960088569339921),(103,3099179117818564100100),(106,118757994422408),(107,88515048603703),(108,1573027),(111,270246217769000979),(112,4169459613796068098093),(114,454892702778236933),(115,572019281593229374),(118,38387896246746154290192452),(119,1416262035549779929676059178658915905859698741),(122,1148541614467711169),(126,1143967637505220663),(129,463918595274448951),(130,32038895677780574146437148),(138,9372026980913873535142),(140,1153045214363582679),(142,15436791910),(143,76773910835518750612914248),(160,50583239294995),(162,152463782433863918224000651446048346677314),(166,680113367083835445),(167,418865005472260125),(168,69826371108911),(169,418870503634346005),(171,9408875425917187055816),(172,72846340934460285912645768),(173,6715186865958013018134),(174,508960090381090833),(175,123709890871416),(185,53332488618047),(186,633902377990588229915770339516),(188,1144020420506026056),(189,1013427576855535702),(206,262463237929061735117369688068),(208,46733271146501),(212,15101075639),(214,1153054010523484333),(215,4169432579004164341805),(216,127008023060627),(217,4058752127208774164559),(218,544759510679549847462585999500),(219,5192928280498714375092290679185553),(220,7423673912400549873440004898406470),(223,132504641609896),(225,53330676514871),(226,88255274563524378078126124),(228,1148545463832207567),(229,11544076420),(235,1324087980348203014),(236,140203706294487),(242,127005875363990),(243,1044962121572868231),(244,9445881515601101963359),(245,454910297112125460),(247,1035927981531652230),(249,118761685573767),(250,4685981958661636603942),(251,1080990367828877417),(261,16108069005),(262,32038895677780574146494492),(264,2292174754193703449684779915591684),(266,2576128488644162635727151382691858),(267,53332488618063),(268,8302030248547539886145),(269,9408920467961378693321),(270,69826370822199),(271,90713400713236),(272,102266259734690),(276,2292184664061653044444680373518352),(281,105016045478050),(282,72543814219048257260617760),(286,140203907621071),(287,477895634218035709086056300597),(288,382843356084346909),(291,17614096554156082120668584334258864148),(292,144297005465474876941082745361102432223276),(294,17614360195764928077464281604348329988),(295,31435871794158843229233184),(297,30239925592079),(299,38387453335714109019439118),(300,77380661380287484873113783),(301,57733181517058012800630920),(302,77077913371531360362569890),(303,1035932929870848134),(304,1144045712428351662),(306,113262516625542),(308,72239811696543703319511174),(309,127008090284167),(311,119860593524904),(316,1013431426556215382),(317,807170154911494033511581073480),(318,110621398517234025747955790),(319,62126769496081),(322,9445818439365110808736),(331,441403896880578610),(332,279808000370424893023302664236),(333,9371648620262064889941),(334,653663775765798617456075390980),(337,15034138720),(338,571990141984759834),(339,122060220711073),(340,66527500755028),(350,2150175606465360032561456377667590),(351,572008833883758630),(354,9408920467961378693326),(355,752167665607172197),(356,633882123465014265948328722452),(361,58830852104265),(362,9408852910117939150934),(363,262462633392364954807754260502),(364,9408852908468806017184),(365,508942495712141344),(366,1416263396513094116433585431682831959747797058),(367,1085491220154351821),(368,88859885128365020432351286),(369,963836847757901897),(371,77380144655278989490012314),(380,32039928803546089866297350),(381,9445881489758484709533),(382,1148544911526043810),(388,864796144500572316),(392,3837386691974577856580),(400,21103786607842453527155179008228253740),(401,8523595835),(405,69827176570927),(406,1153051262079959197),(410,9445881489758954471581),(411,4169450606599229415441),(412,109962438058089),(415,139650796011693),(418,14647097636781151133702),(419,15089945617330784911409),(421,77380661330763833635692744),(424,118209782268051),(427,436895898468089885),(428,77077323003628769311244420),(429,743140671451734045),(431,8486475169635620995239),(432,1085473625350619296),(433,9408852909568586088641),(437,12953387134),(438,9408924972110761762992),(440,80273342496835),(441,9445881515601102069975),(442,1787980734951661572),(444,508960090045882433),(445,887298196832829572),(446,896305396087570564),(449,31435797993689342836023328),(451,72544072545535533589348484),(452,3837377671029682503685),(454,454910295165534213),(455,2150173129678587115110931150110740),(457,13691846853),(458,13423386756),(459,13691822212),(461,2292174757518618429041629762961436),(465,153825244086834819852033364740304225435677),(468,262474421489161487049996951556),(469,1416247061962520352205627033400171076249829420),(470,34156176262752335741722694),(471,12027736550504854511622),(478,4685981958661636603974),(480,35737819324445),(481,1035941177416278150),(482,1035945575865442438),(486,62128917241873),(487,140202833830104),(491,119861130412236),(492,1153051261744439483),(494,963823652813062173),(495,72544146368541726703468748),(496,18611301561680809775733615312790634528),(502,1567305453124837404),(503,131955757547605),(505,4501275802401721557015),(506,382841706011574301),(507,15053020595190753755202),(509,923326993851793540),(511,262472305979671133941301526556),(512,932334193106534532),(514,70125999554385140944257157),(515,986377388634980484),(516,105015239254048),(517,132506252288193),(520,262471399174598938578800623644),(521,100615448461398),(523,279805884492008677734298812444),(525,14905446628856175190060),(526,8560262140434176327816),(529,963825851366449221),(534,1085495069048692902),(538,963856088674574422),(539,13422485576),(542,9371648620261259255829),(543,131948576833616),(544,33249260492063837212188686),(545,9408852906269715587265),(551,4685941425712012869679),(553,29319956421403912176050209),(566,3837386676580475330592),(567,2271892346101135253292025345753104),(568,262470492295739760873408970758),(573,77378373619154899574112276),(575,1080987620258488521),(579,69825498619933),(583,3984965149812410785837),(584,77380661308242536896782496),(586,572024230267854903),(588,126457259958377),(592,67103315980346163873636405),(593,633898146196763218805878227104),(594,77077913344505915314462888),(601,995408780232728640),(604,436899746289295377),(606,118760477474949),(624,572013781216280623),(625,292768064733552672),(626,122060287959187),(638,262471399174598936929398964252),(640,58337681351883070110957725),(643,4686017992406457950253),(648,1080985970856878212),(657,55313042229327946379411543),(658,1144040757646008425),(660,140754602811582),(661,7969714102104635875461),(665,9445881516151260446895),(668,16107044951),(671,140201625657527),(672,53331616145440),(673,6715317451105015078933),(685,1148544913673740489),(686,436896997912944672),(688,4686022496006152257583),(689,436899746758762513),(690,69825498677328),(695,70126220946838673564442760),(698,14362787894),(701,900805693085909013),(702,70126220901794977823129734),(707,544994385696727110),(710,1085491218744680517),(712,1010193228122421060965390368800),(714,131954348261448),(716,100615448461396),(718,119989023840512291746643974),(719,88255422209552704338296836),(724,7120988205187242467383),(725,131956026753228),(727,1753208),(744,131951194325124),(747,414377898989232148),(749,454899300049461268),(750,140202632290487),(754,1639371844329504812),(755,53332488675393),(758,9445881489759759777937),(759,1153042464644800685),(760,131957301805228),(769,572008835024666671),(770,1966243),(771,13503584177088541343790),(772,106113677393948),(776,15503646855),(778,1153061707843297487),(780,1148538315999994006),(781,1080995317645164718),(782,1144046262788145295),(783,1013428127551529110),(787,2576145827059595894476409508675630),(788,4021795576570601553969),(790,132505916678317),(795,981897982156275784),(797,127556302217379),(798,702616521813696562),(799,1035941177416278183),(802,1008885487811174433),(816,72544293924463971663061140),(817,10884056434532395089986),(818,131956831363177),(821,6752228988291063513174),(822,1085491220020011168),(827,129757473153181),(844,131948912115776),(845,9408875429215923265736),(846,869289845570257029),(847,1751936540138848260),(848,436900846605959197),(849,1004356048922083357),(850,1787965337157812228),(851,1035951067718557792),(852,1823994134176776196),(853,1842008532686258180),(854,3984965149814021595204),(857,77380144830927622167339181),(858,8486204891529061244949),(859,8302030246897937604770),(860,1144046254264426591),(861,3350811),(863,3837377681477190885412),(864,7379161551928325472338),(865,3350821),(866,7181353014),(867,3252519),(868,9372026963314640625769),(869,3350823),(870,1769972931565568044),(871,3984965149814021595209),(872,1783483730447679532),(873,14499618272979467206722),(874,7121289985950399578196),(875,1842030525603495980),(876,2271773491464582780496249394085892),(877,77380624486820780614983845),(878,7637744768020833730696),(879,1153061708313092311),(880,3837386691972967055367),(881,3350845),(882,70126220825214540153864254),(883,990895282651799685),(884,40047699431855784914469329817591414848),(885,69825498677277),(887,9445656305929161031837),(888,3318087),(890,14942340130748496445506),(891,4464566976134219612168),(892,14610298737421724516418),(893,1376343),(894,77380144821913825104593079),(895,69822679785494),(896,3394583752918373408805),(897,7969898751339095310469),(898,77077544409626636522332308),(899,972895729294246023),(900,132506252288157),(901,3318109),(903,80273342496875),(904,92368775725188),(905,80273342496868),(906,70125372302027993497272452),(911,3006759),(912,53332488618013),(915,80273342496852),(916,864771401797632064),(917,1143994578694602878),(918,968384431541895316),(919,963850593599782998),(920,819735405523927094),(921,105007051874326),(923,7121298999746992775313),(924,657604719426961424),(926,83021651173429),(929,972895729294057607),(930,54429382639636),(937,436900846270685201),(938,292768064666460199),(942,1013430327178879126),(943,64987179219616013207470109),(945,109962437894213),(948,110016382124033657992216644),(949,1008886589873487968),(957,55313890842610679671480414),(961,1085495068646285488),(963,127008023060663),(964,572010484694515741),(965,382838957366747165),(966,963875881494577216),(967,132504910045341),(969,77380107883386930619195540),(970,1080982121559285920),(971,8855337954478413062225),(972,131956228079773),(973,48362567474397204678516804),(974,2150187977402386592745276683116550),(975,1157565306464034999),(977,200118431785009),(979,9408924972660920164514),(981,140203907670206),(982,118761685827731),(983,1085494518890438791),(985,4169459613798752854093),(986,8043748802220925706402),(987,3837377668281373466660),(988,9408924968811891458255),(989,8560302674480090103977),(990,544992186539229222),(997,544996034964398118),(1005,106115154411670),(1009,17046683735),(1010,17047404670),(1011,549710362740045312775152074825),(1012,8194355953691415560143200380420102),(1013,14362574876),(1014,8892371075658583146658),(1018,6530656369331193782345),(1019,572019281996030007),(1020,508966138500735047),(1021,144297005627753963531376748892962293170180),(1025,1148518521837469719),(1026,119860593524856),(1034,262463237633904823839481896966),(1039,1000293939306801620495058288684),(1052,47833118335026),(1054,88860217174266344408145926),(1056,468429892288651341),(1058,69824827285557),(1059,51682885427238),(1060,32989040254996),(1061,77077913376038258994585776),(1062,69823350931488),(1063,122602056712224),(1064,1148550411634614491),(1065,292763116058705949),(1066,905311496569012357),(1068,105007722922001),(1070,80273342496888),(1071,141303418437728),(1072,571992890360987677),(1079,572019281391763503),(1088,53332622876701),(1103,572010483352510493),(1114,4058752127208773836847),(1119,851280389426561052),(1121,122105677222655503794348064),(1123,4169432591651031146543),(1127,118210990178439),(1128,35738154885149),(1129,463922444504809545),(1131,122106193763037305243082784),(1132,123709890871380),(1133,1148524020670759074),(1134,69825297276990),(1135,65289927183391671882604654),(1136,4685981958661636407358),(1137,3837386676579804168214),(1138,633902377842969228683355857046),(1139,1067480666848174246),(1140,572024230469492798),(1141,69823350874141),(1143,69825297047574),(1144,53332152950839),(1145,34088551882774),(1146,1035933475532513344),(1147,104465886945415),(1148,81922609545244),(1149,1144045712428294318),(1150,495453140528439366),(1151,123709889871900),(1152,2271904730338006202848682145497134),(1153,11601929388159614719231963237096852502782574919746),(1156,119303454769224),(1157,141295700869184),(1158,140200551833772),(1159,1044962120432017577),(1160,1040450275608436886),(1161,8523143429417253658646),(1163,454899300049502253),(1164,8486403079601895841820),(1165,572024229194113079),(1166,14905446626656480772125),(1167,999920078253678749),(1169,30240126828564),(1171,9408924949018198687901),(1172,2292169807571370293487072987627524),(1173,1076465326986903709),(1174,262470492037476332793191841836),(1177,7933005284632488460420),(1178,12282150975),(1179,972883632921428104),(1180,995401077208121372),(1181,140200686051478),(1182,1008892638194090080),(1183,32989308690452),(1184,572019281996005438),(1185,292763115857379348),(1186,1153054010523623612),(1187,1153054009516851357),(1188,119305065381960),(1189,65289927088805083517845558),(1191,5192853997446932932713457713127477),(1192,963858837386477632),(1193,88521222914112),(1194,257522661627212913174414745632),(1195,69823350833169),(1196,69826370871355),(1197,69825297342526),(1198,140203236532431),(1201,1008928926910218396),(1202,122060220735638),(1204,123705862881296),(1206,9445818456958035108000),(1207,1148541614534877382),(1208,1080987063992262752),(1209,999920078253432979),(1210,131400163115070),(1211,55313042188794999574552649),(1212,8523538487),(1213,10939973686),(1214,77380661380294081472905373),(1215,725165859253502016),(1216,131949449257033),(1217,8892235973167320187016),(1218,140750441808029),(1219,1040445326731427912),(1221,972888033383858321),(1223,571992890495352870),(1224,118756382793749),(1225,972865490979455109),(1226,77380660763244850986926102),(1228,69823350833184),(1229,69825498456112),(1231,17282012711237326575327518455906025508),(1232,32989040255012),(1233,819287),(1234,1753188),(1235,436895898267099168),(1236,69825498578976),(1238,34088551882790),(1239,103915527094429),(1240,14362869824),(1241,571992890495377446),(1242,436895898602479645),(1243,69822679785510),(1244,900825484295184448),(1245,508960090381426720),(1246,140202833797267),(1247,454914145604223049),(1248,1153027620096827559),(1249,105014165512252),(1250,414377898519330836),(1252,900819986737045558),(1253,8264789925497070559305),(1254,123709488226505),(1255,122060220735671),(1256,140203706269759),(1257,1040441476293132342),(1258,15435874391),(1259,4169419070955336572998),(1260,105565935550637),(1261,382843355278901268),(1262,572008834085085206),(1263,118210252169382),(1264,900799097895395409),(1265,544994935452770372),(1266,1148550411634589889),(1267,2211045120614873819911350741155844),(1268,436895897461628957),(1269,1040437078246555702),(1270,72845750530553640209686664),(1271,549710667369743584149977751590),(1272,6715317457704702353462),(1273,7895909078422113665109),(1274,30240126844950),(1275,139652338819167),(1276,62128917282833),(1280,77380661335249289106178205),(1281,463926292795432998),(1283,4868332964281059952614886513688712),(1284,35737819324454),(1285,414377899526103069),(1286,981897982155915292),(1287,756683909819277361),(1289,508960088569397265),(1293,572013783363952705),(1294,9445818464106941358256),(1295,9445881515601101832366),(1296,495453140528291910),(1299,572024230469492830),(1300,139650863194285),(1301,414377900130246676),(1302,1040455223679312073),(1303,972895730301067411),(1304,2150175607070007400802309141545004),(1305,7379562367347023413268),(1306,69823350833181),(1307,314470321470415540720478142508),(1309,69825498677313),(1310,72846082648514208632062006),(1311,31435871780652443064893447),(1312,77378373722804218773110941),(1313,21103786620225480697436294949256937516),(1315,3394583760616297144391),(1317,671086927717965897),(1318,77380144799408473029337248),(1319,1040455223410811063),(1320,972888031169323141),(1321,995348848862035985),(1323,12282282007),(1324,118757994446981),(1325,53332622835777),(1326,972895729294246036),(1327,127006345191599),(1329,463924093772177430),(1331,140200686051494),(1332,262463237855265752723526688774),(1333,1080990362929848404),(1334,463918595878494230),(1335,382841706145816605),(1336,4169432575156343152648),(1337,123709958054071),(1338,1085478024068276390),(1344,436900846203641888),(1345,1148538315932745878),(1346,140754602614959),(1347,495453140528439334),(1349,8486403073003550941265),(1350,508962288800735305),(1351,51682885550135),(1352,9445881505702947012790),(1353,807209142769176605302465347656),(1355,4132561606655657517102),(1356,69826572460049),(1357,1148518521837469846),(1358,544992186538844167),(1359,508960090515677213),(1361,106115557081250),(1362,549711271869839665271319838870),(1365,77380144848956864352297136),(1366,139650191073343),(1367,47833118335029),(1368,508942496181780497),(1369,896276805966422114),(1371,1080963974248079414),(1372,1144024264971591785),(1373,109959283875945),(1374,900819989153259574),(1375,131949516365908),(1376,1080990362527146085),(1377,77380144799411771899838671),(1378,15053034108739421585474),(1379,900819985864597567),(1382,67103352950386161726840915),(1383,572019281996062790),(1384,8818052631170562662417),(1385,1148550411634270377),(1386,32039153918684608174850087),(1388,4169432588350818648072),(1389,118210788769887),(1390,382843355748802580),(1391,869298093987987519),(1392,69825498669118),(1393,123314603042287727034376258),(1395,53332421550112),(1396,53332421115933),(1398,62129588469808),(1400,490942942623146004),(1402,86321663098964),(1403,53332421550148),(1404,572010485097603104),(1406,123705863176220),(1408,69826371133495),(1409,141303418191936),(1410,1148536666665377993),(1411,4362461201),(1412,981897982156210240),(1413,69822679752751),(1415,62871559003799854209179781),(1416,140202632290494),(1417,508960089911697440),(1419,495452590638293065),(1420,571992890830938160),(1423,69825296998447),(1424,33853944744784538091667500),(1426,1040453574210543817),(1428,140203907727582),(1435,262473817100029646078455365636),(1436,3837386691975651647561),(1437,3837386691975785865248),(1438,9445602257236074447005),(1439,8560262138234951344264),(1441,486445941273698372),(1443,468429892825489444),(1444,87970997665813),(1445,17046528094),(1446,69825297129531),(1448,141295700803648),(1450,1071984270166909129),(1451,1148550411634532553),(1452,123314344747336099095494722),(1455,972895729294246024),(1456,1085473625350619281),(1458,508960089374457885),(1459,972895727079120967),(1461,454892702778163205),(1463,69826370846779),(1466,12064648055249806393410),(1467,1144000075715584033),(1468,9445818460806795624557),(1469,4685981958111276752969),(1470,1148550411634417830),(1473,972895730502393991),(1474,9445881505702342918306),(1475,21103644601263457654040081686669410348),(1476,50583642480708),(1477,141298519375936),(1478,9408924967160811716770),(1479,9408924972108614082722),(1483,72846304000439192561197192),(1484,1085487370991116408),(1485,1153061708514517214),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1490,122060220317767),(1493,8560262138234951237764),(1495,8560262142083645120710),(1496,1080995317645164735),(1497,9445881515601102094542),(1498,1076452127142633573),(1499,8191327264457543311495),(1500,869299744127860879),(1503,1144046262788169902),(1504,3837359659931050475552),(1505,3837386693622905561120),(1506,571992890495352854),(1507,140203706294494),(1509,463906499438460975),(1511,468430992672694351),(1513,53331683303456),(1514,1148541614467653830),(1515,1148538315999994054),(1516,8855337975369738035254),(1517,1148550411634417862),(1518,1076488417469587590),(1519,819740900598399009),(1521,8302034753247350751377),(1523,97311141625888),(1524,905315893877219460),(1528,69521536635570077278847113),(1531,131952670613609),(1532,140203706032318),(1533,508960090515644448),(1534,118761685827767),(1535,8855513643798457016494),(1537,8486475169636828758150),(1538,508963389319012425),(1541,900825486711398464),(1543,62870636653085369849487496),(1545,572019281593180192),(1546,92369514045574),(1547,53332153073729),(1548,720662262109577349),(1550,8855473069064907989020),(1551,572019281391935567),(1552,33853944744784538091667493),(1553,3837377684775725768740),(1554,77380144848956865694474416),(1555,454914145604149268),(1556,508966138433806372),(1558,77380144799411771899830473),(1559,8486403099393105141824),(1560,35737819283488),(1561,436895897662758932),(1562,9371981927318366920809),(1563,62128917299217),(1567,571992890495377430),(1568,77380661308244735987212496),(1570,1157525167309324342),(1571,123709756727450),(1575,8855473088856117289024),(1576,35737819324438),(1577,83017490423861),(1578,8264843976389180268597),(1579,35738289086493),(1580,1085487370991116421),(1581,797206957395509303),(1586,1153061707239088283),(1587,72845344589573134576918664),(1589,122060287959175),(1590,53330676473904),(1591,508942496182009901),(1593,292763116192899092),(1594,999917328668999815),(1595,77380661380308926490812592),(1596,436884902144081949),(1602,69825297080375),(1604,88859885128367218314625047),(1607,1148550411634614494),(1610,1080922741421121609),(1611,53332622778385),(1614,1753256),(1616,69521536667095274670841990),(1619,3984965150914137202761),(1620,4685981958661636341798),(1622,1148547662117085341),(1631,114905475432480),(1633,140203706032311),(1638,1144032512986611838),(1639,10470203527),(1642,131954818097257),(1645,85771571437601),(1647,589329280290751750447328526409),(1648,508963937866604583),(1650,2292184663457042605729569818902594),(1651,508967238012370989),(1654,4464566973385440542788),(1655,53332622811168),(1659,86321663099000),(1661,30830043577577798159613956),(1662,1035927977974374454),(1664,69825498456124),(1665,262463237744553761983627837444),(1670,2150158272886700134584118252052486),(1673,32038674285319895036256262),(1678,1008926177124515936),(1679,9445818464106941358281),(1682,999917878961954963),(1686,247607957346947703477347958790),(1688,4686022496006420889679),(1690,2150158270771006118244576951386156),(1691,13503521126143398363185),(1695,15089914069593136472110),(1696,17614238568164229386743457245607403566),(1699,752170963067977783),(1700,130857454854183),(1703,14429905062),(1708,77380661164111952772087968),(1710,59243416400319521383055493),(1713,8560257638483816398993),(1715,7121168344774156394517),(1720,32040297616812779986280454),(1723,468426593351049284),(1725,14905541226988472623148),(1728,1148524019194282144),(1731,1148541612990996642),(1735,14905446628856040955950),(1737,1085491218744918185),(1739,468430992873914404),(1742,77380144848953015792959657),(1746,631421661618267547455279857692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c09ec5210aa1 0x24ec466414b89ea 0x119c0cc877f0296 0x69c45181a30eb2) (w 0x206444a810f0116 0x5ac160408b806a 0x107c1b1414b82d2 0x15c20b4c53701ea)) (q (w 0xfea0b5ca4d02be 0xa120f6c0f301e2 0x119c3a542838d2e 0xa160c181a30ab2) (w 0xba4179832d0ee1 0x1a041198642865b 0x1663d2805886c7 0x26b21f8c7a51b01))) (q (q (w 0x225a12ac25104aa 0x1eaa1f8c7d107e2 0x1e9402844518666 0x114437e88251126) (w 0x209444986910666 0x1e942e287a688a3 0x27d407c819c8aa3 0x160c0e681bd135a)) (q (w 0x67632185df11ce 0x143c31680b50d09 0x119c142855709d6 0x1b840ce85c910ca) (w 0x222c2d8857301ca 0x1d2c348883f111e 0x414f82930346 0x1dc42a8888d0b5e)))) (q (q (q (w 0x20940c189510332 0x21941ee8284833b 0x222c3e581cd14ea 0x1544446819d0be6) (w 0x25440cc87710fa2 0x16bc228880b00b2 0x12d202cc893104a 0x145c2fb83a71442)) (q (w 0xe9e02286aa833b 0xc8a1eec4670ea5 0x1243e344518a42 0x145e23f8566896b) (w 0x1222a8c2eb127d 0x21ba2fec7d90f92 0x8944d046438636 0x1d4e37680028d0b))) (q (q (w 0x2f23c8c4d117c5 0x15862fa856119c2 0xe061c0845f0795 0xfda271c4e3069d) (w 0x9ea3e0c5270a5e 0x19c4366864d0dda 0x44426646cd96de 0xc9c0e789ac8223)) (q (w 0x26b402388f2839f 0x1fce1a282f88fdf 0x134c0848a510e21 0x134c60a812f0336) (w 0x1ff60cd88cf0336 0x134c2a9850f1649 0x20be2698a508fff 0x6c441788cf0e21))))) (q (q (q (q (w 0x1f640df84b490af 0x12d63fe87d30f92 0x27c3e3823f0001 0x1ecc481851d0ff2) (w 0x12d43ee85f5159e 0xf1c25887c90fb2 0x23c3eb87d50ae6 0x1f7c3fe87d310ae)) (q (w 0x1eb45f48baa896b 0x188c52d47b389a6 0x20bc3d9839911fa 0x1f4c04787d70faa) (w 0xdac3e387df0ffa 0x215c2e687dd096a 0xedc60a81348c47 0xdfc39d808507ce))) (q (q (w 0x134c3ea89e3066e 0x1f1c3ef87fd0fa6 0xedc272871090df 0x188c287882f0f66) (w 0x23c3eb84d310de 0x1f7425a836b0fbe 0x1c421dbc8570b9a 0x188e29d8c6b12e6)) (q (w 0x17a44a38533135d 0x188c13787118902 0xedc34480a5105e 0x134c3c284b50fc2) (w 0xc3c28f80be896b 0x284c5838c37066e 0x2fdc235855909da 0x1f3c3ea87c90fba)))) (q (q (q (w 0x2ca43768a92866f 0x155c279850f0da6 0x12c43e487d90ab2 0x1f542b987cf1676) (w 0x181e303827a8c47 0x1c7636986ed0e3a 0x2b9c59d86231082 0x1f5c0478573160e)) (q (w 0x1f8419b862116ae 0x1f1c39d87df0092 0x12d40c18199032e 0x1f543e787c90fb2) (w 0x1ff43e983c70962 0x2c1c573871c896b 0x15cc2ac884108ba 0x1f845ab87d7011e))) (q (q (w 0x1f3c3e487d90092 0x18841e384b10faa 0xcdc3ef445d8fbe 0x65c3e3873b08ba) (w 0x1ff43e981830332 0xcde1db84b509d6 0x21045e78ae708dd 0x1f243ec808f0ab2)) (q (w 0x1f543eb85730f9e 0x23c5ab87e0811f 0x1f640c6845d0092 0x1f1c31083c70f92) (w 0xcdc047c7df037e 0x1ff43e984b509d6 0x2c942e68bae866f 0x1f7a1dbc3b107f2)))))) (q (q (q (q (q (w 0x1b4c3a9445d97ee 0xe6e232839a88df 0x1b440f583450001 0xf2c3218c1f008a) (w 0x11646bb895907aa 0x1f342de87630bf6 0x1f643e487cf0faa 0x2e2426d866e896b)) (q (w 0x18bc13880bf0cb6 0x1f5a05fc9590c56 0x2fc2f985f50b42 0x1f3c3e483cb0732) (w 0x256a05fc7d50b7a 0x2d34321892d063a 0x1cec28487910a1e 0x119423084690fa6))) (q (q (w 0x1f6425a80bf08aa 0x18842e787630f92 0x2fe3ea83370f9a 0x178c2c481bd0001) (w 0x1f342de8763017e 0xf2a05fc7d5066e 0x119456c8b59074e 0x4071802d0fa6)) (q (w 0x194c69881eb004e 0x160436785890c9a 0x1f3c3b187c90fb2 0x1f1c3ea87cd0b7a) (w 0x279a25ac337017e 0x8fc28e8b9f068a 0x1f243ec85790046 0x8fe3ea85e10f9e)))) (q (q (q (w 0xd1432680ed0df1 0x1f6411f89db0b0a 0x11457b85e10f92 0x1d8c23283cb15b2) (w 0x1f3c3e687d50b7a 0x177c33b87d30002 0xcdc05f87c7096a 0x35dc1ee8068817f)) (q (w 0xd1400486f90d62 0xd24317423f81c6 0x279c56e843b1782 0x8fc2de84650796) (w 0xd262f085bd15ee 0x76405b892b0ccd 0xd2221dc5090d16 0x16f423283cb008a))) (q (q (w 0xe36075838c8693 0x10ec3e98ad90692 0x1e143ec85df0002 0x16f43e787630f92) (w 0x1f843ea83370f9a 0x10ee05f836b0f8e 0x13cc1e58045047d 0x8fe2328af715b2)) (q (w 0x8fc3e985370e09 0x1f843e487850fb2 0x1b3c05f836b0f8e 0x9c06e8ca70fae) (w 0x16242c0865303d6 0x16f43e787630876 0x43ea83370f9a 0x8fe0dd8d96817f))))) (q (q (q (q (w 0xba449381c30f89 0x19a41b587c70f0a 0x243221dc0bf0fba 0x199c3418a910bd6) (w 0x140c29d84e9027e 0x29421d894704de 0xdac05f87dd0d12 0x11434f413f8cd2)) (q (w 0x21041c086bd07aa 0x8be117848e84df 0x3b221dc7010d7d 0x16242c28b210c9a) (w 0x3b45908580891f 0xabc256864f0ca6 0x421d84f3091e 0xa117caf7045e))) (q (q (w 0x1604376864d05ba 0x13cc59086d3194e 0x17941a28716891f 0x19341e58581073e) (w 0x13cc24780ed08ae 0x1ec0568b20873f 0x1edc0de839f0d5a 0x12c43e487d915ba)) (q (w 0x2b63e787d515ee 0x9c24e826f0b3d 0x12bc4df85791642 0x9be57b86ad00f6) (w 0x13cc07682dd08dd 0x329c2c086cf0c9a 0x2b400040ed95ee 0x1d8c3e48339045e)))) (q (q (q (w 0x1f3c3e680bf0faa 0x1f7c19b813f0fc2 0x4fe08c84a2815b 0x1f7a117c19b09a2) (w 0x126c59042dd8672 0x2c8219cc4ad066f 0xcdc254865909be 0xab61168339055a)) (q (w 0x1bda19bc3af0ded 0x8ba19cc3d50866 0x1f4c05f87dd0d2a 0x2056cc9d015a) (w 0x2b43b080bf90c2 0x6fc3e3813f0306 0x4fe37d87d1099e 0x4fc3f081190949))) (q (q (w 0x4fe37d87d1099e 0x1f42117c2410f85 0x21cfc6fb005a 0x1d8c1cf87c70482) (w 0x1d843e787d5027e 0xb741f0413f815a 0x1f543e487cd0ec6 0x1d840c987cf09ea)) (q (w 0x23c3e8439f815a 0x1d843e784f50df6 0x4fc3e9839f015a 0x3a4137408f8c42) (w 0x3b435f8c27045a 0xdac3e6876305ba 0x13d404787c7037e 0x1f243ec813f0fa6))))))) (q (q (q (q (q (q (w 0x2b43b087d50f9e 0x2e2a047c6210df6 0x23a076c08f0c42 0x17f43e9413f8d2a) (w 0x1f82076c0ed027e 0x23e04780ed0d12 0xdfc1cc83ad0d59 0x1f5c2e683eb1ac6)) (q (w 0x11543ee87d50f9e 0x134c042808f08ba 0x1cec3ff86fb0fa2 0x1564232846b0f9a) (w 0x1d843e784f50326 0x1f7437d87d1015a 0x10e41d54085811e 0x141c5e18acf0bea))) (q (q (w 0x1f543ec8573013e 0x23c22e87dd0df6 0x9c431340ed8fbe 0x2e2435688dd05da) (w 0xc744268a350952 0x28b423f807306fe 0x1f543e480ed0fae 0x1f7405687610f9e)) (q (w 0x2143e984cf078e 0x23c22e86fb0fa2 0x1ce0568761030a 0x1bec3e88447076d) (w 0x8642b3413f811e 0x1a2c1e7813f08fe 0x1cc3f0853703b2 0x2143e984cf0fba)))) (q (q (q (w 0x1ce04786fb0fa2 0x14dc34583cf0a2d 0x3b43eb413f899e 0x11fc39d8a2d031e) (w 0x4fc3f083c7091a 0x1cc27580ad0ec2 0x1f4404780850fa6 0x283c51a40ed8df6)) (q (w 0x23c3ee80ad0ec2 0x133c2b481a50fc2 0x1f4c03984eb027e 0x1bec3e8808f010a) (w 0x290c33a40ed81da 0x190c0c2831d09c6 0x1f84076850f169a 0x13ac27884f9027e))) (q (q (w 0x1f3c3e487d900e6 0x1bec3e880ad0ec2 0x2143e9808f0fba 0x1cc3b1822e80e7) (w 0x1f3c3ea80ad0ec2 0x21627f821880e7 0x1f3c01684870fa5 0x1f1c1b586fb0fa2)) (q (w 0x1ce056876100e6 0x5ea047c5051289 0x3b62d780ad806a 0x1f920dfc33f06cd) (w 0x1e840bd8d8712f2 0x3b6039802d01da 0x201210cc02d0b5d 0x236c341422d8a62))))) (q (q (q (q (w 0x9be169886c845f 0x21da076c0ed0431 0xa7210cc88f13ce 0xd3c1a681890f46) (w 0x1b44004830d0d62 0x1c1a280e30e36 0x70410c82af10ee 0x108c4f18d970622)) (q (w 0x142b98bcb0dc2 0x414f89170576 0x269407685bf0f1a 0x1bda10cc5af111e) (w 0x1d52021c0430096 0x140218cfb0626 0x1a437b429d8576 0xfb41a983af0312))) (q (q (w 0x1c3418982450d62 0x33ec004843b0de6 0x2824021829d000e 0x14537838d01c6) (w 0x1e3421185450576 0x33ea14ec0ed0b7e 0xa7443b42d38fde 0x224c40f87e4853b)) (q (w 0x1a543458d770e16 0x106419683ff09f6 0x194c24d85810bbe 0xbac43b81eb095e) (w 0x108c14e8c730566 0x245c2a282bb000a 0x16fc3c68001053e 0x223c2d789a501da)))) (q (q (q (w 0x16fc3c688390432 0x414f85af134a 0x111c33f421981da 0xff424b429d888a) (w 0x96c16642dd8806 0x7860f0807284b7 0x329a176c537191d 0x841d343138b66)) (q (w 0x1d9a1b5c3d50796 0x27c4404439f8f16 0xeae505877c874f 0x1ca1d6c46b0ac5) (w 0xd43a543af8106 0x100c28643b78e92 0x6a440543e187f2 0x20c33543ed81da))) (q (q (w 0x191c2f986708107 0xa544ab874a8833 0xfb4412826d0fa2 0x1924306811c8847) (w 0x1ca21cc5ad0b62 0x1834324843b8b8a 0x111634a84790846 0x219422ec5c900e5)) (q (w 0x108c21c85df194e 0x111408e869508f2 0x2192237c88b112a 0x5162b9883f028a) (w 0x196c0a28d9d00e5 0x188423784190c9e 0x108c21c831d0862 0xfb4412869508f2)))))) (q (q (q (q (q (w 0x222c44a8445023a 0x9ec1c58b74828b 0x19c465389e30cb6 0x192432585f30bbe) (w 0x111408e8573028a 0x223c18e84230872 0xfb44128695107e 0x11e4218888b112a)) (q (w 0x19042268d92828b 0x9ee2e484790d2a 0x9ec2ef858d0b01 0x263c405427b9116) (w 0x169444b890f039a 0x4744ae83b30c1a 0x172413d86550ae6 0x9ee1f688251116))) (q (q (w 0x1f444b681eb10c9 0x3a444583f50cae 0x1eea1d9c69510ee 0x2b4c47b85c9078a) (w 0x225c40580730a52 0x315c42688d10616 0x1dc4245869505e6 0x1dc21e2c1830e12)) (q (w 0x2fe0c1819b017e 0x96c168807d0825 0x26bc0dd87d103b6 0x1e9419686670f6e) (w 0x1fb212dc5091116 0x162408e80730376 0x1dc412d85df0626 0x225c05f80010766)))) (q (q (q (w 0x202c2df86950f4a 0x219443b83850432 0x2e1205fc5af1116 0x96c4a385eb05aa) (w 0x1e941208771124e 0x86440585bf0d2a 0x222c43b83850b5e 0x2fe00080bf10ca)) (q (w 0x9e433683c50001 0x9ec0394279817e 0x9e44ae811d0b62 0x2fe05f85af1116) (w 0x2fc44b814510ed 0x31641f140bf84f2 0x80e1018072828b 0x1ca038c07100e5))) (q (q (w 0xe1411f41e383c6 0x26e04d87b0847f 0x205a13cc9e10f2d 0x4ac087880708ca) (w 0x1db213dc2790346 0x14ec0a142d58dd6 0x218c27a876c8287 0x424086885c865b)) (q (w 0x7e60fc80728767 0x21e20eec1dd00e5 0x16d403543c58a36 0x32c22480ae87c7) (w 0x68c107828d0d3a 0x7fc039407780ee 0xa364c1807283ff 0x27b220cc45d07cd))))) (q (q (q (q (w 0xdee2e8837b06fa 0x108e0d383291149 0x190221cc41f0c8d 0x16fc4334445883e) (w 0x102450e44499132 0x107468e44098d02 0x90e147824288df 0x33a221c4d10885)) (q (w 0x170445c4027804e 0x6343b540cf8b6e 0x123e0c68644891b 0x1ca251c3af0255) (w 0x129616881df83be 0x382047c695011d 0x1454343892d0be6 0x116c23185530a1e))) (q (q (w 0x2b8c5e940e18ab2 0x6341788d3f125a 0x13cc27680010953 0xc64002834301c2) (w 0x205c0c68813061e 0x15d405b880d156e 0x38655683150616 0x1b0c00387e90389)) (q (w 0x1fe45ac86f5125a 0x13cc56c83cb008a 0x9d4315824b09da 0x7121a1c4650c62) (w 0x13cc5ac892d0d86 0x134c1bd43cb89da 0x3b4398437b8112 0x1a3c62044b58352)))) (q (q (q (w 0x7f60fe807289bf 0x26c06c85c50c75 0x279c189409b80e6 0x13ee04d85d081b3) (w 0x101c1eb837b00e5 0x18dc27d840107f6 0x13ec20083fb080e 0x141e2df871286f7)) (q (w 0x14361b8870f0091 0xa4c4c284870039 0x174428687290d2e 0x72286c0730e4e) (w 0xbec0c182a70d46 0x1a24393837d1b02 0xfec20383d70ba2 0x12b217dc4fb0802))) (q (q (w 0x16243b4834f055e 0x1bd459087190836 0xe1457b89a71782 0x1cc420dc29f122e) (w 0x119c39c81970106 0x12b406e80e306d6 0xfdc37a87190ed2 0x742468541134e)) (q (w 0xbec394824115ee 0xe14039850d0e56 0xdc438780a10e26 0xdec2838727006a) (w 0xd641eb401d8a8a 0x13ec20083fb080e 0x132a041c01d0ed6 0x13444a58c3f01ee)))))))) (q (q (q (q (q (q (q (w 0x12d439480830e56 0xf5c1be801d0ed6 0x13ec20083fb080e 0x10041fd8407100a) (w 0x154132401d89f6 0x20e01a887e80ab 0x13ea132c48b08fd 0x359c00040198032)) (q (w 0xd660cb852a85f7 0x2c921b8c1971831 0x13440b4437b8a7a 0x1de005807682d3) (w 0x24021bec5bf0d9d 0x67c0db43fb8baa 0x10060758b6a836f 0x6e20e2c2070389))) (q (q (w 0x1a241b141b98b62 0xce62df8338840f 0x279a1b1c5b50a45 0xddc19044078ba6) (w 0xaec4bd8a9a8643 0xa1e143807286ef 0x1ca144c28900e5 0x71c039428b8516)) (q (w 0xa461488072838f 0x1ca149c29300e5 0xa54039447f8b8e 0xa061408072852b) (w 0x1ca043c08700e5 0x1f403940898112 0x1e603c807280fb 0x1ca036c06d00e5)))) (q (q (q (w 0x20403941db83b6 0x7c60f880728103 0x1ca0fdc1fb00e5 0x7400040738402) (w 0x8061498072803b 0xf9e269808907cd 0x202417981df11f1 0x123606e89230572)) (q (w 0xbcc3b784a515e9 0xae606e81bb0572 0x12d640081df0e51 0x80a20cc0890831) (w 0x2ec28041238246 0x140619986fc89f7 0x211a283c6530b05 0xd4400e450d839a))) (q (q (w 0x145a017c02f0a2f 0x2240ff451780fa 0x148e245856e8a37 0x721cec39d01b1) (w 0x14745ac452b83be 0x12aa298c5590aae 0x252455245078a0e 0xfe425887bf10e6)) (q (w 0xd1415a45638806 0x7540fe86d10376 0x9b413a82eb039a 0x31b41a78bcb1412) (w 0x15e618a829f031a 0x43c0988b8319ed 0x4b22c0c08909a6 0x11741f445838112))))) (q (q (q (q (w 0x14d411645858112 0x1626344897c845b 0x31a2c6c1e114cd 0x72026c0cb009a) (w 0x31e06a81330216 0x32c0ed809509f5 0x244a27dc29103f2 0x167e29681e114ae)) (q (w 0x12c42cf88450ae9 0x2dec431459f93aa 0xf8e2cf852d07c6 0x1c1c296c0f10039) (w 0x6642cfca5d14b2 0x7cc60145a1821e 0x131a0f9c10f0596 0x3dc287864d1566))) (q (q (w 0xca447989410ce2 0x44c16545bd8bea 0x79408a411383be 0x16b40fb85c113a6) (w 0xbc463741e58c42 0x17161d781328b7f 0x20322e3c0eb19f5 0x172607b810f0dfe)) (q (w 0x173608780890261 0x254c0cb827f0e99 0x203462985828b9f 0xdec5eb846e8ba3) (w 0x16d4044889b076a 0x4ec06d446f8b5a 0x178620f86668277 0x16961dc81e30b49)))) (q (q (q (w 0x3122f1c4890189 0x1cc1f580570852 0x120c1fc845d052a 0x17ee49a834e8853) (w 0x6aa03ac45d00e9 0x7344f744298852 0x17d43bd88df0a1e 0x183614a848e8bfb)) (q (w 0x1dca311c93317f9 0x2d9c470462798e6 0x24f431346319282 0x112c31f462781ba) (w 0x18de0f085168897 0x18ee0f0843b00e5 0x248a03bc09300ed 0x24ea014c02b0052))) (q (q (w 0x784168402b820e 0x190e2478c308127 0x5dc322c171069d 0x178232cca6d11a6) (w 0x34742f48641040e 0x1ea45cd860b0a76 0x12fc1f245e18c2a 0x1e643c943e587d6)) (q (w 0x37407482fb0ee6 0x12fc16481ea897f 0x21e4164c899070a 0xa8c3d482fd0c2a) (w 0x7c60f886da897f 0x258c335c3c30999 0xb440ef81e107c2 0x18b42f582430856)))))) (q (q (q (q (q (w 0x43c14983670176 0xf8614989848487 0x178212cc33304b1 0x3694341442b8876) (w 0x162468e853b0dbe 0x1dcc05286210f52 0x140c48f8a908bc3 0xc4c433466d8a76)) (q (w 0xd1438b84810bca 0xba44d788490a66 0x10342f4894710f2 0x1b8448b866d1a3a) (w 0x1dcc2f0880d053e 0x29431087a91086 0x10ac44d8573104e 0x29bc43c45e18546))) (q (q (w 0x123c1278ad48cdf 0x17cc14a87cb11fa 0x17a42408d1f0c96 0x14ec4e7424f88ba) (w 0x176c433824f1a3a 0xfd407483850542 0xbcc337880d0482 0x29444e88990bc2)) (q (w 0xa8c215889b10f2 0x5400c424f904e 0x10941cb400f801e 0xf0c0848a82802b) (w 0x6426984e48033 0xfaa1cbc58b0a76 0x10963d683c30112 0x134c215c9b9095d)))) (q (q (q (w 0x1d9c074858b084a 0x309c41044259046 0x208c074842508ba 0xe5c5848001083e) (w 0x12cc3b384eb1052 0x17a42224397814a 0x182c21d86df1612 0x29400a83971056)) (q (w 0x81c3334015803a 0x10ec36f8b090bd2 0x12ba1cbc0a50c16 0x3a400e842506fe) (w 0x1096411876709ea 0x13d421284810855 0x184c4d7876701d2 0x17a441580a5040e))) (q (q (w 0x552212c8230002 0x23407484f5030e 0x18e44d7842f0ece 0xba441185e90c26) (w 0x5560748c32811b 0x2bdc003831107ed 0x4dc0be8add01fe 0x23940f688bf01b6)) (q (w 0x1d040c581550ece 0xc2c11986470912 0x1334287808d0d02 0xf0c1ca89b90212) (w 0xba4212845d1042 0x17a400088230cce 0x207400e80a5081a 0x20ac2b985b1105a))))) (q (q (q (q (w 0xcea046c829072e 0x184c00c8c65139e 0x14ec36f868309d2 0x541cb808d1612) (w 0x56007801d014a 0x2bdc0de83111641 0xe142b986bf0d5a 0xdbc33e82a6811b)) (q (w 0x11745ee80db86ce 0x107c14986470c96 0x3c02885e90cce 0xf6c5414137802a) (w 0x117432581090c32 0x2e3414785eb0032 0x4dc00d853b13ca 0x3c052801d002a))) (q (q (w 0x3dc3998682802b 0xe4403f81448033 0x14ec26184c10022 0xb9a00cc0a50032) (w 0x1a0c028878f0286 0xc4415e839c80ff 0x15cc47e81d5011a 0x20ac41188211372)) (q (w 0x103403f882d1052 0x1a0429d85f30022 0xb044fa830b0d06 0x29400780190932) (w 0xa7c002801f001a 0x2041f2400d81ee 0x1fe62c839108ba 0x2064b280a50cd5)))) (q (q (q (w 0x29429d807f0021 0x365c1888c2080ff 0x175a046c5730626 0x27ac2d1413785d2) (w 0x50e30582bb0876 0xc24333843b0889 0x142c1cb41458bd2 0x1eac0a189d9028a)) (q (w 0x10e433341438c16 0x17a40a18051171e 0x29430586df002e 0x2cdc28f8954828b) (w 0x61c2b989c50382 0x7b627a85d682fb 0x2004119c4b51a9d 0x2d0a147c00b0026))) (q (q (w 0x103424085e51372 0x19b44d780170a66 0x6f41a287670e2e 0xaec4d088490f16) (w 0x10433382e9051e 0x51441588f5103a 0xa3e00780a51052 0x2e1454882e509d1)) (q (w 0x17a400b853b0d06 0x294007828f0bd6 0x1b4412a88b4851f 0x175c0a082ef0d4a) (w 0xa7c4918401037a 0x5f2153c0e90ae6 0x13ac259876701d2 0x23d44168041051e))))))) (q (q (q (q (q (q (w 0x29441481451056 0x13c38a4145801e 0x2c49980171506 0x4e31a86330026) (w 0x6fa027c13706cd 0x1f40e541378606 0x26b40e6807303f6 0x5f4185804e82fb)) (q (w 0xf843c0843d09ea 0x4dc000881b0876 0x1c431b404f8526 0x221c02781bf8c76) (w 0x112c692404f8526 0x145c00e828f945e 0xaf6038807d0252 0x2a8c3ed81f10485))) (q (q (w 0xb4408783e103b6 0x7c60bc810f078e 0x90e43a8c271161 0x1174044821f0405) (w 0x421e84f50486 0x221c1f087810526 0x13e02781f11036 0x87e21d81dd0859)) (q (w 0x1ca121c45d1555 0x13241b78bff0252 0x23cc07b82871506 0xc2c40b89ad039a) (w 0x1a0c2ee822f0c2e 0xdcc29d86df05fa 0x13ac1d541298002 0x83c2f78287167a)))) (q (q (q (w 0x5543be42e78002 0xb9c05a83690332 0x309a0aac3850002 0xc143be84f501d2) (w 0x22b409485ab02aa 0x6c00e41298002 0x13fc00bc011002e 0x14d4561401b8a0a)) (q (w 0xeec26884c482ab 0xa0413042e78a6a 0x90e22e82430c82 0x6a440442618bd2) (w 0xf62140c82301da 0x159c0088a910842 0xb42888a730232 0x185400d80b709a2))) (q (q (w 0x1e413440118a6e 0x1adc5ea40798016 0x2e12134c00f027e 0x5a42d541ad835a) (w 0x1dc117430386e6 0x3d40b48511092e 0x14dc302844309a2 0x3d6221830280ef)) (q (w 0x212c50e8479002d 0x182c428843b0526 0x4c0f781fa82d3 0x14dc5c686b30476) (w 0x31dc612800f04ba 0x122c14986490c26 0x5dc461401388ba 0x269c5738bfb0dea))))) (q (q (q (q (w 0x230a0bbc18d0a82 0x2fec37a850f13a2 0x6344d38ae70a82 0x44c49e877283df) (w 0x2ac413b830b10a6 0xf52089c74d091e 0x203c4f1838d0692 0x202440b89c908ca)) (q (w 0x7dc4068801100e 0x72117c4b10d8a 0x21ea11dc07100fa 0x1ef423684310796) (w 0x353c1cc863f039a 0x15642ab850f099a 0x43c54d8223091e 0x97613c81f70c0a))) (q (q (w 0x2b140e0800701b1 0x27e46cb8bc1074a 0x275c189818b186e 0x20c441487411372) (w 0x9e412e88231042 0x15c060425d83ee 0x80c03982390dba 0x1e6a181c3af0512)) (q (w 0x1d34089838508d2 0x219c41388a11132 0xc0c0fb825d10f2 0x976302810f1536) (w 0x2042188cad103dd 0x972117c0a7045e 0x12c436280a70b96 0x15fc4cf425d845e)))) (q (q (q (w 0xc6418780030aee 0x1bb4315862f19ca 0x1bd436985f31186 0x136c279851f03de) (w 0x11940c6855917f6 0x20ac45b886b10fa 0x29c0fb825d1136 0x14aa12ec4b10d8a)) (q (w 0x21ea0e3c2d1038e 0x1ef4456886903de 0x19ec33c84cd0732 0x29c6a782cf039a) (w 0x143c5d241ef821e 0x20a411a846513ae 0x7bc41188211062 0xabc20341ef821e))) (q (q (w 0x9b4538835500ca 0x6ec0cb82030e9a 0x9046cb8c050ee6 0xe142b98313071a) (w 0x219c41388a11132 0x7dc2e581ef10f2 0x1d42032c2bd0306 0x13d43bb81970622)) (q (w 0x21ac43e84650ab2 0x19444d882b116e 0x1b14117825d0306 0x19605381f70962) (w 0x3c42ac8c170869 0x4bc181823b04f2 0x6343028a9b0266 0x1fac136885283df)))))) (q (q (q (q (q (w 0x4d401c80f30406 0x42c083823b003a 0xe62e5818d03de 0x27a44318a6310ed) (w 0x362083c1970fd6 0x21dc39783890082 0x305c07980f110ca 0x37413c81ab087e)) (q (w 0x1fac4f482b881b3 0x36414481970406 0xa8c3c684d70262 0x224c1858a1281b3) (w 0xedc13c8c17059e 0x15cc59d80d9075e 0x1e343028a9b134a 0x21da06cc1830546))) (q (q (w 0x305c44988650622 0x41c1db8279087e 0x1e3405380d901ee 0x15d401c85cb0546) (w 0xa8c3c6811d09ae 0x40fb80650073 0x77c03681f880cb 0x36664a886c80db)) (q (w 0x1bd4341830b1185 0x2fec4d38ae70a1e 0x205c083c18d0a82 0x19440088071012) (w 0x42e25886c5014e 0x2ecc0f7c44d0999 0x8be11a850f0cfe 0xa2404a86dd1611)))) (q (q (q (w 0x1d9c3a086ef075e 0x8bc0c181870316 0x84c10783730c0a 0x8d61d78c0e845f) (w 0x2c1c2d58757053a 0x15043be892d0dde 0x29c302810715ce 0x269c1118213041e)) (q (w 0xc4c583874e84bb 0x22dc590892d032e 0x2b9c2a0825d0efa 0xdcc05389a7020e) (w 0xd3c17589e90446 0x287c185835304da 0x2b9c2544107841e 0xbac4388b1304e2))) (q (q (w 0x29c1a78353020e 0x41e1078a1f0616 0xebc0cb80950db9 0x284c37787490b56) (w 0xbcc13688830ede 0x6341a78353020e 0x84c50f830b045e 0x42c0878a9b041e)) (q (w 0x1b1403283730c0a 0x7bc33f41078962 0x1dcc3778d1d0a7a 0x84c50f830b18ae) (w 0x20340878a9b041e 0x18141b98107104e 0xe60fb803900ca 0x128a032c6f51185))))) (q (q (q (q (w 0xe4000410781ba 0x2024035880a8073 0x7be1a383f68217 0x2b9c2a08d3f07ed) (w 0xaec0028bcb0386 0x3142117c9a7053e 0x1411788b702ee 0xbac25441778576)) (q (w 0x2f2c5898ae7045f 0x2b1c4358871069e 0xa7c15d800502ee 0x5de0c681f701b2) (w 0x18ac27e85930171 0xbcc69f8ac50a2a 0x70c2a08bfb0ab2 0xaec0028a09031a))) (q (q (w 0x220c232829f1796 0x3640bb886310fa 0x129c1b540b983ee 0x8c56c417781c6) (w 0x3e412ec6ab08e2 0x212449182d701fe 0x150427a8b5902ee 0xaec002855915ce)) (q (w 0xfda14ec465053e 0x13cc0bb8ce70bee 0xc7c0b9824d09da 0x119415d800502de) (w 0x5ce42480e30342 0x2d64126c5f70881 0x5b40b880070a9e 0x21240b988f30fde)))) (q (q (q (w 0x5ce23282bb000a 0x8320d7c227035d 0x2d62106c31f064a 0x276a113c4ed04ba) (w 0x2d64238822702ee 0x3e42a784ed049a 0x23cc3f7816d02e2 0x61c0b981af041a)) (q (w 0x119415d8005053a 0x20ac410883102db 0xe406c80b91046 0x114c2ac40b983ee) (w 0x126c1cd83d481b3 0x248c25784ad0046 0xaec00280eb0052 0x197c31483d482e7))) (q (q (w 0xd3418983850672 0x363c03481c507e6 0x1abc35e86d11186 0x3e434f86a50d52) (w 0x9fc0ea88f30b7e 0xaec0028a09062a 0xa7c1fa81731796 0x219c41388a1035f)) (q (w 0x2e444e88791136 0xe6000803903ee 0x203c4e48af70119 0x2b6a05cc6211022) (w 0x13ac6a785530c7e 0xc2c1a782e90cce 0x43c54d85eb059e 0x71605286890136))))))))) (q (q (q (q (q (q (q (q (w 0x71440389a70171 0x2cec15640b9814e 0x15cc18983851846 0x223443289a71116) (w 0x1ac05386210172 0x12640c680390002 0xbac2a0892c8173 0xd3c2718353048a)) (q (w 0x1a0c185826f135a 0xf7425c850f09b6 0x8364d38689014e 0x65c113cc67002d) (w 0x1d3c3368295075e 0x1884137841b0eea 0x29434482bb014e 0xd3a106ca6f041a))) (q (q (w 0x5c4a382e9158e 0x294106876d0cda 0x83653786890576 0x834432841b1115) (w 0x9bc03580a70c42 0xebc113420d8002 0x83401c4227852a 0x19b411340b98172)) (q (w 0x12640c680b8841b 0x6340e288088173 0x89e26e8296838b 0x13f418681530fd1) (w 0x245c113892d0dea 0x2a5c5a14153853e 0xd3c1a983c905d6 0x1a0c2f9830b11fa)))) (q (q (q (w 0x15642a9850f1652 0x2cec1c186e102a6 0x21fc310887b0ae6 0xa7c5e586891076) (w 0x8343b741538b72 0x60c0ca81930e92 0x2940e282bb02a6 0x218c01c86890002)) (q (w 0x75a0a9c0b910fa 0x280c0dc8a9d0e3e 0x19a42ae846d1346 0x6e62dc83a10c42) (w 0x65409983af0e91 0x265407b81b90306 0x16e434488770742 0x20220cac87711e2))) (q (q (w 0x135c0ca41b991e2 0x218c43e803902a6 0x3400a40b98172 0x43c08680011002) (w 0xe0458483991506 0x20a457b808d081a 0x188434480a51372 0x16e43c6881d0072)) (q (w 0x2e441088231056 0x23622b8216801b 0x93a05cc0d90a9d 0x1fc42dc81538d12) (w 0xe4006889b10ce 0x1344345834a801b 0x6141aa40398a6e 0x10542788c0503de))))) (q (q (q (q (w 0x9042eb86550542 0x65617980e907ea 0xe1418985df04b5 0x1a2c0ca87eb134a) (w 0x1b1401c85751126 0x29c006803503ee 0x224c44781ae832b 0xd40fb81950072)) (q (w 0xe44d84195801a 0x4720cac00d032a 0xe600681950072 0x76428484470ad9) (w 0x65629b868b058a 0x6be3458509036d 0x11342a2890912dd 0xd443282c503b2))) (q (q (w 0xe6000800d0072 0x32404b80a90b55 0x270c248404d809a 0x2a634582c5016e) (w 0x37462980d70259 0x8ec53988091092 0x4b629b89bd09a2 0x60c0cf8ab10e91)) (q (w 0x1dbc05b81950616 0x4441812d05e6 0x4b600680391046 0x34b464481c100dd) (w 0x195c32982230562 0x3ec08086591536 0x864404899501ee 0x21dc1d0883b0d16)))) (q (q (q (w 0x7dc43e860500df 0x17e468940fb90c6 0x268c0808b171406 0xbac3458219132a) (w 0x21fc0fb80fb05e2 0x218c43b83a11106 0x208c096800110fa 0x5a01cc00d0072)) (q (w 0x8f4268869b05be 0x14dc53940fb8a6e 0x3ee07d8038825b 0xe405f819f801a) (w 0x199a0dbc00d006a 0x1a3c05285eb0036 0x8841728c46838b 0x23c0e28613002e))) (q (q (w 0x71605b81d9014a 0x344a0ecc035017d 0x280c17882eb04a2 0x268c0378101162e) (w 0x21fc3d08001132a 0x1a3c43b83a10b72 0x21f40cf88770206 0x3401c81b710c6)) (q (w 0x3407d89b08073 0x2d41b4400d8072 0xcd41828199050e 0x1c843b240398d1a) (w 0x203440b8465074e 0x186c13189de80df 0x3ee29f8cc30666 0x1be302803900de)))))) (q (q (q (q (q (w 0x3ec4034101801a 0x5b207dc00d0202 0x4063b9877d0ef2 0x26b414381cd03f5) (w 0x2c4418580b50b96 0x220416441038002 0x6ec081850f0a7a 0x3a43c5892305d2)) (q (w 0x40fb83410202 0x40630280390d1a 0xbbc17a88c70dad 0x61c3c585910ca6) (w 0x1a643b6832d136a 0xd04080886710da 0x40fb80fb014e 0x40600686050072))) (q (q (w 0x21ac3bb81870539 0x40444d88b71166 0x7dc30283410072 0x3ee07d800d0002) (w 0xe9407f81d511c5 0x14fc18281748203 0x14020cfc3330d1a 0x1a441d381b780a2)) (q (w 0x150c613880e83ab 0x1a4419a80010a02 0x26c19a81d500a2 0x3407d86910526) (w 0x1a440db880c83ab 0x1a440db8806841b 0x26c006820d03aa 0xf242c341b781f6)))) (q (q (q (w 0x13d4257855905f2 0x2c84189877501d2 0x88c57389a70a82 0xd9c1b780b50306) (w 0xc2c3f786910c42 0x756348805106ce 0x8363bb8a8b06ad 0xbbc434838b1461)) (q (w 0x2b9c42484af0d42 0x21b42bd876d065a 0x60c10681d103aa 0x88c18589ad06de) (w 0x1a440288367016a 0x226427582a683a3 0x226c43385b90c5a 0x1fbc0e88609113a))) (q (q (w 0xdbc18580b50346 0x40db805106ce 0xa4c04d8335014e 0x26e00680fb0d22) (w 0x3ee54d81c70405 0x3d20dbc05104b1 0x746006809b0d26 0x74400780510389)) (q (w 0x36a04dc00d0136 0x2d41188237089a 0x1a0c081867f1766 0x1dbc0c38bfb0a1e) (w 0x220c3d0868d0072 0x3404d886310f2 0x8c010892281b7 0x1ba010c02915b2))))) (q (q (q (q (w 0x26c431800d01b6 0x18b4529874880df 0x1441b786d50346 0x61c34887a10cd2) (w 0xa4c3d083350ede 0x218c006806f0d22 0xd04140809b10f2 0x264a037c09b001a)) (q (w 0x6644f9409b8332 0x222443283f1050a 0x3433481f700d6 0x16e443340db80de) (w 0x16601a80588207 0x341a080db0c42 0x61c3b740db80de 0xf1404d8bfb038b))) (q (q (w 0x21e4015805b003a 0x20241e6802483a3 0x11941e9806303a2 0x962dc83a110f2) (w 0xb84677849f0cc5 0x61c2a086c1151e 0x3c19a876f078a 0xe8443c883b10fe)) (q (w 0xa4c34888630b72 0x21f443b80251106 0x3426b80db10c6 0xd4140402580de) (w 0x341a0802502f6 0x233c00e400d80de 0x134c012ca5101aa 0x284c070835480df)))) (q (q (q (w 0x65c39f80d584ee 0x36e40b880d0306 0x155c39f84550099 0x24cc263850f186e) (w 0x186438180f1003a 0x205c269800f0b06 0x3520e8c801031a 0x143c34340d5831a)) (q (w 0x30403c855700aa 0x2c3c048845508ee 0x7440868109003a 0x156400818d0112) (w 0x9b41aa80e106a5 0x63406a873f00aa 0x205c40089e90eca 0x20044f4876501b6))) (q (q (w 0x1c4400b4055901a 0x1e634480a50cda 0x20344f4876500aa 0x156007800d1002) (w 0x25fc00e850f176d 0x30626980f101e6 0x20c4060875f0ecd 0x188a060c183104e)) (q (w 0x134c2e680f101e6 0x36e269879e81ab 0xd4c1a78271045d 0x36c50f830b15ce) (w 0x27a406a877d1626 0x2245af8183014e 0x2a6c107800d09a6 0x44a06dc00f021e))))))) (q (q (q (q (q (q (w 0xbcc2fd40e1832e 0x36c45080e10ee6 0x60c2e6810f0182 0x34269808916be) (w 0x3c421487b48183 0xa2c09181c7167e 0x2a6c30c80c108ba 0x1540878b5f0b9a)) (q (w 0x342698089001e 0x132a02ac4b10d8a 0x45c07880f31266 0x314c09840c189a6) (w 0x3c03784d30182 0x24b42f98ce681b7 0xc2c192831f0d0e 0x30409880f711e6))) (q (q (w 0x2b9c287851f08d6 0x20c44bf87411626 0x60c05384d3105a 0x36c007806f032e) (w 0x30602a800d0112 0x2b9c589822f069d 0x2f2c3bc818d062a 0x29c537877d0eee)) (q (w 0x1b8468140db853e 0xbd41778029118e 0x1e2c0a084af0ca6 0x1d9c07484f5136a) (w 0xa7c416882b1062 0x15405380c101b6 0x174446786268183 0x228453787730b9e)))) (q (q (q (w 0x3426980c1104e 0x30602a829f0576 0x36e0dd859d0da1 0x38615d800f00f1) (w 0x3e46c7838d0d51 0x23cc3f7834f0c7a 0x1de45e5818d062a 0xa7c0538a6f0eee)) (q (w 0x6403f80808227 0x44c5a88145002a 0x154006866901c2 0x3040a980c10c42) (w 0x17406d81fc802b 0x23cc3f781cd01f2 0xc54504827304da 0x2f2c45e875718da))) (q (q (w 0x662d6829f0b6a 0x6445b80cd0ea1 0x29c044806f032e 0x313c5378c1d1582) (w 0x6423788a08033 0x16c431e401989a6 0x23d414f8a6f0eee 0x6415d800f00f2)) (q (w 0x560068055002a 0xd5200cc45b17a5 0xc6418784a903de 0x2c4c00c86f51186) (w 0x6b202acae7014e 0x249c00b853b0a06 0x17634480a50b12 0x6a03fc1cd03f1))))) (q (q (q (q (w 0x1a3c6168081814a 0x5410d80c18a6e 0x24d463c4015801a 0x43c06a876f05e6) (w 0x35c39640d5801e 0x2024629884901ba 0x134c09940d79046 0x65c13f874881b7)) (q (w 0x2024441882301b6 0x202462983c10ede 0x208c43c808901aa 0x1dba06dc015001a) (w 0x208c00782f300f2 0x36c41180d501ae 0x35600a800d10f2 0x208c06a84cf0151))) (q (q (w 0x4fa054c015001a 0x3405482f311fe 0x5606a80151046 0x54245808109bd) (w 0x5600680d5099e 0x223c040c18d00a9 0x356449806b0153 0x47206bc06b1112)) (q (w 0x35c06dc3ef0b6a 0x1a045da888a81af 0x9b4185868900e6 0x11740c68355069e) (w 0x181a070c08900d6 0x363c69f86f10e4a 0x6342b98bc31676 0xf1c33480e11116)))) (q (q (q (w 0x223400680d70c42 0x35e0358889111e 0x4742d880351115 0x31a06bc01501ae) (w 0x13540cd808914a2 0x3865428a1e818f 0x31c3f58c570616 0xeda089c68b001a)) (q (w 0x29bc13f87eb035e 0x3426a81130216 0x44e0ec80351126 0xd408985b11115) (w 0x26c400a80d7023a 0x2abc40440d7802a 0x30c0238d128227 0x104413a830f0f96))) (q (q (w 0xd541a78bc30c4a 0x6740c68c170bce 0x4ac24682d0808f 0x30c11380f70556) (w 0x11c3a48411032e 0x52460b83cd0bce 0x15cc044883b10fe 0xe8a023c809033a)) (q (w 0x64c41d887f078a 0xd545e1827510f2 0x1dbc0c982f318f2 0x11e5578879008e) (w 0x199c06185eb1005 0x179c59d84eb0822 0x1dbc493818d182e 0x45e344883b10fe)))))) (q (q (q (q (q (w 0x1a0403985f3058d 0x31e4429830b04da 0x3c08b819305e6 0x117408986890ae6) (w 0x21f443d80471106 0x21dc006808910f2 0x11e06b80151046 0xedc13b80751105)) (q (w 0x23641eb8571034a 0xd54185826d0a52 0x1fac179818518ae 0x9945578809018e) (w 0x135443b868b079e 0x5406b8823001a 0x35c43e82a9008e 0x6ec03f40158002))) (q (q (w 0x22a46148a8704da 0x11e2e985d515da 0x1d60c182e917cd 0x1be044819900dd) (w 0x1dc43a584f50759 0xfc40cc807f8346 0x2c140f440d78546 0xe9c0c385530d1a)) (q (w 0xb5a089c765101a 0x1a94424892301f2 0xfdc37c86e1000e 0x2b9c00c838d0ae6) (w 0x45e589829f0eea 0x126c28782991599 0x26d435082ef05ea 0x45e58981170f16)))) (q (q (q (w 0x4d407b80dd08f5 0x1a3408b81830266 0x22402384d30682 0x17ba08bc015001a) (w 0x2d4153801709d6 0x1a340ba86e106e6 0x1e2c582857305d2 0xa7c08b87731132)) (q (w 0xf1c2ca80470226 0x2242698665000a 0x11e006801500de 0x2c4459b830b0fdd) (w 0x13d4287851f0382 0x1ad43bb88811246 0x226c4598811114e 0x54006806f008e))) (q (q (w 0x19a4332806b01ae 0x5400683c70b2a 0xd407a817a808f 0x11e00a80470d26) (w 0x382037c2910e6d 0x11c00a83330d1a 0xa440438202808f 0x11e0238000810f)) (q (w 0xe206bc19f0029 0x1a92070c0150c0a 0x24b437c82ef01be 0x61c00c8b6515d2) (w 0x1dbc0728815037a 0xa7c46386e101c2 0x16542da883b10fe 0x21ec2b9800d078e))))) (q (q (q (q (w 0x54023887910fa 0x37c06b880881bf 0x30dc3a440d7808e 0x43c4e7898b0a1e) (w 0x30c1d440e189a6 0x3dc54f84bb096e 0x21dc2ee893b0a1e 0x35c3b7887f01c2)) (q (w 0xac02d801d003e 0x542ca80df1012 0x21e443e800d078e 0x11c1a08281008e) (w 0x141a023c001002a 0x203c2ac845516f2 0xe9c0dd818719fa 0xcd410185430eca))) (q (q (w 0x3422e880d0112 0x5402386910526 0x2644161405b801e 0x1cc0dd81cd1246) (w 0xa7c04484d30406 0x16c14980c388ba 0x16400a8047001a 0x5402386210682)) (q (w 0xac08780fa80b3 0x3c0db402b8112 0x5402c80470d22 0x2b40d4801280b3) (w 0x11c348800d00b2 0x30c0064013802a 0x202400a80470526 0xf1428640598026)))) (q (q (q (w 0x21dc02dc08900e6 0xa4c006845d00b2 0x4c4048015008e 0x4c00a83410502) (w 0x11c348800f036e 0xdf2006c001002a 0xe3456c83490686 0x205c406880f1392)) (q (w 0x1440388131002 0x15414e88208027 0x9bc040401584de 0x127407c80d2808f) (w 0x1a4358800901c6 0x2b640a5818b008a 0x20a40b9846519da 0x5402388211372))) (q (q (w 0x106a004c26f053e 0x21c441888ad031a 0x10aa004c26f0012 0x5607489e909ea) (w 0x33840348459066d 0x1a7c67d86f30d5e 0x10c47980f90d56 0xe34504831504fe)) (q (w 0x219c41388991142 0x2600a80088087 0x12c42c580430b5a 0x142d680130b5a) (w 0x205c040880c8027 0x1e7200ac8131002 0x70c12287ef09c6 0x28240c6831518da)))))))) (q (q (q (q (q (w 0x1466a80088087 0x189c0954009802a 0x169c07b83af077e 0x9fc0e688f30e9a) (w 0x173c14f8a09062a 0x209c53787731142 0x3400980150012 0x4e5ec810a8013)) (q (w 0x561f780350151 0x11e00482a30012 0x208441885c10f19 0x26004804700b3) (w 0x34023c1e11a9d 0x34023800880d3 0x335403580d48013 0x2600480590546))) (q (q (w 0x34008c68b0021 0x86443240598012 0xd402c801300d7 0x3cc20940138012) (w 0x199c0cd82d10cc2 0x1fac4ae80851402 0x222c1c282410d16 0x1644d888651126)) (q (w 0x2401a801303c2 0x16aa004c00d001e 0x134c5eb837b083a 0x4e1da847f0112) (w 0xa8a02cc00d0012 0xb3200ac059002a 0x146c0398231121a 0x2a60f0847f0112)))) (q (q (q (w 0x5602c80151361 0xf3c0cd82650ae1 0x1fac345895d010a 0x2a42ba829f07ea) (w 0x242ad889309aa 0x26c400a8035001a 0x3400480150ab6 0x287430684088013)) (q (w 0x29434486df002e 0x3421d860b002b 0x7842d140598012 0x50c36f8b088187) (w 0x18843348b51014a 0x2400780590c16 0x11f402f4059801a 0xf743a582950c92))) (q (q (w 0x2194344867f0a1e 0x10ec30580351112 0x17e02c8009001a 0x2df2069c1e116f9) (w 0x34c40589ad039a 0x3401a87ab0616 0x26c402c800900be 0x121400b405980b2)) (q (w 0x10ec30580c280bf 0xbb401a806a81a7 0x1a0442c874a80d7 0x1ac1b6826d052a) (w 0x34c405868f0c16 0x2402c82ed006a 0x16417689b1001a 0x12ba004c00d0012))))) (q (q (q (q (w 0xe402cc543074e 0x1634004800f1392 0x2032035c009001a 0x24006806b0b1a) (w 0xd9c2f987f480d7 0x1a3417e80d597f2 0x37e0cc836481af 0x1401084651251)) (q (w 0x185409440218576 0x3861a0866916a2 0xb0c4d6816f0539 0x3e401040f5853e) (w 0x26b43f7802191e6 0x17b43a340fb8616 0x42e3b6832d075a 0x17042c580fb01ad))) (q (q (w 0x3c006800900d6 0x24006800f01c2 0x1a342e080d480d7 0xbf401c810a81ab) (w 0x3c03588710d1a 0x12fa035c009001a 0x219c45085c10d1a 0x4c004800d00d6)) (q (w 0x1fc1f8406b801a 0x222444986690072 0x1ac004800f006a 0x1b7c0e4801680d7) (w 0x1e9a03fc60b0d22 0x34007806b0876 0x4c03b406b8012 0x1ac056869302d2)))) (q (q (q (w 0x26000800d0012 0x182c21d8a1d00fd 0x2022035c2930d22 0x342c580690086) (w 0x24411887910fe 0x2a41bc886280d3 0x220c0dc8009001a 0x1a4411887910ee)) (q (w 0x1b1c41e40698012 0x13bc37c89ad0fde 0x2e400c830b16ca 0x2afc23280d5030e) (w 0x21fc2c5801310c6 0xbf444188791076 0x163440480390ede 0x24007800d00d2))) (w 0xef 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,807168341448901064183173947460),(2,1491011),(3,15089819494550180372486),(4,17113751637),(6,17114644601),(7,163),(8,1148549861878800599),(9,1148549861878718665),(10,77077913403060407588544577),(11,14631420108),(12,62128917176352),(13,15101305038),(14,9798992004),(16,18777455063629803637337484256119939078),(18,7969961824274068250760),(19,3099219652964123844614),(20,37936842579973),(21,631419545666086870026049421474),(22,15101255873),(23,7932924201697455186054),(24,2576128492272010140842450311618589),(26,712789),(28,140200685879453),(31,62126769553425),(33,3911169164119093207093),(35,15503909047),(36,572015433302425665),(38,4868318109604165922084120947654791),(39,42540448193911442171630455758047281249),(40,1148550409084182690),(41,126458937974886),(42,34156065550752798072021024),(43,13825794191),(44,55011880613512522492198965),(45,70125962584313801975955511),(46,9408924963311849848989),(47,1085491219885859022),(50,18777495598732707710884520403392700448),(51,17614096571489056502151213941864431622),(52,9408920464660628447285),(53,1148550411634532545),(54,824255499839086727),(55,869299194304897169),(56,1122439),(57,127555161342088),(58,103915728412737),(59,9408920464662171951157),(60,631422265749181002391869472925),(61,572010485164662857),(62,1122437),(64,4169441595550878670901),(65,876631),(66,1013431426018582593),(67,1044945627421900945),(68,1646729),(69,869260704485023798),(70,53332488609865),(71,132506252320956),(73,15503646870),(77,972883632921313413),(78,123708816728197),(79,572019281996005441),(80,80273342496881),(82,140203907539151),(83,67),(84,140203236335799),(88,68010194893611054184792209),(89,139653479661655),(90,140200686117036),(91,140202833797310),(93,869299743725289634),(94,554003234286264358),(95,1085491219616415809),(96,1148550411231879369),(97,130857454854327),(99,123708548505757),(102,508960088569339921),(103,126451421356105),(105,140203907670199),(108,3579096242847157248053),(109,8855473100950745194581),(111,869299194305052829),(114,454892702778236933),(115,572019281593229374),(118,15101075511),(119,1416262035549779929676059178658915905859698741),(122,18777495633400771540591255563085979686),(126,1143967637505220663),(128,468430990994759687),(129,8265042131474853978208),(130,32038895677780574146437148),(131,87970997739541),(136,999917328065290387),(138,9372026980913873535142),(140,1153045214363582679),(142,15436791910),(143,76773910835518750612914248),(150,140202833797303),(155,9445876986159729868973),(157,842259452048605331),(158,572010485164671008),(165,30239925477403),(166,680113367083835445),(167,418865005472260125),(168,69826371108911),(170,77380144799410672119767247),(171,9408875425917187055816),(172,72846340934460285912645768),(173,6715186865958013018134),(174,508960090381090833),(175,123709890871416),(180,9445881516150925041857),(181,633898146196754211056397844600),(182,18777495633402585372096583419812044853),(185,2292174759936174843790220100599813),(186,633902377990588229915770339516),(187,8295763047532366175352370523185173),(188,1144020420506026056),(190,8560081978297810346037),(202,77077876473539614255349917),(208,46733271146501),(212,15101075639),(216,127008023060627),(217,4058752127208774164559),(218,544759510679549847462585999500),(223,1085494518219202736),(225,53330676514871),(226,85768417214497),(229,11544076420),(231,571987392802971655),(235,1324087980348203014),(237,12282355879),(238,15503581351),(239,12282290311),(240,15503646887),(241,15503515783),(242,628933993000137848557329522742),(243,1044962121572868231),(245,454910297112125460),(246,3579051189256885346324),(248,42540448193913255892500367266639265904),(249,8486475169636829085879),(250,4685981958661636603942),(251,1080990367828877417),(252,96768164659336),(253,127555161342116),(254,1044931881714614408),(255,127554490237064),(256,1085495066498482312),(257,127555161325704),(259,77077913403062607148458146),(261,16108069005),(264,2292174754193703449684779915591684),(266,2576128488644162635727151382691858),(268,123709420019767),(270,69826370822199),(271,16175128751),(272,102266259734690),(276,2292184664061653044444680373518352),(278,1013432526134935672),(281,64986847178249627624800310),(282,7674638263316085186705),(285,1196169),(287,6087893975317026086985),(288,382843356084346909),(289,5192925804921273132636621099344073),(291,17614096554156082120668584334258864148),(292,144297005465474876941082745361102432223276),(297,30239925592079),(298,61026586763311),(299,38387453335714109019439118),(303,1035932929870848134),(304,633902075796026815506279932105),(306,123709689569481),(308,1148549861476065481),(309,127008090284167),(316,1080973871396167761),(317,4868310679546705705816975706038326),(318,110621398517234025747955790),(319,62126769496081),(320,15100182592),(321,1085473625820381344),(323,12953460909),(324,11879686289),(325,16174686381),(326,1085478024068251784),(327,69521204589664903401627795),(328,12953460881),(329,16174817457),(330,16174686353),(333,9371648620262064889941),(334,18777495633400771540591255563085979680),(337,15034138720),(338,571990141984759834),(350,8486470657789723418761),(351,572008833883758630),(361,2068969206398035638029838209662980),(362,7379400260851189121096),(364,9408852908468806017184),(365,508942495712141344),(366,1080984321119551632),(367,1085491220154351821),(369,963836847757901897),(371,127008694264015),(374,1148550411634614487),(380,32039928803546089866297350),(381,869283245211688981),(385,127554959966353),(388,864796144500572316),(400,2576145826152643252826559937437740),(401,8523595835),(405,69827176570927),(406,900805693891387464),(410,9445881489758954471581),(415,139650796011693),(418,14647097636781151133702),(424,118209782268051),(428,972863841242325125),(429,743140671451734045),(431,8486475169635620995239),(432,1085473625350619296),(433,55313042265361691200700503),(440,86321730297989),(441,9445881515601102069975),(442,1787980734951661572),(443,140200014872726),(451,72544072545535533589348484),(454,55531041890309),(455,2150173129678587115110931150110740),(457,13691846853),(462,2150190464163683073838761944072196),(463,58034195108494354491564085),(470,508960090381066257),(471,1187977),(473,118207634505848),(475,14362476560),(478,4685981958661636603974),(480,35737819324445),(495,72544146368541726703468748),(496,140753663172765),(497,7379269653164534194229),(499,1044953324540444868),(502,123709421002838),(507,15053020595190753755202),(509,277332120254960645426268094510),(511,262472305979671133941301526556),(512,454910295165779973),(514,70125999554385140944257157),(517,132506252288193),(521,100615448461398),(523,279805884492008677734298812444),(524,1085486270942593220),(526,8560262140434176327816),(529,9371815272689663729719),(539,13422485576),(541,16175145191),(548,1008916275814801504),(551,4685941425712012869679),(552,8523620411),(558,16175145161),(575,15638257865),(579,69825498619933),(586,572024230267854903),(588,126457259958377),(592,67103315980346163873636405),(594,12282151047),(606,118760477474949),(623,77077913344507014826090704),(624,572013781216280623),(637,4219219097729119114063711906701448),(648,1080985970856878212),(651,968374536339792006),(653,127556839063716),(657,72846340961486832418758792),(658,1144040757646008425),(662,86321663099012),(664,1010197459362789708318875598880),(665,9445881516151260446895),(668,16107044951),(672,53331616145440),(680,35738087759892),(688,4685981958661636489263),(689,8191322756456446361672),(690,69825498677328),(695,70126220946838673564442760),(698,14362787894),(700,315804635670733997298237165210281150177333),(702,70126220901794977823129734),(704,968384433085456504),(705,972888031169265812),(706,1085486271412379846),(710,140203236270263),(714,131954348261448),(716,100615448461396),(719,7969961814378463600790),(720,972895729965523101),(722,1071984270166794375),(724,7120988205187242467383),(727,1753208),(734,534855081420070523736198406197),(735,508942496181952557),(738,118757994446993),(739,2069016249328380483589571822632966),(740,8265109701963415289909),(753,72845344589564887233036424),(760,131957301805228),(766,534855083486272505822936105063),(769,572008835024666671),(772,106113677393948),(776,15503646855),(780,1148538315999994006),(782,1144046262788145295),(783,1013428127551529110),(792,534855082268683806469490794558),(795,1040449723704615046),(797,1085494516071661704),(801,1008885485730717744),(802,427877702889340951),(818,131956831363177),(822,77380661281220387833036957),(834,270246217769164845),(844,131948912115776),(848,436900846605959197),(850,1787965337157812228),(851,1035951067718557792),(852,1823994134176776196),(853,1842008532686258180),(860,1144046254264426591),(861,3350811),(863,3837377681477190885412),(866,7181353014),(868,9372026963314640625769),(869,3350823),(870,172881721430971722680908198335741566500908),(872,1783483730447679532),(876,2271773491464582780496249394085892),(877,77380624486820780614983845),(878,7637744768020833730696),(881,3350845),(882,70126220825214540153864254),(883,990895282651799685),(884,40047699431855784914469329817591414848),(885,69825498677277),(888,3318087),(890,14942340130748496445506),(892,14610298737421724516418),(897,7969898751339095310469),(900,132506252288157),(905,80273342496868),(917,1143994578694602878),(918,968384431541895316),(926,83021651173429),(929,972895729294057607),(930,54429382639636),(942,1013430327178879126),(949,1008886589873487968),(957,55313890842610679671480414),(961,1085495068646285488),(963,127008023060663),(964,572010484694515741),(965,382838957366747165),(969,77380107883386930619195540),(970,1080982121559285920),(979,9408924972660920164514),(983,1085494518890438791),(988,9408924968811891458255),(990,544992186539229222),(992,15053115179580162408514),(1005,106115154411670),(1009,17046683735),(1010,17047404670),(1011,549710362740045312775152074825),(1012,8194355953691415560143200380420102),(1013,14362574876),(1015,34088551882759),(1017,8052379083746471807875246555832326),(1019,572019281996030007),(1021,144297005627753963531376748892962293170180),(1026,119860593524856),(1052,47833118335026),(1056,468429892288651341),(1058,69824827285557),(1060,32989040254996),(1062,69823350931488),(1063,122602056712224),(1064,1148550411634614491),(1066,905311496569012357),(1070,80273342496888),(1071,141303418437728),(1088,53332622876701),(1103,572010483352510493),(1119,851280389426561052),(1131,122106193763037305243082784),(1134,69825297276990),(1136,4685981958661636407358),(1140,572024230469492798),(1141,69823350874141),(1143,69825297047574),(1145,34088551882774),(1146,1035933475532513344),(1149,1144045712428294318),(1156,119303454769224),(1157,141295700869184),(1160,1040450275608436886),(1164,8486403079601895841820),(1165,572024229194113079),(1166,14905446626656480772125),(1169,30240126828564),(1174,262470492037476332793191841836),(1177,7933005284632488460420),(1178,12282150975),(1179,972883632921428104),(1180,995401077208121372),(1182,1008892638194090080),(1184,572019281996005438),(1185,292763115857379348),(1187,1153054009516851357),(1188,119305065381960),(1191,5192853997446932932713457713127477),(1195,69823350833169),(1196,69826370871355),(1198,140203236532431),(1204,123705862881296),(1207,1148541614534877382),(1208,1080987063992262752),(1210,131400163115070),(1211,55313042188794999574552649),(1212,8523538487),(1216,131949449257033),(1219,1040445326731427912),(1221,972888033383858321),(1223,571992890495352870),(1225,972865490979455109),(1228,69823350833184),(1229,69825498456112),(1235,436895898267099168),(1236,69825498578976),(1238,34088551882790),(1239,103915527094429),(1240,14362869824),(1241,571992890495377446),(1242,436895898602479645),(1243,69822679785510),(1244,900825484295184448),(1245,508960090381426720),(1248,1153027620096827559),(1252,900819986737045558),(1253,8264789925497070559305),(1254,123709488226505),(1259,4169419070955336572998),(1261,382843355278901268),(1262,572008834085085206),(1268,436895897461628957),(1275,139652338819167),(1280,77380661335249289106178205),(1283,4868332964281059952614886513688712),(1284,35737819324454),(1286,981897982155915292),(1293,572013783363952705),(1299,572024230469492830),(1300,139650863194285),(1301,414377900130246676),(1302,1040455223679312073),(1305,7379562367347023413268),(1307,314470321470415540720478142508),(1309,69825498677313),(1310,72846082648514208632062006),(1311,31435871780652443064893447),(1312,77378373722804218773110941),(1315,3394583760616297144391),(1317,671086927717965897),(1318,77380144799408473029337248),(1319,1040455223410811063),(1325,53332622835777),(1327,127006345191599),(1332,262463237855265752723526688774),(1333,1080990362929848404),(1335,382841706145816605),(1336,4169432575156343152648),(1337,123709958054071),(1344,436900846203641888),(1350,508962288800735305),(1352,9445881505702947012790),(1356,69826572460049),(1357,1148518521837469846),(1361,106115557081250),(1366,139650191073343),(1367,47833118335029),(1372,1144024264971591785),(1373,109959283875945),(1374,900819989153259574),(1386,32039153918684608174850087),(1389,118210788769887),(1391,869298093987987519),(1392,69825498669118),(1393,123314603042287727034376258),(1400,490942942623146004),(1402,86321663098964),(1404,572010485097603104),(1406,123705863176220),(1408,69826371133495),(1409,141303418191936),(1410,1148536666665377993),(1411,4362461201),(1413,69822679752751),(1416,140202632290494),(1417,508960089911697440),(1420,571992890830938160),(1423,69825296998447),(1426,1040453574210543817),(1436,3837386691975651647561),(1439,8560262138234951344264),(1443,468429892825489444),(1444,87970997665813),(1445,17046528094),(1448,141295700803648),(1450,1071984270166909129),(1451,1148550411634532553),(1452,123314344747336099095494722),(1455,972895729294246024),(1456,1085473625350619281),(1461,454892702778163205),(1467,1144000075715584033),(1475,21103644601263457654040081686669410348),(1483,72846304000439192561197192),(1484,1085487370991116408),(1486,122408425186410819356295234),(1493,8560262138234951237764),(1495,8560262142083645120710),(1496,1080995317645164735),(1497,9445881515601102094542),(1500,869299744127860879),(1503,1144046262788169902),(1506,571992890495352854),(1507,140203706294494),(1509,463906499438460975),(1516,8855337975369738035254),(1517,1148550411634417862),(1519,819740900598399009),(1528,69521536635570077278847113),(1533,508960090515644448),(1534,118761685827767),(1541,900825486711398464),(1545,572019281593180192),(1553,3837377684775725768740),(1555,454914145604149268),(1559,8486403099393105141824),(1562,9371981927318366920809),(1563,62128917299217),(1567,571992890495377430),(1570,1157525167309324342),(1578,8264843976389180268597),(1579,35738289086493),(1581,797206957395509303),(1590,53330676473904),(1594,999917328668999815),(1596,436884902144081949),(1602,69825297080375),(1610,1080922741421121609),(1611,53332622778385),(1616,69521536667095274670841990),(1620,4685981958661636341798),(1622,1148547662117085341),(1631,114905475432480),(1638,1144032512986611838),(1639,10470203527),(1642,131954818097257),(1645,85771571437601),(1647,589329280290751750447328526409),(1648,508963937866604583),(1650,2292184663457042605729569818902594),(1651,508967238012370989),(1654,4464566973385440542788),(1655,53332622811168),(1659,86321663099000),(1661,30830043577577798159613956),(1664,69825498456124),(1670,2150158272886700134584118252052486),(1679,9445818464106941358281),(1682,999917878961954963),(1690,2150158270771006118244576951386156),(1691,13503521126143398363185),(1695,15089914069593136472110),(1696,17614238568164229386743457245607403566),(1699,752170963067977783),(1700,130857454854183),(1703,14429905062),(1708,77380661164111952772087968),(1710,59243416400319521383055493),(1720,32040297616812779986280454),(1723,468426593351049284),(1725,14905541226988472623148),(1735,14905446628856040955950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4203fc5c10b51 0x2d42358191109e 0x16c14882870e92 0x21dc03f886308fe) (w 0xe4404876f00ee 0x21e4006800f0b1a 0xe603480091106 0x208a02dc00d01a6)) (q (w 0x182c004806b002a 0x5600680390876 0xa7c00a883910ed 0x56004805b1012) (w 0x3c00a87a71045 0x2400680390876 0x1e4c3088af4802b 0xe6345819b1402))) (q (q (w 0x1a0c368850f06e9 0xc2c187831904ea 0xbcc0c28c5706aa 0x7c2cc82ca80b7) (w 0x1fac62b805b0616 0x1a2c4ae80850072 0x208c054886310fe 0x21dc441800f0b1a)) (q (w 0x5400681e1025a 0x2abc43b40398012 0xe4404800d0022 0xe600480150502) (w 0x182c55780c31011 0x208c21d82ed10ee 0x5401c868f02d2 0x260008009001a)))) (q (q (q (w 0x20d200ac3c10ef9 0x15444340398a42 0xe40048bfb0a42 0x232a01cc00917f6) (w 0x325401c88310092 0x1f9c45840398012 0x221c02ac81b021e 0x2fec287852108ca)) (q (w 0x8e405d405b8012 0xa4427d806f0196 0x148464b8757075e 0x16c4658817060a) (w 0x3c00480390332 0x221c0b688ba80b7 0x1a60048bfb0a42 0x237437c834500cd))) (q (q (w 0xca42a0810111de 0x232c45b89a70a42 0x136402d80691106 0x2464a80390682) (w 0x19e290888680b7 0xa74034c0471035 0x24462888700d7 0x4e203bcc130682)) (q (w 0x28c0c0817f01a2 0x1bc50380858616 0x9e435d83af0522 0x15044d3855707ee) (w 0x232c182852108a2 0x2403b8883117a 0x52426c84030a8a 0xe602d80390332))))) (q (q (q (q (w 0x20d444389e90f01 0x1de14d888680b7 0x1df2054c3a50739 0x1dc2ac40ad890e) (w 0x2d62328c130012 0x13d40748c271159 0xe405a88830efa 0x29c2a284030926)) (q (w 0x3c4079872a8073 0xf4c1cc8110816b 0x2d205cc0630476 0x43c05c812b18ea) (w 0x20d40b681991036 0x119444388bb0102 0x325460980090a1e 0x20403540c397f6))) (q (q (w 0x244438009118a 0x1ae0618bfb0a42 0x4ea061c0090d71 0x74068c10901e2) (w 0x2ac04a82210122 0xa4402680c90196 0xebc0cb80491062 0x30c2ab845504f2)) (q (w 0x3c00488cb117a 0x74068822081a7 0x32c37380ab012a 0xa44182804d0192) (w 0x29c03580d2809b 0x232c03b89ba80d7 0x2b444140ab8012 0x1ac055c0ab1826)))) (q (q (q (w 0x21d201cc039002e 0x21d2035c0091352 0x322056c0090a42 0xc14148806f010a) (w 0x2b422880811042 0x2b8c1d781970d76 0x1514249806b04f2 0x21d457c887110da)) (q (w 0x2082042c1490012 0x154c27588d7009a 0x9e41d78197015a 0x10c437a806b08aa) (w 0x2c4c43680850806 0x2443a8af910e2 0xcb416a404d801e 0xe44318875009a))) (q (q (w 0x15201cc009014e 0x11944628081053a 0x221c5fd850f0012 0x20c2026cc130012) (w 0x65c06582910092 0x115413c83af012e 0x22f446580c30aae 0xe400480a7009a)) (q (w 0xa4446b8820809b 0x25c0cb86f50196 0x115413c845b075e 0x21c457c80ad0aae) (w 0x218c41b886d10ea 0xe42068009009a 0x1db2026c0ab0073 0x15643188750f12)))))) (q (q (q (q (q (w 0xe60048039009a 0x1b42cb81bb0e89 0x4ac31d80b51176 0x1b9c4d68ccd1036) (w 0x92c12283af032e 0x2c1c1a9875b04da 0x91c6c782e90632 0x13600488c50dea)) (q (w 0x1ae41a8b5107c1 0x13cc5ac8177009a 0x2314310855909d6 0x156426d851f0012) (w 0x10405a812a80db 0x231428a86f90fe6 0x32c0488ccd010b 0x1d6c1d78197052a))) (q (q (w 0x115423384570a8e 0x1b64d3800900da 0x1aa026cb490099 0x3334026806b8c42) (w 0x65c14a80cb0122 0x13ac276875b075e 0x154c22a846708ae 0x221c4d3806d0aae)) (q (w 0x13605380390012 0xf82036c0f30039 0x2ae41680978d2e 0x132061c10f0255) (w 0x2c7c1a940d18a42 0x34e37a8b871af6 0x195413e83a5147d 0x129c11282b10ca2)))) (q (q (q (w 0xbc44a18355000e 0x1c8c1fb855301a6 0x2be42ab84570dea 0x3c411940d3934e) (w 0x65c1d788010186 0x248c082884881ab 0x5fc07c813881af 0x28c06a832911de)) (q (w 0xa5406580c90122 0x5243a083af032e 0x115457c809708a2 0xfdc35d80d30aae) (w 0x2d2c2ab846708ae 0x2457c89a701a2 0x13405380390c42 0x28e43f80488123))) (q (q (w 0x24405180971045 0x13601c80a7009a 0x21fc0048049110d 0x12441040919076) (w 0x21d44368837012e 0x13601c804d0012 0x13e0078697009d 0x18842a2800900b6)) (q (w 0xe402685210147 0xa0c5dc836e81a3 0x3260d186970192 0x1cd43b383af052a) (w 0x1a84069845508ce 0x28c0688b4b0aae 0xe43108009014e 0x19a051c00f009a))))) (q (q (q (q (w 0x227c3b740678012 0x208a068c009110e 0xebc14a80d10192 0x155c22a84670e92) (w 0xe4051800f00ce 0x240268055009a 0x30c52580848073 0x36440d810f0172)) (q (w 0x234053850f0012 0x1362a585490306 0x8202ac1df1a9d 0x15440d80f502da) (w 0xc2c09580b50082 0xebc373806f199a 0x23140c1818b0eb6 0x20d418284eb1196))) (q (q (w 0x232c232854f0012 0x1340c6806b0012 0x14b406140218012 0x77c3a883af06e2) (w 0x10400e404d83c2 0x37407880f305f2 0x175424a86c48083 0x63401c40678bb2)) (q (w 0xc2c077880e810b 0x2a64228873f00de 0x52440088bf102e 0x11c415406f89da) (w 0x23608788310ef6 0x88c51b804d1a9d 0x13b40c5808d0176 0x19cc32e867509e6)))) (q (q (q (w 0x60c08782cf0616 0x2d2c037800f0a92 0x13600480390a92 0x132036c0f100d9) (w 0xe40108085014e 0x1be19480e6809b 0x2124491822b05ed 0x35a046c6e302ee)) (q (w 0x95407b83af1692 0x62c58088ef0eae 0x2345ac818300de 0x5242a68549190a) (w 0xc9c12a86748147 0x29c051804c816b 0x242a48b4b010a 0x352026c0390042))) (q (q (w 0x62c087874106e2 0x214051c0971002 0x35a026c04d0072 0xafc3f780f90b8e) (w 0xca447782550bfe 0x2345ac8c851602 0x2d2c026808d990a 0x524004854d0a92)) (q (w 0x21401c8021014e 0x20c41d7827a809b 0x153c23280a304f2 0x12c436280410a42) (w 0x3432020c02100f6 0xca406b8ae10fde 0x2d4064c45f0147 0x524290854f190a))))))) (q (q (q (q (q (q (w 0x104010807b014e 0x840558c948043 0x860428039009a 0x114408f80ef10d1) (w 0x2ec57083010a42 0x29c08782cf0616 0x2084004887510da 0x3c0108039031a)) (q (w 0x21c403780a28083 0x13cc64280b5012e 0x21d443681490a92 0x28a026c8210012) (w 0x524438846308b6 0x25c004887510da 0x2b464280b50a9e 0x20840208807009a))) (q (q (w 0x29c0108875031a 0x29aa010c0390012 0x6344118361008e 0xc2c0c185490cea) (w 0x115411a4041801e 0x14840c5854f0e92 0x63441180bb050e 0x60c08782cf0082)) (q (w 0x3dc0834041801e 0x62c47780d70e92 0x2d4642887f0306 0x104404818d0a42) (w 0x8444381490072 0x245bb40218012 0xe401085210083 0x1dec0238776809b)))) (q (q (q (w 0x1d9c08783610efa 0x2372037c00f09ea 0x30c06e84ab126a 0x60c66d810f075e) (w 0x1345ef818300de 0xe40108041031a 0x15243bc808c80df 0x14196814f0a9a)) (q (w 0x1bc02080850576 0x32203dc0390042 0x2d42a7876d08ae 0x1345a58031190a) (w 0x1ec15d80050012 0x8403780850082 0xe401081c50072 0x240348c348043))) (q (q (w 0x30c0ef806c8073 0x1b14024404185a2 0x8401c80a70962 0x2f6404b8800809b) (w 0x1b60238c2e80d3 0x18dc520869703ed 0x10405d8071050e 0x43c0368199059e)) (q (w 0x106007802100d2 0x102017c02f03f5 0x11c3b24041809a 0x7da026c9e91232) (w 0x1a5c0f84069808e 0x7942a2800f0012 0x6fc0348009021e 0x2af403680690526))))) (q (q (q (q (w 0x1060108041009a 0x13601080091571 0x12c402680670091 0x13602082bb000a) (w 0x1a6004806b0d91 0x1ae010804d1815 0xca42f98d49057d 0x7dc036c5211602)) (q (w 0x16b4036406f8b5a 0x1ac04b806e80e3 0x134020802100d2 0x1b242e0804e809b) (w 0x1514004887500b6 0x1262026c04d0042 0x84020804d00e2 0xa4c01782008083))) (q (q (w 0x7840f380911046 0xbc0368808805f 0x17042dc888310fa 0x16b4020888710c6) (w 0x24b2010c0090042 0xf7a017ca3702a2 0x1b74078814707fa 0x59c0b18b5f0196)) (q (w 0x65c04a83af0606 0x84c13682770eb2 0x43c54d830706a6 0xc2c007818d0a8a) (w 0x2324275810f059e 0x296a020c819119a 0xaec02084650a42 0x160443940419192)))) (q (q (q (w 0x1bd446b40418082 0x13627984ed01ce 0x16e27984ed00c9 0x16a00cc18d0031) (w 0x230400c8315031a 0x1602080051032 0x6618b88c10099 0xc5c020c51d0ce9)) (q (w 0x1600288c8809b 0x16e18b851d0c05 0x34fc49684570a61 0x19642482f10aa2) (w 0x1a92034c29f1795 0x73c42d806b81f2 0xa7c160829f16d6 0x16c37c88af062e))) (q (q (w 0x13cc42d88c100ca 0x73c003406589da 0xabc10a805b16b2 0x230403280e31a02) (w 0x28dc026406590b6 0x22e465f8b96809b 0x363c4968b9d009a 0xbc4044885b1182)) (q (w 0x59427384c4809b 0x2eac59f8b99006e 0x11741da8b970832 0x1a445c40378112) (w 0xba41758037009a 0x1944a488731a02 0x13cc00284b1031a 0x70a01bc4eb09da)))))) (q (q (q (q (q (w 0x19b4402894705d2 0xdc4668689014a 0x1401bc3411032 0x24b45ce8a80809b) (w 0x22e2032c2f11b1e 0x2e7433a8a37008e 0x230468082f11b1e 0xba034c55110b6)) (q (w 0x1b6290802f840a 0x11c45c885b1182 0x233418e80690aa2 0x13cc002804d00ba) (w 0x1804020800f09da 0x174466831d00d2 0x1402680471172 0x10600784ed09e6))) (q (q (w 0x23344608d3f1a01 0x19d2034c00f00ba 0x166a037c51d0bfe 0x1a40e983a50c02) (w 0x1bc5ac8041000e 0x233418e80471172 0x216c460804d00ba 0x1604439800f000a)) (q (w 0x183c45c4005809a 0x251c2d989af040e 0x19b445788050bd2 0x3c2d68689014a) (w 0x21242a880648083 0x852026c85b1182 0x1340718d01055e 0x34dc4cd404d9182)))) (q (q (q (w 0x1884290802f1602 0x16c37a87230412 0x230442d8819119a 0x63427984ed009a) (w 0xd040028041119a 0x3504680402f9032 0x11c18e88b900de 0x174466885b1182)) (q (w 0x1b2020c00f005e 0x13b402388b900de 0x82442d88c109e6 0x17446680410636) (w 0xda017c00f005e 0xbe01788730b02 0xbc002898110e5 0x16b40448578806f))) (q (q (w 0x1401b885b1182 0x22e2002c02f1192 0xdc01780050026 0x1062c08818800b) (w 0x62002c037000a 0x14466804110b6 0x63401b802f1192 0x227c4664005910a)) (q (w 0x1dfc27a88848033 0x1e2002c005005f 0x226a01bc00f00ba 0x534318404180a6) (w 0x224012404d862e 0x15ac242822c804b 0x1344029c69502d6 0x13ac00288a30336))))) (q (q (q (q (w 0x66c26885c480b7 0x228c116809d0766 0xfc3ac4065800a 0x233418e8065007f) (w 0x232400288a30a6e 0x5341ac406580b6 0xebc5af88190a22 0x167a034c4d10336)) (q (w 0x1a401f406d821e 0x19402d88c9063a 0x233201fc0051146 0x13440cd803f05b2) (w 0xfe00288a309d6 0x5a02dca290611 0x1a5416f811902aa 0xb3c537881880cb))) (q (q (w 0x3dc087815a80df 0x16c442806f00e3 0xd04032822d011e 0x16e33484d10efe) (w 0x1dfa037c1a50b89 0x55a01fc03f11d6 0x122c242801710a2 0x2ec203cc4df0f72)) (q (w 0x2dc4b78011089a 0x134403c8537178e 0x14451803f119a 0x6d43c9400589d6) (w 0x5d201fc6670416 0xa1c2f883f9065e 0xcd46568373007e 0x22c3fb88cd1216)))) (q (q (q (w 0x66418288c91172 0x13ac44284f50efe 0x252400288331146 0x7e201fc00f0962) (w 0x33dc09381cb03c6 0x99c66f407981e6 0x584172822103ba 0x3c258894908ca)) (q (w 0x13ac06f833f00f2 0x22bc27a877f0332 0x14419808b0576 0x1e633484b11292) (w 0x1e41488a990eb1 0x13d43bf88c9060a 0x1e60028833110a 0x242c19a82871ab1))) (q (q (w 0xfc03c807b919a 0x13d43bf8199060a 0x1441988a3110a 0xc1403d403f801e) (w 0x1e600788330332 0x1ee46487f71171 0xeca042c26b19ed 0x214097813500fa)) (q (w 0x168440c807900f6 0x13d43bf8199007e 0x228c0028833110a 0xfc04b802e807f) (w 0xb445180051066 0x95a002c0051066 0xbe193825319c2 0x5a01fcc27115d)))))))) (q (q (q (q (q (q (q (w 0x1ee267861f0eba 0x2a8a042c00f135d 0x3c5b0408b801e 0x2460078932811b) (w 0x172015c00f0055 0x3c028405d801e 0x3e00781f080a3 0x1444280e9007d)) (q (w 0x24b201fc8730efe 0xbbc17a80e91456 0x155204ac5130a3a 0xeca051c521000a) (w 0x262c06581350066 0x11ac3ac81a30522 0xce04484d308aa 0x1552055cb051765))) (q (q (w 0x4c05580ad8a1e 0xcc05188cd1216 0x23243bf8005030e 0xfc26988331146) (w 0x28e00285588067 0x228c43984650326 0x2ae019877f1192 0x2de179878b1109)) (q (w 0x31205dc53d0ac5 0x201405780990906 0x83c0d582890176 0x227c46683770c32) (w 0x2243ca8131199e 0x43c26983c70682 0xcc05580b71032 0x20ca019c77f1146)))) (q (q (q (w 0xcc05b80ab805a 0x17d431740af8efe 0x31409688cc818b 0x2ac13b80cf1172) (w 0x43c037875908d2 0x2064464887309a2 0x2062057c033015e 0x2bc02380ab016e)) (q (w 0x2332057c77f0066 0x2bc05588eb04d2 0x178a019c77f0066 0xddc0d5828b0132) (w 0x16a04cc10f16be 0xa7c15b405b82be 0x72c005825e8157 0x3a405582e906ce))) (q (q (w 0x206434b8885026e 0xa4c10181bb00e6 0x2243bf803308ba 0x1a5c36d400b807e) (w 0x80c005810f0fb6 0x224019845d0526 0x27041af400b807e 0x2c015869100a2)) (q (w 0x1174149808900e6 0x20cc01f84d30066 0x6600c877e8017 0x2012015c0b70efd) (w 0x2ec30c80570132 0xac40c810f1a9e 0x134c1e380330112 0x2c00c8341007e))))) (q (q (q (q (w 0x78c2be400b9146 0xa4c044820300e6 0xfc00588330b86 0x1dfc466889f0066) (w 0x2c1da8bdb1146 0xca005c03f0066 0x6601f800b0816 0x1c430f805b0065)) (q (w 0x64419803f0016 0x2c01980c1119a 0x142b2400b807e 0x2334451887308ca) (w 0x1e400540199192 0x3c411d402b8cd2 0x26a019c133025e 0xcc08483b30476))) (q (q (w 0x660158018807f 0x21cc46484650145 0x6600c88a3031a 0xfa015c0970015) (w 0x20ca01fc00b0332 0x1451d402b8056 0x2b2028c02b119a 0xbfc2998a9108aa)) (q (w 0x20144a385e9010a 0x294344805d0cda 0xd040058005031a 0x228c00c80510056) (w 0xae01f88328033 0x65c012403f89a6 0x134c01580cd0eb2 0x232400585811032)))) (q (q (q (w 0x62028c0191146 0xec42c2403f807e 0x1aa02bc4d308ea 0x14844ee405b81fe) (w 0xd145b588ae80bb 0x216c02e80ff00b6 0x16044428819053e 0x1b4445188cd0016)) (q (w 0x34045e582f105d6 0x206414f88c1119a 0xdc451800b0b02 0x14401f83410016) (w 0xaa01bc8b90032 0x13440368819009a 0x16dc00580370336 0xfe43988b91192))) (q (q (w 0x66c01f81951199 0x14a01fc00b006e 0x13440cd80518a12 0x14401f40538016) (w 0x2c01b819b09a2 0x146268802a807f 0x1344012c19b0049 0xde0058037007e)) (q (w 0xca01fc0510031 0x2c00c819b09a2 0x1a416e856880a3 0xecc04e822d100a) (w 0x4446682e700a2 0x66c26880370a12 0x14c00c803f0016 0x63409e400b8032)))))) (q (q (q (q (q (w 0x134c1f48455000a 0x460058037076a 0x444518a2d04c9 0x4c01583e9119a) (w 0xed4269847f0112 0x4f2008c0370016 0x1614466818d08aa 0x134c0028b570056)) (q (w 0x2c01b8011076a 0x101442e40059146 0x170c0028a2d0f5e 0x134c0d883b50022) (w 0x297a002c0370016 0x78423f81150662 0x1600285ae8017 0x461588a690569))) (q (q (w 0x4e14f8255005d 0x20b200cc021112d 0x1b14462849501da 0x2092015c5d90baa) (w 0x6a440d402f87da 0x5c405a403781da 0x52c1a7403f85b6 0xfc6b882eb054a)) (q (w 0xc5c5e285bf0fde 0x3ba01fc29f131e 0x1419186730cb6 0x193c1c74051863a) (w 0x226c010888c80a7 0x8443b405d800a 0x2002034c00510f2 0x64452406b8092)))) (q (q (q (w 0x206a00cc0050012 0x2445d406d8012 0x1e6004883480e3 0x231204cc0091149) (w 0x8ac49140a38012 0x29c02440a59092 0x30fc322891a8157 0x1a1458c40ad862e)) (q (w 0x1043bb40af85e2 0x2de29081508083 0xaca05dc2d31359 0x2222060c2a105de) (w 0xa0443c402f805e 0x2401b88a4818b 0x326132856e806f 0x2445840cb945a))) (q (q (w 0x20940bc880a819b 0x20840768866819f 0x34e00488ca81a3 0x1b9206ac009112d) (w 0x26cc25081cd0a1e 0x10dc43240d9862e 0x20e041888e81bf 0x1e2070c0090fc9)) (q (w 0x19340d94037806e 0x19c24a86cd0cea 0x2443a40e3862e 0x3b6004878081cf) (w 0x2140aa808f002d 0x21634a81190a12 0x2192077c0af01c5 0x1402380f585c6))))) (q (q (q (q (w 0x104c01e815881f7 0x242416882a31126 0xf1c04487870a36 0x3ee2d681e101f6) (w 0x1a54245826100f5 0x126445b810f139a 0x3ec004811d1136 0x1e1c44540fb800a)) (q (w 0x16ec3108abb0cca 0xba07dc0fb000a 0x244205fc2a3017e 0x2fc29180990b92) (w 0xf1c48480890b5a 0x10145d540ff800a 0x224c45083b5145a 0xf1c044890901fe))) (q (q (w 0x25d432040ff8b5a 0x19424285e90a1e 0xc5c173801b002e 0xb434a8c0b0232) (w 0x2af466a85ad09a2 0x3d40048ab901f6 0x3fc224800501fe 0x29bc0204065800a)) (q (w 0x2044205882b10fa 0x19444d8499116e 0x224a032c0fb000a 0x1cf401940f5817e) (w 0x222c04480ca81f7 0x18842d68abb12e2 0xfa2065c0050b76 0x18207fc98708e6)))) (q (q (q (w 0x741dc85a50c3a 0x3dc381858301e2 0x2244d98c3f039a 0x8ec04d801c80c3) (w 0x760198109021a 0x16ec45380cb00c9 0x148a032c00500ca 0x1d92065c43b0112)) (q (w 0xe14120821f010a 0x1344403880f1012 0x316a065c0470196 0x5c047878305d2) (w 0x36407b83bb0eba 0x10ec26880cb187e 0x1e0c03a85708197 0x5c00d8485011e))) (q (q (w 0x32c42f811905ce 0x200200dc43b09a2 0xba41cf4075805a 0x5c10f808f010a) (w 0x1d4140802d0232 0x11c268869505ce 0x2743be401b8036 0xc2c1c3801718ae)) (q (w 0x43c16583510eba 0x2162688a4f03c2 0x326044847f0191 0x2c2c05a81711331) (w 0x220c07c838d19f6 0xc5c4d98c3f0fde 0x34c0538085102e 0xb44184085800a))))))) (q (q (q (q (q (q (w 0x3d400d88ad010a 0x1c447580408037 0xb44154041800a 0x3d400d8041010b) (w 0x1aac3e080b48037 0xe3442080f919f6 0x219c034838519da 0x3643f78399076a)) (q (w 0x29c18b89b3187e 0x19404c843b113a 0x1444d8047101a 0x4dc194817c8197) (w 0x32c41382931606 0x2264023843b101a 0x6c04c889b1142 0x6e00280f50012))) (q (q (w 0xcc209807d1325 0x1afc5a383fe8067 0x255c1db40cb814e 0x6ec0fc8d5d04da) (w 0x48404e83930196 0x149c16884130236 0xcc43b80510a5e 0x1dc40cd80c710ca)) (q (w 0x223c05381e111d6 0x366151888b005e 0x11fc0cd80ff00c1 0x242443287710112) (w 0x364405821911d6 0xa8c3108669005e 0x194446800501aa 0x28b406440618036)))) (q (q (q (w 0x1c58387e88193 0x1bcc37880450e7e 0x275c00183d51aba 0x3cc22a81bb0726) (w 0x15a4065807d013a 0x143c29785270a22 0x202440389c900a2 0x23ac3b2819b0a12)) (q (w 0x19c26880a7101e 0x6c310804700ca 0xe03080410192 0x6c0018067007d) (w 0x2ec6bb8d348007 0x193c24e83210656 0x29451984f909e2 0x29c07280e9095e))) (q (q (w 0x26e44108829053e 0x4c23087c08083 0x3e405d86ab016a 0x5cc19487ef11e6) (w 0x29c41082810082 0xb402380750192 0x1400480650056 0x21400d80610006)) (q (w 0x7aa001c0610006 0x374670840d0422 0x4bc3ae80bb002e 0x1d6c07b80f90162) (w 0x9fc50487ef11e6 0x3b40cd8509155a 0x29c4438a6f02e6 0x32407380a309a2))))) (q (q (q (q (w 0x24038804700da 0xc0668037000a 0x14030801b00ca 0x11c01f880c8007) (w 0x226c44e80610036 0x5e00280030132 0xf9c5d585c90979 0x2241da847f09a6)) (q (w 0x35c4327832a8057 0x26b405280c103d6 0x182421182fb0fde 0xc841958248807f) (w 0x7ac3278a8d0936 0x29c07480a50182 0x2b6c1904041870a 0x7ac1df8a8d0936))) (q (q (w 0x227406e893d014a 0xebc538874c808b 0x114095405180c6 0x172401f80410ee6) (w 0xac433838500a2 0x209c023880d10f2 0x227444d8899002e 0x18400480030132)) (q (w 0xe03280050036 0x2444386690166 0x4740028003006a 0x10c00bc0030962) (w 0xac401382b28037 0x760cc801c804f 0x13dc2a0825107f5 0x1bac0c389ad15c2)))) (q (q (q (w 0x29c43283291602 0x1f92015c621002e 0x29c04189b10092 0x142c580170012) (w 0x231400d8834807f 0x6e002858b0012 0x2c9407b850f11dd 0xfc01084d31222)) (q (w 0x6c002858b002e 0x221c07e88968037 0x162c00b80050012 0x1fac422802a8083) (w 0x1042c5801b012e 0x10e03f85388057 0xc43c584f50129 0x66407d4045814e))) (q (q (w 0x119400980450fd6 0x10c03488930b82 0x10401580df0106 0x5c2a2801b09ae) (w 0x26da009c0050b16 0xae1498073039a 0x7fa021c9790081 0xad405081bb03c6)) (q (w 0x4ac42a80dd01e2 0x1040158595053e 0xf1c00d808908fe 0x21c1db40458026) (w 0x13d415a83ad0376 0xac2ca829f01d2 0x5c044847f0082 0x4c1e3801b0b16)))))) (q (q (q (q (q (w 0x23ba009c04310ee 0x66402280f70a42 0x5c02080130fd6 0x2d52009c01b0b16) (w 0x80c0ee8293177e 0xf9c5d5803d03fe 0x11fc1da841d175e 0x4c01084d30112)) (q (w 0x242c580170036 0x3840024013800a 0x2e100800a8037 0x24c100807d0b31) (w 0x7841f188830876 0xfc00980051012 0x2a015c0350036 0x224002800903c2))) (q (q (w 0xac2ba800b88fe 0xca015c03f0026 0x22043b8403d8332 0x2c4fb84d7007a) (w 0xfc01588771016 0x242c580170a8a 0x1aa005c013000a 0x26c02c402b814e)) (q (w 0x1b41f3837f0056 0x1e1c1da8bab1012 0x1b14269808908fe 0x4c00584b10042) (w 0x2e002858b002e 0x15d2009c88f0155 0x1f8a00bc01b12f2 0x6e002800b001a)))) (q (q (q (w 0xae4d880830156 0x47400d8a1b10c5 0xfe4d880350016 0x10606388eb0fd5) (w 0x26c401582a3007e 0x25da015c01b002e 0x14641b181790b72 0xd0408e8035018a)) (q (w 0x3400b801b0056 0x225a00bc0050016 0x2c00680170026 0xd141c74013800a) (w 0x193c32d8b390da2 0x25044ac80e30c9a 0x2fc44985f511d2 0x2bc44780a70026))) (q (q (w 0x1fbc446829f09c2 0x2c0068897062e 0x5c43b800514de 0x163c58080be8037) (w 0x21dc4d9801b01b6 0x3400b8897111a 0x291a00dc0050016 0x193c1388561082e)) (q (w 0x23842df88e915aa 0x23ac18e809f1952 0x6c4478877014e 0x2fc44985f512b2) (w 0x5c44b888d0026 0xae002800b001a 0x2224015804101bd 0x3400b88970026))))) (q (q (q (q (w 0x1400d85750016 0x36c02480be8027 0x3444b80a70026 0x5c44788770016) (w 0x25c3f54013800a 0x14844a088930062 0x3444b80a70652 0x2c446888f10ee)) (q (w 0x5c009802f1362 0x325c1db401b800a 0x26c444980cf011a 0x75c3658ae28057) (w 0x2dc114865b0096 0x30dc51383bd03ea 0x27dc228802b0bea 0x223c0068897014e))) (q (q (w 0x4c017800b111a 0x1400d8575002e 0x16e42da81788057 0x26c400d85750056) (w 0x3400b888d0026 0x2aa006c00b000a 0x4e00684b100ce 0xa407581bb13b5)) (q (w 0x363c22e86a903fa 0x34c13681cd01f2 0x282416087ef069e 0xc540408c6d031a) (w 0x2f2c4628089014e 0x2c00488bb053e 0x4c443806d000a 0x1400680210012)))) (q (q (q (w 0xfdc0c18cee802f 0x3dc06e80070e5a 0x2b8401885ff01ae 0x2c0422882c10fde) (w 0x8405383290a42 0xa7c2278823105a 0x5c400882b106a 0x14005800d0012)) (q (w 0x1dbc3848882800f 0x1aa420088ac802f 0x1cb406e88491b1e 0xa7c053819b0e12) (w 0x46468f8a0c8037 0x6c00a869508ba 0x1a5408c894e802b 0x21e200dc0271106))) (q (q (w 0xa543214017802e 0x228422e81fd04da 0x9c30f8014804f 0x17cc00b82150376) (w 0x134c04480e3009a 0x2bc4758067078e 0x1c001829f089e 0x3dc18b87ef0962)) (q (w 0x30fc07c89b3039a 0x164c24a4015801a 0x8c25683d10c9e 0x363c15786a90052) (w 0x62436c4017814e 0x684426834d0cba 0x13400d4027815a 0x1dbc43c84d10336))))))))) (q (q (q (q (q (q (q (w 0x2bc013401b853e 0x30fc07c83170fde 0x1aa41c68868804f 0x29c0138d8f002e) (w 0x85418b87ef1366 0x113c0338c3f01f2 0x342588003053e 0x5c400b884c804f)) (q (w 0x9c2fa809f01de 0x3e400a801b042a 0x26cc61f88eb00ce 0x1c001829f089e) (w 0x3418b87ef0962 0x15c40aa8a3c802b 0x203440b8c450232 0x15a422a8560802f))) (q (q (w 0x16fc4ac850f15aa 0x17d404f88e11952 0x1d94284819b002e 0x19c00188eb063a) (w 0x3440684d10962 0x90a00ac007002a 0x15c1f586e9084e 0x1344044848b08ba)) (q (w 0x293402f8570802f 0x46457e89390037 0x20a2013c82709a2 0x1e2c48e86a9071a) (w 0x20c407c8695004e 0xca42de82c10fde 0x209c268882d014e 0x12c4001829f089e)))) (q (q (q (w 0x544118801001a 0x10043544015800e 0x3744248d8f019a 0x2446280a70e5a) (w 0x14036829f00f2 0x46400d40278336 0x3742a8401b90be 0x5cc02d812f0da2)) (q (w 0x3e401380e70b7e 0xc5416087ef01ee 0xa7c5e588c5014e 0x66c00d80d30006) (w 0x221c53780ed0a12 0x1344036800900f2 0x12c400a80070132 0x1a9a003c005001a))) (q (q (w 0x3200ac0050016 0x16c400a8775004a 0x1c00185b91212 0x4c00684b1000a) (w 0xc2dc85b110d2 0x1c00684b10026 0x2c47a88eb000a 0x1c2928007000a)) (q (w 0x1e00280090016 0x26b434c81cd0519 0xf1c1a083290b7a 0x4e044800d09a6) (w 0x220407b89370eed 0xca4290887d0582 0xa7c26980890026 0x3200ac00b001a))))) (q (q (q (q (w 0x5400dc0050042 0x351c0394015800e 0xd042da86990526 0x2241e385ad000a) (w 0x32012c5210652 0x220443e401d803a 0x2c29080250eee 0x126400684d3003a)) (q (w 0x1c0058005002a 0xa420787fa802b 0x156428f84af0ca6 0x1dc44080e9136a) (w 0x231445d829f110e 0x14076800b0012 0x1c269801d16ee 0x140068009002a))) (q (q (w 0x96002800d0042 0x942da804f01a5 0x2c2a280151176 0x14003800d0012) (w 0x12c40098002802b 0xb43b94013801a 0x1aa45b58898804b 0x3a4016889d123a)) (q (w 0x1fbc07c80c50f16 0xd0405383290582 0x12c4001829f089e 0x9e006801d004a) (w 0x1f04368846119cd 0x250410e86ab0d4a 0x25c45085f502e6 0x227422780a70ee6)))) (q (q (q (w 0x40400984d100d2 0x12c400180271212 0xa7c19482c101f2 0x10cc37a402b801a) (w 0xf541e884f109f2 0x1aa40148023095e 0x443c580e9123a 0x40416080f90056)) (q (w 0xa7c22780a70652 0x1a444e89090006 0x12c4009802709a2 0xd6c43c4011801a) (w 0x16b4044840b0406 0x16d42dc86990526 0x1400684b10006 0xd0401280d10682))) (q (q (w 0x442dc8909003a 0x3425880050006 0xd040028015006e 0x1a844044011800e) (w 0x743b281870a42 0x4440d800709a6 0x84002800d0012 0x2032009c005001a)) (q (w 0xd04008801300ea 0x1d9a003c00d000e 0x208a008c0a70092 0x1484008889f0d42) (w 0x60c25882bb0d8a 0x1c269808916be 0x2445fe4013801a 0x22409880f101e6)))))) (q (q (q (q (q (w 0x1df200ac10f09a6 0x213413b82e9011e 0x1d9c4b4807b1332 0x2d7c0c1810f0ee6) (w 0x5400984d30112 0x5a00ec00d000e 0x20c200bc8271606 0x4c00184d30bfa)) (q (w 0x3408784b1002a 0x209c3ae8017000e 0x24005801d11d6 0x4c08784d3000a) (w 0x4e0068007002a 0x4c400bc4a51279 0x12c401982bd0336 0x34003810f0016))) (q (q (w 0x30a00ec0130036 0x34003810f002e 0x3402a8006802f 0xb3c0ed833c8047) (w 0x2262012c3510276 0x2a2013c1f9047e 0x15cc61187bd055e 0x7c01381cd1132)) (q (w 0x9b401180250ed6 0x60c0928999069e 0xaec362810f002e 0x12c44848003000e) (w 0x1344413831d10f2 0x2400e80130036 0x9200bc005001a 0x14004823b024e)))) (q (q (q (w 0x5c0068007021e 0x31544134017803a 0x29cc6508bfc803b 0x34003800b0046) (w 0x43c0058bf0803f 0x72011c00d000e 0x4c00d8017003e 0x3400b801d09a2)) (q (w 0xca009c0130036 0x26426880178336 0x12c400280150036 0x1ba00fc007001a) (w 0x63c04c875b09a2 0xb3c185834f18f2 0x1e400f80ed05e6 0x43c00280090026))) (q (q (w 0x219a009c00d000e 0xc2dc8909002e 0x12c400280150036 0x560098007001a) (w 0x14008889f11e9 0x12c415d86c50016 0x1c009800d002a 0x3492008c015003a)) (q (w 0x199438986410abe 0x76c47d803b084e 0xb44098841d07d6 0x1ec252826516be) (w 0x16b4004800b0112 0x16c4003810f0eba 0x3425885450006 0x23ac48c4017800a))))) (q (q (q (q (w 0x140088017185e 0x4600a80130016 0x134c02e801b0205 0x12c4005800509a2) (w 0x7b200dc013001a 0x4c444388a501ba 0x3b4044801705e6 0x6c00880790072)) (q (w 0x140048013002a 0x34003810f0576 0xb3c1ae86da8023 0xa4c22e82030fb6) (w 0x4e087808916be 0x21f200ac5fd0eed 0x148400a86a10bfa 0x4c2ca898b19b6))) (q (q (w 0x1c258803d021e 0x2c00680050012 0x1401083c70022 0xd740074015801a) (w 0x228400981f316be 0x3400580050012 0x145a00bc011000e 0x5c3a1823b051e)) (q (w 0xc2fe88a10026 0x2c00484b1002a 0x34003810f000a 0x22401140038022) (w 0x1c00681a716be 0x57406940158022 0x4c03b875b19b6 0xf4087800b1316)))) (q (q (q (w 0x229400884b1000e 0x3400480150006 0xc4528021000a 0x140068009002a) (w 0x2c34b800e8007 0x1c002800d0012 0xc26886210022 0x14c338400f801a)) (q (w 0xb3c061830b01ba 0x1b1405381490332 0x14bc2fa80690576 0x2284087877b0a4e) (w 0x12c402e8019001e 0x8400880070016 0xc268800509a6 0x353c0034017801a))) (q (q (w 0xa1c56f401b801a 0x2f43ed808b0ce2 0x43c00d81cd03b6 0x22842fa8011000e) (w 0x2c02e8019001e 0x134c01084d10962 0x6e002800d0006 0x18ac67284f915e1)) (q (w 0x68c3a684690fce 0x5c3b980e90036 0x17d40348867014e 0x1dec293852f0a1e) (w 0x6400788a1021e 0x1c00584b100ba 0x1426980210022 0x5e006800309a2))))))) (q (q (w 0x5c1d789cb0171 0x3c450877b0a1e 0x17401088670032 0x12c400184d109a6) (w 0x1c08780050016 0x4c3324003801a 0x14004800b09a6 0xc008800d000e)) (q (w 0x1740108102800f 0x12c40058005000e 0x52001c003001a 0x4006800309a2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h76 h79 h92 h122 h126 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u101 Z1894 101),Z2824⟩,⟨⟨Z183,(R Z4119 u106 106),Z183,Z183⟩,Z1215,Z2049,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u15 Z530 15),Z1540,Z2359,Z3689⟩,⟨(R (R u15 Z749 15) u143 143),Z1723,(R (R Z2562 u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2859⟩,⟨⟨(R Z298 u69 69),Z4137,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3318⟩,⟨(R u76 Z600 76),Z1566,(R u15 Z2392 15),Z3823⟩,⟨Z819,Z1773,(R (R Z2641 u113 113) u123 123),(R Z3996 u106 106)⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R u85 Z1112 85),(R Z1983 u167 167),Z2906⟩,⟨⟨Z400,(R Z4156 u124 124),Z400,Z400⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2203,Z3495⟩,⟨(R (R Z665 u69 69) u79 79),Z1606,(R Z2432 u79 79),Z3903⟩,⟨Z903,Z1813,Z2664,Z4016⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R u85 Z1167 85),Z2023,(R Z3129 u62 62)⟩,⟨Z466,(R u85 Z1475 85),(R Z2299 u173 173),Z3602⟩,⟨Z720,Z1647,Z2472,(R Z3943 u20 20)⟩,⟨Z971,Z1865,Z2765,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4054 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R u101 Z1901 101),Z2832⟩,⟨⟨(R u76 Z187 76),Z4124,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1220,Z2053,(R u126 Z3292 126)⟩,⟨(R u76 Z542 76),(R Z1547 u90 90),(R u126 Z2371 126),Z3746⟩,⟨(R u15 Z785 15),Z1728,(R (R Z2567 u58 58) u178 178),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z2875⟩,⟨⟨Z333,(R Z4142 u114 114),Z333,Z333⟩,Z1256,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u76 Z609 76),(R u15 Z1572 15),Z2399,Z3865⟩,⟨Z823,Z1785,(R Z2645 u123 123),Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4088 u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1132 21),(R u101 Z1988 101),Z2910⟩,⟨⟨Z404,(R Z4162 u124 124),Z404,Z404⟩,Z1384,(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨Z671,Z1620,Z2439,(R Z3907 u106 106)⟩,⟨(R Z930 u90 90),Z1819,Z2692,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4106 u114 114),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1171 85),Z2030,Z3211⟩,⟨Z478,Z1500,(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨(R u15 Z725 15),(R Z1655 u92 92),Z2483,Z3947⟩,⟨Z983,Z1869,(R u126 Z2793 126),(R Z4037 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u37 Z1907 37),Z2840⟩,⟨⟨Z284,Z4128,Z284,Z284⟩,Z1225,Z2057,Z3299⟩,⟨Z554,Z1557,Z2383,Z3773⟩,⟨Z792,Z1751,Z2610,Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z353,(R Z4147 u114 114),Z353,Z353⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,Z3352⟩,⟨(R (R u76 Z615 76) u92 92),Z1584,Z2409,Z3871⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z2649,Z4004⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨(R u1 Z417 1),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u76 Z2256 76),Z3521⟩,⟨Z687,(R (R Z1630 u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3911⟩,⟨Z954,(R (R Z1842 u44 44) u164 164),Z2700,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4110,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1191,Z2035,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z486 76),Z1511,Z2336,Z3649⟩,⟨(R u15 Z731 15),Z1659,Z2487,Z3951⟩,⟨Z1019,(R u37 Z1878 37),(R Z2802 u114 114),(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2852⟩,⟨⟨Z289,(R Z4133 u114 114),Z289,Z289⟩,Z1230,(R u57 Z2067 57),(R u126 Z3306 126)⟩,⟨(R u76 Z593 76),(R u15 Z1561 15),Z2388,Z3816⟩,⟨(R u76 Z815 76),Z1765,(R (R Z2618 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2891⟩,⟨⟨(R Z375 u136 136),(R Z4151 u124 124),(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3446⟩,⟨(R Z643 u5 5),Z1597,Z2416,Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),Z1801,Z2655,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),Z2017,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),Z2276,Z3545⟩,⟨Z699,Z1640,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3915 u124 124)⟩,⟨(R Z959 u20 20),Z1848,(R u37 (R u21 Z2720 21) 37),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4115 u106 106),Z179,Z179⟩,(R Z1203 u20 20),Z2045,Z3246⟩,⟨(R u15 Z524 15),(R Z1525 u62 62),Z2347,Z3665⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 (R u1 Z1678 1) 37),Z2548,Z3955⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),Z2813,(R Z4045 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2826⟩,⟨⟨(R u76 Z184 76),(R Z4120 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1216,Z2050,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u15 Z531 15),(R u126 Z1541 126),(R u126 Z2365 126),Z3690⟩,⟨Z777,Z1724,(R (R Z2563 u58 58) u178 178),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 Z1935 101),Z2862⟩,⟨⟨Z300,(R Z4138 u124 124),Z300,Z300⟩,(R u57 Z1245 57),Z2124,Z3319⟩,⟨(R u76 Z602 76),(R u15 Z1569 15),Z2394,Z3824⟩,⟨(R u76 Z820 76),Z1774,(R (R Z2642 u113 113) u123 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u101 Z1985 101),Z2907⟩,⟨⟨Z401,(R Z4157 u124 124),Z401,Z401⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2214,Z3496⟩,⟨(R (R Z666 u69 69) u79 79),Z1608,(R Z2434 u79 79),Z3904⟩,⟨(R Z904 u20 20),Z1814,Z2679,(R (R Z4017 u20 20) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4103 u106 106),Z141,Z141⟩,(R u85 Z1168 85),Z2025,(R u126 (R u122 Z3196 122) 126)⟩,⟨Z469,(R u85 Z1481 85),(R u101 Z2304 101),Z3604⟩,⟨Z721,Z1652,Z2475,(R Z3944 u90 90)⟩,⟨Z972,Z1866,Z2766,(R Z4034 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),Z2837⟩,⟨⟨Z190,(R Z4125 u114 114),Z190,Z190⟩,Z1221,Z2054,(R u126 Z3293 126)⟩,⟨(R u76 Z546 76),Z1553,(R u126 Z2375 126),Z3747⟩,⟨(R u15 Z786 15),Z1729,Z2594,Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z336,(R Z4143 u114 114),Z336,Z336⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R (R u76 Z612 76) u92 92),(R u15 Z1573 15),(R u15 Z2400 15),Z3866⟩,⟨(R Z827 u79 79),Z1787,(R (R Z2646 u113 113) u123 123),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z2911⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨Z678,(R (R Z1627 u28 28) u160 160),Z2444,Z3908⟩,⟨(R (R Z934 u90 90) u114 114),(R (R Z1839 u44 44) u164 164),(R (R Z2694 u114 114) u124 124),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4107,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1180,Z2031,Z3226⟩,⟨Z479,Z1501,Z2329,Z3637⟩,⟨(R u15 Z727 15),Z1656,Z2484,Z3948⟩,⟨Z984,Z1870,(R u126 Z2794 126),(R Z4038 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2841⟩,⟨⟨Z285,Z4129,Z285,Z285⟩,Z1226,Z2058,Z3300⟩,⟨Z558,Z1558,Z2385,Z3774⟩,⟨Z793,(R (R Z1759 u106 106) u114 114),Z2613,Z3989⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4076 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2886⟩,⟨⟨Z363,Z4148,Z363,Z363⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,Z3359⟩,⟨(R (R u76 Z616 76) u92 92),Z1586,Z2411,Z3872⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,Z2650,Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨(R Z429 u137 137),(R (R Z1393 u89 89) u123 123),(R u76 Z2258 76),Z3522⟩,⟨Z690,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3912⟩,⟨Z955,(R (R Z1843 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4111 u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1196,Z2042,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z496 76),Z1512,Z2340,Z3651⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3952⟩,⟨Z1021,(R u37 Z1879 37),Z2806,(R (R Z4042 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u37 Z1914 37),Z2855⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,Z1231,(R u57 Z2070 57),Z3310⟩,⟨(R u76 Z595 76),Z1562,(R u15 Z2389 15),Z3817⟩,⟨(R u76 Z816 76),Z1770,(R (R Z2619 u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4081 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2897⟩,⟨⟨(R Z378 u136 136),Z4153,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1341,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3449⟩,⟨Z650,(R Z1600 u79 79),Z2420,(R Z3900 u20 20)⟩,⟨Z883,Z1808,Z2658,Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),Z2019,(R u57 Z3117 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1456 21),(R u37 Z2278 37),Z3546⟩,⟨Z700,Z1641,Z2466,Z3917⟩,⟨Z967,Z1849,(R u101 (R u85 Z2736 85) 101),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z180,(R (R Z4116 u106 106) u114 114),Z180,Z180⟩,(R Z1205 u20 20),Z2046,Z3247⟩,⟨(R u15 Z525 15),Z1529,(R Z2353 u62 62),Z3666⟩,⟨(R (R u15 Z746 15) u143 143),(R u101 (R u65 Z1692 65) 101),Z2551,Z3956⟩,⟨(R Z1037 u92 92),(R u101 Z1890 101),Z2814,(R Z4046 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4052,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1044 21),(R u101 Z1896 101),Z2829⟩,⟨⟨(R u76 Z185 76),(R (R Z4121 u106 106) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1217,Z2051,(R Z3261 u125 125)⟩,⟨Z532,(R u126 Z1542 126),(R u126 Z2369 126),Z3696⟩,⟨(R u15 Z780 15),Z1726,(R (R Z2565 u58 58) u178 178),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2869⟩,⟨⟨(R u15 Z305 15),Z4140,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u57 Z1248 57),Z2126,Z3321⟩,⟨(R u76 Z604 76),(R u15 Z1570 15),(R u15 Z2395 15),Z3825⟩,⟨(R u76 Z821 76),Z1775,(R Z2643 u113 113),Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2908⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨(R (R Z668 u69 69) u79 79),Z1609,Z2435,Z3905⟩,⟨(R Z906 u20 20),Z1817,Z2680,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z148,Z4104,Z148,Z148⟩,(R u85 Z1169 85),Z2028,(R u126 (R u122 Z3203 122) 126)⟩,⟨Z476,(R u85 Z1487 85),(R u101 Z2311 101),Z3613⟩,⟨Z722,(R Z1653 u92 92),Z2476,Z3945⟩,⟨Z980,Z1867,(R Z2777 u62 62),(R Z4035 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2838⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,Z1222,Z2055,(R u126 Z3294 126)⟩,⟨(R u76 Z547 76),Z1554,(R Z2377 u106 106),Z3749⟩,⟨(R u15 Z787 15),Z1732,Z2600,Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z4144 u114 114),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1296,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u76 Z613 76),Z1580,(R u15 Z2401 15),Z3868⟩,⟨Z830,Z1788,Z2647,(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z406,(R Z4166 u124 124),Z406,Z406⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z681,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2450,Z3909⟩,⟨Z936,(R (R Z1840 u44 44) u164 164),(R (R Z2695 u114 114) u124 124),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,Z1182,Z2033,Z3231⟩,⟨(R Z480 u12 12),Z1503,Z2330,Z3644⟩,⟨(R u15 Z729 15),(R Z1657 u92 92),Z2485,Z3949⟩,⟨Z985,(R u37 Z1873 37),Z2795,(R (R Z4039 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z2849⟩,⟨⟨Z287,(R Z4130 u124 124),Z287,Z287⟩,Z1227,Z2059,(R u126 Z3304 126)⟩,⟨(R Z564 u79 79),(R u15 Z1559 15),(R u15 Z2386 15),Z3810⟩,⟨Z797,(R (R Z1762 u106 106) u114 114),(R (R Z2615 u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2888⟩,⟨⟨Z370,Z4149,Z370,Z370⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384⟩,⟨(R (R u76 Z617 76) u92 92),Z1588,Z2413,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,Z2652,Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1144 21),Z2011,(R u57 Z2927 57)⟩,⟨(R u65 Z434 65),Z1447,(R u76 Z2267 76),Z3524⟩,⟨(R Z697 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3913⟩,⟨Z956,(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),(R (R Z4026 u20 20) u114 114)⟩⟩,⟨⟨⟨Z177,Z4113,Z177,Z177⟩,Z1197,Z2043,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z510 u90 90) u106 106),Z1517,Z2342,Z3661⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1672 1) 37),Z2511,(R Z3953 u114 114)⟩,⟨Z1022,(R u37 Z1882 37),Z2811,(R Z4043 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2856⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,Z1232,(R u57 Z2074 57),(R Z3315 u124 124)⟩,⟨(R u76 Z596 76),(R u15 Z1563 15),Z2390,Z3820⟩,⟨Z817,Z1771,Z2626,Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4082 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2901⟩,⟨⟨Z395,Z4154,Z395,Z395⟩,Z1358,(R (R Z2196 u59 59) u171 171),Z3488⟩,⟨Z651,(R Z1603 u79 79),Z2425,(R Z3901 u90 90)⟩,⟨Z901,Z1809,Z2659,(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),Z2020,(R u57 Z3118 57)⟩,⟨Z459,(R u21 Z1458 21),(R u37 Z2281 37),Z3547⟩,⟨Z718,Z1642,Z2470,Z3941⟩,⟨Z969,Z1851,(R u101 (R u85 Z2742 85) 101),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4117 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1213,Z2047,Z3257⟩,⟨Z528,(R u126 Z1530 126),(R Z2354 u62 62),Z3668⟩,⟨(R (R u15 Z747 15) u143 143),(R u101 (R u65 Z1698 65) 101),Z2557,Z3957⟩,⟨Z1038,(R u101 Z1891 101),Z2815,(R (R Z4047 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4053,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2830⟩,⟨⟨Z186,(R Z4123 u106 106),Z186,Z186⟩,Z1219,Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u76 Z541 76),(R u126 Z1546 126),Z2370,Z3742⟩,⟨(R u15 Z781 15),Z1727,(R (R Z2566 u58 58) u178 178),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z2872⟩,⟨⟨(R Z323 u5 5),(R Z4141 u114 114),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1251 57),Z2135,Z3322⟩,⟨(R u76 Z606 76),Z1571,(R u15 Z2398 15),Z3854⟩,⟨(R u76 Z822 76),Z1782,(R (R Z2644 u113 113) u123 123),Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4087 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2909⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,(R (R Z1367 u59 59) u155 155),(R Z2218 u105 105),Z3501⟩,⟨(R (R Z670 u69 69) u79 79),Z1614,Z2437,Z3906⟩,⟨Z921,Z1818,Z2683,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z154,Z4105,Z154,Z154⟩,(R u85 Z1170 85),Z2029,(R u126 (R Z3208 u125 125) 126)⟩,⟨Z477,(R (R Z1496 u89 89) u125 125),(R u101 Z2317 101),Z3632⟩,⟨Z723,(R Z1654 u92 92),Z2482,Z3946⟩,⟨Z982,Z1868,(R Z2778 u62 62),(R Z4036 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2839⟩,⟨⟨Z262,Z4127,Z262,Z262⟩,Z1223,Z2056,Z3298⟩,⟨(R u76 Z548 76),(R u15 Z1556 15),Z2382,Z3756⟩,⟨Z791,Z1735,Z2601,Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z1957,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z4145 u114 114) u124 124),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨(R (R u76 Z614 76) u92 92),Z1583,(R u15 Z2402 15),Z3870⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,Z2648,Z4003⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨(R u1 Z408 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2254,Z3519⟩,⟨Z684,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3910 u114 114)⟩,⟨Z953,(R Z1841 u164 164),(R (R Z2699 u114 114) u124 124),(R (R Z4023 u20 20) u106 106)⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,Z1190,Z2034,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u12 12),Z1506,Z2333,Z3645⟩,⟨(R u15 Z730 15),(R Z1658 u92 92),Z2486,(R Z3950 u106 106)⟩,⟨Z988,(R u37 Z1874 37),(R u126 Z2799 126),(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u37 Z1911 37),Z2850⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,Z1229,Z2060,(R u126 Z3305 126)⟩,⟨(R u76 Z592 76),Z1560,Z2387,Z3813⟩,⟨(R u76 Z814 76),(R (R Z1763 u106 106) u114 114),(R (R Z2616 u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),Z2889⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨Z618,Z1592,Z2414,Z3898⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,Z2653,Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1154 u151 151),Z2016,(R u57 Z2928 57)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),(R (R Z2270 u106 106) u124 124),Z3525⟩,⟨Z698,Z1634,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3914⟩,⟨(R Z957 u20 20),Z1845,(R u37 (R u21 Z2719 21) 37),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4114 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1202,Z2044,(R (R Z3237 u59 59) u191 191)⟩,⟨Z512,(R Z1524 u62 62),Z2344,Z3663⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1677 1) 37),Z2547,Z3954⟩,⟨Z1034,(R u37 (R Z1888 u5 5) 37),Z2812,(R Z4044 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2858⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),(R u57 Z2076 57),Z3317⟩,⟨(R u76 Z598 76),(R u15 Z1565 15),(R u15 Z2391 15),Z3821⟩,⟨Z818,Z1772,Z2630,(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2905⟩,⟨⟨Z399,Z4155,Z399,Z399⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2201,Z3491⟩,⟨Z654,(R Z1605 u79 79),(R Z2430 u79 79),Z3902⟩,⟨Z902,Z1811,Z2661,(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2022,(R u57 Z3124 57)⟩,⟨Z465,(R Z1470 u157 157),(R u37 Z2284 37),Z3560⟩,⟨Z719,Z1646,Z2471,Z3942⟩,⟨Z970,Z1861,Z2753,(R (R Z4031 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4118 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1214,Z2048,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u15 Z529 15),(R u126 Z1536 126),(R u126 Z2358 126),Z3670⟩,⟨(R (R u15 Z748 15) u143 143),Z1712,Z2560,(R Z3958 u124 124)⟩,⟨(R Z1039 u92 92),(R u101 Z1892 101),Z2823,(R Z4049 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
