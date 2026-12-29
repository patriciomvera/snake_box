import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568061 : Store4 := (node (node (node (node (node (lf 548875) (lf 15637749927) (lf 48934106587159) (lf 3359035)) (node (lf 7674638256168252833928) (lf 63225878454323) (lf 6376054815) (lf 3375473)) (node (lf 101715094462613) (lf 12550824107) (lf 129758144315562) (lf 100066027552796)) (node (lf 10805829787) (lf 58829979607051) (lf 136905573990584) (lf 126456320278586))) (node (node (lf 10134560903) (lf 102815948431499) (lf 5973401685) (lf 3293509)) (node (lf 14161240211) (lf 1482805) (lf 133606435250403) (lf 3473785)) (node (lf 50029859659787) (lf 1532087) (lf 62129454063665) (lf 10603749406)) (node (lf 270361) (lf 1695823) (lf 3260675) (lf 13825253454))) (node (node (lf 5033385995) (lf 15906218155) (lf 51133398212635) (lf 3490135)) (node (lf 30238650327047) (lf 170427993702438) (lf 127558852821190) (lf 10939924496)) (node (lf 120407194820747) (lf 47834057990151) (lf 63228563054643) (lf 13825761358)) (node (lf 434217) (lf 7583965201) (lf 3424537) (lf 131956025983066))) (node (node (lf 647185) (lf 7583703081) (lf 6241869909) (lf 3424615)) (node (lf 118208171532435) (lf 136901614182553) (lf 136904835915945) (lf 10939990040)) (node (lf 121506572230797) (lf 1908935) (lf 13724918087123332661300) (lf 102266795671606)) (node (lf 56628540137479) (lf 102158438002440724053245970) (lf 3162411) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 12416524425) (lf 12617996333166656798742) (lf 3277117)) (node (lf 3422740499) (lf 63225610002451) (lf 6241787937) (lf 3482023)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 62129722712109) (lf 117658213859356)) (node (lf 18144022470681) (lf 129206509461643) (lf 15906611389) (lf 136351925076026))) (node (node (lf 13356032135) (lf 837764100167843978) (lf 8120901717) (lf 3342663)) (node (lf 99516339658901) (lf 7852236853) (lf 827491) (lf 3416479)) (node (lf 85231410240267290920763402) (lf 4094042145) (lf 1657386792259289136) (lf 10604027934)) (node (lf 88521357598865) (lf 12322848423588720623686) (lf 3350935) (lf 133054732320846))) (node (node (lf 11476885643) (lf 12684992653) (lf 12765570287955624935450) (lf 3244381)) (node (lf 84022336846697872777953286) (lf 12416639155) (lf 127008761233574) (lf 113259361976336)) (node (lf 6862900449933387776138) (lf 14430101703) (lf 1666395090623021106) (lf 14631067738)) (node (lf 1482915) (lf 132505178595473) (lf 3359007) (lf 16107044965))) (node (node (lf 253959) (lf 7583703085) (lf 6241755165) (lf 3211625)) (node (lf 118209782210711) (lf 1116994424628641944) (lf 16712016041) (lf 113259898847256)) (node (lf 121508719730829) (lf 1712265) (lf 16712114357) (lf 119858981978166)) (node (lf 127005875298439) (lf 133605361344659) (lf 3440943) (lf 127005875298439)))) (node (node (node (lf 89070240874630) (lf 3959791659) (lf 118211661586583) (lf 3440961)) (node (lf 5570453523) (lf 133602945179827) (lf 1585318752055590944) (lf 3424627)) (node (lf 7969822190145161560200) (lf 11658617006051033448476) (lf 132507057873069) (lf 128653330300956)) (node (lf 2214846489) (lf 128656686538890) (lf 15839494332) (lf 827459))) (node (node (lf 10268778631) (lf 7315234859) (lf 16711885015) (lf 3490127)) (node (lf 17044108140563) (lf 16443154611) (lf 1892455) (lf 3441023)) (node (lf 102814874558611) (lf 21475229728) (lf 132506990739664) (lf 133051511095326)) (node (lf 319523) (lf 13960339658) (lf 3547567) (lf 126458199326806))) (node (node (lf 1155085) (lf 401451) (lf 121510733373595) (lf 3440993)) (node (lf 118207768879251) (lf 12282290327) (lf 66527500754985) (lf 126453501706256)) (node (lf 8043618172539877081226) (lf 14430036103) (lf 134156727894226) (lf 15704342563)) (node (lf 98967590600866) (lf 63227757764691) (lf 3522847) (lf 131956831289446))) (node (node (lf 9961593097067841011718) (lf 132503030800529) (lf 778331) (lf 3457387)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 8117414157133615939724) (lf 1044953874766020744) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 1384489) (lf 1089990970954113170) (lf 3277107) (lf 1384489)))) (node (node (node (lf 319495) (lf 7181131819) (lf 972895731106496662) (lf 3547567)) (node (lf 10403111059) (lf 133603213598867) (lf 63229100089443) (lf 3252619)) (node (lf 50031738724379) (lf 12685107373) (lf 1974385) (lf 10603487262)) (node (lf 2214830097) (lf 7315497035) (lf 3162371) (lf 16241279043))) (node (node (lf 1138699) (lf 90673421238059478307651596) (lf 136354006220952) (lf 3293523)) (node (lf 47832447000599) (lf 12685058197) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 120409073885339) (lf 811075) (lf 1085497268139327664) (lf 12482723875)) (node (lf 1368227) (lf 5436465229) (lf 3162391) (lf 136353804124246))) (node (node (lf 94567664820362) (lf 1450033) (lf 120960977551514) (lf 3539297)) (node (lf 100615582834823) (lf 101717107875993) (lf 136905372803303) (lf 136349106503696)) (node (lf 86322065875085) (lf 127007486173319) (lf 2007157) (lf 16241279011)) (node (lf 56628540153895) (lf 50033618214931) (lf 3309861) (lf 133056611369066))) (node (node (lf 936836693155217544) (lf 131953274978448) (lf 6376087639) (lf 3244397)) (node (lf 10330573015638421454868) (lf 1414162721943142426) (lf 130307900137643) (lf 136349643374616)) (node (lf 2214846491) (lf 58829979623499) (lf 136905641238745) (lf 113262180548666)) (node (lf 7046832169) (lf 7852466261) (lf 3424567) (lf 7046832169))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416589993) (lf 47834326425623) (lf 3391803)) (node (lf 1204243) (lf 63225475784723) (lf 6375989279) (lf 3408241)) (node (lf 119307280507029) (lf 12550824091) (lf 129207784521898) (lf 102265050841116)) (node (lf 10805829783) (lf 99740291179273090748661770) (lf 136904768684216) (lf 128655343566906))) (node (node (lf 11208302727) (lf 129205167038635) (lf 8120901719) (lf 3342661)) (node (lf 14161436819) (lf 4094074931) (lf 128658297348258) (lf 3539321)) (node (lf 50031738740763) (lf 1532063) (lf 1657386792527921232) (lf 113260301500446)) (node (lf 270353) (lf 44535523139655) (lf 3285391) (lf 126457662455886))) (node (node (lf 10403029131) (lf 12685025453) (lf 50033349713947) (lf 3359067)) (node (lf 47830836371463) (lf 170427993702422) (lf 127558852821158) (lf 100065222246416)) (node (lf 120409073901723) (lf 56630151012359) (lf 1666395641519816786) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 12396716465226540220432) (lf 3490073) (lf 136354072559706))) (node (node (lf 253963) (lf 401425) (lf 6241869901) (lf 3457383)) (node (lf 118209782145171) (lf 833265998702641304) (lf 16712081641) (lf 100065759117336)) (node (lf 121508719730843) (lf 1630345) (lf 16712114419) (lf 12214362166)) (node (lf 88859811120682653817520134) (lf 133605361377491) (lf 3309867) (lf 88859811120682653817520134)))) (node (node (node (lf 1204363) (lf 15637881001) (lf 12617996332616565440534) (lf 3350935)) (node (lf 5570224147) (lf 63225878437907) (lf 5973352481) (lf 3506545)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 13429720636300764741676) (lf 119857237147676)) (node (lf 2214846493) (lf 129207314768011) (lf 16376496348) (lf 13825065027))) (node (node (lf 891803995751907463) (lf 1053936882281627786) (lf 5973385241) (lf 3342667)) (node (lf 98966248267922) (lf 12416622771) (lf 860261) (lf 3359103)) (node (lf 87421711769747) (lf 21475328048) (lf 132507057856721) (lf 126454441230366)) (node (lf 88521223381137) (lf 114912858300615) (lf 3449251) (lf 136353267253326))) (node (node (lf 13624369291) (lf 15906349229) (lf 12765570287405265141786) (lf 3293533)) (node (lf 84023517438318590189256710) (lf 101717107957927) (lf 1908841) (lf 117657408552976)) (node (lf 8043618172539944263826) (lf 15503843527) (lf 134706483716307) (lf 1335397)) (node (lf 1417385) (lf 16174948497) (lf 3408159) (lf 16241279077))) (node (node (lf 5301854215) (lf 7583703081) (lf 12839352759550854397980) (lf 3342697)) (node (lf 118209782145159) (lf 1531963) (lf 1925227) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 1908953) (lf 136355885498548) (lf 12214640694)) (node (lf 819747502366670982) (lf 119861130453138) (lf 3457327) (lf 819747502366670982)))) (node (node (node (lf 1105927) (lf 7181017131) (lf 118761685926086) (lf 3473729)) (node (lf 10403094675) (lf 133603213615283) (lf 1585318751787155488) (lf 3277173)) (node (lf 1269787) (lf 103916399665309) (lf 15906726061) (lf 131951865233436)) (node (lf 2214846481) (lf 128657491845258) (lf 134156258083004) (lf 15435874371))) (node (node (lf 92919001391241) (lf 4094042157) (lf 14564384921) (lf 3178833)) (node (lf 30238247673875) (lf 12685090997) (lf 57731273482311) (lf 3473791)) (node (lf 120407060603027) (lf 581699) (lf 132506990739632) (lf 136350046027806)) (node (lf 352291) (lf 13960339654) (lf 3383707) (lf 128657222615126))) (node (node (lf 86321394720907) (lf 401447) (lf 120410684874907) (lf 3473761)) (node (lf 87421443301511) (lf 828762948696850582) (lf 66528037642281) (lf 128652524994576)) (node (lf 1286173) (lf 15503777927) (lf 134156727894194) (lf 15704809578)) (node (lf 1368103) (lf 63228026200147) (lf 3178789) (lf 133056342933606))) (node (node (lf 1187857) (lf 97318323159184) (lf 778327) (lf 3506539)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 8117414155484147122316) (lf 1663051) (lf 206716307144808) (lf 133053121708086)) (node (lf 3288670247) (lf 5973385299) (lf 3309875) (lf 3288670247)))) (node (node (node (lf 581639) (lf 7181000715) (lf 118761685827734) (lf 3178821)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 32437673615379) (lf 12685107357) (lf 62129722695761) (lf 10940039198)) (node (lf 270365) (lf 6241787981) (lf 3187075) (lf 16643981379))) (node (node (lf 221195) (lf 11879686315) (lf 1794139) (lf 3359063)) (node (lf 30238650327059) (lf 16443220149) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 102815008776339) (lf 1459221260487196738) (lf 1990771) (lf 12483584058)) (node (lf 1400995) (lf 7583965263) (lf 3277079) (lf 14630559834))) (node (node (lf 2080514059) (lf 401453) (lf 990912328639266970) (lf 3162467)) (node (lf 118207768879239) (lf 136901614297257) (lf 16175145191) (lf 85772107743256)) (node (lf 103914386186389) (lf 127008023044231) (lf 66528306159701) (lf 16241680498)) (node (lf 3691307015) (lf 63227757748243) (lf 3326245) (lf 136355146301546))) (node (node (lf 936845489248239752) (lf 1466419) (lf 6376087631) (lf 3309933)) (node (lf 10330573015638421454856) (lf 12685107379) (lf 129207851638955) (lf 86871887822876)) (node (lf 2214846487) (lf 58829979639883) (lf 136905641107641) (lf 117660227125306)) (node (lf 11879653543) (lf 7852499029) (lf 3473719) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 12617996333166656897094) (lf 3506491)) (node (lf 1812111379) (lf 32439284424723) (lf 6241853521) (lf 3441009)) (node (lf 101715631349911) (lf 846779546229620890) (lf 1941613) (lf 10469531676)) (node (lf 87971601793174) (lf 129207314800843) (lf 16443613405) (lf 131953878499386))) (node (node (lf 11208417415) (lf 129204227498123) (lf 5973401625) (lf 3162439)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 133056343859362) (lf 3187075)) (node (lf 50031738707987) (lf 1499295) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 88521357631641) (lf 5436465227) (lf 3293443) (lf 128656685744206))) (node (node (lf 11476770955) (lf 11879686285) (lf 12765570287955625001034) (lf 3391835)) (node (lf 47832447049751) (lf 170427993604118) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 120409073868947) (lf 56630687883271) (lf 1666395641519816754) (lf 14362632278)) (node (lf 1384611) (lf 16174948559) (lf 3522841) (lf 15435874405))) (node (node (lf 5301854219) (lf 925745) (lf 6241869853) (lf 3539303)) (node (lf 100615985488007) (lf 1116994424628740264) (lf 136905372803241) (lf 102264782405656)) (node (lf 121506572181645) (lf 1777873) (lf 136905641320629) (lf 113261912113206)) (node (lf 100616656707719) (lf 120410953375891) (lf 3457325) (lf 100616656707719)))) (node (node (node (lf 1335435) (lf 8560118009301034123400) (lf 119311441748167) (lf 3375425)) (node (lf 3422773267) (lf 92487031301390908245950482) (lf 1585318752055656528) (lf 3359091)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 13429734148748914294828) (lf 10469810204)) (node (lf 2214846493) (lf 128657491869899) (lf 16376496316) (lf 14362001475))) (node (node (lf 84122371432583) (lf 1417261) (lf 66526426865689) (lf 3359055)) (node (lf 98966516703378) (lf 12685058227) (lf 893029) (lf 3383707)) (node (lf 87421711769739) (lf 21475328032) (lf 132507057856689) (lf 128653464518686)) (node (lf 88521290514576) (lf 114363102478534) (lf 3482023) (lf 119861129461846))) (node (node (lf 13624500363) (lf 15906218125) (lf 121510733439179) (lf 3318163)) (node (lf 87421443301523) (lf 101717107957911) (lf 66528037642343) (lf 119856431841296)) (node (lf 8043618172539944263818) (lf 13893165191) (lf 134706483585203) (lf 15435874339)) (node (lf 1482921) (lf 1728595) (lf 3440927) (lf 16643981413))) (node (node (lf 647175) (lf 7583703057) (lf 14832853149) (lf 3359083)) (node (lf 6715326495144419672198) (lf 33539064487979) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 8117288054694580748428) (lf 1777801) (lf 2039929) (lf 126456051843126)) (node (lf 1035927981128999074) (lf 133055269986450) (lf 3522863) (lf 1035927981128999074)))) (node (node (node (lf 73735) (lf 58827831877675) (lf 972895731106496662) (lf 3506497)) (node (lf 12013707411) (lf 133602810945683) (lf 1585317652275527712) (lf 3309941)) (node (lf 32437673631771) (lf 12685107381) (lf 16175177901) (lf 133051376877596)) (node (lf 270367) (lf 5436448843) (lf 134156258083004) (lf 15704342595))) (node (node (lf 10268844169) (lf 7315267629) (lf 136903762043033) (lf 3211601)) (node (lf 30238650343447) (lf 12416622741) (lf 57731273482279) (lf 3506559)) (node (lf 102814874558603) (lf 614467) (lf 132506990543024) (lf 12214255651)) (node (lf 417827) (lf 13893189830) (lf 3162383) (lf 131955757547606))) (node (node (lf 95118293049483) (lf 352295) (lf 120960977617098) (lf 3490145)) (node (lf 100615985504407) (lf 101717107974297) (lf 13282160193960349040680) (lf 131951059927056)) (node (lf 51131384569877) (lf 127008023109831) (lf 134156727763122) (lf 16107044899)) (node (lf 3691323431) (lf 63227623530515) (lf 3195173) (lf 136354877866086))) (node (node (lf 5436088337) (lf 131953275011240) (lf 778319) (lf 3539307)) (node (lf 1253401) (lf 1414163272303001626) (lf 130307900334283) (lf 131951596797976)) (node (lf 8117414157133615890572) (lf 50033081294923) (lf 206716307144792) (lf 136351656640566)) (node (lf 7046766631) (lf 6241820755) (lf 3359031) (lf 7046766631)))) (node (node (node (lf 2617434119) (lf 58827831861259) (lf 118211594469526) (lf 3195205)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 50029859659795) (lf 12685058205) (lf 62129722695729) (lf 100066161770526)) (node (lf 2214797329) (lf 7315529805) (lf 3195139) (lf 117661569302606))) (node (node (lf 352267) (lf 12684992683) (lf 51133398278219) (lf 3408215)) (node (lf 47830836371475) (lf 16443154581) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 120407194820755) (lf 1630279) (lf 64329148555315) (lf 548899)) (node (lf 1466531) (lf 5436465169) (lf 3293463) (lf 126458467762266))) (node (node (lf 253969) (lf 7583703085) (lf 120410617757850) (lf 3342691)) (node (lf 118209782161559) (lf 136901614297241) (lf 132506789404841) (lf 86871619387416)) (node (lf 121506572230805) (lf 1712327) (lf 66528306159669) (lf 16643981347)) (node (lf 6912663591) (lf 63228026183699) (lf 3162407) (lf 133057014022256))) (node (node (lf 936845490254913676) (lf 32439284441139) (lf 6376087583) (lf 3342701)) (node (lf 88520954929301) (lf 12685107371) (lf 129758144512202) (lf 10469269532)) (node (lf 2080595991) (lf 50033081278475) (lf 136905574121688) (lf 119859250413626)) (node (lf 12416524455) (lf 6241820693) (lf 3506487) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 12617996333166656897046) (lf 3522875)) (node (lf 1812127763) (lf 63225878470707) (lf 6241853473) (lf 3457393)) (node (lf 6789122479188201341064) (lf 1548349) (lf 62129722712141) (lf 113260167282716)) (node (lf 1318945) (lf 120410416439435) (lf 16443482301) (lf 133053390143546))) (node (node (lf 13355901063) (lf 129205167022219) (lf 66526426882073) (lf 3211591)) (node (lf 86321931657363) (lf 4094074901) (lf 133056612294818) (lf 3219847)) (node (lf 50031738707979) (lf 12483739806) (lf 1657386792527724592) (lf 119857371365406)) (node (lf 88521357631633) (lf 5436465223) (lf 3326211) (lf 131955220676686))) (node (node (lf 13624254603) (lf 15906250925) (lf 12765570287955625000986) (lf 3490139)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 127558852591782) (lf 9664225296)) (node (lf 120409073868939) (lf 12027736546106338197510) (lf 1666395641519685682) (lf 14630469667)) (node (lf 1417379) (lf 14027448465) (lf 3244315) (lf 15704342629))) (node (node (lf 647179) (lf 7583703057) (lf 6241820701) (lf 3178857)) (node (lf 118208171532423) (lf 1116994424628740248) (lf 16175145129) (lf 10201096216)) (node (lf 121508719730837) (lf 1908945) (lf 16443662517) (lf 117659958689846)) (node (lf 127005875314855) (lf 133605092909203) (lf 3359023) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 1400875) (lf 119311441748119) (lf 3408193)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 1585318752055656480) (lf 3391859)) (node (lf 7969822190145161576584) (lf 4094074909) (lf 16175177963) (lf 126454307012636)) (node (lf 2214846489) (lf 119860593516682) (lf 16376365244) (lf 14630469699))) (node (node (lf 92918464454791) (lf 4094009387) (lf 8120901657) (lf 3457359)) (node (lf 1237015) (lf 12148170901) (lf 958565) (lf 3408255)) (node (lf 120407194837147) (lf 175925887369248) (lf 132506789224625) (lf 131951999451166)) (node (lf 1335331) (lf 114363102478534) (lf 3514795) (lf 14362124374))) (node (node (lf 909820593553113227) (lf 3288686631) (lf 121510733439131) (lf 3375457)) (node (lf 100615582834835) (lf 12416639143) (lf 62129454243881) (lf 9664503824)) (node (lf 8043618171440365453450) (lf 15503909063) (lf 133605898215603) (lf 15436374118)) (node (lf 1482925) (lf 50033618231379) (lf 3490079) (lf 128658296356966))) (node (node (lf 647199) (lf 132503030833297) (lf 14832844956) (lf 3391851)) (node (lf 7895918115861830975622) (lf 33539064487963) (lf 1630362445917470762) (lf 10201374744)) (node (lf 8117414157133615939732) (lf 1908873) (lf 66528306077785) (lf 128655075131446)) (node (lf 1035920284480454790) (lf 133055538421906) (lf 3162419) (lf 1035920284480454790)))) (node (node (node (lf 188423) (lf 3959775243) (lf 118761685926038) (lf 3522881)) (node (lf 14161191059) (lf 133602945163411) (lf 1859683) (lf 3342709)) (node (lf 50029859676187) (lf 103916399599773) (lf 131957302050988) (lf 136349911810076)) (node (lf 2214830105) (lf 6241755211) (lf 3129438) (lf 16107044931))) (node (node (lf 11342651529) (lf 7315365933) (lf 16711884953) (lf 3162451)) (node (lf 47830836387863) (lf 16443187381) (lf 57731273252903) (lf 3539327)) (node (lf 120407060603019) (lf 680003) (lf 132506722107568) (lf 12215148598)) (node (lf 811043) (lf 1712209) (lf 3211535) (lf 133055269191766))) (node (node (lf 95118293082253) (lf 166029477363750) (lf 120960977617050) (lf 3514795)) (node (lf 118208171548823) (lf 136901614297269) (lf 13282196226605860028456) (lf 133050571571216)) (node (lf 121506840682651) (lf 118211393151111) (lf 133605831098546) (lf 16107462768)) (node (lf 6912548903) (lf 63228026216531) (lf 3260709) (lf 131957099724906))) (node (node (lf 792721505079361672) (lf 131953275011216) (lf 778271) (lf 3178861)) (node (lf 48930482233367) (lf 1414163272302936090) (lf 130307900334251) (lf 133051108442136)) (node (lf 1302559) (lf 58829174317131) (lf 206716307046488) (lf 12482797626)) (node (lf 3288670217) (lf 7852433491) (lf 3408183) (lf 3288670217)))) (node (node (node (lf 4764917767) (lf 90068884532266470469812234) (lf 1777753) (lf 3227973)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 32437673615371) (lf 12684992669) (lf 62129722499121) (lf 102265185058846)) (node (lf 2214797329) (lf 7315628109) (lf 3227907) (lf 119860592590926))) (node (node (lf 614411) (lf 11611234445) (lf 51133398278171) (lf 3424599)) (node (lf 47832446984211) (lf 1499191) (lf 1612345298024710182) (lf 9663963152)) (node (lf 102815008776331) (lf 56630687948871) (lf 64329148424243) (lf 13825064995)) (node (lf 1859747) (lf 7583965261) (lf 3375385) (lf 128657491050586))) (node (node (lf 5301854225) (lf 401449) (lf 1810525) (lf 3359079)) (node (lf 100615985488019) (lf 136901614280857) (lf 16712016103) (lf 10200834072)) (node (lf 103914386186381) (lf 1777863) (lf 13724904574675183108148) (lf 16644333688)) (node (lf 6912532487) (lf 102157552558725185994768402) (lf 3309863) (lf 136355548954736))) (node (node (lf 936845490254913672) (lf 63225610018867) (lf 6376054863) (lf 3285391)) (node (lf 84122774184073) (lf 103916399583387) (lf 129758144512170) (lf 10940022812)) (node (lf 10551960966121102983190) (lf 58829174300683) (lf 136905574121656) (lf 12483076154)) (node (lf 11342766217) (lf 1761367) (lf 3522871) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a3f1c3e30825 0x11d41d447e5895a 0xec23f4c3bb0fcf 0x1b423f5c3b506ba) (w 0x1ab432f47ed80ba 0x172635685c88cbf 0x17a23f7c17f0c1a 0x1ab430647f18d3e)) (q (w 0x1f7c21786f48fe7 0x1fde091817e8feb 0x1ccc3c48471032a 0x16c430b47f98f86) (w 0x1a723fdc3310c2f 0x1ffe30887fd8d3e 0x1a12400c3310ae6 0x1302401c69d0d3e))) (q (q (w 0x1ab42f348058942 0x1a7434f86508bcf 0x124a403c4930d3b 0x15c2404c19508ee) (w 0x1724327480b899a 0x16cc3558596901b 0x203e356869a8b67 0x193c408c6ad0d55)) (q (w 0x205624988138b2e 0x180240bc65f0d35 0x19342ec46018d5a 0x206619d81c30c42) (w 0x12fc40dc5ad0cc5 0x2046408869a903b 0x203c2fa481f8b2e 0x208620883b4901f)))) (q (q (q (w 0x1742411c3650765 0x1a6433c48258b62 0x142e19d850b0c3e 0xeca413c1dd04ad) (w 0x9941984829876e 0x1f0423287129057 0x20be35a8596905b 0x17442cb85b10d6d)) (q (w 0x20c618687128ba3 0xeb2419c33d0765 0x36c20d4835878e 0x11c423987ac906f) (w 0x20ee1c383b49073 0x20f623884770e4d 0x4241fc60d0661 0x1ef2420c1bd0532))) (q (q (w 0x17ba421c7ad06aa 0xa342e985ef8d4a 0x134c29248458386 0xd9420d426184c2) (w 0xaac14d484786ba 0x8f4120858c9093 0x2136300860c9097 0x14c2427c32d05e6)) (q (w 0x10d42c148518a1e 0x21562b1855490a7 0x15f242bc50f09f9 0x1d14008485989c6) (w 0x35c219810890b7 0x217e32b865490bb 0xcbc24888618c2a 0x18be344862e90c7))))) (q (q (q (q (w 0x17e2318c6570c61 0x203424845ab8b56 0x190e3568642901b 0x172c301c6a90c05) (w 0x1d263a4801090cb 0x4b439dc73b0021 0xd541d648678256 0x1ac6358859690d3)) (q (w 0x17aa435c861065d 0x2c0a545eb8b5a 0x12043ce414b829a 0x11fc392414d8e46) (w 0x17d20a6c14d0906 0x203c16244838d5a 0x21b6241860c8beb 0x18ea31fc69f0c7d))) (q (q (w 0x21be34d863b8d5a 0x42438c5ab0b99 0x16c42f647378e6e 0x1d9c21187748bdb) (w 0x21d631d864e90e7 0x17c22d7c5af0b9d 0x168e2eb828f0b46 0xcea2e7c74503a1)) (q (w 0x16a42ed45f18c36 0x158c2c045a98386 0x1d16239877a8bb7 0x13fa43bc5630aa5) (w 0x1ab431648798942 0x21ee35486448c5b 0xeca43ec3550765 0x158c2be487f8692)))) (q (q (q (w 0x17e63f885f89103 0x1fc63e983d70f79 0x165c19787f30d55 0x1e04186870e8d57) (w 0x1d063a080108fe7 0x220e23984770e49 0x1cc4442c4990e59 0x2b2444c477110f)) (q (w 0x11dc38d488b855e 0x223e1ae8536911b 0x14da0f7c1b903dd 0x14ca448c1fb0402) (w 0x1ad2449c53506ce 0xdac29b46b58cae 0x16b4343489586ca 0x19b6356866c912f))) (q (q (w 0xb9a44cc3590765 0xcc2173c2e9039a 0x1a7c34842e984c6 0x226e02280768d23) (w 0xeca346c6ad0d19 0x73c17246ad86ae 0x80c139489d8396 0x7b60fe81ec913f)) (q (w 0x228634786a90bed 0x2136196884d05e9 0x174c451c6a50b31 0x86c452c1c30006) (w 0x132c2b948a78426 0x22ae2ad85749153 0x1a3a456c42f0ae9 0x1664001468f8d52)))))) (q (q (q (q (q (w 0x9c1d945998b36 0xb1440785768b37 0x22c610c8788915f 0x1d92459c4750f51) (w 0x11d43cf48b588ea 0x77416248b788e2 0x16c62d886069173 0x1292303c1dd097d)) (q (w 0x16b42fd44a5837e 0x12402585029177 0x22fe1c283b4917b 0xe14460c4730f39) (w 0x14a2461c4751072 0x15da462c3c104ce 0x143c27f48c7899a 0x16b62d686129193))) (q (q (w 0x232e23a84770e45 0x162a466c83d070a 0xc3442648cf8ab2 0x16b62d68686909b) (w 0x1564468c3070b1d 0x2356287858a91a7 0x1b7246bc2871099 0x11dc38e48d988ee)) (q (w 0x2376143854891b7 0x230246fc56f0a85 0x223400848c188ea 0xcb443682c2911b) (w 0x10cc068841491c3 0x150c28288ce882b 0x238e2ac858e919f 0x1cb2472c14508ad)))) (q (q (q (w 0x1a2433848e788ee 0x164415d858a8ce3 0xb0445d866291d3 0xa1c17a4663897e) (w 0x23ae10c84f09177 0x17dc337c6a90cdd 0x11d43a045f789e6 0x23be1e283b291db)) (q (w 0x1642478c49909e5 0x23d618388f38a0a 0x14c247bc5b105e5 0x225c46248f989b6) (w 0x23ee0ee82c0918b 0x14da47ec50509d9 0x11c43de48ff84b2 0x240e23a87a29203))) (q (q (w 0x18de30d86a50c6d 0x1172482c5590ae9 0x98c36a4907870a 0xd2c1d9490984ca) (w 0x24361a4841a9217 0x1982487c3e308b9 0xd541da46618d3e 0x17d62fa85729223)) (q (w 0x244e01280290839 0x107248ac3490759 0x17e412b491786ae 0x109c2ba45f9858a) (w 0x9e40e582769233 0x9e622683ae84ef 0xec21d7c8cf09d9 0xaac171491b8096))))) (q (q (q (q (w 0x247e1c5845c923b 0xeca490c67109e1 0x1b84008492386be 0xc451861a8dc3) (w 0xa14452461b8676 0x71400848a384fa 0x249624b8552838b 0x123a493c4750f49)) (q (w 0x195c345486b90d6 0x24a61f184168d17 0xeb241bc433106d 0x10c42be492b870a) (w 0x82c2c0492d89d2 0xd7c20b420b8afa 0x21b4198492f883a 0x174361486d8586))) (q (q (w 0x168e2d181c29263 0x24ce24080b702fd 0x15d22e5c6a90b95 0x123a354c5971022) (w 0x21ec35748119026 0x24de2cb8445126b 0x24e61ba837d0c35 0x24ee1b3835d098d)) (q (w 0xbda49ec4a10aa1 0x12c1c8486590ca 0x15c249fc45708aa 0x14da4a0c4cb0ab2) (w 0x172c322494389b2 0xf641e7861a8b97 0x1916359859687b3 0x132c29b46b38d12)))) (q (q (q (w 0x2516198857704b2 0x251e3238657105d 0x15da4a4c11502fd 0x201e266842f100e) (w 0x18aa4a5c3550839 0xc1c185a70c16 0x18ae34586548707 0x148a32ac8710585)) (q (w 0x10bc247468b8776 0x253e0fd81ee929b 0x1ad62cb86b50c81 0x165a4a8c5d10fed) (w 0x188c19d46af8d5e 0x17462e8817e8c47 0x1ada320c6570c81 0x165c17c89538b62))) (q (q (w 0x17fe30c85fe92ab 0x255e2cb82c30d6e 0x25662098027082d 0x12324adc1a11021) (w 0x17fc163495d9026 0x258616d858292bf 0x1a1a4b1c3bb0a4d 0x3140bf46878d66)) (q (w 0x259635a84048d67 0x157c310864d0d29 0x133425c49678676 0x130c0fe858292d3) (w 0x79c261496b89c2 0xa442a9496d89c2 0x187c19d496f8aca 0x25761dd895c8c3f))))))) (q (q (q (q (q (q (w 0x15f24b8c3590991 0xe241d8497389b2 0x25de2b1858a92eb 0x112217cc12305f1) (w 0x188419d49798246 0x207e40f85768c43 0x135a4bdc2350a15 0x25f625c84bf03ea)) (q (w 0x191a31bc6370675 0x51c22e46478cae 0x254e4a9859692ff 0x5ca4c0c0c50585) (w 0x254c17a498380b2 0x13f4026838e92a7 0x24d4223498589fe 0xcfc3f449358b2e))) (q (q (w 0x26261aa8412930f 0x222a4c5c4d90a61 0x6fc2514095812a 0xa7e0de829e8947) (w 0x129a0f5c1b903d5 0x6f414e44a7837e 0x8a60dd8228853b 0xa6a115c1bb0455)) (q (w 0x6f4424429b837a 0x7b60dc81ec9093 0x157a26ac4ab09a9 0x6cc10f455f895e) (w 0x135e25584d6843f 0xa3a2b0c4af0ac1 0x6d4146428f836a 0x1436256850c851b)))) (q (q (q (w 0xf821efc33707bd 0x6c40f143e1866e 0xd1e199834683c7 0x126a24ec1b70939) (w 0x6dc24f449b836e 0x1fde23e87f6893f 0xe0a422c1b51089 0x6cc4534383866a)) (q (w 0x229e19a89389117 0xa1ecc33707b1 0x169c00145a58b4a 0x16762ce80028b4f) (w 0xa2cfc59f0005 0x174c0e140038b42 0x174e2ea81c28b43 0x70a2eac5d70385))) (q (q (w 0x179411c41c38bb2 0xcee30e833a8473 0x17022cbc6b70b2d 0x1a2411c45c18d3e) (w 0x170e32b85c28473 0x196a2e2c6190b89 0x1a9431245d78d4a 0x16d635285b48bb3)) (q (w 0x17722dcc6a50b71 0x1a942f045dd8d4a 0x1676353859c8bc3 0xcea2e9c6a70ba5) (w 0x1a642cf433b8d4e 0x179634c861e8b3f 0x1752001c67f0005 0x19342de45d58cfe))))) (q (q (q (q (w 0x186632686388b7b 0x169230ec64d0c95 0x193431045a58c9a 0x169e30585a68c3f) (w 0x420dcc1b90021 0x6fc00841c98392 0x6be0d78010837f 0x420ddc1bb0021)) (q (w 0x71c00841bd837a 0x182e3a58010838f 0x42310c71b0021 0x1d6c00846258e9e) (w 0x192e3ab80108c73 0x42326c6ff0021 0x1d4c00846578ebe 0x4636080108cb7))) (q (q (w 0x742004c00903a1 0x3c0e8400d801a 0x74619c849c801f 0x127a24dc3390935) (w 0x12a40e8449d8672 0x126e254849a83a3 0x1aca24ec4a90939 0xb34424449f8902)) (q (w 0x19fe01181ee859b 0x1a2600680090379 0x154a34cc30d0659 0x206234fc3eb0146) (w 0x16cc30646a589a2 0x15d443784068d4f 0xc3408a82f48d67 0x1b062ff82c28d6f)))) (q (q (q (w 0x1bfe2c7824b0a2d 0xcc21a0c3410c35 0x2741f5471b8d4e 0x1d3e2d3865c8e97) (w 0x15da3a9c1f90b51 0x132c3abc3310ffe 0x1d6e29a853104b2 0x24923afc3cd0aa9)) (q (w 0xd6c20e47ff84f6 0x249630b832c90df 0xcb2359c0b90d65 0xc1c35549398d4e) (w 0x263e18d858e931b 0x26124c8c0b9080d 0x19a426a49938a1e 0xc3449c44d58ba6))) (q (q (w 0x169c31483468cd3 0x1bfe37f858a932b 0x105a4cbc11308b1 0xaec2c84999879a) (w 0x164415d856a9337 0xf3420942bb8b16 0x13b4118850c933b 0xf8631b83e08463)) (q (w 0x24da31bc37b0889 0x74c261493786f6 0x268606b8416933f 0x111c4d1c1130309) (w 0x269e2d4867c934b 0xfba4d4c1a10659 0x26ae20d8413013a 0x136c26049ad869e)))))) (q (q (q (q (q (w 0xd3c26049af869e 0x26ce06e841a9363 0x26ba4dac34f0835 0xd7429849b78942) (w 0x35c20d49b986c2 0x26f606b81849377 0x128427e49bf834a 0x270e12c86aa9383)) (q (w 0x271614885670aa5 0xea24e3c50f127d 0x169a4e4c39b072e 0x272e1d4803f002e) (w 0x19262f2864908d5 0x13024e6c3cd0aa1 0x2441ef49cf892e 0x21ba048c5450a86))) (q (q (w 0xe7c4bd486f81d6 0x148e26685230a52 0x104a4bdc5850a61 0x249432c49d1869e) (w 0x24bc16884c693a7 0x243a4eac34f09b6 0xd8426149d7826e 0x12844c249d98992)) (q (w 0x27761ad841a93b7 0x5fa4efc9b90825 0xdac428480d901a 0x9ec16149e186ca) (w 0x143c4f089de93c7 0x159c149855293bf 0x279e2a5858c93cb 0x26124f4c0a70149)))) (q (q (q (w 0x2841f649e793ce 0x2c1f549eb88b2 0xcfc20249ed871e 0x27c61ae89aa93df) (w 0x11624f9c0af1331 0xfb400580a10722 0x234c19649f5927e 0x39c4ee49f78d52)) (q (w 0x204e409849093bb 0x92403e49f98776 0x27ee01481ea8493 0x11641e68373075d) (w 0x27ec26043af88ae 0x10c420d49fb8986 0xb3c4fd49fd869e 0xb3e261896b0b06))) (q (q (w 0x26c24ffc4df0981 0xd7c26049b189be 0x27ae4f584549403 0xb3a501c13308ad) (w 0xb5c2bf4a0589b2 0xc542c74a078ad2 0x150a505c5691413 0x1642506c6b10d22)) (q (w 0x28462898a0f863e 0x139429982030b05 0x43a50ac50f1427 0x28661708a178066) (w 0x1aba50dc3b70a6d 0xf5c4f74a1d8d1e 0x155a35ac6b513df 0x9bc29c4a1f87d2))))) (q (q (q (q (w 0x288e05a817e9443 0x11ba512c05700ed 0x158c4bb858d0636 0x28a628a858c944f) (w 0x169234fc69f0aa1 0xd544114a2b810e 0x28be1c283b0945b 0x208a518c3550981)) (q (w 0x904114440d881a 0x152415285609467 0x10944c84a358a86 0x101400f83469323) (w 0xd244d54a37880e 0x1a7634e848e9473 0x28ee134826b0b51 0x28f626881d90975))) (q (q (w 0xeca29fc53f0585 0x27c22b4a3f86c2 0xf9c07184169483 0x24561e289149487) (w 0x1962522c3e7082d 0x80c29b47fb8ff6 0x21fa524c57f148f 0xab414d4a4b878a)) (q (w 0x24164828554949b 0x15f2527c3c90765 0x18ac2494a5189be 0x295610e84f294a7) (w 0x280a4b8c1e912e1 0xd642634a0387d2 0x7ec2634a5783d2 0x296e1b584c094b3)))) (q (q (q (w 0x160a52ec5590a8d 0x27fa52fc4e105c2 0xedc40a49ff8696 0x138416d857e94c3) (w 0x15dc290833094c7 0x217c3fe860d0926 0x299641786b10b66 0x101a533c34d0765)) (q (w 0x10cc4dd4a6987ae 0x29ae2ff82c09377 0x1012536c12b0309 0xd242094a6f87ae) (w 0x15a42c04a7187c6 0x29d61b2857c94e7 0xbda53bc5670b19 0x17fc1624a798b62))) (q (q (w 0x29f608c844694f7 0x29fe012809d0371 0x1cda540c3570835 0x35c3714a838256) (w 0x2a163ba8873085e 0xed2543c3930769 0x2a2648b835708a6 0xd5c545c8230835)) (q (w 0x2a0e0968a82951b 0x1c72547c06f0ec9 0xf241d84a9180de 0x46c08f85a69527) (w 0x96c12f85a0952b 0x2a661ce850c952f 0x70a54dc3090659 0x1cda54ec25b04be)))))))) (q (q (q (q (q (q (q (w 0x2a7e004800f001a 0x1152550c03f0705 0x163a551c4590142 0xd8c03c4aa5863a) (w 0x9942668756954f 0x15dc40b84bc8eaf 0x5c40498174897b 0x90c12385908127)) (q (w 0x1cdc4208a1e902f 0xa4c2b285529553 0x2ab612185349557 0x2abe04c891b0e6d) (w 0x107419e81dd0cc5 0x220c0a981490132 0x20f422988cb070e 0xbac46688e70932))) (q (q (w 0xd5c4114149850e 0x52437d8133111a 0x220c41e88cb070e 0x17fc45c414988ee) (w 0x1414276867506af 0x223448b80af0576 0x12640a4871f11ca 0x11441c383730a76)) (q (w 0x10c446688e708a6 0x11dc441883d1196 0x1a8c05786c08293 0x156444688ad122e) (w 0x155c2a8827b013e 0x12c425181490e62 0x1ccc2298387119a 0x232c21988d90862)))) (q (q (q (w 0x52623b8883107a 0x220c0a48a2d0e55 0x220a0a4c4771196 0x232a15dc8cb1222) (w 0x220c465887f078e 0x38c075888c8d83 0x1a3c1d74ab19106 0x10c43994ab38cde)) (q (w 0x2ad626584cd06e2 0x10740a48ab111b5 0x20f41c388830826 0xd2444141499196) (w 0x232c46683b51196 0x2ac61da88ca91b7 0x15642a188a10589 0xd2455848a18afa))) (q (q (w 0xcba558c8831196 0x149c2828591060e 0x1cba55bc3c104ce 0x183c3418ab711de) (w 0x20dc46c819f1566 0x114c226888d0692 0x1cc44448ab1070e 0x232c44183e507c6)) (q (w 0x239c41e86c10d7a 0x292c441460f91b6 0xd240a446839196 0x232c441845508ae) (w 0x194a0a4c60f107a 0xdb424a8ab5118a 0x104c0cc841f06ca 0x117c23683490df6))))) (q (q (q (q (w 0x1a0c39783c10292 0x1af441e88cb1106 0x26220a4c60f0d82 0x52439583551046) (w 0x296a0ccc8831196 0x1cac1aa88cd094e 0x220c1f188cb0292 0x52439582bb107a)) (q (w 0x244439542bb8332 0x125644188cb0292 0xe1c2538a7f13b1 0xaec20d8495119a) (w 0xd5441e819907c6 0x220c46581490e56 0x104c53f841a8293 0x132c0e988ae8333))) (q (q (w 0x52215dc4c10992 0xc34470414988ee 0x183e04d81bc892b 0x155c2a882b10535) (w 0x1a0e1f185568ca7 0xf8c2a882b10aad 0x1b0414d85568d83 0x4f4476482387c6)) (q (w 0x20f645b81490282 0x220e07380e10e91 0x1304264820103d5 0x22361aa8a8a9113) (w 0x1692462c839116e 0xb1454e828503b6 0x17fc1988a9b0586 0x86427986750c2e)))) (q (q (q (w 0x6841b983890f7e 0x1bb401c83b5092e 0x39c06b88831112 0x1da43be88c5015e) (w 0x5241aa83250646 0x1d1c3dd8839116e 0xf2436648c58f1e 0x232e13282630f82)) (q (w 0x120c16280af1515 0x1bb40d083310c1a 0x7741d988cb1376 0x232e1a483250ed2) (w 0x224143874f0939 0x12fc10c8217002e 0x197c12b82c50582 0xcc430685e70906))) (q (q (w 0x4b40c2474f83ba 0x22dc4658148919b 0x231646289011072 0x1d3a465c1a10dd9) (w 0x23123a7c263033a 0x9c403f48c588e2 0x236e1a7888891b3 0xbdc54e82170b49)) (q (w 0x9f430b85b10656 0x12fc3318665050a 0x28cc27e466383ba 0xdac26348e78a06) (w 0x2406131886c91db 0x28ce37580e10dc1 0x422545c3550991 0x66c46b4ab186c6)))))) (q (q (q (q (q (w 0x19340df88230c72 0x240a559c7370e76 0x125c19e835b0cc6 0x22cc1f18823083a) (w 0xc3445a801311ae 0x1cfc3bc87070336 0x2acc54487a10f16 0x44c191832508ea)) (q (w 0x23140c28141025e 0xcf425f46638292 0xed424b87b103aa 0xe1428184a10386) (w 0x84410b87b30b4a 0x197c17b820f0432 0x9f4142860d0c02 0x235c426832d0f6e))) (q (q (w 0x1c24009819b061a 0x1ebc42d87670e8a 0x198c46087430f1a 0xc8c089812f0282) (w 0x23140a48185064a 0x7742fc466388e6 0x24ec1e287b11212 0xe143d98219078e)) (q (w 0xc8c1d983b50e8a 0x23140a48025004e 0x213623988c1015e 0x1d9a46bc3870fd5) (w 0x235c42d80e5109a 0x11cc46281491182 0x12642fb40e58cc6 0x208c10c8639058a)))) (q (q (q (w 0x7740df83230e76 0xe14312865b0e6e 0x6fc1da84c906e6 0x2bc1a488d70372) (w 0x240a2fbc0e701d2 0x17e40e981dd098e 0xdb403c86c904c6 0xe2c493821906d6)) (q (w 0x104c22e8365008e 0x39c41e8741015e 0x22d423a83230ef2 0x39407488c50bee) (w 0x5c22fcc6630292 0xc1c364805308da 0x125447089010e0e 0x23861a784a2909b))) (q (q (w 0x243c41185f90716 0x213414388b307c6 0x1ba419187790342 0x17dc3a0883d116a) (w 0x39407480d701ce 0x23140a48663015e 0x74c49d40e588ea 0xd2c2ff83b3058a)) (q (w 0x125c25184f30cea 0x11b438445f78aae 0x17dc3db8287092a 0xdcc1c287b30432) (w 0x1bac22e84570342 0x2743a288c10ece 0x2bc07080cd0136 0x4f419281850646))))) (q (q (q (q (w 0x11cc462814901ca 0x12561aa888881cb 0x77e0ef81d71149 0x3922fbc2870a8d) (w 0x1a3c2a345f98306 0x20f62f682568cc7 0xb02426c3e5125d 0x103449748c5850e)) (q (w 0x1834468832c881b 0x3940c3832c9203 0x1036206890c924f 0x243619c84a91149) (w 0x1032544c355098d 0x2ace0a480e50306 0x2ad61b583610835 0x2ade30684830581))) (q (q (w 0xb0455cc24f05e5 0xcb430684830c02 0x1b240d38707061a 0x240a55dc18704c6) (w 0x125c16081dd135e 0x20fc241868d0a92 0x1de43d382871576 0x22d4191818708ea)) (q (w 0xf8c45983cd064a 0x22dc0a480e5125e 0x61c4154abb9566 0x7744ec8902957b) (w 0x152424b82c103a6 0x2af430684830d1a 0xc8c23a8779050e 0x22cc1e68325116a)))) (q (q (q (w 0x22dc072892f07c6 0x17e455981491576 0x11b422c45f98292 0x149a459c12f0d1b) (w 0x3c245ac505076e 0x52245bc0050016 0x230c3f549038646 0x1ec2461c5f91182)) (q (w 0x125c25a84cb098a 0x95c279852903a6 0x184c2f3866d112e 0xedc1d583310c1a) (w 0x230c3d98219030e 0x11cc13289030e8a 0x17e4460837301ca 0x1d3c1a587b08c27))) (q (q (w 0x6940d386eb0d96 0x1e343a1830d0e12 0x1d3e1928767067a 0x23413e85091219) (w 0x13cc00c81d50076 0x95c17b82f309e2 0x18342f386010cda 0xc943b3874f065e)) (q (w 0x1fac1b986130766 0x8643a188c1030e 0x240c3a288c30f66 0x524072847304ca) (w 0x23cc27846138bf2 0x17e423987b48e9f 0x183419646138c26 0x61c42749038c02))))))) (q (q (q (q (q (q (w 0x25c4c1490d850e 0x115c2c883ed0a2a 0xc3438481a708da 0x24363db890d060e) (w 0x159c28a80ab1305 0x11b42c785911406 0xc3438481a5034e 0xd344774983860e)) (q (w 0x155c1f4885b1567 0xbcc279827b092e 0x249c30686010cda 0x230c3d98219121a) (w 0x1d9c3f58373070e 0x6041918745064a 0x17e441c86131182 0x24344c1814901ca))) (q (q (w 0x230c1c387b30432 0x230430987670fd6 0x6041918745064a 0x17e441c814901ca) (w 0x136426140e588e6 0x6060e982568293 0x14c22fcc4990a89 0x144c344461389c6)) (q (w 0x2124155830109fe 0x1a7a336c5810416 0x140c2c7844d0862 0x15442a9830105f6) (w 0xdac2bf42fb8ac6 0x28c33682fb1092 0xbee2b185530aa2 0x184336c06f0d79)))) (q (q (q (w 0x1c8c02e86c88e8b 0x101a460c7451073 0x45438348c3818a 0x1c4a486c7790e46) (w 0x249e3c2872f022a 0x1492288c51109fd 0x23dc2cb498384ca 0x34004863891ef)) (q (w 0x34004873a9577 0x343104abd801e 0x163255fc00f0012 0x1a742ba4ac18ad6) (w 0xaac16582e48d3b 0x128426442cb83fa 0x2b1625084c29587 0x2b1e18c85131581))) (q (q (w 0x1e9a564c51309fd 0x1b6a565c3bd0782 0x1bb2566c717085e 0x201a567c7c3085e) (w 0x14ca403c19f0782 0xdec1d44ad18a1e 0x2b561f3892e95a7 0x1b0a56bc39108b9)) (q (w 0x158c2c64ad980c2 0x2b7624c876c95b7 0xdf61be837507b1 0x160228bc5170b19) (w 0xc7c2c64adf86d6 0x2b8e101853295c3 0x1492572c3bb0921 0x9c455f4ae7899a))))) (q (q (q (q (w 0xd40844ae984de 0x14540fd8abe95d7 0x2352576c5310a6e 0x14ca4cdc50f1336) (w 0x14545564aef89b2 0xf2c1e288c0955b 0x15a418a858c95e3 0x2bd6348854895e7)) (q (w 0x29d257bc4e30a6d 0x3944ad4af98a56 0x6843fd848e95f7 0x15f420f84370dba) (w 0x1fee22f856901ca 0x2be457b82590a5a 0x282e2b48a0b15e6 0x82c2c1858515c5))) (q (q (w 0x13945234ae389ca 0x15fa579c365148f 0x2b8c1b28af312f6 0xe6c40c497b89ca) (w 0x123c11983fd054e 0xcb419880f90926 0x16cc30685bf0c9e 0x1c9436e80b90342)) (q (w 0x1c8438c8431086e 0x1c74072841f0e52 0x287650e85448b7f 0x16fe0f883210b7d) (w 0x28341e684130e49 0x2054443835d084a 0x14dc26183b70e56 0x129c36e80e50342)))) (q (q (q (w 0x7f417082030e62 0x82c2c185590ac6 0x2afc27285bf142a 0x221c50e45bf9416) (w 0x130c38e872b050e 0x160c25381fd05b6 0x1cc42ac84e5142a 0x3942df871f0ac6)) (q (w 0x15a42be4a0b8416 0x2b8e287858c943b 0x282c55f84e31439 0x14dc12c87fa9417) (w 0x25ec55f47fb86ca 0x1fee2718a0b0ff6 0x864357866f09dd 0x141439580e5110e))) (q (q (w 0x129c2988aed0986 0x21443968a490ac6 0x16fc55f83650e3e 0x15fa2dfc4e31416) (w 0x16fc2b4858f0566 0x1c9a2dfc4e30ff6 0xdec22447fb86f6 0x78c0e0828c92f7)) (q (w 0x2342d285df0be6 0x95c17982f70032 0xcac30685e70c02 0xec17b41c18432) (w 0xcac0e0860d0c02 0x86427741c18432 0x282e0d186bc8bbf 0x28761b5835f1009)))))) (q (q (q (q (q (w 0x8a2524c62f0fd1 0xd844fd4aed809a 0x128414b8aed0396 0x2bcc1a9862095e7) (w 0x1882180c301009a 0x155c1a9898507d2 0x128427c804d0602 0xe2c31043018696)) (q (w 0x1d1227cc9ed07d2 0x18823a2c04700f6 0x7ec3a2838f1482 0xac42898585157e) (w 0x276427c85510aae 0xd741a7835306c6 0xc0427f834b0e46 0x66c43143018942))) (q (q (w 0x1d16149822889f3 0x18ee31d869b0aed 0x95c460825900f5 0x218c2f5864490c7) (w 0xc04281820f008a 0xd2c0a6836306ba 0x12844ec81d3069e 0x27c2c2845a808b)) (q (w 0x116e1f485510aae 0x43436e84270d65 0x155c1e68a7f012e 0x79c38e88e70532) (w 0x9042b38abf03fa 0x156425085031382 0x114310845b0d3e 0xd8c4ec8725029a)))) (q (q (q (w 0x27041af834f06a6 0xd2c25087330602 0x144c4258878808b 0x154c148896d157e) (w 0x536250856305f6 0x271455f4045808a 0x80400282251112 0x11440284a10992)) (q (w 0xc065558228844b 0x159c1a9c7450aa5 0x13241008241157e 0x89402288050942) (w 0x116e19082288483 0xa3c2f78a9704ad 0x17fc16282c10112 0x1c642b986a30bda))) (q (q (w 0x14ec11482eb0e52 0x83c0e988050996 0x1c7439985590542 0x73c180835308b6) (w 0x128402284c9044a 0xa3e22f8590844b 0x14a2180caf10a69 0x95c2f386810782)) (q (w 0xdbc03d86bd04ce 0x8fc180872f06ce 0x9041128abf0476 0x8040e984cb041e) (w 0x11440284a10992 0x8fe34b855e844b 0x15cc12e85a9085a 0x1a6c29282610aee))))) (q (q (q (q (w 0xb042fd8483112e 0x2224012810d0dba 0x13240e987290e32 0xa4415582af0e3a) (w 0xa842b3855304f6 0x1cbc52d8abf06de 0x53428785130e66 0x132410084cb0a76)) (q (w 0x13fc2828045100a 0x542022c4a1044a 0xb4420d414d8096 0x9060d0871a844b) (w 0x97624c881d0c89 0x98621184250df1 0x1b72133c42f0dd5 0xf342ab42d1885e))) (q (q (w 0x98413387b88603 0x99e1b0841284c3 0x1cc21a9c0dd0e49 0xe4c3f543c1808a) (w 0x6260c48a22885b 0x116e19083250e3d 0x1d922f7c1951415 0x442359c7710776)) (q (w 0x18c2d347458152 0xc3427c481d8c46 0x334069873689f3 0xdac1b781109097) (w 0x166023805890c7 0x25e2425c0d51095 0x3c344497988fa 0x120624088c28d13)))) (q (q (q (w 0x27c2461c47914d1 0x11ec4f749ed86ca 0x248e1b2892293df 0xf824f8c1cf158d) (w 0x11ec35a43e1866e 0x77e0d881de8d6b 0x2642352c4ab0d49 0x11e4537447388e6)) (q (w 0x26462188a3888f3 0x2572505c47515c9 0x11ec49b447588ea 0x257618686aa926f) (w 0x12ea511c45f08ad 0xe143f54a418932 0x29be42f848e94d3 0x13f2563c05700f9))) (q (q (w 0x2bb627f8ae595da 0x2704026823b0451 0x3c32b49c190f2 0x1faa578c009001a) (w 0xdec2794af38712 0xd4e1a986dc95f3 0x28a257ec3d70a85 0x3c0df4aff8ad6)) (q (w 0x6e2580c009001a 0x17543044b03801e 0x2c1626685728c13 0x2562583c3e30aa1) (w 0x4e422c4b0987c6 0x25fe1c5897e9617 0x160a51dca3b0c45 0x288a586c36706ca))))))))) (q (q (q (q (q (q (q (q (w 0xcfc3914a23879a 0x1cc4022872c961f 0x2c4614382c2808b 0x2c4e16b82db1601) (w 0x2c561ff80e71465 0x24006800f0dc1 0x34004865a962f 0x243a04b19801e)) (q (w 0x1d9258dc00f001a 0x1c2a58ec7a303ba 0x13644fd4b1f822a 0x2c8e2b1857e9643) (w 0x1ea258fc123163d 0x1baa592c6d700c2 0x1dba593c0c5016a 0x2042594c7610432))) (q (q (w 0x2cae07286e5085e 0x2cb608c81230df5 0x2c9c37180b70ecd 0x77405a86f0964f) (w 0x3c0048624965f 0x3c55d4b31801a 0x1b1402e871e9577 0x1b4c02e872c9667)) (q (w 0x2cde02e8726966b 0x1f5241ec83d0b2d 0x1b3259cc77503ba 0x1743994b37966e) (w 0x2cf61e485369677 0x1f8a59fc3e3125d 0x1f8a5a0c36106d6 0xb125a1c35d06ca)))) (q (q (q (w 0x15643ff4b45818a 0x19842b982c10976 0x2b223ffc7fd0b56 0x9941974ac98446) (w 0x2d260c7832c968f 0x21c5a5c285058d 0x17de1eb85f6969b 0x1eb4384846d0b1d)) (q (w 0x2d461018274969f 0x1f403c820504e9 0xb7c1708b1a96a7 0x2d5e072898c96ab) (w 0x1b2c5acc05d0e49 0x95c00c81e296b7 0x7ec0ff807e83c7 0x17740f14b5d93f6))) (q (q (w 0xfa447241e38b42 0x142e1cf850a8bbb 0x2a8a5afc67109dd 0x7ec4fd4aa3870a) (w 0x2d8e1c38a7e96c3 0x15fa5b2c11f0b31 0x29e42cb4b6789b2 0x11dc0ca893894f3)) (q (w 0x17e02f86ca96d3 0x20525b5c3eb0aad 0x165a5b6c0e504c2 0x2dc630b8b6f81ca) (w 0x3042cc4b73865e 0x2dde26e8ad096eb 0x22a25bcc5151125 0x29c07948a98ab2))))) (q (q (q (q (w 0x28ee1df8a3a96f7 0x2df60d5803500fd 0x2dca5bfc0e51271 0x119453e4b81861a) (w 0x15861fb85609707 0x163a5c2c0e50d5d 0x2552158c2ad0562 0x158c2c74b87824e)) (q (w 0x2e2e037879c9713 0x32a5c6c4970bbd 0x2a5c2dc8b8f802e 0xb04162827d050a) (w 0x135c25d4b9183ba 0xa145a6895289af 0xb025a6c5970bfe 0x46c5b24b9383aa))) (q (q (w 0x2dd605d8b7496cb 0x229247bc21911ed 0xb125cac1db03aa 0xfc2794b97815e) (w 0x26a45c8832a9733 0x2e6e2cb86170bfe 0x1ed45cec50f1125 0x2e7e195825904ca)) (q (w 0x1d0c3d78b691735 0x2e6e3bd876701ca 0x9f40e185bd171d 0xb04162825f04b6) (w 0x185c2ff89a90656 0x1ebc2cb8b69169a 0x3943b3877b0e86 0x2e7c27987b2969b)))) (q (q (q (w 0x2a5c02085d703a2 0xbcc17b827d1146 0x185c195825b049e 0x1abc2cb86030cde) (w 0x1d0c3d7878d0a76 0x7540ed80e50ef6 0x93c1954b8f8ece 0x165c301861705e6)) (q (w 0x2e3c3db82870d5e 0x3943b3877b169a 0x2e3e0ca8724969b 0x15225a6cb9b1699) (w 0x126c2b0c5450ac2 0x16842d485d70d2e 0x2e7e25082fa9737 0x22b44ad83fb0abd))) (q (q (w 0x18c34b8b91085e 0x5c12f88a30b52 0xb1446282ed04ae 0x17b42ff87fd0582) (w 0xc2c0ee85970d62 0xf244a248ad8612 0x19c065879d085e 0x1ed436585b900c6)) (q (w 0x97c54b83291146 0x95c00b826504c6 0xb04162828505da 0xc2c3a187af0f1a) (w 0x22a42614b918612 0x1eca454c4a10aa6 0xbb445188a91732 0xc2c3d7878d04f6)))))) (q (q (q (q (q (w 0x12844ec48a98e86 0x25540208a2a9733 0x2e643d9821909e6 0x175c0e888a912ae) (w 0x76c0ea81c30b42 0x17fc3fe8b9103a6 0x1ac433786170bda 0xc2c29d86af0b2e)) (q (w 0x1ee445687b10612 0x1dec3b380e5169a 0x22a63c687af0e86 0xf7c2d28217170d) (w 0x15142a4855b0116 0xf7e30c86af0d1e 0x2db44158a9909e1 0x169407a81a10082))) (q (q (w 0x25545b280870196 0x19f41ef849b0432 0x16842d485bd0bae 0x23145c981db0386) (w 0x255c33786170bfe 0x1edc14386af0b2e 0x1ebc3c688ad1152 0xc2c07287670e86)) (q (w 0x1ee43bd8b4d0612 0x10dc12086ea87bf 0x132c3da857d04ca 0x125c25184bb0a1e) (w 0x2b6c5c4846d0d3e 0x77425880e50ac6 0x16f446287b68b7b 0x165c35885ff0cc2)))) (q (q (q (w 0x1c2418380e503ba 0x29bc33945bd861a 0x1ecc37585df0342 0x125c250841f086e) (w 0x11b426f869f0afa 0x2b6c5c4850508be 0x22a63d880e50ac6 0x1eb4278846d11e5)) (q (w 0x2d3a020c1270082 0x1694092808f14ba 0x126c10c89550082 0x16a42eb86970ac2) (w 0x76c0ea81c30b42 0x19bc34785ff118a 0x1edc14386af0b2e 0x1ebc3c685bd1152))) (q (q (w 0xc2c18380e50e86 0x15b418687090612 0x1d9c3bd8b4d07be 0xf7e49d88f88083) (w 0x16f603480630b49 0x14d2456c0a30535 0x2c9c39248f38a1e 0x16a41fc823e9457)) (q (w 0x297603086ca847f 0x173a537c3250e49 0x14025a6c2d705b6 0x2bda5a7c23b048e) (w 0x8641794af78796 0x9c413785ce96db 0x2e4603086cb170f 0x1632537c19514dd))))) (q (q (q (q (w 0x25125ccc2b70566 0x18343dc826114c2 0x298607285b30d36 0x216a5d0c4990a91) (w 0xdac591485b819e 0x15a456f436b8bb6 0x90c57f4adf940e 0xd40864ba38b9e)) (q (w 0x159c4c6858c974b 0x129457288c8931b 0x73c4498259131a 0x204a4c6c50f01ca) (w 0xedc5ab859108be 0x3942e7820710a2 0x2d62572c2590a1e 0x2e9e3658b59864a))) (q (q (w 0x1045728ba984de 0x26364c6850f1126 0x9cc572c3cb11f1 0xedc4094bab8a1e) (w 0x266c22f8bab11e6 0x2eae07281cd039e 0x270628789c11125 0x2e8c0208271174d)) (q (w 0x26345d588931382 0x39438d498d8a1e 0x1ed45d1c2651383 0xdc24c6c98d174f) (w 0x139c01b83b7083e 0x173c409848f1372 0x16342c8856708be 0x1fa01bc5b30c9e)))) (q (q (q (w 0x6ac019820d0a56 0xdc5ac86cb04e2 0x95c384830703a6 0x17b410c895d0d56) (w 0x10416c877b0b2e 0x15dc1fc855e8a57 0x10a42354b598ae6 0x204c40a837b06ee)) (q (w 0x14dc59e83b70f3a 0x14142788b590996 0x16a401b861d0d2e 0xc1c1868309153a) (w 0x98c12d86cb065a 0x173c0f8852b04b2 0x183410c87430f5e 0x1abc33785b30d36))) (q (q (w 0x224a01bc53b0ef6 0x11ae02085151752 0xde02089c5006d 0x224a295c9a70a19) (w 0x141438d861d84b2 0xdc3db84990bbe 0x1ec43dc8a6108d6 0x1dec07286af0cde)) (q (w 0x1ed4132883e806f 0x39425185b3006e 0xe6428640378f66 0x19bc2ef84f308d7) (w 0x177c4928674934f 0x14cc2618505092e 0x14da0f3c4dd03ce 0x19d626d85338796))))))) (q (q (q (q (q (q (w 0x270412c82630d96 0x99438d4037806e 0x263401b87b5124b 0x90c479403781ca) (w 0x176c2488b4d076e 0x21ac30a841f10be 0x25dc183845f065e 0x2636287804115b6)) (q (w 0x134114823b16f1 0x263425288c909fa 0x1876287861d0a1e 0x158c1b58a291699) (w 0xe640eb852a931b 0x17ac2ef84f304ae 0x126435786450cde 0xc2c184898d0f6e))) (q (q (w 0x1d0c3d786ab060e 0x1dec10c85190082 0x21dc13d884e83af 0x19f4286484f8ef6) (w 0x177c27985a90732 0x1abc47b866f0502 0x1ebc42787b70932 0x1dec10c85190e86)) (q (w 0x213e0eb825b04be 0x1edc24c89a70d5d 0xc242d4898d0cfa 0x97c12d884f060e) (w 0x1ecc251821903ae 0x1d0c3d787b10c3a 0x75e28c80410ef6 0x2b441e28b910f39)))) (q (q (q (w 0x75c26c8a0710a2 0x79c2e7461d8082 0x1aac12c8aef0a2a 0x10426c8a070ef6) (w 0x14544dc41e78f66 0x129c4b684c10b9e 0xc1c18687091152 0x1364503861d03ce)) (q (w 0x3943bd81d70962 0xde01b8ba70082 0x145a0ebc2650d55 0x10dc2c141e78ad2) (w 0x1aae16e861d89be 0x1264357866f09e5 0x10453780368e13 0x16a433584d6806f))) (q (q (w 0x19ae2de8a9c89af 0x23aa3a1c297143d 0xb543a2484f86f6 0x23ae0b280789153) (w 0x131a4c6c3690211 0x137459e49a7867a 0x29862d28a9c943f 0x29be54f84e50ee1)) (q (w 0x2d3619983370815 0x19560628655093d 0x181a188c6090621 0x90c5774609867e) (w 0x17436a4aef8496 0x1b241dd86d49723 0x1bc3d44acb9596 0x2ea603787aa974f))))) (q (q (q (q (w 0xf2427282710a6d 0x1ba403786dc9757 0x2ebe547871c975b 0x1b725d8c06f0f4d) (w 0x2ece1ff8b270172 0x1b5a288c2230a21 0xb7c2c04bb580ba 0x158c34f4bb78ad2)) (q (w 0x191c20084468d3f 0x1a1e34385289773 0x20725ddc3970705 0xf741f9839500d2) (w 0x204443d84470892 0x45c23286af1026 0x9bc138868887bb 0x20bc5dc85d087e7))) (q (q (w 0x10fc203481d9022 0x20bc40885d10c82 0x77419f825c9773 0x2efe037872e977b) (w 0x258a50dc4cb1435 0x1bc3a0496384ca 0x18ac5054bc18c42 0x18ac3454bc392c6)) (q (w 0x2184415462b9416 0x166433b4bc59416 0x11a42338622978f 0x1e3c49b879488cf) (w 0x23c2cc4469866e 0x19c1d28449088a 0x48c40e4bc980da 0x2f360bb88c09797)))) (q (q (q (w 0x2f3e3bc806f0e3d 0x29e25e8c06f0ef1 0x12ac2b84bd384a2 0x94417b4bd5895e) (w 0xcbe30a8605065e 0x1da2302c4d90b05 0x2b1a3d6c7ad018a 0xe542244ac784de)) (q (w 0x1abc409887b17af 0x15c0b84bd988c6 0x270e18389c297b7 0x1d825eec3c9158d) (w 0xd403c4bdf8246 0x2f6e18f8bda97c3 0x5ba5f1c0a9020d 0x1d025f2c0a9063a))) (q (q (w 0x1f6a5f3c1370266 0x1e5c53048b19162 0x14da530c2650f92 0xa8c1604be989ba) (w 0xb6450b4beb8622 0x144c18f8ada942f 0x2fbe054810a97db 0x2cf250fc271143d)) (q (w 0x1e25f8c27109ce 0xa1c4a94bf380a6 0x1c42ce85b692a7 0x167c2e3812897eb) (w 0x167e50587708253 0x171e0cd81a30d75 0x6fa35dc0cf0c41 0x16025fbc4a303d2)))))) (q (q (q (q (q (w 0x15da5fcc2df0aca 0x13842bf4bfb8846 0xc7455e4bfd85c2 0x3c3254bff863e) (w 0x1c1a600c00d0012 0xf5c2a44c038336 0x66c4ae4c05850e 0x19fe0ff867e92bb)) (q (w 0x15442a980a31091 0x49409385a4980f 0x302e0ff810e9813 0x303632e80670b4d) (w 0x1272607c3b907b1 0xf4430d4c0d981a 0x169c5ec86229823 0x18c034817b02fa))) (q (q (w 0x30561ec84069827 0x169c60bc4610c45 0x30540bd80bd1022 0x18fc211806900c6) (w 0x5e45eb4c158d62 0x30542318811091a 0x16cc357864f10f6 0x86417c4bd78846)) (q (w 0x4841c0844a85f3 0x30660ee8a40982b 0x1caa60dc06f0e59 0x1bc3934c1d80de) (w 0x308621186a8983f 0x1e22611cc1f0f3d 0x2c163c08785160a 0x2daa612cbbf0f4d)))) (q (q (q (w 0x8643eb4c278d12 0x6344a44c298f0a 0x1c3c24c85de9857 0x2e465c8872e985b) (w 0x1b72617c1a10de9 0x2ee2618c1950342 0x309a05bc425016e 0x1f425dcc00f1602)) (q (w 0x10bc3d54c27867e 0xeec40a4c338dd2 0x30de2178788986b 0x1b9261cc2d714e5) (w 0x1bc3cf4c37986e 0x30cc1dd87f49877 0x1b7261ec48f0922 0x1ae20c9c193033e))) (q (q (w 0x64e0c986bd0322 0x21da61fc0ab02d5 0x1bc3d14c418d12 0x13a62748b229887) (w 0x308a591c50f15d9 0x2b32611cbcf0fee 0x21f2566cc371856 0x296c20d4c2b8792)) (q (w 0x1b3409186c4988b 0x6fa623c17f00ba 0x3112624c0e301d6 0x2d8c4344c4586aa) (w 0x296c1b38989135a 0x21a64ec83551462 0x2c0a5b1c3550835 0x207a581c00d0012))))) (q (q (q (q (w 0xeec3744c4b899a 0xa601481ee989b 0x20f20f7c4cd0d0d 0x12641d7468783be) (w 0x1bd421287b4875f 0x1c444278706989f 0x2cac3c44c518e16 0x1dc1b4807c98a7)) (q (w 0x2c5606b8b1498ab 0x2ffa5d9c2bf1765 0x11ec5694bff8636 0x2e0e2388b8295a7) (w 0x2bfa23ec47d1829 0x12b42854aff839e 0x14ae256852a8a17 0x228a23bc4771019))) (q (q (w 0x11fc5de480d836a 0x228e23d8bc888ff 0x25ea1eec47107b9 0x9bc57b447188f6) (w 0xf760c683dc88f7 0x1e324bdc3ed15ad 0x2bde199879908f2 0x1c425decae70f81)) (q (w 0x1c425e4c715185a 0x12cc2b84c158232 0x15c6587872a8967 0x1dea587cb4d0f19) (w 0x30743d1477b8846 0x21a64348c44969b 0x266260ec3e308a9 0x2ef43e14999883e)))) (q (q (q (w 0x8644aa4bbd8f7a 0x173c2118af0985b 0x1f7c21187b4988b 0x31663bd878898af) (w 0xf9c62dc0e3125d 0x317e132825698bb 0x30c2630c1a10dc9 0xc943974c63864a)) (q (w 0x164a633c19518cb 0x37442d45938a0a 0x35606a86ba90b7 0x14a235dc3871761) (w 0xf1c5f04a5394a6 0x6ac0834c6980a6 0xc943104c6b814e 0x7bc2458c4a98db))) (q (q (w 0x24940ca83250e56 0x105c01b4c6f84ca 0x1a1a638c41f0846 0xa8c044830b14c2) (w 0x1f5c61482f905ee 0x16c43e487970eaa 0x29863c281230b2e 0x20b4634c1ab18d1)) (q (w 0xedc40488130fea 0x1a436a8a6112ea 0x1bc4a8805d0f4e 0x193c01c87850f82) (w 0x2f4c4ae4c738b66 0x249c4aec713061a 0x31cc35d845908da 0xc843c283250e5e)))))))) (q (q (q (q (q (q (q (w 0x298235dcc6f0fa2 0x1bc03487a715e6 0x1f04192872f0ba2 0x2f4e3e881130072) (w 0x1e145e9813712b9 0xc8463786bb0226 0x25762308c128d77 0x2984275838312f2)) (q (w 0x48c034806317b2 0xc94397806f12a2 0x1f243cb87550f82 0x20bc32380830f0a) (w 0x1f5c61487088707 0x1bc19e87a71256 0xfa401b87dd080a 0x115c1b983cd07ca))) (q (q (w 0x20441db845f08b2 0x25e64178641102a 0x315c42d83e518e1 0x1cbc4bc84230fea) (w 0xe0e3258383064a 0x216e09e812b1059 0x18c2cc86330785 0x1cbc02e806f00d2)) (q (w 0x2054408839b10b6 0x31c404187970eaa 0x192c1c180990142 0x31bc3e883210d76) (w 0x1b721c1cc6f18ce 0x18ce05780dd159a 0x1b7461b87f7159d 0xd4a35dc0af01ba)))) (q (q (q (w 0x5aa1a9c0af0ba2 0x65437d485b8356 0x65439149798336 0x2b36236845694c3) (w 0x31b25e9c1950e55 0x6543104c13832a 0x31b64bc813118cf 0xcb2637c1ab17c1)) (q (w 0xc345b44c73860e 0xe0c49287de98eb 0x31e6236871698ef 0x191c4088999088d) (w 0x17440578999905e 0x207640e87b898f7 0x1cca63ec3090519 0xe0c63b8195064a))) (q (q (w 0x1a9e35382e88707 0x31de0da81b70a91 0x30c05e86230b4e 0x13c263fc3d71186) (w 0xf5c5d04c818a0a 0x320e5eb87309743 0x2d344f78c7f0e45 0x2d3623c833d0766)) (q (w 0xc945a687591905 0x2f542308463076e 0x108c408881515ee 0x20bc3208039006e) (w 0xc8435886910ffa 0x1ac43fe894495ef 0x20541db85b30c1a 0x1aea63fc383169b))))) (q (q (q (q (w 0xfbc6384c8381d2 0x2bdc63f842f1906 0xc84005882f0b5e 0x32161f7892e95ef) (w 0x6cc0da89550e71 0x321c00d83d8990f 0xdc2048407087e 0x1e545eb872c87b3)) (q (w 0x2f430d4bd78ea2 0x1ddc39c845b0186 0x11043a7445b97aa 0x86447b8955060e) (w 0x19bc22d8bd708be 0x1ac43fe8bd50d5e 0x108c408846308c2 0xf645b5827b064a))) (q (q (w 0x1ff44088bd508c6 0x20bc35884230c82 0x128c01c800b006e 0x116e2068bce87b3) (w 0x48c3a7c40d0e45 0x324ccc999126e 0x14dc41c851504e2 0xd7455a840d1372)) (q (w 0x18c44cc848515a6 0x107c20d833d105e 0xd740298c6e9073 0x20e438886f3166a) (w 0xf3422d8b83138a 0x10bc6418c710836 0x191c1928c7f083e 0xf64251882f0b5e)))) (q (q (q (w 0xf661c1832115ee 0xedc46a894110a1 0x204440a87fd08be 0x26e420d48398d62) (w 0x108c21780371906 0x20bc41c85af083e 0xc841ec83830a1e 0x316435d845a87b3)) (q (w 0xe0c1928b4d085e 0xcc222dc82f0b5e 0x2ad429b86bb84b2 0x4340d5889e9283) (w 0x14dc04b8bc90212 0xfbc5d685050a2a 0x28e44dc8ab506c6 0x2e0c192841b13da))) (q (q (w 0xdc6418c71079a 0x31fc20f8423085e 0x16bc323866f08b6 0xc841c1882f0d5e) (w 0x290c2068bc088b7 0x10bc19280371906 0x16bc63f841f0846 0x116c19083d9105e)) (q (w 0x232411e8afe88b7 0xc8425289999646 0x20e24e2c38308b6 0x6ec46448398846) (w 0x20e401b49ed837e 0x317422d83210706 0xe0c22d89c513da 0xdcc3f543d987b2)))))) (q (q (q (q (q (w 0x163c2ac8c2088b7 0x117c41cc939060e 0x24e601b84231022 0x27162d9860d13ed) (w 0x30ea4f6c81108be 0x106c19287270692 0x27b420f842f1906 0xf6449c882f0b5e)) (q (w 0x8f459143d98642 0x162444949399192 0x1bdc1d786f28b13 0x11b431949f78de2) (w 0xdc217845718e2 0x1aec4474a398846 0x27dc06e8ab50836 0x18cc1db894093ef))) (q (q (w 0x27dc22f846d1026 0x108c2178037064a 0x1a4433789ed083e 0x1ac4357860d0b5e) (w 0xe0c4cc85b3105e 0x18ce1ec8321094a 0x115c1f18839006d 0x20e61ec86330642)) (q (w 0xf8c20b80e91471 0x16bc20f8423006e 0x20e422f882f1022 0xf661ec86330642) (w 0xda03ec07d1181 0x108c2178c711906 0x18341ae89408c67 0xc941a985b30836)))) (q (q (q (w 0x107c211842f006e 0xe0c1ec811313da 0x143c28043538642 0x68c0d086b887b3) (w 0x1cb423887229073 0xf2455383b29283 0x1cc435a872293db 0x27de0ca87270e56)) (q (w 0x17bc4bc805313da 0xd4c1c18325030e 0x304c19080370846 0xd7c55849ed86a6) (w 0x108c4fb83c90766 0x25e45c780cf014e 0x27b41928c310bde 0x27b61a981870706))) (q (q (w 0x864279837b0e9d 0x1c9c443872d0e3e 0x26640ca86af0cde 0x2f4c4f680dd0642) (w 0xd4c1c183251862 0x4d4636474f894a 0xc24343488792f2 0x23dc09283290616)) (q (w 0x2dac10c827b12aa 0x1c8439384a30e5a 0xa442b3875e8d0f 0x224c19f8ae9080a) (w 0x1a1c2878af30e46 0x108c5ea81950e3e 0x16cc34d85ef006e 0xe45e986b10c7e))))) (q (q (q (q (w 0x1a1e1e489748523 0x162c1d485590965 0x141422f84870912 0xdec427893709e6) (w 0x10344978723079a 0x16cc34d872d0432 0x191431786af0cde 0x2ad442843a98e4e)) (q (w 0x65438f83a9108e 0xe0c633829101ba 0xd4c1928bd31862 0xdcc093844a8967) (w 0x16ec1e483ad0006 0x1c6438f80c90e46 0xd1419f81950e4e 0x10142038333067a))) (q (q (w 0xf341f380370846 0xa5c06780a7014a 0x18fc43d84b30106 0x3d419086b10d5e) (w 0x30c42f7897917a6 0xd4c1c182bf064a 0xf641d441278e9e 0xa4406e81950e3e)) (q (w 0xe0c633814d0092 0xd4c4438bd31862 0x28463889048093 0x1a6c024809f0132) (w 0x49c19288870b66 0x1932024c3530e9e 0xe1c1d6409f8336 0xcf419f87230792)))) (q (q (q (w 0x26641d7872c824f 0x1a44337873108da 0xc840ca86b10d5e 0x2f4c4bc8383094a) (w 0x5361a98049064a 0x108c0ca812712c9 0x2b341e683e3006e 0x49e5e989790bde)) (q (w 0xfa414b80cf13d1 0x534190812718ce 0xc944bc8c310706 0x319a093c3530092) (w 0x25e409381370266 0x1261a98049064a 0x293a093c3db1821 0xdcc478414d867a))) (q (q (w 0xf241d887db1162 0x1bc36c87ab1332 0x1abc337832100ba 0x1f5419287330706) (w 0xa4602487e1094a 0xbe4225827b0601 0xec425187db06e6 0x1b643d583c90d0e)) (q (w 0x1e24091805d00de 0x165c32385b10642 0xc943998383105e 0x12432b87c30522) (w 0xc0446b8ba88603 0x12432b83250e66 0x20744ae89508603 0x6543e6879b0eba))))))) (q (q (q (q (q (q (w 0x31743e181230106 0xc0414883210f12 0xd4e02483250e66 0x117425183851751) (w 0xa5c1a983e90aae 0x12419287330522 0x2d3c11442918602 0x245a180c5350a02)) (q (w 0x13a1a9c00707de 0x246c22c43a9826a 0x84c0e143af870e 0xf663c587a50c3e) (w 0xf6e1a78225098d 0x7aa259cbb31455 0x131c1b888910046 0x9fc160402389b6))) (q (q (w 0x1dc447d87d08a03 0x1a1e0708a448c9b 0x154a3a7c34f0fc5 0x1d7e2c0820b123a) (w 0x192a40ec4d91401 0x104a09dc13b027e 0xc8c3c2413f86ba 0x241610c86f291e3)) (q (w 0x1c9c39189370e59 0x3940918446923b 0x1bb45678afa92bb 0x30cc0cf881092cb) (w 0x27b607286c90dd2 0x1b224fbc12318f5 0x68c3664a2b8346 0x290e0d186d29473)))) (q (q (q (w 0x1cb2522c1950e4d 0x6843794ab1832a 0x2cd6072881095ef 0x3945a480b50fdd) (w 0x2d360728c2c8fdf 0x27424b0c4e512c1 0x257448e4b4f879a 0x2e3e0d281849707)) (q (w 0x24da5d6c0e51025 0x18dc39649cd939a 0x2ece61888108c6f 0x1e7c5e0c3bb0f81) (w 0x2f5e0c8872e9793 0x39449b8a7d0e21 0x105c074865294fb 0x21ec53e46878d0e))) (q (q (w 0x8a53ec0e50d5e 0x136c1a784c7044a 0x20de1a88836844b 0x27b2608c0e50b65) (w 0xd3c11289bb0796 0x253437949ed88be 0x20bc49b885f0fb6 0x2b3c408494d81ca)) (q (w 0xf2c41c894d01ca 0x27b41a782251376 0x27b622f89d1079a 0x30cc4adc95b0dd1) (w 0x111c08989bf1827 0x117c3cf86af10f6 0x117c4a649bf81ca 0x253449b8af6929b))))) (q (q (q (q (w 0x26924a6c45f12ca 0x39422f86af10f6 0x39422f89a49843 0x97c12d880c934b) (w 0x30b6160806d00ce 0x1da410c81dd107a 0x26943dd87bf0f7a 0x1abc2cb887b0bfe)) (q (w 0x69406b832508d2 0x1a1c1e689bf129a 0x117c23789ed0946 0x19a24d2c0e505d6) (w 0x26fe07287070336 0x394417885f1879 0x26841e68a7c93db 0x13e262ec9bf13da))) (q (q (w 0x1c2c3e083bb04ca 0x13e607289bf18ba 0x46419e87e90e25 0x18c41e684710826) (w 0x1abc4178a7d10f6 0x2bda08cc0e506f6 0x29f408c83cd1342 0x1c2e0cd870a8233)) (q (w 0x117c4df84f90232 0x26ec6094119934a 0x13e6072845f069e 0x282c1a789bb15ed) (w 0x20bc49b885f0fae 0x27441e680e508be 0x26ec4b244f989f2 0x269422f84f9069e)))) (q (q (q (w 0x39449287a689f3 0x6844de86e88fd3 0x111c08987e9030e 0x39422f86af10f6) (w 0x69406b8c20937f 0x4644d289bf129a 0x13e42518687079a 0x23ac51c44f985d6)) (q (w 0x211c1b1881310ba 0x26ec1dd81a501ae 0x13e43cf87c112ca 0x39422f89a50232) (w 0x194c04d85568233 0x1fe2343c41709f3 0x105c34380af0c66 0x8942518b83079a))) (q (q (w 0x16bc4098811076e 0x117c357882f10f6 0x18ce072811905d6 0xf3420b80dd0d0d) (w 0x8942518b8311d7 0xbac22f8c310796 0x18cc4a381190bde 0x1a945ac463381ca)) (q (w 0x1ef4196830b0612 0xee430f82250d2a 0x185c34d8429076e 0x165c2d988111026) (w 0x1eec3c7853b08be 0x1a9607287c30e8e 0x464319879f148a 0x37425186868c67)))))) (q (q (q (q (q (w 0x2e0c1e6841713a2 0x20bc43d885f187a 0x253607282eb0d5e 0x18de072895d0c6d) (w 0x18da4a6c45f1299 0x117c4e883cd128e 0x23ac618463781ca 0xbac357887b1706)) (q (w 0x298431b84a301ca 0x18cc08c845f129a 0x1f0452289f88c6f 0x46431986370f3e) (w 0x42208cc0e508be 0x236a319c0a701a2 0x18de25089dd064a 0x277c5ce89c313cd))) (q (q (w 0x202475c0e50a1e 0x43c0b2889d16a2 0xd4192885d02cb 0x30f456581a501ae) (w 0x20bc1db885f11d6 0x464072845f1026 0x3944fb485d88de 0x1c8c1dd872e928f)) (q (w 0x204c4758947129b 0x1a945e048eb81ca 0x1e7c072845f1026 0x46442e845f11d6) (w 0x9c408888388d4b 0xc7c5808203040a 0x2e744f3831d02ce 0x61c287898513be)))) (q (q (q (w 0x1a2401a874482cf 0x30c440282010596 0x144c2c285530bde 0x128431b834f0992) (w 0x2a9a100c18713b6 0xd7441c820580a6 0x104c4ac89a11466 0xb2e0c383ff082e)) (q (w 0x30bc264c2650655 0xc1c0b1818501ae 0x6840c382cb13ce 0x44c4de8c2e82c7) (w 0x14144df844712c6 0x6841658163079a 0x16cc340860d08be 0x59c0c3882f0c8e))) (q (q (w 0x39408c86a508de 0x16340b4807682c7 0x141412c85730ab2 0x1a0434d868b0a52) (w 0x1cbc4a685b3099a 0x17bc53081950e66 0xd4072818717a6 0x8040b185ef1862)) (q (w 0x464352846f02ce 0x211c0b2810882c7 0x291406b8035064a 0x59c0b188cb1472) (w 0x1a940c3811908de 0x154c1f382cc8233 0x137c55a84a304ce 0x158c2be85db05d6))))) (q (q (q (q (w 0x2b2c40941638232 0x5ac029883901ca 0x6fc18e82b5025a 0x39c0c182fb05c6) (w 0x3a61f389bb01d2 0x23ac3cf8bc50f81 0xbec5f68b0082cb 0x59461882df05ba)) (q (w 0x138c1b08ab501d2 0x117c0b1826708de 0x158c2be820b0bb6 0x16b44c140e98232) (w 0x106c01288888233 0x58e250834f13b2 0x59628789e713bd 0x24ba0b4cafb0dd1))) (q (q (w 0x13cc1e6849709f2 0x8640b4837b126e 0x2044175843315ee 0x1abc337845f083e) (w 0x10cc5d9832501ca 0x3a4072841f08be 0x60c21989648307 0x60e074845f13c2)) (q (w 0x256a165c19b0e25 0x20442198c2f08ea 0x117c166c0e5083e 0x3a4218818301d2) (w 0x1b440ee86c281d3 0x5a661981688307 0x13e613782711579 0x247231bc42907c1)))) (q (q (q (w 0x318459546a5832a 0x774597872a90bb 0x1ac42d589570582 0xc945e748cb81ca) (w 0x1f440ee877091d7 0x123c1dc8636928f 0x268438f81950922 0x191c238808f0866)) (q (w 0x20bc42e83cd0c9e 0xffc3c489370b66 0x1de43c1877f08be 0x128c4e6463781ca) (w 0x2f143c2485d8f06 0x21742188a5092b3 0x14ec22f86370ac6 0x18de07487790efa))) (q (q (w 0x20143c284cb0c55 0xd3c4db85050402 0x1de422f89db143a 0x30dc435420181d2) (w 0x59c18382591376 0x143c0b28b9d1372 0x59e07280e908be 0x99429487ff0d09)) (w 0x1e141dd8685899a 0x1e243bc81dd02ce 0x59e07482010f02 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(17,8892371093803142529206),(20,126457193234599),(27,14362820694),(32,117660227911766),(34,1040418382992457758),(36,9150620989088540336222),(44,111611974123661),(47,963849490866495519),(62,7674773372954173751436),(72,916177787583101432530488442964),(73,8117414157133615882380),(74,12013764757),(79,702641815480746017),(91,3468397761254389964825),(106,6752197464743073595422),(114,95),(116,8966113035201688485947),(140,176479200444520),(147,2332724718724998253253191903821830),(148,1338782645162543749576811622776838),(157,8855279415932480438384),(159,118761685926097),(164,1121528813870399654),(165,981886983952629915),(166,132505043869767),(177,8966176092743364436150),(178,73451135930698023996866748),(179,2765623198128999750248373307352630558763229239),(180,1117005967486845006),(192,166037463367722),(193,1035927979517337616),(196,86441664338046867269173273),(201,86871620321313),(204,972895730300936330),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,2312459644814741140348005534531618),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,194621209362531),(235,62128715694112),(239,255045873673483131460744527882),(241,50180425894264476946820392258879422498),(243,9187559541273404022956),(245,100066833784966),(246,126456253825191),(247,4464621029226762076208),(256,41210997076767721500585295597895368861),(258,7674741838960487702667),(261,136905573990569),(271,10994736881380184383498),(274,1085494518286573776),(276,102266125508746),(277,128654404575370),(280,901329760518984575619112189995),(284,128452353101016640017219596),(287,289712427268387664956875931682),(288,6308626457),(292,7674696811761380884625),(302,4243233078744483151910),(304,136353804386393),(307,128107601912018),(315,16107577488),(316,8154447284910453022918),(326,11289920813158069854226),(327,15839232093),(328,9150620989089882619998),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(344,14765433011),(349,69823804902845404135481366),(357,131951865233441),(358,1080983222010626140),(359,1121523866068074712),(360,711652312129151006),(371,136351858475160),(372,21475098641),(380,11585037213481465954335),(381,1121529913650462902),(384,72846488553444473883279498),(392,247606446115881701997610811420),(407,1927573629823090714),(413,1769969634775760962),(416,16617114724944771795730637837180223498),(419,1468229558850871302),(425,8929206034605582499975),(427,238051180077078),(437,16712097976),(446,247615514129579598823825883142),(449,9150666050926625734750),(468,7453326872378002735243),(471,990912328505090187),(480,1058472916629209118),(492,38884097300700539703866029500017213474),(493,1044962121640239287),(494,34760307072599182939512861),(495,132506990731430),(496,34458075595187426402336786),(505,1085466478256726161),(518,14430101654),(522,968389381894381715),(534,128657491878026),(557,1695819),(563,1837523629790216221),(564,1053962165746786371),(565,1639371844329496620),(568,12765628834750780792858),(569,1540278906819895321),(570,62128581705807),(571,3394561215127013769238),(572,12618090910408166268998),(573,136905372311697),(574,12765628834200420605963),(575,4243233078744013463607),(576,12617969311018801094687),(577,3383607),(586,8523413693780991590534),(589,194620672491619),(590,194621209395299),(591,10551929453568162258970),(593,15705358563),(594,16242229475),(595,16242262243),(601,7896026205551489114135),(606,4464580496829713006630),(612,21475762236),(618,277330306866276245182980882466),(619,487304290122605574901487157182466651111458),(628,136905506619561),(636,8892168412026620747834),(640,1396179110094872614),(645,4021867640762111901740),(646,1639371844329504812),(648,1085496717980688557),(651,1099010266178748588),(657,61146942257474661218891842470466420802),(661,33853944681719847509622818),(665,132506721845393),(671,11437508310083813433366),(687,1675403390463148084),(688,112443752355270242096021554),(696,8486430102296889712670),(708,132505983754416),(713,134155184078957),(715,3539038),(716,14351864145614343323654),(717,114363102060679),(718,14499438098204019736582),(719,106394327382948462977269792),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,14942159955973048975366),(723,15089733908562725388294),(724,15089887040847405711394),(725,3449143),(726,3023169),(727,3514655),(728,3547451),(729,3383390),(730,3186959),(732,3186967),(734,1823994135250722834),(735,1121528809910419486),(736,3449113),(737,3514649),(738,3547417),(739,10470162465),(740,3383583),(741,2842911),(743,963869287847886934),(744,423355959239458838),(745,14499591230488700059682),(746,14794739135668052885538),(747,3187043),(748,3187015),(749,136905506881720),(750,1094495670428459155),(751,1630362445917470779),(752,3186987),(754,1787984033285242946),(755,3383599),(757,3481903),(758,3547439),(759,10604380193),(760,1747451636638908482),(762,4464634540572782411798),(763,111829918476942290041921591),(764,13651113095330943262770),(767,3547447),(768,3383611),(769,3416379),(770,1121528813870317752),(771,1612345298024710199),(772,13208332681419566997559),(773,80273610948709),(775,98416425255046),(777,136905372827856),(779,3547457),(780,3318099),(781,247613398103490317664657686534),(782,136904701313177),(783,1824012830304206914),(784,711649014735487006),(785,1837523629186318402),(786,1035908187906162790),(789,4169450606598893985824),(790,3383631),(791,3481935),(792,3514703),(793,65289927079803932852248712),(795,73450877613230597279957178),(796,1089951383434608754),(797,188574365188184),(799,3449175),(800,3514711),(801,3383643),(802,3473502),(803,3514715),(804,30226576990133590396780572),(805,1080944184179867760),(806,11438062316066542846002),(809,8966135548799832473746),(810,3209981194294905790490),(811,1116972981198831736),(813,1053922586415644778),(815,3383655),(816,3449191),(817,1878064824006098994),(820,51681006190621),(821,30225580694797579968569362),(822,86871082917904),(823,3416427),(824,3481963),(826,132506654736529),(831,15436406921),(833,1094498968963571890),(834,73446708162617948185747494),(835,73450582442805770187129014),(836,98968060395688),(837,1657386792527921231),(838,120410080518298),(839,3416435),(840,3449203),(844,175925820129309),(846,4464634535077707710496),(847,1121529913046417622),(850,70730204155700334916419617),(851,6308495377),(852,66528238878808),(853,136904701304985),(854,118211460325511),(855,3407966),(856,3440734),(857,1080977172481056822),(858,4243215057748501389391),(859,1414162721943052317),(861,21476286496),(864,1094498968963571893),(880,684627416971264024),(895,134156526633180),(900,4243233078744483184682),(901,119857237147681),(909,6308626464),(923,819735405792378934),(925,837749804301860922),(928,927821796849270862),(929,1094498968963309715),(930,65288783476248604570755208),(932,981864992377716826),(933,119861130453143),(935,1094501717742649559),(937,123616539322239865447612450),(939,544997684231733280),(941,8892393607397393498144),(943,75264635376617605148623000),(957,963872582959571002),(982,8043744286519219970071),(1009,1094495120471548102),(1010,1639370194860736556),(1011,1504246261309063238),(1012,131955220398112),(1013,1695946),(1014,126453501706271),(1015,2213857004418918203417),(1016,8929260079443331440723),(1017,1035930179346415677),(1018,1117024659184681049),(1019,10551947470165694996502),(1020,86447346669393529881427990),(1021,8043492043707663343646),(1022,3449209),(1023,127248408177052279909048358),(1024,544999333565956128),(1025,3088753),(1027,4464621029226761625617),(1028,193519952723999),(1029,13872496542763753201752),(1030,2028404386284037923462673126735878),(1031,3088695),(1032,51683221241888),(1033,51683221176352),(1034,51682952740896),(1035,14765400237),(1036,247613398103490327562007412770),(1037,3481959),(1038,1121528813870399705),(1039,66527433572440),(1040,968389932254576791),(1041,73450582456316567458594962),(1042,3547423),(1043,1360143716006101034),(1044,13893156945),(1045,21475762208),(1046,1080983767806247005),(1047,3506270),(1048,1080949679992578107),(1049,13960339527),(1050,113813011087505),(1051,14429659271),(1052,10201727009),(1053,120410416398475),(1054,51680268075046),(1055,27649245216),(1056,1094477525801844870),(1057,8043712770668483002454),(1058,282280554095039643588122443794),(1059,14430118038),(1060,837771247731761298),(1061,716156463526002742),(1062,120410952876179),(1063,13355929156955451023419),(1064,132506923630800),(1065,1121523864993988761),(1066,136905506832562),(1067,132506923581642),(1068,136905574195416),(1069,56825306493165181198278796),(1071,3514721),(1072,2892097),(1073,1049439878985752724),(1074,1292566082363932698),(1075,6862904954082770862138),(1076,1089998118585032911),(1077,3468402265405652336672),(1078,247725470517559318),(1079,1040449725516931207),(1080,2547999),(1081,1117010367546597430),(1082,2892119),(1083,136905506963634),(1084,1094504467595583658),(1085,3416411),(1086,127008023118031),(1087,14430109903),(1088,136905507012824),(1089,8043748777478558138458),(1090,8633787858466026315806),(1091,842260002139848737),(1092,1040455772025569414),(1093,264949393987766173110248816646),(1094,127008023109782),(1095,132506722033840),(1096,132505111175335),(1097,16175169712),(1098,16175014064),(1099,3481969),(1100,127007553347719),(1101,6494024117452704669832),(1102,136351858475181),(1103,101716705247376),(1104,5050894460773731803735194545209366),(1105,963221926042033300959302008866),(1106,2028404384168011861222355525255174),(1107,247615514018881117781284241414),(1108,65288746582760457151651976),(1109,1693419988063027285),(1110,950361788171845811),(1111,4464580488581160943638),(1112,1117021362931564587),(1113,120410080534685),(1114,1657454969026912304),(1115,963870386017198219),(1116,170431214968854),(1117,11585073225236054728730),(1118,129207784136843),(1119,129207314800838),(1120,13825720464),(1121,12618090910408166268950),(1122,1396179110363324454),(1123,1693419987928932440),(1124,132506923581610),(1125,1035914785914806322),(1126,720663362091008139),(1127,13651581469692323971154),(1128,16376365117),(1129,14764908605),(1130,134156593750236),(1131,14698537099),(1132,8892267485169968095368),(1133,1040455773166420102),(1134,13651108582383788974135),(1135,111830102944390724457275474),(1136,128658095923399),(1137,14765490293),(1138,990912328639144083),(1139,1058470170803519626),(1140,15839494325),(1141,113262181408826),(1142,127008157253798),(1143,16174932166),(1144,131952066560058),(1145,132506923434160),(1146,14764843069),(1147,481936841202163762),(1148,132506990731472),(1149,170431214968882),(1150,1630433364417462346),(1151,132506722107441),(1152,226515771686944),(1153,21139783712),(1154,1053925879648182296),(1155,1058466323049865370),(1156,16107307057),(1157,15503851727),(1158,7600896314770914394139),(1159,1094495120404332698),(1160,127008023109834),(1161,118211594215559),(1162,132505581248714),(1163,968389382498336903),(1164,1693419988130127897),(1165,114363102093451),(1166,70730204155700334916419614),(1167,1058466323049431179),(1168,1914089222441615402),(1169,1777871),(1170,7584071712),(1171,8855274911783164182555),(1172,1094495120471548054),(1173,1058466322915647686),(1174,136905573982377),(1175,14430126230),(1176,100065222246431),(1177,10551929440923711389721),(1178,423388948615282714),(1179,481935743771099215),(1180,1085496717980704954),(1181,15503859878),(1182,1099011915513651410),(1183,1053963273782313166),(1184,856725236946700783730016108570),(1185,1121528813870252208),(1186,113650834045464184061886496),(1187,1080990366620844071),(1188,86441664356061815668711446),(1189,1040449725517127830),(1190,1080977170870444062),(1191,126455716831366),(1192,3468397745861227175958),(1193,4243174508307478405146),(1194,423370803921633306),(1195,51680737902614),(1196,8855274875494112641056),(1199,1950088878576943126),(1200,1121528812863414441),(1201,202317723697231),(1203,35365286531782856464154676),(1204,13208413754460270772294),(1205,1121523315976634537),(1206,1121523315976364201),(1207,1121529913046130869),(1208,1040455772629557383),(1209,1121530463808970968),(1210,129206576603275),(1211,136905507045596),(1212,10604478497),(1213,599233709255209296722970951818),(1214,891425031574052344718624047174),(1215,1058466323049701515),(1216,1396163716932059167),(1217,202317723697256),(1218,1062978719844090062),(1219,12322934004626561294410),(1220,1040450275608510671),(1221,1121528814205984976),(1222,7969934780135845838996),(1223,134155184070813),(1224,1121529362753708239),(1225,1085496717980942542),(1226,252563344687434976083396608006),(1227,120960977551387),(1228,9150675064176684843194),(1229,132506923532469),(1230,118761685827667),(1231,127558852821031),(1232,972895731106177177),(1233,87971601760283),(1235,127558852329543),(1236,21475328025),(1237,1089990971088363718),(1238,1089998118048170199),(1239,132506655146199),(1240,136904701657303),(1241,972895730301067417),(1242,127008090284182),(1245,118210788843673),(1246,968361891486449817),(1248,393248),(1250,990858444783943712),(1251,8892398117600668303566),(1252,12322848430735546228806),(1253,67963555842068352477073370509482319890),(1255,127558852591715),(1257,23689920544),(1258,1085494518219423927),(1259,8966104026352293486731),(1260,15503999142),(1262,1040450275608092807),(1263,132506923491538),(1264,16175161561),(1265,170436315242518),(1266,133605830910133),(1268,63475173277808086433841299),(1269,1089992070801309898),(1270,9150666037730405482528),(1271,103367400792108542938767439),(1272,1117025764266959021),(1273,118761684885527),(1274,8929278094949205328078),(1277,1044962122311057576),(1278,136904701567126),(1279,136904701657295),(1280,127558852821209),(1281,1094495670428213395),(1282,1121528813870399704),(1283,136904768413877),(1284,134155184070837),(1285,1585329197416046624),(1286,522480785271013458),(1287,129757137445021),(1288,129207381631133),(1289,1121528814205862057),(1290,1121528814138753193),(1291,65288746528717261354746001),(1292,75263602025646816876478609),(1293,132502963167313),(1294,133606435250393),(1295,1085494517682217105),(1296,8892393620597372199057),(1297,120406858768467),(1298,6494033124652764766344),(1299,1121529913717506235),(1300,134156593365165),(1301,113259361976353),(1302,127008157393103),(1303,129207314809039),(1304,1044962122311327951),(1305,48060409819999336426815512),(1306,112443752355270242096283730),(1307,846849518089057878094811643982),(1308,119856431841313),(1309,279804675123404140096965189666),(1310,13208413748962376736809),(1311,15638069455),(1312,13208386729564038815782),(1313,128652524994593),(1314,119857371365409),(1315,1121528812326559913),(1316,1914091969341636678),(1317,16174997711),(1318,851282596369686674),(1319,132505044304017),(1321,34155991750267354625736736),(1322,13355924648406880313355),(1323,1044962121035997319),(1324,1044962120431968425),(1325,127008761389254),(1326,117657408553039),(1327,1121523315305160857),(1328,113260301500449),(1329,1121530463137489065),(1330,544997683627753504),(1331,13960339591),(1332,15772377295),(1333,238047958810662),(1334,720663362091008147),(1335,75264229273503114548084790),(1336,1094495120471548111),(1337,136903694680245),(1338,136905574121681),(1339,133606502006965),(1340,423371354281426970),(1341,238047958712342),(1343,116009685147786),(1344,972895730904776839),(1345,6715331001493094449206),(1346,9150404803113427607606),(1347,1053962173465280650),(1348,1044962121573064870),(1349,1040455773166624934),(1350,118211392749703),(1351,113261911916575),(1352,100066161975350),(1353,132505044336785),(1354,123615100291544634567647238),(1355,1747451634491203618),(1356,1639371844329545772),(1357,175925820301344),(1358,1819509228529131554),(1359,819754099772031030),(1360,32039412254177977467813894),(1361,1058466873409659027),(1362,134155184021661),(1363,936858134638633100),(1364,601707171482019217629267410998),(1365,1121529913046163637),(1366,132505111339181),(1367,62871780391747587306209334),(1368,128653464518689),(1369,16174932103),(1370,15638126742),(1371,176475307655206),(1372,11584825526706189508647),(1373,1089970077414260850),(1374,837768498281513018),(1375,810742502202261534),(1376,1117025764334076084),(1377,1094503917571063974),(1378,1094503917638443174),(1379,8892267487368991449233),(1380,129207784399021),(1382,120410617389210),(1383,1117012564556595289),(1384,132506923630768),(1385,12322906976431257542726),(1386,133605092409491),(1387,8634062630277010899082),(1388,100065222451254),(1389,136905507045564),(1390,8486321992267675230262),(1391,136901547188405),(1392,134156257697949),(1393,134156593750204),(1394,132506990731409),(1395,13577348635934797389872),(1396,8892141388778314014750),(1397,7969714099905612644497),(1398,1062978719843827884),(1399,1121528813870096557),(1400,1116991675178483832),(1401,15772278923),(1402,1896078671618916402),(1403,128653061865505),(1404,13355924648408021327914),(1406,13651113095330339184727),(1407,1117025764669620397),(1408,124806650757288),(1409,98967590600871),(1410,113648177709826069249294394),(1411,1099011914909573335),(1412,1094495120471548039),(1413,990912328102273181),(1414,16711819448),(1415,1540348726613663766),(1416,1396179110363324438),(1417,1121521114201645228),(1418,968361341193633816),(1419,810742502202212376),(1420,1053941280395296874),(1421,927840490828922958),(1422,1035941176207327271),(1423,981870484633411611),(1424,9187564043226314096808),(1425,1085496717980680364),(1426,133054732566642),(1427,963870386016215063),(1428,1053944579600334891),(1430,711654509138894875),(1432,1035926881885814886),(1433,102265185763386),(1434,6174736416),(1435,119857371807834),(1436,1117019163639873575),(1437,136350046027793),(1438,1085495067438088337),(1439,133605361377430),(1440,133606300934359),(1441,133605361377489),(1442,1396163716931960863),(1443,175929444237344),(1444,175925887229977),(1445,11437247068317056942099),(1446,58827831918618),(1447,127008090284115),(1448,131953811923116),(1449,8855373998671816433804),(1450,9187406391946964574286),(1451,12683968544),(1452,13873626949019069382708),(1453,117658348552278),(1454,574474002033364362494009933969),(1455,1914089222441812010),(1456,8560329705972183736487),(1457,1040450275608486038),(1458,117570471193471488694116358),(1459,1121530463808970936),(1460,491551),(1461,8966135553199758000274),(1462,1414189110893436978),(1463,432),(1464,321),(1465,4026925088),(1466,117570471175457090184601610),(1467,1085496718316142761),(1468,16174678189),(1469,529893348768813499840763961478),(1470,936845490053652625),(1471,491552),(1472,32438814507037),(1474,416),(1475,8892294512816187121750),(1476,136905506914492),(1477,117661569302559),(1478,1630427866926506043),(1479,716158662750707862),(1480,131951999713392),(1481,170427993702441),(1482,2028404385075001391855655121469450),(1483,170434436194342),(1484,15839207605),(1485,503637843795665278203456558679590902759458),(1486,16175161520),(1487,1121529913650503862),(1488,111829881547431942942285874),(1489,925728),(1490,7969822186296669536401),(1491,133054732320799),(1492,136353267253279),(1493,1121528812259319953),(1494,6174670880),(1495,113261912768566),(1496,131955220676639),(1498,133050571571231),(1499,136903694655641),(1500,8966099522201434030248),(1501,262471398731836522570574807046),(1502,911198831170329092483483123760),(1503,131951999451215),(1505,508966137695428640),(1506,62128581632032),(1507,13466420430076284846086),(1508,1080983771161509969),(1509,28413151371728746969301023),(1510,13825605663),(1511,113262181204026),(1512,113262180384799),(1513,126454441230369),(1514,206716307021912),(1515,1080950779503976473),(1516,423388397919535130),(1517,8117346603139205382289),(1518,8892262983769364078737),(1519,6863008500583537827867),(1520,936836693692129420),(1521,55617266144289887205113992),(1522,8117382631936224346265),(1523,8080601732130087682126),(1524,1085494517749383337),(1525,51509613228672071488605752456156299292),(1526,1121529913650028701),(1527,65288783476248604570755222),(1528,132505044066449),(1529,7674566196924947456136),(1530,193138594659056679163395129350),(1531,8634098644228005576842),(1532,1121529912375025817),(1533,206716307046487),(1534,1121530463137374361),(1535,103915124400186),(1536,1080962878159519856),(1537,113260167282721),(1538,111829881506892948957519927),(1539,9003105606937009922230),(1540,122407096840672632358789126),(1541,65288783422209257534333078),(1542,282282369144097637601349091334),(1543,2028466291749516082574179912728582),(1544,413),(1546,8633778846318163615771),(1547,15052993575243129389122),(1548,13208386729564038815799),(1549,128653464518735),(1550,1094495670428688586),(1551,119857371365455),(1553,708167596529302829294913052694),(1554,131955221053552),(1555,8855473044873370263623),(1556,1080992565912535083),(1557,1085494518219399313),(1558,767553050417308969827624689702),(1560,10604445729),(1561,1117005967486820430),(1562,508958440845598752),(1563,1116994972370542650),(1564,136903694672053),(1565,119860592590879),(1567,465519862336850895076083253388),(1568,9187573047673702678696),(1569,126457662455839),(1570,9150548929847785488473),(1571,708167595791243879977809338390),(1572,1022435325195247754),(1573,544997684231782488),(1574,927825093705998360),(1575,1080981568514555993),(1576,896339318646771018263444283420),(1577,9150422813659686715424),(1578,96767761850508),(1579,1117024663345430617),(1580,1117010367815032890),(1581,118211594346643),(1583,166033839439910),(1584,102264782405665),(1585,12282167329),(1586,131953677172766),(1587,711649014735487009),(1588,932331444797317259),(1589,55616380669045303061651592),(1593,21476384800),(1594,3959676957),(1595,203417369329699),(1596,1117014218320576540),(1598,92487031332919954129707026),(1600,1630433364417265706),(1602,1089990971020722322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a402c2a90621 0x2784219878518c2 0x1d841938167083e 0x11bc10087810f12) (w 0x58a0b3c0e90c6e 0x4040b54163943a 0x318431587848403 0xb7c26584e30a0a)) (q (w 0x2c042ed857d1732 0x11bc5f68431125a 0x59c17d856308be 0x59e07487790c6e) (w 0x278a315c3231521 0x24bc2ab85ff015e 0x117c49b83cd0b2e 0x94c160463781ca))) (q (q (w 0x18ae31587648eaf 0x184242ec32312f1 0x1d9458e882b0ffe 0x1eac3d387a3099a) (w 0xedc11287a692b7 0x5a440989250866 0x4a44a0416981ca 0x1bc03680890e4e)) (q (w 0xb0416281b3007a 0x179c241864304ae 0x89623483310c1a 0x96413186750cd9) (w 0x136c26381d3044a 0x5a40748323069e 0xb344ce422588be 0x2f143e087d7126e)))) (q (q (q (w 0x54c22f8169044a 0x18ac0b3846f069e 0x2fac196416982ce 0x97c12d860d0bfe) (w 0x2c7438d85b30b2e 0x89607287a10e7e 0xc8c60d8637183d 0x54c07482250946)) (q (w 0x5a60b3816908de 0x11c41f0811d0e39 0x21ec1dc8429150a 0x1abc4098811125e) (w 0x1dac3b78937079a 0x5a43b487650eea 0x39429d845f07fe 0x117c5e28bbe82d3))) (q (q (w 0x5940b1895b0646 0x11bc0b3831b02d2 0x24742198b4e82d3 0x89622f81951862) (w 0x1c72166c1950e65 0xc8c11243e1832a 0x1cb2112c16902ce 0x128c0ca8a450c6e)) (q (w 0xc8c1f08a61044a 0x1a12112c16902ce 0x2f4c4a6872f03ba 0x8940b28163032a) (w 0x5a419182cd07c2 0x58e23781670636 0x1cb20b2c0e51269 0x2c0462041698ff6))))) (q (q (q (q (w 0x11a62728530844b 0x4140de813502d5 0xa6455a88370202 0x128c12688770ebe) (w 0x137c271836b0a2e 0x158c18d84310afa 0x55c0b0807c820b 0xa4c5a883050646)) (q (w 0xbec28984f71602 0xd9c1b5892d020a 0x158c218857d09c6 0x58c2378a270636) (w 0x3a4475807d82ce 0x3a4190807c81d3 0x3a6072869c80fb 0x1012082c0e502fd))) (q (q (w 0x394249416381ca 0x5fe072848e82cf 0x111a126c0e50891 0x394222440581ca) (w 0x111e0728490888b 0x1022224c0e50919 0x394205440981ca 0x101e07284068817)) (q (w 0x21aa225c0e50895 0x3944a4447181ca 0x123e0728956891b 0x1ac2248c0e50d51) (w 0x394417449381ca 0x165e072864489ef 0x25522d9c0e51395 0x3942e8462b81ca)))) (q (q (q (w 0x18de07289c88ba3 0x2052321c0e5146d 0x39412e464581ca 0x19b60728a0c84bb) (w 0x902342c0e5100d 0x3940c4424181ca 0x1a7607288f68313 0x20f2354c0e50e11)) (q (w 0x3945e546af81ca 0x1c260728bd88d63 0x2da38dc0e514f1 0x3940eb40b781ca) (w 0x1fee072895283af 0x311a403c0e51895 0x39440f481181ca 0x20560728b0e9027))) (q (q (w 0x12240fc0e514a5 0x394353404981ca 0xe0e07283828d4f 0x2992417c0e51869) (w 0x3940f7483d81ca 0x21ae072895083df 0x2712334c0e50cd1 0x39414848eb81ca)) (q (w 0xa46320840881cb 0x12ce59384b30e39 0x5b2164c2c91091 0x10ac311484980a6) (w 0x23de15b82e28857 0x1a04223839f0a4d 0x2a02492c3bf0c9e 0x118c223492d81d6)))))) (q (q (q (q (q (w 0x2c42d349358772 0x1400580ee9283 0xfd4047861a9293 0xff4042861a811f) (w 0xff61f2894a87eb 0x91e4c582471285 0x160a30dc3cb1649 0x2140824951956a)) (q (w 0x2542042c0b101f2 0x1c524a8c43505ba 0x1cc40c3819b14da 0xd9403c4953832a) (w 0x25560b0815d0212 0x11244abcc110c9d 0x5641e5807892b7 0x2aec15b858e92bb))) (q (q (w 0x2b1c03c827102be 0x257408383cb00fe 0x2d4403f495d92aa 0xc1c0ba836500ae) (w 0x259608481070656 0x56c03c88b50b21 0x1a044aa896502b2 0x9945b78c110c2e)) (q (w 0x18e4016895d0fba 0x1b5c4a98185025a 0x1bdc0cd87150346 0x61c0ca87310342) (w 0xc2c1428b9482b7 0xcac16182c50612 0x1f2c5b786170bfe 0xe405787590f32)))) (q (q (q (w 0x1bdc06680d30c72 0x9940ca87310342 0xf2c5f048b58fba 0xc8c3c388b512a7) (w 0x334069863900a6 0x1b5c192877302b6 0x68c39886f70e2a 0x61c0ca81a10336)) (q (w 0x18e6211895a82b7 0x1bde08483650101 0x1e238ac3b70c71 0xdf4126416182c2) (w 0x14c096816c916b 0x256e0978acc92ab 0x25761b2835f1255 0x18f631e887b0889))) (q (q (w 0x112a4b2c3d702c9 0x16fc399499d87ae 0x172e2e5844a934b 0x1e124dbcbc70a19) (w 0x2db460a49b9850e 0x8544db49bf8f7e 0xa1c1634215843a 0x270e1928770936f)) (q (w 0x28124e2c2670af9 0x283a4e4c50f094e 0x945bd49cb8a2a 0x214c1068111021e) (w 0x258413882e10066 0x2854253485389ca 0x2736272888112d6 0x185442f828f088d))))) (q (q (q (q (w 0xedc3648a2b05d2 0x1454123847b15de 0x25cc2b489cd1636 0x91c58089fe851f) (w 0x27342b4828f078a 0xc8c27c428f92e6 0x19bc19885df18ce 0x227c6088b850c1a)) (q (w 0x2aec598849904b2 0x3c00680091632 0x141428a8a470ad2 0x214429885830afa) (w 0x10124e8c8810a6e 0x138c4e849db87ae 0x278e1eb840a93a3 0x111a4e8c28f13a1))) (q (q (w 0xf144e849e790c2 0x1b240ce86a693a3 0x258461c8b1b08f6 0x138c2c1496193a2) (w 0x27444b086e905ba 0x100c20c879c92c3 0x12e4247833d015e 0x124c330857d0996)) (q (w 0x15142a48559079a 0x124c34887a3050e 0x274414789610eca 0xedc47f89c093ef) (w 0x117c2718c03175a 0x284c58d48ff93a2 0x271c4fcc5910632 0xf342b489f70ef2)))) (q (q (q (w 0x27443d485590cda 0xde40f883d8938f 0x145427684ef1636 0x1e7c1e989f90a0a) (w 0x19bc39f87a1138e 0x27dc3bc84eb170a 0x151413f866d0ad2 0x1ea424986910ab2)) (q (w 0xde64e889610eca 0x97419e8b970831 0x16ac3d1879d163a 0x156433683cd0926) (w 0x1ea44b08765051e 0xedc5d643d393a2 0xf6623686131806 0x19b41e983d70f3e))) (q (q (w 0x117c4e887a90ab2 0x12ea1bcc3790b0a 0xde42be84cb163a 0x258424986610f46) (w 0xa6a1bcc9d1051e 0x2d540518a290632 0x1d7c2a88553176e 0x27444b085db0ac6)) (q (w 0x1ea424c837887a7 0x1e8c27584a307a6 0x23fa1bcc28f13a2 0x13446a838f08da) (w 0x1e94464850f09fa 0xe3a1e9c9d106f2 0x2dca1ecc45f07b2 0x2b441e582591456))))))) (q (q (q (q (q (q (w 0x8f458d84e508d2 0x15a41ec8591060e 0x232427e804d07a6 0x27441bc87a50a1e) (w 0x12942718880847b 0x1fba11ec28f047a 0xd74260428f831e 0xf4e44b859686f3)) (q (w 0x102a0c7c18f1265 0x198c5c243d98c82 0x13961e4853488d3 0x1c92331c32316b5) (w 0x1d7e0ca80370646 0xb923d4c9210b2d 0x9d22bdc57b056e 0x160a3f7c1cd039e))) (q (q (w 0x165a47bc57d11ee 0x94c16248ff8ce2 0x24ce21b85da9243 0x27024b0c75f1745) (w 0xf1c48549c78ebe 0x198e331804093ef 0x59a4fcc2a30b45 0x73c0f34a058776)) (q (w 0x13560fc84d483cf 0x2142506c63109ed 0x13745bb81fb1276 0x163418a83190b9e) (w 0x2e1c5ad44dd8a1e 0x25843da81cd16ee 0x8f4572805e941f 0x129c28784a513e2)))) (q (q (q (w 0xf2c1398b9c80bf 0x129c4f0805f13e3 0x964265880080bf 0x14d429887b91003) (w 0x1564507805f1316 0x1d7c191872509ba 0x129c2878041094a 0x14c202fc9610f6a)) (q (w 0x27c426ec5351002 0x1d7c2e785690f72 0x1ed4287858d0ab2 0x1042e7831512c2) (w 0x262e1db86449003 0x19124e3c259138d 0xf2c3da49f1883e 0x1e763ce8a5d12c2))) (q (q (w 0x1ed43ce83c90cc5 0x81c400466392c2 0x232447988510446 0x17c4b087b50082) (w 0x9644e0405f8cc6 0x306426d87b08447 0x1d9c4e385370996 0x198c3db89610f6a)) (q (w 0x17c2cb881b0f66 0x198e330849280bf 0xba23b3c37b0f51 0xedc1e586cb13ce) (w 0x1d7c2c884dd08be 0x1b2c12c853289bb 0x1b2e3af82e90662 0x2b6c2ac84dd0f71))))) (q (q (q (q (w 0x1ed418c85151452 0x1376020805f12c2 0xc0e2a6830308ad 0x139e2738b710d95) (w 0x25843da85670b9e 0xfaa2a6c4dd00be 0x2e2a227c44f0142 0xc14115804d0fd6)) (q (w 0xc8c3928555089e 0x143c02f858f09ba 0x1ed4020854d0b1a 0x139c3da444f92c2) (w 0x113c14985cf12c2 0x10626e805f0082 0x10402fc30716fd 0x9ec16040418ebe))) (q (q (w 0x113e33184ba8527 0x1db226ec4210c45 0x2512273c775118e 0x13da2a6c60d0d36) (w 0x173e19f82918522 0x5411982a71149 0xcc404280f903ee 0x12643e8408581f6)) (q (w 0xb5416c8c0083ef 0x216042832c854f 0x18f623c83d70c79 0x1c9a365c8ff09e5) (w 0x1e7623c84090f5a 0x1ea60e381c504e9 0x1ec63e081230f09 0x18aa3dbc95f16dd)))) (q (q (q (w 0x278411e47b9850e 0xce427687949003 0x56c41548a5866a 0x1f72463cb6f0c2e) (w 0x25160ad88ff9746 0x1a4c5ac84cb0a65 0x1b5c19683090baa 0x96c12f86170ffa)) (q (w 0x2dbc24986a704b2 0x56c3ac87cb1382 0x14ce4a283230f0e 0x1f8426c84a71401) (w 0x262c42846d78a66 0x1f840ad84d90dae 0x225236bc41f0a66 0x1f6410c86af04b2))) (q (q (w 0x1b5c3e981dd13c2 0xc8c3c383250ee6 0x1abc2ff8c2c8daf 0x1e643ec821916de) (w 0x1d660ee87870f96 0x2324591823b1739 0x12943e987590477 0x8f419287730646)) (q (w 0x1d6629987e10dae 0x13644e4861b0a61 0x1b5c11e83a10eb2 0x258a299c5330fc2) (w 0x14cc47f45ad8b5a 0x56c4e0453382b6 0x186e22f8a0a82b7 0x2dd417a83090b41)))))) (q (q (q (q (q (w 0x16c4406848f02fa 0x2bc08246d796de 0x14cc3984759904a 0x16b62d68b468a67) (w 0x2baa086c0310219 0x81c42847318356 0x994294477391e6 0x1e66098816a8f0f)) (q (w 0x1ae20abc15702c1 0x288c2034161884a 0x1ae6249863f166a 0x1efa3e9c33f13c5) (w 0x1fc420345f98bf2 0x68462647e18b9e 0x17bc09a88488fe3 0x17ba47fc18712f2))) (q (q (w 0x2d9a4a2c18700ee 0x18122b2c2d70aca 0x2e4204495f912a 0xa601483b292c3) (w 0xd541f380e30839 0x27261e383b2938f 0x5fa4f1cab71055 0x108c0b349e78846)) (q (w 0x284e0758a8c941f 0x35250acacd12f1 0x158c2a840d581b2 0x25560d389548aa3) (w 0x1352511c1771845 0x64405b44d58956 0x214e0d58852816f 0x1e72047c337011d)))) (q (q (q (w 0xcdc093479d87fe 0x254e0d58952824f 0x12210ac1b30429 0xb5c56f40498ada) (w 0x254606e895085af 0x2c02513c33d0815 0x1cda514c319062a 0xd6c52d4a2b9566)) (q (w 0xf1c3564a3793ba 0x145168198948f 0x28b624a8a8b06aa 0x5d2528c37b0ef9) (w 0x52e0a8814b0086 0x1c8c3cf81230ef1 0x25dc125868894a7 0x25e2344c8771712))) (q (q (w 0x1af252dc18702e2 0x1ccc36e872f0d0a 0x92c4bb46858e56 0x344635424b9712) (w 0x29960d5863294bb 0x29253cc4330c65 0x159c55240a581a2 0x52e0a5816e94fb)) (q (w 0x1172540c33f02c5 0xc942f74a9187da 0xdcc19e863c954b 0x101a31ec3b10766) (w 0x309c3d34ab784c2 0x1db4062872a9577 0x1db405c86f09597 0x275a56fca81080e))))) (q (q (q (q (w 0xeec3c249d78716 0x6dc19c8c0c95d7 0x6a40844afb8c12 0x24245b94b0f805a) (w 0x108c5848036964b 0x29c3cc4b27883e 0x2cae51f85308f33 0xad608782b50211)) (q (w 0x1df408b8b2d0e05 0x145447c4117963e 0x2cb62b1820a963f 0x1532597c30d0e0d) (w 0x86438d4b4f884e 0x22ec46985f696ab 0x1da22fbc68f0c06 0x2cb4112460397be))) (q (q (w 0x1cbc0c5871291a7 0x2d6613285268317 0x916122807904ed 0x2d6e39984270db9) (w 0x2d2a5b3c1a30db1 0xe742764b4b817e 0xacc1124395872a 0xace5c485db165a)) (q (w 0xd3c50e819913b1 0x21f403e41998942 0x244c4ea81ea873b 0x159c2c7839d07c6) (w 0x2c7c26388911602 0xd941a784db135e 0x16066038580873b 0x1e0236dc19b0db5)))) (q (q (q (w 0x1dba4eac7830932 0x108c3224add95ba 0x2dde10c8826963f 0x3062159c24b0565) (w 0x34c0c24b7b899a 0x2ac15c81709707 0x191215cc00b00a6 0x112a0cfc3bd033e)) (q (w 0x2e2e1eb8b878246 0x1eba1e9c3d30a51 0x12a43dd87cb15fa 0x108c0b147af895e) (w 0x2bf648489c08f97 0xb3413281ef17a5 0x2e560ca872e83df 0x10dc5db41ef83de))) (q (q (w 0x2e5c499829e972f 0x36419082d3000e 0x2c34014493385ba 0x24cc0f281e905ba) (w 0x1cbc5b2818e8053 0x1e1454d8325152e 0x1bd43cb87c90eaa 0x27042d7861704ca)) (q (w 0xdc00984f716de 0x27420f4c3210052 0x7a4499c3a11246 0xa463141e99426) (w 0xb545f1402983d2 0xb561e3807883d3 0xd340154bb380ae 0x7a45d9800903ca)))))))) (q (q (q (q (q (q (q (w 0x2a94016832512f2 0x207a0f2c0d9030e 0x3ac48b481f84ca 0x7960f28c62954b) (w 0x2ece04e8099120d 0x2ede44484110ca5 0x5265818b010291 0x1f9a5b0cb610985)) (q (w 0x2932316c64f0c5a 0x158c2a8855307ce 0x2f060d388cc977f 0x1d425dfcbbf1711) (w 0x2f160d981b715f2 0x1642585c46d1615 0x2cd25e3c3190a2a 0x217c49a842b182e))) (q (q (w 0x97c4e04bcb89ee 0x1744045844a97b3 0x1ea605387a897bf 0x13dc323811d17bd) (w 0x94464087d897bf 0x165c33888f30a6a 0xf2412c83b106e6 0x2e9c0ad88c70fba)) (q (w 0x25820adc533176a 0x10f43f34427884e 0x1f6622f88ea8a67 0x10aa3eec3790a6d) (w 0xaa440c442b9282 0x204c2b982330852 0x183424987fd065a 0x81c52c48199822)))) (q (q (q (w 0x2dfc177848e918f 0xf542a448f38ba2 0x19e42cc85e50506 0x1474286852b0cee) (w 0xfc00d823503f2 0x165c40d8a410d5e 0x1b2c1cc8b850d1e 0x283456942838932)) (q (w 0x143634a8a3487ab 0x2e3228ec505109d 0x2b0c0ad45e58a0a 0x122c1be87e68cf3) (w 0xcfc2e7840b06fb 0x250627b86410c62 0x136437a87f10f0d 0x131c2658bfb0df2))) (q (q (w 0x1a6c3f8c6f10f0f 0x258660889410d02 0x101624384010809 0x283638d83290d5d) (w 0x121c222806d114d 0x118c2f84a358842 0x21c2024a5988c2 0xcfc5408a350816)) (q (w 0x100403689409587 0x13dc32086471586 0x14ce29984489283 0xee424488a30be1) (w 0x13dc323885f0a66 0x18c4451c33f079e 0x1bbc37386df09ee 0x22e605788b89587))))) (q (q (q (q (w 0xf34192892f0dc6 0x1bac6188b6f0bfe 0x81458a4ac39586 0x1bac20b8413027e) (w 0x1b7c561841f1282 0x20e461886db0dde 0x2032102c3cd030e 0x1c6c31581d50616)) (q (w 0x1b4027820f141a 0x18c43f383730886 0x2552027c03909ee 0xedc02742b98572) (w 0x1bbc373833d154e 0xc94371832318c2 0x14c618812d030e 0xae2027c6db1072))) (q (q (w 0xdb403c4443825a 0x14c027841306ca 0x61c41c86db079a 0xd6c53686e0809f) (w 0x1b6c0278b15083a 0x1bc41e681871862 0x22dc5e0404f840a 0xdf46078532916f)) (q (w 0x1bbc36f806d00ce 0x13dc3188c110c9e 0x1e1c0e982c486fb 0xe841be833d0806) (w 0x2dbc2ff82050de2 0x1b8c608869b0d02 0x1122027c04f0dd6 0x166452c84450746)))) (q (q (q (w 0x28d42038163003e 0x19c32786410c8e 0x612102cc1109ee 0x1b8404182051466) (w 0x61c37786e70dbe 0x2584375437d9862 0x2bc58a8027004a 0x1b7c1be8013030a)) (q (w 0x30c40c383a10dde 0xe8e143848e86fb 0x2bc0b8807d02b6 0xdf45e08053116e) (w 0x61c61883250dc6 0x1bd21bec3a10876 0x1644282850f12c6 0x117c225837b0de6))) (q (q (w 0x13dc0b286810c8e 0xdf61be81131822 0x11265b786170991 0x1414287884f0de5) (w 0x112437a82711126 0x2c5c18385970ce2 0x31841be831f063a 0x1b6c192804f0646)) (q (w 0x592027c8391862 0x21fa092c205024a 0x85c5fa4165878e 0xecc1e486f518be) (w 0x2d2c25f833d068a 0x125c4fb86f103ba 0x17b437486e70dbe 0x165c40d8b6f0bfe)))))) (q (q (q (q (q (w 0xbee17d815a86fb 0x122424586f90c7a 0x14145ac8ae7076e 0x2ddc10786f309fe) (w 0x1b8c0ee826518be 0x8a446483928893 0x10ec1e48bdd0762 0x2bc24584088453)) (q (w 0x4ac282818516b2 0xe4c370805715da 0xec444c833d154e 0x18f60c38c310766) (w 0xeac62f84fd1209 0x141426184c103a6 0xedc1e98b590996 0x99422486f10c7a))) (q (q (w 0x22dc1be82290dea 0xc8c63081650dd6 0x17b437181a3032a 0x1904608868116de) (w 0xc9402786e909ee 0x61c41c8c310db6 0x27dc378404f8876 0x29a4379826516ee)) (q (w 0x1bd41e48b2a8453 0x19c427885050452 0xdcc5b785970bda 0x1bcc3f58c610432) (w 0x13c3768a690646 0x20e461883250dc6 0xcf419f87f08453 0x1ba41e68a7f0816)))) (q (q (q (w 0x1a6c3208acd015e 0x4bc60884f70d02 0x2ae4462437d9862 0xdf40c243ab850e) (w 0x1bb40c38c31025e 0xc9437588b7009e 0x8a441c8c310db6 0xdf658a81848453)) (q (w 0x8a41be846d0571 0x1b6c02786ed025e 0x8a60c388391862 0x1dc215cc68302b5) (w 0x56a1bec6f50172 0xf5c22244498aae 0xbce40682f289fb 0xf3424b85410891))) (q (q (w 0x155e22f85f68a83 0x25da2fbc85502b5 0x2b540ad463d80fa 0x20c40c58b728d07) (w 0x2e4114418b8f0a 0x1b7e0d180108db7 0x1cca370c87902b5 0xf8c0ad42d185a2)) (q (w 0xa7e29d829e87c7 0x56a14ac29502b5 0x154c0ad45678ace 0x15562aa815a8aa7) (w 0x56a250c4a102b5 0x14ec25346eb9082 0x153e2a7815a894f 0xa722a5c54b02b5))))) (q (q (q (q (w 0x14ec1f7429d8a76 0x158e2b1815a87df 0xfc21f6c53b07d9 0xfa40ad43f18a76) (w 0xf9e1f3815a87d3 0x56a14cc29902b5 0x243c0ad4297852e 0x129629d84a48ddb)) (q (w 0x56a2b5c53b0ad5 0x14ec4d546ef92ee 0x1be629d89ac8de7 0x27d23c3c7e302b5) (w 0x14ec4f547e38a76 0x2106538815a8fe3 0x56a42ac53b1321 0x208c0ad48799406))) (q (q (w 0x1b06360815a9047 0x56a43fcaab02b5 0x21dc0ad48b79552 0x2416584815a90ef) (w 0x2bfa487cb0702b5 0x2b6c0ad49618a76 0x264629d8ac092ef 0x56a329c65302b5)) (q (w 0x2d0c0ad49ab9682 0x27ae59f815a935b 0x56a4f2c9e502b5 0x176c0ad49f59712) (w 0xdae1b5815a8bb7 0x56a4b7c96f02b5 0x2e7c0ad4a0396d6 0x17762ee815a941b)))) (q (q (q (w 0x56a434c53b10d1 0x13a40ad493d927a 0x1d0e3a1815a89d3 0xd4a4ccc53b1331) (w 0x14ec64243538a76 0x1f603e815a9467 0x56a343c68702b5 0x2fb40ad4a35983a)) (q (w 0x1d3e3a7815a94e3 0x25ea3ffc7ff02b5 0x2ee40ad497b8a76 0x1a7e34f815a9553) (w 0x56a2a8c55102b5 0x2b140ad48819102 0xc0e181815a9557 0x56a3f0c53b0fc1))) (q (q (w 0x271c0ad45658aca 0x2a4629d8a90938f 0x56a125c24b02b5 0x234c0ad4225844a) (w 0x29f653e815a91a7 0x56a344c68902b5 0x2c9c0ad4ab9965a 0x275e4eb815a9583)) (q (w 0x56a1cec39d02b5 0x6640ad4ac3977e 0x287650e815a8333 0x56a29dc53b0f5d) (w 0xacc0ad47af976e 0x24a6494815a8567 0x56a2c0c58102b5 0x18f40ad4a7794ee))))))) (q (q (q (q (q (q (w 0x56e5fc815a8c7b 0x2e92418c8310f09 0x126457c4ac5886e 0x165c24c8b5e95a7) (w 0x2b6e21187c295ab 0x2b9e3b787670ec9 0x2bfe3c1825d0f01 0x1cac39688850bbd)) (q (w 0x2db41548468960f 0x2c265b785b10502 0x24e049815102e1 0x1d820a8c4cd1481) (w 0x2c5e3c187811832 0x13a593c45f1669 0x20bc3bc404f8342 0xe8c3b84b2d8f0a))) (q (q (w 0x2d061438b4c967f 0x2d0e2aa85590921 0x1c725afc41f164d 0x1c045af818d0646) (w 0x2dae2328b34831b 0x23aa5c4c41f1669 0x66c3ba88eb883e 0x636380818d0862)) (q (w 0x1c040cd86690ec1 0x2dfa0c6c18d171b 0x117c4754b9f8336 0x2b7447e48eb8eea) (w 0x1fc41b989ff0c26 0x165c33884a70ede 0x1f8a47ec18d12ba 0x23ac4f088fd031a)))) (q (q (q (w 0x107c0b383b70ee2 0x117c38084650ed2 0x147c5ab859091d7 0x2b741b984ed0a0a) (w 0x129c3b789ff0fe2 0x1dd228fc5970ce2 0x1d944ae851f107a 0x107c0b388eb140a)) (q (w 0x11943b4845f031a 0x1c040cd89570e02 0x1c040cd8b34831b 0x49a0c6c18d083e) (w 0x18fc249451f80ca 0x267247ec8c311d7 0x29642cc8121007e 0x23f405e80c3166a))) (q (q (w 0x27024abc4f70c8e 0x2dfc311830b0ea6 0x12442adc55b0aba 0x28160d086e28ea7) (w 0x299446688370e6d 0x299601a80d70866 0x233439880a70e6d 0x2c342c3820096af)) (q (w 0xd9c31c87750afa 0x212c0298079076e 0xd422f8a8316ae 0x1cc2100ca650082) (w 0x8045c180d302ba 0x55e0ab8b8282bb 0x61403c80531095 0xd940ab8a830403))))) (q (q (q (q (w 0xf840abc03502ba 0x66c38081a30d86 0x10220aec187140a 0x173c320876d134e) (w 0x160c020887309ee 0x35c081820703f6 0x61413a8b51015e 0xf1c3b283cb17b6)) (q (w 0x205c5a8810e8207 0x40c096884b06ca 0x80c08341038796 0xc7418f884b153e) (w 0x1dc081817512aa 0x5641b28b0e8207 0x14c42581851506 0x80c2bd41038206))) (q (q (w 0x212c58781070b1e 0x14c541815902be 0x40c03f80790402 0x2f6c5f28a9e8207) (w 0x40c01680331506 0x5760ae818707c2 0x28140ae819b0e01 0x5740d186c282bb)) (q (w 0x57e5b8832a82bb 0x1dc03c83cb16a1 0x25dc121858883f7 0x81e28a82018496) (w 0x9d64d589ad0a61 0x2cea1f0c4231669 0x1b645c087890646 0x9bc2e383e10e2e)))) (q (q (q (w 0x224c236845f04b2 0x9d428a82bf0082 0x171c63942758a2a 0x164455683cb1396) (w 0x2dbc30b851504ea 0x184a100c5150402 0x145422f8bad076e 0xf861e58a2084eb)) (q (w 0x138c1f085c704e9 0x2dfa13ac46d0a2a 0xc1c4e5847b0b8e 0x9d613a85150b22) (w 0xcaa1f0cb9f0e05 0x16c42ff86170756 0x9d44b0830716de 0xc6418383e10402))) (q (q (w 0x80413a8961063e 0x9d60cd87168403 0x124c3fe84230ae9 0x14542c685590082) (w 0x2de21d5cb67057e 0x9221d5c3ab04de 0x9262e383cb0486 0xeae0c383ab063e)) (q (w 0x92618f81870491 0x1f41f0c3c51655 0x92428a89610b22 0x1c0a124c2010756) (w 0x250445143ab8336 0x1c34382870f024a 0x104385819b0dfa 0xafc125863d08be)))))) (q (q (q (q (q (w 0x15ee60185970c5e 0x1fec49c869d137d 0xeac2bd84a5050e 0x171c2728b6f0b62) (w 0x2bbc18382010a2a 0x92418c8243063e 0xf5c4d080408487 0x16342ac8469079a)) (q (w 0x8a43628287086e 0x25dc15f81a30342 0x28e42f783230a2a 0x924100824308f6) (w 0x1e245bb87d48487 0x1c1c33487788493 0x145411188928633 0x97c26b42438486))) (q (q (w 0x107c05788fc89af 0x29743a28c6b0ebe 0xd40c38b9914ee 0xa542aa4515863a) (w 0x161435283cd07ae 0x291422f85150a1e 0xd453c875f08da 0xa5661881870bde)) (q (w 0x11b4005850f0859 0x218c5cc800e8a2b 0x1454272853104de 0x17bc1e5818717e2) (w 0xa5614a8c31014e 0x20613780570101 0xa5404088d9001d 0x17bc61883cb006a)))) (q (q (q (w 0x2f4a137c979030e 0x3cc162834f03ba 0xdc45b780270bfe 0xa565cc80af0a5a) (w 0x187c34a855f0ae9 0x1a6c1dc83d7079e 0x304431c8a61123a 0x1ca457482a11246)) (q (w 0x107c2f787270e42 0x30c4219875f13c2 0x2694236845f112a 0xf2c61880350102) (w 0x6540c389790bde 0x1d1414a815c8103 0x1fc57488a9056a 0x30c41e580350102))) (q (q (w 0x65413781870bde 0x2764395408192f2 0x201a137c1d303ba 0x1446d42958846) (w 0xf3e1af88ec86e3 0x57228ac5ff16dd 0xdb4209452d864a 0x8a21b6c079154e)) (q (w 0x76c163457b8342 0x184e0cd870e8b13 0x243a08cc119168d 0x25a440584970ab2) (w 0x1e1c3a7833d0eda 0x1a9450e84e68d4b 0x197c1f189df0ee2 0x5fc32887fd0c9e))))) (q (q (q (q (w 0x139e3ba815d08be 0x208c15c809b13d5 0x10c407487748ca3 0x243c2ac815d083e) (w 0xf8c22b845f0946 0x1b0c1f9807a8cbf 0x1ee1dd83bd0ee2 0x57403d862d088d)) (q (w 0xcf41b18765008e 0x24143c388410e6e 0x117c1b989ad0cbe 0x1b041f184570dda) (w 0x128c32882b90532 0xae4181890e80f7 0x25fc03d43038ca2 0x10c4482874f0e6e))) (q (q (w 0x194415c829907c6 0x19643ac892e877b 0x1c74482841f02fe 0x5740a38143116e) (w 0x50e22f865107c6 0x107c26284e700f5 0x26ac4828913004e 0xef61f183bd13d6)) (q (w 0x1cdc4bf837100f5 0xae414c83e3077a 0x44c0a1407b8ca2 0x107203dc30300f6) (w 0x1c720a1c3e306a2 0x2bc0ae80e70ba2 0xf8c22b81130286 0x10741af89288287)))) (q (q (q (w 0x12c0a187370132 0x50e1f18a3508ae 0x10c422f815d13d9 0x2252181c1430866) (w 0x5fc32c86170d76 0x50c22f841f02ba 0x1c72181c9230606 0x2abc0a083b708ee)) (q (w 0x241c5d981130e6e 0xf8c0ae89890946 0x24140a1845f00f6 0xef61818929015e) (w 0x172432788510b3d 0x1d8438e8701091a 0x1cdc4bf814113ae 0x50c22f815d0132))) (q (q (w 0x1d9449480af120a 0xc0c1de813f04ce 0xef4547413f87c6 0x1ec0df80e10e3a) (w 0x24a409f86ed0716 0x1ea09fc303120a 0x4fc181878711c2 0x158c4f0885880f7)) (q (w 0xedc4e98446827f 0x262a0a1c45f0a6a 0x1922133c41f02ba 0x1db456f89ef07a2) (w 0x129c40e87630ed6 0x107c1dd877113c2 0x10dc1cd818d02a6 0x27fa181c4310082))))))))) (q (q (q (q (q (q (q (q (w 0x20cc23c43bd894e 0x11de4ae876907e7 0x10c40208267077a 0x124c31f83030eca) (w 0x57420f8b350c8a 0x1041338476891b 0x18fc18187650862 0x107c59a86450926)) (q (w 0xfec336426782ba 0xf5c286430387a2 0x2b7418186490c3e 0x54c3b1876b04ce) (w 0x191459a839b031a 0x124c348841f02ba 0x123421880410ada 0xf461eb864284cf))) (q (q (w 0x1cd43b587531025 0x1d843ba84630ec6 0x107c59a82670646 0x201223bc76902ba) (w 0x12440fc82330ab6 0x1b8c19889a91026 0x1c744ab80410866 0x118c306877508ee)) (q (w 0x1da459a8c1104ce 0x1d8c39a876b083e 0x11de0c6815302ba 0x1d8c3b588ab0c91) (w 0x124c3fe818d02a6 0x107c59a86450736 0x11dc21d877502ba 0x1a44249418d84ce)))) (q (q (q (w 0x11de43a816684cf 0xdf2246c87b1709 0x131624786db1746 0x13da1d3c3a70c89) (w 0x21844f343d987b2 0x117c2ca44e7865a 0x156e183815e8a1b 0x2eb22cac1d30d5d)) (q (w 0x3ac1a9459f9476 0x3540148b5a81d7 0xfb42ed43538c42 0x18fc203841f013a) (w 0x12439982dd0926 0x36439283cd015e 0x18b647584068bb7 0x2bc2ed894906a6))) (q (q (w 0x176e392809d079a 0x1c9439984230c59 0x132c31d84068c5b 0xd4c0148a570e66) (w 0xf34057894901de 0xd4e2ed8725013a 0x124c1da863f144d 0xf34057874b070e)) (q (w 0x3561a980d50e4a 0x1cbc06e8c311745 0x172a06ac0d51496 0x1b3436288110246) (w 0xdcc00883870642 0xed42f783cd00ba 0x27406a840f125a 0x2e8c3c24353815e))))) (q (q (q (q (w 0xd4e4e483528b97 0xdc249863f156d 0x2bc07780290642 0x3be1a9809d079a) (w 0x36402e89c90021 0x35606a809d01de 0x12e023804b02d9 0x20ec04e835307d5)) (q (w 0x6ac42440d581aa 0xf64190803681df 0x104419e80af079a 0x17bc57e40d581aa) (w 0x3cc2cd83c7078a 0x101a079c0d5013a 0x10444e4416d88ee 0x174008435381e6))) (q (q (w 0x36c1da83890c42 0xd4c0798411013a 0x2ccc4358b368023 0x222edc6850326) (w 0x9dc173820d1592 0x18ee17d85db13ca 0xb9c1068a290b19 0x176c2a584f504ee)) (q (w 0xd4c05788810c76 0xed401286790042 0x1ab42088367078a 0x27406a801101da) (w 0x104437980f3081e 0x112a008c0f3081e 0x22fc00840218c8e 0x3ca008c0f30822)))) (q (q (q (w 0xd5c5b740259042 0x9de3f68931041b 0xe1c53f8a8b015e 0x35400884a7004a) (w 0x10444e480f307c6 0x156437f42e781e6 0x1cac4428ab30cda 0x29fc54582e70c42)) (q (w 0x129c012844d070e 0x3cc04e83cd07c6 0x104454340258022 0x2dbc2ff88b885cf) (w 0xd4e06a871d0e56 0x74c2c6ca7b16dd 0x35438e80af1276 0x3cc1a984110766))) (q (q (w 0x61c025897886a7 0x124c1438af48097 0x196c312873b0932 0x18ee60889008bb7) (w 0x1bca32fc1830589 0x3cc0128411081e 0x24c402e865e8cf3 0x11c18d81728cbf)) (q (w 0x2dbc2ff865f1222 0x2bc09a80ef026a 0x1407680f306a6 0x7aa0b9c09d01aa) (w 0x24ec1b4811103fa 0x9dc0d683b3000a 0x103c05781731392 0x3b4079841106a6)))))) (q (q (q (q (q (w 0x5ce04e80d5000a 0xecc0f58367098d 0x2b44e481cd04ee 0xc1c59240ad800a) (w 0x15402c83b4835b 0x4d452581ad02e2 0x1541e38bf280ab 0x5cc07e80ff015a)) (q (w 0x3cc1a98411015e 0x27406a800501da 0x1342a7830480ab 0xc6c13b891106e2) (w 0x1542378c69026a 0x19e41a98025015e 0x35400280ed01e6 0x16bc4084055813a))) (q (q (w 0x1541d983c709ee 0x10441a98025015e 0xf1c2f7405581e6 0x2f8202ac05500b3) (w 0xeca023c835008e 0x156079841100aa 0xb9a023c3c7008d 0x3cc02a80250022)) (q (w 0x965d1872e8023 0x5b202ac8890bb5 0xedc1e4883902c2 0xc9400840ad879a) (w 0x101c1db847681ab 0x10407882610b36 0x35404e83cd015e 0x3b420888ee81db)))) (q (q (q (w 0xe84207823c81db 0x1a9c05640ed81da 0x3b402080f10b36 0x2b606a809d015e) (w 0x2bf2076cba30ee1 0x2bf2079c0ad02ca 0x3c401383b3078e 0x35407980ad013a)) (q (w 0x7140e48aa8815b 0xe141c483f1038e 0x2b406b80d3013a 0x35c1f540f18022) (w 0x3ce04e8011015a 0x1cdc19180550aa5 0xfb42b14055837e 0xf64622833d00aa))) (q (q (w 0x71430781c90d72 0x3cc1c38453038e 0x35c069804101e2 0x2741e680af015a) (w 0x10202ac0d50022 0x2bc19e84110816 0x2bc1ec40ad879a 0x1044020833d079a)) (q (w 0x1541da80d501e3 0x1541e386de80ab 0x190405640f3813a 0x35407883b2815b) (w 0xcf41ec40f181e6 0x13dc320847281e7 0x39c06980410452 0x57400883cd01e2))))) (q (q (q (q (w 0x15206ac0d500aa 0x35c3a540558af6 0xeca008c01100aa 0x235c008405581e6) (w 0xfbc03e401181aa 0x3c605c82c481ab 0x9ec20383cd0bed 0x2e427b848f0c82)) (q (w 0xe6c1fa80f881e7 0x132c263872a81fb 0x204c0e9833d096e 0x17fc36e80f1084e) (w 0x2d6c27b864116de 0x20520b0c56d0e4a 0x1b2a0b6c78d018a 0x5ce19c83350432))) (q (q (w 0x445b141ad8eee 0xc8c39041c79312 0x1e2c0d6806f04ef 0xf2402e86c685cf) (w 0x71a1a9c7210a62 0x13641a943698862 0x2e1433788a50a0a 0x5b21b8c4eb05ce)) (q (w 0x132c409841f038e 0x1c841b8879b06a6 0x229428284f70c82 0x13ac1738b850cde) (w 0x10cc0e342e78646 0xb9e17381ac86a7 0xdc619882591739 0xe2619b833911b9)))) (q (q (q (w 0x2e1a1f8c06f0f15 0xe221fac337066a 0x3141ec426784ce 0x71a1c4c3370666) (w 0x1e541c4878d13c2 0x9dc1c4c3f105ce 0x12841218aec884f 0x143c1738795084e)) (q (w 0xb9e13382e70f2a 0x1c8417383230eed 0x99c3bb42e78712 0x77433184be84cf) (w 0x109e19983390713 0xccc17383890f25 0x10dc17142e78672 0xce4199860685c7))) (q (q (w 0xb140bd82768713 0x16ac5d1825502f7 0xce419a84930d96 0x217213bc2e70f2e) (w 0x117c222878f08da 0x2e8c2ac86470b1e 0xce419a866d09ee 0x156c1738797066e)) (q (w 0x114e173879704ca 0x185c2ff817b1055 0xccc0ee89690cca 0xce617387970672) (w 0xaa429288030ae5 0x75455585a10996 0x1e5c39e879103a6 0x2d74555446f85ce))))))) (q (q (q (q (q (q (w 0xedc03a84cb0d8e 0x17ec44b85270a4a 0x1e5c13282bf02f6 0x14140c384a105ce) (w 0x11bc19c87930dc2 0x1b8410f85050bc2 0xbac000820f045e 0x1e4c173879704ca)) (q (w 0x302a000c7950672 0x2aac4fd86e703fa 0x15d4265841f01ee 0x9ec2a985590ae6) (w 0xafc16282c1015e 0x16ac3fe81870942 0x14a4245857680eb 0x1d40e98aab0996))) (q (q (w 0x17a42f387fd0d02 0x276207bc2e70f2e 0x3dc12b817b83a6 0xb9c3cb82650002) (w 0x1e6c19c87930942 0x5ec03a40018f2a 0x994000832b0c22 0x1e4c25082e70f2e)) (q (w 0x2e8c3ca879b0672 0x617387970ada 0xafc0008a0d0f35 0x109c3c940018f2a) (w 0x9dc229800100eb 0xccc52485968003 0x3de1738797066a 0x1e4a0bdc00104cd)))) (q (q (q (w 0x124c3308389141a 0x6b43ca817b057e 0xccc3e542578002 0x28dc24a4267866e) (w 0x99c3c680750942 0x23ac3ca82570f36 0x415f81ad02f6 0x28b212bc0f70f16)) (q (w 0x1e540b680750942 0x1c840d6817b11d6 0x407b878b04ae 0x12341fa4001857e) (w 0x5cc190877680eb 0x3de3ca80010ec6 0x5b600083210ec5 0x5ce00083250ec5))) (q (q (w 0x1c820bdc4310565 0x43b1832500ea 0xf245d187968003 0x65402e8a2f0d8e) (w 0x43c781730e42 0x5cc39083f10eee 0x5ea000c0f702da 0xf2c29a407580fa)) (q (w 0xcf41e6841881ef 0x13520b6c4b90a92 0x15dc2ba81738aba 0x95e1dc8446835b) (w 0x2cd2133c3c90d59 0x21940824277885e 0xcce2ff8b4485cf 0x1dc2173c12305cd))))) (q (q (q (q (w 0x270219acba3098a 0x167a19bc6d50346 0x119419cc0010652 0xe26134826b0622) (w 0x4231846112cd 0x38e07183fc87e3 0x14aa1fac007092a 0x8d611a826504be)) (q (w 0x2f6412d82a30b51 0x9045e5848f16fe 0x1a621fec0010342 0x6741744197832e) (w 0x106650e89b4833b 0x16620ccc0050331 0x109e000806d00ce 0x224229c2a3152e))) (q (q (w 0x251c16282c11382 0x2e8c3e487550ee2 0x2dfc24985ab0fd2 0x11ce191883088df) (w 0x2a341268c570fb1 0x4bc09587c10c96 0xec23981a7030a 0x5c2cc8039007e)) (q (w 0x2245c2887b15fa 0x2a5c4a382c5015e 0x124c2d5864d0546 0x1dc44e087c916fe) (w 0x11ce00087550fbe 0x2a7423985bd0049 0x193416280890546 0x124c5bf89c10b56)))) (q (q (q (w 0x1dc43aa87c9128e 0xa8c2d044738002 0x18c16282c116ea 0x16ac12d825f04a6) (w 0x1f242498b7f1382 0x11de00087710eaa 0x122e02080af1119 0x16a2246c1a714d9)) (q (w 0x12de0008bcb17b2 0x2dbc4e082530665 0x47400d89948667 0xf5c2e883d90076) (w 0x89c46444c58002 0x149658f87aa844f 0x2cd40328b7514b1 0x452c452b8002))) (q (q (w 0xd0600083408a63 0x14d616188710209 0x30922a7c3c712e9 0xc8c397455b8646) (w 0x5140a3864a8b37 0x176e4188b7e8b3f 0x1e140c582510e35 0x514089818b9062)) (q (w 0x1a0a09ec133027a 0x3142e840998132 0x3a22f3c7b50bc3 0x17dc22f87df0fea) (w 0x1bd42aa855917ae 0x27ac07080d10136 0x3a61f4813d08ae 0x30a436584970aa1)))))) (q (q (q (q (q (w 0x17c22f4c9070fae 0x17a43d383b9084e 0x20c5d68b350842 0x11741b987c90eaa) (w 0x3a43da845708be 0x108600083e9027a 0x158c2aa860f0309 0x4f41f4800b000e)) (q (w 0x10845ca8421030e 0x139c56688308843 0x4f422b845f0fbe 0x108407487b507d2) (w 0xfa409e8acd0596 0x3a4483855a81d3 0x2e42210c13d07d2 0x108456b84a313ee))) (q (q (w 0x3a437583e90892 0xc8c09e80070016 0x6542cd40e981d2 0xe9e1d382908843) (w 0x1aa2273c60f125d 0x241c3eb87d11852 0x2e5441484468bd3 0x315a223c45f10be)) (q (w 0x190420485fb93fe 0x1ed43b8872f018a 0x10260748385094e 0x2394204833d088d) (w 0xf342fd84808813 0x3a41c284a70812 0x1ed43b8872f0c82 0x1faa204c3230fd6)))) (q (q (q (w 0x24240c0444d889a 0x165c2f589f713b2 0xc8407484a71852 0x17a20c0c13d120e) (w 0xc840c080e9027a 0x60609e845d06e6 0x27fc1d987150fbd 0x4f422b845f0696)) (q (w 0x13c21fac3f50f6a 0x11642ac83730b26 0xfd41e6844d08d2 0x1a742cb83070ce2) (w 0x4f43eb84a71852 0xfd60748785050e 0xfd4551844d120d 0xc8c5c843f5827a))) (q (q (w 0xf340628054889b 0x1ed41e383230e5e 0x1134190877107ca 0x433586ae80ab) (w 0x120612989c0889b 0xc943978195089a 0x30a43e487550106 0x1e141e687d71612)) (q (w 0x15222f4c0e900aa 0x1dc414383f503ee 0x1f5c5c2868f0bd2 0x3a402a8785079a) (w 0x6060c0805594d2 0x20c409e80551599 0x6043b882870d3a 0x15448387d701d2))))) (q (q (q (q (w 0x24ba0c0c785027a 0xc8c22341f781a2 0x1f444a3825d067a 0xc8447287d70812) (w 0x15448384f70302 0x1cba1fac0e9027a 0x183418383231692 0xcf420a86f51822)) (q (w 0x12543e8894704ba 0x3a425380070642 0x4f40c089070fae 0xc12204c3f500aa) (w 0x1b2c107840909ce 0xfd424a87d10932 0x604190845d06e6 0x15448387d7094e))) (q (q (w 0x3a409e800b000e 0x2ec20c0c55b00ab 0x61202ac72f00aa 0x11b40b743f5830e) (w 0x176c18380a7034a 0x4f402a818116fe 0x4f402a80cd07ea 0x1561928054827b)) (q (w 0x2bc1be884d0f69 0x1e1409e8055167e 0x2c92074c0e90302 0x6a40c2413d8336) (w 0x1c4c418813d0303 0x3345c78323019a 0x4ac16585da827b 0x4ee003813d0276)))) (q (q (q (w 0x1c4a09ec0e10831 0x6740cb86d5091a 0x4ec37a8c110c1a 0xafc4a382c4833b) (w 0x1bd40cb87128353 0x65e608860d0276 0x2cfc22484a10859 0x1dc45b785ff0352)) (q (w 0x2bc06f809d0136 0x276074800b033a 0x1d543da837d07f9 0x1e9c07487c10f92) (w 0x1bd41928771013a 0x61c57e409d8276 0x2740708185091a 0x2a6c25b409d8256))) (q (q (w 0x23c404e819681bf 0x3c60ee80f0813b 0x4ae1bd823115f1 0x1e1438d825116e5) (w 0x27439781950642 0x1cbc4e38bb08277 0xb741b54197813a 0x42c0d58b90833b)) (q (w 0x1cbc03787a71246 0x42e05380cf013a 0x15c049845f0d61 0x1f040058b910356) (w 0x274397819501d2 0x4ec18383210f0a 0x24e3da810b054e 0x1c04981970705)))))))) (q (q (q (q (q (q (q (w 0xc844184093833a 0x316a049c13b0126 0xfc448c410b87ce 0x17343fe87c90fbe) (w 0x63c2e4864f02fe 0xdaa09dc1950f6a 0x4ec12588771626 0x117c19087851536)) (q (w 0x1724306864f02fe 0x42c3da8c4f031e 0xa5c0ca80930dea 0x27439780e90f82) (w 0x1dc40ca85e68127 0x42e04e872f0126 0x15d40bf82a507e1 0x17342e487fd0c9e))) (q (q (w 0x65424f86550277 0x315c3ef87710f92 0x41409d8534831f 0x19402d83c28277) (w 0x2bc219841680b7 0x4ec05a86f507ce 0x1f2407487c10fbe 0x24c3b8809d0e5e)) (q (w 0x27439781950216 0x65e06884168277 0xf9c09d841f0fea 0x26c2fb413b8216) (w 0x42c1f3841f082e 0xc1c147409b8276 0x193c0bf845f13ea 0x64405a81050b92)))) (q (q (q (w 0x1bd421a81968353 0xf9c09d809b0352 0x1cbc04987710216 0xf9c0524093813a) (w 0x296000888a8137 0x1692001c0010005 0x42d3410b8002 0x65e00085228277)) (q (w 0x187a118c0010c91 0x42f842a78002 0xf0e00086228707 0x166219dc0010675) (w 0x42ce43e78002 0x102600085b287e3 0x77a20ac0011529 0x40e041df8002))) (q (q (w 0x105e00085bc8383 0x2032223c00116e9 0x45b244498002 0x12de000850a892b) (w 0xf72233c00108cd 0x460443dd8002 0x4a6000812889cf 0x1b5a10ac0010429)) (q (w 0x4042450b8002 0x137600084dc810b 0x812092c0010249 0x440c42058002) (w 0xa0e00082828a47 0x10aa179c00105e5 0x44ab442b8002 0x600080fc8b33))))) (q (q (q (q (w 0xc6c41689d302fd 0x2c9c4fa40fd860e 0x163207ec43b01fa 0x41221dc771128e) (w 0x20942e280850076 0x1bd40bf86590c2e 0x115c05780db08be 0xf8c3aa87c913d6)) (q (w 0x16760ca8905083e 0x193c07c815502fd 0x6242e685c90b82 0x3e60ca80b5051e) (w 0x1bd406d89171849 0x44c09c871301f2 0x241420f81770b3a 0x166c1f183210ee2))) (q (q (w 0x11741c3855a81f3 0xf8c07c859f0c96 0xd242ad40e981d2 0x223423940f98836) (w 0x107c07e855b0642 0x108407487c101f2 0x3a4057843a81d3 0x15e43ef40f98642)) (q (w 0x74c2ac8a890922 0x16ac13d82c50aaa 0x71c20f8493091e 0x1dc40748011015e) (w 0x3a62ad80f90642 0xfaa07cc177022d 0xf141d840d581aa 0x5c05e813a81fb)))) (q (q (q (w 0x55614482c6822f 0x29020c4c3e308ad 0xe6c04743878cc6 0x108629f8574811f) (w 0x29520c5c9270315 0x223401b437f86fe 0x54090800088bb 0x3ec082817f02ce)) (q (w 0x6442e185af10be 0x18d402d4001816a 0x118c298833b07ce 0x2ad4440401588c2) (w 0x2d61f385a080b7 0x194a07dc34b0045 0x33424641058942 0x11ce0ca871e8323))) (q (q (w 0xc7e02b831f02e9 0x259229fc28315a9 0x26e43b8455b890e 0x166e48188ba8af3) (w 0x2fa213bc7d904ed 0x273447b459d84e2 0x169603583e68b3f 0xe0a2d3c3e70a61)) (q (w 0x194223852b0852 0x84410b84488a57 0x2dbc2d882f50e36 0x16ce20b81c285eb) (w 0xc7e053831f001d 0xa6a1f7c3ef0839 0x1b42164c2c917c6 0x20dc2bd45bd8346)))))) (q (q (q (q (q (w 0xf940998a148b83 0x4dc34643e592f2 0x25e42e083e518ce 0xa1c13787b68b8b) (w 0x2bc06e815d00de 0xd403b8203021e 0x2f6c2538433001a 0xe2c0c480a914c2)) (q (w 0x14c02588d7026e 0x61c1f28c6708da 0x17bc4bc8c310b82 0x2132025c5c508e6) (w 0x26f42bd426f81c2 0x27a1c5c04b030e 0x9bc1c58141025e 0x24ba025c5c10096))) (q (q (w 0x53c050857b01ae 0x35c0c381850096 0xf1c1d8409f8af6 0x10c4238be08283) (w 0x35c2e3809f030a 0x29aa021c1870af6 0x15ea04fcb6f050e 0x12c519414f81ae)) (q (w 0x43c34482e484df 0x7240e2843306c6 0x6fc027826f1376 0x17040c3848d0e92) (w 0x53c5e083250096 0xd453c404f8086 0x13c03e857b04de 0x12c0c38165029e)))) (q (q (q (w 0x29b436f404f8086 0x35c2e08187119a 0x10e021804f1072 0x30c2027c4350565) (w 0x17ba0a7c0430866 0xc1c264426f8796 0x52e608860d0296 0x7d418581db0891)) (q (w 0x9641e9832b0956 0x52c07f80770072 0x11cc6188187172a 0x18342f7897900a6) (w 0x2bc162848f1822 0xedc5b785ff02ba 0x319c1378c311366 0x104c06a841b0b82))) (q (q (w 0x12c1ae8043029e 0x12c068841a8097 0x10c618835d029e 0x12c02180588097) (w 0x34421987308097 0x10c2f78059814e 0x2f820a5c04312f2 0x319c029804b030e)) (q (w 0x17bc4bc85c10296 0x10e0218c310086 0x319c01a89ad17e5 0x17040c383e303ee) (w 0x12e2f789791862 0x153c029807d02e1 0x52e0218187026a 0x1bac09880a70135))))) (q (q (q (q (w 0x30c402185c118ce 0xc6c0a5409b92f2 0x26c4bc85ef0096 0xea4021414b8086) (w 0x17bc4bc809b00a6 0x2a4189816a829f 0x1f418d8a5a8153 0x340198079078e)) (q (w 0x14c054804b0442 0x25e404d81350bde 0x7de0c380431862 0xcc03c83c70719) (w 0x1f41a4804684df 0x9bc006831702e2 0x52c05481f7029e 0x12c04d813500a6))) (q (q (w 0x25e46188043030e 0xa74182404b8bde 0x4d4110809b8642 0x15c18b879918ce) (w 0x10c2e08187039e 0x12c2f789791862 0x10c054809a8297 0x37450b409b830e)) (q (w 0x12c18d809a829f 0x30c44bc81350016 0x2c2c37c409b8086 0x57435781dd17a6) (w 0x10c0c38365029e 0x12c2f789791862 0x13444d807904b2 0x34019809b041e)))) (q (q (q (w 0x10c0c381350152 0x52c2f789791862 0x297410186f6801b 0x29c054800f0066) (w 0x34633813101a2 0x30c402185c1030e 0x360a585ef12f2 0x34029805918cd)) (q (w 0x170461889790bde 0x1942006c0430646 0x2c541fe88830746 0x183406f400f815e) (w 0x8643b340439822 0x232432d8309046a 0x34132864b16fe 0x1d040d781bb037e))) (q (q (w 0x4bc3a487091382 0x3c0c2800d0226 0x1cec39b81a70e82 0xc940d7860b037e) (w 0x2aa007c32302ca 0xc1c5128175005a 0x34198832d04b2 0x245b88057034e)) (q (w 0x1fc1e5846e8097 0xbc25889c104b2 0x231403e8a7d0096 0x6140978325001a) (w 0x14540ee81a701ce 0xbe00780e7151a 0x84402188370dc5 0x1d943b587350e36))))))) (q (q (q (q (w 0x55c081404b801a 0xc2c02186e3005a 0x1d9439a876b0096 0xc94006802f0ed2) (w 0x6140978113151a 0xbe00781a701ce 0x2d54183839d0fd1 0x22021c00d06f6)) (q (w 0xedc3eb8ac70b3a 0x1e94322882f14fa 0x44c006844b0086 0x277420f84f70c8e) (w 0x6140978a8d00fa 0xd6c20e83cd034e 0xc1c1ce404381ce 0x1efc3228b551792))) (q (q (w 0xd6c20f83ef0086 0x44c546800d13ba 0x69c0738185025e 0x2d5403e88f48087) (w 0x1f3c5a082190ece 0x4bc02187a30f7a 0x2a340d381850226 0x143c237404b81ce)) (q (w 0x7c417a83070b22 0x1f453e8a110012 0x239a004c013001a 0x24252804d871e) (w 0xfbc20c40098f8a 0xc94025800906b6 0x614089812f005e 0x3c0738a8d034e)))) (q (q (w 0x63420c40098646 0x243b689dd0086 0x3c073802f064a 0x13dc1bd80208013) (w 0x10740cc83cd0f06 0x1df4073835b07de 0x1e1427c88948043 0x106c20f882f14fa)) (q (w 0x1de403e8351001a 0x39c0c2812f151a 0x13457f402f834e 0xbc1f784a5067a) (w 0x1de4010878103ba 0x44c09780090ec2 0x3c0738a8d030a 0x261918325034e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1062182780210050410014014955545),(1,1805962143481282566),(4,7932816110357320966282),(6,1761313),(8,14161666199),(10,2271877491727727141808879014395910),(17,8892371093803142529206),(18,131951998795806),(20,136903090692231),(27,14362820694),(32,14362787926),(34,1040418382992457758),(35,7637843847213172793483),(36,126456119214201),(39,1121517267923968114),(42,1080984319374286960),(45,1121515068900687986),(47,1548320),(58,1121516168412774514),(61,986406528108871734),(62,995415378846400626),(64,132505983500321),(66,435608955238972847603523157626364794945546),(71,247616118444906421607249035270),(72,916177787583101432530488442964),(73,1080944732324888602),(74,12013764757),(76,118207903064178),(78,131952066846832),(79,63225878470694),(82,32342455257716895141478406),(86,1932160251974828183),(90,247603725516224686323537100806),(91,50033617788953),(106,995415378577965202),(113,8523382168583600005267),(114,1117019163707261062),(116,1080982120619196528),(117,8043748803868984664179),(118,131953609588768),(119,66496713050082214595928203),(120,1396172515172605977),(121,9186992007449227485209),(123,132506990280849),(124,981886983817388059),(125,8892371093803142602934),(126,16174932170),(130,71032915243979706371031154),(133,1823976541990764550),(134,7969822186296669536391),(139,15089828484155772690442),(140,508966138500579360),(146,2028468768838668051405549867384865),(147,284756435391235138334423597062),(148,143611321533501596293037899782),(149,901329760518984575620118863948),(157,1841990940500246534),(158,8671010164365583343730),(159,136905372819570),(160,13893189777),(161,8892393614547909836832),(164,9187564043223227007144),(166,132505043869767),(168,108203325485551235583762470),(170,11437499269896189689875),(173,1121515066619011186),(174,12214255649),(175,491568),(176,7895918115859816964126),(177,1540279456911474758),(179,193519952724000),(180,8634058098081557733406),(182,61484056442545548688442607980019204146),(185,2454461274771794757809082768654370),(189,136903963369586),(191,193520221224992),(192,716157013416132753),(193,1035927979517337616),(196,990912328974418034),(197,1080966175754780784),(198,119309226369078),(199,41210936177530615606217091490934677530),(200,716158662683549841),(201,86871620321313),(203,7464226349789387355821758114070608),(204,1058472920454586482),(206,136901479833714),(207,48383813427217),(212,75259838525006477762183193),(214,7626485627223284985439335576076322),(215,80273610948643),(220,91819019944070),(222,98416089710726),(224,282282671486147433461031764002),(225,14905419600110310195234),(226,92918531571846),(227,127008090284239),(228,99515601338502),(232,194621209362531),(235,7583793184),(239,31133529438102815655477258),(241,50180425894264476946820392258879422498),(242,113811735502881),(243,1121528264315601077),(244,55315034689386229911437448),(245,100066833784966),(246,126456253825191),(247,9150666050924947570721),(253,6826070014379103977608),(256,132505849405495),(258,247615514129575095221447041042),(259,136905372311666),(261,136905573990569),(262,6912663574),(266,277331515976455218006417620998),(271,10994736881380184383498),(273,1450016),(274,1121495274805854322),(275,1085496717980688523),(276,10200817688),(277,128654404575370),(280,3689767698990916796444),(282,490934144315301922),(284,128452353101016640017219596),(285,132506923581626),(286,136905372663886),(287,289712427268387664956875931682),(288,393241),(289,16174653495),(290,8855374001421468041352),(291,1121528813870252205),(292,747790745615525802462866235440),(293,136903963025522),(294,1558296054712582170),(299,1585317651671523360),(302,517972787932479526),(304,136353804386393),(307,1085485721588998279),(314,136349911810081),(315,66526359322649),(316,8154447284910453022918),(321,2332747007691072466023374716715042),(326,11289920813158069854226),(327,270246216292581401),(328,48384350666774),(329,170436315242534),(330,66528037625943),(331,100617327632498),(332,102816350888050),(333,837769598330101906),(335,837768498751094899),(339,222657816199244),(344,14765433011),(345,136903963377778),(346,7969808679346279465096),(348,1017933926738837618),(349,69823804902845404135481366),(356,3772978850558844670281758849253512),(357,131951865233441),(358,136350046027809),(359,1121523866068074712),(360,1116979579207753758),(362,932333093527847048),(363,16711606453),(369,9187455931543536959656),(371,27505276271257128777539606),(372,21475098641),(377,52174227224088951577941800193437548550),(378,30225359365397191783038982),(380,11585037213481465954335),(381,1121525514999611506),(384,72846488553444473883279498),(385,517967839459205205),(392,247606446115881701997610811420),(396,927843788289327136),(399,544748025146276650297196699793),(407,1927573629823090714),(409,47832447057951),(410,8855256894081488797728),(411,131951059927088),(412,279804675418565553326421057570),(413,216060746432588),(416,2028456387322359838346022978994186),(419,1468229558850871302),(425,127008023109785),(427,238051180077078),(436,136904701567183),(437,16711614578),(438,7933045821976802893964),(440,175938035605536),(444,127558852821201),(446,8855256894083166822423),(447,13355924648407215857675),(449,213311967363148),(451,517972787999858726),(452,2292159900726657557949682746269730),(458,1630361895557537869),(462,8892371094353368023154),(465,63225878470678),(467,396364601266274326),(469,102265050841121),(471,990912328505090187),(478,1121524965579546739),(480,1058472916629209118),(481,224307083640908),(487,15503925414),(488,846849518568709254457613541454),(489,62129386946608),(490,481935193277063238),(492,47834259308566),(493,1044962121640239287),(494,4243201546945994940445),(495,132506990731430),(496,16175169743),(497,120410953375858),(499,1751918947952836614),(500,120410684416114),(502,117661905338483),(504,1769933346462318598),(505,103370832354893808502767703),(506,87421510402081),(514,104575441104955036557066263),(515,1540279456911474710),(516,1012735900393213761052850970642),(517,1540278906820018198),(518,14430101654),(522,15089702383366206349318),(523,222653386579986),(524,1058472920454709362),(528,931024605758256128664122351638),(531,213860313481234),(533,2028461336663004930983957629059078),(534,128657491878026),(541,1080990366620844054),(545,66496823753066854281781387),(546,1558296054712647754),(547,14351814606019314769930),(548,247605841542286926641138581510),(550,30225064140921472513466386),(551,57181517660198),(553,30226060350676993581531154),(557,1695819),(558,1040445325859536982),(563,224307083714589),(564,63779392602162),(565,1639371844329496620),(567,1080990368232030240),(568,414379548256632864),(569,102265185058849),(570,62128581705807),(571,1080963973643501599),(572,12618090910408166268998),(573,136905372311697),(574,12765628834200420605963),(575,4243233078744013463607),(576,319520),(577,3383607),(581,1040445325590577175),(582,716158662482223249),(583,3691397142),(584,8121122904),(585,420),(586,14351832620417824284678),(589,194620672491619),(590,194621209395299),(591,10551929453568162258970),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(601,963870386419859479),(603,490950639741468716),(606,4464580496829713006630),(610,2332729671694228797331117286088726),(612,21475762236),(618,33853797224860848480419874),(619,487304290122605574901487157185215698616354),(622,1837523629521952844),(626,1085497266461343889),(627,14942272559708702466054),(628,136901547073650),(635,428),(636,8892168412026620747834),(638,12765664863547799822410),(640,1396179110094872614),(645,2028387053914156230609479690960902),(646,134156257820765),(648,1085496717980688557),(651,1099010266178748588),(654,13356510121307381817403),(655,2332724718724998266769488344244230),(657,299612925268063122138440417312),(658,9150512849917301080096),(661,20106601902536183983741891346912501783),(662,10670751777),(664,213311967436891),(665,871610736320549318882520326214),(666,2029367045683685834774),(669,1666451723256750181),(671,284758551601791832739608313890),(672,97863179329587),(677,134705409843314),(678,15201202598604197003296),(679,129206508986507),(680,136904365981810),(681,134155586650226),(682,134154512908402),(683,1032476752812825342963425402906),(685,4243161013453393764378),(687,1675403390463148084),(688,112443752355270242096021554),(689,16712114290),(690,9187564043223428407410),(691,16443154546),(693,136355884990579),(696,8486430102296889712670),(700,8855274924974552252467),(701,1245217),(704,75264635300050911911919730),(708,1396146124410241031),(710,3691298838),(713,134155184078957),(714,11207573546),(715,424),(716,284756435538831614969550995487),(717,4243021385370123370522),(718,1085494517749325969),(719,75264524646616315769307288),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,14351922692410371620874),(723,30226576994609698340683782),(724,15089887040847405711394),(725,3449143),(726,508966136822857760),(727,3514655),(728,3547451),(729,30225064149929771279835154),(730,3186959),(732,3186967),(734,126453501706273),(735,1121528809910419486),(737,3514649),(740,3383583),(741,131953878056992),(743,463919145969901590),(744,17594266632214),(745,14499591230488700059682),(746,14794739135668052885538),(747,3187043),(748,3187015),(749,1080966175620202528),(750,990912327095312498),(751,1630362445917470779),(752,391843406298734618),(754,1630433372470599739),(755,72543444887774695153459226),(757,3481903),(758,3547439),(759,10604380193),(762,4464634540572782411798),(763,136903291977842),(764,916146359274931756155043266610),(767,3547447),(768,3383611),(769,8043618185727237677083),(770,1121528813870317752),(771,1612345298024710199),(772,13208332681419566997559),(773,80273610948709),(777,126454307012641),(779,3547457),(780,3318099),(781,1585388572453232672),(782,136904701313177),(784,711649014735487006),(786,1035908187906162790),(789,32438948806682),(790,9150548917747116654614),(791,3481935),(792,3514703),(793,65289927079803932852248712),(795,1504253408134668358),(796,66526628208720),(797,16376365088),(798,9187541518080613662834),(799,3449175),(800,3514711),(801,103375185313602399407587406),(802,5906235424),(803,3514715),(805,1080944184179867760),(806,11438062316066542846002),(808,8338914727845095194738),(811,1116972981198831736),(813,1053922586415644778),(816,3449191),(817,359),(820,3959685149),(822,63779392733266),(823,3416427),(824,3481963),(826,132506654736529),(831,15436406921),(835,68312278770055771986509938),(837,1657386792527921231),(839,3416435),(840,3449203),(844,175925820129309),(846,58827899101234),(847,1121520566660677746),(851,262161),(852,517972787932512298),(853,136904701304985),(855,3221569574),(856,3394610784961363705887),(857,1080977172481056822),(858,4243215057748501389391),(859,1414162721943052317),(860,8080367507011749019670),(869,58830449360938),(885,842271545871089778),(887,136905037152370),(892,1040451375187288179),(895,134156526633180),(900,50032946708506),(901,119857237147681),(906,114907086028887),(923,819735405792378934),(925,837749804301860922),(929,1017933924591100018),(932,981864992377716826),(939,170427993702449),(941,8892393607397393498144),(943,14362001441),(953,132506923434153),(957,963872582959571002),(963,986407080079966322),(974,846816880043695580120248672326),(980,72542080031429107800686726),(982,8043744286519219970071),(983,4685796232327918672635962653196402),(984,8855419042361449373723),(988,517946396431958042),(1001,103367400792108542871592982),(1004,66526695325728),(1006,1085495069049110704),(1008,846820508149126327687409426454),(1009,8634067138824977891443),(1010,1639370194860736556),(1011,1504246261309063238),(1012,131955220398112),(1015,16107610289),(1016,990912328907702387),(1017,1035930179346415677),(1019,10551947470165694996502),(1020,86447346669393529881427990),(1022,3449209),(1023,127243907139973097386860582),(1024,136905372819534),(1027,66528037625944),(1028,193519952723999),(1031,3088695),(1033,8121024600),(1037,3481959),(1039,508963938403745824),(1042,3547423),(1043,1360143716006101034),(1045,21475762208),(1047,62128313196576),(1049,13960339527),(1050,113813011087505),(1051,14429659271),(1052,10201727009),(1054,66528037503008),(1055,27649245216),(1056,986407080080040050),(1057,8043712770668483002454),(1058,282280554095039643588122443794),(1059,14430118038),(1063,13355929156955451023419),(1064,132506923630800),(1065,616566985314505793359047762065),(1066,1121516168412782707),(1067,132506923581642),(1069,56825306493165181198278796),(1071,3514721),(1072,2892097),(1075,6862904954082770862138),(1076,1040455773166624883),(1077,409860003831472150),(1078,247725470517559318),(1079,1040449725516931207),(1081,1117010367546597430),(1083,136904365719666),(1084,990912325082046578),(1085,3416411),(1086,127008023118031),(1087,1121520564580032626),(1088,136904768684146),(1091,842260002139848737),(1092,1040455772025569414),(1094,127008023109782),(1095,132506722033840),(1096,132505111175335),(1097,16175169712),(1099,3481969),(1100,127007553347719),(1102,136351858475181),(1103,101716705247376),(1104,5050894460773731803735194545209366),(1107,247615514018881117781284241414),(1109,1693419988063027285),(1110,950361788171845811),(1111,4464580488581160943638),(1112,1117021362931564587),(1113,120410080534685),(1114,57491139286466450171145564504941871110),(1115,559615093345517799776568885302),(1117,11585073225236054728730),(1118,129207784136843),(1120,13825720464),(1121,12618090910408166268950),(1122,1396179110363324454),(1123,127006882013353),(1124,132506923581610),(1125,1035914785914806322),(1127,13651581469692323971154),(1128,16376365117),(1129,1121515066552057970),(1130,134156593750236),(1131,14698537099),(1135,111830102944390724457275474),(1137,14765490293),(1138,990912328639144083),(1139,1058470170803519626),(1140,15839494325),(1143,16174932166),(1145,265742616732360726),(1147,9187523502580377649304),(1148,132506990731472),(1149,170431214968882),(1150,517963990832963606),(1151,8117409652433872838689),(1155,1058466323049865370),(1156,16107307057),(1157,15503851727),(1158,7600896314770914394139),(1159,1099002568590942322),(1162,132505581248714),(1163,968389382498336903),(1165,114363102093451),(1167,1058466323049431179),(1168,170427993694230),(1169,1777871),(1170,1855545174051389472),(1173,1058466322915647686),(1175,14430126230),(1176,100065222246431),(1177,16712081615),(1178,1585317101915709472),(1179,481935743771099215),(1180,1085496717980704954),(1181,15503859878),(1182,1099007517198532722),(1183,1053963273782313166),(1185,1121528813870252208),(1186,792720405232156705),(1187,1080990366620844071),(1189,1040449725517127830),(1190,1080977170870444062),(1191,126455716831366),(1192,136903627563161),(1193,1085453832127914124),(1196,8855274875494112641056),(1197,120410617405597),(1198,129207314882767),(1199,1121528813870055600),(1200,1117025211356913779),(1201,202317723697231),(1202,517964540790104090),(1205,1121523315976634537),(1206,1121523315976364201),(1207,1121520564311597170),(1208,1040455772629557383),(1209,1121530463808970968),(1210,129206576603275),(1211,136905036890226),(1212,10604478497),(1213,579422134970316159343226077299),(1214,891425031574052344718624047174),(1216,1396163716932059167),(1217,202317723697256),(1218,1062978719844090062),(1219,12322934004626561294410),(1222,7969934780135845838996),(1223,134155184070813),(1224,1117022462577901683),(1225,1085496717980942542),(1227,120960977551387),(1228,9150670557277918281843),(1229,132506923532469),(1230,12765664862997775466522),(1231,127558852821031),(1233,87971601760283),(1234,1085462078800461854),(1238,120410953359474),(1239,132506655146199),(1240,136904701657303),(1243,11437499272096353927190),(1248,393248),(1249,131952066560054),(1250,1121530462131118290),(1253,132505916514461),(1255,127558852591715),(1256,1121528812863610958),(1258,8634112156672665083962),(1260,15503999142),(1261,12765664863547799822362),(1263,132506923491538),(1265,508936997818384416),(1267,1585333595462623264),(1268,63475173277808086433841299),(1269,120410952876146),(1272,14563278880),(1273,118761684885527),(1274,136903963148402),(1275,15503843473),(1276,2312442301262406305528384630046738),(1277,1044962122311057576),(1278,136904701567126),(1279,136904701657295),(1280,127558852821209),(1281,8338910223695174844530),(1283,136904768413877),(1284,134155184070837),(1285,1585329197416046624),(1286,1121525515335155826),(1287,1585333595127021600),(1288,129207381631133),(1289,118211393020039),(1292,75263602025646816876478609),(1293,132502963167313),(1294,129208120189042),(1295,1085494517682217105),(1297,86446239810705903323439126),(1300,124807254859944),(1301,8892262988716226723894),(1304,1044962122311327951),(1305,981902926334279795),(1310,13208413748962376736809),(1311,15638069455),(1313,128652524994593),(1314,119857371365409),(1315,118211392708743),(1317,16174997711),(1318,851282596369686674),(1319,132505044304017),(1320,8043618144497229717562),(1321,8043708259925788049435),(1323,1044962121035997319),(1327,1121523315305160857),(1328,113260301500449),(1329,1121530463137489065),(1331,13960339591),(1332,15772377295),(1335,75264229273503114548084790),(1336,1121525511442636914),(1337,136903694680245),(1338,136905574121681),(1339,129754990026866),(1342,120958427046002),(1344,12618036865563303231567),(1345,6715331001493094449206),(1346,9150404803113427607606),(1347,1053962173465280650),(1349,1040455773166624934),(1352,8080637785666051260531),(1353,132505044336785),(1355,1747451634491203618),(1356,1639371844329545772),(1357,175925820301344),(1358,1819509228529131554),(1359,819754099772031030),(1360,32039412254177977467813894),(1362,968389382498607239),(1365,1058473471284396146),(1368,128653464518689),(1369,16174932103),(1370,15638126742),(1372,136903694557298),(1373,8855473096552094556231),(1374,837768498281513018),(1375,810742502202261534),(1376,8080511648040630501465),(1377,75263971190242110848024690),(1378,9187307295161499943057),(1381,8486322015906839584791),(1382,120410617389210),(1383,1117012564556595289),(1384,132506923630768),(1385,109412029908202684592807978),(1386,517973337956999210),(1388,100065222451254),(1389,1117012560395837527),(1390,8634112154473641828406),(1392,134156257697949),(1393,134156593750204),(1394,132506990731409),(1395,70729761325728686972256298),(1396,8892141388778314014750),(1397,1080966170586767418),(1398,1062978719843827884),(1400,1116991675178483832),(1401,15772278923),(1403,128653061865505),(1404,13355924648408021327914),(1405,7261384920476589719399252239728646),(1406,16107307040),(1407,70730646787462470421659686),(1408,124806650757288),(1409,98967590600871),(1410,113648177709826069249294394),(1411,896339319089276680710371368990),(1412,517972786523103285),(1414,16711819448),(1415,65287861012938631364616327),(1416,1396179110363324438),(1419,886435798775119776134854410298),(1420,1053941280395296874),(1421,927840490828922958),(1422,1035941176207327271),(1423,66526292607008),(1424,9187564043226314096808),(1425,1085496717980680364),(1428,1053944579600334891),(1430,8855364999164310536224),(1431,927827290380279867),(1432,1035926881885814886),(1434,6174736416),(1436,1117019163639873575),(1438,1085495067438088337),(1440,517972784979566618),(1441,945853786403782744),(1442,1396163716931960863),(1443,175929444237344),(1445,11437373171306787553299),(1446,58827831918618),(1447,124528251687765581783891993),(1449,8855373998671816433804),(1450,58827899101210),(1452,202317723697232),(1455,14832836640),(1456,1044962122311057585),(1459,136349106503713),(1460,491551),(1461,50033684906013),(1462,1414189110893436978),(1463,432),(1464,321),(1465,4026925088),(1467,11142315362309506523184),(1469,108203325485551235583762487),(1470,936845490053652625),(1471,491552),(1473,720663361889706119),(1474,416),(1476,14563377184),(1477,104576326557677776622018591),(1478,102266796474422),(1481,170427993702441),(1482,131951999451169),(1483,16711590041),(1484,15839207605),(1485,503637843795665278203456558679590902759458),(1486,16175161520),(1488,111829881547431942942285874),(1489,925728),(1492,136353267253279),(1493,1121528812259319953),(1494,6174670880),(1495,113261912768566),(1496,131955220676639),(1497,1058466322848080019),(1501,262471398731836522570574807046),(1502,911198831170329092483483123760),(1504,716158662482206859),(1505,508966137695428640),(1506,1630431714076123171),(1507,132505916629165),(1508,1080983771161509969),(1510,13825605663),(1511,113262181204026),(1512,113262180384799),(1513,126454441230369),(1514,206716307021912),(1516,335904),(1517,8117346603139205382289),(1519,409868250168680467),(1522,8117382631936224346265),(1523,8080601732130087682126),(1527,65288783476248604570755222),(1528,132505044066449),(1529,7674566196924947456136),(1531,8634098644228005576842),(1533,206716307046487),(1534,1121530463137374361),(1535,103915124400186),(1536,1080962878159519856),(1538,111829881506892948957519927),(1544,413),(1548,13208386729564038815799),(1554,131955221053552),(1556,1080992565912535083),(1557,1085494518219399313),(1560,10604445729),(1561,1117005967486820430),(1563,1116994972370542650),(1565,119860592590879),(1567,465519862336850895076083253388),(1569,126457662455839),(1572,1022435325195247754),(1576,896339318646771018263444283420),(1577,9150422813659686715424),(1578,96767761850508),(1579,1117024663345430617),(1580,1117010367815032890),(1583,166033839439910),(1584,102264782405665),(1586,131953677172766),(1587,711649014735487009),(1589,55616380669045303061651592),(1593,21476384800),(1594,3959676957),(1595,203417369329699),(1596,1117014218320576540),(1598,92487031332919954129707026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1232007c2ad02d5 0x23da004c00901c2 0x861b785830412 0x1e4138852f11ed) (w 0x9da010c02100ee 0x343718775150a 0x245e0832501ae 0x117c1d18c52805f)) (q (w 0x2f0406b80af001a 0xbe191802f0012 0x352021c1a70885 0x44021802f07c6) (w 0x245e080d70016 0xbc1e5836c805f 0xbe0048053034e 0x69c207836506d9))) (q (q (w 0xba021cbc100a6 0x14c19281a70042 0x240218bc101ae 0x3402f8c3e8043) (w 0x69c005812d00a6 0x3152005cbc101ae 0x14c010800b0fde 0x77a004c1a70012)) (q (w 0xfaa005c6af0076 0x2d0c3ed4021801a 0x22d4092402f8bee 0x13dc323802f090e) (w 0x1e0c3e387510f4a 0x2ac4006875f0646 0xd64543402f8f7e 0x280c251802f0087)))) (q (q (q (w 0xc8c1648013000a 0x4bc0108113064a 0x1c440c3800d1706 0x34c521802d0336) (w 0x10a025caf71562 0x77404f4043800a 0x2fc102404d8f9e 0x13402187a50746)) (q (w 0x4bc3df804b07ae 0x1dbc3e387511706 0x1c441918783064a 0x343af8af70336) (w 0x1122025cab1030e 0x7540ed832b04b6 0x183424782c505de 0x1365b785ff1822))) (q (q (w 0xb1413d81db005d 0x17fc10283cd091e 0x1efc3d283a316de 0xc943b783230f06) (w 0x1f1c006875f1562 0xa14161402f8ea2 0x2dbc2ff804d005e 0x1e0c192876f0f8e)) (q (w 0x2f0405780390646 0x2ac4521819b0e22 0xa6c157885a805f 0x3fc16a404d949a) (w 0x161c1d1855480af 0x4402b80ef10b6 0x2bc3c1876f005e 0x4b4029804d1782))))) (q (q (q (q (w 0xc94191804b0cb6 0x66c3888ab1030e 0x1f6a017caf71486 0x101c03c8423161a) (w 0x3bc1e680ff0202 0x14c5e080af08ae 0xbc27b8641025a 0x66c388804b0cb6)) (q (w 0x61c3af8af71486 0xbc236800d1562 0x1c440c8819b0e22 0x2ac457b8a430336) (w 0x12e06d8916805f 0x193c43589350a55 0x314435404d9822 0x16608986b880af))) (q (q (w 0x1de3228a1b1025 0x123a03cc211096d 0xa9c34a855f054a 0x27e22f88e28137) (w 0x24446284b50935 0x197423384630622 0x70c2d48619054e 0xb0c4f985468123)) (q (w 0x15cc0fc809104fe 0x1a6c3e38751013e 0x17fc5c2868f1822 0x1ecc214841f16de) (w 0x24611983070846 0x132c29085370fad 0x27e1db82590ae6 0x14f425d89af0f9d)))) (q (q (q (w 0x2dbc2ff84a70582 0x108c3d984930cc2 0x71c3e740a98ade 0x148c1dc87a503ba) (w 0xce43eb80a903e6 0x2eb404f856f0aba 0xcc43d98b7f0122 0x1f1c3a884230852)) (q (w 0x107c608869b0c1a 0x27e08e85d08123 0x1502054c4df1101 0x77430482c704f6) (w 0x1da435a876c8157 0x1f6459a40d18eca 0x36e1db875a81ab 0x101a06fc4a11325))) (q (q (w 0x1ff42d5863f0842 0x1e8439f808e81c3 0x6c1d38b350c8a 0x190420385d10076) (w 0x14c200dc29109ee 0x2cd432083d10bb2 0x1ad4393408f89ee 0x39e392872b0e46)) (q (w 0x3be1db82591285 0x6e00d85710521 0x18fc47e87e10f3d 0x2e606884930172) (w 0x2a02068c47d07cd 0x18fc31786370a3e 0x124c2cb8b350186 0x1df207fc33f0b9e)))))) (q (q (q (q (q (w 0x2672080c28707ae 0x13dc32387091542 0x47616f8bee8207 0x132c2bb880f1189) (w 0x4b606289b6824b 0x137202ac0550c95 0x23c2628709022e 0x45c323847c822f)) (q (w 0x30c068413589ee 0xf5c3588531017a 0x1fe439987db0eba 0xdc2118c5915b6) (w 0x1d542cc87c081a3 0x53e1fc88a68297 0x55e2b3831d15c5 0xeec540833f0a65))) (q (q (w 0x1eac3e187df0faa 0x33c09989e882cb 0x19720b5c3e9052e 0x1f320b8c49d0276) (w 0xe94126417597aa 0x73413941bb975a 0x2e745718ae50ad6 0x14c20dfc50f12c2)) (q (w 0x1943e68775088e 0x12a409587c683e3 0x2f7c1f341f78cee 0x1dac3b7838306f6) (w 0x111c0fb420380ca 0x7c42308203009a 0x2f1442f89350376 0x13dc03585d100ca)))) (q (q (q (w 0x5dc57288c0809b 0x287c5ff406b8a1e 0x1c0c02e81bf0d8a 0x6ee3bf873907ba) (w 0x2f44ce8c771775 0x223401b83d712ca 0x1a3c057806300d2 0x13dc5c2886b0c8e)) (q (w 0x1ac27581bb0246 0x2a744e041bb80de 0xbe41458281082e 0x1de43d28b6f0b62) (w 0x6fe03787a10e7e 0x30ac01b8c590b31 0x1dfc39c805d0d8a 0x45a0f8c1bb037e))) (q (q (w 0xdc29d83d718ee 0x1a3c0578063111a 0x48c2588b8510d6 0x6ec0df806f03e2) (w 0x7cc10e850a8377 0x1ee446280c10616 0x1d94435859b1382 0x1cfc3bc8a530f4a)) (q (w 0x2dbc2ff81770f42 0x152c46882e6837f 0xd3c20d8413015e 0x217c0bf41f1935e) (w 0x1c1c5978465065e 0x1bc0bb8a530ef2 0xd942ce8b1a83ef 0x7c40fb89cb14fa))))) (q (q (q (q (w 0x86402e86c900fa 0x6ec3bc80df0f4a 0x1f40f8841f00de 0x37c3d287790432) (w 0x17ca0f8c06f0376 0xa8c0fbc28d082e 0x21ac5a68b55017a 0x1cfc15f81f1006e)) (q (w 0x1e940bb8a530ef2 0x37e03781bb01be 0xe74423834f0045 0xc1c05780c5006e) (w 0x37c3b28b7f11e6 0x37e03787790376 0x3ee1e2892301f5 0x37a0ddc923038d))) (q (q (w 0x37e06f83c51216 0x7c6151808903ed 0x7de5a68b5510d6 0x352101c177064d) (w 0x1f0c0dd803715b6 0x37e03780df0f3e 0x492102c4171539 0x2a2c518841f03a6)) (q (w 0x2b6c0d64125838e 0x29820d6c7c30e8e 0x65406f420982ee 0x87603787e881bf) (w 0x872110cba30f81 0x9b441f426f81be 0x1b9461b808484db 0x12c4262803706a6)))) (q (q (q (w 0x170c39c877f0742 0x2dbc30b84f70b5e 0xda042c12102fa 0x2bc031888d022e) (w 0x12c404285d1022f 0x21639c877f0742 0x48620f81c718b1 0x21613780850ef9)) (q (w 0xe84258811710d5 0x1d543e481178246 0x108c0e3803684ef 0x2e8c13b4281883e) (w 0x216042826f01be 0x21604280df0441 0x48413bc83d0f11 0x2160ca8084850b))) (q (q (w 0x183430088b105ed 0x2bcc325428b968e 0x24e04984a112e2 0x1ec404981f70fad) (w 0x2e8c15f87850eaa 0x884137808501be 0xa143c2409381be 0xa1613780df03ef)) (q (w 0xda146c8731079 0x21406f81bb031e 0xa14091809304de 0x2bc062845c810b) (w 0x20f206fc77510d6 0xa320c7c1c7083e 0x37c0c7803700ae 0xa14049826f010a))))))) (q (q (q (q (q (q (w 0x2bc44687ac80af 0x15c3be876911e6 0x15e0ca826f0126 0x872042c10b0bc5) (w 0xf14180406b80d6 0x24e46b83850a1e 0x1aa06fc0c501c1 0x1ae0ca805714d2)) (q (w 0x31620c7c34b1069 0x117c2538b35135e 0x2dcc0378b2e8377 0x136c1bc853704b2) (w 0x6ee03581bb094e 0x2da2137c9590ef1 0x6ec137806f165e 0x65402b846d08be))) (q (q (w 0x1c5c14386b68377 0x26ba137c7890eea 0x15c3f1806b094e 0xa2a0ddc1bb00d6) (w 0xa163c48115061a 0x1a2a0ddc1bb0439 0x6ea145c4ab095a 0xf2448541bb832a)) (q (w 0x6e2148c05d0db2 0x25c446b8a8b01c6 0x108c3ec89e681c7 0xa440dccc110c9e) (w 0x129c0dd80e3006e 0x5ca14bc05700d6 0xcb424888130466 0x12c439c81211382)))) (q (q (q (w 0x71c092818c8243 0x5ce0dc8036824b 0xa5c09084a7024a 0x14641488b6f0c2e) (w 0x152090c1bb00d6 0x235c4b881259746 0x129c0dd812100ae 0xd1c205429180d6)) (q (w 0x10545668629079a 0x4b424f80190226 0x1d743ba826f018a 0x16ac27b86410b5e) (w 0x4b65b785b10926 0x108c06f828d0ee1 0xa440fb812d0926 0x12c40908869006e))) (q (q (w 0xe8403584a700ae 0xf1448540df8376 0x37e0ca80de8243 0xf8c0718c491295) (w 0xdcc54940e391ae 0x22c402e86cb0db2 0x4b603587db092e 0x235c3a189710cad)) (q (w 0x364130881e8377 0xd6444c802b076e 0x295c1b78a570996 0x11b443c865717ee) (w 0x4b43ef82850e2e 0x2ea446b80e30376 0x5dc16680df00ae 0x2d52096c20300d6))))) (q (q (q (q (w 0x1bc3d2890d165e 0x7de03581bb82ee 0x30cc0bf426f97a2 0x62432780dd08be) (w 0x1bc5f38c1113d6 0x15c1f1886f04de 0x167436440dd81be 0x149458d805d076e)) (q (w 0x11b453e89cb00de 0x2f4406e803703ee 0x65410e805701be 0x7de26a881281bb) (w 0x154a06ec0dd0405 0x38c0b9426f892e 0x16602c85d081c7 0x4b406e80e300ad))) (q (q (w 0x317c3aa40e381be 0x5ac633412d8362 0x38c618897903ca 0x37446b80df02ee) (w 0x8a02bc20300ae 0x162011c34b078a 0xf9c33b40dd8846 0x1240958bdf0026)) (q (w 0x275449a837b00ca 0x1de43c487830ec2 0x3044327877d0e72 0x3940508a3281bf) (w 0x1c51940a1925e 0x16bc51180af0142 0x1fdc56d40a189ee 0x13dc2d781770036)))) (q (q (q (w 0x18c63b85a68037 0x2cd4249869107ae 0x1ef407f879e81c7 0x5dc06880e30e8e) (w 0x14ec27b86470b5e 0x2f406184930d22 0x264c02b80370036 0x15c0508057094a)) (q (w 0x1d94301804c8037 0x19bc06f801b0ed2 0x264c27b8b850c8e 0x6e28c8057094a) (w 0x15c026c4a51331 0x2840dd8bd08143 0x12644678ad481a3 0x1bc3d287a30432))) (q (q (w 0x24fc1e684930d22 0x2845e880d108da 0xdc200dc0570036 0x6fc3cf40d196e2) (w 0x95a06fc2bf00de 0x70c2d482a708ce 0xa8c2a240e3861e 0x10a407183110aba)) (q (w 0xcb406a8a3d0466 0x1e243c089d51382 0x18343bf87390ef2 0x1a443308c110c9e) (w 0x2ec05a40e58926 0xc2c0ec81e106fe 0xb0424c88f30612 0x1c4437e870d065a)))))) (q (q (q (q (q (w 0x16ac608860d0e1e 0x3fe63a82870926 0xf342a385590c75 0x4ae2498691127e) (w 0x4ac23680ff0e0d 0x37c072828718ea 0x6c0508b850cde 0x14216401b80ae)) (q (w 0x245206fc7890092 0x224c28284ed06e6 0x270406a825918b2 0x1e0c4ea8b850cde) (w 0x28400d80570f12 0x13b45ef821481cb 0x3fe43580170d96 0x19bc07f837301f9))) (q (q (w 0x48c24c8b850e12 0x15c3e187d50fb6 0x2acc02440fd8a32 0x6c02b80fd0257) (w 0x237a0b5c0e50142 0x2eb432284b9087a 0xec41da83b7067a 0x1a4433780ff06e6)) (q (w 0x124c5c287090cc2 0x1da4301876f15ba 0x15c07e816b0eda 0x394050801b0a32) (w 0x16c414382f881ff 0x15bc0b6416b96de 0x5ac3de85f90932 0x1dc01b841f0122)))) (q (q (q (w 0x1a4412c80af018a 0x124c4e088f30cc2 0x6c02b80fd050e 0x3f607280ff0142) (w 0x3fe3ed88b10d95 0x44c08a8c7908b1 0x199c19e897c82d7 0x2f401f83e7076a)) (q (w 0xdc0b585d10186 0x1f3428c8373122a 0x3fc24986610eba 0x15c3ea87db0932) (w 0x5b6509804881ff 0x3f407f8a4b02e5 0x6e00d80a101ca 0x2c14214855d0711))) (q (q (w 0x1a6c13b89c1065a 0x1e143be8c110c1a 0x2863bf87390f12 0x872072c01b00ae) (w 0xafc23740fd8036 0x6ee05e810281ff 0x3044306882b0fbd 0x108c41e814a837f)) (q (w 0x12407580370a76 0x1682075c4930d22 0x52e09184950f76 0x78614387571381) (w 0x16ac0df80eb01da 0x2a82075c0570926 0x25945c580bd072e 0x3ac07e4215802e))))) (q (q (q (q (w 0x65a072c0e50036 0x95e34080eb8852 0xeec41780eb1415 0x29a407e40eb8516) (w 0x8d44e040fd81ca 0xe6422a83cd1612 0x11b436584ef06e6 0x1f5c0c58c290932)) (q (w 0x2e1433787550fa2 0x15c0bb85cb1746 0xa165d187d084ef 0x39400d80fd04ed) (w 0x3960ef844c8037 0xbb4277846b0d95 0x16a433e86970ac2 0x124c34883090616))) (q (q (w 0x7e40f9838681fb 0x12645bf89c101fa 0x7e601f810a83e7 0x2a6421482a70cf5) (w 0x9de5d68b35072a 0x291c39d80350c65 0x1b143bc81ab0a9e 0x3ac20f8c59186e)) (q (w 0x3443d8880704da 0x193c3c0878901f2 0x3ae2758c110d02 0x316434380110819) (w 0x2f4406f80d5083e 0x15c25187890036 0x1f0a06fc05701d6 0x76416040eb8256)))) (q (q (q (w 0xc2417780c10296 0x270419688f30466 0x304430681230e8e 0x294a07cc4930b56) (w 0x180c0bb806f01d6 0x3ae09187bd01f2 0x108c5678837006d 0x12407587c1100e)) (q (w 0x1f0c3de80f90c06 0x37e02b80df0246 0x1bc0b188330ef1 0x115c0c483cd006e) (w 0x5fc322845f076e 0x304432780491582 0x3162075c4f70c82 0xdc406a84a30ca2))) (q (q (w 0x18343c4801b01d6 0x1de2075c0571822 0x1e1c22f83491416 0x201c20f8c590312) (w 0x193c07587850f12 0x6c02b87811822 0x1b645f887aa81d7 0x272c578805d00de)) (q (w 0x2a07cc46d14fa 0x75c13283090616 0x1eac1c287cd1162 0x18c41b9811b130e) (w 0xdc07c87df09ee 0x5ac38b846d0312 0x3e608a81130faa 0x5f41e68407006d)))))))) (q (q (q (q (q (q (q (w 0x5fc22f84570312 0x193c08980491582 0x52e27b86411822 0x5ae32883710945) (w 0x3044306814b02e6 0x1ae20a5c01b00ae 0x52c07c41d982fa 0x6c06f811301d6)) (q (w 0x2104383414b80ae 0x1c4c59a8a0b083e 0xf8c0c48acd08be 0x762136cc110c9e) (w 0x45413680370846 0x37c08980eb01f2 0x37e0a580570036 0x23542c8854b1271))) (q (q (w 0x169c12640f98a1e 0xf241d8837317be 0x1745e780630d8a 0x191c39c877f02ee) (w 0x4562e884f7002e 0x8fa0a5c295006d 0x2c1413582690552 0x1e144e08b7f100e)) (q (w 0x6c608869b022a 0x1e2439c877f01be 0x4563be80570f02 0x76641587ff0c21) (w 0x1ac211fca4b1751 0x2f403183e70a62 0x8fc01b85d1002e 0x6fc3e1875d0f9a)))) (q (q (q (w 0x277a11fc11501be 0x39207cc07d01f2 0x18c184830b0112 0x1cfc10c8b55169a) (w 0x1bc3d187a50f42 0x5450740e58ba2 0x1e7c3d0873f0d62 0x1bc32780c3017a)) (q (w 0x3e401b8c110ba2 0x56095851901ca 0x107c20d8ab5111d 0x3964e0825901aa) (w 0x15c00d80150405 0x3e61b08850802b 0x9b60bb882b1849 0x45411f80150439))) (q (q (w 0xedc533428d81be 0x193c0b68037141e 0x8fc14680491822 0x2e8c23b416d80ae) (w 0x45411f8015051b 0x1cea00ac0df02da 0x24c251874314ce 0x2f3c36288d70792)) (q (w 0x1cea08ac17700ba 0x235c1f18099154a 0x4543c28bd10296 0x15c3c4878101d6) (w 0x35204cc01b002a 0x1eac075c0491582 0x6f415c411580de 0x1d0c46b83e3154a))))) (q (q (q (q (w 0x2d542f98c7c8297 0x1f6c0b6c417169a 0x174405e80eb0eba 0x24c251814b006e) (w 0x27aa049c115057e 0x872075c5d1015e 0x5b43eb41158126 0x4545348ba30eaa)) (q (w 0x17440758037017a 0x15c04c82bf0126 0x24e00a80df0036 0x1dd406289eb006d) (w 0x21cc06a4099815e 0x16bc0b58037093e 0x3044306809909ee 0x5404980df0ba2))) (q (q (w 0x1dc2075c0570036 0xdc24f8acb052a 0x5dc04c80eb13d6 0x16bc057801b002a) (w 0x15c04985d109ee 0x178401b401581be 0x15e1f189de8037 0x304441782571759)) (q (w 0x1f543e987c28127 0x37e1cd81968133 0xc7a00ac1950029 0x33c5f2810705b2) (w 0x319c09980a7006a 0x25e4618818703ca 0x2b42075c8d70bde 0x88c4a141078446)))) (q (q (q (w 0x5426c8106822b 0x5ae1e588508297 0x91c4a1889104e5 0x5245038b2082db) (w 0xf2c26c82470b3a 0x52c2538bcd032f 0x5b41e7414b802a 0x158c53a84d91102)) (q (w 0x5b600a814b09b2 0x5b41e581150029 0x1bc242808e822b 0x12c45e48bd10d62) (w 0xdc24986910a76 0xf9c298817e811f 0x217c3fb80b10856 0x185403180690b92))) (q (q (w 0x1de439f86e90c1a 0x5b61dd882b0f42 0x4545e48bb1077e 0x23c00a86f9086a) (w 0x185c136408f822a 0x5fe20f88090cb2 0x4d408141bd8df2 0x1bc63b879f14a6)) (q (w 0x14ec0bb86450802 0x2f406184930d22 0xdc27b85af1446 0x45404784b1037a) (w 0x30e1358330811f 0x5b2081caeb0ef1 0xefc03e82b3086a 0x1c1c53e8224826b)))))) (q (q (q (q (q (w 0x1ac422f84650496 0xeec09a803702db 0x298c5e481031762 0x5fc15941358ac6) (w 0x1bc0b6417f80fa 0xdc61d856314c6 0x4d609a8bd102fe 0x107c21a81a90de9)) (q (w 0x5b62f3807d0566 0x10d4183828f0dd1 0x6c03e82b313ea 0x40c091816d0776) (w 0x13a00dc6b31792 0x4339404f80fa 0x1b9420f849709da 0x13c1598ac30a0a))) (q (q (w 0x1ce43bf807d0c7a 0x1df43bc837b0ec2 0x14c403285a48003 0xdc062809f175a) (w 0x1de43b087830002 0x63bf87390efa 0x1f404fc9f10565 0x1ac422f809e82db)) (q (w 0x884000816d006e 0x23c09a8a0d0036 0x7ca000c015022a 0x1cfc3d28b850cde) (w 0x542b687a30f42 0x264c5e8806f0037 0x1a7a047c4a50a32 0x117c46a809f8946)))) (q (q (q (w 0x1d401b8bd10d62 0x54000808f0ac6 0x46c0ef408f9876 0xc2c2d94115823e) (w 0x2d1c54d80b117b2 0x21ac30689510dd2 0x1e843d3873f1822 0xf9a058cbd100de)) (q (w 0x14c41a18bdf00ca 0x1e0c1ea8bad06f6 0x1ce43c087790206 0x2c400a40658efe) (w 0x137423c40b1811e 0x2f410a83410276 0x1c24230803f002e 0x48c3588b8b10d6))) (q (q (w 0x191c32084eb17a2 0x124c3488c7709ee 0x4ec1e1411b87ae 0x118401f8017017a) (w 0x1ac45c5886b0e12 0x31dc08d80650246 0x124c32386910a76 0x2c401b83d709ee)) (q (w 0x661d808f0002 0xacc05b84370dd1 0xdc358845f00de 0x400a8bd100ea) (w 0x522000c2031876 0x15942b1820714c6 0x137c21883da80cb 0x13d44b68b1a80eb))))) (q (q (q (q (w 0x1fc42b487e31422 0x2cbc236858f0b22 0x30443068b47060e 0x52c03787a700ea) (w 0x1d65e88001002a 0x117c2368b2f08e1 0x281c2658118811f 0x1bbc58d83070a0a)) (q (w 0x994047824b13ea 0x158c0548a63083e 0x1d403780650f4e 0x6000801517a2) (w 0x1de4252823b0035 0x403787e90a32 0x158c21889c48037 0xb6c274406587c6))) (q (q (w 0x25bc23d8075844a 0x1b2400a813f0946 0x4037801b00ba 0x65a000c06f0fd2) (w 0x6e26c816b094e 0x2282047c0010405 0x104c05781d3079a 0x137c1a789fd098e)) (q (w 0x64c04b898c8163 0x25740c789071256 0xe140c381330696 0x37c5d640979766) (w 0x6dc0b840bd877e 0x2d540f885d081bf 0xd140524119969a 0x133c144827f0a7e)))) (q (q (q (w 0x2c5c1638aff0237 0x1e0439c877f03ba 0x19842d587830ec2 0x1a0405e411f8926) (w 0xfc42db40bd9822 0x4ce00b812380e2 0x181a09ac03b010e 0x2c1c24c81dd0506)) (q (w 0x19bc24986610e56 0x86438c8729170a 0x13c42ac85928277 0x117c21f844108d2) (w 0xf620a5cb850cde 0x2d2c06f80c70156 0x77419f860900ce 0x19845b785ff09d6))) (q (q (w 0x26b447c40ab8926 0x125c25185df0a0a 0x5b65c2866f0ca2 0x5c643b88ad0aa1) (w 0x25920bfcabb0c0d 0x3e41d9418f8aae 0x64e006875e81f3 0x4ca0cbc0c715f5)) (q (w 0x301425041a9807e 0xaa40e141b7892e 0xcb405e82a704d2 0x10a419880c30ae6) (w 0x201c306869b0326 0x1ca438c8c11052a 0x1ccc395872f099a 0x24a05ec4eb002a))))))) (q (q (q (q (q (q (w 0x2f2049c2950326 0x2ba407b404d809a 0x143c4bc85ef02ae 0x134608860d06e2) (w 0x23ea026c015017a 0xa1c5b782850bfe 0xa543c240a18142 0x26745de40bd8f02)) (q (w 0x13fc281850506e6 0x1ee445d820f0652 0x16c405783f50226 0x2dbc24786810c8e) (w 0x64c2528c1109ee 0x64c05e80c3850e 0x2860268a690142 0xb1c5a5803d0265))) (q (q (w 0x68c13281dd104e 0x17b42ff8ba30326 0x1f7c3ea828716de 0xe8405087890eba) (w 0x24c3bc40a1802a 0x1dfc3c087850206 0x184c09783f48127 0x123c05780ff03ba)) (q (w 0xa1c5b785ff0582 0x3dc06180fe81ef 0x28402684eb0126 0x137405f84088127) (w 0x1f0c0b2809906ea 0x261c19f83731166 0x190407f819304ea 0xeec27b864f0c62)))) (q (q (q (w 0x1eac3ef87d51822 0x284049875d0f9a 0x24e2528999009a 0x1e1405e81931745) (w 0x13340ec40998f12 0x14a2050c1dd0f12 0xcf444b83b3076e 0x1dec5fd84bd0d42)) (q (w 0x994050800d0326 0x1e143c484cd03ba 0x352050c0930f02 0x176c00480bd98ae) (w 0x134061cba315fa 0x157c1fb864281ef 0x17542e986930c4e 0x1d3418583090207))) (q (q (w 0x108c14a84d30992 0x4bc01041338956 0x192c13d8b830aaa 0x4cc04e82cb0c9a) (w 0x190430685ff0ab2 0x30445b788130922 0x108c0c383a109ee 0xafc0d082290326)) (q (w 0x24c02680f715e6 0x112416040218142 0x17fc10b8211099e 0x125c5b786af089e) (w 0x34c164812f1406 0x195c009802d1706 0x68457982290322 0x61c0068b6704ea))))) (q (q (q (q (w 0x1f5459c8265037e 0x28401087cd0fbe 0x86049804d057e 0xfec25b404d81fe) (w 0x4cc185896308ea 0x65a050c4230992 0x251c3d3843b1696 0x17fc33080a10fa2)) (q (w 0x1244320860d0d02 0x30445b784931026 0x108c15f809909ee 0x24c010804d0326) (w 0x37c304404d89d6 0x124c2ff86611696 0x64c036806716de 0x1eac3ea8b3901fe))) (q (q (w 0xafc010804d0f12 0x283a010c09309d6 0x82026c42301b6 0x198c304409381a2) (w 0x214422f87148143 0x204c2ac84cb11aa 0x3e206dc4230922 0x36c01040df8792)) (q (w 0x1eaa07bc0930326 0x1f545b380df0142 0x125c049819301ee 0x3162010c0210476) (w 0x268c17a40938012 0x77416280af018e 0x57c12f8b6f0bfe 0x29c40ad88d28143)))) (q (q (q (w 0x5ec032807c81ef 0x47450c8abe80cb 0x3de21b80f681f3 0x231207fc2bf064d) (w 0x2e8c08ec785128e 0x55e5b785ff057e 0xcf42658a750765 0x1f444a386070976)) (q (w 0x158c17d84971746 0x124c33082bf02ae 0x12a42a241658042 0x5fc3e8417b895e) (w 0x1940208ba302ff 0x5940ab82fb092e 0x842498661057e 0x87c044808482cb))) (q (q (w 0xf400b81b3045e 0x209c46282c1058a 0x7545cd408583ba 0xa1c18588c50612) (w 0x132404287810e9a 0x1ea4088419784ca 0x183427581968223 0x2dbc2ff85ed1822)) (q (w 0x3424986910a76 0x842b68a6902ca 0xb1c09a818e837b 0x15e43e081770346) (w 0x2e543aa8785128e 0x2e1415f8a69037a 0x5940c98b6f0bfe 0x3cc114418f8742)))))) (q (q (q (q (q (w 0x64c440841f086e 0x6f60ee844e81e7 0x184c0d080f70451 0x3cc26581bd03b3) (w 0xafc0c782fb092e 0x13220c7c1650042 0x13ac042c265010a 0x6f43e28196837b)) (q (w 0x474010856d09d6 0x17b4608860d057e 0x124c3488b6f0bfe 0x2d2c0d18122823b) (w 0x1cfc1a2803d02ee 0x181c4138a610ef2 0x17fc2f681dd0c12 0x64c249866116de))) (q (q (w 0xbec24b826503b2 0x125c0bf8021057e 0x64c0c7811d05f6 0xafc249866102ca) (w 0x2bc1fa411d8042 0x5fe0c380a082cb 0x63e16080890589 0x20020bfc17f0325)) (q (w 0x77446241978742 0x474400802083b3 0x129411d41df8742 0x9640a141f1823a) (w 0x1bbc4bb830716e6 0x7c4010811d0a1e 0x1e0430487788287 0x16f4271816a8407)))) (q (q (q (w 0x2ac3d0817e840f 0x125c1838203040e 0x1984287823b12ee 0x8408e83270926) (w 0x7c40a18193057e 0x2184026402183be 0xec3dc404d86e2 0x2e4c0e182550216)) (q (w 0x2fc1858309118a 0x64c0af85ff018e 0x9941438b6f091e 0x1c7c38c87291746) (w 0x242419b40ab8e5e 0x47400485da823b 0x8403580ab023b 0x6fc5d180bd1746))) (q (q (w 0x29a44b2877c817b 0x2d643bc8489026a 0x134c188823712c6 0x204c34080e10552) (w 0x3044249815f0922 0x316413281a30336 0x1ac39c877f0f0a 0x2f40c9800d0042)) (q (w 0x44c12a87b8826b 0x17fc05788c507ea 0x50e1438b6f091e 0x8403580ab026a) (w 0xe145484135817a 0x4d40a1878882ff 0x8403580ab017a 0x2f634c87168157))))) (q (q (q (q (w 0x1e2209ac0d10155 0x16220efc19301b6 0x36c0c941f1818e 0x81c0a18732840f) (w 0x2ac010806b03be 0x104415d40ab826a 0x2bc06b8105186e 0xf0415f8419027a)) (q (w 0x8405584a100d6 0x28c0e240d78f12 0x24f42a9889912ea 0x132c2ac83b713f6) (w 0x2fec2ba81670ef2 0x31643fe885f105e 0x35c30886150082 0x8ec15f87851056))) (q (q (w 0x28e01080ab0942 0x66420c813d0f5d 0xc240fb40d78942 0x2dfc3aa8c5704b6) (w 0x12c409acba31382 0xf0406b84a10476 0xafc01080ab00d6 0x8ec0df40a38146)) (q (w 0x28c01080ab0942 0x2aac0ff89fa8147 0x2c0a06bc4a106de 0x43c15a889d03fa) (w 0x222405685fc827b 0x33406982c5020a 0xf040e9813d015e 0x35c051818700d6)))) (q (q (q (w 0xafc01080ab0942 0x8405584a113b2 0x28c50e81a10452 0x23da035c0210156) (w 0x10c405840a389be 0x1be2055c02100d6 0x125c05540ad8862 0x2ae010806b1362)) (q (w 0xafc058c4df13f5 0x1384500896a819b 0x8403580cd01af 0x2cb41438334819b) (w 0x2e5c051841f12ba 0x33415f80411602 0x28e03580210156 0x156410584370669))) (q (q (w 0x1a442e582870a8a 0x41603582bf0926 0x15642be82e30afd 0x73c143854509be) (w 0x41434880a30b96 0x10406684970926 0x1ac01082bf0156 0x176c00486d48147)) (q (w 0x132c4c1811c8157 0x1a042828431059e 0x3361b489851822 0x30045cb837d091d) (w 0xafc4fd84cb1306 0x172a082cc110d02 0x35c2828105050e 0x104010806b15da))))))))) (q (q (q (q (q (q (q (q (w 0x72c058411d857e 0xafc066811d0163 0x28c035802101fe 0x117c5c48a72819b) (w 0x2b4035411d9732 0x6dc11040ad8042 0x8405680410b96 0x1a4415f80a3019a)) (q (w 0x47447440a38926 0x227c4f88604815b 0x2b44428816b076e 0x1ac05184d90486) (w 0x15e408240a38042 0x35c4fd84cb1306 0x1a040c98aed0a0a 0x1ac01082bf1822))) (q (q (w 0x8403582bf0162 0x2e5c2bd40b18146 0x15f421b857a819b 0xf344ad83aa81af) (w 0x15642a2866d050e 0x1a4424b84df01ae 0xafc05883270926 0x35e03580210146)) (q (w 0x841d581b70e15 0x40433641058326 0x40624986910a8a 0x2ff4580851315c1) (w 0x68411481010ab2 0x1a4406b8105019a 0x1ac05884970926 0x2c605181930042)))) (q (q (q (w 0x5ac41c889f0c39 0x2c426c824315a2 0x28e010806b0146 0x1aa058c3330081) (w 0x28c15f8021141a 0x1ae5d187d68043 0x2942a482a50cd9 0x31c05f8c5f0806)) (q (w 0x47c0ee8607099e 0x275458b87830f0a 0x17b415f877f0f02 0x124c348866116de) (w 0x2143e740a38042 0x17b4608860d0fae 0x3360108b6f0bfe 0xe8c08981651595))) (q (q (w 0x28c0668b4103b2 0x17fc15f81570326 0x6cc09640a396de 0x4d40048908819b) (w 0x2e8c38987df1382 0x35e2588b7f061a 0x13f2080c3ed1599 0x4043e0837b0296)) (q (w 0x18436a80090082 0x1c4c04e83bd0f4e 0x44c183830d1746 0x1ac10c8b410d3a) (w 0x13dc32382bf01ae 0x3fc01080a3050e 0x29c1f6406b8b96 0x2762368acd02de))))) (q (q (q (q (w 0x142427889630351 0x31c05f8311014a 0x15d407084d30aba 0x1e2462c8bfb0992) (w 0x1a6c340860d0926 0x1dfc5c2866f1822 0x1de206bc0210f06 0x1df44ce804306f6)) (q (w 0x1e0c0898867025e 0x24dc4ff877881ff 0x2f6c3be845f07ae 0x297c5ff8abd013a) (w 0x35c07f8b97086e 0x5dc0cd81a30d8a 0x129c2398c610756 0x340c384f70c8e))) (q (q (w 0x1e1401087830326 0x17b4066806b0146 0x75405a40a396de 0x317c184830b017e) (w 0x2d0434e803b0746 0x5ec2f6802f0432 0xa1c0f884930d22 0x64c0108b6f0bfe)) (q (w 0x5e40b2872e8077 0x1f5c5a083a30226 0x17b406680a30076 0xee035802116de) (w 0x21dc0b882ad03cd 0x1ae01d8021057e 0x141442f861b0ddd 0x28e5a385ad0c2a)))) (q (q (q (w 0x25dc22f85051785 0x28e051830713ea 0x84251806b0131 0xc4411685168133) (w 0x156415480b5860e 0x2fec0af849109a6 0x1dfc39c878918b2 0x66c3c28265001a)) (q (w 0x64c0108c110d36 0x137c07940d78b96 0x41605781808203 0xec04c810101ad) (w 0x30c3ef40998b96 0x30e00a80251746 0x64c39582950599 0x141428640d78e5e))) (q (q (w 0x4cc183896308ea 0x108c24884c90ab2 0xec132824917f6 0x304434d86810c1a) (w 0x13dc3208b6f0bda 0x30c01780990326 0xca45bb411d8042 0x4743e487d10142)) (q (w 0x61c0c9802f01ae 0x2645b785ed0186 0x4d206bc021002a 0x1f7c39786a70156) (w 0x12c400a80991746 0x146c31c40ab81ae 0x7442af85df07f6 0x16842ea85d70d26)))))) (q (q (q (q (q (w 0x134c24883090616 0x1ca45fd84230992 0x18340c982cd0e32 0x2e143378c110d36) (w 0x13c41bb8230823b 0x109a08fc219109e 0x26c1c1812d817e 0x12441fd811f0a0e)) (q (w 0x124204dcb850cde 0x1a6c21181750206 0x75427b86411822 0x2dbc2f6821918be) (w 0x1834264830b0612 0x26c23a41039822 0x304434084230516 0x334264830d0206))) (q (q (w 0x304430681930962 0x26e0178b6f0bda 0x22cc0388af90f85 0x7442798373007e) (w 0x16a42d0865d0b6a 0x1d743e683090616 0x7540ed84c9007f 0x26c13a8c5f0346)) (q (w 0x17b43378219023a 0x30445b78b850c1a 0x35c25880150132 0x84055802f0076) (w 0x2db413e84d480e3 0x16c4409832904b6 0x4b4247409b96de 0xc2c081c4490b42)))) (q (q (q (w 0x1b403381d50612 0x1e9c04d86af02be 0x68c36a8c2913ee 0x1d543e487df18ae) (w 0x340c9802f00e2 0x12c404c80210156 0x17c4bb407181ae 0x2e8c3eb85df0a0a)) (q (w 0xec04c8b850cde 0x84038806b092e 0x1cbc051872280bf 0x9f411a832a8157) (w 0x25dc1838b6d036a 0x19bc2ef85050732 0x2e14365860d0b62 0xbc10c8c1116de))) (q (q (w 0x1c4035849700be 0xee04c803b0042 0x28fa02fc5e50985 0x32a035cb3d0792) (w 0x168403b85b90846 0x2dfc4e0830b04b2 0x17fc160801d002a 0xec143848f16de)) (q (w 0xf2c5be82d0803b 0x1af437d825901aa 0x1ccc17486991382 0xec608860d0e3e) (w 0x267c4624071802a 0x2dbc2ff84a70276 0x265c0b440998e5a 0x13c45aa8a6106e6))))) (q (q (q (q (w 0x2ba42828307167a 0x26453e858b0b1e 0x2fec24884cb0ab2 0x25e42f780810846) (w 0x86439980710326 0x1a6c5c2866f0e3e 0x5401d872d1822 0x77428040718042)) (q (w 0x1ce43bf87810622 0x32e0dc80408133 0x26446281830012 0x2dfc3538071057e) (w 0x97c12d8b6f0bfe 0x1da04cc1531382 0x22ca06bc6c50126 0x26bc02081ad0722))) (q (q (w 0x139c1f380390242 0x2a5c0e187b9010e 0x5ec0d881db049e 0xc241438b11118a) (w 0xafc04c84b101ae 0x1a6c35380710a32 0x1a445b785ff1822 0x97c12d82590926)) (q (w 0x129c01d8b7f1382 0x9dc56a40398042 0x16a400f8467014a 0x1c0c57f808904fe) (w 0x1ce43bf878313aa 0x77446282c50582 0xec28c80210fe6 0x19bc5b785ff16fe)))) (q (q (q (w 0x270412f825b170a 0x1dfc07187028133 0x21c00e40d78e72 0x2c445a0870d0dfa) (w 0xc6406b830d0612 0x24421784290502 0x8401c809900ee 0x17fc27b885f16fe)) (q (w 0x96c12c803b16de 0x35200ec9c104be 0x10201cc6c50126 0xafc06a84231496) (w 0x14742c840878076 0x1f436986c90d9a 0x8415f80090ca2 0x128c04380cb00e2))) (q (q (w 0x2e143378021057e 0x1a9c00e8039060e 0x177a048cb7f00e2 0x14dc369835d139e) (w 0x224c28284db0cea 0x1c401080390122 0x9645c2866f0d4e 0x114a01cc03b1382)) (q (w 0xb042558089036a 0x7743ff8319058a 0x2dfc24987f3010e 0xe44e08b6f0bfe) (w 0x5b46284087803a 0x141406b830d0e22 0x21c14088930632 0x3540dc84290082))))))) (q (q (q (q (q (q (w 0x96c12f801d0072 0x2dfc42f866f04b2 0xafc27b8b851382 0xbca00ec03b0042) (w 0x19c0368a970612 0x1ac5a587ab084e 0x1d743e680090082 0x96c12c82bf1672)) (q (w 0xe613186d904be 0x1e240388249017a 0x304430688b10fb6 0x2dbc2d885ff0bda) (w 0x21e01d8021003a 0x270436c82590ce9 0x21c01d801d0d4e 0x80c0a686c4803b))) (q (q (w 0x1e044ea81a30c0e 0x840c9803b0286 0x29412d86ae810f 0xa9404480c70b46) (w 0x124426882c1058a 0x1e0462c8bfb03ba 0x304434d87390efe 0x282048cb6f0bfe)) (q (w 0x98c03585bd0d9e 0x64c0c3815f04b2 0xd345f9862480d7 0xf241d9819106c6) (w 0x2ddc12085bd0de2 0x17b40c3806b0652 0x1984043809116de 0x64c01d80710926)))) (q (q (q (w 0x8400e802f001a 0x5d4050809a8127 0x304434d8193030e 0x108c34e81b502be) (w 0x40a04cc02f0326 0x1e8c00c806703aa 0x2ddc357874d0f8a 0x264194830b0612)) (q (w 0x8645b785ed0326 0x2ddc3f94099805e 0x26403580930652 0x17b433080870122) (w 0xec28c8b6f0926 0xbc0c9800d00e2 0x412035c021003a 0x24601080e101fe))) (q (q (w 0x24e01d82bf01f5 0xea04cca5109d9 0x125c04c409b8cea 0x29dc4fd846d0a0a) (w 0x13e41388a7d063a 0x24404987790136 0x68c5fd86c50996 0xafc63083ab18b2)) (q (w 0xbc0c9800d00e2 0x1a6c27b86470926 0xec5c2866f1822 0x24600e806b0042) (w 0x1a742ef827b04dd 0x163c2c583070a0a 0x1a6c26a8bfa8127 0x96c0da827d1822))))) (q (q (q (q (w 0xbc0c9815f0d3a 0x136c02f83de8133 0x26419486af03a6 0x12c45c2866f0a32) (w 0x1ac048802f0432 0x17e010801d0076 0x17fc2f680390491 0x1e2401d8b6f0b62)) (q (w 0x8e201cc0211162 0xbcc4a9850500a2 0x75401f831d14ee 0x1abc578801900ce) (w 0x1eac33a825904e2 0xe4258814301f6 0x9d40d081a30452 0x1e243e688b116ce))) (q (q (w 0x165c2d8866f00be 0x740178b6f170a 0x541218021057e 0xc4200cc0710076) (w 0xaac1b5401d84fe 0x7201cc87702e2 0x2704160823304be 0x765b785ff16fe)) (q (w 0xfe109825b104d 0x270400e830f09ad 0xec28c89d516fe 0x7743bf87390ada) (w 0x17b401f84930cc2 0x1e0c3c0801916de 0x2d7c15840518042 0x158c43b81710b02)))) (q (q (q (w 0x8415f84a300a2 0x7f44af40518032 0x13642618b2116c2 0x191407789c080bf) (w 0x17c2538881083e 0xafc028806b89b2 0x14600c803b0042 0x1445b785ff03c1)) (q (w 0x8415f84a30072 0x8415f806b0032 0x17a028c0190076 0x6401082bf094e) (w 0x21c239406b8076 0x1c602884930cc2 0x90c4c080870b7d 0x19845b785ff0076))) (q (q (w 0x1440c980190926 0x128c01c8071050e 0x8600c8021057e 0x8426c80f300d6) (w 0x6601d801900a2 0x122010c01100b5 0x574076403b83ca 0xec39940518032)) (q (w 0xc9402880c3002a 0x1ccc095803b80a2 0x14600a80190e3a 0x6140d386a70d85) (w 0x1c0202dc0191506 0x643b0805b0d32 0x153202dcc110c1a 0x2a14322806b876e)))))) (q (q (q (q (q (w 0xec02d8c110eea 0xec559801900a2 0x14201dc051064a 0x6401d815d064a) (w 0xedc43e81728077 0xec028c2810c8a 0x1c9a02dc0150e66 0x25d4310809707e6)) (q (w 0x7942f78281078e 0xf040c9873312f2 0x16c27b86410076 0x1c600a80190e3a) (w 0x125c36583730281 0x317c0e985ef13b2 0x2dbc2f682190e5e 0x1c4396871f0076))) (q (q (w 0x2ba2038c01500b6 0x1c9c1f9867514fa 0x19040c9808101d6 0x17bc1e4897909ee) (w 0x16c399803b0502 0x1c400a80190e3a 0x1dd2038c32500b7 0xc9401d801900a2)) (q (w 0x1c40ae403b80b6 0x14b201dc0190076 0x1f944c140518032 0xf9c2d08677099e) (w 0xc24185806900c6 0x9940eb8083124a 0x2e2c3de87c10e92 0x17b40668c110d02)))) (q (q (q (w 0xbc4005405b96de 0x267404183090616 0x1c9c310826503ae 0x14ec02d872f0e56) (w 0x239c43d868f06e6 0x215401b8af3170a 0x13ac01d83270052 0x2e2e584a514d2)) (q (w 0x2e8c0c58a7100e9 0xec19382d70016 0x16e53488548017 0x1314034817d0375) (w 0xe8439c871f0efa 0x1c608b87c080d3 0x2e8c3aa87c90e5e 0x29a402d803700d2))) (q (q (w 0x2c25884eb0076 0x16c25089fe80b7 0x31aa005c03b0016 0x2bcc63380cf006a) (w 0xb742f789790052 0x2c01d83271862 0x235c01481248017 0x1f440f987d680b7)) (q (w 0x17b40668ba30f92 0x15b45c28b6f0cde 0x1a62e5800b0076 0x1abc184830b0229) (w 0x9940eb82190232 0x1cec31281af0c16 0x235c3a180550cb6 0x128c01d80290032))))) (q (q (q (q (w 0x30a43d8862a80eb 0x128c43b827b1746 0xc9c01d80750b96 0x1a601280690016) (w 0x1c202dc05b0075 0x172c02d8ba30f92 0x16e5b785ed019a 0x4643d888d700a9)) (q (w 0x16c2e58ba30fae 0x645b785ed019a 0x2c034803b0052 0x1aa2014c025064e) (w 0x2ac410c8bd308b6 0x27fc014800b08e6 0x67400584a70076 0xc9c014803b1862))) (q (q (w 0x2c499803a8017 0x645d189c28017 0xea02ac00b0053 0x484251405b832e) (w 0xe8411e818d0072 0x15402d80190076 0x2c296800b064a 0x23c38e400b8032)) (q (w 0x9201cc00b0032 0xee01c800b0002 0x601c800b0001 0x2302014c0290075) (w 0x25340f740398016 0xee00a800b0052 0x125c357830300f1 0xcf426384c103a6)))) (q (q (q (w 0x19c036812702c6 0x258c1e9839f0996 0x18e4340864104ca 0x13ac1e08c1109ee) (w 0x1c8c39487190e3e 0x64c211800b129a 0xc240af40558052 0xf4c28484d303c6)) (q (w 0x17ac13289630432 0x1545588597112e 0xa43998019129a 0x1c8c39487190e3e) (w 0xec258800b002a 0x64014815d064a 0x57400a8c648077 0xee01d80190052))) (q (q (w 0x15633f894f1289 0xf6452283cd123d 0x13dc320833f0fa6 0xabc007405b8326) (w 0x16c05782d3053e 0x29840c388bd00aa 0xb745e989790016 0x129400c815d1862)) (q (w 0x4dc548400f98ce 0x2b4c3548a4506e6 0x14c0078ab10432 0x2c530800d18ce) (w 0x165c338847312f2 0x10dc087400f97a6 0x61c00780d9005a 0xa40ae8c3105ba)))))))) (q (q (q (q (q (w 0x2b12007c03b0032 0x25e400780cf014e 0xa40ae8c3105ba 0xb741b5803b0032) (w 0x64014815d1862 0x17bc014400f8076 0x154355800e80ab 0x64014815d1862)) (q (w 0x3e01480510076 0x7a4574807f0796 0x3c024802d01b2 0x6400a871d0e66) (w 0x3c11186748053 0xb4403b40298052 0xee39989c104b2 0xa600a800f0052))) (q (q (w 0x3c01481ab0075 0x1c7a014c039002a 0xa437d80150cd2 0x19c0014029802a) (w 0x2a0404580c90b76 0x6427b85cf0c82 0x12421180130326 0x1c6400c871d0e66)) (q (w 0xa40c9800b0e46 0x30c407a80150e56 0x9643ee40038052 0x36c19584cb094e) (w 0x3044306800f1026 0xe600a87330846 0x129c10c859513b1 0xe40c9403b9562)))) (q (q (q (w 0xca406d803a8073 0x64c38f800f0072 0x211201cc0150e66 0xa94046825b04be) (w 0xee34e8b550382 0xca40f181f50d5d 0x204c01d830b0612 0x8645b785ed0922)) (q (w 0x642118039008a 0x1ca438c871f0e66 0xa400a84b10326 0x11ec2df40038006) (w 0x1af4001800f002b 0x2c000872300c2 0x22041b282468003 0x822014c4d90b7e))) (q (q (w 0xe6005800100de 0xe400780150bdd 0x2c7a000c0030002 0x3c01b887300d6) (w 0xe00c87751822 0xc004c00915b1 0x1d843b286690e02 0xc94000800b0032)) (q (w 0x400c852d0002 0x1d9400480368007 0x2dca004c0190016 0x3f42798399046a) (w 0x2b743b78b290bbe 0x19c45ec8a9b0476 0x129460885970c1a 0x1d84028856d0a32))))) (w 0xc000876b0e6a 0x1bc019001e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523870),(1,2031802),(4,837769596920635478),(5,1695930),(6,1761313),(7,1966266),(8,14161666199),(10,1121528808970788894),(12,1523767),(13,1121528813869736051),(14,284756434321197860378982481948),(16,9187451444438530383986),(17,1085494518286508214),(18,131951998795806),(20,9187564043221750136862),(23,15704342561),(27,126456320934003),(31,1360145918250639405),(32,14362787926),(33,1053969321029132423),(35,7637843847213172793483),(37,968389382498361479),(38,8892393622240800464928),(39,9187460451637449138290),(43,1085496717511155826),(44,8080070268882895757334),(47,1121528813870399670),(50,136903627751538),(61,986406528108871734),(62,995415378846400626),(64,132505983500321),(66,792375328036014906303717367863),(73,13356541708628724113467),(74,12013764757),(75,581901642010817710317032857633),(78,542282421675042377043832676467),(79,9187532517478630080626),(81,1121458986961985568),(82,32342455257716895141478406),(84,136904701575282),(85,75264487635994439017824286),(86,136905036832800),(88,963870379506663455),(90,40546322229130974306280211421956685852),(91,50033617788953),(92,569518312129322200471960215577),(101,117659958976544),(102,20268843043),(104,16175161376),(106,8120893472),(109,132506922721367),(110,8080218887670598983702),(111,132506923425937),(114,1085485717763596320),(115,569518312424578215683681878046),(116,1080982120619196528),(118,131953609588768),(120,1396172515172605977),(123,1121525510368862322),(124,41376602795179631681776243646213005342),(128,1121523308459122721),(131,132506923630624),(133,1823976541990764550),(134,7969822186296669536391),(136,39881221329637300276128925769001926790),(141,1282446674325913446501296919814730836045250594),(145,23575307996200166655868934),(148,143611321533501596293037899782),(159,136905372819570),(164,9187564043223227007144),(167,2373289539141448788160346780221446),(168,108203325485551235583762470),(170,11437499269896189689875),(173,1121515066619011186),(174,12214255649),(176,7895918115859816964126),(177,1540279456911474758),(184,9187496464489939107954),(191,71032472540147878844317811),(196,990912328974418034),(198,119309226369078),(199,170427993604115),(201,704545),(207,48383813427217),(220,8120885280),(222,792375328036555339358983217207),(225,14905419600110310195234),(227,127008090284239),(228,99515601338502),(243,1121528264315601077),(245,100066833784966),(246,126456253825191),(252,1823999083052941318),(253,6826070014379103977608),(256,132505849405495),(258,3689583028862850424850),(262,6912663574),(275,1085496717980688523),(277,128654404575370),(286,136905372663886),(288,393241),(289,16174653495),(290,8855374001421468041352),(291,1121528813870252205),(294,1558296054712582170),(302,517972787932479526),(304,136353804386393),(307,1085485721588998279),(316,8154447284910453022918),(322,131956831207456),(326,131953609408543),(329,170436315242534),(330,66528037625943),(332,102816350888050),(344,14765433011),(348,1017933926738837618),(358,136350046027809),(360,1116979579207753758),(381,1121525514999611506),(392,247606446115881701997610811420),(409,47832447057951),(413,216060746432588),(427,238051180077078),(440,175938035605536),(444,127558852821201),(451,517972787999858726),(471,990912328505090187),(478,1121524965579546739),(480,1058472916629209118),(488,846849518568709254457613541454),(489,62129386946608),(492,47834259308566),(496,16175169743),(497,120410953375858),(514,104575441104955036557066263),(517,1540278906820018198),(523,222653386579986),(531,213860313481234),(541,1080990366620844054),(546,1558296054712647754),(547,14351814606019314769930),(567,1080990368232030240),(573,136905372311697),(575,4243233078744013463607),(576,319520),(577,3383607),(581,1040445325590577175),(583,3691397142),(584,8121122904),(585,420),(591,10551929453568162258970),(593,15705358563),(594,15436898419),(595,15705333875),(601,963870386419859479),(606,4464580496829713006630),(612,21475762236),(626,1085497266461343889),(635,428),(640,1396179110094872614),(648,1085496717980688557),(664,213311967436891),(666,2029367045683685834774),(669,1666451723256750181),(671,284758551601791832739608313890),(677,134705409843314),(679,129206508986507),(680,136904365981810),(685,4243161013453393764378),(689,16712114290),(710,3691298838),(715,424),(719,75264524646616315769307288),(725,3449143),(735,1121528809910419486),(744,17594266632214),(750,990912327095312498),(757,3481903),(758,3547439),(759,10604380193),(762,4464634540572782411798),(767,3547447),(770,1121528813870317752),(779,3547457),(784,711649014735487006),(786,1035908187906162790),(790,9150548917747116654614),(792,3514703),(796,66526628208720),(800,3514711),(803,3514715),(820,3959685149),(823,3416427),(824,3481963),(826,132506654736529),(839,3416435),(840,3449203),(851,262161),(855,3221569574),(869,58830449360938),(885,842271545871089778),(895,134156526633180),(923,819735405792378934),(953,132506923434153),(974,846816880043695580120248672326),(1011,1504246261309063238),(1015,16107610289),(1023,127243907139973097386860582),(1024,136905372819534),(1027,66528037625944),(1033,8121024600),(1037,3481959),(1042,3547423),(1043,1360143716006101034),(1045,21475762208),(1047,62128313196576),(1057,8043712770668483002454),(1064,132506923630800),(1065,616566985314505793359047762065),(1066,1121516168412782707),(1067,132506923581642),(1078,247725470517559318),(1081,1117010367546597430),(1083,136904365719666),(1087,1121520564580032626),(1088,136904768684146),(1091,842260002139848737),(1092,1040455772025569414),(1097,16175169712),(1100,127007553347719),(1109,1693419988063027285),(1111,4464580488581160943638),(1115,559615093345517799776568885302),(1120,13825720464),(1121,12618090910408166268950),(1123,127006882013353),(1124,132506923581610),(1125,1035914785914806322),(1129,1121515066552057970),(1130,134156593750236),(1131,14698537099),(1138,990912328639144083),(1143,16174932166),(1151,8117409652433872838689),(1159,1099002568590942322),(1165,114363102093451),(1168,170427993694230),(1176,100065222246431),(1177,16712081615),(1181,15503859878),(1187,1080990366620844071),(1190,1080977170870444062),(1209,1121530463808970968),(1211,136905036890226),(1212,10604478497),(1213,579422134970316159343226077299),(1223,134155184070813),(1224,1117022462577901683),(1225,1085496717980942542),(1229,132506923532469),(1234,1085462078800461854),(1248,393248),(1256,1121528812863610958),(1261,12765664863547799822362),(1263,132506923491538),(1265,508936997818384416),(1267,1585333595462623264),(1269,120410952876146),(1274,136903963148402),(1276,2312442301262406305528384630046738),(1277,1044962122311057576),(1284,134155184070837),(1300,124807254859944),(1301,8892262988716226723894),(1314,119857371365409),(1317,16174997711),(1319,132505044304017),(1327,1121523315305160857),(1332,15772377295),(1335,75264229273503114548084790),(1336,1121525511442636914),(1338,136905574121681),(1342,120958427046002),(1355,1747451634491203618),(1358,1819509228529131554),(1359,819754099772031030),(1370,15638126742),(1372,136903694557298),(1375,810742502202261534),(1386,517973337956999210),(1388,100065222451254),(1390,8634112154473641828406),(1395,70729761325728686972256298),(1408,124806650757288),(1415,65287861012938631364616327),(1420,1053941280395296874),(1422,1035941176207327271),(1425,1085496717980680364),(1428,1053944579600334891),(1432,1035926881885814886),(1434,6174736416),(1442,1396163716931960863),(1447,124528251687765581783891993),(1449,8855373998671816433804),(1456,1044962122311057585),(1461,50033684906013),(1463,432),(1469,108203325485551235583762487),(1471,491552),(1473,720663361889706119),(1474,416),(1478,102266796474422),(1482,131951999451169),(1486,16175161520),(1488,111829881547431942942285874),(1489,925728),(1492,136353267253279),(1493,1121528812259319953),(1495,113261912768566),(1507,132505916629165),(1513,126454441230369),(1516,335904),(1528,132505044066449),(1533,206716307046487),(1544,413),(1548,13208386729564038815799),(1554,131955221053552),(1560,10604445729),(1561,1117005967486820430),(1569,126457662455839),(1583,166033839439910),(1587,711649014735487009),(1593,21476384800),(1595,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5240f5893b048d 0x18144b982b714be 0x167c0078019031a 0x3c001803709b2) (w 0x7ea01bc019031a 0x2e0c087815908f6 0x694007802d161e 0xc56c800101a6)) (q (w 0x640058765031a 0x4bc4bd4039806e 0x11ec25280b91646 0x10940cf86c30036) (w 0xe4371800907fe 0x1d9401b8005000e 0x4007800b0032 0x1600083250006))) (q (q (w 0x1d8400286690e01 0x4192801902ba 0x1409f8002800b 0x11b40494007801e) (w 0x1dbc2cb86710ac6 0x1d840028003000e 0x29bc08340078032 0x146428780ad14e2)) (q (w 0x14007801902ba 0xab40b840098006 0x141424b887712ee 0x140018ae70d96) (w 0x2c3b2876f06f6 0x1da40048b290032 0x645c68019000e 0x161f585508007)))) (q (q (q (w 0x600083250005 0xc54000400385d6 0x263758000800f 0x2005c1470001) (w 0x4e4000400f828a 0x6e09880008033 0x201bc3050001 0xc8400040398636)) (q (w 0x11619180008077 0x2024c2fd0001 0xbfc00040518532 0x16e472800080ab) (w 0x2030c87f0001 0x17740004067916e 0x1ae001831080d3 0x2038c0030251))) (q (q (w 0x23fc0004075910e 0x1e6514800080ef 0x2041c5110001 0x2f1c0004087931e) (w 0x23e1138000811b 0x2048c0e90001 0xc4fc40019412 0x26600180b48127)) (q (w 0x1522001c0030039 0x2ec044808b15ba 0x1da44398b6a803b 0x2c31240898e02) (w 0x2c0e4408b801e 0xa34012400b801e 0x1cbc4a38b44801f 0x654042872a8137))))) (q (q (q (q (w 0x124c30685eb0b56 0x2160ae8c110b2e 0x6543958b7b0e65 0x206c2d5809b010a) (w 0x64c0ae85970926 0x9ec01b40a1801e 0x21545a28040815b 0x124c2d58c2514d2)) (q (w 0x251c3b8872f0142 0xc3c05240a19746 0x2dfc12f801d0182 0x14fc00189c10876) (w 0x1f5c5c2825d0d1e 0x1dc43e889470142 0x2e8c3aa87c90e5e 0x18340de8b948007))) (q (q (w 0x16ac2cb85eb1822 0x760ae8bd30926 0x9741c3811b1741 0xf5c63b801d005e) (w 0x2740ee853b148a 0x25e46188bd30072 0x5740c9800d030e 0xc5c2868f172a)) (q (w 0x30c401c809c8007 0xbe006818712f2 0x232428780491321 0x105a024c003094a) (w 0x1f1c54e82c10512 0xed439f409d8ea2 0xcf425583730a7e 0x126412e83870d96)))) (q (q (q (w 0x17ac413806f013a 0x124c2d585010b2e 0x28612889c0813b 0xa24102409d813a) (w 0x1d343e282c11382 0x16ac2408501013a 0x31cc4c840b58926 0x30443068ad50a0a)) (q (w 0x1bc52787648173 0x2e412a84bf067a 0x2b743b7805d0d86 0x165c40d80b50eda) (w 0xc1c10780ac816b 0x2dfc0ee80b90582 0x2d4395871d0e5a 0xc02484930b56))) (q (q (w 0x16fc03788008093 0x2eac3d240ad8106 0x1afa05cc6d31632 0x14fc282873f09ca) (w 0x306412e8ad50956 0x1bc02e82590172 0x17ac05081dd104e 0x310a05cc5971036)) (q (w 0x2cc402e86d11756 0x8f205cc2430172 0x2e605c818d00de 0x2e438e82431349) (w 0x1294024856d015a 0x111c16240498006 0x1cfc28089c1152e 0x1bc24985ab0f42)))))) (q (q (q (q (q (w 0x31410640ad80c6 0x2f4c024819302ba 0x36c39940b98092 0x10dc42940bd8326) (w 0x2f42f789791862 0x20e2528083157e 0xcf41d983c90bdd 0x1cb423f825d0e46)) (q (w 0x2e439581dd0106 0xc024819302ba 0x12641587d08007 0x552041c1dd0d5d) (w 0x94c0318417088e 0x2a7454b84930b56 0x1d3400182a11382 0x552031c72b0f8a))) (q (q (w 0x96404140b98176 0x18c4648b9d041e 0x2eba05dc00f094a 0x3c05d850f07c2) (w 0x83c14980368177 0x77424985ab0106 0x7c05240bd800e 0xb04162853f0512)) (q (w 0x1c64394872d04ba 0x77405e825f013a 0x16ac00182a100c6 0x97200fc0bb0926) (w 0xdcc19e84f304aa 0x24c41e483b10766 0x1db42cb8671175e 0x7c3b78add0e3a)))) (q (q (q (w 0x8aa00fc00f0176 0x401b82bd00ee 0x1c040899b0562 0x600f8003039e) (w 0x76000801d003d 0xd1439980b90215 0x33425584cf0386 0xfc12e821b02a2)) (q (w 0x26c0428c5f1832 0x1c5e981e703ba 0x124c2f5881b0b56 0x574000801d0b2e) (w 0xc150801f0326 0x11441f0838e8003 0x23c42b80550b22 0xa3425288c90a1e))) (q (q (w 0xdc439740038002 0xc608860d1056 0x119400d870e8007 0xdcc4218625049a) (w 0xec41d9891b0116 0x1b4402483c904ce 0x972003c1130f46 0x77404e401d8a7e)) (q (w 0x1740378041000e 0x30443068113093e 0x13dc3238b6f104a 0x774050801c800f) (w 0x1cac38c87290e5a 0x1e0018001000e 0xec41c9834d0015 0xf2405a891b0766))))) (q (q (q (q (w 0x6345d1877113a2 0x1bc3b2805d0d86 0x1c38e80030002 0x17fc24082c48007) (w 0x127c245400796de 0x2e5b788250ba2 0xcc200ec4810159 0x74005817d1242)) (q (w 0x30445b7860d0bfe 0x7e4278400b8006 0x141400b8a9d0512 0x224c16285010582) (w 0x270412c825304a2 0x2dbc2ff87290e32 0x2c3968b850cde 0x1cda005c00b004a))) (q (q (w 0x117c1d783cd00b6 0xcf44f3879d02c6 0x1dd444c83b310e6 0x24c4253805f0792) (w 0x1904608864f0e3a 0x2ebc0e3804109ee 0x3b4005818d0006 0x9406880038016)) (q (w 0xec00180d1051a 0xbc00c89788007 0xec000400b8006 0x3404b817e802f) (w 0xda00ec0190006 0x222400d84a709f6 0xf1c44c83ad18ce 0xe4247827b008e)))) (q (q (q (w 0x30c44bc85ef030e 0xf5c1ec833d02ba 0xa00dc0030326 0x231c580401f832a) (w 0xbe03f8b61048a 0x58c3f38289029d 0x125c19e85430a92 0xf5c0f589fb098e)) (q (w 0x1a4427b86410c62 0x14c08840378926 0xbc5a9807f06be 0x156453a403f830e) (w 0xf5c1bc84970a86 0x124c348801f0e4e 0xfa023c0030326 0x7340e582e10066))) (q (q (w 0x17bc3948719006e 0x11c3938c3112f2 0x64c1e984cb00da 0x1c8c4a6800b04ca) (w 0x7c001872f02ba 0x10dc01380f88067 0x1fc3f78245005e 0x61c0238033005a)) (q (w 0x132c61889790bde 0x2534001800b07a6 0x9e00f872f04ca 0x18e405f84270a61) (w 0xf5c01387330c5a 0x340ae800b0e4e 0x1ca438c80030326 0xec00f894d0e46))))))) (q (q (q (q (q (q (w 0x1c9c2ad80e6804f 0x64c00681130032 0x25e400e83bc805b 0x10dc084401d8006) (w 0x226431080a7006a 0x6c05783c70a9e 0x30c44bc85ef030e 0x7c00e87270006)) (q (w 0x1c41c084448037 0x2fc0638487080a 0x222419e840b0f3a 0x6c253872d0086) (w 0x19040cd871902ba 0x1c9c1eb84f70c8e 0xc0c9801f003a 0xefc19d401b8076))) (q (q (w 0xf4411b86270a4e 0xaa40058a4500d6 0x13242ba88ab09a6 0x66c394871917f6) (w 0x185c27b864104ca 0x304434d868116de 0x64c39984230742 0x9c00d801f0006)) (q (w 0x2e00f872f0962 0xc4bc802d002d 0x230a00bc00b003e 0x276c0918487017e) (w 0x1d401e87270026 0x404181130032 0x68c4bc871902ba 0x13dc323864104ca)))) (q (q (q (w 0x1cac00181930e5e 0x5c1d0801f0016 0x20404340018076 0x108c2ba85590017) (w 0x7c00a40138e66 0x4c00185ef0002 0x25e40008c110d36 0x11400f80030326)) (q (w 0x23542a589de8003 0x402b899300fa 0x4e168882e8007 0x19461980d50f55) (w 0x1d9200ac00100de 0x54020806f0666 0xb4406a40159862 0x5e00080290e66))) (q (q (w 0x5c05580130121 0x543918c310002 0x232c12d80928027 0x2cc5ec8b7f0482) (w 0x4c39581dd0b1a 0x1ca438c8c310002 0x4e00a86dd0e3a 0x1cbc12181b91349)) (q (w 0x1c7400980411746 0x11401d8c31002a 0x277c0088ab48027 0x1cca00ac3c510a2) (w 0x24200bc50f009a 0x6e00080199746 0x6a00ec35511dd 0x9200fc0131496))))) (q (q (q (q (w 0x7c02080ed0666 0x4c49980278076 0x1b8c05b87688053 0x1cca016c03b0666) (w 0xb6016871d02c2 0xa401384390045 0x8e009803b003e 0x1ccc5a7848301e1)) (q (w 0x16436e871d0e56 0x9c2598041078a 0x984009803b0046 0x1040168029003e) (w 0x30c401d8029003e 0xd5c3d14013808a 0x25da00fcb6f00de 0x2ae446980790a26))) (q (q (w 0x8e009800102b6 0x1dca007c03b001d 0x25dc011807906ca 0x8e287800105f6) (w 0x143c02640279752 0xc02080270053 0x17406f86d8804f 0x9c00a80410052)) (q (w 0xa013c00f0046 0x9c00b8041002a 0x24a001c00f0046 0x1ffc16084ab036a) (w 0xec001400f83ba 0x4c00080f68007 0x143c0408590802b 0x8e0ca8002802f)))) (q (q (q (w 0x17b4413803d0245 0x1a8c06380bf067e 0x13345fd88af097a 0x1cac132842303ba) (w 0x2e5401187190782 0xe400a82cd002e 0x17bc039800112f2 0xec001819302ba)) (q (w 0x421b80a88007 0xd9c13c40158026 0x10dc46940179102 0x403080130402) (w 0x3144f580408047 0xd3400b4027815e 0x235c00484370dfe 0x7c00085630026))) (q (q (w 0x443b8551004e 0xa1200bc0150946 0x8c00b4029841a 0x5e00180150946) (w 0xd3401881ed0055 0x440338437021a 0x28c04a876511ae 0x128c00988770aa2)) (q (w 0x463b880010006 0x8e01c846d13e9 0x2202008c0010022 0x4c000843709c6) (w 0x4600b80150022 0x1421a8021009d 0x443b855100a2 0x31401440058026)))))) (q (q (q (q (w 0x5e00a801b0082 0x234c028843507d5 0x4c12188770aa2 0x5c251800100c2) (w 0x5600880150006 0x4c00084371101 0x1200bc0ed09b2 0x4400a80170946)) (q (w 0x90c2df40058006 0x16002871d004a 0x4605780e51751 0x741468005000e) (w 0x2eba003c0b1051a 0x1c3ba80cb003a 0x278a003c28d000a 0x14e200ac06f163a))) (q (q (w 0x132c1e581890b0a 0x17d4460811304b2 0x2c743d5853510da 0x9ec487855900de) (w 0xc25180010572 0x24200bc001004e 0xae413d8017002a 0xc00284a30002)) (q (w 0x12c0044015800e 0xf8c15c801511ae 0x1c25180130002 0x8343ea40098006) (w 0x2402080c501ba 0x2ebc004c005000e 0x117c0348a2a8027 0x235c4038b350ee2)))) (q (q (q (w 0x1ec3b688730026 0x1c00080090eea 0x442374009800a 0x292c00c4011803e) (w 0x1c05880010022 0x292c0764011800a 0x2fc454f4013975e 0x1dc422f808d14fa)) (q (w 0x22414a89e7175e 0x1b0c32780130082 0x1dd43b6805d1822 0x1400380010022) (w 0x400740078012 0x1cac0ee818f0b56 0x97c2d586bd0cea 0x124c353825904b6))) (q (q (w 0x1ccc01289c116fe 0xec00280070e3a 0x8c080809e800b 0x260ca8004800f) (w 0x44bc800d000d 0x140ae8003000a 0x134c15480988003 0x25e40a98b950992)) (q (w 0x304430687290e32 0xc40984910ab2 0x416680090846 0x156400580050326) (w 0xb3421189790922 0xec00281930002 0x8a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h100 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1000 82),Z2174,Z3589⟩,⟨Z405,Z1242,(R u63 Z2401 63),Z3826⟩,⟨Z594,(R u95 Z1484 95),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨(R u95 Z753 95),Z1872,(R (R Z3120 u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z116 65),Z1057,(R u48 Z2224 48),Z3639⟩,⟨(R u65 Z450 65),Z1288,Z2525,Z3862⟩,⟨Z633,(R u127 (R u95 Z1592 95) 127),Z2878,Z3967⟩,⟨(R u48 (R u32 Z796 32) 48),Z1958,Z3323,Z4106⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1109 82),Z2285,Z3722⟩,⟨Z529,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨Z659,Z1764,Z2932,Z3994⟩,⟨(R u18 Z891 18),(R u48 Z2031 48),Z3434,Z4129⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),(R u23 Z1189 23),(R u48 Z2330 48),Z3787⟩,⟨Z551,Z1440,Z2682,Z3921⟩,⟨Z706,(R u100 (R u98 Z1828 98) 100),(R Z2991 u62 62),Z4034⟩,⟨Z937,Z2088,Z3517,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1010 82),(R Z2195 u59 59),Z3602⟩,⟨(R u1 Z420 1),Z1251,(R u48 Z2450 48),Z3830⟩,⟨Z613,(R u32 Z1501 32),Z2757,Z3950⟩,⟨Z778,Z1894,(R u126 Z3223 126),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R Z1070 u87 87),(R u48 Z2235 48),Z3651⟩,⟨Z497,(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z639,(R u32 Z1620 32),(R (R Z2884 u55 55) u64 64),Z3973⟩,⟨Z808,(R Z1979 u55 55),Z3328,Z4111⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),(R Z2300 u61 61),Z3745⟩,⟨Z533,(R u95 Z1368 95),(R (R Z2646 u119 119) u123 123),Z3906⟩,⟨Z665,(R u100 Z1777 100),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨(R u82 Z903 82),Z2047,Z3460,Z4145⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),(R u32 Z1197 32),(R u48 Z2344 48),Z3794⟩,⟨Z557,(R Z1445 u96 96),(R u100 Z2693 100),Z3928⟩,⟨Z717,(R u100 (R u98 Z1838 98) 100),(R u126 Z3004 126),Z4040⟩,⟨Z963,Z2109,Z3539,Z963⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u23 Z1025 23),Z2211,Z3616⟩,⟨(R u1 Z426 1),Z1265,(R (R u48 Z2459 48) u64 64),Z3837⟩,⟨Z617,(R Z1525 u62 62),Z2783,Z3956⟩,⟨(R u48 Z784 48),(R (R Z1901 u97 97) u102 102),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4087⟩⟩,⟨⟨(R u100 Z176 100),(R u18 Z1083 18),(R u100 Z2257 100),Z3686⟩,⟨Z513,(R u82 Z1323 82),Z2594,Z3883⟩,⟨Z650,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3339,Z4118⟩⟩,⟨⟨Z247,(R u23 (R u7 Z1132 7) 23),Z2311,Z3760⟩,⟨Z542,(R u95 Z1384 95),Z2656,Z3912⟩,⟨Z670,(R u100 Z1781 100),(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2067,Z3467,Z4154⟩⟩,⟨⟨(R u7 Z322 7),Z1227,(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z562,Z1455,(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨Z721,(R u100 Z1850 100),(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨Z970,(R Z2116 u97 97),Z3559,Z970⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u23 Z1038 23),(R Z2220 u123 123),Z3620⟩,⟨(R u65 Z443 65),Z1280,Z2499,Z3854⟩,⟨Z628,(R u126 Z1535 126),Z2859,Z3961⟩,⟨(R u48 Z792 48),(R u34 Z1911 34),Z3317,Z4097⟩⟩,⟨⟨Z194,Z1100,(R (R Z2272 u106 106) u112 112),Z3704⟩,⟨Z522,(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2013 48),Z3422,Z4122⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1182,(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z546,Z1428,Z2678,Z3916⟩,⟨Z702,Z1791,Z2965,Z4011⟩,⟨Z926,Z2077,Z3495,Z4159⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1233 u87 87) u96 96),(R u63 Z2394 63),Z3813⟩,⟨(R Z588 u28 28),(R (R Z1473 u31 31) u61 61),Z2736,Z3938⟩,⟨(R u7 Z726 7),Z1860,Z3111,Z4053⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3575,(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1007 82),Z2185,Z3591⟩,⟨Z406,Z1245,(R u63 Z2402 63),Z3827⟩,⟨Z595,(R u95 Z1485 95),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R u95 Z756 95),Z1875,(R (R Z3122 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z117 65),Z1058,(R u48 Z2229 48),Z3641⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),(R (R Z2537 u97 97) u114 114),Z3864⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),(R (R Z2880 u55 55) u64 64),Z3969⟩,⟨(R u48 (R u32 Z797 32) 48),Z1959,Z3324,Z4108⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1113 82),Z2294,Z3733⟩,⟨Z530,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z660,Z1765,(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2034 u36 36),Z3437,Z4131⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),(R u32 (R u23 Z1190 23) 32),(R u48 Z2331 48),Z3789⟩,⟨Z554,(R Z1441 u96 96),(R u100 Z2690 100),Z3923⟩,⟨Z707,(R u100 (R u98 Z1829 98) 100),(R u126 Z2992 126),Z4036⟩,⟨Z941,Z2102,Z3524,Z941⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1011 82),(R Z2196 u59 59),Z3613⟩,⟨(R u1 Z421 1),Z1254,(R u48 Z2453 48),Z3831⟩,⟨Z614,(R u32 Z1502 32),(R Z2778 u62 62),Z3951⟩,⟨(R u32 Z780 32),Z1898,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4079⟩⟩,⟨⟨(R Z139 u71 71),(R Z1072 u87 87),(R u48 Z2236 48),Z3670⟩,⟨(R (R Z509 u66 66) u106 106),(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z645,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2897,Z3975⟩,⟨Z814,Z1985,Z3333,Z4112⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),(R Z2302 u61 61),Z3747⟩,⟨Z534,Z1369,Z2647,Z3907⟩,⟨Z667,(R u100 Z1778 100),Z2946,Z4003⟩,⟨(R u82 Z906 82),(R u100 Z2056 100),Z3462,Z4147⟩⟩,⟨⟨(R u7 Z318 7),(R u32 Z1200 32),(R Z2354 u62 62),Z3800⟩,⟨Z558,Z1447,Z2700,Z3929⟩,⟨Z718,(R u100 (R u98 Z1839 98) 100),(R (R Z3015 u106 106) u114 114),Z4042⟩,⟨(R Z964 u87 87),(R (R Z2112 u97 97) u106 106),Z3540,(R Z964 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1027 23),(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨(R u65 Z437 65),Z1268,(R (R u48 Z2460 48) u64 64),Z3847⟩,⟨Z618,Z1532,(R u126 Z2788 126),Z3957⟩,⟨(R u48 Z786 48),(R (R Z1903 u97 97) u102 102),(R u126 (R Z3228 u125 125) 126),Z4091⟩⟩,⟨⟨Z184,(R u18 Z1087 18),(R u100 Z2258 100),Z3689⟩,⟨Z515,(R u82 Z1325 82),Z2597,Z3884⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3341,Z4119⟩⟩,⟨⟨Z275,(R u23 (R u7 Z1135 7) 23),Z2320,Z3761⟩,⟨Z543,(R Z1391 u123 123),Z2665,Z3913⟩,⟨Z671,(R u100 Z1782 100),(R (R Z2960 u123 123) u125 125),Z4008⟩,⟨Z917,Z2070,Z3488,Z4155⟩⟩,⟨⟨Z353,(R (R Z1229 u87 87) u96 96),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨Z722,Z1852,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4047⟩,⟨(R u18 Z971 18),(R u34 Z2119 34),Z3560,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u23 Z1039 23),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨(R u65 Z446 65),Z1282,Z2511,Z3858⟩,⟨Z630,(R u126 Z1536 126),Z2871,Z3962⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1916 34),Z3318,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1103 82),Z2276,Z3716⟩,⟨Z524,(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z656,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2912,Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2019 48),Z3427,Z4125⟩⟩,⟨⟨(R u7 Z302 7),(R u32 (R u23 Z1184 23) 32),(R Z2327 u125 125),Z3765⟩,⟨Z547,Z1429,(R u100 Z2679 100),Z3918⟩,⟨Z703,Z1792,Z2968,Z4012⟩,⟨(R u23 Z934 23),Z2080,Z3496,Z4160⟩⟩,⟨⟨(R Z402 u71 71),Z1235,(R u63 Z2396 63),Z3816⟩,⟨(R Z590 u28 28),(R u95 Z1474 95),Z2745,Z3940⟩,⟨(R u7 Z729 7),Z1866,Z3113,Z4054⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3577,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R Z2191 u59 59),Z3595⟩,⟨(R u1 Z411 1),Z1247,(R u48 Z2446 48),Z3828⟩,⟨Z597,(R Z1498 u125 125),Z2753,Z3947⟩,⟨(R (R Z772 u71 71) u111 111),Z1892,(R u126 Z3220 126),Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1059,(R u48 Z2230 48),Z3642⟩,⟨Z455,(R u18 Z1297 18),(R (R Z2538 u97 97) u114 114),Z3866⟩,⟨Z637,(R u127 (R u95 Z1598 95) 127),(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨Z804,(R u7 Z1962 7),Z3325,Z4109⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1114 82),(R Z2297 u61 61),Z3735⟩,⟨Z531,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2644 u123 123),Z3902⟩,⟨Z663,Z1766,(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨(R u82 Z901 82),(R u100 Z2043 100),Z3439,Z4141⟩⟩,⟨⟨(R u7 Z315 7),(R u32 (R u23 Z1191 23) 32),(R u48 Z2333 48),Z3792⟩,⟨Z555,(R Z1442 u96 96),Z2691,Z3924⟩,⟨Z715,(R u100 (R u98 Z1836 98) 100),Z2995,Z4038⟩,⟨Z951,Z2103,Z3531,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1021,Z2198,Z3614⟩,⟨(R u1 Z423 1),Z1259,(R (R u48 Z2456 48) u64 64),Z3833⟩,⟨Z615,(R u32 Z1503 32),(R Z2779 u62 62),Z3953⟩,⟨(R u48 Z781 48),(R (R Z1899 u97 97) u102 102),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4081⟩⟩,⟨⟨Z172,Z1076,Z2239,Z3680⟩,⟨(R (R Z510 u66 66) u106 106),(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z646,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2898,Z3976⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3335,Z4114⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),Z2307,Z3756⟩,⟨Z539,Z1370,Z2652,Z3908⟩,⟨Z668,(R u100 Z1779 100),Z2948,Z4005⟩,⟨(R u82 Z907 82),Z2064,Z3463,Z4149⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R u32 Z1202 32),(R u126 Z2365 126),Z3801⟩,⟨Z559,Z1452,(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z719,(R u100 (R u98 Z1840 98) 100),Z3071,Z4044⟩,⟨(R Z965 u87 87),(R (R Z2114 u97 97) u106 106),Z3543,(R Z965 u87 87)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1032,(R Z2218 u111 111),Z3618⟩,⟨(R u65 Z440 65),Z1271,(R (R u48 Z2461 48) u64 64),Z3848⟩,⟨Z621,(R u126 Z1533 126),(R u126 Z2794 126),Z3958⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1906 34),(R (R u126 Z3229 126) u128 128),Z4093⟩⟩,⟨⟨(R u100 Z185 100),(R u18 Z1089 18),Z2259,Z3690⟩,⟨Z518,(R u82 Z1328 82),Z2598,Z3885⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3382,Z4120⟩⟩,⟨⟨Z281,(R u23 (R u7 Z1141 7) 23),(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z544,Z1423,(R Z2670 u36 36),Z3914⟩,⟨Z690,Z1789,(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨(R u23 Z922 23),Z2074,Z3489,Z4156⟩⟩,⟨⟨(R u7 Z362 7),(R (R Z1230 u87 87) u96 96),(R u63 (R u48 Z2390 48) 63),Z3809⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2732,Z3936⟩,⟨Z723,Z1854,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4048⟩,⟨(R u18 Z974 18),(R u34 Z2122 34),Z3572,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1043,(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R u65 Z447 65),Z1285,Z2512,Z3860⟩,⟨Z631,(R u126 Z1545 126),Z2872,Z3964⟩,⟨(R u32 Z794 32),(R u34 Z1917 34),Z3319,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1107 82),Z2281,Z3718⟩,⟨Z525,(R u82 Z1334 82),(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨Z657,Z1746,Z2921,Z3989⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2020 48),Z3428,Z4127⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),(R u23 Z1186 23),(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z548,Z1430,Z2680,Z3919⟩,⟨Z704,(R u100 (R u98 Z1826 98) 100),Z2969,Z4013⟩,⟨(R u23 Z935 23),Z2083,Z3498,Z4162⟩⟩,⟨⟨(R Z403 u71 71),Z1236,(R u63 Z2398 63),Z3817⟩,⟨Z592,(R u95 Z1475 95),(R (R Z2747 u119 119) u125 125),Z3941⟩,⟨(R u7 Z735 7),Z1867,(R (R Z3118 u123 123) u128 128),Z4055⟩,⟨(R u82 Z998 82),(R u34 Z2135 34),Z3578,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R Z2193 u59 59),Z3596⟩,⟨(R u1 Z417 1),Z1248,(R u48 Z2448 48),Z3829⟩,⟨Z612,Z1500,Z2756,Z3949⟩,⟨Z777,Z1893,(R u126 Z3222 126),Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1069,Z2233,Z3644⟩,⟨Z486,(R u18 Z1305 18),(R (R Z2539 u97 97) u114 114),Z3868⟩,⟨Z638,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2883 u55 55) u64 64),Z3971⟩,⟨Z805,(R u7 Z1965 7),Z3327,Z4110⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1115 82),(R Z2299 u61 61),Z3739⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨Z664,(R Z1769 u36 36),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u82 Z902 82),(R u100 Z2044 100),Z3445,Z4143⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R u23 Z1192 23),(R u48 Z2342 48),Z3793⟩,⟨Z556,(R Z1443 u96 96),(R u100 Z2692 100),Z3926⟩,⟨Z716,(R u100 (R u98 Z1837 98) 100),(R u126 Z2998 126),Z4039⟩,⟨Z952,Z2106,Z3536,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,Z2200,Z3615⟩,⟨(R u1 Z424 1),Z1260,(R (R u48 Z2458 48) u64 64),Z3835⟩,⟨Z616,(R u32 Z1512 32),(R u126 Z2781 126),Z3955⟩,⟨(R u32 Z783 32),(R (R Z1900 u97 97) u102 102),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4083⟩⟩,⟨⟨Z173,(R u18 Z1081 18),(R u48 Z2242 48),Z3684⟩,⟨Z512,(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z648,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2904,Z3977⟩,⟨Z830,(R (R Z2006 u71 71) u111 111),Z3337,Z4116⟩⟩,⟨⟨(R Z244 u71 71),(R u23 Z1130 23),Z2309,Z3758⟩,⟨Z541,(R u95 Z1372 95),Z2654,Z3910⟩,⟨Z669,(R u100 Z1780 100),Z2958,Z4006⟩,⟨(R u82 Z910 82),Z2065,Z3465,Z4153⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),Z1224,(R (R (R Z2377 u102 102) u106 106) u112 112),Z3803⟩,⟨Z560,Z1453,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨Z720,(R u100 (R u98 Z1841 98) 100),Z3085,Z4045⟩,⟨(R Z966 u87 87),(R (R Z2115 u97 97) u106 106),Z3553,(R Z966 u87 87)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u23 Z1037 23),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨(R u65 Z441 65),Z1277,Z2488,Z3849⟩,⟨Z622,Z1534,(R (R Z2802 u102 102) u114 114),Z3959⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4095⟩⟩,⟨⟨(R u100 Z187 100),(R u18 Z1094 18),(R u100 Z2269 100),Z3697⟩,⟨Z519,(R u82 Z1329 82),Z2604,Z3886⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3384,Z4121⟩⟩,⟨⟨Z287,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z545,Z1424,(R Z2673 u36 36),Z3915⟩,⟨Z701,Z1790,(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨(R u23 Z924 23),Z2076,Z3493,Z4158⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1232 u87 87) u96 96),(R u63 (R u48 Z2392 48) 63),Z3810⟩,⟨Z572,(R (R Z1471 u31 31) u61 61),Z2733,Z3937⟩,⟨Z724,Z1855,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4051⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3574,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1048,Z2223,Z3635⟩,⟨(R u65 Z449 65),Z1286,Z2513,Z3861⟩,⟨Z632,(R u126 Z1546 126),Z2875,Z3965⟩,⟨(R u48 Z795 48),(R u34 Z1922 34),Z3321,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1108 82),Z2283,Z3719⟩,⟨Z528,Z1341,(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨Z658,Z1763,Z2922,Z3993⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2025 48),Z3432,Z4128⟩⟩,⟨⟨(R u7 Z309 7),(R u32 (R u23 Z1187 23) 32),Z2329,Z3784⟩,⟨Z550,Z1436,(R u100 Z2681 100),Z3920⟩,⟨Z705,(R u100 (R u98 Z1827 98) 100),(R Z2990 u62 62),Z4014⟩,⟨(R u23 Z936 23),Z2086,Z3505,Z4163⟩⟩,⟨⟨(R Z404 u71 71),Z1239,(R u63 Z2399 63),Z3823⟩,⟨Z593,Z1481,(R (R Z2748 u119 119) u125 125),Z3942⟩,⟨(R Z747 u31 31),Z1868,(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨(R u82 Z999 82),Z2170,Z3579,(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
