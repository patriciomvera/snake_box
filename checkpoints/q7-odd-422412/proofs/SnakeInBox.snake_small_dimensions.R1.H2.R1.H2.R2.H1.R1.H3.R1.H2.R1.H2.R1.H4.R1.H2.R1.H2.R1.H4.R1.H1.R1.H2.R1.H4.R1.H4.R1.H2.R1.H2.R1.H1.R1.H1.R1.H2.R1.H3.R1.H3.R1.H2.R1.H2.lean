import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874405) (lf 155655) (lf 155655)) (lf 7181131819) (lf 50033618231379) (lf 3211543)) (node (lf 936836693155217544) (lf 133603213598867) (lf 136903762043081) (lf 3424599)) (node (lf 84122774184073) (lf 12685058205) (lf 128108608643239) (lf 102264245534736)) (node (lf 2214846489) (lf 58829979639883) (lf 132506990739664) (lf 14362632278))) (node (node (lf 13355786375) (lf 3288702989) (lf 981902380739747986) (lf 3162407)) (node (lf 14161207443) (lf 1098981675319574676) (lf 14698504347) (lf 3309923)) (node (lf 50029859659787) (lf 630857) (lf 132506789404841) (lf 102264782405656)) (node (lf 319523) (lf 1053955576194228362) (lf 134156727763122) (lf 113261912113206))) (node (node (lf 614411) (lf 166029477363750) (lf 2007253) (lf 3309881)) (node (lf 47830836387863) (lf 991285) (lf 6376087631) (lf 3342701)) (node (lf 102815008776331) (lf 113812943986823) (lf 130307900334283) (lf 10469531676)) (node (lf 98967590600866) (lf 1695823) (lf 2039929) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 1466419) (lf 118761685827734) (lf 3227973)) (node (lf 118208171548823) (lf 103916399648939) (lf 133606435250403) (lf 3187075)) (node (lf 12684861595) (lf 7047094345) (lf 15906726093) (lf 117658348077086)) (node (lf 7046766631) (lf 7583965263) (lf 3162371) (lf 131955220676686)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 50033618214931) (lf 3522845)) (node (lf 1204243) (lf 1482805) (lf 136903761928345) (lf 3211609)) (node (lf 972865490711134356) (lf 1532063) (lf 127558852821158) (lf 119856431841296)) (node (lf 2214830097) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 15435874339))) (node (node (lf 891803995751907463) (lf 11879686315) (lf 1744981) (lf 3309867)) (node (lf 7748434236364146507923) (lf 3691307031) (lf 14698586269) (lf 3457383)) (node (lf 85231410240267290920763402) (lf 1745097) (lf 136905372803241) (lf 119856968712216)) (node (lf 1368227) (lf 7315497035) (lf 66528306159669) (lf 126456051843126))) (node (node (lf 11476770955) (lf 401425) (lf 48934106587159) (lf 3506491)) (node (lf 47832446984211) (lf 11511308763640348606488) (lf 6375989279) (lf 3482023)) (node (lf 120409073868939) (lf 127008023109831) (lf 129758144512170) (lf 10469810204)) (node (lf 3691307015) (lf 114912858300615) (lf 136905641238745) (lf 14362001475))) (node (node (lf 647185) (lf 63225475784723) (lf 5973401673) (lf 3293511)) (node (lf 118208171532435) (lf 1548349) (lf 827491) (lf 3383707)) (node (lf 1302559) (lf 15638012103) (lf 16175177901) (lf 128653464518686)) (node (lf 11879653543) (lf 7583965201) (lf 3260675) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 136354877866086) (lf 89070240874630) (lf 89070240874630)) (lf 837764100167843978) (lf 133605092925651) (lf 3490079)) (node (lf 5570224147) (lf 499765) (lf 1794139) (lf 3318163)) (node (lf 1269787) (lf 499745) (lf 66528037642343) (lf 131951059927056)) (node (lf 270361) (lf 129207314784459) (lf 1666395641519816754) (lf 16107044899))) (node (node (lf 110511187370119) (lf 12685025453) (lf 5973385237) (lf 3457327)) (node (lf 99516339658901) (lf 100617260679318) (lf 1745053) (lf 3342697)) (node (lf 120407194837147) (lf 56630151028807) (lf 1117020816129196200) (lf 131951596797976)) (node (lf 368681) (lf 1679563) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 13624500363) (lf 7583703081) (lf 12617996333166656798742) (lf 3350935)) (node (lf 47832446984199) (lf 33539064422427) (lf 193520355377184) (lf 3424627)) (node (lf 8043618171440365453450) (lf 963883583378350214) (lf 1941613) (lf 133051376877596)) (node (lf 100616656707719) (lf 13960339658) (lf 136905574121688) (lf 16107044931))) (node (node (lf 253959) (lf 63225878437907) (lf 8120901717) (lf 3293515)) (node (lf 118209782210711) (lf 4094074909) (lf 1892455) (lf 3506559)) (node (lf 10805829787) (lf 14027399305) (lf 62129722695729) (lf 12214255651)) (node (lf 15637815465) (lf 132505178595529) (lf 3449251) (lf 133055269191766)))) (node (node (node (node (lf 581639) (lf 133057014022256) (lf 581639) (lf 581639)) (lf 3288703019) (lf 133605361377491) (lf 3227941)) (node (lf 10403094675) (lf 12685058227) (lf 1558297154224209946) (lf 3490145)) (node (lf 50031738724379) (lf 581699) (lf 108807751456828358694338600) (lf 86871619387416)) (node (lf 88521357598865) (lf 129206509461643) (lf 134706483585203) (lf 16643981347))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 14295916693) (lf 3277107)) (node (lf 1237015) (lf 991287) (lf 778327) (lf 3506539)) (node (lf 120407060603019) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 10469269532)) (node (lf 1482915) (lf 15906513101) (lf 16712114389) (lf 119859250413626))) (node (node (lf 95117487743115) (lf 97318323159184) (lf 118211661586583) (lf 3522881)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 63229100089443) (lf 3252619)) (node (lf 10478020867438799962124) (lf 5436416071) (lf 13429734148748914294828) (lf 100066161770526)) (node (lf 819747502366670982) (lf 5436465229) (lf 2007229) (lf 119860592590926))) (node (node (lf 9961593097067841011718) (lf 133602945179827) (lf 8120901657) (lf 3490127)) (node (lf 7896026202252887867526) (lf 12685107381) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 1318945) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 1335363)) (node (lf 3959791659) (lf 132505178546321) (lf 3383707) (lf 128657491050586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7181000715) (lf 63228026200147) (lf 3277079)) (node (lf 936845489248239752) (lf 6863008549520194945170) (lf 119311441666201) (lf 3473751)) (node (lf 119307280507017) (lf 12684992669) (lf 128108608413863) (lf 9664225296)) (node (lf 2214846481) (lf 50033081278475) (lf 132506990739632) (lf 14630469667))) (node (node (lf 11208417415) (lf 7315267629) (lf 1089988771796639890) (lf 3211559)) (node (lf 12013756563) (lf 1499191) (lf 120410684874907) (lf 3342691)) (node (lf 50031738740763) (lf 696397) (lf 136904835915977) (lf 10201096216)) (node (lf 352291) (lf 1053962173263995018) (lf 133605831098546) (lf 117659958689846))) (node (node (lf 2885902347) (lf 1450033) (lf 1745045) (lf 3359035)) (node (lf 47832447000599) (lf 335897) (lf 6376087583) (lf 3285391)) (node (lf 120407194820747) (lf 127008023060679) (lf 130307900137643) (lf 113260167282716)) (node (lf 1368103) (lf 44535523139655) (lf 8121131097) (lf 133053390143546))) (node (node (lf 112711552868493) (lf 32439284441139) (lf 118211594469526) (lf 3293509)) (node (lf 100615582834823) (lf 103916399583387) (lf 128658297348258) (lf 3219847)) (node (lf 10537312397) (lf 7047159881) (lf 15906726061) (lf 119857371365406)) (node (lf 401449) (lf 5436465169) (lf 3187075) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 63227757748243) (lf 3359007)) (node (lf 5570207763) (lf 434227) (lf 1117012018962530504) (lf 3359067)) (node (lf 972861642219094152) (lf 1499295) (lf 127558852591782) (lf 9664503824)) (node (lf 2214830097) (lf 120410416455883) (lf 1990771) (lf 15436374118))) (node (node (lf 84122371432583) (lf 12684992683) (lf 5973385299) (lf 3457325)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 1794253) (lf 3539303)) (node (lf 85232590831888008332066826) (lf 1745101) (lf 132506789159081) (lf 10201374744)) (node (lf 1400995) (lf 7315529805) (lf 13724904574675183108148) (lf 128655075131446))) (node (node (lf 13624254603) (lf 925745) (lf 47834326425623) (lf 3522875)) (node (lf 30238650327047) (lf 1531963) (lf 5973352481) (lf 3506545)) (node (lf 6862900449933387776138) (lf 118211393151111) (lf 129758144315562) (lf 126454307012636)) (node (lf 6912663591) (lf 114363102478534) (lf 136905574121688) (lf 14630469699))) (node (node (lf 253963) (lf 32439284424723) (lf 8120901719) (lf 3342663)) (node (lf 118209782145171) (lf 4094124085) (lf 860261) (lf 3408255)) (node (lf 2214846491) (lf 13490512009) (lf 132507057627309) (lf 131951999451166)) (node (lf 11342766217) (lf 101553901283135817486237712) (lf 3293443) (lf 126458199326806)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 1053936882281627786) (lf 118211795902611) (lf 3522847)) (node (lf 3422773267) (lf 434197) (lf 50033349713947) (lf 3375457)) (node (lf 17044376608787) (lf 4094042145) (lf 62129454243913) (lf 133050571571216)) (node (lf 270353) (lf 129206375243915) (lf 1666395641519685682) (lf 16107462768))) (node (node (lf 92919001391241) (lf 11879686285) (lf 14564368595) (lf 3506479)) (node (lf 117108525703317) (lf 450613) (lf 1679517) (lf 3359083)) (node (lf 102814874558611) (lf 56630687948871) (lf 1117024664621220008) (lf 133051108442136)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 136905641320629) (lf 12482797626))) (node (node (lf 909820593553113227) (lf 7583703057) (lf 12617996332616565440534) (lf 3375425)) (node (lf 84022336846697872777953286) (lf 11584825526706189451290) (lf 1585318751787155488) (lf 3277173)) (node (lf 8043618172539877081226) (lf 1035941177416278150) (lf 62129722712141) (lf 136349911810076)) (node (lf 127005875314855) (lf 13960339654) (lf 16712007896) (lf 16241279043))) (node (node (lf 5301854215) (lf 92484965266054652776169490) (lf 5973385241) (lf 3342667)) (node (lf 118209782145159) (lf 4094009373) (lf 57731273482279) (lf 3539327)) (node (lf 10805829783) (lf 15638143177) (lf 1657386792527921232) (lf 12215148598)) (node (lf 15637749897) (lf 114912858284177) (lf 3482023) (lf 136353804124246)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 120410953375891) (lf 3260709)) (node (lf 14161191059) (lf 12148170901) (lf 12765570287405265141786) (lf 3514795)) (node (lf 32437673615379) (lf 614467) (lf 108807751488355205353373736) (lf 10200834072)) (node (lf 88521223381137) (lf 129207314768011) (lf 133605898215603) (lf 16644333688))) (node (node (lf 1138699) (lf 401451) (lf 1777877) (lf 3309875)) (node (lf 17044108140563) (lf 8120623145) (lf 778319) (lf 3178861)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 10940022812)) (node (lf 1417385) (lf 14027432077) (lf 16712114357) (lf 12483076154))) (node (node (lf 112709673787531) (lf 131953275011240) (lf 118761685926086) (lf 3547567)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 10805813403) (lf 5973286983) (lf 16175177963) (lf 102265185058846)) (node (lf 1035920284480454790) (lf 62127843434573) (lf 1941693) (lf 13825253454))) (node (node (lf 1187857) (lf 102816485367955) (lf 103972048106303450790821912) (lf 3178833)) (node (lf 7896026205551422750854) (lf 103916399599773) (lf 1612345848116068390) (lf 9663963152)) (node (lf 2214846493) (lf 1663051) (lf 132507057856721) (lf 13825064995)) (node (lf 7181017131) (lf 941365585509941392) (lf 3162383) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 63227623530515) (lf 3244315)) (node (lf 936845490254913676) (lf 8929043885775664726162) (lf 136903762043033) (lf 3490135)) (node (lf 720660063086346376) (lf 851282596235411612) (lf 127008828350631) (lf 113259361976336)) (node (lf 270367) (lf 58829979607051) (lf 132506990543024) (lf 14631067738))) (node (node (lf 13355901063) (lf 7315365933) (lf 1089990970819895442) (lf 3162411)) (node (lf 14161240211) (lf 3691405351) (lf 120410617757850) (lf 3359079)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 136904835915945) (lf 113259898847256)) (node (lf 417827) (lf 1679437) (lf 2007157) (lf 119858981978166))) (node (node (lf 5033385995) (lf 401453) (lf 16443416725) (lf 3391803)) (node (lf 30238650327059) (lf 991273) (lf 6376054863) (lf 3375473)) (node (lf 120409073901723) (lf 118210990497927) (lf 129207851638955) (lf 117658213859356)) (node (lf 3691323431) (lf 5436465227) (lf 8121032793) (lf 136351925076026))) (node (node (lf 253969) (lf 63225610018867) (lf 1777753) (lf 3342661)) (node (lf 118207768879239) (lf 12550824107) (lf 133056343859362) (lf 3416479)) (node (lf 12684861589) (lf 14027399367) (lf 130307900154029) (lf 10604027934)) (node (lf 7046832169) (lf 7583965261) (lf 3195139) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 131956831289446) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 63228026183699) (lf 3408159)) (node (lf 1812127763) (lf 4094074931) (lf 977398781112287384) (lf 3391835)) (node (lf 972865490711134344) (lf 12483739806) (lf 127008761233574) (lf 126453501706256)) (node (lf 270365) (lf 129206509478091) (lf 63228563054643) (lf 15704342563))) (node (node (lf 92918464454791) (lf 11611234445) (lf 7852433491) (lf 3359023)) (node (lf 86321931657363) (lf 12282388631) (lf 14698520733) (lf 3178857)) (node (lf 87421711769747) (lf 14228750536) (lf 136904835670185) (lf 126454038577176)) (node (lf 1466531) (lf 5436448781) (lf 13724918087123332661300) (lf 131953610063926))) (node (node (lf 11476885643) (lf 7583703057) (lf 12617996333166656897094) (lf 3277117)) (node (lf 47830836371463) (lf 33539064487979) (lf 193520355442768) (lf 3359091)) (node (lf 8043618172539944263826) (lf 127007486173319) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 6912532487) (lf 114363102478534) (lf 16712106216) (lf 15435874371))) (node (node (lf 5301854219) (lf 63225878470707) (lf 5973401625) (lf 3162443)) (node (lf 100615985488007) (lf 4094124077) (lf 893029) (lf 3441023)) (node (lf 2080595991) (lf 14564335817) (lf 1080994218401956012) (lf 133051511095326)) (node (lf 15637749927) (lf 132505178595533) (lf 3326211) (lf 128657222615126)))) (node (node (node (node (lf 188423) (lf 133056611369066) (lf 188423) (lf 188423)) (lf 1053944578863022218) (lf 133605361361107) (lf 3178789)) (node (lf 5570256915) (lf 958517) (lf 1558297154224275530) (lf 3440993)) (node (lf 32437673631771) (lf 401441) (lf 62129454243881) (lf 136349106503696)) (node (lf 88521357631641) (lf 129207314800843) (lf 1666395090623021106) (lf 16241279011))) (node (node (lf 110511187435657) (lf 15906250925) (lf 1745107) (lf 3522863)) (node (lf 954862087250813074) (lf 450601) (lf 119860996178076) (lf 3391851)) (node (lf 120407060603027) (lf 47834057990151) (lf 1925227) (lf 136349643374616)) (node (lf 1384611) (lf 13758980237) (lf 16443662549) (lf 113262180548666))) (node (node (lf 1155085) (lf 132503030833297) (lf 119311441748167) (lf 3473729)) (node (lf 84023517546404981246148614) (lf 1414163272303001642) (lf 193519952724000) (lf 3309941)) (node (lf 1286173) (lf 1035945575462789254) (lf 62129722712109) (lf 10603487262)) (node (lf 127004935774343) (lf 13893189830) (lf 136905574121688) (lf 16643981379))) (node (node (lf 647175) (lf 92487031301390908245950482) (lf 8120901705) (lf 3359055)) (node (lf 6715326495144419672198) (lf 11658617006051033448476) (lf 57731273252903) (lf 83572547584016)) (node (lf 10671579287) (lf 14564270217) (lf 1657386792527921200) (lf 12482723875)) (node (lf 1044931881915957384) (lf 132505178595473) (lf 3514795) (lf 14630559834)))) (node (node (node (node (lf 10134560903) (lf 136355683172466) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 133605092909203) (lf 3309861)) (node (lf 10403111059) (lf 16443154611) (lf 14698569931) (lf 3539297)) (node (lf 50029859659795) (lf 680003) (lf 136905372803303) (lf 10939990040)) (node (lf 88521290514584) (lf 1053962173398221003) (lf 134156727894226) (lf 102266795671606))) (node (node (lf 221195) (lf 401447) (lf 16443449557) (lf 3424567)) (node (lf 17044108140551) (lf 8120623129) (lf 778271) (lf 3244397)) (node (lf 102815008776339) (lf 118211393167559) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 1482921) (lf 1941709) (lf 16443416757) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 131953275011216) (lf 972895731106496662) (lf 3178821)) (node (lf 87421443301511) (lf 12685107379) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 10537361557) (lf 7047028807) (lf 132507057873101) (lf 10603749406)) (node (lf 1384489) (lf 5436465225) (lf 16376496316) (lf 126457662455886))) (node (node (lf 5436088337) (lf 133603213615283) (lf 136903762043093) (lf 3359063)) (node (lf 1253401) (lf 12685107373) (lf 1612345298024710182) (lf 10939924496)) (node (lf 2214846493) (lf 50033081294923) (lf 132507057856689) (lf 13825761358)) (node (lf 58827831877675) (lf 1080978823225868432) (lf 3211535) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 63228026216531) (lf 3490077)) (node (lf 936845490254913672) (lf 8929061900174174208146) (lf 136903762026649) (lf 3178841)) (node (lf 7969714099905612644488) (lf 1532087) (lf 127558852821190) (lf 117657408552976)) (node (lf 2214830105) (lf 99739700883462732043010058) (lf 132506722107568) (lf 1335397))) (node (node (lf 13356032135) (lf 90673421238059478307651596) (lf 1089990970954113170) (lf 3244331)) (node (lf 14161436819) (lf 3691405335) (lf 1794261) (lf 3424615)) (node (lf 50031738707979) (lf 1679561) (lf 136905372803273) (lf 117657945423896)) (node (lf 811043) (lf 5436448843) (lf 66528306159701) (lf 12214640694))) (node (node (lf 10403029131) (lf 401449) (lf 1761367) (lf 3473723)) (node (lf 47830836371475) (lf 991257) (lf 6376054815) (lf 3457393)) (node (lf 120409073868947) (lf 127007083520135) (lf 129758144512202) (lf 119857237147676)) (node (lf 6912548903) (lf 12322848423588720623686) (lf 1693419988130267224) (lf 13825065027))) (node (node (lf 5301854225) (lf 63225878454323) (lf 5973401685) (lf 3211591)) (node (lf 118209782161559) (lf 846779546229620890) (lf 133056612294818) (lf 3359103)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 16175177933) (lf 126454441230366)) (node (lf 860201) (lf 7583965257) (lf 3227907) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 133056342933606) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 120410953392339) (lf 3440927)) (node (lf 3422740499) (lf 7852171315) (lf 1117012018828214424) (lf 3490139)) (node (lf 972865490711117960) (lf 499761) (lf 1908841) (lf 128652524994576)) (node (lf 2214797329) (lf 113813212455051) (lf 1666395641519816786) (lf 15704809578))) (node (node (lf 92919001325703) (lf 15906218155) (lf 7852466261) (lf 3440943)) (node (lf 117108257235091) (lf 12282290327) (lf 1794205) (lf 3309929)) (node (lf 87421711769739) (lf 1630279) (lf 1080992019110232232) (lf 128653061865496)) (node (lf 1859747) (lf 14027432139) (lf 16712114419) (lf 133053121708086))) (node (node (lf 13624369291) (lf 7583703085) (lf 12617996333166656897046) (lf 3309885)) (node (lf 47832447049751) (lf 33539064487963) (lf 193520355442720) (lf 3391859)) (node (lf 8043618172539944263818) (lf 127008023044231) (lf 129207784521898) (lf 131951865233436)) (node (lf 88859811120682653817520134) (lf 114363102478534) (lf 16712106200) (lf 15704342595))) (node (node (lf 647179) (lf 63225610002451) (lf 66526426882073) (lf 3244363)) (node (lf 118208171532423) (lf 4094124061) (lf 958565) (lf 3473791)) (node (lf 10551960966121102983190) (lf 15638077641) (lf 1974385) (lf 136350046027806)) (node (lf 11879653513) (lf 114912858316945) (lf 3350935) (lf 131955757547606)))) (node (node (node (node (lf 319495) (lf 136355146301546) (lf 319495) (lf 319495)) (lf 1417261) (lf 133604958691475) (lf 3195173)) (node (lf 5570453523) (lf 7852236853) (lf 1558297154224275482) (lf 3473761)) (node (lf 50029859676187) (lf 175925887369248) (lf 66528037642313) (lf 85772107743256)) (node (lf 88521357631633) (lf 120410416439435) (lf 134706483716307) (lf 16241680498))) (node (node (lf 110512261243017) (lf 15906349229) (lf 16443416787) (lf 3162419)) (node (lf 954862087519248530) (lf 450585) (lf 778331) (lf 3457387)) (node (lf 102814874558603) (lf 56630687883271) (lf 59930564976683) (lf 86871887822876)) (node (lf 1417379) (lf 1712333) (lf 16443662517) (lf 117660227125306))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 119311441748119) (lf 3506497)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 1859683) (lf 3342709)) (node (lf 10478020867438799962132) (lf 1646665) (lf 13429720636300764741676) (lf 10940039198)) (node (lf 127005875298439) (lf 1712209) (lf 2007277) (lf 117661569302606))) (node (node (lf 647199) (lf 92487031319405306755432466) (lf 5973286937) (lf 3457359)) (node (lf 7895918115861830975622) (lf 103916399665309) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 87971601793174) (lf 15638012041) (lf 1657386792527724592) (lf 12483584058)) (node (lf 1400875) (lf 132505178579089) (lf 3547567) (lf 126458467762266)))) (node (node (node (lf 11208302727) (lf 4094042157) (lf 133605361344659) (lf 3326245)) (node (lf 12013723795) (lf 16443154581) (lf 14698569883) (lf 3162467)) (node (lf 32437673615371) (lf 811075) (lf 132506789404873) (lf 100065759117336)) (node (lf 1335331) (lf 981897982156300426) (lf 134156727894194) (lf 12214362166))) (node (node (lf 352267) (lf 352295) (lf 14564368533) (lf 3522871)) (node (lf 30238650343447) (lf 434201) (lf 6376087639) (lf 3309933)) (node (lf 120407194820755) (lf 127007486189767) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 1482925) (lf 1679501) (lf 1117027414004367540) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 131953274978448) (lf 118761685926038) (lf 3195205)) (node (lf 100615985504407) (lf 12685107371) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 10537361549) (lf 5973352521) (lf 132507057873069) (lf 113260301500446)) (node (lf 335911) (lf 62127843434569) (lf 3129438) (lf 128656685744206))) (node (node (lf 792721505079361672) (lf 133602945163411) (lf 119311441764505) (lf 3408215)) (node (lf 5972893717) (lf 12685107357) (lf 128108608643271) (lf 100065222246416)) (node (lf 2214846489) (lf 58829174317131) (lf 132506789224625) (lf 14362001443)) (node (lf 3959775243) (lf 1728595) (lf 3277077) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a40fc41908b5 0x12ec1e3482189da 0x13da412c3e11047 0x13e2413c319063e) (w 0xcb2414c1a1034e 0xd941e8482b86da 0x194386482d87aa 0x182e374860a905f)) (q (w 0x20c635386df0c5d 0x194a419c4790e59 0x11e439848358dd2 0x48c0b748379036) (w 0x1f1425b81851073 0xf4241dc7ff0ede 0x17dc32c483d87de 0x20ce41988108cb3))) (q (q (w 0xcb241fc4e10a0d 0x1ba431648418906 0x1b7436f86948c5b 0x61425e84d28d2b) (w 0x210e28885c68dbb 0x177a422c60b0d25 0x1b9a2fcc5f90dce 0x177c34988478dd2)) (q (w 0x190a425c4d31093 0xfa438646438dd2 0xfa437c484d901a 0x1a4430e484f8ed6) (w 0xc94428c1b30cc6 0x1aa62f986a890a7 0x20bc3b3485589fa 0x177c42386da905f)))) (q (q (q (w 0x11641ea48439086 0x215e0f68532908f 0xf4c42cc3af1055 0x21761d783d290b7) (w 0xcb242fc6e90d89 0xcb2430c3ef07e6 0x17dc3094863871e 0x219e0fb854890cb)) (q (w 0x1864434c6d90d79 0x1982435c1b30aae 0x155e192855710d2 0xf4a434c1cb0481) (w 0x1bc42ef486d87ae 0x177c2fb86f290df 0xbbc3a746138c26 0x21ce19783d290e3))) (q (q (w 0x118243ac8610795 0x12e43f3487781ca 0x216c1ea4879896e 0x21ee1cb83d490b7) (w 0x21f625b84bd0ec5 0x134c2e2c5c50af1 0x4243fc6930d8a 0x1fda440c1ad0502)) (q (w 0x18da441c7e70692 0x6cc13a86150dc2 0xd941b684608c6f 0x1a9642f86a4910b) (w 0xd941a983ed0659 0x8ac11785dc90bf 0x22262ad8580910f 0x174a42cc43310b1))))) (q (q (q (q (w 0x16bc2d0488b890a 0x223e2ad8546911b 0x42448c5270b95 0x120c08348938f02) (w 0x1a6c34c489581c2 0x134444cc657112f 0x19da44ec3171137 0x1a6c33c46778d92)) (q (w 0x17c62f8863c8cf3 0x1a2a31ec84509a1 0x227e349868b8dd2 0x1912450c5f50c91) (w 0x228e30686458dca 0x42450c8a10d1d 0x1ddc00847858f0a 0x17fc361861a8eef))) (q (q (w 0xf2a055c0ab0366 0x1bb42ef45ff8692 0x210623f88408ddb 0x18c244cc899062d) (w 0x2c0a646318be6 0x131c3eb414d829e 0x13143b0414f8ebe 0x1a020a7c14f0992)) (q (w 0x114430784c98dbe 0x19f6374867c8c1f 0x18d2340c7730021 0xae43f946358bee) (w 0xcb2452c7a30ee7 0x11ac3d848a78956 0x19f434948a98f46 0x17d62fa86109157)))) (q (q (q (w 0x702308c4850b9d 0x197419247818f02 0x6cc2f7861e915b 0xc9414988508bdf) (w 0x21462d785ce8c3f 0x117a457c4b90f6d 0x16bc2cf48b18836 0x22d627085489167)) (q (w 0x1a3233ac6e90ce9 0x22e633f88b78dca 0xf4a45dc34907a5 0x16bc2e548bd867a) (w 0x1fbc28e87ea917f 0x230e2b385849183 0x1b9a462c4070fed 0x1b9e2ef8317106a))) (q (q (w 0x20d63de82ef0e95 0x231e3a882ef0f85 0x1d823bec77d0021 0x1da2464c4b9097a) (w 0x23363b688cb89b2 0x117a467c4bd0ead 0x76a468c47f0826 0x7b42c341db8352)) (q (w 0xdbc29848d383d2 0x1bc246ac5850b06 0xdcc2c346f18d36 0xebc1fe48d786da) (w 0xff61e983d506da 0x152a2f9c5f30d8d 0x1aca46cc22b046e 0xd341e946b38dd2)))))) (q (q (q (q (q (w 0x1b4636f86d091b7 0x1b3246ec04900fd 0xd2c1e946cd8dd2 0x237e1a580288dd3) (w 0x23863d281cb0fed 0x1854471c6e10bc1 0x80c472c1b30006 0x1b9436748e783f6)) (q (w 0x23a612185848d9f 0xa475c2b9102d 0xd522f0c5e30bc2 0x941e945e386ca) (w 0xf542f183d091db 0xadc15c87348bc7 0x23c610087c491df 0x1e82479c4bb0fc5))) (q (q (w 0x12ec3f248f58976 0x12dc25d87d891ef 0x23ee1f8832c91f3 0x1c9a2fbc5f70c95) (w 0x72c27e464b856e 0x13960d784e491fb 0x153a47fc39907a9 0xf52480c04d009e)) (q (w 0x12e43eb4903872a 0x12ec43c8395120b 0xfa41268578920f 0x242e2ad85489213) (w 0x243625d84bd0ebd 0x1c62487c87d072a 0x12f43ac4911897a 0x245613685949227)))) (q (q (q (w 0x241248bc4a7114d 0x233c00849058976 0x210406d845c919f 0x1ade36486b688bb) (w 0x1ad248cc26d05ad 0x10dc21146b58dca 0x24761f883d29237 0x1c1a48fc4d90a7d)) (q (w 0x17dc16a49218332 0x249628f85809247 0x14e2484c5f31211 0x12dc3dc49278aa2) (w 0x24ae25b87f69253 0x23da496c4b70ff1 0x1b84336492f8572 0x24c61ca84a48cdb))) (q (q (w 0x24ce12582490e21 0x118249ac33f07a5 0x10642524937867a 0x1a9e36f86a69273) (w 0x1b7e120883109f5 0xcb2418c34907a9 0x221422f893b8876 0xcf41e5493d876e)) (q (w 0x216642c8460927f 0x16042c281f10a61 0x25061a584628a63 0xcb24a1c3670659) (w 0x6ec12e4945886a 0x251449e425d84be 0xf4212fc33d076e 0x143c2e94947809e))))) (q (q (q (q (w 0x15e435284fa9293 0x252e0f885d28d4b 0x14f24a6c39b0949 0xd9c1e9494f8d6e) (w 0x1c7638e801092a3 0xc9400188e30cb9 0x98c13588e48cbb 0x6d60da801091c7)) (q (w 0x254e3f381190e89 0x133a4aac36706a1 0xfa426948999132 0x1b2e34d86ca92af) (w 0x21da4acc41908bd 0x11042ce48779082 0xf2a4aec41512b7 0xd9c22f495f872a))) (q (q (w 0x19437f496188c6 0x25961d884a492c7 0x259e26380c102dd 0x1832282c50509c9) (w 0x2124267460d8dca 0x25a645b86ea8dcb 0x19724b5c5df092a 0x142a4b6c37d0706)) (q (w 0x16724b7c36f06ca 0xdac01c497189c2 0x14742c349738042 0x1836306868c92eb) (w 0x197620484010cb9 0x1b24346c6ef0bbd 0xe0408b84988ddf 0x1a3c34d886e92ef)))) (q (q (q (w 0x211642284d292f3 0x183a4bdc11502dd 0x183e4b380c108da 0x259e196840f073d) (w 0xf424bec34908c5 0x227c267497f86f6 0x1944339489f892e 0x19ce00183890bda)) (q (w 0xe344c0c5610a8d 0x1a6636586989307 0x15ca365c84502dd 0xf74269484587c2) (w 0x261e23c84ce930b 0x1a124c4c1e903b5 0x1144378c5df0de2 0x263630988389317))) (q (q (w 0xc92375c6eb0bbd 0xab422f46658cca 0x184e309816e931f 0x1a124c8c57b0b95) (w 0x33c4c546858d36 0x264e2fb86f29317 0x18fa4cac5df05b6 0x9422f463f8cb6)) (q (w 0x644372499788b6 0x266e42484cc9333 0x26764cb835308b5 0x1b1a4cfc3e10aed) (w 0x33c0b746c78dde 0x2686378844c8ddf 0x174a4d1c51109ed 0x74c28449a58a4a))))))) (q (q (q (q (q (q (w 0x9e42cf49a78a4a 0x198419249a98b66 0x266e1f0899a8cc3 0x141c284802706a1) (w 0x26b61a6850c9357 0x215e28388570a19 0xf424d7c51d0b95 0xdec2a549b18732)) (q (w 0xe341e849b383ee 0x26de09182da936b 0xf3a4dcc1ed0a5d 0x48c24c43cf865e) (w 0x198e33183249377 0x171a2abc2230aad 0xfb41e846958d2a 0x78428d49bd871a))) (q (q (w 0x173a0f0c4f709fa 0x1a6c34749bf890e 0x27060a484a48d1f 0x264e16b89930bbd) (w 0x15242a38051073d 0x177c4b484969387 0x2716199882492d3 0x16024e3c34908b5)) (q (w 0x6bc27149c98a3a 0xa1e0d6828689c7 0x139a0ecc1a903b1 0x6b414244e7835e) (w 0x8460d58210850b 0xa0a109c1ab0425 0x6ac10a4283835a 0x16ae27785aa842b)))) (q (q (q (w 0xe1a1c4c31b0711 0x68c10343878636 0x14662758518840f 0x16b228dc4eb0a35) (w 0x69413b45ad89de 0x9d60d2827484ef 0x1562139c1a504e5 0x6840e7455989da)) (q (w 0xcee18c833a839f 0x137219cc3190671 0x69c26d44dd834e 0x137e0d384de89b7) (w 0x20e2468c0db11a1 0x69431b48398986 0x19ce18d86728c6f 0x25b2473c1a311cd))) (q (q (w 0x12f4307496d8636 0x197618e865c8c1f 0x227a365c4bd0d95 0x17ac001489f896e) (w 0x17b62f680028bd7 0xa2f2c5e50005 0x17a400145e78bce 0x17a630a81b28007)) (q (w 0x6ca30ac6170365 0x186c0d946178c32 0x6ce30e81b28c33 0xc92113c62b044d) (w 0x1bcc2ef43258cbe 0x89e36482268bbf 0x1822303c69b0c0d 0x1b8434f46098cb6))))) (q (q (q (q (w 0x17ee37085fa8c37 0x189230ec6e10c41 0x1b8c2f246218dc2 0x185637186148bcb) (w 0x179a192c6e30649 0x1b6430b45e78db2 0x189636c86608c2f 0x1862001c6c30005)) (q (w 0x1a4433446198d86 0x196e34886708c57 0x198a2f5c6910bd5 0x19442f6465f8d22) (w 0x6a60d480108bdb 0x420dcc1b90021 0x67c00841af835e 0x6ae0d58010833f))) (q (q (w 0x420d6c1ad0021 0x1de400841b7836e 0x19863c380108ca3 0x42331c7570021) (w 0x1e5c00846698f16 0x1a463c980108ce3 0x4234dc73b0021 0x1e3c008469f8f36)) (q (w 0x4637e80108d87 0x702004c0090381 0x3c0e0400d801a 0x70618f84dc801f) (w 0x137a26dc31f09b5 0x13a40e044dd863e 0x136e27484da8383 0x1bba26ec4e909b9)))) (q (q (q (w 0x60430744df898e 0x1b26263898a8c1f 0x76a36cc1d70505 0x240d646e1803e) (w 0xec41e846e3801a 0x1084053859e8ddf 0x1bf62b385308de7 0x18ea39dc45507a5)) (q (w 0x45416b47578bd6 0xe2c1e8477985de 0x1e2e08b84de8f0f 0x168a3c7c43512b5) (w 0x17b23c9c59f086e 0x10444e34797818e 0x256e05084208f37 0x16824c5c4d70b45))) (q (q (w 0x273613089cb87fe 0x262a4e7c2c50c6d 0x25b24c5c26107fe 0x9842c949d1881a) (w 0x275617486e693a7 0x270a4ebc0c3089d 0x19ac19d49d98ab6 0xffc22f49db8bda)) (q (w 0x277e1d8854693bb 0x278629c821d0ab1 0x12524f1c18d1131 0xe044b549e58702) (w 0x279e070845e92d7 0x12c44f4c4b30659 0x125c088817693d7 0x27be2f786c093db)))))) (q (q (q (q (q (w 0x118422d80a10849 0x141a4f9c34313e3 0x27de1a189f58a3e 0x16424f9c32913e5) (w 0x39c23049f989ae 0x27f61a1846093f7 0x27fe1b483650b01 0x28062c2836f0b05)) (q (w 0x5da501c0e108c1 0x281e0ca8a0581c2 0x1b9a504c4e10a8d 0xa542d54a0b8486) (w 0x16d4208859c8b57 0x16ae2d585c6941b 0x167a507c48313f5 0x284e13c8a118b6e))) (q (q (w 0xf1c02080150bd9 0x285616281b2878f 0x151a50bc2a704e5 0x20250cc55d0722) (w 0x17bc35843b5876a 0x28762eb85809437 0x84250fc34308b5 0x4e449c4a218456)) (q (w 0x289601981f49447 0x289e28683690a11 0x270a4f1c2ef13c5 0x13845048a298762) (w 0x28b61a784609457 0x116a517c34508c1 0x18f40b74a3193fe 0xdb41b988888c7b)))) (q (q (q (w 0x28c62ad8a311467 0x28d62db827d0b3d 0x2a251bc5970bb9 0x28dc4e14a39815a) (w 0xe7c0058420946f 0x28f6199844c9477 0x164a51fc0b913b9 0x12a41964a4187fe)) (q (w 0x16942e64a43895a 0x291e0778a2c948b 0x1342524c0ef08c1 0x292e1f088499092) (w 0x762526c2710b25 0x293e2848507004e 0x1602528c4650b9d 0x114a529c55d07ee))) (q (q (w 0x151a52ac40b018e 0x149c1964a578aba 0x120423e832c94b3 0x2976291850694b7) (w 0x297e28383671355 0x298624484870659 0x174a531c0c10d95 0xedc4154a658a3a)) (q (w 0x149c2e9482b8876 0x29a62b0832c94cf 0x2602535c5bb0b99 0x1b442c749818722) (w 0xffc4f34a6d8dda 0x29c629485d294df 0x1532539c0330219 0x100c4e84a7586f6))))) (q (q (q (q (w 0x1bc42038a3c8807 0x274620f85a28de3 0xcb22c4c2550b11 0x12ac52d4a3d876e) (w 0x29e602f807e94ef 0x167253dc5690bb9 0xdec1e746f38de6 0x29f61a4885a879f)) (q (w 0x14ba53fc39507a1 0xd242834a8183e2 0x2a161bd83ca9507 0xcb2543c45510b5) (w 0xc8419d4a89871a 0x2342f686730cd6 0x125424b801b008a 0x84200dc44f089a))) (q (q (w 0x16e42e7466b845e 0x22b433683889517 0x275e23689d6951b 0x42a547c87309ed) (w 0x2a461aa80250042 0x27c200dc4070035 0x122a549c329067a 0x295a54aca330876)) (q (w 0x2bc0544a57871a 0x2a5e19484b4815f 0x2a6612782510bdd 0xf4a54dc28b0c6d) (w 0xec449d4a9d86d2 0x1074075845e953f 0x2a8e2d8859c9543 0xf4241ec38d1079)))) (q (q (q (w 0xe341e54aa58766 0x23ea554c3ed154f 0xfc449f48fb87da 0x2aae20e845e927f) (w 0x122a556ca331275 0x22f2557c3270656 0xa641414ab187e2 0x2ad61fa83d29567)) (q (w 0x6a4a2c3b11289 0x133c349867d0d16 0x9ce31c82728037 0x1b5231cc2610b29) (w 0x1a642694ab78cbe 0x26b60eb89ac9573 0x2aee0eb834d0a15 0x23fa55ec4330849))) (q (q (w 0x7a428548ff8692 0x141c1b98856957f 0x1a5634a84d29583 0xcb252ec33f14b9) (w 0x14942e64ac38772 0x2b1e195856c958b 0x255c564c6990af1 0x101c227495787d2)) (q (w 0x280e4208a029597 0x1132566c12d02ed 0x228416c4acf880e 0x106419e845a95a3) (w 0x2b562dd85ce95a7 0x172a56bc3bd0bb9 0x16dc2ee4ad99056 0x2b762fb82d895b7)))))))) (q (q (q (q (q (q (q (w 0x2b7e19683bd0b01 0x125a570c6ef0659 0x2840d44ae38232 0xd2c2304ae58046) (w 0x17a4310820695cf 0xa4c04580aa95d3 0x78c11080ff0862 0xc5c0ac8157092e)) (q (w 0x1a4c32c86090d16 0x125a045c2ef0d3a 0x10c430f40ab94de 0x55c0f18221075a) (w 0x4b434040ff82b2 0x56616387b082af 0x22a423c80e10e3d 0x13842a742218f62))) (q (q (w 0xf541f783a28527 0xd2c25183d4875b 0x10cc42d44319282 0xd2c304c4610947) (w 0x4bc0ab461f9282 0x216e03b87a082af 0xf42537c0770eb1 0x47c2f64aeb87ea)) (q (w 0x91c2f44aed8236 0x4842f54aef848a 0xfdc4614af1823a 0x91412381b295e7) (w 0x3c006868095eb 0x2be616285ee95ef 0x2bda57dc36d07a5 0x10cc2ce4af78012)))) (q (q (q (w 0x2bfe2708afd887a 0x152a580c4330841 0x22ac36e43b98772 0x2c1602086729607) (w 0x256a282c58b0a09 0xebc1d1495b8866 0x126c45c844c960f 0x15241d9839e9173)) (q (w 0x16ae55b85aa9613 0x20404281ef12e5 0x2ade1b9832c92e7 0x2c2e340888113a1) (w 0x2c3613e85b30b3d 0x1a02587c2310b09 0xcb2588c09d128e 0xaf44884b13867e))) (q (q (w 0xe2c52d88410ede 0x12f443e890d1192 0x2c5e48b887c962b 0x2c5a58cc82b08b5) (w 0xf3258bc90d07e6 0xcf448b4b1b8696 0x243458b83d3163b 0x233a58bc87d1192)) (q (w 0x233e46480eb01e6 0x14441bc8a5b0edd 0x233c4894b1f8a1e 0x232422d8463162a) (w 0x2c56486887d072e 0x2432590c5a50ba1 0x185c3374b2387aa 0x243458e8b22964b))))) (q (q (q (q (w 0x21f424e887d1192 0x2c8e5588916963b 0x2c9e43e890d1192 0x135458f89090d2d) (w 0x62c232882b06ea 0x12bc19e873708b6 0x1dac1f489170956 0x21f448688c9164e)) (q (w 0x135658e8b170df2 0x296c19689f71581 0xd24487838b09ce 0x106448684d50ece) (w 0x242643e88c9081e 0x243426a88310ecd 0x116c5728460962f 0x233c15e8912963b))) (q (q (w 0x21044be876f1222 0x143458e890914b6 0x13543b3834909ce 0xe5c1c5890f1192) (w 0x2c52467c90d10fa 0xd2443e88cf0832 0x232448684d50ece 0x135625e88c9162e)) (q (w 0x28f243ec09f0359 0xa0a464c4a5086a 0x168c2ce88cf853a 0xf5458383d29213) (w 0x117c1b38352921b 0x10642d1490f88c6 0x167414e85a29223 0x86c47249138832)))) (q (q (q (w 0x244c14185a2960f 0x259449d4b158832 0x3bc0748784962f 0x14340f681d8963f) (w 0x18244be4b278a0e 0x2ca615b87288c13 0xf541e983af1406 0x14c2595c30b0f4a)) (q (w 0x1ffa552c85f154a 0x2ca4596c4850572 0x5da594c30b0f4a 0x1e1405b8b2f825e) (w 0x42421b809b053e 0x173c39480e113ce 0xd2c18587a5056e 0x23e443c8b291656))) (q (q (w 0x1e9415c87ff09aa 0x1ca2594c4d50616 0x8041204b318322 0x2cd605681089667) (w 0xd2c4a0843308c1 0x2ca625b8b28966f 0x151a59cc343164d 0x142a335c54f0cd6)) (q (w 0x258458b4b3b86e6 0x3a438e4b3d88be 0xd242864b3f8e4e 0x2d0e1b581069683) (w 0x279c084840f016d 0xae438e869f090a 0x2d1634081b9056e 0x121423080210219)))))) (q (q (q (q (q (w 0xadc15c872511ee 0x12ec5a2843111ea 0x5dc0a181310616 0x1732218c4d51652) (w 0x6f414f83ed0a5e 0x121c53080b70f0e 0x841a0810d020a 0xa7c05b48f7869a)) (q (w 0x298408485cf088a 0x23dc1e983d5075e 0x241409888a50c96 0x2ca40bb81431126) (w 0x135418584b90f46 0x12e432540b78862 0x232214fc4d501ba 0x10c61ea83d106ca))) (q (q (w 0x1e8a464c3970286 0x232444980ed053e 0x12e459484d5120a 0xadc34040ed816e) (w 0x38459f88c9053f 0x3bc46480f10972 0x23de2f882aa9193 0x12ec5a2c2b70e49)) (q (w 0x2ca446488f501c2 0x2dc26a80ed01e2 0x3b61a1832c816f 0x3a406b864b0f45) (w 0x2dc09f830b02ee 0x2de25c8b2909aa 0x153a464c349164d 0x71c4724b29872a)))) (q (q (q (w 0xef425a4b47839a 0x5c426a4b498bba 0x5cc26a4b4b816e 0x97c1ea4b4d816e) (w 0x1c741cb825f87a2 0x1ca459e841b0c3e 0xcb419e8a02969f 0x2cf4207825f0716)) (q (w 0x188631085e896a3 0x1a025a9c173016d 0x187c12f841b072e 0x1e940b9830b167a) (w 0x2d2c18580b7096e 0x1b3c2c94b5589aa 0x2d6631a824096af 0x1ca25adc4b70e11))) (q (q (w 0xadc5a74b5d896e 0x1a925a7c49116a2 0xcbc59687ff1292 0x12dc59583e90572) (w 0xadc5ae819916b6 0x2dc0e5824b169e 0x13545a58b4d16aa 0x19a40d48a268d4b)) (q (w 0xe2c1cb84e7065a 0x1064207841b072a 0x5cc30f8b3d04be 0x1a9426a8b4b016e) (w 0x2cb625b87a49657 0xf4c5a6885912f9 0x2cac49583491062 0xd2430446a58d4a))))) (q (q (q (q (w 0x21662198a868c13 0x2d72543c4b70ff5 0xcb45528485056e 0x182430f86a5150e) (w 0x2584231830b165a 0x23ba552c4d510b2 0x2cb4552847f08fa 0x1b7a552c4d50616)) (q (w 0x160410082430a1e 0xe341d9892d0b0a 0x10d4196885f07a2 0x117c230832f067a) (w 0x182449581cb154a 0x2cb4184861f1252 0x1a9454384d50616 0xc7c27488e48d4b))) (q (q (w 0x2dc0b986a48dbf 0x24dc196417389aa 0x2cf420788590d4b 0x24a41c5825e9253) (w 0x5ce5a58173169a 0x97e1b9836908c1 0x92438281991689 0x173c24287249253)) (q (w 0x164c2d2892f056e 0x6543a146cd8d9a 0xc5c15b82ef0e4a 0x9b449486cd0ca6) (w 0xc240bc84bb0f6a 0x23cc1ff830b11ea 0x2dc0b88b3d0832 0x2d4c0b988f909aa)))) (q (q (q (w 0xd0c58b417389aa 0x22f2366c46308be 0x1b3c2ca48f3910a 0x23e61eb857691eb) (w 0x2c07c49298aa2 0xc2426a492b800a 0x152c49483d0925b 0x7dc10087ed120e)) (q (w 0x195432185f305b2 0x1d1417783170ca6 0x24140bc81110262 0x92c49688af10f2) (w 0x5cc26a80b70972 0x241448384309253 0x192a483c17310f2 0x1e8c1778745032a))) (q (q (w 0x155436f492f8616 0x71401e809304c6 0xb5429e853f002e 0x190c359824105b2) (w 0x24bc18b86530c5a 0x10c41bd830b0f46 0x1dfc43c890502f2 0x24a448387ed0402)) (q (w 0x12e4125892d115e 0x24a60b984d5016e 0x1fba211c4350845 0x24b649481730972) (w 0x90c3b988c10b05 0x14f418b84d90aa2 0x190c35b86530a7e 0x9b40bc82d50c8e))))))) (q (q (q (q (q (q (w 0x1dce25787448c8f 0x1fc4323892f85de 0x924490864a8c8f 0x1e8c05b8179062e) (w 0x24860b984d50616 0x224c49bc3411239 0x168c4ae841f065a 0xb5429f826109ae)) (q (w 0x248432986430d66 0x241c3f682010c8e 0x10c41bd838b072e 0xc24457830b0f46) (w 0x24a4496890502e2 0x135405b817310f2 0x135418488af125e 0x2de25c817310f2))) (q (q (w 0x9020b8c51d0a11 0xcfc59d41738386 0x191e26c87f889ab 0xd5243cc36906a9) (w 0x13642c848af86ce 0x241e2938580920b 0x24862e78ab70b99 0xb8414149298b5e)) (q (w 0x17741d882990a9a 0x2bf449442e18ac2 0x167405382e10b9e 0x153a170c5af0b3e) (w 0x1be21d9c5490766 0x1c122a6c06900ee 0x15362a6875f00ca 0x1d0a494c0cf089d)))) (q (q (q (w 0x24b63da875f022a 0x1f043b581150e9d 0x2a1e2af8548925f 0x1742552c24b0ae9) (w 0x177a55bc36d06de 0x2433849239246 0x243bb4b17801a 0x1092595c00f001a)) (q (w 0x343314b2d886a 0x16fa59dc00f0012 0x2d362ee8b4b8882 0x14325a7ca2706a1) (w 0x13842844b5189c2 0xbf42b18b4c96a7 0x2d6e21a842096ab 0x1f825aec5630a91))) (q (q (w 0x1c5a5afc3e307d2 0x1ca25b0c75308f2 0x160a5b1c7ff08f2 0x25941d04b658ab6) (w 0x1a437f43a1894a 0x1c2403487d896cf 0x2dae2d785dc96d3 0x19725b6c4d90f51)) (q (w 0x15b21c1c38306fa 0x3d22b6c5dd077a 0x28f25b7c45f132e 0xdcc4dc4b718882) (w 0x17724dcc5cd0b9e 0xcac1fd4b738606 0x2dde1f084d096eb 0x92c5bcc5110ae9))))) (q (q (q (q (w 0x95412b8b3a96f7 0x2dfe01a810696fb 0x285e145808f142d 0x160a5b8cb710bb9) (w 0x15a45874b818a3a 0xfe41f8854c961f 0x2e1625388fa9707 0x464268808b0dc9)) (q (w 0x2dc5c287630117 0x1d5437c81890a9a 0xc0c39b83d70eca 0x2e0c5b882fd0eb6) (w 0x1d5404541898ad2 0x1d8a045c18d0eca 0x2dc196808b094e 0x1d6c39b818907ee))) (q (q (w 0x2e0c5b882fd0606 0x1772045c56907ae 0x173a0c4c5bb05f2 0x124425a8b838876) (w 0x27ac3b1873702aa 0x16ec2c38527122e 0x2b625c3c189077a 0x2dc4cc4b898af6)) (q (w 0x2e1c2be8a6a9717 0x2e1e2dd81891712 0x29c44158a1d0b99 0x2e1c50ecb3b0a52) (w 0x2e262ad85dc970f 0x2e365388ad51675 0xcb42b388e913c5 0x27ac415843b0e6e)))) (q (q (q (w 0x2e1c3ad8527016e 0x2872474cb8d08ca 0x1262474c8e914d6 0xfe41964a1d8702) (w 0x27c40038352970f 0x296c5804b8d884a 0x2e46100853a971f 0x20fa5c9c1930df1)) (q (w 0x20925cac37306ce 0x2dc4d04b978cee 0xe342b08a089343 0xcb4270878e9733) (w 0x8425ccc33f1732 0x1b345154b9b80a2 0x6ec527836906a2 0x9fc051809f1736))) (q (q (w 0x2e642708007014e 0x150c51546cd8a86 0x25741964b9d9732 0xd1c5ce8391173f) (w 0x14427086cd0cc6 0x1c21042e585ca 0x107433146cd86a2 0xe443664b9d869e)) (q (w 0x107c3314391865a 0xe4419383471386 0xb942d18793173a 0x2e64270854300a2) (w 0x107c1cd866285cb 0x175c2ce43919476 0xd0c1a383910a87 0xecc2a48b990652)))))) (q (q (q (q (q (w 0x2e7c1c8c4e105ca 0x28ee27082e50766 0xe7c0028a0d06a1 0xecc1c8832d1476) (w 0xb965cc84e105ca 0x22721c8c4e11419 0xe44534489d831a 0x8421c8c2e51412)) (q (w 0xf6c2d54a3b84fa 0x17cc36d857307be 0x11bc22686830cfa 0xffc21c810b0e32) (w 0x156c2da876b0b3a 0x94534842915fe 0x26ac1a8850f0042 0x1d8c26083910ec2))) (q (q (w 0x13842c587650eba 0x1dbc5cc875f065e 0xe461728a090aa2 0xb94504895d14d1) (w 0x20a1c8c39109c2 0xf6e120854d0486 0x1241ed86310d19 0xd94172854f03ee)) (q (w 0xd0c5cc814f06d6 0x13841c88a270386 0x53e20f85428093 0x42c1edc2bd0e31) (w 0x168c572809b07bf 0x74c3ac866b0502 0x282411785b71676 0x53c37984e10a9e)))) (q (q (q (w 0xdac51380490cc6 0xca41b38343068e 0x1dbc1728a090722 0x221c45a404989c2) (w 0x9e44d38b3b0ac6 0x13842d782e10b3e 0x174a024c049029f 0x284c59d42e58a46)) (q (w 0x7b4002820d164e 0x12441f84e10a1a 0xd1e5868210841b 0x2cec2db8a3b0b3d) (w 0x138428681ed045e 0xe461068049107e 0x1dba237c3070421 0x16ae3ac85438572))) (q (q (w 0x8340df834708de 0x1b64331434789c2 0x1c13f8b2688df 0x1612237c50d08de) (w 0xfa42bc467d8116 0x934120862d0d8a 0xdbc1bb80830df2 0x16bc33e876b0a66)) (q (w 0x8b4105846f0b3e 0xe441a38b3b0452 0x70c28781f7041a 0x20fc270850d03da) (w 0x8c1ef420d8092 0xa6c3ac850d164e 0xddc2db859f04f2 0x1dbc2998ac11676))))) (q (q (q (q (w 0x7b40a7855b0ac6 0x1524024883f0a1a 0x54a024c4e1041a 0xabc230414f809e) (w 0x8362e9876e82a7 0xd1e26c88550d19 0x1cd21c8c36f0a65 0x1c9a1efc46b08da)) (q (w 0x29c143446f88f2 0x168a2ccc29d0b32 0x11bc3f9462d87fe 0xddc04143df87be) (w 0x116c1b4899c88df 0x1a0e07387608cfb 0x167404f82ad119d 0x1e4c57e841108be))) (q (q (w 0x1b66024876c855b 0x215619383a31059 0x233e22d83690ba5 0x28ee183830b0eb5) (w 0x1e82534c1851725 0xee2586c7ad07c2 0x2c408743b9875e 0x199403585ec9727)) (q (w 0x2276177889c9733 0x1a025ceca611725 0x256a5cfc0d701ba 0x37c5cf495b88ae) (w 0x26ee26189ba973f 0x241a371c00f0dc5 0x131c4944ba187e2 0x2b2e25f8aca9253)))) (q (q (q (w 0x27ca4bbc4c112ed 0x131c52a4ba38902 0x25461b68950898f 0x1b7a52ac4bd10dd) (w 0x6fc5aa46df834e 0x233e24088ce96ab 0x1bc2546c31b1519 0x12fc45c46f18982)) (q (w 0x2d1e0d08b469173 0x275a00dc4b70035 0x12fc56744b98972 0x275e2408a92897f) (w 0x278a567c4bb16ed 0x12ec4cd4b77896e 0x25ae260896a9337 0x214a5d2c2ef0dcd))) (q (q (w 0x136427c4ba7844a 0x2eae1ca84309753 0x13ea5d6c897099d 0xd4c2304baf8666) (w 0xcbc1bd88b89763 0x289c29948b987a2 0x17c0424bb38a12 0x2e6e5cd8546976b)) (q (w 0x8a41084bb78a92 0x2ee645a8a0900a2 0x20b250dca1b0a31 0x3c34f4bbb872a) (w 0x14325dec009001a 0xe642f14b4f969e 0xe0429f4bbf800a 0x2f0e1bb80389783))))))))) (q (q (q (q (q (q (q (q (w 0x163a341c6830e31 0x2d2c53d4bc5880e 0x3400781ae978f 0x3c0d44bc98012) (w 0x193630c864c9797 0x16725e6c37b0931 0x10644cb4bcf8832 0x2f605e85ec97a3)) (q (w 0x19924e0c39b1381 0xd9c49d4a999532 0x16fa5e9c45f08c6 0x16fe2b68b4d158e) (w 0x174a563c5b91705 0x12925eac36f06da 0x1243b44bd786f6 0x3bc59f40498eda))) (q (q (w 0x3c38e4bd9888e 0x1b0a5edc009001a 0x2f76007800d0012 0x2f7e00780090355) (w 0x3c00680090ef9 0x1f740e587a097c3 0x2f9608a874697c7 0x17325f3c51d149d)) (q (w 0x13643fb4be98b5e 0x2fb61fb832c97d7 0x1eaa5f2c12317c9 0x1bd25f7c79d0402) (w 0x1cda0c5c18b030e 0x19a25f8c1190246 0x2fce006800f0012 0x1d6a58bc00f162d)))) (q (q (q (w 0x1da25fac70100ca 0x1d8a5fbc70f00ca 0x2d642ef4bf980ca 0x1ec40e5881096b3) (w 0x2fe65fc870897f7 0x1dba5fec0650ed9 0xfd42c34bff80ca 0x300e20c8b3c9803)) (q (w 0x30161b48373103d 0x301e1b2836d103d 0x2c1e120803f160d 0x2d72604c8210ae9) (w 0x92c18b4b5d8416 0x303613582aa9817 0xa540d94c0f811a 0x1f9a14ac4ef03be))) (q (q (w 0x169452847738ee6 0x2040f7825a94a3 0x27c22f4c11810a 0x305656884989827) (w 0x1d8260bc0b713a9 0x306e3838c1980ca 0x81a60ec3d714fd 0x21cc27d4c1f807e)) (q (w 0x307e60f82409843 0x73a4c2c4751309 0x2be2611c241002e 0x92c18b82ed05d6) (w 0x3096099889295f3 0x18762f4861d1845 0x10c2611c54107a1 0x1adc29d4c27872e))))) (q (q (q (q (w 0x30ae49b832c9853 0x2b92616c1e9149d 0xfd453f4c2f872e 0x30ce1cb83d09863) (w 0x173261ac11f0bc1 0x2b742ef4c378a3a 0x30e61c6854a95bb 0x19c3834c3b8aba)) (q (w 0x168c3c9842080cf 0x30fe05b85de987b 0x1782620c3170cb2 0x14845b24c438196) (w 0x15a450089ea988b 0x31262388664988f 0x3102625ca01122d 0x10b42d64c4d85de))) (q (q (w 0x314605b86ea989f 0x2902629c2d70c8a 0x1dc3eb4a418b4a 0x315e0ff85e098ab) (w 0x13e427e835d0a35 0x9ac60789928a37 0xcb2607c5df0c7e 0xef41964c5985ca)) (q (w 0xaaa62dc58511ae 0x46c61a4c5d82da 0x310e0628c42986b 0x7fc0e481c511c5) (w 0x11d42664c5f83f2 0x248e100892298c3 0xb8445987ed04c2 0x143c27c84d718c7)))) (q (q (q (w 0x1a9c0e585af0b9a 0x17aa632c7a30dda 0x7fc0fc81b3002a 0x1fc413682d50556) (w 0x18fc15a82b318ca 0x1bac2ef8c0f0c8a 0x2dc3bf87e90f92 0x1edc45287a30396)) (q (w 0x31960c28760981f 0x90c1258b810fdd 0x80429d82410aa2 0x318c26b84e10fda) (w 0x1bac2ef86b50c6a 0x158445a4c638fd6 0x248c0fb8a610fda 0xa9416a88510e4e))) (q (q (w 0x1e8c3758645056e 0x1edc05b87eb18c6 0x319e2dc88fa98c7 0x313e2c88c4f0b29) (w 0x17bc30d86d709b6 0xad41598c698bd2 0x31b616a81f918d7 0x248c37586450d9e)) (q (w 0x1fa463187f104da 0x2dc3d187b70efe 0x13841704c638b82 0x303c63188a498df) (w 0x172c530864a981f 0x1bcc26b84f90a1e 0x16bc25884b3095e 0x10bc44f464b8396)))))) (q (q (q (q (q (w 0x2442c985ad0ee6 0x7fc16880150bd6 0x6cc2f782410dae 0xaac15a8311061e) (w 0x1a9c32587f104da 0x1bb436786350c7e 0x1f240e586eb0bbe 0xbb405b877f0fd2)) (q (w 0x1704177874505d6 0x6445d686b88b27 0x29843f687271722 0x172c26b84e108ca) (w 0x12cc25785230de6 0x2dac2a884b113d6 0x16b63f580b70b5e 0xbb41878b3318d5))) (q (q (w 0x12bc3f3464b84da 0x4943b946b9824e 0x8044ca86b90bd6 0x186c36b8c4f09b6) (w 0x7140d985e90bde 0x1b3c31a864b0392 0x1fc413686eb0bbe 0x1fa43e485930b5a)) (q (w 0xbb417480b70efe 0x1704177874505d6 0x1e8c3db8c0f114a 0x136c2d485908b27) (w 0x17aa2d4c6a10366 0x902325c07100d6 0x29c14146b983f2 0x15d41b08518814f)))) (q (q (q (w 0x87e10f82250aee 0x316a28cc55b0b09 0x1a438347738876 0x2cce1858760913f) (w 0x19ac2a7804d0861 0x1a2423d4bad872a 0x8d42a54689864a 0x15ac52c4c0f8452)) (q (w 0x2e1a2b5c5850b0e 0x15ae2b58b8787ee 0x1e0262dc20105a9 0x1c1c631c25704aa) (w 0x24c54d4c7180d2 0x2cca54dc2d905aa 0xb1c3934c73830a 0x13642ca4c758fe6))) (q (q (w 0x235c48b842098ef 0x21442ce8afd04fe 0x224a63cc5af0b3e 0xb144354c7b81b2) (w 0x2fa41b98a8098fb 0xdcc4f54a8190a2 0x2f1a63fc85117d2 0x42a640c7810462)) (q (w 0x27542ee4c83806a 0x2e6c4854c858b6e 0x23541218c8509ca 0x156c05b81bd037e) (w 0x32161eb88489737 0x2dc3c081f11112 0x30661858c18990f 0x322e12a8c898e0e))))) (q (q (q (q (w 0xc12643c593190e 0x6ec5b88c8d93d6 0x321c28c88d51402 0x284a5cdcb9b0ab6) (w 0x26cc24c4c8789c2 0x194c321868b05b2 0x254c3a282ef062e 0x254e48b89eb0fce)) (q (w 0x254c4d9c3f91249 0x323e2ad824304b2 0x6fc6478c850a31 0x323e05b87b7037a) (w 0x28043c0822b16e1 0x2ee445a8519188a 0x95c6444bb98ab6 0x2ee65dc8c810b26))) (q (q (w 0x1c1c640c3f518a9 0xc2c3b08c170492 0x2ee428c8a0116e2 0x164c2ad8b9b191e) (w 0xbbc4f587449737 0xf941f38c489773 0x1a4c43f84cf15f2 0x92c2fc865315f3)) (q (w 0x1f245cd8c498fde 0x2dc3db877f0fd2 0x11941bc4b9b8fe6 0x27fc295803707ae) (w 0x27ac3c08849099e 0x17e434985dd0b6e 0x7d42bd8086806f 0x1c1c12b819b0066)))) (q (q (q (w 0xba40e180371832 0x2e9437382410e8a 0x1edc2ef86350402 0xc3c54d40378b26) (w 0x1e040ee8037048a 0x8042c982a30fd2 0x162c3db85df0bee 0x15a464588d4806f)) (q (w 0xda295c5930376 0x156201bc5931426 0xbac162857b93de 0x18924f7c6e705da) (w 0x13dc3eb84290662 0xfd41fb832d0d7a 0x280438385590a1e 0x92412285830b0a))) (q (q (w 0x15441d489ef0486 0x1fc426c8b910a7e 0x15bc63a852b006e 0x1fcc3bf87e90f92) (w 0x1bac35a87eb0402 0x1edc05b86ed0d4e 0x1fbc1258af8806f 0x138c2fc8653006e)) (q (w 0x2dc3bf87e90f92 0xde3f687b70fe6 0x14fc198c3a90ab1 0x1872295c6b51722) (w 0x18d417682eb058a 0x1dfc3f485df0dce 0x1fcc05b85930546 0x160e27887b70402))))))) (q (q (q (q (q (q (w 0x25bc1a8802d03e9 0x74c2c38c010a16 0xfe42c3402d8a42 0x45459949ef8a3e) (w 0x27ac2c987b70e8a 0x27bc3db820105b2 0x27bc2ef85f71772 0x160c12182490e0e)) (q (w 0xdc3db87ed016e 0x1f243f98b9b1892 0x2dc3db877f0fd2 0x22642328850806f) (w 0x160e2ad8b6b05d2 0x8443a28229188d 0x151c373805105de 0x1edc2c184e51216))) (q (q (w 0x2a2c19645838ab6 0x1c1c1fb8aad1427 0x90c12485191402 0x15ea1fbc55b0b06) (w 0x14fc12083a9038e 0x1a3435a86311722 0x31fc3f884d90dd6 0xbb417782eb0e8a)) (q (w 0x15bc3bf87e90dce 0x164a2c1c7b70402 0x1b042ac4af998f2 0x2e4429f85ef0752) (w 0x1bac49186b504ce 0x1fa457c87f109b2 0x1edc100856f0efe 0x160c12282470486)))) (q (q (q (w 0x136429586ea95f3 0x17bc63f86c10fe2 0x2be417782eb0e8a 0x8042c18247048a) (w 0x1fac1fb87ed09c6 0x15bc3db877f0fd2 0x23ec63887d687ef 0x22245b28ad90b72)) (q (w 0x14ae1fb851d14d6 0x1c1c2b4802d0f01 0x1b9c12182491702 0xb62c9851d14d6) (w 0x1e042b489ff13d5 0x16b427389a70a0e 0xb417482ef0e8a 0x13c428e8a6b0a56))) (q (q (w 0x164c05b87b707ee 0x1fbc1258c16805b 0x1b921fbc037005a 0x15d428785d308ca) (w 0x17e43628bb70aa2 0xbbc3a28c7f09ca 0x14ae05b87b70dce 0x1194383846f0ba5)) (q (w 0x8a411683d707d2 0x254c2a488490dca 0x14ac2b18b6b09ca 0x1fbc12580b70f6e) (w 0x11944d2446f805a 0x17742dd8781099e 0x74c26a848c8a57 0x174c3c085b914c2))))) (q (q (q (q (w 0x15d42878a6b0b9a 0x1f5c29585510ac2 0x226c2f9889707c2 0x135605b86550cae) (w 0x2694295c3670a15 0x254c3c0852303a6 0x1edc2c985dd0b76 0x74c295848c8b07)) (q (w 0x174c3c085b914c2 0x27aa295ca6b0b9a 0x158429586558a46 0xc5c17787450b06) (w 0x2dc2c987b709aa 0x226423285d289ab 0x152a295c5230496 0x9040fb82d1179a))) (q (q (w 0x1a4c0e186350d16 0xd9c267850b0d3a 0x12bc3f385d308ca 0x148c29582ef0e8a) (w 0x11bc26a856312a6 0x92c05b87b707ee 0xfde01b802d0fde 0x313a237c24b13a9)) (q (w 0x17bc26ac2710dae 0x9040ef8041168e 0x1ad436786310a7e 0x1fc426c86eb0d1a) (w 0x8043bf87e90f92 0x1e3c25786f28a57 0xbac3a2852b0b5e 0x138c37382ed05de)))) (q (q (q (w 0x1fbc12585c10fd6 0x92c373452b8fda 0x15b62dd856c8b07 0x141c2e9836713d5) (w 0x289c4f546558caa 0x139c32a46e78386 0x160c17787450b5a 0xfdc237852b09e2)) (q (w 0x1edc01b802d0fde 0x26cc4f5402d816e 0x148c24485d2806f 0x1bac35a853e87ef) (w 0x31cc016446f89b2 0x192c57a402d8b26 0x16b613f89d08a57 0x20232ac97f0a79))) (q (q (w 0x1c1e087816382c6 0x1cf23c7c371020d 0x1d5c13b489b8572 0x1d5e2908c0084ef) (w 0x1eb24a9c5eb15e9 0x114a4e8caf70a52 0x9da4eac319063a 0xbd213bc1a50126)) (q (w 0x15942a5464d8c9a 0x2be603b87de8acb 0x17a2599c33311f9 0x14b42e94b9b8566) (w 0x8c45c0452d865a 0x1943884237846e 0x1c141f087109773 0x1c45784b5f96be)))))) (q (q (q (q (q (w 0x305e03b87e2979b 0x123260cc0770fc9 0x173c2e6843b06e6 0x14a412b858686e7) (w 0x1dc38c4c4787ea 0x216c3ac4c498e4a 0x31d603b87e098e7 0x56647781590e3d)) (q (w 0x1c92543c20b150d 0x345ef4c7980ee 0x3226032871297bf 0x30e2379c5af0de5) (w 0x112424b4c398ac2 0x2a242a34c8b8d1e 0x1b1e3638578991f 0x10ac1d380711731))) (q (q (w 0xd7c24b8499081a 0x1bac42486e5116e 0x95c3714b99822e 0x322c3094c9184aa) (w 0xd1a645c6e510de 0x1bfa649c1cb0666 0x92464ac7150572 0x1dc3b54c97862e)) (q (w 0x267e125899e9933 0x1df633180770ef9 0x1a664cf8699159d 0x326e1f08ac9159d) (w 0x17ba64ec5e10d75 0x2542f04c9f85e2 0x1bc1e28499092a 0x48c6454ca180ea)))) (q (q (q (w 0x32960b4854c9947 0x329e3da80770eb5 0x1d0a654c0770f69 0x2b72655c7d90232) (w 0x13ac2e34cad8476 0x8ec16c4caf89de 0x32c632b8649062e 0x1e92659c2b90eb1)) (q (w 0x2ed265ac7e7019e 0x1840404bb584aa 0x32e653083ef196f 0x126219dc35b0675) (w 0x1bac42488b7074e 0x309609b8c24874f 0x2ed2505c2e91415 0x48c3ce4bb587ea))) (q (q (w 0x32f601a80809977 0x205a65fc0b10209 0x1f444a94cc191e2 0x161a4a9c24b100a) (w 0x180406a4cc38a42 0x158c1818b6a8c03 0x331e0588108998b 0x2023abc2570ead)) (q (w 0x9b44c94cc980ae 0x1e42f285fc9997 0x179c3028128999b 0x333e56787ac8253) (w 0x33460c681930ded 0x3182669c0d90cc5 0x100c24b4c6187ba 0x72c5d744038932))))) (q (q (q (q (w 0x335601f85ea975f 0x1d4a66bc2f70f01 0xae43f2489b9136 0xae45de4cd98f42) (w 0xc045954cdb95ee 0x2cc0844cdd8606 0x1a42243c48719bf 0x33860068009001e)) (q (w 0x1652671c18d0e85 0x2e92672c26d080e 0x1f2c4294ba5831a 0x1c52429c7f50f06) (w 0x7ac3704ce784aa 0x49409385ea8dc3 0xf641ee865c99d3 0xcb42b08c8e99d7))) (q (q (w 0x14b6545852c991f 0x126a4dbc201136d 0x2f7a090c121070a 0x33be0f88ced8452) (w 0x1d9a678c1cb1751 0x1dc3b14cf380ee 0x32643f04cf58fb2 0x1f0410088129933)) (q (w 0x33e60be897a99ef 0x1cc25dccbb90ed5 0x64438c4cfb8322 0x11b43724cfd830a) (w 0x340603286f499ff 0x1f92681c3331019 0x212a682c72508f2 0x11e43e24d0787c2)))) (q (q (q (w 0x1c5c0c786f69a13 0x8bc504418b8316 0x342439042938526 0x342603b87d88def) (w 0x134468283e1106d 0x63c38c4d0b899e 0x60437a41838306 0x2d20c1c1830df2)) (q (w 0x19aa05ac1670886 0x1b8c4594443872a 0x343e03b87dc9a1b 0x33d2688c55b176d) (w 0x14a689cca71072 0x33e45b04d158762 0xfd445d4b618dee 0x346656084609a2f))) (q (q (w 0x19438481230e01 0x3cc0d74d1b82de 0xd2468c4d1d81d6 0x27cc61785fe9a33) (w 0x2b0442b8391138e 0xe465d983491506 0x153a2ffc34908c1 0x245e54857841e)) (q (w 0x256c2ce4bcb801a 0x123a617c5af10a2 0x347e22f846306ce 0x1c924dcc5af1371) (w 0x4d434f4d2187c2 0x349601381da9a47 0x18ea363c5110d8d 0x2d62693c2750c96)))))))) (q (q (q (q (q (q (q (w 0x9344ab4d29968e 0x25ec41c8746849b 0x74c0f8850892af 0x34b621c810a9a57) (w 0x34be398846d0fdd 0x34c6390846d0f6d 0xe2699c1431805 0xdc603f808506e2)) (q (w 0x2f625e1c1f31785 0x68414a4bd981c2 0x337617f8cdc852b 0x33e269ac4b715c5) (w 0x130c0904cf9897a 0x130e25d89848243 0x2f1a4c2c4eb1435 0x69462f4a1b837e))) (q (q (w 0x15ee276857a978f 0x87a25ec4bd0c79 0x69447141b18362 0x13162628c92843f) (w 0x2e6231ec4c11941 0x12ec63044b7896e 0x238e2608a1c8977 0x100a2b5c2550ad5)) (q (w 0x5f425b44038982 0x12de1948b7482fb 0x84a260c22f17bd 0x4643a64a1d8452) (w 0x27564ea87c896eb 0x2e663a581190fed 0x9ca3dbc46b0f6d 0x273457142738006)))) (q (q (q (w 0x2736321868b05ae 0x2d0468c81ed0721 0x287c19643919506 0x317e60c876e943f) (w 0x73a4eec46513b9 0x185431b86230002 0x210c3b34001834a 0x26520e7c76b0ede)) (q (w 0x11ac5de46158402 0x11ac3f746238f02 0x1edc3e248439036 0x168421e8d1e98c3) (w 0x1074550827f01d6 0x32860f581da9927 0x1c8268cc24b0481 0xc2c67e4d1f8322))) (q (q (w 0x34e602883d09a6f 0x34ee0c2830b0ed5 0x2e407384510059 0x1b1c18587669a7b) (w 0x34fe12584cb030a 0x245c6a0c3f30799 0x350e1cb84a508b2 0x144412682c70de9)) (q (w 0x11e4680424d905e 0x229e19e88a6905f 0x334a63dc0e718f5 0x263438c40df81be) (w 0x1b9423c86f716c6 0x1c646a18c7899a7 0x3412126c24d058e 0x1c6441780771a86))))) (q (q (q (q (w 0x3dc669824d08f2 0x2e400583070616 0xb423586e4849b 0xc1c12680e7105f) (w 0xffc3478496849b 0x1c6422f812310de 0x11e437b83df16c6 0x15e263cc6e508ca)) (q (w 0x13b45d34ab99572 0x209c41482c50582 0x21fc3538b7b07ca 0x17e437685830d8a) (w 0x11c423a85110496 0xd44f548278dca 0x15c669c081174f 0xf5c426819b1a03))) (q (q (w 0x20d43478cb0909b 0x21363de884d092e 0x32c612585f910fd 0xb422f83ff109a) (w 0x48c372846508d6 0x209c3de87670fee 0xc1c126830b18f2 0x12bc41a8898909b)) (q (w 0xf846584c798496 0x118420788a70fba 0x1194235802d08be 0x934426882718f2) (w 0xfcc4f5424d860e 0x1d9a426c05719a6 0x21343af83e10d8e 0xc2c67e8a690e6e)))) (q (q (q (w 0x5e4125818d030a 0x328c06a424d849a 0x1ac4c380030c06 0x26342fc869300e2) (w 0x229e07388b081ab 0x22c6056819b0209 0xa8c18580d50ecd 0x2243de87cd0f12)) (q (w 0x229c01640d58fee 0x31e4232846b1066 0xc1c413866901aa 0xc2c33140d5849a) (w 0x3645d388b09067 0xc2c67e8a690e6e 0x3540c681851066 0x117c01640d5849a))) (q (q (w 0x334a126c46508d6 0x1f72453c6c707ae 0x32c41eb83e1128e 0x1b9263cc0d5104e) (w 0x19a404e80a5049a 0x31e418380d5104e 0x534453876698f3 0x92c1858cfd14d2)) (q (w 0xc1c63c818502f2 0x1cda023c0d5008e 0x634023830b0272 0x11e06a8c79030a) (w 0x126424b842d1519 0x1cdc09a8762829b 0x7fc100814d0cc6 0xf941f3868f15ba)))))) (q (q (q (q (q (w 0x1b1c437831107c2 0x1d9c3ad8765039e 0x44469f80470616 0x31e40c2818d0496) (w 0x34a2023c30701aa 0xa3404782ed12a6 0x204c67b89b705b2 0x17dc40287d10f22)) (q (w 0x3563e081230bbe 0x26c20a6c19b1099 0x1f8403880d5190a 0x1f043fd8077131a) (w 0x32b45d241cf8076 0x12bc497874f05de 0x1f04185876b039e 0x73e023880d060e))) (q (q (w 0x35429a86731375 0x48c038806b074e 0xc2c3b58077131a 0x2243e087910ff6) (w 0x93206ac86f0d1e 0x20dc4218c7b0836 0x1a4406a86e508d6 0x11c4068307039e)) (q (w 0x1c62023c0471a76 0x35605c80e716c2 0x1c6437b883916c5 0x1a0a0e7c0b901ce) (w 0x1682216c0b90c26 0x66c0b346738822 0x6340c287368d07 0x21360c2875e906f)))) (q (q (q (w 0x20ca453c1850ecd 0x6143314833830a 0x2a3641b813312a7 0x32f25b0c08f0bc1) (w 0x5466a4c798336 0xb0416282190366 0xbbc3098ba515ba 0x32b61f48848990b)) (q (w 0x2ec1618b47160d 0x1c43f2814d0e6a 0x1e643b7883b00ee 0x206c12588090faa) (w 0x1f1417582ed0076 0x17d465687150616 0x160c2ef863510de 0x92c3e28ba50ea6))) (q (q (w 0x2e943a984af1036 0x20443e2881b0496 0x3022656c047060e 0x6cc120851511e2) (w 0x1ac3258b470d7e 0xc2c3b78123074e 0x22440487d50f32 0x177c31a85f90d8a)) (q (w 0x1f142c182eb05da 0x12bc3ff46bf8496 0x2e943a986bf1813 0x32b434f87c50496) (w 0x11c408881b060e 0x10ac1458a988d7f 0x1b941d3899307ce 0x2e9408c88491a6a))))) (q (q (q (q (w 0x10ae437868f05de 0x125a54cc4af0ea5 0x21bc34786e513ba 0x32b630980b913bb) (w 0x9d2645cc8b0fe5 0xd9c48b4cb185d6 0x1dba669c45f08c6 0x11c35f81850616)) (q (w 0xca42198bb0808f 0x69c2ca46bf884a 0x101c63b4bb1834a 0x3356183882e98ef) (w 0x93269fc0f1039d 0x1b9423c8d3f165a 0x2c43785f519aa 0x1afc4874b2d860e))) (q (q (w 0x350e37e832c8d7f 0x217c6a188f3194d 0x351e4798d429a8b 0x25ac1eb81230ebe) (w 0x31e26a4c84913ba 0x2fdc42f8d4300ae 0x34d46a4874d0e5e 0x93423083ff1a8a)) (q (w 0x1b9423284791a7e 0x17d4347830b055a 0x2cb441784e310de 0x34e25fbc047060e) (w 0xd4c1cc854b10be 0x934230841113fe 0x11ac23c802d1a7e 0x21bc37285f508ca)))) (q (q (q (w 0x2cb45fb80470ab6 0x217c6a14353860e 0x35142304b2d93fe 0x318437b81cf11a2) (w 0xc2c372846508f2 0x21bc2fa80470eee 0x1c644688d42839f 0x27741eb81230cc6)) (q (w 0x26c08549dd9092 0x2a4c1b584251892 0xc2c4ee84610652 0x11e40168d3f049a) (w 0x73c372846508d6 0xd4c023886f0bea 0x23ec6a341cf860e 0x34fc55082ad0efa))) (q (q (w 0x11ac23c830b005a 0x21bc2fa86e508ca 0xc1c2718353008e 0x8ac50d477d839e) (w 0x242a4eecd111216 0x14c2549c1af0356 0x2104241855d07da 0x2a840758c93121e)) (q (w 0x73c5498cd5083a 0x73e1a980470efa 0xd4e19583ed1a85 0xe1a1f6c37b0bc5) (w 0x22b435f866d0782 0x11e423884751a7e 0x17d43c2803b0dca 0x14fc29d83a910de))))))) (q (q (q (q (q (q (w 0x80426c86eb0d6a 0x1fdc3fe89dd0ff2 0x11c27287cb0fea 0x2344596477d8f72) (w 0x1b942328b6308c2 0x14ec2a8877d01d6 0x27743fc820109b2 0x1fdc02386eb0d6a)) (q (w 0x33543fe84e50f72 0x34223bec307039e 0xc2c6a18763067a 0x934230841110be) (w 0x1b9423284791a7e 0x11c417886f0bea 0x73e18381cf0efa 0x1df6485822b1a21))) (q (q (w 0x76a417c5db1895 0x12bc06a41db91a6 0x11ac0168479049a 0x170c4e982b090bf) (w 0x161c12f89168b87 0xc5c2e188c691a3 0xf5c0ed88d10486 0xffc257884901aa)) (q (w 0x11e4016830b10be 0x17d436886e508d6 0x17e443786ed0ca6 0x3560e78307008e) (w 0x42a0edc8fb07a5 0x217a2e1c36706d6 0xb420c845f01e2 0x1b942fa846508d6)))) (q (q (q (w 0x73c06a830710de 0x73e47d83ca81ab 0x11e41268d3f0059 0x170c1aa424d88d6) (w 0x10b6163842c88f3 0x170e05180a50b45 0x1bd242fc55b0a95 0x1d7a37ac1930322)) (q (w 0xd52468c76911c6 0xfd41e9808106d6 0x1db4378875e93a7 0x1bc60c287630ece) (w 0x29a441b805713a6 0x354023830b02f2 0x20cc183802d08d6 0xd9c5a1483381aa))) (q (q (w 0x1bc41fa83d306aa 0x319406c80ad08d6 0xc2c67e8a69106e 0x3540bc80471066) (w 0x23cc1fa853086ab 0x154429f83810ebe 0x1da43ad8b910402 0x1bac35a8763119a)) (q (w 0x39c18389dd030a 0x33f453488a706aa 0x139406a80470616 0x20dc09b8a8c86ab) (w 0x61455a875e8de3 0x132469e832f0666 0x11ac5348cfd0dda 0xbb41758d289067))))) (q (q (q (q (w 0x265449181250626 0x1da461e820104c2 0x23363ae876309c6 0x113413c85b71395) (w 0x1d7c46a833316fa 0x156c54a8bbf14e6 0x32bc0c2875b119a 0x5e4016846b1066)) (q (w 0x17e436d8cfd14d2 0xec45386ed0992 0x20ce1fa89b084f3 0x25aa466c3f51a8d) (w 0x2334487875f07fe 0x2222466c7630ed2 0x2fb2479cd4304be 0x12c446688f3110a))) (q (q (w 0x254c13c80e7030a 0x20dc5348cfd008e 0x126a479c0d50616 0xf2c001837b024e) (w 0x34c3af860307ea 0x6143b187550eb6 0xc6419783370666 0xb4235844d089e)) (q (w 0x2b405483ff083a 0x23cc044827f01b2 0x1bb437584c9116e 0x20dc45380fd060e) (w 0xa8c1858cfd14d2 0xe1aa80d5008e 0x614258885f1199 0x53c026827901ce)))) (q (q (q (w 0x29a467e804712a6 0x34e06a86f1106e 0x2641588ca10209 0x33f406980a3013a) (w 0x5e41aa80030616 0x63434d400381aa 0x34e25788368133 0xe06a80030616)) (q (w 0x205c660837b123d 0x1f944ee83f507a2 0xc1c03280770e2a 0x1dbc02386eb0d6a) (w 0x207427288110616 0xfd461940d58006 0x126c130862c829f 0x138c40b837b136e))) (q (q (w 0x1f941fa883307a2 0x48c03280770e2a 0x1a3c2fb83070f8a 0x1dbc023886f0bbe) (w 0x1a7c3ff80d50616 0x309c60c40d58006 0x1a7c185876f01aa 0xd4c1d140d58006)) (q (w 0x9e642a83f507a2 0x1dc38a87e513ba 0x1dbc023830700ca 0x139406a800b0616) (w 0xfb423743558006 0x207440888171982 0x180e20d8b3c8bbf 0x2c22185df01d6)))))) (q (q (q (q (q (w 0x1dbc1838c1909ca 0xd5400180d50616 0x48c0c28c8a86ab 0x23ec6a145df8ffe) (w 0x2a840548961087e 0x11c2ef841d01d6 0xd5418387c504fe 0xc185876f01aa)) (q (w 0xc185876f1832 0x177e0758c02887f 0x129427183951831 0x9fc21f841f0b46) (w 0xc185876f06aa 0xd3427240d581aa 0x141ca89030cd6 0x10fe100881486ab))) (q (q (w 0x16142a58c0f0421 0x2cdc21289408c5b 0x166c158469b800e 0x16d433948339682) (w 0x215609b80528ce7 0x76242fc8ff09cd 0x142c1bc88d3003e 0x3a455548cd8a3e)) (q (w 0x23ce184859291a7 0x23fe1e880050745 0x292248fccab05b1 0x147452f49cb8696) (w 0x4f40a0869093a7 0x5061d183d4827b 0x1cba524c36508b5 0x25ac3b44a8d8402)))) (q (q (q (w 0x125a54ac7630ebe 0x2e2a555c0b70246 0x1b92596c72916c6 0x1c143928d05031e) (w 0x48c656418f816e 0x1c160c98704967b 0x1c3a5a1c1930e11 0x23c31b4bed8326)) (q (w 0x309e0c2876297ef 0x1cba619c1850ed1 0x2dc3724c498322 0x14fc4c584949897) (w 0x190c1c0820118b6 0x1a2e05b86b30d16 0x26ba359c1931929 0x157c59d498b8b66))) (q (q (w 0x157e2c385850a52 0x2aaa461c3b71185 0x1852568c12315a2 0xedc37e4615816e) (w 0xec460788c298cb 0x31e65558a94981f 0x2122645c19502ed 0xae43d24c93816e)) (q (w 0x2264613830b1943 0x1ffc23287730486 0x27943b44cd5816e 0x34a612587fa93cb) (w 0x1fea69eccfd0dc9 0x1c9269fc7d907c2 0x1d326a2c7e5058e 0x351e05b896b15c6))))) (q (q (q (q (w 0x234c22f80f11211 0x1bac45b8d4691a7 0x54c4664d47816e 0x54e28f83430a16) (w 0x1da422f80b912ad 0x2fc46a388e307fe 0x21bc2fa86eb116e 0xd1443b4957816e)) (q (w 0x19243478d34868b 0x8044f382d907fe 0x1d0c3ef8d4505de 0x17e2324c7d91956) (w 0x2e943a34d49816e 0x5644f383ff1a8e 0x352e05b88c30486 0x12d421a89e702b1))) (q (q (w 0x1926324830b1a96 0x54c50183f9031d 0x63e25989eb0686 0x225c40b89870e5d) (w 0x261e05b886f12d6 0x261c05b8b630dc9 0x54c50183f90dea 0xffc0c789eb0686)) (q (w 0x192425884b3143e 0x26664cc8724831f 0x4445038d059a0a 0x1f6437588b7092e) (w 0x25ac6244a07816e 0x27b24c3cb2d130e 0x352e05b86eb116e 0x1ffa4f6c0b713d9)))) (q (q (q (w 0x22dc4f68ca19942 0x654070830b0dd6 0x234c1ff8a07130e 0xb2c324818f09c6) (w 0x634215418f816e 0x1dec3ec87430fc2 0x10ae05b87db0f8e 0x2dc43788971a15)) (q (w 0x279c1ff8d468c93 0x22724f6c42b0c92 0x1d1c3fd83e10496 0x227605b842b13da) (w 0x46419788250e9d 0x19e41ff88e308b6 0x1bac4378d47116e 0x3122412c0b70702))) (q (q (w 0x351c41283ff13ce 0x238e0c68746904b 0x10ae215889d104a 0x20963ec8d350e85) (w 0x3412215c18f0855 0x12cc4f583431406 0x280c624489d816e 0x204c4f58acf0686)) (q (w 0x12cc437896b112e 0x12c450f83ff016e 0x2cb244ec89d0966 0x22744f583431406) (w 0x227621584b3031e 0x2dc3f088270fc9 0x6445028724904f 0x125c088882702f2)))))))))) (q (q (q (q (w 0x2dc3ee86eb116e 0x6540708d4a904f 0x10ac0c78827130e 0x227427188d307fe) (w 0x58c5a1489d8596 0x22141b58849112a 0x280c1f0819501c2 0x1f643fd8b2d13d6)) (q (w 0x63c21584b3113a 0x21346564163816e 0x63e05b8bf10ebe 0x33d40c7883712ad) (w 0x54c4f5418f82c6 0x242404f85a282a7 0x20ea442c45f0857 0x117c44280b9049a))) (q (q (w 0x54c2718c7907fe 0x17d442486e507ae 0xb2c375886f116e 0x93605b818f02c6) (w 0xffc22f80e71109 0x54c2718c79112b 0xb2c67e89eb07f2 0x25e40b18a69031e)) (q (w 0x1e920a9c0b7049a 0xd415c810d01ce 0x2d8c1f187090336 0x27ac3ff86e51092) (w 0x1f64613824d816e 0x54e0c7816302a6 0x287c07384e31109 0x342c63c83ff08be)))) (q (q (q (w 0x1bac43788b7112e 0x2792442c0b70596 0x221244ec0b71556 0x2272442c4b10966) (w 0x12cc50f83ff12f2 0x33f244ec0b70962 0x1bac45b8c79112a 0x227427180b70596)) (q (w 0x63c0b18885109a 0x309c525418f82a6 0x54c0c787d90ff6 0x41a0a9c0b702c6) (w 0x264a0b1c0ad01b6 0xbbc6428613011e 0xc2c59c418f816e 0x291c1de8a0d065a))) (q (q (w 0x3512442ca2b09c2 0x2ae05b8cab0156 0x26343b7842d0b55 0x125c1ff845f0172) (w 0x2fc422386eb116e 0x156c500442d816e 0xef450684b4912b 0x1d3a44eca2b09c2)) (q (w 0x2ac5718acf1a86 0x1bac43788b7112e 0xffc21a84b5076e 0x2a5a055c0b7133a) (w 0x2ac65048d3864e 0x54c44e88d30616 0x157 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,9150620989088540336222),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,19109802627393427073689786819157442592),(22,14362820694),(27,1085497268071800977),(35,9150666050926625734750),(36,1040418382992457758),(51,963849490866495519),(69,1085482420772519966),(76,702641815480746017),(83,950361788171845811),(85,41210997034673226471643808522194870304),(87,64383048328715367900954771),(90,465519862336850895076083253388),(91,95),(94,1012654900665982928595003260938),(105,14698135585),(106,9150620989089882619998),(111,6752197464743073595422),(118,1040449725651321031),(127,3166841945927421368051857362866618201696083994),(144,12765628834200420605963),(148,1338782645162543749576811622776838),(158,8855279415932480438384),(160,8634058125027982229642),(166,932331444797317259),(167,1085487920612253835),(169,614091710363148335048851832891),(171,6715331001493094449206),(172,16644489368),(177,65289927079803932852248712),(184,1121528813870399654),(185,166037463367722),(190,34760307072599182939512861),(193,86871620321313),(196,136905036882101),(197,85772108693537),(199,2454419169999162089934657937448986),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,111234457600773039487164461),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(231,1085484072322023622),(236,100066833784966),(237,132505379922118),(240,7302553858654636807934968194465862),(259,10994736881380184383498),(262,1044953871409938462),(264,102266125508746),(265,128654404575370),(266,128655344099466),(271,2028404386284037923462673126735878),(272,9150404803113427607606),(275,128452353101016640017219596),(283,1121528813870096557),(294,614084153912679413720101281824),(302,16107577488),(303,128107534688406),(313,1338782651207984607975840436797446),(314,11289920813158069854226),(315,282270278373146871828672757766),(316,614091105900292572028767182986),(321,837769598330101906),(322,1089971177462849682),(323,1089973376486105234),(329,1094503917571096749),(330,222109200908327),(335,819735405792378905),(342,1094498968695120058),(368,1121529913650462902),(370,136904701575369),(402,14499591248083033849922),(408,1639371844329496620),(412,12027664488512367419398),(413,12027736552154121953286),(418,968386083560824967),(419,4243233078744483151910),(425,9150670554527864299720),(426,8929282597998271348871),(440,53198934889711963091337350),(441,136905573974168),(449,2028466291749516073564784185065478),(451,12175256455500821782538),(452,12175328513094859710474),(456,74962330121229603585056975),(464,8634062630277010899082),(467,423388397919535130),(470,70730204169238078947467402),(473,129207784546474),(474,7674768884197953249416),(476,129206643695786),(483,67963555842068352477073370509482319890),(487,114363101438023),(493,711652312128872478),(495,136353804386393),(502,1035945575932018763),(507,136904701452441),(510,1080983221473689744),(513,7017998479299016757760075512365062),(529,133055269986450),(533,8966135548799832473751),(534,614083549412619412529645838368),(536,120410416431258),(543,1089999760335003691),(545,8670987648569691291786),(558,7933045819780329840787),(567,4243233078744483184682),(572,69521130730605173787492486),(579,9187437903399454187670),(593,119311173279942),(603,117112015798416),(604,1540278906819895321),(605,193522167308361),(606,360305564456271894),(607,12618090910408166268998),(608,130304208887976),(609,1585333594590093344),(610,4243233078744013463607),(611,12618090908207934595091),(612,3449175),(618,1010270902122921203043815292947),(621,194620672491619),(622,194621209395299),(623,10551929453568162258970),(625,15705358563),(626,16242229475),(627,16242262243),(642,124807925784691),(652,132506923434160),(653,891425031574052344718489354278),(661,30225580694797579968569362),(662,136903694844073),(664,9150670557827942711496),(673,136350045495326),(678,13825720464),(683,269902968788159846498022473777),(684,1639371844329504812),(687,616566986015657720641381187614),(690,1058458625931321514),(693,1121528812594897041),(694,9187559541273404022956),(701,33853944681719847509622818),(705,62128715694112),(708,8892393620597372199057),(713,117660227911766),(716,134704335896755),(724,549957784193497929607120731413282958934050),(725,136351656951838),(726,1094498968963309715),(735,74962330121231250302075052),(737,133605830647955),(738,13577348635933522133040),(751,8966104026351018393747),(752,14351864145614343323654),(753,1035945575932575878),(754,14499438098204019736582),(755,14647012050793696149510),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,3481969),(762,3514655),(763,3547451),(764,3383390),(765,3186959),(767,1040450275608486038),(768,118477903405421912725274630),(769,986406526230118547),(771,3514653),(772,127008023109782),(773,3383583),(774,2842911),(775,391851652568793113),(776,136905573982361),(777,423355959239458838),(778,58827831918618),(779,14647165183078376472610),(780,14794739135668052885538),(781,3187043),(782,50180425894264476946820392258879422498),(783,118211392749703),(784,11031603344631304355874),(785,9150548929847785488473),(786,14647165200672710262850),(789,3318087),(790,72846488553444473883279498),(792,3481903),(794,3547439),(795,282280554095039643588122443794),(796,1666430276136091730),(798,117580801514293795863674914),(799,3547447),(801,3383611),(802,3416379),(803,8634058074443668545626),(804,1117024662808887328),(805,1823994135250722834),(806,247606446115881701997610811420),(808,80273610948675),(810,13356379571894910541866),(812,3547457),(813,3318091),(814,2028466291749516060052333485178886),(815,14942313105852063088706),(816,80273610948709),(817,711649014735487006),(818,15052993570294320398402),(820,1035908187906162790),(821,1058470170803519626),(822,3187019),(824,1089951383434608754),(825,133605092925618),(826,3383631),(827,3481935),(828,3514703),(830,8597218685024632193230),(832,819735405792378934),(833,56825306493165181198278796),(834,3514711),(836,2434136767347830231678982132613144),(837,124830556474765478340296763),(838,3473502),(839,3514715),(840,1080944184179867760),(842,36574286156393677350109216),(844,62129655373856),(845,8929206034605582499975),(847,1116972981198831736),(850,7969961830324536705174),(851,3449191),(852,3481959),(857,136351656837153),(858,3416427),(859,3481963),(860,1360119526280503334),(863,599232500292500697545736077446),(865,1053922586415644778),(867,4464621029226762076208),(868,396364600662482975),(869,3246987262537337356310),(870,65894353330339971014918343),(871,3416435),(872,3449203),(876,1058472916629209118),(878,193519952723999),(879,29922832695026112912244742),(880,15436406921),(881,98968060395688),(882,6308954144),(883,127008760897575),(884,118211460325511),(885,3407966),(886,3440734),(887,13960339661),(888,842260002139848737),(889,9187573047676253159636),(890,10201727009),(891,1116994972370542650),(894,9150670554527931408584),(898,113259361976353),(899,65289668825386900918509704),(910,684627416971264024),(925,977399330801057999),(939,1085494517682217105),(953,132505715474608),(955,837749804301860922),(956,1414162721943052317),(958,1085496717980704954),(960,963869287847886934),(962,981864992377716826),(963,120410483581133),(965,86441553801710807428620317),(967,65289705903524282327285908),(969,133605831123122),(971,1012661248707141040212998701062),(973,8966158070098450620623),(987,963872582959571002),(1039,1094495120471548102),(1040,1639370194860736556),(1041,1504246261309063238),(1042,104580127104908851625443387),(1043,5030631862445638903292683071668302),(1044,196819561537571),(1045,1777873),(1046,13893189833),(1047,132505849536688),(1048,127008023109834),(1049,601708682491827883464031781014),(1050,1035930179346415677),(1051,10604478497),(1052,10551947470165694996502),(1053,86447346669393529881427990),(1054,129206509478033),(1055,1094503917638443206),(1056,119311441690777),(1057,1117024663345430617),(1058,1657386792527921231),(1059,968389932254576791),(1060,6308888608),(1061,51682952740896),(1062,113260301500449),(1063,1080950781651853342),(1064,16712098008),(1065,539769061058762446553242501160),(1066,7453326872378002735243),(1067,1058470170803527819),(1068,119311441748175),(1069,113261911916575),(1070,113813212455110),(1071,8929264587998345420939),(1072,116562259992721),(1073,954876934080757899),(1074,3547423),(1075,129758144512043),(1076,1360143716006101034),(1077,269902968788123804504984715298),(1078,13893156945),(1079,3506270),(1080,1080949679992578107),(1081,13960339527),(1082,954876934013632657),(1083,968386083359498375),(1084,1049465171377447046),(1085,120410416398475),(1086,98416425255046),(1087,124523824041331083014701088),(1088,1094477525801844870),(1089,8043712770668483002454),(1090,601709892007974838599253868703),(1091,16375980203),(1092,132506923630800),(1093,136904768675993),(1094,136905506832562),(1095,132506923581642),(1096,1121530463808848073),(1097,963850593868234838),(1098,132506923376816),(1099,3514721),(1100,423386747511373856),(1101,136351656935452),(1102,73450914551754740972765340),(1103,117657408553039),(1104,2842939),(1105,2580767),(1106,136353804632150),(1107,126454441230369),(1108,1117010367546597430),(1109,2892119),(1110,14315123807345938333762),(1111,1035947225669755014),(1112,5792966772361025167496),(1113,136905506963634),(1114,1094504467595583658),(1115,3416411),(1116,515045625596097268704669745178),(1117,127008023118031),(1118,118211460325577),(1119,136905507012824),(1120,9187528005075795230806),(1121,16174915760),(1122,8486484121853924925523),(1123,1089973374874959933),(1124,8523413693780991590534),(1125,8633787858466026315806),(1126,72846304000435343800713398),(1127,136903627784393),(1128,104580717400720310446309402),(1129,14631379100),(1130,9150670557827942449320),(1131,132505715417264),(1132,129206173802669),(1133,127007553347719),(1134,6494024117452704669832),(1135,7933032288087505436807),(1136,1035947773277192231),(1137,119857237147681),(1138,2028404384168011861222355525255174),(1139,264949393987766173110248816646),(1140,1121528809910419486),(1141,136355146186807),(1142,114363102060679),(1143,16644243511),(1144,1116994970223206443),(1145,117659959287894),(1146,1878064273109434418),(1147,1896045683048497174),(1148,1657439569421631536),(1149,132505379938511),(1150,1612345298024710199),(1151,8634058125577939419271),(1152,129207784136843),(1153,129207314800838),(1154,13651113095330943262770),(1155,1121528814205796553),(1156,8966135548799832473746),(1157,132506923581610),(1158,1053962173465280650),(1159,8486470663288824971398),(1160,1094498968963571890),(1161,1094498968963571893),(1162,13651108582383788974135),(1163,1794248),(1164,11585073225236054728730),(1165,1103514963975757970),(1166,132505044328646),(1167,777492238729148972721857060906),(1168,136905573957836),(1169,481936841202163762),(1170,1085497268072218825),(1171,1630433364417462346),(1172,12617969311018801094687),(1173,963870386017198219),(1174,7600896314770914394139),(1175,8855274911783164182555),(1176,1058466323049865370),(1177,16107307057),(1178,127007553347785),(1179,132505044328583),(1180,1094495120404332698),(1181,14564294856),(1182,118211594559638),(1183,1085485721589465289),(1184,968389382498336903),(1185,119311240364231),(1186,14161633480),(1187,114363102093451),(1188,16711876713),(1189,136903694622889),(1190,1058466323049431179),(1191,1914089222441615402),(1192,14564319433),(1193,711649014735487009),(1194,977398780709625990),(1196,1094495120471548054),(1197,119861331779735),(1198,133605831172309),(1199,1058466322915647686),(1200,118211594494102),(1201,100065222246431),(1202,120410617782426),(1203,64987548258139110620332170),(1204,51683154083866),(1205,58829979664463),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,1099011915513651410),(1209,7674741838960152158348),(1210,1121528813870252208),(1211,12765628834200219279389),(1213,86441664356061815668711446),(1214,1040449725517127830),(1215,13960339531),(1216,129207784661197),(1217,129207784562893),(1218,297137347494716228791800496162),(1220,126455716831366),(1221,9187573055923462799541),(1222,3468397745861227175958),(1223,972895731106373811),(1224,9187577559523492823249),(1226,423370803921633306),(1227,118761685926023),(1228,927825092430987342),(1229,7584022607),(1230,8486475169637500305608),(1231,202317723697231),(1232,48384350765126),(1233,13208413754460270772294),(1234,136904701575337),(1235,1121523315976364201),(1236,1121529913046130869),(1237,8560329705974331457736),(1238,1040455772629557383),(1239,1121530463808970968),(1240,129206576603275),(1241,1085497268072161425),(1242,129206576603341),(1243,11585037213481465954335),(1244,1121529913986039975),(1245,1558295503815794719),(1246,132506923425997),(1247,136905573965977),(1248,1058466323049701515),(1249,8707921672962785788108),(1250,12322934004626561294410),(1251,1040450275608510671),(1252,1121528814205984976),(1253,972895730904850567),(1254,8377239354493023089999500712058906),(1255,299615947582513081169580752914),(1256,75264229273503114548084790),(1257,75264524642109967430238414),(1258,1540348726613663766),(1259,9187568539678377894089),(1260,8892389113699881304268),(1261,2068998919981883390543564107759622),(1262,9150675064176684843194),(1263,129758144512205),(1264,901329760518984575619112189995),(1265,423386747444264989),(1267,972895731106177177),(1268,14228717725),(1269,1638557),(1271,1085494517279621265),(1272,8929206035155875692742),(1273,8929264583050610270409),(1274,1085494518957547718),(1275,1085494518957662409),(1276,1666456664482406450),(1277,972895730301067417),(1278,1040450275608436886),(1279,132506990485703),(1280,132506990485680),(1281,968386083359547545),(1282,968361891486449817),(1284,1094504467595583690),(1285,103915727863840),(1286,133605831139541),(1287,968384434092302489),(1288,133605830860978),(1289,136903694844104),(1290,14905514202091300945954),(1291,168229171781655),(1292,1085496717980950733),(1293,1117025764669620397),(1294,128654740119690),(1296,103916332474506),(1297,8966104026352293486731),(1298,8560081976655523029137),(1299,127008761258150),(1300,8707921672962785788107),(1301,8966180598543021719758),(1302,1040450275608019079),(1303,972895730502123655),(1304,1085496717242679497),(1305,132506923507913),(1306,133605830910133),(1307,601710194387003692096840892604),(1308,63475173277808086433841299),(1309,12281397278),(1310,14228791496),(1311,118761684885527),(1312,1666466566462398514),(1313,14698479773),(1314,16712007797),(1315,1040450275608092807),(1316,972895731106586825),(1318,13651113095329265180691),(1319,1044962122311057576),(1320,16711065689),(1321,1085496718383489169),(1322,3506207),(1323,1085496717980852429),(1324,1121528814004502732),(1325,136903762043084),(1326,1121523315976560841),(1327,8560329705974532849870),(1328,136903761952921),(1329,26599578125296231761788953),(1330,136905372786904),(1331,136905372664009),(1332,10604380193),(1333,16712007861),(1334,522480785271013458),(1335,100066161975350),(1336,136905372663977),(1337,7969754636150751019153),(1338,1062978719843696715),(1339,136903896277207),(1340,6494033124652764766344),(1341,134156593365165),(1342,1040450825364340943),(1343,129207314809039),(1344,1121529913986039985),(1345,1044962122311327951),(1346,114363102445643),(1347,1085496717980688557),(1348,1058462474557808840),(1349,16711876821),(1350,1053925879648182296),(1351,13208805619304965660770),(1352,69521204585161304847884436),(1353,1085496712611577990),(1354,8634058124475138457630),(1356,136354139668508),(1357,6368958896100940945218756199923752),(1358,128107064975561),(1359,14564286664),(1360,1094493471136735379),(1361,1121529913046376658),(1362,202317723697256),(1363,1058460275534569670),(1364,1085496716705767622),(1366,132506923507916),(1367,136354006221005),(1368,132505581248713),(1369,851282596369686674),(1370,132505044304017),(1371,136905573933257),(1372,34155991750267354625736736),(1373,1044962121035997319),(1374,1089990971155439762),(1375,1044962120431968425),(1376,9150666051479267909830),(1377,130306356682952),(1378,136905574113449),(1379,2040021),(1380,1589832797848731696),(1381,12618090910408166268950),(1382,720663362091008147),(1383,193521630437408),(1384,3357676749573891375135),(1385,8966104026902922125513),(1386,16711876789),(1387,16376242364),(1388,136905574121681),(1389,133606502006965),(1390,423371354281426970),(1391,1085495067773894856),(1392,116562192883912),(1393,12765570287405265018909),(1394,116009685147786),(1395,972895730904776839),(1396,2150183023526277184971203076702218),(1397,132505044336785),(1398,123615100291544634567647238),(1399,1747451634491203618),(1400,122407096840658888262115334),(1401,132504909906065),(1402,1819509228529131554),(1403,819754099772031030),(1404,128656685744159),(1405,119310904795334),(1406,133605831155925),(1407,1094503917571219669),(1408,981904030141407378),(1409,188572150399007),(1410,32039412254177977467813894),(1411,411077715929231053555777610326019267510278),(1412,71032730812578762820239498),(1413,601707171482019217629267410998),(1414,1080977172481056822),(1415,132505111339181),(1416,62871780391747587306209334),(1417,1040448076048335047),(1418,73450582456316567458594962),(1419,1089970077414260850),(1420,118211594559686),(1421,968388282987135111),(1422,972895730300936330),(1423,8043748777478558138458),(1424,136904768684149),(1425,132505849749711),(1426,12212194965348715659298),(1427,1040455772025569414),(1428,1058470171944542378),(1429,837768498281513018),(1430,136354072821850),(1431,720663362091008139),(1432,119856968712225),(1433,13208332681419566997559),(1434,7969714102104837243027),(1435,968391031765778567),(1437,810742502202261534),(1438,7932523340091818770463),(1439,48060409819999336426815512),(1440,1040455773166624934),(1441,119856431841313),(1442,113259898847287),(1443,255045873673483131460744527882),(1444,1098998170074448028),(1445,136355885498548),(1446,1117025764334076084),(1447,8523413693231168536710),(1448,1094503917571063974),(1449,1094503917638443174),(1450,1117025764266959021),(1451,1878064824006098994),(1452,51680268075046),(1453,119861130453138),(1454,129207784399021),(1455,131955220938833),(1456,117570471157442691138142214),(1457,1117012564556595289),(1458,132506923630768),(1459,100065222451254),(1460,119860593033306),(1461,136905507045564),(1462,8486321992267675230262),(1463,65289927304997658451706002),(1464,129756399468732),(1465,134156257697949),(1466,8633778846318163615771),(1467,409875948562153501),(1468,13577348635934797389872),(1469,1657391190910009447),(1470,8892141388778314014750),(1471,65289410570967669760229521),(1472,1121528814205984944),(1473,16712106197),(1474,132505849700559),(1475,132505379938449),(1476,134156593750204),(1477,720921),(1478,4908912642396202648349303235002568),(1479,9187460452737296728210),(1480,1630362445917470779),(1481,7969808679346547925128),(1482,1094503917571219657),(1483,1914091969341636678),(1484,8486484144393913065499),(1485,14315123791400871985186),(1486,75263159357832243644145800),(1487,716156463526002742),(1488,1121528814205788361),(1489,9187568546825404866761),(1490,51681006321693),(1491,86321931624585),(1492,13208386729564038815782),(1493,129207314800794),(1494,1058470171944542394),(1495,13208337187767973437495),(1496,203417369329699),(1497,9150666051479267508390),(1498,8892262983769364078737),(1499,1062978719843827884),(1500,131951999713392),(1501,129207314800841),(1502,1116991675178483832),(1503,1058472370632253579),(1504,13355924648408021327914),(1505,128103306305670),(1506,13651113095330339184727),(1507,30225580726326077035995175),(1508,124806650757288),(1509,98967590600871),(1510,14942272563556993196059),(1511,1099011914909573335),(1512,1094495120471548039),(1513,118211594518678),(1514,16711819465),(1515,120410617364555),(1516,968361341193633816),(1517,810742502202212376),(1518,1053941280395296874),(1519,98967590625448),(1520,927840490828922958),(1521,1035941176207327271),(1522,981870484633411611),(1523,9187564043226314096808),(1524,16712098024),(1525,8486484121854260568154),(1526,128652524994593),(1527,1053944579600334891),(1528,711654509138894875),(1529,1035926881885814886),(1530,102265185763386),(1531,282280554095039643588122443799),(1532,119857371807834),(1533,1117019163639873575),(1534,133051511095313),(1535,136350046027793),(1536,1085495067438088337),(1537,1094495120403939478),(1538,1094502817254269129),(1539,1094495120404390089),(1540,136349978919002),(1541,175929444237344),(1542,11437247068317056942099),(1543,132506923409581),(1544,8855373998671816433804),(1545,972895731106341011),(1546,28413114401664562478006298),(1547,133054732320799),(1548,136353267253279),(1549,117658348552278),(1550,129207314800721),(1551,91284894117785883143143462),(1552,13208805619304965660710),(1553,1067482319538487503),(1554,7896048723000072126550),(1555,119857371365409),(1556,1914089222441812010),(1557,1085484072322039943),(1558,8560329705972183736487),(1559,1121529913046417559),(1560,1085496717511090321),(1561,128653464518689),(1562,117570471193471488694116358),(1563,136905574195431),(1564,129206509478058),(1565,1085496716705767594),(1566,8966135553199758000274),(1567,432),(1568,4026925088),(1569,117570471175457090184601610),(1570,1085496718316142761),(1571,1121528812259319953),(1572,128653061865505),(1573,720928),(1574,32438814507037),(1575,112443752355270242096021554),(1576,416),(1577,32989308665882),(1578,117661569302559),(1579,117570471193476436697694214),(1580,1121523315305513164),(1581,1414189110893436978),(1582,11437229051169768464411),(1583,136353267564664),(1584,1117010367815032890),(1585,8892294512816187121750),(1586,1117025214175748296),(1587,1121531013564604623),(1588,503637843795665278203456558679590902759458),(1589,61479228978963046655695382347459690530),(1590,4126065276321770656246495541122595498989338658),(1591,1121529913650503862),(1592,8892294512816186638415),(1593,113261912768566),(1594,131955220676639),(1595,111829881547431942942285874),(1597,6752197464743073595478),(1598,299614436646806670544692674594),(1599,16712097949),(1600,8892294528756957757471),(1601,7969898747490334834833),(1603,1094503917570941109),(1604,133050571571231),(1605,716158662750707862),(1606,900823841806647468),(1607,1058470171474780360),(1608,1085466478256726161),(1609,655392),(1610,136351656837136),(1611,11807033199946923212832),(1612,131955221053552),(1613,508963937799503904),(1614,13466420430076284846086),(1615,123616354679154344234074141),(1616,136354073067610),(1617,3468397761256201912351),(1618,13825605663),(1619,113262181204026),(1620,113262180384799),(1623,206716307021912),(1624,92487031332919954129707026),(1625,100066162319390),(1626,8043744286519219970071),(1627,7674768860558251925640),(1628,616559731427506179310556946568),(1629,6863008500583537827867),(1630,7674750846159474008204),(1631,6678442016945168629896),(1632,1117021362931564587),(1633,1085494517749383337),(1634,1121529913650028701),(1635,7969808679346547925142),(1636,7674566196924947456136),(1637,4243174508307478405146),(1638,193138594659056679163395129350),(1639,12987588791862953426976),(1640,10470162465),(1641,120410953367702),(1642,74962293128654566573424700),(1643,64684505060910222651138134),(1644,136353267761230),(1645,1116992775227015336),(1646,103915124400186),(1647,7969952794534623781014),(1648,1080962878159519856),(1649,113260167282721),(1650,111829881506892948957519927),(1651,9150670525388523765776),(1652,122407096840672632358789126),(1653,2028466291749516082574179912728582),(1654,98967926169768),(1655,128105185681579),(1656,13208386729564038815799),(1657,126454441230415),(1659,1080992565912535083),(1660,1288061931101593622),(1661,131951596797985),(1662,10604445729),(1663,51682885238809),(1664,7674566196925484376203),(1665,8855473044873370263623),(1667,508958440845598752),(1668,119860592590879),(1669,106394622792125097779642400),(1670,9187573047673702678696),(1671,126457662455839),(1672,1085496717980680364),(1673,708167596529302829294913052694),(1674,923331392435224715),(1675,1085494518219399313),(1676,166033839439910),(1677,708167595791243879977809338390),(1678,1022435325195247754),(1679,102264782405665),(1680,927825093705998360),(1681,74961481197161656525832312),(1682,126457193234599),(1683,282270278225572919239466278930),(1684,131956025802801),(1685,1040455771018895529),(1686,7969952822571901829256),(1687,1080981568514555993),(1688,963872585039945786),(1689,8966104026349407748235),(1690,1558295504352665629),(1691,12282167329),(1692,114363102224523),(1693,131953677172769),(1694,86871619911768),(1695,1080983771161509969),(1696,932356187030601873),(1697,9150670554528199868616),(1699,8633778838071222591547),(1700,413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c3b18be5031d 0x1f2c3fa87830ffe 0x28da055c0ab085a 0x156c51888951416) (w 0xd4086418f816e 0x2d7c0ca842d81c2 0x21bc44b818f1a16 0x27ac05b84b31092)) (q (w 0x2cf24abc0ab02a6 0xf843b54979816e 0x63c4bc89878ebe 0x1f620c7c0b71092) (w 0x12cc4f5818f049a 0x2ae0a980ab12ae 0x12d20c7c0f3145d 0x234c4ce8c65086a))) (q (q (w 0x15e2126c55b1456 0x144423888450aae 0x1d2c25d83e11336 0x1d4c3a487410e9e) (w 0x1b143478ae3104a 0x2dc2fc886f0d26 0x10d425a83a511c6 0x2274469899d07fe)) (q (w 0x54c0558535049a 0x95c08786f4849b 0x5941818bc903de 0x28c444a8a370602) (w 0x5e42ad89c3065a 0x2e4a0b2c4b10966 0x20fc0f686e3006a 0x175c2cf8a6919fa)))) (q (q (q (w 0x22141a1850d0ac6 0x12ee0bc8a2b09c2 0x1bd42abc05712e5 0x265c4f38b3f06ca) (w 0x5e4223845f08b6 0x175e07081588b3f 0x167c51b816102ee 0x5860c884b302f2)) (q (w 0x267c0888a0519f5 0xffc2a88827092e 0x1b140c8859f02c2 0xc2c437868f0bf2) (w 0x5944f584bb02f2 0x2dc0a980ab049a 0x1b1418a857882c3 0x1dac4c385f90a22))) (q (q (w 0x2dc45381850ede 0x5944f584bb02c2 0x54e0a980ab049a 0x2cc45a1842d184d) (w 0x5e412689eb02a6 0x14c2055c8510156 0x339c371415396e2 0x168c2d285b70b8e)) (q (w 0x143c29084ff0b3a 0x11943b98d430b02 0xffc231882b0876 0x13346718d4707c6) (w 0x17e437288970db6 0x12d41de846510de 0x10ec469848f01c2 0x1b9441b80b70156))))) (q (q (q (q (w 0x58605b80ab08ca 0x596469889d18c9 0x5843a382ef19a9 0x10ec41584b502ca) (w 0x2e2c39241618156 0x135c2158bd282cb 0xe044b5853f07fe 0x2104624820102ca)) (q (w 0x1ad423286e50596 0x34f418580b70dd6 0x2dc25984651082 0x2cb20b2c1610156) (w 0x12cc55681651082 0x1d3a0b0c0ab02c2 0x1b94671899b031a 0x92c5bb4165816e))) (q (q (w 0x592126c74d1026 0x2ac0b0816588ca 0x33ec4cd89988857 0x210405b84650dca) (w 0x10ac25981610156 0xc14118877282c3 0x272427188b30532 0xedc2d78b490596)) (q (w 0x58421d84b5077a 0x1a2c48f43058156 0x80434e86930bee 0x338c1f08cfa8857) (w 0x10b605b84cf099a 0xc14216842b0499 0x2d24174848508ca 0x2ac0b085af0876)))) (q (q (q (w 0xc1608c89cc849b 0x90c25a83b70ee5 0x11943a381871132 0x16bc21d8b4905d2) (w 0x2ac0b084850e52 0x119444c8d29016e 0x10ec5a4842b85d2 0x1ca43a381870b5e)) (q (w 0x2ac0b0824d090a 0x58424089eb016e 0x5e444c424d8156 0x23a4108804d02ee) (w 0x16841ff895b15a2 0x90c5e481f70532 0x14a42a3854b11b2 0x119416588890a32))) (q (q (w 0x13605b82e90b5e 0x2262182c0b70609 0x1c5c3a7824b0322 0x1342168693060a) (w 0xba424285af08ca 0x61c215404d816e 0x13424287290e8e 0x12d41db83bd0762)) (q (w 0x9342d7843b1692 0x27ac05b80ab02c2 0x13605581610902 0x2ae38681cb0dfd) (w 0x2caa0b0cc1316dd 0x1e720c3c25504ae 0x6142d5424d8572 0x10ae03b8cd8860b)))))) (q (q (q (q (q (w 0x1f12216cb450f41 0x1e74026848f8572 0x10ec4ce44bb809a 0xc2c653459f886a) (w 0x20340e587ac8b8f 0x121415b87208bf3 0x1f12345c79d10a2 0x1a2c25d424d849a)) (q (w 0xc2453744bb809a 0x1b9618484ba8d17 0x206a345c68b0f41 0xc2462f46eb8572) (w 0x12ec34584bb0572 0x20960c2876e8e8f 0x25a2413c1850eb1 0x156c0a9483f816e))) (q (q (w 0x21162948be882a7 0x2f6a424c52517d1 0xbf417c8af7056e 0x138c16e88b2910b) (w 0x2b1c5a488851092 0x21263a385af0976 0x2142442cbc91a19 0x21263a38849090a)) (q (w 0x1194499818b1131 0x14a42c0418b816e 0x2a04042818a923f 0x1214372819d123e) (w 0xedc1df8bc90b9e 0xba42ed82f905fa 0x234c2cf8b49096a 0xb8444e85af0976)))) (q (q (q (w 0x1d1c63f87471092 0x13602685c70317 0x13602683070315 0x1344ce859f1719) (w 0x5be05b816e8317 0x134a0cec0b70899 0x2dc267444d816e 0x126605b84988977)) (q (w 0x125224bc0b7092d 0x2dc2684495816e 0x133605b84cc899f 0x114a228c0b708a1) (w 0x2dc2274453816e 0x126e05b849a889f 0x2262268c0b710fd 0x2dc4bd44d3816e))) (q (q (w 0x171e05b86ec8b3f 0x1a322edc0b710dd 0x2dc1e3468d816e 0x1b9605b8994878f) (w 0x212a309c0b70c25 0x2dc1a346ed816e 0x1d1e05b8a6c868f 0x278a34ac0b70d29)) (q (w 0x2dc60a4849816e 0x21be05b89229097 0x2d62237c0b708dd 0x2dc651487f816e) (w 0xe9e05b83a69133 0x342a44ec0b715b9 0x2dc5d2491f816e 0x255e05b8cfe9247))))) (q (q (q (q (w 0x332a2c1c0b70b05 0x2dc68d495b816e 0x25ee05b89d492d3 0xa4c9c0b71571) (w 0x2dc0234003816e 0x265605b8d06808f 0x2632363c0b70d8d 0x2dc06a498d816e)) (q (w 0x3563428450816f 0x19924ccca3f0935 0x1eba239c47308ee 0xe5c3384477860e) (w 0x133a4cdc3d111b6 0x2b9a4e6c3e50d26 0xc1c2cc49d581e6 0x133a2ccc5cf0562))) (q (q (w 0x97c29749e387b2 0x27b605d85ec93cb 0x25f2503c1df0481 0x1484512441b8836) (w 0x16e44d74a0b83a6 0x272411a8974935f 0x25d61008820846b 0x18724c2c1e71309)) (q (w 0x7b44f24a1f940e 0x121422f85d30b32 0x634566875083db 0x28960c2876d02f2) (w 0x574083882b0101 0x35243494a2b82be 0x2e1c0404a2f899a 0x19c40158a2a946f)))) (q (q (q (w 0x1c4c5128177025e 0x1ccc0c687510326 0x5e40c2876d0322 0x28ae2598a60944b) (w 0x143c15c881d0ba6 0x5343f183e10af2 0x64c3898d490d8a 0x1ccc06b80dd0ce2)) (q (w 0x1d440c2876d0322 0x53640c824b031a 0x28de08080b3146d 0x12c44f58b871979) (w 0x173c15c881c9497 0x2e1c040810314db 0x40c21d8a6c8207 0x53451b81670bb2))) (q (q (w 0x3743388057025e 0xc2c3d78a2501ae 0x1db439987510e26 0x6140c8818d0326) (w 0x11ac517410382f2 0x2896415810e829b 0x202517c3d70299 0xdd401c415f82be)) (q (w 0x29b641583d0946f 0xf32537c24b09a5 0xf3649d836d06ce 0x2a061b6836712bd) (w 0x254454f4a979276 0xe3453643cd879a 0x22dc24a43cd879a 0x29dc428467f8cfe))))))) (q (q (q (q (q (q (w 0x101c41f4a6d985e 0x2ae61eb88229557 0x1dba568c4070935 0x136440b4add91d2) (w 0x1836306849a95c7 0xe7a573cc9d0ab1 0x9b43e04b2d8762 0x2cf669c80529673)) (q (w 0x2d663fc8c5b16e9 0xf4c52d88ff115d 0x8140fe8ae691ff 0x2b9e0398402840b) (w 0xb25b7c30b0f59 0x19f42e54b758612 0x16044ff8b7096ef 0x2e3608b87529717))) (q (q (w 0x26aa5d2c569120d 0x16e44c84bdb8a3a 0x13dc1e785389323 0x171c62886a70d6a) (w 0x2fcc4598b1709b2 0x156c5e486e317ba 0x14a428785510ad2 0x1a9c54743cf8ba6)) (q (w 0x2c5c26c850f0b8e 0x1b0c5e486e31166 0x245ef8bf31216 0x14a45e4800f001a) (w 0x16e457045298ba6 0x2c3c2e985270bba 0xf3e56a83cf0a52 0xf3a294c40708a5)))) (q (q (q (w 0x29a464943cf94ca 0x2a3e1e783f507ae 0x26465b8899111f5 0x2642570c5d90b9d) (w 0x2dc24c8cae107e2 0x26441e74ae18ab6 0x151c1d789c29323 0x91c0e3887e9387)) (q (w 0x2e4429f83a90af6 0x99c62886b50402 0x1ed42e386d10b22 0xc1c3f184d90ef6) (w 0x149c1968c0f0fbe 0x85c3ee856f0ba6 0x16945388ad517c2 0x29942e785af0b72))) (q (q (w 0x224448b4bdf9322 0x2f8c4a484f897c3 0x29942e386a70fba 0x324a609c99117be) (w 0x241c6718c1587ae 0x13646094c2f895e 0x26443ee88510fc6 0x2f845964c1394ca)) (q (w 0x242c2ad854700a2 0x2f864c88c130fbe 0xec45968c2f0659 0x151c0288be10b72) (w 0x304c3ef855b1216 0x21442724be19322 0x5ba5f0ca6517c2 0x304e0bd806b1886))))) (q (q (q (q (w 0x26ae4d583650a0d 0x1712617c5f30d19 0x114a2e2c68d0be6 0x2d5c6284c5f8d0a) (w 0x31961fa858496af 0x306a63cc37b0931 0xc243b04c858612 0x1a3264ec185005a)) (q (w 0x38c082494f929e 0x574082402f805e 0x32ae53088a49947 0x3094015815d021d) (w 0x1b2c1eb815e995b 0x4443b08c9d0172 0xb4612802b16ea 0xad42f44ccb88ca))) (q (q (w 0x332c6514cd59886 0xb4612802b195a 0x328e17d8cd6984b 0x1dc4528cb90fad) (w 0x32b63b080330336 0x32b465cc5d31149 0x143c65c4cad83e2 0x1a5c2f9824b0af2)) (q (w 0x18465583d70dba 0x66c656808700fe 0x21a655c7610066 0x32ac3f78c631902) (w 0x1d8401981bd0336 0xcc0cd810e9903 0x3152655cc8108ca 0x2cc3b08cad90c2)))) (q (q (q (w 0x941bc4cb99956 0x18408681b5065a 0x21c04081f100ae 0x32ac05980ad1972) (w 0xcc0cd8c8108ca 0x20ac0864c8196ea 0xec419680350102 0x224c07d820900a6)) (q (w 0x17c0b380b3015a 0x164c6408ca316ea 0x2292655c19b184a 0x59c1df8b9d973a) (w 0x66c61287810162 0x32ac2c98c811946 0xcb422082a09973 0x224c13d8cb9006a))) (q (q (w 0x2c40b383bf00ae 0x32046518cab0f02 0xa860cd8c250b26 0xefc02f8b9d0f01) (w 0x164c6408ca302ce 0xa84015819b184a 0x17c6568080877f 0xefc05980b10f02)) (q (w 0x66c6408b750ec2 0x172a150c2a10056 0x6fc12d43bf89fe 0x1adc3464893837a) (w 0xbcc1788cd496eb 0x2142178c5830c26 0x45c1784b9d94c2 0xadc39382a10e8a)))))) (q (q (q (q (q (w 0x32743e4877f0fd2 0x1ac60d8c258f46 0x245a640c8f30ec2 0x32ae1ca8ca3905a) (w 0x21fc178811311cd 0x1dfc3f48cab0fda 0x72c1258c9d0f92 0xa843a282b50566)) (q (w 0x306c3d182b70e4e 0x1dc3eb807100d6 0x32043f388f30ec2 0xf4c1c58b128543) (w 0x1d82178c86107a2 0xbc23a2c8f3184a 0x1f5c3a287e7094e 0xa843f5807700d6))) (q (q (w 0x23cc60d88f30ec2 0x1d1664285928543 0x11323bfc3f31269 0x6fc2b647e787c2) (w 0x23ce53085d48adb 0x12da49ac2a50a35 0x25bc285832d0792 0x31140f4888918c6)) (q (w 0xbe417e87810a42 0x12de2ad85dd0762 0x6f46228c631835 0x19a589c2a10fde) (w 0x2d545b88be11366 0x139c2ad84e505fa 0x2e1c12c889480cf 0x1e0417c85bd16e2)))) (q (q (q (w 0x156c1d78aad00ce 0x2724452406789ce 0x1d8425b8b1300ce 0x164c272854b0612) (w 0xa843f784e70ab6 0x1e042dd88a480cf 0xa843f7855b0bba 0x7a45c5850a896f)) (q (w 0xb7c25b8521188a 0x82c15087ef0ab6 0x20ac4d24b138b26 0x22240de855b169a) (w 0x148627384e50a42 0x164c3c082f9096d 0x139c5898066896f 0xf5c376406789ca))) (q (q (w 0x2d5623286ec9627 0x1fbc5c38a8b1149 0x327437684650542 0x227e3eb889f07ae) (w 0x1fbc44f83f50e89 0x7c425b47458542 0x242c28c88890416 0x19c15087ef0b26)) (q (w 0x15f447940678e8a 0x31c42dd8189077a 0xae43f982b70e4e 0x2304452420b8fde) (w 0x82c2c3850f19e2 0xa843f787a30b26 0x1aa43f687450fe2 0x19e3eb80670d1a))))) (q (q (q (q (w 0xadc1e78a610e4d 0x1e8c2b382b90fe6 0xa843f7858100ce 0x1474452420b8e8a) (w 0xf3e15087ef0416 0x308225bc6a70b8d 0x143c033868d0d52 0x1fac3d181cb0416)) (q (w 0x253a033c745079e 0x2114452420b8702 0xf3e03382a10fde 0xbf42b48b6b1149) (w 0x164c03382a10fde 0x19c2d788a48afb 0x127c05284208e8b 0x10c462a449f886a))) (q (q (w 0x84c00580510842 0x168421a849f05ce 0x19c2be83090ec2 0x164c3a285dd0ab6) (w 0x1e02150c2a10fde 0xa8413e83cf879e 0x19e2be80670b26 0x15f42c982f9079d)) (q (w 0x12dc27c406780ce 0x540fe88e484fb 0x191430982d9007e 0x11a433241fd98a2) (w 0x3542ed42a188ce 0x19740ce40d58666 0xf4c1b38a9e879f 0x101c33f436787a2)))) (q (q (q (w 0x2dd429f449f897e 0x114465a87628afb 0x6d412d4593897e 0x48c3e0425b836e) (w 0x15a446a467f8ff6 0x9b437247458376 0x1e8e5568be08f03 0xc6c18f85390f9d)) (q (w 0x20e409189988faf 0x2f0c0cc830c8fd7 0x1fb66008083010a 0x72c3f6824310fd) (w 0x10ec3f547ed8f5e 0x30fc45b88650fd7 0x1fb4185876d18a2 0xe3c02587fd065a))) (q (q (w 0xf441bd8103029e 0x203c3e1833d0696 0x1b7a3f6c3d30692 0x71c035829105da) (w 0x90c27d8c41039a 0x15442c085850a1e 0x1a9c100857d0a7a 0x1fac19647f38b8e)) (q (w 0x20542218a570ffa 0x22dc35a88650fe6 0xc2c3b68c51187e 0xcbc1e8837b0206) (w 0x203c3e184e5067a 0xd2c33880890692 0x29ac40e444387a6 0x95c12a82b9162e)))))))) (q (q (q (q (q (q (q (w 0x1a9c27d850f0b0e 0x110c3d781cb0b8e 0xf4c1a4880f065e 0x26c421f87ec8887) (w 0x231a21fc7c30886 0x10fc40c858313d6 0x10fe1e98103067a 0x110e18582b90f5d)) (q (w 0x40c3f5c4651895 0x87c187886e8fdb 0x914123806f00ea 0x1f4c40a820110fe) (w 0x1fce0e587c3100e 0x303c1cf8895122d 0x34442a380510452 0x203c3f9855b1216))) (q (q (w 0xc2c3d7830909ca 0x20743f68be10782 0x20743f68a650886 0x261464d47ed8886) (w 0xbb417589eb06ae 0x110c3ca8583118e 0x40c3f688190496 0x1fce27883090f86)) (q (w 0x27aa422c4b118b1 0xf342c188c705ca 0x110c40e87f30fc6 0xc2408187ed1032) (w 0x21fc3738750879b 0x139c40a8201189a 0x1fb440c824b079a 0xf3618487c30206)))) (q (q (q (w 0x1f0c40a820110fd 0x153c63c87fc8887 0x1a3c0fb82d1095e 0x160c2ed887f118e) (w 0x139440781cb0886 0x1fb440c824b079a 0xc2c18487af0f86 0x22643f843cd8206)) (q (w 0xf343b6810312f2 0x1f0c46384af0ffa 0x1b9e12581031882 0x1b9406382eb1a4d) (w 0x48c100898d113a 0x277427f85308fdb 0x20f444489ff0f46 0x1fc43f688150ab6))) (q (q (w 0x1e543e9843f07a6 0xc3415183f50782 0x1db43e186e71032 0x1d4221fc103079a) (w 0x27fc1218c4d1486 0xdec29e855118ca 0x314435a83d107a6 0x1ff461888150402)) (q (w 0x1f0c08183f5087e 0x17a221fc6e71032 0x5b462182d705d6 0x184c61a8b9a8dcf) (w 0x30fc2fb821f0dce 0x1c4c1e68bfc8dcf 0x1cc373443f887e 0xc5c17682b500da))))) (q (q (q (q (w 0x305a039cd490ca6 0x10fe1e6876d087e 0x1c4e43280b902dd 0x1db21dac3af0769) (w 0x66c5bf43cd879a 0x14640f888888edb 0x1fce12585788fdb 0x31ea1a2c3270689)) (q (w 0x2254570480f81c6 0xdd449d45198a32 0x3112082c1050212 0x4cc0b348958486) (w 0x56e0ad815e913f 0x17342dc89430ba5 0x1736415877282bf 0x14a23b9c4330b9d))) (q (q (w 0x8b410945298666 0x24143a642138106 0x22960c88d20845b 0x1f82460c4370849) (w 0x23042e748c78496 0x1fc53448d5957a 0x217c5a048e582f2 0xd861b0898490bf)) (q (w 0x2caa2d9c5b3186d 0x235c24648f3842e 0x10f661b8a65087a 0xcb442ec85d07a9) (w 0x241669283d291af 0xd2420e80eb08c5 0x250e43083d29277 0x12ea194c329122d)))) (q (q (q (w 0x11ac226494f88d6 0x2666079861e92f3 0x37a4c8ca5b1321 0x16bc2ce40df81c6) (w 0x282e12b8a0a8b3b 0x255a58bc1691a25 0x111c2c941818302 0x20ce419897c8b27)) (q (w 0x8124abc19b1495 0x8744ba42058346 0xe2e08002843b 0x114a0f6c0e703d9) (w 0xbe45e44975865e 0xef45b54a4b85fa 0x2dd627584f89657 0x291e523834f1581))) (q (q (w 0x2c72560c8610dd1 0x2d041a4800514fa 0x2b0c1e84b1d9192 0xebc1ce482d905a) (w 0x16146778580873b 0xebe1d9855d1386 0x157639082c70f89 0x1d7c3ec81230f69)) (q (w 0xaac14582769387 0x2dfe37587ac9587 0xf6e3ac83db0edd 0x22c25c5c9951035) (w 0x66c0b14b9b81b6 0x306e420816297fb 0x672054c0db0151 0x108c2524c218666)))))) (q (q (q (q (q (w 0x151c260854e8847 0x153e1858a688983 0xf4c1bd832f093d 0xf7c227449f87a2) (w 0x30c668187e0984b 0x30de3d480cf0ecd 0x2b7a510ca210a95 0x288a56fc43b1056)) (q (w 0x20ac1b34a238736 0x31561f087c0988b 0x2232424c2431091 0x3102051c0a50146) (w 0xb1c3b74c599266 0xd7c07f4c638e32 0x11ac5e8802c81ff 0x2b444f4c7188ca))) (q (q (w 0x117c2818598913f 0x2462281c0e708c2 0x23ac3d545999142 0x160454e85309143) (w 0x45c5f8873e953b 0x1d0a5f2cbe50f72 0x80444e4c7985de 0x320665d87a498f7)) (q (w 0x5ee3b5817b0e9d 0x972642c24b0aed 0x1f92119c2330102 0xbbc44e4b8b9716) (w 0x64c38a4c9b8232 0x2bbc35c85e8995b 0x303235cc2b3056a 0x77c27c4c0d8192)))) (q (q (q (w 0x16c45c14cb583ce 0x11fc22f4b8391f6 0x22ec0264cb98822 0xebe50c83ae9977) (w 0x1c5a665c2a510fd 0x33560c88717831a 0x335e3df84d90f79 0x1bb25b6cb6d0f55)) (q (w 0x8044344ce788d6 0x156c4ef89d899df 0x2e040f48be693bf 0xdec49341e982e2) (w 0x314c5e3889c924f 0x16bc5ce8372978f 0x33ee0c684d299eb 0x2e5657f8b950659))) (q (q (w 0xfea570cae11111 0x212a1fdcc07076e 0x3740bb484b8702 0x340e091849a99ff) (w 0x30bc2bc4d05880e 0x8945928386985f 0x1e5a592c4ed0752 0x41a3cbc61300d6)) (q (w 0x28741094d078866 0x201c5e287e88427 0x1fa627784e90fea 0x1daa50ec46b0339) (w 0x2b5c5304bc5830a 0x2b5e56a829d0532 0x2e74428882b0ddd 0x1bbe0038ad7050e))))) (q (q (q (q (w 0xac256bc38d0cd5 0x1bbe07183070dde 0x2f542e784450659 0x241442e8a610216) (w 0x9c0e881d701c6 0x28ea00fc6ef003e 0xf4c19784510182 0x1c8469886ed07ae)) (q (w 0x176c342801f005a 0x1e5c3324027860e 0x1cac38d87230e32 0x11a4697846d139a) (w 0xa82085cd4908ce 0x1c6c391871915da 0x11b408589cd0e56 0x4c6258d491a5e))) (q (q (w 0xc2c00f8307005a 0x147455d4027804e 0x1dac53187308217 0x16c441585ce88db) (w 0x148c46d885d065a 0x139a377c34d1576 0x26b41a686ef1206 0x3474419869a8ddf)) (q (w 0x1e5e4d681d7000a 0x1dac697867f08d9 0x92c617446d805a 0x7c67e846d1067) (w 0xc2c55d850f07ae 0x42c3778797060e 0x1e1c615410b91b6 0x1e8c47f446d8652)))) (q (q (q (w 0x2a3c4a8848d0656 0x7c236830b0782 0x2f7a085c9990216 0x34dc37683c108ca) (w 0x42e08583d7003e 0x9e0858999004d 0x7e013801f1a6d 0x21dc43083b51635)) (q (w 0x2cdc0bc802b0696 0x10ec083402781c6 0x17c04088610166 0x11b61a0848a8217) (w 0xbc53980290166 0x32fc085800903a2 0xac013830b106e 0x38c00f81790a9e))) (q (q (w 0xbe21c8d06804f 0xc61a0803106f1 0x2502085c24b1325 0x9c69b41d181e6) (w 0x28404e8930804f 0xe3c02d8b3c86f3 0x1714376405b928e 0x7cc29944398496)) (q (w 0x3304425437786ee 0x5c2299c7c5102e 0x14220b8cbcb1792 0x20ac3cd454f985a) (w 0x17160268cbb11f6 0x173a377c48513cd 0x29244ce47878b62 0x1a4c33a88228f2f))))))) (q (q (q (q (q (q (w 0x1e6e0cb8b2e8ceb 0x1044425c34911ad 0xefc22d4877938e 0x235e56484ce877f) (w 0x195634686b70ca9 0x1ccc18382b70f5d 0x23fe16185ee8e67 0x312a21fc733087d)) (q (w 0x176c44b89e308e6 0xd423287068e67 0x12a45218c4b10c2 0x44c2f044a98336) (w 0x1c1e15a85e91826 0x11da194c32910c1 0x12a43a882f30e0e 0xa442ed85f5087e))) (q (q (w 0x1f8c038806b0b06 0x1e5408187d300ee 0x2d8430a4477900e 0x77c2f48c350c26) (w 0xca453f88150886 0xa4423b87c305da 0x1f8c038806b0b06 0x40c12587d300ee)) (q (w 0x26ea194c8070f2a 0x1a3c3e183d106f6 0x110e03b87e30bb6 0x18a40d981df183d) (w 0x184c048849a88ef 0x11dc57885eb0953 0x1a3c29a83d106f6 0x11de34686310bb6)))) (q (q (q (w 0x1a6c30481ed008d 0x31406387af0fe2 0x40c08e86130172 0x1262383c7fd087e) (w 0x45c12085750a6e 0x6cc17a81df03ce 0x176c3478477102a 0xa4434686310be6)) (q (w 0x1f8c038806b0b06 0x40c12587d300ee 0xb2c32788070f2a 0x2b412d41178886) (w 0x43c043803103bf 0xcb4625803508ca 0x199403080570852 0x66c1f3850f1822))) (q (q (w 0x8943a88c850aea 0x201c3e9821705e6 0x17cc2c1856f087e 0x92c6a489cd0d1a) (w 0x17b43fe81170206 0x1c1c325807100d6 0x15bc03b87e30652 0x22b2018c7950fa6)) (q (w 0x30bc376842906c6 0x178401883d710c2 0x1c43f183290e0e 0x35244e6807700d6) (w 0x1f4c3ca856f0496 0x12a2018c103100e 0x45e2ed868f023a 0x11ac22285cf1039))))) (q (q (q (q (w 0x1ba419687f11522 0xe2c4cd8671126e 0x22408b87fd029e 0xfd41e8837b07a6) (w 0x40c21f80311032 0x2a3c40e425b88ca 0xbd60818c9285e7 0xd2c15c80030f5d)) (q (w 0x3f43f8847b0692 0x253c17940fd887e 0xd7c1f5832301fa 0x225c40c810308ca) (w 0x1a1c25d83c10bb6 0x1ec0b485e10cf6 0xfd41e985db112e 0x1c403580311032))) (q (q (w 0xbd43ca81030fa6 0x1fc4063845081fb 0x1ff40a786710dd2 0x3f4044811704b6) (w 0xdec2ed86850206 0xfd41e9832f07a2 0x322460b80311032 0xeac4354031879a)) (q (w 0x40e0c68c9281fb 0x2afa12dc9ed08e5 0xc9c37e42f383e2 0x9a4202859485eb) (w 0x1aec35e85e10c4a 0x7942b885590af6 0xd7402080190446 0x1a343548ba910fe)))) (q (q (q (w 0x15f41d48c510d9e 0x154429841e589b2 0xc8e2a3872e84d3 0x208a194cb510061) (w 0xe0e23484cb0706 0x19e419980d508a6 0x1fca06ac5db0d0a 0x1cd428e8731114a)) (q (w 0xf36285850f0572 0x352406a86c50e5a 0x1016224849687d7 0xc4e44e831310fd) (w 0x119c24a807512d9 0x234202443f88d2 0xccc610843f08a6 0x112403a80d48887))) (q (q (w 0x176c342868f0886 0xf6431e88ac81ab 0x1a3c44b84cd07ba 0x1c6c200c4010bb6) (w 0xc2221c72b0e46 0x135c1ee89090806 0x72c19784fd099a 0x5dc38f811108c6)) (q (w 0x1c077830b0612 0xffc0bc872b0e36 0x1ae404b85e08807 0x2e40e5806f0556) (w 0xc2c4878d1f0e3e 0x1cac391871b0612 0x18d427883c107fe 0x100c67e8c3f0c7e)))))) (q (q (q (q (q (w 0x225c34784430e4e 0x33f434686a90bb6 0x155c5ec409780ea 0x1c9c22f845b0f2e) (w 0x13c404b846501aa 0x33f438b872b0e36 0xf041ff81790dea 0x714176821e812f)) (q (w 0x7dc189889d0dca 0xdec249807500a6 0xec2ed86791046 0x1c8c197897307ae) (w 0x1c7c1848d1f0e56 0x33f409781790616 0x14e38b86f500ae 0x20404282f3146d))) (q (q (w 0x15c029845b1056 0x25c39683ff000a 0x14e0bc86f50e2e 0xd3c189cacd0e39) (w 0x1c5c0298bd908c6 0x1cb41ff817919fa 0x24ac3cd4053812e 0xe0c67584cc8807)) (q (w 0x1cac38d807500de 0x176c33c8d490d26 0x1ae462b887e8707 0xcd41e681c3062a) (w 0xc2468f8383065e 0xf0439587230e36 0x18d404b872d0812 0x1c7c6a486c5187e)))) (q (q (q (w 0x14e67e80530e4e 0x67424a83c30999 0x1a4c342868f087e 0xc204bcd490bb6) (w 0x2cfc0bb43359656 0x1c6c38e8089012e 0xe0e67e81790e56 0x9401183eb0e4d)) (q (w 0x4c0bb80b917b2 0x1c7c395871b0706 0x33f40bc83c10616 0x109446788ee8707) (w 0x100c02689eb0962 0xc2c38f83830016 0xe0e1e0849119fa 0x14c1c18111107d))) (q (q (w 0x1bd467e87170616 0x25c092883e80a7 0x21740308972812f 0x23f4396438387de) (w 0xf4a1e1c32f0692 0xab426b83c31632 0xc24185871f0822 0x218445e832c855b)) (q (w 0x15c5ec8312879b 0xc4e1e986e912e6 0x1cb427284d90645 0xc41a483c30792) (w 0x21a4433872e8647 0xf0e541872d19de 0x13941cc8bd90c11 0xc8c1ea83c309ce))))) (q (q (q (q (w 0x30bc642850f0aa2 0xf5c1fa87310496 0x1c7c1e682ad0626 0x35243628c3f0c6a) (w 0xe0c185868d0d52 0xc4e3bf89ea855b 0x1cc468c81ff1999 0xcbc19b83d307ea)) (q (w 0x1cb40e58c0d09fa 0x1c8c38d84d70626 0x30fc31f86350e4a 0xc2189c68d0d52) (w 0x1cd424f82e185c2 0x32145bc83d70996 0x7dc39785490aa2 0x72c1258d1919de))) (q (q (w 0x242c1d143238e3e 0xfd45da83d10422 0x11421e1c3830922 0x5dc64280b90996) (w 0x17c5db812d0aa2 0xcbc4b983a30e3a 0xe0c1e983d111b6 0x2a321c1c17919fa)) (q (w 0x70c1e48d190a8e 0x143c2a885090a0e 0xe0c1eb8c2f190a 0x1cc412583230e5a) (w 0x1c9c20183130786 0x6141848d1f055a 0x30fc31a871f0326 0x176c3428d490d8a)))) (q (q (q (w 0x1c5c18580530e4a 0x12440bc86f519fa 0x14c257872880a7 0x244401842ad8e2e) (w 0x1cc406187ac8627 0x207c1e9804c8187 0xe0e2d180308647 0xf0e2c28a0116e1)) (q (w 0x23421e4c4070929 0xb521f5c76317e2 0x16341c143ef843e 0x31a2201c3ff09ae) (w 0x223401844098da2 0x110e52d852c887f 0x3102222ca5b15a9 0x5ee3e0887102f6))) (q (q (w 0x11ce11a898b02e1 0x4223bc377021d 0x22d4018447b8326 0x106620c8030892f) (w 0xc2143c58b050d 0x1684018449f8b6e 0x138627080308953 0x139a296c8810061)) (q (w 0x166c01844e78b16 0x155e2cb80308a6f 0x1092142c58b0509 0x16bc01844258b16) (w 0x15c62da80308ab3 0xc2208c4110061 0x105c0184415882a 0x109e2c58426882f))))))))) (q (q (q (q (q (q (q (q (w 0xc220fc41f0061 0x16c4018441d883a 0xa0614080308b2f 0xc213fc27f0061) (w 0x162c48d459b9272 0x13962c584e48b43 0x27c22d1c95d0061 0x283401845af8b16)) (q (w 0x16d63c980308b63 0x27ca2dbca090061 0x207c01846258b16 0x193e55080308c7b) (w 0xc2338c58b1745 0x2b4c018467b95fa 0x1bf62c589d68d0f 0xc2383caff0061))) (q (q (w 0x244c0184717962a 0x1c9e58580308e37 0xc2395c58b1695 0x2f4401847359166) (w 0x1e4e5e780308ea3 0xc23cac58b1435 0x284401847af96d6 0x1f4e2c58b4c8f87)) (q (w 0xc22dfc58b0b7d 0x242401847e397d2 0x1fce60380308fe3 0xc23fecc030061) (w 0x30140184807946a 0x20664288030902b 0xc240ecc7f0061 0x26a4018481f990e)))) (q (q (q (w 0x219e61e803090a3 0xc2440cc6f0061 0x162c1c842938526 0x22364b880308723) (w 0xc2452c9b90061 0x16b401848b39a66 0x19ce33980308b5b 0x1a6a45ac58b13b9)) (q (w 0x162c35f469b8b16 0xd562c583548d7f 0xc22efc5df0061 0x13401845c38b86) (w 0x22f66628030809b 0xc2379c6f30061 0x22fc018459d8b3a 0x233e5368030917f))) (q (q (w 0xc2468cb9d0061 0x162c290490596a6 0x16ce2d980308a43 0x2af246ac58b11a9) (w 0x162c42f49098b16 0x23062c588c090bf 0xc2488c93b0061 0x162c21149139546)) (q (w 0x28e05180308847 0xc2442c8850061 0x288c018491b98e2 0x24e65c180309257) (w 0xc22e2c5c50061 0x2e54018493b99ea 0x162e2c587e89283 0xc23f4c8770061))))) (q (q (q (q (w 0x256401847878f0e 0x256665c803090ef 0xc21fdc3fb0061 0x2b6c01843238646) (w 0xc6239803092bb 0xbb41698219062d 0xad415982a70bd2 0x1f0210cc5f70cb2)) (q (w 0x122464142d390e2 0x1214281888a88e7 0x13645e0450383da 0x25c61eb84ce90e3) (w 0x262e34684d91851 0x14ea4c9c7dd0fbe 0x1a3435b820b17d6 0x267623587fe9337))) (q (q (w 0x82e3d5820b0f41 0x16ce2d984e310a1 0x26a63df83470f79 0x1d9c3b488cb1721) (w 0x316c14b8b569373 0xa5e61f85f704ce 0x15d24ddc5111751 0x1e721b0c57706c2)) (q (w 0x275e3df87bd19e2 0x313a029c19100a5 0xadc3d649dd8da6 0x18524f8c73113db) (w 0x21040ac49f384da 0x13242e34a0994b6 0x1c7a508cacb141b 0xd143404a1b8322)))) (q (q (q (w 0x3842418bfd165e 0x2b43404a23806a 0x1ec251acb2f0eda 0x2041eb814d17aa) (w 0xd451a8b9f00ae 0x288e4f58a2300ce 0x33fc06e815d0ed9 0x33fa0aec9eb1446)) (q (w 0x15c5cf415b82b6 0x56c0ab81770102 0x27ac01a815d1056 0x64c37f882702b7) (w 0x5e450d818d0e7a 0x209e088861282bb 0xa8418b82b5193d 0x1f5440487990ea6))) (q (q (w 0x3524625865308d6 0x27ac1d28a1b99a2 0x90c12a8925065a 0x17141e188fb00ce) (w 0x15642ec82170ae2 0x20be118882e9447 0x1fcc2c04a358f5e 0xf8c64a4815902a)) (q (w 0x143c235869519b2 0x11ac62546958b02 0x1f141848bfe946f 0x28dc3a98715189a) (w 0x12bc121825519a2 0x15a415180671402 0x15a448b8815122e 0x241a40ac569146a)))))) (q (q (q (q (q (w 0x15a448b8c9307ae 0xfe61fc85889403 0x149c1fc8cd11401 0x16262578569122e) (w 0x17dc16a82b91981 0x162441787949403 0x6343a94589902a 0x20be1818794902b)) (q (w 0x28d60df82fd0fa5 0xf0e12a85690785 0x17142b888fb1539 0x15a43ca85dd009a) (w 0x2cbc1e18cd09493 0x20521e1c179036e 0x8e402f8a638572 0x15a412a8519042a))) (q (q (w 0x412536c3090016 0x29b466880ad0966 0x532082c17911de 0x27ac49b870507c6) (w 0x19c64a8cd1195a 0x1c1615185891492 0xac53c830902a1 0x14382825519fe)) (q (w 0x23bc2c481050786 0xd45b8410582f2 0x95402c807f010a 0x1f40a640598ad2) (w 0x6dc02c8c95195a 0x23bc08280dd01ae 0x5e42c48a4900ce 0xa8c182407d8546)))) (q (q (q (w 0xc0c531407d80fa 0x63439f407d80fa 0x25c06a8400820b 0x1ce43a487410e96) (w 0x19c04bc8e3031a 0x35667182a3009a 0x256c3be886f16b1 0x41406a84e504da)) (q (w 0x33446328c3f0bee 0x8dc17485890ad2 0x1f417e82310606 0x19c420818a81ab) (w 0x338c15188d3012e 0x41410a823900c6 0x20dc0bc80590612 0x14646328b8119aa))) (q (q (w 0x1f406a8cd104aa 0xfe202cc5690b12 0x15a44f580638a4e 0x101c4f38066812f) (w 0x17742d28b5707fe 0x1c0413684b314c2 0xa8c0c98191055a 0x29a418485690f5e)) (q (w 0x16406a80971686 0x2f9a02cc07d0b12 0x2e944f5407d8376 0x27d206ac059182a) (w 0x33bc408421593fe 0x35441742398f8a 0x13419e83228787 0x253c1eb846500ce))))) (q (q (q (q (w 0x1a4c4f58c931896 0x162402c83c31a92 0x2ebc03343238546 0xfe43f2804d0a1e) (w 0xfe6151825518ca 0xad41598cef0c99 0xfe464b87150492 0x171c32c86350d4e)) (q (w 0x205c40889eb187e 0xa8c19188090f32 0x55402c8589042e 0xc8e2b483c301aa) (w 0xc8c4f58c151249 0x9f2191c56900b2 0x1f9447d85810a1e 0x204438a8bfb00d2))) (q (q (w 0x242c24b84d70572 0xc8c28c825519da 0x3540dd81bf0546 0x15a418183c30962) (w 0x1f143db8c4a81ab 0x1ac449a8c4e84fb 0xad430c85ef0da6 0x1eec3ba83238566)) (q (w 0x1b4435382170ade 0xa945ba43c38b8e 0x16942c881a50646 0x15bc1e182fd0bba) (w 0x1b443538569042e 0xf043d143c38b8e 0x2b7a1fccc0f13b2 0x1f7c2e4c5c91742)))) (q (q (q (w 0x1c3a369c56917c2 0x16e4369856b00d2 0x136466b82fd0bba 0xfe42e085690786) (w 0x9321e1c58909ca 0x19a369c569146a 0xffc46287670dde 0x1bbe3fb896b12ee)) (q (w 0x1bbc5f085c90fb9 0xbf42ee82b70e5a 0xf0c3de880b0e96 0x314445b86d307f2) (w 0x162406a85690546 0xbbc4ad43c389ca 0xc8a2e4cb990e96 0x7dc3fa890b0c8e))) (q (q (w 0xb5415c81190346 0x85c2b782ef1232 0x30fc2fb826d09ca 0x17242e386d10d4e) (w 0x191e2c480d50786 0x8b2369c4d90e99 0x17743ca85a507f2 0x1b4c191422d8ad2)) (q (w 0x8b4115890b0572 0x172432387390e92 0x9b42e386a70da2 0x85c2b784e50786) (w 0x1f2115c58901aa 0x17743ca85a513f2 0x3054587422d8ad2 0xa8c136822d0787))))))) (q (q (q (q (q (q (w 0x171c368822b00b2 0x139c4698ae0845b 0x1f603e851d046e 0x93211bc1190ffd) (w 0x8ac03e8a35045a 0x3542c485690546 0xae411b875280fb 0xf5c02c8c928457)) (q (w 0x14ca116c5690b0a 0xb2c66c8b690d2a 0x303c12a80591446 0xedc29885c500ce) (w 0x12d403e88d30f5e 0x8c42c485dd0882 0xa8c06a8569045a 0x162403e87af0456))) (q (q (w 0x15a4116823101aa 0x230c1218c408457 0xbf42ee8441096a 0x1642c48569091e) (w 0x19a115c22b01aa 0x8c62e2822d9436 0x15a411583c30f5d 0x29ea115c07d00b2)) (q (w 0x16411585a50786 0xd4c026822c80b3 0xa8c12183a5042e 0x12d41db858504aa) (w 0x162446985dd0882 0x16417487af01aa 0xa8c118807d0ad2 0x95412183a5042e)))) (q (q (q (w 0x110425a83b70b0a 0x1ebc06a85890bba 0x1f42b4805905d2 0x21342008a9480b3) (w 0x1d543ae876512a2 0x327451984650ec6 0xcb42578cfd0906 0x61441b84b10966)) (q (w 0x21c5c98b7c80fb 0x33f45c3803500fa 0x614196817914d2 0x1f641b84b10966) (w 0x35600280ed164d 0x116a115c30b02b9 0x8b6040897306ea 0xaaa118c1910559))) (q (q (w 0x6343a542378392 0x170c04f87fc86eb 0x28221e1c7170626 0x100620c83f992ca) (w 0x1eb437f8c910105 0x133a041c3e107c6 0x12c0ae80830cea 0x1a04197836b0f42)) (q (w 0x10043a8863d0d0e 0x2594196837b0fe6 0x1c6c20c85a30b36 0x20e1e183130502) (w 0x12ac34e871317a5 0x1d643a884650976 0x5740a481450e4e 0x20c08883c30832))))) (q (q (q (q (w 0x12040ae86488107 0x17320a2c9170906 0x4c439e83e39092 0x2e4669440188ca) (w 0x444200875902de 0x12ec34e88650832 0xfe43ce846502ba 0x311434581450832)) (q (w 0xf5c25e8758828b 0x4443408b110286 0x271c271893106f2 0x1d44041841902ba) (w 0xfe60a288770172 0x182c3498889199d 0x1e743ac873d0b3e 0x1a044e081431256))) (q (q (w 0x2e43a8815d013a 0x1e5c33e87a110ee 0x5141fc808309c2 0xfe442d409d8832) (w 0x20c0d780e90eb2 0x21dc04e859b0736 0x245a04ec1450ea2 0x18f404184e30686)) (q (w 0xcb2041c09d028a 0x28642ad84a7042a 0x28cc448409d89c2 0x173a0a2c9170ab2) (w 0x21cc25f42158b9a 0x11940ae8c4a8737 0x100636885c687f3 0x1132240c2ed18d1)))) (q (q (q (w 0xac086444d9156 0xb4c2cc8d34897f 0x14ce3e0874f0f5a 0x176a2c4c8b718a1) (w 0x274c533459998be 0x92c434459f97b6 0x170e079869a8b47 0x17261f482530aed)) (q (w 0x1dbc2358a0d089d 0x10dc2e7860b8ec2 0xffc05c8b010842 0x7c631463d8142) (w 0x25d2323c0a101ee 0xe5c2e383d50992 0x1d841ff80b90c7a 0x318a06fc64701be))) (q (q (w 0x115c21b80e70b9e 0x218c0e7463d81be 0x206402341cf9562 0x22fc21c876e8c8f) (w 0x213c32388bb06de 0xe5c19684251286 0x1dac0738cfd071e 0x2754331863d039e)) (q (w 0x37c22c80a108ae 0x37e06f845907aa 0x25a4306c1230c19 0xe5c18387090e02) (w 0xffc032837b0022 0x217c4b787e88c7b 0xf54534863c8c8f 0x28406f845713aa)))))) (q (q (q (q (q (w 0x183441c463d8172 0x235432380b68c1b 0xf4c4308411055e 0x18f422b89d50142) (w 0x13e1ea804f072e 0x18343c2840f1285 0x1c740bf83070eee 0xf541bd863d009e)) (q (w 0x2e422b89d501ce 0x13e06f80a107fe 0xb42e384c91849 0x2e407b801f060e) (w 0x3de02780a107fe 0x188c21b852f0ba1 0x113c43083f507e6 0x194264801107a6))) (q (q (w 0x6dc0da83ff0b8e 0x38c40784a30372 0x37c05080b901ee 0xca40a040df809e) (w 0x3de21084270656 0x139c4b784150659 0x143448188ed10ba 0x37c28681af01ee)) (q (w 0x37e572804f0142 0x21ec050804f16b5 0xc1c016404f81be 0xcbc05c83ff0b32) (w 0x173a027c04f08b2 0x12741ea40df8b42 0x13c05080fb004a 0x2e440c860a81ef)))) (q (q (q (w 0x11ac581844e8283 0x176c347849482ff 0x941ea81b586f6 0x2841ff804f01f6) (w 0x6dc0bf87fe836f 0xf5c0a080b91032 0x3dc580842711da 0x13c05080fb00ce)) (q (w 0x11644a140f787fe 0x4207dc0f70822 0xf541cc866300ca 0x3dc22c80a101ca) (w 0x26345fc414181f6 0x5fe1ed818317ea 0x9740fa8b5d0011 0x6de170817f100e))) (q (q (w 0x9740fa8a4b0bb9 0x6dc0bf85570a82 0x7407d80b9117e 0xdbc47d83d50046) (w 0x104422c885d065a 0x13c0a080f50dd2 0x7607b84570142 0x7407dc4350b5d)) (q (w 0x7607b845708b2 0x720a0c68f0935 0x7607b84591206 0x5fe24e884701ed) (w 0x16aa0dbc4591219 0xaaa0fac4e30e6a 0x2e40fa82610396 0x1d643b38c3f0c7e))))) (q (q (q (q (w 0x1dba0fac04f003a 0x33c44dd850f0ba2 0x1dac0fa88c10396 0x1a9c3b484570142) (w 0x13c3ac87670b8e 0x7d600e80f702fe 0x73c47d86e90cc5 0x2840fa80fb0822)) (q (w 0x5fc07b845908ae 0xffc0da8830839f 0x3dc0e7817f0ec6 0x116422b80fa836b) (w 0x2b0a07dc0f702fe 0x19403887030156 0x18fc165803b12c6 0x251201dcc3f0c26))) (q (q (w 0x21d402b819b197a 0x14dc17340ab90c2 0xec41880d500a2 0x10441e983b705fe) (w 0xee20880ab026e 0x12d41c783b70795 0x6d40bf80b90076 0x3dc22c80fb0822)) (q (w 0x284027800501ea 0x176c2fa89688077 0xec1e9841110c2 0x3ec0da817f0172) (w 0x29a201dc0f708b2 0x3dc07d841110c2 0x32f4196403b8076 0x12e43a838f0096)))) (q (q (q (w 0x3dc22c803b07a5 0x12e430804a8077 0xec0bf801d036d 0xee185801d81ee) (w 0x1132027c49d16b5 0xf7c476844f07ae 0xffc05c806701f2 0x2f62028c03b0142)) (q (w 0x3bc01d80a1053e 0x235446740ab803a 0xec27181590142 0x1fa455b815881ab) (w 0x22ec46484e70aae 0x115c077803b01aa 0x2ac1cb8399003a 0x128c06f88188157))) (q (q (w 0x28407c802500a2 0x13a028c03b0156 0x28400e805101c2 0x740ba8430809f) (w 0xffc05c859880a3 0x2ae22c8067065e 0x13e02783d50076 0x1ddc2e3826d11ed)) (q (w 0x5740e580b90612 0x74050803b009e 0x16d4430847a81ab 0x2840d7887d009e) (w 0x2ac1e940d581aa 0x1662055c0d50076 0x23240338b27065e 0xffc05c80ab0cd2)))))))) (q (q (q (q (q (q (q (w 0x2ae05081af0076 0xab42ed86850971 0x2ac07780dd00ce 0x13c0ae801d07fe) (w 0x8c402740ab8076 0x3840508b5a809f 0x14200ec01d009e 0x76055801d072e)) (q (w 0x1094026404f88b6 0x17602e8d1480a3 0x24ea055ca57075d 0x115445740d58956) (w 0x1f24067897a81bf 0xc6c100857c81eb 0x3e63d980f7863e 0x3ee4e3801d0bfd))) (q (q (w 0x1dc0bac3090eb9 0x1c0a0bfc7c701f2 0x1d742c083f500ca 0x6de52d80fa836b) (w 0x1f5c2a8851d0369 0x14d40bf8c510d6a 0x6d615c87d482ff 0x21020bfc30902fe)) (q (w 0x73e07d834910ba 0x24520bfc17f01f1 0x1f1a0fac31d063e 0xc6c681425d80ee) (w 0x10040fa429f863a 0xdbe067859883eb 0x2ab21c7c31d0632 0x1f241a480fb1552)))) (q (q (q (w 0x9740bf87cf071e 0xebe5c28a7e871f 0x2eda0bac38f02e9 0x1f3c0ba84e100b2) (w 0x5fc3e7855b02fe 0xc243d9417583ea 0x5d61c7875d02ea 0x5fe49e80b90979)) (q (w 0x13f20fac1f50f65 0xc7c1c7c1cb096e 0xe3c3e643db8632 0x5d618f831902ea) (w 0xe3e18f831911f9 0x3ec24282b70e45 0x1f1c07a838f0f9a 0x171c03b84c90d4e))) (q (q (w 0x6d60da83090eba 0xca21efc21b15d1 0xf6c3e643f383aa 0xc645cb868c87b7) (w 0xc6e0ba87d10636 0x2eb20fac1b503e9 0x22043e6440189c2 0xa8c2e386a7071e)) (q (w 0x6d407c87cf03ea 0xc7418c8a1c871f 0x138452388c8882b 0x1f5420a87c907b6) (w 0x7d450687cf071e 0x6d40ba82a301f2 0x296a0bac31b0f8e 0xe3e07d834910ba))))) (q (q (q (q (w 0x138407d867b1639 0x28343e780f507b6 0x5d43ae80f903ea 0xa8c0da831b0f8e) (w 0x5d62c4829e81eb 0x1e7c07b83070f65 0x268207bc7cf01ea 0x1e7a0dac31d0632)) (q (w 0x1d020fac0f5060e 0x1ecc1258923095e 0x5fa14fc7d103ea 0xc2c4a3875d07ae) (w 0x290c2cd8cd10222 0x1e7c558814f072e 0x53e20c829f01ea 0x53c3e380770eb9))) (q (q (w 0x53c07888b2829f 0x1d02078c0f50f3e 0x4d423287b307c6 0x1e7c32785df028e) (w 0x52a0a7c29f01ea 0x1ff41838bd3095a 0x3d43cf865101e6 0xc2c0a780f10832)) (q (w 0x1e7a078c0f50f3e 0x6d2079c0f50616 0x3c607887c908d6 0x1f3c3e3893914fd) (w 0x3cc3ae80f900ee 0x3d43cf8307053e 0x1d72078c0f10faa 0x3d43cf830b02ea)))) (q (q (q (w 0x1f2c0fa87b301f3 0x23d462840f181e2 0x52e078831d063e 0x3c448185050561) (w 0x52c13080f50f3e 0x24c2078c0f90f96 0x3c405c803b104e 0x1e7c079875d030a)) (q (w 0x2eb407c87cb01ea 0x9743d980f90f96 0x3dc0fa80f30eba 0x3c620b89128077) (w 0x2a22079c4550d99 0x2ec05e40f5867e 0x294450840bd8076 0x2e1c2c240f796ae))) (q (q (w 0x265c1a2896681f3 0x53e6798be28297 0xcb20baca5b0ba5 0x104c057417f8b62) (w 0x6d61fa86e8815f 0xcbc1a486c900cd 0x3ae075841a83eb 0x88c12582470af5)) (q (w 0x21dc4c089408447 0x25044fe425d89c2 0x1064028429f865a 0xd3c3838a7d08c6) (w 0x132028c007145a 0xa7c2b085b7071a 0x97627085b104ba 0x35243298c0b16fd)))))) (q (q (q (q (q (w 0xc6644b8ace853f 0xc7666c831b8bb6 0xec03a806f0bc1 0xc7618e8b7e863f) (w 0xf6e03380b90c11 0x1cca1f1c1971599 0x5ba209c03b11fe 0x276a20ac03b179a)) (q (w 0x11a401e811d0032 0x101c50886130b32 0x83c48544178076 0x106e1d2832c841f) (w 0x13425a83b700b5 0x10de43089b0884f 0xca2226c3091931 0x8e0288023069e))) (q (q (w 0x2272028c3090ed5 0xb4c3e0817b0476 0x4fc0a3811102f7 0x33c3094329826a) (w 0x2a6a24dc7ef08b3 0x19642fb831703c6 0x1cc415e881a8947 0x1ff406d809f087e)) (q (w 0x167215ec41f0652 0x204c67b857d09ae 0xc7c45644ad9262 0x119c25687e107b2) (w 0x2246498c4b06be 0x12941bd88050f22 0xca43d682bd0fde 0x5da15ec03b083e)))) (q (q (q (w 0x1c2ac84a910fa 0x5e4194841f0016 0x1bac15e8bc5057a 0x210c62542bd8f5a) (w 0x9fc19485df087e 0xaf469d841f057a 0xaf4498844c857b 0x2ee21afc329083e)) (q (w 0x12a422084e305e2 0x107c1c1835f0742 0x1c00582bd0a5a 0xaf615e83090652) (w 0x1a0a028c18500a1 0x33dc237435f80c2 0xe0e4988813101a 0x133a1d0c3290861))) (q (q (w 0x113644b8bc510da 0x114448b8a5d1085 0x1eb43b580cf0d0a 0xaf41ca84e70fde) (w 0x12b4197844c895b 0x10c21d0c3090742 0x5ca24ec329093a 0xcb41788a271266)) (q (w 0x33dc3468631094e 0xc1c15e84e712ca 0xe0a0b9c3291262 0xc1c0b982bd0652) (w 0x5ce19484a506f6 0xbc601d852b10fd 0xb4a0b9c49d02e5 0x1eb4136886f095e))))) (q (q (q (q (w 0x24c440982bd02e6 0x5ce3e08329093a 0x11321c1c0db17a5 0x17e41a3832f0612) (w 0xc1c40983a1101a 0x127449885db02e6 0x27c21d0c2bd0652 0x17e41a3832f08ba)) (q (w 0x1c18388c9101a 0x24c440982bd09ce 0x1274194817312ca 0x1dac63a81738742) (w 0xe8626c8812857b 0x113667c88a30ef1 0x133a22ec17902ed 0x11740bb819916be))) (q (q (w 0x35c6a4869302e6 0xaf20b9c329057a 0x5cc4f882bd8616 0xca60c68c5882e7) (w 0xca424ec19902ed 0xc2406b874f05a6 0x2dfa194c0d71916 0x2943f7845f090a)) (q (w 0x129606b83290616 0x206c05184070a65 0x4440b987fb0572 0x1eb40968007027a) (w 0x28e1858329094a 0x28c398830b13d9 0x4b615b87308147 0x2f0209ec2bf0825)))) (q (q (q (w 0x31020b9c38113c2 0xc1c3e0889d0476 0xca6051876b030a 0x28c3b5891118e9) (w 0x1cd428087e28827 0x9fc252c2b1114a 0x254424544ad81b2 0x4240cd8bb88917)) (q (w 0x104c03b87e10916 0x28c3b584b1008e 0x12b400380ad01b2 0x104c18382d28827) (w 0xb1c40d42d38652 0x10fc05084a48653 0x9fc16987310652 0x1eb40c2849a8143))) (q (q (w 0xb4e051876b0142 0x117a194c0a116fd 0xadc398848501b6 0x1eb4169841d0652) (w 0x107405440a18142 0xb4e01d88e68153 0x17aa194c03b0bcd 0xec2f644138076)) (q (w 0x129601d865e8917 0x1992256c03b1159 0xec19244b58076 0x12e601d85e0864b) (w 0xf1a25ec03b0bc9 0xec57843c78076 0x6e01d801a899f 0x2c1a280c03b168d))))))) (q (q (q (q (q (w 0xec32545058076 0x14be01d8c428a57 0x30d210fc03b043d 0xec0be45338076) (w 0x9de01d827682fb 0x4a229bc03b19d1 0xec10241298076 0x7f601d81fc840b)) (q (w 0x1ca2a0c03b0dcd 0xec34440738076 0xa8601d82a08aaf 0x2f1a07fc03b01fd) (w 0xec139457b8076 0x79601d81e484e7 0x96a1f7c03b07dd 0x20645bf403b8076))) (q (q (w 0x14602887eb060e 0x20da12dc16917c9 0x140a5458182d2 0x161613886148297) (w 0x162600a80c70915 0xaaa1cbc3971945 0x12dc5d4459b84de 0x1b1427985748b43)) (q (w 0x5ea279cd4910fe 0x10c16b417b925e 0xa9c30945d185aa 0xcfc46645df98a6) (w 0x179627087f08bc3 0x1d6a2f3c0d707c5 0x2f2426045eb830a 0x17dc18882d48bdb)))) (q (q (q (w 0x262a2ffc26d187e 0x5ac55541e583ca 0x182e249859882d7 0x832306cb390f59) (w 0x30bc26884650a1e 0x2612106cd49132a 0xc5c3f3829106c6 0x3fa311c6530d26)) (q (w 0x312c6498c410c0e 0x95c661463d94aa 0x15dc11286228c8f 0x12f430045778af2) (w 0x1a3c1ee8ae68c03 0x2cc19643dd8bb6 0x192e23e87868c93 0x22740fc81ff043d))) (q (q (w 0x87e61f85f705ae 0x199a16bc52b0365 0xbc2124651897a 0x11844848462884b) (w 0x121415c8cac8cbf 0x842128665932e 0xc2c0ae80070cbe 0x3bc0bb8cd10262)) (q (w 0x32fc141442582f2 0x1996332815c8ceb 0x8433280f30219 0x3ce1a2895902f2) (w 0x1aca332c1930e19 0x10940798461090a 0x5dc1858cd10262 0x12fc0bc80ef0c3e))))) (w 0x2042079c17901de 0x202410f44258572 0x1a1e15c8311056a 0x344c15d049a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,126456119214201),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,2332739578539236703331272804810784),(14,14161666199),(15,136903090692231),(17,1058472920454586482),(19,113811735502881),(22,14362820694),(23,7859263322892843270280),(24,75264524642104469267742834),(27,1085497268071800977),(29,2028461336663004930983957629059078),(35,1117024664419754118),(36,1040418382992457758),(37,64080706283422559432220811),(38,119861197521010),(39,972895730905170071),(40,131953945624688),(41,10201292833),(44,16174653495),(45,936862535705043083),(46,923331392636665995),(49,9187564045973415370897),(51,14362787926),(57,247611886318976968973818789919),(62,16174530593),(65,986406528108871734),(69,1085482420772519966),(75,1121528809977520273),(76,702641815480746017),(78,1085496718316494962),(80,1080944732324888602),(81,131952066846832),(83,950361788171845811),(84,64986330538815023928729714),(85,1085496717980836020),(87,64987621918987124745617555),(90,465519862336850895076083253388),(91,1117019163707261062),(94,15089589791725851959306),(97,8855256894083166822423),(105,14698135585),(106,136903896252530),(111,1035947225468428422),(117,8523382168583600005267),(118,1040449725651321031),(120,1121520566324584562),(121,7969961801183854125089),(122,8671010162719537586375),(123,75259875432023019672190998),(124,1085497266796888209),(125,127008090284239),(126,269902968788146322503121567778),(127,47189622311702688609602414458645487642),(129,655389),(130,102265050841121),(133,508963938403745824),(139,409868250168680467),(144,12765628834200420605963),(148,143611321533501596293037899782),(150,131951596798007),(158,3689704623304010367001),(160,1932094273424539674),(162,1121528814138777714),(165,65289927286995357590036615),(166,8120885328),(167,8486430115495794229287),(169,9150670557278186832060),(171,6715331001493094449206),(172,16644489368),(173,55012028466727877189181494),(174,12214255649),(175,136904768585927),(176,65289927304997659861041304),(177,65289927079803932852248712),(178,131955959644316),(181,517963990765412383),(183,1288047087694594070),(184,9187564043223227007144),(185,901329760518984575620118863948),(186,136904768676044),(189,1080966175754780784),(190,4243201546945994940445),(191,1017931726977564786),(192,5838725145),(193,86871620321313),(195,8892168412026620747834),(196,136905036882101),(197,8486484177386846404808),(199,972895730502393991),(206,1540279456911474758),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,111234457600773039487164461),(217,14905419600110310195234),(218,1085485721588998279),(219,1121523315238363340),(220,99515601338502),(224,194621209362531),(231,127008023109785),(232,968389382498607239),(236,100066833784966),(237,132505379922118),(239,72542080031429107800686726),(240,7302553858654636807934968194465862),(242,284758551601791832739608313890),(244,9187564045975429071030),(246,9187559539076192723097),(250,69823103931107737904537631),(254,145657469609199642671983077534381105168402),(258,277331515976455218006417620998),(259,10994736881380184383498),(261,70729761325728686972256298),(262,47756739199269914879983646),(263,1085496717980688523),(264,102266125508746),(265,8634013069236539310216),(266,136905574195376),(268,8783244030076981202545581972733975),(270,1639370192847331371),(271,30225359365397191783038982),(272,9150404803113427607606),(273,490934144315301922),(275,128452353101016640017219596),(277,10670751777),(278,532377693172994132397702389900),(280,1245217),(281,8855374001421468041352),(282,1121528813870252205),(283,1396146124410241031),(284,747790745615525802462866235440),(294,136351925583930),(301,981886983817388059),(302,1058472920454709362),(303,128107534688406),(308,9150670554527931367533),(313,143617366974359995321851920390),(314,11289920813158069854226),(315,34456525915544701768908806),(316,614091105900292572028767182986),(318,1117010367814778912),(319,100617327632498),(320,102816350888050),(321,837769598330101906),(322,819754100241612915),(323,837768498751094899),(329,1058472919582482546),(330,222109200908327),(331,517972786523103285),(335,1117024661197520928),(336,1837523629521952844),(342,10200817688),(350,1080984319374286960),(361,32342455257716895141478406),(363,30225064149929771279835154),(368,1121525514999611506),(370,136904701575369),(376,30225064140921472513466386),(377,127006882013353),(378,1117025214175772877),(386,136351656951841),(393,1017933926738837618),(396,235852828106784),(397,7583948832),(398,1117024662809133088),(399,213860313481234),(401,503677388429974213412066381604505008832546),(402,1769969634775760968),(404,1787947744971800582),(408,1639371844329496620),(410,136902956515442),(412,12027664488512367419398),(413,12027736552154121953286),(418,118210990121095),(419,517972787932479526),(425,9150670554527864299720),(426,8670956116773820227699),(431,61964384938171274156474513),(432,7464223873909382567507512227364898),(435,14564327631),(439,391858252256043039),(440,53198934889711963091337350),(441,136905573974168),(442,126454307012641),(443,136355549880457),(444,1058466322848080019),(449,968389382297034899),(451,12175256455500821782538),(452,12175328513094859710474),(455,136904701567183),(456,74962256293718162583183475),(459,14698537099),(461,103370832354893808502767703),(462,1053962173599563979),(464,8855491060922825105507),(467,50032946708506),(470,70730204169238078947467402),(471,132506923524303),(473,129207784546474),(474,923349534779777160),(476,129206643695786),(479,75264635322574959376261330),(481,8338914727845095194738),(483,1012735900393213761052850970642),(484,1558308699096408138),(486,968390482010407057),(487,465522895143708307142464802077541291606022),(493,1040445325590577175),(494,284756435538800085374112882714),(495,2150183024433192946639856491315210),(497,716158662482223249),(501,856725237389638850569405161502),(502,1035945575932018763),(503,52174227224088951577941800193437548550),(505,8671010155020405497970),(507,136904701452441),(508,14564114486),(509,8080642293117458972786),(510,1080983221473689744),(512,8671010166567828144242),(513,97863179329587),(514,12765556775507206553623),(516,573055446647536724749984978595671617896482),(520,118211795902578),(521,1823976541990764550),(522,122414291183437625738649622),(523,2332729671694228797331117286088726),(524,120410953375858),(525,14228717645),(526,118211661160562),(527,120410684416114),(529,8080637785666051260531),(530,136354877718583),(531,65894390223797877770117234),(533,136353267761183),(534,113261912719438),(536,120410416431258),(539,1058462474557333643),(540,66528037437472),(542,9187564043225508741272),(543,136903291977842),(545,136903627735209),(546,136903627735221),(550,265739867886166038),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(556,391843406298734618),(558,87421510402081),(566,74961407666921881160179847),(567,517972787932512298),(569,9187383856355165241489),(571,74962256302719860588355732),(572,69521130730605173787492486),(573,657604719695413281),(576,4125801216374089959042716460785138797541392418),(579,9187437903399454187670),(581,1841990940500246534),(583,136351924568119),(586,190221619183690),(587,1062978720179241074),(588,190221619118106),(589,72543444887774695153459226),(590,716157013416132753),(591,16443154546),(593,8782565638935489725668479102959648),(594,1824012830304206920),(596,134154512908402),(598,1747451636638908488),(602,1837523629186318408),(603,359),(604,1751918947952836614),(605,23623041056),(606,1769933346462318598),(607,7969714099905612619911),(608,1058470170803470504),(609,1585333594590093344),(610,4243233078744013463607),(611,12618090908207934595091),(612,3449175),(614,23623041104),(615,14942272545964605792262),(616,15200662114419358433312),(617,48382538547232),(618,1010270902122921203043815292947),(621,194620672491619),(622,194621209395299),(623,10551929453568162258970),(624,129208120270962),(625,15705358563),(626,15436898419),(627,15705333875),(633,4169450606049607680042),(640,31133529438102815655477258),(641,1121528263040491673),(642,50180385232885341968700090921890496518),(652,132506923270320),(653,891425031574052344718489354278),(656,1085492317383893107),(660,103367400792108542871592982),(661,222653386579986),(662,842271545871089778),(663,14351814606019314769930),(664,9150670557827942711496),(665,14351832620417824284678),(667,14942272559708702466054),(672,16616546745664767841152858179516841990),(673,136350045495326),(678,13825720464),(679,1044962122311057585),(683,297135835857889432578000748568),(684,16712114290),(686,136351925338170),(687,616566986015657720641381187614),(690,1058458625931321514),(693,1121528812594897041),(694,1121528264315601077),(696,16443416690),(699,560846487607681651635434110030870636412960),(701,3689619063158836879386),(702,58830449360938),(704,10469253151),(705,7583793184),(706,517972784979329043),(708,15089828484155772690442),(709,1666451723256750181),(713,846816880043695580120248672326),(715,136905641074802),(716,47834259308566),(717,11437499269896189689875),(718,136904365981810),(719,9187564043226314358990),(720,517972787999858726),(721,1360149216785522730),(724,549957784193497929607120731413282958934050),(725,136351656951838),(726,1017933924591100018),(727,8043753311868605218931),(728,124259244089458),(729,9187564044872695849074),(730,124259109585010),(731,1062978720179503218),(735,74962256307208068395270259),(737,8043748803868984664179),(738,1085494518420791410),(739,420),(740,202317723697169),(742,16175014064),(744,1414163272303001611),(747,1117010917302984855),(749,428),(751,2213875031461878554650),(752,72846304000435344203391158),(753,1035945575932575878),(754,71032915243979706371031154),(755,716158662683549841),(756,14315123789751604543522),(757,102265185058849),(758,1058456975187476648),(759,15089887040847405711394),(760,3449143),(761,3481969),(762,3514655),(763,3547451),(764,1080990366620844071),(765,3186959),(767,517946396431958049),(768,212942008510136900825406062598),(769,986406526230118547),(771,3514653),(772,127008023109782),(773,3357699275819103510550),(774,8855274924974552252467),(775,391851652568793113),(776,136905573982361),(777,17594266632214),(778,58827831918618),(779,14647165183078376472610),(780,14794739135668052885538),(781,3187043),(782,50180425894264476946820392258879422498),(783,118211392749703),(784,11031603344631304355874),(785,68457675951881792599749365216173113376),(786,8523377665534265466995),(789,3318087),(790,72846488553444473883279498),(792,3481903),(794,3547439),(795,282280554095039643588122443794),(796,1666430276136091730),(798,30225359252794556111101978),(799,3547447),(801,3383611),(802,3416379),(803,1085494517749325969),(804,918844285683703957),(805,136903627808882),(806,247606446115881701997610811420),(807,972895729294139506),(808,1472695771055865862),(810,936862529195171882),(812,3547457),(813,3318091),(814,2028466291749516060052333485178886),(815,8043748798918967836787),(816,80273610948709),(817,711649014735487006),(818,126453501706273),(820,1035908187906162790),(821,1058470170803519626),(822,3187019),(824,9187519000082476769395),(825,118211795632242),(826,3772978850558844670281758849253512),(827,3481935),(828,3514703),(829,124259378307186),(830,8597218685024632193230),(831,8855419042361449373723),(832,819735405792378934),(833,56825306493165181198278796),(834,3514711),(835,9149850803176737030150),(836,9150422830148401446918),(838,424),(839,3514715),(840,1080944184179867760),(844,62129655373856),(847,1116972981198831736),(850,7969961830324536705174),(851,3449191),(852,3481959),(858,3416427),(859,3481963),(860,117276946786431952537042978),(863,569518312461471699435135221875),(865,1053922586415644778),(867,544997684231667760),(869,3246987262537337356310),(871,3416435),(872,3449203),(876,1058472916629209118),(878,193519952723999),(879,29922832695026112912244742),(880,15436406921),(881,98968060395688),(882,32438948806682),(885,136355548889143),(886,5906235424),(888,842260002139848737),(889,9187496482084272898162),(890,10201727009),(891,1116994972370542650),(894,9187460451637516640371),(899,1058472920589443186),(910,684627416971264024),(917,136355884990579),(922,136904365719666),(925,977399330801057999),(930,1117025214175510701),(931,63779392733266),(939,1085494517682217105),(950,65289410557456870878118033),(953,136905573966035),(955,837749804301860922),(956,1414162721943052317),(958,1085496717980704954),(959,127007486189713),(960,517946396431958042),(962,981864992377716826),(965,86441553801710807428620317),(967,65289705903524282327285908),(969,1099002568590942322),(970,1117025211356913779),(973,716158662482206859),(977,1121528814138654798),(983,136905036890226),(993,124256962101362),(1001,1117022462577901683),(1009,16712007794),(1013,1777696),(1014,132506923434153),(1017,986406529921523826),(1027,124257364779122),(1031,824242854582894678),(1034,136349911810081),(1036,16711876722),(1038,16711393394),(1039,1058472918307479666),(1040,1639370194860736556),(1041,1504246261309063238),(1042,136350046027809),(1044,196819561537571),(1045,1777873),(1046,130306356666570),(1048,127008023109834),(1049,7584153680),(1050,1035930179346415677),(1051,10604478497),(1053,86447346669393529881427990),(1054,129206509478033),(1055,6107578394),(1056,119311441690777),(1057,1117024663345430617),(1058,1121523315305447581),(1061,1040449725651345608),(1062,113260301500449),(1063,1080950781651853342),(1064,1121520564311597170),(1065,539769061058762446553242501160),(1066,7453326872378002735243),(1067,1058470170803527819),(1068,119311441748175),(1070,13893214406),(1072,116562259992721),(1074,3547423),(1075,8338910223695174844530),(1076,1360143716006101034),(1077,269902968788123804504984715298),(1079,58827899101234),(1080,109412029908202684592807978),(1081,13960339527),(1084,1049465171377447046),(1087,3221569574),(1088,1121525515335155826),(1089,8043712770668483002454),(1090,1121495274805854322),(1091,16375980203),(1092,132506923630800),(1093,136904768675993),(1094,1099007517198532722),(1095,132506923581642),(1097,16107610289),(1098,1085496718316085297),(1099,3514721),(1100,409875398806208543),(1101,136351656935452),(1102,32989308600346),(1103,56826413324833400894414988),(1104,136355146809450),(1107,126454441230369),(1108,1117010367546597430),(1111,1035947225669755014),(1112,5792966772361025167496),(1114,9150670557277918281843),(1115,3416411),(1116,515045625596097268704669745178),(1117,127008023118031),(1118,1121525511442636914),(1123,131955220398129),(1125,8633787858466026315806),(1128,136902889119858),(1129,14631379100),(1130,1121516168143847539),(1131,508963937866612768),(1132,129206173802669),(1133,127007553347719),(1134,6494024117452704669832),(1135,7933032288087505436807),(1136,1035947773277192231),(1137,119857237147681),(1138,792720405232156705),(1140,1121528809910419486),(1141,136355146186807),(1143,16644243511),(1144,1116994970223206443),(1145,837768498012176429),(1148,1657439569421631536),(1149,132505379938511),(1150,1612345298024710199),(1152,129207784136843),(1154,1058473471284396146),(1155,1121528814205796553),(1156,981904029939548275),(1157,132506923581610),(1159,8486470663288824971398),(1163,1794248),(1165,8080511648040630501465),(1166,132505044328646),(1167,12987624852554333224992),(1168,136905573957836),(1169,3959816221),(1170,1085497268072218825),(1171,1630433370859987042),(1172,12617969311018801094687),(1174,7600896314770914394139),(1176,1058466323049865370),(1179,132505044328583),(1181,136903560626290),(1183,1085485721589465289),(1184,1058472920589369458),(1187,114363102093451),(1188,16711876713),(1189,136903694622889),(1190,1058466323049431179),(1191,193522167373856),(1192,14564319433),(1193,711649014735487009),(1194,977398780709625990),(1195,1085453832127914124),(1196,968391028141899890),(1197,517946946456313882),(1198,129754990026866),(1199,1058466322915647686),(1200,118211594494102),(1201,100065222246431),(1202,120410617782426),(1205,58829979664463),(1206,2028466290842674116885172300431366),(1208,23624032288),(1212,1585333595127021600),(1214,1040449725517127830),(1215,13960339531),(1216,129207784661197),(1217,129207784562893),(1219,1080977170870444062),(1220,126455716831366),(1221,517973337956999210),(1222,409860003831472150),(1223,972895731106373811),(1224,1121528812796502220),(1225,70730646877534465519370282),(1226,62128313196576),(1228,118211393020039),(1229,69521277926230652866912298),(1230,1117012560395837527),(1231,202317723697231),(1233,13208413754460270772294),(1234,136904701575337),(1235,1121523315976364201),(1236,70730646787462470421659686),(1237,8560329705974331482318),(1238,1040455772629557383),(1239,1121528813870317781),(1240,129206576603275),(1241,1085497268072161425),(1242,129206576603341),(1243,11585037213481465954335),(1244,896339319089276680710371368990),(1245,108203325485551235583762470),(1246,132506923425997),(1247,136905573965977),(1249,8043708259925788049435),(1250,12322934004626561294410),(1252,1121528814205984976),(1253,972895730904850567),(1254,226506979254304),(1255,299615947582513081169580752914),(1256,75264229273503114548084790),(1258,972895730905047175),(1259,886435798775119776134854410298),(1262,120906233092572646318964786),(1263,1085496717980942542),(1265,193519348719648),(1266,8855486620552029077654),(1267,972895731106177177),(1268,14228717725),(1269,1638557),(1271,1085494517279621265),(1273,517972784979566618),(1275,1085494518957662409),(1277,972895730301067417),(1279,132506990485703),(1280,1072131036055869354087543136306),(1281,968386083359547545),(1282,968361891486449817),(1283,166029477363753),(1285,8892371075658583056529),(1287,968384434092302489),(1289,136903694844104),(1290,14905514202091300945954),(1291,168229171781655),(1295,6125540270295956658547411164413986),(1296,8707921659766699933834),(1298,941340293319524488),(1299,127008761258150),(1300,8707921672962785788107),(1301,136903761567897),(1303,14026743895),(1304,1085496717242679497),(1307,8120885280),(1308,63475173277808086433841299),(1309,12281397278),(1310,14228791496),(1311,118761684885527),(1312,1666466566462398514),(1313,14698479773),(1314,16712007797),(1317,124807254859944),(1318,13651113095329265180691),(1319,1044962122311057576),(1321,1085496718383489169),(1324,1121528814004502732),(1325,136903762043084),(1326,1121523315976560841),(1327,8560329705974532849870),(1328,136903761952921),(1330,136905372786904),(1332,10604380193),(1333,16712007861),(1335,62128313040928),(1336,136905372663977),(1337,7969754636150751019153),(1338,1062978719843696715),(1339,136903896277207),(1344,1058466323519627465),(1346,114363102445643),(1347,1085496717980688557),(1349,16711876821),(1351,1121528812863611038),(1353,1085496712611577990),(1355,1058466323519627468),(1356,136354139668508),(1359,14564286664),(1362,202317723697256),(1363,1058460275534569670),(1365,63228026216474),(1366,132506923507916),(1367,136354006221005),(1369,851282596369686674),(1370,132505044304017),(1372,1504317179809054790),(1376,968390482009923719),(1378,136905574113449),(1379,2040021),(1382,720663362091008147),(1383,193521630437408),(1384,12765664862997775466522),(1386,16711876789),(1387,8670987641972487307402),(1388,136905574121681),(1390,1085462078800461854),(1391,132506722181320),(1392,1085496718383448252),(1393,9150638968851158327395),(1397,132505044336785),(1399,1747451634491203618),(1401,132504909906065),(1402,1819509228529131554),(1403,819754099772031030),(1404,128656685744159),(1405,119310904795334),(1408,981904030141407378),(1410,32039412254177977467813894),(1412,71032730812578762820239498),(1414,1080977172481056822),(1417,14026473504),(1419,86446239810705903323439126),(1422,8523413693781327339702),(1423,8043748777478558138458),(1424,136904768684149),(1425,132505849749711),(1426,2211005499581924213504224828604426),(1427,1040455772025569414),(1428,1058470171944542378),(1430,119860593516682),(1431,720663362091008139),(1432,119856968712225),(1433,13208332681419566997559),(1434,7969714102104837243027),(1437,810742502202261534),(1440,1040455773166624934),(1442,113259898847287),(1444,1098998170074448028),(1447,8523413693231168536710),(1450,14563278880),(1451,63779392602162),(1454,129207784399021),(1455,131955220938833),(1457,1117012564556595289),(1458,132506923630768),(1459,100065222451254),(1462,8634112154473641828406),(1463,131952066560054),(1465,134156257697949),(1467,75264635318065312367788238),(1468,13577348635934797389872),(1469,1657391190910009447),(1470,8892141388778314014750),(1471,136355549462640),(1472,1121528814205984944),(1474,132505849700559),(1475,132505379938449),(1476,134156593750204),(1477,9150666037728257966112),(1478,9150287688078612226075),(1479,9187460452737296728210),(1480,1630362445917470779),(1485,7932807100959110078600),(1491,86321931624585),(1493,129207314800794),(1494,1058470171944542394),(1495,13208337187767973437495),(1496,203417369329699),(1497,9150666051479267508390),(1499,1062978719843827884),(1501,129207314800841),(1502,1116991675178483832),(1503,1058472370632253579),(1504,13355924648408021327914),(1505,128103306305670),(1506,131951999451169),(1508,124806650757288),(1509,98967590600871),(1514,16711819465),(1515,120410617364555),(1516,968361341193633816),(1518,1053941280395296874),(1520,136905372663886),(1521,1035941176207327271),(1523,9187564043226314096808),(1526,128652524994593),(1527,1053944579600334891),(1529,1035926881885814886),(1531,282280554095039643588122443799),(1533,1117019163639873575),(1536,1085495067438088337),(1540,136349978919002),(1541,175929444237344),(1542,11437373171306787553299),(1544,8855373998671816433804),(1546,1712160),(1548,136353267253279),(1549,64987289796530653948436616),(1550,129207314800721),(1551,91284894117785883143143462),(1553,1067482319538487503),(1555,119857371365409),(1559,62129386946608),(1560,8855473096552094556231),(1561,128653464518689),(1563,8486322015906839584791),(1564,129206509478058),(1565,1085496716705767594),(1567,432),(1568,4026925088),(1571,1121528812259319953),(1572,128653061865505),(1573,720928),(1574,32438814507037),(1575,112443752355270242096021554),(1576,416),(1577,32989308665882),(1578,1080966170586767418),(1581,1414189110893436978),(1582,11437229051169768464411),(1584,1117010367815032890),(1585,136350046289950),(1586,1085497266461343889),(1587,1121531013564604623),(1588,503637843795665278203456558679590902759458),(1589,61479228978963046655695382347459690530),(1590,4126065276321770656246495541122595498989338658),(1593,113261912768566),(1594,131955220676639),(1595,111829881547431942942285874),(1596,927827290380279867),(1597,58827899101210),(1598,299614436646806670544692674594),(1600,8043618185727237677083),(1602,202317723697232),(1606,900823841806647468),(1607,1058470171474780360),(1609,655392),(1611,11807033199946923212832),(1612,131955221053552),(1613,50031738830877),(1614,14362001441),(1616,136354073067610),(1618,13825605663),(1619,113262181204026),(1620,113262180384799),(1621,15772377295),(1622,136349106503713),(1623,206716307021912),(1624,92487031332919954129707026),(1625,100066162319390),(1626,196819494387753),(1627,7674768860558251925640),(1631,6678442016945168629896),(1632,1117021362931564587),(1635,7969808679346547925142),(1636,7674566196924947456136),(1637,30239992709162),(1640,10470162465),(1641,120410953367702),(1643,8634112156672665083962),(1644,136353267761230),(1645,1116992775227015336),(1646,103915124400186),(1647,7969952794534623781014),(1648,1080962878159519856),(1650,111829881506892948957519927),(1651,66526292607008),(1655,11142315362309506523184),(1656,13208386729564038815799),(1659,1080992565912535083),(1661,48382538547229),(1662,10604445729),(1663,720663361889706119),(1664,7674566196925484376203),(1666,104576326557677776622018591),(1668,119860592590879),(1671,126457662455839),(1672,1085496717980680364),(1675,1085494518219399313),(1676,166033839439910),(1678,1022435325195247754),(1681,74961481197161656525832312),(1685,1040455771018895529),(1686,7969952822571901829256),(1695,1080983771161509969),(1696,932356187030601873),(1697,9150670554528199868616),(1700,413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeee04383bb00fd 0x3cc24280130d11 0x5dc08883090616 0x3ce118817901de) (w 0x33f2344c33514b5 0x12fc534468b81e6 0x3cc0bc868b01ca 0x29a40158cb681cb)) (q (w 0x3cc0bc8841106e 0x20ac0798cfd01ca 0x4fc30140e581ca 0x281411840f381d2) (w 0x26225fc0d302f2 0x3cc25f81430262 0x226a04cc0e501a6 0xc2c4f38485031a))) (q (q (w 0x2640a880a50462 0x8c4070817902ee 0x50e188895a81e7 0x21841e841518222) (w 0x5444ac8426897f 0xc2c0ae81050132 0x38466880f302ee 0x3ea079c1790462)) (q (w 0x14c58f415188ca 0x11fc66f442781c2 0x2cc2213c42702f2 0x264213847f80a6) (w 0x38423f442781e6 0x3cc04c84270f36 0x2140f78038884f 0x38411840398102)))) (q (q (q (w 0x7be25980f2810b 0xcb4420836b0219 0xf8c3c280531406 0x1e6c04c80e502f2) (w 0x7bc0798427010a 0x2cbc566847a80a7 0x1bd407080e502f2 0x32029c0f300a6)) (q (w 0x20da042c3030602 0x3ce029836513d6 0x116a0f7c4851031 0x10d422d43658822) (w 0x27ec40c830486d7 0x14c41585af19fa 0x20ac1b5809901e6 0xc18640f381e6))) (q (q (w 0x14c412805301ca 0x109e2f784b486d7 0x20dc67e81791a01 0x36c59a445b94d2) (w 0x116c4a9447b890a 0x33f441b80e508f6 0x14c079836b02f2 0x174c287883281e7)) (q (w 0x13431289ea86d7 0x20dc079809901f6 0x120c4f5409980a6 0x33f40298099106e) (w 0x1fcc664405380a6 0xe0c5218953006a 0x5e409d841912ca 0x29a441b8cfd01ca))))) (q (q (q (q (w 0x10dc026409980a6 0x4cc05680a881e7 0x14c07289530a5a 0x3ca054c83719fa) (w 0x12c40548a690132 0x215402940f3906e 0x29a441b80a900ae 0x2c417b81668707)) (q (w 0x2cc430804c85ef 0x340198081144a 0x15c17b80990412 0x20dc054813714d2) (w 0x116e0bc805319fa 0xe7443080b31449 0xcb21cec0330102 0x2cc025847b867a))) (q (q (w 0xbec0b3805d009a 0x116c1c1839d001a 0x4dc02b80f305ee 0x14c0bc80990152) (w 0x176534883719fa 0xc1c04cc28505cd 0x254c09b82090153 0x6fc02f82fb113e)) (q (w 0x33f402980e502f2 0x17e02e8a69106e 0x5e402982f70151 0x39e0738a728153) (w 0x2c02e82ff0151 0x14c67e8837026e 0x229c25786248153 0x39c0ae887f0396)))) (q (q (q (w 0x20dc67e817906da 0x2cc51e805d14d2 0x23740408243144a 0x3401980a903ee) (w 0x14c0bc813705ee 0x17c534883719fa 0x3c0198b9a801b 0x344a9813305ee)) (q (w 0x33f402980e502f2 0x3602f8a69106e 0xcb4007827b015d 0x36c056876d0066) (w 0x254c4208c1b0266 0x17c006805700c2 0x5e467e883714d2 0x14c184805301ca))) (q (q (w 0x14e15b8bd8801b 0x121439a88d508bd 0xae415b869f0e3a 0x6b40d786810262) (w 0x1a040cb805302ee 0x143c52940538616 0x135c2a584f9073e 0x164688855b0422)) (q (w 0x2654398405d8396 0x174c44584650e4a 0x7c41dd405f801a 0x17c4f281f30886) (w 0x27aa054c00d063a 0x197c02640af84be 0x1a9c0e584fb065e 0x222c39740db8b8e)))))) (q (q (q (q (q (w 0x87c1878cef1142 0x17405780db09d6 0x13c408880130152 0x30fc31a82b5056e) (w 0xc2c30f85c70d4e 0x3bc0bb81310612 0x52a02ec053032e 0x2bcc38f854b155a)) (q (w 0x2fbc121813d0ab6 0x31043d681f703f2 0x1e9c3b88583113a 0x1c7a054c00d0f42) (w 0x2a4176813d02b6 0x1743d087710f4e 0x187c184830b001a 0x65c07781770222))) (q (q (w 0x187c026405d80a6 0x3bc0cb81770262 0x4c41a7865f0153 0x2be0cb80ef02ee) (w 0x2bc40589f30099 0x65c0bb81110262 0x19aa06dc0ef0c3e 0x1e0427281f71612)) (q (w 0x197c12e40e5809a 0x17406d80e5069e 0x65c0bb81110262 0xc2402980ef0c3e) (w 0x36c05787a881b7 0x176029805d0616 0x1efc2ed83810281 0x197c231802307fe)))) (q (q (q (w 0x8e3dc80ef069e 0x26a433583b5073d 0x197c272832f0042 0x8c3de81cb0152) (w 0x4c402e879d0f6a 0x3bc30f81770222 0xc24185819700a6 0x14e14c81668047)) (q (w 0x8e01180e907c5 0x174a01cc22d0071 0x15fc2e9405d9786 0x2a602e807f0102) (w 0x8c3cd830b0bad 0x115c4158038815f 0x38402b8005032e 0x2a405740398f36))) (q (q (w 0x38402b8005032e 0x2a601180390f36 0x3405a82e9053d 0x65c005812f00ae) (w 0x2be185879b01c2 0x36e0de889306e1 0x17403f894b0109 0x2a406d80b5015e)) (q (w 0x4bc02b80e10072 0x8c002800b0f36 0xf42804023832e 0x2164231403990fe) (w 0xbc210405d88c2 0x23aa017c00d02f2 0x30cc18587ab087e 0x2161a683ac80ff))))) (q (q (q (q (w 0xc2c184867500fd 0x5e467f8131005e 0x2fb4015818d0e9a 0xbe6248c3301ba) (w 0x1fe002808511b5 0x33fc0888143005d 0xc243df830b0f56 0xbe61981791892)) (q (w 0x1ae40fc82a505a9 0xacc188831f0bd2 0x494042c635056a 0x2a661f8c510c8a) (w 0x30fc62886450109 0x1eac18487bf0fbe 0x1e344018c330616 0x3034188857a815f))) (q (q (w 0x30fc31f80a9015e 0x1eac401878d0fbe 0x30cc18487bf0616 0x2a63fc800d193a) (w 0x2acc141829b0d05 0x4044308080815f 0x3dc47540b58166 0x1764254840704da)) (q (w 0x2a400e80b50d06 0x2e43df87ab0ff2 0x4bc02b80af0f36 0xc2c184802f0d86) (w 0x30cc0bc800d193a 0x31245f6818d0e9a 0x2f540a688168153 0x290c01a808107ae)))) (q (q (q (w 0xbc36180570152 0x31245f6818d0e9a 0x179c0bc800d193a 0x31245f6818d0e9a) (w 0x28fc41f402f9866 0x47430940a98c26 0x5c00c8346815f 0x36e1908386816b)) (q (w 0x10e02180450af9 0x100a022c1e3140d 0x72c59982ab04c2 0x39e1768a1e81cb) (w 0x277a074c2ed062d 0x101c3dc40ef89c2 0x2c1456840f384da 0x4062ed868f074e))) (q (q (w 0xa82097c2bd0d21 0x312c20b83a70b12 0x4c434781208263 0x30dc20b41218bb6) (w 0x4de3b387890fee 0x1dba09ec4a50529 0x11ac630899d1132 0xf9c3764141805a)) (q (w 0x52e217896c8287 0x56e24f83011711 0x1f9440d83e10999 0x78e3c5875282cf) (w 0x28e20f8c57d1141 0x107c13f80d9026a 0x2b3c4a787e483e7 0x84624489168413))))))) (q (q (q (q (q (q (w 0x1a8a10fc2450945 0x2022116c4dd0916 0xf1424c427b995e 0x6f412c42839926) (w 0x14645c480370e56 0x2ef201bc55b0f2a 0xc041818317112a 0x12d2142c03705d2)) (q (w 0x27ac3a1429588e2 0x26cc3bd87db02fa 0xaf62ad81690a9a 0xdc380875719b9) (w 0x1dd40be873f00ca 0x2aac016417d8f76 0x48c4c680b90c12 0x1dc15e817d05ef))) (q (q (w 0xbb42958a1482fb 0x26dc63d827104ce 0x1f943ef8c3f0bee 0x1f6c3bd87b51386) (w 0x9f215ec07702d2 0xaf403287011a2e 0x2ec409842fb82fa 0x1824016858b080e)) (q (w 0x263436780b900d6 0xbec09184f118a2 0x5f60be82bd00ee 0x3ec2328b131175) (w 0x5460a8802c857b 0xf4a17dc2b90f41 0x263c33943219172 0x14ac31d434f8822)))) (q (q (q (w 0x5f42e2427584ea 0x23ec4a885e086db 0x9f21b8c4b113d6 0x2264016436d86da) (w 0x5f41b685c50707 0xa34047827482fb 0x185463d898d04eb 0xdb60b4830c851b)) (q (w 0xe760328d170e11 0xe741d6c1411895 0x1dc0be87d902d2 0xe760b4884c82fb) (w 0x10e20bec18502f9 0xeee3e083b587c2 0x45a1e2c7b50f8a 0x19b41c4c2010712))) (q (q (w 0x4c42f48a1f0c02 0xb0416282ed0c6a 0xe9c0358071058e 0x92c2c1898d187e) (w 0x1f843ed877b0fca 0x48c15184f100ee 0x1ffc1da87fa87c7 0x5f41e283e30fb2)) (q (w 0xf8e29785e8876b 0x336418d817d16fd 0x13421dac3b50807 0x1572129c25307d2) (w 0x13c420b802d039e 0xfa60b687750782 0x1ac30481310059 0xfa4309841f8172))))) (q (q (q (q (w 0x1dd43dd83c109e2 0x119407d8c6087d3 0xed41f487b88887 0x13c420f898c87d3) (w 0xb220fc1230782 0x115e232846b01f6 0xbde1f482f70769 0x1fe407ac42901e9)) (q (w 0x8041e983d110a6 0x287c4e683d707ce 0xbac1258439058a 0x196431a8c0b05da) (w 0xed42788c3f1a92 0x1fd43c183e90546 0xbdc0be87fb0ffe 0xed417b8ca0876b))) (q (q (w 0x5f463a42f7830a 0xf843118578876b 0x196c1c4852a87d3 0xb1417681b30c3a) (w 0x160c125806b0582 0x270c61f83a70c6a 0x1dc3ed877b0f6a 0xa8c27881691832)) (q (w 0xe261da84031a12 0x194c3218cc105b1 0x34b439843b59816 0x183c44683770172) (w 0x1c1c2b889050d96 0x74c0168843065e 0xf5c41883d5105a 0x26c414985b70bda)))) (q (q (q (w 0x207c4d686910732 0x204a050c0a109c2 0x1e4433f80a1051a 0x312a050c2a30f82) (w 0x1aec10e428d8886 0xd8450f84b9074e 0xa4412588090f32 0x30fc31a858305da)) (q (w 0xb6a149cd490d8a 0xc8431b865d0346 0x11ac1eb83e704f6 0x30fc2fb83a712f2) (w 0xc866a486db0d26 0xb40638293058a 0x1c403580b904ba 0x160c4c6829105da))) (q (q (w 0xa8c278828d0246 0xbb4175800084bb 0x26dc125887f008a 0x18d42fb8cc11816) (w 0x202440b8c3f0cb2 0xc82000c2a309e2 0x2e4304802d018e 0x263416082c505da)) (q (w 0x42c1807100d6 0x28412e828d0246 0xe2415182f702fa 0x18543c682d68003) (w 0x13b42ba40a18c6e 0x3d4429425d89d6 0xf941f383d307a2 0xb0416282ed07ae)))))) (q (q (q (q (q (w 0x1fec3ff85830872 0xa361008a1e81eb 0x302c17682eb0496 0xa4e61f86590c6a) (w 0x13c407a82f78ff2 0x1fd43c183890546 0x5f400087fb0f72 0x56207ac24d0003)) (q (w 0x41c48383039e 0x6140008ca101ea 0x289c32484768003 0x3d64a084e1120a) (w 0x2f2c0fb8563092d 0x207c0e181d31a32 0x156c4d9891682fb 0xf140e9c001194a))) (q (q (w 0xe2636283e88643 0x184c04885a71499 0x17bc29984b9096a 0x1ac17686cf0bd2) (w 0xb141f283e700e2 0x10e42c18c510582 0x1f6c3bd87e5078b 0x74c201c0770fc2)) (q (w 0x3a41c441d38642 0x27400040e98ca6 0x66c0be80f4813b 0x31e431a89810e4a) (w 0x2d7c6208c3f058e 0x92c3f284e10872 0x2743da80010fc2 0x1f9417d81d300ee)))) (q (q (q (w 0x2e14316409d80ee 0x3d61cb83950ab6 0x348a0bec09d0002 0x248c3a9843106aa) (w 0x1f141cb83950496 0x5f404e80011036 0xe5c1aa812e83a7 0xbec60e843885f7)) (q (w 0x404e817d03a6 0x1d4c5dd8a4282fb 0x20c401680cf089a 0xe543e287b104da) (w 0xbee51b802c83a7 0x5f40e983951062 0x2742008001013a 0x70c68c409d8002))) (q (q (w 0x2760c2809c82fb 0x31820e9c33f1a81 0x139c625891713ee 0x310403b8c788643) (w 0x147c4d585870486 0xc84273891713ee 0x1f02190c09d0002 0x18f218dc7b50636)) (q (w 0x1dec3a1892d18f2 0xc6c0b480770fb6 0x253c60c43218642 0x27dc0168d490d26) (w 0x247a1aac09d09ce 0x206a1a1c343141e 0xd0c016894f0412 0xd5418e8d490d26))))) (q (q (q (q (w 0x61400083211486 0x1d4c13687788413 0xed2190c7c50f62 0xd0e3e2811505de) (w 0x1f821aac3bb0f69 0x1dc3ed877b078a 0xd5660c83550713 0xfd41e9833f122d)) (q (w 0xed600080650e2a 0xe5c5a080eb0351 0x28dc1da40eb935a 0x139c10480eb005a) (w 0xfe20d4c001013a 0x6a417d80fb0572 0x39a0d4c209076a 0x20243cc87c51982))) (q (q (w 0x92c2c18a370522 0x13c415189ad025e 0x18d40168001072e 0x8240d48391187e) (w 0xc821dac09d09ce 0xc8661f85f7095e 0xe4401683b5146e 0x27427380010352)) (q (w 0x25f20d4c1850412 0xe5c20c80eb1a3a 0x82619f891c81d7 0x15f438a837b15d5) (w 0x205c26b8cc100ca 0x26b434f43b5813a 0x2a621ddc3970b5a 0xeec1da881b0686)))) (q (q (q (w 0x20940d480011832 0x177a1a1c09d02d2 0xdb21dac11505de 0x31e463d43438686) (w 0x5a403b87df125a 0x32a4257809d0777 0x27bc48b43c58002 0x407582fa8863)) (q (w 0x3ae0d48343078a 0xd0e0d08d190f21 0x20dc01381f312a5 0x6a40b480eb19fa) (w 0xdb400083c5072e 0x4c25c86ba8003 0x1b40018173022e 0x1e7466b89e30702))) (q (q (w 0x1dd43da87c50f7e 0x3ae6a486930f72 0x29605b80a50d7d 0x117c052818f0315) (w 0x296052890e82e7 0x14c42a8899b1325 0x1c48489610402 0x119437683d7014a)) (q (w 0x2be458b80b902e6 0x13944ef85db0bea 0x2940b483ac814b 0x320414140a58002) (w 0x3ac05287a50f42 0x176c628868f0d6a 0x15bc00084e513be 0x427288b4814b)))))))) (q (q (q (q (q (q (q (w 0x3ac1dd8ca881d7 0x10aa052c0a5095e 0x29605281738546 0x62e3dc825b0931) (w 0x1403282790e01 0x63e12687c50006 0x24dc1e889270a61 0xc032870107ea)) (q (w 0x245a0d4c7bf0f8a 0x6a412641f3927e 0x466b8c510d6a 0x8120d4c0eb014a) (w 0x542be8539022e 0x111c2ab4117931a 0x13dc0a0803b06c6 0x23ec19786ed0852))) (q (q (w 0xe141e883d507ae 0x1a9c35a811706f6 0x171c62883a7002a 0x205c091898d09b2) (w 0x20243cc87ff1022 0xee2b7800102d2 0xf5c1a58ce70059 0xd4c1d183d107aa)) (q (w 0x5060018005126e 0x3ac05280010076 0x30541e842058352 0xe9c35a811706f6) (w 0x32043d58b6d18a2 0x15bc00082050f4a 0x45e0d480eb014a 0x30fc2fb826d136d)))) (q (q (q (w 0x29415c803a840b 0xee0d4811701d6 0x45e40b8cc10af9 0x78208ac1151531) (w 0x1ab4337832f01b6 0x10425c832907aa 0x45430980cd018e 0x15bc1bd81f3005a)) (q (w 0x1e6440484910782 0x136408b85c70d4e 0x36e0008811102e 0x1eac0018937122d) (w 0x7864cc8002822f 0x7ce16382710c01 0x2c8c13cc94f0059 0xec06d8d490d26))) (q (q (w 0xee05280eb0352 0xc6c13e81e10499 0x29601d80010f8a 0xc7206dc03b0805) (w 0x31c08040eb8546 0x9f64cc80468353 0x31401f84b90431 0xb413e87b10f02)) (q (w 0x20ec09180150352 0x5a440487990ffe 0xf042ed85f5187e 0xc2e182788433) (w 0x31f213ecd490d26 0xa7c5bd82eb05da 0x1e9464087ad074e 0x1b143d487a70ee2))))) (q (q (q (q (w 0x9f415c80011a92 0xec06d80010432 0x3062052c0a50a6a 0xc6a06dc4e5175a) (w 0x30742b942198076 0x151c2a88d490d8a 0x1ef42888219072a 0x29406d84e50f82)) (q (w 0x36a10cc0010076 0x86401d80a50712 0x13945d640db8002 0x29600080a501b6) (w 0xeb206dc03b06a9 0xec0b480470b86 0x1ec210cc0db0002 0x8163ff8817040a))) (q (q (w 0x26dc035889903e5 0x1dc43d2898d016a 0x30fc2fb87ab0f52 0x29410c824d040a) (w 0x93410282b90002 0x15f20f9c0a50432 0xb14035823f164a 0x2dec4dd85830582)) (q (w 0x1efc3e087bd19ae 0x352436287750f8a 0x81600085c70d4e 0x1ac1758cb51649) (w 0x13642c1857d0a76 0x204440b881b1982 0x8662e386a70f32 0xa320bdc4af02f5)))) (q (q (q (w 0x9f640588010f12 0x12e410e82710dc9 0x17bc2f486c10a66 0x14445bd882909da) (w 0x2734162806b04fa 0x160c12582eb05da 0x4c102821902f6 0x352436282a3008e)) (q (w 0x30fc31a85c70d4e 0x40b48c510d6a 0x1ea20bdc3c10922 0x30541e942058572) (w 0x8145b689a3065e 0xae400085c70d4e 0x36c0bd832116fe 0xee0f9803b014a))) (q (q (w 0x15f2052c50105e1 0x313c166853b0662 0xbb42f786c10dae 0x36e2e386d105d6) (w 0x15f400a80410825 0x9c416782cd0c26 0x17bc0d986d7189e 0x171c36882eb05da)) (q (w 0x15e411280fc82f7 0xb04162830f16f2 0x99c0fe40fd8a22 0x7ce3098c53011e) (w 0x1464632839f1441 0x194380818715e6 0x56c3ce8003000a 0x58a0c3c55b0572)))))) (q (q (q (q (q (w 0x10dc5608777174e 0x1c043da84b10336 0x2b3c2328c610dee 0x61c33f8c4b04a6) (w 0x352434987c504b6 0x40c78ca882c7 0x63e4ea8002830f 0x318456787b5049a)) (q (w 0x61c33f8c4b08ca 0x58c6a486930f8a 0x106a0b1c0010076 0x203c2568959068a) (w 0x11c423a8b63005a 0x4c2998c4b08d6 0x1fd43c18003000a 0x48c3ff82b91902))) (q (q (w 0x1601d800102c6 0x1a4c001891b0975 0xec12681639a92 0x20a0c3c0010f8a) (w 0x58c0fec2790572 0xec0008d490d26 0x160028187022a 0x32a46258465031d)) (q (w 0x9343e282fb0f8a 0x23ec4a341158002 0x27541a780b71526 0x2de4de8aad0c9e) (w 0x23ec0ed833d1a85 0x61e27185b102c7 0xe0c60c80b7816e 0x2b041fe418f8ffe)))) (q (q (q (w 0x7444ea84110696 0x8160c78c19008e 0x140428284dd1969 0x14ac17582ed0d42) (w 0x14d4125858300d6 0x171c35387991012 0x1b9210ccc3f0c6a 0x205c43388f104c2)) (q (w 0x2044003821909c6 0xb430980c7002a 0x63c40d8205008e 0x12c40b18c18831f) (w 0x33c01683b50ea6 0x58e0c787b10c26 0x1b4128824f0a81 0xa9c372407380e6))) (q (q (w 0xcf41968c3903ee 0x168a102c0b900ba 0x1cc3f282051982 0xb425881631036) (w 0x18d406780cb0ea6 0x1ec461f8613076a 0x20243cc8811031e 0x454002803b0002)) (q (w 0xbb404780a480e7 0x31ec30a806b05d6 0x1f7c3ed877b0402 0x58e30980770fba) (w 0xb403b88990fb1 0x14c2102c04d031f 0xc4bc893707ae 0x93e1b485308433))))) (q (q (q (q (w 0x1a4c0a0855b0431 0x81405b802d1a92 0x2de000803b06da 0x5062ad824f1111) (w 0x1f743ed877b01f9 0x5a464c80771816 0x8166a486c50ca6 0x2dc00081630a6a)) (q (w 0x58e002811500e6 0x352434981e104f1 0x866000807302c6 0x273a127c2c517ed) (w 0x2dea128c2eb05da 0xb1413e80a109da 0x160c12582eb05da 0x1cb44ac83cc8143))) (q (q (w 0x1ea438680bf107a 0x260c0bf40bf8172 0x94c05f89a309ae 0x174197833d16fe) (w 0x2e42e386a71a92 0x93c37240bf8c26 0x2fbc3d382eb05da 0xec05f82b9053e)) (q (w 0x58c08a8073016e 0x1400082190c26 0x14c2039c07305f6 0x334a05bc55b1462) (w 0x1f9413c80bf8832 0x184c03b86930172 0x6b418941639a92 0x16b41cb841903a2)))) (q (q (q (w 0x31ec31d8cb082ff 0x205c0e8c52b0c2a 0x94463d42198f32 0x246c08b827b0c2a) (w 0x8646a486db0006 0x5fc0168613018e 0x58c15180f509c6 0x14d41028c1881eb)) (q (w 0x184c05c80be822f 0xa841bf89c4817f 0x206c036848b1716 0x1e6440887e5102e) (w 0x246c625406d9012 0x19e408b806d008e 0xb406385db002a 0x1b630980f5017e))) (q (q (w 0x204a08bc2a30431 0x45c050879103a2 0xb4063806d1956 0x184c3628635017e) (w 0xa8c07a8d49187e 0x1401d8001022a 0xed454c400180e6 0x1a4c0fe40058f62)) (q (w 0x46a4824d000a 0x2da000c03b00e6 0x1164016400587f6 0xf4c1c6847a8077) (w 0x256423d406d87a2 0x1064002405d80ba 0x1ce42086a4800b 0x28640885290ffd))))))) (q (q (q (q (q (q (w 0x2b82000c1850001 0x90c62082e917aa 0x147405fc88916ca 0x2e1a08ac00101eb) (w 0x45e4448ad90b72 0x8d43238a6b02e1 0x11f44d741638a3a 0x14740b18b871356)) (q (w 0x4542738ca502c7 0x14743f141158002 0xc6538803082e3 0x456000811502e1) (w 0xf720b8c5b90659 0x19fc3f08791100a 0x270c054417f9a7e 0x34fc0b4817f07c2))) (q (q (w 0x2264654417f822a 0x5fc0168d3f03a3 0x235a0bfc7eb022a 0x252403b87e10496) (w 0x287c360821c83fb 0x1ac3bd8725017a 0xa441128ca700ee 0x42c6058c8509d6)) (q (w 0x296c1d28c750496 0x18d443285f3162e 0x1b7434e86970cb2 0x2f6242846502d2) (w 0x42e15184f103fa 0x1f644e181210201 0x1bb422480771762 0x171c368858b02d2)))) (q (q (q (w 0x17d458b80c7019a 0x13c4085802d0bb6 0x408a817f06da 0x42e62a87b4819b) (w 0x34fc085804d0705 0x63c05e88188243 0x13c415181211952 0x2064242812c817b)) (q (w 0x12145a241218936 0x4841f0803b1032 0x2c3469f810b0246 0xec5aa88188077) (w 0x408a80cd017a 0x32d406d81f28077 0x314426c86a70d6a 0x1f6c3bd87df0b8e))) (q (q (w 0x1dc00085c10fba 0x15bc4ef8ca90246 0x74401640bd89ca 0x342401d80bd009a) (w 0x47c08d85008077 0xb0c17682d6817b 0x1c9460582bf0176 0x35244c686530a06)) (q (w 0x1dc3ed87e10ef6 0x33601d80011952 0x33401688990635 0xee1b68d090076) (w 0x31e2066c523122d 0x35243298c0b095e 0x8a428c40db8fc2 0x4563be890b1a22))))) (q (q (q (q (w 0x36c00087eb17c1 0xee01d80770f6a 0x10642ac8a7716ed 0x160c40e8c7881b7) (w 0x45c2738162823f 0x252427b41218a3a 0x1ea41fc8b6d0666 0x3102091c5c70d4e)) (q (w 0x4b66a486c50aee 0x13e415b850f00bd 0x1a9c0d081a70f12 0x103c07641638b8e) (w 0x2f2a076c45f08c2 0x2c4c1e9417f83aa 0x11f4425418f83ea 0x165c4df41d181f6))) (q (q (w 0x7ce557894083ab 0x1e3a0e8c6fd03a1 0x24c44af81830136 0x4d419f8a8103a6) (w 0xde41ca81791486 0x4d62d28b568137 0x50a0c1c1a70459 0x9d4309414388ea)) (q (w 0xce20d3c61518f6 0x33c06580c50ca2 0x9bc13282d28197 0x171c2f882ab00e2) (w 0x7d6145827683a7 0x9940f2833705a5 0x26a40fec51504de 0x1eec0e589d70556)))) (q (q (q (w 0x1efc3ce87bd0eea 0x8162e386a70be2 0x72c03881f50555 0x13c03941f5807a) (w 0x13e196833d1082 0x5ba039c9830b62 0x5be432863f03ea 0x86603c84bd0bf9)) (q (w 0x23601e808d002a 0x225c625894f02a1 0x124c16d41518bb6 0x30fc2fb8267052e) (w 0x140429b85848453 0x15541c282290366 0x1e9c5b6898b0a7e 0x71c62886b50ee2))) (q (q (w 0xc20e6c7a9039a 0x324c23288a907ae 0x3942cc40319896 0x1bc606818301a2) (w 0x14d40e583331666 0x171c3538c3f0c7e 0x245c3f9892481cb 0x135c2718b910aa2)) (q (w 0x8a662886b50786 0x1672116c4651395 0x15f2053c735014e 0x1b442ca83ff17ae) (w 0x30c447e42358b8e 0x9462a88a74849f 0x32720a0c14107a5 0x8443c4253801a)))))) (q (q (q (q (q (w 0x101c07b4021810e 0x135c67284e081ef 0x996000854284b7 0x152403c85510b91) (w 0x5401f81f70bf6 0x72c43482ab0d72 0x1b1413683c10496 0x30fc31f86351a92)) (q (w 0x1e64404881b1022 0x139400082b90f8a 0xa8406483c684cf 0x1ffc0b380a106fa) (w 0x20544e28333095e 0x19e434280eb04a6 0x35241f085db0d26 0x20243f2881b1022))) (q (q (w 0x22d413382b90f32 0x172403c40a189ca 0x17ec35e8015043a 0x7fc35c86170556) (w 0x18d431f82ed059a 0xad415986c5139a 0x352461f829f10fe 0xf04000824b0546)) (q (w 0x59e40d88090f32 0x4c67f81110d0d 0x2efc15685e70d3e 0x3465688150322) (w 0xae45fd816702f2 0x59e13282a3091e 0x1a9c60681831665 0x1bc61f85c70c7e)))) (q (q (q (w 0x2fec075825300ea 0xae43e287e51022 0x28429a82a302ce 0x10645c380b681d7) (w 0x54a002c4a7000a 0xfc4620816785d2 0x143c5b288890486 0x20442e386a709f2)) (q (w 0x19c002804c8307 0xa8c2e386a71666 0x20445fd81830fca 0x135c05082a30572) (w 0x2cca002c0eb022a 0xfd40a040a1896e 0x60c05087e48307 0x94c15c8811195a))) (q (q (w 0x3ac08a84d7000a 0x2166068084800b 0x13a050c4dd11f9 0x19f2075ca5b1516) (w 0x8762e985cf1482 0x26d2026c0db0099 0x29cc59d40db876e 0x28ac40c4267998e)) (q (w 0x9de038850484eb 0x30340d180d10a09 0x9ee0e588690556 0xa8c1864283859a) (w 0xa5e52d8a12851b 0xfc1ef42a78dfa 0xafe3ba87bd10d2 0xbb413d878918d1))))) (q (q (q (q (w 0xad414882bf04da 0x18fc31a824b0b06 0x9ee2e386d1187e 0x2aac00981270971) (w 0x1fec3488c0d0d72 0x1e4405187c10bf2 0x19c5df858b04f6 0x13945d68983054e)) (q (w 0x18d42e085350546 0x171c3688c3f0c7e 0x20745a44013800a 0x28e2ac858305d2) (w 0x1b6325897100d9 0x4c03680db1275 0x146a48693051a 0x13bc27485908027))) (q (q (w 0x1af40b1861680db 0x13b411283ab1042 0x17c2878c2f0aea 0xa441258d490d8a) (w 0x20045d787da80bf 0x17c033827b09d6 0xa8c15b8583056a 0x17e2e386a70b82)) (q (w 0x12e2093c4850439 0x19c606816381a2 0x1bc15b8731024e 0x1f8430682ab0d72) (w 0x1e4440287c10bf2 0x18fc31a82a300be 0x17e2e386d1187e 0x24ec17485610f5d)))) (q (q (q (w 0x93c40641278b06 0x1340338127043b 0x4c02f82e109ae 0x171c35385350546) (w 0x77c0874013800a 0x143c0af83d2809b 0x1544642857507ae 0x92c43481f70a92)) (q (w 0x7e4634405f9306 0x1ef43c4826d05aa 0xc4415a82b300be 0x18d46a486c50a6a) (w 0x1b442c58c3f0bee 0x2eb4009800d0b8e 0x17e00285c109ca 0x64c155808d1555))) (q (q (w 0x17e430687fb02d2 0x2eb402f8bc50f22 0x30fc31f82a309ca 0x17e1e0801304a6) (w 0x36c0c888d10559 0x17e009800500be 0x1ed44cf82511389 0xaac0b185e8811b)) (q (w 0x9b460681f900da 0x7dc15a82b3011a 0x72c434803f0346 0x31b2046c24b09ca) (w 0x1e24400826d0622 0x170429a808d0f7a 0x1f82046c253000a 0x20143e085f9010a))))))))) (q (q (q (q (q (q (q (q (w 0x1b14151808d0f22 0x17dc31f86351a92 0x1b442ed8679187e 0x17c00982530b8e) (w 0x30340c98218810b 0x1dec19b803f02d2 0x23f4434884d0f6a 0x18fc31a81cb1666)) (q (w 0x94c2e386a7187e 0x64413a82ac811b 0x135c125808d06ea 0x87400282a305c2) (w 0x17c04282e109ae 0x171c353801304a6 0x12e2009c0050546 0x72c60682ab002a))) (q (q (w 0x68c0fc8c690bd2 0xad415985d105aa 0x9b403682530622 0x2d5c2878b2080bf) (w 0x117c19783ff09f6 0x18fc15580b908c2 0x12142e386a7187e 0x58e0e58067010b)) (q (w 0x11720efc1110939 0x64050421d8172 0x7fc35c82190c36 0x303418a88690346) (w 0x18fc31a82530396 0x5a42e386a7187e 0x2864de87a28033 0x7fe1e08013000a)))) (q (q (q (w 0x21a414882b50505 0x30fc31f86351882 0x2861e080a08433 0x29840ea8a590ba5) (w 0xdec55c8906849f 0x9462ad888f122e 0xa0e00984e50229 0xba462082430429)) (q (w 0x4c2ad85590f5e 0x1ed210ac283000a 0x27aa15fc7bd1666 0x19941ba81170a4e) (w 0x1f6c1248018859f 0xafc16780e5011a 0x1a9c29a811509ae 0x14009830d0b8e))) (q (q (w 0xa0c10a82530546 0x9444ef400583fe 0x6609f8baa8027 0x1022046c3011675) (w 0x171c15a82b305da 0x1e64404881b0b06 0x1427885350572 0x108a072c48f04da)) (q (w 0x102c2ca413f872a 0x186c0e484db0826 0x8740d985e90556 0xb542e8811103f2) (w 0x18fc2fb86d118a6 0x171c18882b50566 0x1e64404826d187e 0x39412982b90f8a))))) (q (q (q (q (w 0x27427885350a86 0x91463440e5800a 0x1d4c49182b50566 0x194c2788535050a) (w 0x171c368806d1a92 0x123c15c879904da 0x8da0ffc0e5000a 0xaec2d4421581a2)) (q (w 0x18140958155102a 0x7e410a83290826 0x314c16a85d10346 0x102c2d28b8905d2) (w 0x1b42ca825b0b22 0x171c31f85f70da2 0x94c2788535187e 0x93408a84d704da))) (q (q (w 0x1404e80e503fe 0xcbc59340e58546 0x37605c80dd08a2 0x2734176886b06c1) (w 0x1e646a4829f0d8a 0xacc40d824b1012 0x14d415c87c5056a 0x394270811509e2)) (q (w 0x293a095c2a3000a 0x13841bb890503d6 0x1794257842083d7 0x43408780d70166) (w 0xae440a8191055a 0x5e404e86d903e6 0x4540f5812b001a 0xa8c00280e509c2)))) (q (q (q (w 0x16e427f85ae813b 0x2ce24286111116 0x6da06bca6115a9 0xb9450940e59306) (w 0x1404e8a5b0257 0x16e421a83be83d7 0x7ce52d8625065a 0x2692095ca610255)) (q (w 0x293a0fcc52514be 0xa8c5d681f9019a 0x2b52066c005013a 0x4ac39041f98fd6) (w 0x7fe002809d056e 0x8761368a450b21 0x245c2c885231489 0x171c36881ff04da))) (q (q (w 0x12ac0f580cd09ae 0xa5a066c09d000a 0x28a42a341eb8ac2 0x39633880e503d6) (w 0x1fec06b80c301ed 0x293c2878aa519c2 0x30e6a486c50546 0x7ae292815f0a0d)) (q (w 0x1544061826d03fd 0x2745db856103d6 0x30e1518067000a 0xec42918171110d) (w 0x158c2608a4f0a92 0x39406181bf0376 0x33404e80050546 0x296c31282968187)))))) (q (q (q (q (q (w 0xadc059872081cb 0x1772059c09d000a 0x9b42c885a5191a 0x39419385610166) (w 0x2742e386d103f2 0x2362072c4d7000a 0x16941df85dd153e 0x9b42ca859107fe)) (q (w 0x158c0f980b3064e 0x142e380e50da2 0x1d1a059c4d7013a 0x8743dc8407148a) (w 0x1b440fc8bc90a4a 0x2cc03384d70b8e 0x334061809d000a 0x1e0c63540e58546))) (q (q (w 0x13c429a826d04b6 0x17bc1508c4a82e3 0x7fc15a83a50566 0x1b442c581710eea) (w 0x2742e080050b8e 0x39410b82a300ce 0x3d406680c30166 0x8c2059c005013a)) (q (w 0x298411840cd81ae 0x12bc08240d78b96 0x35c2d2859104da 0x135c25589170a46) (w 0x2cc06185c70da2 0x238a06bc09d000a 0x94c002810504b6 0x33625980cc81cb)))) (q (q (q (w 0x1b442c880f30e8d 0x158c5b940f38b8e 0x3cc2d28ac51792 0x1b4406b80e5019a) (w 0x27406184d70b8e 0x30e0598253000a 0x135c09584ab01e5 0x1bd42d28c670b3e)) (q (w 0x1474444811715b2 0x2cc00682530186 0x4b2059c005013a 0x1f043da810b0496) (w 0x29842e740c38eea 0xad41598480819b 0x298453240d78b06 0x3c456b832c81cb))) (q (q (w 0x220404e400b8016 0x1605982a3000a 0x30fa04ec3a11019 0x2ce13680051402) (w 0xb4c30c826f13b9 0x346410d80b501e3 0x144428a8c0b0566 0x275c3df87c10396)) (q (w 0x1dd43dd87bd19ae 0x18d46a486530546 0x171c36886a7187e 0x9ec0b140f3800a) (w 0xa8c409880b0e5e 0x3cc368826d00da 0x205c2e080050b8e 0x3d600282b9056e))))) (q (q (q (q (w 0x9b4437830f19dd 0x14dc25788e08217 0xad468c81b30392 0xbb4085880d106a) (w 0x27cc437834305d6 0x9b403680f50402 0x30fc31a82a301e6 0x1d1a079c5c70da2)) (q (w 0x112c1698595051e 0x145406880c91a32 0x1f0410281cb11fa 0x1ef466b89d70f7e) (w 0x30fc31a82a30f76 0x142e386d10d4e 0x18fc15c805e81eb 0x171c3688c3f0bee))) (q (q (w 0x17e079825301ea 0x17c08bc2010bfd 0x17e079825301ea 0x17ba079c1a30685) (w 0xa8456a89a511e6 0x2c740338c4b08ca 0x1eec3ba84f10186 0x93409583a50656)) (q (w 0xae415b82b30e42 0x17c27382a3056a 0xa8406e40c3800a 0x33645a0817700ce) (w 0xfa40e18195139a 0x34640ac85ef1136 0x13c412582b50572 0x176c3428d490d8a)))) (q (q (q (w 0xbbc61f863501e6 0xa8c14f82ed05d6 0x27cc08886eb0402 0x1b427382a31142) (w 0x3762e386d104da 0x9b403680d71025 0x18d407985c70da2 0x4d42ee40d7987e)) (q (w 0xf42a884b9012a 0x34642f483610392 0x3524362824b056a 0x3cc2e386d100da) (w 0x27cc1008c3f0c6a 0x21bc17682eb05d2 0x29744f5403d84da 0xf22096c4e701eb))) (q (q (w 0x19c25787fb0702 0x1f8403487110046 0xbbc01e874f025a 0x3742e080d710de) (w 0x176c34784f10546 0xa34002805f04da 0x29743da403d8186 0x1ee44f5840712d6)) (q (w 0x139c082848f095e 0x17c00287bf04a6 0x45c017405f807a 0xf601e805f000a) (w 0x1cd405382990ad9 0xf400282a300bf 0x7542558b488187 0xba4390881d11a2))))))) (q (q (q (q (q (q (w 0x35e2ac8583056e 0x37660583190cad 0xba43d785510d31 0x35c24740dd81ba) (w 0x123a06bc7c1007a 0x4b600284e30186 0x123c4f585230fc5 0x35c01e8105025a)) (q (w 0x23ac125823881af 0x1461f86350572 0x14dc59241058dd6 0x70430a81f10086) (w 0x6cc35181c9054a 0x17bc0748d1906c2 0x202466082b305da 0xae42c188a1056a))) (q (q (w 0x1b1431a80f30496 0x141518d49187e 0x41427880d7007a 0x1ffa021c2a316fe) (w 0x10425780791782 0x1a8c2fd81c10a7e 0xbac17685ef0bd2 0x316a074c7991012)) (q (w 0x7140e480e9054a 0xae440a8d190326 0x18d42fb86b50402 0x406b8c3f18a2) (w 0xbc01e810509e2 0xa8c5bf80050086 0x160c17483348087 0xacc11141059276)))) (q (q (q (w 0xea43d782e91882 0x33dc5c8853f0aa2 0x1ad407981051026 0xe3c61f8c510c6a) (w 0x138c26b803d01ae 0x4b600280430186 0x59206ec0dd023d 0x2f043fd8819095e)) (q (w 0x3744098cf70fc2 0x35c0968c510d6a 0x10c06184d7007a 0x88c66540dd800a) (w 0xba462d81a504c6 0x2e442a883a90f5e 0x31442be85f70d6a 0x3740178201187e))) (q (q (w 0x1402180c309ae 0xf4a01ec0d7007a 0x8660083f50042 0x1d457782eb07dd) (w 0x30343f2831f00de 0x8c0cb80670042 0xa8c5fd87991012 0x1c5412382450486)) (q (w 0x8466c40438492 0x6641358229063e 0x23bc43786b90ffe 0x10c3a982ef1936) (w 0x90c124810b0e2a 0xa8c11c8bfb1022 0x205c40487c504ca 0x18fc31a8cc10f32))))) (q (q (q (q (w 0x1415c8c3f0bee 0x73c66c4021807a 0x8c38a806902b2 0x6cc29b87fe8187) (w 0x19c10a82b5095e 0x27cc17682eb0186 0x99415180b304da 0x1e6440b88090f8a)) (q (w 0x1415c8c3f0c7e 0x9ac18f40b38042 0xacc620886f15de 0x21fc00b80e88187) (w 0x1f9403480c3061e 0xa8c05982b506e2 0x205c40487c50002 0x314435a8cc10f32))) (q (q (w 0x13c401e80050572 0x10c43ff40b38042 0xbbc64d8243192e 0x8405987531246) (w 0x1f146608d490ca6 0xf400282a30572 0x18d402182388043 0xf461f85f70c7e)) (q (w 0x10e0028cc10f8a 0x89a059c9ef13d5 0xfbc4ab855100aa 0x714074830112ba) (w 0x21fc5de801700de 0x1f94059824304ae 0x10c278811706e2 0x20540c88193055a)))) (q (q (q (w 0x1f144048cc1195a 0x1a342fb86b50572 0x840178c3f18a2 0x402c80050546) (w 0x24ea010c265007a 0x29c14c8335088a 0x91443440438e6a 0x335c191405583f6)) (q (w 0x1dd42e0803d0ade 0x171c36886a70f76 0x8461f863500aa 0x1be00287bf0f7a) (w 0x30e2ac87eb0b9d 0x10f206bc02100de 0x159c4d2812b14b6 0x14740f48be70a9e))) (q (q (w 0x37427387e281bb 0xa8c06b80e98a3a 0x35e010803d000a 0x86425c830f0ba1) (w 0x21403380d1181a 0xaac3c6872f0d72 0x18d415181cb0216 0x1b461f85f70c7e)) (q (w 0xadc2e386d104da 0x14dc25787f6810b 0x20d40d9887f002e 0x185443782ed061e) (w 0x21440587890402 0x9b403682b3056a 0x35c2e386d1000a 0xa8c27180430042)))))) (q (q (q (q (q (w 0xa8c0748021000a 0x10e010803d000a 0x1415184e701b9 0xc8a042c03d0042) (w 0x45c03740d780aa 0x1be0218005005e 0x173c21980d50de5 0x138c03785590b3a)) (q (w 0x10c0068021000a 0x2b7a021c085000b 0x10c3f1406f864e 0xf401080050a3a) (w 0x860138002800b 0xa7c01ec6c501f9 0x352401e40439a92 0x10e02187a8807b))) (q (q (w 0x5743d680858f62 0x14d400287710f4e 0x1d9c01e858281ab 0x1dac3b787550eca) (w 0x35429a830b0002 0xe5c00c81ae807b 0x843b74019975a 0xf4074c0010043)) (q (w 0xf606a830b01aa 0x50c25a84711895 0x1b1455285ef0aa6 0x14440e382eb05da) (w 0xa7c125887f1a92 0x2fbc3d887a90f56 0x1dc43d3815d0f5a 0x35601e80050f3a)))) (q (q (q (w 0xa4086842908d9 0x38c46f819b096a 0x11c42781430056 0x1cdc2f781c30aa6) (w 0xb1443f86c5154a 0x313417582ed18c6 0x8046a485110d8e 0x1da43b3824b0b06)) (q (w 0x1dbc3ad87550eca 0x35401e80010ed6 0x82014c0d50616 0x406a80290616) (w 0xa61eb81408043 0x1dbc0f0802d19ce 0x401080050eb2 0xdec134853c807b))) (q (q (w 0x339c1eb804787a2 0x1ad40f08937005a 0x1dbc010800318a2 0x1da410080050eb2) (w 0xf6000875b007a 0x55c0bb819502b1 0x3fc25d40d5800a 0xbbc49181190206)) (q (w 0x3fe2ed88970c0e 0x35411080290dd9 0x1e7401080ff0e7a 0x643d287a70ee2) (w 0x1c7a00cc005007a 0xb1c63d8c9703be 0x1e7406a873d05de 0x352432980050f62))))) (q (q (q (q (w 0x114407080668053 0xf4c163832f0e3e 0x1ec411086ed07ae 0xa405c85db0d0a) (w 0x1401e80190f56 0x60c0b38c968033 0xa649b8d490ca6 0x339c376822d00cd)) (q (w 0x1eac02383d70f62 0x1ad449b802917de 0x840028c510032 0x6601e830b007a) (w 0x1400c80e902b9 0x1400c815d0616 0x18d417580e68033 0x861258c3f0b06))) (q (q (w 0x43b781510031 0x26c1cd87628053 0x115c51789b10cc6 0x94c3b78837004e) (w 0x176c34280190db2 0x400287590052 0xf603e8028804f 0x143c04383d7185d)) (q (w 0x2ecc2848d2b0066 0x30bc28b8324808f 0x1e41eb84290bfa 0x1041d483d1097e) (w 0x135c2be8b9106f6 0x33f4534807b008e 0x5e43b2876f0782 0x70c1258c510d6a)))) (q (q (q (w 0x8043b58d19002e 0x1d6c00c8c3f0c6a 0x1d6401480270ed2 0x5e01e8001000a) (w 0x6400281510f61 0x5e18580168033 0x5c0ae40198032 0x8aa00bc0050032)) (q (w 0x36459a4019800a 0x1c840c5819b14c2 0x178c3bb818106f6 0x20f41538bbf005a) (w 0x314403288b70e02 0x5c186801f0eb6 0x2a92013c4e5175a 0x17a435d85151042))) (q (q (w 0xbb4038806b0972 0x160c04489cd05d6 0x34143fb87fb0f0a 0x18d40798d490d8a) (w 0xb4401c4029987e 0x2b4404482eb05da 0x1d8c331824b0b06 0x162c014876b0ece)) (q (w 0x19ac45b86cf06f6 0xa9c0168bbf18a2 0x5c186801f1306 0x9c2728bad0a6a) (w 0x32ac32580a2804f 0x30a014c017024e 0x742013c017004e 0x5b40d4403d9956)))))))) (q (q (q (q (q (w 0x1d6c3dc841700e2 0x1ca2020c3c10eea 0xb0c1bd87191a0a 0x30e4634854b0256) (w 0xd840fb82cd0aa2 0x18d42c580f30042 0xbb445b86cf0d8a 0x31446a48c3f05d6)) (q (w 0x170400285830496 0xb465584f10a6a 0x1fea023c017007a 0x20143b58079883e) (w 0xb402080470f22 0x14d400b8cab007a 0x219a01ec02709e2 0xe341cc81b7035a))) (q (q (w 0x2974428800b0982 0xf42708401134e 0x5c186801f004e 0x2184553832c8017) (w 0x2b4243803508f2 0x2efc4a980d91162 0x20dc0068179003e 0x4aa013ccfd14d2)) (q (w 0x20dc67e80170966 0x2c00b830d004e 0x9cc36a8c4e8017 0xf6038806b0a56) (w 0x31442c186cf0522 0x1dd466b87770112 0x4bc00585c1000a 0xe5c1868017003e)))) (q (q (q (w 0xcb41b4815e8083 0x218425f83d30716 0x80404480a4808f 0x11c38780110e16) (w 0x19403580f304fa 0x160c31a82eb05da 0x4bc1258005187e 0x129c1868397003e)) (q (w 0x4602080170016 0x1d6c17784af0e6d 0x7c09785830022 0x461cb830d002e) (w 0x2bc206808f0b29 0x160c3678291007a 0x1d6c66b87b918a2 0x170400287750f82))) (q (q (w 0xce2020c00b002e 0x30bc3fc810106b2 0x145410082d109f6 0x1a9c28081b310fe) (w 0x14ac25e86670b8e 0x1b1412e806b00e2 0x7b439740479a92 0x184c06380bb005a)) (q (w 0x5c138811b0c2a 0xbb4023827c80f7 0x1412585830522 0x11e61f86350782) (w 0x19fc022817b05b1 0x201467b8813013a 0x18d4079807b008e 0x17046288c3f0c8a))))) (q (q (w 0x104005830d002e 0x135428040458022 0x71c36783850bde 0x31442be829105da) (w 0x92c1008c4110fe 0x1d9c46587630ed2 0x1143aa87650ed6 0x2c00b85c10082)) (q (w 0xbb405e40118022 0x8040d3887f05d6 0x67c330824b0b06 0x4bc36187770cd2) (w 0x7c00283970b5a 0x20c4e3002e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,126456119214201),(2,1523767),(4,98967590600839),(5,1080993117078241438),(6,1761313),(7,98967590600851),(8,72544035611499044927332384),(9,827019210767294147997815398470),(11,16644694202),(12,12483551265),(13,2332739578539236703331272804810784),(14,14161666199),(15,136903090692231),(16,279805280176510671980715065376),(17,118208171581585),(19,75264303276667035645624353),(20,8670902062028587671584),(22,14362820694),(23,15704342561),(24,72846303991413845055160352),(27,74962293205223455478489203),(28,255045873156956282998569000978),(29,113262180171807),(30,61479228978960627180535507369469403154),(32,39881586526913345075682059525533466655),(33,337599989490849358820214285651784153448480),(36,1040418382992457758),(37,64080706283422559432220811),(38,4868313148474243369226288166404230),(39,968390482010407065),(40,131953945624688),(41,54710497992602620552970380),(42,1360145918250639405),(44,16174653495),(45,936862535705043083),(46,7933032308978427805810),(47,75264487762132616812609650),(49,9187564045973415370897),(51,14362787926),(54,203417369485362),(55,132506722181325),(57,8670987646370667765874),(60,2676403880956371528599895147258017570999238687),(62,16174530593),(63,8634116677870652891271),(65,986406528108871734),(66,41210936217144696826428755488111083552),(69,1085482420772519966),(70,6973643971367699456030),(75,1121528809977520273),(76,465521978768795551508016021619),(77,581901642010817710317032857633),(78,8855491124144945102947),(80,136905372819663),(81,9187460449982007353376),(83,9187496464489939107954),(84,7969961763792337756186),(85,1085496717980836020),(87,409845160357314579),(89,1085494515601744017),(90,63229100089351),(91,74962293205222907535048912),(95,1121528814138884128),(101,193140409412957761349448032266),(102,136905573892249),(105,14698135585),(107,4126125196258387079856862742101209727734571042),(109,15772278989),(110,1121528813870399670),(111,1035947225468428422),(114,1121528813870219417),(115,50180425894266592825286160888082284578),(117,1121514518608445593),(118,8523382169133892862102),(119,8892389116448660373618),(120,33798563564536711057407633580128467764726517219334),(121,20268843043),(122,1121523315976560797),(123,9186996512698122256406),(124,1085497266796888209),(125,127008090284239),(126,911160443089524823708710445090),(127,3689758674745876021277),(130,1121513962610761760),(138,132506923581626),(144,9187564043224971616371),(145,616564870210888824972817063990),(148,143611321533501596293037899782),(149,136904701477017),(151,8855423544313554976880),(152,156546838469044242619863246397053558013962),(155,4665494005708967104870681561120800),(158,35364769950886800243654695),(159,71032472540147878844317811),(161,66528037380128),(162,1121528814138777714),(165,19441987904646748472609581715368853510),(166,8120885328),(167,8486430115495794229287),(169,9150670557278186832060),(172,16644489368),(173,1085496714960543858),(174,12214255649),(176,65289927304997659861041304),(181,517963990765412383),(183,1072090532207288853195393327126),(185,136353266720799),(186,136904768676044),(190,166037463900202),(191,1040430481513177223),(193,9150670557278186889361),(195,74962293200719307907653746),(196,136905036882101),(199,69823103854494864977952799),(206,1540279456911474758),(211,282282669899700407778874220570),(213,94018043199622),(214,98416089710726),(216,111234457600773039487164461),(217,14905419600110310195234),(218,1085485721588998279),(220,99515601338502),(230,318542514434560526362806688835797975908391),(231,127008023109785),(233,2332742053813523996023376488685590),(234,136903493099634),(236,100066833784966),(237,132505379922118),(241,5801383212056397883288890477117471),(242,284758551601791832739608313890),(247,136903627317362),(250,767557282543085305570141626390),(252,16711589920),(254,1282446674325913446501296919814730836045250594),(259,10994736881380184383498),(260,132506654990537),(261,70729761325728686972256298),(262,47756739199269914879983646),(263,1085496717980688523),(264,136903896277145),(265,8634013069236539310216),(271,8782565638935489725668479438503968),(273,490934144315301922),(277,10670751777),(280,1245217),(281,8855374001421468041352),(282,66194370739048437453832234),(295,1121528812057862258),(297,704545),(302,202317723639856),(303,128107534688406),(307,4381426374125137645248894987280414),(314,136899735003250),(315,50180385232885341968700090921890603026),(316,1585384729061826592),(319,100617327632498),(320,102816350888050),(322,6490985164274471726193355281817632),(323,837768498751094899),(329,279806791407756816896328220704),(330,15053088154683460649032),(335,1117024661197520928),(339,9187460451637516664947),(350,127008023109664),(361,32342455257716895141478406),(368,1121525514999611506),(377,127006882013353),(378,1117025214175772877),(379,38884340721807665523239063332728356896),(381,117660227412000),(386,136351656951841),(398,1117024662809133088),(401,503677388429974213412066381604505008832546),(404,1787947744971800582),(413,12027736552154121953286),(419,517972787932479526),(431,61964384938171274156474513),(434,972895731307823218),(435,14564327631),(437,136903694098512),(439,391858252256043039),(440,1085494517682323613),(441,136905573974168),(451,12175256455500821782538),(455,136904701567183),(456,74962256293718162583183475),(459,14698537099),(461,103370832354893808502767703),(462,113254932422687),(471,132506923524303),(473,129207784546474),(476,129206643695786),(487,465522895143708307142464802077541291606022),(493,1040445325590577175),(497,2028377149487147582856308617043978),(501,856725237389638850569405161502),(502,1035945575932018763),(505,8671010155020405497970),(507,136904701452441),(508,14564114486),(514,12765556775507206553623),(521,1823976541990764550),(522,122414291183437625738649622),(523,2332729671694228797331117286088726),(526,118211661160562),(527,38385657297625856647109243543734190111),(529,8080637785666051260531),(530,136354877718583),(531,247613398103517349159771635746),(533,136353267761183),(534,113261912719438),(539,1058462474557333643),(540,66528037437472),(543,136903291977842),(551,1540279456911474710),(553,1540278906820018198),(567,517972787932512298),(569,9187383856355165241489),(579,9187437903399454187670),(581,1841990940500246534),(586,190221619183690),(588,190221619118106),(594,1824012830304206920),(607,116562125734033),(609,1585333594590093344),(610,4243233078744013463607),(611,12618090908207934595091),(612,3449175),(615,14942272545964605792262),(617,48382538547232),(623,10551929453568162258970),(624,129208120270962),(625,15705358563),(626,15436898419),(627,15705333875),(633,4169450606049607680042),(640,31133529438102815655477258),(642,50180385232885341968700090921890496518),(652,132506923270320),(653,891425031574052344718489354278),(656,1085492317383893107),(660,103367400792108542871592982),(661,222653386579986),(662,842271545871089778),(664,9150670557827942711496),(678,13825720464),(679,1044962122311057585),(684,16712114290),(687,616566986015657720641381187614),(690,1058458625931321514),(693,1121528812594897041),(694,1121528264315601077),(702,58830449360938),(704,10469253151),(705,7583793184),(709,1666451723256750181),(713,846816880043695580120248672326),(716,47834259308566),(717,11437499269896189689875),(718,136904365981810),(719,9187564043226314358990),(720,517972787999858726),(725,136351656951838),(728,124259244089458),(729,9187564044872695849074),(730,124259109585010),(735,74962256307208068395270259),(739,420),(742,16175014064),(749,428),(757,102265185058849),(759,15089887040847405711394),(760,3449143),(762,3514655),(764,1080990366620844071),(772,127008023109782),(773,3357699275819103510550),(776,136905573982361),(777,17594266632214),(783,118211392749703),(784,11031603344631304355874),(789,3318087),(792,3481903),(794,3547439),(796,1666430276136091730),(799,3547447),(806,247606446115881701997610811420),(810,936862529195171882),(812,3547457),(817,711649014735487006),(820,1035908187906162790),(821,1058470170803519626),(825,118211795632242),(827,3481935),(828,3514703),(829,124259378307186),(831,8855419042361449373723),(834,3514711),(836,1121515618656813170),(838,424),(839,3514715),(851,3449191),(852,3481959),(858,3416427),(859,3481963),(867,544997684231667760),(871,3416435),(872,3449203),(876,1058472916629209118),(879,29922832695026112912244742),(880,15436406921),(881,98968060395688),(882,32438948806682),(888,842260002139848737),(922,136904365719666),(925,977399330801057999),(930,1117025214175510701),(953,136905573966035),(959,127007486189713),(969,1099002568590942322),(970,1117025211356913779),(977,1121528814138654798),(983,136905036890226),(993,124256962101362),(1001,1117022462577901683),(1013,1777696),(1014,132506923434153),(1027,124257364779122),(1036,16711876722),(1038,16711393394),(1041,1504246261309063238),(1045,1777873),(1051,10604478497),(1054,129206509478033),(1056,119311441690777),(1058,1121523315305447581),(1062,113260301500449),(1067,1058470170803527819),(1070,13893214406),(1072,116562259992721),(1074,3547423),(1076,1360143716006101034),(1080,109412029908202684592807978),(1081,13960339527),(1087,3221569574),(1088,1121525515335155826),(1089,8043712770668483002454),(1090,1121495274805854322),(1092,132506923630800),(1093,136904768675993),(1095,132506923581642),(1097,16107610289),(1099,3514721),(1101,136351656935452),(1104,136355146809450),(1107,126454441230369),(1108,1117010367546597430),(1111,1035947225669755014),(1112,5792966772361025167496),(1114,9150670557277918281843),(1115,3416411),(1118,1121525511442636914),(1123,131955220398129),(1125,8633787858466026315806),(1129,14631379100),(1133,127007553347719),(1138,792720405232156705),(1140,1121528809910419486),(1141,136355146186807),(1143,16644243511),(1148,1657439569421631536),(1149,132505379938511),(1150,1612345298024710199),(1152,129207784136843),(1157,132506923581610),(1163,1794248),(1168,136905573957836),(1169,3959816221),(1172,12617969311018801094687),(1187,114363102093451),(1190,1058466323049431179),(1191,193522167373856),(1193,711649014735487009),(1194,977398780709625990),(1196,968391028141899890),(1201,100065222246431),(1215,13960339531),(1217,129207784562893),(1219,1080977170870444062),(1220,126455716831366),(1221,517973337956999210),(1224,1121528812796502220),(1230,1117012560395837527),(1233,13208413754460270772294),(1237,8560329705974331482318),(1244,896339319089276680710371368990),(1245,108203325485551235583762470),(1252,1121528814205984976),(1254,226506979254304),(1256,75264229273503114548084790),(1268,14228717725),(1269,1638557),(1275,1085494518957662409),(1279,132506990485703),(1285,8892371075658583056529),(1289,136903694844104),(1291,168229171781655),(1299,127008761258150),(1301,136903761567897),(1307,8120885280),(1309,12281397278),(1313,14698479773),(1317,124807254859944),(1319,1044962122311057576),(1321,1085496718383489169),(1326,1121523315976560841),(1327,8560329705974532849870),(1328,136903761952921),(1330,136905372786904),(1332,10604380193),(1335,62128313040928),(1336,136905372663977),(1337,7969754636150751019153),(1346,114363102445643),(1347,1085496717980688557),(1349,16711876821),(1351,1121528812863611038),(1355,1058466323519627468),(1359,14564286664),(1362,202317723697256),(1363,1058460275534569670),(1365,63228026216474),(1370,132505044304017),(1378,136905574113449),(1379,2040021),(1384,12765664862997775466522),(1388,136905574121681),(1390,1085462078800461854),(1391,132506722181320),(1393,9150638968851158327395),(1402,1819509228529131554),(1403,819754099772031030),(1405,119310904795334),(1408,981904030141407378),(1414,1080977172481056822),(1427,1040455772025569414),(1428,1058470171944542378),(1430,119860593516682),(1437,810742502202261534),(1440,1040455773166624934),(1447,8523413693231168536710),(1451,63779392602162),(1454,129207784399021),(1459,100065222451254),(1462,8634112154473641828406),(1463,131952066560054),(1469,1657391190910009447),(1470,8892141388778314014750),(1471,136355549462640),(1472,1121528814205984944),(1475,132505379938449),(1476,134156593750204),(1478,9150287688078612226075),(1479,9187460452737296728210),(1480,1630362445917470779),(1491,86321931624585),(1493,129207314800794),(1494,1058470171944542394),(1496,203417369329699),(1503,1058472370632253579),(1506,131951999451169),(1508,124806650757288),(1514,16711819465),(1518,1053941280395296874),(1520,136905372663886),(1521,1035941176207327271),(1527,1053944579600334891),(1529,1035926881885814886),(1533,1117019163639873575),(1540,136349978919002),(1541,175929444237344),(1544,8855373998671816433804),(1548,136353267253279),(1551,91284894117785883143143462),(1553,1067482319538487503),(1555,119857371365409),(1559,62129386946608),(1561,128653464518689),(1564,129206509478058),(1565,1085496716705767594),(1567,432),(1568,4026925088),(1571,1121528812259319953),(1573,720928),(1574,32438814507037),(1575,112443752355270242096021554),(1576,416),(1582,11437229051169768464411),(1585,136350046289950),(1586,1085497266461343889),(1593,113261912768566),(1595,111829881547431942942285874),(1607,1058470171474780360),(1609,655392),(1612,131955221053552),(1621,15772377295),(1625,100066162319390),(1631,6678442016945168629896),(1644,136353267761230),(1645,1116992775227015336),(1648,1080962878159519856),(1651,66526292607008),(1656,13208386729564038815799),(1659,1080992565912535083),(1661,48382538547229),(1662,10604445729),(1671,126457662455839),(1676,166033839439910),(1700,413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15642ce87730145 0x11627180170f82 0x1b92023c67b1515 0x11c0518cf70cfe) (w 0x114271873504c2 0x2c18680170082 0xe5c05140418022 0x1cd4023827f035a)) (q (w 0x138c00880410ed6 0x2c00b830d003e 0x4c40b684168023 0xe3c01689170f72) (w 0x13c41e087bb00d6 0x297461f863501e6 0x245a020c01709ce 0x11600b84e714ba))) (q (q (w 0x92c12e841f05ed 0x352436284f1000a 0x11c4028078808f 0x18d40798041008a) (w 0xe3c0824041987e 0x11e00b87c1008b 0x4ba022c045002d 0x204c0d3867f072e)) (q (w 0x3cc0208047008a 0x7c0028c3f0c6a 0xc340058011002e 0x11658088188083) (w 0x1d943b582930ed1 0x13c4020875b0eaa 0x4600580050022 0x7c45383ed08dd)))) (q (q (q (w 0x30cc100830d001a 0x4400b800b0bd6 0x160400b80f50083 0x2074008800b09ce) (w 0x11e0088581002e 0xf5c265839b184d 0x14242878c2f122e 0x1a140e1804114ba)) (q (w 0x5c27385db10fe 0x1dac125801104a6 0x1d6c00587690402 0x5c41b881d008e) (w 0x1fac547400b8022 0x11ba008c0170016 0x3c4a9404192fe 0x7542d9805b0ad6))) (q (q (w 0x30cc1008041049e 0x33f400f88a7004e 0x3e5348c4707ea 0x14741fb8adf14c9) (w 0xc3467e85eb001e 0x2e00880170016 0x5a40028a3b0f39 0x49401c400f8016)) (q (w 0x19ac1bd8ad105a2 0xbb4153802d177e 0x31044c1868f05d6 0x1ea43d2824b0bb6) (w 0x5c00287a70f5a 0xc2c2728bad001e 0x12bc3d240118016 0x313443f873d039a))))) (q (q (q (q (w 0x1eb45f787ab0496 0xc2c005401f800a 0x3e0078011003e 0x2c002802916dd) (w 0x17c00b4011801e 0xc2c00884e3001e 0x30e4422400f8016 0x8449181f70e7a)) (q (w 0x1e7400b84f107f2 0x1eb412587a70ee2 0x2c185800f000a 0x1eb45f780208023) (w 0x143ce87710f4e 0xc2c008800f09e2 0xfe45f0400f8016 0x3c00280170782))) (q (q (w 0x2c115800b0616 0x92c106400b800a 0x3e3b5875f07c2 0xea008c00b0076) (w 0xfe41b540178016 0x2c58684390f62 0x4418580050f5a 0x7e005854c8023)) (q (w 0x94c00589870299 0xc2c000876f0022 0x86002801102ba 0x9e370898911c9) (w 0x166461383ff1299 0x176c34283330a52 0xa6c029402984a6 0xa405c82b1050e)))) (q (q (q (w 0x21340bc8901004e 0x57445388370016 0x9e4a984e5000a 0x309c1bd81390845) (w 0x30cc100887108de 0x344a98057004e 0x17ac41b800b109a 0x9e453868d0d6e)) (q (w 0x38c0158a2b0219 0x33f441b8179004e 0x84002801102ba 0x121c23989e8804f) (w 0x5e401380d9015a 0x440ae8cfd106e 0x20dc40e8021000a 0x42013c0210022))) (q (q (w 0x135c31c402994d2 0x304201ccb4f0562 0x34640fb83b90aca 0x309c20380390386) (w 0x121c19683931486 0x1a34318800d02f2 0x2c12985c70da2 0x9c002815d07ee)) (q (w 0x15c67e8021178a 0xee0148011106e 0x92c28783e1185d 0x254c01d82af0a16) (w 0x5741fb8351109a 0x845e28027000a 0x340058cfd0052 0x290c613403b8022)))))) (q (q (q (q (q (w 0x340058039080e 0x57406c8253106e 0x159201cccfd000a 0x7dc1dc8c11153e) (w 0x18401c81c31a32 0x2b42438109065a 0x20dc0bc803b01b2 0x171c368868d0c62)) (q (w 0x9c002815d07ee 0x33f40148021178a 0x32fc14340398022 0x75c071802b0562) (w 0x140ae8179000e 0x8040be850c8077 0xd4401c8c3309ce 0x1a3431883f70076))) (q (q (w 0x20dc0148027001a 0x33f45e2800b0bd6 0x20dc40e80210022 0x4400c80110042) (w 0x29cc21d80f88023 0x1d144dc8b3b0aa2 0x2df43ad84e5022a 0xc01580e3197e)) (q (w 0x314435a80050eb2 0x66000876f0022 0x2e1c67389590059 0x64043801107ae) (w 0xac0718cbf16fa 0x1d643b780110006 0x43a001c0050002 0x147c4fb803514be)))) (q (q (q (w 0x139c59d89eb0162 0x282c00580370f2a 0x400880050eb2 0x64181808c8033) (w 0x43ac80031416 0x39a00cc011000a 0x90c5be8c410512 0x1434686310166)) (q (w 0x13c43b287550022 0x643ad80490402 0x463180010006 0xc0cd8c628007) (w 0xa52001c01f0002 0x130c6498c4b07b2 0xb0416282450bde 0x1dbc2ed8c41112e))) (q (q (w 0x1d6c17787650eaa 0x1cdc00580010ebe 0x42000c0010006 0xfaa000c00100fa) (w 0x954031855f122e 0x6fc2b4808b012e 0x4008800b11d2 0x1d7c03486f90eb6)) (q (w 0x2c00b8c51116e 0xc03b839c8007 0x25c47440178016 0x5c008883714d2) (w 0x88a000c0010006 0x1cf449180038582 0x21c41d487a5095e 0x1eac5f78b910a7e))))) (q (q (q (q (w 0x1a3435b88b516da 0x1dc43d087a90f62 0x139400880050f3a 0x5e000830b0016) (w 0x1ec200cc0e101d9 0x56200fc00505f6 0xfe4255801f0032 0xc2c00b8001000a)) (q (w 0x8c5b340178002 0x3fc39e801f0033 0x1dc43d387a10f4a 0x400580050f3a) (w 0x8ac000830b002e 0xb200bc001000a 0x1400587a10032 0xccc00981228033))) (q (q (w 0x139400080110032 0x5c34686770f52 0x2994002800b0f42 0x141fc8011002e) (w 0x245a009c0010616 0x3fc3d285d30a4e 0xfe43d387710022 0x5c3ce80130e7a)) (q (w 0x4185800502ba 0x2d9c01182788027 0x2c3d08d490d26 0x5e00080050f62) (w 0x20c00cc8a91895 0x860098005003f 0x1dc43ce80ff0f49 0x84011c0050f4e)))) (q (q (q (w 0xc2c00280170e7a 0x4002822b0002 0x440098145002f 0x22f44e880be8043) (w 0x140ae856f03f2 0x4600b80130022 0x1cd43d78299014d 0x82c2be855109ae)) (q (w 0x1eac1c08013002e 0x2fbc002800b0f42 0x1425787a50022 0x30fc10f89228017) (w 0x4c0108bef05de 0x1cf40ae87a70f3a 0x8a008c0050016 0x2c39e801102ba))) (q (q (w 0x1142ce4005800a 0x418580048017 0x2002c2cb0003 0x14b4000401185f2) (w 0x5e0a480008027 0x2010c1470001 0x4cc00040238276 0xa61738000804f)) (q (w 0x81a016c2ff0001 0xc1c0004037800a 0xee18480008073 0x2020c2dd0001) (w 0xa04000404785be 0x14e17e80008093 0x285a02dc2e30001 0x624000405f800a))))))) (q (q (q (q (q (q (w 0x1a60028c1e80c7 0x193203cc8070001 0x14094407b800a 0x22e37880008107) (w 0x2046c8570001 0x2d7400040979496 0x29e5438000814b 0x2058c20f0001)) (q (w 0x264000405180a2 0x26600281f48003 0xf2059c00502dd 0x2db42ca4005800a) (w 0xf6062808f0122 0x184a047cae31021 0x5c33440bb802a 0x101c1b740bd8042))) (q (q (w 0x19c2c9899d1152 0x6e205fc5db0d0a 0xc7200bc021002e 0xae402140c39756) (w 0x3464079825d17f6 0x18c46a486c50496 0x14d40fb80438d1a 0x21a445340d596fe)) (q (w 0x1a3431881f70496 0x3565bf80d502ba 0x11c3e9822f0b7d 0x21a40a740d581aa) (w 0x1b7a06cc24b1a32 0x10c5bf40e1815e 0x9da071c5350087 0x1b41258291047e)))) (q (q (q (w 0x1b8c04481dd16fe 0xa400080a504c2 0x38c0d1829f05d2 0x1a342d586cf0c62) (w 0x1b606a84e518a2 0x15440d981e71549 0x104c2df87d3042e 0x4038806b0112)) (q (w 0x3cc174829104ba 0x3524362829f0496 0x16ac5bf868d0c62 0x1b618280d500da) (w 0x2eac075813700cd 0x21a406c872d1306 0x141206ac24b09ca 0x8fc071c0010112))) (q (q (w 0xad406a80e783ee 0xa44174806d056e 0x3cc03880770b06 0x92c12e868d0c62) (w 0x1206acd490d8a 0x2a9427984f5098e 0x34641258d490d8a 0x1052074c68d0c62)) (q (w 0x8940d98501018e 0x1a343188d1901d2 0x97403585830522 0x39c6a486c50496) (w 0x1e9457b806703ba 0x260c5d580a5054e 0x1c406a87a90f42 0x1b42e084e500ee))))) (q (q (q (q (w 0x1b3c2ed86850bea 0x1a3431880f318a2 0x9742c1829105d2 0x3566a486c50496) (w 0x1a610d862100d1 0x1d640e58869056a 0x3cc29a80d50ece 0x160c148868d0c62)) (q (w 0x3524362824b04ba 0x16442aa80e081ab 0x12ac2d28aa50fee 0x222c07586110a1e) (w 0x1ac03885830522 0x84a070cd490d8a 0xe5c48b8861006a 0x3840338137094e))) (q (q (w 0x1cb438682a9054a 0x21a468c80d91016 0x18c4032807703ee 0xad415b824b0d1a) (w 0x6cc0e581b0806b 0x22420985050d5e 0x170415a80350002 0xba462886cf00da)) (q (w 0x1c406a85830522 0x1a3431880f300d6 0x3524362824b04ba 0x7dc0498234806b) (w 0x2bc00086130f4a 0x1eac0028089007a 0x1b42e0803516da 0x18c40798c510d9e)))) (q (q (q (w 0x160c14882e90d1a 0x2d4071400581aa 0x72c43482b503ee 0x143b387590ed2) (w 0xba4148825d01aa 0x18c42c1824b01e6 0x166a4868d0d8a 0x310201ac0a51675)) (q (w 0x2bc1598af50a0a 0x19c0ee80cf082a 0x2943fd82a719c2 0x326403889831756) (w 0x176c34685f50c62 0x20143c8806d09ca 0x142fc87ad0ed6 0x18c435480d68113))) (q (q (w 0x204c628868d0d9e 0x1eb44068089013a 0x17040028791100a 0x5ac129400580da) (w 0x1b641b84af184e 0x4019809f1161 0x34640fb80350052 0x18c45e284e500da)) (q (w 0xb467e8a690d1a 0x57445381cb106e 0x16840fe8c768003 0x2ec4000802f068e) (w 0x72c2c58c27080e 0x3441b88a7095e 0x1b3c5e2815d04a6 0x1f4a000c00518a2)))))) (q (q (q (q (q (w 0x1394485855b008e 0xae45fd40058002 0x7941ea877a805f 0x15f419784eb06f6) (w 0x23ac26c83470b42 0x23c191403580ee 0x310415c821b1012 0x15bc01a81a30476)) (q (w 0x171c368868d0d52 0xbe0178425006b 0x1f4c17480031881 0x262c2be85510752) (w 0x1dc55a87a08007 0xc11f84fd065e 0x1ec43d580650dfe 0xbc3b887a916da))) (q (q (w 0x16ac001c68d0d52 0x1e8a002c001000a 0x29c05588e900ee 0x2f7462387de805f) (w 0x319437d406d8e1e 0x13ac0f285510ef6 0x1b467883471316 0x21a403b80650486)) (q (w 0x13ac19140898396 0x1b426c8cf100aa 0x2240d1807700ca 0x1aa431885c10ade) (w 0x1b62e386d10d1a 0x1943868c471a1d 0x1b602c806d17e6 0x1b41fc807717c1)))) (q (q (q (w 0x1d6402c8adc80db 0x142e0802f00da 0x146a002c00109ca 0x72c017c4f903ce) (w 0x143c0ba806680db 0x1a3435484fb0b32 0xf4c19780be8113 0x1dc1ce83f51756)) (q (w 0xe72047c00d14d2 0x2241978a69156a 0x14ac357806d0b1a 0x23c2e080ab00ee) (w 0x17c415581a504de 0x72c34685c70d52 0x94c0ae80cf0ade 0x229c00084e5000a))) (q (q (w 0xae40174089800a 0xbe2b788eb09b2 0x2f841e98009115d 0xbc1fa8c4700b2) (w 0x14ac3578a69073a 0xaac0d2826f00ee 0x574067800d0396 0x17c434686a904a6)) (q (w 0x404488a70b8e 0x29845384009800a 0x2cec2d580ab19fa 0x29a2017c4e5014e) (w 0x1d7c19783d307ea 0xbc3b484c5068e 0x57400487670396 0x6000800504a6))))) (q (q (q (q (w 0x1629a823b0085 0x21040d984cf0151 0x86c12e82b50ffe 0x2dfc15c81590766) (w 0x68c0fb80c3053e 0xa24272800510fe 0x72c0008d490d8a 0x2024282400580e2)) (q (w 0xa7c125800981e6 0xae415a82ab0126 0x19c5bf80cf09be 0xa240e58071000a) (w 0x18c42ed85f50002 0x10942e385f10d1a 0x16ec5638920800b 0x400280630ac2))) (q (q (w 0xad40348d18800b 0x72c017c24b0b06 0x1d543b287670ed6 0x18c40008289000a) (w 0x15d2002c5350d1a 0x16ec2a885d50a1e 0x1dc407e87b100c6 0x92c2c180438f4e)) (q (w 0x143d483f90f5a 0x352436280010a6a 0x1a61ae80ca800b 0x74c67883470406) (w 0x346418783c104ba 0x2dfc07982b51142 0x442b6829f063a 0x1aa43188d490d8a)))) (q (q (q (w 0x2042044c1cb0d1a 0x160c15c82e90ada 0x1652044c089101a 0xb4c13782ab0122) (w 0x33c428a8d19016a 0x1dac3b488cb0396 0xa2404487650ece 0x17c434686a90c62)) (q (w 0x15f2044c5c70da2 0x8fc19783d7150a 0x1aa44dd89a30d8e 0x15b43d8408f8d1a) (w 0x92c1748c73011e 0x1eb45b687ab0b06 0x400280890f52 0x2260e5887e800b))) (q (q (w 0x14000855b00c5 0x3142cd4091884a 0x7dc1218088813f 0x244008890b0a32) (w 0x246002800109ca 0x31cc054c9ff03b5 0x2e2403185bd02a6 0x404880110ab6)) (q (w 0xd9c5f04063800a 0x1c341fa84250123 0x1d9c03b80650fba 0x86c18b40ab800a) (w 0x1ac403684d9006e 0x1c4194848b0c4e 0x17040e5856f013e 0x6fc474803f0346)))))))) (q (q (q (q (q (q (q (w 0x1b601a85aa807f 0x35243298089007e 0x171c2f8868d0d52 0x17345f0403f8396) (w 0x90c0df88e900ee 0x2ac0e5803f00da 0xfe03180050002 0xcbc29f823f068d)) (q (w 0xfd41e883d306f6 0x1a3435b8c7312c6 0x1eac5b687590f52 0x160028063007e) (w 0x334182403f80fa 0xa414e83b30462 0x14000801109ca 0x2241258bc480c7))) (q (q (w 0xfc0ae806303ee 0xc12031c005114e 0xfc03180110ada 0xcb2000c001000a) (w 0xec459684410152 0x223c02d85dd0942 0x1394485855b0162 0xacc1548504800b)) (q (w 0x302c125803f856a 0x16e3c48801101a 0x84594861f0355 0x13944808983054e) (w 0x92c15a80088043 0x2dfc14f82b30572 0x2ec02d81cb0042 0x1a343188d490ca6)))) (q (q (q (w 0x33c03380c50172 0x408880050c26 0x302c10d80368013 0x1dec29586291a32) (w 0x1ac0048be31932 0x184c3298631018a 0x1dc0028d490d1a 0x2629a80010222)) (q (w 0x29c01bc2b915b9 0x18c4159802f0ed6 0x1d943aa85350d1a 0x139400487670396) (w 0x104c32082c88013 0x77403380c70182 0x10c3d88af70042 0x92c2c1829101fa))) (q (q (w 0x1b1405c80a500d6 0x352430980bb0f42 0x14d408884e500ee 0xfe43ac87a70ee2) (w 0x400287ad0f52 0x144c06540058012 0x13e2004ccf1068e 0x1e4404e88fd00d2)) (q (w 0x860e5868d0d52 0x1dec6788069068d 0x126444140438fbe 0xf441e980bd06f6) (w 0x1c3402d83f5036a 0xd1a02dc1110fba 0x24401a406383ca 0xd60e5870f07ea))))) (q (q (q (q (w 0xf4c06583f50df5 0x33c41a3832f06ba 0x72c34686a9006a 0x10e0e58042806b) (w 0xba004c1cb0011 0x2440180698566 0x10c01a802101e6 0xf4035805b0396)) (q (w 0x19403b80bb00ce 0x194c08884df0c26 0x30fc43286351a92 0x1b4435385db0d1e) (w 0x79c07840098b8e 0x33c436880b50572 0x18c0fd85c70d4e 0x1da446581cb0566))) (q (q (w 0x243b387550eca 0x313a004c0050002 0x92c02f8291011e 0x862e386d10b06) (w 0xe8c48b8341002d 0x251c17a83d307a2 0x1eb454783f50006 0x1ea41fc8b6d0042)) (q (w 0x1e8403286ff0f56 0x14ac36a863b00ee 0x171c3688613007a 0x1dc400280010222) (w 0x160a001c0090eb2 0x1f6c3f088c7007e 0x2e406280670c12 0x1dc038861309be)))) (q (q (q (w 0x30fc31a80f310ca 0x92c12e8504800b 0x35243628583056a 0xe42004cc3f0c6a) (w 0xa2c0044017871e 0x18fc038809f0556 0x8661f863501e6 0xf541c3832f0c15)) (q (w 0x15f429d837b0752 0x195201acc510d6a 0xf66a486c511f2 0x19bc01a82b30dbd) (w 0x1dc038806b0652 0xd60e2823f02da 0x2d5c217835b0279 0x24c04a84c7089e))) (q (q (w 0xf42aa8553006a 0x8411e823f04ba 0x176c3428d490d8a 0x5b461f863501e6) (w 0x245c20b87fa8043 0x19c0108b7f14ba 0x1dc27384f1002e 0x5b461f863501e6)) (q (w 0x6ca010c003000a 0x1d0a01ec6af0362 0x105408987d9095e 0xad4159803d0a56) (w 0x1f6c3f082b90b06 0x21946a486c500ee 0x5b461f863501e6 0x1fe4267803c807f)))))) (q (q (q (q (q (w 0xad452e89170566 0x200c45082b90b06 0x1401f80211026 0x139c00184f101e6) (w 0x18d46a486c500e2 0x2bd41204021987e 0xae415a880905a6 0x89432a403f8566)) (q (w 0x19c38a803507ea 0x8fc5a082b91882 0x14ac01f81c3047a 0x30fc31a806500e2) (w 0x302201ac4e701ba 0x474089889b0572 0xd627380dd006a 0x219430984df07b5))) (q (q (w 0x68462e403f987e 0x18fc01f8035034a 0x37421588a1187e 0x8627380030042) (w 0x16aa01ac2a501ed 0x84273800301ba 0x10e010800f007f 0x5415480c90011)) (q (w 0x101c42e832f08a6 0x1c6415987630256 0x16ac15b8a5d122e 0x1dac02180170ec2) (w 0x1d542ed8685007e 0x2627380030042 0x12fa00ac94f0f61 0x173c2dc832d0762)))) (q (q (q (w 0x3524349801514ba 0x31cc4b180fb00ce 0x139c00483f90eb2 0x16401b40098006) (w 0xd2007c00f002b 0xe3c01787610552 0x30fc2d582b30c6a 0x1dac0078cab0ec6)) (q (w 0x14d43aa8765002a 0x10ac007c0030012 0xcb402383b8802b 0x9642dc852117aa) (w 0x272428e812115b2 0x156c00a80dd1702 0x5e001800900b2 0x105409584ab0fb1))) (q (q (w 0xadc159803d0e4a 0x1b14432816d056a 0x352461f80050b06 0x1dec3ed85c109e2) (w 0x5c00a8c9900ee 0x24a2002c00f0006 0x14ac20584c70676 0x3cc12e803d0c56)) (q (w 0xacc34286350d8a 0x176c61f8d49056a 0x56038824b0b06 0x33c1e084f1082d) (w 0x32ac00a87fb0f22 0x17041c780670142 0x3c001800909e2 0x23ba00bc0050782))))) (q (q (q (q (w 0x5c0028003039e 0x2dfc15c80148043 0xf04007800309e2 0x840338017000a) (w 0x1ffc1428b8c802b 0x30fc30986590572 0x19c0678015075e 0x3c00280170042)) (q (w 0x31cc002c0030012 0x20f43bf8a12801f 0x1d641fc800f12c6 0x560018009000a) (w 0x19c3b888a90035 0xf0407d8cab0f4a 0x141fc8015001e 0xc27880090a6a))) (q (q (w 0x1652980e48007 0x15b2001c0390005 0x2a9440240098022 0x232007c4eb09da) (w 0x34c00140118732 0x167c00284e6802b 0x290c41b40058a3a 0x601c8000802f)) (q (w 0xc006809b027d 0x1514014401b8046 0x254c593802709ce 0x12c43088db0796) (w 0xb407b84b104c2 0x33f441b8a6902f2 0x94c2038599065e 0xef407240218006)))) (q (q (q (w 0xa013c3f51392 0xbcc5e44029830a 0xbe043854f0466 0x208c1ab826f0295) (w 0xd442c78595033a 0x293c28584d7065e 0x1a1433c840703b2 0xd62e386d10bb6)) (q (w 0x21c4aa80570099 0x340bc802f1822 0x163c2d28ad8806f 0x101c00689ab09ae) (w 0x171c36880290ec6 0xda01fc00304a6 0xd40de81bb0066 0x29a43b28755001a))) (q (q (w 0xfc3b18cfd106e 0x94c617850f00ea 0x1d7c4c380150496 0xa4001876b02ba) (w 0x298401282668067 0x224c1198061005e 0xcc01580870102 0x20dc5348179007e)) (q (w 0x54617850f19fa 0x1dac12589870006 0x5343b740158052 0x261c0018253002a) (w 0x1d8a00ac0390052 0x94c08880231556 0x139c52e80168047 0x5e00188370036))))))) (q (q (q (q (q (q (w 0x2e9c1af8a61020d 0x236c0458663015a 0x2e42588861086e 0x29a40bc802d0042) (w 0x1d8c0018cfd106e 0x125200dc029002e 0x3442028083070a 0xcbc22985930192)) (q (w 0x139c3b4807f164e 0x29a43aa815d0036 0x176c3478685031a 0xa400b8763080e) (w 0x5e01c800304a6 0x5c01c80290b55 0x8c0004015802a 0xa40018001906e))) (q (q (w 0xe46594015802a 0x1600680050ede 0x33f400280270b55 0xa4001801514d2) (w 0xc01480010072 0x10ac36c40018076 0x2cc61f40038002 0x3603b842c800b)) (q (w 0x1d6200ac55906e5 0xe40068719056e 0x2a9c5c7400d8076 0x107440c882b08aa) (w 0x58200bc0011956 0x5c21f80410d12 0xe40ac80010072 0x37c57d4017801a)))) (q (q (q (w 0x1142198007091a 0x20ac61140078002 0x1c21f80410f5e 0xb8440c80db152e) (w 0x3400080391102 0x5fc5934007802e 0x294647833f144e 0xe427087c30b6a)) (q (w 0xd341f940178002 0x4405280130dc6 0x4270801700f2 0xe400381588023) (w 0x1ebc0238c3a800f 0x4e000855b1322 0x222405b801d04bd 0x19ca00bc55b0a62))) (q (q (w 0xfc447d81530082 0x440008013002e 0x5e15e800c8027 0x1442ac87930145) (w 0x1c00b84e30b62 0x5e01c81590002 0x3ec1a4882b07a5 0x167200ec00d0037)) (q (w 0x16c447d8a8f0e76 0x7427181870002 0x1c0068001002e 0x1c0008014800f) (w 0xec67e803902b2 0x160008004800f 0x2062001c0110005 0x1c108800d8002))))) (q (q (q (q (w 0x5421585aa802b 0x137a00bc0391956 0x29bc64c401d8132 0x36c2b087af05d2) (w 0x4006846514c2 0x129401e4021800e 0x11a4233800f01e6 0xacc36289cd0c62)) (q (w 0x3524346818f056a 0x72011c4f10b06 0x18bc31985f10bea 0xa00ec0cf0002) (w 0xd9402740038042 0x13f441e832f1082 0x2cc03286ab0e2a 0x4003881117f6))) (q (q (w 0x5cc03984d70572 0x2172012c001000e 0x18bc35384fd065e 0xae44088bfb10d2) (w 0x17426b8c3903ee 0x9405c831d00e6 0xc01080070002 0x7403440258496)) (q (w 0x2024408879917f6 0x14d401280670572 0x21200ec0210006 0x14d400e87710f4e) (w 0x842d580210006 0xe01c802116fe 0x3404b882b0fd9 0x156c00082e10f5e)))) (q (q (q (w 0x400880ee801b 0x760068c188023 0x7600e82b918e5 0x8603281830e29) (w 0xb0466d821700f5 0x23ec3f684d3058a 0x439e815b0962 0x963d38771001a)) (q (w 0x33ec17488d302a5 0x22a4008802502aa 0x1bfa009c00d0026 0x4c121824918ca) (w 0x156c00e80210572 0xc00680170022 0xe4001800d0b56 0x1c00082748007))) (q (q (w 0x16ac0c28002801b 0xe40018837001a 0x20640378a608007 0x3628e80070002) (w 0x14c3d783bd0255 0x242ac8ac5110a 0x260018001000e 0x1cd402481ef0015)) (q (w 0x2e27180070002 0x54005800d0011 0xaf418e40098006 0x2dfc0118cd88017) (w 0x2c0338a3700ee 0x400f400b8012 0xf3a006c00b0012 0x1324038806b10e6)))))) (q (q (q (q (w 0x6c03388a90b8e 0xf5c58683e707ca 0x1eb400687a50872 0x2c3b887a70f62) (w 0x82448b400b8012 0x2c004807719b2 0x6c004842a801b 0x1ffc1b881e28023)) (q (w 0x10ac2ed85f50572 0x24006801100ce 0x6c639400d8016 0x2c000800d0062) (w 0x1402a83e28017 0xad440882b300d6 0x228400780f30572 0x1b140008173030e))) (q (q (w 0x1634686311a92 0x19c06780b30849 0xc0008c3f000a 0x109a002c0090016) (w 0x312c5bd84710aaa 0xe9416282c10286 0x31cc0c3804f00a2 0x138c00380010b62)) (q (w 0x1ec43d587a70ee2 0x646a486c50f52 0x240058003000a 0x61401c80090b56) (w 0xec01c80090b56 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h7 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z1038 23),Z2065,Z3424⟩,⟨(R Z401 u71 71),Z1280,Z2257,Z3719⟩,⟨Z593,(R u126 Z1545 126),Z2624,Z3902⟩,⟨(R u48 Z784 48),Z1866,(R (R Z2906 u119 119) u128 128),Z3996⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1088 18),(R Z2112 u97 97),Z3498⟩,⟨(R u65 Z447 65),(R Z1337 u92 92),(R u110 Z2311 110),Z3773⟩,⟨Z633,(R u34 Z1719 34),Z2680,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1901 u97 97),(R (R Z2961 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u110 (R u98 Z2160 98) 110),Z3586⟩,⟨Z519,(R u32 (R u28 Z1407 28) 32),(R u63 Z2396 63),Z3817⟩,⟨Z658,Z1779,Z2732,Z3947⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1958,Z3071,Z4061⟩⟩,⟨⟨Z288,Z1235,(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨Z545,Z1478,Z2525,Z3866⟩,⟨(R u110 Z707 110),(R u34 Z1811 34),(R u126 Z2787 126),Z3970⟩,⟨(R u18 Z974 18),(R u48 Z2019 48),Z3317,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z2077,Z3458⟩,⟨Z406,Z1288,Z2269,Z3726⟩,⟨(R Z614 u92 92),(R u127 (R u95 Z1595 95) 127),(R (R Z2642 u119 119) u123 123),Z3908⟩,⟨(R u32 Z791 32),Z1875,(R Z2911 u128 128),Z4005⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1103 82),Z2117,Z3524⟩,⟨Z455,(R u28 Z1349 28),(R u110 Z2362 110),Z3789⟩,⟨Z639,(R u98 Z1736 98),Z2691,Z3930⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2969,Z4044⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R u23 Z1190 23) 32),Z2174,Z3595⟩,⟨Z528,(R u28 Z1418 28),(R u63 Z2402 63),Z3830⟩,⟨Z664,Z1789,(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R u23 Z934 23),Z1985,Z3111,Z4081⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),Z1245,(R u48 Z2228 48),Z3649⟩,⟨Z551,Z1500,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z724,(R u98 Z1828 98),(R u126 Z2794 126),Z3976⟩,⟨(R u82 Z997 82),(R u48 Z2031 48),Z3323,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4156,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1070 u87 87),Z2093,Z3465⟩,⟨(R u1 Z421 1),(R u28 (R u18 Z1299 18) 28),Z2276,Z3756⟩,⟨Z618,(R u32 (R u28 Z1618 28) 32),Z2652,Z3914⟩,⟨(R u48 (R u32 Z796 32) 48),Z1886,(R (R Z2934 u59 59) u61 61),Z4009⟩⟩,⟨⟨Z176,(R u82 Z1113 82),(R u34 Z2132 34),Z3540⟩,⟨Z497,(R (R Z1391 u92 92) u123 123),(R u126 (R u110 Z2374 110) 126),Z3800⟩,⟨Z648,Z1752,(R Z2697 u114 114),Z3936⟩,⟨(R u18 Z890 18),(R u110 (R u98 Z1936 98) 110),Z2994,Z4048⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1200 32),(R Z2195 u59 59),Z3613⟩,⟨Z532,Z1455,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3837⟩,⟨Z669,(R Z1794 u97 97),Z2753,Z3958⟩,⟨Z951,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3121 u92 92) u123 123),Z4095⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),Z1254,(R u48 Z2235 48),Z3668⟩,⟨Z557,(R u32 Z1512 32),Z2594,Z3885⟩,⟨(R u95 Z753 95),(R u98 Z1838 98),Z2872,Z3983⟩,⟨(R u82 Z1009 82),Z2043,Z3333,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4162,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1077 18),Z2102,Z3491⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),(R (R Z2300 u46 46) u61 61),Z3762⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2671,Z3919⟩,⟨Z808,Z1894,Z2948,Z4013⟩⟩,⟨⟨(R Z191 u66 66),Z1126,(R u98 Z2152 98),Z3559⟩,⟨Z512,(R u32 (R u28 Z1401 28) 32),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨Z653,Z1768,(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u126 Z3003 126),Z4055⟩⟩,⟨⟨Z276,(R (R Z1229 u87 87) u96 96),Z2211,Z3619⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),Z2499,Z3854⟩,⟨(R Z695 u46 46),(R u34 Z1800 34),(R Z2779 u62 62),Z3964⟩,⟨(R Z964 u87 87),(R u48 Z2013 48),(R u126 (R u110 Z3222 110) 126),Z4104⟩⟩,⟨⟨(R u7 Z322 7),Z1265,(R u48 Z2242 48),Z3686⟩,⟨Z562,(R u126 Z1533 126),(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z777,Z1850,(R (R Z2884 u55 55) u64 64),Z3991⟩,⟨(R u23 Z1025 23),Z2056,Z3341,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1039 23),Z2070,Z3427⟩,⟨(R Z402 u71 71),Z1282,Z2258,Z3721⟩,⟨Z600,(R u126 Z1546 126),Z2630,Z3904⟩,⟨(R u48 Z786 48),Z1867,(R (R Z2907 u119 119) u128 128),Z3997⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R Z2114 u97 97),Z3500⟩,⟨(R u65 Z449 65),Z1341,Z2320,Z3774⟩,⟨Z634,(R u34 Z1723 34),Z2681,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R u110 (R u98 Z2161 98) 110),Z3589⟩,⟨Z522,(R u32 (R u28 Z1411 28) 32),(R u63 Z2398 63),Z3823⟩,⟨Z659,Z1780,Z2736,Z3949⟩,⟨Z917,Z1959,(R u28 Z3087 28),Z4062⟩⟩,⟨⟨Z289,Z1236,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z546,Z1481,(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨(R u110 Z715 110),(R u34 Z1813 34),(R u126 Z2788 126),Z3971⟩,⟨(R u28 (R u18 Z981 18) 28),(R u48 Z2020 48),Z3318,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,Z2080,Z3460⟩,⟨(R u1 Z415 1),(R u28 (R u18 Z1290 18) 28),(R Z2270 u112 112),Z3733⟩,⟨(R Z615 u92 92),(R u127 (R u95 Z1598 95) 127),(R (R Z2645 u119 119) u123 123),Z3910⟩,⟨(R u48 Z792 48),Z1880,Z2912,Z4006⟩⟩,⟨⟨Z172,(R u82 Z1107 82),(R u34 Z2119 34),Z3531⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),(R u126 (R u110 Z2363 110) 126),Z3792⟩,⟨Z640,(R u98 Z1739 98),Z2692,Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R Z2990 u62 62),Z4045⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u23 Z1191 23) 32),Z2185,Z3596⟩,⟨Z529,Z1447,(R u48 Z2453 48),Z3831⟩,⟨Z665,Z1790,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u23 Z935 23),(R (R Z2005 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4083⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),Z1247,(R u48 Z2229 48),Z3651⟩,⟨Z554,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u7 Z726 7),(R u98 Z1829 98),Z2795,Z3977⟩,⟨(R u82 Z999 82),Z2034,Z3325,Z4118⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,(R Z1072 u87 87),Z2094,Z3467⟩,⟨(R u1 Z423 1),(R u28 (R u18 Z1302 18) 28),Z2294,Z3758⟩,⟨Z619,(R u32 Z1620 32),Z2653,Z3915⟩,⟨(R u48 (R u32 Z797 32) 48),Z1888,(R (R Z2935 u59 59) u61 61),Z4010⟩⟩,⟨⟨Z184,(R u82 Z1114 82),(R u98 Z2145 98),Z3542⟩,⟨Z498,(R u32 (R u28 Z1395 28) 32),(R u126 (R u110 Z2375 110) 126),Z3801⟩,⟨Z650,Z1763,(R Z2699 u114 114),Z3937⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z2995,Z4051⟩⟩,⟨⟨(R Z244 u71 71),(R u32 Z1202 32),(R Z2196 u59 59),Z3614⟩,⟨Z533,(R Z1468 u31 31),(R (R u48 Z2460 48) u64 64),Z3847⟩,⟨Z670,(R Z1795 u97 97),Z2756,Z3959⟩,⟨Z952,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4097⟩⟩,⟨⟨(R u7 Z318 7),Z1256,(R u48 Z2236 48),Z3670⟩,⟨Z558,(R u32 Z1514 32),Z2598,Z3886⟩,⟨(R u95 Z756 95),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3984⟩,⟨(R u82 Z1012 82),Z2044,Z3335,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2103,Z3493⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R Z2302 u61 61),Z3763⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2673,Z3920⟩,⟨Z814,Z1898,Z2958,Z4014⟩⟩,⟨⟨Z194,(R u23 (R u7 Z1132 7) 23),(R u110 (R u98 Z2154 98) 110),Z3560⟩,⟨Z513,(R u28 Z1403 28),(R u63 (R u48 Z2390 48) 63),Z3810⟩,⟨Z654,Z1769,(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u126 Z3004 126),Z4057⟩⟩,⟨⟨Z277,(R (R Z1230 u87 87) u96 96),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),Z2511,Z3858⟩,⟨(R u110 Z701 110),(R u34 Z1801 34),(R u126 Z2781 126),Z3965⟩,⟨(R Z966 u87 87),Z2014,(R u126 (R u110 Z3223 110) 126),Z4106⟩⟩,⟨⟨Z353,Z1267,Z2247,Z3689⟩,⟨Z564,Z1534,(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨(R u32 Z780 32),Z1852,Z2897,Z3993⟩,⟨(R u23 Z1027 23),(R Z2059 u112 112),Z3382,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z2074,Z3445⟩,⟨(R Z403 u71 71),Z1285,Z2259,Z3722⟩,⟨(R Z612 u92 92),(R Z1547 u96 96),Z2636,Z3906⟩,⟨(R u48 (R u32 Z787 32) 48),Z1872,(R (R Z2909 u119 119) u128 128),Z3998⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R Z2115 u97 97),Z3517⟩,⟨(R u65 Z450 65),(R u28 Z1343 28),(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),Z2682,Z3928⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z2965,Z4040⟩⟩,⟨⟨(R u1 Z212 1),(R u32 (R u23 Z1184 23) 32),(R u98 Z2163 98),Z3591⟩,⟨Z524,(R u32 (R u28 Z1412 28) 32),(R u63 Z2399 63),Z3826⟩,⟨Z660,Z1781,Z2745,Z3950⟩,⟨(R u23 Z922 23),(R u7 Z1962 7),(R u28 Z3091 28),Z4063⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),Z1239,Z2223,Z3641⟩,⟨Z547,(R u95 Z1484 95),(R (R Z2538 u97 97) u114 114),Z3875⟩,⟨(R u110 Z716 110),(R u98 Z1826 98),Z2789,Z3973⟩,⟨(R u18 Z983 18),(R u48 Z2025 48),Z3319,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,Z2083,Z3462⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R Z2271 u112 112),Z3735⟩,⟨(R Z616 u92 92),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u48 (R u32 Z793 32) 48),Z1881,Z2932,Z4007⟩⟩,⟨⟨Z173,(R u82 Z1108 82),(R u34 Z2125 34),Z3536⟩,⟨Z486,(R u95 Z1379 95),(R u110 Z2364 110),Z3793⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R Z2991 u62 62),Z4046⟩⟩,⟨⟨(R u65 Z237 65),(R u23 Z1192 23),(R Z2191 u59 59),Z3602⟩,⟨Z530,Z1452,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3833⟩,⟨Z667,Z1791,(R Z2751 u125 125),Z3956⟩,⟨(R u23 Z936 23),(R (R Z2006 u71 71) u111 111),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4091⟩⟩,⟨⟨(R u7 Z315 7),Z1248,(R u48 Z2230 48),Z3661⟩,⟨Z555,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u7 Z735 7),(R u98 Z1836 98),(R Z2802 u114 114),Z3978⟩,⟨(R u82 Z1000 82),Z2040,Z3327,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4159,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u87 87),Z2096,Z3488⟩,⟨(R u1 Z424 1),(R u28 (R u18 Z1303 18) 28),(R (R Z2297 u46 46) u61 61),Z3760⟩,⟨Z621,(R u32 (R u28 Z1623 28) 32),Z2654,Z3916⟩,⟨Z804,Z1892,(R (R Z2938 u59 59) u61 61),Z4011⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R u110 (R u98 Z2148 98) 110),Z3543⟩,⟨(R Z509 u66 66),(R u32 (R u28 Z1399 28) 32),(R (R u110 Z2377 110) u112 112),Z3803⟩,⟨Z651,Z1764,Z2700,Z3938⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u126 Z2997 126),Z4053⟩⟩,⟨⟨Z247,Z1224,Z2198,Z3617⟩,⟨Z536,(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3848⟩,⟨Z671,(R Z1796 u97 97),Z2757,Z3961⟩,⟨Z953,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3123 u92 92) u128 128),Z4099⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),Z1259,(R u48 Z2240 48),Z3680⟩,⟨Z559,(R Z1525 u62 62),Z2604,Z3895⟩,⟨(R u95 Z762 95),(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨(R Z1021 u92 92),Z2047,Z3337,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),Z2106,Z3495⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R u110 Z2307 110),Z3764⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2678,Z3921⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1899 u97 97),(R (R Z2959 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u23 (R u7 Z1135 7) 23),(R u98 Z2157 98),Z3575⟩,⟨Z517,(R u28 Z1404 28),(R u63 (R u48 Z2392 48) 63),Z3813⟩,⟨Z656,Z1777,(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z1948 98) 110),(R u126 Z3010 126),Z4059⟩⟩,⟨⟨Z282,(R (R Z1232 u87 87) u96 96),(R Z2218 u111 111),Z3632⟩,⟨Z543,(R u95 Z1474 95),Z2512,Z3860⟩,⟨(R u110 Z704 110),(R u34 Z1802 34),Z2782,Z3967⟩,⟨Z970,(R u48 Z2016 48),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4108⟩⟩,⟨⟨(R u7 Z362 7),Z1268,Z2252,Z3716⟩,⟨Z565,(R u126 Z1535 126),(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨(R u48 Z781 48),Z1854,Z2898,Z3994⟩,⟨Z1032,(R Z2063 u112 112),Z3384,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z2076,Z3456⟩,⟨(R Z404 u71 71),Z1286,Z2265,Z3725⟩,⟨Z613,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),Z3907⟩,⟨(R u48 Z790 48),Z1874,(R (R Z2910 u119 119) u128 128),Z4003⟩⟩,⟨⟨(R u65 Z130 65),Z1100,(R Z2116 u97 97),Z3521⟩,⟨(R u65 Z452 65),(R u28 Z1344 28),(R u126 (R u110 Z2361 110) 126),Z3787⟩,⟨Z638,(R u98 Z1735 98),Z2690,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2968,Z4042⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R u23 Z1187 23) 32),Z2170,Z3594⟩,⟨Z525,(R u32 (R u28 Z1413 28) 32),(R u63 Z2401 63),Z3829⟩,⟨Z663,Z1782,(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨(R u23 Z924 23),(R Z1979 u55 55),(R (R Z3092 u59 59) u64 64),Z4079⟩⟩,⟨⟨(R u7 Z309 7),Z1242,(R u48 Z2224 48),Z3644⟩,⟨Z548,(R Z1498 u125 125),(R (R Z2539 u97 97) u114 114),Z3880⟩,⟨Z718,(R u98 Z1827 98),(R u126 Z2793 126),Z3975⟩,⟨(R u28 (R u18 Z985 18) 28),(R u48 Z2028 48),Z3321,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,Z2091,Z3463⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R Z2275 u112 112),Z3739⟩,⟨(R Z617 u92 92),(R u32 (R u28 Z1617 28) 32),Z2647,Z3913⟩,⟨(R u48 Z795 48),Z1882,(R (R Z2933 u59 59) u61 61),Z4008⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R u34 Z2131 34),Z3539⟩,⟨Z489,(R u95 Z1384 95),(R u126 (R u110 Z2365 110) 126),Z3799⟩,⟨Z646,Z1746,(R Z2696 u114 114),Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),(R u126 Z2992 126),Z4047⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1197 32),(R Z2193 u59 59),Z3603⟩,⟨Z531,Z1453,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3835⟩,⟨Z668,Z1792,(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨Z941,(R (R Z2007 u71 71) u119 119),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4093⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),Z1251,Z2233,Z3665⟩,⟨Z556,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R Z747 u31 31),(R u98 Z1837 98),Z2859,Z3979⟩,⟨(R u82 Z1008 82),Z2041,Z3328,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4160,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2100,Z3489⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R (R Z2299 u46 46) u61 61),Z3761⟩,⟨Z622,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2664,Z3918⟩,⟨Z805,Z1893,Z2946,Z4012⟩⟩,⟨⟨Z187,(R u82 Z1120 82),(R u98 Z2151 98),Z3553⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1400 28) 32),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z652,Z1766,Z2710,Z3940⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z1942 98) 110),(R u126 Z2998 126),Z4054⟩⟩,⟨⟨Z275,Z1227,Z2200,Z3618⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),Z2488,Z3849⟩,⟨(R Z694 u46 46),Z1799,(R Z2778 u62 62),Z3962⟩,⟨Z963,Z2011,(R u126 (R u110 Z3220 110) 126),Z4103⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),Z1260,(R u48 Z2241 48),Z3684⟩,⟨Z560,Z1532,(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨Z1023,Z2053,Z3339,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2109,Z3496⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R u110 Z2309 110),Z3765⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z2679,Z3923⟩,⟨Z830,(R Z1900 u97 97),(R (R Z2960 u123 123) u125 125),Z4036⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u23 (R u7 Z1141 7) 23),(R u98 Z2158 98),Z3579⟩,⟨Z518,(R u32 (R u28 Z1406 28) 32),(R u63 Z2394 63),Z3816⟩,⟨Z657,Z1778,(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z1949 98) 110),(R Z3015 u114 114),Z4060⟩⟩,⟨⟨Z287,(R (R Z1233 u87 87) u96 96),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨Z544,(R u95 Z1475 95),Z2513,Z3861⟩,⟨(R u110 Z706 110),(R u34 Z1810 34),Z2783,Z3969⟩,⟨(R u28 (R u18 Z972 18) 28),Z2017,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4109⟩⟩,⟨⟨(R Z400 u71 71),Z1277,Z2253,Z3718⟩,⟨(R u28 Z581 28),(R u126 Z1536 126),Z2623,Z3901⟩,⟨(R u32 Z783 32),Z1855,Z2904,Z3995⟩,⟨(R u23 Z1037 23),Z2064,Z3417,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
