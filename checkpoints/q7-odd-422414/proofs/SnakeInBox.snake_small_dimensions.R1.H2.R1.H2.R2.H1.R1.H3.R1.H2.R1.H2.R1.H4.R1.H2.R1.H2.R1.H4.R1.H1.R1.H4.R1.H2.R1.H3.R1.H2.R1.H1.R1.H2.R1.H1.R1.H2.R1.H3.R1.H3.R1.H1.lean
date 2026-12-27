import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2539051 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 63225610018867) (lf 1777753) (lf 3342691)) (node (lf 12282224791) (lf 103366643826858) (lf 128658297356515) (lf 13825064984)) (node (lf 2214846481) (lf 5973352521) (lf 1666395641519816754) (lf 16644522042)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 3408159) (lf 90068884478223274941366282))) (node (node (lf 94568470151309) (lf 7852171315) (lf 121510733439179) (lf 3359091)) (node (lf 50031738707987) (lf 8389107741) (lf 128108608643271) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 136905641320629) (lf 119861129461846)) (node (lf 7315365933) (lf 1008921229187940496) (lf 3408175) (lf 7315365933))) (node (node (lf 113810124972175) (lf 30239992635415) (lf 139103322218715) (lf 3539325)) (node (lf 103914386186381) (lf 1441184869865881632) (lf 1925227) (lf 133051511095326)) (node (lf 127005338443943) (lf 5167996941) (lf 68727329235005) (lf 16242180210)) (node (lf 1360113478899417126) (lf 133055538430163) (lf 3473723) (lf 1360113478899417126))) (node (node (lf 7674638256168252850312) (lf 3825655833) (lf 6376054815) (lf 113259361976336)) (node (lf 10551960966121102950414) (lf 56630687948871) (lf 8389500973) (lf 113261912113206)) (node (lf 12416589993) (lf 44535523139655) (lf 3260675) (lf 16644915306)) (node (lf 3288719401) (lf 1761367) (lf 3342667) (lf 3288719401)))) (node (node (node (lf 1237135) (lf 92484965266054652776169490) (lf 123709622509769) (lf 3539303)) (node (lf 117659959279767) (lf 102816283967642) (lf 860261) (lf 827416)) (node (lf 2214797329) (lf 14564270279) (lf 134706483585203) (lf 16241279043)) (node (lf 129205167038635) (lf 44535523123217) (lf 3522847) (lf 129205167038635))) (node (node (lf 25840603766799) (lf 12416622771) (lf 120960977617098) (lf 3539315)) (node (lf 102815008792731) (lf 139100906021037) (lf 127558852591782) (lf 10603487262)) (node (lf 1482925) (lf 120410416455883) (lf 9298276040562678857908) (lf 16644751446)) (node (lf 15906218155) (lf 63228026200147) (lf 3522863) (lf 15906218155))) (node (node (lf 13892968591) (lf 1396146124410372118) (lf 139103053766861) (lf 3441023)) (node (lf 8117288054694580748428) (lf 811075) (lf 1630362445917274154) (lf 12482723875)) (node (lf 12282355879) (lf 14027432139) (lf 1711436585126035516) (lf 15436914790)) (node (lf 97318524510375) (lf 7852433491) (lf 3408193) (lf 97318524510375))) (node (node (lf 3422773267) (lf 136901614297257) (lf 15101304993) (lf 9664503824)) (node (lf 88521357582479) (lf 127007486189767) (lf 1135037413930598572) (lf 12214640694)) (node (lf 15637881001) (lf 52232104501263) (lf 3350935) (lf 15637881001)) (node (lf 3288719377) (lf 12617996333166656897094) (lf 3424599) (lf 3288719377)))) (node (node (node (lf 1630359) (lf 133602945179827) (lf 1794139) (lf 3391851)) (node (lf 32437673631771) (lf 4094124061) (lf 1908965) (lf 16912449560)) (node (lf 123156108132508) (lf 15638077641) (lf 134156727763122) (lf 15034073166)) (node (lf 128655344107691) (lf 123709085573321) (lf 3309861) (lf 128655344107691))) (node (node (lf 43432789794827) (lf 12685090997) (lf 120410617757850) (lf 3342709)) (node (lf 119857371906203) (lf 4094107697) (lf 7047274537) (lf 113260301500446)) (node (lf 1368103) (lf 119860593524939) (lf 16712016089) (lf 126458467762266)) (node (lf 12684992653) (lf 102158438002440724053245970) (lf 3359031) (lf 12684992653))) (node (node (lf 114910844559501) (lf 101167352135846) (lf 9298167940976811344076) (lf 9663873040)) (node (lf 1302559) (lf 1745097) (lf 129758144512202) (lf 15704342563)) (node (lf 3288670247) (lf 14832771277) (lf 2072825) (lf 16242221170)) (node (lf 792729753094504590) (lf 14564368595) (lf 3547567) (lf 792729753094504590))) (node (node (lf 17044108140563) (lf 33539064422427) (lf 15101206689) (lf 133050571571216)) (node (lf 87971601760398) (lf 15503794375) (lf 202317388120144) (lf 138550679928886)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 3514795) (lf 32438747504683)) (node (lf 97318524526737) (lf 119311441748167) (lf 3391835) (lf 97318524526737)))) (node (node (node (lf 2885804043) (lf 133053122248883) (lf 104575551798932480008470554) (lf 3375473)) (node (lf 50029859659795) (lf 4094074909) (lf 56631493189671) (lf 113260167282716)) (node (lf 352291) (lf 1663051) (lf 13724904574675183108148) (lf 128656685744206)) (node (lf 4094009387) (lf 123709085524113) (lf 3162411) (lf 4094009387))) (node (node (lf 10671497359) (lf 1499191) (lf 68725718605853) (lf 3219847)) (node (lf 51131384602653) (lf 175925887434800) (lf 1117020816129425608) (lf 10604027934)) (node (lf 10847144907794660253730) (lf 1679437) (lf 1121530463204868280) (lf 1835109)) (node (lf 26941189349415) (lf 133605361361107) (lf 3522871) (lf 26941189349415))) (node (node (lf 6493974569610265067656) (lf 100617260679318) (lf 6376087639) (lf 95667175669776)) (node (lf 17044242358287) (lf 1876181) (lf 129207784521898) (lf 100067235512366)) (node (lf 7046897705) (lf 14832738445) (lf 3162371) (lf 16913309820)) (node (lf 96218677297294) (lf 14832836821) (lf 3162439) (lf 96218677297294))) (node (node (lf 30238650327059) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 10603446296)) (node (lf 18144022470673) (lf 15503909063) (lf 1990771) (lf 15033909306)) (node (lf 58827831894059) (lf 936862535504150670) (lf 3490065) (lf 58827831894059)) (node (lf 97318457376912) (lf 118761685926086) (lf 3318163) (lf 97318457376912))))) (node (node (node (node (lf 1237129) (lf 32439284424723) (lf 1549287205720621080) (lf 3408231)) (node (lf 14429708439) (lf 103366643826842) (lf 133056343867619) (lf 14362001432)) (node (lf 18143888220177) (lf 7047094345) (lf 1666395641519685682) (lf 138550948364346)) (node (lf 90068884532266470469812234) (lf 5436465229) (lf 3440927) (lf 90068884532266470469812234))) (node (node (lf 112161729937549) (lf 4094107701) (lf 121510733439131) (lf 3391859)) (node (lf 50031738707979) (lf 103916399665309) (lf 127558852821190) (lf 128653330300956)) (node (lf 1417385) (lf 58829174300683) (lf 139104664576181) (lf 15034138710)) (node (lf 11879686315) (lf 1728595) (lf 3440943) (lf 11879686315))) (node (node (lf 113811198713999) (lf 1396146674501828646) (lf 123709890977949) (lf 3359103)) (node (lf 121508719730843) (lf 581699) (lf 58830516477995) (lf 16644292638)) (node (lf 12282306727) (lf 6241787981) (lf 1711436585663037532) (lf 2031840)) (node (lf 1360113478899417102) (lf 133055538446547) (lf 3522875) (lf 1360113478899417102))) (node (node (lf 1812127763) (lf 3825639449) (lf 6375989279) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 12027664488512367419458) (lf 139104127639757) (lf 117659958689846)) (node (lf 11879653513) (lf 52232104534087) (lf 3285391) (lf 138554169589866)) (node (lf 3288719401) (lf 52232641470487) (lf 3457359) (lf 3288719401)))) (node (node (node (lf 1368207) (lf 92487031301390908245950482) (lf 136904298930391) (lf 3309929)) (node (lf 48932092846103) (lf 1548349) (lf 893029) (lf 15435874328)) (node (lf 88521357631633) (lf 15638012103) (lf 133605898215603) (lf 2031683)) (node (lf 129205167055019) (lf 5436465169) (lf 3178789) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 12685058227) (lf 120960977617050) (lf 3178869)) (node (lf 120407194837147) (lf 139100906021021) (lf 127008761233574) (lf 100066161770526)) (node (lf 1876141) (lf 129206509478091) (lf 16712114409) (lf 15034171482)) (node (lf 12685025453) (lf 63228026216531) (lf 3162419) (lf 12685025453))) (node (node (lf 113811198828687) (lf 101717107957911) (lf 121510733389981) (lf 3473791)) (node (lf 8117414157133615939732) (lf 630857) (lf 1630361895557480490) (lf 13825064995)) (node (lf 127005875364007) (lf 14832738507) (lf 16980549821) (lf 15704342629)) (node (lf 97318524510351) (lf 6241853525) (lf 3473729) (lf 97318524510351))) (node (node (lf 5570256915) (lf 136351858458792) (lf 15101272273) (lf 15369109520)) (node (lf 87421577519247) (lf 13893181639) (lf 1135037413527748780) (lf 126456051843126)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 3416479) (lf 15637749897)) (node (lf 401453) (lf 12617996333166656897046) (lf 3490135) (lf 401453)))) (node (node (node (lf 1630375) (lf 133603213615283) (lf 51133398212635) (lf 3457387)) (node (lf 50029859676187) (lf 8389107771) (lf 1941733) (lf 86871887822876)) (node (lf 123156108132496) (lf 15638143177) (lf 133605831098546) (lf 13825253454)) (node (lf 128655344124075) (lf 114912858284177) (lf 3326245) (lf 128655344124075))) (node (node (lf 43433863536651) (lf 16443187381) (lf 1810525) (lf 3252619)) (node (lf 119859250954395) (lf 4094107681) (lf 13282128667113555558440) (lf 117658348077086)) (node (lf 30239724216359) (lf 128656686547147) (lf 16712016057) (lf 128657491050586)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 3408183) (lf 15906349229))) (node (node (lf 97317584773257) (lf 101167352135830) (lf 9298167940976811344028) (lf 85771570872336)) (node (lf 18144022454295) (lf 1876169) (lf 129758144512170) (lf 16241279011)) (node (lf 3825541159) (lf 15906513101) (lf 2072801) (lf 2031717)) (node (lf 96768768688294) (lf 14832804051) (lf 3178821) (lf 96768768688294))) (node (node (lf 30238650343447) (lf 1414163272303001642) (lf 1013430876934635680) (lf 16644177936)) (node (lf 87421510402190) (lf 127008023109831) (lf 202317388120112) (lf 113262180548666)) (node (lf 58827026571307) (lf 114912858300615) (lf 3547567) (lf 58827026571307)) (node (lf 97318524493969) (lf 119311441748119) (lf 3473755) (lf 97318524493969)))) (node (node (node (lf 5033287691) (lf 133053390684339) (lf 12765570287955625000986) (lf 3457393)) (node (lf 32437673615371) (lf 8389107765) (lf 1612345848116297798) (lf 119857237147676)) (node (lf 417827) (lf 50033081294923) (lf 13724936101521842143284) (lf 133054732320846)) (node (lf 7315234859) (lf 941365585509941392) (lf 3244331) (lf 7315234859))) (node (node (lf 11745239183) (lf 31339772796967) (lf 12839352759550854397980) (lf 3375485)) (node (lf 103914654638235) (lf 175925887434784) (lf 1117020816129425576) (lf 15369224222)) (node (lf 10847144912192706764834) (lf 5436448843) (lf 2072701) (lf 1876192)) (node (lf 26941189349391) (lf 133605361377491) (lf 3359035) (lf 26941189349391))) (node (node (lf 7674566190327676371080) (lf 1515577) (lf 6376087631) (lf 100065222246416)) (node (lf 10551681742394114621454) (lf 125358554317000) (lf 1941613) (lf 15033810990)) (node (lf 11879653543) (lf 15906480269) (lf 3187075) (lf 128658296356966)) (node (lf 1450033) (lf 16443449557) (lf 3211591) (lf 1450033))) (node (node (lf 47830836371475) (lf 103916399648939) (lf 106994141352965631956762658) (lf 286744)) (node (lf 2214846493) (lf 5436416071) (lf 64329148555347) (lf 12483076154)) (node (lf 58827026554891) (lf 114363102478478) (lf 3244315) (lf 58827026554891)) (node (lf 97318323159184) (lf 118761685926038) (lf 3514795) (lf 97318323159184))))) (node (node (node (node (lf 1368201) (lf 63225878470707) (lf 123709622509781) (lf 3424615)) (node (lf 118209782210711) (lf 103366643761306) (lf 133056612303075) (lf 14630469656)) (node (lf 2214830105) (lf 7047159881) (lf 1666395090623021106) (lf 1835075)) (node (lf 102816082665643) (lf 44535523155985) (lf 3473695) (lf 102816082665643))) (node (node (lf 112161730035853) (lf 7852204085) (lf 121510733373595) (lf 3424627)) (node (lf 85232590831888008332066826) (lf 139100906021045) (lf 127558852821158) (lf 16644276252)) (node (lf 1482921) (lf 58829979607051) (lf 9150688575524852891828) (lf 14362124374)) (node (lf 12684992683) (lf 50033618231379) (lf 3457327) (lf 12684992683))) (node (node (lf 11745353871) (lf 1396146674501828630) (lf 139103053766869) (lf 3383707)) (node (lf 121508719763613) (lf 614467) (lf 1630362445917470794) (lf 138549069316126)) (node (lf 127005875314855) (lf 7315529805) (lf 1711436585663037500) (lf 16913268860)) (node (lf 1360113478899384334) (lf 5973385299) (lf 3350935) (lf 1360113478899384334))) (node (node (lf 3422740499) (lf 3825541145) (lf 15101305049) (lf 119856431841296)) (node (lf 88521357615255) (lf 12027736546106405347394) (lf 139104127639725) (lf 119858981978166)) (node (lf 15637815465) (lf 43435743043599) (lf 3293443) (lf 16644980850)) (node (lf 3288719377) (lf 47834326425623) (lf 3490127) (lf 3288719377)))) (node (node (node (lf 1630351) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3342697)) (node (lf 48932092911641) (lf 4094124085) (lf 958565) (lf 15704342552)) (node (lf 123705863954589) (lf 13490512009) (lf 134156727894226) (lf 117661569302606)) (node (lf 102266259734699) (lf 123709085573325) (lf 3227941) (lf 102266259734699))) (node (node (lf 43433863553039) (lf 12148170901) (lf 120960977551514) (lf 3277173)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 1908841) (lf 102265185058846)) (node (lf 1876149) (lf 129207314784459) (lf 16712114361) (lf 14630559834)) (node (lf 11879686285) (lf 50033618214931) (lf 3277107) (lf 11879686285))) (node (node (lf 1187857) (lf 100617327796375) (lf 123709890928797) (lf 3506559)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 130307900137643) (lf 1835043)) (node (lf 15503581351) (lf 15906480331) (lf 1139544861982818492) (lf 15705350250)) (node (lf 97318524477583) (lf 7852466261) (lf 3506497) (lf 97318524477583))) (node (node (lf 14228553877) (lf 1531963) (lf 123709622460577) (lf 126453501706256)) (node (lf 87971601793174) (lf 127008023060679) (lf 7315726385) (lf 128655075131446)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 3449251) (lf 8560118009301034123400)) (node (lf 401449) (lf 12617996333166656798742) (lf 3178841) (lf 401449)))) (node (node (node (lf 891803995751956616) (lf 133603213631667) (lf 50033349713947) (lf 3539307)) (node (lf 50031738724379) (lf 68723570860085) (lf 2007269) (lf 10469269532)) (node (lf 123156108116112) (lf 15638012041) (lf 2007157) (lf 15369617486)) (node (lf 1417261) (lf 123709085573265) (lf 3162407) (lf 1417261))) (node (node (lf 43433863667727) (lf 16443220149) (lf 68725718605909) (lf 3449251)) (node (lf 119859250970779) (lf 4094042145) (lf 136904835915977) (lf 119857371365406)) (node (lf 56628003282983) (lf 128657491853515) (lf 16711884985) (lf 16644784218)) (node (lf 15906218125) (lf 120410953392339) (lf 3424567) (lf 15906218125))) (node (node (lf 114910844559497) (lf 828762948696850582) (lf 9298167940976811278492) (lf 86871082516496)) (node (lf 18144022454287) (lf 1745101) (lf 1062978719843958954) (lf 2031651)) (node (lf 3825606697) (lf 14027432077) (lf 2040033) (lf 2031845)) (node (lf 96768768688270) (lf 16443416787) (lf 3293509) (lf 96768768688270))) (node (node (lf 47830836387863) (lf 1414163272303001626) (lf 1859683) (lf 138548129792016)) (node (lf 1318945) (lf 14430101703) (lf 202317387923504) (lf 117660227125306)) (node (lf 58827831877675) (lf 114912858300559) (lf 3383707) (lf 58827831877675)) (node (lf 97318457409704) (lf 119311441649815) (lf 3490139) (lf 97318457409704)))) (node (node (node (lf 2885902347) (lf 1482805) (lf 12765570287955624935450) (lf 3482023)) (node (lf 50029859659787) (lf 4094009373) (lf 1612345848116297766) (lf 15033663516)) (node (lf 811043) (lf 58829174317131) (lf 139104933028083) (lf 16644685902)) (node (lf 4094042157) (lf 1008921229322190992) (lf 3309867) (lf 4094042157))) (node (node (lf 13892722831) (lf 31339772796951) (lf 123709890978005) (lf 3391869)) (node (lf 121506840682651) (lf 175925887369248) (lf 1049465172316979368) (lf 126454441230366)) (node (lf 100617059377319) (lf 6241755211) (lf 68727329366109) (lf 15436873830)) (node (lf 26941189316623) (lf 119861130461395) (lf 3391803) (lf 26941189316623))) (node (node (lf 7674638247921714299016) (lf 3825655861) (lf 6376087583) (lf 102264245534736)) (node (lf 10551960966121102983190) (lf 1630279) (lf 8389501035) (lf 16644423726)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 3195139) (lf 16644882534)) (node (lf 3288719405) (lf 16443482325) (lf 3293511) (lf 3288719405))) (node (node (lf 47832446984211) (lf 103916399648923) (lf 106994141370980030466244642) (lf 12214255640)) (node (lf 18144022437905) (lf 5973286983) (lf 64329148555315) (lf 126456320278586)) (node (lf 58827831861259) (lf 114363102445710) (lf 3277083) (lf 58827831861259)) (node (lf 1466419) (lf 118761685827734) (lf 3162467) (lf 1466419))))) (node (node (node (node (lf 1630345) (lf 63225610002451) (lf 136903762043093) (lf 3457383)) (node (lf 14429905047) (lf 846779546229620890) (lf 827491) (lf 1835032)) (node (lf 2214830097) (lf 14027399367) (lf 134706483716307) (lf 15704342595)) (node (lf 129204361732267) (lf 5436465225) (lf 3490079) (lf 129204361732267))) (node (node (lf 1171471) (lf 7852236853) (lf 120410684874907) (lf 3473779)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 9298262528114529304756) (lf 128657222615126)) (node (lf 11611234445) (lf 63227757764691) (lf 3506479) (lf 11611234445))) (node (node (lf 13892837519) (lf 1396146674501730326) (lf 121510733455517) (lf 3408255)) (node (lf 6936696433977169445004) (lf 680003) (lf 1630362445917470762) (lf 12214255651)) (node (lf 15503532199) (lf 7315628109) (lf 1711436585662906428) (lf 15435874405)) (node (lf 1360112928808026126) (lf 6241820755) (lf 3375425) (lf 1360112928808026126))) (node (node (lf 5570224147) (lf 136901614297269) (lf 15101305041) (lf 15033565200)) (node (lf 88521357615247) (lf 118211393167559) (lf 130307900154029) (lf 15033876534)) (node (lf 12416524425) (lf 52232104534031) (lf 3326211) (lf 16913465468)) (node (lf 401455) (lf 52232641372183) (lf 3342675) (lf 401455)))) (node (node (node (lf 1368215) (lf 102816619602099) (lf 1117015867454554312) (lf 3359083)) (node (lf 1269787) (lf 4094124077) (lf 1876195) (lf 2031640)) (node (lf 123705863954577) (lf 14564335817) (lf 134156727894194) (lf 119860592590926)) (node (lf 128654538801323) (lf 114912858316945) (lf 3260709) (lf 128654538801323))) (node (node (lf 25840603750411) (lf 16443154611) (lf 990912328639266970) (lf 3309941)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 7047274569) (lf 10603749406)) (node (lf 125356406571176) (lf 129207314800843) (lf 136905641107641) (lf 15369715802)) (node (lf 15906250925) (lf 63227757748243) (lf 3309875) (lf 15906250925))) (node (node (lf 82209907429036952849055752) (lf 828762948696850582) (lf 123709890863261) (lf 3539327)) (node (lf 8117414155484147122316) (lf 1679561) (lf 129207851638955) (lf 15435874339)) (node (lf 15503646887) (lf 13758980237) (lf 3129438) (lf 16241279077)) (node (lf 96218744414351) (lf 7852499029) (lf 3522881) (lf 96218744414351))) (node (node (lf 1237015) (lf 33539064487963) (lf 15101272225) (lf 128652524994576)) (node (lf 87971601793166) (lf 14430052551) (lf 7047094321) (lf 16644489270)) (node (lf 1400875) (lf 12322848423588720590862) (lf 3482023) (lf 1400875)) (node (lf 401425) (lf 12617996332616565440534) (lf 3359067) (lf 401425)))) (node (node (node (lf 1812062219) (lf 102266796671155) (lf 12765570287955625001034) (lf 3285391)) (node (lf 32437673615379) (lf 68723570860061) (lf 1892455) (lf 102265050841116)) (node (lf 319523) (lf 8560262142083443769480) (lf 68727329415253) (lf 126457662455886)) (node (lf 3288703019) (lf 123709085556881) (lf 3309863) (lf 3288703019))) (node (node (lf 9961593097067841052682) (lf 9002857885867424759956) (lf 68725718605901) (lf 3187075)) (node (lf 1286173) (lf 3825606689) (lf 136904835915945) (lf 15033679902)) (node (lf 56628540203047) (lf 128657491869899) (lf 136904835801273) (lf 138553095848026)) (node (lf 1433647) (lf 133605092925651) (lf 3473719) (lf 1433647))) (node (node (lf 114910844690577) (lf 101167352037526) (lf 9298154428528259072156) (lf 9663963152)) (node (lf 18144022421519) (lf 1876173) (lf 129758144315562) (lf 16912449571)) (node (lf 3825541129) (lf 15906611405) (lf 16913465568) (lf 16912449637)) (node (lf 96768768655502) (lf 14295916693) (lf 3342661) (lf 96768768655502))) (node (node (lf 47832447000599) (lf 1414163272302936090) (lf 63229100089443) (lf 10469212184)) (node (lf 18144022470681) (lf 15503843527) (lf 202317119488048) (lf 119859250413626)) (node (lf 32438747488267) (lf 114363102478534) (lf 3211535) (lf 32438747488267)) (node (lf 97318457409680) (lf 118211661586583) (lf 3342685) (lf 97318457409680)))) (node (node (node (lf 5033385995) (lf 3825639475) (lf 12765570287405265141786) (lf 3539313)) (node (lf 50031738740763) (lf 8389107757) (lf 1612345298024710182) (lf 10469810204)) (node (lf 368681) (lf 58829979639883) (lf 136905641320661) (lf 138552290541646)) (node (lf 7315267629) (lf 1008921229322158224) (lf 3359023) (lf 7315267629))) (node (node (lf 96217938927759) (lf 31339772698647) (lf 123709890977997) (lf 3416479)) (node (lf 121506572230805) (lf 175925618933792) (lf 1117020815994978472) (lf 128653464518686)) (node (lf 11745435815) (lf 7315497035) (lf 68727329366077) (lf 15705309290)) (node (lf 25841409253391) (lf 133055269994707) (lf 3440955) (lf 25841409253391))) (node (node (lf 7674638256168252850316) (lf 3825655849) (lf 6376054863) (lf 9664225296)) (node (lf 10551960966121102983182) (lf 47834058006599) (lf 68726792478765) (lf 102266795671606)) (node (lf 15637749927) (lf 1695823) (lf 3227907) (lf 138553901154406)) (node (lf 3288719405) (lf 14832803989) (lf 3244363) (lf 3288719405))) (node (node (lf 47832447049751) (lf 102816351084699) (lf 133606435250403) (lf 12482723864)) (node (lf 2214846489) (lf 7047028807) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 113813011087502) (lf 3359007) (lf 90067113590792198824411146)) (node (lf 32439284441139) (lf 118211594469526) (lf 3309923) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da633381e90db5 0x19660f781e70cb1 0xdea3b5c30f05b5 0x19ca3b6c37f060e) (w 0x19142bf476f83de 0x3743b8c5c70aff 0x1dd631a85a28ee7 0x3723bbc6450b8d)) (q (w 0x15cc2e74779813e 0xafc2b885cc8b9f 0x7bc15f45cd8b0e 0x1df604f86f88ef7) (w 0x1d0a3bfc47f0945 0x1e0e2a987818aa2 0xdf43c2c00907f9 0x1e262a987428f0f))) (q (q (w 0x153a3c5c6450b3d 0x1e3e2b8878d8c9a 0x1e4e07087918b0e 0x1e562ba86430a9d) (w 0x181a2ddc6450b75 0x1e6624f87978ade 0x167a3cdc00b06f9 0x241bf459f8eee)) (q (w 0x1e7e19784288f3b 0x10a23d0c15f097d 0x241be47a38776 0x1e9e1a4876a8f4b) (w 0x191430c47a986fa 0xb6a3d6c6430f57 0x3c21c7c38f0726 0x15cc2c447af8022)))) (q (q (q (w 0x15e62fd85788b13 0x5243d8c18b03b1 0x1ed609b81c08f67 0x95a3dbc21504a5) (w 0x1243d947b98292 0x1eee3c586188f67 0xafa3dec2150501 0x18742c247bf83ce)) (q (w 0x1bc12947c18b4a 0x1c8c22c872a8f87 0x1f1e04f80de8f8b 0x9423d4c7a906fd) (w 0x1f260a284a902d2 0x1f2e395845d0d6d 0x199a3e6c1790385 0x53425447cf8202))) (q (q (w 0x1f4e1ca837c8fa3 0x16aa3eac10f01e1 0x484105858b0c6e 0x16ae04280f28417) (w 0x14a23ebc2930571 0xc3c1fe47d98466 0x16ec2e347db860e 0x1e9e1e887a68fbb)) (q (w 0x3823efc14b0949 0x3ba3f0c2bd0ee2 0x18742f147e38096 0x17962fd85e48bc7) (w 0x15b42da45a78b4e 0x1f9e32285ee8fcb 0x16043f4c63f0b79 0x1be415587448fd7))))) (q (q (q (q (w 0xb342b485d68fdb 0xe4416d47ef8b26 0x19242a747f1887e 0x1124194842c8c93) (w 0x1fd62b785a48fe7 0x1c8a3fbc5cb038a 0x96c12347f988be 0x1ff61c682da8ff7)) (q (w 0x171c2d8c6450b61 0x9d2400c2470fff 0x122c262480383fa 0x18d42f44805890e) (w 0x160e3f285828bd3 0x153c2d2861d0c95 0x16a2403c1c50b4b 0x52c12c45a98ae6))) (q (q (w 0x112622482da9013 0x161a405c63f0c79 0x12c0ea45718ae2 0x8342b185ac8b0f) (w 0x174c16645638b1e 0x1d663ac812e901b 0x15a609085690b25 0x143a2c9c4610d6d)) (q (w 0x2bc079480f892a 0x204e0c584d69023 0x16ca40ac04b01e5 0x92413a85b38fd2) (w 0x206623f84d2902f 0x17c240dc7f70579 0x1dd42da481d8c7e 0x1dd60a581d88b6b)))) (q (q (q (w 0x207e14982910d4d 0x153c15e87770c85 0x1a82410c2a10c87 0x1d8a411c6fd0522) (w 0x1cd2351c6a30542 0x1c72412c6c308ba 0x1ca2413c6c308c6 0x382414c6c308c2)) (q (w 0x164c391482b8b9a 0x20b623b86be8b27 0x1d04417c4770e7d 0x123c24a850c9063) (w 0x7143e080e09067 0x19362fd864c906b 0xdfc18783490741 0x15bc30d483786fa))) (q (q (w 0x1d1421c872a9073 0xb541d0483b8d3a 0x1914307483d85a2 0x210617b837c907f) (w 0xafa421c1e5057d 0x10c23fbc1e50fee 0x211e18c88458746 0xcd2312c6350c49)) (q (w 0x1eac30748498692 0x188632286208f57 0x183a322c2f506f9 0xd2c199460f8eee) (w 0x523bbc42b0862 0x4dc398484b85ea 0x4dc3fb484d8dca 0x8a41188282909f)))))) (q (q (q (q (q (w 0x214e3ee827490a3 0x16d40e348558576 0x1c4422d872a90af 0x216e31b855890b3) (w 0x217609080010b16 0x188a42fc17302f6 0x18fc30148618c7e 0xf9c282849f0c46)) (q (w 0x167c15e43e387c6 0x156400043e78386 0x441be45598ab6 0x188e2d982488ab7) (w 0x16820c8c1a30321 0x1a3a431c5bd0c7e 0x1f7413b486584c2 0x1c040bc86dc8fbb))) (q (q (w 0x21a6102827890cf 0x170a435c137038d 0x4dc24f45738ae6 0x120e24784828b87) (w 0x16da436c04701e1 0xcbc1bf45b78ade 0x1f14197871090df 0x15bc2e548718ff2)) (q (w 0x1c4423186b68adf 0x21d63e5832f10e7 0x215243bc16f03b1 0x62c0ea48798522) (w 0x15be2b7861a90f7 0x21e22d9c5b30485 0x984343461b840a 0x10a4222844890fb)))) (q (q (q (w 0x11263fc8710888b 0xaec43fc7ff0489 0x184e30e86129103 0x18760d281ab03a9) (w 0x181a441c15b03a9 0x16de24f82430b6e 0x1842303c20504e9 0x15cc13948858c7e)) (q (w 0x1eee3dd81c2910f 0x1a1a444c04710b1 0x10f43f8488b80ee 0x223626e85488fe3) (w 0x3ca447c47106f9 0x127a448c047001e 0x184430284cb06c6 0x16842d1856b0ada))) (q (q (w 0xd8e23b8179038e 0x13d22b5c46f01e1 0x18d4302456d89ba 0x181623780ec8b47) (w 0x10b2308c2f306fd 0x10fc16d4635887e 0x225621f84289127 0x3c44bc01307fd)) (q (w 0x2c00983789133 0x227600983fc9137 0x7ea44fc34b0855 0x1e9c1fe48a18252) (w 0x101420482da8f4f 0x229617a83fe9147 0x9aa453c1fd04b1 0xf4c16d48a98246))))) (q (q (q (q (w 0x22b621e88929157 0x7de0fc812303ed 0xfe20fcc46901dd 0x184c264437386e6) (w 0x1ff61c887fc915f 0xdfa458c7bb09e9 0x116c39748b38096 0x18ec2a448b58e2a)) (q (w 0x216c2e945758aea 0x21722e9c2cd0002 0x1cd242dc1ff0406 0x96245bc71d08b6) (w 0x85414448b9842a 0x1fbe3f781209177 0x120245ec1370d15 0xb5422a4481891e))) (q (q (w 0xf74286445388a6 0x11561dc842b07bb 0xa44429c8530579 0x23061978376917f) (w 0x1ffe12287ff057d 0x19622b1c5630241 0x10c2461c1db03aa 0x1d406e489f913e)) (q (w 0x85428948c588c2 0x232631f8580918f 0x105c465c81d0c8d 0xc842e948cd8a9e) (w 0xc1c254431b8636 0xccc21443218622 0x234615082ba919f 0x142611785090a49)))) (q (q (q (w 0x17ba292c0af0505 0x131220bc4170aea 0x23242f8457589ba 0x17c604880dc8bdf) (w 0x19da464c7810e89 0xffa07cc65101f2 0x220c0ec48d385e6 0x235627184d09107)) (q (w 0x3ca46bc2150a1d 0x2ac07748d98102 0x2376145828491b7 0x19362a7864d0bd5) (w 0x153a46fc7910ef1 0x18fc32348e18c8e 0x150c31ec54f0c7a 0x175e2eb82cc8c8f))) (q (q (w 0x238e25180130949 0x153a3c7c78f0be9 0x3d4076464b8c96 0x17ae2fd85ea91cb) (w 0x153c13c85730c9d 0x16e62e885b884f3 0x17462a782450c9e 0x239e1fc801107f5)) (q (w 0xdda474c5550db9 0x1e72475c37b001a 0x3ca476c8a505ea 0x16e412448ef8022) (w 0x23ce008825691e3 0x18fc47048f58026 0x94400782528c7f 0x23e603f80dc91ef))))))) (q (q (q (q (q (q (w 0x3c23d6c7ad0a9d 0x58412b48fb8072 0x23fe008825891fb 0x143a480c1450949) (w 0x12aa481c5210422 0x1e84255490585ee 0x18fc2de47a18946 0x23aa31fc2770b7b)) (q (w 0x241e16d87fd0656 0xb3244ac32d1129 0x11d428642cd8baa 0x144c11785288bab) (w 0x17ec2fa49098a1a 0x17ee03f82448beb 0x1342485c40511cd 0x16f413a490d8662))) (q (q (w 0x243e047841a8b7b 0x232e2a788cb0835 0x632488c43d0f3d 0xfe2489c27b034a) (w 0xac06f491585e6 0x246613082be922f 0x1f62293c4950a4d 0x125429447d9892a)) (q (w 0x12ee24884ba8a53 0x12f225cc4910971 0x124425f44bd8922 0x13ae24984ea897f) (w 0x1f2a274c49309d1 0x125428448899112 0x60608c81808a13 0x60a193c2c5064d)))) (q (q (q (w 0x122425941838232 0x146e246851a8967 0x83228cc48d0a31 0x46c104420d8236) (w 0xece16383b28413 0x5fa163c2c70761 0x45c09d417f8232 0x4e608b81388277)) (q (w 0xb8a172c2c305c9 0x47423d42e38586 0x11e608e84788763 0x1de223dc11d08f9) (w 0x46c105447d88ba 0x1de608c885e8417 0x218dc2c50635 0x159c00045658aca))) (q (q (w 0x15762ae80008acf 0x22afc55f0001 0x162c09040018ac2 0x162e2c681208ac3) (w 0x4822c6c58f0241 0x193c2a741218b22 0x163e31b85fc8a9f 0x16522c8c6370bb1)) (q (w 0x18dc2cc45958c6e 0x157631c855c8b33 0x162a2afc6330abd 0x185c000458b8c66) (w 0x163630b858c8003 0x15922ecc5f90bb9 0x17e416645658bf2 0x159e2e28566859b))))) (q (q (q (q (w 0x11e21d8c2c90761 0xb2423d44798592 0xec624383b088f7 0x11ea23cc48708f1) (w 0x123c242447b890e 0x14261ea8508890b 0xdc22e2c46111f1 0x178c20f83ef01b2)) (q (w 0x1924325881d0bd2 0xbe41de45dd91c2 0x17f614882ba8bf3 0x63a30bc31f1199) (w 0xa241418633834a 0x18e63ca85c68c6f 0x16ba327c7ad09e9 0xca4475485f8aca))) (q (q (w 0xf761e983dc919b 0xf5628783d50a25 0x23e6070807b0acd 0xdfa48dc29f0ad1) (w 0xb7c2e9491d85ee 0x1eb63d684f0923f 0x12fa2eac3a30ba9 0x159c2f3492182d2)) (q (w 0x24961d185109247 0x1fba493c79101b9 0x137432747ef82ea 0x24a61a484288c9f) (w 0xaea495c2f907fd 0xc7c20b492d8b9e 0x18e415d441789ba 0x19042e782c0925f)))) (q (q (q (w 0x190602380ee8583 0x1364498c1a909d5 0x1f0a49ac4d11267 0xb7c18d47c383fa) (w 0x24e6197842c926f 0x3c249dc01106fd 0x204078493d8106 0x25062ad80f0927f)) (q (w 0x250e18c808f0859 0x190a49ac32f1269 0x15bc27b49458526 0x341ff4947857e) (w 0x252e23a85049293 0x24224a6c3c107f1 0x11fc268494f88fe 0x254e291850e92a3))) (q (q (w 0x3ba4aac23d0411 0x21c49549578072 0xd1c19e84c49257 0xd1e1dd88e6867b) (w 0xfe2306c5690c19 0xc2c252495985da 0x8d4294495b8956 0x257617c83fc846b)) (q (w 0xa144afc22b0431 0xbbc16d49618512 0x148c109850e92c7 0x25962e382be8a47) (w 0x10b24b3c2e107d1 0x85412849698666 0x25b612d82ba92d7 0x111e225844705b5)))))) (q (q (q (q (q (w 0x134426c83571261 0x162c2cd81808897 0x24c604183fc8b37 0x86a4b7c2ef07f9) (w 0x25c612c82570452 0xfba4b9c081029e 0xb6a4bac3af00f6 0x6324bbc40d080e)) (q (w 0x25e626884d909ce 0x1daa4bdc08712b9 0x10a23b5c3d906a2 0xa4c15d497d877e) (w 0x260614982bc92ff 0xa0246ac32d11a9 0x159c2f049838432 0x15842cc817e930b))) (q (q (w 0x192431284fe930f 0x262e23a84d29313 0x193632683ab12cd 0x10a24b3c47f11c5) (w 0xb6a4c6c357069a 0x854141498f86a2 0x148410985109323 0x265610a88f69327)) (q (w 0x265e020810b01dd 0x3ba4ccc2f30945 0xcac16d499b8082 0x6a60d4818c933b) (w 0xdda3c3c2f50f0d 0x7b42b4499f85d2 0x1fc07049a183d6 0x269610f820a9347)))) (q (q (q (w 0x14624d3c04701e5 0xf34166c2cd0c5e 0x147c2864227844e 0x89c2a143cd876e) (w 0xfc41bb42278a92 0x150e19583768a3f 0x22aa4d4c31906fd 0x16b410448ab8696)) (q (w 0x16b60fe85048413 0x12a24d5c14f1209 0x26be0a789ad85ee 0x19124d8c3d10781) (w 0xc4c3d04645807a 0x3c1fe49b38946 0x26de1a982da936b 0xfa24dcc2eb06f9))) (q (q (w 0x23a436d49bb8756 0x26fe0fe8250937b 0x1e821a7c34f0045 0x53424047a188fe) (w 0x3ca4e0c18b03ae 0x155437349c38106 0xff24e3c6ef138b 0x154437749c985ea)) (q (w 0x15842cc81829397 0x3bc02b8114939b 0x135c37649cf815e 0x190a4e8c4db09ba) (w 0x62c37649d38522 0x275e2aa86ee93ab 0x24006860507f9 0x27660c582888c0b))))) (q (q (q (q (w 0x13624edc00f03ad 0x5bc0ea49dd88fe 0xff41e887a893bf 0x27424f0c8a505ea) (w 0x1b6636c84dd13aa 0x70a2b7c56f0ad9 0x26c2b349d18b3e 0x8942a349d5812e)) (q (w 0x15824f1c29b0576 0x26024f2c1dd03c2 0x15924f3c2930fba 0xb6a4f4c099013a) (w 0xaea4f5c44f089a 0x4824f6c28d04c6 0xa224f7c1dd03c2 0x14324f8c2850456))) (q (q (w 0x75a1edc3db07a2 0x1d433e49f38076 0x27de0c5828493eb 0x26a24fcc47f07b5) (w 0xf441de49a9804e 0x27f600981d893f7 0x762449c3d91125 0x12920c8c1d70322)) (q (w 0x43407749ff8282 0x12c1be4a018152 0x134c1a683309407 0x24ca503c4d9140b) (w 0xb6a499c95108fe 0x11fc4fc88e30626 0x84c290850e92a3 0x3c400683fc8a43)))) (q (q (q (w 0x17562ea857493f3 0x8a504c14103a5 0x32e06480cb0362 0x282e049845d01bd) (w 0x283612b853507f9 0x230426887db136d 0x229e45386e6936f 0x229a507c28b0579)) (q (w 0x18840e28505026e 0x229e30f86190b52 0xde2508c3d911cd 0x10aa509c2f5007a) (w 0x164a50ac2db07b2 0x23b42c94a17810e 0x145429c4a1990e6 0x162e2c585de9437))) (q (q (w 0x13d22efc3270442 0x1eac27b4a1d89b6 0x25dc3a147ab8996 0xfe450c8a1f8652) (w 0x1cec2c988730f96 0x28662c9887305ea 0x75c14181db141d 0x5ec0b985de941f)) (q (w 0x15d428284ff026a 0x20fc31081c50386 0x15b430f86190b52 0x26dc39f88311192) (w 0x10441af84970906 0x1d041d186cd0e72 0xe0401383f30776 0xddc18782db0672)))))))) (q (q (q (q (q (q (q (w 0xf43b486db084e 0x1f2c1da87a90092 0x28642c983f10e76 0x16a40e145df90e6) (w 0x135c30f816f0c43 0x12ac256848509ee 0x1da42ef873d0952 0x2c01e83530db6)) (q (w 0xe0418782db0092 0x109c3d48377004e 0xed41dd88730e76 0x28642c983f10f96) (w 0x1f2c43a842c8bbf 0x1ea400584aa8c3f 0x1f2c1da88730e76 0x26de50c859307e2))) (q (q (w 0x21cc39d80490f51 0x164c1f887cb076a 0x229c2b64a219432 0xc3c1d087f30e8a) (w 0xfcc3a083a310e6 0x1cf4418873f0db6 0x28641dd8485136e 0x177c30f85930f96)) (q (w 0xdda2efca210ed2 0x1cec2ef861f943e 0x1f2c50c83f110e6 0xe0430f45df8b26) (w 0x1cec005803d0bbe 0x1f2c50c83f110e6 0x1cec3d480270b26 0xfc43e583b510e6)))) (q (q (q (w 0x1eea1f8ca190b26 0xff22efc56d02f2 0x21cc1f885930f3a 0x187e2c9887305ea) (w 0x189c30985751191 0xc643a083a30a0a 0xc8439e88310e7e 0xca416d82e7136a)) (q (w 0xfc4439873b076a 0x164c3e58a190776 0x283a3ddc61f10ea 0x132c0c786150b9e) (w 0xa24141816f034a 0x1eec0fe82050df2 0x199c39e80fd1062 0xeec3a083930642))) (q (q (w 0x21d439f84270632 0x1b9c0048687136a 0xb6c17383fd142e 0x1cec50c83b50652) (w 0x187c1f885930d6e 0x1d12173c8730f96 0xb9c3c346158aea 0xb9e2c9887307e2)) (q (w 0xb9c21088eb10e5 0x1db21f8c7cb1432 0x1f6c43984210012 0xed4173835105b6) (w 0x1f2c50c83f10e76 0x227c50a42e78b26 0xffc1fd830907e3 0x164e02282e68843))))) (q (q (q (q (w 0x2bc0c884271131 0x1124196808301e6 0x279a30fc2e710b2 0x75c0ec81db02de) (w 0x1cec22288990e8a 0x3d405786f9011e 0x112442c808301e2 0xaf2222c59305ce)) (q (w 0x76c0b782910fba 0x1eee07a81d703b2 0x1f2e07a81db117d 0x16fc3f2887d0485) (w 0x1f2c0ea816f10d2 0x4c40a486e7040a 0x11141dd87410f76 0x1be434e808301e2))) (q (q (w 0x112404780af0156 0x1116173859310b2 0x270a3edc2611101 0x164c224861f088a) (w 0x8ac157444585ce 0x270a3f9c1ab0c3f 0x20c617384490b26 0x20c44c87bb01e1)) (q (w 0x2bc05586f90d3a 0xb6c1da8831011e 0x2164224873b088a 0x1d0a222c2e70b26) (w 0x20c17783fd081a 0xbbe22282e70892 0x8143e589df10d1 0xa2c0fe87da881b)))) (q (q (q (w 0x1fb2222c2850512 0xc644e784c909ba 0x75c00888b306fa 0x5bc39f82470262) (w 0xa0c4ec85b1107e 0xaec0fe85c70512 0x1bc07a82610fb6 0x1be405780f30d0e)) (q (w 0x1f2e173859305de 0x3cc3e58081138d 0xb9c37c8593015e 0x1f6e04182e68f97) (w 0x1cec3e587c513c2 0x27823e5c2ef0b26 0x164c04187ed8e76 0x1ffa418c2e705de))) (q (q (w 0x271c0ed87ff84c2 0x1a1c448808103ae 0x3cc141806f03fa 0xa2c41887c5015e) (w 0xbbc2c982e70f96 0xafa3e5c0f50df2 0x26c41fe48319002 0x2bc04187c490d3)) (q (w 0x1be417380f101de 0x1f2e2c987cb10e7 0x10c421683d3131d 0x642183c30710eb) (w 0x4400788b310e2 0x164c44fc2e70106 0x229e3e5826d05de 0x11dc20683e30c45)))))) (q (q (q (q (q (w 0x8bc10b43e3840a 0x1d04206c5130a1a 0x120444c872307c6 0x22cc19784270e7e) (w 0x524009873d0dce 0x1a743dd8131029a 0x3cc078808f0156 0xbbc2c982e7114e)) (q (w 0xdf21f1c7cb04da 0x1eee45986239092 0x22cc3d3c7a706f9 0xb9c424c2f5114a) (w 0x1f1417785930e76 0x200415d43e387c6 0xf8a400c29104c2 0xbbc3e5826d113e))) (q (q (w 0x24f417342ef8b26 0xeec28943e38892 0x7f410287410b27 0x143411785128f97) (w 0x66442e422f8776 0x8bc10b8512913f 0x15bc4c048a78776 0x52c12b48bf83de)) (q (w 0x12c0418848931f 0x26de13088309093 0xb9c041888901e1 0x98434248898f8a) (w 0x20060828800939f 0x277e14881070579 0x1a1a507c87d0dcd 0xf441fe4a15820a)))) (q (q (q (w 0x1dea50bc2f5114a 0xc643d5477b8212 0xe04173804106fe 0x70c4d484ca8f57) (w 0xafc2e3878b107e 0x12b43d586670212 0x79c25584a908ea 0x24723d5c2ef0db6)) (q (w 0xb9c4d4c32f008e 0x1cfc17b87aa9433 0x1a1c13088891432 0x1b6c09881370e7a) (w 0x190417347ab85de 0x24fe023893e8c83 0xdd44394a1f85ce 0x5e437c80af10ea))) (q (q (w 0x1eac1908a190e7e 0x4c439d888905ce 0x287c37381370e7a 0x21021bac2ef0db6) (w 0x1cf41ba87ab808e 0xbbc36d82e7026e 0x25021baca1f0dce 0x20043434873808e)) (q (w 0x1a7402380f100de 0xb9c05780ab0df2 0xdd450f86e71112 0x5dc2b243758c82) (w 0x15cc15c827713de 0x182410181ff0b9e 0x16de09b849f0b6e 0x11d43e585b304e9))))) (q (q (q (q (w 0x283c39e81370b6e 0x1c141ff82dd05f2 0xbbc36d86cd0e72 0x1b9a2d9c6e70892) (w 0x16de0fe820504b2 0x1d042e385bb04ea 0xffc0f283bb13be 0x2c00682910cce)) (q (w 0x3ac37c869d0072 0xb9c04780af0156 0x182622482ef0db6 0x1824320c08301d9) (w 0xb9c1ba844907c6 0x218c13943759112 0x13640d484d087c7 0x182618984a88353))) (q (q (w 0xdea3e5c2f30955 0x702183c37f060e 0x96c43c480183ce 0x218e12c825703fa) (w 0x21e617781e70db5 0x1fb209ac13510b9 0x1fb61ba82e701ca 0x217618c84db09ad)) (q (w 0x452444c5990ac1 0x79c4db40b7816e 0x140e43085029283 0x90a4f7c5a90381) (w 0x1f6c0794a19840a 0x1d223edc7ed05ce 0x1fb624784911332 0x2462222c0f50889)))) (q (q (q (w 0x1e9c469491983ce 0x702308c2f30c22 0x2614193459f8b3e 0xc4c18583fc8f4f) (w 0x1d041dd85b28617 0x171c2dd8275040a 0xdd407a8291057a 0x1a7405786f9011e)) (q (w 0x8e417388590156 0xb9c3ed80f310f2 0x132c44286028b67 0x11dc1b48367093e) (w 0x22641dd874106c6 0xbbc36d88590262 0xdd407a886286c7 0x120c17781a886cf))) (q (q (w 0xd9c0a788990776 0xd8a1b4c8590df2 0x109c1b4873f02f2 0xd9c0a788990e7a) (w 0x1c4434e85b30dce 0x23c17786db0df2 0xb9c07980ab015e 0x13221b1c7db10b2)) (q (w 0x20c1b1436789ba 0x14d43a1436385ce 0x4c41d1825707f6 0x1fd431281c70a0a) (w 0x9c13985c10b7e 0xb9c1ba836301d2 0xa4c17786db02f2 0xda400585b686d3))))))) (q (q (q (q (q (q (w 0xb9c1ba836301d2 0xf8a1b4c73d08ee 0xda4373886b040a 0xd8c01381790526) (w 0xda639e82ef0db6 0x218426588470a09 0x11dc43585a1110a 0xf8c0b7896087c7)) (q (w 0xd8c07380270dce 0xbbc36d82e706ea 0x22321f1c8590e82 0x25b412b45358866) (w 0x3d4142828b0016 0xda437c83e301ce 0x141431485cf0e8a 0xb9c07489490746))) (q (q (w 0x1cf423b836306ea 0x28343a145a18e82 0x5bc0e38131001a 0x141431485a90b42) (w 0xbbc36d802707c6 0xb9c07489490746 0x1cf423b836306ea 0x1d143a083690df2)) (q (w 0xf8c0fe863687c7 0xbbc3a083690df2 0xb9c1ba836301ce 0x10b21b4c4c10e8a) (w 0x25dc19683e38896 0x39c00683fd0e86 0xda439f84830e76 0xb9c07489490776)))) (q (q (q (w 0xda642c836306ea 0x25c22d0c1b309d5 0x15441b445b38016 0x3425543698e86) (w 0xbb41f845b78016 0x103a1f8c3ff07f6 0xed4254830b0a62 0xfc44ae800d0016)) (q (w 0xda442c80e70e76 0xdd4173836301d2 0x3a61738363008e 0x12aa185c2ef0db5) (w 0xe0427a43638022 0x21c4183436989b6 0xda447543f18892 0x1f121b4c87109ae))) (q (q (w 0x2da1f8c0e907e2 0x15f401b80a5009a 0x1a42ae80010aee 0xde13b8273002e) (w 0x70a052c2931191 0x10443fc80d1006e 0x1c1418580e90f8a 0x16ec3c582e70d9a)) (q (w 0x3d443c82bd0b8e 0x1cfa01bc0a506ea 0xdc0b7817906d2 0x3d415e85cb1072) (w 0xc2c074844906ea 0x95a01bc0a510f2 0x4c44df40a58026 0x16a42b981c104e6))))) (q (q (q (q (w 0xda60408256816f 0xda2207c3d3077d 0xb9c05784491122 0x3a43e280370df2) (w 0x112412589a68aef 0x3a43e282e7015e 0x9c1f8818e8afb 0xa2c0b781a507ce)) (q (w 0x15dc2be82830512 0xc2c1ba80f505de 0xb9c05788790e76 0x3a43e280370df2) (w 0xb9c02384488617 0x1214255444981d2 0x2bc31982888aef 0x9ec22286868afb))) (q (q (w 0x1b9c1ba82ef0afa 0x1bc39d83f10616 0x1be4057844901e6 0x3a43e282e7006e) (w 0x7f43ff868685df 0x3cc03782ef0506 0x2bc18586e70892 0xb9c43c80370df2)) (q (w 0x3a43e2837501ea 0x3a609b873c806f 0xa560ff829504e5 0xdc22c85550e69) (w 0xbbe2a9803685cf 0x962185c555006d 0xfc60ec837584fe 0x1362222c51d11ad)))) (q (q (q (w 0x19521a6c4d3069a 0x1982224c02d006a 0x112622486b10052 0x1e4a28ec2e106dd) (w 0x3a4373457d806a 0x16fe03f83ea81d3 0x1d142e0c2a10d39 0x18ce19686348c07)) (q (w 0x20aa31ac0a901d9 0x168414246db80e6 0x153a2d0c34d09a6 0x1f16149878b910e) (w 0x5fe0bf85650b39 0x3c23edc0af0511 0x2c0e947f9808a 0xb0444647ff83aa))) (q (q (w 0xb0615081070872 0x1f6628783d50fb1 0xc3618a830d0951 0x1292423c47f0955) (w 0x8c4140485988fe 0x5840ae81d290c7 0x21c616e84aa90d7 0x64243cc3d30779)) (q (w 0x134a443c1d9030e 0x187414244e589ca 0x8a44314891830a 0x25b6114825890c7) (w 0x3ca4c2c31f06d5 0x96250fc083008a 0x2a450f4a218292 0x28960a481d89447)))))) (q (q (q (q (q (w 0x21a600688691291 0x1baa513c2e10dc1 0x62c5034a2988ee 0x28ae00780f0940f) (w 0x238a492c5151249 0x1afa471c48f0922 0x5340eb4a2d89ba 0x27ca518c5b7145f)) (q (w 0xec0e84a33827e 0xe5c1cc82da946b 0xe6600489da872f 0xe761ce82cf073d) (w 0xe7e10f806512a9 0xdb22c8c5910ac1 0x116c18f878d0bca 0x276e130867892ab))) (q (q (w 0xc7c20e4a378d56 0x28ee056842a9473 0x12fa3d6c4dd0f59 0x14de29b81690626) (w 0xc4e18983090efd 0x1ada51ec4b70949 0x14cc12b4a3f8aaa 0x28fe51f86c29483)) (q (w 0xdea521c32f06f5 0x192a522c3950086 0x12fa3ccc4770f32 0x86c1284a478622) (w 0x292e03b86789493 0x29360b2815f03ad 0x1b823e7c7cf0d6d 0x27d43714a4f806a)))) (q (q (q (w 0x224e20488928dc7 0x16fa4fac3f313f5 0x21c51045bf88c2 0x245e231891693f7) (w 0x25d23e3c45d0f8d 0x11844d1497588c2 0x242641989089347 0x1932166c48d0599)) (q (w 0x4640bf464d88b6 0x4d608b813482ff 0x1772230c46111f1 0x11644dd45dd88c6) (w 0x185e22d861691f3 0xb023ddc04b0f75 0x109419a42c183de 0xf54294850e884b))) (q (q (w 0x294600489489377 0x75a529c4770939 0x243252ac0270262 0xb843af4a578926) (w 0x2412b4a598e3e 0x12944ad84be94b7 0x297e0c684d294bb 0xda2306c60d0965)) (q (w 0xe2c3884a618292 0xfc3ea4a638cce 0x299e024855a94cb 0x29a6269834d09d5) (w 0x2872535c755025d 0xc7c2654a1d9072 0x29be10a87d894db 0x228a27fc3ab09fd))))) (q (q (q (q (w 0x123c0974a71889e 0x29d6107812e94e7 0x24724c3c199130d 0xeec286491d8092) (w 0x29de056842c8a1b 0xa2414282a714e9 0x29ee01d81d894f3 0x3c0a18a7504a5)) (q (w 0x29fe431826a94fb 0x12a2540c04903b1 0x2a162408a8385f2 0x134a52dc00b14b5) (w 0x942543ca69035e 0x51453a4a898296 0x151a545c25304ae 0x18ec2a3c41b124a))) (q (q (w 0x24963c687950bea 0x23aa546c2e10d61 0x8141224a8f865e 0x218c4358a729523) (w 0x99c1348a729527 0x2a5e1528282952b 0x2a6626e82a10a91 0x4ba54dc30b0d1d)) (q (w 0x1c540974a9d8e9a 0x1c5c09b86e0953f 0x2a8e048869a9543 0x1caa552c4770e61) (w 0x2a8a553c711063e 0x1cc3414aa3813e 0x1bc1fd468380fe 0x25404f86929553)))) (q (q (q (w 0x116c22e86b0812b 0x1ab403a86f49557 0x1a0c37146f58cfe 0x1b8e039868a8d07) (w 0x1cec0974aad826e 0x2ac63a4812e955f 0x169e0e185a706d9 0x1d724f7c9ef0a9d)) (q (w 0x1082559c6ef026e 0x1fc12344218776 0x70400c889e956b 0x6242724ab7838a) (w 0x29bc29688d689cb 0x2ae60c487bc94df 0x2aee077800901d9 0x1a1a55ec1e70579))) (q (q (w 0x3fc15d4abf81fe 0x29f412b4ac184c2 0x80e10182489587 0x1c421adc35b09d5) (w 0xd441a4ac5806a 0xb8418f875a958f 0x1d8a564c36f06da 0x58c0fa4acb8fae)) (q (w 0x144202fc05f00b6 0x21fc48c4163842a 0x4a445441f584c2 0x22a61c5864e90ff) (w 0x1aca566c13f03ad 0x1f6447b4acf8052 0xa6c48d47d9842a 0x62c54387fe9237))))))))) (q (q (q (q (q (q (q (q (w 0x2b460548aba950f 0x60a569c9a10c61 0x2b4c28c4ad58032 0x15543914ad3844a) (w 0x20412c4ad78e52 0x70456a81c495b3 0x24160a6890495ab 0x70256dc399131d)) (q (w 0x5a456d413b8276 0x1f7c0a58a5d02ca 0x12945268a5c95bb 0x2b8634186b295bf) (w 0x29740b488f30955 0x21dc26348f3894a 0x2b960868aba95c7 0x2b449c4ae78152))) (q (q (w 0x15842ca813a9273 0x2ba603782588277 0x131a575c03f01dd 0x1240c84aed8c26) (w 0x26fe12d89be95df 0x5240eb4af18296 0x2bca57ac04915e7 0x250c2654af394b6)) (q (w 0x250e2dd883f04ee 0x236257bc00b1171 0x26c2ac4af9808a 0x28f60a08a3c95f7) (w 0x2bf626e8aed0c95 0x144e28983d50779 0x151e405881d0a8d 0x146a57fc38d1199)))) (q (q (q (w 0x16542b043c98792 0x16563c889168a37 0x9223c8c1e71289 0x2bea580c1c701b2) (w 0x13742794afb812e 0x2c1657d85609607 0x1e2a583c0790ab1 0xf24282478b82f2)) (q (w 0x18c423c83c98a02 0x15842b4858f1613 0x2c2e01785648b1f 0x2c22586c1710381) (w 0xc0c2594b098c02 0x6740d084f509e6 0x12ce3e081c2833b 0x1f060d181af09ad))) (q (q (w 0x2692587c17904e5 0x9de13b827300d2 0x24024d2c4770a09 0xc641bc490182d2) (w 0x238444284ca9623 0x8c41284b1388ee 0x217c106422b8456 0x217e4f48120841b)) (q (w 0x29e2af857b014d 0x26f22afc04903ad 0x1a4106457b83ae 0x124517420d8236) (w 0x1886310854e962b 0x1a62273c4e709ad 0xb842e146998542 0x2c6612e8560962f))))) (q (q (q (q (w 0x139a53dc18b14f5 0x12dc25444e78312 0x2c7601587929637 0x2c7e0c281f103a9) (w 0x1bba527ca4f0d55 0x1a0c5254b2190ca 0xd40704a4b87c2 0x7cc09e81d69647)) (q (w 0x2c9e0f38642964b 0x201a4cec99d09a1 0x51c4ad4807826e 0x2cae0fe85bc9653) (w 0x1f1a0a2c1451491 0x251431f85710376 0x292604f82930f1a 0xafc098825b04ad))) (q (q (w 0x2642e94b2d838a 0xb9617e82e48ba7 0x1d9a17ec18909a5 0x1d82597c6a50542) (w 0xc0c166486790ce 0x215e42b8248859b 0x1202598c2050b79 0xb8424f4b33829e)) (q (w 0x2cde26e8718966b 0x2ce610283ab0a09 0x28605080a30ac9 0x28e16d84e31339) (w 0x10ba271c02706f1 0xc9420f442f8866 0x68c097499d813a 0x2cf609b8a529677)))) (q (q (q (w 0x2cfe38187c70d89 0x2d0637980350d59 0x22c60b784db1161 0x4ba5a1c0750d1d) (w 0x2cdc38f4b458e5e 0x1c7c59b8548968f 0x3341ef806c9693 0xcbc0d443df818e)) (q (w 0x2d3600488b89697 0x242244bc89704ad 0x2cfc39b43db87b6 0x2d3e4d983fc967f) (w 0x19725a8c03d13c1 0x3740148665013e 0x1fb45a74b5381c2 0x291c1be47ed85e6))) (q (q (w 0x2d560078a5c969f 0x5123f6c4970fd9 0x12442514145824a 0x2d6617983fc96af) (w 0x191a5adc2f30f51 0x112c4be464789ba 0xda24bec2d5065a 0x20447d4369829e)) (q (w 0x2d7e28584a696bb 0x1c725b0c3bb14a1 0x10925b1c673005a 0x6d41ad44258696) (w 0xd6e11c8a4a836b 0x261228ec45f0a39 0x11744ce498588b6 0x292e2318ac6933b)))))) (q (q (q (q (q (w 0x261a306c4890c19 0x116456449878232 0x47e08f819c88b3 0x15f20cec11b10b5) (w 0x118c2ca457d88c6 0x116e22d8a388b2b 0xefc1e982d512d1 0x4c4127485b8eee)) (q (w 0x28e60d1818e92d3 0x2b1e0428a5b01e1 0x1af2564c4dd0e7d 0x1d42f84a8d951a) (w 0x2d9607e86528be3 0x2d9207cc0f90cf1 0x1cc207bc0f901ee 0xe2c28e4b6585c2))) (q (q (w 0x19cc3ae8b630e3a 0x177e1c585de8a3b 0x29720d9c1b314d1 0x41044b638296) (w 0x2de0bc80b68003 0x239a0e5c1cb06f5 0x228c4734209876e 0x2d525b3c3bb112a)) (q (w 0x26643e587ed02be 0x177e0f485de82bf 0xa5e14b809104e9 0x9623f6c5a90f99) (w 0xb6a4ccc53716be 0x40c32a495992b2 0x3de07b80f90d26 0xf9a07cc185025d)))) (q (q (q (w 0x144a081c16f0516 0x167c15e43e7842a 0x210e31c88428b3f 0x29b24d2c3ab1349) (w 0x96c4b44b5588ee 0x2d7e0878b5c92d3 0x4340784b69806e 0xdc05980b516d7)) (q (w 0x16ec0fe8b0e96db 0xaf409885c704b2 0x1c3a2cfc1790b3e 0x2aae55586b508c6) (w 0x117e56b845f0e39 0x1f744ef4b0f8616 0xdc2388a428fbb 0x2dc614886a496df))) (q (q (w 0x230c3b087010b3e 0x64c36e80f3015e 0x3d45b4830b16de 0x3cc057886d021a) (w 0xdc0408b0f008e 0x221c0b081fa8327 0x2da40a48a6103ae 0x20402380f3015e)) (q (w 0x171a0c9cb0f0326 0xa444ef84771286 0x110433986a50eca 0x5e44f380370ece) (w 0x5e43ee44418e02 0x1bf433686a11046 0x19643b086dd0882 0x167e18588288883))))) (q (q (q (q (w 0xbdc24141938326 0x1f76197886f0352 0x1f221e8c3d1077d 0x154c49a4823842a) (w 0x10142a985289187 0xdc1a3822f0a1a 0xde2117c1930616 0x228a1a3c3290b66)) (q (w 0x14a601b850d8eaa 0xc2c294838d068d 0xff401b8481045e 0xd1e0c9808705ea) (w 0x1c524a1c14915dd 0x258a231c6bb08c6 0x228c47383fd076a 0x3fc3404715806e))) (q (q (w 0x279e185882693bf 0x1c43d34347868e 0x70c06d857502f6 0x189c2d485890c26) (w 0x7a423b85050c52 0x1d843b2868f0d86 0x1c2c339875d0ece 0x3dc0fe86dd0daa)) (q (w 0x23c056802704b2 0x10b450983791136 0xce421f838d0652 0x8bc208830b0a52) (w 0xd7c17783470902 0xff445283a3006e 0x1c60c9808705ea 0x1c4024846b06f9)))) (q (q (q (w 0x21c01b82f507fa 0x58407c40718326 0x209a06dc1d703b2 0xde2038c30b00e2) (w 0xff42d5846d084e 0xbd4452804710da 0xce60c98087006e 0x1144b880af0b55)) (q (w 0x15aa1a3c0870292 0x64c04380370b66 0x2bc30280f2887f 0x10fc44e446d806e) (w 0x21c038846d12e2 0x1c6240822f0326 0x24ac17c83bb0aed 0x1c60c98071029e))) (q (q (w 0xeec44a88330e29 0x230c231422f806e 0x23aa21fc0370e2a 0x209c231c0370ffa) (w 0x10fc16b82d5065a 0x1c411784830616 0x1d5221fc193010e 0x207c42945298616)) (q (w 0xb43fb456b8e02 0x96c339871d0dba 0x3d42b581fd04a6 0x25c42d9813101e2) (w 0x154c04780af0156 0x196429487150c66 0x10fc5b48339068e 0x1c4117830b006e))))))) (q (q (q (q (q (q (w 0x86a19cc193010e 0x49409182551516 0x102424884bf0a6e 0x53c4bd82f90952) (w 0x21c038822f0672 0x1c618580370326 0x64e03882e715ad 0x239c1fe83b712c5)) (q (w 0x2092117c0371146 0x4ba19cc30b00e2 0x22e443f89530286 0x2db44ca82150fb2) (w 0x1c418580470b56 0x16aa1a3c193010e 0x64c043807116da 0x14a618588b6887f))) (q (q (w 0x12041a3856b80e2 0xf0445243478672 0x21c2948577942e 0xd1e1a380710326) (w 0x11c2bb88d7087d 0xce41a38495116a 0x64c04380710902 0xb5419584628673)) (q (w 0x64c043822f0ad6 0x11421f422f8672 0x235c22e8a5f0d76 0x125409584930e5e) (w 0xce4038822f091e 0x8bc2bb88b6845f 0x64c04380710616 0x12a429b8254845f)))) (q (q (q (w 0xda2185c7cb0a16 0x21c1858aab1332 0x10141e082f9029e 0x24ac038803712f6) (w 0x2422038c193045e 0x64e205840513ea 0x712117c3730851 0x2d5c4d9430b83ce)) (q (w 0xd1e0f384f28673 0x5121b9c3b50ff9 0x26d44ad41459202 0x233a21fc2ed0783) (w 0xca4451445d9252 0x15ae01b87550a6f 0x15ac28fc51f0851 0x1e1c4f380370aaa))) (q (q (w 0x1554414456b93ce 0x14322b5c0370ad6 0x16ce01b850d8816 0x8bc1da87550ff9) (w 0x15ac1c685b30aaa 0x1554414803713ce 0x228a117c825006e 0x76c0e9432b8656)) (q (w 0xdc2aa822e8ad7 0xd6e1ad8ae0845f 0x102c204875505b5 0xdc23287868b67) (w 0x8ba313c22f13ce 0x167c313803708ce 0x2424455844a845f 0x10243c3444b87ba))))) (q (q (q (q (w 0x1c0401685de8813 0x1d9c3b086730dba 0x2bc55d44678e3a 0x177e08386508b3f) (w 0x8bc313c08311f5 0x3c402284668c53 0x8bc041846d0c52 0xdc2a9846f116e)) (q (w 0xd740d3802088cf 0x41430d446d89ae 0x2ac3b287010d4a 0x18cc1dd808f015e) (w 0x271c2d9868f112a 0x101411780711642 0x119e45b8467006e 0x15ba2d9c0711641))) (q (q (w 0x394215461b8716 0x23440f7861a81cb 0x43408786a50ce6 0x8bc01b847301ea) (w 0xbbc3b385b3115a 0xdc38e87550ec2 0xcb4236461b88ce 0x8bc07283fa88db)) (q (w 0x172c50e846c81cb 0x23440f7838b05b6 0x3943528673076a 0x11cc07a810d021e) (w 0x16cc3aa822f006e 0x1d5445682ef0ece 0x119c01b861b0e3a 0xbbe0598aba81cb)))) (q (q (q (w 0x39622f80e5116d 0x119e08281090ca5 0x11b611782f51405 0x1d8435282c10ce5) (w 0x1e1a160c7350ece 0x16ce01b80e508de 0x21b22e5c7ab045d 0x1e1c2e584810326)) (q (w 0x8bc01b855301ca 0x10941bd41938b66 0xb022e5c22f01de 0x27ac2e588650082) (w 0x8bc4e3855308e6 0xdc07285b300e2 0x177e2ef86768583 0x8bc07883f50f51))) (q (q (w 0x213a1fac037080a 0x19cc3ae86dd0212 0xfd401380410d1e 0x57c160846d10ca) (w 0x271c0728193090a 0x1d542d98071045e 0x101419584628327 0xdc07281930f0e)) (q (w 0x1e1c07241938eaa 0xb0429b851e8583 0xdc0c98755115a 0x39c1bd419381ca) (w 0x1202073c22f085a 0x2bc20642c18f56 0x8bc03883b908aa 0xb9c0c884408657)))))) (q (q (q (q (q (w 0x4c079808f015e 0x1eac023837d0022 0xca416d82c10656 0x43408780e7065e) (w 0xb9c01b88ad01ea 0x8bc072819315ae 0x1d54072822f10e6 0xdc2048ad681cb)) (q (w 0x39e45b82e701ca 0x1bbc36e8ab31061 0x20c117419380e2 0x39c16982cf0e2a) (w 0xcae22f82c181ca 0x16c03081ad0049 0xbac5018192804b 0x1a3c339807703de))) (q (q (w 0x43c07a80e50f56 0x271c1608ad71642 0x8bc195803700e2 0x8bc02385ca80c3) (w 0x39c54780610656 0x11c3d440e78656 0x8bc01b84730612 0xcac07282d305a2)) (q (w 0x24c2030c0e700c2 0x1c0a072c22f05ea 0x39e34b86ff1532 0x18601b855500c1) (w 0xe040f7856f0ef5 0x6b63b0819380c2 0x1841c688a301c9 0x1d5429480e5806e)))) (q (q (q (w 0xdc2aa82e715ae 0xbae04189f88583 0xcae21683490665 0x2a6c59081ad0ce5) (w 0x1c401b843d072e 0x1820d6c2c100c2 0x22fa195c2c10656 0x19cc38086a5020e)) (q (w 0xcac05780ab0ec2 0x6b422e83b5072e 0x1841c0822f006e 0x18a2083c7670582) (w 0xe6c01b822f021e 0x18408382d305ae 0x1d5407280370aa6 0x39622f80370aaa))) (q (q (w 0x1bbc34788650325 0xe54339876100e2 0x1d9c030803701ca 0xdc2aa80370aa6) (w 0x3960558ae480e3 0xdc235847105d5 0x117c083c061045e 0x24420c9c0370aaa)) (q (w 0x24d424789070772 0x1c40838ad705ce 0xdc0c98391071a 0x26a4241410780c2) (w 0x8bc08382c1126a 0xdc0c9838d00e2 0xd4c268406180c2 0xdc2a9806080e3))))) (q (q (q (q (w 0x18623385de806f 0x1cca083c0370f29 0x343c24193911a 0xdc04f841a835b) (w 0xb060d685aa845f 0x283a173c08f08b5 0x1e3a175c25b158e 0x1a6a195c45b006e)) (q (w 0x19da1a9c685020a 0xb42d3437b81fe 0xdc59589248737 0x2b04039877287eb) (w 0x123c52b4405806e 0x110640185468813 0x25fa22ec0371289 0x424333445f9642))) (q (q (w 0x3d455d44638d0e 0x4dc2d281c688cf 0x16ec220446b806e 0x19ba220c5c70b92) (w 0x20cc4ac446d83de 0x105e01b84168a3f 0x7e2294c0ff0ca1 0x23c04f86c30c0a)) (q (w 0x7e6219829307ea 0x1d0a1fac0370881 0x123c4dd41f983f2 0x7e439a4441825a) (w 0xa4c564854883f3 0x14de01b88e11016 0x173c07a887d12fd 0x271c55d80370a9e)))) (q (q (q (w 0xe8c20d808f0582 0xdc470881d11ce 0xb060fc85550866 0x10cc1d1822f0d6d) (w 0x20742aa82c111ce 0x8be01b81f911c2 0x8bc395855503f1 0x7e42aa876683f3)) (q (w 0xdea0fcc1f90e8a 0x11940fc422f81f6 0xb0421985368583 0x25fc130827686f7) (w 0x1fa42e781ed03d6 0xa4c470854f128a 0x13e426b816f006e 0x24f229bc6870e72))) (q (q (w 0x18e415c456f807e 0x15bc4de81e705d6 0xa4c29b80f508c6 0xd5c1a5837b006e) (w 0x7e41ec82c108a2 0x79c57989bc83f3 0x26044bf81db04b6 0x3fc20283f50dce)) (q (w 0x1adc3438293013e 0xb040fc84330e56 0xbae18f857483f3 0x7e616081f90e89) (w 0x185c3b042c18aa6 0x1a7407d86b686f7 0xfd655f86b687b3 0x25ba160c2c10e85)))))))) (q (q (q (q (q (q (q (w 0x79c15c4405810e 0x15be23f843e8a6f 0xafa2d2c09504e9 0x154416045a79642) (w 0x11d417541f983f2 0x18ec1d1883f1212 0x1a5c15080e7082e 0x39e37986ff0e06)) (q (w 0xb0601b8b21125d 0x105e33c81050d25 0x20c078803900c1 0x8be11784168b57) (w 0xb0220bc6990e3d 0x11944bd85b3965e 0x1f642d945bb88a6 0x7e407385bb0902))) (q (q (w 0x16ac11740e78866 0x114c23480e70b57 0xdc31e8b4881cf 0x221428a85d48b77) (w 0xc7c47086470c2e 0x175623484528b97 0x39c2efc3d31215 0x7e438040e788a6)) (q (w 0x21457b80f08c0b 0x79c31045b38b66 0x5bc0d6805f0892 0xd641a884d709ce) (w 0x181440985d511d2 0x177c22b83570696 0x119401b80e708a6 0x175422986050b66)))) (q (q (q (w 0x1a1202fc5d50b56 0x18f40c940e7820a 0x1cdc34d82a10866 0x2c9a0c9c03700be) (w 0xd2c40988e901ce 0x64c2ef845706ae 0x1cdc37b869b0542 0xdc22981f900be)) (q (w 0x39e01b85ca80bf 0x17e229855500bd 0xa14141821301f1 0x64e0a689f281f3) (w 0xd460a780871171 0x2384141881d121d 0xdec01b85bb0516 0x11261d184330a16))) (q (q (w 0x1d54232843f13d5 0x1134232851f0892 0x17c3808557089e 0x8dc539443f83f2) (w 0x2fc0c28533096e 0xa0c14082f90fa2 0x2a1205fc5070a16 0xa9c097814d096e)) (q (w 0x239c24780bf0546 0x1f4205fc5550df2 0x2fc298823785f2 0x1c6459b84c6817f) (w 0xa9c53944498e3e 0x114e0a08b1a889b 0x115e17c814d0955 0x17c21f81f9017e))))) (q (q (q (q (w 0xbac30787be817f 0x11963a2873f141e 0x16e05e805b0f9e 0x16c1ef80f508c9) (w 0x20c00189bd0e22 0xbe41a88a5107fe 0x239c4bb876b06b2 0x11d437c848f1326)) (q (w 0x17c21f8555017e 0x2b243a2405b83f2 0x1cfc18f84c5017b 0x23c20d85f30c26) (w 0x142c3888283006e 0x11d437c805b0746 0x10cc0fc843f0aaa 0xbe40a384a880b7))) (q (q (w 0xa8c1538a73096e 0x15540fc86f900b6 0xe6a02dc05f087e 0x1cfc333831f14c6) (w 0xd436d439b806e 0x283c35b868703ce 0x1a1c07f80370dce 0x1c44054841b8d6e)) (q (w 0x79c0b7839a88cb 0xf7c20d810b050a 0xd444de871108ca 0xd4629083590aaa) (w 0x4bc25b8147094d 0x14841a882a705f2 0xf7422882d70df2 0x10fc2aa80bf00b6)))) (q (q (q (w 0x1caa02dc05f03f2 0x16e02d87350aaa 0xe8c219837b0e39 0x16c24083dd1212) (w 0x2fe05489c280b7 0x16e2aa805b0e69 0x1c4439f80e70e89 0x1caa073c43300b6)) (q (w 0x1ffa02dc0e700b6 0x142c50340e783b6 0x51e0c5828111ce 0x1684144850b11cd) (w 0x102445181470186 0x16c0c5805f089e 0xd5c1a588128187 0xd461e98a10828f))) (q (q (w 0x16c061814708a2 0x29c42b740c38c0a 0xd6623f88e30896 0x1b0c55980350615) (w 0x192c3fa89bd0e3a 0x17c02d80c306b2 0x18142348ad1006e 0x10144f540c380be)) (q (w 0x30c10a844114e2 0x30e2ab860500be 0x30a1acc9190d21 0x7e437c437b8aaa) (w 0x31432041f986f6 0x70a062c0a9050a 0x5bc05f802703ce 0x153c2d489bd018a)))))) (q (q (q (q (q (w 0x26f4388841b006e 0x114402f81f9028e 0x17e1bd805b06a2 0x139c54a80870f6d) (w 0xd5c1a584d103f2 0xdec061835108a2 0x154c02dc05f00b6 0x2fe2a8870080bf)) (q (w 0xdc01581ef1055 0x17e02f87428187 0x1a72062c0e7057d 0xdc46540e7942a) (w 0x16c2a8805e828f 0x17e1548ab880b7 0x96412d81fd10a9 0x3720fcc14b131e))) (q (q (w 0xdc07040dd806e 0xd2e01b83e881c3 0x38a06fc03701bd 0xdc20e40e3806e) (w 0xd5e01b841886a3 0xfba1bdc03707d9 0xdc1f5439b806e 0xfa601b841e87bb)) (q (w 0xdba1b6c03706d9 0xdc1b5436f806e 0xdc601b837086d7 0x1e4a1f5c0370fc1) (w 0xdc41a43ed806e 0x101601b882a87df 0x1742204c0371041 0xdc2a74419806e)))) (q (q (q (w 0x107601b86488837 0x1e3220fc03711c1 0xdc325443f806e 0x9e601b82788883) (w 0x1f12225c037124d 0xdc3d6444f806e 0x119601b879888a3 0x274a234c0371311)) (q (w 0xdc2de44a7806e 0x141e01b88a889cf 0x1e2a28fc03715f9 0xdc327454f806e) (w 0x16ae01b87908adf 0x151a2d9c0370c85 0xdc5894547806e 0x16f601b89ee8b77))) (q (q (w 0x18fa2e5c037100d 0xdc58e45d1806e 0x177e01b8a488bab 0x2cc22f9c037164d) (w 0xdc5a94605806e 0x17c601b85f08c1f 0x237a30dc0371085 0xdc5914621806e)) (q (w 0x93400481d8806f 0x18ce0048a248c53 0xdea31cc1d51379 0xd6c355463d8bd6) (w 0x1164393435b8d06 0x2b3c3314459863e 0x190600488688c7f 0x96c0ed8adb1379))))) (q (q (q (q (w 0x190e15e8abd0576 0x37a323c0871391 0x2b453c46498122 0x12ce25980e08c97) (w 0x227a0e0c1530381 0x70c031801d02a6 0x16a407080df038a 0x1832327c2230b12)) (q (w 0x70409d465182b2 0xafc32782bc8277 0x16a459641c18b9e 0xa3415c464f8b9e) (w 0x5dc2b2812104ba 0x7140e1813302e2 0x106a331c5cf0b52 0x1a6607186838b12))) (q (q (w 0x106a36dc80b083d 0x15543b246dd8b9e 0x62c44147158e82 0x1cbe2fb843a8e4f) (w 0x9e23b9c1db0b65 0xa8455e477b82f2 0xc3c18488c08f0b 0x18d60868634861f)) (q (w 0xfa23c5c1491501 0x188c1bf478d903a 0x1e3e13f885a8c47 0x12aa29ac28b0a69) (w 0xeac0a347918296 0x1e561d583e88f27 0xfa23ccc4770ec1 0x72c0c745ef8bde)))) (q (q (q (w 0x2c420d1c1a3066a 0xaa414241cb804e 0x1eae003837c8f4f 0x25923d6c0170ab1) (w 0xa406f47b7820e 0x1f861d5839a8f8b 0x10723fbc1090c35 0x41c30c48038c4a)) (q (w 0x62c062480789ee 0x202e21c8546818b 0x10fa409c0ff1189 0x1b6c2a248218bd6) (w 0x209e03f844a904b 0x179407183e506e1 0x20ae0f387b69053 0x107a22cc45906d9))) (q (q (w 0x26742e945038a06 0x207421b843507d2 0x177420f861705be 0x121c23442df863e) (w 0x4742654437891a 0xb0c16f45d38232 0x174c1d585dd086e 0xb0e18f841f110a)) (q (w 0xfa407183650735 0xb7e496841a81c7 0x110221bc6db1119 0x1dc406e4831915e) (w 0x17362e680de9067 0x209241ac6130881 0xd44e8482589ba 0x158a41fc1e70f7e))))))) (q (q (q (q (q (q (w 0x534540456380ca 0x213e2f2843e9087 0x20c2429c4471271 0xc7c1f44831863e) (w 0x1afc36083ab10ab 0x1522434c6b10d6a 0xcec19346db8db6 0xe1c1c185d690e7)) (q (w 0xb8431e843e8707 0x18f614986da870f 0x11a207dc0fb0bf9 0x20cc15d45fd88ee) (w 0x20d641a84ca8db7 0x9e243fc8f10835 0xf141d94895840a 0x14621bdc37b0736))) (q (q (w 0xa4c31e8545079e 0x37a28cc1070c76 0x97412f828f160a 0x106c3db85b30b12) (w 0x9d414685609137 0x2c6244ec0d9160e 0x2274225841915f6 0x67620d8573033a)) (q (w 0x226c147825f0062 0x41c2e382bd057e 0x227603986209137 0x101244fc32f0ed9) (w 0x7d2451c26100e6 0xa41f748a980ee 0x76c0f3857a915f 0x1254249854c916b)))) (q (q (q (w 0x125614585b28927 0x1c6438b89a50e19 0x1cf2386c70f0e36 0x15f4388471b905e) (w 0x79c2b6482f8d6e 0x20e41be83810adb 0x20bc437873f0882 0x92c52d806f0e8a)) (q (w 0x20435b80ff0022 0x13d2417c5510d0e 0x299c41c8381017a 0x18cc0ed878f0882) (w 0x26f43d88af30aa2 0x296c1268215105e 0x23223c7c0870496 0x1d04395873f0586))) (q (q (w 0x1074312870d0d6e 0x1ec431184850956 0x99442f482f95ae 0x1edc225829f0536) (w 0x232407f85f303ce 0x1b3435b86870e56 0x20bc4de87390e0a 0x296c126806f03fa)) (q (w 0x1e3c00880870496 0x1f82125c081042a 0x69c0c7424d85c2 0x1554125405d80ba) (w 0x1e3e01a86bc8497 0x194a1aac35506f1 0x62c26947e18542 0xefe1eb83be905f))))) (q (q (q (q (w 0x16923e3c6830f8d 0x1adc39585f10fd6 0x1be434387230d3a 0x1da43e788ae8b4b) (w 0x19422f8c0d10cce 0x214409746518606 0xbfc278472382ba 0x11c46c42fb85f6)) (q (w 0xdfc1a4837c89e3 0x1e6e009879a8ed3 0x139a3f5c0290ce5 0x95a3e1c44b0f86) (w 0x4445c424b8496 0x14cc25f485f8026 0x1f263e484a90642 0x29bc213854b1321))) (q (q (w 0xcd424088c70a1e 0x155a457c995042a 0x2c415582a7152a 0x144c26787bd0512) (w 0xdfc3e488af10de 0x204004837d0ed2 0x265410a800f010e 0xd5c39542ab90be)) (q (w 0x1efc1d185c70fce 0x14b4436816301ea 0xa9c2ab80b11076 0x218c0478a7300be) (w 0x96c26787bd0512 0x5244de8143132a 0x964005886f0632 0x29ba02fc85f042a)))) (q (q (q (w 0xdfc457805f0f06 0x964005814f0ed2 0x217c4ca82150556 0x50c22680b080bf) (w 0x58e10a825910da 0x79c155c6dd0571 0xa2c0b18633137a 0x133c3de828910c6)) (q (w 0x96c42f821510de 0x53c3e44163932a 0xdfc2388163115e 0x217c10a837d0ed2) (w 0x265402f855314de 0x58e0058b4c80bf 0x17c38e85550e21 0x1e5c220405f82c6))) (q (q (w 0x11364ef86b086af 0x1c8c296ca73101d 0x57410a88bb034a 0x94c12c89910462) (w 0xca41bf415d842a 0x9420d2c04905ea 0x2bc57c42318496 0x50c13482308497)) (q (w 0x1b76130868c84a7 0x4ba391c0ff0d19 0x414348452d8a5a 0x1f2607f88a28f07) (w 0x166a3f3c8d512f9 0x9fc314459b8232 0x30e08080c28c53 0x29ca001c00302d9)))))) (q (q (q (q (q (w 0x2d3a0b6c2a9054a 0x1f4458a81650092 0xe3c32242a585ee 0xbcc5ad89b48553) (w 0x1c82407c7cb0b6e 0x116622c836f16ca 0x98416f4721909e 0x228e275890c90c7)) (q (w 0x22be4ff81651411 0x1be242ac09f10a9 0x1cac3738687113a 0x56c47e48b78d6e) (w 0x227644e8680917f 0x112a460c68301bd 0x2f441848c580e6 0x231e39587110e7e))) (q (q (w 0xf62465c21f0419 0x1bca066c0f5019a 0x1ac438786e1113a 0x22760f786548e1f) (w 0x1ada467c1ef0b65 0xa8438148d5958a 0x10c240fc81f0d2e 0x1ec2207c42d081e)) (q (w 0x1fc35e44318026 0x16fc51388d98dd6 0xd2c54683dd0696 0x238632c85b291bf) (w 0x15244f1819f0ac1 0x67e15e82bb02aa 0x9cc00e81970b35 0x1554361459b84ea)))) (q (q (q (w 0xe6a474c3f511c7 0x22e1d588f90116 0x1a5a478c31f06d9 0x2a8c37b8093012a) (w 0x2560bc87188127 0x10fc3c685711051 0x1bde01a831f083e 0x1ef23c6c1e709e9)) (q (w 0x1a3a0d3c1b1034e 0x2c342b041b1820a 0x20a612e825f13ca 0x1312101c07d0405) (w 0x12721a2c33b068a 0xf0247dc15902a6 0xc4e23f82ed0626 0x16f42e3823b0fad))) (q (q (w 0xa4c0bc81070a9e 0x1bfc23b86fc8783 0x240651486ec91fb 0x764485c0130c45) (w 0x5e43da490f8096 0x24962f283709223 0x107426185a3162d 0xb84427837108d6)) (q (w 0x24a62ce8182924f 0x962495c8210735 0x22c426c492d94ea 0x14c419c48b189a2) (w 0x24fc1fa43398946 0xd7c02f44a381ea 0x2b407b87b6925f 0x76c12d80db10a2))))) (q (q (q (q (w 0x44127493183ae 0x17c207837f04fe 0x524540804906be 0x24f626e875e9273) (w 0x5bc3b085bb0eb9 0x1ecc24289ab1502 0x524118835f00be 0x8c449c83190eca)) (q (w 0x1240a4824b1262 0x24e2498c35f00be 0x40418c87b704b6 0x1d243a686bb0b76) (w 0x5bc125866b0ea2 0x5240eb81db1502 0x1ecc24289ab0092 0x92e498835f00be))) (q (q (w 0xcfc0d0858b064d 0xa7435041a18916 0x131c24384770276 0x6c08b81530342) (w 0x106c2d481c30b7a 0x6e11184410c26 0xc9c3368341009d 0x178447d815710e6)) (q (w 0x12341d785670ef2 0xa040fe85010a0a 0x4640b784c302f6 0x218422087970036) (w 0xa2c3db8223083e 0x70200dc2c50b66 0x1b04338804f8052 0x6c3a786d302af)))) (q (q (q (w 0x6e07b841b058a 0x16b20abc70902ad 0x5bc3bc8281075e 0x1e5c23b85bb11f6) (w 0x68620f88610882 0x106c0d0804f0d79 0x16cc14587b70446 0xb1622086130ba6)) (q (w 0xb1616287c50d5d 0xb1432f81a10cd9 0x88c56b841b02ae 0x174c2d9828b0f6e) (w 0x6c40284410c26 0x2b40578ad701ee 0x11043098411011e 0x4ec0d081568037))) (q (q (w 0x65431f848b0592 0x63c0e184c9106a 0x88c145828502de 0x26f411c87b70b66) (w 0x184c2e9841b0b52 0xefc06541578882 0x1f3c07b84430856 0xc64194815701ea)) (q (w 0x8e400d840f09e2 0x26ac21f85710af2 0x17c12589bd090a 0x92c4de81e706be) (w 0x13e0f2804e8037 0x13a0abc0af09e1 0x1b4433786bf0202 0x106c00d87070e96)))))))))) (q (q (q (q (q (w 0x6e12589bd02ae 0x19b414c813515a9 0x23840f3829d0b3a 0x195c329856505ee) (w 0xbc43786690cbe 0x37c03d80270052 0x112c2b885a915ae 0x26f4136843f0836)) (q (w 0x2b407b808f0982 0x24820c7c32f081e 0x21bc0048a5b1482 0x53c17b89af0642) (w 0xe820d0c32f11d6 0x22c4013889f1186 0x1f9c0c7865503ca 0x23ac1c081a10906))) (q (q (w 0x92c4de801b065e 0x6e0ab835f00be 0x4c008837509b1 0x684437840f0906) (w 0xf41af805f065e 0x14ec1ca88c8831f 0x26f40b7878a8343 0x1cfc38d878d098e)) (q (w 0x12144d580bd0e82 0x110430c86130342 0x63c1c08395020e 0x18520d0c35f00be) (w 0x10aa125c73f0e36 0x128c221847307a2 0xd7c02f80f5015a 0x6c0d08157045e)))) (q (q (q (w 0xa7601e87aa8533 0x1f4a02eca3900b9 0x96c2ad803d014a 0x173c01e89bd0f7e) (w 0x83c53540a58836 0x1edc12d8231049e 0x2c7c53381f303b6 0xf4052814903ae)) (q (w 0x29614c801b0342 0xa2c0eb805d0509 0x96c3db82df03b6 0x4c003801104ae) (w 0x63c056803d06fa 0x1e14c801b0342 0x55c46681110049 0x294003829d007a))) (q (q (w 0x8c2003c01b0342 0x79c403401b8a66 0x1762568381004b 0x296c267816914fd) (w 0x6c02e884111d6 0x26ac24287b3137a 0xd7c02f814f135e 0x5a429984ba80bb)) (q (w 0x94c25e40a580ba 0x13fc39241118972 0x1234243872d0e9e 0x1cdc204869a82af) (w 0xc44088418f8f2a 0x29452d88f506fa 0x149c29c40a580ba 0x23dc41b883d041e))))) (q (q (q (q (w 0xd7c02f85510aaa 0x44652d88f506fa 0x1e320d0c755120d 0x29d417e824f89b6) (w 0x155c1c881a105b2 0x26f41be83810906 0xd7c02f81070c32 0x1ecc47b80a50222)) (q (w 0xdfc0038769066a 0x44602e8a5b11ea 0x13941d082d314e9 0x120c47b81110aa6) (w 0xdf41af805f00ba 0xdfc0038769066a 0x2b0a02eca5b11ea 0x48c09381430006))) (q (q (w 0x1ecc05281f700ba 0xdfc0038769066a 0x23fa001ca5b11ea 0x1ecc06d8623041e) (w 0x1f3a02ec0490292 0x19ca052c0f5127e 0x24fc06dc6c30202 0x4460f387b701ea)) (q (w 0x75c0c2812703f5 0x1240a48a8100ba 0x1edc2aa80a480bb 0x1744de86590222) (w 0xe003800304b6 0x95c12c816914e9 0x43c49f405d8922 0x424c8504814b)))) (q (q (w 0x22c00b8099156e 0x204c0e0822304ca 0xeac0f385f30f7e 0x1cd436a868f0d86) (w 0x1d74394870b0eca 0x17ac2b8826d0472 0x106c2d485cf087e 0x1c20f886102ae)) (w 0x60018743014a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5030636814205759155844634212950048),(1,963884132261617808),(3,986405980031377591),(13,1121524412870746278),(18,6979977263),(27,10551893420373096783894),(39,1072086299601811589398001868817),(45,1094496220117393614),(46,8597025012095827361942),(47,133603213631566),(48,10470162465),(56,1058470171273437386),(73,8043618172539943247899),(74,8634004010904221769771),(80,14942272563558670942235),(81,76473229087284912872612040),(82,1013423727894061201),(83,222849156487367541195838472202),(91,1072111691360831840131811246127),(94,138554170409069),(95,16980066362),(97,355815158968401937),(98,11806974655902626807840),(101,66498447071048940483936400),(102,67707963312575267686416417),(109,136350046224417),(110,1288047087694594070),(111,1288047087694594062),(112,1288047087694561294),(113,57496048109911269118111202800784588822),(114,123709756268701),(115,15033663521),(116,1035951071811723303),(123,86871888756769),(124,73450656103665879947215002),(125,1441184320109928477),(129,6973639401789924311054),(131,413),(143,1657522581810946093),(144,14905419600110310195234),(154,2089335797133173826439968242941962),(156,1324114368627277863),(157,411078048925822023393198867443441444667426),(162,8929264587446643253417),(163,50583642456090),(171,1666464917665529957),(174,1094477526070411414),(175,1117019716349255887),(177,133603213631631),(182,1139535512979595432),(191,19949416053143706691321866),(192,10994736874783114616842),(193,10994736881380184383498),(199,57494222524706741202570251264210501658),(200,1053944579131490446),(201,127005405601937),(206,136123914096138964260731154650880610000906),(207,7870515857365382719099762496520224),(209,70730204164734479723012267),(210,986406529787338927),(211,1094477526070567053),(212,1058470170803519662),(214,14497276047),(216,16643268637),(217,9298226495469085237418),(218,16913375373),(224,8782530966338077492384473463119886),(229,936862535234707471),(250,2029367053930090143766),(252,571983612963129055019895357466),(257,11437373171306787553299),(260,133605160050901),(261,282280554095039643588122443794),(262,34456821090472030252523530),(275,63140865383266934065693321275441217602),(277,103916131229862),(279,10604478497),(280,1121499123901980838),(282,1135043461982617789),(283,127558852731055),(293,109417084888105861600141386),(294,103367400792108542871592982),(295,202326044966959),(297,136901748514985),(315,52174511276858908223245567086349860904),(316,32438948806682),(330,11585118260682304167978),(331,11585118260681968443421),(338,136354945687727),(340,1026938926769234065),(341,4026990640),(352,136351656149024),(353,37783175096029308653264927),(355,12470512451469814947858),(358,289712427452832603640900894772),(367,4026990624),(369,1468220762757857351),(370,1468229559589126215),(371,12765845015779298992207),(373,13356005718149586182223),(375,981886984086872220),(381,202317387866183),(382,1062978719843836077),(387,8412701699742960402574),(389,166029410222094),(390,127007083249801),(391,1058466323519627465),(393,1094503917571203273),(397,247615514018881117783834509330),(400,127007620407462),(405,481935743771074586),(412,127008761389254),(414,1630361895557636173),(418,1630361895557537869),(419,202317388120111),(421,1540279456911474758),(422,129207784546474),(423,111611974123661),(424,1558296054712582170),(425,119857237147681),(426,7637875395503328444557),(427,359),(428,11807051182453622693920),(429,117659959279639),(433,127008760971415),(435,1630371791766110250),(436,127005942538399),(437,1504246261309063238),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(441,68917073739273562312286415),(445,846853145309220564801958363154),(449,15052993570294656000066),(451,463919145969901590),(455,1026937277300465809),(459,1026944424327389329),(460,11812593815),(461,1540278906820018198),(462,123159329751184),(463,1378133375638200343),(472,194621209362531),(473,12470512453668838203410),(480,4612167936026800947247),(484,112443752373284640605503538),(486,1121529913046393045),(490,133605831123122),(492,123155906789409),(493,9298276039463033053394),(494,1540279456911474710),(495,6936786507619185672332),(497,9298217483321558515866),(499,8966135553199758074039),(500,1558295504352788506),(501,2213825479221526577166),(502,17594266599438),(503,14508844000472858901004302),(504,56524034363536096271450254),(506,15033679905),(514,2066251526631850164238),(516,68722698223645),(518,1094498968359354550),(523,1135020366264647741),(524,30790016974870),(525,432),(526,420),(527,416),(528,8966144560948835467414),(530,128657693171867),(535,986403780672307293),(536,1058455326389821582),(539,68726658138172),(543,428),(544,424),(546,9335174031210079281335),(547,1026942225773822109),(548,109417084888092659004588074),(549,17594266632214),(550,113260301500449),(551,68723436568618),(552,68726658236496),(553,1121523314097250473),(554,1094498968963555482),(555,127008761372847),(556,827014676889565655717609332750),(557,12765628834750780792858),(558,68723436552224),(559,11807033199945648136224),(560,8296213655892576140887563882840074),(561,15033565217),(562,517972787932479526),(563,10671570977),(564,63779392733266),(565,463901001343385614),(566,128652524994609),(572,194620672491619),(573,194621209395299),(574,10551947470165694996502),(576,15705358563),(577,16242229475),(578,16242262243),(585,139103590645948),(586,12683968544),(593,123159195344929),(595,32438814507037),(601,14508844018487257410486286),(607,136355079848104),(625,936862535504150543),(626,1139539913509134509),(627,32989308665882),(628,138554371817644),(629,138554371571884),(641,63779392602162),(643,563008782595391505),(644,136355885244595),(646,123709622509772),(649,1094498968896454834),(652,13724940603472738738228),(653,10884029392041627942946),(654,100954456558823269682831407),(655,68726658187306),(656,1121529913046163637),(657,1139544311555645621),(658,986391685037965471),(660,79167052046352),(662,1094473677444317352),(666,1711489367120257131),(667,175925887434799),(673,1058460275534569670),(675,1032515441575152628765896966170),(679,481918149437308975),(684,1751936541212688394),(685,114363102060686),(686,1769950939722170378),(687,113811266068646),(688,14315123789751604543522),(689,2312442300355490579888528234397719),(690,1823994135250616330),(691,1842008533760098314),(692,15089887040847405711394),(693,96218677297201),(694,1657393389530382383),(695,68726658039856),(696,3514655),(697,3547451),(698,1630371791766306890),(699,1089990971021189270),(701,96768164479022),(702,355810211233259542),(703,3383583),(705,2547999),(707,932341891634380959),(708,3547423),(710,14794739135668052885538),(711,503638508409663170661393010583121042931746),(712,12064621012759039246370),(713,1094498968963571890),(714,355801964828901393),(716,3186987),(717,52174349017582079009859655311515041832),(719,120409073909919),(720,9298217483319410770074),(721,3449191),(722,4543799557759496850596628164657184),(723,1441288232414609440),(724,3547439),(725,68723436544032),(728,3383607),(729,4026925088),(730,2548015),(731,15503999119),(732,3547447),(734,26391433527334),(735,12617969311018801094687),(736,123155772317757),(737,13208332681418425950255),(738,10551929453568162258970),(741,463901001410535438),(742,2066251526631850197006),(743,3547457),(744,32989308600346),(746,355801964828868625),(747,15052993570294320398402),(748,3318087),(750,27506272499040244306853919),(751,4612095878432226017311),(753,3481935),(754,3514703),(756,3449175),(757,3514711),(759,1292583126337929242),(760,67706266013901072122503190),(761,4026916896),(762,3514715),(764,1040451374918820039),(765,11437373169657520209951),(766,522480785875066962),(769,138553498763325),(770,517946946456313882),(771,11585073225236054728730),(772,1040450824424702118),(774,31738066224962816010682402),(775,708167595791243854139286085654),(776,8523422700980246069390),(777,3481963),(779,481935743771099215),(781,30789479956497),(782,103915594293390),(783,1135011021960085660),(784,409860003831472150),(785,1053962173465280654),(786,3449203),(787,118208238706833),(788,6899906540717217112215),(793,100617059385495),(794,1013412731167154326),(795,1053945129088696474),(796,96768432914478),(798,68726725247035),(800,133055538454671),(801,1441278886632980512),(802,118211460325521),(803,118761685901495),(804,10551803340134145040398),(805,68916852234211894783967389),(806,4243215057748501389391),(807,130872972157180921396854798),(808,31738066265497961972989986),(817,71946493676244855658828510660783128590),(833,287),(844,17044175241230),(849,1135035759427665981),(876,61057653792546199668441134),(877,2213861508018545573910),(878,128649974456375),(881,1035883993079472151),(890,963872585442344983),(891,32342123373969347006685210),(902,7505090787060779112545627602010162),(903,65894058065325255209631776),(906,1982578),(909,1053968771675218019),(912,70730646931632084994351118),(913,128649974259743),(915,1058448728514699406),(919,15052962048396000591900),(940,1135006073687965820),(948,113813212414094),(949,125359158403281),(950,113813011112078),(951,16644177969),(952,2629919),(953,11878760480),(954,1040432130981970062),(955,1053962723422486682),(956,264949393987766175309473579026),(957,481917599077490714),(958,1008908577219534875),(959,1094503917638443206),(960,2072800),(961,138546786869277),(962,1441220603389673501),(963,118761685909711),(964,2072824),(965,113811735830698),(967,8486213898727913283599),(968,1040455772025577647),(969,517964540790104090),(970,12765664862997775466522),(971,3481959),(972,1117021358166696035),(973,13960339623),(974,113813011087511),(975,1058466873409683663),(976,74962366992199753001402566),(977,1094495670428688586),(978,114363102445719),(979,1139513521673158810),(980,8412692695292820635790),(982,14351864145614947368975),(983,109412145684622),(984,1058448728514674830),(986,11142297321521979711530),(987,3758489632),(988,101167352111254),(989,8634058125027579388063),(990,1094478076094898346),(991,175925618925600),(992,129206173704365),(993,55617339480852335115362330),(995,409860003831472142),(996,247724369865023502),(997,1040455773166624934),(998,11142315338119512449038),(999,123155906691105),(1000,127558852591791),(1001,1013423728900579470),(1002,1013397337400287374),(1003,1441220604195176496),(1004,9298276039463032807607),(1005,986391134678106271),(1006,73148683042801838890270862),(1007,1044962122311065775),(1008,702640715096104976),(1009,932341340871843994),(1010,3449143),(1011,8929282601847367581901),(1012,3416379),(1013,1116971875579453455),(1014,15975362285431414972430),(1015,145657470096019569166547312004427082432546),(1016,8412728729038447321295),(1017,1135011021960126620),(1018,3481903),(1019,30789479899153),(1020,96218006151318),(1021,1396217593001721878),(1022,1026944424327389391),(1023,11812593834),(1024,166029410254886),(1025,371),(1028,1040432131183337622),(1029,1032515441575152628214060523546),(1030,14315123807345938333762),(1031,8523422707028097401039),(1032,986391133402873998),(1034,932341340804694166),(1035,18136064257745605194104854),(1036,1094504467595583658),(1037,2213825487468333629454),(1038,3416411),(1039,138550948626493),(1040,343),(1041,8966158060200966676649),(1042,68727262240828),(1043,391843406298734618),(1044,7870322672225898957079418149060642),(1045,3758481440),(1046,8633787858466026315806),(1047,1062978719843836079),(1048,486447589735653418),(1049,1445673074652561430),(1050,58830449360938),(1051,8265118739953760731278),(1052,3481969),(1053,1135030266030686301),(1054,123159598211216),(1055,2914837791066583990303),(1056,127007553347726),(1057,127007485976746),(1058,120410080493651),(1059,1094503917571063974),(1060,1026938926433427615),(1061,7933032288087505485960),(1062,8486484158686758821927),(1063,335),(1064,102816753819802),(1065,71032804604059206840443037),(1066,104576031409769848825667615),(1067,16624574905800796888285198),(1068,1094503917638443174),(1069,8929278094399113904282),(1070,129204025663563),(1071,133604018970807),(1072,3416435),(1073,32989040082969),(1074,16643465271),(1075,1117021362932006955),(1076,7018312956572696246439134701535258),(1077,101716571013289),(1078,113810192195734),(1079,1058466322848465038),(1080,127008760971335),(1082,8412701700842472407194),(1083,96218408665131),(1084,121510666354899),(1085,1058448728581857422),(1086,15032852535),(1087,30239925518358),(1088,2213861520664204410902),(1089,96218677321870),(1090,3416427),(1091,837765749569536142),(1092,11031603344631304355874),(1093,123151141232663),(1094,1711436585058926652),(1095,1013423728900710542),(1096,842269349196808334),(1097,8412728729038447386839),(1098,517946396431958042),(1099,968389380955103382),(1100,14430126247),(1101,2028436574840827119644608366379039),(1102,86871082672158),(1103,1058466322848489614),(1104,99517681959056),(1105,76170997623369657875005612),(1106,118211594543254),(1107,8966135553749580988598),(1108,3209981194295912431641),(1109,1026942225236975816),(1110,1026944424931451080),(1111,1040455770481967273),(1113,932356186829086879),(1114,11141234737),(1115,8265123232007442382880),(1116,1094477526070509718),(1117,1094477526070542490),(1118,1035858154019414040),(1119,100617193595030),(1120,17594266632206),(1122,247715573772009497),(1123,9298212978622352441386),(1125,34456821090474779031592970),(1127,4026794001),(1128,1441220603993653277),(1129,1040449725517127830),(1130,1008919576832237583),(1131,1099011914909311159),(1132,8486322015906839584791),(1133,986376289995956366),(1134,102815746965565),(1135,846820507706706249576388157522),(1136,95667175784480),(1137,15100788766),(1138,87421510402081),(1139,14497276114),(1140,10603470878),(1142,118211594543306),(1143,109412078534798),(1144,12322906976431257542670),(1145,1117019716348993702),(1146,13356171447),(1148,12618090910408166268998),(1149,1612345298024603689),(1150,8634112156672665083962),(1152,8634112154473641828406),(1153,1121529913046130869),(1154,127008761307311),(1156,9298276039463033012434),(1157,1053962173465026702),(1158,8707921672962785788108),(1159,8634058125026035843231),(1160,91277847448039477437923375),(1161,103915862737067),(1162,1040450275608510671),(1163,10551893412126692425745),(1164,1441182120482701337),(1165,15089999657227509891106),(1166,127007486197935),(1167,16617114724944771795730637837180223498),(1169,1526756559844163594),(1170,1932087675817869326),(1171,32342566095827116572925966),(1172,14905446625006609326090),(1173,47834259308566),(1174,68915671624570731414995094),(1175,133604555841719),(1177,9298253517067185127626),(1178,9298217483321558556876),(1179,2028466291749552967052931537059858),(1181,113813010702478),(1182,1135033557250302054),(1183,113811735707807),(1184,2029353538183405707286),(1185,1053956124741918895),(1187,468418345470132256),(1188,118211594076303),(1189,1666456664415027250),(1190,8929206035155875692742),(1191,623996742166823858302160109778),(1192,8966176092744169758924),(1194,481935193277063182),(1195,87971601793169),(1198,127008090284182),(1199,133053592027315),(1200,1089973926376063130),(1203,133606435258599),(1204,824256598410469415),(1205,1094477526137757862),(1206,833266548525547670),(1208,1089973376687325334),(1209,1089998115900416159),(1210,12618090908207934595091),(1211,1121521666105204940),(1212,8670987640872774353070),(1213,127008090284215),(1215,1441220604195176480),(1217,8929070911221921120426),(1218,12322906976431257542726),(1219,247606446115881703097323814922),(1221,129758144053347),(1222,130306826453197),(1223,1040432681274695830),(1224,1094478076094898330),(1225,1121529911972421813),(1226,133603213639863),(1227,932332544577454225),(1229,932333094467485841),(1231,1040445877025063113),(1232,1842027226665984034),(1233,10551929453568162258958),(1235,113810125045910),(1237,127008761307319),(1238,127558852665510),(1239,127558852665527),(1240,133055538471123),(1242,118761685827751),(1243,2029358041783033077782),(1244,114363102470286),(1245,9298276039463032750258),(1246,1425454),(1247,100616454479923),(1248,8375664079363223412878),(1250,16711598134),(1251,1490998),(1253,16980033590),(1254,2150183023526277184971203076702218),(1255,119852807692343),(1258,15089733922307694649371),(1259,15100985398),(1260,1058448728716075162),(1261,86865244250142),(1262,1094503917571096746),(1264,1026938926433222798),(1268,14942272563556993196059),(1270,1441184319908610073),(1272,102816485294234),(1275,1058449279075868826),(1277,118209782366383),(1278,109413152407694),(1280,1013412731167154318),(1281,936862535235526815),(1282,8670987648019868508330),(1283,8670987648019868377263),(1284,1040428282691272873),(1285,10551947455322220896270),(1286,9187446931491174793366),(1287,15033876537),(1292,11437499272096421175334),(1293,1121523865061097589),(1295,118209245339802),(1296,100617260753046),(1297,968376735967207581),(1301,91819959640206),(1302,1053929182612791326),(1303,127005405601934),(1304,127008761053359),(1305,96768768680081),(1306,792729753094504593),(1307,100066161795102),(1309,990912328639144093),(1310,1121523315976298665),(1311,1294366),(1313,1058466322915647630),(1314,1013423729169260689),(1315,136355079921832),(1317,23878056036510077672480790),(1318,128104850071694),(1319,7600878300365559554063),(1321,13208386729564038815782),(1322,96768767614991),(1324,9298194954321929101383),(1325,12349530255),(1326,1117019716348870822),(1327,8707921672960638042284),(1328,101167352111263),(1329,123159127916625),(1330,1013406134097330321),(1331,114363102257303),(1332,1135036313881641130),(1333,136351522848936),(1334,13355924648408021327914),(1337,124806650757288),(1338,8412557571359201657000),(1339,990912328102273181),(1340,68915671624569631903293594),(1341,1058448728514674833),(1342,8412557571909225906343),(1344,113811198918822),(1345,127558852731046),(1347,1135036313881764015),(1348,1040432681274720431),(1350,8486430102296889712670),(1351,129207314809039),(1352,11437499272096421175318),(1353,8375664084311025746090),(1355,1139513522210095258),(1358,1053941280395296874),(1359,927840490828922958),(1360,8486430115490425069607),(1362,8486484121854260568154),(1363,1008926177123721291),(1364,118761685925911),(1366,8485749997727039873047),(1367,123157383315624),(1368,1035926881885814886),(1369,1117019163639275559),(1370,11437373169657520111647),(1371,411077715929231053555777641852316439298066),(1372,8966176069101918019757),(1373,10738720922),(1374,175925887361056),(1381,96723363782084074471358512),(1382,96768768680078),(1384,102815075917981),(1385,35365286531782855188946978),(1386,747805852612901954708832616486),(1387,1753174),(1388,100617260679327),(1390,1117019716348993711),(1391,9150625516330419536014),(1393,109414243783225349371682914),(1395,123707608785053),(1396,100617260679191),(1397,788217906391629969),(1398,1914089222441812010),(1400,1040432130981044275),(1401,101167352119471),(1402,113811735838895),(1404,100617059295386),(1405,14351864159359312584731),(1407,123709756661965),(1408,6288294709540321106910483858055195),(1409,1657393389530578992),(1410,2028404386283927211470834052096027),(1411,117570471175457090184601610),(1412,1010270902270495160034423898162),(1413,122406174417886809864421391),(1416,936862535235256395),(1420,117269494108169190139822114),(1423,842269349196734606),(1424,16644489273),(1426,824254950418817166),(1428,127008761258153),(1433,128658095661223),(1434,13208332681419566997542),(1436,111829881506892948957519927),(1437,1026919682966642856),(1438,108203104088588605979025455),(1439,708177872841491411418101317646),(1440,7600896314764337471503),(1441,136345280569367),(1442,981883686357368922),(1443,1135035762783133774),(1445,8670987648569691291822),(1448,1026938926433222801),(1450,109412029908202684592807978),(1452,1040450275608486038),(1453,69823878775441777262977166),(1454,100616052662417),(1455,123707340349585),(1456,133605361377423),(1457,9150625516330956480680),(1459,8966176091094701007063),(1461,1013397337870090382),(1464,136349911326779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539051,get4 s2539051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c045c0ff0d85 0x1d0c05280010223 0x649789bd0006 0xc052c3950e85) (w 0xc01e80011082 0x299c16b892c8003 0x29ec54083950346 0x2c7c0a481d7164a)) (q (w 0x1c3a18127807a 0x93a000c0010006 0xcd408382fd0c32 0x1e6c3b4837f0702) (w 0x8c447a848314fa 0xc01e8007132a 0x128a0a1c9bd0002 0x20ac4de41a18aaa))) (q (q (w 0x40a1825b0342 0x68612d882a8287 0x50c0a7801b135d 0x4ac55741438002) (w 0x50c096800104a6 0x1eda095c0010aaa 0x8c40ed84a304b6 0x4ac0a481d7024e)) (q (w 0x1c001803d0002 0x44438aae8003 0x1692001c0490292 0x6d42684007903e) (w 0x207c4674127869e 0xd54011412b8cce 0x2d409583df069e 0x1544089886f055a)))) (q (q (q (w 0x5845928a6111ea 0x40c888870006 0x128c024814903ae 0x15c02880c68007) (w 0x1240eb81fb14ce 0x8b412b822b024a 0x221c0a4826704a2 0x64447a886f016a)) (q (w 0x99c53080490292 0x128c00380010006 0x21bc12881fd14c2 0x644001826711ea) (w 0x154402481490002 0x1e027841a8007 0x13e37c85ab0e89 0x400189bd0aa2))) (q (q (w 0x25fc3b8847c8007 0x31e004855a80a3 0x155439d808716a1 0x191c17a88368227) (w 0x2832089c1130aaa 0x21c17a81130016 0x155425185550006 0x44e04388a48007)) (q (w 0x27da095c1491379 0x26f2096c9d90c3e 0x4c445a41438732 0x266c23141a3848e) (w 0x76c0f3863883ef 0x8b62aa869c8457 0x207a127c1251141 0x239a14cc28b050a))))) (q (q (q (q (w 0x3c1b1429d87b6 0x16dc0a68ade855b 0xc540b584be858b 0xb2645a87b682d7) (w 0x3ca116c22d0d49 0xb4e022814907e2 0x6cc26942d78102 0xb6600789e08367)) (q (w 0x2d6a104c4070411 0x25ca17ec48f008e 0xc463c8801105a6 0x96445f82291675) (w 0x43c575431594c2 0xcfe1088512864f 0xc521a0c5550e01 0x29b436843158392))) (q (q (w 0x1c421a7c119023a 0x1462195c73f0656 0x268427e83558c62 0x137414a84c7089e) (w 0x106c2b984410c26 0xd521b1c293104a 0x34c12243559342 0x9740ff897f09ce)) (q (w 0xa4c20d85b90b9e 0xa5c04f843a86eb 0xd542fb82050c0e 0xa4c20d85731342) (w 0xa5e1ba863d0686 0xd8c27e82cd09e5 0x20e414a84c7089e 0x106c2b984410c26)))) (q (q (q (w 0xd0c1498825079e 0x1fba14ac4dd0c7a 0x97c1a182950606 0x20e43eb856f09e6) (w 0xf3c20d85cf0882 0x137431e8293104a 0x1c740af8ad6852b 0x130c27d836b0696)) (q (w 0x1592166c5eb0bca 0x1d74166850500d6 0x175c17f8305095e 0x10fc3a9870b0daa) (w 0x20941e7841f10c2 0x5f426e863d0526 0x11dc306417d8e02 0x13bc0be82cb067a))) (q (q (w 0x268431e84410c26 0x48438084dd06aa 0x1d4c0f686d503d6 0x1b0c2c3871c82fb) (w 0x5f422882970706 0x13e41028607090a 0x26841aa89bd02de 0xa540ed81e706c6)) (q (w 0x15cc3a9870b0daa 0xa4c41283cf0836 0x1c043b084dd0c7a 0x1bc04788e482fb) (w 0x25fc12284e70d86 0x5f412e81ff06ea 0xa4c20d85b90b9e 0xe9430b417d8e02)))))) (q (q (q (q (q (w 0x27b45824297886a 0xb3608085948597 0xc0e0f082650f6d 0x264225806707d1) (w 0x1eda182c43f0bea 0x243d8434384c2 0x1ec071434b801e 0x8a440440e3875a)) (q (w 0x209411282de86c7 0x12a2112c9a11236 0x150a0adc16502b6 0x6ac5494165871a) (w 0x52c0e98a890502 0x10b429a828486d7 0x15d4263831902de 0x13b42de437589ba))) (q (q (w 0xe0e220879714a6 0xb4a1ccc84f1309 0x155434742d3810a 0xe960f784a68743) (w 0x1c52175c47705d5 0xad42de43ad908e 0x3d431343bf8ba2 0x28640dc827287a3)) (q (w 0x164c38a41b9840a 0x196c01586e087b7 0xfc644586e687bf 0xe6e1cd83ab0e69) (w 0x3ca203c0730741 0xb74588440f9292 0x20d423b8714886b 0x1d8424086230b26)))) (q (q (q (w 0x1d740b7818b04fe 0xbd4024837f0632 0x10ec16c8a808877 0x2d216cc0490eaa) (w 0x1243aa886f1092 0x15343b3443b85ea 0x140426d853f0a2a 0x11043128613098a)) (q (w 0x11dc302828b083a 0x229c3778715040a 0x120431184251286 0xc64047875d0ec2) (w 0x1c0417a804906fe 0x1bba16cc2d90876 0x23c1f08001104e 0x109642182d90e52))) (q (q (w 0x12c21dc3ed0d85 0x1dcc0ea4451804e 0x21fa0eac28b08a2 0x1bbc0ea828103fa) (w 0x75654081310f16 0x1a3a228c0491105 0x12430e40fd81fa 0x11444f8828514d6)) (q (w 0x344088842488a3 0x1dc347442588a2 0x1bbc07a81d5091f 0x3c0a4872910da) (w 0x1240ec884305b2 0x75622884250d86 0xb663b089550e69 0x1cc59080ff1101))))) (q (q (q (q (w 0x1bbc361828b0d1e 0xa240fe88bb050a 0x1146022861c884b 0x114228888314d5) (w 0x10964f88285084a 0x15ac14581110b65 0x10944af8af90292 0x14f42344425850a)) (q (w 0x110430984c50c2e 0x10941444451863e 0xb32248c18b084b 0x1b0c248871d011e) (w 0xec0c581d50ce6 0x121422b42cd808a 0x67a24cc2cd16c2 0x15640cfc4330542))) (q (q (w 0xc8c3b3842d014e 0x5bc41a85530632 0x12643ae842508ee 0x1d0c48b808f00c6) (w 0x17542e3863b0ae2 0x2d8438a8107087e 0x1b543a9870b04da 0xb3438e86c30ec2)) (q (w 0xec06d86730822 0x2d0c2ea4323808a 0x36c339871d0d86 0xc8c39480450076) (w 0x1d741e785fc8647 0x12141d487910c2e 0x101c377815d0e2a 0x23c04e8559101a)))) (q (q (q (w 0x1d0c1b8891705ba 0xe142f1857100de 0x10fc2ea83050712 0x1d4c38582d90882) (w 0x1d8439a831f0daa 0x114361802701fa 0x3f619182cd0e3a 0x19ca166c5530ecd)) (q (w 0x3f602480fd0076 0x230216cc89d0f6d 0x1d40614323806a 0xe16294865480eb) (w 0xe1408481010cf1 0x46c08b8856870b 0xa4c13a43898232 0x26407143a9813e))) (q (q (w 0xdb649b836c81c7 0x554102825d0b35 0x128e03784188933 0x225410281bf10fd) (w 0x12ee40c87148973 0x86a1ddc3bb0e29 0x84438a421b89f2 0x84e10987148423)) (q (w 0x1c5225ec50f0e29 0x11fc38a44c38a22 0x121627c848488ff 0x862268c50b0e29) (w 0xedc38a421989f2 0xee61dc8714876f 0x1c521e1c4f90785 0x13e42414215842a))))))) (q (q (q (q (q (q (w 0x115622a87148907 0x1c52277c9090e29 0x253c38a44f19172 0x13f627c894c89f7) (w 0x1c5227fc77f0e29 0xf3438a43d587aa 0x142e27c8972879b 0x1c52287c9950e29)) (q (w 0x229c38a45118f42 0x149e27c89708a33 0x1c52222c4450e29 0x148438a45299266) (w 0x14ce4a887148a43 0x1c5229ac9bb0e29 0x235c38a453d92ce 0x156e3de87148a87))) (q (q (w 0x1c522b5c96b0e29 0x103438a456f9326 0x15e655c8714881b 0x1c52210c4210e29) (w 0x240c38a45238a46 0x144e28987148b17 0x1c522a3c5470e29 0x2d9c38a459393ba)) (q (w 0x16b627c87e68b4b 0x15da2ddc4f90c81 0x13e43ee457789f2 0x17863ec87148ba7) (w 0x1c520a2c4f90289 0x1e8c38a405b80b6 0x3e607c87148bef 0x216a2fec8bb0e29)))) (q (q (q (w 0x13e44c1460789f2 0x185642c87148c1b 0x21a230fc9910e29 0x17c38a463189f2) (w 0x18fe27c870c80bf 0x1c52320c80b0e29 0x57438a452d8a5a 0x195e27c896082bb)) (q (w 0x1c5232cc4f91361 0x217c38a416382c6 0x19a641187148cbf 0x1c520d3c1a70e29) (w 0xcfc38a43138626 0x55e27c8156867f 0x1c52188c4f90621 0x82438a429d853a))) (q (q (w 0xf9e1f387148413 0x231a27ccb610e29 0x5bc0fd80531096 0x14c0f9811480a7) (w 0x7640eb87b1030a 0x1554511808301e2 0x287c05780450aa2 0xe8c0a3872a80a7)) (q (w 0x20ec0298899028f 0x23c51185510aaa 0x14b2029ca1f015e 0x12040c2827f0a46) (w 0x12f2296c87b0ffe 0x5b6140816d0a96 0x3c4237808f028d 0x2bc44c80450106))))) (q (q (q (q (w 0x51e00989b5143e 0x124c09781af0a99 0x5b413e82130a12 0x10cc41d852d0392) (w 0x22642378659028e 0x534009813f136a 0x3c450f80af1446 0x4fe02980450106)) (q (w 0x51e08385c70b4d 0x4fc0eb816d83b6 0x20c07880f500a6 0x92a029c2d3008a) (w 0xeec3bb413f954e 0x9f6130867e8393 0x2bb2169c8310dc1 0x1c64237c44108ee))) (q (q (w 0x2a9426344938e2e 0x142622086131062 0x13ca169c2d30dd9 0x1b7a296c4f50ca2) (w 0x152e37f86fd167a 0x1dea2a6c62d0791 0xcb453b462d840a 0x196623f8a868ca3)) (q (w 0xb140a6847515c5 0x6c4352466b8076 0xa601485ca8363 0x1822338c1390485) (w 0x12e434c43098612 0x182615a81b88973 0xe9e1d383cf08d1 0x121234dca4d025d)))) (q (q (q (w 0x1ec424246a18316 0x1aee147858e8d5f 0x1b06022814d03b1 0x1b9c33382610c35) (w 0x193a369c4630d0e 0x62c360470780de 0x1c2424282c48e13 0x2412386c9bd0aa2)) (q (w 0x140a350c8430d42 0x2c8415547158756 0xa2c38bca2f03b6 0x1494438839a8e33) (w 0x2c84377841903fa 0x121456b841d0bd2 0xc7c39a45258e12 0x3d43b0818f082e))) (q (q (w 0x3c404780af0152 0x63e20f881d01e6 0x2b5c0c7806f0a49 0x5340eb81db0e12) (w 0x11435087190e2e 0x2bc463418f8e1a 0x7ec0088a6501e6 0x7640eb84ab02de)) (q (w 0x14962428a3d0d42 0x17a637289cf048d 0x63c384814d0a49 0xc42292c0450e1a) (w 0x114292814b0d5e 0x15042814311937a 0x8141d586050f26 0x150643287d68a4b)))))) (q (q (q (q (q (w 0x1d52350c4dd08dd 0x66c0c146af8aaa 0x1c3603788e48e13 0x15da38bc4431475) (w 0x1abc39d4719810e 0xa60f480288d5f 0xf720f4c0030d85 0xfcc32347259042)) (q (w 0x3d406480f68e53 0x11f404f85ee8e5b 0xfb405287ea8bdf 0x31c4378943137a) (w 0x1bc00180010012 0x1d0a052c72903d2 0x10fc2b8860f0fa6 0x207c2d9460f937a))) (q (q (w 0x223c2a980c90e77 0x1d0a064c0230e86 0x4bc19f84cf148a 0x221c0ed80c9164a) (w 0x183c0eb89430c66 0xc0008009016a 0x21e400781e900de 0xf0c1de83d705aa)) (q (w 0x2963578729014a 0xb6a064c33506fd 0x1da424283210772 0x24255886f018e) (w 0x243e941e98d5e 0x29605283f5070a 0xc8639585ef0df1 0x19ba052c0110149)))) (q (q (q (w 0xcfe32d866d167a 0x32e16a83d30195 0xaa2044c0a50111 0xaa63578089076e) (w 0x17c22f7c7cf116d 0x26f403786b701d2 0xfdc00783ad0552 0x17ba2f8c089014a)) (q (w 0x2942f8834b0552 0x13f441e87868553 0x2241f983f70552 0xa1c06780928bdf) (w 0x4a410c844b011e 0x134c53481b3036a 0x1bc19040938906 0x16e442685e88433))) (q (q (w 0x80409042878836 0x27a458081e303be 0x1c1439c80e90f6a 0x16e414386e70d9a) (w 0x26f420d844b0b52 0x1cf403782190696 0xf5c037809302de 0xc641f984fd07a6)) (q (w 0x1adc1fb800906fe 0xe8c04482a9014a 0xd2c01289bc8127 0x12b41c0806f0642) (w 0xe8c35b80930952 0xc642f78645001e 0x2241fb800906fe 0x188454886aa804b))))) (q (q (q (q (w 0x1bc1a587011642 0x77e590882a8127 0x106c2dc8093137a 0x29401285510e6a) (w 0x21ba012c3f50552 0x2241fb80250012 0x2241fb879c804b 0x11a450d86728127)) (q (w 0x19bc19f8477095a 0x1fec20e85a30052 0x271c20d85b9026e 0xe8c03789bd0e7a) (w 0x21dc265402987e6 0x1c6c20f88850e7e 0x2401484850f96 0x24c00787cb0632))) (q (q (w 0xeec0528025090a 0xe3c3d240298112 0x2241da83f70052 0x195c35640298d5e) (w 0x1414265820502de 0x107c4168625110a 0x1aac35f86bd083a 0x109c00787cb0052)) (q (w 0xeec24280930632 0x9404480a50746 0xfdc00486228053 0x9601280890052) (w 0xa6357837306f9 0xa41be838d0191 0x9404483f70012 0x32c0ed873a8053)))) (q (q (q (w 0x154c238855f0e5a 0xe540ec81870046 0x1ff41eb83911156 0x1ec405a86af0f62) (w 0xdf43b4837f10de 0x79c1c285a68047 0x155408385c7072a 0x241be8023137a)) (q (w 0xfdc052800f0052 0x20c011c0250112 0x1f8c213893a804b 0x12c01283c308e2) (w 0x85c29a40258046 0x188c12784cf0316 0x442af81d91166 0x1554011804b001e))) (q (q (w 0x941dc83950aa6 0x91a012c6af0ffa 0x17d42dc83e9109a 0xeb4590843f0836) (w 0x3ac1bf8319066a 0x155417780cb011e 0xe541d1806f138e 0x26f401183d7071a)) (q (w 0x1abc3fe83b9004a 0x24aa014c471001e 0xe8c037802905ba 0x1abc3fe83b715ae) (w 0xfa41a985a68053 0x41c21f85c70bea 0x28041bf808f0632 0x15540238abb0022)))))))) (q (q (q (q (q (q (q (w 0xe8c1dc802908e2 0x26f401187fd03ce 0xf0a014c6af004a 0x8c55d8083015e) (w 0x19fa044c4710052 0x2194548865d0fee 0x26f4037841b0b72 0x9404489c70aaa)) (q (w 0x2040638029072a 0x20401140258046 0x22612d82508053 0x8c00780470591) (w 0x1a1c01486e704c2 0x4dc4a04093804a 0xf0c23f8334814b 0x20c00781e90956))) (q (q (w 0x11c008876906fe 0x23434240b58046 0x1f941ee83e9048e 0x10fc20e85eb0bea) (w 0x3bc047873d026e 0x21bc0ec89bd01ea 0xc641d18481099e 0x23425140c986fe)) (q (w 0x941ea868703fa 0x1c940148093138e 0xf0c56b83a300de 0x2360118083077a) (w 0x3ba065c1fd0a25 0x2d4064808d084e 0x44041837f15ae 0x8c037800f008e)))) (q (q (q (w 0x24c4e380f5004a 0x1abc16d40238052 0xa635787fc804b 0x13ea046c6af0f51) (w 0x1abc09740938d5e 0x3263578976816b 0x111a075c6af0ed5 0x1abc288412f8d5e)) (q (w 0x7a635789e083c7 0x21d210bc6af0c21 0x1abc18342198d5e 0xaa63578532850f) (w 0x1fc2164c6af072d 0x1abc53a42db8d5e 0xc1e3578a7885df 0x1082190c6af14f9))) (q (q (w 0x1abc2d243358d5e 0x3e635780f8867f 0x192a1b9c6af1159 0x1abc429437d8d5e) (w 0xe3e3578b3a871b 0x203a051c6af0145 0x1abc18a43978d5e 0xf0e3578892862b)) (q (w 0xeca1e9c6af0d35 0x24ac1e2806b1246 0x112c00b82e1070e 0xf3c569438787da) (w 0x209421b82df0b66 0xdb61b6836e8767 0x4a413383210461 0xdbe11f87b68643))))) (q (q (q (q (w 0xf1648a802316b1 0x155438243cf8192 0x6644e643d78e16 0x102e20583c487ef) (w 0x23602482f50119 0x24aa210c04903d1 0x1544543444780de 0x139445780b48997)) (q (w 0x11fc32c818b0a46 0x5960b2850c89cb 0x2d227dc0af02b9 0x24a129c32104a6) (w 0x78c4da82d1077a 0xeb423f85550672 0x4c52e43218aa6 0x4e23f84eb0246))) (q (q (w 0x11fc190834d0976 0x24a27ec5530aaa 0x154c19085550bf2 0xb5417b890c8a23) (w 0xc86190847f0a22 0x13342a982d50a51 0xc8628884fd0642 0x1336018809d01bd)) (q (w 0x13f634388c50d6d 0x59c02c838505bd 0x143c05a825b02c2 0x30415182a702c6) (w 0x2a42ad828b0176 0x3060f88a348177 0x59e0f781010f6d 0x95c15e862911b9)))) (q (q (q (w 0x15fc12d85c704a2 0x9c0ed80df0b9a 0x52c0c587b103a6 0xa9e221847284a3) (w 0x24d41978071151d 0xd360b7834c80e3 0x3ca288c2c908e5 0x1e3c55040398072)) (q (w 0x22444f880b48a47 0x7a2294c18b0e4e 0x5c4654533804e 0x17144d18249156a) (w 0x14d61eb85890b72 0x169634380770831 0xc4c27f853103c5 0xffa189c95d05f2))) (q (q (w 0x257417c833909a2 0xdbc37481c08673 0x15f401a81c5022e 0xf5c22087f50836) (w 0xf5c019855887ff 0x13fe03782168067 0x106c3db81bd0a69 0x28822f4c07f07da)) (q (w 0x1eb42f645ef842a 0xc6c201837107d2 0x2cd4367431b87ae 0x247a1f4c117023a) (w 0x160c06e440387ae 0xbe41d64583848a 0x9da007c313001e 0x15cc15e82bb02aa)))))) (q (q (q (q (q (w 0xadc30442778b9e 0x10fc2f2836c8627 0x17b61d1894a86db 0x15f21b6c38106d9) (w 0xf5c3bc45f180de 0x15961eb85648bf3 0x11822b3c3d70acd 0xf5c2eb446187ae)) (q (w 0x15661eb85588baf 0x89a2aec3d70ab9 0xf5c4f4422787ae 0x183e1eb89d48c13) (w 0x4d20bfc3d702fd 0xf5c55b413587ae 0x18ce1eb8b0a8c23 0x2bea322c3d7160d))) (q (q (w 0xf5c053464b87ae 0x8361eb820c814f 0x702050c3d70141 0xf5c33141c187ae) (w 0x6761eb819c8cb3 0x1a331c3d71135 0xf5c14a400787ae 0xb2e1eb82ca852b)) (q (w 0x91a1c3c3d7070d 0x17f21ebc41b0b72 0x15fc06f40bb8176 0x23604689bc8cdb) (w 0x9520c7c053031d 0x291c09281690436 0x86e341864882d3 0x194c34f8695000d)))) (q (q (q (w 0x1bec364800684ab 0x1e12a821b0cba 0x1ab434981e5094d 0x26f411780070caa) (w 0x86e13881c2800f 0x16a406f8255857a 0x10fc20d85710b9e 0x129e3b785b284e3)) (q (w 0x192636287850d25 0x112a329c07f07d9 0xeec215465586b6 0x1a5607f86908d27) (w 0x29b4262819b02fd 0xd5c529417f863e 0x574047832286af 0x26f4381805f0be2))) (q (q (w 0x1640878744898b 0x794016881a80b3 0x1409880590cea 0x1c7c43d84f1137a) (w 0x1600181630102 0x21ec02f80351379 0x1436280df004e 0x23c15d85c70afe)) (q (w 0x15e42fe828b0356 0x1312002c1a70312 0x1bc2f7402d84da 0x17f4145808f0db6) (w 0x9a43ac81850502 0x143c12d876704ce 0xff2016c02d042a 0x197c2a183e70a5e))))) (q (q (q (q (w 0x1d6400284f11666 0x96c3b3826904ce 0xb4362808109f6 0x2040ae40058a1e) (w 0xb600286950d8a 0xb405487830d4d 0x1600286950d8a 0x1972016c31f0e3d)) (q (w 0x2cfc16c829302ce 0x15c408385c70576 0xb3c1984059887e 0x1742aa87c1097e) (w 0x74c24184a9117e 0x524503818b02c6 0x1760248009001a 0x154c12d838500b1))) (q (q (w 0xec013805d14b6 0x1bd40614059808a 0x1a4202ec6f30cba 0x113c38f867500ea) (w 0x9ac435816f00ba 0x96c16c825b15ae 0x154c108838503fa 0x13e42aa8a5b04b2)) (q (w 0x11401d80090292 0x52429380590092 0x94416c40098012 0x2a1c1428483011e) (w 0xdf42a981ab01ee 0x11412d886b016a 0xec02c824f02c6 0x524004818b03a6)))) (q (q (q (w 0x58405a400994b6 0x221c4b681d704ae 0x243d882570292 0x99416540598292) (w 0x1a443ab86d701ba 0xd0422e828f0d8a 0x171c2c485b30f6e 0x75c0ed81070836)) (q (w 0x1ec402c808100de 0x113a02ec1490012 0x19fc34887d7137e 0x1b0c08385c701fe) (w 0x7640b7805d0aaa 0x16404081d703b6 0x154c0a480090f62 0x16604381e88013))) (q (q (w 0x244de822f0be5 0x11c452180b280bb 0x17404080f101e6 0x11c01e800680bb) (w 0x1e004805d004e 0xf6139801d04e9 0x176273823d0895 0x158203ac21715ad)) (q (w 0x11fc20640b38ab2 0x2a4415982728187 0x107420d87e50ae6 0x10cc3c940f7840a) (w 0x59e26e88308293 0x10fa0d3c38308dd 0x106a0f2c2e1124a 0xd8c4c741e98b72))))))) (q (q (q (q (q (q (w 0x8f619189bc8423 0x1f3a0e0c1c10835 0x8a4261425183e2 0xa944de42298466) (w 0x9962da82468467 0x92135c55d0bb5 0x1fb420d42a585da 0x19ca165c73f0df2)) (q (w 0x118c1d085550212 0x155404542cf87a2 0xbb6167808b8742 0x75c0ec8161071d) (w 0xb3c17683f482c3 0xb3e40f860483af 0xe820bec17d0ecd 0x7444de42ed84c2))) (q (q (w 0x10e02189bc83a3 0x189a1b1c55507e9 0x9841eb43838216 0xf461308246871f) (w 0x250a0e0c1e70381 0x8ec13943d78002 0xcc2b0882902e2 0x97c12e82b30cb2)) (q (w 0x112a019c5a9056e 0x81412440998132 0x6160c289bc856f 0x26f2206c8911379) (w 0x114c4de44718e4e 0x130e149886288a7 0x26f209dc28f0275 0x14a44de42c5858a)))) (q (q (q (w 0x139627289bc898b 0x165a062c0c51379 0x1caa09cc1390aca 0xac424c44f18efa) (w 0x5160a28b628933 0x114215bc07f056d 0x1ad436286bf0756 0x25fa228c6b3105a)) (q (w 0x41c2e3845d0932 0x1b9227dc41f0fd2 0x13ea293c6ed0586 0x52423945298b56) (w 0x23e4495840101a6 0xeac21f85eb01ea 0x1b9c27885c48293 0x14be56b843f0ae2))) (q (q (w 0xeca2a1c161131d 0x1ce43a2873f0526 0xd5414a455d8d9a 0x15e603f89c6852b) (w 0x1b543ae83870e39 0x146e28d86708aff 0x150a13bc1dd04ed 0x1bc013814b0422)) (q (w 0x10fc2b8844b01be 0x150e03781f88423 0x1fa40288af10751 0xa4c2a1847d0b02) (w 0x101c2c14051813e 0x1f1c01384fe88fb 0x1444de44ff8c42 0x842028c7670bbe))))) (q (q (q (q (w 0x1c7404f823d013e 0xc8c10889bc847b 0x1c0411e87348a87 0x7b43228560847b) (w 0x1884147828d0032 0x139c13c86630f8e 0x1d4c36a86ef040a 0x8f4380871d013e)) (q (w 0xc40f6819c84f3 0x9e613c87348063 0x1cda2c1c40713ad 0x165e32182930aa6) (w 0x1422dac4cf0ee9 0x14638087430aa6 0x14420d85cf0b2d 0x1c02028c7010e86))) (q (q (w 0x14413c852f09fe 0x2c8423e42798e6a 0x1c04377809f040a 0xf14179816488fb) (w 0x14423e827882cb 0x34408842798e6a 0x106213cc27908fb 0x13fe10286050566)) (q (w 0x1bb2297c47f15b9 0x15e41634597880e 0xc141e385670bce 0x165c18f885508b6) (w 0xd3c380809f0c42 0x17d420d8589099a 0x1c3c20f8885087e 0x1d0c190823d0e6a)))) (q (q (q (w 0x13ca11ec27901a2 0x1d213cc4890916 0x1884013806f00fe 0x14411e86ef0f8e) (w 0x164a028c7350e02 0x52c0c84075940a 0x11f4028423d8076 0xb1e2b2859c80a3)) (q (w 0xd44de85b50289 0xa3416f445b804e 0x15cc43084990b1e 0x107c0f381eb03da) (w 0x1bbc10286630836 0x1d9a24cc7530daa 0x13ce3a986ef0a52 0xfb4018c1eb0061))) (q (q (w 0x1d4c36a86ef0cc6 0x165e01a81c08b27 0x25ea2cec91d1379 0x19b2286c32d0a1a) (w 0x190c4de85c7006a 0x23c1f9829303f2 0x154c21684290ece 0x1c04286897b0786)) (q (w 0x7e602887430e3a 0x2c24216845b08c1 0xa4c146826f0886 0x24404d86430d4a) (w 0x171c2b88625011e 0x41c21f841d0a86 0x125c36a871d0e02 0x1d0c0fc8ad70982)))))) (q (q (q (q (q (w 0x79c13841f980a2 0x126429d84f284df 0x125c0fc871d0e02 0x48c52f41f98982) (w 0x53c1d68a5d0026 0x14bc23f81a9065a 0x7e402887430aa6 0x30e1dc80c28027)) (q (w 0x2b5c2bc85930e01 0x7e4009847f0a32 0x267a009c71d00a2 0x2a3a091c37305b6) (w 0x26bc3cf802302d2 0x5a61978123029e 0x275c380807f0971 0x24740f189bd02d2))) (q (q (w 0x10b41c882f7011e 0x59456b8123151e 0x1443a18013065e 0xba41c983768027) (w 0x4e23e80128247 0x1b3439c88d50381 0x1c04433813a82d3 0x88c4de87530daa)) (q (w 0xa4402e80fa8277 0x17608385c70122 0x70207dc1171001 0x34437d86c91682) (w 0xd42d5871e83c7 0x37c0f3825483f3 0x26f40f1878903f2 0x171c2b885a9028a)))) (q (q (q (w 0x1214083843f0836 0x207c32141458026 0x95608385c70886 0x9c404806f07d9) (w 0x23c215819109a2 0x8460a5821115ba 0x26f40f181f904dd 0x4c3c482550422)) (q (w 0x51602881450e86 0xefa0f1cb410615 0xc2c06a8035012a 0x106c2d480d103c6) (w 0x78e11e8672812b 0x106c2d487cd0e45 0x6fc22441f983ce 0x107c44281f9006a))) (q (q (w 0x78c4de80950e02 0x5143a185530202 0x11d447941f98026 0x26f404a813103f2) (w 0x4c0a2810103c6 0x25424289aa812b 0x9543a140958026 0x1efa080c78900a2)) (q (w 0x26f432181e70276 0x106c10885c70b52 0x40411c8497020e 0x44402880950026) (w 0x5f44eb405181a2 0x1443a180130f12 0x256195872a80a3 0xb8a080c5090925))))) (q (q (q (q (w 0x137c263413b8b22 0x250c4de414582ea 0x78e166874282eb 0x1bbc004c0091379) (w 0x16ac3a984c109f6 0xbec24d41f98e02 0xcf428b85d7095e 0x11dc21b8825044a)) (q (w 0x5540fc876109ba 0xb7c41c87970c26 0x1c04149844108ba 0x1d0c3a986d50eba) (w 0x1cd20fcc1e300a2 0x3641c34211813e 0x21c19a41e583ca 0xc60188662844b))) (q (q (w 0x26f211ec25b0f85 0xec4de42558842 0x8f611e82de8077 0x26f2137c6090241) (w 0x84411e427195ea 0x8460f187010526 0x41c2e3845f0e01 0x84610881e3047b)) (q (w 0x10b42ac819f014d 0xe1c18c801f00c6 0x18ec2e3841103ca 0x1a00fc08f020e) (w 0x23c1124007903e 0x26f4433827680c7 0x79438e832f07ae 0x1d0c221842d0632)))) (q (q (q (w 0x1d4c36a875d0d4a 0x2b5c04782390822 0x244031841b08ba 0x1ee44de40638526) (w 0x123424585448123 0x7e40288062814f 0x18e0f187010422 0x7f41ed833f0901)) (q (w 0x225a0cfc7e904ea 0x25fc06e825b00de 0x1d0c0cf85c90b02 0x82a0cfc3bb0526) (w 0x1ec10f8197014e 0x139c2e881550c76 0x117408382df0896 0xa4c031819f15ae))) (q (q (w 0x7e402882390e02 0x78c11e821103c6 0x166024805880c7 0x1ee3ae824d0e69) (w 0x5241e580d706d9 0x1e4c12680e30c9a 0x1d7439a871d05c2 0x17ac2b88ad70daa)) (q (w 0x18940ab843f0bea 0x152206bc1d7083a 0x18a0a4c35110ba 0x1004153406388fa) (w 0xe8c1dc83dd0592 0x3d404780d30856 0x67e22181d715ae 0x78e12f81ed057d))))))))) (q (q (q (q (q (q (q (q (w 0x2bca0f2c14f1505 0x11744bf825b03b6 0x165c4de85510e8a 0x1be403181070b8e) (w 0x7b638887390d9a 0x7e63a584fb0ec5 0x37a105c44f0ebd 0x10fc2b880310c1e)) (q (w 0x26f40ed81928063 0x89622b89bc8423 0x474368851f0dad 0x45c09c411d8232) (w 0xed4152413982a6 0x92211ec3fb07fa 0x81454880970272 0x35606a821a812f))) (q (q (w 0x10ba09cc08f0ca9 0x27f41bf421b8746 0x1e413582e284eb 0x8042fc426b80fe) (w 0x10743f28249040e 0x83610f820c84ef 0x81c10085f9034d 0x4dc2a582490962)) (q (w 0x1bfc36f86fd0df6 0x87e20e85a30fca 0x4dc124820d048d 0x1594494420d802e) (w 0x11ac2e5801d032e 0x382148c07901b2 0x16242dc80dd041a 0x38652a89bc81bb)))) (q (q (q (w 0x6460258a2b0321 0x83615685b701e1 0xe62152c4790a09 0x1c7c52c87370716) (w 0x1dc33f42a78cea 0x4f609e89bc855b 0x26f20c3c1871379 0x1244de418b8316)) (q (w 0x5360a689bc8093 0x26f215fc7d11379 0x74c4de4045808a 0x6360db818c83a7) (w 0x26f20ecc1d91379 0xfc4de414b8296 0x73e0e789bc807f 0x26f20e6c1cd1379))) (q (q (w 0x5044de404b8096 0x7ce0f989bc8283 0x26f20f8c1f11379 0x220c4de42c98c3a) (w 0xb6e0db8912859b 0x26f2171c1b712f1 0x6dc0d442e99382 0xbee3dd89bc8353)) (q (w 0x26f2195ca091379 0x281c4de433d8ffe 0xd463d889bc867f 0x26f21b6c9fb1379) (w 0x29844de4373902a 0xdfe50189bc86ef 0x26f21c8ca651379 0x2b344de43938fbe))))) (q (q (q (q (w 0xefe54989bc875b 0x297a1e5cadd1379 0x2a044de43d7836e 0xfce0db8b4a87bb) (w 0x26f21fdc1b70ba5 0x28f44de40f981f2 0x10860db863687fb 0x26f20c9c1931379)) (q (w 0x2bac4de4237846e 0x10be4fb89bc8853 0x26f221bc9d91379 0x20bc4de44578b0e) (w 0x117e31489bc88b7 0x26f2230c8431379 0x6dc47041a5834a 0x11ae51989bc836f))) (q (q (w 0x26f2218c4311379 0x243c4de447d9462 0xc5618a89bc8933 0x26f224dca871379) (w 0xb5c4de412d825a 0x12e62af89bc85af 0x26f21a5c34b1379 0x12444de4327864e)) (q (w 0xdae1b589bc8923 0x26f2212c4251379 0x7544de40fd81fa 0x131e33589bc83ab) (w 0x26f21e9c3d31379 0x1b044de44df920a 0x14e02989bc8a13 0x26f20c7c18f1379)))) (q (q (q (w 0x3044de44cb8996 0x5860b089bc8183 0x26f2128c2511379 0x6444de450d8ff2) (w 0x9d613a89bc8323 0x2b5a02cc0591379 0x17b43cf451783ae 0x48c09743f387e6)) (q (w 0x11fa091c3f3065e 0x205a097c4751672 0x18c36143f38262 0x147e0ed857a8a33) (w 0x762297c23903bd 0x50c1c845438262 0x10602087d48a8b 0x76c0f785450ce5))) (q (q (w 0x150608385c70a82 0x20a42a2c2030ab1 0x16ac29b81770a2e 0xa4c2a08ab31002) (w 0x16a42dc87890ece 0x8e4083841b0b8e 0x18c36187010e86 0x91a2a0c7530daa)) (q (w 0x76c2bd8131055a 0xab620d85b90f6e 0xfda2a4c5510a81 0x1bf42e587b50032) (w 0x121c28043f78d92 0x1941634487891a 0x6408c81990306 0x1ed450c8243048e)))))) (q (q (q (q (q (w 0x163a246c1370b96 0xa3c50c828d0266 0x123437e86cf040a 0x14da2afc1e70a6e) (w 0x1972246c1e7091a 0x1edc15681ef007e 0x78c12e83f6855b 0x1bec41581e70be6)) (q (w 0x106c2d481070b8e 0x158409b854487ef 0x9cc08c81710b1e 0xacc12f825d007a) (w 0x81424385170abe 0x7bc1c1865c8a8b 0xab43db869715ae 0x9f408385c711a2))) (q (q (w 0xe0e27d8744855b 0x130420e8625090e 0x157e37c82050a92 0x41c2e385ab06b1) (w 0x13041fb85490acb 0x27c35b455f8abe 0x1d1428b872b0a4a 0x18f421980cc813f)) (q (w 0x134c0d984db036a 0x113c302816f011e 0x1be410287450526 0x3362af84830a92) (w 0x23c0d9c42908c5 0x1be43a282930c0a 0x157c07a8549019a 0x41c2e38544836b)))) (q (q (q (w 0x106c2b985b90b52 0xa92214c41d0c4a 0x1564152c601075e 0x4dc269c5690ac2) (w 0x1064124825f04ba 0x4640b8808f0e1a 0xa4c2278605007a 0x1be410284870852)) (q (w 0x16e42b98625019a 0x145c0da841b083a 0x15042aa84c10abe 0x80c01e8558819b) (w 0x127434541b59052 0x2684276860108f6 0x10742d184c106aa 0x41c31d8293014e))) (q (q (w 0x9742cd811b0476 0x11744bf80a704be 0x1d1437c82930986 0x171c06685490982) (w 0x106c2b981070c76 0x3342b283f6819b 0x15042aa85490982 0x236a08dc3f5019b)) (q (w 0x3d423180e7007e 0xfc0d187d686ab 0x1a1c445846304c2 0x152408d86f90e8a) (w 0x41c2e380cd0a2e 0x156208dc41b0b72 0x80c400882902ee 0x29c36680e90a6e))))) (q (q (q (q (w 0x152437c87450526 0x171c06685170472 0x16e42d481070c76 0x15042aa811b0836) (w 0x33603f8386814f 0x168c1f486c50ebe 0x4c361411b883a 0x8e42794177814e)) (q (w 0x1d0c26085530e02 0x54408b851a8347 0x1edc50c828f051a 0x121c20d85b905be) (w 0x546102841d0c4a 0x80e07a806f0a19 0x17fc10180a109fd 0x1b5439a8b3908f2))) (q (q (w 0x145c24b84c101ca 0x29c0d8841d0c4a 0x1c043a181770346 0xad40df86588143) (w 0x239404784e7112a 0x1f450c8487022e 0x10642dc862500de 0x81428b841b083a)) (q (w 0x15cc0dc87d682ef 0x6c614985cf0b72 0xf40b8c17109a5 0x9742b9862504e6) (w 0x106c20e82b304be 0x1b543a9820502ee 0x1b0c0d185170e02 0x29c00984970982)))) (q (q (q (w 0x11c1fd40a18142 0x5dc0d886c48347 0x11fc16241778836 0x1c042d587668373) (w 0x29c05087890372 0x6a42138aba8407 0x1d0c19080c30126 0x80c07a87890372)) (q (w 0x4c0508a3f08fe 0x1544009c0a70472 0x1b5c12f858e8127 0x9cc27d828f02a2) (w 0x130437c8205090e 0x15cc04980a7092e 0x5bc20e86250836 0x29a41fe80b5043a))) (q (q (w 0x2860098093014e 0xf5c050835507e9 0x892050c09309d6 0x28419685ad05c6) (w 0x23c42240a1814e 0x189410288950a0a 0x133c37c80c3883a 0xfe20d4c47502de)) (q (w 0x14541d185390942 0x2a44280850504b6 0x106c2dc8475040a 0x8aa0dcc41d0c4a) (w 0x6e437c4203808a 0x32411e806f0142 0x167211ec0a70026 0x13041c142b5865e))))))) (q (q (q (q (q (q (w 0x1be410284870126 0x30a171c41d0c4a 0x30e23a816f099e 0x25a1c1c5430491) (w 0xa4c03f8605007a 0x1be410287450d6e 0x16e404980a7092e 0x14221c3c41b0ae6)) (q (w 0x29c1c386f90186 0xcbc0c684d68187 0x1b3401981b0831b 0xebc02787450e22) (w 0x1be41028505090e 0x106c2b984750126 0x30c0c6841d0c4a 0x13ac11e8ad70142))) (q (q (w 0x6a426b40c38126 0x636061832d0142 0x189428282050df1 0x6344c683a3083a) (w 0x28606180a108ea 0x137c061c12f0e55 0x1be420e8625014e 0x29c1e78ad70142)) (q (w 0x2aa40dc418d8026 0x11d428283a30192 0x6a620e8625040a 0x2b5c1d584fb0e6d) (w 0x130423a85050352 0x18942438093014e 0x228c0098205083a 0x63405086f90126)))) (q (q (q (w 0x23c2db80ee8353 0xcc426a816f112a 0x1074312809f0186 0x24c27580a1014e) (w 0x6a437c851701ea 0xd3422740c3831a 0x1894395812f0e8a 0x6361028517083a)) (q (w 0x29c06182e30df2 0x20aa061c0a10126 0x97435d41a984fa 0x1b5c41585f303c6) (w 0x18942d58205090e 0x1304083841d0b8e 0x24c05381a9092e 0x24c04f86f88373))) (q (q (w 0xf408c8170813f 0xacc12e825f04e6 0x15cc312848702ee 0x81428b841b083a) (w 0xf604f80d10df2 0x125c260809f8372 0x30a068c093014e 0x29c24b84c1013e)) (q (w 0x1d1204fc0a10126 0x130437c87390a52 0x200c09140a18126 0x8140d187cf07b2) (w 0x29c05082b50df2 0x48e26d852c8187 0xadc2fd81531631 0xd540c086b70b32))))) (q (q (q (q (w 0x1b3410285170982 0x15a415241538e72 0x14dc12e825f0066 0x16e42b9862502a6) (w 0x1074273801d0b8e 0xa4c22781070836 0x1b3439c87450e22 0x125c26086f9040a)) (q (w 0x145c04f81950126 0xce06180a70142 0x1fc27883f303a1 0x1f3c12886b70086) (w 0x142437c81870a2e 0x1be410287450526 0x27c04980a7030e 0xcc06880330142))) (q (q (w 0xcc409784d88087 0x1cac20e818d0c4a 0x24c05381870df2 0xcc0508517013e) (w 0x125c260803d0086 0xcc0508093014e 0x11f2019c0130aaa 0x11fc3a2845d03b6)) (q (w 0x29c00986f90aa2 0x4c2a8804f0066 0xfd401ec0130aaa 0xcc053847f041a) (w 0x4c2aa803d01ea 0x8c06483f88027 0xce12a82f5034a 0x154428c403d8a32)))) (q (q (q (w 0x11dc0a283c88087 0x25c12e862b033a 0x17142fd864b0136 0x16e42c4807f1346) (w 0x121c20f88850836 0x1adc20e8625040a 0x41c2e3811d03c6 0x2b5c37c804303f2)) (q (w 0x1cba01ec013007a 0xc4282831d078e 0x1c4438d824b0c7a 0x17436680bd0e8a) (w 0x121c208841f110a 0x4c20e8625040a 0x7e437c80430d6e 0x4c01e86f90086))) (q (q (w 0x1d141d4872a8063 0x814018841b0ae6 0xfd435b80430df2 0x23c05582ce8063) (w 0x141418c821a807b 0x176009817c8087 0x1c6c12580430c79 0x189401e80bd0e8a)) (q (w 0x4c20f8885083a 0x1e0437c82050062 0x23c0088372807b 0x12640b78623112a) (w 0x1be401880130096 0x4fc0fc4043807a 0x1be43c0803d0086 0xf6009841f110a)))))) (q (q (q (q (q (w 0x3bc037808f09fd 0x1162021c0f501e2 0x10c013803f14c6 0x189421f85e50c7e) (w 0xd5410281d7083a 0xf407a86f90322 0x154c018c0130062 0x24e14d8986807b)) (q (w 0xf4018855500b9 0xf62aa85188063 0x17e42c682070a99 0x9744008199012f) (w 0x20ac09b84b1157a 0x1bf447e854b0dfe 0x171c11c86c90df6 0x168c20d85a9020e))) (q (q (w 0xc4009841d0c4a 0x2464009868c8137 0x27e01881070b8e 0x4dc48882b11431) (w 0x1d72050c2050a9e 0x26c04f80a10aa2 0xc420d85b90b52 0x884234409b8a76)) (q (w 0x20041f285f90a0a 0x4dc2e184b100fa 0x23f42a586ff043e 0x16a411c86fb0dfa) (w 0x107431285a30836 0xc2053c0310026 0x145c053853b0852 0x1c3446c40ab8136)))) (q (q (q (w 0x18b405080f7011e 0x145c05380ab02f2 0x16e42d482390136 0x1bca04dc0310836) (w 0xd941c0802706f2 0x15b418582dd0632 0x1c0c09b85c30aea 0x186437e88fd0dfe)) (q (w 0x168c20d85a9020e 0x4c20f8885083a 0x82a053c09b0062 0x28610281790142) (w 0xa4c09b81b50a2d 0x1d8c3ad809f0362 0x81424380a10da2 0x1894018809b014e))) (q (q (w 0x10742d485b90ae6 0x542018c0130836 0x154404dc49710ca 0x1b0a04fc031017e) (w 0xc42a8805180a2 0x29e01f84628143 0x2fc05080430aa6 0x155437c409f813e)) (q (w 0x542050c6ad00c6 0xc4050849710fa 0x2ac17681508157 0x28601884970142) (w 0x2ae04f8703055a 0x5bc31c803f0ccd 0x117422781db03de 0x54413082050d22))))) (q (q (q (q (w 0x28404f8031092e 0x155404d403f8156 0xfe01880ab007e 0x144018409b87ea) (w 0x10a018c09b0aaa 0x172021c6f9014e 0xc40218555013e 0x46407d4031807e)) (q (w 0x137414f852c807f 0x1460d480308087 0x26e01885510a5d 0x81424385290ec5) (w 0xd6204fc41d0c4a 0x26c04f8179089e 0x41c2e38051040a 0x2ca028c0130062))) (q (q (w 0xa34147807d0266 0x153c00b80f71002 0x1cfc16581790c5a 0x107431284870b52) (w 0x145c009841b040a 0xfc05f855303ce 0x144018841b0b52 0x27e1a086f88137)) (q (w 0x41c2e386dd1595 0x28604f809b0026 0x23c06a870d0d89 0x18b42a783c101ee) (w 0x26c02880a102f2 0x27c102841b0b52 0x14404f83130062 0xc420d85b90ae6)))) (q (q (q (w 0xbcc3b483ce8063 0xa7c30c852c80a3 0x20ac2f9810704ba 0xbf41cb409b83ce) (w 0x2861e783c505aa 0x1e0404f80310ab9 0x7fc2d240a78026 0x2f43a2829504ba)) (q (w 0x145c39f86cd0e72 0x4c3c08031013e 0x1742a98013814e 0x1a42009c0130aaa) (w 0x158a018c6750212 0x90c123829b03c2 0x41c2e382bb0f6e 0x26b202ec41b0b72))) (q (q (w 0x4c373409f829a 0x2ae00986ee814f 0x4ac138831507b9 0x4c28c89c70102) (w 0x30e00989c6817f 0x2fe0538003017d 0x2fe05f80090185 0x2fe05f81750185)) (q (w 0x1d0c2a98b6b000d 0x11c05585190102 0xe0421a40078a32 0x20ac4b48800808f) (w 0x1c040bc877b03fa 0x2043b0841b0b52 0x146404089a7011e 0x1e0618007017e)))))))) (q (q (q (q (q (q (q (w 0x1c07a893f0d85 0x275a003c0630186 0xc06140638026 0x88c0214007800e) (w 0x2ae0d083688087 0x29c00381ed0d6d 0x25fc12d8376814f 0x171c3a185510e8a)) (q (w 0x4c37386f9020e 0x79c32740a7814e 0x30e04280bf804e 0x13e0538781009d) (w 0x2041c8406380c6 0x1ee03d871c814f 0x13a01ec03d009d 0xe9435240d18aaa))) (q (q (w 0x29e05387010ce6 0x35608680810a19 0x13c01e8063014e 0x2d7c01e40a781a2) (w 0x17ca07bc04f00c6 0x106c0618b6b16e2 0x29c01e804f010a 0x147201ec0630e02)) (q (w 0x1c027c4410bc6 0x3dc01e8ad7014e 0x7bc283403d81a2 0x1bcc32e87030dfe) (w 0x2ac28c4085800e 0x3440538063007a 0x2d72031c3f5007b 0x271c28c80a781ea)))) (q (q (q (w 0xf2055c013007a 0x182061c0ab08c6 0x2ac06180d181aa 0x4c01e89c70a32) (w 0x1c027851681ab 0x1e06a80ab007a 0xaac12d80b70ec1 0x142c003404f8836)) (q (w 0x2de00989c70a32 0x13a06ac0e50641 0xc406a80850526 0x79c05b80610aa6) (w 0x1c05580c301a2 0x4c01e89c70a32 0x1c2aa8062800f 0x13e05384628063))) (q (q (w 0xc42aa8013138e 0x9b4003c03d000e 0xa2c3b981d28027 0x62c262842f0016) (w 0x10243a24031800e 0x76c031c22d007b 0xc419e80ad010b 0x1c3a185510316)) (q (w 0x2b401d84c48063 0x1c018822f0f9e 0x29e14582c08063 0x1d9a055c1d5000d) (w 0x11ba05bc75d0d42 0x1a061c73d017a 0x1a8436240d18cae 0x30e061873e81ab))))) (q (q (q (q (w 0x3960b780310f02 0x1a07bc20f000d 0xa8c00340fb8426 0x4760c480068213) (w 0x1a097c18b000d 0x2bc00340ad815a 0x4ce13f8006815f 0x1a054c0a9000d)) (q (w 0xa14003413f8502 0x5461418006828b 0x60a0a9c289000d 0x85400341718026) (w 0x5de0c2800682eb 0x1a0bcc27b000d 0xba4003417d8a1e 0x60e22280068303))) (q (q (w 0x1a0c2c5a1000d 0xcfc00341878a42 0x62e009839e8313 0x1a0c6c351000d) (w 0x21440034191881a 0x6761778006832b 0x1a0d0c307000d 0x156c00341a38db2)) (q (w 0x6a62b58006834b 0x1a0d8c01315a9 0x2a5c00341b58ade 0x7561df80068373) (w 0x1a0f6c5e1000d 0x3e400341f995ce 0x7fe568800681f3 0x1a102c421000d)))) (q (q (q (w 0x17f4003420b94ee 0x83e3068006841b 0x1a109c42f000d 0xdf40034215886e) (w 0x87e2cf80068437 0x1a110c38d000d 0x187c003423988b6 0x9462388006847b)) (q (w 0x1a062c0c5000d 0x17c003426d88be 0x8c6118800680bf 0x1a0aec15d000d) (w 0x197c003416382c6 0x9ce334800684e3 0x1a13dc431000d 0x4b4003427d8936))) (q (q (w 0x6e00d8006825b 0x1a13fc2d7000d 0x4003428187ce 0xa0e1a580068003) (w 0x1a142c375000d 0xdac00342898922 0xa3e2128006851b 0x1a149c9f1000d)) (q (w 0x1f6c00340fd81fa 0xa8e0098708852b 0x1a152c717000d 0x63c003405380a6) (w 0xaae1888006831f 0x1a156c651000d 0x132c00342b18c6a 0xad627280068567)))))) (q (q (q (q (q (w 0x1a129c253000d 0x204400340bb8176 0xaee2628006856f 0x17a2160c0130a69) (w 0x1e9c00342cb8026 0x160028006859f 0x7a003c01302fd 0x4c148401f8026)) (q (w 0x37600980dc82ff 0x172049c0130125 0xb3405a40138026 0xa46467865a80bb) (w 0x19403389010a09 0x13f4373406580f2 0xa4c0c8805c80cf 0x268c047802700bb))) (q (q (w 0x19a0c8c6e70b8a 0x19e07280d1011e 0x1d1405684770509 0x19c39f83d90e7a) (w 0x18ec30987430aa2 0x19e01881070882 0x3963b083670ecd 0xc6439f80bd0991)) (q (w 0x2f62208613050e 0x5bc05e81390d6d 0x1d0c02480330aa2 0x4cc0e440bd8062) (w 0x1fc2bf413987b6 0x2b5c20886ef0d86 0xb360f9846a850f 0x19c05e8139050d)))) (q (q (q (w 0x1712143c0310902 0x1b343888745003e 0x1b9c35b873d0e72 0x4e456b841b0b12) (w 0x2f414384810aa2 0x17200fc0670062 0x7c05540bd8092 0x16240c886b68273)) (q (w 0x4e40198ad70836 0x23c27e401f803e 0x19c01889c70392 0xecc35f4033803e) (w 0x4e635486b90d8a 0x1cf436680cd0e21 0x2b5c20886e70d6e 0xfd4033801f0066))) (q (q (w 0xce02c8000803f 0x9c01d80df05b1 0x8c202cc41b0b12 0x94a033c269027a) (w 0x7c3a180cd82ee 0x30609580c08323 0x23c2ca866704a6 0xa143a241c982a6)) (q (w 0x3043334253859e 0x674129808f0b2a 0x110431d86130392 0x1c4439f871b020e) (w 0xc03380310d6e 0x30600f87430322 0x6ac095816303a1 0x60c0d2858b055e))))) (q (q (q (q (w 0x19c0c8821b0182 0x7c01884810e86 0x1e643ae401f87ea 0x12448584b88063) (w 0x1bac35086f08183 0x64605b87608307 0x231a0e4c28b0289 0x242a0e8c16f025e)) (q (w 0x73619e83dd039a 0x86e1f6807f0521 0x954011808d11cd 0x2d1c249408d879a) (w 0x173c50780c484a7 0x104c06f40c58836 0x9d40498027111a 0x92c0b78319064a))) (q (q (w 0x1d1439f87390186 0x48430485c48187 0x23414f829b15ae 0x15443a280c30766) (w 0x1b3439c86b70e86 0x162439f84810e56 0x110430981070c76 0x31420d85cf03c6)) (q (w 0xeca046c6e7003e 0x15443a288c70126 0x133418280070e36 0x78c0468711154e) (w 0x11042e785890c26 0x1d0c062873f0836 0x1b3439c86b70dce 0x2361fa801f0e56)))) (q (q (q (w 0x232049c4830311 0xdb414040c38066 0x2d41338230818b 0x6260338177039e) (w 0x1772003c477000d 0x23a417083ab063e 0x1cfc39e872b0e22 0x133400341cf8a2e)) (q (w 0xc1422085710c26 0x1cfc5538711087e 0x73c35b873d0e56 0x7c24182b30186) (w 0x9c11540078e86 0x17242c082bd1416 0x8b4047828b0c82 0x8540d280bb000a))) (q (q (w 0x160ba812f0aa2 0x1cac00284810189 0x1c0ba801f0d6e 0x161fa808d0e86) (w 0xa0c0fd805701e1 0x6bc13d825106fe 0x8e404984570096 0xbea003c483025e)) (q (w 0xaea00fc04b0f5e 0x1140774057808a 0x39a061c0f5011b 0x6ca062c0f503fe) (w 0xa0c00f41a581ea 0x3ca00fc04b01e2 0x15a0d7c081008a 0xd0a0d9c005015e))))))) (q (q (q (q (q (w 0xdcc0a1868703b6 0x111a0e7c005015e 0x1143bb82b70746 0x73c0d9871105c2) (w 0x2b5c05786e70e7a 0xbea0d9c00500a6 0x12c1b982bb0022 0x1e0441d87928097)) (q (w 0x23c395805315ae 0x140d9804b0152 0x16cc0998202839f 0xa84047841f0a8e) (w 0x73c2a887451076 0x1d0c02580a90d3a 0x12e0d9872b000a 0x1f418083a70635))) (q (q (w 0x185c2f285f500ee 0x10fc38d892b0732 0x24c1d5864d0e7e 0x1cac36687390dce) (w 0x1f639e871105c2 0x51439f828b0765 0x744366873900ae 0x140298ad700fa)) (q (w 0x6cc3c087450096 0x2542e0814880af 0x15c04780a91076 0x10fc08385f50c76) (w 0x12c3c0874503a2 0x12e00281b30e56 0x12a02bc0af0119 0x1eda025c005018a)))) (q (q (q (w 0xcf203ec25b0406 0x33403e408d8356 0x143a1804b06ee 0x16002804b009e) (w 0x5bc09785530321 0x1f6002804b81a2 0xa601489b90049 0x24e21e83b90855)) (q (w 0x24c57f80490051 0xf0c4734029800a 0x25600283bb0d26 0x4b413e84d10549) (w 0x154c00581d30356 0x4bc15d82150426 0x8d425e400b800a 0x12040498151019b))) (q (q (w 0x1f4002800b0aa6 0x137408d86f0825b 0x10cc113411b968e 0xcec1808767085a) (w 0x46c26484f50632 0x184c3b088df04f2 0x110430c863b0bd6 0x76c2088107087e)) (q (w 0x4b407d80b5075a 0x5dc0b787770746 0x25456b800b0aa6 0x46e002807d0052) (w 0x46c013835b0875 0x51203ec07d012a 0x9f203ec07d014e 0x12053c4830aa6))))) (q (q (q (w 0x35435f411b8aa6 0x1a8439940d58d7a 0xe6a096c7310e6e 0xb7417a8ad706b6) (w 0x10fc2f580490c46 0x526002807d014e 0x169a0d9cb551279 0x6cc08041cf83b6)) (q (w 0x5bc129812d0ec2 0x52405384410c26 0xa3c002807d0236 0x4062038418814f) (w 0x6e20a4c1a305a5 0x268c4eb41a381f6 0x6ce56b843f0ae2 0x179c1bd841501c9))) (q (w 0x5c08b806b0ace 0x17144d182c11256 0x17ac2b8841b00fe 0x1b0c2208613087e) (w 0xb7417a8ad713ae 0x29c00280490c46 0x4bc03e811b02de 0x2f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362992823),(1,16711803063),(2,15436873774),(3,8671005662415223152686),(4,129207717257262),(5,8671005662964643414062),(7,129208120172658),(9,20771499876439061652454516574141038624),(11,5030607096692312090167670017998880),(13,136904835522726),(15,981898528958963758),(17,14161666199),(18,14228750536),(20,8486488676034577055790),(22,9298086822849754652747),(24,1117021365884313699),(25,13893034030),(27,10551893420373096783894),(28,87421510402193),(29,9731956782),(30,1135030254621163549),(31,20267261987),(32,1013423726283374737),(33,911161651793965471962231078946),(34,10671480878),(35,932323193627697223),(36,13892706350),(37,74961887331790897277722670),(39,123157584535585),(40,1121523315238363278),(41,14429708334),(43,120407261962286),(44,5829815172828345139226),(45,995415378846400626),(46,93468824289326),(47,12281856078),(48,10470162465),(49,1135030261869051936),(50,916146359717950851494646571027),(51,136901479964718),(56,1135036313882026191),(58,71032915316054894205812850),(61,846825948758500386922409156630),(62,614087780800670103816229994528),(66,1135030263279222816),(68,100617260679225),(69,15100788769),(70,103915460050990),(72,101167351906350),(73,1013430326977052786),(74,8486488680432623566894),(75,33798608166027108118653916651565026572798368481314),(76,409845160357314579),(77,37782916819074484688666656),(79,127558852665390),(80,1121523315238363295),(81,9335110971468507898056),(82,3800277003004343951382),(83,614087779435502953769025781792),(84,10671595675),(85,136353334771758),(86,14698127515),(87,14698143899),(89,30225064149929771279728650),(90,12081004712),(91,9298276032308757487658),(93,100616723734642),(94,113810863243310),(95,15975704609037249536032),(96,1053962173465100334),(97,87421509550113),(98,15033688097),(99,13960339607),(100,136903762043084),(101,1017933376915390515),(102,76171477238712274647400562),(104,100066967896179),(106,76170960747862917508317214),(107,5030607102133806601609147729567770),(109,136350046224417),(110,1072090532207275337998464704534),(111,1288047087694594062),(112,96760110571535),(113,856757880895007686586643243027),(115,15033663521),(116,1035951071811723303),(117,14832836817),(123,12282405043),(124,846769099258085422),(125,12148170866),(126,16644169774),(128,1013340706175336479),(129,6973639401789924311054),(131,413),(132,12685058205),(136,16644292641),(137,118211594543287),(141,16980426798),(142,15772000427),(143,1657522581810946093),(144,14905419600110310195234),(145,911195501532244573910389325858),(147,9298217483318403924109),(149,12282290222),(150,76170960747895902857543722),(151,15771983918),(153,12013887643),(154,255045873156951779398740230154),(156,76170960423579551390760990),(157,2028453909628634261218054658916386),(158,100616656707630),(159,12617924778),(160,127004935774254),(161,11812397102),(162,12617859226),(163,136351656050720),(164,4746593939608145524258503664189482),(165,127005875298350),(166,15503515694),(168,12617924762),(169,11946770586),(171,1666451723256750181),(173,127006882013353),(174,100615649935474),(175,1117019716349255887),(176,833264898251276334),(177,12282093682),(178,1058472921126330575),(179,563008783400951850),(180,8265069173409690419231),(181,16644907145),(182,136351657107488),(184,1342130966025822218),(186,12282388594),(187,11611234350),(188,12685041835),(190,12349530226),(191,262474420197709230964178378775),(192,1022413883913125934),(193,76170812957713905681350698),(194,1135036313881624730),(195,136904365744242),(196,1121496924005982254),(197,168229104672791),(198,129203757498414),(199,9150625492140089565230),(200,9298276034515498328106),(201,127005405356078),(202,12416622746),(206,100617327837352),(207,6937141223661031260738377006440475),(208,824252201572737178),(209,139100368879730),(210,1008893738040541217),(211,4243233078741328805926),(212,101167352037490),(214,14497276047),(215,100615985512494),(216,91284894117780385517895718),(217,8301998703547261378574),(218,136903292002418),(219,79168864116768),(224,3689560502618242146318),(228,11409768509),(229,936862535234707471),(230,1053962173465051182),(231,1441288232415666208),(232,9298167939326738260014),(233,96768433111086),(234,1022418831782789166),(235,1761313),(236,93469629595694),(239,136351656042528),(241,175925551767584),(242,127558852731063),(244,311),(246,1135043460707311730),(248,97318390079534),(249,97318121644078),(250,2029367053930090143766),(251,8265073678116346609697),(252,15100797085),(255,10738720925),(258,128654807089199),(260,136903627808882),(261,120960977551517),(262,100616723710066),(263,846776797584769139),(264,127003324194862),(265,129205233991726),(266,129204562903086),(267,1040449725315334286),(268,986403230916870298),(269,55011437846605010877800462),(271,14698152095),(272,1058466322848481437),(274,127008761372718),(276,115461137539186),(278,1277980),(279,10604478497),(280,136901547188390),(281,136354945687598),(283,127558852730926),(286,103366375194738),(294,103367400792108542871592982),(295,12148154512),(296,129203958825006),(297,76170960747889305787678762),(306,1364621477110136854),(309,193140409412957761349448032266),(310,824257148502597678),(311,247615512838131851835461591067),(312,13356163186),(313,1040440377856041074),(315,2332742053813524014039424399884310),(316,24696889392),(319,12282224686),(320,1017933376915955826),(321,15771820078),(322,114861309292472126491418722),(324,136355213688878),(326,8523418179786486661166),(327,136350851612718),(329,12148097178),(330,120408470012063),(331,4612167953621134778447),(332,1135000575055970365),(334,9298276030116445962354),(337,1342132619454013450),(338,123709756686493),(339,623991301078167736560466616407),(340,1058472920589369458),(341,8523359626942741372974),(342,1058466873409642653),(344,123705729720470),(346,129208119345198),(347,120407194779790),(351,127558852591662),(352,1072090531616979522691956727830),(353,37783175096029308653264927),(354,136354945843246),(355,164379270201354),(356,103915459821614),(357,34457595844717575797997599),(358,11342585902),(365,103915862712367),(367,4026990624),(370,1468229559589126215),(371,12765845015779298992207),(373,109412398879115155631464527),(385,25841274978329),(388,127008157278374),(389,166029410222094),(390,127007083249801),(391,1058466323519627465),(400,1058472921126355058),(401,355810211233259546),(403,1013397337668722734),(405,1040428282355720238),(410,986406526230118514),(412,1040449723436286066),(414,11812552750),(418,1630361895557537869),(419,202317388120111),(423,1630431714076123171),(425,119857237147681),(427,517972787999858726),(429,117659959279639),(433,16711401505),(438,118209782366254),(439,247724370401951767),(440,1504245711217672206),(441,932332544376094766),(449,93698023552660209299472406),(450,10604380193),(452,247723820377620494),(455,30239120105494),(456,1013397337400287278),(457,1044962122311065646),(462,123159329751184),(464,1843224),(472,194621209362531),(475,118211795902578),(476,120410819158130),(477,120410953375858),(484,112443752373284640605503538),(485,1117019716348993582),(488,1396146123604959254),(489,1049437680767713326),(490,124259109585010),(494,113810863341614),(495,7600878292668978028559),(497,9298217483321558515866),(501,2213825479221526577166),(502,17594266599438),(503,14508844000472858901004302),(504,123157516836887),(506,15033679905),(510,1121523315976249390),(511,6714970653592272502815),(513,2028456387322359838346022978994186),(514,2066251526631850164238),(515,123698749366295),(516,68722698223645),(517,1121523315909517519),(519,968389379277144214),(523,1135020366264647741),(524,30790016974870),(525,432),(526,420),(527,416),(543,428),(544,424),(548,109417084888092659004588074),(549,17594266632214),(550,113260301500449),(552,5111746641952959591896167779786782),(553,1121523314097201198),(554,1017933926604423282),(560,127007485935662),(562,517972787932479526),(563,10671570977),(566,128652524994609),(574,127008761053230),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(582,6491138687271034080913202864381999),(583,136345280765975),(586,12683968544),(593,83016886444082),(595,136349106012192),(601,14508844018487257410486286),(604,113811265994798),(605,1062978720179241074),(606,134155586650226),(607,136355079848104),(611,109416937300595736012742702),(614,10551947481160811274251),(616,124808731189362),(623,127008761307182),(625,936862535504150543),(628,138554371817644),(631,9298276030116244635762),(636,120410952818802),(641,63779392602162),(644,127005002817582),(646,87971601760302),(648,8302025743848803926161),(649,1017933376915914866),(651,704545),(655,91268994965550),(657,569514684466311547505743290383),(659,4746623644122356301449358861582367),(665,118211392749583),(667,175925887434799),(670,129208187412594),(688,14315123789751604543522),(694,1657393389530382383),(696,3514655),(698,1630371791766306890),(699,981902930159517811),(701,96768164479022),(702,355810211233259542),(705,123707272192023),(708,3547423),(715,3689704624953277808671),(716,3186987),(721,3449191),(723,1441288232414609440),(724,3547439),(728,3383607),(729,4026925088),(731,15503999119),(732,3547447),(733,119861197004915),(734,26391433527334),(735,12617969311018801094687),(738,10551929453568162258970),(741,463901001410535438),(742,2066251526631850197006),(743,3547457),(746,355801964828868625),(748,3318087),(754,3514703),(757,3514711),(761,4026916896),(762,3514715),(763,990912328974811250),(764,32342455257719094366240786),(769,138553498763325),(771,8634062632476034154611),(772,1824007879146070043),(776,50180385232885341968731617219062284306),(777,3481963),(778,1058473471284396146),(781,30789479956497),(786,3449203),(792,7018293144695921463842028973703194),(793,14942074387581001416719),(803,118761685901495),(804,96723363439837989776392222),(809,391843406298734606),(810,7896026205543435853850),(833,287),(844,17044175241230),(849,1135035759427665981),(873,123157517303855),(881,1035883993079472151),(891,32342123373969347006685210),(899,130872971697813208642543630),(906,522480784801194034),(908,981902930159788147),(912,70730646931632084994351118),(940,1135006073687965820),(950,113813011112078),(955,1053962723422486682),(962,1441220603389673501),(969,517964540790104090),(970,12765664862997775466522),(971,3481959),(986,11142297321521979711530),(987,3758489632),(991,175925618925600),(996,247724369865023502),(999,123155906691105),(1008,702640715096104976),(1010,3449143),(1017,1135011021960126620),(1018,3481903),(1024,166029410254886),(1040,343),(1043,391843406298734618),(1045,3758481440),(1046,8633787858466026315806),(1048,486447589735653418),(1049,1445673074652561430),(1052,3481969),(1055,2914837791066583990303),(1056,127007553347726),(1073,32989040082969),(1074,16643465271),(1090,3416427),(1092,11031603344631304355874),(1102,86871082672158),(1103,1058466322848489614),(1108,3209981194295912431641),(1114,11141234737),(1118,1035858154019414040),(1123,9298212978622352441386),(1128,1441220603993653277),(1129,1040449725517127830),(1130,1008919576832237583),(1135,846820507706706249576388157522),(1137,15100788766),(1139,14497276114),(1142,118211594543306),(1143,109412078534798),(1144,12322906976431257542670),(1149,1612345298024603689),(1152,8634112154473641828406),(1164,1441182120482701337),(1171,32342566095827116572925966),(1173,47834259308566),(1187,468418345470132256),(1195,87971601793169),(1210,12618090908207934595091),(1221,129758144053347),(1227,932332544577454225),(1233,10551929453568162258958),(1243,2029358041783033077782),(1250,16711598134),(1251,1490998),(1253,16980033590),(1259,15100985398),(1261,86865244250142),(1302,1053929182612791326),(1307,100066161795102),(1311,1294366),(1317,23878056036510077672480790),(1319,7600878300365559554063),(1324,9298194954321929101383),(1325,12349530255),(1329,123159127916625),(1334,13355924648408021327914),(1337,124806650757288),(1350,8486430102296889712670),(1351,129207314809039),(1358,1053941280395296874),(1359,927840490828922958),(1360,8486430115490425069607),(1366,8485749997727039873047),(1368,1035926881885814886),(1369,1117019163639275559),(1370,11437373169657520111647),(1373,10738720922),(1374,175925887361056),(1387,1753174),(1388,100617260679327),(1396,100617260679191),(1409,1657393389530578992),(1424,16644489273),(1428,127008761258153),(1438,108203104088588605979025455),(1442,981883686357368922),(1443,1135035762783133774),(1454,100616052662417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x268c070807f0581 0x1b940a486f081c3 0x5260bc80cc81cb 0x3940028b210201) (w 0xedc0a4815103fa 0x5c19b816f053a 0x29c09784810236 0x15c4070410180fa)) (q (w 0x39456b841b087e 0x46c0b780a70202 0x4bc03e8017066e 0x1ad45168830814f) (w 0x38635f86c50d62 0x5c07081cf014d 0x1f408d81070b8e 0x5e147812f02de))) (q (q (w 0x1bba03ec1830dd9 0x23c002844b080e 0xf7a00bc6c3002e 0x4fa053c0df0b8a) (w 0x2b411740cd819a 0x4060f9838481cb 0x6340988b211569 0x106c34c85b9004e)) (q (w 0x271c28b807f011e 0x60e00b82890d86 0x1d8405b816f0155 0x2de0b781908157) (w 0x140c185530155 0x30408080b48157 0xa40bb851301f6 0x60c24081d7017a)))) (q (q (q (w 0x73205ec0ab002e 0x8bc05685130266 0x5c0eb80ab017a 0x2da055c1830902) (w 0x60c00280d10aa6 0x2f6161875e816f 0x23c07280d70c61 0x1421f85f5016e)) (q (w 0x60c05580170a2e 0x100441088de816f 0xe8c199834908e6 0x1422182a50416) (w 0x2ac117851701ea 0x2d2055c0170306 0xa3c080c177059a 0x2ac28980fb01b6))) (q (q (w 0x60c240801703ae 0x4cc1c140ab816e 0x1a64013851303fa 0x106c2dc86c300fe) (w 0x2ac047822f015a 0x271c0c18481016e 0x5e00b81d70a2e 0x2ae35e84510d61)) (q (w 0x94c12680bd0eb5 0x5bc0a240b7825a 0x5a0c1c28b017b 0x12a00bc0050aaa) (w 0x12e00b8005015e 0x306003816d0181 0xb20b6cabb002d 0x1e4c3ca822d0872))))) (q (q (q (q (w 0x1a92016c08f0152 0xa9c0868b2111a2 0x1cd4016832702da 0x10fc2e385f50182) (w 0x1c2a98761020e 0x14c56b80050096 0x11415b4007802e 0x234452c402d80de)) (q (w 0x8b420d892b0b9e 0x43459083a3005a 0x12042a9805709de 0x2bc014800b0126) (w 0x5c0298ad7000a 0x7a4121400b800e 0x7ec164813f03fa 0x6340988251025e))) (q (q (w 0x11414183911642 0x1409789c7067a 0x32c1224029802e 0x106c2dc8ad7091e) (w 0x128a016cb210dde 0x14c016404b8196 0xa4240800b000e 0x3d40b64007802e)) (q (w 0xa0c286400b800e 0x1204590804a8053 0x271c286806f00f6 0x7c014843f0bd6) (w 0x2c057800701ea 0x155400b805315ae 0x15540024007800a 0x2a7c17587588017)))) (q (q (q (w 0x5e5a28ab1153a 0x7e00380090009 0x1412014c033000d 0xdb41d181fd0062) (w 0x25420e86250eee 0x181c0f6402d800e 0xb424080070236 0xb7a016c01f0052)) (q (w 0x58404840318112 0x16ec1b6808701ee 0xce01680070256 0x5d411e83d50291) (w 0x7c24080070066 0x87405940338236 0x4f40aa81eb002e 0x133401882df0b66))) (q (q (w 0xd3c21f857102ee 0x4b412984410c26 0x35a00bc28b02de 0x17ac28b80b701a6) (w 0x5bc00b804b887e 0xa0420e862502ae 0x4ac01840178902 0xa2c00b80e30a2e)) (q (w 0x94c096800502a2 0x10fc2fa85eb0ae2 0x1204003828102de 0xac1c58720802f) (w 0xa0400b80aa8063 0xb408d80330902 0x5e00f80070052 0x5c0ce82cd0ce5)))))) (q (q (q (q (q (w 0xa0405582530062 0x5bc0bb811b0066 0x1c00f80290902 0x7c40ce4017805a) (w 0x5c147402d83e6 0x112a00bc0050aaa 0x23c09580e515d2 0x46c06a80170266)) (q (w 0xc600f800702de 0x112c037812b04b1 0x35401880290096 0x4cc0b7808f000a) (w 0x46c00f8007002e 0x1204003811b03da 0x9c0ec4031803e 0x4ac21f857101be))) (q (q (w 0x1b0c00b8031011e 0x39406b4033800e 0x1401486c30066 0x332002c017011e) (w 0x46c002817507aa 0xc400f8481000e 0x6bc00340058016 0x4cc56c400b800a)) (q (w 0x1c002800b0256 0x2c02281d88017 0x1600280070256 0x1e2bd81f301b5) (w 0x147a005c2330009 0x1200bc5b3004e 0x199200fc485058a 0x19d4236866102ce)))) (q (q (q (w 0x16cc10884a68053 0xc600281510516 0x19d433782850051 0x50407e80068053) (w 0x5441178109016a 0x54c018800502ee 0x7e097801e800f 0xce417c815b0285)) (q (w 0x11242ea86728063 0x11040d9861301b2 0x1d0c2a980e10caa 0x13443bb803101b6) (w 0x8cc162810108ea 0x5e400f80fb01f2 0x1c002816f025e 0x512019c0d10063))) (q (q (w 0x56a025c031011a 0x2d402e832b001a 0xcc00380fb0096 0x181a003c031000a) (w 0x4bc2428005044a 0x1bc429386e08063 0x37c01380148067 0x10fc225857100de)) (q (w 0x8dc17c816b0d86 0x14003808f029a 0x1bbc41386c28097 0x1c047804b15ae) (w 0x29b423a85128097 0x154c39f872b0e22 0x1374263405783ae 0x1ee39987370cca))))) (q (q (q (q (w 0xac03d8a6d0ec1 0x5bc28984750892 0x110430981d7000a 0x4cc28b807f0d32) (w 0x15c070808f025e 0x5bc00584410c26 0x1c07289c70266 0x1e097801f0096)) (q (w 0x5340ec803b0709 0x1e00380050096 0x5140d581d514b5 0x12140c6812f03a6) (w 0x14003814b0796 0x12a425689468017 0x3412d87cf14c6 0x2c13682570012))) (q (q (w 0xa340ed802d07ba 0x1214097818d03a6 0x1400383cb0296 0x6540b181608013) (w 0x1eda005c14b0352 0x12fc16883bd01ca 0x22d413984a90452 0x2c0b1827102c2)) (q (w 0x5d40d4825b06da 0x14003814b0012 0x1ccc5818736800f 0xcc03f892b0756) (w 0xb7408380e10c32 0xc456b81db095a 0x89423e84a50956 0x1c2a8814d09be)))) (q (q (q (w 0x4bc242816f000a 0x2b4042847c8013 0x155409784850aa2 0x2600380050012) (w 0x12142a884df03a1 0x142aa8009025e 0x1c2aa83f5000e 0x93c0d5820e8013)) (q (w 0xec006845303f6 0x240a681d903a6 0x86a004c007000a 0xa2c09c828b002e) (w 0x1ddc56b84d102a2 0xbdc16682f9118e 0x2d41fe84530282 0x15542a8816f02ee))) (q (q (w 0x1400482b5000e 0x114c0d58a728017 0x53400685b703a6 0x1c005814500ba) (w 0x12dc04f400b800a 0x18a00bc005000e 0x6040ed88c7015a 0xff42298017001a)) (q (w 0x15440b78177016a 0x2415a80070aaa 0x1200bc00b000a 0x13da00fc01708c2) (w 0x1ada015c5851072 0x6b456b802b014e 0xafc53184ad0a62 0x7640ed800d0076))))))) (q (q (q (q (q (q (w 0x5c00f814d067a 0x1c2aa800b011e 0x4040ec400b800a 0x1f3c002814d0076) (w 0x2e00385550016 0x8c00a8055049d 0xbdc02484b91082 0x125407c4015829a)) (q (w 0x6b410d8ad6802f 0x3444e82bf0a62 0x76c0c08193004e 0xa4c07c828b002e) (w 0x2c0c38005024a 0x231a006c009000e 0x424056813f02de 0x542a880fb0aaa))) (q (q (w 0x2c0da82b5001a 0x5e0048005000e 0xbc41868309062d 0x841ae8025096a) (w 0x18c0ed8193073a 0x2c41dc84270846 0x340a68015002e 0x4a427481b50aaa)) (q (w 0xad400385510016 0x15541fa80050012 0x6843f94009800e 0xe4a005c2150426) (w 0x74c00584850036 0x624106855100ce 0x52c118826702c2 0x2e0048005000e)))) (q (q (q (w 0x23c12d836300b1 0x8c413381610016 0x14004814b000e 0x604008815a800f) (w 0x2d402282c501e6 0x1424003800502ee 0xdca004c007000a 0x30c253400b8046)) (q (w 0x3e42ab828b064e 0x24092818f0346 0x1422004c007000a 0x36003800502ee) (w 0x4428680f50b4d 0x6040ed80b502b6 0x41c2e382c5008a 0x1c002800d0a12))) (q (q (w 0x154c06285a68023 0x60408385c703b6 0x1428482c5008a 0x29b43464017800e) (w 0x112403d87b7020a 0x93c0268b21002e 0x76c22086130022 0xb140b7818108ea)) (q (w 0x8b428480450466 0x2bc054818f056a 0x2600380050012 0x1c029800d0555) (w 0x1144774011800a 0x1400480b508a6 0x1200bc177000e 0x7bc014401f8326))))) (q (q (q (q (w 0x110430981070c76 0x16ca00fc1db003e 0x2c145801f034a 0x61c0da80f908ea) (w 0x15440b78017024a 0x4415a80090aaa 0x142848007000a 0x27c0e8400b800e)) (q (w 0x1554057800d07a6 0x11400280090aa2 0x742006c0070016 0x2bc00681b5002a) (w 0x1c00580110aaa 0x142400280090aa2 0x1c13f8007000a 0x148a003c1df000b))) (q (q (w 0x79c40081c30f6a 0x1fd455988008013 0x2e0b780050882 0x361f6817f01bd) (w 0x2c00281c90be5 0x462a8800b8222 0x66400ac8890361 0x7e05e87b4802f)) (q (w 0xa8a010c9190cf1 0x1cc2011c19b1112 0x1c4225829f04de 0x1ed4004836f0ebe) (w 0x171c0f185f30b7a 0x79c13c882b04ba 0x1fd401f81070c32 0xa2c05e80098882)))) (q (q (q (w 0xa64e384830be6 0x64015c59902e1 0x71414f829b0ac2 0x79c2f981e31002) (w 0x1af435586c5026e 0x1fd401486a90d72 0x130408384410b8e 0x1d6c021875e8033)) (q (w 0x20ac01f828b003e 0x41c30c81e70be6 0x293a00fc4410fea 0x6fc2328027008e) (w 0x1bb40e0856d0aea 0x1bac378890100fa 0x221400f86c70dd2 0x7e0838619083e))) (q (q (w 0xc64014c4e30d61 0xb741c08361038a 0x11942b681e70aea 0x1afc3628137105a) (w 0x1fd400f86bd0d56 0x41c22088850c32 0x90a00cc019083e 0x6200fc20104ba)) (q (w 0x54a008c0050022 0x1554074401982de 0x7f400c402d800a 0x1fc01682491002) (w 0x11043fa89c70a2e 0x66002841d0fca 0x6435e89db0919 0x41c2e389c70982)))))) (q (q (q (q (q (w 0x10743f284410fea 0x155439f4019800a 0x92412f82070bf2 0xb455a801f1002) (w 0x1403f81e704f2 0x41c30c89c70a2e 0x10743f284410fea 0x2a341c081ca805b)) (q (w 0x79c2ba81c505ba 0x20b409b84650ada 0xb435e86bf0d8a 0x18643fa85510032) (w 0x107c0838441110a 0x444e38517000a 0x12242fc400b8016 0x3403281e106ae))) (q (q (w 0x10fc2b883ed0b96 0x10743f2801f0c4a 0x1d4c308400d8232 0xac2b04011807e) (w 0x97c00b88008033 0x5e0f385f30f7e 0x12c42cb826b04ed 0xbfc244817b0232)) (q (w 0x11942208797167a 0xbc00c402b826e 0x3413c81990056 0x1efc01f825f1002) (w 0x18642e381e70be6 0x4dc22087f5020e 0x11043fa81c2801b 0x7416381708033)))) (q (q (q (w 0x78c14d8022803b 0x1d7c2f9809b0012 0x171c26086cf0e8e 0x1c42bb4009820e) (w 0x171456b844b00de 0x8e047843f0ae2 0x2af40f381e30c21 0x8c38986cb003e)) (q (w 0x1e40178009026e 0x120c191844b01be 0x10fc2b8800b011e 0x11043fa81070b8e) (w 0x26002841d0fca 0x79c0f1829f0029 0x1b1409b801f157a 0x2435486b90d7a))) (q (q (w 0x1fd408385c70982 0x1420e87e50882 0x8fc3084009938e 0x2af40f381e304ba) (w 0x1b3c3a380158f7e 0x79c0f180108047 0x4dc2a885f3003e 0x1fd408385c70046)) (q (w 0x1e420e87e50882 0x23c00280090896 0x7c00b40118016 0x171c3fa87e50047) (w 0x13040838441083a 0x1af409b86b90d52 0x22008c0050022 0x112a004c0111396))))) (q (q (q (q (w 0x9aa008c08f0dc6 0xae59e8465095e 0x4409b801f0019 0x2420e87e50016) (w 0xe04014400d800a 0x15b42e5831906ca 0x119416e81e70aea 0x1afc41686c5026e)) (q (w 0x41c30c800d0d7a 0x1400484410c26 0x4609b802a801b 0xfc008874b0045) (w 0x1cc017868b026e 0x23c225832301be 0x16242d481070b8e 0x10742d1841b0b72))) (q (q (w 0x56404b4011800a 0x2cf431281bb0f6e 0x69c0b9841d0b46 0x106c2dc8137003e) (w 0x4dc20d85a90616 0x1aa435c86bf105a 0x3429d80110d7a 0x3600480050016)) (q (w 0x17cc0c582230791 0x189408385c70f7e 0x18bc2d78901083a 0x189422580650c66) (w 0x2c04780df083a 0x24002841b0b12 0x14ec00686ab0d8e 0x23ec11186108023)))) (q (q (q (w 0x1efc2f981e7037e 0x16a408385c700fa 0x240420e85a30836 0x4437586e90d8e) (w 0x1aac22580df00ca 0x10742c48625001a 0x2c004808f0836 0x1c4c00a4009800a)) (q (w 0x1bc03c8ad7042e 0xd4013844b0b8a 0xfc2c481070b8e 0x57a005c41b0b52) (w 0x47c090400d80a2 0x6f412340118c16 0x362db800c802b 0x1200fc36f0389))) (q (q (w 0x8608385c70042 0x7a011c551000d 0x106c1f685a903ce 0x194c56b401f800a) (w 0x25d417285be8053 0x442ec8633075e 0x16a430c803f04f2 0x41c12f825d0bd6)) (q (w 0x20ac2f9843f0836 0x16e400a401183ce 0x56432841b028e 0x8ec0b7898b0a01) (w 0x136c29f8019038a 0x26c0f3882b0be6 0x1074312841b0b52 0x7c35486c50057)))))))) (q (q (q (q (q (q (q (w 0x240118497000a 0x71c0cb801c805b 0x1ac281401d838a 0x48400b86330476) (w 0x138412f825d0a7e 0x20ac2f985cf0b52 0x125c20d800b0136 0x1c7c01a86cb0e26)) (q (w 0x13040168023006a 0x2352018c009000a 0xc436180050aaa 0x2d1c04d402d805a) (w 0x7c01a86cb0e3e 0x140118009092e 0x28b404d401f805a 0x140048031892e))) (q (q (w 0x8c362802d0d52 0x90400e401f803e 0x234c23a83a30a0a 0x37c01f8ad7001a) (w 0x1894037807900fe 0x10741f685710b52 0x1304002843f0836 0x12140068028803b)) (q (w 0x14400a400d803a 0x9c004801f000a 0x141af8010802b 0x2c06c801515ae) (w 0x7c0068497000a 0x59435b400b8012 0x884013876c801b 0x1aa424b86490056)))) (q (q (q (w 0x1b14002841b0b9e 0xcbc00580090046 0x8ec38a4011803e 0x20ac14d853f002e) (w 0x16a42e7809b157a 0x1acc00886b50836 0x7c24b8005001a 0x8c36286b90d52)) (q (w 0x36260800b0012 0x3400486a90061 0x14011800b0d8a 0x10c2f94009938e) (w 0x106c2e781e70f7e 0x12005c1070c32 0x6c0f2400d82d2 0x1c1c2be4011829e))) (q (q (w 0x79c38e80350836 0x240068555000a 0x1b0c0088008801b 0x360068a3e8023) (w 0x20ac2f986190085 0xc0064015820e 0x122c1a340038012 0x28c03840178912)) (q (w 0x191c38c83b5061e 0x6e24180010226 0x1d4c04385330381 0x106c2d4803f0002) (w 0xc004800d000a 0x3400080110007 0x3400d80118012 0x5cc09d401b8012))))) (q (q (q (q (w 0x127424f8801095e 0x4c411886c2803b 0x1ae435483e1003a 0x88c00088fb04b6) (w 0x20b41af882b0be6 0x10742d1841b0b52 0x6c35f80110d7a 0x2400680050006)) (q (w 0x640b780d08003 0x4441b180008007 0x22c1fa40018002 0x360f380188013) (w 0x7fa008c1e70079 0x14008822d0216 0x12008c5510002 0x17ca008c0110da6))) (q (q (w 0x3ca00dc0a90c06 0x1420d8081017e 0x154400d80110002 0x19da008c001000a) (w 0x1efc13086910f0a 0x9c0f38002803b 0x400280f501de 0x2a407340038022)) (q (w 0x7c0278002803f 0xe3a180110002 0x4655083d10d01 0x7e00f80f503ed) (w 0x19d2014c5530005 0xa015c2df0fc2 0x186c015402d8aaa 0x43c4ab402b9642)))) (q (q (q (w 0x434014802a8063 0xc01880051576 0xa62015c001005a 0x79c0db801902de) (w 0x9c15880310aa6 0xc015808101e6 0x423380050002 0x145ae81de8033)) (q (w 0xb40008003021e 0x173c05c82b88057 0x8b420d879303ce 0x2d7459083530a2e) (w 0x14087802d0056 0x2bc054808f0006 0x1d9a001c0010032 0x1840f3822d0812))) (q (q (w 0xc01680290152 0x60008019000a 0xe1ca80c70081 0x4200cc3f50045) (w 0x10142d88a4f006a 0x463df81e70b8e 0x83200cc5530031 0x20fc2e6816f011e)) (q (w 0x402f86c3006a 0x5f2011c00503ce 0x4011802984b6 0x23c0ae402387ea) (w 0x1401b80df00de 0x1401a800100be 0x8a015c00100be 0x662a880190aa6)))))) (q (q (q (q (q (w 0x1012011c6830055 0xb61ad81e711aa 0x88c41c81230975 0x161408b816f0332) (w 0xdc52584b307d6 0x79c24b8001006a 0x9843704031800a 0xb401880338d02)) (q (w 0x3c1ad8a3f000a 0x12016c3f50002 0xc651f871d0afa 0xab422a82a90a21) (w 0x8bc1c280ad0886 0x4190847f01ea 0xd6c01685550062 0x12007c001001e))) (q (q (w 0xc61fa802d9056 0xcc00281e707fd 0xc61fa8031146e 0x42019c0dd0835) (w 0x3c01880050b06 0x1edc0ee80128023 0x1aac35e86c5026e 0x400886a90d72)) (q (w 0x3e00780050032 0xc400785551641 0xb2007c0310116 0x41fa80118052) (w 0x8c4714029801e 0x32011c00f0052 0x5bc002805f006a 0x155436180010176)))) (q (q (q (w 0x3c0148023045e 0x218c14f8012801b 0x4e130882a801f 0x275a011c6790d56) (w 0xc41d080050026 0x100c1d883448053 0x23c404e83710bfe 0x1a1414b831f0c12)) (q (w 0x17ac4428069033e 0x249c34c84190bca 0x1a44346843f083e 0x154c1c480ff0d12) (w 0xd6c2aa80351642 0x8bc4e38385089a 0x401481d70a2e 0xa60188005001a))) (q (q (w 0x1aaa016c2610059 0xc4014808b0042 0x15c401586b68043 0xa61fa8021087e) (w 0x40ba82050009 0x17c19180048057 0x1bdc34240318002 0x145c07f80e50d1a)) (q (w 0x402f80050062 0x34010802b011e 0x1b0c2aa8028801b 0x20c19a400d801a) (w 0x9c0814021815e 0x14079815102a6 0x45409380ce8053 0x61401c811d05b6))))) (q (q (q (q (w 0xa426880fb00da 0x8240eb80ed081e 0x16c00281e70aa2 0x6c000800d0042) (w 0x15440eb80050106 0x2ca405a401b801a 0x1154196811d004a 0x11fc1f18185030e)) (q (w 0x99440040218002 0x1a1c37380e904c2 0x34002829502de 0x1a1c0fa86e6804b) (w 0x1401281fd08ce 0x96037800d015e 0x7f434388a90dcd 0x2b5c00281e70052))) (q (q (w 0x9405780ed01ea 0x15440578021001a 0x14f2010c00d0036 0x61c08e80b5096e) (w 0x9623f807508fe 0x1a1c37380e9071d 0x94014c3f1000a 0x400d8ad70042)) (q (w 0x4c343401b8e86 0x8600281d7138e 0x1b3439f80150e89 0x125c014401583ce) (w 0x340628551002a 0x8456b80050036 0x2c84062882a802b 0x560068005002a)))) (q (q (q (w 0x3a43a28261001d 0x1b3439c86870dce 0x52007c001000a 0x86003801b8aaa) (w 0x91a012c0f5043d 0x1dc20d85b91566 0x2c8434780050a2e 0x401080250642)) (q (w 0x271c00d8015001a 0xa62a98014804b 0x2bc00284671055 0xae00d8b21001a) (w 0x105c35182e71575 0x7e41a9822d0172 0x10fc2e385f50a6e 0x8407a8029020e))) (q (q (w 0x140128015001a 0x5600d8b210056 0x3c2008c0010022 0x3d4000808102c6) (w 0x3600680150022 0x9c20587c90d0d 0xd7c02f86e700a2 0x79c35b80010816)) (q (w 0x4600680050816 0x1400082610595 0x1b9c56b8687002b 0x8c000835f00be) (w 0x341af805f0022 0x26a008c0050002 0x19ec348868d09ba 0x4200ac005002a))))))) (q (q (q (q (w 0xeec47640118aaa 0x7404788328037 0x2a3c00282210432 0x1f2445e4021865e) (w 0x227c01381e707de 0x271400680050042 0x17c197801b06b6 0x4400c800106be)) (q (w 0x29435e4021801a 0xd6c01086790d56 0xd7c02f832f0036 0x44002800d0002) (w 0xde407585f68037 0x32417a84f90652 0x8600083bb11ce 0x400280330029))) (q (q (w 0x2b5c1ad8023138e 0x17c002801b0042 0x64000800d06be 0x4c019868a802b) (w 0x1842009c001000a 0xbc131829f026a 0x20ac2f980990b52 0x1bc420d83ed0606)) (q (w 0x1ba433e86eb0dca 0x140f380130d8e 0x1e412f86108027 0xfc4e38223155a) (w 0x17cc30c85a9002e 0x4c083841b1056 0x4006835f00be 0x14011800503ce)))) (q (q (q (w 0x4006835f00be 0x1c00a80110032 0x4006835f00be 0x14ac30a40098012) (w 0x26dc0fe8131097a 0x11fc00281e703ea 0x2b5c34380770002 0x1a44005868c8023)) (q (w 0x125c008802d0cf6 0x1405085550aa2 0xd7c02f8009138e 0x17c0038001001a) (w 0x2e000800d06be 0x79c0db81830b79 0x2a44cb855501d2 0x41af805f003a))) (q (w 0x242a881070b8e 0x160058005001a 0x17c00289d7001d 0x2c2a8800106be) (w 0xd7c02f8007001a 0x182000c001001a 0x7c07a81ff0006 0x680090002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539051 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1239,Z2223,Z3774⟩,⟨(R u67 Z555 67),(R (R Z1495 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),(R Z3928 u76 76)⟩,⟨(R u32 Z785 32),(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),(R Z4063 u60 60)⟩,⟨Z1046,Z2011,Z3462,Z1046⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u18 Z1297 18),Z2307,Z3833⟩,⟨Z637,(R u32 Z1516 32),Z2623,Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,Z2995,Z4114⟩,⟨(R u18 Z1094 18),(R Z2063 u120 120),Z3538,(R u18 Z1094 18)⟩⟩,⟨⟨Z335,Z1355,Z2358,Z3879⟩,⟨Z705,(R (R u32 Z1632 32) u64 64),Z2700,Z3978⟩,⟨Z950,(R u34 Z1912 34),Z3196,(R Z4138 u48 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3594,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z404,(R u32 Z1400 32),(R u63 Z2401 63),Z3906⟩,⟨(R Z749 u31 31),Z1763,(R u56 Z2768 56),Z4038⟩,⟨(R u82 Z1007 82),Z1959,Z3323,(R Z4160 u60 60)⟩,⟨(R u32 Z1187 32),Z2170,Z3670,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1256,Z2254,Z3792⟩,⟨(R (R Z561 u73 73) u76 76),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3932 u76 76)⟩,⟨(R u32 Z794 32),(R u98 Z1827 98),Z2948,Z4097⟩,⟨Z1058,Z2018,Z3467,Z1058⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3841⟩,⟨Z647,Z1535,(R (R Z2645 u119 119) u123 123),Z3961⟩,⟨(R u82 Z910 82),Z1880,Z3017,(R Z4122 u60 60)⟩,⟨(R u82 Z1109 82),Z2070,Z3543,(R u82 Z1109 82)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1367 u31 31) u59 59),Z2363,Z3883⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3985⟩,⟨(R u67 Z960 67),(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),Z4142⟩,⟨Z1156,(R u34 Z2125 34),Z3615,Z1156⟩⟩,⟨⟨(R u1 Z423 1),Z1429,(R u128 Z2477 128),Z3910⟩,⟨Z755,Z1778,(R Z2801 u120 120),Z4042⟩,⟨(R u82 Z1011 82),Z1976,Z3328,(R u82 Z1011 82)⟩,⟨(R u56 Z1192 56),(R Z2191 u59 59),Z3719,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1265,Z2276,Z3803⟩,⟨Z621,(R u32 Z1503 32),(R u98 (R u82 Z2583 82) 98),(R Z3939 u76 76)⟩,⟨(R (R Z826 u76 76) u96 96),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z4105 u48 48)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2042,Z3495,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z315,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3849⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1617 32),(R u56 Z2654 56),Z3969⟩,⟨Z917,(R (R Z1900 u69 69) u97 97),(R u128 Z3114 128),Z4127⟩,⟨(R u82 Z1119 82),Z2088,Z3572,(R u82 Z1119 82)⟩⟩,⟨⟨Z395,(R (R Z1389 u95 95) u123 123),Z2376,(R Z3895 u76 76)⟩,⟨Z724,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z4007⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R u128 (R u127 Z3291 127) 128),Z4148⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3620,(R Z1176 u95 95)⟩⟩,⟨⟨Z513,Z1455,(R u128 Z2481 128),Z3915⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1782 67),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4049⟩,⟨Z1025,(R Z1984 u55 55),Z3337,Z1025⟩,⟨Z1211,Z2198,Z3735,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1285 u73 73) u81 81),Z2298,Z3826⟩,⟨Z631,(R u32 Z1512 32),Z2610,Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R Z2989 u60 60),Z4109⟩,⟨(R u18 Z1081 18),Z2055,Z3517,(R u18 Z1081 18)⟩⟩,⟨⟨(R u67 Z331 67),Z1341,Z2339,Z3868⟩,⟨Z687,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2694 u120 120),Z3973⟩,⟨(R Z940 u3 3),Z1905,(R Z3121 u123 123),(R Z4133 u48 48)⟩,⟨Z1130,Z2096,Z3579,Z1130⟩⟩,⟨⟨Z400,(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3900⟩,⟨Z735,(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),Z4017⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z3317,Z4152⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3642,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z524,(R (R Z1473 u31 31) u61 61),Z2511,(R Z3919 u76 76)⟩,⟨Z779,(R u67 Z1792 67),Z2912,(R Z4056 u48 48)⟩,⟨Z1038,(R Z2006 u111 111),Z3397,Z1038⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3756,(R (R Z1233 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1247,(R (R Z2249 u48 48) u60 60),Z3786⟩,⟨(R u67 Z556 67),(R (R Z1496 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),(R Z3929 u76 76)⟩,⟨Z788,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z4064⟩,⟨Z1048,(R u56 Z2014 56),Z3463,Z1048⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1299 18),Z2309,Z3835⟩,⟨Z638,Z1532,(R (R Z2641 u119 119) u123 123),Z3956⟩,⟨(R u82 Z906 82),Z1868,Z2998,(R Z4115 u48 48)⟩,⟨(R u82 Z1103 82),Z2064,Z3539,(R u82 Z1103 82)⟩⟩,⟨⟨Z336,(R (R Z1363 u31 31) u59 59),Z2359,Z3880⟩,⟨Z707,(R u34 (R u1 Z1663 1) 34),Z2719,(R Z3979 u60 60)⟩,⟨(R u67 Z951 67),(R u34 Z1916 34),(R (R Z3198 u61 61) u64 64),(R (R Z4139 u48 48) u60 60)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2116 u73 73) u97 97),Z3596,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1406 32),(R u63 Z2402 63),Z3907⟩,⟨(R Z750 u31 31),(R Z1768 u3 3),Z2787,Z4039⟩,⟨(R u82 Z1008 82),Z1969,Z3324,Z4161⟩,⟨(R u56 Z1189 56),Z2183,Z3684,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1259,Z2255,Z3799⟩,⟨Z575,Z1500,(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76)⟩,⟨Z805,(R u98 Z1828 98),Z2958,(R Z4099 u60 60)⟩,⟨Z1064,(R u56 Z2021 56),Z3488,Z1064⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3842⟩,⟨Z648,Z1536,(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨(R u82 Z912 82),Z1881,(R u128 Z3108 128),(R Z4124 u48 48)⟩,⟨(R u82 Z1113 82),Z2076,Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z346,Z1370,Z2364,Z3884⟩,⟨Z720,(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨Z961,(R u98 Z1936 98),(R u128 Z3216 128),Z4143⟩,⟨Z1158,(R u34 Z2128 34),Z3617,Z1158⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1446 u76 76) u96 96),(R u128 Z2478 128),Z3911⟩,⟨Z761,(R u67 Z1779 67),(R Z2805 u120 120),Z4044⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),Z3331,(R u82 Z1012 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2193 u59 59),Z3722,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1268,Z2285,Z3806⟩,⟨Z622,(R u32 Z1504 32),(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨(R (R Z828 u76 76) u96 96),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4106⟩,⟨(R (R Z1075 u69 69) u81 81),Z2044,Z3496,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z316,(R u82 Z1329 82),Z2329,Z3854⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1618 32),(R Z2671 u60 60),Z3970⟩,⟨Z922,(R (R Z1901 u69 69) u97 97),(R u128 Z3115 128),Z4128⟩,⟨(R u82 Z1120 82),Z2089,Z3574,(R u82 Z1120 82)⟩⟩,⟨⟨Z396,(R (R Z1390 u95 95) u123 123),Z2378,Z3896⟩,⟨Z725,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z4011⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u128 (R u127 Z3293 127) 128),(R Z4149 u60 60)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3632,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z518,(R (R Z1469 u31 31) u61 61),(R Z2483 u111 111),(R Z3916 u60 60)⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4053⟩,⟨Z1027,Z1985,Z3339,Z1027⟩,⟨Z1214,Z2200,Z3738,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1286 u73 73) u81 81),(R Z2299 u61 61),Z3829⟩,⟨Z632,(R u32 Z1513 32),(R (R Z2615 u55 55) u59 59),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R Z2991 u60 60),Z4111⟩,⟨(R u18 Z1083 18),(R Z2060 u120 120),Z3521,(R u18 Z1083 18)⟩⟩,⟨⟨(R u67 Z332 67),Z1343,(R Z2351 u48 48),Z3873⟩,⟨Z700,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2695 u120 120),Z3974⟩,⟨(R Z941 u3 3),(R u34 Z1906 34),Z3177,(R Z4134 u48 48)⟩,⟨Z1132,Z2102,Z3589,Z1132⟩⟩,⟨⟨Z401,Z1394,(R u63 Z2396 63),Z3901⟩,⟨(R Z745 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,(R Z4025 u48 48)⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3318,Z4153⟩,⟨Z1182,(R u98 Z2157 98),Z3644,Z1182⟩⟩,⟨⟨Z525,Z1478,Z2512,(R Z3920 u76 76)⟩,⟨(R u32 Z780 32),(R u34 Z1800 34),Z2920,Z4057⟩,⟨Z1039,(R (R Z2008 u111 111) u119 119),Z3445,Z1039⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3763,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1248,Z2250,Z3787⟩,⟨Z557,(R (R Z1497 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),(R Z3930 u76 76)⟩,⟨(R u32 Z789 32),(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),(R Z4085 u48 48)⟩,⟨Z1051,Z2015,Z3464,Z1051⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1303 18),Z2311,Z3837⟩,⟨Z640,Z1533,(R (R Z2642 u119 119) u123 123),(R Z3959 u60 60)⟩,⟨(R u82 Z907 82),Z1872,Z3015,Z4116⟩,⟨(R u82 Z1107 82),Z2065,Z3540,(R u82 Z1107 82)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1364 u31 31) u59 59),Z2361,Z3881⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3980⟩,⟨Z952,(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),(R Z4140 u48 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3613,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1411 32),(R u128 Z2473 128),Z3908⟩,⟨Z751,(R Z1769 u3 3),Z2788,Z4040⟩,⟨(R u82 Z1009 82),Z1971,Z3325,(R Z4165 u60 60)⟩,⟨(R u32 Z1190 32),Z2185,Z3686,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1260,Z2257,Z3800⟩,⟨Z584,(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76)⟩,⟨Z807,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨(R (R Z1070 u69 69) u81 81),Z2039,Z3491,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3847⟩,⟨Z654,(R Z1548 u96 96),Z2647,Z3965⟩,⟨(R u82 Z914 82),Z1886,(R u128 Z3110 128),Z4125⟩,⟨(R u82 Z1114 82),Z2077,Z3559,(R u82 Z1114 82)⟩⟩,⟨⟨Z353,Z1381,Z2368,Z3885⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2736,(R Z3999 u48 48)⟩,⟨(R u67 Z962 67),(R u98 Z1937 98),(R Z3228 u125 125),Z4144⟩,⟨Z1161,(R u34 Z2131 34),Z3618,Z1161⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1447,Z2479,Z3912⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,(R u56 Z2872 56),Z4045⟩,⟨Z1021,(R Z1982 u55 55),Z3333,Z1021⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2195 u59 59),Z3725,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1274,Z2294,Z3809⟩,⟨Z628,Z1507,(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1841 98),Z2965,Z4107⟩,⟨Z1076,Z2046,Z3498,Z1076⟩⟩,⟨⟨Z320,(R u82 Z1332 82),Z2335,Z3861⟩,⟨(R (R Z670 u69 69) u73 73),(R u32 Z1620 32),Z2681,Z3971⟩,⟨Z924,(R (R Z1903 u69 69) u97 97),(R u128 Z3116 128),(R Z4131 u60 60)⟩,⟨(R u82 Z1121 82),Z2091,Z3575,(R u82 Z1121 82)⟩⟩,⟨⟨Z398,(R Z1391 u123 123),Z2379,Z3897⟩,⟨Z726,(R u98 Z1739 98),(R Z2749 u119 119),(R Z4013 u60 60)⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R u128 (R u127 Z3296 127) 128),(R Z4150 u60 60)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3639,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z519,(R (R Z1470 u31 31) u61 61),Z2488,Z3917⟩,⟨Z777,(R u67 Z1790 67),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4054⟩,⟨Z1032,Z1988,Z3341,Z1032⟩,⟨(R (R Z1230 u96 96) u120 120),Z2205,Z3739,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1288,(R Z2300 u61 61),Z3830⟩,⟨Z633,(R u32 Z1514 32),(R (R Z2616 u55 55) u59 59),(R Z3952 u48 48)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1855,Z2992,(R Z4112 u60 60)⟩,⟨(R u18 Z1087 18),(R Z2061 u120 120),Z3524,(R u18 Z1087 18)⟩⟩,⟨⟨(R u67 Z333 67),Z1344,Z2356,Z3874⟩,⟨Z701,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2696 u120 120),Z3975⟩,⟨Z948,(R u34 Z1910 34),Z3194,(R Z4135 u48 48)⟩,⟨Z1135,(R (R Z2112 u73 73) u97 97),Z3591,Z1135⟩⟩,⟨⟨Z402,(R u32 Z1395 32),(R u63 Z2398 63),Z3902⟩,⟨(R Z747 u31 31),Z1746,(R u56 Z2755 56),(R Z4032 u60 60)⟩,⟨(R u82 Z998 82),Z1955,Z3319,(R Z4156 u60 60)⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3649,(R u32 Z1184 32)⟩⟩,⟨⟨Z528,Z1479,Z2513,(R Z3923 u76 76)⟩,⟨Z782,(R u34 Z1801 34),Z2921,Z4059⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),Z3446,Z1043⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3765,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1251,Z2252,Z3789⟩,⟨(R u67 Z558 67),(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),(R (R Z3931 u48 48) u76 76)⟩,⟨(R u32 Z791 32),(R u98 Z1826 98),Z2946,Z4093⟩,⟨Z1053,(R u56 Z2017 56),Z3465,Z1053⟩⟩,⟨⟨Z300,(R u18 Z1306 18),Z2320,Z3839⟩,⟨Z643,Z1534,(R Z2644 u123 123),Z3960⟩,⟨(R u82 Z909 82),Z1874,Z3016,Z4119⟩,⟨(R u82 Z1108 82),Z2067,Z3542,(R u82 Z1108 82)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1366 u31 31) u59 59),Z2362,Z3882⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3983⟩,⟨(R u67 Z953 67),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),Z4141⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3614,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1424,(R u128 Z2475 128),(R Z3909 u48 48)⟩,⟨Z752,Z1777,Z2789,(R Z4041 u48 48)⟩,⟨(R u82 Z1010 82),Z1973,Z3327,(R Z4167 u60 60)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2188,Z3706,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1262,(R Z2275 u76 76),Z3801⟩,⟨Z618,(R u32 Z1502 32),(R u98 (R u82 Z2577 82) 98),(R (R Z3938 u60 60) u76 76)⟩,⟨Z812,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z4104⟩,⟨(R (R Z1072 u69 69) u81 81),Z2041,Z3493,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R Z2327 u125 125),Z3848⟩,⟨Z660,(R Z1552 u96 96),(R u56 Z2653 56),Z3967⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1892,Z3113,Z4126⟩,⟨(R u82 Z1115 82),Z2080,Z3560,(R u82 Z1115 82)⟩⟩,⟨⟨Z379,(R Z1388 u95 95),Z2370,Z3886⟩,⟨Z722,(R u98 Z1735 98),Z2745,Z4005⟩,⟨(R u67 Z963 67),(R u98 Z1938 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4147⟩,⟨Z1167,(R u34 Z2134 34),Z3619,Z1167⟩⟩,⟨⟨Z512,Z1453,(R u128 Z2480 128),Z3913⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1781 67),(R u56 Z2878 56),(R Z4048 u60 60)⟩,⟨Z1023,(R Z1983 u55 55),Z3335,Z1023⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2196 u59 59),Z3733,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1282 u73 73) u81 81),(R Z2297 u61 61),Z3823⟩,⟨Z630,Z1510,Z2594,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2971,Z4108⟩,⟨(R u18 Z1077 18),Z2052,Z3505,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z322 u3 3),Z1337,Z2337,Z3866⟩,⟨Z671,(R u32 Z1623 32),Z2682,(R Z3972 u48 48)⟩,⟨Z935,(R (R Z1904 u69 69) u97 97),Z3117,Z4132⟩,⟨Z1129,Z2093,Z3577,Z1129⟩⟩,⟨⟨Z399,(R (R Z1392 u95 95) u123 123),Z2380,Z3898⟩,⟨Z729,(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z4015⟩,⟨(R u18 Z984 18),(R u98 Z1948 98),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4151⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3641,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z522,(R (R Z1471 u31 31) u61 61),Z2499,(R Z3918 u76 76)⟩,⟨Z778,(R u67 Z1791 67),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4055⟩,⟨Z1037,(R (R Z2005 u111 111) u119 119),Z3384,Z1037⟩,⟨(R (R Z1232 u96 96) u120 120),Z2211,Z3749,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R Z2302 u61 61),Z3832⟩,⟨Z634,(R u32 Z1515 32),(R (R Z2620 u55 55) u59 59),Z3953⟩,⟨(R u18 Z890 18),Z1866,Z2994,Z4113⟩,⟨(R u18 Z1089 18),(R Z2062 u120 120),Z3536,(R u18 Z1089 18)⟩⟩,⟨⟨Z334,Z1349,Z2357,Z3875⟩,⟨Z704,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2699 u120 120),Z3976⟩,⟨(R u67 Z949 67),(R u34 Z1911 34),Z3195,(R Z4136 u48 48)⟩,⟨Z1141,(R (R Z2114 u73 73) u97 97),Z3593,Z1141⟩⟩,⟨⟨Z403,(R u32 Z1399 32),(R u63 Z2399 63),Z3904⟩,⟨(R Z748 u31 31),Z1751,Z2762,Z4034⟩,⟨(R u82 Z1000 82),Z1958,Z3321,Z4157⟩,⟨(R u56 Z1186 56),(R u98 Z2161 98),Z3665,(R u56 Z1186 56)⟩⟩,⟨⟨Z531,Z1490,Z2525,(R Z3924 u76 76)⟩,⟨(R u32 Z783 32),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨Z1044,(R (R Z2010 u111 111) u119 119),Z3460,Z1044⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3773,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
