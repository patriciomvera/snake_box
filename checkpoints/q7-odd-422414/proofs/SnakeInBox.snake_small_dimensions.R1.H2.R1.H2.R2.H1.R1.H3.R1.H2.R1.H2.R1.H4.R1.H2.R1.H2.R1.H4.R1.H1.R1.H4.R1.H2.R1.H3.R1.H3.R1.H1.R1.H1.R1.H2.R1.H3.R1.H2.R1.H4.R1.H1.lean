import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113261375242286) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 5973286983) (lf 139104396091597)) (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 114363102478534) (lf 16712114409)) (node (lf 819742003734659206) (lf 8929061901273753084066) (lf 5570617367) (lf 3350935)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 50033081294923) (lf 62129386946608)) (node (lf 1812127763) (lf 96768768688294) (lf 101553901283135817486237712) (lf 139104664527069)) (node (lf 50029859676187) (lf 12416622741) (lf 51133398278219) (lf 3342685)) (node (lf 2214846493) (lf 4094009373) (lf 6980124742) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 1876035) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 129207314768011) (lf 63779392733234)) (node (lf 7748434236364146507923) (lf 97318524526737) (lf 6107586579) (lf 3293443)) (node (lf 102814874558611) (lf 100617327796375) (lf 1810525) (lf 3277173)) (node (lf 88521357631641) (lf 4094042145) (lf 59930564976683) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 128657491050586) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 14832771277) (lf 13724936101521842143284)) (node (lf 3691175955) (lf 63225475784723) (lf 5973385237) (lf 3260709)) (node (lf 8043618171440365453450) (lf 136901614182553) (lf 139103053766813) (lf 119856431841296)) (node (lf 1859747) (lf 1745101) (lf 68727060930667) (lf 1876003)))) (node (node (node (node (lf 1204363) (lf 128654538260526) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 7047159881) (lf 9298240007368016167084)) (node (node (lf 44532435656719) (lf 16644964464) (lf 44532435656719) (lf 44532435656719)) (lf 1433647) (lf 13893189830) (lf 16712016057)) (node (lf 119307817394327) (lf 3825639475) (lf 5503500310) (lf 3260741)) (node (lf 17044242358287) (lf 846779546229620890) (lf 827491) (lf 133051108442136))) (node (node (node (lf 891803995751907463) (lf 12482797626) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416589993) (lf 50033081278475) (lf 132506789224625)) (node (lf 5570256915) (lf 1450033) (lf 114912858284177) (lf 139104597410012)) (node (lf 32437673615371) (lf 16443154581) (lf 50583642456138) (lf 3342691)) (node (lf 2214846481) (lf 103916399665309) (lf 1908841) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 2031683) (lf 5033517067) (lf 5033517067)) (lf 90068884532266470469812234) (lf 1679437) (lf 16443662547)) (node (lf 99516339658901) (lf 132503030849681) (lf 133605361361107) (lf 3162383)) (node (lf 120409073885339) (lf 828762948696850582) (lf 6241869853) (lf 3187075)) (node (lf 88521290514584) (lf 4026925088) (lf 59380809154602) (lf 16644292638))) (node (node (node (lf 17043571204107) (lf 138553095848026) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 14832738445) (lf 134706483601589)) (node (lf 3691175943) (lf 63225878437907) (lf 16443416787) (lf 3244331)) (node (lf 3394471143134332141580) (lf 33539064487979) (lf 995415378645057692) (lf 131951059927056)) (node (lf 1482915) (lf 1630279) (lf 68726792478765) (lf 15704809578)))) (node (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (lf 783718705347707014) (lf 13490512009) (lf 1974385)) (node (node (lf 114910844690577) (lf 16913465468) (lf 114910844690577) (lf 114910844690577)) (lf 25841409253391) (lf 7583965263) (lf 68727329366109)) (node (lf 7969822190145161576596) (lf 3825639445) (lf 729113) (lf 3244363)) (node (lf 17044175241230) (lf 4094124077) (lf 1876195) (lf 10469269532))) (node (node (node (lf 110511187370119) (lf 15369453626) (lf 110511187370119) (lf 110511187370119)) (lf 15637749897) (lf 99740291179273090748661770) (lf 132506722107568)) (node (lf 12013707411) (lf 7583703087) (lf 941365585509941392) (lf 1139544861982818492)) (node (lf 50031738707979) (lf 31339772796951) (lf 121510733439179) (lf 3309929)) (node (lf 2214830105) (lf 139100906021021) (lf 136905372803273) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 6241787981) (lf 16309313715)) (node (lf 1237015) (lf 1080961229026328744) (lf 133055135768722) (lf 3162391)) (node (lf 120407194820747) (lf 3825655833) (lf 8389369933) (lf 86871082516496)) (node (lf 1335331) (lf 680003) (lf 129207851638955) (lf 12214255651))) (node (node (node (lf 43432789811215) (lf 16108003440) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 44535523139599) (lf 139104664330421)) (node (lf 87421443301511) (lf 102816619602099) (lf 14564368533) (lf 3277107)) (node (lf 121508719730843) (lf 32989308665898) (lf 6241787937) (lf 85772107743256)) (node (lf 1482925) (lf 647239) (lf 110016382146554406048989228) (lf 16241680498)))) (node (node (node (node (lf 2617434119) (lf 119858981978166) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 15638143177) (lf 62129454063665)) (node (lf 936845490254913676) (lf 25841342136334) (lf 5436448785) (lf 68727262249052)) (node (lf 1269787) (lf 12685058227) (lf 136903761928345) (lf 3244369)) (node (lf 10738720922) (lf 68723570860077) (lf 7047241799) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 16644522042) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 129207314784459) (lf 64329148555315)) (node (lf 14161207443) (lf 3288670225) (lf 7718215763) (lf 3195139)) (node (lf 87421711769747) (lf 30790016974870) (lf 120960977617050) (lf 3309933)) (node (lf 2214797329) (lf 1135011022429913260) (lf 1117024664621449384) (lf 10603749406))) (node (node (node (lf 9887797121270329483274) (lf 16644685902) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361715851) (lf 14027432139) (lf 2007157)) (node (lf 2080579607) (lf 1466419) (lf 6241820755) (lf 3293467)) (node (lf 6862900449933387776138) (lf 101717107974297) (lf 139103053766869) (lf 100065222246416)) (node (lf 811043) (lf 11953940565911115726914) (lf 129758144315562) (lf 13825064995))) (node (node (node (lf 43433863536651) (lf 2031845) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 43985767317518) (lf 2040051)) (node (lf 100615985488007) (lf 102816619585683) (lf 9003002018649834406036) (lf 3277113)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 6174670880) (lf 95667712540696)) (node (lf 1368103) (lf 113812943986823) (lf 132507057873101) (lf 16912769148))))) (node (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (lf 3691372583) (lf 7047028807) (lf 139104396091565)) (node (node (lf 81605370651179753903570950) (lf 16644915306) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 114363102478534) (lf 16712114393)) (node (lf 1253401) (lf 8929043885775664726162) (lf 5906251846) (lf 3178821)) (node (lf 1302559) (lf 103366643826858) (lf 128658163130530) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 133053121708086) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 58829174317131) (lf 132507057856721)) (node (lf 3422740499) (lf 11812593834) (lf 132505178595533) (lf 139104664527037)) (node (lf 50031738724379) (lf 16443187381) (lf 51133398278171) (lf 3318163)) (node (lf 2214846493) (lf 8389107757) (lf 6980124710) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 15704342595) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 981897982156300426) (lf 63779392602162)) (node (lf 46732801187861) (lf 132503030849709) (lf 7718199315) (lf 3326211)) (node (lf 120407060603027) (lf 12282388647) (lf 6241869909) (lf 3309941)) (node (lf 88521357631633) (lf 3825606689) (lf 58830516477995) (lf 128653464518686))) (node (node (node (lf 774704907479523466) (lf 131956025983066) (lf 774704907479523466) (lf 774704907479523466)) (lf 1417261) (lf 15906513101) (lf 139104933028083)) (node (lf 30238650327047) (lf 32439284424723) (lf 7852499029) (lf 3309861)) (node (lf 1286173) (lf 833265998702641304) (lf 139103053717661) (lf 9664503824)) (node (lf 10773348927599370633250) (lf 1876173) (lf 62129722712141) (lf 1335397)))) (node (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 14027399367) (lf 8855504637150434525356)) (node (node (lf 44533509398543) (lf 138554572243056) (lf 44533509398543) (lf 44533509398543)) (lf 26941189349415) (lf 1712209) (lf 136905641238745)) (node (lf 119307280490633) (lf 4094074931) (lf 1777753) (lf 3293509)) (node (lf 17594266632214) (lf 102816283967642) (lf 860261) (lf 16644243480))) (node (node (node (lf 84122371432583) (lf 113262180548666) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 58829174300683) (lf 132506990739664)) (node (lf 5570453523) (lf 3288719405) (lf 132505178595473) (lf 139104597409980)) (node (lf 50029859659787) (lf 9002857885867424759956) (lf 50583642456090) (lf 3178857)) (node (lf 2214846481) (lf 139100906021045) (lf 7584161865) (lf 16644276252))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 5436448843) (lf 16443662515)) (node (lf 117108525703317) (lf 132503030833297) (lf 120410819158163) (lf 3211535)) (node (lf 102815008776339) (lf 1515577) (lf 68725718605853) (lf 3219847)) (node (lf 88521290514576) (lf 3758489632) (lf 58830449360938) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 15704342629) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 15906480269) (lf 139104933028053)) (node (lf 84022336846697872777953286) (lf 92484965266054652776169490) (lf 14295916693) (lf 3309867)) (node (lf 3394471143134332092428) (lf 33539064487963) (lf 1135028616360984732) (lf 133050571571216)) (node (lf 1417385) (lf 5302198343) (lf 68727060930637) (lf 16107044899)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 819747502366670982) (lf 14564335817) (lf 62129722695761)) (node (lf 792721505079361672) (lf 26391433527334) (lf 5436465169) (lf 68727329366077)) (node (lf 7969822186296669536392) (lf 7852204085) (lf 5973385241) (lf 3342667)) (node (lf 87971601793174) (lf 4094124061) (lf 1908965) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 128655343566906) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (lf 14161191059) (lf 62125695688721) (lf 1080978823225868432) (lf 1139544861982818492)) (node (lf 85231410240267290920763402) (lf 31339772698647) (lf 121510733373595) (lf 3342697)) (node (lf 2214830097) (lf 139100905971869) (lf 136905372803241) (lf 95668115193886))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 7315529805) (lf 16309182643)) (node (lf 17044108140563) (lf 1080961229026328720) (lf 133055538421906) (lf 3162395)) (node (lf 120409073901723) (lf 3825639449) (lf 6241755165) (lf 9663963152)) (node (lf 319523) (lf 811075) (lf 129758144512202) (lf 12215148598))) (node (node (node (lf 43433863553039) (lf 16241279077) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 44535523106831) (lf 9298276040563618513076)) (node (lf 100615985504407) (lf 100617462112403) (lf 16443482325) (lf 3309875)) (node (lf 121508719763613) (lf 32989308665882) (lf 5973352481) (lf 86871619387416)) (node (lf 1876141) (lf 5302181895) (lf 110016824868412175078228012) (lf 2031651)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 14564270217) (lf 62129655578704)) (node (lf 936845490254913672) (lf 97318524510375) (lf 7583965257) (lf 68727262249020)) (node (lf 17044376608787) (lf 12148170901) (lf 136354006204616) (lf 3277139)) (node (lf 10738720918) (lf 68723570860061) (lf 7047241767) (lf 10469531676))) (node (node (node (lf 900812294652559497) (lf 138550948364346) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831877675) (lf 129207314800843) (lf 64329148424243)) (node (lf 12013756563) (lf 7583703081) (lf 63228026200147) (lf 3227907)) (node (lf 87421711769739) (lf 30790016876566) (lf 120960977551514) (lf 3342701)) (node (lf 2214797329) (lf 1135011022027194524) (lf 1080992018976014504) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 138552290541646) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 14832738507) (lf 68727329415253)) (node (lf 3691192343) (lf 32439284441139) (lf 7852433491) (lf 3178789)) (node (lf 8043492070650799079562) (lf 101717107875993) (lf 121510733455517) (lf 102264245534736)) (node (lf 1368227) (lf 1679561) (lf 1062978719843958954) (lf 13825761358))) (node (node (node (lf 25840603750407) (lf 16912449637) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 43985767284750) (lf 2039991)) (node (lf 819742003801809042) (lf 133603213631667) (lf 5973368903) (lf 3309881)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 5906235424) (lf 100065759117336)) (node (lf 30239724216359) (lf 13423403142) (lf 132507057873069) (lf 100067235512366))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 3154436103) (lf 5973352521) (lf 132507057627309)) (node (node (lf 81605370723237347941498886) (lf 138554169589866) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218125) (lf 13960339658) (lf 16712114361)) (node (lf 48932092846103) (lf 8929061900174174208146) (lf 5906251798) (lf 3195205)) (node (lf 18144022454287) (lf 103366643826842) (lf 133056209641634) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 16644489270) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 58829979623499) (lf 132507057856689)) (node (lf 5570224147) (lf 11812593830) (lf 114912858316945) (lf 139104664395965)) (node (lf 32437673615379) (lf 12685058197) (lf 51133398212635) (lf 3162467)) (node (lf 2214846489) (lf 8389107741) (lf 6979895334) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 90067113590792198824411146) (lf 1053955576194228362) (lf 63228495937586)) (node (lf 10182981059645284720658) (lf 97318524493969) (lf 63228026183699) (lf 3350935)) (node (lf 102814874558603) (lf 12282388631) (lf 6241869901) (lf 3342709)) (node (lf 88521357598865) (lf 4026990640) (lf 59380809351242) (lf 131951999451166))) (node (node (node (lf 918828891648401546) (lf 133055537627226) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 14027432077) (lf 139104664576213)) (node (lf 2080563207) (lf 63225878470707) (lf 14564368595) (lf 3326245)) (node (lf 51131384569883) (lf 1116994424494424216) (lf 139103053652125) (lf 15369109520)) (node (lf 1384611) (lf 1876181) (lf 62129722712109) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 133052584837166) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 14564270279) (lf 9298226494919463764140)) (node (node (lf 97316510998665) (lf 16644980850) (lf 97316510998665) (lf 97316510998665)) (lf 26941189349391) (lf 5436465229) (lf 1121530463204868280)) (node (lf 6789122479188201341064) (lf 7852171315) (lf 729173) (lf 3342661)) (node (lf 17594266632206) (lf 1548349) (lf 893029) (lf 138548666662936))) (node (node (node (lf 92918464454791) (lf 119859250413626) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 58829979607051) (lf 132506990739632)) (node (lf 10134659219) (lf 3288719401) (lf 132505178579089) (lf 139104597278908)) (node (lf 50031738740763) (lf 1499191) (lf 50583642390554) (lf 3211625)) (node (lf 270367) (lf 103916399599773) (lf 7584161833) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 6241755211) (lf 134706483716275)) (node (lf 117110136316053) (lf 132503030800529) (lf 133605361344659) (lf 3244303)) (node (lf 120407194820755) (lf 3825655861) (lf 8389369941) (lf 83572547584016)) (node (lf 88521290481808) (lf 581699) (lf 130307900334283) (lf 11677319203))) (node (node (node (lf 43431850270727) (lf 15705350250) (lf 43431850270727) (lf 43431850270727)) (lf 3288702989) (lf 1695823) (lf 139104933028021)) (node (lf 87421443301523) (lf 92487031301390908245950482) (lf 14832836821) (lf 3211569)) (node (lf 103914654638235) (lf 33539064422427) (lf 6241853521) (lf 16644177936)) (node (lf 1482921) (lf 5302198343) (lf 68727060930605) (lf 16107462768)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 15638077641) (lf 62129722695729)) (node (lf 936836693155217544) (lf 26391433527310) (lf 62127843434513) (lf 68727329235005)) (node (lf 7969822190145161576584) (lf 7852236853) (lf 5973286937) (lf 3178833)) (node (lf 87971601793174) (lf 8389107771) (lf 1941733) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 120410416455883) (lf 1990771)) (node (lf 10403111059) (lf 3288702993) (lf 1728595) (lf 3162371)) (node (lf 85232590831888008332066826) (lf 30239992635415) (lf 120410684874907) (lf 3178861)) (node (lf 2214830097) (lf 139100905906333) (lf 136904835670185) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 5436448781) (lf 133605898215603)) (node (lf 17044108140551) (lf 1080961229026295952) (lf 1744981) (lf 3244315)) (node (lf 120409073868947) (lf 3825541145) (lf 8389369885) (lf 10939924496)) (node (lf 352291) (lf 630857) (lf 129758144512170) (lf 12482723875))) (node (node (node (lf 25840603750411) (lf 16242221170) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 43435743043599) (lf 9150688575524852891828)) (node (lf 100615582834823) (lf 102816485367955) (lf 14832803989) (lf 3326259)) (node (lf 121506572181645) (lf 32989308600346) (lf 6174736464) (lf 10200834072)) (node (lf 1876149) (lf 5302181895) (lf 110016824881924623227781164) (lf 2031779)))) (node (node (node (node (lf 10134560903) (lf 15369420854) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 8560262142083443769480) (lf 62129655578672)) (node (lf 7674638256168252833928) (lf 96768768688294) (lf 5436416017) (lf 68727262117948)) (node (lf 17044376608779) (lf 16443154611) (lf 119311240331416) (lf 3342675)) (node (lf 10671571094) (lf 4094074909) (lf 7047012391) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 120410416439435) (lf 63228563054643)) (node (lf 14161240211) (lf 7583703057) (lf 63227623530515) (lf 3260675)) (node (lf 102815008792731) (lf 30239925518358) (lf 990912328639266970) (lf 3285391)) (node (lf 270361) (lf 4094107697) (lf 1117020815994978472) (lf 119857371365406))) (node (node (node (lf 95117487743115) (lf 14630559834) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 15906480331) (lf 68727329415221)) (node (lf 30238650327059) (lf 63225610018867) (lf 6241853525) (lf 3195173)) (node (lf 8043618172539944263826) (lf 136901614297241) (lf 139103053766861) (lf 9664225296)) (node (lf 1400995) (lf 1745097) (lf 129207784521898) (lf 14630469667))) (node (node (node (lf 43432789794823) (lf 16913309820) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 43435675926542) (lf 1990839)) (node (lf 819738705199775878) (lf 133602945163411) (lf 5973368855) (lf 3277117)) (node (lf 8117414157133615939724) (lf 103916399583387) (lf 1859683) (lf 102264782405656)) (node (lf 3154452519) (lf 1646665) (lf 139104127639757) (lf 102266258800686))))) (node (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 3691307015) (lf 7047094345) (lf 9298240007368016167116)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 13960339654) (lf 16712016089)) (node (lf 101715631349911) (lf 1482805) (lf 5906153494) (lf 3227973)) (node (lf 18144022421519) (lf 103366643761306) (lf 1876069) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 58829979639883) (lf 132507057660081)) (node (lf 3422773267) (lf 11745444006) (lf 132505178595529) (lf 139104127525053)) (node (lf 50029859659795) (lf 16443220149) (lf 50033349713947) (lf 3309923)) (node (lf 2214846489) (lf 95509714816837451367415836) (lf 6577242150) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 90068884478223274941366282) (lf 1053962173263995018) (lf 16443662563)) (node (lf 86321931657363) (lf 132503030849705) (lf 102158438020455122562727954) (lf 3178765)) (node (lf 120407060603019) (lf 12282290327) (lf 8389369947) (lf 3252619)) (node (lf 88521223381137) (lf 4026990624) (lf 59380809351210) (lf 133051511095326))) (node (node (node (lf 918828892453707914) (lf 16644784218) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 15906611405) (lf 139104664576181)) (node (lf 3691241495) (lf 63225610002451) (lf 14832804051) (lf 3162411)) (node (lf 3394471143134332141588) (lf 1531963) (lf 1135028616763703500) (lf 128652524994576)) (node (lf 1417379) (lf 125358554317000) (lf 68726792478797) (lf 15704342563)))) (node (node (node (node (lf 89070240874630) (lf 16644423726) (lf 89070240874630) (lf 89070240874630)) (lf 100617059360903) (lf 15638012103) (lf 9298240007367613317292)) (node (node (lf 114910844559501) (lf 138554706460786) (lf 114910844559501) (lf 114910844559501)) (lf 26941189316623) (lf 5436465225) (lf 2072701)) (node (lf 7969714099905612644488) (lf 4094107701) (lf 729161) (lf 3162443)) (node (lf 17594266599438) (lf 4094124085) (lf 958565) (lf 86871887822876))) (node (node (node (lf 92919001325703) (lf 12483076154) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 99739700883462732043010058) (lf 132506990543024)) (node (lf 10403094675) (lf 3288719377) (lf 132505178546321) (lf 139104060407996)) (node (lf 50031738707987) (lf 31339772796967) (lf 50033282596890) (lf 3260777)) (node (lf 2214830105) (lf 139100906021037) (lf 13282160193960214593576) (lf 10603487262))) (node (node (node (lf 13624254603) (lf 13825253454) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 7315497035) (lf 134706483585203)) (node (lf 954862087519248530) (lf 797232803100295312) (lf 119860996235410) (lf 3277077)) (node (lf 102815008776331) (lf 3825655849) (lf 6241820701) (lf 85771570872336)) (node (lf 88521156264080) (lf 614467) (lf 130307900137643) (lf 11678277678))) (node (node (node (lf 25840603766799) (lf 16107044965) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 44535523139655) (lf 136905641074869)) (node (lf 100615582834835) (lf 92487031319405306755432466) (lf 16443449557) (lf 3162419)) (node (lf 121506840682651) (lf 32439015923739) (lf 6241853473) (lf 138548129792016)) (node (lf 1876137) (lf 598087) (lf 62129722466349) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 14027399305) (lf 62129722499121)) (node (lf 936845489248239752) (lf 26391433494542) (lf 7583965261) (lf 68726792364093)) (node (lf 7969822190145161560200) (lf 12416622771) (lf 136903762026649) (lf 3211601)) (node (lf 87971601793174) (lf 68723570860085) (lf 2007269) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 133053390143546) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 129206509478091) (lf 64329148555347)) (node (lf 12013723795) (lf 7583703085) (lf 6107603027) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 30790016974886) (lf 120960977617098) (lf 3244397)) (node (lf 270365) (lf 851282596235411612) (lf 1117024664621449416) (lf 102265185058846))) (node (node (node (lf 909820593553113227) (lf 133054732320846) (lf 909820593553113227) (lf 909820593553113227)) (lf 129205167055019) (lf 7315628109) (lf 1099011914909499570)) (node (lf 30238650343447) (lf 1080961228892078224) (lf 5973385299) (lf 3277083)) (node (lf 120409073868939) (lf 11511025036863824265240) (lf 105181121517887267174711324) (lf 95667175669776)) (node (lf 417827) (lf 696397) (lf 1062978719843958954) (lf 12483584058))) (node (node (node (lf 43432789794827) (lf 2031717) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 43985767317574) (lf 9298276040562678857908)) (node (lf 100615985488019) (lf 133603213615283) (lf 16443416725) (lf 3211577)) (node (lf 6936696433977169445004) (lf 32438948806682) (lf 6174736416) (lf 10939990040)) (node (lf 1026919682631073954) (lf 581639) (lf 139104396091627) (lf 16912449571)))) (node (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 1663051) (lf 62129655382064)) (node (lf 1204243) (lf 96768768688294) (lf 7583965201) (lf 68726725247036)) (node (lf 32437673631771) (lf 12685090997) (lf 1794139) (lf 3244381)) (node (lf 1318945) (lf 8389107765) (lf 6644359207) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 14630469699) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 129206509461643) (lf 63779392733266)) (node (lf 14161436819) (lf 91882494582086001678942224) (lf 7718264915) (lf 3285391)) (node (lf 120407194837147) (lf 12416639155) (lf 120410617757850) (lf 3178869)) (node (lf 270353) (lf 4094107681) (lf 1925227) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 15369715802) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 13758980237) (lf 13724904574675183108148)) (node (lf 2080563219) (lf 63225878454323) (lf 7852466261) (lf 3227941)) (node (lf 8043618172539944263818) (lf 136901614280857) (lf 121510733389981) (lf 113259361976336)) (node (lf 1466531) (lf 1876169) (lf 1941613) (lf 14631067738))) (node (node (node (lf 43433863536647) (lf 131957099724906) (lf 43433863536647) (lf 43433863536647)) (lf 15906250925) (lf 114912858300615) (lf 16644980918)) (node (lf 819742003801809030) (lf 133603213598867) (lf 5973270551) (lf 3309885)) (node (lf 8117414155484147122316) (lf 102816351084699) (lf 7718396003) (lf 113259898847256)) (node (lf 3691323431) (lf 5436416071) (lf 139104127639725) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5a449c58d0be5 0x11da44ac2bd0562 0xf4c2d048978922 0x7642d14899879a) (w 0x104c1f3489b83a6 0x227e2458484913b 0x2286244840b0909 0x62a451c3e90b41)) (q (w 0x20e40d688a5825a 0x1212453c8670f92 0x6b42bd48a9894a 0x1c2c39186e29157) (w 0x22be1ec88ad83c6 0xf9a458c43b0a6d 0xa2459c4a50952 0x1d1c39b4417882e))) (q (q (w 0x17ce1ec85f30e0e 0xa4a45ac257054d 0xac41e548b78406 0x218c2a487a69173) (w 0x22f607388a49177 0x121a45fc3930f4d 0x2d40cc48c187d2 0x95c3db48c38336)) (q (w 0x3c40cd48c58f66 0x2326096818c918f 0x8fc14a48cb835a 0x77c17f800e919b) (w 0x1bbe3a486ee919f 0x23460f182ed0db6 0xf1a469c3950789 0x17dc31548d5872a)))) (q (q (q (w 0x1e7421d87a491af 0x17dc2e948d98f3e 0x23761d8838491b7 0x3a46fc35b0219) (w 0x1fe400747df8fbe 0x1f5e3eb800e91c3 0x14ea471c1390276 0x572472c55d086a)) (q (w 0x3a0aec15f0012 0x17120afc3e70fca 0x1aa23f2c5890b1a 0x3a473c5950b2e) (w 0x15741f347d38fa6 0x1bdc3a586dc91d3 0x1afc37848eb83c6 0xf6235fc6e105de))) (q (q (w 0x165c35548ed8e06 0x1fe40fb48ef8b2a 0x1b1437247f990fa 0xc4445646c583c6) (w 0x10f429d431187b2 0x22b605c85388dcb 0x52c478c0ed032d 0x23d60a9819c91e7)) (q (w 0x54c0a7814b0fbd 0x23e60a6800e91ef 0x1eb247dc3fb090d 0xf2247ec3950726) (w 0xe4c41b48ff874a 0xe9440849018f52 0xe9444249038f2a 0x23ac1ab49058f4a))))) (q (q (q (q (w 0x1f3c00748eb90ee 0x1f6e3ed800e8f9f 0x1f1c483c57f0f85 0x242e12a82a29213) (w 0x16f2108c1db0421 0x2436317862d082a 0x243e20984190c61 0x122420984590965)) (q (w 0xa0c2ec4911890e 0x118c307491384ea 0xf8425949158b2a 0x8fc1ba491787ba) (w 0x246e15783ca9233 0x121c2448459088d 0x1360268092923b 0x183248fc5df0c59))) (q (q (w 0x8bc318862d08c6 0x7040cb492183de 0x14fc22d84449247 0x8a416749258a72) (w 0x24a60df8760924f 0x1d42495c2031031 0x1654306492d837e 0xc5c18f83848c1b)) (q (w 0xe2c13a825e925f 0x1d2435a4931870a 0x78c00086db1267 0x24de11c8241126b) (w 0xe249cc23f0531 0xb641a440398836 0x1adc35a80009277 0x1ade20583fa8d6b)))) (q (q (q (w 0x67249ec025090d 0x1212456c14d115a 0x98235bc4890d6e 0x24fe15382a504e6) (w 0xa9a2b5c4e70ad5 0x24fc4a0c1db03ba 0x250e1a8878a927f 0x251641c823f101d)) (q (w 0x1f124a3c1530a71 0xf9a4a4c5c50bc2 0x80c2d3494b894e 0x7842c88584929b) (w 0x14402985dc929f 0x254e11a837492a3 0x12c24aac43b0911 0x255e316862f082a))) (q (q (w 0x1aa24acc5f70ba9 0x9c152495b8cb2 0x257e12b82a292bb 0x258632c838d0d59) (w 0x19124b1c5f70d51 0x19e42c2496585ca 0x161633e858492cf 0x14dc474c55911d1)) (q (w 0x18fc2ef895a92d3 0x25ae0aa853892b7 0x1aa24b6c43d0a7d 0xa8a4b7c6af064e) (w 0xa8a4b8c27904fe 0x25d613a897384f6 0xa8a4bbc9710d5e 0x8c10949798446)))))) (q (q (q (q (q (w 0x25ee15182a70446 0x25f649f8051054d 0x1f3a4bfc2e506e5 0x17224c0c00f1282) (w 0x13a42684983847e 0x261e2538486930b 0x172a4c4c6270c15 0x177c357498b8afe)) (q (w 0x263e0a9838a931b 0x18aa4c8c5df0b89 0xaa431849938bbe 0x265e27986ae932b) (w 0xa524ccc5a90b41 0x1d24387499b855e 0xf6421787030e1f 0x23e647c8866933b))) (q (q (w 0x24c24cfc43b0a7d 0x1da2498c38b03ba 0xac44d0c80b055e 0x22544d049a38512) (w 0x26962f0869e9343 0x6724d3c0230339 0x178430f49a98a6a 0x26b602881989357)) (q (w 0xb5a4d7c4ed07cd 0x8b42de49b183e2 0xf9a4d9c62b0c5e 0x7ac16949b5881a) (w 0x256c2e242d385aa 0x1dde3bb800e85ab 0xf6400089330e05 0xb6c17189348e07)))) (q (q (q (w 0x1a9419386769267 0x7960f2800e8cef 0x1aba4dbc2fb0715 0x13bc35449b9871a) (w 0x1a9419383ba9377 0x160e2c885828d4b 0x14ea4dec49f0af5 0x12024dfc55d0872)) (q (w 0x1bc3ac49c18876 0x78a4e2c7fb1387 0x116c29c46bf8d7e 0x3640c549c78a7e) (w 0x272e2a385289393 0x273621084290e05 0x11124e7c2830d51 0x274629c853700a6))) (q (q (w 0x19d24e9c3a5078d 0xe124eac31d0c9e 0x124423c49d782a6 0x276e2f085c493b3) (w 0x277626084b70e05 0x277e21381210a59 0x278618e83270705 0x62a4f1c0710319)) (q (w 0xb7445749e5823e 0x151c29649e78972 0x25e64bc82a693d3 0x1c4a4f5c0530909) (w 0x421886c30e02 0x27be2fe85d293db 0x7140cd49f1886e 0x16ac24d861a93e7))))) (q (q (q (q (w 0x27de09f819893eb 0x1d5a0c9c1c50325 0xe341c349f9837e 0x27f6038818e93f7) (w 0x15ea4ffc4910c35 0x15042bb4a01891e 0x28162aa85769407 0x152440883b10f29)) (q (w 0x3440884a078a8e 0x282e2a385769413 0xf62506c1ad0f65 0x36c283470d8e1a) (w 0x28460cf8196941f 0x203a509c0e70a0d 0x67c0cc4a158cf2 0x1a7a50cc7b3142f))) (q (q (w 0x66c3d94a1b8736 0x287e0de8576943b 0x2002510c39b06e5 0x124430f4a23890a) (w 0x289e1ca869e944b 0x62a514c3f10a05 0x1c1c1ec4a2b81ce 0x28b609683768e0f)) (q (w 0x1212517c1ad0af1 0x4b42964a31886e 0x1c2e38583d89467 0x16ba51ac26f0be5) (w 0x28de2d085a70436 0xce251cc1570a7d 0x15643544a3b81ce 0x174c02a8442947b)))) (q (q (q (w 0x151c2bc4a3f8baa 0x290e2a085789483 0x11da522c5a90c59 0xfc444b4a4787e2) (w 0x292e1a883ca9493 0xc122c1c1e10b05 0x165c33a430583be 0xc0e0ef83028ceb)) (q (w 0x98212ec1dd04b9 0x77412f426183ba 0x84e0ed821284bf 0xc02339c5970ce5) (w 0x1654305430183be 0x16e62c985b88c17 0x16ea2dbc5930b6d 0x165430745bb8b26))) (q (q (w 0x181e2ca86068c1f 0x16f2304c5950c11 0x7844b345bd8b26 0x16160f0858492cf) (w 0x19da4eac59713a9 0x754123467789e6 0x10ce1e78432848f 0x10ba218c3cf0861)) (q (w 0x754124442f879e 0x16be2c585ae8493 0x197a330c58f0cc1 0x75c177465f8b1e) (w 0xbb60eb82ec85df 0x17d2175c1d705d5 0x16342f845f58b1a 0x131e1e884c68be3))))))) (q (q (q (q (q (q (w 0x1602122c1d50489 0x16544c4458183b2 0x105e1fc84169313 0x23e24a0c94112f5) (w 0x75c46848f98fea 0x23ae3f988ea91a3 0x24da4bdc3cf13d9 0xf3c4e6493783aa)) (q (w 0x27761e889dc939b 0x279a4f6c511141d 0x1b0400049e787a2 0x1b0e36180008d83) (w 0x235cc6b90001 0x1af400046bb8d76 0x1af636d81e28003 0x78a36dc6dd03c5))) (q (q (w 0x1b840f146dd8dbe 0x78e37181e28dbf 0xf62370c70507b1 0x1d2439243d98e12) (w 0x1b263a486c88dc7 0x1b4a368c7490da1 0x1d2437346d38e92 0x1ae63a586b88dcf)) (q (w 0x1b8236dc74b0db5 0x1d1c35d46e18e96 0x1b763a386dc8d77 0x1cba382c7470e0d) (w 0x1cf400047078e7a 0x1b7e39e86de8003 0x1b621ecc73d07b1 0x1c8c36046d98e46)))) (q (q (q (w 0x1c26391870a8d83 0x1b0a37ac7010de9 0x76c00746c38e02 0x7a60f4800e83b7) (w 0x3a0f0c1e1001d 0x77400741d183a2 0x77e0ef800e83bb 0x3a0f3c1e7001d)) (q (w 0x1ec400747018fc6 0x1c8e3f8800e8e17 0x3a392c7ed001d 0x1fd4007472f8f26) (w 0x1d1e3f4800e8e7b 0x7da007c755001d 0x2c0fb4007800e 0x3600681f68017))) (q (q (w 0x7de2c483d30b01 0x19da2c0c4e913a9 0x118c4c446778b2e 0x1d2e0d589e28e93) (w 0x11f23aac1d713cd 0x1e4e29785090312 0x291a3d8c02703b5 0x16f431847e3884e)) (q (w 0x1fa6306827f03d6 0x48c51047ed9366 0x2c00381de8fe3 0x26261c983c68feb) (w 0xf224eac4670c5d 0x14412f49e78552 0x291e13a83ba941f 0x293600480bd1261))))) (q (q (q (q (w 0x1212527c6c10de5 0x18044d94a51886a 0x18c413f860c94a7 0x276c4054a558c56) (w 0xa0c3054a579012 0x4f41c24a598d5a 0x297606f86c294b7 0x1b1252fc18f01ca)) (q (w 0x940cd4a618746 0xe1c4f588ce94c7 0x299e15483ca94cb 0x1f3a534c6c30e39) (w 0x29ae005800d000e 0x22ba536c00502c1 0x1242174a6f8476 0x29ce25a853894e3))) (q (q (w 0x29de2828a758232 0x1b453cc3f508f5 0x29ee26289cc80db 0x18ba53ec52b0a5a) (w 0x23fc154869f0bbe 0x23ea540c90314ff 0x2a162238a838006 0x18ec2954a87890a)) (q (w 0x1a723f8c69d0fe2 0x13a43564a898c76 0x2a361c683c89517 0x183a547c3b10d59) (w 0x174c2ee8a9184f2 0x2a5606d85049527 0x1cc254bc38d078d 0x17dc51f4a998e12)))) (q (q (q (w 0x2a7606f89cc9537 0x2a7e2f887090e71 0x14ea550c43b0a75 0x23042834aa382a6) (w 0x2a9e29a8484954b 0x66a554c0f90335 0x17ac4574aab81a2 0x3440cb45eb8bda)) (q (w 0x5440a687ce8bdb 0x2abe2f0861a955b 0x19ac52cca590d51 0x2ace08c85389563) (w 0x14da55ac66b0d51 0x142423b84b5083e 0x2ae621d8a92956f 0xf2255dc1191455))) (q (q (w 0x48c3f84abd872a 0xc9c35747f18a96 0x2b061938674957f 0x1aba561c4270a51) (w 0x174a560c6a91582 0x201c5354ac588b6 0x2b1e0db857694d7 0x281e2a08a070d5d)) (q (w 0x2b26294846f0ae9 0x1f43814acb8a06 0x2b3e25f8a28959b 0xf9a565c4bf1595) (w 0x1cea568c5630aca 0x6b450e4ad38d8a 0x2b561f0851a943b 0x146c4ddc4ed1375)))))) (q (q (q (q (q (w 0x2b660de83c695af 0x17c256dc4bf0c7d 0x2b7634c869d04e2 0x62c0c6801314f9) (w 0x7143ca87b30242 0x15e42498757038e 0x29f63e68805033e 0x264a56fc7370be1)) (q (w 0x70448149938b52 0x103c205862a9207 0x18bc20a862c95c3 0x141c009847c95c7) (w 0xfc423e4ae587e6 0x17dc30089d095cf 0x1144226847695d3 0x10c00986c295d7))) (q (q (w 0x652576c47b08ee 0x61c3d98aef827e 0x2bc622e8444830f 0x61e068819f030d) (w 0xbaa579c13f0a71 0x2e43e74af58662 0x1c1438f855695ef 0x17e421c85d28e3f)) (q (w 0x11dc021843295f3 0x115c51a4afb88f6 0x171251ac61b0c42 0x1cca57ec457089a) (w 0x1ce456e4aff8d8a 0x110429d4add8e12 0x1e540788aee9603 0x67c0de81b70ef2)))) (q (q (q (w 0xebc12f4aef8f66 0x193c1c24b038716 0x5241c24b058d5a 0x2c26245862a960f) (w 0xc0a585c0770e05 0xe2c586c3870632 0x104c20c88d6961f 0x2c460a283868833)) (q (w 0x2f42684b1384b6 0x3942844b158a76 0x2c6633e87fa962f 0x49c58dc0e51399) (w 0x2c7629585090a52 0x293626880bf1499 0x14ea58fc3f10a0d 0x2405e8b21888a))) (q (q (w 0x33a591c9d109a2 0x2c9608a8117015a 0x1d12593c9b90791 0x28242844b298d8a) (w 0x29ac28b8637019a 0x16cc34d83e70b42 0x177c2fd85f90b52 0xaa41a5862f0c62)) (q (w 0xe541f883c9078e 0x1e52504c80f100e 0x15e42aa8195027e 0x2cae1f88ab701a2) (w 0x1ecc5048b2d8916 0x1e5425a8af29413 0xfc42bb85550a06 0x28243bc8511165f))))) (q (q (q (q (w 0x15b45134a098f66 0x18ac2ef8b2b165e 0x203c2d888110f66 0x20443d98a09165a) (w 0x54c0cc4a09901a 0x1ecc50487fd165b 0x1e542aa8a7e9413 0x14443bc89030382)) (q (w 0x240e40887b3165e 0x15e40e085550f29 0x122c59785110ef2 0x282440887b31206) (w 0x1e540e08b2a9207 0x15e428885550ef2 0x240c40584910af6 0x11f2481c8110f66))) (q (q (w 0x12d420f8509030e 0x2ab43ca85390a76 0xfc43d98aef036e 0x6540788af6830f) (w 0x4fc29c853b0882 0x6dc0de87950ef2 0x61c4814a09833e 0x29fe1a583c69207)) (q (w 0x28dc31b8aab0a11 0x2b743ab8731038a 0x1de424684930e12 0x1444286850f0af2) (w 0x201430883f10aee 0x18de2df87b30ffe 0x202c56ec4910af1 0x156c1f346378c6e)))) (q (q (q (w 0x27dc3ca4aef8abe 0x18dc0cf87b3036e 0x18de40688110a82 0x174c2ee84671521) (w 0x18de31b89029523 0x240e36e86e9048d 0x10e41f389e715c5 0x1abc2e9866b071a)) (q (w 0x2bde40385f712c6 0x2cae57d870f11d9 0x292428783f1089a 0x15e42bd84dd0922) (w 0x253c57b880b0922 0x16fc40187ff100a 0x200c3d98a09101e 0x202c2d888d69413))) (q (q (w 0x15e257bc48b0922 0x15843ca8af7036e 0x18dc504854111d2 0x18de401880f100e) (w 0x2cba504c6910b89 0x66257bc8030ada 0x2cc609f8b2f8386 0x2a063ca8a811021)) (q (w 0x124c3ab8af71662 0x2bde40888030916 0x12d420f8a090c7d 0x1e5409f85390a76) (w 0x2bdc4054a098aaa 0x15fc50485790922 0x204440487b31006 0x2cce2aa857895ef)))))))) (q (q (q (q (q (q (q (w 0x1cc459ac3f1146d 0x1ffc402854d0e12 0x2cde2468491091e 0x2cdc0cc81c31501) (w 0x1244405848b1022 0x11ea540c4930eae 0x2bdc4064b3787e2 0x61e40181870c6e)) (q (w 0xb5257bc6010d51 0x14e429d84b5083e 0x2ce633d87fa85ab 0x25843204b3b85ca) (w 0x54c3fe8b3b06e6 0x20342bf82d50232 0x61c401880f1012 0x28820c3c6370f66))) (q (q (w 0x4fc3fe87951676 0x2a04510c11902a6 0x2a06408880f0af2 0x286259dc1990f65) (w 0x20442bf8a811442 0x150440487b3101e 0x1a341a583ca9433 0x18c435082a91443)) (q (w 0x142c40585b10c56 0x15e42bb848b0922 0x1e540db880f0a82 0x61c50c88e90ac2) (w 0x200c40688070c6e 0x130c06f8508830f 0x28662fc85d28c6f 0x2c2a540c5b107cd)))) (q (q (q (w 0x11f425c848f091a 0x2b9431b850308ee 0x14342ba4ae587e2 0x145c1f34b0b8a9a) (w 0x2acc5154b3d8a32 0x2adc2848573096a 0x19ec3fd80e71426 0x61c401880f07e2)) (q (w 0x143403b8acc9567 0xfc431b8ae508fa 0x227255bc48d091e 0x63a44ec4ed08c2) (w 0x2adc28384710ae6 0x19ec3fd80e707e2 0x203c3e687ff100a 0x2acc2a08a2f101a))) (q (q (w 0x2c5429b4187830e 0x17fc48986ae945f 0x2ace0a185389227 0x1ab24f7c43913dd) (w 0xc0a55bc66d0756 0x2b361c183870176 0x16a42d8861b1015 0x2c5620f8a2e95cb)) (q (w 0x1dc03e86c30e25 0xfc431b847b15f6 0x1af437382448e27 0xfc42f6850895f7) (w 0x12fc53e852b0232 0x14443bc850d0a1e 0x20340c385471596 0x49c4e645ed8f66))))) (q (q (q (q (w 0x17b458e852b07e6 0x12fc3e688051396 0x151c565850d0a1e 0xfce40681871022) (w 0x1aba2f6c5a90b49 0x2c762ff8a7d876a 0x1c3457680e11671 0x140c284856d0a1e)) (q (w 0x1ffc40284bf07e2 0x2cfe2a185450f9a 0xd845a0c0330229 0x61c59f880e9687) (w 0x16a446b4b3f901a 0x122c24885a51016 0x1c344e68aed0032 0x143c28680a10842))) (q (q (w 0x2b2c29585290a12 0x1ffc40284bf07e2 0x2b2e40681870f9a 0x2b2a5a2c66d14d5) (w 0x176a1f9c3f3167e 0x107c29745db883e 0x2d1e25f8ac29597 0x29ae1d983b514d5)) (q (w 0x20244068b3f168d 0x29ea0c3c18707e6 0x2c743ca43f38976 0x18ca53dc5410a92) (w 0x29ac3ca46338596 0x29ae2a085490d5a 0x2c76233845d0a6d 0x18aa59fc46107cd)))) (q (q (q (w 0x17c0494b4788b2 0x2d2e30186aa9693 0x61e4078679030d 0x28ba3f8c39b0fe1) (w 0x2a4655c8a9107c2 0x22c2024c0491339 0x10d4517499d89ca 0x2d3e13c825c969b)) (q (w 0xafe15f86db0dd9 0x10c6476870f0861 0x18fc322830d0cc1 0x2cee0d68b3a8ddb) (w 0x2d4627984e91161 0xf9a54ac5111529 0xf845a64ab19562 0x23a455a83e6969b))) (q (q (w 0x2d4e20f8484956b 0x15e408c819f1675 0x47452f4b3b8a56 0x10ec5484b55831a) (w 0x20045a985289523 0x1a325abc4bf030e 0x61c5114b598cb2 0x9401081129447)) (q (w 0x107c2944b5b87f6 0x122c25f8b3a96bb 0x10ec2424b3b96ae 0x1ecc46383fa96af) (w 0x22540d684a90912 0x15e4288819f0ef2 0x61c400861f0aea 0x177c5afc80b0916)))))) (q (q (q (q (q (w 0x61c400843b0ba6 0x14ea5b0c80712ce 0x6fc2bc4b6395de 0x2d84255875716cb) (w 0x61c4008b570916 0x2d864068b3b1006 0xf6427d87410dd9 0x15dc309850d0b42)) (q (w 0x2cc43d94b678af2 0x6dc0d687570f2a 0x2ad41fe8b67037e 0x171440885df0bc6) (w 0x288c20f843514ae 0x1ffc40288071016 0x20242bf81871002 0xb743204a23901a))) (q (q (w 0x179c38481e30cba 0x7fc1f784d51022 0x168c2d083e7156a 0x9a431585a90b62) (w 0x10d42e285cb0bbe 0x201c5118485083e 0x20043e687ff100a 0x2034404857f030e)) (q (w 0x1e540da87569447 0x14dc47485610952 0x1c243a186ed096a 0x2d7c2f085e31022) (w 0x20043ff8805100e 0x143c2bc857f030e 0x202c24585750a1a 0x2ad425489f88eaf)))) (q (q (q (w 0x295c2e288110bbe 0x201c3ab841f086a 0x15e42bf81871002 0x27e23abc8090916) (w 0x122c2bc87570956 0x2cec4018b611446 0x61c400867b0ff6 0x106456b4757901a)) (q (w 0x13b44ce4a238bee 0x16062c086b0933b 0x14ea50cc4371431 0x2b5e21d88b1154e) (w 0x1b1259dc3dd0ad1 0x63a5afc2b70576 0x1d5c4074b6181ce 0x2d9e18488d08eaf))) (q (q (w 0x2da638487430cbd 0x28760cf80d11439 0x1a6418a84df16d1 0x10dc4544b6b8d3e) (w 0x2db622e862a886f 0x29524a5c4a31295 0x2dbe1f384a70b62 0xf9a5b8c0a70d69)) (q (w 0x10662fb84191376 0x66256ac3db15a9 0x1fa25b9c48900a6 0x2db452a47e988ba) (w 0x1fa63f489b296db 0x121a5bac2ff0715 0x1d5a5bbca55081e 0x1bc41754757942a))))) (q (q (q (q (w 0x2dee16c864496f3 0x295c2e389f50091 0x61c3ff88050afe 0x126404880b0bc2) (w 0x10d42d085a914a9 0x295e243848507d2 0x2a425bec4070b41 0x61c4008049129e)) (q (w 0x151c40185510a9a 0x126408880d0eae 0x2b5c5bfc48b0af5 0x61c40087570a82) (w 0x17742fd825c95af 0x5240a3894f0ba6 0x1e542a0843b0a76 0x1d5c2a388030aaa))) (q (q (w 0x14e25c0c1871002 0x101c4764b838996 0x140402085a10d6a 0x4640c5818d01ca) (w 0x18fc05584b50a72 0x172c2e286910c82 0x15ec2458485083e 0x1f343ff88050afe)) (q (w 0x200c2a8854d0a82 0x61c40087570a8e 0x1244088b811012 0xfc5b84b85901a) (w 0xfdc322818f0316 0x15fc51b84fb09fe 0x143c47687090e62 0x18445c08809170a)))) (q (q (q (w 0x1f343ff88050092 0x20343ab85510a9a 0x90c2e540499022 0x20242bf8a0896e3) (w 0x1e5409f853b0876 0x151c40185410aaa 0x1ecc0c388010eae 0x126408880d0092)) (q (w 0x140a504c4cd1565 0x28ac58c4ab39182 0x14e408c813f0f66 0x15ec2458ab3096a) (w 0x1e540c388010092 0x20442a388030aaa 0x2252559c7570a82 0x2b9430f841d0952))) (q (q (w 0x202c1fc80310bc2 0x20243e78b6f07ce 0x10ec21e84350992 0x2044403853b0a72) (w 0xbb244ac1871002 0x1041bb8375072e 0x39c06f818d0d86 0x1ecc00886f50316)) (q (w 0x51c09f87fd0f9e 0x1de444a81190292 0x203c28785110e1a 0x2824559850b0ada) (w 0x200c3ca80490c6a 0x151c2aa854d0aa2 0x1f343ff88051022 0x972024c7570a82))))))) (q (q (q (q (q (q (w 0x281c2e985d5087e 0x15ea37ac5f714f6 0x122c46047fd8936 0x61c400857b0a06) (w 0x2046401880d097e 0x22561f086011581 0x281e53d8b4514d5 0x44446380c70f9d)) (q (w 0x1ecc36181c1007a 0x38407380d101d2 0x19ec2cc87fb0a12 0xd844058a350dda) (w 0x1f342df8a070dea 0x1e5434781871002 0x1c3402484bf0a92 0x1ffc40287090e86))) (q (q (w 0x1bd63ab85450a86 0x1bd4404857f0dd9 0x1c243bc8743129e 0x15b4407850f0a22) (w 0x150c25f88110a16 0x1ffc40288030a8a 0x2034024868f0eae 0x184c315880a8deb)) (q (w 0x177c1f485a10b52 0x15ec2e2848b090e 0x22c420f88090afe 0x20043ab85410a6e) (w 0x1f3640686f5030e 0x15ec16a848b154d 0x1bd23e7c8090afe 0x15043e687cf15ae)))) (q (q (q (w 0x200437a80490eae 0x1ab23e6c80d030e 0x2f412e837d130a 0x244c29d85dd12a2) (w 0x20042a088b10876 0x253c02486f5030e 0x118c1f347cf8eae 0x203c3aa8b389017)) (q (w 0x1aa432c863f0c82 0x9a42ef84090436 0x172c2e285a10b4e 0x1214243841f07d2) (w 0x15fc0c38801100a 0x3c420b8ab08437 0x2ab421a81f90c22 0x1ecc29b85a7146e))) (q (q (w 0x1bb451584b509f6 0x19ec39887430ff6 0x144440787090ef2 0xb5408c821b0a1e) (w 0x1f3c404857f15fa 0x15043ff8805100e 0x1bd40c388010d1e 0x1f3426e880d0092)) (q (w 0x182a024ca150eae 0x12fc282418787c2 0x65220bca1d0437 0x12fc28146f58272) (w 0x1242b784168eab 0x2854401880d0eae 0x105c5988a0c882f 0x1240db87950092))))) (q (q (q (q (w 0xe12024c04913f2 0x3dc0cb4417919e 0x1de631186a88eaf 0x1e561f384670c55) (w 0x1804315868b0d51 0x1f3e05f84d08f9b 0x192400c0f30335 0x48c295480388be)) (q (w 0x1af43738248900b 0x202612a8386900f 0x9b422a84e10621 0x59e0b48167043a) (w 0xf220b4c1390fa5 0x95c1c543118726 0x138602881dc88ab 0xe2a0b4c13b02d1))) (q (q (w 0x70c3cb481184b6 0x1dea458c7590a92 0x1b0a489c0ed0a22 0x1a724fcc1250252) (w 0x281e1cf83c70626 0x283615582ad0d79 0x2856093812b0d81 0x28761c78353078d)) (q (w 0x28d615582ad03c5 0xe1c535c3190715 0x3400587d294f7 0x5241c34aa7903a) (w 0x2a9e0038aa6955b 0x1aba559c1bd0ef5 0x95c1c34ad78762 0x2c6616182a295cb)))) (q (q (q (w 0x534598c0ed0339 0x25e410982a69673 0x2e0618c86ac968b 0xa9a5c2c04312f5) (w 0x2f429b4b87804e 0x139429c40bd8a76 0x195c33f4b8989da 0x52c3e94b8b8b06)) (q (w 0x11742214b8d829e 0x14e25c7c5dd0baa 0x15840a483b1160a 0x2a9e40e8aa6960b) (w 0x26d25c8c2ff0709 0x26d6242848708b6 0x2e4e1d8814102f5 0x2e5613d827f0d5d))) (q (q (w 0xe0a5cbc2270425 0x18ba05dc3870176 0xa040324b9984f6 0x6325cdc17902f6) (w 0x6d43c74b9d8242 0x2e864748538973f 0xc0a240c4a70901 0x1b743884ba3863a)) (q (w 0x7ac161890c974b 0x2ea605b81de974f 0x14fc29d84e7167d 0x2eae2f4869a967f) (w 0x2c3a5d6c2671269 0xaf455e4baf84aa 0x2ece107893e9763 0x2ed60ee81db054d)))))) (q (q (q (q (q (w 0xf225dbc1bd0f01 0x174a0d9c3930366 0x169a5a7c5dd169e 0x102c59f4bb987d2) (w 0x662205c489090a 0x10ec2ee4b3f82a2 0x8140fe89349777 0x1aac2338568977b)) (q (w 0xb943214bbf8d5a 0x2f0e37386bc9783 0x292a5e2c2e5066d 0x162449a4bc78562) (w 0x107c2e54bc987a6 0x2f361578abc9797 0x2f3e0a680b90339 0x2f4609f85610a75))) (q (q (w 0xe125e9c23500ad 0x139c29d4b039606 0x3f25eaca3909a2 0x2d4a5ebc0030012) (w 0x139c2684bd98916 0x261e1fc898697b7 0x2f761f384c91741 0x2e825bbc4a716ed)) (q (w 0x2a2e1ee85591516 0xdc25efc4a707f5 0x1f7a16dc2db072e 0x171a5f0c0ed01e2) (w 0x116c2234be38afe 0x2f9e2bf886097cb 0xfea5f4c40f07f5 0x4ec0cc4beb881a)))) (q (q (q (w 0x2fbe2bf864097db 0x17725f8c5b10c55 0x1d425f9c5d508ba 0x1d7a5fac0730102) (w 0x2fd65fa87bb00de 0x63a5fbc4950c41 0x12442bd4bf98102 0x2ff6073850497f7)) (q (w 0x20ac3dd811f0f39 0x1f1408f87a697ff 0x17ec2ea4c01906a 0x30161ca83709807) (w 0x301e12286c10dd5 0x21d400580070e45 0x302e13a82609813 0x20c400580070fad))) (q (q (w 0x303e0a688f0981b 0x30460ee81db053d 0x14aa609c00b000e 0x346064c15897e) (w 0x152c3578826981b 0x53c1c34c178a82 0x304e0068c129833 0x1c2a60dc24b0545)) (q (w 0x343e080070016 0x13cc33a4c1d8f82 0x183260fc6af0d56 0x3086316863108c6) (w 0x308e076814b0339 0x14fa612c2c30549 0xc7c1c14c27817e 0x30ae1d78acc9853))))) (q (q (q (q (w 0x19d2616c4e7099d 0x93c49f4997932e 0x180c5d34c2f854e 0x30c62ff85d4974f) (w 0x25d41c34c33849e 0xc5c6144c358496 0x19ce4cb86729853 0x265e249849f10a9)) (q (w 0x30de2a385490f59 0x18b261cc5490f31 0x109c23b4c3b8bee 0x30fe0288260987b) (w 0x21b43b382c10fe9 0x310e0a983869883 0x21a2622cba90339 0x30de61b879f0aaa))) (q (q (w 0x205a623c6630d55 0x10844ee4c4987e2 0x119c3054c4b8852 0x313e1d58382989b) (w 0x2e3a112c2250549 0x8c0cd4c5184ae 0x315612b85dc98a7 0x1f0a62bc0231169)) (q (w 0x31343564c598bc2 0x316e1918c4d8d56 0x307462ec20b0549 0xa8c125825503ba) (w 0xb14105829c98bf 0x318e01182a498c3 0x319616382c31839 0x2b4423088e90ad1)))) (q (q (q (w 0x93c6014c6789e6 0x31a6114862c849f 0x31ae16582cd1839 0x2ab2636c035021d) (w 0x28c57a4aad8762 0x2afc4b14af58612 0x319c3574abf8bee 0x109c23c4c678d56)) (q (w 0x19b41d586aa98df 0xcac25f8b7a98e3 0x19e434487c71212 0x147c2b484f50c62) (w 0x16c44748ad10f7a 0xeac33687c10c62 0x31c42fb8ab708ce 0x31ce288857a8657))) (q (q (w 0x1a341af8773037a 0x1f042458623113a 0x6f428885768c47 0x31de1af8c758ee6) (w 0x287e59e8a1f0ee5 0x1f0463b868d0a16 0x189463bc5410cda 0x31c423386230656)) (q (w 0x1a32195c66d156e 0x18ac31886a10452 0x180450f46238b66 0x1f04285889d0c56) (w 0x1d4250fc5410b66 0x31e62458c6b16ca 0x1a84346836118e9 0x287c3118c790c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1ab2311c5b30a82 0xd8408b83e709ee 0x1dcc25783b10066 0x6dc0de87510f1e) (w 0x287e3e0819f037e 0x1cc437684fb146d 0x143c1ec87090e82 0x15e42bd844d09ba)) (q (w 0x1efc3dc85c5143e 0x177c24586110d1e 0x2424318862d08c6 0x30ec3e186790f8e) (w 0x2ee420e4a1f8b66 0x18ac484860107ce 0x1dca5dcc7c111ae 0x72c59283f113da))) (q (q (w 0x189c4a58ad70f76 0x1a34101866b1772 0x3194114822b0f66 0x16cc3e08a1f18d6) (w 0x19ec3da86790c46 0x287e1a883c68f67 0x2cf43c78773036e 0x1ab4300838d0762)) (q (w 0x1ed43d986830d52 0x1ece31187c10cf6 0x307256bc9090c81 0x1f1a195c32b0f66) (w 0x319412e47b395ae 0x17542e98c3b00aa 0x1ed417287b30bee 0x7b43e0867b12ce)))) (q (q (q (w 0x198c3e386590b66 0xce2331c32b0f6e 0x1f1c3b982e501b6 0x1a3433c834b06c2) (w 0x19ec3da87b70cc6 0x31da331c32b0b66 0x1aac3568ad78c02 0x2ee6336868d063e)) (q (w 0x2012632c5f70d55 0x2b443de878f097e 0x1f1c3e0854111d2 0x13e425a864498eb) (w 0x2424192860107ce 0x31d44b186ad0d52 0x1f1c17287c70f82 0x16c433d86790f6a))) (q (q (w 0x198c60e866d1772 0x1a1c331c32b0f6e 0x31d6353862a9773 0x31d43368ad70d55) (w 0x307256bc7c1113a 0x2ee43318ad70c46 0x1d440df8a4a8c47 0x18c43da82a918d6)) (q (w 0x180459e87730cf6 0x2b5e34187c10d52 0x122c28581bf0af5 0x31d656b8c6b0ea2) (w 0x2cf43b981bd0af5 0x1f0463a862d0c02 0x198c56b848b0a16 0x1aa256bc6231772))))) (q (q (q (q (w 0xd4419c4bb98cda 0x1f1c06d8c7585ca 0x1dcc33d86790f6a 0x2b5c5dc8601167a) (w 0xcac3db86630c46 0x109c3de432b8f82 0x198e213852c8c47 0x14e256bc4af07cd)) (q (w 0x8fc2e34bb98292 0x31e62a387bc98ef 0x292a63dc5410d5d 0x15fc2d34c7d837a) (w 0x320625f852898ff 0x320e07c820f0051 0x76a642c5110f15 0x2212643c14d02a2))) (q (q (w 0x14443bf4c89884e 0x323628887849917 0x1f22647c5110f11 0x89c1524c918cf6) (w 0xf6c5bb4c93845a 0xf6c22388a096ef 0x325e2d98c20992b 0x2ea264cc0f70339)) (q (w 0x326e1c2838704aa 0x187a496c1ad1259 0x124440b4c9d931a 0x13c0334c9f9042) (w 0x328e06481169943 0x1b0a652c081102d 0xf9a653c70d00ea 0x6dc1e44ca98ce2)))) (q (q (q (w 0x3c43e94cab8726 0x16444b34cad81da 0x16162c8858492cf 0x200a3a4c27f0e91) (w 0x9c1094803809e 0x32b60798cac995f 0x244a51ec6651479 0x343fa491381ee)) (q (w 0x32c62538bf08feb 0x2e9a659c0f113e5 0x7645e44ba783e6 0x2da62c78b689793) (w 0x26d2218c3cf0861 0x75460349b589da 0x2a2e1f28a8a980f 0x325a65ac1b71409))) (q (q (w 0x16342f54c9783d6 0x2ef60e98bbc8bd7 0x3ee07d800501fd 0x2eba07fc89d1369) (w 0x9e430549b58012 0x124c039847a975f 0x1b340424cb787e2 0x14cc2234cb98d76)) (q (w 0x20c46064cbb80a6 0xc0028158981b 0x32f62a0853882b3 0x29b265fc57f0b45) (w 0x10ec2054a6d8006 0x330e2f188ae9983 0x1dba5cbc027172d 0x1e72662c85b0926)))))) (q (q (q (q (q (w 0x1832663c74f0926 0xd1c0ce4cc987b6 0x332e33d85bc868f 0xa92666c3f10b49) (w 0x2f7c2444ccf83f2 0x16543164bdf890a 0xfc442d4cd18b26 0x3356104890c99a7)) (q (w 0x1d5a664ccc90b79 0x32541fd4cd78272 0x15435b4cd9923a 0x3376565848499b7) (w 0x65a66fc0510545 0x15412e4ce181e6 0x2ed212ec5d50ba6 0x24fa671c0f701f2))) (q (q (w 0x2fcc3074ce58876 0x345da4ce78baa 0x83c07c834899d3 0x2c006873c99d7) (w 0x1ada676c879000e 0x172a677c003087e 0x189c2e94cf1884e 0x33d6235806699e7)) (q (w 0x2d2a67bc0b50709 0x782339c6030ce6 0x1644003800b001a 0x33e617887f49697) (w 0x219267dc00d03b5 0x2bea67ec7a90a96 0x1b7c37e4cff84ce 0x34062d4868c8dfb)))) (q (q (q (w 0x56a4aec95d0911 0x340e05d838700a6 0x309e0aa8c270709 0x341608e811b0d85) (w 0x2692683c1490a75 0x110451c4d09874a 0x342e16482a29473 0xe2c1c383ad19f1)) (q (w 0x16602c816a9a1b 0x1c32687c2fb0705 0x318c3854d1196be 0x316e0f88c5a9a27) (w 0x313460f81870ce9 0x19d617c8382830f 0x34560c3827f183d 0x345e673827f0ba9))) (q (q (w 0x14fa664ccc91841 0x12d465e4d19883e 0x34761f887ba9a37 0xe1268fc2e50671) (w 0xe346214d218756 0x3e43bb4d23846a 0x273c3564d2581ee 0x2c0038746939f)) (q (w 0x2ea693c86d001a 0x1c0ee4d298496 0x1c3ed4d2b801a 0x34b6428800d0016) (w 0x1e7a697c203102d 0x2a642d74d31823e 0x34ce25683e69533 0x215a698c12d1a61))))) (q (q (q (q (w 0x8fc40f4d3580e6 0x15243ef4d379026 0x9841514d398e5e 0x4b43c74d3b8006) (w 0x3643bd4d3d8246 0x2c0074d3f81ce 0x30260068c089a83 0x1bc6a1c203052d)) (q (w 0x351e3ad87b71a8b 0x35262ef841f0b91 0x18c26a5c2031049 0x20423e4d4d8956) (w 0xcea6a8c3f11a9f 0x1045d64d5381ce 0x18726aac2970526 0x6845154d579126))) (q (q (w 0x30c61298c309ab3 0xf1a6adc2b10791 0xcf26aec351034a 0x1141234d5f85c6) (w 0x183a6b0c37106e6 0xc4c0f1446b88d6 0x159a307c58f0432 0x159e0bd817700c2)) (q (w 0x2f026b1c06f031d 0x80c40f4bc1897e 0xb426b2c297119a 0x359e04c80950456) (w 0x35a61af83611a59 0x35ae142827f0131 0x6326b6c54102f9 0x15343844d6f80de)))) (q (q (q (w 0x29861cf8a609ae3 0x17226b9c13d0331 0x1041244d75846a 0x15442a6870c9aef) (w 0x35ee22085dc9af3 0x35de1498d77052d 0x2cba6b8c5511ae1 0x5245504d7d827a)) (q (w 0x35fe09c88f09543 0x17ca6c0c4b50c7d 0x96415145f388ae 0x361621d80bc9b07) (w 0x12126c3c20f0549 0x174429f4d89887a 0x1ad22e8c4cd0cae 0x1b7456f4d8b8252))) (q (q (w 0x36362f085c695bf 0x247a6c7c1ad078d 0x10e42ec491f8b52 0x4640ce4d918bf2) (w 0x254e08c89529b27 0x1a7c2e0c5c10a59 0x365e642857a9b2b 0x1ad26cccc850aed)) (q (w 0x8d41504d9b81c6 0x367624f861e8543 0x34426cfc0c70201 0x2b8c4744da1892e) (w 0x36962a488049b47 0x299a6d3c4db0cc1 0x8d41514da986a2 0x36b62a485789b57))))))) (q (q (q (q (q (q (w 0x17b26d7c2b11579 0x100c2d74db187d2 0xf9a6d9c5a30b4e 0x243e317890f08ce) (w 0x1af46c5c1251b15 0x366e06e8d9a9b6b 0x252a6dbc23f06e1 0x369c3224db98cd6)) (q (w 0x1d43604da78c82 0x8dc1494dbb80f6 0x36fe021852e9b7b 0x18ba6e0c6650d59) (w 0x13b44874dc38bee 0x1774028840a921f 0x9cc13f85d89b8b 0x18c43028a809b8f))) (q (q (w 0x12b456b46058c5e 0x2d9a302c6051503 0x2b5e1ba8371014e 0x19126e4c05f0131) (w 0x8241524dcb8afe 0x373e03984789b9b 0x17d256bcad7078d 0x113c2fa4ad395a6)) (q (w 0x374e20f84829ba3 0x6340c780191b15 0x36ca6eac0810532 0x37663628dd78e66) (w 0x28d26edc0811191 0x2d4c2e44ddd9b76 0x328e1ac8ca29bbf 0x219a177ca4f05dd)))) (q (q (q (w 0x2d82527c8910a8e 0x9545884de180e2 0x378e02384309623 0x37962bc849310b1) (w 0xe2a6f3ca8d0709 0x4da523c385148e 0x1a7a09bc6bb0daa 0xd3451a870908a6)) (q (w 0xfc463f88829bd3 0x2a9c2d988209bd7 0xf341e885089bdb 0x37c615280489bdf) (w 0x37ce15481f9051e 0xbbe0eb80a705dd 0xf2a6fac3e90905 0xe9a6fbc34f0572))) (q (q (w 0x151c34e46fd8dfa 0x37ee28581129bf3 0x25326fec3a50f39 0xd3435e4dff87e2) (w 0x1dc03e81369c03 0xfac28785069c07 0x381e037874e9c0b 0x22426f2cde50ed9)) (q (w 0x3794704c7ab0aaa 0x1d7c24887689c17 0x13fc23d4e0d932e 0x38462bd818f1c1f) (w 0x384e2bc849f1111 0x213270ac07b1429 0xb343184e178926 0xa8a70cc4ab0b66))))) (q (q (q (q (w 0x1ed270dc24b0582 0x250c4124ca5994a 0x34fc06d87729c3b 0x38861628dcc9c3f) (w 0x14aa695c00b1a55 0x1ec6534e2389fa 0x2e7426284d70896 0x15dc202852b0a5a)) (q (w 0x2e7609085490af2 0x329e16582cd0fe9 0x1fcc3d58b9d1119 0x62a5cec84910ee) (w 0x1412712c5771c46 0x389e2bb818b0a46 0x31fa714c4970e05 0x3022715c20307e2))) (q (q (w 0x154c4574c0990ea 0x1db2716c50f0a1a 0x2bc2717c3c9055e 0x2892578c0550b9e) (w 0x11042ec4a258562 0x37ae6f5888c9c63 0x2be05784f7019d 0x38ce3b785470ec1)) (q (w 0x1f2a258c4610961 0xe944454c7998f2 0x1ad439a4e358f4e 0x154c2a7870c9c6f) (w 0x14a405486b49c73 0x1fc03c84710a5a 0x38f60968e249c77 0xd5a71fca5f0e19)))) (q (q (q (w 0xa3446446f78dee 0x4b41ca8abd06ea 0x390e1b682949c83 0x39c40c4e45831a) (w 0x15e40938e289c8f 0x38a6286850f1c4a 0x37223fec50f0ff9 0x112c2964dc98596)) (q (w 0x5f2724c5450af2 0x140ad4e4b80be 0x22e471a415b8006 0x33e46904e4d878e) (w 0x29846bc4e4f8016 0x1c0068d409ca3 0x394e50588269a83 0x392a72ac12d1025))) (q (q (w 0x32c0bc4e4b876a 0x43272cc55b1caf 0x150455f4e5b8192 0x397e2a288ae9cbb) (w 0x62a730c9451105 0x6b47224e6381be 0x378e2258de29c8b 0x1d3a1adc35b1681)) (q (w 0x3240884b418726 0x399e18488ea9ccb 0x28340c6836d1ba9 0xe3c04081ad1c8a) (w 0x39162038b689bab 0x26aa734c3130d35 0x6dc47f4e6b8922 0x1aec36a81329cdb)))))) (q (q (q (q (q (w 0x6dc0df874e8267 0x39be2a48c148dab 0xfce29683f30a55 0x272a666c2031999) (w 0xfc42d34e71897e 0x39d607881949ce7 0x307273bc0410d81 0x215273cc3ad0752)) (q (w 0x1b1273dc8530bc2 0xecc6064e7d869a 0x4ec0c94e7f876a 0x145c06581109d03) (w 0x3a162b086ae9d07 0x1c92500c50f1401 0x3a1e0058007001a 0x1912744c1b70f39))) (q (q (w 0x22ba745c2e5097e 0x3a363f5886f108a 0xee61dc828102f1 0x3a3e09781310d81) (w 0x15da748c5410a79 0x12d429e4e299c52 0x3a4e25c87028a7b 0x277a516c23f1459)) (q (w 0x10b429749df8a92 0x9cc6954e958256 0x216274cc22d1d2f 0x277c3cc4deb9bd6) (w 0x80c65f4e9b9066 0x3a7e08f818c9d3b 0x3a8641c823f1105 0x3a8e0d181ab0e9d)))) (q (q (q (w 0x3a9641a823f10fd 0x3a9e41d88c90f95 0x2e7e7518b9f0ea1 0x1e1a751c5df0c3d) (w 0x6f43b94ea9837a 0x3647134eab835a 0x21c47434e278a22 0x35063b28d409d0f)) (q (w 0x1e9a756c06f0eb5 0x2242757c88b0aaa 0x1e32758cde50a8e 0x39ec42d4eb38a22) (w 0x1e1c0d887a69cf7 0x36453b818a9d6b 0x3ade21d8b4e94ef 0x2a962bd848b1549))) (q (q (w 0x69c2bb854114ed 0x17dc12e4a778a22 0xe1454587ce84bb 0x1f3e0a485611772) (w 0x21a2545ceb110cd 0x4b44344ea79d4e 0x4b43ad4eb19076 0x63c0c5806f0ec2)) (q (w 0x215c249876a9d73 0x2c0038cfa9d77 0x3af618e830499f7 0x20b261ccc391059) (w 0x9c1084ebf8242 0x3b0624f89aa8423 0x3b0e4f288a50f3d 0x1ea43d2857f05a9))))) (q (q (q (q (w 0x1772762c119023e 0x36744444ec783ba 0x15546634d9d8eda 0x3b262bb857b198a) (w 0x3832765c5110f0d 0x1df2766c48b090e 0x14443b84ecf8a22 0x181c2318d6a9da3)) (q (w 0x5343ab46098c12 0x1db403988589ad7 0x34d669a876a9da7 0x33d265dc45b1975) (w 0xa142354cf5850a 0x2be19480ae850b 0x183a194c0f31a49 0xcb470f446b83a6))) (q (q (w 0x34961d88e7e8c1f 0x35fa62dc31f18b5 0x70c5f64e1f8382 0x33de05b8cf69cff) (w 0x19ca486ccd11219 0x75457d467383e2 0x33fe0ea8cfe95f7 0x2a7a76ac14b1931)) (q (w 0x163456f4a9f8b1a 0x17ce2c685f295bf 0x2b4a6b1c1a91ac5 0x75c4994ad38b1a) (w 0x18160f986049267 0x295a3e7c3b10f9d 0x33444874a5796ae 0x18161658604921f)))) (q (q (q (w 0x77276bc493166d 0x2c8276cc0f901ee 0x249426884e707c2 0x3b6e0ef838a9643) (w 0x3b763b085490e9d 0xd2276fc2791a55 0x9cc12f4ee183f2 0x3b9609187a49dc7)) (q (w 0x2ee2773c0d913c9 0xa0c6734ee9896a 0x3bae17c81de8507 0x24325bcc00116f1) (w 0x3b9c3e44cc99992 0x3b9e3c588390f56 0x3bb62d685ab115d 0xdca777c49f1c65))) (q (q (w 0x15244334ef1823e 0x34f469887bc9de7 0x3bde0d589bc9deb 0x367277cc24b1a55) (w 0x222444888830bc2 0x3bee0ee8ce69b3b 0xa4a77ec491166d 0x6f43be4eff8562)) (q (w 0x1d5e0e187569e03 0x1764242827f1229 0x245612c843f0546 0x1212400c19f1001) (w 0x7144794f0380aa 0x3c1e09e8ce09e0b 0xf241c0c38d0701 0x3ba6774863e9e13)))))))) (q (q (q (q (q (q (q (w 0x3c2e1c383af1c9d 0x393e78582511c9d 0xe1c1c282f903b9 0x52c09e872e9e17) (w 0x3c3e4d183c89e1b 0x359c01a8ad11c95 0x395c1f34e4b812a 0x392c25484a515a2)) (q (w 0x67c0cd4e4b80b6 0x392e0e38e4a9caf 0x2b72788c1c50f0d 0x9646bd4f138a92) (w 0x3c560e381769af7 0x3c5e12b82f90715 0x3c660db81ad0f1d 0x14e278dc1ad0f75))) (q (q (w 0xec47854f1d8ac2 0x6dc0de87709e3f 0x44401c810c9e43 0x3c8e0d6870a8073) (w 0xa92792cf190282 0x12740424f278552 0x1aec38686cd1402 0x3ca600980df0d86)) (q (w 0x252795c0a30d69 0x4c73b4f2d806a 0x107c5e94e7783c6 0x17842bf89db0b8e) (w 0x2c4c6ce888300b6 0x356c736838d0f56 0xac4448867d111a 0x17945944b139112)))) (q (q (q (w 0x220c2bf85c71b4e 0xbec11a825b111a 0xe141c3830f05b2 0x1fcc6ad838d1172) (w 0x1a3c727821510ee 0x222440788791626 0x356c1c68f0a85f7 0xbee444880f05f6)) (q (w 0x397a589cdaf1121 0x15e426e85ad0b56 0x2ca624f89bd0c42 0x34c1aa8bbd1aa9) (w 0x1ec42c8e4b0f16 0x1f2445388c90102 0x21e443b88490fe6 0xf4444880f0562))) (q (q (w 0x219c41c838f0722 0x219c594876d165e 0xe4443b88490fe6 0x32ac3d58d5b071e) (w 0x222445c82b11072 0x167c14940d3901e 0x220c73088970b96 0x107c21e844110b2)) (q (w 0x1eac06985610a76 0x222440782b11956 0x22244078b131072 0x355a069c2fb1072) (w 0x78c14985ad128a 0x1d46dd8bbd0e72 0x1f2409688c91c92 0x1fcc594876d0eae))))) (q (q (q (q (w 0x36bc04f88771092 0x1eac6ad838f0722 0x203c15888391956 0x220c730898a8b3f) (w 0x223452488590876 0x158405e8a09083e 0x1eac448859f10ce 0x203c1588cab1b5e)) (q (w 0xbec069873d1072 0x19f444640d39112 0xf24154890a85f7 0x34c12a8387071a) (w 0x1a7c15d85ea8b3f 0x224426b8e6d074a 0x107c1838d210a52 0x386c710848519da))) (q (q (w 0x127c24d88590eda 0x15dc2bc8add0916 0x225e42487f30a92 0x19f420f8c811119) (w 0x2b742458859090a 0x3c7c44885470af2 0xbe444488970f56 0x82400648978e7a)) (q (w 0x23ac07783070692 0x3b543e48a770f16 0xf1c15b82bb0696 0xe2c1c6824b0792) (w 0xcb444b88671e16 0x1cf417c888910f2 0x34422cfc0d30b3e 0xdcc24d84d70612)))) (q (q (q (w 0x36941e385771c92 0x152465581231b5a 0x32144de48978726 0x2cbc4a2c1c10eda) (w 0x3ca42bd4b138332 0x3924297854309fa 0x229c09688c91c7a 0x1adc20f8b130f92)) (q (w 0x225c3d5803d0512 0x212443b883910ce 0x16b44754b138fe6 0x222458980d29653) (w 0x150c7764b138b3e 0x124456e86210a8a 0xe441c78b1310b2 0x21dc42487f30792))) (q (q (w 0x219c2cf88391112 0x1b741838cec9627 0x388415186cd049a 0x21dc3f9846d010a) (w 0x2163b6803d0512 0x150c5008a9d1491 0x4c042885915ba 0x39fc3e488a71192)) (q (w 0xaf415b82bb0eda 0x225c3d58b130552 0x21dc42487f310ce 0x22242cf883901a6) (w 0x21e421e840a810b 0x107c52446cd810a 0xf1a54ec5410a76 0xe542f08b5f1cd2)))))) (q (q (q (q (q (w 0x1c7c3868b2b157a 0x124450083f115d6 0x2c4e5fd8add09ba 0x188422b85ab0e3d) (w 0x2b725e9cabd0c3e 0x2143668859153a 0x15843d540859112 0x30417e888c8d9b)) (q (w 0x107c29784b5097e 0x3443c580c70d6e 0x1f244538e27025a 0x1eac042873d1932) (w 0x167c41c8867112e 0x1fcc42488771112 0x2734009850885fb 0x292456e850d0a42))) (q (q (w 0x2fec50083f1166e 0x219c17e88590922 0x1cf404f88770fe6 0xbea17ec889010a) (w 0x24fc1f481f918fe 0x122c5ab84871106 0x29cc28142fb8af2 0x122c2b6848707d2)) (q (w 0xc245af4a738a82 0x47c71c8d8f06e6 0x302a54ec3931956 0x1adc151817b0876) (w 0xaa415e876d038e 0x2a743d58bd3018e 0x15ec642850d0a1e 0x1f2417d854114e6)))) (q (q (q (w 0x21dc42487f31932 0x20e4042873d01a6 0xbf428f88890b3e 0x2a7459c87c881a7) (w 0x28045898add190a 0x147c069885917f6 0x21dc42487f305fa 0x1cf42cf88391112)) (q (w 0x10ec35b4085810a 0x62c0728e2881a7 0x152443b88490fe6 0x55c3e487ab10ce) (w 0x464444814f028a 0x1c0a17dc085007a 0x38f407280df0a86 0x1eac09d87c9114e))) (q (q (w 0x1fcc43388971c92 0xf408c88771092 0x399a17ec8390ffa 0x363c2cfc2b70576) (w 0x27241c98cab06e6 0x5440a387c90f56 0xbec41c811905fa 0xbee1968889010a)) (q (w 0x1eac43385491c49 0x52c0a081550f92 0x21417d873d0232 0x12fc1c782ec85fb) (w 0x104297837506ee 0x1c3437986c30086 0x232407285430e12 0x4e43e488a71c4a))))) (q (q (q (q (w 0x225c72487fd0f56 0x46443b88490fe6 0xcb44338839013e 0x21417d873d1112) (w 0x40c2cf42ed85fa 0x3b9c6558d8f06e6 0x20e43d583930f92 0xbf4176814d0286)) (q (w 0x222419682fb0e7a 0x1cf2042c0850232 0x2162176c14b029e 0x1cf217dc08101a6) (w 0x1db43e48cd71cfe 0x6dc0df81ad0f56 0x1d52042c085033e 0x3440ce42fd9182))) (q (q (w 0x1ff60e08ce08b3f 0x19124e4c3f110ad 0x1722539c1d703b2 0x12fc6e54a9d8bbe) (w 0x3c5c12b8eda9627 0x302e20f848897a7 0x3732529ca5307cd 0x9d43394cd7858e)) (q (w 0x294a670c25d12b2 0xa7a529c3e10946 0x972688c2c70412 0x3c2a6abc95904ea) (w 0x279c15148099012 0x38a60ef8b029b3b 0x33446d1c6a71b45 0xc7618e8b809c97)))) (q (q (q (w 0x23825c0c48710ad 0xd2c6c74e4f9416 0x36fe25f8dbe9cbf 0x1ada70bce170ec1) (w 0x6f43a64e6780a6 0x198c3dd4e69837e 0x39b63de8c790f86 0x3b560a781b71e19)) (q (w 0x3b6e78c81451e49 0x2302773c57f19e1 0x6b43e04eed8956 0x26401a8d329e2f) (w 0x342c02d804d1cb2 0x12ac243404d8592 0x39661a58ee09a67 0xe3411a83c70532))) (q (q (w 0x2417c8f0b0716 0x22446708e609dc3 0x203c1578bcd052a 0x130c7494f259072) (w 0x14141fb83ef1d27 0x15ec2bb84510a0e 0x21dc42487f3111a 0x3cc64280d1007a)) (q (w 0x285c39e867d033a 0xd2c54b4f299932 0x7f413388ea9e5f 0xa5c14a80d9061e) (w 0xabc48d818f0792 0x2162798c32d00de 0x3cce5fc85091dda 0x121c04a84111505))))))) (q (q (q (q (q (q (w 0x143447644118956 0x35445678a010842 0x39435a841110b2 0x1e2c0e38f3301be) (w 0x21243f984bf1c4e 0x16c446803d10ee 0x214798876d173a 0x1cf43e481ad10ce)) (q (w 0x2162210c80f1e52 0x2f5420f843d1aa2 0x3cd62558d8897ab 0x2f564078bd50e79) (w 0x3c96407806f1e49 0xc4c16f84b90c85 0x297c475844b0e1a 0x3646a88e111402))) (q (q (w 0x20443b88490fe6 0x354610e82ab17f2 0x21646ea8d8f0792 0x20e4792876d1e6a) (w 0x1fcc042832d17aa 0x1f240d688771092 0x203c39e803d1e52 0x19f4210888d129e)) (q (w 0xf2467c83808843 0x21e448582a90586 0xe060d6825519ae 0x242e35b84bf1595) (w 0x2b2e41c812d111a 0x360c11a8ee71105 0x278c3b682c91a16 0x20e40968acb10b2)))) (q (q (q (w 0x1f240d688670702 0x214210873d1e52 0x10f435b4381911a 0x1ad400a8a5e9597) (w 0x28dc31b872b0e66 0x1fcc6f58a0107e2 0x220c2bf88771092 0x35ec5658859111a)) (q (w 0x6b4308894f0702 0x1cf401e8f290f92 0xe0633e80850842 0x389406881891dc1) (w 0x1db425f85471e66 0x21478f8f311122 0x6b45ce83810012 0x3ca4407888d0f92))) (q (q (w 0x121452984468843 0x21646708c950956 0x39046ed876d1122 0x219c21088391e4a) (w 0x1f240d68879010a 0x203c1c080091e52 0xbec7704421929e 0x29dc12f878b01de)) (q (w 0xbe4785838b04ea 0xe0400487c9035a 0x3be794880f0842 0xbee4c5841f0d6d) (w 0x3adc44688831cc2 0x3542529c94f0012 0x6346c783c90252 0x294c42c80811baa))))) (q (q (q (q (w 0x1fcc19680ef1072 0x1f240d688771092 0x223440783811e52 0x2c5a077c67d0842) (w 0xbac378800107ee 0x18fc74a8645061a 0xd9c5e988830afe 0x12fc42487f3065a)) (q (w 0x20e4096890a8843 0x2479487c90842 0x22340778381013e 0x2c6c28440ef90ce) (w 0x28041f8850d0f26 0x3bc42c84bf159e 0x6b443b87f3111a 0xe0404f8f290f92))) (q (q (w 0xb5a077c67d10ce 0x8a477c43818452 0x2962210c2a5054e 0x5345c1480f930a) (w 0x1b960a886e49217 0x28061f0845d145d 0x1fa63f4859316d9 0x1fb652a85930fd9)) (q (w 0x18aa529c257059d 0xe2a52ac5930b2a 0x27ac29d4345868a 0x17944574a77887a) (w 0x12e0258062915f 0x18e3b481b90f0d 0x111a565c1e71df5 0x2f5c0ce4b178006)))) (q (q (q (w 0x2e0e22389eb1637 0x2c02565c1e11595 0x9f40334b0182a2 0x2dd25cec0950136) (w 0x231c39e45d18ba2 0x335e2f085c897ab 0x18ac116827314a5 0x2dba529c62f0baa)) (q (w 0x7ac6574d5194aa 0x20826eac93f04c2 0x53c3924ddb9a12 0x9545a24deb8296) (w 0x389633c8acc9c23 0x165c2c983630d19 0x174a1b1c1f503de 0x198c434446388c6))) (q (q (w 0x1f0a720c88510b6 0x3b863de87bb1586 0x1d7a77cc12d0a55 0x6fc3b34efb837e) (w 0x234605188d09e17 0x1f0a792c1ad0f79 0x6943b84f29835a 0x3cce091852c9e63)) (q (w 0x15e279bc1bd0f09 0x373c3b74f398926 0xa62662c85b198a 0x17ec60e4dcf8406) (w 0x17ee318862f0b66 0x116c6e3846113a9 0x316662c87c493ab 0x218a798c1a11e61)))))) (q (q (q (q (q (w 0xa9279dc84d0922 0x17dc5714f3d8592 0x2cee1ed8b3a9e7f 0x3d063dd84910f89) (w 0xf127a1c1b70f3d 0x38741e54f458562 0x3d262488ea89e8f 0x1e3a7a5ce1d078d)) (q (w 0x3cc67988773035e 0x1d626fecdfd10b5 0x92c3fa4f4d8406 0x2c4420b4f4f85ee) (w 0xe1c7a78384882f 0x5140a08c109e9f 0x3d4646789309823 0x3d4e02d805f04bd))) (q (q (w 0xe0a7aac2c718b9 0x105c467814103ba 0x9540ee44179622 0x3d6610188209eaf) (w 0x1ed27adc1ad0f91 0x188c3e14f5d835a 0x17dc63389b28c47 0x16cc3154f5f91de)) (q (w 0x3d8e15180489ec3 0x183e69f860f0f69 0x3cca6a3cd471025 0xfc42844f658a96) (w 0x3da610982a49ecf 0x1c327b5c54710c9 0x187a289c5130a2a 0x145624b857908ae)))) (q (q (q (w 0x15e27b6c08108f5 0x26927b7c48d0a8a 0x2b440c04f718a82 0x3dd6059817e9ee7) (w 0x11e46bc80470d85 0x5246864f778af2 0x136405487029a1b 0x3dee10c82929ef3)) (q (w 0x11400c82191759 0x63414b82950142 0x2e625d6c30f031e 0x2af44494b998c06) (w 0x2eb41e44f7d847e 0x4e43914bad8796 0x3a046598f7f832e 0xd341c783c49d03))) (q (q (w 0x8dc11e86c103c6 0xa5c14a81fb0402 0x6fc740876a83f7 0x6f43c481b70f52) (w 0x3a060cf81ad0f8e 0x3b40788e7f0e45 0x1e243d4876b1d02 0x6f40db81bf0f8e)) (q (w 0x3b43914e81835a 0x23c0c04f8181e2 0x107c11a85d8811f 0x17660a788108303) (w 0x1840bc810b0139 0x42e11f8376813b 0x1ea2408c3a51ab5 0x6dc44b4f838386))))) (q (q (q (q (w 0x104c20689c0912f 0x104e10788b4881b 0x27060aa80b91249 0x2a7b8c38d1ee1) (w 0x3e1612a8979186a 0x2ad21b2c92f06c9 0x11da7c3c4af095a 0x12fc2974f898916)) (q (w 0x3e3618f86ac9f17 0x220a7c7c32b0f91 0xb1c0244f918afe 0x38de71b85f49f27) (w 0x80c06d83510675 0x110e22d84429f2b 0x33a6005800719d1 0x121404b804f19e9))) (q (q (w 0x3c0c22384849f2f 0x336e0018cda9f33 0x336c12f4f9b84c2 0xd841af8d2a99b7) (w 0x252c51883e69f3b 0x30a45664a319962 0x16cc11486309f3f 0x18042d88a869f43)) (q (w 0x2a1e6e1862f0c62 0x20d27d1c9670ba9 0x3e843464fa585ca 0x183c2844fa78b66) (w 0x3eae1af868c9f53 0x3dd60a18f750a71 0x3b927d6c2a70091 0x1212772c8611b6e)))) (q (q (q (w 0x2c5e2438beb162e 0x38da7d7c7350be9 0x2e2a71bc2430476 0x20922c2c6570b0a) (w 0x1225c5c78b01b6 0x180c5f84fb19282 0x8961128c129f67 0x29f27dac5b10c61)) (q (w 0x8c6cf4a7d8c06 0xcc1198117022a 0x16cc33d82cd06c2 0x1de63bc868c9f6f) (w 0x35966b28d431025 0x1684101857f1045 0x23a43564fb98b4a 0x20dc640882c9f77))) (q (q (w 0xcac3078f311d86 0x945ad8a6d033a 0x34ac638848717d2 0x111c1f3895909ea) (w 0x116c2a08ad11732 0x1aa4355841f1506 0x1a043448625090a 0x19e452a85b10b66)) (q (w 0x13d654389670cf6 0x1044761c19f0795 0x111c02782a7059e 0x32bc30184850552) (w 0x19ec1a5848703da 0x235c31586011f32 0x19b427a868d150e 0x10465c18484809f)))))))))) (q (q (q (q (q (w 0x38641c58eb90091 0x2c4f58b450606 0x121422380030012 0x3aac5c1c6790cf6) (w 0x2954208832b0c1e 0x18047cc86030cf6 0x13c27a88d70c56 0x39c4e28d648823)) (q (w 0x12408a819f1706 0x38647d0822b0716 0x27ac5a281010606 0x111c00180090016) (w 0x19ec52a832b090a 0x3e6430186790552 0x1e7a005ca870c02 0x240425f882d1956))) (q (q (w 0x67c0e085090792 0xe2c0ce819901a2 0x111c00489eb0606 0x13c208800b090a) (w 0x18047cc848707d2 0xaa427a88d70c56 0x2e33d8679150e 0x3445686a11f4d)) (q (w 0x80c63f404f94aa 0x104639187470fa6 0x1c1f3866b1f4d 0x12227aca55130e) (w 0x13c27a8bb50822 0x121c24283e9087a 0x17dc528867b0cf2 0x23a4485404f8016)))) (q (q (q (w 0x3b0c0cc441187ce 0x18c434682a90696 0x7a40a684110b62 0x19b40058a5114aa) (w 0x26a427c44f5809e 0x3eec2438325004a 0x261c24283e711d2 0x2954027866d09ea)) (q (w 0x13e0058d8914a2 0x3ea227accb11569 0x12d424383e916b6 0x1c18f832509f2) (w 0x19ac7d386ad14aa 0x132c27c490b8c06 0x23ea27cc32503d2 0x19ec1f388e91216))) (q (q (w 0x23ee52a8a5109ea 0xe343518e5f0d19 0x242e08c818a8d47 0x13440738f230a72) (w 0x3b140c549a98fa6 0x72c592860f1a8e 0x336c0248f75159a 0xb1c1158065125a)) (q (w 0x1a144d4800d1c32 0x295453b86a30d5a 0x19ec2fb8a510cf2 0x18c415486030656) (w 0x1a8478c8a208457 0x18c4154822b0ac2 0x14c465d80c08457 0x27ac4b646a3890a))))) (q (q (q (q (w 0x3ec35181e909a2 0xc8418f835f0d5a 0x8ac336868d062e 0x23ec1ee85b1130e) (w 0x13d430185f7009e 0x19e433d800b14a2 0x122c2bc400b94aa 0x2c255892d009f)) (q (w 0xc862cb8db88457 0xe34255892d078d 0xc8435687790696 0x8ae005822b0a82) (w 0x239c3b2854116c9 0x16cc634868c89eb 0x122c36a85788d47 0x6640838bd691f7))) (q (q (w 0x25b60018e67033a 0x13d42538ad111f5 0x319a47dc48b0956 0xc8435649a98bee) (w 0x1adc5318488938b 0xd2c22383c7033e 0x3c0df804e93d7 0x39a41e34a218956)) (q (w 0x28840038a7786c2 0x13d425189eb0822 0xc7c1a5838d0916 0x1aa430189c50ef2) (w 0x23ec25584a70642 0x19ec190877912da 0x25b43bc441191f6 0x8924b6c67b0642)))) (q (q (q (w 0x1a1435486030c4e 0x8961908779063e 0x23ec208832112c5 0xd2c1c68a768823) (w 0x3c0df891a8d0b 0x180c342800d000e 0x1de4354834b063e 0x25b411280490642)) (q (w 0x13d42088541138a 0x2c11584ab0916 0x174c22c8a3e844b 0xc860918918863f) (w 0x1aba208c2c31835 0x180c4ac89d504ea 0x1a1657486a889eb 0x3a24346839314fd))) (q (w 0x23a42b085b10f3a 0x12d425f884d0d0a 0xb9432086450cb2 0x89433d881710a2) (w 0xef3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,9335174030109896736975),(6,1026919682631073939),(7,657604719695413264),(28,455612715245090992391564951686),(36,1425454),(37,774704908217745549),(38,40047618304680856867353801497666265227),(39,14026506272),(44,44531004028663239178086170507574640650),(49,1080947483117223969),(54,43985766850567),(66,136355549470854),(71,544756790596415182150296567953),(78,36558171682014199202284711022618157201),(87,134700644655253),(93,103366643761299),(94,120960977551507),(105,129207314800774),(119,1117012566637494406),(125,100066162573463),(127,125359158403279),(133,481917599077490714),(153,1338782645162543749576811622776838),(155,1825580289944514897476308764278790),(172,837756402579759239),(173,981871590655615111),(174,981886983952629915),(175,7822338331537795268742),(179,9135411188751258165245873797788206449078548275226),(180,6715331001493094449206),(192,129758143275051),(195,626472622208523650349258932396),(201,716157013416132753),(217,32438814482449),(232,80273610948643),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209395299),(253,2028404386284037909953523109478414),(264,109413085282471),(265,100066833784966),(269,63228026224662),(274,1139547611097399503),(277,9335174030109896728734),(290,10994520702001000833034),(291,10994736874783114616842),(292,10994736881380184383498),(295,1085496717980590253),(302,76473450479738993033724076),(303,1053937981860438154),(304,1053944578930204810),(321,76171182140359338062487722),(322,138554573168781),(336,96768768655403),(351,2271877479334687806636249575604240),(361,131953275027600),(362,76472675644390716010750050),(365,562982392705753130),(373,11289668611578937106450),(374,1116995522596659334),(375,282270278373146871828672757766),(381,932318797863149610),(382,936862529664802904),(384,1089973376620331187),(385,1089971177462849682),(386,1089973376486105234),(392,32438814507037),(398,139102986346675),(399,8707921672962785812686),(400,3948013092329243402269),(404,824246153117777944),(405,9335174030106943537182),(418,842273747041992855),(419,100616522424474),(429,65288746528717261354746001),(433,1121522215793639576),(434,9150427335406357004440),(448,1080965627274166416),(476,5111711970866114490478215791067284),(492,14794739153262386675778),(505,2332724720236450689190755142156294),(517,1026941125456904346),(518,1058466323519627465),(520,132503701938349),(521,1058448729051619463),(523,8965964399368870273158),(524,9335137998015148269772),(528,8412557572458780418214),(535,12175256455500821782538),(536,262473514573395310948597170186),(537,12175328519691929477130),(539,129206509478033),(545,995415378242396298),(554,1058448728716075162),(561,1058470171273437386),(565,1819518574713471015),(576,1085481323207401670),(600,995410430440046736),(611,12470512453668838203410),(624,94018647244934),(634,9335137998015013953709),(636,4949452703104951727475511396483206),(649,15052993573043099418649),(650,62127574745120),(670,990912328102002771),(691,5111707026057354508643886771110033),(693,1135028616293875868),(704,76473708738656327737770163),(705,1917155),(706,9150684072475383972018),(719,10671570967),(727,1621357445551554600),(731,136355549880520),(732,136355549880488),(733,131957033337000),(734,136355079848104),(736,4021872143812453031962),(744,604188190085763268651303256211),(748,1058448728715944075),(749,1062978719843696715),(757,2535581007851665260734022372622370),(758,15636938790),(760,13429734148749316948012),(761,307042076882487431396084695084),(762,13429788193594314162220),(765,616566986015657720641381187614),(770,1121528812594897041),(771,1135039063399416012),(772,9298240007368015610001),(773,1080994218401956012),(774,1135037413930401964),(775,100066162573335),(785,8634058098081557733406),(793,8892393620597372199057),(795,63226616471571),(815,1675403390463148084),(816,1675407238955171892),(817,481935743771074586),(825,9335169527061702738093),(826,846779546565165203),(827,136355885326525),(834,76473561187221736735260878),(849,9187577559523425714345),(850,1103503417425625244),(858,14351864145614343323654),(859,13893189766),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(868,3186959),(870,1139547059999432732),(872,3186967),(873,3186971),(874,10470162465),(876,3318043),(877,14499591230488700059682),(878,14647165183078376472610),(879,14794739135668052885538),(880,14499591248083033849922),(881,3187043),(882,990912328437588107),(883,3186987),(886,13724936100422196297810),(887,3186995),(890,720663362091008147),(891,14462504088657352523800),(894,2515266397298923014271456770277404),(896,80273610948709),(897,2028448957264014187361744988487686),(898,14647165200672710262850),(899,3285353),(900,14942313105852063088706),(901,711649014735487006),(902,15052993570294320398402),(903,3187019),(905,2332739574912053375579318904963103),(911,2515266406971510306941989988876316),(913,1089951383434608754),(914,1080944184179867760),(919,702641815480746012),(926,136349240868998),(931,1053922586415644778),(932,130307833077937),(933,43432789884945),(938,63228026224710),(939,6752224489640446550161),(955,684627416971264024),(956,626472924402976914041094127675),(969,3357676760020258701343),(970,72846340947973834312122568),(984,109412615340170),(985,8929278060857431310366),(998,76473745654662473696542925),(999,1139543761330069661),(1001,819735405792378934),(1003,837749804301860922),(1005,927821796849270862),(1007,981864992377716826),(1009,58829979648079),(1010,7181475914),(1012,76171477306278364961136840),(1014,76171477306278364961145032),(1016,563013181447299101),(1018,1026919683100868776),(1020,1135006073687965820),(1022,824246153520562329),(1024,100615985504289),(1025,111611974123661),(1026,414381199000559645),(1027,2150183023526277184971203076702218),(1028,6936818045462168944774),(1029,1067478470241165512),(1031,626470808745980222817856749714),(1032,563012078982660125),(1097,13429788191944845393964),(1098,9335169527061703000269),(1099,34155844162791870029905949),(1100,852035),(1101,852003),(1102,125359158403281),(1103,13893189713),(1104,13893189833),(1105,13355516002),(1106,409860003831472150),(1107,1117012566838853654),(1108,113813212446865),(1109,5906235423),(1110,120960977199251),(1111,153825742750172195953045889649568328777762),(1112,55012065360180836074700816),(1113,1026937277300465809),(1114,129205167055014),(1115,30239791374378),(1116,62126165450784),(1117,1080983767806247005),(1118,409860005374984223),(1119,1080949679992578107),(1120,13960339527),(1121,10738720915),(1122,8670739917045080899614),(1123,87971601784967),(1124,409860003831472142),(1125,50031738740750),(1126,481917598943272974),(1127,1094477525801844870),(1128,282280554095039643588122443799),(1129,68723436617776),(1130,68723436617760),(1131,1139543212648366288),(1132,7490080713748104462364),(1133,1139543212648317130),(1134,1139513522008596634),(1135,55314591967526261657600136),(1136,1134987379708313724),(1137,6862904954082770862138),(1138,1139531116141191322),(1139,16980418780),(1140,1139536064883155144),(1141,74955503988154381854113816),(1142,14315123807345938333762),(1143,16980418748),(1144,720663361889706131),(1145,842261101920067731),(1146,120409073901718),(1147,842260551895662682),(1148,9150301218122102784090),(1150,138548934582331),(1151,68722698223645),(1152,1089973374874959933),(1153,2150183021712667094620374800023562),(1154,1135035759427665981),(1155,1053929181941620766),(1156,1089999763288121374),(1157,85214298890262),(1158,1117025214578163880),(1159,1085489020795486384),(1160,1080983221473689744),(1161,716155363745538102),(1162,9298240006266692165771),(1163,131955691233424),(1164,481918149437284378),(1165,30789479956497),(1166,1053962173465280650),(1167,132502963200105),(1168,76171219020309195453202601),(1169,716158662750707862),(1170,8634062630277010899082),(1171,833263249520951440),(1172,119856431841313),(1173,981884780365078567),(1174,10604380193),(1175,102816753819802),(1176,8633918497494601515146),(1177,2028404386284037923462673126735878),(1178,2028404384168011861222355525255174),(1179,2170465435547780508135207559380998),(1180,481917598876090382),(1181,828762947891413043),(1182,114363102060679),(1183,1053944579131490442),(1184,100067303571607),(1185,136349642858551),(1186,74959341383857405386694688),(1187,990912328639144095),(1188,72541378911013826571354142),(1189,1085492868750647503),(1190,53880767832111),(1191,1982691),(1192,129207784136843),(1193,94018646540347),(1194,129207314800838),(1195,8892393606303452627088),(1196,1139543212648317098),(1197,9335043356444288893010),(1198,932356185352691847),(1199,129205167063215),(1200,139102985822269),(1201,1139544862318485724),(1202,517967838720778295),(1203,2040035),(1204,9335079442422691348680),(1205,990912328639144083),(1207,139104060407989),(1208,15906234541),(1209,103915594293418),(1210,12685009069),(1211,139102986297517),(1212,11745444009),(1213,262466865186225991416331452422),(1214,1053944579131490459),(1215,517946946456313882),(1216,80273610948654),(1217,486447588594638895),(1218,134706416476306),(1219,132505044328583),(1220,32439351377949),(1221,63229099851818),(1222,139102986403949),(1223,986391134678106271),(1224,130299309342794),(1225,132505110683753),(1226,132506722107441),(1227,131955220422673),(1228,15637168198),(1229,25841341964302),(1230,1058466323519676623),(1231,1058466323049865370),(1232,131953073455153),(1233,131951059410991),(1234,563012083009683516),(1235,91819892490375),(1236,76473450479740094089068732),(1237,563012083009585200),(1238,94018982895755),(1239,1026942225639637192),(1240,1080963428250878096),(1241,9150670557827808493768),(1242,8929066404873044705419),(1243,1094477526070542490),(1244,139104060407869),(1245,139104060383445),(1246,62128312811537),(1247,1139539913039519898),(1248,70730241049204429214081162),(1249,6715263390866586460175),(1251,120410617782426),(1252,133054732320839),(1253,68725584314442),(1254,2028466290842674116885172300431366),(1255,139104597278893),(1256,8634067138824709456076),(1257,68723235094557),(1259,986391685037965471),(1260,62127709175822),(1261,563012083009732682),(1262,247615513981974117185715519494),(1263,481935193209561117),(1264,134702725243050),(1265,355801964828901393),(1266,265729972281516054),(1267,11878760480),(1268,68725584248858),(1270,4698071065),(1271,1139539913509396685),(1272,1139539913509298381),(1273,87421443293329),(1274,7584186441),(1275,120407261962397),(1276,123615100291544634567647238),(1277,102815746965565),(1278,355801964828868625),(1279,62129655578703),(1280,1090001416717295821),(1281,14831779872),(1282,68725382578205),(1283,68725651185696),(1284,1094495670428213395),(1285,68725584363552),(1286,14315123789751940145186),(1287,1053937981860438171),(1288,87421510402081),(1289,48383209693215),(1290,122407096840658888262115334),(1291,10671570977),(1292,1085496717980852429),(1293,563009333223710749),(1294,32439150051353),(1295,32989040082969),(1297,1139547061341741273),(1298,62129655373871),(1299,68726725247035),(1300,5906251855),(1301,30238717501466),(1302,3948013091778883608607),(1303,1089992070801293514),(1304,75264524664632914107597007),(1305,414381198463688735),(1306,14905419600110645796898),(1307,13282160191211301306438),(1308,1058466323049701515),(1309,30790016974879),(1310,1139544312226996437),(1311,8707921672962785788108),(1312,68725584298016),(1313,14831714336),(1314,132506990280809),(1315,9298001285247925452954),(1316,7583948874),(1317,30239791251481),(1318,8929278090550621724846),(1319,138555109883997),(1320,120410483581133),(1321,72846488553454369890590864),(1322,16175112400),(1323,9298244501070293885026),(1324,9335151511563212128460),(1325,846779546229530781),(1326,123615100178952994078932998),(1327,123615100178953544371650570),(1328,15089999657227509891106),(1329,109412145684615),(1330,601701730873113600380110192774),(1331,11878727712),(1332,12507189738243388162054),(1333,851283146058317978),(1334,981886983818403975),(1335,145657470096019569166547312004427082432546),(1336,12175256455500821782571),(1337,7718191139),(1338,120960976576539),(1340,43985766825991),(1341,102816485294234),(1342,1139543211641249949),(1344,1085492868750647441),(1345,114363102462091),(1346,70730204164734479723225288),(1348,4612203982967640916019),(1349,9298276025717794930720),(1350,12683968544),(1351,1139544860908806301),(1352,76171255940846431783051471),(1353,9298240006267967471818),(1354,5503377433),(1355,12684034080),(1356,277330306792417224490123542568),(1357,76473450479738995181469900),(1358,130299309146154),(1359,277331515939597768003812868140),(1360,8670960626971927077021),(1361,990912328102273183),(1362,113805359317014),(1363,819754099772031030),(1364,100616052662407),(1365,10738720791),(1366,1139531114798727325),(1367,563012083009781840),(1368,626472924366164552817562976456),(1369,100065759117345),(1370,76473745632148873740386504),(1371,1139547609687875765),(1372,76171182131347190535807180),(1373,85215842402335),(1374,68723436552224),(1375,1139543212648267957),(1376,9335169527061367455956),(1377,481935743771099215),(1378,1062978719844114637),(1379,6174736413),(1380,3394610785512663408711),(1381,9298240006262598221958),(1382,8929070911221921120426),(1383,63228026224719),(1384,1139536064882999453),(1385,307042983687456028022492430370),(1386,16644776141),(1387,2312442300960211757623673771851808),(1388,4026990617),(1389,63779392733275),(1390,62128581632032),(1391,277331515939561726010775109666),(1392,132506990485703),(1393,132506990485680),(1394,1058449279075868826),(1395,5302206478),(1396,76473450488742895968469198),(1397,51132592922694),(1398,1012659133566734209357168435218),(1399,1026942225773822109),(1400,130305953980587),(1401,990912328638914717),(1402,1378133375638200343),(1403,1139544862318362829),(1404,1085496717980950733),(1405,247605539200129040543652315146),(1406,58830449516621),(1407,13318999609771288756258),(1408,1058466873409265803),(1409,76473192009122789901680778),(1410,1139544311085883549),(1411,986391685037965469),(1412,132506990739537),(1413,8389304400),(1414,73146911988722182323912850),(1415,8929066404872709161106),(1416,846779546028187787),(1417,63229099991090),(1418,1089992070801293387),(1419,8634058130525808877772),(1420,132502896615594),(1421,819742553691848843),(1422,130306826453197),(1423,5906227222),(1424,73148646149313139567640714),(1425,73148646153823889913397452),(1426,534854176828936409132123234440),(1427,1139540462861156384),(1428,614052415514025719972220993560),(1429,17614299407965097948433072918719152194),(1430,120409073909919),(1431,87421711761553),(1432,87421510426771),(1433,68724845707293),(1434,13282160191211301363784),(1435,5369356302),(1436,120407194804371),(1437,121510666248348),(1438,1121521666105114777),(1439,120407261962379),(1440,702640710801121296),(1441,75263602025646816876478609),(1442,100067303571590),(1443,1085497268139303115),(1444,6494033124652764766344),(1445,124806650757288),(1446,1089992070801252557),(1447,8670987639222433071242),(1448,1103511116020621519),(1449,13960339531),(1450,123615100178953544371773454),(1451,129207314809039),(1452,1121523865061097589),(1453,7969894269181756645524),(1454,111606604980306),(1455,15089945614031377539106),(1456,30238717501454),(1457,8412701696994047139994),(1459,282280554205729115229634494482),(1460,35365286459720864111280180),(1461,2535583483430102762485912124850242),(1462,9298244509318241714379),(1463,623997044324487280414646984908),(1464,481939041164943371),(1465,932353985255563403),(1466,1094477525197996179),(1467,1135039612953682121),(1468,1338782651207984607975840436797446),(1469,98414009008210),(1470,53881506177094),(1471,14026473504),(1472,1089985472321437774),(1474,262466865186225991416331493382),(1475,109413152407687),(1476,120411087610010),(1477,136351656902679),(1478,6899902026121131114550),(1479,8670987648019868237962),(1480,1094478076094660755),(1481,76472675500278829288685715),(1482,139102986313901),(1483,128106460790951),(1484,1139543210836074669),(1485,544755278406032920444406988938),(1486,62871669612204502599942280),(1487,86871888756769),(1488,9335079442422691332250),(1489,1103514961828012178),(1490,12212194965348715659298),(1491,1139547061341249709),(1492,98416425255046),(1493,563013732276863021),(1494,247607956904198815313656274958),(1495,1080994218401956011),(1496,563012079787966481),(1497,8633913996643820191879),(1498,96217066455174),(1499,119856968712225),(1500,990912328639144093),(1501,1058470171944542378),(1502,247607957051772773401360482314),(1503,9335151499467107565724),(1504,522480784800964663),(1505,11031603344631304355874),(1506,517946396499173414),(1507,508936997617008665),(1508,29922832695026112912244742),(1509,111607611670570),(1510,562982392168710161),(1511,120410684514451),(1512,1139531115805270173),(1513,71031291808897980798419078),(1514,9150305723921760141450),(1515,100065759912075),(1516,13892198475),(1517,133055739748498),(1518,76473524235186243397812378),(1519,132505044336774),(1520,8043496572600890507354),(1521,63229167231018),(1522,1053963823470960778),(1523,1053962167290454106),(1524,15637995654),(1525,14564253830),(1526,87971601817739),(1527,63779392806962),(1528,1121528814205796553),(1529,129207784546474),(1530,927828394320977935),(1531,508963937799503889),(1532,355810211233259542),(1533,62128313196576),(1534,48384014999583),(1535,7600896314770914394139),(1536,8855274911783164182555),(1537,1085496717980573866),(1538,68723436568618),(1539,163425616307353245215308726278),(1540,1089970077414260850),(1541,13893156939),(1542,837768498281513018),(1543,986376289995923603),(1544,6899875013319594303622),(1545,8412526042313250930856),(1546,63228093358106),(1547,71333560152741101678542877),(1548,846779545692659851),(1549,102816149790893),(1550,810742502202261534),(1551,9335169527061367193780),(1552,9298244509318241452204),(1553,102815008759955),(1554,132502896615590),(1555,986399381686542483),(1556,102816753819818),(1557,76473487157030168680571050),(1558,121510666330258),(1559,837765749569536138),(1560,1139539913509134509),(1561,1139539913509036205),(1562,102816082665626),(1563,138553096110173),(1564,981886983817895994),(1565,1139543212648366256),(1566,481935193277063238),(1567,1053944578930204827),(1568,4746529559774594979481672800354320),(1569,986391685037899935),(1570,806231754809622662),(1571,1139547611231781052),(1572,113261912055862),(1573,247615513981987629636415406086),(1574,9335151511563211866284),(1575,1139513522210095274),(1576,71032730812578761746538634),(1577,91819959640199),(1578,1058470170803527855),(1579,1058448728514551943),(1580,8855491084563197567006),(1581,1139542662825058485),(1582,96768768680071),(1583,56523923687580201645129758),(1584,788223404620783751),(1585,96768768532615),(1586,1139544862318485692),(1587,9335115476167445512380),(1589,8892141388778314014750),(1590,65289410570967669760229521),(1591,481935193277063182),(1592,1139547610761617589),(1593,5368971289),(1594,517946396431818774),(1595,486447590205251631),(1596,1135026963468754974),(1597,139104060145757),(1598,3691380761),(1599,63229099819046),(1600,63228093358154),(1601,7305734908138730094727),(1602,16644243545),(1603,986380138286637190),(1604,9298212923638247186507),(1605,113259898937422),(1606,128653061865561),(1607,133051108442201),(1608,12282216478),(1609,15637799081),(1610,1053962173465305226),(1611,9298280541963685331113),(1612,100615985512595),(1613,6936818041062713122950),(1614,9335043396576731594800),(1615,1080977172481056822),(1616,918845935957803149),(1617,65288746582760457151651976),(1618,7600878300365559554063),(1619,8892357563211104788625),(1620,9335156008563756302517),(1621,3959816221),(1622,716156463526002742),(1623,109413622153383),(1624,1121528814205788361),(1625,87421443252359),(1626,8389328925),(1627,5301985297),(1628,1582191371073917348503010435743750),(1629,128657693171867),(1630,120410617364573),(1631,63229100097574),(1632,1058471271456170138),(1633,153825742750172195952898288667683769876514),(1634,9298086833846011641903),(1635,927827294809628700),(1636,76171477306278362813399208),(1637,128106527908008),(1638,57179906695215),(1639,11812593703),(1640,16175112368),(1641,138552290541639),(1642,614091105974070521880817033383),(1643,563012083009536042),(1644,1053962173464789126),(1645,1053956123936522411),(1646,936862528054116378),(1647,96768768565387),(1648,626472622208528154501192302766),(1649,824254949747777674),(1650,66196326490280453752537226),(1651,9298240006267967209642),(1652,1026919682832433320),(1653,6789226075725204021383),(1654,136351522848936),(1655,15772278923),(1656,481939042305957930),(1657,8892389113699277291697),(1658,130302598029450),(1659,103366643605651),(1660,8412557571359201657000),(1661,1026919682631073959),(1662,8929206002164486258781),(1663,247606446115881703097323814922),(1664,1121530462130864233),(1665,65893947393870761792094364),(1666,123615100178952994481725446),(1667,990912328102273181),(1668,563012083009683485),(1669,132502896590993),(1670,68916852234211894783967389),(1671,1094478076094898346),(1672,1085468127255675049),(1673,53199193135121246081597470),(1674,626472622208523650349258932401),(1675,9298240006267967250602),(1676,120410617364555),(1677,120406858768467),(1678,113260301443102),(1679,517946396499173398),(1680,1139513522210095258),(1681,986391133402144811),(1682,1139514620849135674),(1683,1053941280395296874),(1684,846779546028318867),(1685,1026919682631098536),(1686,927840490828922958),(1687,927841584031326247),(1688,981870484633411611),(1689,132505044304017),(1690,8929151952371149299727),(1691,8633913996085943459883),(1692,8043483057952845250653),(1693,8633913992795529773191),(1694,711654509138894875),(1695,100065758928919),(1696,810742502202146832),(1697,30239791374350),(1698,247724370938814481),(1700,130305751867434),(1701,136351656042535),(1702,1085495067438088337),(1703,355825057190502431),(1704,623997044324487271618285527244),(1705,30790016876575),(1706,136123914136696357036982884273683326713862),(1707,76473450479738993235148974),(1708,30238650376218),(1709,62126433886240),(1710,32989040074777),(1711,265742617134940179),(1712,90068884541281916531621932),(1713,25840603807761),(1715,72543223806133317556904076),(1716,9187406391946964574286),(1717,986388934446801043),(1718,6936696433977169379421),(1719,211686776753045521),(1720,14942425704639981224002),(1721,102815075917981),(1722,94015492808778),(1723,90068884532268669761585190),(1724,15053106169082238533698),(1725,1058470171944280203),(1726,102815008792721),(1727,720663362091032723),(1728,116006262300770),(1729,129204428857483),(1730,1058466873409659027),(1731,100617126535303),(1732,120410483581067),(1733,117570471193471488694116358),(1734,563012083009732650),(1735,4026990623),(1736,1085496717511073962),(1737,10671538203),(1738,37782879880570133077647386),(1739,136349643046944),(1740,136349643145248),(1741,117570471175457090184601610),(1742,96218676428832),(1743,55011954670742183938793606),(1744,2292159898610926742703633380810786),(1745,76473450448211049077776560),(1746,50033282474013),(1747,13724936100422196035634),(1748,97310470307865),(1749,11812593707),(1750,50033148035101),(1751,563012079788089376),(1752,15637995558),(1753,1621357445081530406),(1754,16616688732437931716369072554770653190),(1755,481918149437308975),(1757,122406174417886809864421391),(1758,265738769448411174),(1759,517963986671624203),(1760,1139544311153205436),(1761,1139543212648169648),(1762,71032804635591001771688075),(1763,129206173704365),(1764,8892267487368991449233),(1765,63229099917362),(1766,100617126535337),(1767,30239724224526),(1768,13429788193594314154028),(1769,114363102445643),(1770,70729503089366741116346506),(1771,1837530227195314214),(1772,277328795561211597126407340066),(1773,72542264354729364227014685),(1774,2028404384168196360188290884845583),(1775,936862529195171882),(1776,355814609279770641),(1777,262473514573408822846990909467),(1778,1117005966949974048),(1779,842270997188313120),(1780,11419096704145475143537921923629227783118892949538),(1781,8855279415932480438384),(1782,75264229273503114548084790),(1783,548886),(1784,11812519982),(1785,3288653839),(1786,114363102478407),(1787,30239321489425),(1788,68727262109756),(1789,6789090952341407989849),(1790,1135020366264647741),(1791,53881371811887),(1792,117269494108169190139822114),(1793,14955417426364607916704153666395979791),(1794,5302198294),(1795,5756032695184325312527),(1796,138555109376093),(1797,9298276019117369720864),(1798,131955220938833),(1799,400864352602873870),(1800,842273197621600390),(1801,1117024655157493777),(1802,1002758937318736161087940681743),(1803,981897978128842833),(1804,1121528812259319953),(1805,102816082665617),(1806,136351656902713),(1807,87421711753363),(1808,100617059377297),(1809,414381199470051351),(1810,9187325328253854843050),(1811,50029926801433),(1812,626468388938715869480406302854),(1813,517972786321743919),(1814,2028471244113508813980457727442973),(1815,1116971876451999776),(1816,1062978719373934731),(1817,1135026962529230864),(1818,1135039057962598461),(1819,168798665395774055638519414805783537401862),(1820,15052993575241854238749),(1821,7890085144293779429479474461425679),(1822,414381197456834591),(1823,16617053857906804222867422643681869834),(1824,76170960693846110863327258),(1825,2250768515762013560846),(1826,289712427452832603640900894772),(1827,981884780364947479),(1828,50032946708506),(1829,9335137990317962666160),(1830,9298239962825848381472),(1831,76167713706561583159377952),(1832,309515236398254127625273671714),(1833,9297978718315480530976),(1834,6863008500583537827867),(1835,10671538209),(1836,824256598410469415),(1837,55617266144289887205113992),(1838,1139543212647948381),(1840,1117021362932006955),(1841,17594266632211),(1842,65288783476248604570755222),(1843,113809856487558),(1844,10201727009),(1845,563012083009577008),(1846,76170960693846113144520730),(1847,63228025741338),(1848,68727195000906),(1849,6577315878),(1850,720663361889706119),(1851,16616688715104353277841031299877453839),(1852,6973711525362110013470),(1853,9298240005716868702286),(1854,123616354661145993307029538),(1855,87421711687819),(1856,16241279009),(1857,75263491412736369298186390),(1858,1139540462795194525),(1859,1080962878159519856),(1860,113260167282721),(1861,517967839324758071),(1862,594245071879327059109264850984),(1863,122407096840672632358789126),(1864,986403780672307293),(1865,2332724717515814161207132285911046),(1866,481935193410887691),(1867,1026919682966642856),(1868,1049464069583937707),(1869,70729023338862801624449055),(1870,517972787999465519),(1871,265729972281516046),(1872,1117021362930966571),(1873,130299711848496),(1874,8855491099955487432747),(1875,76170370253894175802261518),(1876,131951596797985),(1877,10604445729),(1878,6862837345655286128655),(1879,1135039057962598493),(1880,9298140900131283918875),(1881,138548666663001),(1882,1080949682677350433),(1883,71032730817082911062605962),(1885,1089984369185931345),(1886,1103514962096447634),(1887,8043618117555973234715),(1888,563012083009323025),(1891,8670987639219748421766),(1892,9298086840444423700512),(1893,131951596798041),(1894,131954684067921),(1895,102264782659642),(1896,85772108242972),(1897,1117005966949605391),(1898,842260551895662625),(1899,5301739534),(1900,824252750724522122),(1901,842260002139848737),(1902,981870490338172944),(1903,1067478468093370536),(1904,70730204155700334916419614),(1905,1053939631262097546),(1906,4746623636263637249966093648650267),(1907,517972787127246890),(1908,66499000594968339159081058),(1909,842273747645841542),(1910,132505043869767),(1911,9298140877040802046033),(1912,270248416590946333),(1913,136354072338461),(1914,981871590654828571),(1915,62128312803345),(1916,414381199000559647),(1917,113259361976353),(1918,7583948814),(1919,62125561430054),(1920,102264782405665),(1921,114363102224523),(1922,842260551761551505),(1923,6899906530270782922905),(1924,6899884017769867771936),(1925,128652524994593),(1926,6899798441129537486876),(1927,1080943079433035808),(1928,8855162322341497536536),(1929,508956790973792285),(1930,56825306493165181198278796),(1931,15369224225),(1932,10604478497),(1933,113260301500449),(1934,1139531116342124698),(1935,76471457997153916479946886),(1936,10470228001),(1938,119857371365409),(1939,11745411121),(1940,128653464518689),(1941,117570471157442691138142214),(1942,7674750846159474008204),(1943,12685090848),(1945,414381198463688733),(1946,1085487920612253835),(1947,128653061865505),(1948,50582836740113),(1949,1080983771161509969),(1950,132502896558225),(1951,1139543212648112304),(1952,1080977170870444062),(1953,119857237147681),(1954,62126433959983),(1955,1116992773346951200),(1956,1080947478889095201),(1957,1116992773347049504),(1958,819734300173066256),(1959,73450656103665879947215002),(1960,73450877460084016599351430),(1961,8633859946850014077069),(1962,132502896582791),(1963,842269349062525062),(1964,1080963973643624487),(1965,16644292641),(1966,100066161770529),(1967,9335169526511544369340),(1968,1121528814205796521),(1969,11812552750),(1970,562999986166915101),(1971,5503574038),(1972,819751900950102150),(1973,1089990964980629597),(1974,360331405596942367),(1975,50033081294880),(1976,995399429887238251),(1977,626466576029664847147148935308),(1979,1393932701148814768222529140526185748860354566),(1980,16617236416925606785221221818539524102),(1981,256731570193645609),(1982,7383066989629539751894003113877536),(1983,599211341913680401271933157490),(1984,8928940288138948984946),(1985,8928949298636335759388),(1986,8412557569709665632395),(1987,626472924403067048164169752721),(1988,114904267309126),(1989,63228026109978),(1990,1139544860908789941),(1991,1139543208419901470),(1992,136355146260579),(1993,132503030800430),(1994,3691372569),(1995,71636529590043332133920904),(1996,8634058125577939419307),(1997,1053956124741828779),(1998,9187505471138766872729),(1999,8929070911222122463402),(2001,136905037275306),(2002,8855274888140710928435),(2005,9187577554574280925337),(2006,11409866798),(2007,14315231909132372639788),(2008,100066967871534),(2009,9335174030109359808685),(2010,1121528812326690992),(2011,5050916743696431468205068545892497),(2012,8929043845638456393775),(2013,9335151504965135564988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc1a584fd0671 0x23a42d88e890d1a 0x21343e786850a82 0x214425a863b097e) (w 0x89442b867b102e 0x26541e5463b8cb2 0x1a342bc834b0916 0x150447485b11d12)) (q (w 0x1eea342c22510a2 0xb5408c81531ab2 0x205c3e7879d0d0a 0x215c3bc882b0cf6) (w 0x6bc3bf42d5844a 0x1a341a58d69078e 0xec4696879d0b66 0x1ab455b838d075e))) (q (q (w 0xebc3518d2c91f7 0x4641c28d210d4e 0x213447d8541182a 0x18ec32282d905aa) (w 0x215c3bc882b0cb2 0x2c242bc463b844a 0x2742351c5410d42 0x1a8c5748537168e)) (q (w 0x1f3c16a86811d12 0x18fc25a84bf109a 0x1de441585bf0c76 0x13a16ac22510ae) (w 0x18ee2b08bf11d12 0x19e442b857f05a9 0x158434242d5844a 0x174c02a89630886)))) (q (q (q (w 0xb5442989590bee 0x18ec1f34685844a 0x21442a0845b0886 0xaa477d83c88c77) (w 0x16cc7b08c3b1502 0x1abc1c682751a5a 0x1a14336866b0c76 0x21444ac85d300aa)) (q (w 0x89416a88530bee 0x366c0c5422592ce 0x168216ac1a100ea 0xaf430f43ef87de) (w 0x1a1625f86428c77 0x1a8e0ea81d90b95 0x14bc0c884750a11 0x11d617b894e8323))) (q (q (w 0xf223bcc4ab0c5d 0x107c29648fb855e 0x2656015809a92db 0x237e01780f511bd) (w 0x5e24e2cf53070d 0x178434d49d5818e 0x288613f895e93d7 0xc0a53bc11d1b35)) (q (w 0x127c2bc4a7f817e 0x1afe05186be950f 0x2c260f8866d1899 0x1aaa5a3c2bd1d81) (w 0x1a325b2c3ab13c2 0xcbc6d94b83967a 0x2a865778aa098d3 0x31c423386251705))))) (q (q (q (q (w 0x17225c1cab70cda 0x283c1c14d47884e 0x109c2974a0f870a 0x205c40f8d59897e) (w 0x67c1e44d659032 0x299653283829ad3 0x2a126dcc1bf0eb1 0x1c0a542c48508b6)) (q (w 0x28cc05284d70086 0x6340098e49100a 0x15dc202811f0316 0x173424247038af2) (w 0x259c2c885831366 0x4c11d89348b9b 0x62c0c683750082 0x1434287870c900b))) (q (q (w 0xdf41ba8812926b 0x397e08c838d046a 0x22d422a80231751 0x250612a89409d73) (w 0x161466c8677128d 0x15fc5e545858cf2 0xe2c11a82fa9797 0x1f4c05c85851046)) (q (w 0x3ae440f8c9b1752 0xbee5c6819d1282 0x122c3bd819f18e5 0x6740cc80f1127a) (w 0x209c63d852c8b0b 0x4641ba8e5f072a 0x95c2e78813046a 0x16140018819123a)))) (q (q (q (w 0x122420f8023054e 0x54c6724941804a 0x8c01284891282 0x12124a0c5850006) (w 0x173c2fb88a10966 0x282c41386af0bfa 0x5b40e0877b0a22 0x20640b0816f0386)) (q (w 0x67c2c280050006 0x22d415389410336 0x2440d987588bfb 0x17f409f8b570f2e) (w 0xa9445a82a91026 0x17f64a0819b0b0a 0x36b25c6c917177d 0x20645dfc48b033e))) (q (q (w 0x161409e879712aa 0x66c2fe8027090e 0x31cc3bd4c7b9282 0x122c63d81610382) (w 0x17f4013848712aa 0x67c2c280050006 0x25ba0b0c9410336 0x25dc5538d3b0e92)) (q (w 0x17f6001893f0416 0x17f463dcb33104d 0x14cc245813f0f2e 0x9c2448487123a) (w 0x67c2c28003127e 0x17f60b089410336 0x122c3a48c6718f5 0x25040cd819f103a)))))) (q (q (q (q (q (w 0xa9409e8797192a 0x247401382a706fa 0x17f40b0800302a6 0x305c29649418b0a) (w 0x3e64242845d083e 0x9c153837d1282 0x4f440c891d0f2e 0x4640b085fd02a6)) (q (w 0x3e6a0b0c0030b0a 0xbec5a28dd5049a 0x7ac109458582c2 0x122402a8261127e) (w 0x2d140b082fb0b0a 0x5845a2458582c2 0x5346d688188bfb 0x66c0cf81690f2e))) (q (q (w 0x17f412c87d3016a 0x250624581610b0a 0x664489819f0af5 0x1f4c2458941033a) (w 0x5842c285fd04b2 0x34448985069283 0x3cca60bc3e90fa6 0x31ee40c87970a92)) (q (w 0x31ec09c8c170339 0x9643e982fb1026 0x107c5ab848702c2 0x16142fe8941090a) (w 0xbee15e83c882c3 0x3d9a2c2c4cd1249 0x58440b85fd897e 0x15dc24988b09283)))) (q (q (q (w 0x36b2458c19f0af6 0x7143cb87590926 0x22c4288877b0382 0x22c60cf8161102e) (w 0xfc4551841f08ed 0x2caa60bc161102e 0x6cc15e8a370afe 0x1b843968c171026)) (q (w 0x124c2bc85410aa6 0x7040e287970eb2 0x1434287877b07e2 0x205c40a881b0a22) (w 0x22c440c819f02c2 0x124c0cf857b182f 0x2c8263dc161102e 0x23d44da8eb91382))) (q (q (w 0x5441304ce582a6 0x6744bb8d0b1b86 0x150441082a90916 0x32ac2bd80d1104e) (w 0x2c7c502857717f6 0x70c3cb8ce51026 0x206460b8c7b0eb2 0x58440b819f1162)) (q (w 0x2fec41048b18c6a 0x318c28882c9182f 0x1e5c3e9877b0362 0x66c4fb80b5195a) (w 0x58440b8199167e 0x1d64249857a8363 0x58440b88b10362 0x6d44fb879682c3))))) (q (q (q (q (w 0x231c59f87d2836b 0x584288877b181e 0x22c40d88759036a 0x2064555894082c3) (w 0x20920b0c8b102c2 0x5860b088230cf2 0x23601a808d1ee5 0x6c60fb82050b4d)) (q (w 0xe2a0dac67b1111 0x316c0c348b18686 0x22142a587a4830f 0x141c72387bc9283) (w 0x7941684aab8eaa 0x6843d54c5b83ce 0x1f1c7408b6098f7 0x4b441a4ce59046))) (q (q (w 0x96c5864dd590c6 0x2c143e74b0d8bb2 0xe1433b85388f9f 0x192633c864b0c92) (w 0x1ad233bc2c30091 0x180c4864b058086 0xb941bb4e5f83d6 0x1db433d87589d73)) (q (w 0x10641124ec186a2 0xf4c2e288429d87 0x17e45184ec5879e 0x1a6c271865e9463) (w 0xa4a77dc395144e 0x3c8e41b8881047e 0x362c506838f15ad 0x63415582ad0032)))) (q (q (q (w 0x8fc466818f0532 0xe446da818c8033 0xf24071834d069e 0x1af2466c18f0796) (w 0x6246cd8373071e 0xce46c58e0095af 0x2b5e4998ad70316 0x36d621f82590bb9)) (q (w 0xd3c03b807d15ad 0xf241e588cd0722 0x23a45a88962919b 0x3712700c4a71296) (w 0xc40894dc58876 0x31b60e38c6c9e63 0x3cce6e1822d11ad 0x134405c80b30225))) (q (q (w 0xf6c01b8b3d06c2 0x10ec45040b387ba 0x3a161d88e849ea7 0x95c15182231169) (w 0x3dce285868c9ec3 0x26ba7bac2c7110d 0x106e08681110836 0x30624d7c3b114b5)) (q (w 0x2440474a5b84b6 0x12b43bc8a3e811f 0x14fa256c5f71b86 0x243a2b5c53b0ad6) (w 0xb0c3fa490f913a 0xbc4688829f147f 0x215c58988529833 0x14443a64f99909a))))))) (q (q (q (q (q (q (w 0x15dc68d85049f43 0x3ea615889aa9f4f 0x32827dec6c31269 0x9dc12f4ca188be) (w 0x2fbc4304fbf812e 0x1e927e1c8651f83 0xf845584bef97de 0x190c25f8fc29f8b)) (q (w 0x3f1e58f884c9f87 0x18c7e4c9a10791 0x3f3671a83c89f97 0x3f3e0cf80931259) (w 0x17527e8cc790af1 0xac43104fd384ae 0x22e40c587c49fab 0x286425185cc9faf))) (q (q (w 0x9c48e45cd87b6 0x3f6e6778ce29fb3 0x399a7eec67b0fd1 0x189c16b4e678006) (w 0x3f8633d80849fbf 0x121a609cdcd1825 0x121a6e6c48908b2 0x15745a642118422)) (q (w 0x3f961be82a29fc7 0x182c615c1f11855 0x19ac7dd4fe7975e 0x16cc3184fbb87ba) (w 0x3fae07c819c9fd3 0xac0e44fed82a6 0x6720e4c099012e 0x165476f4fef99ee)))) (q (q (q (w 0x3fc61588ea49dbf 0x2c1a7f9c8b90091 0x53c7864b078762 0x300e1298c029e1b) (w 0x1d5a7fac55d1129 0x93458c47578272 0x3eee1f28fba849b 0x2702500c4671401)) (q (w 0x242c249c18012 0x28865108fd28b0b 0x243a712c67b1c49 0x29544d9490f99a2) (w 0x23be4778c669367 0x2ca481c1d51205 0x3f9c30340b383de 0x319e0d38e268c0f))) (q (q (w 0x13e2713c1c71f6d 0xf447bc4327864e 0x3de60a78f8489f3 0x3a4a04ec1c70139) (w 0x245864e9387a2 0x1360e3804c961b 0x3df271bc1d51c6d 0xef46f44f7d84d2)) (q (w 0x1360a3804c9bd3 0x6325c1c35f1705 0xfc5b042d585aa 0xfa42844f85826e) (w 0x3f9e1fc83e69f6f 0x6727fbc6490cad 0x4fc4914ff981e2 0xebc1d58b4a9247))))) (q (q (q (q (w 0x3d9e0738f669ff7 0xe7401f801505dd 0x2d845158d531476 0x162c2d14ffd878e) (w 0x228440584849fff 0xe661cc8baa9017 0x14bc29481191ad9 0x35b66988ebe9757)) (q (w 0x3b4275fc0730ed1 0x40062bd8eb31666 0x144475985470f01 0x1fd2801c57b0af2) (w 0x3a6431547f5863a 0x2fcc2fc831f0c5e 0xee61dc817a863f 0x21a220bc3b1082d))) (q (q (w 0x6ac79c45f99912 0x2fce18482ee8357 0x3c62644c1ad0f89 0x2a6a74cc19f02fa) (w 0x2fec4445005863e 0xaf43a8500790b2 0x151c42d50098f8a 0x1f140408854a017)) (q (w 0x1e641d2883aa01b 0x402c42648fd91fa 0x28fe1638a3ea017 0xbfe0aa82ff0ba1) (w 0x14fa2e8c1c31551 0x10c25edc53b17b6 0x3b7c2ee44318896 0x6ec2bd4edf8ba6)))) (q (q (q (w 0x22d40a587b08377 0x33ce23f8cf28f63 0x215267eccfd111d 0x80c7d6500f87e2) (w 0x22743ca501183f2 0x3d242ba479589da 0x124441a4f498aee 0x3fa61638fe8a027)) (q (w 0x405622683cf1655 0x2ff4624501788ee 0x31262818d1d0a06 0x35e280cc1c113ed) (w 0x406e2bb857b091e 0x1a7c503826f0d79 0x40761e483c7043a 0xdc402282651205))) (q (q (w 0x10140b3490386e6 0x314136816a82cf 0xf6438686cf0d8a 0xf9c30086ae818b) (w 0xb1460e416b95a2 0x227404d426d8582 0x31c67b8b93021e 0x1f221ecc3b10f82)) (q (w 0x2cf43e4436186c2 0x45c04d809308ca 0xcc3e08c5f018e 0x9b40cf83611e32) (w 0x345a049ceab03da 0xb24136838308ea 0xd9c14488c512be 0x26ac2b889a486c3)))))) (q (q (q (q (q (w 0x34419c83c3077e 0x1ed4385802b021a 0xb6417882f5062e 0x171a232c0c9033e) (w 0x1f2223ac7c31212 0xe0c11a84750cf2 0x1f2c3e28c5908ca 0x39e458883610f86)) (q (w 0x11967558f190126 0x30444ca84ab1cd9 0x11d616481190292 0x18417a8d130835) (w 0x5dc1c2892f02f6 0x32423282c908ea 0xd8475587c1033e 0x24c78c8e791622))) (q (q (w 0xa1c208860888cb 0x9b460e824b00be 0x39e41b0819f08ca 0x1f221b0cf190126) (w 0x34419c44659612 0x182673c846488eb 0x30a43858c570219 0xd9c14488c50176)) (q (w 0x1f04164808d0c12 0x2360648e791622 0x402232c95f08c9 0x31b4651899507b2) (w 0x2b444878a81006a 0xf6606487c10ac6 0x19c43858a811329 0x11941ec8a8f1726)))) (q (q (q (w 0x2c443e080c9011a 0xac5a4408d9cf2 0x9b460e8d290e16 0x39e41b08b11011a) (w 0x67c75580931e32 0x24e80483c8811b 0x12fc3aa81050a11 0x9b60398b36820b)) (q (w 0x24721b0c0711681 0x330c44143d98006 0x16b42d587f31092 0x1196310861f0b16) (w 0x20b40908d3d0f31 0xe4c3ce46099a62 0x205c4f187588d9f 0x6ca44ec18b01ce))) (q (q (w 0x25845e048c5855e 0xd443c0496192fe 0x2d060d4876093c7 0x22225c9ce551031) (w 0x6843d34bc19ab6 0x125431d41a18f8a 0x218c589887e892b 0x187a62fc8871823)) (q (w 0x3b043a64ca38562 0x9f404a82d29987 0x344e11a829284fb 0x1c0a191c3231f19) (w 0x143c71c47038a92 0x1db268bc5791156 0x152470b4d31837e 0x331e2bb857b198e))))) (q (q (q (q (w 0x34f63d581c30ed9 0x1af270bc4010e19 0xd341a78a0d1b7a 0x8f403c8dce9b7b) (w 0x357e0708d5e9cab 0x39b622584530b89 0x39e611082190b45 0x3ed2518c3e11461)) (q (w 0x2b62760c3e71296 0x370256cc78b1286 0x2be418f45638ac6 0xa4c19788d2863f) (w 0x37061ca823f1b6e 0x20ca7c6c1b70ee1 0x15fc40f4fb58afe 0x2d1401383d8a013))) (q (q (w 0x8fc45b43d9854e 0x40867fa8418a03f 0x10364ce840d07cd 0x342c46380ed09c1) (w 0x16ba270c9f30332 0x3ccc167499d8e66 0x1bac12450239b86 0x17dc5628a9aa04b)) (q (w 0x11ec2008574958b 0x6162478579030a 0x1f1223dcea30ba5 0xa92751c7690352) (w 0x124c0dd4cd599aa 0x15140c48e3e8377 0x14242b7850f0256 0x12fc3aa852f0a52)))) (q (q (q (w 0x67c5548eaa9c7f 0x228e2d488a2a04f 0x12fc814c12d0a5d 0x5245cf83caa057) (w 0xaa41a58421125e 0x262c441502d854a 0xd22818c41f205f 0x2f6c244837f004a)) (q (w 0x40ce10782a70cfa 0x19ec817c235205d 0x22341078413054e 0x40b433d9033083e) (w 0x40b633e820f1fda 0x107c1e5834b2065 0x21b43e0898b0352 0x8d47f6876510ea))) (q (q (w 0x83c15282a9054e 0x1d96816867d0826 0x113c1388ba5085d 0x8645f1902d8b1a) (w 0xa54149804303a6 0x39e449b5033861e 0x1904322858f0986 0x8d42e1838305b2)) (q (w 0xe341e5830f2066 0x2eb22e1c3cf0792 0x1f1c3b5903380de 0x170c43987ef206b) (w 0x40d22e1cb9f079e 0x130c5bd5035908e 0x39e411a89370706 0xc3c81bc57f1316)))))))) (q (q (q (q (q (q (q (w 0x40e61e4838d0796 0x40e681c8d6f0f71 0x40d481c875d206d 0xf241c683cb061e) (w 0x2e7c2e187e50d46 0x147c08c814902a6 0xf4c81b90348b87 0x8d42e485cb0b1a)) (q (w 0xf24187838d070e 0x24b435180490796 0x170c5ed8feb083e 0x19f43b280490022) (w 0x1d452e45c388da 0x1d4468b818b031a 0x54c2458b9f0e9e 0x2f6c24281190292))) (q (q (w 0x1d4c3ae87630022 0x177c52285a28e9f 0x107c4c585c50516 0xabc3b5857f0e9e) (w 0x1242e182a91346 0x40ca2e1c67d0eca 0x1f0c0d487e5855e 0x210c43587e70ece)) (q (w 0x1d940248fed0b86 0x634037874e8b87 0x5245cf81190092 0x12ca3a7c43b17b6) (w 0x11ec3e24a459ea6 0xabc47f87cb1c02 0x16543a787510f1e 0x122c5cf894f0ba6)))) (q (q (q (w 0x10ec5ed84850292 0x19f43b280490b86 0x2d44356447b9fda 0x1654405837d11d2) (w 0x12ac2e985dd1522 0x2d5c7a98bdb129e 0x25a22e1c67d0876 0x1d3e474867d101e)) (q (w 0x1d9625584a514b1 0xa41a5820f1fe5 0x321407a802b0226 0x2ee478c88890af6) (w 0x1d944c284ef09ee 0x22cc33e848b1fda 0x12ac25288e91562 0x1d3a277c4a90b86))) (q (q (w 0x12ac2e184ef08fe 0x239a252c4a50952 0x1f040d685790a82 0x12962458fed094a) (w 0x15e44ed85411629 0x21c443e857f035a 0xf9443a886d0f82 0x44c1ae8e0889df)) (q (w 0x13ac80080f50056 0x142c2bc85371a0e 0x9a4232435d8af6 0xac46ad8ca3061e) (w 0x83c02488b91dfe 0x3d4015802903f2 0x135433d8889190a 0x22cc1ae847f0af6))))) (q (q (q (q (w 0x3fb424584ab09de 0x1394087435d8cfa 0x3d40158bb90196 0xd740cf90271e32) (w 0x12ac7f684ef1166 0x15e21aec67d0916 0xd742a08aef1e32 0x12ac25484a509de)) (q (w 0x19f42e18fed0916 0x107c653894886bb 0x24c45ed809b05e2 0x2343e189090f96) (w 0x3aac0d681490056 0x3fb40cf8f171e32 0x11ec1ae867d0b86 0x11fe7718fbe88cb))) (q (q (w 0xbc477182c519d9 0xd2c1c68349070e 0xaa402f83cb0792 0x84012809b012a) (w 0x129633d8487004e 0x12423f89fb1ab5 0x31044c58c0889df 0xa9470d82c5046a)) (q (w 0xbc444484ef054e 0xb141b244f7810e 0x13dc4988349054a 0x121c0138021004a) (w 0x19f425281c70cf6 0xd944c38fdc86cb 0x170c0a48bdb083e 0x119423d835d0cfa)))) (q (q (q (w 0x19ec3f4848486cb 0x21ec81b44a5930e 0x220c2bf89db1096 0x223c2aa8d088e9f) (w 0x1d3a3b2c8810f52 0x22246ad8765061e 0xdfc1bd82a70092 0x11941b287ed09ee)) (q (w 0x10d433e85c30022 0xd74242802107f2 0x19ec001800508f6 0x941a580270692) (w 0x307c68a8f9689ef 0xdee30884ef06f6 0x29544d98ca71f2d 0xa241bd888889df))) (q (q (w 0xa941bc8d1486f7 0x13bc1bd8049054e 0x13dc3e78b9d033e 0x9433d834905e2) (w 0x19f41fc80270042 0xd2c24284350b86 0xc002847b06ba 0x13be47387f486f7)) (q (w 0x121420f837b090d 0xdee002847b06ba 0x393427bcd870091 0xd9425283cb0552) (w 0x170c1ae837b08ca 0x37721b2c0050006 0x1e9c06f818d073a 0x211443787eb0f8a)))))) (q (q (q (q (q (w 0x12408c88b91fae 0x19c13b82a7070e 0xf1c154838d0392 0xdec7f68f190796) (w 0xd947f1800306ba 0x3a12232c67d000a 0x170c2328aad175e 0x19f41b28fe3000a)) (q (w 0x3c6453381c888cb 0x19ec4d987cf19ea 0xdec7f68465130e 0xd94002800306ba) (w 0x83c10682108393 0x11ec002835d0392 0x173c61441c9800a 0x111c6018a53000e))) (q (q (w 0xf6c1fc84a70902 0x253c0e48ccb0006 0xd7611785930cfa 0x8bc1ae867b0b71) (w 0xfe420a8486845f 0x21ca1aec67b0b6e 0x163c2c4885d15b6 0x226c3f2876c86cb)) (q (w 0xdee3e483651132 0x3e444464465925a 0x3e401483e90b42 0x8c4649804908ca) (w 0x19f464a85bd044e 0x724001867b0b52 0x11ee3f287c888cb 0x72433d85a906f5)))) (q (q (q (w 0x119420980490cfa 0x8c40144481925a 0x3e44c385bd044e 0x89e1ae867b0902) (w 0x3e2c43488ff0f3d 0x219467e852c8463 0x107c3b682af0462 0x4f41bf89590bba)) (q (w 0x2aa47f5819f0232 0x12433e894f0392 0x3f3c1bd44818826 0x16f41a4822d0902) (w 0xfe40138021004a 0x300c0248065044e 0x19ec23284131432 0x253c0e4800306ba))) (q (q (w 0x89e11785a90cfa 0x8b60cf8aa91259 0x1db2117cb410f79 0xf2a1aec7c90352) (w 0xdee1a589a3045a 0xa9c152824b0701 0xdee1bd8049041e 0x23aa1aec35d0795)) (q (w 0xc3c1d18867020a 0x1db40d483c91122 0xd74648888d065a 0xdfc1bc8feb1a2a) (w 0x940f682150692 0x247415482d707d2 0x104c152867b0496 0x19f4001820f054e))))) (q (q (q (q (w 0x1212082c37b0392 0xe343568cbb171a 0x3fac09e819f1ab6 0x227c65142d79552) (w 0x1aac23385df088e 0x356a1aec0030d5a 0xd741c683b1173e 0x2c4c3b342d785ae)) (q (w 0xd740d4890886bb 0xe0611784bf0c8a 0x11963de8b130f85 0x1bc42187e71759) (w 0x1d821aec35d1626 0xd743ee883f0fca 0x22421aec38108ca 0x187c34983818cf6))) (q (q (w 0x8c420f84850916 0x4f40cf81191ab6 0xb5c1ae8aa91fd6 0x26840248fc30cb2) (w 0x7240828c5f06ca 0x19ec44642318cfa 0x8c633e823105af 0xd240fc8d130705)) (q (w 0xc012891c86bb 0x119c7ec834888cf 0x724001823105b2 0x328c751423186f6) (w 0x67c2ea8aa90bbe 0xa4c24583c9046a 0x7e41068211071a 0x19f44a7834906ba)))) (q (q (q (w 0xf22108c9a10092 0xd764d0838d045a 0xe1c20f81191f15 0x200c5d544678bba) (w 0x8411944a5883e 0x94c2528edf0912 0x2e7c11784bf08ce 0xdec113819f1d02)) (q (w 0xd741a182f105a6 0x19f44a781050462 0x1bc3e4422f8392 0x8ce11a82950eda) (w 0x219c23387ef2069 0x2684024822f0466 0x8c41ae867b06ca 0x72433e894f020a))) (q (q (w 0x219c233888c845f 0xd741178feb06fe 0x72433e8105129e 0x3f2a117c2310cf6) (w 0x173c30f8383071a 0x1bc3e242538bbe 0x8cc2ea42d38ed2 0x121c244848b04a6)) (q (w 0x84407c80f5004a 0x2684118867b045e 0x253c1bd81050092 0x19ec6cb41058cfa) (w 0x94243848b045a 0x4f47f5421181ea 0x1f942a487c90f56 0x21243b688670fe6))))))) (q (q (q (q (q (q (w 0x8b41b2848b0af2 0x8be33d81c90cfa 0x4643b68d6f0f91 0x8b41e4838d070e) (w 0x88c2e783490902 0x249c16784470cf6 0x18ac154827f08ba 0x84411784850c62)) (q (w 0x89c0e480030092 0xbc46764211820a 0x92c1e5834b0692 0xa9416382a9054e) (w 0xc48e8025041e 0x844209822d0392 0xf2a082c67b020a 0x17443d542119342))) (q (q (w 0x319c2a487c9044f 0x7242bb810510ce 0x8be64290270f16 0x6963c581a50f91) (w 0x1f243aa850d1c7d 0x212444688670fe6 0x121420f823190ee 0x32cc255848707d2)) (q (w 0x8bc33e81c9020a 0x2b542788fe68467 0x88c46f835b0052 0x26c13e82d103de) (w 0x8c2129c02b01ea 0xb44111802907d2 0x121420f8cb301ea 0xac11981c90cfa)))) (q (q (q (w 0x340a111c22f020a 0xe34242822304e6 0x32cc0e482a90792 0x8cc12981c7033e) (w 0x1212111c22f020a 0x9dc1c342319942 0x88c04b82310502 0x72412981c702b6)) (q (w 0x41401582331966 0xc3c594415b845e 0xac46ad88b90c42 0x328a111c32d1112) (w 0x22241118d5b04e2 0x32cc0ad848b1eb6 0x41411781030466 0xd641a4415b8092))) (q (q (w 0x33b2111ce9719f2 0x8bc07a822303ea 0xa9c71082a51c36 0x19ec082815b041e) (w 0x3acc5e6874c820b 0x396a0adcecf0a22 0x13b4047422f86b2 0x25445980cb021e)) (q (w 0x17e5a4805f04f6 0x146a087c67d0609 0xd6c01480cb07f2 0x17c003820d11be) (w 0x2aa478c8f17045e 0x19ec0cf822d0056 0x43c1a4405f81ea 0x8360018bb2821f))))) (q (q (q (q (w 0xc61fc80310839 0x384202fc05f204d 0xb0c14f422d8006 0x284a117c20f0496) (w 0x185c513423187d2 0x26c2119cabd0af2 0xa0c2ea425383da 0x9f65108ce684ef)) (q (w 0xcc440d88151009 0xae418481d50146 0xf1c1ba83730316 0x1cf213fc395157a) (w 0x29aa140c13b0272 0xa0e64d8f7904aa 0x264a14fc2bd0ecd 0x33c43f342d18916))) (q (q (w 0x3bea178c1d503b2 0x30145af86390e8a 0x27ac2f082db0b8e 0x391430e4305872a) (w 0x171c60283050c72 0xe544f584e305b6 0xb6e2f08a2708a2 0x114416d840714dd)) (q (w 0x234c4d5861d069e 0x289c1ca89eb09c6 0x36ac02442db8bc2 0xaa46b48198860b) (w 0x20e41b681191b56 0x362a1a1ce610f92 0xd660c7818b00d6 0xa521adc14f0e45)))) (q (q (q (w 0x19ec411435d9a6a 0x95c13e437b911a 0x104e647857684fb 0x23cc659835b0331) (w 0x10766e28eb686b7 0x119e6078b3f0e45 0x15846834481918e 0xebc30186ae894b)) (q (w 0x19ec7ca882289db 0x13c64468789101a 0x15ec2a1848f0e19 0x146e7b785130aee) (w 0xd5615683550795 0x5f20dcc1b91235 0x5f60e38149138a 0x142c04a8175022d))) (q (q (w 0x2bbc2bb88b3006a 0x33040be85410ab6 0x1ad204ac149038e 0xd3c35e82d50236) (w 0x5f60e48fe082eb 0x7264598fbb1119 0xe840ba817d1045 0x13c443a80950f52)) (q (w 0xc3c1c6834b0c22 0x1ec03a88b91ab6 0x211c5d6808110ae 0x21cc3f78e810562) (w 0x21d40e4417d901a 0x20347408d5b071a 0x62c795810a8393 0x3c8c10c86bd1b16)))))) (q (q (q (q (q (w 0x223c0e48b571102 0x5f441b8391072a 0x1d445c8d5b061e 0x2eb4040885700f6) (w 0x1fbc74082b1108e 0x23420bec80d10e6 0x3c8c51682190666 0x229440688731102)) (q (w 0x328a0e4ce81106e 0x1ce447688930936 0x150c0528dbb0d6a 0x121420f8a330a5e) (w 0x229409681c90b7e 0xc3c28a88370722 0x1ec03a88b91ab6 0x211c5d6808110ae))) (q (q (w 0x21cc3f78e810562 0x8646bb41c9901a 0x14ba16ac6eb03c6 0x1b042dbc18b014a) (w 0x121420f82d5142a 0x49c73142d58b7e 0x18722dcc8651d02 0x152409082930b82)) (q (w 0x78c1d382190442 0x356c18782d51102 0x215c03d80751172 0xac44238bad0102) (w 0x203443987ef1d02 0x7260e483670dfe 0x26c01880c718b5 0x15dc01a850b022e)))) (q (q (q (w 0x16c26a854307ce 0x16a46b3870d00c2 0x328c30e81c70936 0x98c1d082710f52) (w 0x13c443a8873108e 0xac428a8d5b0c22 0x3a0440688b90696 0x72449a8a0a85ab)) (q (w 0x1b0c432851505aa 0x16e46dd807b00ea 0x2eb4040885702fa 0x21cc74082b1108e) (w 0x23b20e4c7ef101a 0x18842bd84d50812 0x1ad40e4848b1166 0x1ec42b817d0b72))) (q (q (w 0x14545d6808100ea 0x21cc42387ef0562 0x5f6740880d10ea 0x24020e4c1270b6d) (w 0x32c066888d1c4a 0x261c23f83e716b6 0x2d5c21a87230056 0x27c0e488651e6a)) (q (w 0x121420f848710ea 0x13c40be88870956 0xf241c683cb0696 0x2202066c50b1d02) (w 0x2545ab88371306 0x151422b87a910ca 0x21cc42388ed1c72 0xd2c278880d10ea))))) (q (q (q (q (w 0x3a041e4838d0796 0x33435a86c30a1e 0x107c2bc857b09ba 0x5f444384ab090a) (w 0x211c5d6807b00ea 0x203443987ef1d02 0x8ac34c888e812b 0xf5c229888d0cbe)) (q (w 0x142c202856d0942 0xdea16ac46d110e 0x1d0c38a82d51426 0x21c0c18dbb0d6a) (w 0x221c255848707d2 0xf2c1e4830f02fa 0x211c5d6807b00ea 0x203443987ef1d02))) (q (q (w 0x37c2834095812a 0x121c1f48095019a 0x2560be88870956 0x643d48bb9106d) (w 0x2204000807516aa 0x131c5ab871b0e3a 0x21cc42387ef10ca 0x6625a8e81101a)) (q (w 0x18bc1468a9d1101 0x148c447818d1b86 0x39426c80190a8e 0x284c283850301be) (w 0xfa4242841f101a 0x15dc2a082a9090e 0x16c22340199d02 0x18bc0e386010132)))) (q (q (q (w 0x152444787a91b86 0x12ac242851f0a8e 0x12ac00c40cd89e2 0x6604a817d110e) (w 0x2db42d4867b1f71 0x2d5c440888d0456 0x121c1f48485101a 0xe2216ac50b0956)) (q (w 0xea417a862f0b9e 0x16c3918c09088e 0x264015803300c2 0x1ea40e38dc90136) (w 0x14b441b81190242 0xb5443280cd1466 0x107c04a82a90032 0x12ac0c184f1090a))) (q (q (w 0x223200cc17d110e 0xaa443a809d167a 0x21cc3f78847175a 0x2034040818d0232) (w 0x215c2bd848b09e2 0x3a042bb85410032 0x444797817a8067 0x3360e38994812b)) (q (w 0x334391805b0131 0xcc04a80c700b7 0x15ec2bb848b0a82 0x2eb41548bf901a2) (w 0x46443987ef108e 0x6442b8081031a 0x13c40e38e81101a 0x32c540805a8067))))))))) (q (q (q (q (q (q (q (q (w 0x16e0e38875018e 0x29842b384d50e19 0x614447838d091a 0x2bbc56883c70af2) (w 0x44404a834b0a82 0xcc285805b18da 0x221c2788875038e 0xaa45fc80d102fa)) (q (w 0x1fbc4238bad055a 0x2040c6811910e6 0x3a04406801910ae 0x30c1ce80588067) (w 0x1c3471c8a350d8e 0x123468286c10d6a 0x353c23c83ff0036 0x47405082ab0102))) (q (q (w 0x1a7426f80c480b3 0x293202dca07074a 0x16c44788e91e7e 0x15dc2bc8185091a) (w 0x14ec29f854109ce 0x219441b8059083e 0xcc3d481211d3e 0xaa415681190142)) (q (w 0x2045fc8bad031a 0x211c3f7801910ae 0x40c406887510e6 0x221c04384f11d02) (w 0x1fbc3f2401982fa 0x1dac7408873108e 0x1aba00cc80d0032 0x17dc6e1902304f6)))) (q (q (q (w 0x408c5cc86728067 0x16e20f89e880b3 0x1aba04ace810791 0x122c74085f71486) (w 0x15044c68ca28133 0x203404c88870af2 0x22ba04cc48b1d02 0x188465184090442)) (q (w 0x208c7838f228187 0x704406834f0432 0x31627880190f8e 0x1be4791820306ad) (w 0x1fbc37e86df06ce 0x2034278810310e6 0x3163d480c5061e 0x3141c88d73106d))) (q (q (w 0x15e42a487a90382 0x2541c680991236 0x13c4740880d055e 0x223c24580190f8e) (w 0x39fc7c08f7e8133 0x1f1c2788cb3038a 0x36b43d440c58032 0x3a0404c876b018a)) (q (w 0x32cc23340998916 0x643e384f1038a 0x1f1c24084f08197 0x33604c88650032) (w 0x20dc04a8d2306b9 0x32c3b582af118a 0x1ea4406809910ca 0x643e380cd0382))))) (q (q (q (q (w 0x3e040ce417d89e2 0x15040a986e5030b 0x3a0404a85791202 0x32c3b582af0916) (w 0x704406809910ca 0x13c400c87c7019a 0x7046b9409582fa 0xe9441b87a90133)) (q (w 0x643e384f1072a 0x5f647d876a819b 0xb56740880d018a 0x3a0416a8b330f51) (w 0x3daa1aec0950916 0x1ea40e08579165a 0xd741ca83a5106e 0x3a04278848b012a))) (q (q (w 0xf2204ac0190f8e 0xb521aece81019a 0x32c0be42d5819a 0x334740880d02fb) (w 0x2ccc0b383c6874f 0x48c1ebc555140a 0x1dac0e2835b106e 0xe9c432835d055e)) (q (w 0x1fbc06682d50f52 0x3a044068873108e 0x33600c87c709e2 0xd6c3d48321106d) (w 0x1dac44081c5018a 0x13c415482af1b86 0x223c04a80190f8e 0x356c4438865019a)))) (q (q (q (w 0x3a041e4880d1d02 0x23a42d8805885ab 0xb52190c03311ae 0x5f6740880d02fa) (w 0x28bc21d826d10ad 0x127c1c6888d1f76 0x2544478321110e 0x2034066817d10ea)) (q (w 0x15e42a080cb0ed6 0x223c1908887093e 0x3a040668875012a 0x223a16ac0cb0ed6) (w 0x5f41c680cd131a 0x137406143218a82 0x127c28a8a87137a 0x2a62061c91b055e))) (q (q (w 0x2c8a1aec2210812 0x1abc300800b1f76 0x15ec2a0850b111a 0x221c1c680950af2) (w 0x5f448d830f0186 0x32c3b582d51102 0x211c439880d1d02 0x2e066888f0fde)) (q (w 0x7047c088f51201 0x2c75d84811b12 0x643e384f10196 0x612005c17d012a) (w 0x1f1c27883871e06 0x5f41c680950032 0x12142a4896c8187 0x30c08c813d0f52)))))) (q (q (q (q (q (w 0x219404a80190f8e 0x2fb439140c38016 0x32e0e088c71c3e 0x1f1c27880c31202) (w 0x2402061c17d0032 0x13c40e280c506b6 0x660be80190f8e 0x215c75d8d3518dd)) (q (w 0x2c406801910ca 0x162005c8810186 0x16646b8c650d02 0x127c2bc83211945) (w 0x1dac0058059110e 0x223c0be838d0032 0x20347408095019a 0x15e42a08c9c8017))) (q (q (w 0xe3400cc2bd093e 0x221c02cc76b1d02 0xd6c73f8900812b 0x2544f981c51f02) (w 0x39fc52d8900812b 0x36a441140c3871a 0x30c3918ce318c6 0x2c0cc819b016a)) (q (w 0x292c41140c59d02 0x221c15e80f9019b 0x3dc066417d8ed6 0x221c15e817d0e46) (w 0x314740819b0ed6 0x2402062c0950f12 0xe340628a5b17da 0x30c00c876a818b)))) (q (q (q (w 0x667408887071a 0x16648081c300b1 0x332061c0c5110e 0x2b940a58723041e) (w 0xa8c15382a90186 0x1e24740838d0016 0x16412b8019012a 0x6606288870016)) (q (w 0x28ba02cc231090d 0x22f443285611f76 0x24041bd8e81111a 0xe340058c55106e) (w 0x2564a780190f8e 0x10ec8088af10d5d 0xdac432833d0ac2 0x2b9441b8901117a))) (q (q (w 0x208c0738a2b0232 0x2c44680950cf6 0x643e3838d1d02 0x2561b583388033) (w 0x1c8c5d4814b08a9 0x30e0058c570016 0x6ec4438f3d0ed5 0x316005885717f6)) (q (w 0x323c0628b7f1279 0x3e043c48e810046 0x33679e81ce818b 0x323c0688e811549) (w 0x3e0c0cc417d9f02 0x6ec432876b0a92 0x5f442b89c10aee 0x314391814b191e))))) (q (q (q (q (w 0x3a047c080c30f12 0x21d400182828187 0x30e061814f0016 0x402062ce811215) (w 0x5f606180030012 0xa9c0be83411e11 0x95474082a30552 0x30c3e380c50016)) (q (w 0x2ea478440c581a2 0xa8c15382a90046 0x344005818b0232 0x71c035876a82fb) (w 0x117c0bc8c8f13ba 0x111c2f389cb08b6 0x1fbc2428ddf083e 0x63c01f888110e6))) (q (q (w 0x282c52084050916 0x62c43281210f52 0x277456141799d02 0x5e442b807d1ede) (w 0x29045058547080a 0x220443987ef10ca 0x3a040c5818f007e 0x1c5c03584a082f3)) (q (w 0x137c38686e10d86 0x1a744d284050bce 0xe342bb85790b92 0x102c64d8541083e) (w 0x5e44e0896b08da 0x21d443988470fde 0x5f411a88810016 0x2b405c80b5013e)))) (q (q (q (w 0x63c01f80c50e46 0x30c3e380d10316 0x185c2e4406b9d02 0x150420f88870af2) (w 0x21944b5853f1b46 0xf243d482a90242 0x223c64d838d0762 0x2d405c818b00d6)) (q (w 0x34400588750e46 0x3140be82351102 0x1ae74080c30f8e 0x3aec56e82c9110d) (w 0x15e4245893d10ae 0x2c9a056ce810016 0x14ec20f85c90bbe 0x62c08c80ad0a82))) (q (q (w 0x5f411a888101a2 0x3a0406187c7018a 0x2c0358c630552 0x123c1f68c3c82f3) (w 0x150c42b86b511da 0x219448e81270a8a 0x220443988470fde 0x8c634b83c8830b)) (q (w 0x14ec447841f0b92 0xfc2a0818502f2 0x62c0c780ad0232 0x440128c630552) (w 0x2204068800b00d6 0x1f1c062817d046a 0x1152035ce810186 0x315c3918ba9016a))))))) (q (q (q (q (q (q (w 0x1ae00580c500d6 0x257a056c4911665 0x258a061c3c90552 0x3cfc4d440c59b46) (w 0x2b8c477862e82f3 0x616290847682fb 0x64626080df0321 0xa0e5fd84911c1d)) (q (w 0x323a16ac1b71b59 0x351c42b43218196 0x1f40e486c28683 0x385c2138c6f00ee) (w 0x15448e435b987a 0x15464a43a78912 0x9c233c3fb0d6e 0x215c28f82a5074e))) (q (q (w 0xc843e3888106b6 0x13742a285490f52 0x21cc740857b0af2 0xa8c00587ef108e) (w 0x641ba435b8016 0x8d412b8837025a 0x1f1c1ad82a30016 0x18442bd800b0642)) (q (w 0x15243d48547111e 0x2a190ce810af2 0x2ebc151435b8546 0x3f94059853888ff) (w 0xd6c13a8f9b1812 0x2ac4336847f0d5e 0x22346478b4d14b2 0x15042bd800b10ea)))) (q (q (q (w 0x21943088e810af2 0xf747e2435b8642 0x215c524841f145e 0x150443a888d06b6) (w 0x21943088e810af2 0xc4c1e3435b8642 0x2d7c53089eb08ff 0x15ec2048d790903)) (q (w 0x2abc10f88470af2 0x22041ad888f1356 0xd6e3f788731d02 0x257c0f18397106d) (w 0x87c30a869b04d6 0xe5e00588730fde 0x223c74082310c3d 0x1a5423f8b688463))) (q (q (w 0x15ec26e8231072e 0x211c6b8855106b6 0x223c4398e810af2 0x35844af88368463) (w 0x3a0414483c70612 0x9bc5af800b0b7e 0x8c430d86210d2e 0x1fbc6b88d790dd6)) (q (w 0x3a042bc8873108e 0x15ec287888f06b6 0x22cc5ab42319d02 0x1a34524866b10ae) (w 0x186c49a85a9089a 0xd342f9876b0d8a 0xadc15d82bd0696 0x211c3f783c9078e))))) (q (q (q (q (w 0x16fc285887510e6 0x223433d88230d1e 0x15ec2bc84dd0a1e 0xd6c11880191d02) (w 0x8c6308832110ca 0xc8661d868112c5 0xfa41f8895510ad 0x1c9c39881f7146e)) (q (w 0x223c2a38d7110ca 0x211c287888d0642 0x15e42a0857b10e6 0x16fc11888871d02) (w 0x16943358d008643 0x107c7ce81f9145e 0x11dc15182a512ee 0x323c3f183f110ca))) (q (q (w 0x142c43a888d044a 0x3a042bc85410af6 0x22040058231110e 0x362c177435b8642) (w 0x354c19e80110612 0xfc15281f90426 0x1f1c67280e71456 0x143c41180cb11da)) (q (w 0x211c3f7867b191e 0x325c740800b10e6 0x8c4443857b09ba 0x2ccc3d485510642) (w 0x3a042bc835b111e 0x3dd46044231911a 0x1ab42ef866d0c3e 0x394444786af172a)))) (q (q (q (w 0x19ec2878823069e 0x2c43988470fde 0xf2c1c682a90a82 0x8c4154888d0792) (w 0x8c6740857b0af2 0x1784440894f04f9 0x211c443851516d6 0x2af441b800b10e6)) (q (w 0x15b42028e81111e 0x12643b543218462 0x29840888935038e 0x208c604834f0192) (w 0x3fa4209867b0822 0x21cc42387ef0642 0xf2c1a5848b0016 0x1ac1e483a50f52))) (q (q (w 0x3a044478abd106e 0x2234118856d0a16 0xe1c6ba888080d7 0x341c0a4841f15ca) (w 0x15dc43285410d2e 0x1ea441b806b1416 0x2c44783a5157a 0x1ae74083c9071a)) (q (w 0x1daa190c34f06f5 0x127c22e88571152 0x221c00c860b0922 0x2adc3578c091fd2) (w 0x661c6848b0016 0xc8437e8263111a 0x8c443987ef02c6 0x3a041e583c9061e)))))) (q (q (q (q (q (w 0xc8603583670d1e 0x6435782791c49 0xf241c6888d156e 0x3a042bb854100d6) (w 0x16442b40198462 0x1e2406587c7119a 0x1fbc33d882318fa 0x8c42458873108e)) (q (w 0xf2400c8901106e 0x24d200cc88d1d02 0x233411288870a2a 0x1e2436280cb0f8e) (w 0x208c63e834f111a 0x20dc480839105ae 0xc3c43988470fde 0x1ac74083cb0792))) (q (q (w 0xd0202cc0190a16 0x4645728881192a 0x99c13888651456 0x1bf42b08ad10f8e) (w 0x58c1908b110196 0x2c43a88730fde 0x1a3c1e4830f071a 0xd3c035805906ce)) (q (w 0x31f43c48e810796 0x89444340599046 0x1b1449a848d092e 0x223402c87a90742) (w 0x211c3f78823069e 0xf24187823110e6 0x642858e810796 0x2e0200cc2d700d6)))) (q (q (q (w 0x169202cc48b0922 0x1641f4806b999e 0xaa4667800a80b3 0x23042d240cb8032) (w 0x122c31885a90196 0x272400c82a90462 0x122c31885a900d6 0x2c00c82a90462)) (q (w 0x221c30c805880d7 0x2c00c82a900d6 0x2e5c243400b8462 0x5e46e14019854a) (w 0x1ae4a785dc80b3 0xf1a00cc0190c61 0xa8a04ac18b012a 0x3dc41c340cb8c4a))) (q (q (w 0x171c20f82350a76 0x19120bcc5e113b6 0x1ad438282e1097a 0x17d456987350e6e) (w 0x5c137821f0c2a 0xa6414984030086 0x15fc2e5844f197e 0x9e67c2818a8463)) (q (w 0x77216bc7430dd9 0x11da170c13b0272 0x142428785731896 0x388a190c3f1163e) (w 0x1fc53c43418ade 0x14342b78529139a 0x2f121adc50f0ae6 0x1514476437b9b7a))))) (q (q (q (q (w 0x2841a043978a86 0xfc4514835b0a12 0x2cdc03f83208683 0xd061a0857309fa) (w 0x312a0c2c1850ae9 0x38ec23e84270362 0x12342b888ed0dc6 0x12dc25f8185091e)) (q (w 0x44190418587e2 0x4e40cd877701a2 0x1e0c3ba8bed0332 0x6c60cf8eab1f1a) (w 0x4c40fd83c106e9 0x2b22190c079047a 0x6c1f586b5072e 0xc841ad85050a06))) (q (q (w 0xc84097852a8643 0xd6e33c800a8643 0x3e2c00586790f15 0x1ddc0128489083e) (w 0x2cbc0cd81190272 0x3e340d8877f1cfe 0x6c60cf8e691d56 0xb945e2828b06e1)) (q (w 0x3aac0cf89f687d7 0x6c60d887811f1a 0xb9475c8a750c85 0x1d6403888168827) (w 0x1db4038885888ff 0x12f6709876c896f 0x13063c380db1041 0x13564de8edd0aed)))) (q (q (q (w 0x62c0c7811f1d59 0x374a26cc18f1c0e 0x24cc1b844e787d2 0x140e31e835a89e3) (w 0x2a2b3c54112c1 0xe3406145758c8e 0x240028cd90176 0x52c3e48c7b02aa)) (q (w 0x28ac41240c38282 0x399c39e81050b6f 0xe346ce45b98232 0x17064a88ae48b7b) (w 0x39e467f8c0b0b95 0x220c63f857f07d2 0x19d439e803d0b82 0x253c1e583c9061e))) (q (q (w 0xa9c15481f9041e 0xa241b388770546 0xf62de8d0f0016 0x16f41c182d90679) (w 0xa9c0fc803d104a 0x16f6073833c807b 0x1f2463d80e70079 0x33b4412819d075a)) (q (w 0xe2c53d82f91752 0x1400480c30176 0x25d4676403d92f2 0x30e4bc8a7b070e) (w 0x33b41d48c7b0b71 0xf4151897904f6 0x170e01e85b88b83 0x8c00f810d0349)))))))) (q (q (q (q (q (q (w 0x67c63d8b110e7a 0x33b418b831b0b86 0xe0c153818312f2 0x69601e80c30b82) (w 0xb043b681a90b71 0xf406182a3034a 0x219c5df819a807b 0x8c01387ab090e)) (q (w 0xbb409e8153054e 0xf6061803d0f92 0xfd43828b7d1879 0x172c1228c070dd2) (w 0x2dd400541a5884e 0x22fc0d083c88353 0x2a2429542a3906a 0x2040c642c186e6))) (q (q (w 0x170606d81b08b73 0x6422e1c26f15bd 0xd344814191824e 0x34ba305c21d05ca) (w 0x215230dcf4d00e6 0x19f400546259d7e 0xbde17b800a8c8f 0x2a334c6690015)) (q (w 0x195c00546678cce 0x19d6467800a8caf 0x2a326c64d0015 0x194400546558caa) (w 0xc0e31a83028ca3 0x2a332c6650015 0x18d426844c98992 0x134e31a84d289a3)))) (q (q (q (w 0x2a266c4cd0015 0x193c00546538ca6 0x19e631a867e8c9f 0xc02325c64b0015) (w 0x18d44c243018c6a 0x19fe31a894e8cfb 0x2a340c6351581 0x18d45914693947a)) (q (w 0x1b8631a8a2e8d8f 0x2a372c6351129 0x2f7400546f99412 0x1c5631a89b48dff) (w 0x19ca38bcb910015 0x311c00546738c6a 0x1c7631a8c1e8e37 0x2802391c63519c1))) (q (q (w 0x18d47fa47278c6a 0x1d3e7a7800a8e9b 0x2a3b2cf510015 0x18d4590476b936e) (w 0x1e2631a8f9e8eef 0x2e8a3d4c6351599 0x192400547c78c6a 0x16162c2800a8c93)) (q (w 0x2c323f4ca650015 0x18d45a647ed8c6a 0x2ce31a80b28fdf 0x3e62303c6350c0d) (w 0x18d47f147f58c6a 0x203e31a8b0e901b 0x2a3d9c6350f65 0x18d461548239fee))))) (q (q (q (q (w 0x211e31a8bda906f 0x2a20bc4170015 0x158c00542ff85fe 0xd9631a83648017) (w 0x29fa2b1c6351d79 0x18d4810484b8c6a 0x1ae31a806a90af 0x22da0c3c635030d)) (q (w 0x102438481e304d2 0x1fcc651862108ae 0x102615888771092 0x1eaa22bc8bf1069) (w 0x7ac49046359de6 0x1c5c7ab838690cb 0xe6c6ca837490e7 0x2d121cdc1230a96))) (q (q (w 0x32a22a5c00304b2 0x7d435786ad0c02 0x21d65f188528c03 0x21f6091839306e9) (w 0x190a440cc7f1065 0x221e16f8db7062a 0x22364198e9d1025 0x15da447c49b1b41)) (q (w 0x1d046d348959872 0x20d45fd882a9133 0x227e5fd88169137 0x22a63c38c751041) (w 0x32d2457c2e50215 0x172a45fc7970a16 0x40242e248c1846a 0x40244c848c5883e)))) (q (q (q (w 0x1b841f3841f17e2 0x233e40f87ef103a 0x26ec4b485df1189 0x207c46783dd09ca) (w 0x231640e87ef081a 0x205c40d90091669 0x1f363e68418919f 0x123c3848731119d)) (q (w 0x205440d88c5102e 0x20943e6854f0aa6 0x142c2bd848b1042 0x15043cb85491032) (w 0x185c59347cd903a 0x402420f85c50bbe 0x207455883dd0dc2 0x209440f87ef0c22))) (q (q (w 0x2fec40b87ef081a 0x142c40e857b0f9a 0x1e5c2a488190a82 0x1b823e6c797036e) (w 0x10e61f084390aba 0x1f342858ac70f2d 0x157445f88268abb 0x69c69f8fa68abb)) (q (w 0x15740a4850b0ef6 0x134422f89d4834f 0x145c4e3855f16c6 0x69c4128b3d0a32) (w 0x69e2ae881d0292 0x1ad40958dbf0319 0x15ec2bb83ff072e 0x117e10d80df01ca)))))) (q (q (q (q (w 0x1f4440d8aab035a 0x20643da850b102a 0x2064633877a8a2f 0x1ed40d385168f9b) (w 0x22fe73f8cac834f 0x1e5a462ccb302d1 0x231450b48cf836e 0x2acc6dc88cf1eba)) (q (w 0x233e1c68e2e918b 0x204c46288d5104d 0x1fec0b087b491a3 0x23ee348857891bf) (w 0x15e42bb849b16d5 0x101c1108e509203 0x145430e89010c3e 0x120a480c3c90796))) (q (q (w 0x1de45cb860d08ba 0x242615284ab1a9a 0x11ea1a1c34306e1 0x1db418888391886) (w 0x212443b87f30f56 0x3a5c13d86d50092 0x7c415482cb0586 0x2b8c2b081f303d6)) (q (w 0x11ee0f988e90c06 0x11ec357827b1cbd 0x2fc223dc35b0c06 0x350a485c5790916) (w 0xaa4161804900e6 0x150448588e89243 0x18ca485c60303e6 0x1b544854633895e)))) (q (q (q (w 0x7cc47485b10c66 0x1902485c5610c06 0x3ed465f83c7065e 0x46429e49499066) (w 0x253e172897f0c86 0x11644a786d51291 0x196453e8b990c0a 0x25642d88ab50b52)) (q (w 0x1abc1c682750cfe 0x19ac23d84ed0c06 0x18b448589cf03e6 0x180c48586af04f6) (w 0xb94730837088b3 0x19fc5d387231072 0x116433983af071a 0x6dc3d5445988f6))) (q (w 0x242e1da867288f7 0x25260f883af0e39 0x253e69882cb1cbd 0xb2c02e89ad050d) (w 0x6dc3cc405d8c06 0xc841a08184850f 0x6dc3c887a10f36 0x1859e86)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1139527816330846322),(6,1026919682631073939),(7,657604719695413264),(12,8892267506062165672111),(24,70125667467950870095929479),(25,76473450479735695975235728),(28,455612715245090992391564951686),(30,1117006519592149162),(36,1425454),(37,774704908217745549),(38,596756015787733446905841197195),(39,14026506272),(44,9335137998015148032176),(45,111608819572762),(46,626470504595789182928661127307),(47,113811735502881),(49,1080947483117223969),(53,129206173646963),(54,43985766850567),(66,136355549470854),(70,6899870500373311791134),(71,66498631664601462463430801),(73,8855148803290573307934),(74,2176968032515577339926),(76,102815008792729),(78,4462667441652123926058495919726737),(86,563012081130143773),(87,134700644655253),(89,9187428918740993122419),(93,103366643761299),(94,120960977551507),(97,1116995523670524058),(98,626471413245788026278073835696),(101,1085497817961980074),(102,8892118864733064626328),(105,129207314800774),(119,1117012566637494406),(125,100066162573463),(127,125359158403279),(130,113812004331655),(133,481917599077490714),(135,56221839838157080735432850),(153,1338782645162543749576811622776838),(155,1825580289944514897476308764278790),(172,837756402579759239),(173,76169189509143372130279456),(174,981886983952629915),(175,7822338331537795268742),(176,100067303481398),(179,1115162498626862554142646482961081441754259482),(180,6715331001493094449206),(181,76473450448206100000374941),(186,9135121235503213904583370902473616718025063481350),(188,66195588399807584363438178),(190,1139543212715114672),(192,129758143275051),(194,539789008629947496766235861025),(195,626472622134709627167687671923),(200,50033080918035),(201,716157013416132753),(208,1080950782457413665),(210,9774907370316149302022174405374111855345433460746),(211,65591125616120303815909430),(212,842266599142613106),(213,50582836731921),(216,10200817688),(217,32438814482449),(218,16107626608),(220,30789479899153),(221,48383813427217),(228,409868250168680467),(232,80273610948643),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209395299),(253,2028404386284037909953523109478414),(262,1053944579668435079),(264,1080959577744670752),(265,100066833784966),(269,63228026224662),(273,37886791143605540932545076570524688534),(274,1139547611097399374),(275,9150409306712652701724),(277,9335174030109896728734),(278,102816552444043),(279,8892172917275381571719),(280,168799163856272482235711170389340238168098),(281,563012082002780192),(290,10994520702001000833034),(291,10994736874783114616842),(292,10994736881380184383498),(294,132502896615563),(295,1085496717980590253),(297,131953543487632),(302,76473450479738993033724076),(303,1053937981860438154),(304,1053944578930204810),(310,43985767096337),(315,9298240006267967348906),(316,122512619399019013095934789474911831343110),(318,9298240006267967332527),(319,450647957179610338971116322833),(320,1116980129299652742),(321,508950190749835278),(322,138554573168781),(323,102265050841121),(335,1053921485226065969),(336,96768768655403),(337,8855274911783164182576),(351,2271877479334687806636249575604240),(352,37783175028475312430604314),(360,132498466873425),(361,8855148803294063091727),(362,6107562013),(363,14905527721139607601234),(365,20771479611373917140677596261791432738),(368,770202957992124550),(373,11289668611578937106450),(374,1116995522596659334),(375,282270278373146871828672757766),(376,128648968003619),(379,102816485367922),(381,62126433763345),(382,936862529664802904),(383,9003069574291767058546),(384,837769598330101875),(385,819754100241612915),(386,11811536939),(392,32438814507037),(398,139102986346675),(399,72846451628441024945823924),(401,139102986379445),(403,544759813944144032382082695302),(404,824246153117777944),(405,9335174030106943537182),(417,614088988508455115993230065691),(418,842273747041992855),(419,100616522424474),(426,25841274978329),(428,963137300016918435932225585169),(429,2039922),(430,277330306792439746886575341625),(432,47153419983081675790999567),(433,1121522215793639576),(434,14630674533),(445,960676230792383571270142574626),(448,16912932988),(459,14315123812294747291714),(460,563013732276854829),(461,563008783400787997),(467,1053962173465280683),(476,623988277582909994478114914452),(491,2535548808413805732673688350990362),(492,8634058125026505646250),(501,34758831188952601950822447),(503,6980124745),(505,2332724720236450689190755142156294),(516,41208360011901353704756404131914440744),(517,1026941125456904346),(518,8670996655769617293516),(520,132503701938349),(521,66499000275189672045895722),(523,9334894770645156020338),(524,9335137998015148269772),(525,564567458592767445992035500180),(526,71032804635591001771557038),(528,8412557572458780418214),(535,12175256455500821782538),(536,262473514573408822846990909450),(537,12175328519691929477130),(539,129206509478033),(540,1139539913039519859),(545,995415378242396298),(554,1058448728716075162),(555,1080966175620202557),(556,1139543211574140983),(559,2332724719934108517790560037371935),(561,1058470171273437386),(562,8634058098083973447710),(563,8634058125027646464134),(565,1819518574713471015),(570,83016886444082),(573,16644276257),(575,7600878292668978028559),(576,8295815047059457006195102043095072),(586,62129655373841),(594,1139531115805499549),(598,76473450479738995181224081),(600,995410430440046736),(603,1117005966949474319),(606,1117024658647646240),(608,1080963976328511511),(611,12470512453668838203410),(612,120410819158130),(614,120410684416114),(616,116562393710707),(617,119860928594035),(618,8043483056851655524384),(620,56220806644775441016283158),(624,8892118861434395500689),(627,114363101438023),(630,1139543211641364653),(631,1139531664017686696),(632,16616688734915927820970547124394606598),(634,9335137998015013953709),(635,100617126207534),(636,2028471242300489109506482273075206),(641,136895842115635),(649,15052993573043099418649),(650,62127574745120),(651,8043757797322666172470),(653,123314123359377918959812633),(670,990912328102002771),(677,129204831510667),(686,977381185167450166),(689,1103484175300837491),(691,76468801260647045581430810),(693,9298145413631751454874),(698,16443531378),(704,76473708738656327737770163),(705,1917155),(706,8634062628074497925234),(719,10671570967),(727,1621357445551554600),(731,1116992765293748250),(732,355810211233259546),(733,131957033337000),(734,30239925518367),(736,83566574968855),(737,277331515939561726011110653986),(742,132506923425997),(744,824246153520488583),(748,1058448728715944075),(749,1062978719843696715),(757,2535581007851665260734022372622370),(758,15636938790),(760,13429734148749316948012),(761,307042076882487431396084695084),(762,13429788193594314162220),(764,9298212975317508284491),(765,616566986015657720641381187614),(766,63228026150934),(768,9335137989766931775669),(770,1121528812594897041),(771,72544293987523164351414387),(772,8043618172539943247899),(773,2332739577933629964770504813715502),(774,1135037413930401964),(775,100066162573335),(781,7600878292668508332047),(785,8634058098081557733406),(786,8855364976076176875535),(793,8892393620596902437009),(794,136354072854621),(795,63226616471571),(797,62129655382033),(803,1499250),(804,1103502317779632242),(805,16443138162),(806,134705409581170),(807,134704335839346),(808,15235178610),(809,14161436786),(810,124808731189362),(811,1099002567986659442),(815,1675403390463148084),(816,1675407238955171892),(817,481935743771074586),(818,139104664330354),(819,139104664068210),(820,134704470073458),(825,9335169526508390031475),(826,842271545871089778),(827,132503030833198),(828,16644489331),(830,134704335569011),(831,1859699),(832,9335169523761758765171),(834,63779392675890),(841,1139540462795399282),(849,7181254691),(850,1103503417425625244),(858,14351864145614343323654),(859,13893189766),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(863,2312442300355490579888528234397719),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,70730278001253119375802483),(868,3186959),(870,1139547059999432732),(871,927827290380279867),(872,3186967),(873,3186971),(874,10470162465),(876,3318043),(877,14499591230488700059682),(878,14647165183078376472610),(879,14794739135668052885538),(880,990912328773484659),(881,3187043),(882,9335169526510537777267),(883,3186987),(886,13724936100422196297810),(887,3186995),(890,720663362091008147),(891,14462504088657352523800),(892,990912325082046578),(894,2515266397298923014271456770277404),(895,76472970792323388858908786),(896,80273610948709),(897,247615513354708236595070492701),(898,14647165200672710262850),(899,3285353),(900,14942313105852063088706),(901,711649014735487006),(902,15052993570294320398402),(903,3187019),(905,2332739574912053375579318904963103),(906,6899902034917157068915),(907,846779544618819698),(909,1139547610761625714),(910,9335169523759611019379),(911,2515266406971510306941989988876316),(913,626472622171607639805522198643),(914,1080944184179867760),(915,130306826412147),(919,702641815480746012),(926,136349240868998),(931,1053922586415644778),(932,130307833077937),(933,43432789884945),(934,9335169526510470668403),(935,68915708536074926610923634),(938,63228026224710),(939,824246153520504977),(946,70729060313450380912541810),(949,842273747041992818),(955,70730241049186286936604787),(956,1085497266461343889),(964,6936818046562150465651),(969,3357676760020258701343),(970,8892375604000712237256),(980,6936818044912748806259),(984,71031734548770148672823434),(985,8633787859016587034654),(995,1103481976277581939),(998,981884784525885471),(999,139102919286941),(1001,819735405792378934),(1003,837749804301860922),(1005,927821796849270862),(1007,981864992377716826),(1009,58829979648079),(1010,30225580672271335360290833),(1012,62871780418786778531545202),(1014,71031291804385585078034547),(1015,990912328437964915),(1016,563013181447299101),(1018,8634058124472252743730),(1020,1135006073687965820),(1022,824246153520562329),(1024,100615985504289),(1025,111611974123661),(1026,1193225992035504769351963476334033625973735442),(1027,2150183023526277184971203076702218),(1028,6936818045462168944774),(1029,1067478470241149130),(1030,1139531116141191283),(1031,6899902032168378056819),(1032,563012078982660125),(1041,68312389427989571186147442),(1051,9334894774494520754291),(1059,986399379404505203),(1061,950359589014364275),(1067,626472622171607640907248771187),(1074,9298244509315087335593),(1081,6936818041062712983666),(1082,8634004031248475471914),(1086,50031738830877),(1088,8633913959253377761318),(1091,4243233067197262110767),(1094,70729023455969587753336879),(1095,279804675123404140096965189666),(1097,13429788191944845393964),(1098,8043618171435868438560),(1099,34155844162791870029905949),(1100,14757953768549930926130),(1101,8855364999164310536224),(1102,7600878292667501633562),(1103,7600878275628829687840),(1104,13893189833),(1105,15637995618),(1106,409860003831472150),(1107,1117012566838853654),(1108,72542264476330953554747414),(1109,5906235423),(1110,120960977199251),(1111,4243233054552609906714),(1112,842273747042099354),(1113,1026937277300465809),(1114,129205167055014),(1115,30239791374378),(1116,62126165450784),(1117,1080983767806247005),(1118,409860005374984223),(1119,5866771764703908732982),(1120,94015425626186),(1121,10738720915),(1122,12214255649),(1123,87971601784967),(1124,409860003831472142),(1125,50031738740750),(1126,2028436574840827119644608366379039),(1127,1116996621100769312),(1128,1135009372893020214),(1129,68723436617776),(1130,68723436617760),(1131,1139543212648366288),(1132,7490080713748104462364),(1133,1139543212648317130),(1134,1139513522008596634),(1135,100059182383134),(1136,1134987379708313724),(1137,6862904954082770862138),(1138,1139531116141191322),(1139,16980418780),(1140,1139536064883155144),(1141,74955503988154381854113816),(1142,14315123807345938333762),(1143,1139540462124204220),(1144,720663361889706131),(1145,842261101920067731),(1146,120409073901718),(1147,842260551895662682),(1148,9150301218122102784090),(1149,563014282167058464),(1150,138550948626493),(1151,68722698223645),(1152,2535583484941555220925528701943840),(1153,2150183024130998385228195511517224),(1154,1135035759427665981),(1155,1053929181941620766),(1156,5111763977948954719381432126767249),(1157,9335169526507383267443),(1158,1117025214578163880),(1159,132505983983792),(1160,1080983221473689744),(1161,716155363745538102),(1162,9298240006266692165771),(1163,131955691233424),(1164,481918149437284378),(1165,30789479956497),(1166,1053962173465280650),(1167,132502963200105),(1168,8892127875775106310161),(1169,986375740105891990),(1170,8634062630277010899082),(1171,833263249520951440),(1172,119856431841313),(1173,981884780365078567),(1174,10604380193),(1175,102816753819802),(1176,8633918497494601515146),(1177,2028404386284037923462673126735878),(1178,1837523629521862722),(1179,2170465435547780508135207559380998),(1180,481917598876090382),(1181,828762947891413043),(1182,114363102060679),(1183,1053944579131490442),(1184,9298212941231439978587),(1185,136349642858551),(1186,74959341383857405386694688),(1187,990912328639144095),(1188,9335169523759543853171),(1189,1085492868750647503),(1190,53880767832111),(1191,1139547061341233185),(1192,129207784136843),(1193,94018646540347),(1194,129207314800838),(1195,8892393606303452627088),(1196,1139543212648317098),(1197,9335043356444288893010),(1198,932356185352691847),(1199,129205167063215),(1201,1139544862318485724),(1202,517967838720778295),(1203,2040035),(1204,9335079442422691348680),(1205,990912328639144083),(1207,139104060407989),(1208,15906234541),(1209,103915594293418),(1212,11745444009),(1213,262466865186225991416331452422),(1214,1053944579131490459),(1215,517946946456313882),(1216,80273610948654),(1219,132505044328583),(1220,32439351377949),(1221,63229099851818),(1223,986391134678106271),(1226,7674638256168789745799),(1227,131955220422673),(1228,15637168198),(1229,25841341964302),(1230,1837530227665338408),(1231,1058466323049865370),(1232,131953073455153),(1233,131951059410991),(1234,563012083009683516),(1235,91819892490375),(1236,76473450479740094089068732),(1237,563012083009585200),(1239,1139513522008613021),(1241,1117025214578426056),(1244,139104060407869),(1247,1139539913039519898),(1248,8634062628076712550547),(1249,6715263390866586460175),(1251,120410617782426),(1253,68725584314442),(1254,2028466290842674116885172300431366),(1256,8634067138824709456076),(1257,68723235094557),(1259,986391685037965471),(1260,62127709175822),(1261,563012083009732682),(1263,481935193209561117),(1264,134702725243050),(1265,981868287690743863),(1266,265729972281516054),(1267,11878760480),(1268,68725584248858),(1270,4698071065),(1271,1139539913509396685),(1272,1139539913509298381),(1273,87421443293329),(1274,7584186441),(1275,120407261962397),(1276,123615100291544634567647238),(1278,355801964828868625),(1279,62129655578703),(1281,14831779872),(1282,68725382578205),(1283,68725651185696),(1285,68725584363552),(1286,14315123789751940145186),(1287,8633923006042299809964),(1288,87421510402081),(1289,48383209693215),(1290,122407096840658888262115334),(1291,10671570977),(1292,1085496717980852429),(1293,563009333223710749),(1294,32439150051353),(1295,32989040082969),(1297,1139547061341741273),(1298,62129655373871),(1299,68726725247035),(1300,5906251855),(1301,30238717501466),(1304,9187564045425471774925),(1305,414381198463688735),(1306,14905419600110645796898),(1307,13282160191211301306438),(1308,1058466323049701515),(1309,30790016974879),(1311,8892357563211104788655),(1312,68725584298016),(1313,14831714336),(1314,72544220132995625224077456),(1315,9298001285247925452954),(1316,7583948874),(1317,30239791251481),(1319,138555109883997),(1320,120410483581133),(1323,9298244501070293885026),(1324,9335151511563212128460),(1325,1058449279075737739),(1327,123615100178953544371650570),(1328,15089999657227509891106),(1329,109412145684615),(1331,11878727712),(1332,12507189738243388162054),(1334,981886983818403975),(1336,12175256455500821782571),(1337,7718191139),(1339,963137299869344482792659181591),(1341,102816485294234),(1342,1139543211641249949),(1344,1085492868750647441),(1345,114363102462091),(1346,8634071641874446803144),(1347,62128581246993),(1349,9298276025717794930720),(1350,12683968544),(1351,1139544860908806301),(1353,9298240006267967471818),(1354,5503377433),(1355,12684034080),(1357,76473450479738995181469900),(1359,277331515939597768003812868140),(1360,71032804604059206840443037),(1361,990912328102273183),(1363,819754099772031030),(1364,100616052662407),(1365,8043600158138682769478),(1366,1139531114798727325),(1368,626472924366164552817562976456),(1370,76473745632148873740386504),(1371,1139547609687875765),(1372,76171182131347190535807180),(1373,85215842402335),(1374,68723436552224),(1375,1139543212648267957),(1377,481935743771099215),(1378,76473450479738995382894798),(1381,9298240006262598221958),(1383,63228026224719),(1384,1139536064882999453),(1385,307042983687456028022492430370),(1387,1115127104275570395223909618900013957127421958),(1388,136349642883127),(1390,62128581632032),(1392,132506990485703),(1394,1058449279075868826),(1395,5302206478),(1396,76473450488742895968469198),(1397,51132592922694),(1398,1012659133566734209357168435218),(1399,1026942225773822109),(1400,130305953980587),(1401,990912328638914717),(1402,1378133375638200343),(1403,1139544862318362829),(1404,1085496717980950733),(1405,247605539200129040543652315146),(1406,58830449516621),(1407,13318999609771288756258),(1408,1058466873409265803),(1409,76473192009122789901680778),(1410,117570803266390011985125382),(1411,1139531114798792861),(1412,9335174029561348718773),(1413,8389304400),(1417,63229099991090),(1419,8634058130525808877772),(1420,132502896615594),(1421,819742553691848843),(1422,130306826453197),(1423,5906227222),(1426,534854176828936409132123234440),(1429,17614299407965097948433072918719152194),(1430,120409073909919),(1431,87421711761553),(1432,87421510426771),(1433,68724845707293),(1434,13282160191211301363784),(1435,5369356302),(1436,120407194804371),(1437,121510666248348),(1438,1121521666105114777),(1439,120407261962379),(1441,75263602025646816876478609),(1442,100067303571590),(1443,68727060914193),(1445,124806650757288),(1447,8670987639222433071242),(1449,13960339531),(1451,129207314809039),(1452,1121523865061097589),(1454,111606604980306),(1456,30238717501454),(1457,8412701696994047139994),(1458,1139540460647653546),(1459,282280554205729115229634494482),(1460,35365286459720864111280180),(1461,2535583483430102762485912124850242),(1462,9298244509318241714379),(1463,623997044324487280414646984908),(1464,481939041164943371),(1465,932353985255563403),(1467,1135039612953682121),(1468,1338782651207984607975840436797446),(1469,98414009008210),(1471,14026473504),(1473,626472924403030996824612020377),(1474,262466865186225991416331493382),(1475,109413152407687),(1476,120411087610010),(1477,136351656902679),(1479,8670987648019868237962),(1481,8043618185727237677083),(1485,544755278406032920444406988938),(1488,9335079442422691332250),(1490,12212194965348715659298),(1491,1139547061341249709),(1492,98416425255046),(1494,247607956904198815313656274958),(1495,1080994218401956011),(1496,563012079787966481),(1498,96217066455174),(1499,119856968712225),(1500,990912328639144093),(1501,1058470171944542378),(1502,247607957051772773401360482314),(1504,1117024653010133024),(1505,11031603344631304355874),(1506,517946396499173414),(1507,508936997617008665),(1508,29922832695026112912244742),(1509,111608148615210),(1510,562982392168710161),(1511,120410684514451),(1512,1139531115805270173),(1513,71031291808897980798419078),(1514,9150305723921760141450),(1515,100065759912075),(1516,13892198475),(1519,132505044336774),(1520,8043496572600890507354),(1521,63229167231018),(1522,1053963823470960778),(1523,1053962167290454106),(1524,15637995654),(1525,14564253830),(1526,87971601817739),(1527,8633778851817332293660),(1528,1121528814205796553),(1529,282270278373169389826809610246),(1530,927828394320977935),(1531,508963937799503889),(1532,355810211233259542),(1533,62128313196576),(1534,48384014999583),(1535,7600896314770914394139),(1536,8855274911783164182555),(1537,1085496717980688557),(1538,68723436568618),(1539,163425616307353245215308726278),(1542,837768498281513018),(1543,986376289995923603),(1544,8855491117547875336242),(1545,8412539555311223431340),(1546,63228093358106),(1547,8855256858896579870752),(1548,596756014607177867081553363110),(1549,102816149790893),(1550,810742502202261534),(1552,9298244509318241452204),(1553,102815008759955),(1554,132502896615590),(1555,986399381686542483),(1556,102816753819818),(1558,121510666330258),(1559,837765749569536138),(1560,1139539913509134509),(1561,1139539913509036205),(1562,102816082665626),(1563,138553096110173),(1564,981886983817895994),(1565,1139543212648366256),(1566,481935193277063238),(1567,1053944578930204827),(1569,986391685037899935),(1570,806231754809622662),(1572,927841589400371282),(1574,9335151511563211866284),(1575,1139513522210095274),(1576,71032730812578761746538634),(1577,91819959640199),(1578,1058470170803527855),(1579,1058448728514551943),(1580,8855491084563197567006),(1581,8855234388181939994758),(1582,96768768680071),(1584,788223404620783751),(1585,96768768532615),(1586,1139544862318485692),(1588,108807456277373239918223400),(1589,8892141388778314014750),(1591,481935193277063182),(1592,1139547610761617589),(1593,5368971289),(1594,517946396431818774),(1595,486447590205251631),(1596,1135026963468754974),(1598,3691380761),(1599,63229099819046),(1600,63228093358154),(1601,7305734908138730094727),(1602,16644243545),(1603,986380138286637190),(1604,131951999451169),(1605,113259898937422),(1606,128653061865561),(1608,12282216478),(1609,15637799081),(1610,1053962173465305226),(1611,9298280541963685331113),(1612,100615985512595),(1615,1080977172481056822),(1616,111611974221965),(1617,62129655382063),(1618,7600878300365559554063),(1621,3959816221),(1623,109413622153383),(1624,1121528814205788361),(1625,87421443252359),(1627,5301985297),(1628,1582191371073917348503010435743750),(1629,128657693171867),(1630,120410617364573),(1631,63229100097574),(1632,1058471271456170138),(1633,83572547854352),(1634,9298086833846011641903),(1635,8043708243432174190624),(1636,76171477306278362813399208),(1638,57179906695215),(1639,11812593703),(1640,16175112368),(1641,138552290541639),(1642,74962293209725405503029423),(1643,563012083009536042),(1644,1053962173464789126),(1645,1053956123936522411),(1646,936862528054116378),(1647,96768768565387),(1649,824254949747777674),(1652,1026919682832433320),(1653,6789226075725204021383),(1654,136351522848936),(1655,15772278923),(1656,481939042305957930),(1657,72846451619424479909306545),(1658,130302598029450),(1659,103366643605651),(1660,8412557571359201657000),(1661,1026919682631073959),(1663,247606446115881703097323814922),(1666,123615100178952994481725446),(1667,990912328102273181),(1669,132502896590993),(1670,68916852234211894783967389),(1672,1085468127255675049),(1675,123314123309831173951447069),(1676,120410617364555),(1677,120406858768467),(1678,113260301443102),(1679,517946396499173398),(1680,1139513522210095258),(1682,1139514620849135674),(1683,1053941280395296874),(1684,846779546028318867),(1685,1026919682631098536),(1686,927840490828922958),(1687,927841584031326247),(1688,16644177953),(1689,132505044304017),(1691,8633913996085943459883),(1692,8043483057952845250653),(1693,8633913992795529773191),(1694,1116981228944457744),(1696,810742502202146832),(1697,30239791374350),(1698,247724370938814481),(1699,486447589735653418),(1700,130305751867434),(1701,136351656042535),(1702,1085495067438088337),(1703,355825057190502431),(1704,623997044324487271618285527244),(1705,30790016876575),(1706,136123914136696357036982884273683326713862),(1707,76473450479738993235148974),(1708,517972787127246874),(1709,62126433886240),(1710,32989040074777),(1711,32439284318227),(1713,25840603807761),(1714,70730204155713530599227418),(1715,72543223806133317556904076),(1717,986388934446801043),(1718,8043618171432042995739),(1719,211686776753045521),(1720,14942425704639981224002),(1721,102815075917981),(1723,90068884532268669761585190),(1724,15053106169082238533698),(1725,1058470171944280203),(1726,102815008792721),(1727,720663362091032723),(1728,116006262300770),(1729,129204428857483),(1730,1058466873409659027),(1731,100617126535303),(1733,117570471193471488694116358),(1734,563012083009732650),(1735,4026990623),(1736,1085496717511073962),(1737,10671538203),(1740,136349643145248),(1741,117570471175457090184601610),(1743,55011954670742183938793606),(1746,50033282474013),(1747,13724936100422196035634),(1750,50033148035101),(1751,563012079788089376),(1752,15637995558),(1753,1621357445081530406),(1754,1058470171138973835),(1755,481918149437308975),(1757,122406174417886809864421391),(1758,960671695807917995167299452962),(1760,4612167936026800947247),(1761,1139543212648169648),(1763,129206173704365),(1764,8892267487368991449233),(1765,63229099917362),(1766,13893214406),(1767,30239724224526),(1768,13429788193594314154028),(1770,8855419042361449373723),(1771,1837530227195314214),(1772,277328795561211597126407340066),(1773,72542264354729364227014685),(1774,2028404384168196360188290884845583),(1776,355814609279770641),(1777,262473514573408822846990909467),(1778,1117005966949974048),(1779,842270997188313120),(1780,1393932703142758196232656484804509070822596642),(1781,8855279415932480438384),(1782,75264229273503114548084790),(1783,548886),(1784,11812519982),(1785,3288653839),(1786,114363102478407),(1787,30239321489425),(1788,68727262109756),(1789,6789090952341407989849),(1790,1135020366264647741),(1791,53881371811887),(1792,76473450479740094760231119),(1793,14955417426364607916704153666395979791),(1794,5302198294),(1796,138555109376093),(1797,9298276019117369720864),(1798,131955220938833),(1801,1117024655157493777),(1802,1002758937318736161087940681743),(1804,1121528812259319953),(1806,136351656902713),(1808,100617059377297),(1810,1121499673859096746),(1811,616566985314505793359047762065),(1812,626468388938715869480406302854),(1813,517972786321743919),(1814,2028471244113508813980457727442973),(1815,1116971876451999776),(1816,1062978719373934731),(1817,1135026962529230864),(1818,1135039057962598461),(1819,20605305834445075151186452002658992134),(1820,15052993575241854238749),(1822,414381197456834591),(1824,76170960693846110863327258),(1825,2250768515762013560846),(1827,981884780364947479),(1828,50032946708506),(1829,9335137990317962666160),(1830,9298239962825848381472),(1831,76167713706561583159377952),(1833,9297978718315480530976),(1834,355816809846661131),(1835,10671538209),(1836,824256598410469415),(1838,1139543212647948381),(1839,1139547061341257901),(1840,1117021362932006955),(1842,65288783476248604570755222),(1843,13892804747),(1844,10201727009),(1845,563012083009577008),(1846,58830449418317),(1847,63228025741338),(1848,68727195000906),(1849,6577315878),(1850,720663361889706119),(1851,16616688715104353277841031299877453839),(1852,6577135657),(1853,9298240005716868702286),(1854,123616354661145993307029538),(1855,87421711687819),(1857,75263491412736369298186390),(1859,1080962878159519856),(1860,113260167282721),(1861,517967839324758071),(1862,594245071879327059109264850984),(1863,122407096840672632358789126),(1864,986403780672307293),(1865,284756435243629658348332335110),(1866,481935193410887691),(1867,1026919682966642856),(1868,8117414156033902870561),(1869,70729023338862801624449055),(1870,517972787999465519),(1871,265729972281516046),(1872,1117021362930966571),(1874,8855491099955487432747),(1875,76170370253894175802261518),(1876,131951596797985),(1877,10604445729),(1879,1135039057962598493),(1880,9298140900131283918875),(1881,138548666663001),(1882,1080949682677350433),(1884,517946396431958042),(1888,75264524628591471295561904),(1889,76473745654670720771915854),(1890,15704358979),(1891,8670987639219748421766),(1892,9298086840444423700512),(1893,131951596798041),(1894,131954684067921),(1896,85772108242972),(1897,1117005966949605391),(1898,842260551895662625),(1899,5301739534),(1900,824252750724522122),(1901,842260002139848737),(1902,981870490338172944),(1903,1058470170803470504),(1904,70730204155700334916419614),(1906,4746623636263637249966093648650267),(1907,517972787127246890),(1908,66499000594968339159081058),(1909,842273747645841542),(1910,132505043869767),(1911,9298140877040802046033),(1912,270248416590946333),(1913,136354072338461),(1914,981871590654828571),(1915,62128312803345),(1916,414381199000559647),(1918,7583948814),(1919,62125561430054),(1920,102264782405665),(1921,114363102224523),(1922,842260551761551505),(1925,128652524994593),(1926,842260551895662620),(1927,1080943079433035808),(1928,8855162322341497536536),(1929,508956790973792285),(1930,56825306493165181198278796),(1931,15369224225),(1932,10604478497),(1933,113260301500449),(1934,1139531116342124698),(1935,76471457997153916479946886),(1936,10470228001),(1938,119857371365409),(1939,11745411121),(1940,128653464518689),(1942,7674750846159474008204),(1944,65289410679054060817121415),(1945,1139543212648169641),(1947,128653061865505),(1948,50582836740113),(1949,1080983771161509969),(1950,132502896558225),(1951,1139543212648112304),(1952,1080977170870444062),(1954,62126433959983),(1955,1116992773346951200),(1956,1080947479627366479),(1957,1116992773347049504),(1961,129207314800841),(1962,132502896582791),(1963,842269349062525062),(1964,1080963973643624487),(1965,16644292641),(1967,9335169526511544369340),(1968,129205167055017),(1969,11812552750),(1970,562999986166915101),(1971,45085278789663),(1972,819751900950102150),(1974,360331405596942367),(1975,50033081294880),(1977,1121530463204606041),(1979,1393932701148814768222529140526185748860354566),(1981,256731570193645609),(1982,901253294632512176744873418784),(1987,626472924403067048164169752721),(1988,114904267309126),(1989,63228026109978),(1991,1139543208419901470),(1992,136355146260579),(1993,132503030800430),(1997,1053956124741828779),(1998,9187505471138766872729),(2000,83572548116496),(2001,136905037275306),(2002,8855274888140710928435),(2003,986372986695319574),(2004,563012083009585199),(2005,9187577554574280925337),(2006,11409866798),(2007,14315231909132372639788),(2008,100066967871534),(2009,9335174030109359808685),(2010,1053944575104409658),(2011,13355335702),(2013,1139547609620979900),(2014,247614909260764835951126069254),(2016,8634058074994229592114),(2019,981897974504947734),(2020,1080959577744703520),(2022,9298239962829606486048),(2024,9298140884735168348190),(2025,1062978719843836079),(2026,62129386946607),(2028,8634058125025498710151),(2029,8670902060383414247575),(2031,8744698040578771058832),(2032,16107626630),(2034,851283145722814619),(2036,1121528812326477993),(2037,100615985512583),(2038,986391135013560455),(2039,846779544954421395),(2040,8855491099951259574315),(2044,87421510426759),(2045,1139535512979595432),(2046,282270278373164888426541211677),(2047,6778798118),(2048,1134992878205534240),(2049,1135026963065995296),(2050,626470506330030860124707995828),(2051,1117024662808363040),(2052,1053942376081154102),(2053,1135026966689980494),(2054,8855364983772758269967),(2055,131955220676679),(2056,11408957479),(2057,1080966170586767418),(2058,17614299415394551720453234350648524870),(2059,2150183034105780239313138958794822),(2060,120407194837145),(2061,123315045737118949758746656),(2062,117270416639048001633140768),(2063,481917599413043247),(2066,14905446625006609326090),(2068,409872651033993247),(2069,517963989893210143),(2070,2211005499581924213504224828604426),(2071,1117021361924890698),(2072,1117021364072374314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fc6ab8db71dc9 0xa1c1ad867f05ca 0x116436a8d0b0092 0xebc13a83b5071a) (w 0x32cc0f34321929e 0x15040c2434191e6 0xd0414386af1d12 0x67c270805d0092)) (q (w 0xb2c3bc8f211e32 0x180c22c83210daa 0x6162d8863280bb 0x7cc0c28ad114f9) (w 0x196434241858c06 0x6fc3ad82e50d56 0x24b46b986030e36 0xc840c28929033e))) (q (q (w 0x1764a7845900ba 0x29f40f98fb315a1 0xc842458a428643 0x20e2190ca7d00ba) (w 0xc844854341a03e 0x1a162d48ccc8b63 0xb2c3bc863310b2 0xd3480f86fc8c67)) (q (w 0x1db448d82af1bee 0x220c0b586331c5e 0x2e9c02488770fe6 0x17413181f30d1e) (w 0x16c4005832102c6 0x1bf20b5c3b50c06 0x16a42d14633869a 0x3ce442c894b0c56)))) (q (q (q (w 0x25642be876d1a96 0xb2c1618e970092 0x7c4196816b00b2 0xc8402e81f303d6) (w 0x16c435785410016 0x1eda005c603076a 0x15e20b5cd53178a 0x31a46d341eb8c6a)) (q (w 0x1b7c36287410e66 0x5f2161c34d069e 0xb0c53383c7071a 0x1a3c308882f0faa) (w 0xb2e02e860304c6 0x80c190c2ad1bb1 0x306c02482031ffe 0x98c30883cb14ce))) (q (q (w 0xb0c1978ffe876b 0x19040eb82dd076a 0xb2c1d786ab0cb2 0x180c131868f0c22) (w 0x11b476142cb80ba 0xed60f984f51536 0x214c3458cb10f29 0x13d630181f3044a)) (q (w 0x5f430289210ecd 0x1aac33584f50c06 0x15fc7da83af0d5e 0x19fc1da86030596) (w 0x252441c42cb88b2 0xb0a165c2cb0c06 0x8d442e895917ce 0x25fc1b8812303aa))))) (q (q (q (q (w 0x1a3c30883931312 0xb9433f805d04c6 0x1e9227ac4590596 0xed45f745b18afe) (w 0x180c35586730cb2 0x25642d882c2876b 0xed41c68275078e 0xb9427a87910f42)) (q (w 0x1a3c308867f0596 0x1164005805d04c6 0x1741ad8e5e80bb 0x1c6c23089b284eb) (w 0x13cc2b4805d1676 0x9ec35784590d56 0x2e005860304ea 0x204c40c88c90f69))) (q (q (w 0x9d60de81b080bb 0x36ba165c6a712d5 0x204c41387fb118a 0x10d42ae855f1a0e) (w 0x10d42518484876b 0x34dc3488ee888b3 0x121420f898b0b8a 0x231480485770a82)) (q (w 0x103440f855d0a16 0x20845bf881d08b2 0x2dfa22cc50b118a 0x10ba230c50b118a) (w 0x40245f185c50486 0xf9c2728bb91026 0x207c2f0851f0aba 0x1c3c2a0881d081a)))) (q (q (q (w 0x11442a6849b11da 0x142c462857b0aee 0x128e40a881b08da 0x40245f18a710b89) (w 0x208438785e1103e 0xf741fe8d5111da 0x205c34788151036 0x402452b44f5903e)) (q (w 0x103427a84a31042 0x15ec2288461102e 0x15dc2a6868f103a 0x23142858a0b1032) (w 0x12d4579860e8947 0x20642518a29163e 0x15dc2a0855d1416 0x207459e850b118a))) (q (q (w 0x2b3c25c871e8947 0x123c40a881b1452 0x11442ae81630a16 0x103417e881889eb) (w 0x13d440b881d08c2 0x142c2bb857b0946 0x147c58b42fd918a 0x12e4271863e881b)) (q (w 0x1c2425f82d68973 0xbf480484b90e3e 0x58c40a881b0936 0x15ec2bb84510aba) (w 0xb5e251850b118a 0x12e438f840707dd 0x208420c840d2012 0x209c27a881705ae)))))) (q (q (q (q (q (w 0x207440a881b0946 0x1144230855d02c6 0x142c462857b0aee 0x26428b42d7904a) (w 0x15941d886af0e4e 0xf841ed851d0aba 0xc54330409985ae 0xba4097864306e6)) (q (w 0x1ad403a88c885fb 0x1d0c36882fd01d6 0x6c1ff870911da 0x86c25f87550a86) (w 0x2f2a075c57b0aee 0x10e4370881f1a6e 0x26440980eb1032 0x206c285851d0206))) (q (q (w 0xf6c46288150fa2 0x15943fd844907c2 0x26616b855d104e 0x1a3c16b83b5113d) (w 0x231404c8a0b1032 0x2be480440eb8a16 0x282c40c82d70afa 0x2084462850b0132)) (q (w 0x35c43988b3501d6 0x3ac22c8817091e 0x15ec50588190ff6 0x231428585771036) (w 0x147204cc8150132 0x3ae16b83e107b6 0x15ec3f78493102d 0x71c3ac85170abe)))) (q (q (q (w 0x1574462850b01d6 0x1f4a075c1a705ae 0x2744ca8143028e 0x20843ac82c9038e) (w 0x15dc2a08bfb0926 0x142c462857b0916 0x2745288816813b 0xf6c28e80990aba)) (q (w 0x15ec24582d707c2 0x3e2a04ec50b118a 0x6c06f88ed160a 0x23242a1812d07fe) (w 0x27440c8aab0436 0x206c28585770af6 0x112446288150fa2 0x3ac40987b505ae))) (q (q (w 0x26604c8161013b 0xc02075c1311d71 0x305c40b41038632 0x143c4e64147918a) (w 0xb5e0a78714834f 0x1e9a015c02b0229 0x130217ec8351b4a 0xc5619c85c11172)) (q (w 0x3d1a18cc38d1e95 0x1a5432143b5857a 0xb9425f897f182a 0x4b40cc87c087df) (w 0x107c206c52d080f 0x7bc2c881f51dbe 0x217c41888e70a82 0x10b40458cb88833))))) (q (q (q (q (w 0x28cc4658013014a 0xf242bc88a51df2 0x11b40cc8f17183a 0x7bc1c688410fc2) (w 0x5cc42f841910da 0x15842a0883102e2 0x1aac0f981f5076e 0xa2447385950b2e)) (q (w 0x2144213840c8117 0x217c20c886d0116 0x1504418817102e6 0x7cc0fa83b70ac2) (w 0x239c2ca85970d56 0x12420389188117 0x217c20c886d0116 0xedc0b881730ac2))) (q (q (w 0xe340f981f51062 0x239c2ca85970d56 0x5c61a58f728117 0xe342c983c70aee) (w 0x1e8c0db88e70a82 0x16542cb86ab0762 0x7d40f78ced0116 0x1534447408b83e6)) (q (w 0x142c43885770af6 0xd34154868d19a2 0x165c1e383c90696 0x21043f085930b0e) (w 0x7bc0fa808b0ff2 0x101e33d881d03e6 0xaa42bd81710795 0x165c3158cd10916)))) (q (q (q (w 0x2f8a0b8c5950b26 0xac445b440d8bc2 0x21b47e980490833 0x8d40b88871081a) (w 0xe341ca88310f52 0x1fe42ca8591080e 0x7bc0f9808b06b6 0x21e433d881d03ea)) (q (w 0x39fc6bf815e8117 0x6fc3d18d411966 0xf7c0fa8f17036e 0xf941f181f303de) (w 0xd8a045c08b033e 0x21e433d808b0a3a 0x922045c3e507be 0x127c31d415f84d2))) (q (q (w 0x7be1598d4482e3 0x14120f9c8b91069 0x34433d81f5990a 0x19ec67642b3896a) (w 0x3d40f481e703ca 0x191a159c0b90566 0x10f4244436389a6 0xf7c05c836287bf)) (q (w 0x12d428442b38566 0xf7e06883e906c7 0x3a743b342b38566 0x3a743e143e38eb2) (w 0xf8e1f18d630f6a 0x291c26c891b0ea1 0xd2c08383031736 0xf8c2d4868d1f56))))))) (q (q (q (q (q (q (w 0x40400180fb01a2 0x3eac210893e87c7 0xa921f2c08b0d1a 0xf8c02483e50c52) (w 0x8c00180fb125a 0x14d423682250202 0x3ec59e84890a62 0x12cc27589550cfa)) (q (w 0x373449e84d107ba 0xacc05c8101004a 0x324c2dd43e38116 0xc0a1f2c00307ca) (w 0x203c498825f03e2 0xee478c8e4c880f 0x1a347d5834b020e 0x21fc7ac8cbe820f))) (q (q (w 0x101c08385a91faa 0x12ac55883e50092 0x19f41ee84eb07c6 0x2554011800309a2) (w 0x14c429a893d0916 0x373407d8b3d0912 0xacc05c8101004a 0x26ac3b740fb8116)) (q (w 0x41e0c7806f05a6 0x1f143e58c591201 0xb4e3df87b90f5e 0x207c3b381ef10fd) (w 0x1244d182d3020e 0x59438f4107925a 0x3ee07d835a82cb 0x222465c8bb11121)))) (q (q (q (w 0x37bc351803f024a 0x20e43e4818b031e 0x194c6f341ef925a 0xa240f78c630552) (w 0x40400880d1020e 0xf22083c92d0172 0xaf4286851502ca 0x22243b68877097a)) (q (w 0x1f240c585051bde 0xff4083868f125a 0x11b426483e71296 0x373428f84b501a2) (w 0x14d420f893d0916 0x40401289550912 0x22c07d82b30172 0x220c07d82b30cf2))) (q (q (w 0x2e4080802512aa 0x20e2083c0fb0566 0x8d432282e5101e 0x2094441898b0afe) (w 0x3ec08388b30992 0x107c49e8955096a 0x40401284890a6a 0x3ee04582b30172)) (q (w 0x1f22083ce330af1 0x21dc7de416586b6 0x151409581270fe6 0x14146f785290a5e) (w 0x107c0b2801101a2 0xacc08080250912 0x3ec269835b096a 0x134c1ad88670172))))) (q (q (q (q (w 0x24f207dc0b901f6 0x200a080c08b1296 0x14120b2cca1165e 0x7be25a84ab1f42) (w 0x2962169c0d10a11 0x14c421d84e5044a 0x11b426984d1101a 0x404272822487c7)) (q (w 0x14c461643e588da 0xf8e33e83e287fb 0x7d625a80d103e9 0x59406683a902fd) (w 0x30940cc8f551a56 0x246c024893f054e 0x13ac0f784470a6a 0x94080893d1b9a))) (q (q (w 0x3f45eb83fd0046 0xacc07d80b901a2 0x56c7d340cd8116 0x18a415284070092) (w 0x111c34685350992 0x373427284e90956 0x94080893d07ca 0x34407e8bd70046)) (q (w 0xd2c70e82b30172 0x7d2066c2b3019a 0x2e4080c4d306b6 0x4002066c0cd0876) (w 0x13441f18917165e 0x121c0fa848b06b6 0x9407d84470a6a 0x2e415980fd17ae)))) (q (q (q (w 0x10d426740cd819a 0x10ec080415b87c2 0x33605c815b019a 0x20643cb8549150d) (w 0x33b2080c8210eb2 0x79c0f281e906b6 0x2e421d843f09a6 0x59607d80cd01e2)) (q (w 0x2a0c0bfc48b03d5 0x133c1ee84d306b6 0x59405c815b088e 0x66407d80cd0382) (w 0x3ec0ad844700a6 0xc420adc1650172 0x1f5c0e2800f055e 0x1240ee898f0332))) (q (q (w 0x10f45d48bb50a6a 0x33405c80f102b6 0x7040cc416581f6 0x10f429a81650e5e) (w 0x2e406680f102b6 0x7045f640cd81f6 0x3341ef848882b7 0x14d429787de819b)) (q (w 0x12d408c8489083e 0x67c1ef81990172 0x32120b2c0fb019a 0x141407d80f106b6) (w 0x2e426984b501a2 0x2e429a81988173 0x3ec0b280250912 0x2dca05cc0cd033e)))))) (q (q (q (q (q (w 0x12d40688fb7033e 0x2e606680fb0172 0x33650c808b063d 0x3ee149861b0529) (w 0x23a20b2c08b07cd 0x22c00641ef8116 0x1e0458006801b 0x2ad20fac08b16dd)) (q (w 0x22c55842b38116 0xf7e0458aee863f 0x2b421f1c08b1679 0x22c07f43e58116) (w 0xf9e045840a81ff 0x25a21fec08b0dfd 0x22c5d044078116 0x1086045894a8817))) (q (q (w 0x34aa21fc08b19f1 0x22c5b144498116 0x136045804c88b3 0x3e1a230c08b0e9d) (w 0x22c7ce44a38116 0x12f60458a808973 0x26a2267c08b19d1 0x22c68644d18116)) (q (w 0x13660458aa089a7 0x106a271c08b1d2d 0x22c459441b8116 0x13d60458e0089cb) (w 0x3b0a28bc08b1705 0x22c609451d8116 0x15760458cfa8a8b 0x202a2b2c08b1831)))) (q (q (q (w 0x22c76045698116 0x164604587948b0f 0x28c22c9c08b147d 0x22c66045958116) (w 0x16c604590048b2f 0x88a2ddc08b19a9 0x22c20e42238116 0x31604580c4883b)) (q (w 0x162301c08b10ad 0x219466440598116 0x2a453484c68117 0xfc458f850909ae) (w 0x63c0c5803f00fa 0x1816046892c898f 0x142230dc3330795 0x50c0bd463581ce))) (q (q (w 0x182c55e463b87be 0x2592329c39511aa 0x40a233ec3d107a6 0x2122345c3d1079e) (w 0x364c3dc469186b6 0x1a42345c68b0a5e 0x6fc1e546958cfa 0xaa4164875d0da3)) (q (w 0x95c7e980cb0c62 0x1a4433f86951052 0x19f633e88288dff 0x19fc7e9862712bd) (w 0xf441e7868a8e1f 0x1bfc387867c8d17 0x25343ff467d8d22 0x19f61e983cd0cfa))))) (q (q (q (q (w 0x1a461e983cd1299 0xf342d383331bdd 0x19f633e86ff87a6 0x168423b82d10b89) (w 0x210c1e983cf079a 0x1bfc36842d18cfa 0x12ac3ae862d0552 0xf342d085a90c56)) (q (w 0x210c1e985c50bbe 0xb4441e83cf0cfa 0x18ae34887fe85a3 0x101a33ec267100d) (w 0x7e415346919ea6 0x95c1e983cd0b4e 0x1424068868a854f 0xf62345c3d1079a))) (q (q (w 0xf3c15388431182 0x20fc345882907a6 0x672153c62b065a 0xb4e1e883cd05a6) (w 0x66c199819f1311 0x20a428480d10b4e 0xb4c09f81530f36 0xf441e983cd054e)) (q (w 0xa9c31a87b8854f 0x20a2153c3d1079a 0x22d476242d38d2a 0x169c23b81f90c26) (w 0xf4c1e783cd0b42 0x20f416888450c56 0x2122153c2d3054e 0x156418f42d18cf6)))) (q (q (q (w 0xa9c168881485a7 0xb461c98ef0854f 0x35ec5e9815503b5 0x4ac0c641db841e) (w 0x12f431743cd80ee 0x10ec2318b56879f 0x14cc4b743d19572 0xc7618e830287a7)) (q (w 0x3d8461a8a7b099d 0x14cc357446384ae 0x18ae27c85048ab3 0xcf46a9803f17e5) (w 0x18d61538a2b16c2 0x282c2bb8eef1115 0x127c7d0468b8af6 0x1a2e34590031d96))) (q (q (w 0xc5645c83151041 0x9bc15882ad15a5 0x6be0d789888d2b 0x15dc2bd85491e75) (w 0x186c40d8bac8da3 0x2fe4040829703a6 0x1374204461b854e 0xd3c803849115ba)) (q (w 0x2f0445c830f104a 0x1e435a440990b2 0x366a37fc2a700fe 0x1c3e15385b9008a) (w 0x1bd2204c4091111 0xa3c31a46f58386 0x39c0c783cb00f6 0x63c70a818a8c6b)))))))) (q (q (q (q (q (q (q (w 0x19ec409471b854e 0x1cbe5628abe8e4f 0x39ca3a7c25b12b1 0x3e823aec1d303b2) (w 0x1e568008ec90926 0x123c1e68d9b072d 0x1e6e153857b0aee 0x15b41cb84011879)) (q (w 0x1cbc2d847a1854e 0x1cbe2bf88c08b63 0x118a38bc7170176 0x2cda3d1ca2b0232) (w 0x10fc62747b99c1a 0x268414a47c1800e 0xf1a312c0490c4a 0x39dc74f47d388ae))) (q (q (w 0xa8c16f8265043a 0x62c1b983750fa6 0x20d43e2886f0fd6 0xa9c0d084570f4e) (w 0x46404f86470547 0x1f860a18155029a 0x1f1408c81a11455 0x1f844108143029a)) (q (w 0x1fbe1ad88888fc3 0x15ea030c0611e29 0xdca239c50708e6 0x1fee41a84571802) (w 0xee42af833f0835 0x245d480b1038e 0x1f8478e82f3000a 0x1ee442a42f3817e)))) (q (q (q (w 0x1fec179876900e2 0x6743e2885505b2 0x140048ba90fc2 0x1f14600874a80e3) (w 0xbce3b48855033a 0xbcc0e08de10f89 0x143b48039033e 0xe641088550fc2)) (q (w 0x67c0e389e50f4d 0x1e9c0d089e485e7 0xbcc08680350c76 0x140048ba90162) (w 0x27cc3e280e70f8a 0x245d480b10072 0x40c4108835000a 0x1fbc180831703da))) (q (q (w 0x3b2c7a4403980e2 0x14e4081c54100e3 0xe442a80bf0fc2 0x222433d8b448073) (w 0x262c7528049046a 0x267c43f853f083e 0x11ac10386c0821b 0xa9c0738a3b067a)) (q (w 0x1fbc002810c8343 0xe601c87e1017e 0x3a1a086cc010545 0xde438b41ed92f2) (w 0xbd429f841f03da 0xe43f0899f10fe 0x92c4b941ed817e 0x7b601c81ed1a52))))) (q (q (q (q (w 0x6340c78a770f4d 0x28d420d8dbb02e6 0xf2480e834b0f0e 0x27c1c683c71aba) (w 0x1504503886f0fd6 0x9c41e44173854e 0x9e42e4834d02ea 0x1ec03a8291051e)) (q (w 0x39c51d8b61067a 0x23d43e24175854e 0x147c43787eb02ea 0x65c644417586ce) (w 0x1240ba82a3833e 0x27c4cf887f03da 0x140048ba905b2 0x14fc20f82f91042))) (q (q (w 0x5d63f080bf0072 0x65a0f6c67f04f9 0xf1c3e283511e22 0x1ea41c681731f92) (w 0x12441087ef0fc2 0x1f148068b6082e7 0x1fbc0f6817285e7 0x271c17a896b0162)) (q (w 0xa8c445892505f2 0x2ea405f803902ea 0x2c63f080050012 0xbcc0cb81c500e1) (w 0x8d412b80490c4a 0x145d482a30162 0xbe4410896b0a82 0x240ba892510aa)))) (q (q (q (w 0x2c601c87e1017e 0x140248c4505e5 0x1f8400482f91042 0x22220b9c7a7036e) (w 0x95c35385d512ce 0x2c478e817315ca 0x240ba892512d6 0x2c601c87e1017e)) (q (w 0x403461181031159 0x20846e7859710aa 0x8d422a80490cf6 0x40e3f080b10716) (w 0x5ce63f83350a11 0x19140b983e7201d 0x172c20f853f096a 0x5d60da88210afe))) (q (q (w 0x8d43f7810310fe 0x2c63f080b10716 0xf9a081c0051fc1 0x12d46e541ed8a62) (w 0x1fbc3f0859710fe 0x20d4397838a8547 0xa8c0da882105ca 0x165c43f80bf083e)) (q (w 0x7b429d87ef0fc2 0x6d441041ed8fc2 0x24e46ee82928547 0x301444542f3854e) (w 0x115c3f081ed1e3a 0x40c41082e51b6e 0x21fc3f780491d4a 0x20d43f081ed133e)))))) (q (q (q (q (q (w 0xc060fc833c85eb 0x6740688317927e 0x1f840f6899f0012 0x1fbc41a82e505ea) (w 0x540d6818e85eb 0xd3435e8d8b067a 0x1f1443787eb069e 0xb9468f82a7106a)) (q (w 0x20d44cf887f0476 0xb94068837306e2 0x222c1ca82f50fde 0x20d43f081ed1e3a) (w 0xd4406b8d1e866b 0xcd406080c70f0e 0xbd43e288350fde 0x4343f081ed0072))) (q (q (w 0xe63f7809f05ea 0xe601c81031041 0xe4058c0b11111 0x208450f87868073) (w 0x35e2bf887e8183 0x12341f88aeb0af1 0x1f423986c3126a 0xa9c0c5818f0252)) (q (w 0x1fac04f81ad0207 0x20d401c885510de 0x7b63e280e70162 0x7b417acfe11041) (w 0x15840bd41ed800a 0xe3406381c11116 0x20d41e387d311aa 0x5ee3f081ed0162)))) (q (q (q (w 0xad42bd8e2d0af1 0x21bc3f58e0d1956 0x7143d382a70ed2 0xd341a781970382) (w 0x20d401c8a1102f6 0x1f840f680ed0162 0x326201cc00505ea 0x22a20bdc1ed0fc2)) (q (w 0x20d401c817b0982 0xbf201cc7ef0162 0x218c444835b097e 0x4e401c80051bd6) (w 0x115c50f417b9662 0x22ec75a857683db 0x6e61a881b885eb 0x230c09c819f03d9))) (q (q (w 0xd9c0bd8787033a 0xbf633d80ee83db 0x6ba0f6c1ed0545 0x3c9c02441af86a2) (w 0x18c0dc83cb0547 0x1e9c0fc8b2f0ed2 0x1e1c1a881af0676 0x6be76582f480c7)) (q (w 0x2d4068817b00c5 0x18e0f680f71042 0x15dc44589af1175 0xbe40dccea91416) (w 0x18c41a803910c6 0x6e20f6c17b1d96 0x7b4260821b0cea 0x218c00480051d96))))) (q (q (q (q (w 0x18c41a817b0072 0x140a08f1e8073 0x28ac41040638012 0xf3403484a082f7) (w 0xe5c3828d9b0e32 0x24da0dcc2a70a86 0xa9c35d41ed854e 0x6153800085eb)) (q (w 0x1b0a19ac2a70d81 0xa9c52f433f854e 0x106e153871e8773 0x23b222bc2a70e11) (w 0xa9c38644a1854e 0x14fe15386b48a63 0x2bb22afc2a70d71 0xa9c5b54625854e))) (q (q (w 0x1ad61538b688c77 0x2caa35cc2a70e25 0xa9c2f546bb854e 0x1b061538a148bd7) (w 0x301a361c2a713f1 0xa9c5de4705854e 0x1c361538d048e13 0x35c2389c2a7153d)) (q (w 0xa9c6aa4717854e 0x1c7e1538d788e33 0x366a397c2a71b75 0xa9c499474b854e) (w 0x1f4e1538d8a8f73 0x38e22f9c2a70be5 0xa9c6f447e1854e 0x4de15381368fdf)))) (q (q (q (w 0x380a177c2a705dd 0xa9c74747fb854e 0x4ce15381328fff 0x2eb2401c2a7112d) (w 0xa9c2894807854e 0x202e1538e368a27 0x7ea40ac2a71eed 0xa9c40241fb854e)) (q (w 0x20761538ad6900b 0x24d2414c2a71199 0xa9c3814831854e 0x20f61538cb88e07) (w 0x59a41fc2a71ff9 0xa9c80d4167854e 0x210e1538d169083 0xb6a3f2c2a70fc9))) (q (q (w 0xa9c28d42db854e 0xd76153835c8a37 0xf5a422c2a716f1 0xa9c1ac43d7854e) (w 0x8c6153823086b3 0x69213cc2a704f1 0xa9c27841a5854e 0xe5e153839689e3)) (q (w 0x131a22fc2a708bd 0x3d6419d42a7854e 0x632263c8210092 0x58c6b6484988e2) (w 0x18260c1860890a3 0x3b6a1aec58b06b9 0x1ec423148579daa 0x68e0d187028f63))))))) (q (q (q (q (q (q (w 0xf22381c2e90215 0x21960c6885f9c86 0x1db2436c11f06e9 0x1f2a438c3c9057a) (w 0x1ada43cc78f1666 0xcf221ec43d0006 0x3614763488f85ce 0x2f421e81e1087a)) (q (w 0x143c286841a912f 0x106e2bc88ab15d6 0x1c1244fc1ad0f95 0x109c67885c504d2) (w 0xabc03982949153 0x36c7598b1e80e7 0x5442fc48ab8f1a 0x66407688e10a96))) (q (q (w 0x9b402488c70336 0x124c23b832d0926 0x21a2456c8ab07e2 0x124c0e087ad05aa) (w 0x23847ab80569167 0x2a8c7fc856b08d2 0x20c202bcb3902a6 0x15ec15a82b91cfa)) (q (w 0x22141888423078e 0x20ec24987f710f6 0x113622685788573 0x21ec287850d0d76) (w 0x16fc2bd83f108ee 0x147c02b88fd0572 0xfc423b841f1166 0x9b402481c10f5a)))) (q (q (q (w 0x15e24988ab115a 0x15e02b8de10f95 0x15e02b8381104d 0x1894136caeb1061) (w 0x13e215cc0e109fe 0x63a1c0c3ff08a2 0x166c30e446988e6 0x9945b344738526)) (q (w 0x1eec74f879c89f3 0x24ea2b5cae71056 0x1aee1e383730696 0xa940878229099d) (w 0xfc431b87fa821f 0xe3447742298bfa 0x1fee2158b70854b 0x22ae1b8804506e5))) (q (q (w 0x22b61b983310315 0xf2c2bf83910585 0x21bc43f8abd0792 0x375451548b38fd6) (w 0x232e29f86bc9183 0x2ed2466cc531769 0x239e5f688c71186 0x231c00780ed1cad)) (q (w 0x1b54496819f17da 0x23a607686f4801f 0xdc2476c1ad0f6d 0x23ce1728d1f077e) (w 0x2dea118c23117c5 0x15bc60a49018a4e 0x248628689cc9217 0x12fc0c887930a1e))))) (q (q (q (q (w 0xf220c8c3f1159e 0x31fa1ebc3a507ae 0x149c284479383f2 0x24d612c8e309267) (w 0xf2249bcfa51041 0x15dc2bc8d8f02ce 0x13144bd493b8242 0x402c4f4852b0086)) (q (w 0x18024a4c7d910b6 0x2062300c3b307ca 0x113423c494b93c6 0x49c29f444d891a) (w 0x63403e83f2929f 0xc2e18583c687e7 0x62c0c681b907e5 0xfce29f83968373))) (q (q (w 0x11dc23c80170802 0x10061e681270a4a 0x123424784910371 0x8dc11e87b88373) (w 0x78a292c37306ea 0x6fc3b747178e2e 0x258649f80488f73 0x12124b2c8fd12fd)) (q (w 0x7745c7496989ca 0x342c024496b83c2 0x25ce77a897e92db 0x25d64bf83bf1a3d) (w 0x14c214ec29d0091 0xb2402449778d8a 0x123c26f86b492f7 0x282c6fc82c1140e)))) (q (q (q (w 0x39241ca85471482 0x217c01f87089307 0xac440349858526 0x14c29a8446931b) (w 0x3b473f87468a6b 0x4e43a3498f832e 0x4ee659898f0276 0x36f411b832f06e1)) (q (w 0xefc0fd86ff0d7a 0x263e1e1834f069a 0x3c2c0db813b0f49 0x4ee0cf8f291e6e) (w 0x2d624c8c0b90335 0x10ca4c9c6430b52 0x15ea219c2f50e22 0x1c7c418850707fe))) (q (q (w 0x1f436149958aa2 0x26866f189ca933f 0x31fa4d4c1270315 0x10ba4d5c015002e) (w 0x11c2e543d587aa 0xb9419e49ad808a 0x26d610e8f7a9363 0x189606f84ff0c49)) (q (w 0x122125c24b0091 0x30d4024422f845e 0x26662be8998936f 0x287a4ddcf610091) (w 0x140c19e49bd872a 0x219a281c2031bfe 0x2b3c40c49c58436 0x1e8c02449c7902e)))))) (q (q (q (q (q (w 0x118e23180488f47 0x63222fc45f0ea9 0x114431549c9935a 0x15dc1ff8017007e) (w 0x15ec283818b031e 0x114610d87dd10ba 0x15ec42787d90701 0xfc00b84690aee)) (q (w 0x141c282818b031e 0x14160fc833a8703 0x1ef2315c0171079 0x141a4e6c7bb159e) (w 0x3f1a4e7c3811a3a 0x271e4e380db0436 0x1224eacb190091 0x3a5429f49dd9fd2))) (q (q (w 0x6340238ae693cb 0x123c5148e9300ee 0x15dc2bd80e515d6 0x1224f4c3f1163e) (w 0x12fc41649eb98aa 0x27e6320863f05ca 0x39247c58b850319 0x182e1de860a93f7)) (q (w 0xd7c7324a019a3e 0x26c607389b086bf 0x12441f88aeb0d71 0x11fc76b46b995ba) (w 0x1d8c081447f8eb2 0x1d7423f80e713fa 0x405223fc89d024a 0x12443b1c50d0a1e)))) (q (q (q (w 0x226c52483f115ba 0x27f641a882b105e 0x14fc41e8397150d 0x31e411987ca9413) (w 0x30a50cc7c5142b 0x288639e825502ae 0x39c3e889e9102d 0x3a4a516c0e71036)) (q (w 0xfc403e850915d6 0x21643f9887715ba 0x62c01f850f1112 0x9b456e4a2f831e) (w 0x21dc24884ff0c4a 0x222451788590fe6 0x28be2138a4884db 0x222443388591106))) (q (q (w 0x37c07289e49463 0x1fcc25f8e3d072e 0x219c45387c91106 0x117a1cbc50f1072) (w 0x273a4f2c8610fce 0x162c2504a2d945a 0x15fc03e85a10a7e 0x2bac31b842b166e)) (q (w 0xfc452484910d72 0x3a4a519c75d15ba 0x24dc6084a3d8a2a 0x291e29f872a947f) (w 0xf0617283c106e1 0x20ea526c3351469 0x294e4348827117a 0x194a52ac0e70bf9))))) (q (q (q (q (w 0x74c14c4a579b5e 0x28ac6b24a5d83aa 0x2996749850894bf 0x3192533c6650841) (w 0xf3a1d9c6670766 0x3d0443c43cf8592 0x29ae56e885894d3 0x29be3f982a710b1)) (q (w 0x1ca2312c6251061 0xa5a394c1f7067e 0x354a538c2991fe2 0x68c40c4a758786) (w 0x206c3e888130f2e 0x15e4238852c8347 0x29e63a587a094ef 0x21dc41288830f36))) (q (q (w 0x62c1788a77079a 0xe544bf479b831a 0x2a06412889114ff 0x2422541c1831e35) (w 0x242625582c91b92 0x2a262c5858d0c39 0x2a4624685510af1 0x1b1454cc5131081)) (q (w 0x23ac1a9ca9106a6 0x13a42054a9b85be 0x16479f8165018a 0x39740d540c58e9a) (w 0x2a7642c876d19da 0x1baa54fc74b06b1 0x91e1238aa1866a 0x20c2551c65310b5)))) (q (q (q (w 0x1f43618aa59522 0x11a60c784690316 0xaec03b807d1039 0x2abe414818f056e) (w 0x2d5a558c0811319 0x17dc34044f589ea 0x2ace53588888d03 0x20943d582e505a1)) (q (w 0x16344ff42d19072 0x8ec1b849ff8b16 0x1a7422986b4956b 0x114e1ca8579144e) (w 0x1ad635a83990d89 0x14342298551132a 0xd3c1a68fa70a1e 0x39c0c580950232))) (q (q (w 0x2b06071818e9573 0x2b160c581191f4d 0x2b1e0e98eff0fd5 0x267e0c7899f0315) (w 0x267c07180dd067d 0x2b362dd80489593 0x217c52e87d31419 0x3a6c415485f831a)) (q (w 0x1b3c48c4ad1905a 0x8340774ad58b72 0x5744418ad50092 0x68c56886090306) (w 0x68e452886682bb 0x4644338d5910b1 0x29cc1f9460981de 0x1d5425f807507fe))))))))) (q (q (q (q (q (q (q (q (w 0xfce2bd85771192 0xfcc3ee89e91099 0xc8c1a443ff8092 0x83c688800709de) (w 0x1824001826107fe 0x15dc2a08a7d13ca 0x3441b28183072e 0x16c40d180df01ca)) (q (w 0x2e4c3cd41a38cfe 0x20e40d18819102e 0x57633f85b102ba 0xb241e483610d9d) (w 0x60c2b585bb0552 0x1c8c2fb85d3083e 0x31740ee41a38cfe 0x112478e82c70286))) (q (q (w 0x1a044b18abf09d2 0x93c4ac81a30ac2 0x19fc39185f7126a 0x68e1c9886c8287) (w 0xe3478e811906e9 0x1a044b186af09d2 0x50c0d187970ac2 0x17dc4ac82351072)) (q (w 0x1eaa0a1c15d0cfe 0x39b44184361823e 0x1eac4f488430afe 0xcfc441875d10ee) (w 0x63407280df00ee 0x21643ae83610316 0x28321b0c1431072 0x14fc43b8883110e)))) (q (q (q (w 0x14ec20f8d4f0036 0x464094812510ca 0x29cc5fc85b90102 0x15fc4ad8be287ff) (w 0x12d41ff8853047e 0xe344f343ff93a2 0x13a430086ad0a8a 0x274453e86c707ba)) (q (w 0xffc02444e98ac2 0x20e41b0856109d2 0x20940ae874d0286 0x56419383b68287) (w 0x1644ab84bd0a66 0x180c2fb8dc3018a 0xb1c1648a9c82b3 0x2c4f7818302b2))) (q (q (w 0x16c439189350286 0x56633f85f70ba6 0x15844b186590825 0x16c411a883902b2) (w 0x5660a1867f12b2 0x1e6a0aec32d05a1 0x21641968867025a 0x3e4432243279072)) (q (w 0x5721b0c9d1096a 0x20e417283610ac2 0x50c0ac83270e9a 0x107c81588668287) (w 0x20e433f88db0876 0x72440541598286 0x232400985cb0b8a 0xe5c2bd415d914a))))) (q (q (q (q (w 0x57420f84850916 0x220c096857f1c92 0x18440c1887710ce 0x20e40ac81430d1e) (w 0xa86150804882bb 0xaa42b083110f55 0x2e9c676890d12de 0x8d473085df1a22)) (q (w 0xc9e44185cb0b8a 0x46408f86cd0a75 0xfa41ea8a3686c3 0xbd4244872b0e22) (w 0x39406f80430a7e 0x107c1b0818b031a 0x21dc28f846d0c22 0x26e41e343b78fe6))) (q (q (w 0x209416882c30ac2 0x1714193823b0bbe 0x220c2bf83b70b96 0x184434788770fe6) (w 0xede11d898a864f 0x56441c832702b9 0x4c0c841438286 0x219c42c88a71192)) (q (w 0x5660c188770fe6 0x57600980df13f5 0x219c453812d1192 0xc9e23681830fe6) (w 0x23240aec15d1149 0x1af21eac8191726 0xffe09687d310ba 0x20e42df832702b1)))) (q (q (q (w 0x104e03b818c864f 0x22243f986b910b1 0x13ac0478d86897b 0x15a42b08085080e) (w 0x20941c68f5316ae 0x3ae41ba876d0f56 0x177c11a81710346 0x10ec2e985dd06c2)) (q (w 0x20e444484bd083a 0xc9c28f85bf0cfe 0x56441c408f8286 0x20e41f9886682b3) (w 0xd941cb845101be 0x214008820d0092 0x68e0a1808f0306 0x90c41e8df71039))) (q (q (w 0x3744578eb90476 0x209409688c901c6 0x1fcc4338883114e 0x68c41c818310ee) (w 0x68e047815908da 0x72429f84bb0941 0x50c13690068487 0xe3c73c902c864f)) (q (w 0x22e42e585c700ea 0x39844c6857f1ab6 0x21dc3f988831112 0x21410688390092) (w 0x29621cbc46d0a3e 0x196425a8537086a 0xb942b086410c8a 0x220c41282d10afe)))))) (q (q (q (q (q (w 0x23c19383971072 0x39ca047c1a30286 0x11a20a1c34903f2 0x21643f9887701a2) (w 0x190432e89028347 0x1a6a0a1c14305b2 0xb4648186390b86 0x33b460282351a21)) (q (w 0x50c168830705be 0x19fc144824f0346 0x1fcc43b86110b7e 0xd2c1ca88591522) (w 0x50e55e88d5043a 0xb7c5038d1b0c85 0x4641a988eb0cba 0x50c02485b90556))) (q (q (w 0x216446a8abd043a 0xcb443b87f31122 0x68e02b876e8287 0x2832127c41f15cd) (w 0xd346028bf90e1e 0x235455e82e50ca6 0x21dc3f98891104a 0x23c41c814310b2)) (q (w 0xb020a1c5bf02b2 0x22444338a4f025a 0x361c2a0889682b3 0x194c2ef8825144e) (w 0x107421d82890ba6 0xe5455e82a902b2 0x16fc43b88391122 0xb463e986bc8583)))) (q (q (q (w 0x50c047867f0581 0xaa46c380848287 0x295c55e8049104a 0xb0643b88891b5e) (w 0x21744318a571031 0x20e41608890864f 0x50e04785bf0286 0x219439a82ab0be9)) (q (w 0xb062dc80810fa6 0x22421cbc4ab0909 0x2a6c32043f3811e 0xe663f988770732) (w 0x101e11d85e90b8d 0xe641a9865d11d5 0x26521ccc7f310ee 0xb7c47586c501b2))) (q (q (w 0x1fcc43b86410d3a 0x3541ac44bd865a 0x1af415f88050fa6 0x27c25e865d11d6) (w 0x21dc1448d870e7a 0xcb410e82a90fe6 0xb7c38482f281ab 0x24646db8129024a)) (q (w 0x1fcc43b80491cc2 0x10f406a42f39106 0x874196839910b2 0x35655e8395078e) (w 0x4a435e8a9f057d 0x3544128a81069a 0x87420382f30512 0x15fc55e8159078e))))) (q (q (q (q (w 0x184443b87f31106 0x50c41c83f3072a 0x27d438f40d5811e 0x22244d284810bc2) (w 0x87443b87f31106 0x22441ca8abd11aa 0x50c047883901aa 0x171c6e885ca811f)) (q (w 0x1cec3a28da706d2 0x3561c783910d8a 0x50e11d826f0b8d 0x35410f8217197d) (w 0x5662bf83c70796 0x172c00980430669 0xdac1b4818b031a 0x78c3a28da705d2))) (q (q (w 0x85e1c783910d8a 0x201211dc0690319 0x62c1b980a305be 0xa8615482a084df) (w 0xba6248840115b9 0xbce41c812d10cd 0x21641acc421090d 0x39c153850907d2)) (q (w 0x1fcc28f8647104a 0xe3c1c8898486d7 0x1247308d5b0562 0xaf428a439990ee) (w 0x2ff45b08831107a 0xe64144820d104a 0x10f439e80110d86 0x4a452488590876)))) (q (q (q (w 0x107c3f98877024a 0x12d4264836b1112 0x1eac2b08f1d0df2 0x47c08c889106c2) (w 0x47e04782f31072 0xff2179c08f0c8d 0x29da1b0c9bf1e7e 0xadc40e436b8a92)) (q (w 0xe6641480770576 0x17dc46b840f1365 0x16c44cc88d687e7 0x83610680488803) (w 0x47e08f82f30b6d 0xf1a1e7c3cf0091 0x13e2207c825115a 0xdcc1e3821d01be))) (q (q (w 0xcb455e818b06ea 0x219c1ca812d081e 0x47c04788771072 0x12f61d183c88903) (w 0x11f422580470865 0x1a6a219c0e5166e 0x220a225c58f0b1a 0xa9c42c85971572)) (q (w 0x147c3f9882501ce 0xbcc41c83950896 0x4640478481023e 0xbcc41c8395081e) (w 0x19944b1408f823e 0x3ccc79f842107ca 0x47e1d98ced058e 0xa9e51581190b2d))))))) (q (q (q (q (q (q (w 0x201a047c1ad011d 0x39c22842c794ba 0x1c84226855685e7 0x2abc56484dd0312) (w 0x1f7442e857b0af2 0x21445c98129025a 0xaee15d83ca8767 0x222c41a8a7f1041)) (q (w 0x290441d43e59baa 0x404c415440f905a 0xaee1a782ba88fb 0x23a240c07d1581) (w 0x12040c844e98cf6 0x1f54416882b1026 0xd3442f4191905e 0x194c24088d50102))) (q (q (w 0x2174426881910d2 0x25244c18a5289d7 0x232409680131c92 0x16c40c884eb114a) (w 0x28aa275c67f0b7e 0x20d4409889b05d2 0x20bc3ea882d1056 0xe641d9818c89df)) (q (w 0x213440c88630902 0xc9c3ee885d1e76 0x29cc0d38816864f 0x3e2c516850d01be) (w 0x4c1b284bf01ce 0xc9c45288c9025a 0x13a40c184eb09de 0x69e047835b0b7e)))) (q (q (q (w 0xc9e0c8812d14bd 0x3f0432284c30341 0xb942bf87fb0286 0x213440c88611052) (w 0x64419387dd10ba 0x23c1ad81a709d2 0x97413980588323 0x27a20d3cd5712b2)) (q (w 0xa0c0c742739062 0x1b0c43782728507 0x63c0c6828301ca 0x123420d4283889a) (w 0x21bc086827302c6 0x4361f886370306 0x12444ff88430835 0x9ca086c3f1021a))) (q (q (w 0x4341ca8a910896 0xa0c03e8077067e 0x1bb2086c3f10c6e 0xe0439f84b50a1a) (w 0x2ffc0c487d31e3a 0x1f6441581830232 0x128c6e142838d1e 0x27bc4ab43278bee)) (q (w 0x50c16143818bee 0x210a1ccc57f02b2 0x8a419f8e93091a 0x143c31b850900ee) (w 0x39c5b08a2b0902 0x20ac4098a2d07e2 0xece0c1882f0faa 0x1d1408185891b4d))))) (q (q (q (q (w 0x28ec4cf8125069a 0x40e17280e71456 0x207c1f88ccf18fd 0x11fc16483270206) (w 0x28b2164c68f0eba 0x106e0c182250a16 0x113463b80e50581 0x329440f900917f2)) (q (w 0xb240818049034e 0x1a3c1d9841b0eba 0x644274867f0c22 0x2212160c08f0306) (w 0x11a2164c86b0ca6 0x39c08183950896 0x1b0c209833e8207 0x11a4418863701ca))) (q (q (w 0x209c51683f11522 0x60c3ae81031036 0x7e469782a08827 0xb944d88abd180a) (w 0xecc209881710b6 0x1bda150c4e90582 0x22ca160c6db0a26 0x2c7435443998732)) (q (w 0x191432c84b514b2 0x11fe2bf841b8c82 0x43640b87d10219 0x20c450085ef0c39) (w 0x34bc2bf859b1792 0x40c141884f10aa 0x86400a834d067e 0x25401f812503a6)))) (q (q (q (w 0x39c5b08a2b1362 0x60c51683b3021a 0xa8427481910a3e 0x1f9c6c687f6821b) (w 0x189210cc1d503b2 0x51c64f84691522 0x206c40987d1104e 0xbec41e4283902e)) (q (w 0x34bc01f8125072a 0x1f6442d8855002a 0x104c4d88b611456 0xa8408683b30506) (w 0x158478c428389d2 0xece2ef88ee85f7 0x208469b8d8d104d 0x3a42209d009103e))) (q (q (w 0x107c32289a5096a 0x10344ed836f06da 0x2d121b7c1192012 0x91a234c489170e) (w 0x3740ea804104ce 0x91e009897f1d72 0x12365fc8d2f0679 0x620ecc1d90e51)) (q (w 0x333c19e44a38956 0xcf420e892a89d3 0x9ca275c049091a 0x205c652844d0772) (w 0x60c0948b93083a 0x12433f87d11036 0x13be02d848484e7 0x107425584f99032)))))) (q (q (q (q (q (w 0x16e46b788170eb2 0x19fc0d3882704e6 0xe341ba42738092 0x2a1c20187e08a27) (w 0xcfc09b8881197e 0x24fc17381f9107a 0x20bc28f843d062e 0x3ed44d682890faa)) (q (w 0x11b4419818f1356 0x155e20682308a8b 0x1ec17382dd03d9 0xbba2b4c18f067a) (w 0xfdc0f642ef8612 0x16b417382dd0aae 0x80c446833d1102 0x20cc40987d5105e))) (q (q (w 0xcf4177833a87ef 0xbbe01f820300f6 0x11413283352049 0x38c0c48dcf1a86) (w 0x11c4ec418981ba 0x8ea03bc077031a 0xbbc0c7423b823a 0x17f441542ef8316)) (q (w 0x185c34f4557905a 0x20c2af86ca8ad7 0xfc05080130abf 0x10ec4c886908b37) (w 0x230c466897c8b77 0xf6402885c38332 0x303c39e40518332 0x10f464288c70beb)))) (q (q (q (w 0x230c2a58bb48c03 0x221c29383768c07 0x1ffc381437785be 0x10b41bb81e30e12) (w 0x40245f185cb0bca 0x8140fe87d11036 0xfc44ff901683fb 0x143c286849115ba)) (q (w 0x10b623e840e86ef 0x272c07480e11241 0x20ec2ab848f1416 0x12fc539882b081e) (w 0x54422088468a4f 0x3d047e846258012 0x143c4d58e928c73 0x1fec57e86451dfa))) (q (q (w 0xb945fd8add120e 0x1ebc3db87bb0f8a 0x26ac53246438f7e 0x143c15c8aeb0856) (w 0xfc45248efd15ba 0x20bc41a889b08fa 0x36b41bb46658eba 0x2f52340c4910b7e)) (q (w 0xddc5fd46918a96 0xfc44f687870d37 0x222c1cd87a68d53 0x15e456e847d1e76) (w 0x2914242439b986e 0x10e621d84390d97 0x286a365c43b0d95 0x2a1c3ad46cd8aaa))))) (q (q (q (q (w 0x2cca37bc8351872 0x20ec3ad8799093e 0x3d042bd4703906a 0x3b243ca8c8a8e1f) (w 0x12d468c85ca8e23 0x28a43bf471f8c8a 0x124c5994721952a 0x20ec3ad87991056)) (q (w 0x180c53681988e53 0x159e2b38c148e57 0x2b2a39ac1191829 0x1d5659f8c0f118e) (w 0x20e444887f110cd 0x176e2ef85da8f2b 0x191408c841f0a79 0x241c172897f13b6))) (q (q (w 0x824024453d8f86 0x96612c80488413 0x12212bc2570091 0x82c024420f841e) (w 0x97e144825e8417 0x122167c289059d 0xb14024425584aa 0xa6e14d8048858b)) (q (w 0x249a3cdc97d0091 0x25c402447e18512 0x20164bc80488fe3 0x2d3a405cb450091) (w 0x1c5402448298512 0x210e1448b028e2b 0x122428cba70091 0x3184024485f985e)))) (q (q (q (w 0x21b6628804890d7 0x122443cc830091 0x338c0244897916a 0x22b66758048914f) (w 0x122457cc630091 0x34ec02448b592ba 0x232669480489187 0x122466c2891acd)) (q (w 0xa2412e49039c42 0x1c8e144872284bb 0x12220ec2890839 0x2454024490d9a22) (w 0x20264048048922b 0x69a493c2891c51 0x13402441a78512 0x24fe6c18048809b))) (q (q (w 0x24c2230c4610091 0xa243b249318512 0x25261448cda8ecb 0x1224abcf690091) (w 0x337c02444cf899e 0x115622a804892b7 0x283a126c24d0091 0x584024495d8512)) (q (w 0x25be7e9804882c3 0x1224b8cc330091 0x257c02449799b6a 0x25f61448c5a92bf) (w 0x1224c1cf550091 0x159402449919fca 0x26567ed80488acb 0x1224cccc5d0091)))))))) (q (q (q (q (q (q (q (w 0x164c024408d811a 0x1ec63d880488b27 0x842019c2890065 0xf6402442118512) (w 0x1386270804887b3 0x1224cfcf3d0091 0x9f4024422d845a 0x269662b804884fb)) (q (w 0x122065c0cb0091 0xf402440c38186 0x6600c8048807b 0x12220bc4170091) (w 0x104402449b99eae 0x21ce43980488823 0x1222a5c54b0091 0x181402442d785ae))) (q (q (w 0x76e0ed80488c0b 0x122263c289098d 0xc5c024410f821e 0x24d649a8048862f) (w 0x1224e8ca210091 0x151402448e791ce 0x9ce14482728a8b 0x122251c4a30091)) (q (w 0xa2427544e989d2 0x13ae34880488513 0x1222e1c5c30091 0x11a402446038c06) (w 0x146028804888d3 0x122348c9090091 0x1cac024411f823e 0x26c0108be88093)))) (q (q (q (w 0x2c7c0788c848e57 0x66c06880b51302 0x170a05ac19f0332 0x2b2a028c051087a) (w 0x24266078b3f1966 0x1f224f2c7ff03c5 0xcb433c49e9811e 0xf2c0fc82a293df)) (q (w 0x70447342a3978a 0x180c457819a91cf 0x262415482bd1a7a 0x7142dd49fb8796) (w 0xe4c401887110ce 0x27ec4a188e70f56 0x27ee43b87f3065a 0x6f43018cb30361))) (q (q (w 0xcb44fd819f1a62 0x27ee444883913d2 0x4c7be81710105 0x1b7419e86c90e6e) (w 0xe441b4823d1b7a 0xa4c1a7834d0a2a 0xac445c8bc11a86 0x21dc3f9846d011e)) (q (w 0x23a45ea40839112 0x11ec0de8cef0362 0x352c041819f1a62 0x27a4196883913f6) (w 0x321407882808107 0x1eac69e81990336 0x17ce13885f28d93 0x2fdc24a88710b56))))) (q (q (q (q (w 0x13743648087057a 0x16fc80385790d02 0x1a3c44488590922 0x216405a808313d2) (w 0x20c4f4832d0a96 0x357c0ec8dfe810f 0x124459b807f00f2 0x20e442c88891a96)) (q (w 0x16fc1968083010e 0xfcc243408393de 0x180c4638e68810f 0x1b546bf8980816b) (w 0x6f40d884e1118e 0xaa47b141d9833e 0x21f46558495846a 0x13d408f88670f56))) (q (q (w 0x1d8c23b411f9072 0x1db4249857b0af2 0x21dc28f8693079e 0x290c4b143cf87e2) (w 0x16c420085750916 0xfc42fb85bf079e 0x152c0ec811f10b2 0x2c4f789e9065a)) (q (w 0xe347af411f8106 0xf3e15484a70792 0x168c2d48c3b11ae 0x129e6ff88588803) (w 0x15f41968d4b0802 0x1006041811f034e 0x129c340c4ab010d 0x69c2be84011a62)))) (q (q (q (w 0xcd2041c083023e 0x714484411f81d2 0x22241198871149e 0x14fa200c891072a) (w 0x36f439e823d0022 0x3d144748d5f1dfe 0x1fcc67788e70406 0x357c4c744a790ee)) (q (w 0x13ac1018f450d93 0x1eac253885911d2 0x10040cf8d31036e 0x2224448839515b2) (w 0xcb441c87f310ee 0x165a200c08313d2 0x254c23444a7827e 0x65236ec43b0b2e))) (q (q (w 0x152c0ec41958232 0x6560ca85248e6f 0x80c19d80d101d2 0x2242292c3c5055a) (w 0x704275476391aa 0x15045278e090df2 0x16fc196865308a6 0x1434287889110ee)) (q (w 0x1eac80c886688a7 0x114c275ca051416 0x1cdc3b18943069a 0x20e420089e9065a) (w 0x64a229c0831122 0xcf437cc11901a2 0x36cc0fb82e512fe 0xaac37186db0e5a)))))) (q (q (q (q (q (w 0x38bc1a7834d1b7a 0x21dc3f983c7157a 0xab40ca41f7872a 0xcec1e280d101d2) (w 0x157c008873c832b 0x216411e8cef11d2 0xf0c4c78d430526 0x6fc6af87ab032a)) (q (w 0x7dc0cf8d31036e 0xe542298d4b15b2 0x20e43f988771122 0x27a404184010c22) (w 0x20e04785bf065a 0x1220cac1f91f59 0x37cc59b41f78b76 0x1006123818c878b))) (q (q (w 0xaa40b581f91be1 0x5c50444538796 0x143c09384bf0a12 0xfc2cb8451105a) (w 0x28ac5b080e70232 0x1f5441787b7106a 0x17bc0b8401788da 0x11441ff8dd51062)) (q (w 0x165c361883d06ca 0xfc09281d3002a 0x2d8407389b10232 0x2aaa092c46d1456) (w 0x1874245859916ae 0x20c46d388930af6 0x1b7c36287410e76 0x182c28a83c90722)))) (q (q (q (w 0x4943d787bf0f8a 0xd3c1a6801705ca 0x1a3c2df832d08a6 0x1eda1ffc08306b6) (w 0xae42fe4453821a 0x2fec56e83770b33 0x1efc3e287bb1e82 0xffc2df810d0f5e)) (q (w 0x3072086c08306b6 0x6521ffc35f1686 0x344479833d046a 0x67c21b83e307fe) (w 0x187a0cac97105ca 0x174c11a85df0782 0x3d04524841f0bba 0x19fc0d681950f76))) (q (q (w 0x3c644768eab125a 0xd6c041810d1912 0x27cc3be410d8106 0x7e419d80d101b6) (w 0xaa415e8df10eb6 0x1b2c37b41958796 0x1df447381f7038a 0x27c4196819506a2)) (q (w 0xf06041810d12ce 0x14543c8839112ed 0x143c3058cab0792 0x1b2c26a83650a1a) (w 0x27c447381f7038a 0xa8c1a682bb12ce 0x4341ad832d0782 0x86a0fbc5bf0106))))) (q (q (q (q (w 0x20c42b387ff01d2 0x129c36281e313c6 0xf2428a87710722 0x1e0c3ba860b1956) (w 0xa8c1a8834d03ee 0x20c1ad82bb0782 0x1e9a0fbc10d0b7e 0x182c3c38cab11ce)) (q (w 0x21bc41a82a306a2 0x16fc041835b03ee 0x166456e41f7821a 0x20ac44d89fd08fa) (w 0xf063ea882f106a 0x248c0cb82e1171d 0x3b44c042e18382 0xb860e088c705c2))) (q (q (w 0x13fc27e89930b49 0x27cc706857b0a16 0xcce1a580d10666 0x260475c81191ff1) (w 0xffe8088b39046a 0x213c367860b0791 0xccc2fe837689ff 0x16fc17084ff17f6)) (q (w 0xa8c17289670a96 0x14221bbc35b065a 0x292435482b90a42 0x12445fd8add07e2) (w 0xddc3c187750efe 0xd6c2df82a306a2 0x7041ff8a6c86ef 0xccc4638ff9067a)))) (q (q (q (w 0x1c944f687870546 0xb941bb8039201e 0xd6c2a585bf0782 0x4340fb8083065a) (w 0x32cc21c8a6c83ef 0xcce1ad88e71ff2 0x46406889751e01 0x180c0cc819b0666)) (q (w 0x20c086835b065a 0x1b52199c1f7033e 0x260407682e113e6 0x3c02170c19f118e) (w 0xb840d885c118ea 0xd6c4b3854b0666 0x7dc1968083021a 0x80c03d8718821b))) (q (q (w 0x1edc4168b610392 0x3a438c41f78faa 0x22dc19e8d5f03aa 0xcce1b482e18406) (w 0xac46ad8eff03ee 0x23043e241f78406 0x5ac1a7834d03ee 0xd94414841f0406)) (q (w 0x259c1ad841d19de 0x19f20fbc083021a 0x1f546a188b70082 0xda417282e086d3) (w 0x356c15d88b9061e 0x4c429f42e18562 0x357c6de85670022 0x3d644318725178a))))))) (w 0xb843f58039106a 0x19fc20e8cef06ca 0x7dc1ad85bf065a 0x98c083021a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,139104395567159),(6,98967590600851),(7,84122303471632),(11,39881606752367731474112426616218304544),(12,8892267506062165671982),(21,65288783381669163635449991),(24,70125667467950870095929479),(25,76473450479735695974989871),(28,131952066846832),(30,1117006519592108078),(36,581897711784306265016346312750),(37,774704908217745549),(38,72845861012834956428271662),(39,14026506272),(40,70729798237271919462441006),(43,1134975281120149521),(44,1139543212648005808),(45,111608819572762),(46,65893320177534707198853134),(47,113811735502881),(48,61964384938171274156474513),(49,1139513522344140947),(53,129206173646963),(54,43985766850567),(56,1080947480969576527),(57,43433863757841),(59,508950190749900811),(65,136355213951031),(66,136355549470854),(67,9335169526511544434895),(69,76171477306278363417411756),(70,6899793932026177134622),(71,16644522015),(73,8855148803290573307934),(74,2176968032515577339926),(76,119309226369078),(78,977381185301667894),(86,563012081130143773),(87,134700644655253),(88,1080984319642722416),(89,9187428918740993122419),(90,71031107237865655508516897),(92,14161666199),(93,103366643761299),(94,120960977551507),(96,8855256894083166601248),(97,1116995523334848558),(98,626472622171607635956560248947),(101,1085497817961938990),(102,1085496717980836020),(105,129207314800774),(106,20605366689101527227497837320527478818),(107,1080992561147805795),(117,4243160996958571937803),(119,1117012566637494406),(125,7600878292668575506474),(127,14832836815),(128,72543592777034791599390752),(129,34759532165226851748544543),(130,113812004331655),(131,9298140877038586953744),(133,481917599077490714),(134,9335133494412700999726),(135,460569009612011408488095957038),(143,14942110416377483509770),(146,2676409323646127663004961907786490703581020191),(152,76473413586240400253181984),(153,143611321533501596293037899782),(155,222846737750257574251306500102),(157,15704342561),(161,481939040158228525),(163,1080977172481114166),(172,2515303550915713772866478782300192),(173,87421711753355),(174,19109802600154816130347800880037969935),(175,10994750418568285085706),(176,100066228879406),(178,14228750536),(179,136128234695661931065241579828655627149338),(180,6715331001493094449206),(181,6862900427386754883622),(184,7584186385),(185,4243233067198000324659),(186,72543629544399607316701226),(188,66195588399807584363438178),(189,8855256872087565099034),(190,1139543212715114672),(191,1117012568382341152),(192,129758143275051),(194,9335174030107010637969),(195,626472622134709627167687671923),(196,262460819782238566385962934295),(200,981897980946939935),(201,716157013416132753),(202,460561753584716543998931877920),(208,289694593767671269925884936202),(209,1134986279256711200),(210,1193225997353045569094503711557484119368810506),(211,9335137998015013797935),(212,842266599142613106),(213,50582836731921),(215,1080983767806574704),(216,10200817688),(217,32438814482449),(218,16107626608),(220,19109680905698101652654307808546906138),(221,48383813427217),(228,409868250168680467),(232,80273610948643),(236,1085454930632097825),(237,71032730817071915744944174),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(245,1117012564824948768),(246,264949393471234821048244518918),(247,139103053766856),(249,8855274856800871374880),(250,76171514199766512648708300),(253,247605841542273417491121324046),(254,318534537707659419848771036717631068782631),(260,100616656707630),(261,92919940833326),(262,1053944579668107310),(263,100616522227758),(264,1080943079164600352),(265,100066833784966),(267,168799163815690331263025957999762150260767),(268,138554169499683),(269,63228026224662),(273,3793263735438554786575352534868118),(274,1139547611097399374),(275,9150409306712652701724),(276,2332672716476828091473486665662479),(277,9335174030109896728734),(278,102816552149038),(279,8892172917275247042606),(280,2515303549404298113320173177192482),(281,563012082002780192),(285,144132232452382731),(289,1282428976983931286263464048971205446595592198),(290,10994520702001000833034),(291,2332739565541955787718727924113423),(292,10994736881380184383498),(293,102815948431406),(294,132502762119214),(295,13623746574),(297,131953543487632),(298,102815813951534),(299,129205167022126),(300,129204093018158),(302,76473450479738993033707567),(303,1053936882281431087),(304,1053944578930204810),(310,74962256181067140546428959),(311,19109822904841900322993826641530314778),(313,40047760199846153795747622206100996127),(314,1245217),(315,9298240006267967348906),(316,14954991468520996738642220656116252678),(318,9298240006267967332398),(319,450647957179610338971116322833),(320,1116980129299652742),(321,927843785537486879),(322,138554573168781),(323,102265050841121),(324,319902979369541903185352549192653580001302),(333,97318256042030),(334,96768433111086),(335,1053921485226065969),(336,8892258487313541365791),(337,4243016880121228673056),(338,1139540462124204093),(339,8670956116765028122655),(345,9335174027361318961352),(348,247616118666262871633027153943),(349,62126098292768),(351,2271877479334687806636249575604240),(352,67792656246367373371678969058812035106),(353,2515303550915455509441148015181858),(354,97318121644078),(355,3689565013364695097358),(356,623992506203507665308861448224),(357,76473302833720013427794067),(359,797231703320035375),(360,2028387053007461865898507810070534),(361,626472924366164547869290889416),(362,6107562013),(363,6899902026120057217070),(365,2535581007247792588184224021217314),(368,460548455400916980049379713056),(372,2292159900726842106442017652596763),(373,11289668611578937106450),(374,1116995522596659334),(375,34456525929053301963481110),(376,128648968003619),(377,8043298378476714983455),(378,1787947744971800582),(379,102816485367922),(381,1139532216457740321),(382,119859049611398),(383,9003069574291767058546),(384,91812912316438),(385,819754100241612915),(386,11811536939),(389,30789882765344),(392,32438814507037),(394,72542264476298513800880160),(395,70729023257778215176224790),(396,1116996623651766304),(398,9335043393282626437235),(399,76473745650166570851860680),(400,2271877493237445426181375760056354),(401,139102986379445),(403,76473745654670720167706769),(404,824246153117777944),(405,9335174030106943537182),(409,2028392006883645074165723256152104),(410,1823976541990764550),(415,1841990940500246534),(416,9150422788918191980591),(417,614088988508455115993230065691),(418,842273747041992855),(419,100616522424474),(425,2535548812342703943442091443748889),(426,25841274978329),(428,132505379922118),(429,2039922),(430,4132543599405718667321),(431,75263602079690012673384598),(432,76473450479735144071774322),(433,14160543766),(434,14630674533),(436,30906701085023727237973669755230740520),(437,3357663223379833077775),(439,38884361175059946473260680725144191003),(445,960676230792383571270142574626),(448,626470506330021849076357005456),(459,132505044336785),(460,326709954678281184629835832357489398267936),(461,5111761497233135994677617039630368),(467,1053962173465280683),(473,1139525618113151085),(474,9150404799262586306577),(475,517972785986232365),(476,15089589792276010352650),(482,43985767112743),(486,409870998947749899),(487,626472622171607630461082673184),(488,9298240006267967594703),(489,9335115471219240378523),(490,296757132197643645547159503421518861565983),(491,4612136397083970347034),(492,8634058125026505605166),(495,121510733349021),(497,136903761952921),(498,623994323392626722030972960799),(499,120410416431258),(501,34758831188952601950822447),(503,4612203982416274448410),(505,9335169526511544434887),(507,579412160151302867823138037782),(510,9335038901779036323954),(512,2332739565541955787719278015496215),(515,563008783870550061),(516,9150666037732418379808),(517,1139531116342476954),(518,563013182924087338),(519,9298140900128331350048),(520,132503701921838),(521,623994323982922532389678137391),(523,9334894760748007702574),(524,62126098341930),(525,626470204061646435667772457010),(526,8670987648569691291695),(528,132505379938511),(534,76171182054774999538417696),(535,12175256455500821782538),(536,262473514573408822846990909450),(537,17614096556630147629765161691597914126),(539,129206509478033),(542,14698537099),(543,842273747646120104),(545,995415378242396298),(548,98967590625448),(549,8389435452),(550,43435876941838),(552,8043298378475171471382),(553,76472158986940063462932512),(554,1058448728715903022),(555,1824012830304206920),(556,986399382491603098),(559,34760307072611277567426591),(560,6936818037214422122542),(561,129205166882862),(562,8634058098083973447710),(563,8634058125027646464134),(564,932356185755303982),(565,1819518574713471015),(569,4169450603847161864234),(570,83016886444082),(573,16644276257),(574,1080977172749492282),(575,626470204061646435667772530738),(576,355814609279770631),(582,510086304339736192815978504214),(586,3288711211),(592,1747451636638908488),(593,8892262988718240047150),(594,1139531115805499549),(595,1058466322848145565),(598,76473450479738995181224081),(600,995410430440046736),(603,1117005966949474319),(604,1121498023584948377),(606,68722698330144),(608,1080963976328511511),(611,8855256872089175842838),(612,120410819158130),(614,120410684416114),(615,98967590600750),(616,9335137998013873062076),(617,8080516178031825715357),(618,8043483056851655524384),(620,8670956116774760177821),(624,8892051306889826410542),(625,98967926169768),(626,116562259992721),(627,114363101438023),(628,792663774342791190),(629,9150301217021718364192),(630,1139543211641364653),(631,936862530335891482),(632,2028389531003566467373077434023942),(634,1139543212648259791),(635,100617126207534),(636,65894131946877140007829530),(641,9186852390910829125654),(642,91812979466262),(649,103907808591898),(650,62127574745120),(651,76473745654644329338511513),(653,15052993574142812094489),(654,9335174030111171772494),(658,396188871062270432636318441519),(659,41875103942605961540012643362279972896),(664,1837523629186318408),(666,1053958324973297819),(670,318540853650121417023528613295471018303518),(671,1751918947952836614),(674,21376903659348400976158832281620010765177824960534),(677,129204831215662),(683,8043708259922902204438),(684,9335115471219240435867),(686,98967590600871),(687,193128923104871765245213884422),(689,1103484175300837491),(690,72844680538322124657705006),(691,9334570465285919662106),(692,156547669236452464418905822690118446866454),(693,4612194975768251957297),(698,16443531378),(704,76473708738656327737770163),(705,1917155),(706,8634062628074497925234),(707,9187564032779678744752),(712,1085495068377948360),(713,1085466478256726062),(714,1121528814138679501),(715,129207314800794),(717,23575307996205114928005135),(719,10671570967),(727,1621357445551554600),(728,9335137998015014060238),(731,1116992765293748250),(732,355810211233259546),(734,30239925518367),(737,8633913983998362730542),(742,132506923425997),(744,824246153520488583),(748,1058448728715944075),(749,1058470168655405131),(757,309519165997517732022256468002),(758,15636938790),(760,13429734148749316948012),(761,37480722275694266527842365),(762,74961481210674655437865094),(764,9298212975317508284491),(765,616566986015657720641381187614),(766,63228026150934),(768,9150571462688523935833),(769,8670789457747272319022),(770,842259994824155166),(771,72544293987523164351414387),(772,74961444524365283742081131),(773,284758249259471809359626248238),(774,1135037413930401964),(775,100066162573335),(781,6714970653592272502815),(785,8634058098081557733406),(786,1058466319626756211),(789,193140106259071069617402273802),(793,20605062326672777517428756394535043100),(794,34456525933561300644003871),(795,63226616471571),(796,76171182054774997659156510),(797,309519468192151216123768569928),(801,39881586467482247743871269057203535902),(803,1499250),(804,1103502317779632242),(805,16443138162),(806,134705409581170),(807,134704335839346),(808,15235178610),(809,309519770349819125342000234528),(810,124808731189362),(811,1099002567986659442),(815,1675403390463148084),(816,1675407238955171892),(817,481935743771074586),(818,4868288392391880323566403299237920),(819,139104664068210),(820,134704470073458),(825,9335169526508390031475),(826,842271545871089778),(827,132503030833198),(828,16644489331),(831,1859699),(832,9335169526511544426641),(834,128098406686767),(837,76171182054745309906165792),(840,5111763977948954719372634825564206),(841,1139540462795399282),(842,37480722140563735369343010),(845,508965038049583136),(849,7181254691),(850,1103503417425625244),(858,4560672553226642307051826095192271785560440866),(859,13893189766),(860,284760365101156687526863568927),(861,55314481241974689728036890),(862,14315123789751604543522),(863,2312442300355490579888528234397719),(864,14942272545964605792262),(866,15089887040847405711394),(867,70730278001253119375802483),(868,2028436572725133148342162985074721),(869,8855495621703433289872),(870,68726724976669),(872,8855419053354955046941),(873,3186971),(874,10470162465),(876,3318043),(878,71032472508608931248431150),(879,14794739135668052885538),(880,990912328773484659),(882,9335169526510537777267),(883,3186987),(886,13724936100422196297810),(887,3186995),(890,716158662482223249),(892,716156463122440215),(894,2515266397298923014271456770277404),(895,14351922699557398528015),(896,80273610948709),(897,76171181910632320853295136),(898,17531121683048928624328710),(899,3285353),(900,30225064163442769520640010),(901,711649014735487006),(902,15089589791726120427526),(903,8855364983771147534366),(904,9298086840444961030176),(905,33853944816845430664527916),(906,6899902023371278147630),(907,309515236398254119927551426594),(908,16616587303057544092882480982233595910),(909,122407096755090495409217558),(910,9335169523759611019379),(911,66194370739048437453832234),(912,927825092028284983),(913,626472622171607639805521715247),(914,1080944184179867760),(915,136901680382006),(916,76169927532035308603785248),(917,8597119596484363550865),(919,14942074387581001416719),(922,85219869425755),(926,136349240868998),(931,1053922586415644778),(932,130307833077937),(933,14351814606019314769930),(934,9335169526510470668403),(935,9335137998015013806219),(938,76171182131343338285293721),(939,824246153520504977),(942,647203),(946,70729060223369592003510319),(949,842273747041992818),(955,70730241049186286936604787),(956,1085497266461343889),(964,6936818046562150465651),(969,91816939315270),(970,9298276025716452515869),(973,1053944578527420462),(976,117269752556261899925921871),(977,8670811918013464576031),(980,6936818044912748806259),(984,8670866033784344625198),(985,8633787859016587034654),(988,138548129792033),(992,76471457997162163891142791),(995,1103481976277581939),(998,981884784525885471),(999,139102919286941),(1001,14351832620417824284678),(1003,837749804301860922),(1005,927821796849270862),(1007,981864992377716826),(1008,833263249386504239),(1009,58829979648079),(1010,3689560502618242146321),(1012,62871780418786778531545202),(1014,71031291804385585078034547),(1015,170157800676606225126056659271741363052578),(1016,15906218030),(1018,8634058124472252743730),(1020,1135006073687965820),(1021,481939041500487691),(1022,824246153520562329),(1024,100615985504289),(1025,4169414570652834480157),(1026,11409891374),(1027,30224916589484681816432654),(1028,6936818045460759494702),(1029,100066967732270),(1030,1139531116141191283),(1031,6899902032168378056819),(1032,563012078982660125),(1034,170157800433204927760358601093721859670022),(1038,136122750940485778154724214206602305159174),(1041,68312389427989571186147442),(1044,8670987639222432776239),(1048,224307083681868),(1051,9334894774494520754291),(1054,193132550029904561722414415878),(1055,34456525933561299637362717),(1056,15053106169081903046688),(1057,76473192009122788559372335),(1058,143617366974359995321851920390),(1059,986399379404505203),(1060,2988728365545343410202),(1061,950359589014364275),(1064,1139547061341233198),(1067,102814740168737),(1071,837764649587916846),(1074,2176931999320511864846),(1077,765704855117422638),(1078,71032730812578761746235438),(1080,1116971880008876064),(1081,6936818029516498550830),(1082,8634004031248475471914),(1084,9297870667658014490654),(1088,8633913959253377761318),(1091,7305734899341093560366),(1094,70729023455969587753336879),(1095,517944196267687955),(1098,8043618171435868438560),(1099,129205166981166),(1100,14757953768549930926130),(1102,7600878292667501633562),(1103,138549069316129),(1104,13893189833),(1105,15637995618),(1106,409860003831472150),(1107,824246153117777966),(1108,2170460491344405912926764312641542),(1109,32989308665867),(1110,6789226075724130082862),(1111,96767157788718),(1112,842273747042099354),(1113,594281945260685560309046706208),(1114,932356185352364078),(1115,30239791374378),(1116,62126165450784),(1117,1080983767806247005),(1118,409860005374984223),(1119,5866771764703908732982),(1121,8633913992795328143406),(1122,12214255649),(1123,87971601784967),(1124,846779545893888046),(1125,247603725516224686323537100806),(1126,72543223797119520225722415),(1127,1116996621100769312),(1128,1135009372893020214),(1129,68723436617776),(1130,68723436617760),(1132,7490080713748104462364),(1133,1139543212648317130),(1134,1139513522008596634),(1135,100059182383134),(1136,1134987379708313724),(1137,6862904954082770862138),(1138,1139531116141191322),(1139,87421711753262),(1140,716158662683549841),(1141,74955503988154381854113816),(1142,102265185058849),(1143,1139540462124204220),(1144,720663361889706131),(1146,120409073901718),(1147,842260551895662682),(1148,9150301218122102784090),(1149,563014282167058464),(1150,138550948626493),(1151,68722698223645),(1152,6604452346227344367643),(1153,100616656527406),(1154,1135035759427665981),(1155,1053929181941620766),(1157,517963990899630106),(1158,1085468126920122414),(1159,132505983983792),(1160,1080983221473689744),(1161,716155363745538102),(1162,9298240006266691870766),(1163,131955691233424),(1164,481918149437284378),(1165,30789479956497),(1166,1053962173465280650),(1167,132502963200105),(1168,2028466292353831391403458768814086),(1169,986375740105891990),(1170,8634062630277010899082),(1171,626468388938625793089275478063),(1172,119856431841313),(1173,981884780365078567),(1174,10604380193),(1175,102816753819802),(1176,8633918497493259206703),(1177,409868802474598422),(1178,1062978719373680686),(1179,8855274924974552252467),(1180,481917598876090382),(1181,247615816508504847537469120541),(1182,114363102060679),(1183,129204428562478),(1184,9298212941231439978587),(1185,136349642858551),(1186,74959341383857405386694688),(1187,990912328639144095),(1188,1053956123802296367),(1189,981884784526180409),(1190,53880767832111),(1191,117571393418083533951418374),(1192,129207784136843),(1194,129207314800838),(1195,819751900480061486),(1196,1139543212648317098),(1197,96767426256942),(1198,8633923006042299793455),(1199,129205167063086),(1200,1053944578527281198),(1201,1139544862318485724),(1202,76169189527141825707958298),(1203,2040035),(1204,116562125734033),(1205,8670951612621752713350),(1206,132502560841774),(1207,1062978719843835950),(1208,1139539913509019694),(1209,65892287042749350055206967),(1210,4243016879569996300310),(1211,247613398103517349159771635746),(1212,1058470171138678830),(1213,132503030603822),(1214,8855234372788240302127),(1215,517946946456313882),(1216,80273610948654),(1217,132502493650990),(1218,16616546738238336789559649685129617426),(1219,132505044328583),(1220,32439351377949),(1221,63229099851818),(1222,34155843964615892427595790),(1223,2028436572725133148342162716631058),(1224,851283145722650670),(1226,8670902060382340440110),(1227,131955220422673),(1228,96768365748270),(1229,25841341964302),(1230,1837530227665338408),(1231,132502292406318),(1232,20771337617172811610081555607171170331),(1233,131951059410991),(1234,1058448726903808046),(1235,91819892490375),(1236,409845160357314579),(1237,63229099368455),(1238,58830448975883),(1239,1139513522008613021),(1240,517946396431925279),(1241,1117025214578426056),(1242,31339235852329),(1243,102815948292142),(1244,842267148361449518),(1245,129205167005742),(1246,562982392705581081),(1247,1139539913039519898),(1248,8634062628076712550547),(1249,6715263390866586460175),(1250,1117012562073550870),(1251,8043708257723879194649),(1252,3948044602131592888331),(1253,68725584314442),(1254,8043708244529739661342),(1255,927828390562758678),(1256,9150571451692467929134),(1257,68723235094557),(1258,132502762373166),(1259,986391685037965471),(1260,62127709175822),(1261,563012083009732682),(1262,1121528812326428718),(1263,481935193209561117),(1264,134702725243050),(1265,981868287690743863),(1266,2028466283285891480484579008274438),(1267,11878760480),(1268,16644522142),(1269,1058470170803527726),(1270,4698071065),(1272,1139539913509298381),(1273,87421443293329),(1274,7584186441),(1275,120407261962397),(1276,8043618149447448150071),(1279,7584129103),(1281,14831779872),(1282,68725382578205),(1283,68725651185696),(1285,68725584363552),(1286,14315123789751940145186),(1288,87421510402081),(1289,48383209693215),(1290,76170370127768642862186526),(1291,10671570977),(1292,76171182054748602736312350),(1294,32439150051353),(1295,32989040082969),(1297,1139547061341741273),(1298,62129655373871),(1299,68726725247035),(1300,5906251855),(1301,30238717501466),(1302,62266395036628201723133983),(1303,62129588363343),(1304,1117024664688476366),(1305,284760364510833855572943831071),(1306,14905419600110645796898),(1307,13282160191211301306438),(1308,1058466323049701515),(1309,30790016974879),(1310,19109944599306474036130529156259725318),(1311,72544183234991232115433584),(1312,68725584298016),(1315,1625818158386462726),(1316,7583948874),(1317,30239791251481),(1318,247603725700723652258024210438),(1319,138555109883997),(1320,120410483581133),(1322,517963990228721695),(1325,1058449279075737739),(1326,3154403342),(1327,579421832443605242667394654234),(1328,15089999657227509891106),(1329,109412145684615),(1331,9335156015710917484658),(1332,76171182000705413717426206),(1333,1117005964869599264),(1334,981886983818403975),(1335,74961001388125214858272790),(1336,8855491099951125282830),(1337,7718191139),(1338,247724920090664991),(1340,145657470278598398939005237911994838999050),(1341,102816485294234),(1345,113254932422687),(1346,8634071641874446803144),(1347,62128581246993),(1348,7584129072),(1349,9298276025717794930720),(1350,12683968544),(1351,1139544860908806301),(1352,68724778967072),(1353,9298240006267967471818),(1355,12684034080),(1356,123315045737114001754816537),(1360,1346594981489491974),(1361,41874860328361451500134634384653664288),(1362,15053106169081970155552),(1363,819754099772031030),(1364,100616052662407),(1366,1139531114798727325),(1368,34155844108738227463258143),(1369,1117024662808395808),(1370,481918149437308973),(1371,1139547609687875765),(1373,85215842402335),(1374,68723436552224),(1377,481935743771099215),(1378,986336699053498390),(1379,131944549793827),(1382,9150670557824788332590),(1383,63228026224719),(1385,307042983687456028022492430370),(1388,136349642883127),(1390,62128581632032),(1392,132506990485703),(1395,5302206478),(1396,76473450488742895968469198),(1400,130305953980587),(1402,1378133375638200343),(1403,1139544862318362829),(1404,1085496717980950733),(1405,247605539200129040543652315146),(1406,58830449516621),(1407,13318999609771288756258),(1408,1058466873409265803),(1411,1139531114798792861),(1412,9335174029561348718773),(1413,8389304400),(1417,63229099991090),(1421,819742553691848843),(1426,534854176828936409132123234440),(1430,120409073909919),(1431,87421711761553),(1433,68724845707293),(1436,120407194804371),(1437,121510666248348),(1439,120407261962379),(1443,68727060914193),(1445,124806650757288),(1449,13960339531),(1451,129207314809039),(1454,111606604980306),(1456,30238717501454),(1458,1139540460647653546),(1462,9298244509318241714379),(1467,1135039612953682121),(1476,120411087610010),(1477,136351656902679),(1479,8670987648019868237962),(1481,8043618185727237677083),(1490,12212194965348715659298),(1492,98416425255046),(1495,1080994218401956011),(1499,119856968712225),(1500,990912328639144093),(1501,1058470171944542378),(1504,1117024653010133024),(1505,11031603344631304355874),(1506,517946396499173414),(1507,508936997617008665),(1508,29922832695026112912244742),(1509,111608148615210),(1510,562982392168710161),(1511,120410684514451),(1512,1139531115805270173),(1515,100065759912075),(1516,13892198475),(1519,132505044336774),(1520,8043496572600890507354),(1521,63229167231018),(1522,1053963823470960778),(1524,15637995654),(1525,14564253830),(1528,1121528814205796553),(1530,927828394320977935),(1532,355810211233259542),(1533,62128313196576),(1534,48384014999583),(1537,1085496717980688557),(1538,68723436568618),(1542,837768498281513018),(1546,63228093358106),(1550,810742502202261534),(1552,9298244509318241452204),(1553,102815008759955),(1555,986399381686542483),(1556,102816753819818),(1560,1139539913509134509),(1563,138553096110173),(1567,1053944578930204827),(1569,986391685037899935),(1570,806231754809622662),(1572,927841589400371282),(1574,9335151511563211866284),(1580,8855491084563197567006),(1586,1139544862318485692),(1589,8892141388778314014750),(1591,481935193277063182),(1592,1139547610761617589),(1593,5368971289),(1595,486447590205251631),(1596,1135026963468754974),(1598,3691380761),(1599,63229099819046),(1600,63228093358154),(1602,16644243545),(1603,986380138286637190),(1604,131951999451169),(1605,113259898937422),(1606,128653061865561),(1608,12282216478),(1610,1053962173465305226),(1611,9298280541963685331113),(1612,100615985512595),(1615,1080977172481056822),(1616,111611974221965),(1617,62129655382063),(1618,7600878300365559554063),(1621,3959816221),(1623,109413622153383),(1625,87421443252359),(1627,5301985297),(1629,128657693171867),(1630,120410617364573),(1631,63229100097574),(1633,83572547854352),(1634,9298086833846011641903),(1635,8043708243432174190624),(1636,76171477306278362813399208),(1638,57179906695215),(1641,138552290541639),(1643,563012083009536042),(1644,1053962173464789126),(1646,936862528054116378),(1654,136351522848936),(1655,15772278923),(1657,72846451619424479909306545),(1658,130302598029450),(1659,103366643605651),(1663,247606446115881703097323814922),(1667,990912328102273181),(1678,113260301443102),(1679,517946396499173398),(1680,1139513522210095258),(1682,1139514620849135674),(1683,1053941280395296874),(1686,927840490828922958),(1687,927841584031326247),(1688,16644177953),(1689,132505044304017),(1691,8633913996085943459883),(1692,8043483057952845250653),(1694,1116981228944457744),(1697,30239791374350),(1699,486447589735653418),(1700,130305751867434),(1701,136351656042535),(1702,1085495067438088337),(1705,30790016876575),(1709,62126433886240),(1711,32439284318227),(1714,70730204155713530599227418),(1717,986388934446801043),(1719,211686776753045521),(1721,102815075917981),(1723,90068884532268669761585190),(1726,102815008792721),(1727,720663362091032723),(1728,116006262300770),(1735,4026990623),(1736,1085496717511073962),(1740,136349643145248),(1743,55011954670742183938793606),(1747,13724936100422196035634),(1751,563012079788089376),(1752,15637995558),(1753,1621357445081530406),(1755,481918149437308975),(1758,960671695807917995167299452962),(1760,4612167936026800947247),(1763,129206173704365),(1766,13893214406),(1767,30239724224526),(1770,8855419042361449373723),(1771,1837530227195314214),(1772,277328795561211597126407340066),(1773,72542264354729364227014685),(1778,1117005966949974048),(1782,75264229273503114548084790),(1784,11812519982),(1786,114363102478407),(1787,30239321489425),(1788,68727262109756),(1789,6789090952341407989849),(1790,1135020366264647741),(1794,5302198294),(1797,9298276019117369720864),(1798,131955220938833),(1801,1117024655157493777),(1804,1121528812259319953),(1806,136351656902713),(1810,1121499673859096746),(1811,616566985314505793359047762065),(1813,517972786321743919),(1815,1116971876451999776),(1817,1135026962529230864),(1818,1135039057962598461),(1822,414381197456834591),(1824,76170960693846110863327258),(1827,981884780364947479),(1828,50032946708506),(1829,9335137990317962666160),(1831,76167713706561583159377952),(1833,9297978718315480530976),(1834,355816809846661131),(1835,10671538209),(1836,824256598410469415),(1843,13892804747),(1845,563012083009577008),(1846,58830449418317),(1847,63228025741338),(1848,68727195000906),(1850,720663361889706119),(1852,6577135657),(1853,9298240005716868702286),(1854,123616354661145993307029538),(1857,75263491412736369298186390),(1859,1080962878159519856),(1861,517967839324758071),(1862,594245071879327059109264850984),(1865,284756435243629658348332335110),(1866,481935193410887691),(1868,8117414156033902870561),(1870,517972787999465519),(1872,1117021362930966571),(1875,76170370253894175802261518),(1877,10604445729),(1879,1135039057962598493),(1880,9298140900131283918875),(1881,138548666663001),(1884,517946396431958042),(1894,131954684067921),(1896,85772108242972),(1897,1117005966949605391),(1900,824252750724522122),(1901,842260002139848737),(1902,981870490338172944),(1904,70730204155700334916419614),(1907,517972787127246890),(1909,842273747645841542),(1910,132505043869767),(1913,136354072338461),(1915,62128312803345),(1916,414381199000559647),(1919,62125561430054),(1920,102264782405665),(1921,114363102224523),(1922,842260551761551505),(1926,842260551895662620),(1927,1080943079433035808),(1929,508956790973792285),(1932,10604478497),(1933,113260301500449),(1934,1139531116342124698),(1936,10470228001),(1938,119857371365409),(1940,128653464518689),(1942,7674750846159474008204),(1944,65289410679054060817121415),(1951,1139543212648112304),(1952,1080977170870444062),(1954,62126433959983),(1955,1116992773346951200),(1964,1080963973643624487),(1965,16644292641),(1967,9335169526511544369340),(1969,11812552750),(1970,562999986166915101),(1971,45085278789663),(1974,360331405596942367),(1975,50033081294880),(1988,114904267309126),(1989,63228026109978),(1991,1139543208419901470),(1992,136355146260579),(1993,132503030800430),(1997,1053956124741828779),(2001,136905037275306),(2003,986372986695319574),(2004,563012083009585199),(2006,11409866798),(2007,14315231909132372639788),(2008,100066967871534),(2010,1053944575104409658),(2013,1139547609620979900),(2022,9298239962829606486048),(2024,9298140884735168348190),(2028,8634058125025498710151),(2031,8744698040578771058832),(2032,16107626630),(2037,100615985512583),(2038,986391135013560455),(2039,846779544954421395),(2044,87421510426759),(2045,1139535512979595432),(2048,1134992878205534240),(2049,1135026963065995296),(2051,1117024662808363040),(2052,1053942376081154102),(2054,8855364983772758269967),(2062,117270416639048001633140768),(2063,481917599413043247),(2071,1117021361924890698),(2072,1117021364072374314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7de2c785890c81 0xb842c58ccd109d 0xf06074853e86ef 0xcf46de8e551abe) (w 0x215449b8bc507ff 0x1fac43788351eb2 0x4c41ad832d06ee 0x4c6041810d0b7e)) (q (w 0x2a820b5c20302d5 0x75413382490146 0xcdc19d80410026 0x80c6a188b7178a) (w 0x25f21bbc2b11e8a 0x33d404d8117018e 0x59446680350062 0x16a4346866b001e))) (q (q (w 0x328c30e848b0112 0x8d42ea85df0bfe 0xac40cf8d43116e 0xd440d889f107c6) (w 0x33bc2df83770696 0x20c086867f0262 0xf0c2cd81fa801f 0x2f146af833d0ace)) (q (w 0x24dc4318183037e 0x32243f588351eb2 0x19fc20e8365001e 0x11b4098810d065a) (w 0x2922007c08306b6 0xc64158a250bb6 0x7dc19e83c10d79 0xc41728d5f046e)))) (q (q (q (w 0x8d41bb834f069a 0x350c45b804103aa 0xac433f85bf0406 0x21543648bc48063) (w 0x1fac43788351eb2 0x4c4086832d0062 0xd6c041400f801e 0x20c007835a8063)) (q (w 0x540e982d0801f 0x2265b089b11456 0x356c15d834d06d1 0x20bc41a81f30562) (w 0xcf4009853e8137 0x1af41018d431abe 0x22ac1b881d5046e 0xddc1df834f069a))) (q (q (w 0x31e17281f70562 0x5e3db80170505 0xf4438181c50091 0x7043cc404991ce) (w 0x20ac21680ad0eaa 0x6541a8877d0092 0xcb441d8835002e 0x100200bc67f001e)) (q (w 0xe3c07186bd0fa6 0x363c1e5809504d6 0x492024c2e503ee 0xa0c15d8049069a) (w 0x194c3e587f71116 0xb9400785bf03ee 0x239c47e4095802e 0x182c1a8878d0792))))) (q (q (q (q (w 0x16fc086c2a30ca6 0xb940fb8095001e 0x1ec40e4017802e 0x1f2c3fb8ea700ea) (w 0x356c6d782bb0722 0x2541f287c4812b 0x19fc007832d083a 0x16fc04d82e503ee)) (q (w 0x1f146d787ca812b 0x26c00780950506 0xb8204ac5bf002e 0x64a092c2e503ee) (w 0x1be43c341318232 0x26f419e8f0f12fe 0x4944458f59072a 0x26c172800f065a))) (q (q (w 0x5e00b80950b7e 0x272c51382350bb5 0xfbc0968c79180a 0xb9444f8f25097e) (w 0x26e25a8536812b 0xa1451385411d31 0x4642ea82770bbe 0xe54602897f046a)) (q (w 0x3c47682e5113e 0x2cba092c0170cfe 0x6fc463875b11c6 0x60e0cf8f01050e) (w 0x1ee43d688e911c1 0x202a0c9c19f118e 0x231c0c98c05046a 0xcb40db81bd0362)))) (q (q (q (w 0x152c0c182e5033e 0x5c007832d024a 0xf8c078802a8327 0xae67784370fae) (w 0x289458585ab0bd5 0xac415847d199a 0xd2c1a7834d11d2 0x20d40df83770eb6)) (q (w 0x1f5441d8f01050e 0x5c0cf800f0b7e 0xae09280830326 0x28420fdc0c71115) (w 0x80c19e427781a2 0xe544bf811904ee 0x49401582e503f6 0x3c2df80170326))) (q (q (w 0x3ac4123818a801f 0x7dc32987cb1d4e 0x22ac29f401785ca 0x36f419e8d5f01d2) (w 0x49615387ca8057 0x1f5c15480271be1 0x23f40a683c90dba 0x152c253859712aa)) (q (w 0x3e00780308327 0x14720c0c5df0301 0x10c20fdc46d13e2 0x1434123c9cb0256) (w 0x282c20284bf1456 0x20b40fd883b081e 0x16fc41787b7054e 0x19fc041846d001e)))))) (q (q (q (q (q (w 0x2be428e8124850b 0x16fc00b865308da 0x7dc007867f03f6 0xdea092c08305ca) (w 0x229410180750e96 0x1f2c3fb8ea710d2 0x101432d87ee854f 0x31e47e88a0b1bf2)) (q (w 0x58c369874b026a 0x75419e86bd0142 0xd344bf89731156 0x301410182ab055a) (w 0xa9c55e88d5072a 0xb940fb8125083a 0x3c33f81fb050a 0x107c64041258106))) (q (q (w 0xa162a3848b090a 0x20ec0c9882d081e 0x26820c9c67f03f6 0x101425f8c150a1a) (w 0x20b420785471416 0x20bc41d8193083a 0x7ec23685bf065a 0x494041800f0cfe)) (q (w 0xb940fb810c8327 0x14fc11e80ea821b 0xcf46de8d5f01d2 0x1fdc4348203178a) (w 0xf02075c2e503ee 0xa2c35e833d0142 0xd344bf88ab03aa 0xe5460282ab055a)))) (q (q (q (w 0x3ac153cabd11aa 0xb940fb810d083a 0x19fc0fd81250326 0xc4041800f0b7e) (w 0xc3c1a783328063 0x4361e483cb116e 0x22d2092cb5d0bb9 0x2d5c5ef85d30c4e)) (q (w 0x2d449641938876 0x25ec25140b5833e 0x23b205ac0b505a3 0xcce33f8095812a) (w 0xda641d8e711059 0x6fc20f83970eb5 0x4c44bf437b86d2 0x2edc494839517c2))) (q (q (w 0x272c0c08a268263 0x151c25f82e5180a 0xdec0758cef0262 0x19fc0fd841d0666) (w 0xcb40078031016a 0xc6041835b0106 0x319205ac2a10f6d 0x3e4c271838d0cda)) (q (w 0xacc11a8f3f06e2 0x4c657c85f712b2 0x216c3e587f70205 0x16fc0fb81310ca6) (w 0x20c05a82e50cfe 0x11da081c00f0062 0x177c20f8a270ae2 0x301411a85d50bba))))) (q (q (q (q (w 0xb944bd8327113e 0x23b44968f1b07e2 0xc400780830206 0x5c05a41038cfe) (w 0x19fc08185b10b7e 0x16c404a8031001e 0x19fc018800f0206 0x107c7c48bf0802f)) (q (w 0x2be42fb88db0566 0x248c4f98728812b 0x3c407687d68207 0x27b43be80950206) (w 0x19fc018882b07e2 0x3c04180170a96 0x7dc5514095865a 0x714270410385ca))) (q (q (w 0x1dbc4f6878d0303 0x40c329805719a6 0x19fc2df813103ee 0x3c041809505ca) (w 0x20b202bc0170062 0x16c404ac82f0a4e 0xc4007867f00ae 0xe440ff86c48263)) (q (w 0xd4450f8a1d178a 0xa8617281f70a36 0xa843c681810345 0x7dc32987f710d2) (w 0x16c409882e50206 0x19fc01885bf00ae 0x152c0ec8017001e 0xd6c007832d002e)))) (q (q (q (w 0x436b40178106 0x22ac07080e9026a 0x235202bc33906e6 0x1f2c3dd820307fe) (w 0x39c14441038f5e 0x69c018851f0206 0x40a098c32d001e 0xb940fb81310322)) (q (w 0x19fc0d38031016a 0xd72081c017001e 0xaa451483cb0a1a 0x122c24786311d26) (w 0x11dc03f80790b52 0xfc45738ccd1522 0x1f54417882b1076 0x1bfc6de41318c22))) (q (q (w 0x80c5738bc51abe 0xcf20ecc85b0fee 0xa2c51a8d5f023e 0x2af41a681d5047a) (w 0x7dc0ec88d5180a 0x20a420f813105ca 0x19fc0d380310c4a 0x40e0818017001e)) (q (w 0xb9407581f7054d 0x69c0188103012a 0x25600b800f0cfe 0x4fc73a88e90fad) (w 0x23b4143875b0c4a 0x80c6af4103833e 0x5ac78d87af131e 0x34ba08fc2e503ee))))))) (q (q (q (q (q (q (w 0xcf42b8829108f2 0x4642ef8277144e 0xe5411a897f0baa 0x20a420f81d9180a) (w 0xb940fb811f0c4a 0x6b40df832d0206 0x19fc0d381bd0362 0x2540078031002e)) (q (w 0x3840998c148207 0x155c2a3842901d2 0x20ac416883b06d2 0x2794495411f8faa) (w 0xcf41a7834d0402 0x25fc08c82771a3e 0x30141ca81d5046e 0xd9408f82e501d6))) (q (q (w 0x6dc0d681030666 0x19fc0d38095065a 0xd6c0078031002e 0x36c3c5400f8106) (w 0x14c12c806a802f 0x231c6bf88e08063 0x1cf2035c1c102b6 0x56c463828111e2)) (q (w 0xfac46940838382 0x7145eb4095872a 0x143c28687ee81b7 0x282c5208abd078e) (w 0xac430e40eb872a 0x47e14187b68207 0x47a098c14d0339 0x60c476413391da)))) (q (q (q (w 0x60e073831682d7 0x1edc07385451455 0xb4a0d8c00f106a 0x3c0c141bd87ba) (w 0xc4430c85a08307 0x15e42bb878f09f6 0x1f1420d85410ac2 0x14f20ecc9070c8a)) (q (w 0x1f2c1ca82330a82 0xb940c187c503b2 0x6c6007843d0362 0x76600786430f85) (w 0x2442380551f59 0x26c40c1811903f2 0x4cc17281d91456 0x107c1db41338362))) (q (q (w 0x4a400a86b7103a 0x7dc5b08a2b1362 0x27d438b418385ca 0x8cc32e84070363) (w 0x241c3d987cb18b2 0x15fc2038da68403 0x4a41a6873f103a 0x2d845158a3b0fa6)) (q (w 0x80411bc2e503ee 0xb940fb82190576 0x1d0c33042018592 0x2ff426f89ab0d82) (w 0x27e45b08a2b05ba 0x1f543478b13097e 0x20b400788331f6a 0x103c5ec89da847b))))) (q (q (q (q (w 0x20d43db823d1076 0x4cc0078fb51066 0x5641de897e847b 0x1fac43f88b31baa) (w 0x96600782e503ee 0x540e9823710c1 0xaec5b089b1117a 0x1194347800f04b2)) (q (w 0x3c11e82e50266 0x60c0088200802b 0xb241f282190576 0x8f4099800f065a) (w 0x8f400a8a19002a 0x6440ec40158266 0x25d200ac133002a 0x26c40e981a10252))) (q (q (w 0x15a094c2e501ce 0x1ebc1ca82db0786 0x101c32e81290f8a 0x130c0fb86411d16) (w 0x4ce172857f0c8a 0x4cc44f82fb0835 0xb940b18e8b1e4a 0x3ca40b58f190afe)) (q (w 0x18fa00ac00f002a 0x122c32c857b09f6 0x1df428c84870d1a 0xd440b285a907d2) (w 0x6f465f8c7f0696 0x258440681f9032a 0x20d44198fb5087a 0x4ce00a800f1072)))) (q (q (q (w 0x3c41986651055 0xf2c16a86328307 0x168430a86130792 0xe9c5f183e90bca) (w 0x4cc41683d9046a 0x1f54196868f0306 0xaec4198fb5105e 0x60a099c00f106a)) (q (w 0x276c11a841f08d2 0x20d4099883b081a 0x3c1968fb51066 0x14cc23f88d88267) (w 0x9c4bf84890726 0x6744c08119027e 0x7e419e80d10262 0x3c28f843d12c2))) (q (q (w 0x119a0c1c46d05ca 0x3ae408c819d004a 0x6461ec8235074e 0x60e007832d0306) (w 0x214a0cac2e50835 0x76628f887f0d36 0x369c27e83131a3d 0x39b420284570e86)) (q (w 0x136c2a085790aee 0x7dc3228641032a 0x7642bf868f05ca 0x540998183001e) (w 0xadc1c788ca832b 0xf1c0e98207014a 0x7dc5e28d1f0796 0x1d1a0ecc2bb05ca)))))) (q (q (q (q (q (w 0x56c0e088c71afe 0xa8440187850f4a 0x1f9c43f885310c2 0x1d0a100c2e503ee) (w 0xd346d3850f08ae 0x2b743fd8afd03b2 0x190426d87f517f6 0xb940fb857f0c8a)) (q (w 0x1fac1cc41d98402 0x8040ec82e503ee 0x3c3478183032a 0x25920c1c133002a) (w 0xc020cac119027e 0x10f40ce896101a2 0x32f456e41d9801e 0xb942bf8645096a))) (q (q (w 0x8cc32e81b08403 0x80442d84070bc2 0xb940fb857f0c82 0x6c616482190576) (w 0x14fc420840500d9 0x136c0548e8d057e 0xd341a786bd0d8a 0x191432087fb12fe)) (q (w 0xe5446a81431522 0x222c45988550afe 0xb240fb81b10fd6 0xb9400a819503b2) (w 0x1b6099800f0306 0x54007832d0321 0x1e32054c06d0266 0x21a41cd82a100d6)))) (q (q (q (w 0x1ae00782c910b6 0x25fc61b8119165d 0x2d1c1ca82331c66 0xb2400a821900d6) (w 0x3c0c1806d0152 0x1b41968a3f0266 0x3444ba406b801e 0x67c0cd81990232)) (q (w 0x1ac054c16b00db 0x2a343594015802a 0x198c23c85410c2e 0x19640d289ad0082) (w 0x191432084db098a 0x178c2f285df1dce 0x1f62035c4270b8a 0x4ce0ea87dd1dce))) (q (q (w 0xb94007834312fd 0x1b7c17388988287 0x99c4d5818383da 0x356c1a68a711dfe) (w 0x20d40f982030b5a 0x20bc7da888d1066 0x54007832d0faa 0x7dc170887e8323)) (q (w 0x3c00a819105ca 0x407c1de8bc4832b 0x6961728db70406 0x1a3c00a8191032a) (w 0x656186863e8323 0x3bfc28081ed0c8a 0x25342d680e901c2 0x20cc41a83f70406))))) (q (q (q (q (w 0xcb44178fb5111a 0x21fa0d8c015001e 0x6c400a800f018e 0x540d881a50322) (w 0xe54101802a818f 0x6943f38885012a 0x31c0d882e503ee 0xc7a00ac00f002a)) (q (w 0x2b1a015c80d03de 0x541ad40c783aa 0x64626f865e802b 0x6c606885050f35) (w 0x34f20ecc0151071 0x7be0b188e7076a 0xe4c43881c515b1 0xcb402881ef0f56))) (q (q (w 0x764047800f0f92 0x107c04d850883b3 0xfc452485410572 0x21645188ab30922) (w 0x76443b87f3200e 0xd0204dc889001e 0x3c44181d98562 0x28c204dc8890136)) (q (w 0x3d6c028847b13ee 0x26c0cf800f065a 0x3c04d813b03b2 0x66200ac0151112) (w 0x67c007819b0362 0x143c28686b480a3 0x1cac243409b9062 0x5620d8cd4d0956)))) (q (q (q (w 0x220c3f9857f0586 0x1a3c30881430722 0x20e417281f7011e 0x20e40368015001e) (w 0x1d24349414393d2 0xf64657848706b2 0x3e6c7b188051f5a 0x54005800f065a)) (q (w 0x27b4041878a83b3 0x27a40ec885907e2 0x154c1ae40838286 0x16942bc857b0a9e) (w 0x6043b681f90926 0xaa456c83c71be2 0x1eac1f88cab0726 0x184441c808310b2))) (q (q (w 0x50c4f481d9002a 0x66461f8fb08107 0x20c0cf87c90336 0x23c005800f065a) (w 0x1bfc49c4083802a 0x28341c784f08287 0x216437f8e5500fe 0x21dc0e181b11abe)) (q (w 0xaa41968d4b0fe6 0xabc3b682ad0556 0x1bfc0d8885883b3 0x36dc6de81c505c6) (w 0x1eac1c9898915b2 0xabc49c876d03b2 0xcb41a08d4b0552 0x220c43b883913d2)))))))) (q (q (q (q (q (q (q (w 0x3c0418ea10fe6 0xcbc0a141ef802a 0xf246db8a0d05c6 0x76449c4143869a) (w 0x5419683411a96 0x11ec0078ea11072 0x20c00781ef0276 0x19b4356408393d2)) (q (w 0x15044ee8c0d1a4a 0x142c2bd85770916 0x54041800b0456 0x76408f835a83b3) (w 0xb7437e411f8106 0x84c19b821503b3 0x9ac6f888c303f2 0xcb41e383cb0552))) (q (q (w 0x1f54005868f001e 0x23c20f7c015105e 0x56c46387d711c6 0x7bc1ad41f38382) (w 0x47c0f9877d06a2 0x2b1208fc1630106 0x12742a784a10e96 0x15ec2bb823b1cda)) (q (w 0xb44285875b112a 0xcb47da84530456 0x3c419882f0faa 0x20c08f8799002a) (w 0x2bfc2d741ef8f6e 0x32fc10a84030403 0x230c0fc82131102 0xe841ce82a91be2)))) (q (q (q (w 0x2c30883c70796 0xd6c419882f0faa 0xcb400a8083001e 0xf2415a875a8433) (w 0xb0c3be83a10302 0x3ed40f7821906a2 0x1a3c308800f06b6 0x5441787d50106)) (q (w 0x76208fc11f0f32 0xf2c19b826b055a 0xaac45b41d9878e 0xe7419041ef8472) (w 0xb0c1e383cb03b2 0x1a3c00a86111f6a 0x7bc101882f0faa 0x20c1ad800f1066))) (q (q (w 0x564024411f823e 0x7dc5e281d303fe 0xe44044404985ca 0xb940fb860b0792) (w 0x3e3c024834f069a 0x1844347811f0016 0x2ad41614089802a 0x7dc2bf821703ff)) (q (w 0x36ca10cc34f05ca 0x369c0e987410e0e 0xd3c044857f0432 0x18447c78049069a) (w 0xb9400a800b0d1e 0x9844054049823e 0x1e940e0815b118e 0xcb430587851956))))) (q (q (q (q (w 0xb940fb800b001e 0x7fa044c351002a 0xb940fb857f01aa 0x1a3c308815b869e) (w 0xcf20ffc2a3002a 0x74c5398c7f0a02 0x124151808903fe 0x20c1ad811f05ca)) (q (w 0x1241018bc48093 0xef44554089823e 0x3a46af810d0a7e 0x69419e87e71b7a) (w 0x43617281f70406 0x12408f800f0112 0x62024c08306b6 0x12200cc48b0552))) (q (q (w 0x1b4195408982d6 0x20c00a800b1476 0x1b604482e50092 0xefc1b881d502b5) (w 0x184404482e500da 0x3c09d868f002a 0x126041835b0092 0x1b61ed859115ed)) (q (w 0xce2034c0691391 0x81c19a874b05ce 0x78c35e87331b66 0xf1c1cf83a314c2) (w 0x68415a88fe8107 0x2d8426189ab04f2 0x19043228b1301ce 0x26ac523408980d2)))) (q (q (q (w 0xcc4197818f1b66 0x1a4041808905ce 0x2d4168875b1bee 0x54308832d0f6e) (w 0x3ed4419882f0faa 0x20e024883b001e 0x177c34b804f0c5d 0xaa47b1823517c6)) (q (w 0x2cca05ac3c70796 0x1ca43cc83c90032 0x1df40c081f311fa 0x20ec04180b506a2) (w 0x3c024832d1066 0x1fdc0ad4019802a 0x2af424a8c048107 0x1fdc0ac40838106))) (q (q (w 0x20c17281f711aa 0x184400c82e50592 0x660078049002a 0xf1c1e5839f0641) (w 0x47e1a78dd88107 0x80c0f78083069a 0x20bc4198fb51076 0x12400a86110faa)) (q (w 0x43404a4159801e 0x640ac81a5110a 0x5ac00cc00f0092 0x11ac36c8134812b) (w 0x4a402b8c7f12fe 0x1d743fd83f1072a 0x19043228f1b0986 0x2c4c0b18691080e)))))) (q (q (q (q (q (w 0x227c78c892d0afe 0x67c00a832d0152 0x3c02480190276 0x2540d2809505ca) (w 0x6600780190276 0x15e00c835b1071 0xcec1cf82ad0d7d 0x2561e383cb066e)) (q (w 0x12141f485ed16d9 0x27a2054c42106b2 0x4a600c810d86b6 0x224209ac01906b5) (w 0x154404d41598092 0x1b7c3a081910d3a 0x604275876d056a 0x1fcc56c834d069e))) (q (q (w 0xe542258abd11aa 0x6400a888302b2 0xd6c0948057001e 0x180442c409b8032) (w 0x4640a181c51f4e 0x24643f9878b0662 0x26f446a8c051c5e 0x4a40ac83950896)) (q (w 0x15c0078883047e 0x3ac43341298136 0xe5422587f3149e 0x15c024812902b2) (w 0x29440fa40498136 0xd6c024409b8842 0x60469840198032 0x547ad80511286)))) (q (q (q (w 0x67c29240158032 0xe542258dc10786 0x15c00a87c902b2 0x64007813b011e) (w 0xc8c087400f826a 0x26042b1820f115a 0x5b40b781390d5a 0x13da00ac19d0336)) (q (w 0x1b2c5ab86b70122 0x664ca819b0876 0x64024ca6d0109 0x25e44f88971002a) (w 0x5844ca819d0cfe 0x1eda00ac9e9001e 0x8ca00cc7c5142a 0x208441388190a8e))) (q (q (w 0x43a028c00f1026 0x83c27b885f04a6 0x66c0e181391302 0x26540ce8049033a) (w 0xf4400c891500a2 0x5633f808f002a 0x21200cc00f1049 0x5400c8049841a)) (q (w 0x3c32387b4802b 0x58202bc015011e 0x5400780570c8e 0x15e0078160802b) (w 0x165c7dd81190a25 0x8d40b8875912d2 0x10ec2e985dd0bbe 0x1ed41ea882107a2))))) (q (q (q (q (w 0x11b400788130fa2 0x19ec2df867f002a 0x5433d8057002a 0x185410b83c881d7) (w 0x107c65f85c50b5a 0x5944b088a103f2 0x1f44409880d037a 0x3c40f88211036)) (q (w 0x402421e80150d1e 0x1d12087c0eb001e 0x150c74a86ed067e 0x229471e84bf01be) (w 0x43c02e88191356 0x207c3e888130d1e 0x3c3da80eb2012 0xdbc73c826e80bb))) (q (q (w 0x209c02888d1072a 0x206c3e887b500ba 0x204c804881f1042 0x3c0b080eb001e) (w 0x14433d801480a3 0x229c098898080a3 0x1441ad405d887a 0xf840de4015802a)) (q (w 0x231402f808480a3 0x66a075c015001e 0x19ec075410f932a 0x560078015118a) (w 0x170c075ce670331 0x19fc0c94129833e 0x12fc2a38ef88263 0x147441381311032)))) (q (q (q (w 0x1ed4047846d0b9a 0xd6c0078813002a 0x58400787b5011e 0xb7c5d24131801e) (w 0x172c1b885e7085e 0x4b4182840717c6 0xe5413f821d0552 0x1a441388d1157a)) (q (w 0x204c04c9009044a 0x3c40f881b0fa2 0xb443ac835b011e 0x3c00a846d011e) (w 0x4b600788df0262 0x4c6096867b13d1 0x17dc04383cf1599 0x3ba043c015025a))) (q (q (w 0x1741068cd91cce 0x4b40438135841a 0x64c00a40878262 0x219c7b287aa8287) (w 0x1adc09c841f1122 0x26540ce80311302 0x19fc09881431072 0x3372018c12d010e)) (q (w 0x221c4348cf3097e 0xaa4473803b157a 0x261c4cf898314da 0x20e4018820f09ee) (w 0x21c0a18119002a 0x4c44ca819d0cfe 0x4c40968135025a 0x4b4323812d0cf6))))))) (q (q (q (q (q (q (w 0x67c08787c8802b 0xc409489e88063 0x23c0078015118a 0x3c00a88c50cf6) (w 0x6742e88a6c802b 0x25140cd403181f2 0x2143d580f90ba2 0x21dc44488671006)) (q (w 0x10744f480c71072 0x191c00c80150cfe 0x3dc39e403b8032 0x33bc00c8e5701f2) (w 0x139a01dc03b13d2 0x21400c40878916 0x22e472c8efe821f 0x3a84441810b05b2))) (q (q (w 0x67408c88391112 0xec00a810f01f2 0x43a01dc01913d2 0xec0cf87c91552) (w 0x15da01dc08f0032 0x152409182d502ce 0x23e1c98cab1312 0x42e2428d491365)) (q (w 0x219c140808f0f55 0x23e07788770fe6 0x10f447c8c990e79 0x1db2087c08f0a3e) (w 0x20e2091cea11336 0x43e00c89e9021e 0xabc0d981c10f55 0x12ac639876d0f16)))) (q (q (q (w 0xe5444841298916 0x121c1f980270d76 0x3e40ce88390232 0x6401d89e9021e) (w 0x20e40cd80150252 0x27a4087801901f2 0x42c44140278076 0x66c4c381291d42)) (q (w 0x43c01d89e901f2 0x20e400c8015004e 0x1cf43ab87aa804f 0x2aa407581b71a62) (w 0x9c0cf88c513d2 0x2e4c0ae4027801e 0x19fc432841d1032 0x23143e8881308da))) (q (q (w 0x3c41082b10f6a 0x9c1ad85bf002a 0x22e44da82168077 0x206c3e890091ab6) (w 0x9c1ad881f118a 0x5469b88211026 0x204c01d8daf001e 0x3c41087b5118a)) (q (w 0x9cc1ad403b802a 0x3c4628813002a 0xaa43bc410b804e 0x1f944138759157a) (w 0x2645f182250bbe 0x231440d87d108da 0x34dc013881306b6 0x3c085881f002a))))) (q (q (q (q (w 0x19ec00787b50076 0x1d0c6d3403b804e 0x1ec03a872f108a 0x43e5b684848217) (w 0x4a6013800f0e4d 0x3e2c1b6812f1309 0xe446778829083e 0x206415883c9071e)) (q (w 0x4a4007881b1042 0x19ec33f8015083a 0x2f4440c412d804e 0x172c3cb81fd083e) (w 0x207c15883110526 0x208480484131a6e 0x19ec00a803b001e 0xd6c0138129025a))) (q (q (w 0x1b343cb4129804e 0x1de40d885df0386 0x2af415482af0eb2 0x2641ad412d904e) (w 0x3c013846d044a 0x540078813025a 0x9c33d81290076 0xee33d88c4802b)) (q (w 0x9c00a8129801e 0x3c14187b4802b 0x4344f4867b002a 0x43600a8858804f) (w 0x5c455e85f30791 0x3cc4f9876d057a 0x321441c850d0a1e 0x54535810d17f6)))) (q (q (q (w 0x22242df80270032 0x2062024c0190092 0x9a096c8271482 0x126024867b00ae) (w 0x8841c8851512ed 0x1884286850f061e 0xac40a388b91ab6 0x1f4440d8821193e)) (q (w 0x54024800f1026 0x14441c888ea825f 0x1884110830f1072 0x124445c8d5b17f6) (w 0x124158800f021a 0x19ec444812f0cf6 0x5440ce4049825e 0x4be33d8056821b))) (q (q (w 0x23140cf8aa90109 0x4c602489e9001e 0x4c209ac235171d 0x3c02488c50cf6) (w 0x235415583528093 0x2a4454c4131957a 0x50e0c2832a8273 0x3c4f4803b004d)) (q (w 0x23f41ba8838804f 0x67408c814d0b62 0x24fc76c81dd0dea 0x25b411a867f002a) (w 0x9c6f88019041e 0xd1a01dc04912f6 0x37c4428826112b6 0x93466441478092)))))) (q (q (q (q (q (w 0x240c643819d114e 0x25ec0a38df1041e 0x51e013804912da 0x51c0a6c08f1071) (w 0x37c400c820f0076 0xee024802712f6 0x3e4c26783d30339 0x256449a83811db2)) (q (w 0x21442fb85b111b6 0x51e0248027002a 0xa020a8c0151c15 0x5660e087fd118e) (w 0x3e9a0a8c05702a2 0x57609f815b8b3e 0x54400a8c850e22 0x59e00a8a8a82a3))) (q (q (w 0x19fc0a3815182a2 0x51e013803b00ae 0x32ac24983c518fd 0x21643d5876d07e2) (w 0x56400a88831072 0x35ac39e415980ae 0x5740e78aa9167e 0x51c0ac8057190a)) (q (w 0x3eb20acc0270076 0x534001820f04c2 0x15c024885102b2 0xec0a88147004e) (w 0x4342fa403b804e 0x15e07981c51966 0x1e2c44883550261 0x20e443b87f310b2)))) (q (q (q (w 0x1240d38057021b 0x1db20a3c0150cfe 0x14ec20f8cc5179a 0x382c6f2813f0a82) (w 0x1240d381471072 0xec00c80150cfe 0x1a541e44147804e 0x172c06a8423029b)) (q (w 0x15fc5f18355143a 0x21643c588831d42 0x1a3c41c88770fe6 0x15c00a80490c22) (w 0x15e00a8057021a 0x43600a8ed30245 0x432091c13f0eed 0xec00c814700ae))) (q (q (w 0x89c0474057804e 0x220a047c8390f2a 0x12404787230c12 0x6401880150cfe) (w 0x1240d381668063 0xc408680310cfe 0xc6013803b00ae 0x9c01dc80104e9)) (q (w 0xc60078031118a 0x15e3bf85fd0f01 0x23e018812f004d 0x1d640e088bf032d) (w 0x205c0138169196e 0x436047800f002a 0x3542e5844f0299 0x402440f8d3718ee))))) (q (q (q (q (w 0x28740988827034e 0x19fc086877b06aa 0x1f4440981290c22 0x205c02480311036) (w 0x356047800f002a 0x1d62086ccb3004d 0x5440b810d196e 0x43606a808f001e)) (q (w 0x19fc4e3825d0245 0x4c43ac8827030a 0x1dec28883550376 0x3540018005021a) (w 0x204c3e8881b102e 0x1240948015001e 0x19ec0478031004e 0x143438940278062))) (q (q (w 0x281454886cd0a1e 0x18442df81a7104e 0xaac00a88170092 0x231440983930792) (w 0x247c2d040d5801e 0x402440f8d370b8e 0x19fc02483f101aa 0xe4c1e482a9102e)) (q (w 0x3c46280151026 0x3c04780270f2e 0x191c007c0310cf6 0x32147d340158032) (w 0x3c1ad80148033 0xc7200ac367001f 0x292442c40278a66 0x177420f843b1112)))) (q (q (q (w 0xc600782570cfe 0x12600782570079 0x2224024869b10b1 0x16fc28f8aad1e32) (w 0xf22047c00f04ae 0x26440a482a91e32 0x95c1c1838b071a 0x194413e40d5801e)) (q (w 0x3c01880d5011e 0x95c21d84688063 0x27ac33f8647001e 0x203a047c00f0876) (w 0xb2a013c00f004e 0x3c01380bb017e 0xe344f38990804f 0x3c6401383830716))) (q (q (w 0x25bc13e85dd155a 0xd6c00782570cfe 0x9e018867b0062 0xc60079031184d) (w 0x160205dc2a91e8d 0x2c1c2b08f1d15e2 0x3c0a483b1094a 0x436206889081ab)) (q (w 0x209c515811907cd 0x48e4c5840d083e 0x62c376874b0e7d 0x14ec29b8119096a) (w 0x150426e85cb083e 0x2fec56e80770afe 0x103441387f710b6 0x1c5442589248253))))))))) (q (q (q (q (q (q (q (q (w 0x4be0078a7b0716 0xe1416282d909d1 0x14e459286a50396 0x12e405980370d1a) (w 0x464562850b191a 0x207c3e18a2b01ce 0x92c22485b51e32 0x107c4504037801e)) (q (w 0x14411a80371316 0x181c63887cf0056 0x3c33c8027101a 0x4541fc8d9e8057) (w 0xd40e38487022e 0x5c201ac3dd09ca 0x1d9c1e48a870d2e 0x2e47414037853e))) (q (q (w 0xd41ef81651772 0xf9c25c8435038e 0x39c562850b191a 0x1f0c40f824b0292) (w 0x15542b54035801e 0x24143d283c91666 0x21fc4428037006a 0xde20687ca806b)) (q (w 0x8d40a481750246 0x8d409140b3801e 0x407408d853e822b 0x38d41eb89ad0022) (w 0x35c39287a71d5e 0x2c43f5886f1116 0x3c0598255022a 0xde01b87c48163)))) (q (q (q (w 0x19e401380350162 0x227a01ac02b046a 0xd4644813b081a 0xae11a80270056) (w 0x3a01ac2f7001d 0xea400740b18756 0x45612d800e8167 0x3a08bc257001d)) (q (w 0x55c007411b8cea 0x4c60aa800e8247 0x3a09fc149001d 0x53c007414782a6) (w 0x5361bf800e8293 0x3a0a2c145001d 0x52c007413d827a 0x5060a0800e8297))) (q (q (w 0x3a0a7c383001d 0xe240074151870e 0x5561c2800e82a7 0x3a0abc3b1001d) (w 0x5412441598716 0x59e00a82ea82bb 0x3a0b4c0150489 0x954007416b8496)) (q (w 0x5be17c800e82db 0x3a0b8c379001d 0xebc007418184a2 0x6461d6800e830b) (w 0x3a0c9c37d001d 0x24bc007419791ee 0x6964f0800e8343 0x3a0d3cab7001d))))) (q (q (q (q (w 0x6a400741b191ea 0x6ce38a800e8353 0x1c120dbc843001d 0x310c00741bb802a) (w 0x71e611800e837b 0x2bd20e9c86d001d 0x225c00741f3802a 0x7de4db800e83eb)) (q (w 0x3a0fecc71001d 0x2ab400741ff9772 0x836614800e840f 0x3a10bc43f001d) (w 0x5457d42199472 0x89e00a8cfe843b 0x35da119cc27001d 0x34840074237802a))) (q (q (w 0x8f6464800e8477 0x3a09bc015026d 0x249c007423f9012 0x926782800e848b) (w 0x3a125cedb001d 0x3c34007424d85da 0x94e230800e84a3 0x3a12acd73001d)) (q (w 0x1d9400742579262 0x96e683800e84b3 0x3a12ec76b001d 0x1ea400742618f12) (w 0x9be2ec800e84d7 0x3a139c455001d 0x27040074277928e 0x9fe1a2800e84f3)))) (q (q (q (w 0x3a140c4d3001d 0x2d940074283965a 0xa2626c800e850f 0x3a14fc95d001d) (w 0x257c00742a18c92 0xa9e3f4800e8547 0x3a15bc9bb001d 0x22c400742c999ee)) (q (w 0xb4e3f6800e8597 0x3a16ace25001d 0x181c00742db8a2e 0xb8652d800e85bf) (w 0x3a171cb07001d 0x30c400742e59ff6 0xbb67f6800e85d7 0x20fa17bc991001d))) (q (q (w 0x159400742f9802a 0xc067f7800e85f7 0x3a182c80f001d 0x300c0074311935e) (w 0xc5e4eb800e8627 0x3a18fc823001d 0x2340074321906e 0xbfe17f800e811b)) (q (w 0x3a191c7b1001d 0x8b40074327951e 0xcb600a8844845b 0x3a13ec27d001d) (w 0x13b400742238446 0x416082800e8663 0x3a117c22f001d 0x5e40074333934a)))))) (q (q (q (q (q (w 0x30e061800e82f3 0x3a1a0ca7b001d 0x215c007403d807a 0xd1620b800e8687) (w 0x57a1a3c9b9001d 0x1044007415f802a 0xd76439800e86ab 0x3a1b3cd7d001d)) (q (w 0x181400742d785ae 0x76e0ed800e86d3 0x3a1b6ceeb001d 0x118c007436f894a) (w 0xdce00a863486e3 0x3a1bac74f001d 0x1f0400743798f46 0x18e031800e86f7))) (q (q (w 0x3a1bec0151151 0x2744007437f91ba 0x8a600a8228801f 0xbba0c4c0150311) (w 0x5403542ef802a 0x76600a81d880d7 0x252044c0150111 0x540854095802a)) (q (w 0x1f0c35c8852802b 0x9c28f887f0fce 0xd341e5410b8056 0x205c3ec861703c6) (w 0x143456e857908ae 0x1b8451685410a1e 0x107c0fe8449042a 0x177c2c685e30bca)))) (q (q (q (w 0x8d42bf8be30b96 0x9c028810b02d6 0x14ea028c02b0cf2 0x177c20f86af0326) (w 0x15fc5f185410b96 0x8d402887bb15ba 0x5d2028c10b0056 0x8d441087c51576)) (q (w 0x2122028c10b00a2 0x15041738579026e 0x58c09f825b0e3e 0x10ac20f84810a3e) (w 0xd3c15f41378b96 0x3f344e98a070356 0x17a409b87a71d5e 0x215444580d717c6))) (q (q (w 0x4a441087eb10de 0x9c0858051006e 0x227a015c02b046a 0x262c206841f06de) (w 0xac644813b1e32 0x133a015c027046a 0xb7c0fe8037900a 0x205a028c321101a)) (q (w 0x28ac287850d1466 0x99c1e4410b945a 0x191209bc2650253 0x37405180a52012) (w 0x46428f810a8147 0x3c64028810b825e 0x4bc08c817b040e 0x58e1038f1900a2))))) (q (q (q (q (w 0x1c1c6886b0125 0x2b742a081a704d6 0x58c3e287bb0e16 0x14409781230262) (w 0x14610383211e32 0xd040a88191006d 0x7dc01b4093827e 0x5d608c81638682)) (q (w 0x15546ed417b9456 0x5ec413881f0f2e 0x19e401580510126 0x107c2344093804e) (w 0x1f0c2bf89db02f7 0x14404987c50f96 0x24e01386790056 0x22143d280ad10a5))) (q (q (w 0x64602081ba815b 0x21bc44583d70f4d 0x42c53441ab8fd6 0x4bc08c813f0356) (w 0x19e401580510126 0x15fc0bc4093804e 0x4ec78c889f027e 0xac02880931912)) (q (w 0x1aca015c0270cf2 0x239478e8baf0c9e 0x4fc0ab82e30ac2 0xaec73e82f880a3) (w 0x39c56287ab1062 0x16242f185e5104a 0x107c35185cb0b92 0x24e47283fd1142)))) (q (q (q (w 0x24c085c1190b6d 0x222402882351106 0x146013802b0f92 0x24e4418cd71121) (w 0x24c20f810b07cd 0x8d401387c91112 0x32f42bc405180a2 0xfe40148ecd0172)) (q (w 0xa61f3843502ca 0x146015835b00a1 0x20943e480e714dd 0xb144cc410b8a3e) (w 0xac028810a82f3 0xf2028c02b06b6 0x146028802b06b6 0x144015835b0215))) (q (q (w 0x209c1eb879680a3 0x142085c7d11036 0xae015835b1eb6 0x1dda028c1050109) (w 0x2140ddc00502da 0x61e0c3834883ef 0x3d40c58c850e1d 0x5340c9818701a2)) (q (w 0x83c0b581f70232 0x43405640f5810a 0x6d407a81f7027e 0x9c0288647046a) (w 0x83c7d640278056 0x19ec0158027010a 0xac33d8f5b0056 0x1f247b38858804f))))))) (q (q (q (q (q (q (w 0x392c29d402b904a 0x1d3422484451f26 0x1460b681170162 0x10844c38a5102c9) (w 0x13240ee802b015b 0x9c18f84b5099a 0x45c2c1867902da 0x1324334865681eb)) (q (w 0x4364c180ad000e 0x3e4c0be86a115d1 0x33220bec6670892 0x5f4705897b02f2) (w 0x64c01584b50cae 0x4c40ee810d027e 0x160c33c816d01ea 0xae08b802706aa))) (q (q (w 0x5c411a8031068d 0x40ba018c1170056 0x5341f3841f022e 0x5340dd40f58056) (w 0xac01880f5022e 0x46c4c182528063 0xac0a681710062 0xbda015c02702da)) (q (w 0x53c0ac838d13ce 0x3d617289588063 0x4361aa8341006d 0xc401a85931ec5) (w 0xae013802b0cf2 0x45c018c96d1259 0xfc41b1414d804e 0x39c1688f1b124a)))) (q (q (q (w 0x24b409f804d011a 0x23140a68eab1e32 0x216a015c0270056 0x183c4e7404d8346) (w 0x1f1c346850b07c6 0xaa45468261029e 0x32c1b881311ec6 0x23c6c88fa3029a)) (q (w 0xac013835b022e 0x10845f584868197 0x2b61158b89015a 0xc940e581112001) (w 0x5dc80041118166 0x55418d8113039a 0x84c011801f0222 0x112424586891be2))) (q (q (w 0xd5464b862f0c5a 0x3b4200fc10d05a2 0x5dc2838eb311fe 0xc6c089860f039a) (w 0x940108a8d02aa 0x18a424383e917d2 0x138c0d0866f0d1a 0x19400f82a91f26)) (q (w 0x26c1f08b890c1a 0x32c1aa810d015a 0x9c01582d1087a 0x1f2c1eb878e803f) (w 0x28ac3d787bf0043 0x28ac04e40238216 0x8c1aa832b0456 0xd6c00f8119027e))))) (q (q (q (q (w 0xb44496802b004e 0x1174363401f804e 0x16cc725862d017a 0xd6c11d800d1f26) (w 0x325c4ab402382aa 0x2fc2658023000a 0xd6c0d98777124a 0xe344f3802386aa)) (q (w 0x24943bb80bf02aa 0xac013835b0366 0x267a032c0cb003e 0x207c40b83f10f26) (w 0x8204dc89d1456 0x26c3d787bf0656 0xd540328119027e 0x7c015802706b6))) (q (q (w 0x25ec01140218196 0x8478c892d027e 0x9c01580cb003e 0xbec33f81da803f) (w 0x8608b827304ba 0x7a4199820f0691 0x53c07a83bb041a 0x4c47b18677042e)) (q (w 0x243414080210246 0x3e4c6f84021822e 0xdb411d800d0412 0x19ec01e81dd02d6) (w 0x3322011c43d020a 0x5ac0118df10412 0x9c33d8021007a 0x24b41e44023803e)))) (q (q (q (w 0xe3401182a912f6 0x9c00f8105047e 0x111411987768047 0xae3a6816d00a2) (w 0x214401582cb0539 0xd22015c0210cf6 0x9e4664808b0412 0x5ac0b6877702de)) (q (w 0x30c015867b0042 0x2a340aa40218cf6 0xaa433b8f93042e 0x3d6c010c6470042) (w 0x7c013867b0046 0x4140ee803c8047 0x3d8c27b83468057 0x14600f80230262))) (q (q (w 0xd24068818b0f91 0x46414d83cb0696 0xaa4011813f1e32 0x1447c98677042e) (w 0xdec00f80270cf6 0x8c09181310e7a 0x19ec0288f930cee 0x25ec7058027003e)) (q (w 0xac09f8f1900a2 0x19ec01181230262 0x37c200fc01f004e 0x103441340239fb2) (w 0x1eac2a4893a804f 0x1fcc43b838d02ae 0x28ac29185088057 0x5e43b68a8701ce)))))) (q (q (q (q (q (w 0xfa4015835d04a6 0x1f244128867123a 0x14608b822d1112 0xd140ab817904a5) (w 0x142032cf19125a 0x14633c8065003e 0x3eb40c2820b0ab9 0xd040a8815903be)) (q (w 0x19e411680510352 0x2b7453c818a80a3 0x2164433807705d2 0x22243e48825200e) (w 0x7c44188770fe6 0x3222032c11700a2 0x4ec78d8f25145e 0x45c028801f00ca))) (q (q (w 0xfa449940518186 0x219c48e8a2b01ce 0x1f2444488250126 0x7c0288235045a) (w 0x1460b18f5b022e 0x4b2032c9ff109d 0x45c518408b993e 0x1460618051003e)) (q (w 0x14408c85b70f91 0x24e1f483a680a3 0x205a028cf5b00a1 0x215204dc8191dce) (w 0x74a056c8631dce 0xde441240bd92a2 0x3e2c72340bf8f92 0x3e2c3de40cb8316)))) (q (q (q (w 0x107c1b881190196 0x3d633f81170bba 0x12fc3ee8a3d10c5 0x8c1f482a90a12) (w 0x143c66c891d0022 0x39c5b08451007e 0xdfc3cb403f86ca 0x2064589812105b2)) (q (w 0x42e116803f103e 0x12fc58981950659 0x3943e8881f2012 0x6340218e4701be) (w 0x42c065818b1456 0x5cc04981588217 0x1ef423284bf05b2 0x3d408587b50f86))) (q (q (w 0x39244188ef68127 0x1f44410883d067e 0x10c72380df01ca 0x32c0c58a2b031a) (w 0xc9c3c740cb86ca 0x18fc2a085490cb2 0x1ef448384bf182a 0x3d404981190196)) (q (w 0x74a049c46d06b6 0x259c072c0bd0366 0x24042e540f586b6 0x214c3ce857f06fe) (w 0x1e740ab8151046a 0x213451988628217 0xba452a8820821b 0x12fc0908a730216))))) (q (q (q (q (w 0x297c287850d021a 0x24c07a8365145a 0x1b445fd879c821b 0x436086835a8223) (w 0x31bc020813702d1 0xd6c3d08ee70dce 0x1f0c3de857b0af2 0x4343df87bb1e82)) (q (w 0x7c028809301ea 0x44e08c8a5e821b 0x26ac05585e50321 0x14bc2e285cb00d6) (w 0x1f0c3de890713b2 0x1f143df87bb0c46 0x46404980f50226 0x14400f810d06b6))) (q (q (w 0x276c11a817a80d7 0x2184434857f081a 0x24e33f827d10c6 0x59c21286ef0941) (w 0x18fc287850d061a 0x209c7298b1313b6 0x49c410881f2012 0xd9406584bf007e)) (q (w 0x9f4116846d0126 0x2d4c2e2403f8cfe 0x1f0c62c89070916 0x19fc13e87cb1fa2) (w 0xd6c035801f007e 0x7241be403f80a2 0x15fc03b84810127 0x21a4442885b0bf2)))) (q (q (q (w 0x2ae33f827d1116 0x99425086e702d1 0x1784735854d13ea 0x2a4456e8077081a) (w 0x213442e886310c2 0x32e73d887480ef 0x32c24880ad10fd 0x1424238862a815b)) (q (w 0x2d84093812b0a52 0x75452f84bf01ce 0x29042a38997015a 0x9f404580ab00ee) (w 0xfc1ad867f0c72 0xfe028801f00d6 0xfe01f81ad06d1 0x45c2fb8287006d))) (q (q (w 0x12fc2a38124806f 0x259c1ad8819104e 0x12fc0924051822e 0x1441bc87bd18f2) (w 0x45c024835b12ce 0x7c01f8355006e 0xde08b803f0062 0x2fa028c67f01c9)) (q (w 0x7c01b805106b6 0xc601f81170062 0x94a01bc2b50791 0x33644c184490162) (w 0x62c0ba818b0232 0x19e441287c901ce 0xc41aa822d003e 0xbcc04e4051807e)))))))) (q (q (q (q (q (w 0xcac112835b0a16 0xd5400f805108da 0x17a410e4051807e 0x29045ec85ca80d7) (w 0x22447c88883046a 0xc40288867007a 0x135c2984077803e 0x17a420f86c51396)) (q (w 0x1014245863b090a 0x290450384991bee 0x293c3b688831416 0x21dc3f988671122) (w 0xc4028803f05a2 0x1de4128077003e 0xcbc63f83e91239 0x1d842bf80b50112))) (q (q (w 0x1ef43ee886110d2 0x1fe2044c22d05a2 0xaa45698c97060e 0x18446c783cb04e2) (w 0x9c401b408b8fee 0x172c212808b0586 0x21ec3fb861117c6 0xde6fb88850afe)) (q (w 0xf241e5834d044d 0xdc11a8f630552 0x1dbc2bf8df700d2 0xde1aa887b110a) (w 0x18bc306845d0909 0x163434c406986aa 0xa14520408b8b1e 0x3f4201bc2d1006e)))) (q (q (q (w 0x22401b87cb050a 0xc40288077003e 0x29841604037807e 0x1a415483c90746) (w 0x126473c8a070916 0x2d450585471482 0x206480488270eb2 0xdc3e8881b103e)) (q (w 0xc4028801f05a2 0x69416a4037807e 0xdc1ad40518d1a 0xfc168892d00ee) (w 0xb640158154806f 0x39c51584e90232 0x1a44bd84b680d3 0x1f24433882516c2))) (q (q (w 0x1a601b803f003e 0x135c247894f0941 0xf347b786631586 0x220c5058a410902) (w 0x1fcc4488a4f10b2 0x1f24412886710ee 0xc401b801f00d2 0x28dc386873280d3)) (q (w 0xfc42bf8e050452 0x21847238b610902 0xd9440c884d0fba 0x1f41dc407794be) (w 0x31245398831067e 0x4ac090810b1ede 0xd9403b84bf024e 0x18441958a5f0232))))) (q (q (q (q (w 0x1da03ec35b06aa 0xcfa03bc35b0c22 0x20c44d681271356 0x29047368a5f16c2) (w 0x216c429857f1416 0xd6c03b87d9109e 0x17e42bf80928113 0x17c2049c3cd110a)) (q (w 0x12ec1d186991586 0x1ce4298901d0cb6 0x49c360833f0a7e 0x2904045848f0372) (w 0x3dbc24080930a8e 0x184404482f1079a 0x1aa044c07706b6 0x151c73c85c5140e))) (q (q (w 0x26c05a8427079a 0x207c8048817104e 0xd6c03b80891036 0x31e425f8ee080d7) (w 0x1f41ad806b0f7a 0xdc01f801f00d2 0x15cc509403f8062 0x3c6c3f1808d07e2)) (q (w 0x231409d8f25125a 0x7c0188037007e 0x2f400180ee8063 0xde08b803d03a6) (w 0x191c018801f0cfe 0x5b466c403f8062 0xfc01ec105007a 0x117a034c031003e)))) (q (q (w 0x6d4032813304da 0x3d6c44187c910ce 0x5140a081e880cb 0x30c4ea8ced041e) (w 0x8d43d5890d1f5a 0x21644418ee713be 0x7c03287c910ce 0x191c034803f0062)) (w 0x1f8062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,139104395567159),(6,98967590600851),(7,1117013113910116398),(10,20605366654423186089280166284388089871),(11,136349642842135),(12,9150571433550927888406),(15,16644292654),(16,72845861233527831447060512),(17,70730204160213833235882030),(19,76169041768540555018944554),(20,39881282246199820596116015861612994592),(21,9335169497914576994335),(24,12215107630),(25,76473450479735695974989871),(26,12148170866),(27,9150643530731814838318),(28,131952066846832),(29,12282224673),(30,9150639022733402759214),(36,136355214123054),(37,774704908217745549),(38,1135020365459718176),(39,14026506272),(40,9187523502580780433578),(43,8043708241231204253718),(44,1139543212648005808),(45,111608819572762),(46,8080606250023634649134),(47,113811735502881),(48,61964384938171274156474513),(49,139100503122067),(54,9335151512112833700045),(56,1080947480969576527),(57,43433863757841),(65,20771459311632548107113110433391984672),(66,136355549470854),(67,113804889907271),(71,129207314800686),(74,20771499876439061652454516574141038624),(76,119309226369078),(77,65894058047274019637870634),(81,8633895944852250746899),(84,9298244509316899528742),(87,134700644655253),(88,16980091061),(89,12685058205),(92,14161666199),(93,1116992775025524768),(94,8670987648019868114990),(96,8855256894083166601248),(97,136350851612718),(98,626472622171607635956560248947),(99,16106512419),(102,1085496717980836020),(105,129207314800774),(106,9335169514414970069149),(107,1080992561147805795),(109,6715340009791592472715),(117,113810192195723),(119,1117012566637494406),(122,9187537014480382115886),(125,7600878292668575506474),(127,14832836815),(128,72543592777034791599390752),(129,62129655578671),(130,13893034119),(131,9298140877038586953744),(135,9298244509318241714383),(136,72543592885121180576186400),(138,15771984011),(139,15771983918),(141,98415552807026),(143,2271877493237629920646459398864930),(148,26391299317792),(151,579422134675060176569446064174),(152,14698111123),(154,8670987648019867975723),(156,15053106169081298681881),(158,10671595675),(159,14698127515),(161,76473745654628384809033758),(163,14698143899),(164,10671579275),(165,10671579283),(167,12617924778),(168,12617859226),(169,103366039781530),(170,12617924762),(171,16980091037),(172,11946770586),(173,986375739904032800),(174,1342130966025822218),(175,1342132619454013450),(176,100066228879406),(178,14228750536),(181,11611234350),(182,11476754478),(191,1117012568382341152),(192,11611234443),(193,11327920127820883506830499848042440744373657550854),(194,16980091053),(196,32038563573323657445072919),(201,12684976283),(203,87421577379930),(211,139104932823221),(213,9298239962829606354970),(215,1080983767806574704),(216,14698143894),(218,16107626608),(219,9335106441476708581423),(222,120409141100703),(227,10671562899),(228,409868250168680467),(232,80273610948643),(236,20605366659375550820011961340053946396),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(245,1117012564824948768),(246,264949393471234821048244518918),(247,58827563458605),(249,168229104672791),(250,15771942958),(253,9335174030111171952847),(254,139104932954293),(255,120960977617053),(256,277330306792363168098576302114),(259,139102919147677),(263,100616522227758),(264,1080943079164600352),(267,100617327837352),(268,129207314825355),(269,63228026224662),(273,453139555692417297216544383126),(274,1139547611097399374),(277,9335174030109896728734),(278,12214951982),(279,1085468127121170478),(280,2515303549404298113320173177192482),(283,10994736875882827579430),(285,139100369076378),(286,103365704048686),(289,1282428976983931286263464048971205446595592198),(290,76473191860486407596326959),(291,170158797759879672709788103533946227384347),(292,87421443268753),(293,86871821565985),(294,136350113423494),(295,13623746574),(296,87421577379868),(298,10738720925),(299,1053940179675463727),(300,8633769856713981050927),(303,1053936882281431087),(304,846778446986428531),(309,846776797584769139),(311,129204562944139),(314,1245217),(315,120960977617055),(319,100616723710103),(321,14698152095),(324,1058466322848481437),(335,1053945678844493871),(336,134704872505458),(337,15772024878),(338,1139540462124204093),(339,7674777883151541780594),(345,9335174027361318961352),(347,15771967534),(348,247616118666262871633027153943),(349,62126098292768),(353,2515303550915455509441148015181858),(355,3689565013364695097358),(356,12617703571),(359,797231703320035375),(361,8670789457197181001843),(363,819742552684912686),(365,9335174030107547672729),(368,129205234032779),(370,139103456174248),(373,139103993348269),(374,120408805466247),(375,4206105372625954136086),(378,1787947744971800582),(382,119859049611398),(383,1099007516392710258),(384,103364764582035),(385,819754100241612915),(386,819748601005752435),(389,30789882765344),(392,139100167594141),(393,132506923581613),(394,72542264476298513800880160),(395,120409141166239),(396,1116996623651766304),(398,9335043393282626437235),(399,8338914725095779025010),(400,1139510772894089331),(401,1058455324510470190),(404,824246153117777944),(405,9335174030106943537182),(408,139104395952301),(409,129202750808110),(410,1823976541990764550),(415,1841990940500246534),(416,12148097178),(417,10402971681),(418,1139497026381037614),(419,94018043166766),(425,2535548812342703943442091443748889),(428,132505379922118),(429,2039922),(430,846761401334513710),(431,75263602079690012673384598),(432,76473450479735144071774322),(434,14630674533),(435,10671595665),(437,3357663223379833077775),(438,100617327558790),(440,15771844654),(441,4206109880624634658847),(442,1139543212648317067),(443,4243260101988964556847),(445,9334876754598251790471),(473,1139525618113151085),(486,409870998947749899),(488,9298240006267967594703),(491,4612136397083970347034),(492,8634058125026505605166),(497,136903761952921),(499,120410416431258),(510,9335038901779036323954),(516,9150666037732418379808),(517,1139531116342476954),(524,62126098341930),(537,17614096556630147629765161691597914126),(539,129206509478033),(542,14698537099),(545,995415378242396298),(550,43435876941838),(555,1824012830304206920),(556,986399382491603098),(569,4169450603847161864234),(570,83016886444082),(582,510086304339736192815978504214),(598,76473450479738995181224081),(600,995410430440046736),(604,1121498023584948377),(606,68722698330144),(608,1080963976328511511),(611,8855256872089175842838),(616,9335137998013873062076),(618,8043483056851655524384),(631,936862530335891482),(634,1139543212648259791),(636,65894131946877140007829530),(641,9186852390910829125654),(650,62127574745120),(654,9335174030111171772494),(666,1053958324973297819),(671,1751918947952836614),(677,129204831215662),(684,9335115471219240435867),(686,98967590600871),(687,193128923104871765245213884422),(692,156547669236452464418905822690118446866454),(698,16443531378),(705,1917155),(706,8634062628074497925234),(707,9187564032779678744752),(714,1121528814138679501),(715,129207314800794),(719,10671570967),(728,9335137998015014060238),(732,355810211233259546),(734,30239925518367),(765,616566986015657720641381187614),(769,8670789457747272319022),(775,100066162573335),(781,6714970653592272502815),(795,63226616471571),(803,1499250),(805,16443138162),(806,134705409581170),(808,15235178610),(810,124808731189362),(817,481935743771074586),(825,9335169526508390031475),(828,16644489331),(831,1859699),(832,9335169526511544426641),(834,128098406686767),(837,76171182054745309906165792),(841,1139540462795399282),(845,508965038049583136),(859,13893189766),(862,14315123789751604543522),(864,14942272545964605792262),(866,15089887040847405711394),(874,10470162465),(882,9335169526510537777267),(883,3186987),(895,14351922699557398528015),(896,80273610948709),(900,30225064163442769520640010),(908,16616587303057544092882480982233595910),(909,122407096755090495409217558),(910,9335169523759611019379),(911,66194370739048437453832234),(912,927825092028284983),(919,14942074387581001416719),(922,85219869425755),(926,136349240868998),(931,1053922586415644778),(932,130307833077937),(933,14351814606019314769930),(942,647203),(955,70730241049186286936604787),(956,1085497266461343889),(995,1103481976277581939),(998,981884784525885471),(1005,927821796849270862),(1007,981864992377716826),(1008,833263249386504239),(1010,3689560502618242146321),(1016,15906218030),(1018,8634058124472252743730),(1026,11409891374),(1027,30224916589484681816432654),(1029,100066967732270),(1032,563012078982660125),(1034,170157800433204927760358601093721859670022),(1048,224307083681868),(1056,15053106169081903046688),(1059,986399379404505203),(1084,9297870667658014490654),(1095,517944196267687955),(1105,15637995618),(1111,96767157788718),(1115,30239791374378),(1116,62126165450784),(1117,1080983767806247005),(1122,12214255649),(1123,87971601784967),(1125,247603725516224686323537100806),(1127,1116996621100769312),(1133,1139543212648317130),(1136,1134987379708313724),(1143,1139540462124204220),(1149,563014282167058464),(1155,1053929181941620766),(1157,517963990899630106),(1159,132505983983792),(1160,1080983221473689744),(1161,716155363745538102),(1163,131955691233424),(1165,30789479956497),(1166,1053962173465280650),(1168,2028466292353831391403458768814086),(1170,8634062630277010899082),(1173,981884780365078567),(1174,10604380193),(1182,114363102060679),(1184,9298212941231439978587),(1188,1053956123802296367),(1189,981884784526180409),(1190,53880767832111),(1196,1139543212648317098),(1201,1139544862318485724),(1203,2040035),(1205,8670951612621752713350),(1206,132502560841774),(1216,80273610948654),(1217,132502493650990),(1219,132505044328583),(1221,63229099851818),(1222,34155843964615892427595790),(1230,1837530227665338408),(1231,132502292406318),(1233,131951059410991),(1235,91819892490375),(1236,409845160357314579),(1237,63229099368455),(1238,58830448975883),(1241,1117025214578426056),(1247,1139539913039519898),(1249,6715263390866586460175),(1250,1117012562073550870),(1251,8043708257723879194649),(1254,8043708244529739661342),(1261,563012083009732682),(1265,981868287690743863),(1281,14831779872),(1283,68725651185696),(1285,68725584363552),(1286,14315123789751940145186),(1291,10671570977),(1295,32989040082969),(1297,1139547061341741273),(1306,14905419600110645796898),(1312,68725584298016),(1315,1625818158386462726),(1317,30239791251481),(1318,247603725700723652258024210438),(1319,138555109883997),(1326,3154403342),(1328,15089999657227509891106),(1329,109412145684615),(1331,9335156015710917484658),(1338,247724920090664991),(1345,113254932422687),(1346,8634071641874446803144),(1347,62128581246993),(1348,7584129072),(1350,12683968544),(1353,9298240006267967471818),(1355,12684034080),(1362,15053106169081970155552),(1363,819754099772031030),(1364,100616052662407),(1368,34155844108738227463258143),(1373,85215842402335),(1377,481935743771099215),(1378,986336699053498390),(1383,63228026224719),(1388,136349642883127),(1390,62128581632032),(1392,132506990485703),(1395,5302206478),(1400,130305953980587),(1404,1085496717980950733),(1408,1058466873409265803),(1412,9335174029561348718773),(1417,63229099991090),(1421,819742553691848843),(1436,120407194804371),(1437,121510666248348),(1439,120407261962379),(1445,124806650757288),(1451,129207314809039),(1467,1135039612953682121),(1477,136351656902679),(1492,98416425255046),(1501,1058470171944542378),(1504,1117024653010133024),(1505,11031603344631304355874),(1507,508936997617008665),(1508,29922832695026112912244742),(1509,111608148615210),(1511,120410684514451),(1515,100065759912075),(1521,63229167231018),(1522,1053963823470960778),(1530,927828394320977935),(1532,355810211233259542),(1546,63228093358106),(1550,810742502202261534),(1552,9298244509318241452204),(1563,138553096110173),(1570,806231754809622662),(1574,9335151511563211866284),(1586,1139544862318485692),(1589,8892141388778314014750),(1596,1135026963468754974),(1598,3691380761),(1599,63229099819046),(1602,16644243545),(1604,131951999451169),(1605,113259898937422),(1606,128653061865561),(1608,12282216478),(1610,1053962173465305226),(1611,9298280541963685331113),(1616,111611974221965),(1617,62129655382063),(1618,7600878300365559554063),(1625,87421443252359),(1629,128657693171867),(1631,63229100097574),(1633,83572547854352),(1635,8043708243432174190624),(1644,1053962173464789126),(1654,136351522848936),(1655,15772278923),(1678,113260301443102),(1683,1053941280395296874),(1686,927840490828922958),(1687,927841584031326247),(1689,132505044304017),(1692,8043483057952845250653),(1697,30239791374350),(1699,486447589735653418),(1701,136351656042535),(1702,1085495067438088337),(1705,30790016876575),(1709,62126433886240),(1714,70730204155713530599227418),(1719,211686776753045521),(1728,116006262300770),(1740,136349643145248),(1747,13724936100422196035634),(1752,15637995558),(1753,1621357445081530406),(1763,129206173704365),(1766,13893214406),(1767,30239724224526),(1771,1837530227195314214),(1772,277328795561211597126407340066),(1782,75264229273503114548084790),(1784,11812519982),(1786,114363102478407),(1789,6789090952341407989849),(1790,1135020366264647741),(1797,9298276019117369720864),(1798,131955220938833),(1801,1117024655157493777),(1804,1121528812259319953),(1806,136351656902713),(1811,616566985314505793359047762065),(1813,517972786321743919),(1815,1116971876451999776),(1824,76170960693846110863327258),(1831,76167713706561583159377952),(1847,63228025741338),(1852,6577135657),(1859,1080962878159519856),(1870,517972787999465519),(1877,10604445729),(1879,1135039057962598493),(1902,981870490338172944),(1910,132505043869767),(1913,136354072338461),(1919,62125561430054),(1921,114363102224523),(1927,1080943079433035808),(1929,508956790973792285),(1932,10604478497),(1936,10470228001),(1942,7674750846159474008204),(1944,65289410679054060817121415),(1951,1139543212648112304),(1955,1116992773346951200),(1964,1080963973643624487),(1965,16644292641),(1967,9335169526511544369340),(1969,11812552750),(1974,360331405596942367),(1989,63228026109978),(1991,1139543208419901470),(1992,136355146260579),(1993,132503030800430),(2003,986372986695319574),(2004,563012083009585199),(2006,11409866798),(2007,14315231909132372639788),(2024,9298140884735168348190),(2031,8744698040578771058832),(2032,16107626630),(2037,100615985512583),(2044,87421510426759),(2048,1134992878205534240),(2049,1135026963065995296),(2052,1053942376081154102),(2054,8855364983772758269967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc08788a3090d 0x340c2823c807f 0xc433d801e801b 0x24745318cd8803f) (w 0x3fe405d4031845a 0x2e418f811b115e 0xdc42c1843d033a 0x19600f8679028e)) (q (w 0x51c6428ff9001d 0x1940a3858502b6 0x19e400f814706e2 0x3e00f8147142e) (w 0x17fc6e384430d61 0x53c01a864d1696 0x13ec2d3406585ca 0x219c4488a0b0a56))) (q (q (w 0xadc0fc8065186e 0x12405e857d03ea 0xdc408c813d1ec6 0x19e400f81170a96) (w 0x11743574049801e 0x32542428a85088e 0x1943a488ee80cb 0x8e66c8023192a)) (q (w 0x122c43384ef1121 0x8c09e811903d6 0x3364012819d0326 0x12411683d9123a) (w 0x552032c01f001e 0x387423a82d9152e 0x18ba034cff9033a 0x12442ef80391f26)))) (q (q (q (w 0x219c42c848b1a8e 0x8ec00681eb1106 0x1a408d8347068a 0x124032800f0cf2) (w 0x30c0b68235003e 0x198a006c01f02c2 0x21643d5806b8a92 0x46409e88671106)) (q (w 0x124032800f001a 0x3b41a3400d803e 0x30c56c819d0093 0x19e4034835d071a) (w 0x32cc6cc4069803e 0x4f41268e0b186e 0x3c006816100d2 0xd0a006c01f00ca))) (q (q (w 0x9547908199118e 0xccc301400f833e 0x3c00640318062 0xc40cd400d803e) (w 0x1740108084801f 0x3400f82ed028e 0x19fc01b803c8043 0x3fac07740318c8e)) (q (w 0x2134737879c806f 0x73c7c98222807b 0x8bc4cf8fad1be2 0x7ac01e8491036a) (w 0x3e41078aa90c8e 0x4f40a4814b0e7a 0x8401880370232 0x3401d800d003e))))) (q (q (q (q (w 0x262c646400d803e 0x8d459c831f1f4e 0x10f440589811752 0x107c068808f0b06) (w 0x51c0ce80b907ce 0x13c49e4021803e 0x2e429c85410042 0x8600f8147033a)) (q (w 0xc600f814706e1 0xb5c1a38bcf1249 0xc400f8147025e 0xde006835b0042) (w 0x14247d383f11915 0x6c425a80d10077 0xdc0018ff9124a 0x7c0a380210062))) (q (q (w 0x24740128cd88043 0xc6116819d06e2 0x7a01bc511138d 0x1240ac405d833a) (w 0x1740688ba900ae 0x84018803705ae 0x126006835b003e 0xd6c02bc03700ad)) (q (w 0x1247fc819d01a2 0x8400f800d0062 0x17543f88fde8063 0xa8c15b81170cfe) (w 0xa8c243809106b6 0x8a024c00f0646 0x1212011c01f0292 0x305424588611796)))) (q (q (q (w 0xd6c1ec82350af2 0xf640c98023186e 0x464010800d0092 0x7c0188149027a) (w 0x8407a800c8047 0x34e460a40498046 0x4f408c805d832e 0x331a032c14b0292)) (q (w 0x32cc25c802f1bf6 0x1dc47898780805f 0x2bc0178069835e 0x4f45848c4d000e) (w 0x2f8c430402f8326 0x7f42a085df182a 0x3c402b4077834e 0x260c003407d81a2))) (q (q (w 0x8d40b58077005e 0xdc09e8119007a 0x9aa017c06500fa 0x22ec0d382bd151a) (w 0x38342bc85411dba 0x1dc0e2806880ef 0x73c16d855c80d3 0x25b47b18fad100a)) (q (w 0x34017832100d2 0xdc09e8119007a 0x124032807d0336 0x7c01080310046) (w 0x1e046598760805f 0x15e460a80498926 0xdc032802f186e 0x4f408c8021007a)))))) (q (q (q (q (q (w 0xd6c00f80230062 0xa0c00f4021801a 0x66a011c021033e 0x3c50b806500fa) (w 0x84011835b033e 0x3433d801f001a 0x3e01a823a801b 0x7e40f80271041)) (q (w 0x542010c09b103d 0x109c4a04023846a 0x8a013cc151f16 0x4c0c5402f871a) (w 0x10240064013831a 0x63c0c4818c8063 0x8c20c800c80d3 0x34044cd5b071a))) (q (q (w 0x167431b80148117 0x3bfc158810308e6 0x1c2406f871a811b 0x3bfc046827103c6) (w 0x1d46ad88b9061e 0x8c1588a89100e 0xbac40c8aa7042a 0x186c04588170b2e)) (q (w 0xe34063868f0cfe 0x23600682b11ab6 0x99c047cbc3046d 0x80c048c8b70576) (w 0x31c2df808d0f6a 0x2a246ad88b9061e 0x1c7a046c00d0562 0x62c40c8235014e)))) (q (q (q (w 0x5405189a902a2 0x201c0459009103e 0xc3c1c680c70d1e 0xac45448d5b1172) (w 0x22da00ac08d001a 0xe3400a87b50046 0x560068d5b0562 0x22e1348bc302bd)) (q (w 0x28d4046c7190791 0x354c38d89a9069a 0x218c743821501ce 0x403403d859705d6) (w 0x21bc3f5867f00d2 0x347ac88210f8a 0x7b2049c5bf002a 0xab405180e3073a))) (q (q (w 0x7641e584c7078e 0x31fc11881ef0586 0x3d6404980d710fe 0x1fac43787c51042) (w 0x56006868f002a 0x125c20f82430a51 0x2a4c52085470936 0x32941e884371032)) (q (w 0x26343ac807b00ea 0x1f4440d88270fca 0x572049c67f0112 0x1af4020809b8dce) (w 0x3bfc14b83a3073e 0x80c1588d5b0576 0x1ebc3df87b50f96 0x3292049c5bf0126))))) (q (q (q (q (w 0x276c1488c7f010e 0x7c40f898d1f52 0x1f4440d88272012 0x120c3dd40878112) (w 0xfa4245846f083e 0x241c63f8fa913b6 0x2263e187cb0406 0x21e04980870f6a)) (q (w 0x24e16e834d066d 0x28d41e483a3046d 0x72417a872f0dd2 0x10dc4318a93083e) (w 0x403403d807507a2 0x1da444585bf00d2 0x21bc3e287eb0fca 0x7bc08f8082813b))) (q (q (w 0x274041c0d710fe 0x20844458f590126 0x5404387eb10de 0x3bfa00ac00d0cfe) (w 0x3c640ab8c890046 0x1a7a011c8c50406 0x1040458ca30ae2 0x3bfc14b83bf069e)) (q (w 0x80c1bb82b10126 0x6b43d787bf0f96 0x3464488c50b7e 0x21c0d68088810f) (w 0x3224462800d0046 0x3142564015802a 0x341e482a91c5e 0x17dc38e838d0cfe)))) (q (q (q (w 0x80c0064023802a 0x8c424487d8810f 0x172c1f4858b083e 0x220c2bf8c7f197e) (w 0x7b2044cdcf0102 0x38c1568cbf0b16 0x63c6a180690146 0xb0a045c1d50126)) (q (w 0xf2413388771f22 0x754045828d0796 0x21c044c6110112 0xb1a043c00d0d1e) (w 0x2092055c2910516 0x8c3e48087810e 0xaa479f4023802a 0xcac28e82b30c36))) (q (q (w 0xc4c06685f70b62 0x214a056c00d03f6 0x2be3b38d271c32 0x177c3ec87790ea5) (w 0x31fc5f1858b0462 0x1bc15480af1d3a 0x80c6e788b70102 0x7bc2c582c2816b)) (q (w 0x2bc1e5857f1d3a 0x22c040806f051a 0x184410180b503aa 0x3eba057c68f0016) (w 0x172c102844f0a7e 0x291a05ac29917c6 0xa2c63f8db307ea 0x26b415682ab016a))))))) (q (q (q (q (q (q (w 0x2fe4040861b0142 0x402440f82250b72 0x184405787d10132 0x2c7c740af8d1e) (w 0x2b405787b50177 0x5433f800d0046 0x1a652e80688047 0x1cbc5e48a350979)) (q (w 0x107c1f481c90b4e 0x12ac4338485090e 0x1db404982150b2e 0x21dc3f98ced10b2) (w 0x1ec040807500de 0x34101889100d2 0x19fc18985bf0046 0x572056c7c9002a))) (q (q (w 0x2092022c299008a 0xcfc6eb40ad815a 0x28c071821f0482 0x168c0c78d431b9e) (w 0x34cc42c40af8406 0x2bc3b683e90102 0x3e4444187e5129a 0x3430888770fe6)) (q (w 0x17a402188ca817b 0x373c5f185cb1356 0x209405e87c88087 0x16f2056c015015a) (w 0x354a05ec00d0406 0x80c2d18db30442 0x122c2558106817f 0x232061c597090e)))) (q (q (q (w 0x2fc2c4834f141a 0x1844397853f0e62 0x16fc034807500f6 0xcec05e82dd05ce) (w 0x75c006820301ce 0x3f42046c015017a 0x107c23c87bb1776 0x8d42fd85dd0916)) (q (w 0x32e6a18dcf0552 0xabc1e4802f0525 0x15ea017ce190ea2 0x17ec24585790572) (w 0xbc5fa87bb18d6 0xc4c60e87bf0f5e 0x2b404680cb0406 0x3433f80150046))) (q (q (w 0x5642e7845881af 0x122c25788791fa2 0x2fd463585fb0c5a 0x35c19e82d9005e) (w 0x307410185b30196 0x19fc0068313011a 0xbe00a80ad0046 0x2974034857f015d)) (q (w 0x1d9c7768508811b 0x1cc405f857f0c7a 0x2f40eb82e70e5e 0x34037861101ce) (w 0x39e40f68042815f 0xcec19e80a70612 0x1f642bf80e70316 0x2bc429885b109e))))) (q (q (q (q (w 0x80c046807b0102 0x802021c00d0c22 0x350c6e7821f0472 0x23ec6c08538814f) (w 0x3f4443c85c50ab6 0xfc244848b083e 0x241c3e587c30152 0x2534054c3e91a3a)) (q (w 0xbc02189070406 0xbe00a8023001a 0x3db41f6801b1029 0xb1c15486310916) (w 0x206c0c7818d0142 0x386440b8ca50fa2 0x2a9c6f687e50eb2 0x206c3e886110626))) (q (q (w 0x7cc18540438f6a 0x98c384865d0c82 0x81400086f11036 0xaa440340018fa2) (w 0x206c3e88aa7192e 0x87c19f899c815f 0x32fc14b801b0806 0x405740cb98fe)) (q (w 0x63405189ad0196 0x209c3e88611031e 0xfa000c81f2012 0x32944e180af8956) (w 0x10c40f800101af 0x2b401787b5104e 0x5433f800d0046 0x8e1e18d428003)))) (q (q (q (w 0xfa44968d331505 0x1cc405f863d0a12 0xb9c01180810e5e 0x80c19d833d03ae) (w 0x23140738611001a 0x389a011c0150002 0x24b478c8eab07c6 0xc4c60e8679019a)) (q (w 0x12ac496402f8cfe 0x31fc3dd83e9090e 0x80c01787c31c56 0x3400088c50046) (w 0x8d41a04001802a 0x2f416c823a802b 0x80c04e40238002 0x8c1a082350832))) (q (q (w 0x3400083070cfe 0xbe04d86bc8047 0x10e15880911ab5 0x1efc3e280918406) (w 0x418380230f5e 0x1872011c5bf001a 0x19b42ef868d0b52 0x26e1a5882503fa)) (q (w 0x107c77f81c90e11 0xd0454983a3046a 0x10dc40c809b104e 0x1d465289c30b2e) (w 0xac46ad898d1172 0x206c3da80991042 0xc1c33f80230fa2 0x15a2011c00d0002)))))) (q (q (q (q (q (w 0xef4544809d81ce 0x22e41a788831dfe 0x2c45848bc11112 0x16b404e40ad8406) (w 0x2761018e9d0b16 0x99c04e8075005d 0xd3c77f808b1512 0xac46ad88b9018e)) (q (w 0x20c445402f8406 0x2b401787eb10de 0x1912017c3070406 0x7b4173833d014a) (w 0xac477f8d431356 0x241c1018e9d0b5a 0xbc3df87c50f86 0x37d463f402f860e))) (q (q (w 0x276c055848b083e 0x2c24413801f1f52 0x26341c68ca5104a 0x2084804881f1ab6) (w 0xbc3e8881b0f6a 0x8e000800d0046 0x2f416c8a8d02a5 0xbe00688b7046a)) (q (w 0x20e6a68db10185 0xfa41738bc91299 0x418380c3017a 0xaac156807500f6) (w 0xbc2df806900de 0x1232037c00d0046 0x2834397874b05ce 0x1bc3ec884f146a)))) (q (q (q (w 0x2040008307005e 0x342df806900ea 0x1a606e888e805f 0x560068015116d) (w 0x1de425585cf0909 0xb9c070833c80df 0x373c03787bb0dfe 0x28343a88341046a)) (q (w 0xc1c00a82a9055e 0x3410180230002 0xbe01787bf0f5e 0x16411a82a9116d) (w 0x3401780b112b2 0xbe01180010cfe 0x1b0438486eb046d 0x151c20f852d0392))) (q (q (w 0x165c2558819090a 0x1ec03a8ca50746 0x1f9416383c90eb2 0x206c3e885bf060e) (w 0x22e413800d0f6a 0x2762c383dd0511 0x2be404e8ae7102d 0x47402388190f2e)) (q (w 0x3410287090d82 0x11440d87d10cfe 0x16fc0c7818d0142 0xa3c0414045801a) (w 0x1d643738045194a 0x1f9451a8a0d0556 0x4183808b0552 0x1ed440d87d10046))))) (q (q (q (q (w 0xbc412800d005e 0x11e5708358808b 0x19c414a8f5f194a 0x319411a81fd0552) (w 0x2c44ac85f700b2 0x19fc006802f008a 0x572017c0230002 0x1ccc05f857f0252)) (q (w 0x1ec17a833f0dd2 0x754101861100d2 0x2a463f40458082 0x22dc6a180450f86) (w 0x8c017800d0406 0x168c2d48c2080b3 0x1d415682ab1792 0x7c4034808d00f6))) (q (q (w 0xaa41018611060e 0xab41558dd880d3 0x1a43d787bf120e 0x1844000830700b2) (w 0x34101802f0046 0x7c4022832a80b3 0x11404487c8808b 0x1a3c10188b71a86)) (q (w 0x2044878224808b 0x3419581a7011a 0x1a6154861103e2 0x11403480891f1d) (w 0x7c410180590d1e 0x3401780230002 0x8e40518708808b 0xa5414b818f0482)))) (q (q (q (w 0x207c06b87b480b3 0x32c155870880d3 0x206c3e88611060e 0x63402c80a3135a) (w 0x206c1838069031e 0x1a640f90090f6a 0xfa42e580ab18fd 0x12ac2428487083e)) (q (w 0xc1c02c8ca51386 0x207c80487b51036 0x1c2400d85a680b3 0x63405189ad066a) (w 0x8c42d3401b831e 0x28d400d828f051a 0x1a434780590556 0x206c3da9009103e))) (q (q (w 0x8c01780450fa2 0x6e0008307001a 0x400d80151189 0x341018a74802b) (w 0xd7a011c01b118a 0x3243e4806107c6 0x3443078f190166 0xabc1e187510676)) (q (w 0x400680230406 0x5400d88c5033e 0x14b200acabb0003 0x2eec20f87bd18f2) (w 0x19fc00081190bba 0xabc03787508037 0x6c11a88b70552 0x93c2ee401b801a)))))))) (q (q (q (q (q (q (q (w 0x1eec33f8dcf046a 0x8e00a800d0036 0x2102017c5030a11 0x1ebc070833f154a) (w 0xbc3e440458f7e 0x1fc3dd8d1d008a 0x6c3dd802300f2 0x8e00680150f96)) (q (w 0x1d642558b5709f1 0x209c2dc87e5102e 0x8c3e8881b0f6a 0x8e0008119001a) (w 0xac415d83a3011d 0x1f1410180931ab6 0x543d787bf0f96 0x11600680230b7e))) (q (q (w 0x10dc40c805b1525 0x263465289c307a2 0x206c3da88271042 0x3401180450fa2) (w 0x8e00081190cfe 0x110c279804702c9 0x1abc355853308b6 0x17dc1ba88db0326)) (q (w 0x1562022c67f12b2 0x25642fb88db0326 0xc4c7c740478b62 0x16fc04980430f8a) (w 0x5410187bf0f5e 0x10e011867f001a 0x36419a86fb06ad 0x26c553821501be)))) (q (q (q (w 0xac445c8d5b061e 0x4c0c682eb00ea 0x1f4408c867f0316 0x208400680990f6a) (w 0x10c0008023008a 0x111c0ff88788047 0x122c0298cbb0a6a 0x34742448dcd090e)) (q (w 0x80c3e18c7f07d2 0x340118001002a 0x10e1188c7e802b 0xa341e582210305) (w 0x10c11c8e9d1356 0x29a021c2030126 0x24c02182970562 0x80c63f8e9d0806))) (q (q (w 0x1efc3e189070087 0x543478abb0f5e 0x56011800d0002 0x356c0f9830f1b4d) (w 0x8ac04340539172 0x26480480531042 0x1d0c37985b9102e 0x6340c580a30e5e)) (q (w 0x8c00680010232 0x1a3c00a87b50fa2 0x39e4187871880a7 0x22e46ad82b10522) (w 0x1f448048821003e 0x14c40f80af1036 0x6340518759102e 0x62c6b785b90026))))) (q (q (q (q (w 0x8c08c80150f6a 0x32009c00d0002 0x354103401597f2 0x8e33d8012803f) (w 0xac45448ab110b1 0x8c00680c71112 0x166648801280a7 0x2c4584405380a6)) (q (w 0x2d414580ca80b7 0x2974050857f135a 0xd4c53083c680c3 0x1a609c82ab055a) (w 0x19fc448824f11b5 0x8ea037c00d0102 0xa5203acd2d042e 0xaa403a82cd17ea))) (q (q (w 0x11c2d880c5046a 0xc4c037885b12b2 0x19fc01180530026 0xaac030406f801a) (w 0x2fe443b8883100e 0x18440408a5d0b72 0x14c0378859001a 0xfc421940618046)) (q (w 0x2042df851f0142 0x44526406f801a 0x1a3c52780ef140e 0x1bc43383cd10ee) (w 0x46452e8877100e 0x2045fc85b90142 0xf1a037c859001a 0xe7c379864103e6)))) (q (q (q (w 0x81438483350cba 0x201c4d682ab0196 0x297443b88831f22 0x2fe42dc80a10102) (w 0x8c030806f10b2 0x14c3088013001a 0xdb412b405380b2 0x21202cc00d087a)) (q (w 0x14c08280130046 0x282c44840618026 0x1014123406f90ce 0x15e425f8c150a1a) (w 0x1d64338a4f00de 0x3e2a03cc10501a5 0x18c43387ab0242 0x236c4ac841f03ba))) (q (q (w 0x18e33f810519de 0x18c448836500e9 0x18423685bf00f2 0x18e00980530046) (w 0x10f402c81310e79 0xb64339829e80eb 0x220c4338b130056 0x219c39a80ee8057)) (q (w 0x1d4082802b149e 0x340308063020a 0x324401180530026 0x8e0d680138026) (w 0x4fc3de890b1399 0x19ec000402b8232 0x4c78c802b1eb6 0x38410d402b8046)))))) (q (q (q (q (q (w 0x4460a855f0ade 0x4fc12580410f7a 0x46a188b70232 0x6fc78c87af118a) (w 0x4c00687c50562 0x6015846d0046 0xac000805f1fc1 0xfc3e140018026)) (q (w 0x19ec0a188c50036 0xac25580231e32 0x1f24009892d0002 0x77418240018046) (w 0x1418181b68023 0x71458d40138006 0x6e0068199048a 0x6c0048c45036d))) (q (q (w 0x340098001001a 0x323403587708027 0x4445e389e31916 0x19465981af1172) (w 0x4c08c81471aca 0x4e000800d06ce 0xc0c0aa838d1e1d 0x6dc0028c448037)) (q (w 0x4006801b0012 0xac454682c88037 0x4401c819d001a 0x302011c00105a6) (w 0xc0c0aa838d1ab6 0xc144238af103fa 0x3401180051966 0x1f40ce40238002)))) (q (q (q (w 0xfe00080110057 0x356c020c38d0601 0x8c01f80398072 0x8e000800d05a6) (w 0x1dc2009c05b0025 0x34bc495803706d6 0x4d41588eff052a 0x51c0328cb3035e)) (q (w 0x4c01181190292 0x19fc000800d06ce 0xc440e381ce8027 0x40cc8c450022) (w 0xc1411a80fa8047 0xb4c011800500a7 0x6a011c001001a 0x4c4d1802300b6))) (q (q (w 0x8d403b401b801a 0x6c0a3813d01f6 0x400680131346 0x36c0cc40138cf6) (w 0x7c412f401b833a 0x8e12b83050606 0x17e6ad869b1bf9 0x17c42a8eaf00e1)) (q (w 0x6640e1803f0a3e 0xb4c01c80111966 0x4c000800d0b7e 0xe400d8010807f) (w 0x1f202fc00d0002 0xc002819d0eee 0xfe000803f00be 0xc140ac80091889))))) (q (q (q (q (w 0x268c00080fb046a 0x14a02fc00d007e 0xfc02f80051346 0x2b746fe403f801a) (w 0x4f461b81ab1ab6 0x3401f8119028e 0x4e33d80130002 0x54a01fc68b1295)) (q (w 0x2522029c1dd03be 0x4418282d30302 0xe40098001001a 0x356a01cc001001a) (w 0x111c0d785cf054a 0x341b384a90816 0x10543e3868c80bf 0x244425983110696))) (q (q (w 0x3402f81cf0422 0x122400083050332 0xa401f405f9b9a 0x40040e18211122e) (w 0x66449e848b00be 0x3c405c801d004a 0xc00289a7033a 0x4c000800d0072)) (q (w 0xa60a38064803b 0x122c25483b31945 0x3e2c4a54039801a 0xe3401c8485083e) (w 0x32cc0d78d5b1172 0x135201cc001001a 0x98c36285151062 0x16fc02d8303053e)))) (q (q (q (w 0xe341b282bb0122 0x4041088f0f061e 0x22ec60a8862807f 0x4c01c803e80b7) (w 0xac406380290296 0x40a3813d00b6 0x4e006801d0232 0x305443488110f3d)) (q (w 0x4f402d8013186e 0x3400e8119028e 0xc12009c67b0002 0x285c000401d846a) (w 0x32cc03240398026 0x51c09e86d51e42 0x4c0008039007f 0x14a01cc0310027))) (q (q (w 0x1045e040538602 0x4006843d0022 0x1db47798e128083 0x2f5c0e0805f8f56) (w 0x14c0ce80eb0036 0x340208bc1071a 0xe601c80130002 0xe3443182d9062d)) (q (w 0x86c5e088b9062a 0x3440788c851c3a 0x40068039033a 0x127c3b640398026) (w 0x16c1588f471966 0x51c09e824d03d6 0x400680390232 0x4c04240398026))))))) (q (q (q (q (q (q (w 0xe40008feb0072 0x32cc70681ea8083 0x52c39e8111190a 0x1040a3813d0292) (w 0x4c44480130002 0x5240a5873d020a 0x4c00080390082 0x401f81988027)) (q (w 0x4e0098039833e 0xc140088055108d 0x1d7c7158766807f 0x8601080fb055e) (w 0x44169801b003a 0x76000800d007e 0x13ec645802f1225 0x674068803b1f4e))) (q (q (w 0x34000801d038e 0x151c4908528805f 0x3a42478acf097e 0x1dec3bf87810f1a) (w 0xdc02b90030eea 0x1064b385b1007f 0x14e3bd8e2b0f09 0xfa02bc7f5006e)) (q (w 0x10402b82d9036e 0x27c0e3802f06ca 0x4006801d0012 0xb4c008401d8026) (w 0x12d413b40118002 0x19e2017c5410e42 0x140c3bd401d803a 0xec7d38c8b0a22)))) (q (q (q (w 0x3fe4000800d0b3e 0x740158001003a 0x6200ec6790002 0x67406880f30cf6) (w 0xbf200cc01d0002 0x7400c80011fd6 0x3b418c82c88033 0x34cc661401d833a)) (q (w 0xabc2c383dd07f6 0xe341e383c90552 0x400680ed0592 0x16540ce80130032) (w 0x400980190022 0x460008011003a 0x73c801815709a1 0x9449e8d330916))) (q (q (w 0x6740cc859701e2 0x640008011130e 0x2ea40db40118026 0x8940bf401d801a) (w 0xc1408481c11e06 0x24075843d17ae 0x642368001003a 0x40ce80110026)) (q (w 0x10f45d48256803b 0x13c2434025801a 0x2ddc0e083fb186e 0x95a015c0fd0332) (w 0x340158009016e 0x440128013003a 0x40ce80010032 0xc00280228013))))) (q (q (q (q (w 0x1600680110012 0x2633d859701dd 0x9143ef85111c9d 0x407b800d0652) (w 0x1adc02a827e8023 0x6400480590022 0x3fac000819d000a 0x1d1a002c001000a)) (q (w 0xf5c47080470cc6 0x78469c870103a2 0x4640cb82510fb6 0x51c0a5813d0292) (w 0x461eb879e8013 0x30dc60a87dd10d2 0x4c1b280450033 0x140a3813d0232))) (q (q (w 0x5c4e2401d8002 0x30544334017990a 0xe3414f831d0a82 0x2c00b8cb31c5e) (w 0x15fc02140179aca 0x8e3c187850eea 0x1e5c40c806b103d 0x113422b4025902e)) (q (w 0xf241a68a35051a 0x1a14028402b878e 0x1434015838d04c2 0x84663850b0a1e) (w 0xdc3ae80531966 0xd940128017007a 0x14c6598021046a 0x4200bc03d006e)))) (q (q (q (w 0x5c61b8e41004e 0x741b2803d0eba 0x464009800d0012 0x140a3814b027a) (w 0x144402440098002 0x15e42bb8c15007a 0xb416680968023 0x7ac245856d198e)) (q (w 0xdec3728067002f 0x30dc198867b04be 0x7401480110a82 0x464009800d0012) (w 0x140a3813d0292 0x287c01140098002 0x1b435683e3071a 0x1a1c04c868301fe))) (q (q (w 0x1a3c0228679044a 0xd9400c846d001a 0x51c09e81190026 0x460048001000a) (w 0x24008810500b9 0x5240a3813d0296 0xe400080050232 0x160ee81588003)) (q (w 0x191a004c00106b5 0xd4440b40118002 0x1a441340138efe 0x25200cc81b0ef6) (w 0xdca00ec3cb0556 0x183c00a88170026 0x4e755800d0002 0x1ebc3e5806918f9)))))) (q (q (q (q (q (w 0x2ec3e240158f7e 0x1ed41a888b9002a 0x3aac00987730f76 0x4e0008647001a) (w 0x3c8400ac13d142d 0x2413a80308043 0x3c8450189628047 0x3214000801f0542)) (q (w 0x4c0a380230012 0x31947908a96803f 0x16c432885750622 0x15da013c0130002) (w 0x246428275005e 0x641e540298026 0xa446287d1102e 0x340048e1d003e))) (q (q (w 0x9c13a806e8033 0x8c0048c851c3a 0xa441240198032 0x2e2c19c401f8012) (w 0xf1c1c6829f05b2 0x2094037800d0016 0x321400c8021003e 0x4c01180091c3a)) (q (w 0x22e426084c68027 0xb6410183368033 0x7e006800b053e 0x62008c0110025) (w 0x191c00680091c3a 0xdcc00640138002 0x1f22011c7cd0002 0x4323860f158a)))) (q (q (q (w 0x1f22013c009190a 0x2470e80270046 0x8e75580010c8e 0x292a013c1470b2d) (w 0x1a043c5876d055e 0x640088009001a 0x191c0048e1d001a 0x191c00488250002)) (q (w 0xe3400f40118002 0x2470e8013078e 0x209400880010c8e 0x4600086470012) (w 0x1fcc6a5801d1121 0x3874000800d10ee 0x4400086470012 0xe941b387968027))) (q (q (w 0x209c48d83c70eb2 0x2470e80110026 0x8c0008647001a 0xbba008c0230042) (w 0x1f24073800d0002 0x191c00488250012 0x247ad40138002 0x352c19e40138026)) (q (w 0x10f47fc82588033 0x7e0e08254803b 0x400681470039 0x7140cc401d8022) (w 0x51c4b540218022 0x1a9c2eb40238292 0x110458081150caa 0xa613782e10432))))) (q (q (q (q (w 0xc2015c01f0021 0x3ac39e402d8012 0x440e28cb30492 0x3bcc543402f8026) (w 0xac01387ab0eda 0x4c0168009005e 0x662013c0091112 0x440e28cb3049a)) (q (w 0x7402f402f8026 0xac013802f005a 0x82013c0130012 0x440138cb30686) (w 0x95436a40218026 0x4c013819f0042 0x6c08d80048043 0x92465980010046))) (q (q (w 0x2cfc12c40058022 0x714000800d028e 0x198a00dc0111966 0x65c3a387db1a72) (w 0xac0cc81190292 0x441248cb3038a 0x4c00280130036 0x79c6508f2c800b)) (q (w 0x12ac07586b707f6 0x92400283671a66 0x4c00881c51966 0x3c479840058042) (w 0x9ec16787e103ca 0xff435582ff019e 0xa843498361001e 0x340a389bf0052)))) (q (q (q (w 0x4c01580110002 0x12c44d9400f8bee 0x16c42ba89631676 0xac2fb8a23001e) (w 0x3e009800106b6 0xabc1e483a50f55 0x3c026801f0eda 0x4c008800106b6)) (q (w 0x3e00680050042 0x4600680730ed9 0x219c00b84fd1585 0x1c0258883198e) (w 0x9408d800b0032 0x4640a482d9006a 0x8d40de8151029e 0x2164717838d0022))) (q (q (w 0x8400980010056 0x24007800d000a 0x1c0158e0a800f 0x1e00280130012) (w 0x344b18a670065 0x233c7af40098002 0x3427a80091676 0x41ad802b000a)) (q (w 0x260098021000e 0xc2428be50d59 0x252414f82a70c96 0x20940f5800b0916) (w 0xe34006800106b6 0xd6c004801d1c5e 0x4c000800d0056 0xe0108007000a))))))))) (q (w 0xac3d583a51121 0x34001835b1c5e 0xe00280130002 0x1400180150da9) (w 0x86470026 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h43 h48 h51 h55 h59 h60 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4022,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,(R u34 Z1801 34),Z2793⟩,⟨⟨Z320,Z4159,Z320,Z320⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R u123 Z3099 123)⟩,⟨(R Z564 u107 107),Z1283,(R u43 Z2185 43),Z3613⟩,⟨Z723,(R Z1494 u95 95),Z2513,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1854,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z417 1),(R (R Z1178 u71 71) u119 119),Z2034,Z3220⟩,⟨Z622,(R u82 Z1328 82),Z2281,Z3749⟩,⟨(R u32 Z780 32),(R u32 Z1514 32),(R (R (R (R u51 Z2615 51) u55 55) u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,Z1898,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z455,Z1211,(R u43 Z2077 43),Z3325⟩,⟨Z650,Z1381,Z2329,Z3847⟩,⟨Z804,(R u32 Z1620 32),Z2710,Z3974⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,Z1074,(R u98 Z1942 98),(R Z2991 u60 60)⟩,⟨(R u43 Z528 43),Z1245,(R u34 Z2132 34),Z3493⟩,⟨Z669,Z1440,Z2365,Z3908⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2755,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R u34 Z1813 34),Z2801⟩,⟨⟨Z362,(R Z4163 u60 60),Z362,Z362⟩,Z1129,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u123 Z3106 123)⟩,⟨Z598,(R u18 Z1290 18),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3637⟩,⟨Z735,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3937⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4051,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1007 82),Z1867,Z2904⟩,⟨(R u1 Z424 1),Z1182,Z2044,(R (R Z3224 u125 125) u128 128)⟩,⟨Z632,(R u82 Z1334 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3774⟩,⟨(R u32 Z785 32),Z1532,Z2647,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4099 u60 60),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1048,Z1905,(R u123 Z2941 123)⟩,⟨Z497,Z1218,Z2096,Z3382⟩,⟨Z654,(R Z1388 u95 95),(R u48 Z2333 48),Z3866⟩,⟨(R (R Z826 u96 96) u112 112),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3979 u60 60)⟩⟩,⟨⟨⟨Z302,Z4132,Z302,Z302⟩,(R u18 Z1083 18),(R u98 Z1949 98),Z3001⟩,⟨(R u43 Z532 43),Z1254,(R u98 Z2151 98),Z3521⟩,⟨(R Z695 u142 142),Z1452,(R Z2377 u112 112),Z3914⟩,⟨(R u82 Z903 82),Z1746,Z2762,Z4008⟩⟩⟩,⟨⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R Z966 u115 115),(R u98 Z1829 98),Z2859⟩,⟨⟨Z399,(R Z4167 u60 60),Z399,Z399⟩,Z1141,(R u48 Z2019 48),Z3194⟩,⟨Z614,(R u18 Z1302 18),(R u48 (R u43 Z2230 43) 48),Z3665⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u32 Z1502 32),(R u98 (R u82 Z2577 82) 98),Z3941⟩⟩,⟨⟨⟨Z176,Z4058,Z176,Z176⟩,(R u82 Z1012 82),Z1875,(R (R Z2910 u119 119) u128 128)⟩,⟨(R u65 Z440 65),(R u32 Z1191 32),(R Z2059 u112 112),(R Z3228 u125 125)⟩,⟨Z638,Z1344,Z2307,Z3799⟩,⟨(R u48 Z790 48),Z1536,Z2690,Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R u34 Z1916 34),(R u123 Z2953 123)⟩,⟨Z512,(R Z1230 u96 96),(R (R Z2114 u97 97) u107 107),Z3422⟩,⟨Z659,(R u32 Z1400 32),(R u48 Z2343 48),Z3897⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2745,Z3983⟩⟩,⟨⟨⟨Z309,Z4146,Z309,Z309⟩,(R u18 Z1094 18),Z1962,Z3010⟩,⟨Z543,Z1262,(R u98 Z2158 98),Z3559⟩,⟨Z707,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2450 48),Z3918⟩,⟨(R u82 Z910 82),(R u51 (R u43 Z1763 43) 51),Z2776,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2878⟩,⟨(R Z403 u71 71),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 Z2026 48),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z618,(R u82 Z1319 82),Z2269,Z3691⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1509,(R u51 Z2597 51),Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4063 u60 60),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,Z1886,Z2921⟩,⟨(R u65 Z447 65),(R u32 Z1199 32),(R u43 Z2067 43),Z3319⟩,⟨Z645,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3816⟩,⟨(R u32 Z794 32),(R Z1548 u96 96),(R Z2695 u115 115),Z3967⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4112 u60 60),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1065,(R u98 Z1932 98),Z2965⟩,⟨(R u43 Z519 43),Z1235,(R u34 Z2122 34),Z3447⟩,⟨Z665,Z1423,Z2361,Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3993⟩⟩,⟨⟨⟨Z316,(R Z4150 u60 60),Z316,Z316⟩,(R u82 Z1109 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z555,Z1273,Z2166,Z3585⟩,⟨Z719,Z1478,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3922⟩,⟨Z917,Z1779,Z2782,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u51 Z935 51),(R u34 Z1802 34),Z2794⟩,⟨⟨Z322,(R Z4160 u60 60),Z322,Z322⟩,(R u82 Z1120 82),(R (R Z2006 u71 71) u111 111),(R u123 Z3100 123)⟩,⟨Z565,Z1285,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3632⟩,⟨Z724,(R (R Z1495 u95 95) u125 125),(R (R Z2537 u97 97) u115 115),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1855,Z2897⟩,⟨(R u1 Z420 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2040,Z3221⟩,⟨Z628,(R u82 Z1329 82),Z2283,Z3756⟩,⟨(R u48 Z781 48),(R u32 Z1515 32),(R (R (R (R u51 Z2616 51) u55 55) u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4093,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R Z1900 u97 97),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z478,Z1212,(R u43 Z2080 43),Z3327⟩,⟨Z651,(R u123 Z1382 123),(R u48 Z2330 48),Z3848⟩,⟨Z805,(R u32 Z1623 32),Z2719,Z3976⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4129,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1076,(R u98 Z1943 98),Z2992⟩,⟨Z529,Z1247,(R u34 Z2134 34),Z3495⟩,⟨Z671,(R Z1441 u96 96),Z2374,Z3910⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z2756,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R u98 Z1826 98),Z2802⟩,⟨⟨Z363,Z4164,Z363,Z363⟩,Z1130,Z2011,Z3111⟩,⟨Z606,(R u18 Z1293 18),Z2223,Z3639⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3938 u60 60)⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,(R u82 Z1008 82),Z1868,(R (R Z2906 u119 119) u128 128)⟩,⟨(R u1 Z426 1),(R u32 Z1184 32),Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨Z633,Z1337,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3793⟩,⟨(R u48 Z786 48),Z1533,(R u51 Z2653 51),(R Z3959 u60 60)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,(R u34 Z1906 34),(R u123 Z2942 123)⟩,⟨Z498,Z1224,Z2097,Z3384⟩,⟨Z656,Z1394,Z2339,Z3868⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3980⟩⟩,⟨⟨⟨Z305,Z4143,Z305,Z305⟩,(R u18 Z1087 18),(R u98 Z1950 98),Z3003⟩,⟨Z533,Z1256,(R u98 Z2152 98),Z3524⟩,⟨(R Z697 u142 142),Z1453,(R Z2381 u112 112),Z3915⟩,⟨(R u82 Z906 82),(R u43 Z1751 43),Z2767,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z967 u115 115),(R u98 Z1836 98),Z2871⟩,⟨(R Z400 u71 71),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 Z2020 48),Z3195⟩,⟨Z615,(R u18 Z1303 18),(R u48 Z2236 48),Z3670⟩,⟨(R (R Z771 u71 71) u95 95),(R u32 Z1503 32),(R u98 (R u82 Z2583 82) 98),Z3942⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,Z1021,Z1877,(R Z2911 u128 128)⟩,⟨(R u65 Z441 65),Z1192,(R Z2063 u112 112),(R Z3229 u128 128)⟩,⟨Z639,Z1349,Z2311,Z3800⟩,⟨(R u32 Z791 32),Z1545,Z2691,Z3963⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,(R u34 Z1917 34),(R u123 Z2954 123)⟩,⟨Z513,(R Z1232 u96 96),(R (R Z2116 u97 97) u107 107),Z3441⟩,⟨Z660,(R u32 Z1406 32),(R u48 Z2344 48),Z3898⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3984⟩⟩,⟨⟨⟨Z310,Z4147,Z310,Z310⟩,(R u82 Z1103 82),Z1965,Z3013⟩,⟨Z544,Z1264,(R u98 Z2160 98),Z3560⟩,⟨Z713,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2453 48),Z3919⟩,⟨(R u82 Z912 82),(R u43 Z1764 43),Z2778,(R Z4013 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),(R u98 Z1840 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R Z404 u71 71),Z1156,(R u48 Z2028 48),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z619,(R u82 Z1322 82),(R (R Z2270 u107 107) u112 112),Z3703⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1510,(R u51 Z2598 51),Z3947⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4064,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1032,Z1892,Z2922⟩,⟨(R u65 Z449 65),(R u32 Z1200 32),Z2070,Z3321⟩,⟨Z646,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z3817⟩,⟨(R u48 Z795 48),(R Z1552 u96 96),(R Z2696 u115 115),Z3969⟩⟩,⟨⟨⟨Z275,Z4113,Z275,Z275⟩,Z1069,(R u98 Z1936 98),Z2971⟩,⟨(R u43 Z522 43),Z1236,(R u34 Z2125 34),Z3488⟩,⟨Z666,Z1428,Z2362,Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R Z2751 u125 125),Z3994⟩⟩,⟨⟨⟨Z317,Z4151,Z317,Z317⟩,(R u82 Z1113 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R Z561 u107 107),Z1274,(R u43 Z2172 43),Z3586⟩,⟨Z720,Z1479,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3923⟩,⟨Z922,(R (R (R Z1796 u97 97) u107 107) u115 115),Z2783,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u51 Z936 51),(R u34 Z1810 34),Z2795⟩,⟨⟨Z323,Z4161,Z323,Z323⟩,(R u82 Z1121 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u123 Z3101 123)⟩,⟨Z575,Z1286,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3633⟩,⟨Z726,(R (R Z1496 u95 95) u125 125),(R (R Z2538 u97 97) u115 115),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1860,Z2898⟩,⟨(R u1 Z421 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2041,Z3222⟩,⟨Z630,(R u82 Z1331 82),Z2285,Z3765⟩,⟨(R u32 Z783 32),(R u32 Z1516 32),(R (R (R (R u51 Z2619 51) u55 55) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1044,(R Z1901 u97 97),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R Z483 u2 2),Z1214,Z2083,Z3328⟩,⟨Z652,(R u123 Z1383 123),(R u48 Z2331 48),Z3849⟩,⟨Z808,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2997⟩,⟨(R u43 Z530 43),Z1248,(R u98 Z2145 98),Z3496⟩,⟨Z681,(R Z1446 u96 96),Z2375,Z3911⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),Z2757,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u98 Z1827 98),Z2804⟩,⟨⟨Z391,(R Z4165 u60 60),Z391,Z391⟩,Z1132,(R u48 Z2013 48),(R Z3123 u128 128)⟩,⟨Z612,(R u18 Z1297 18),(R u48 (R u43 Z2224 43) 48),Z3641⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1500,(R u34 (R u18 Z2560 18) 34),Z3939⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,(R u82 Z1009 82),Z1872,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z434 65),(R u32 Z1187 32),Z2053,(R (R Z3226 u125 125) u128 128)⟩,⟨Z634,Z1341,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3794⟩,⟨(R u48 (R u32 Z787 32) 48),Z1534,(R u51 Z2654 51),Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,(R u34 Z1910 34),Z2947⟩,⟨Z501,Z1227,Z2109,Z3385⟩,⟨Z657,(R u32 Z1395 32),(R u48 Z2341 48),Z3895⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 (R u1 Z1663 1) 34),Z2732,Z3981⟩⟩,⟨⟨⟨Z307,Z4144,Z307,Z307⟩,(R u18 Z1088 18),Z1958,Z3004⟩,⟨Z539,Z1259,(R u98 Z2154 98),Z3546⟩,⟨Z700,Z1455,(R u48 Z2446 48),(R Z3916 u60 60)⟩,⟨(R u82 Z907 82),(R u51 Z1752 51),Z2768,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u98 Z1837 98),Z2872⟩,⟨(R Z401 u71 71),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2021,Z3196⟩,⟨Z616,(R u18 Z1306 18),(R u48 Z2241 48),Z3689⟩,⟨(R (R Z772 u71 71) u111 111),(R u32 Z1504 32),(R u98 (R u82 Z2586 82) 98),Z3943⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,Z1023,Z1880,Z2912⟩,⟨(R u65 Z443 65),(R u32 Z1196 32),Z2064,Z3317⟩,⟨Z640,Z1355,Z2320,Z3810⟩,⟨(R u48 Z792 48),Z1546,Z2693,Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R u34 Z1918 34),Z2958⟩,⟨Z517,(R Z1233 u96 96),Z2117,Z3445⟩,⟨Z663,(R u32 Z1411 32),(R u48 Z2345 48),Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3985⟩⟩,⟨⟨⟨Z314,Z4148,Z314,Z314⟩,(R u82 Z1107 82),Z1971,Z3015⟩,⟨Z546,Z1267,(R u98 Z2161 98),Z3561⟩,⟨Z715,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3920⟩,⟨(R u82 Z914 82),(R u51 Z1765 51),Z2779,(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1850,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨Z405,(R (R Z1176 u71 71) u95 95),(R u48 Z2029 48),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z620,(R u82 Z1323 82),(R (R Z2271 u107 107) u112 112),Z3706⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u32 Z1512 32),(R u51 Z2604 51),Z3949⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,Z1037,Z1893,Z2932⟩,⟨(R u65 Z450 65),(R u32 Z1202 32),Z2074,Z3323⟩,⟨Z647,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2327 u125 125),Z3823⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1617 32),(R Z2697 u115 115),Z3971⟩⟩,⟨⟨⟨Z276,Z4125,Z276,Z276⟩,Z1070,(R u98 Z1937 98),Z2972⟩,⟨Z524,Z1239,(R u34 Z2128 34),Z3489⟩,⟨Z667,Z1430,Z2363,Z3904⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3997⟩⟩,⟨⟨⟨Z318,Z4152,Z318,Z318⟩,(R u82 Z1114 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R Z562 u107 107),Z1277,(R u43 Z2174 43),Z3602⟩,⟨Z721,Z1481,Z2488,Z3924⟩,⟨(R u51 Z924 51),Z1799,Z2787,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u51 Z937 51),(R u34 Z1811 34),Z2800⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,Z1126,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u123 Z3105 123)⟩,⟨Z597,Z1288,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3635⟩,⟨Z729,(R (R Z1497 u95 95) u125 125),Z2541,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1866,Z2901⟩,⟨(R u1 Z423 1),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2043,Z3223⟩,⟨Z631,(R u82 Z1332 82),Z2294,Z3773⟩,⟨(R u48 Z784 48),Z1525,(R (R (R (R u51 Z2620 51) u55 55) u59 59) u179 179),Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1046,(R Z1903 u97 97),(R u123 Z2940 123)⟩,⟨Z486,Z1215,Z2089,Z3372⟩,⟨Z653,(R u123 Z1387 123),(R u48 Z2332 48),Z3854⟩,⟨Z814,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3978⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4131 u60 60),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2998⟩,⟨(R u43 Z531 43),Z1251,(R u98 Z2148 98),Z3517⟩,⟨(R Z694 u142 142),Z1447,(R Z2376 u112 112),Z3913⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2761,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4032 u60 60),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z960,(R u98 Z1828 98),Z2805⟩,⟨⟨Z395,Z4166,Z395,Z395⟩,Z1135,(R u48 Z2016 48),Z3177⟩,⟨Z613,(R u18 Z1299 18),(R u48 (R u43 Z2228 43) 48),Z3661⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),Z3940⟩⟩,⟨⟨⟨Z175,Z4057,Z175,Z175⟩,(R u82 Z1011 82),Z1874,(R (R Z2909 u119 119) u128 128)⟩,⟨(R u65 Z437 65),(R u32 Z1190 32),Z2056,(R (R Z3227 u125 125) u128 128)⟩,⟨Z637,Z1343,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3797⟩,⟨(R u32 Z789 32),Z1535,(R Z2673 u60 60),Z3961⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R u34 Z1911 34),Z2948⟩,⟨(R Z510 u66 66),(R Z1229 u96 96),(R (R Z2112 u97 97) u107 107),Z3417⟩,⟨Z658,(R u32 Z1399 32),(R u48 Z2342 48),Z3896⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),Z2736,Z3982⟩⟩,⟨⟨⟨Z308,Z4145,Z308,Z308⟩,(R u18 Z1089 18),Z1959,Z3007⟩,⟨Z541,Z1260,(R u98 Z2157 98),Z3553⟩,⟨Z701,Z1464,(R u48 Z2448 48),Z3917⟩,⟨(R u82 Z909 82),(R u51 (R u43 Z1754 43) 51),Z2769,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2875⟩,⟨(R Z402 u71 71),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 Z2025 48),Z3197⟩,⟨Z617,(R u82 Z1316 82),Z2265,Z3690⟩,⟨(R (R Z773 u95 95) u111 111),Z1507,(R u98 (R u82 Z2587 82) 98),Z3944⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,Z1025,Z1881,Z2920⟩,⟨(R u65 Z446 65),(R u32 Z1197 32),(R u43 Z2065 43),Z3318⟩,⟨Z643,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1547 u96 96),(R Z2694 u115 115),Z3965⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4111,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1064,(R u34 Z1922 34),(R Z2963 u125 125)⟩,⟨Z518,(R Z1234 u96 96),(R u34 Z2119 34),Z3446⟩,⟨Z664,(R Z1418 u60 60),Z2354,Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1723 34),(R Z2749 u119 119),Z3986⟩⟩,⟨⟨⟨Z315,(R Z4149 u60 60),Z315,Z315⟩,(R u82 Z1108 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3017⟩,⟨Z550,Z1268,(R u98 Z2163 98),Z3582⟩,⟨Z718,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3921⟩,⟨(R u82 (R Z916 u66 66) 82),(R u51 (R u43 Z1766 43) 51),Z2781,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1852,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z406,(R (R Z1177 u95 95) u119 119),(R u48 Z2031 48),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z621,(R u82 Z1325 82),Z2276,Z3745⟩,⟨Z777,(R u32 Z1513 32),(R u51 Z2610 51),Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4083,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,Z1894,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z452 65),Z1205,(R u43 Z2076 43),Z3324⟩,⟨Z648,(R u123 Z1371 123),(R (R Z2328 u111 111) u125 125),Z3842⟩,⟨(R u48 (R u32 Z797 32) 48),(R u32 Z1618 32),Z2700,Z3973⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,Z1072,(R u98 Z1938 98),(R Z2989 u60 60)⟩,⟨(R u43 Z525 43),Z1242,(R u34 Z2131 34),Z3491⟩,⟨Z668,Z1436,Z2364,Z3906⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2753,Z3998⟩⟩,⟨⟨⟨Z319,Z4158,Z319,Z319⟩,(R u82 Z1115 82),Z1985,(R u123 (R (R Z3068 u107 107) u115 115) 123)⟩,⟨(R Z563 u107 107),Z1280,(R u43 Z2179 43),Z3603⟩,⟨Z722,Z1490,(R u51 Z2499 51),Z3928⟩,⟨(R u51 Z926 51),(R u34 Z1800 34),Z2788,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
