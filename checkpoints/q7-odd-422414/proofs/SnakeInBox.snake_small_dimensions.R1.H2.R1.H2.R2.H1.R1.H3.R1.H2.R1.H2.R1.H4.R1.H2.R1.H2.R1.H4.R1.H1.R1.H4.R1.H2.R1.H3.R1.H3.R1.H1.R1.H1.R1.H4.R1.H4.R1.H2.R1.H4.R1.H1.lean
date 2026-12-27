import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133055537627226) (lf 155655) (lf 155655)) (lf 15637749897) (lf 50033618231379) (lf 3522841)) (node (lf 5301723143) (lf 31339772796967) (lf 50033349713947) (lf 3490139)) (node (lf 87421443301511) (lf 1499295) (lf 57731273482311) (lf 1179749)) (node (lf 1302559) (lf 58829979607051) (lf 1666395090623021106) (lf 1335397))) (node (node (node (lf 13355786375) (lf 16913317990) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 133605361377491) (lf 3408175)) (node (lf 7674566190327676371080) (lf 8120639543) (lf 6241869901) (lf 3457383)) (node (lf 10330428900450345598996) (lf 1679561) (lf 1621353597059760200) (lf 10201374744)) (node (lf 2214846493) (lf 1053955576194228362) (lf 136905641320629) (lf 119858981978166))) (node (node (lf 1812062219) (lf 63225878437907) (lf 2007253) (lf 3506491)) (node (lf 12013723795) (lf 32439015923739) (lf 778327) (lf 3391859)) (node (lf 50029859659795) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 10469810204)) (node (lf 352291) (lf 14832738445) (lf 16712114409) (lf 133053390143546))) (node (node (lf 147339658502154) (lf 3825639475) (lf 14430150809) (lf 3244363)) (node (lf 30238650343447) (lf 1548349) (lf 106993846205060452603936802) (lf 3408255)) (node (lf 120409073901723) (lf 7047094345) (lf 16980484269) (lf 126454441230366)) (node (lf 1368103) (lf 114363102478478) (lf 3260675) (lf 128656685744206)))) (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 7181131819) (lf 63228026216531) (lf 3440927)) (node (lf 87420906365063) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3342685)) (node (lf 118207768879239) (lf 499745) (lf 1612345848116297766) (lf 16644178040)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 134156727894194) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 136355683172466) (lf 11208417415) (lf 11208417415)) (lf 352295) (lf 981902380739747986) (lf 3277107)) (node (lf 936836693155217544) (lf 8120639513) (lf 12839352759550854397980) (lf 3309929)) (node (lf 101715094446217) (lf 1876181) (lf 15638257833) (lf 133051108442136)) (node (lf 2214830105) (lf 6241755211) (lf 139104933028053) (lf 128655075131446))) (node (node (lf 5033385995) (lf 133602945179827) (lf 16443416725) (lf 3375425)) (node (lf 14161436819) (lf 1414162721943142426) (lf 6376087631) (lf 3309941)) (node (lf 50031738707987) (lf 127008023060679) (lf 129758144512170) (lf 136349911810076)) (node (lf 1400995) (lf 44535523139655) (lf 139104664395965) (lf 14362001475))) (node (node (lf 112710479093899) (lf 4094074901) (lf 16711852185) (lf 3457359)) (node (lf 47830836371475) (lf 1423171021246464028) (lf 1053968771944571042) (lf 3539327)) (node (lf 8043618171440365453450) (lf 1712329) (lf 1933544) (lf 16912728094)) (node (lf 56628540137479) (lf 5436465229) (lf 3350935) (lf 119861129461846)))) (node (node (node (node (lf 89070240874630) (lf 16242221170) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 113810124955783) (lf 12416639155) (lf 120410684874907) (lf 3490145)) (node (lf 100615985488007) (lf 614467) (lf 128108608643239) (lf 10200834072)) (node (lf 10805829787) (lf 120410282221707) (lf 2007157) (lf 16643981347))) (node (node (lf 84122371432583) (lf 1466419) (lf 6241820755) (lf 3408183)) (node (lf 3422740499) (lf 136901614297257) (lf 121510733389981) (lf 3457387)) (node (lf 1269787) (lf 56630151028807) (lf 16712016041) (lf 10469269532)) (node (lf 88521357631641) (lf 14027432139) (lf 9150688575524852891828) (lf 12482797626))) (node (node (lf 13624254603) (lf 133602945163411) (lf 1540282755446358038) (lf 3547567)) (node (lf 99516339626131) (lf 103916399648939) (lf 6375989279) (lf 3424633)) (node (lf 120407194837147) (lf 127007486173319) (lf 1941613) (lf 100066161770526)) (node (lf 1384611) (lf 12322848423588720623686) (lf 139104597278908) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 136353804877976) (lf 3162451)) (node (lf 47832447049751) (lf 139100906021037) (lf 860261) (lf 1179683)) (node (lf 103914386186381) (lf 1646729) (lf 15839592656) (lf 12483584058)) (node (lf 127004935774343) (lf 114912858316945) (lf 3547567) (lf 128657222615126)))) (node (node (node (node (lf 2617368583) (lf 2064613) (lf 2617368583) (lf 2617368583)) (lf 837764100167843978) (lf 118211795902611) (lf 3326245)) (node (lf 79724190736521) (lf 828762948696850582) (lf 120960977551514) (lf 3309923)) (node (lf 6715326495144419672198) (lf 696393) (lf 127558852591782) (lf 10201096216)) (node (lf 10671579279) (lf 129206509461643) (lf 13724904574675183108148) (lf 102266795671606))) (node (node (lf 110511187435657) (lf 63225475784723) (lf 14832804051) (lf 3522871)) (node (lf 5570453523) (lf 1116994424628740264) (lf 1135028616763703500) (lf 3244397)) (node (lf 50029859676187) (lf 56630151012359) (lf 1925227) (lf 10469531676)) (node (lf 88521290514584) (lf 14832771277) (lf 206716307144808) (lf 12483076154))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 14430036119) (lf 3293509)) (node (lf 954862087250813074) (lf 12550824091) (lf 1585318752055590944) (lf 3219847)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 15906726061) (lf 117658348077086)) (node (lf 1482925) (lf 114912858300615) (lf 3162371) (lf 119860592590926))) (node (node (lf 43432789794827) (lf 16443220149) (lf 1794139) (lf 3424599)) (node (lf 84023517546404981246148614) (lf 851282596235411612) (lf 1908965) (lf 1179715)) (node (lf 8117414157133615939732) (lf 58829174317131) (lf 63228563054643) (lf 14362001443)) (node (lf 12416524455) (lf 14027432081) (lf 3211543) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354072559706) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1044936279962468488) (lf 63227757764691) (lf 3490077)) (node (lf 5301854223) (lf 31339772796951) (lf 12765570287955625001034) (lf 3195229)) (node (lf 100615985504407) (lf 12483739806) (lf 57731273482279) (lf 15436218470)) (node (lf 18144022454287) (lf 99739700883462732043010058) (lf 134706483716307) (lf 1876131))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 120410953375891) (lf 3457327)) (node (lf 936828446616682632) (lf 66524279136281) (lf 6241869853) (lf 3539303)) (node (lf 10330428900450345598984) (lf 1745097) (lf 1621361843598295112) (lf 15369175064)) (node (lf 2214846493) (lf 1053962173263995018) (lf 139104664576213) (lf 12214640694))) (node (node (lf 2885804043) (lf 92484965266054652776169490) (lf 1745045) (lf 3522875)) (node (lf 14161207443) (lf 1414163272303001642) (lf 778319) (lf 3424627)) (node (lf 32437673615371) (lf 118211393167559) (lf 130307900334283) (lf 126454307012636)) (node (lf 417827) (lf 15906480269) (lf 16712114361) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 4094074931) (lf 16711868617) (lf 3293515)) (node (lf 47830836387863) (lf 4094124085) (lf 106994141352965631956762658) (lf 3441023)) (node (lf 120409073868947) (lf 14027399367) (lf 15906480301) (lf 128653464518686)) (node (lf 3691307015) (lf 114363102445710) (lf 3285391) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 7181000715) (lf 50033618214931) (lf 3473695)) (node (lf 113809185431687) (lf 1396146674501828630) (lf 121510733439179) (lf 3318163)) (node (lf 118209782161559) (lf 466977) (lf 1612345848116068390) (lf 2064528)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 134156727763122) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 16913416306) (lf 13355901063) (lf 13355901063)) (lf 352271) (lf 1089988771796639890) (lf 3309875)) (node (lf 1204243) (lf 101717107974297) (lf 139103053766869) (lf 3342697)) (node (lf 10268876937) (lf 125358554317000) (lf 136904835915977) (lf 136349643374616)) (node (lf 2214830105) (lf 7315497035) (lf 139104933028021) (lf 133053121708086))) (node (node (lf 9597722763) (lf 133603213615283) (lf 1761367) (lf 3440961)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 6376087583) (lf 3342709)) (node (lf 50031738707979) (lf 127007083520135) (lf 129758144315562) (lf 16912711708)) (node (lf 1466531) (lf 44535523139599) (lf 139104127525053) (lf 14630469699))) (node (node (lf 95118293082253) (lf 7852236853) (lf 16711753881) (lf 3490127)) (node (lf 47832446984211) (lf 103916399665309) (lf 1089997568963535010) (lf 10201727000)) (node (lf 8043618172539877081226) (lf 15638077641) (lf 15839592656) (lf 12214255651)) (node (lf 10847144912192639614982) (lf 5436465225) (lf 3449251) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 102158438020455122562727954) (lf 3195173)) (node (lf 711647915559436422) (lf 12416639143) (lf 120960977617098) (lf 3514795)) (node (lf 118208171532423) (lf 680003) (lf 127558852821190) (lf 10939990040)) (node (lf 10805829783) (lf 129206375243915) (lf 66528306159701) (lf 16644333688))) (node (node (lf 92918464454791) (lf 32439284441139) (lf 7852433491) (lf 3424567)) (node (lf 5570224147) (lf 136901614297241) (lf 139103053766813) (lf 3506539)) (node (lf 17044376608787) (lf 56630687899719) (lf 15638012073) (lf 10940022812)) (node (lf 88521357631633) (lf 14832738507) (lf 9298262528114529304756) (lf 113262180548666))) (node (node (lf 10403045515) (lf 133603213598867) (lf 1540282755446259734) (lf 3178821)) (node (lf 117108525670547) (lf 103916399648923) (lf 6241787937) (lf 3449251)) (node (lf 102814874558611) (lf 127008023044231) (lf 200118431940684) (lf 102265185058846)) (node (lf 1417379) (lf 12322848423588720623630) (lf 139104060407996) (lf 16643981379))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 1117010369560772760) (lf 3277139)) (node (lf 47832446984199) (lf 139100906021021) (lf 893029) (lf 1335440)) (node (lf 121508719730829) (lf 15638012041) (lf 1990771) (lf 1335363)) (node (lf 127005875298439) (lf 14027448521) (lf 3383707) (lf 133055269191766)))) (node (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 1053944578863022218) (lf 133605361361107) (lf 3162407)) (node (lf 114908697059469) (lf 1515577) (lf 120410617757850) (lf 3342691)) (node (lf 7895918115861830975622) (lf 827469) (lf 127008761233574) (lf 113259898847256)) (node (lf 10671546511) (lf 129207314768011) (lf 13724918087123332661300) (lf 12214362166))) (node (node (lf 110512261177481) (lf 32439284424723) (lf 16443416787) (lf 3359035)) (node (lf 10403094675) (lf 1531963) (lf 995415378645057692) (lf 3342701)) (node (lf 32437539397651) (lf 56630687883271) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 88521290481808) (lf 15906513101) (lf 1693419988130267192) (lf 15369453626))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 118211661586583) (lf 3342661)) (node (lf 1237015) (lf 12550758555) (lf 193520355377184) (lf 3416479)) (node (lf 120409073885339) (lf 1646665) (lf 139104127639757) (lf 119857371365406)) (node (lf 1876141) (lf 113813078204559) (lf 3187075) (lf 13825253454))) (node (node (lf 5301723147) (lf 16443154581) (lf 51133398278219) (lf 3490135)) (node (lf 87421443301523) (lf 1135011022429913260) (lf 1941733) (lf 13825605710)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 1666395641519816786) (lf 14362632278)) (node (lf 11342766217) (lf 14027399313) (lf 3277079) (lf 15369715802))))) (node (node (node (node (node (lf 1138823) (lf 16913219674) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 63228026200147) (lf 3359007)) (node (lf 87420906365067) (lf 31339772698647) (lf 12765570287955625000986) (lf 3244381)) (node (lf 118208171548823) (lf 499769) (lf 57731273252903) (lf 15704653930)) (node (lf 18144022421519) (lf 99740291179273090748661770) (lf 134706483585203) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 133605092909203) (lf 3522863)) (node (lf 936836693155233932) (lf 3825639449) (lf 6241820701) (lf 3178857)) (node (lf 84122774184073) (lf 1876169) (lf 16712016103) (lf 126454038577176)) (node (lf 2214846489) (lf 1053962173398212746) (lf 139104664576181) (lf 15369420854))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 16443482325) (lf 3277117)) (node (lf 12013756563) (lf 1414163272303001626) (lf 778271) (lf 3178869)) (node (lf 50029859659787) (lf 127007486189767) (lf 130307900137643) (lf 128653330300956)) (node (lf 811043) (lf 8707854109071898132620) (lf 136905574121656) (lf 16912957498))) (node (node (lf 95117487743115) (lf 7852171315) (lf 14430052505) (lf 3342667)) (node (lf 47832447000599) (lf 4094124061) (lf 106994141370980030466244642) (lf 3473791)) (node (lf 120409073868939) (lf 1646791) (lf 9298226494919463764140) (lf 133051511095326)) (node (lf 6912663591) (lf 113813011087502) (lf 3293443) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 58827831861259) (lf 63227757748243) (lf 3490079)) (node (lf 113810124972175) (lf 1396146674501730326) (lf 121510733439131) (lf 3375457)) (node (lf 118208171532435) (lf 175925887434784) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 1099011914909499570) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 16913465464) (lf 13356032135) (lf 13356032135)) (lf 319503) (lf 1089990970819895442) (lf 3326259)) (node (lf 1812111379) (lf 136901614297269) (lf 121510733455517) (lf 3359083)) (node (lf 10805780617) (lf 1630279) (lf 136904835915945) (lf 16912678936)) (node (lf 270365) (lf 6241787981) (lf 139104664330421) (lf 136351656640566))) (node (node (lf 10403029131) (lf 133602810945683) (lf 47834326425623) (lf 3506497)) (node (lf 46732801187861) (lf 12685107371) (lf 6376054863) (lf 3252619)) (node (lf 87421711769747) (lf 127008023109831) (lf 1062978719843958954) (lf 10603487262)) (node (lf 1859747) (lf 44535523106831) (lf 139104597410012) (lf 15435874371))) (node (node (lf 112710479126669) (lf 12416622771) (lf 136353804878024) (lf 3539279)) (node (lf 30238650327047) (lf 139100906021045) (lf 1089999767986790562) (lf 10470162460)) (node (lf 1286173) (lf 14027399305) (lf 1933520) (lf 12215148598)) (node (lf 100616656707719) (lf 1513254010252525640) (lf 3482023) (lf 15369683030)))) (node (node (node (node (lf 1006706695) (lf 16644874360) (lf 1006706695) (lf 1006706695)) (lf 129204227498123) (lf 120410953392339) (lf 3260709)) (node (lf 927820697673220230) (lf 12282388631) (lf 990912328639266970) (lf 3539297)) (node (lf 118209782210711) (lf 811075) (lf 127558852821158) (lf 100065759117336)) (node (lf 10805829775) (lf 129207314800843) (lf 66528306159669) (lf 2064419))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 7852499029) (lf 3473719)) (node (lf 3422773267) (lf 136901614280857) (lf 139103053717661) (lf 3539307)) (node (lf 17044376608779) (lf 56630687948871) (lf 136904835670185) (lf 100066027552796)) (node (lf 88521357598865) (lf 15906480331) (lf 9298276040562678857908) (lf 117660227125306))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 3195205)) (node (lf 99516339658901) (lf 103916399583387) (lf 193520355475536) (lf 3539321)) (node (lf 120407060603027) (lf 963883583378350214) (lf 16980484331) (lf 10603749406)) (node (lf 1482915) (lf 12322848423588720590862) (lf 1139544861982818492) (lf 2064451))) (node (node (lf 1171471) (lf 16443187381) (lf 136353804779672) (lf 3293523)) (node (lf 84022336846697872777953286) (lf 139100905971869) (lf 958565) (lf 12214992950)) (node (lf 6936696433977169445004) (lf 1663051) (lf 64329148555347) (lf 13825064995)) (node (lf 819747502366670982) (lf 114912858284177) (lf 3178765) (lf 136353804124246)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 120410819158163) (lf 3211559)) (node (lf 114908697059465) (lf 3825655861) (lf 1810525) (lf 3359079)) (node (lf 7896026202252887867526) (lf 827477) (lf 1908841) (lf 117657945423896)) (node (lf 720663361889681550) (lf 1053962173398221003) (lf 139104933028083) (lf 113261912113206))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 14295916693) (lf 3391803)) (node (lf 14161191059) (lf 33539064487979) (lf 1135028616360984732) (lf 3285391)) (node (lf 50031738724379) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 1335331) (lf 14027432077) (lf 206716307144760) (lf 126456320278586))) (node (node (lf 13624500363) (lf 8929061901273685835922) (lf 118211594469526) (lf 3162439)) (node (lf 17044108140563) (lf 102816351084699) (lf 1859683) (lf 3359103)) (node (lf 120407194820755) (lf 5436416071) (lf 139104127639725) (lf 10604027934)) (node (lf 1876149) (lf 114363102478534) (lf 3195139) (lf 15369617486))) (node (node (lf 2080497671) (lf 9002857885867424759956) (lf 51133398278171) (lf 3539287)) (node (lf 100615582834835) (lf 1532087) (lf 2007269) (lf 14362476630)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 1666395641519816754) (lf 14630469667)) (node (lf 15637749927) (lf 941365585509941392) (lf 3293463) (lf 126458467762266))))) (node (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 3959775243) (lf 63227623530515) (lf 3408159)) (node (lf 113809185431691) (lf 30239992635415) (lf 12765570287955624935450) (lf 3277149)) (node (lf 100615582834823) (lf 4094107681) (lf 1612345848116297798) (lf 16241524850)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 134156727894226) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 16913350762) (lf 13355835527) (lf 13355835527)) (lf 1062952877763674252) (lf 133605361344659) (lf 3162419)) (node (lf 936836693155233928) (lf 8120639541) (lf 6241755165) (lf 3211625)) (node (lf 10268893321) (lf 1745101) (lf 15638257865) (lf 128653061865496)) (node (lf 270367) (lf 5436448843) (lf 134706483601589) (lf 126456051843126))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 14832803989) (lf 3350935)) (node (lf 14161240211) (lf 1414163272302936090) (lf 6376087639) (lf 3277173)) (node (lf 50031738740763) (lf 113812943986823) (lf 129758144512202) (lf 133051376877596)) (node (lf 1368227) (lf 1695823) (lf 139104664527069) (lf 13825065027))) (node (node (lf 112709673787531) (lf 7852204085) (lf 16711868569) (lf 3359055)) (node (lf 30238650327059) (lf 4094074909) (lf 133606435250403) (lf 3506559)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 15839592656) (lf 136350046027806)) (node (lf 6912532487) (lf 1712209) (lf 3326211) (lf 16913121358)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 10994736881380117200906) (lf 63228026183699) (lf 3522847)) (node (lf 113810124955787) (lf 1396146124410372118) (lf 121510733373595) (lf 3440993)) (node (lf 118209782145171) (lf 581699) (lf 128108608643271) (lf 86871619387416)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 133605831098546) (lf 16241680498))) (node (node (lf 7305658333200028598407) (lf 166029074677774) (lf 1744981) (lf 3359031)) (node (lf 1812127763) (lf 101717107875993) (lf 139103053766861) (lf 3391851)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 16712016073) (lf 86871887822876)) (node (lf 270361) (lf 7315529805) (lf 9298276040563618513076) (lf 16912924726))) (node (node (lf 11476770955) (lf 133603213631667) (lf 1540282755446358086) (lf 3522881)) (node (lf 86321931657363) (lf 12685107355) (lf 6376054815) (lf 3375481)) (node (lf 87421711769739) (lf 118211393151111) (lf 129207784521898) (lf 10940039198)) (node (lf 160535408967714) (lf 43435743043599) (lf 139104597409980) (lf 15704342595))) (node (node (lf 112711552868493) (lf 12685058227) (lf 117661972889752) (lf 3211601)) (node (lf 47830836371463) (lf 103916399599773) (lf 827491) (lf 10604380190)) (node (lf 85837127663781805736230924) (lf 1908937) (lf 1900752) (lf 12482723875)) (node (lf 127005875314855) (lf 14027448525) (lf 3514795) (lf 126458199326806)))) (node (node (node (node (lf 1543626759) (lf 2064485) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 133605092925651) (lf 3309861)) (node (lf 927828394254614662) (lf 12282290327) (lf 120960977617050) (lf 3162467)) (node (lf 118209782145159) (lf 630857) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 10671579287) (lf 120410416439435) (lf 66528305913909) (lf 2064547))) (node (node (lf 92919001391241) (lf 63225878454323) (lf 1745107) (lf 3506487)) (node (lf 5570256915) (lf 833265998702641304) (lf 139103053652125) (lf 3178861)) (node (lf 32437673631771) (lf 47834057990151) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 88521223381137) (lf 13758980237) (lf 2039929) (lf 119859250413626))) (node (node (lf 13624270987) (lf 8929061901273753084066) (lf 14430134471) (lf 3227973)) (node (lf 117108525703317) (lf 12550824107) (lf 193520355475488) (lf 3187075)) (node (lf 102814874558603) (lf 1035941177416278150) (lf 15906726093) (lf 113260301500446)) (node (lf 1417385) (lf 12322848423038629232654) (lf 3129438) (lf 117661569302606))) (node (node (lf 2080497675) (lf 12685058197) (lf 136353670561944) (lf 3342675)) (node (lf 84023517438318590189256710) (lf 139100905906333) (lf 1876195) (lf 12483428410)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 64329148424243) (lf 13825761358)) (node (lf 1035920284480454790) (lf 14027448465) (lf 3162391) (lf 16913186902)))) (node (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 133604958691475) (lf 3309867)) (node (lf 720655664502898824) (lf 3825655833) (lf 6241869909) (lf 3424615)) (node (lf 1253401) (lf 11953940565911115726914) (lf 66527500755017) (lf 119856968712216)) (node (lf 1318945) (lf 981897982156300426) (lf 136905641320661) (lf 117659958689846))) (node (node (lf 1138699) (lf 63225610002451) (lf 1810645) (lf 3473723)) (node (lf 10403111059) (lf 33539064487963) (lf 778331) (lf 3482023)) (node (lf 32437673615379) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 319523) (lf 15906611405) (lf 206716307046456) (lf 128655343566906))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 16711868629) (lf 3211591)) (node (lf 17044108140551) (lf 846779546229620890) (lf 63229100089443) (lf 3383707)) (node (lf 120407194820747) (lf 7047028807) (lf 16980484301) (lf 15369224222)) (node (lf 1026919682631073954) (lf 936862535504150670) (lf 3227907) (lf 126457662455886))) (node (node (lf 43432789794823) (lf 1499191) (lf 51133398212635) (lf 3391835)) (node (lf 118207768879251) (lf 1532063) (lf 1892455) (lf 14630912090)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 1666395641519685682) (lf 14631067738)) (node (lf 15637881001) (lf 1728595) (lf 3490073) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa417c4c307a1 0xd8c1f0483186d2 0x1b7c34e483387ca 0x181636f86048d3b) (w 0x24a41ac1470311 0xfc41f0483780aa 0x193e2f8864e9073 0x192c41dc6d30da1)) (q (w 0x20f627385128c97 0x1a3a41fc4650655 0x136a368c6d10da6 0x1a32420c1a7098a) (w 0x1b9c2eb48438c0a 0x211e30685ef108b 0x1b742eb4849831a 0x2136367884b8be6))) (q (q (w 0x1b72427c6df0d9d 0x1b762eb868d0dbe 0x1b7c31d485189b6 0x196434586168c77) (w 0x16f2429c31f039e 0x17b43504855909a 0x18ba42cc50d10af 0xe54249484f909e)) (q (w 0x20c61d8883090b7 0xfd4195485d87c6 0xe34195485f87e2 0x183e2f8860e90c3) (w 0x218e2eb85f10dd1 0x1fa2432c32d07c5 0x62a433c4bf0982 0x21741f24869828e)))) (q (q (q (w 0x12fc262875a90bb 0x21b634684da90d7 0x21be0e582530021 0x21c63f4834d0ff9) (w 0x91430886d70c4d 0xa841444627839e 0x9d613a85b490e7 0x21d62b783bb0ad1)) (q (w 0xd8c1ab83ef0655 0x21e6136825490ef 0x159a43dc63b0c91 0x10dc418487d8aaa) (w 0x22062ce858a90ff 0x4ba441c77b0021 0x1a4c3484885855e 0x19a2326c64d0d23))) (q (q (w 0x1a4c33548878d7e 0x17ae2f586328cd7 0x18f2319c5ef0c81 0x18cc34048898db6) (w 0x1dfe3bf80108c67 0x423cbc7970021 0x5340a787718ee2 0x22361a683dc9117)) (q (w 0x18e2371c6e30bad 0xe2424c486390c6 0x118441f488f895e 0x22462f68622907f) (w 0x13ec27e82f90b9d 0x42449c1db03ba 0x225619587838f06 0x201244bc4bf0ff5))))) (q (q (q (q (w 0x1b7c3174899897e 0x2276427828c9137 0xa3444fc89b0c91 0x228e2f786369143) (w 0x1732452c60d051a 0x19e2453c4fb09fa 0x22a630486798da6 0x17ac30448ab88a6)) (q (w 0x1834451828e915b 0x1db63b680109147 0x175c31186bf0dc9 0x18962f886248c47) (w 0x1e7c457c2a10fe9 0x22ce257832a9163 0x18a22f7c5ef0c19 0x178e30a82470bc6))) (q (q (w 0x18363f6877b03bd 0x173a3bdc653063d 0x186245ac4fb09fa 0xf922f4c1cf0bd2) (w 0x13043da461988b6 0x22e62ce8588916f 0x199a45dc4e70a91 0x19fa333c68d0dbe)) (q (w 0x221c30548bd8db6 0x230629287ee917f 0x124a461c55f0ad9 0xb943a548c5872e) (w 0x1ef41728742918f 0x1dde3bb80109193 0x232e26084c50eb1 0x1d94466c4df0ec5)))) (q (q (q (w 0x2346262875e919f 0x161a469c4c50e9d 0x7da46ac4f709fa 0x7f42b741f7838e) (w 0x1d8409b874291af 0x1a4c37348d98f7a 0x13e427e85c48dcf 0x23761b7856e91b7)) (q (w 0x88c2a548df86d2 0x1b7c35648e1843a 0x1b7e1a883e28d5b 0x27a361c6d30d85) (w 0x1bfa027c04f00aa 0x12fc3ec88e3811a 0xf9c1f148e58986 0x23a627d856491cf))) (q (q (w 0x21ee186887b0589 0x1844475c6d70bb1 0x82c476c1cf0006 0x23c628e85ba91df) (w 0x1b02479c5930b79 0x82411746c18db6 0x23de150882491eb 0xa47cc3750a75)) (q (w 0xd622ecc5db0bb2 0x18bc14545db86c6 0x17ce36782310be6 0xf82317c02b07c5) (w 0x18822edc3e50bb6 0xa8439546218db6 0x8243e148fb853e 0x23fe26187e291fb)))))) (q (q (q (q (q (w 0x1f92480c4c30f39 0x130c3ec49038986 0xfcc1954905897e 0x17c62f88642920f) (w 0x16f2321c29f0e39 0x79428649098546 0x73427b84ea9217 0x17b62f6863489d7)) (q (w 0x243602c805b0a9d 0x243e02a80570a9d 0xe54488c4c10fad 0x1522489c4c310ce) (w 0x16442be49158aaa 0x130c2628756922f 0x246e43583951233 0x21ea48ec5910b99))) (q (q (w 0xb842e8487b85ca 0x1732490c591123f 0x8f443d49238aaa 0x249e262870e924b) (w 0x1602494c4c50ea1 0x12ac459492b847a 0x2442496c4931167 0x108c24d49118986)) (q (w 0x234c008492f82c6 0x24c622085b091a7 0x227e186889f0515 0x24762bd85511239) (w 0x1d8a499c163092d 0x1afc3584935898a 0x174c13c85cc8d63 0xa242f686a0926f)))) (q (q (q (w 0x8f416245ed8a1a 0x24e6104853e8d43 0x18c449dc6db0d5d 0x130c3bb46318a82) (w 0x24fe21d842a927b 0x174a4a0c3f307c5 0x251617089438aa2 0xb0a4a3c1b50df9)) (q (w 0x149c2b349498be2 0x188631086ae9297 0x1eda357c5510a75 0x12fc3fe494d897e) (w 0x254622285d2929f 0x19c24a9c4c30fbd 0x14742df46718dae 0x11741b2835692ab))) (q (q (w 0x256621b832a92af 0x1a7a4adc4210935 0xd341f2469f8da6 0x257602983e08da7) (w 0x117244ec89d0b75 0xcaa4afc029005a 0xee41b48961887e 0x25961a183dc92c7)) (q (w 0xcaa4b3c3b3092d 0xd3c22e49698882 0x25b621f849692d7 0xd94195496f8656) (w 0x25ce21c832a92e3 0x14fa4bac91d0a75 0x1c4c00849778d62 0xc47586528e27))))) (q (q (q (q (w 0x8ec4764653863e 0x9e42da48eb8466 0x74400849798b92 0x25ee26e858883a3) (w 0x17324bec2e10ba5 0x4f439e497f8882 0x13dc27449818fd2 0x12bc1c7849889d3)) (q (w 0x261622285869307 0xf724c3c41b092e 0xd9422e4989872a 0x178e2f181ce9317) (w 0x126a4c6c84309ad 0x38c0c4496792ce 0x1b6c303498f899e 0x264e36e84d69323))) (q (q (w 0x120c4cac8bd0dc1 0xdf432949978bae 0xd8c28c499986ee 0x139c2c3499b86d6) (w 0x124c02d83a0933b 0x22b40c6499f892e 0x16142d849a18516 0xefc2b249a384e2)) (q (w 0x14742c885b88acb 0x269e292856e934b 0x194a33fc9910cfd 0x175a4c8c40b0802) (w 0x1afe35f86e58dca 0x16fc4d4c51d0add 0x4e424349ab8552 0xd3422e49ad86f6)))) (q (q (q (w 0x257602d895c935f 0x1992370c6e10bad 0xc1c285e70c8e 0x19961278588870b) (w 0xf424d8c8630515 0x19a24d9c4db0cce 0x622334c3d70d7e 0x22ac0c446bf908e)) (q (w 0x26d629485149157 0xfac26d49b783de 0x26ee24e89929373 0x1b9e2eb86e70cf5) (w 0x211c41a49bd88a6 0x1b6e36d86e0908f 0x26d232dc65b063d 0xf924dac1df03e2))) (q (q (w 0x1a4c33d49bf811e 0x26f607889bc8cf7 0x1ba24e0c21710dd 0x270e2eb82c90be2) (w 0x264a31cc6510c71 0x9c1ee49c5835e 0x8c1f249c787c2 0x124a4e4c96b069e)) (q (w 0x271c1ac49cb887e 0x3c40c449cd87ba 0x2746373844e939f 0x1a3e347867908a1) (w 0x274e29681ef0a29 0x27562d082490b11 0xc7a4ebc4370851 0xb41aa46578cae))))))) (q (q (q (q (q (q (w 0x276e28989d98a2a 0x18f24eec3510a35 0x1b6e163863d8db6 0x17324efc02507c5) (w 0x51c16449e18b3a 0x27961c589cc93c7 0x279e2d082490b15 0x11da4f4c2b308dd)) (q (w 0xc7a4f5c45d0216 0x9c42da46598cb2 0x16e24f6c5870b1e 0x148c28349ef8da2) (w 0x27ce1f7856c93e3 0x126a340c6930d01 0x3c414549f582ca 0x5f6038817c93ef))) (q (q (w 0x173231ec63d0589 0x1741cf49f98956 0x13624fdc5490a8e 0x265424246dd8dba) (w 0xcd41e849958bae 0x27fe292856693fb 0x96a274c1cd09d1 0x71c0fa425b8396)) (q (w 0x16c627e85b083eb 0x13b22d9c4fd0b65 0x72c12c44ed839a 0x8660e4821884b3) (w 0x16ba12ec1cb04b9 0x72c12b45af89fa 0x9560e5825484af 0x16d213ac4fd04e9)))) (q (q (q (w 0x72410d45b589fa 0x14de27c85368437 0x24c243cc1cb10f1 0x13f44d1493189fa) (w 0x25e622289789347 0x1662290c4f10a41 0xc3c1a0459989ea 0xe1e18883868683)) (q (w 0x83a1c1c3110705 0x13c4291420f8382 0x166e27a859a8a47 0x912123c1c3048d) (w 0x70c12142458386 0x154e27985528487 0x1042209c3130825 0x6fc0f544118626))) (q (q (w 0xcfe187833e83d7 0x138a19ec30f0679 0x71427044e3838a 0x13960e284e489c3) (w 0x189a41ac4cb1069 0xc441c246278386 0x2396472886a870b 0x2662477c1c111dd)) (q (w 0x130c4d949998622 0x264618989909367 0xa4dac0091369 0x179c00145e58bca) (w 0x17762ee80028bcf 0xa2efc5df0005 0x18440e740038bc2 0x184630981ce8bc3))))) (q (q (q (q (w 0x73a309c615039d 0x195418f41cf8c2e 0x175e37485d6863f 0x180a2ffc6930bfd) (w 0x194430046038d26 0x185636b86968c03 0x17da30bc6d70cb9 0x1b5c30d45f78dae)) (q (w 0x194636c86828c37 0x18422eec6d90bb9 0x1b6418f46118db2 0x177e36685de863f) (w 0xa32ac6cd0cad 0x1af430940038d7a 0x17f634585fc8c27 0x19d232bc68b0cc5))) (q (q (w 0x1a2c2f2465d8d16 0x196634586588bcb 0x179a316c6470c59 0x71c00845e78c8e) (w 0x7560ea8010838f 0x420e6c1cd0021 0x72400841bd837a 0x72e0e580108393)) (q (w 0x420e9c1d30021 0x1e0400846478ee6 0x19d63a780108cc7 0x42341c7870021) (w 0x1ccc008468b8f1e 0x1a5e3c980108d27 0x4235ec78b0021 0x240ef40118de6)))) (q (q (q (w 0x3600681de8013 0x138a007c00f03bd 0xc5427041df862a 0x138e18a84e489c3) (w 0x13820efc4ef03bd 0x13bc27144e189de 0x139627b84ec89c7 0x25e2276c43b1345)) (q (w 0x133c4e746cd89fa 0x1b6626789bc8daf 0x10a2374c4fb1369 0x1bce06481cb06a6) (w 0x15ba399c37b13f9 0x1d3e47481d70a6e 0x1dce00680090395 0x16223c0c2e50619))) (q (q (w 0x15b23c3c4290192 0x147c429478b877e 0x1e4e42586488f1f 0x12624bcc5e50c55) (w 0x4dc16249a38722 0xe244e649b585ca 0x273e31c828a937b 0x163a4c2c4391309)) (q (w 0x62a4fec5890876 0xe8a500c3d7117e 0xf8c1ee8a0380ae 0x3bc07485e6940b) (w 0x8c44bd4a07831a 0x28261da85d292f7 0x2662505c35308b9 0x1e4c1864999881e)))))) (q (q (q (q (q (w 0x283e17985d0941b 0x27ea508c0e508a1 0x1a9c2904a138aaa 0x4c424c4a158c22) (w 0x28662d485cc942f 0x36250dc2790b61 0x28760bf817b0176 0x265a50fc02708b9)) (q (w 0x286c2e9499786f6 0x154c29d4a1b8b9a 0x12d425b832a9443 0x28962f486ba9447) (w 0x286c4bfc43f12fd 0x28a60d7830c944f 0x28ae1a485270a25 0x28b61b383630acd))) (q (q (w 0xdae2b6836b0ad1 0x27b2517c36f0acd 0x5c1eb4a3189ce 0x151a19bc33708a6) (w 0x99c2cc4a3389ce 0x105c2c342678b7e 0x28de0f78518946b 0x16e251ac5a31469)) (q (w 0x16942c4426784ce 0x15542af899e9473 0xeb41d483d09477 0x114c0598412947b) (w 0x14842dc4a3f889e 0x195434284a89483 0x15ec05c84108d0b 0xe3c2a34a438afa)))) (q (q (q (w 0xedc0504a458aae 0x282e08b8a0a948f 0x159a524c5e90d55 0xa5c28c45c78b8e) (w 0xa5e1a485271316 0x80a525c39b0931 0xd9c28a4a4d806e 0xb3c2e94a4f8a36)) (q (w 0x1a3e34784d694a3 0x139c51983b313f5 0x29561b7887c94a7 0x33c0654a5786d2) (w 0x1264063842a94b3 0x29761b2883c94b7 0x297e1cf800b0851 0x113a530c5510ae1))) (q (q (w 0xffc2274a63866a 0x298628e8a6094cb 0x1262533c5270add 0xe8424c4a6986ea) (w 0x267c215800b018e 0x2154490830c94d7 0x29b6234832a9243 0xcaa537c29b0619)) (q (w 0x7d2538c4b1095a 0x157c2e64a73805a 0xffc1ba897494eb 0x144a4bac4970932) (w 0x159a539c51514e6 0x115253bc55707f2 0x151a53cc40d01d2 0x14bc1954a7b8aae))))) (q (q (q (q (w 0x118c22f832a94fb 0x14ae295851294ff 0x2a06289836513b5 0x124a536c46b14d9) (w 0x156c1954a5b94b6 0x2a160aa84969507 0x2a1e2d582ad0b89 0x2a262d582ed0ba1)) (q (w 0x2a2e4c1855b14a1 0x2a3637186c30af5 0x1574547c2f70ba5 0x101620289989523) (w 0x298a4ccc3e70add 0x1b9e3738a638812 0x2782549c4270b1d 0xda45334a959166))) (q (q (w 0x2a5e11185d094cf 0x2a661df83b50925 0x29fa54dc4af13c1 0xcaa54ec4211532) (w 0x127450b4a9f8772 0x29fc54e8a9a942f 0x2a76035809e9537 0x2782550c5610b9d)) (q (w 0x22cc551c32b0abe 0x1e1c2c34aa58836 0x2a9e05785e48f0f 0x144a554c5570655) (w 0xd944e64aab869a 0x10dc42d4aad87ba 0x2ac61c48a5a955f 0x862559c38b0655)))) (q (q (q (w 0x9cc17c4ab5843e 0x111421d885a956f 0x2ac61938ab090b7 0x28664598a190655) (w 0x2ae60c58135140d 0xcfa55dca710931 0xcfe228844f003e 0x153c02ac05507c1)) (q (w 0x25fc2364abd8732 0x2aba55fc55514ae 0xe2c53d4aaf887e 0x2b061ec849294f7) (w 0x632368c6d109ad 0x9843134ac381e2 0x2b1e1ba83e0958b 0x2582564c02503e9))) (q (q (w 0xe641f04acb8766 0x2b3e2cf8586959b 0x58c24d4ad1882e 0xe2c41c4ad3884e) (w 0x22341da85669073 0xf7256ac3ef0a4a 0x2b661f78ad78716 0x15ba483c3ef120d)) (q (w 0xcac1f98adb8a5e 0x25961f9896495bb 0x161a4f2c32113c9 0x25fc1954adf8836) (w 0x1712570c55514ae 0xf8a571c64f14de 0x280e1a6888d1406 0x2b96190832708d9)))))))) (q (q (q (q (q (q (q (w 0x11b241ac0f11069 0xd0c5024ae786de 0x1d3e1da874e95d3 0x15b2575c26f04a9) (w 0x16442c5474f8e9e 0x2bbe1d9897295db 0x125a426c84d0b7d 0x106c2e8858d05a6)) (q (w 0x26a42834af18b46 0x1252579c3e3065a 0xcaa57ac45d07b6 0x2bde1f783f3155e) (w 0x150257cc41d092d 0x7cc4ee4afb841a 0x2a162138a8493bb 0x7ce0f983510a31))) (q (q (w 0x26ba216c4370859 0x136a57ec0c7017e 0x16442bf49ef93de 0xc9c2af8a1a95ff) (w 0x14ae1a2852a9603 0xcaa581c3e710a1 0xac42e24b058776 0xd1c1f14b078a5a)) (q (w 0x2c2e20484509613 0x113a586c14d0339 0x18cc1634b0f8812 0xd9452b8a048c67) (w 0x18b432d4b118642 0x1732316c2650486 0xefc2b34b1392c6 0x17042e64b158656)))) (q (q (q (w 0x159a58bc55f0ace 0x11042d94b198b82 0x121258dc5c50b67 0x30c0e34b1d827a) (w 0x5343b64b1f8052 0x11741ed849a9643 0xaa43d64b238846 0x2c9e273854e964b)) (q (w 0x2ca61f283f10745 0x25ac1a7849107c9 0xd3c21b885c9657 0x53c5904b2d92d6) (w 0x2cbe1fb83e09643 0x1792598c0b50c4d 0x154a599c141028a 0xa9418643af875e))) (q (q (w 0xfe44614b3585c6 0x3c006876c966f 0x161a59cc0090f4a 0x139c59dc441086e) (w 0x2cfe13785d0967b 0xe125a0c50f0acd 0x31c2494b43808a 0xed41cf4b458932)) (q (w 0xc8c23a4b478a92 0x1e9459c447188e2 0x2ce60a9817888eb 0x34459c4b4985e6) (w 0x2ce61b7832a81a3 0x2d2e3b6886f1525 0x2d3612585a10b11 0x2d3e09c84cb0315))))) (q (q (q (q (w 0x24925a8c3450655 0x25fa5a9c1310356 0x1ac429d885d0aa2 0x8c14586350ed2) (w 0x234c1a7896b01b6 0x8f45a9872f02aa 0xa8c248839706ea 0x20fc4938a7f0ece)) (q (w 0x232c43589190712 0x24d426f84c511a2 0x7941464b539236 0x154429d86b50c72) (w 0x25ac06d8769144e 0x2d4c3a9893311a6 0xe5c1ba857309be 0x246c49a8491091e))) (q (q (w 0x249c53f87670546 0x21ac48c8389107e 0x24d626288d11196 0x25ac36a80db139d) (w 0x3142c888d31212 0x1d942c785870462 0x246c27f84e9126a 0x1d9c1518491072e)) (q (w 0xe2441f892714fe 0x2344465886b1232 0x17cc2c54935898a 0x139428e84410b7e) (w 0x8c28d851910ba 0xd3406d88d312be 0x24d43b089af15fa 0x20fc3b389270546)))) (q (q (q (w 0xe241cb849114fe 0x246446588d11236 0x2b022f9c4c510d6 0x272a493c45d12c6) (w 0x232c435832b082a 0x45c494493591a2 0x125c05f85f311a6 0x249c49a839712c6)) (q (w 0x234419584151232 0xfc41fa886b1196 0x21c1f043f59232 0xf7a2f9c3f51232) (w 0x1da2493c34f0116 0x108c1ee8343125a 0xfd448c886b11a2 0x17cc46949299196))) (q (q (w 0x246446589271252 0x22c1f145f387ea 0x29249ac34f1253 0x15b411180730372) (w 0x29fc220874f0ba2 0x246c1a6848f02aa 0xf8c1a1832b08c2 0x24d446988d10712)) (q (w 0x17cc1cb88cb07ea 0x125a039c91910d6 0xe244b7448f9166 0xf8c1a180730e9f) (w 0xfd449a88d30846 0x232c48c85f3072e 0x1d3a039c8d110d6 0x117446880bf11ba)))))) (q (q (q (q (q (w 0x234c211807307b6 0xe5c46583f5126a 0x1bbc48c886b0be6 0xf6e1f983dc80e7) (w 0xff2039c4c500e5 0xa7c44f43f58762 0x2a7a3a7c2e50be7 0x21ae24d84990872)) (q (w 0x163c2c3827104a9 0x21fe43f83e2913f 0xb9414f88a10619 0x232e21189569143) (w 0x163a468c4210b1d 0x234e210858704e2 0x108446982550b1d 0x57c0ae893c91a7))) (q (q (w 0x25ba48cc90500e6 0x4343bf491b92ce 0x7f40fa493d8226 0x21724b7c5130a36) (w 0x1cc4d7843711c6 0x219c482834d112e 0x8ec0f185e49397 0x2cd4145828d039e)) (q (w 0x150435a864f0c72 0xdd41cc87ff0412 0xf9426e81af053e 0x66c4b7871f007e) (w 0x36c0898105127a 0xbfc3d087b71396 0x2414039834d0602 0x1f2c3be87f910ce)))) (q (q (q (w 0x2a7e1fb86fe9397 0xf82471c8e307c6 0x2b0643b856d076a 0x1bfc29b8201014d) (w 0x29229bca9f0ade 0x2a7c37f83e1076e 0xd0c472853714fe 0x241444b807311c6)) (q (w 0x1c7a29bc9cb10ce 0x10dc4b548e3835e 0x14de25f853691cb 0x17ca4e5c4dd0a81) (w 0x24436f4b53847a 0x2d5e4c5891a96ab 0xb1c0e782070bc9 0x8ec11985f116b3))) (q (q (w 0x79428685ed0d46 0x153c55a85468bdb 0x2ad60cc80728d47 0x130c03980890df5) (w 0x240c233871a96b7 0x1ddc04286fa9207 0x1cc5ad8b570846 0x130c3eb87dd0a6e)) (q (w 0x1cc0cd8ab50982 0x1c740868712956b 0x2d761a6851a96b7 0x1a5a0cdc19b00e5) (w 0x2340084b5f88ce 0x2ad4039808f0122 0xe2443583dc96c3 0x2c8c37e4b638642))))) (q (q (q (q (w 0x130429b8b6102ba 0x66c0398ab5011a 0xa845af87128337 0x6b44924ab5853e) (w 0x734469868b156a 0x2ad63b687710d26 0xcb41a985ed12a5 0x1084469845d09ba)) (q (w 0x2404009892511fe 0xa8448145ed85ca 0x1cec0d685ed053e 0x1f1c3ba89010f66) (w 0x130c55a8b2b0fb6 0x54409882ff0602 0x66c29b819d02be 0xfbc4de45ed80e6))) (q (q (w 0x240e1a8834714da 0xf8c1f283b114d9 0x244445886431206 0x6740af88830fda) (w 0xc04260879f0a6e 0x18ec5ac490380e6 0xc34119823b0c92 0x6b4172890310f6)) (q (w 0x1e7c45b873d0026 0x1de43e487eb1106 0x4c40a8815f0bda 0x1cc0ce830105fe) (w 0x17b60cd84c10a6e 0x192428d86ad1395 0xb940f2830d0fde 0xbfc45b82091142)))) (q (q (q (w 0x1fc41ba81ab00e6 0x244429b83e5072a 0x190a43dc19b0982 0xb845a949038982) (w 0x10f420d81790fe6 0xfcc538832b092e 0xf8c5b188b7035e 0x21ec39e815105fe)) (q (w 0xa4015871d1206 0x66c29b80730202 0x13043f6891101b6 0xf841b1886a90f7) (w 0xe5c0af890387ca 0x44443d879e924b 0x24443f689251106 0x66c260853700e6))) (q (q (w 0x137c31841118bda 0xa7c104868b051a 0x73417f877111a6 0x1a0c35e876d03ca) (w 0xf9428d8375072a 0x18c649281c7039a 0x6bc4508a710d25 0xbfc0cb8771092e)) (q (w 0xd0c22d868303ca 0x2d6c06d8631069a 0x4543b684c1020a 0x126a318c113124a) (w 0x18661cb815f0c32 0x44c30c87830c61 0xdc405086fa8c33 0x258c028843f0656))))))) (q (q (q (q (q (q (w 0x1f7424d849712ce 0x130c08989190eee 0x44429b819b0c32 0x5ea318c5ed00e6) (w 0x1bec03187e70966 0x1d3c2f9873b05c2 0x21ee1a4832a8be7 0x8f447f84210c61)) (q (w 0xbfc3d981af0be6 0x1ddc48c89010e36 0x45408281130c32 0x1cc2f680db0222) (w 0x4460cd84c30a6e 0xf8c14681e11335 0xcac35a83450c72 0x137427484450a82))) (q (q (w 0x1fda2f6c58f0b16 0x8f43a7873d0966 0x1fc410485ed0fe6 0x6bc14f8375072a) (w 0x1c7424d849712ce 0x22dc48887ed0f3e 0x43407d80c10186 0xc040ce82ff01b6)) (q (w 0x1cc0cd811102ba 0x25ba061c4c10a6e 0x79c4764111869a 0x30c0c880728337) (w 0x173c1df84ba8a6f 0x64c06145ed8ba2 0x15fa30cc0730be7 0x8f414446318d82)))) (q (q (q (w 0x13e455588088e9f 0x12fc3d048a189ee 0x1b4c43f89ae9233 0x115c42e487f869a) (w 0xed42b64925886e 0x2cb4560832a92a7 0x24944c5845d10fe 0x12fc4004ab5912e)) (q (w 0x8c411e84dd0b1a 0x226c34e82890a1a 0x174444c458d83ca 0x1634324830d05c2) (w 0x118422f844111f6 0x11741968ab5087e 0x2464061819f124a 0x253c17f894d0602))) (q (q (w 0x163644b807310fe 0x1a7618a84ef11d9 0x163244bc3750a81 0x64e03980c30326) (w 0x16363c1892516ad 0x1e0e27c84fb0acd 0xf6622e8b5707b2 0x226627c84fb0ad1)) (q (w 0xf6424d4919965a 0xe5c44c890287b3 0xf64211858d124b 0x14dc0c986191232) (w 0xf6626187dc8327 0x14de46e878b0655 0xa242c6c2290585 0xc34324889b0c76))))) (q (q (q (q (w 0x1c6c39d829f05ca 0x67c37d81b50366 0xbfc26187b3047a 0x108447f83011202) (w 0x30c0c883d916ae 0x17cc0c9890500e6 0x9c28d419380e6 0xd2448d4027804a)) (q (w 0xda457443d988ba 0x237c19545f38642 0x1cc0ca81928c33 0x12cc24c41938186) (w 0x2c08e48ff82a2 0x244c481411d800a 0x24060c988671222 0x10aa482c9430a7d))) (q (q (w 0x23042b449138872 0xc3426f8551115e 0x1ac432485410a7e 0x67c161863f0c76) (w 0x2f40be48af847a 0x125c2e9893f0ac2 0x1cf40d984b30ba2 0x22bc17082e50fee)) (q (w 0x3640be48af8fe6 0x2a1421d85a50ac2 0x12cc2e884970ba6 0xb9439e81b10366) (w 0x251c321417d85c2 0x1e7c061819f061a 0x190e0c980730602 0x220c460c3471281)))) (q (q (q (w 0x163c4c384270656 0xb0c2a0823109ba 0x190c324863b0d5a 0x24043f88209115e) (w 0x240c1ba8389072e 0xc043cf81950fda 0x24440c882ff116e 0x1cc061819310ce)) (q (w 0x18ec0be87f68c77 0xe5c3f88209115e 0x240c48083750712 0xc0448887ed0f3e) (w 0x64417f88b7032a 0x64c43380730186 0xcac20d848e80e7 0x1ce26080728187))) (q (q (w 0x2aa20bec5250a29 0xd9c1ac419191be 0x6561b283588327 0x159a31dc59d0cc9) (w 0x29fc3c346438a5e 0x153c2e884fb0916 0x162416b82cb0a92 0x1712245c59d0b0e)) (q (w 0x95443c81dd1672 0x161c064848b0ccb 0x952245c59d0b12 0xecc137854d05a2) (w 0x15362ad85cd0b9e 0x3242a68b3b0915 0x122e2ce85890b0e 0x13ec195883111b9)))))) (q (q (q (q (q (w 0x199416b85490a9e 0x2cec2c485870192 0x15241da854e8a9b 0x151c1c982188ccb) (w 0xb5c12a81d90aae 0x161c064854d0cca 0x20c37742d78b12 0xcd41ea454d8df6)) (q (w 0x188e311822e90cf 0x1142441c0831091 0x4dc39d48af81e2 0x152245bc7b30eae) (w 0x25242eb49018ab2 0x34004868a9223 0x243b8491b9022 0x251e00787bb001a))) (q (q (w 0x1d7c004800d0ce9 0x9d24a4c75f001e 0x23a213ac58913fa 0x15a42b7894d8776) (w 0x1b4636885bc929f 0x146a55aca4f06a9 0x139c28a4ac189ce 0x25464a885b095d3)) (q (w 0x123454bca970b99 0x15742a4448d89da 0x16be4a885ae9647 0x1cda4a8c4a30e95) (w 0x15542b44b2b8946 0x2d4e21289569673 0x20824a8c9511009 0x13c42ca87950f1e)))) (q (q (q (w 0x2d7e2ce85ce96b3 0x1e9a5b0c3350f39 0xddc4c84b6389be 0x13e44ed437786fa) (w 0x87c4a44b65864a 0xee445984ba96cf 0x12625b4c4451446 0x2db61cd8b6b82b2)) (q (w 0x19d25b7c33513e1 0x235a5b8c0870116 0x14cc28a851306c6 0x173c5b485d296e7) (w 0x2dd6292856896d3 0x1b725bbc56106d5 0xfec3774b7980e6 0x2df6039885096f7))) (q (q (w 0x128c4c94b7f87ce 0x59a5c1c1ad1703 0x14744f7416780b6 0x17342c887670ad2) (w 0x2e0c3ad8a190956 0xfe4039832b035a 0x2da417b872f0dde 0x15843af83e716f6)) (q (w 0x2866361858093df 0x15ba5bdc0731389 0x1d7c4b18b838a62 0x1e4e0398792970b) (w 0x214a5c3c1ad1325 0xeb442b85070666 0x6a442886e51326 0x2cec17a88cf0e5e))))) (q (q (q (q (w 0x1d64387842f0ba2 0x157c53f8a6d0656 0x1d543a6875f0b9a 0x1cc12f851d0eba) (w 0x170449184e90a5e 0x1cba5c4c5250ec2 0x2e2424e8a23170e 0x14c4297894900e6)) (q (w 0x12745bd4b878ebe 0x16ac2e282b50e1e 0xad45c28948856b 0x2b8c34a42b5970e) (w 0x174417081af09b6 0xcac38780730b52 0x1d7c2b4855f14da 0x2e1c2b7836907ce))) (q (q (w 0xdec24342b5856a 0x2e161fd832a95c7 0x17425c3c15b092d 0x29fc4eb4b8985ea) (w 0x150c1da85890192 0x2e36104853c9717 0x1a8a52ec36f14b9 0x2e3e0f782550016)) (q (w 0xcaa5c8c07313a1 0x139c3af8b3d14f6 0x2e3c28a4b93868a 0x87c4e089490a52) (w 0x2e3e2738a330a9e 0x27b25cac05d0431 0x294c1cf85d3064e 0x29cc1b3835507b2)))) (q (q (q (w 0x3045ca81d7043a 0x1c0648251018a 0x15145c984e70ebe 0xec42b64b9780ba) (w 0x2e4c02e8545073e 0x161c2d187689733 0x2e641c7832b0836 0x1d7c5cb86750696)) (q (w 0xcaa5cbc05d09ce 0x139c3af838f130e 0x1bcc2e989ec930f 0x261c529839f064e) (w 0xb4443782dd0696 0x2e4c273875f172e 0x10a2168c05d0a8a 0x19d216ec355000e))) (q (q (w 0xb72379c353084a 0x19d24c3c32b071e 0xc841a589fb084e 0x163c4fe86f3130e) (w 0x1d7c2a2805d05a2 0x19d2168cb9309ce 0x151652f84270736 0xd2c2a2855513d9)) (q (w 0x2e4c3af83230692 0x139c16886650a92 0x3041ec835494a7 0x1ba21ecc007018a) (w 0x169c1ec86751202 0x2e4c1cd841b0b0e 0x294c19589fd0a92 0x139c3af82d10cca))))))))) (q (q (q (q (q (q (q (q (w 0xd5451a876887b3 0xcac1ec839f000a 0x1d7c168866514a6 0x2e3a168cb9309ce) (w 0x27f420b85870b4e 0x115c4f643d989ce 0xd541ec832b0ab6 0x28cc5c9875f000a)) (q (w 0x27b2529c4e705a2 0xd4c37983d91506 0xb4451984e70ebe 0xb742ad89ec87b3) (w 0xf6459e84e70656 0x28cc5c9875f14a6 0x169c37442dd85a2 0xcaa374c41b0b0e))) (q (q (w 0x1d7c1aa86e9148a 0x153c519821f1726 0x1ba616e84e705a2 0x1ba44ad805907b1) (w 0x139c168854f05ba 0x14b45b342d186ca 0x261c4ed86651466 0x1d7c37983650656)) (q (w 0x16842cf8b9309ce 0x270410c42dd85a2 0x25242968515005a 0x19d21ecc2d109ce) (w 0x1454539802d04a2 0x19941ec81d70b82 0x16842cf875f0656 0xd94273858f05a2)))) (q (q (q (w 0x2cf44c342dd85ba 0xf6627385870d46 0xd2c1ec824f05ad 0x162437980c90cea) (w 0x139c3af82dd0b0e 0x161a127c2d11726 0x153c1cd875f1716 0xb4412782150a92)) (q (w 0x167c4b842dd89ce 0x252410a866505ba 0x93c3af824913a6 0x25c216ec4e705a2) (w 0x168412a89c10cca 0x14273875f0b3e 0xb74168824f0016 0xb4427382dd05ae))) (q (q (w 0xcac1a4854485a3 0x2e4c3af854f0cca 0x27f42c7824f000a 0x28ca16ec4e705a2) (w 0x27f416e805d0322 0x139c3af824f05a2 0x155c293832a849f 0x252412489fd05a3)) (q (w 0x17410a8a3312de 0x146c0fe875f000a 0xb76127883d09ce 0x8621a5cb4d0431) (w 0xb421ecc5890496 0x87c4a483d90b4e 0x139c28d81fd0ebe 0x151616e824f107a))))) (q (q (q (q (w 0x178a374c2fd0431 0xa3414486f38162 0xa842dd86d50c72 0x86415d875d0e9a) (w 0x78441e851d0ae6 0x1d443b3859104be 0x7641a583d90dd2 0x139c127851b05ba)) (q (w 0x1da44f7856c85bb 0x7f42a282dd1292 0x93c41e84e70a36 0xd2e365859885bb) (w 0x20f43af8b3d05a1 0x139c16e8549049e 0xb4602d816a849f 0x175216ec39507c1))) (q (q (w 0x1b921ecca2305ee 0x209a2a2c4df10b2 0x42c3ac46d586f6 0x216612787648dd3) (w 0x253c2e284410321 0x261e298894e8323 0xc96192832908dd 0x270617e83010ea5)) (q (w 0x152a529c1a70ddd 0x1e7252fc3b10776 0x16b41954b678106 0x17441dd89689717) (w 0x2e3e1b4896316d2 0x2e4e07d81010ed9 0x2e5e190832708dd 0x2dc22b2c4fb0ac9)))) (q (q (q (w 0x40c5c94b71811a 0x27e62d189f88207 0x1dca068c2eb01a1 0xfcc3214773801e) (w 0x22be26788ae9727 0x26b2585c4c71615 0x132439949ad8992 0x21a626588688e67)) (q (w 0x29e2531c4c914c5 0xda45884a79899e 0x2b0e2678ac29623 0x1a725ccc4c51089) (w 0x23544f6469d838a 0x1b9e26486e693db 0x261a1ecc1db07b1 0x133419b498783ae))) (q (q (w 0x26f619089bc866f 0x66a255c4ab15e1 0x13c43c7419b837e 0x2bc62c98b588f1f) (w 0x2842503c4cf140d 0x131c58744c18982 0x265e2648996898f 0x251a508c4af1515)) (q (w 0x16d42c449478f76 0x8c50f45b593fa 0x2a2e24e8496943f 0x276641e84e713b1) (w 0x240a587c4df0a11 0x1a4426b4b59872a 0x2e7627d89fa9737 0x1f9c5cfc3351041)))))) (q (q (q (q (q (w 0x30c45989a29743 0x15245ca85469347 0x2e5619989908a93 0x174213cc2790b89) (w 0x3c34b4ba385f2 0x205640a8009001a 0x176a55acab50a35 0x15025d2c0050732)) (q (w 0xdcc01e4ba786f6 0x1ba6374870e86e7 0x2a825d4c4090af5 0x7325d5c5610b5e) (w 0x13dc004800d001e 0x2ebe00781c6975b 0x161a322c6130c89 0x4cc2f34bb18842))) (q (q (w 0x37c2f34bb3826a 0x2ed60ad849881bf 0x5ba4fac39b13e9 0x16bc2e7406180c2) (w 0x11741b2896082df 0x2a2e1ff8a8a8b5f 0x1d8a5dbc3350ead 0xa2a127c765049e)) (q (w 0xac45d64bb9847a 0x44c5ad4bbb855a 0x3c3894bbd8896 0x1c8c0048723001a) (w 0x3400486bc977f 0x7225e0c80d001e 0x1dda5e1c00f0012 0x1f74007800d0012)))) (q (q (q (w 0x1f7c0f2879c978b 0x2f2609b873e978f 0x29ca5e5c18b10d2 0x16742e24bcd8a4a) (w 0x2f4626f87fc979f 0x1c725e4c1471791 0x1ea25e9c0f101c2 0x264a5eac7990412)) (q (w 0x1340384bd780e6 0x1cba038c17f02f2 0x1ed25ecc13d028e 0x2f6e38b875301c6) (w 0x2f4c38a80e30f3d 0x794070872497a7 0x3c004868297bb 0x246a5efc809001a))) (q (q (w 0x79440f491b801e 0xfdc2b74be18f5a 0x2f962108b5697c7 0x125c4ad836f1595) (w 0x13445004be78842 0xcd404183d69403 0x2fae078828c97d3 0x21cc284859112f5)) (q (w 0x20ec2f5869f0b76 0x2fb61258a3892f7 0x15aa591c2131645 0x8ec147456b87ee) (w 0x17425f8c0af17df 0x1fdc3f4873d0966 0x2fd6005825497e7 0x292319c633090d))))) (q (q (q (q (w 0xaa45144bf7844a 0x24ce213893297f3 0x14f236fc08b0dbd 0xe545a24bfb8d62) (w 0x2ffe0138ab497fb 0xf82600c395138d 0x1762601c087072e 0x14942e24c058286)) (q (w 0x13140d38a0c980f 0x30261c5854a898b 0xe3c2a54c0b8aae 0xa0c35f4c0d8aae) (w 0x27f42144c0f8c7a 0x3b42ec4c118b1e 0xbd417b860c9827 0x305e2948b38982b))) (q (q (w 0x15842e9836b1445 0x23c62c888f09833 0x22ca33fc67f1359 0x10cc2cd4c1b86d6) (w 0x30762c889228b37 0x1d3a60fc14b1385 0x1742431c7f310c6 0x8f431e4c218b3a)) (q (w 0x309625186dc9847 0x176403e80ed0319 0x17842f7813f0286 0x69c2628b99181e) (w 0x309e1f389fe981f 0x303e607829d0989 0x8bc286820909c5 0x17dc07b8017003e)))) (q (q (q (w 0x8cc11d85e10c2a 0x794144828d0e9e 0x14341af85229853 0x2fc431e4c2b8a12) (w 0x2fc62eb86390476 0x30b62ab83f913fd 0x30be1178187051d 0x1784602c13f1809)) (q (w 0x304e0738c129863 0x1382488c2091221 0x30a2619c5e10c2a 0x189431c869f17f2) (w 0x30d62eb86e30c9e 0x5441b589830185 0xc340d6873d0aaa 0x303c61a49838fda))) (q (q (w 0x1fac3e487f51162 0x30d63cf80730ef2 0x244261bca291851 0x122c45c87f10462) (w 0x147428484dd0917 0x1a7c0f2859d0b8a 0x2ce261cc79f0dc6 0x7c2858c3b8a3a)) (q (w 0x1fc410381cf0bca 0x8f448882c3051e 0xa6c14e8c390fe6 0x189431c869f186e) (w 0x1b8c5f888890c9e 0x1f243708c0f0bae 0x79403987790fd6 0x1fdc3da8c350f3e))))))) (q (q (q (q (q (q (w 0x1fc42aa88ba981f 0x5c11782050412 0x8cc0e785fd01ee 0x18e45fc8873051a) (w 0x13145f8864f0c4a 0x1ed43bc87eb0bae 0x218c03987f70f3e 0x218e039879f0f6a)) (q (w 0x77c4c185410fe1 0x52c02486150fd2 0xb1c11988eb0bc2 0x193c3ac82290586) (w 0x175c26288891276 0x1fac3e485730dc2 0x1cc3fb87b50ef2 0x163245dc79f03c6))) (q (q (w 0x1fcc11e86e11112 0x1e7c3da88631176 0x1fd445887ef00e6 0x15445ba4863981e) (w 0x260e104853d1177 0x122c26e84e70fe2 0x1cc3f786e11276 0x241a245c7b50fee)) (q (w 0x166c2c04bf18b52 0x1b2c270859b8afa 0x2fe62f085e90c2a 0x8a41444c35853a) (w 0x1b0431c82c3186a 0x244437085d71112 0x1fac24587f3047a 0x1cc3cf87b50ef2)))) (q (q (q (w 0x122e60788630b6e 0x24244e284350b31 0x17a403b86cb1852 0xaf4117801711d6) (w 0x1a7c439828d0e9e 0x1b8c31286391076 0x166617181e50bae 0x3dc3eb83f71355)) (q (w 0x1bf42fb807700f6 0x8bc00b85e111d6 0x21cc146823b057a 0xb8c3bc87eb0f92) (w 0x162447885148bef 0xeac2a9486389ce 0x27162a0853d11e3 0x8c415e88630fe2))) (q (q (w 0x1de43f585e90d76 0x255428a486385c6 0x255645887f509ce 0x15044e18049154d) (w 0x26c44aa87f10412 0x178430a81df10c6 0x17dc0f081e3039e 0x24ec31286391076)) (q (w 0x15cc37085d70dc6 0x22c42cc87ef05c6 0x1e7c039848b0fea 0x1f243f587790f6a) (w 0x17941038c1e8bef 0x16042c980b30822 0x197437086c10afa 0x2df41d7853e8cbb))))) (q (q (q (q (w 0x3dc2f281af0092 0x8244e18c05015e 0x185435d865d09c2 0x73c2f085e90bfa) (w 0x24ec31c874f03c6 0x8f437085d71362 0x1f242cc85f70fe6 0x1cc3cf87790fd6)) (q (w 0x1fd43da848b05c6 0x155427445999162 0x308425a84b30f0e 0x17de27f859d16be) (w 0x1fcc2fec3050e9d 0x7942eb86390bee 0xb9439e82e100e6 0x6bc5cd86b28bef))) (q (q (w 0x29b43f8871d171a 0x12cc3c384dd09ce 0x154424e84b5096e 0x1fb42ce8b5f1842) (w 0x250a32ec7ef00e6 0x1243f4853f0966 0x2bfc5f946b38296 0x1acc2f28149016e)) (q (w 0x166c27082091386 0x17842f486150d96 0x18e42fe81e3039e 0x1b842eb893b0d82) (w 0x17dc32e87f3047a 0x1cc3bc87eb0f92 0xb9439e82e305c2 0x1ed424585990b6e)))) (q (q (q (w 0x15f2245c7f70f3e 0x1a640e784e10b2a 0x1f403b85e48b33 0x1a6606482548bef) (w 0x15b2359c5a30ba1 0x297419548638aaa 0x25565e987589287 0x245a29bc43f0a6d)) (q (w 0x155448a85cf09ba 0xb2410282090fe2 0x18ca48bc8890d82 0x139c55a463386f6) (w 0x243c02c8902954f 0xc043ac490f8a9e 0xab4158860c95ff 0x2b7e2cf8ade9737))) (q (q (w 0x15b42b7856314f9 0x29f61fc8b848ac7 0x82416145638ac6 0xb0c05a8ac4970b) (w 0x1ac0524ac5858e 0x303e0d38afe97e7 0x1fd438e8b031355 0x307e039884b0d9e)) (q (w 0x94446f8aa50851 0x16742c485871676 0xdbc51144298fda 0x28e2614cbcf1842) (w 0xfec4a54c378492 0x30f655f87f69873 0x15ba61fcac50619 0xc142df851d1606)))))) (q (q (q (q (q (w 0x122c13f87eb187e 0x212c36786490412 0x15cc3da85d70be2 0x289651285529607) (w 0x1f5c21783310ca9 0xfe419586b90a0e 0x1bf42a9851d07ee 0xeac2b4856d06d6)) (q (w 0x137c5c685410aa2 0x1fac3e48b030fe6 0x1fbc10487f50fda 0x1b8c34f86e11276) (w 0xcc63f887b500e6 0x1fd65c688f10a81 0x4ec31348f19276 0x1fd209dc2c3058e))) (q (q (w 0x1aec09d863f0d62 0xbd42f484dd0e7a 0x1de43f5825f186e 0x1ed4104848b04fe) (w 0x193c537413b8ae6 0x2e3401986b50406 0x15444cd835509ba 0x15bc5f185150a32)) (q (w 0x18fe29481ef0ad2 0x1ad629383fb0add 0x173c2e8855f12e5 0x9242d2813b0b16) (w 0x1ed43f6863f0c1a 0xcaa09dc6b50916 0x174c2e8855f0b46 0xb84172873d1446)))) (q (q (q (w 0x127431942498fda 0x27e42e687e91302 0xbdc3eb832b0b46 0x15b45b483f707f2) (w 0x1fb4124813b0ac2 0x4ee35a87b50412 0x1ed439e813715fd 0x3540bc42498916)) (q (w 0x92460a8a23036e 0x18fc163860d0262 0x1ed4104848b0fda 0x16b413e46338d6a) (w 0x1b448b832b0462 0x3540bc817f0262 0x288c24587b50556 0xb1a13ec1b70fda))) (q (q (w 0x1ed41708c150492 0x288c0db817a8faf 0x18cc098824900d6 0x1ed410487ed058e) (w 0x11242d842498d6a 0x158403583d902fe 0x288c0db827d0c1a 0x1f5c12482e50e7a)) (q (w 0x1b8460f85f1136e 0x4ec3f984e50bae 0x122c3f686fd0d6a 0x1ed43f8820900e6) (w 0x4ee3fb8c3d0662 0x218c37e83f915c1 0x2a845cd42498fda 0x9f63f6859d1852))))) (q (q (q (q (w 0x154a198c4290915 0x15042f483ab0d76 0x244449d8237171a 0xcc43f984df0dc2) (w 0x1ed410487790fd6 0x137c47886e08663 0x17a413e86bb0fe6 0xb8417282e30e7a)) (q (w 0x1fc427482090662 0x1de43f587ef0492 0x2ce2124c48b0f6a 0x183213ec2490a4a) (w 0x2dd437e85610c7e 0x122c2928a870f6a 0x2fc41ec43318fe2 0x15844ff8a2d13b6))) (q (q (w 0x13944e985130c1a 0xb84172873d0cba 0x1494543827d0662 0x1ed43f6824909fe) (w 0x1fdc09d848b00e6 0x1b8449d85408277 0x303c09d424989be 0x1aac615413b8916)) (q (w 0x15b2198c5e904fb 0x20c43443d99552 0x11262fb81ce8853 0x15a2319c37b1271) (w 0xa8439a41918322 0x91e4bc82468c7f 0x11d232ec52917c5 0xc4c22a47798a62)))) (q (q (q (w 0x2d412347b5861e 0x191417442478386 0x242a322c26305d3 0xa742f047d7866a) (w 0x23c61118b748feb 0x171421f836f08dd 0x24e61fb8b82922f 0x1c524b9cb670ea1)) (q (w 0x1c3a4bcc8fb164a 0x26062258bd301ca 0x2f0a4cdc0830319 0x16743c34a2d801a) (w 0x29be2ad8c088f0f 0x2a0e5418ab30a8d 0x11421c2c3a90709 0x264c35f867b08fa))) (q (q (w 0x204448d4aa9908a 0x1c2415086f49237 0x283257fc30d1567 0x176435b4b038542) (w 0x19fe33f8b4e964b 0x2ce625384a50cb5 0x2c0e3a88b030ecd 0x121c24180b70bb1)) (q (w 0x2d3e040807b0796 0x2d9e27a84f10b71 0x1906320822b058d 0x2e6e3f480f10f41) (w 0x22f41d3c3a7090d 0x1b7625086e10dba 0x11b25e1c06b02f5 0x5aa604c0d711be)))))))) (q (q (q (q (q (q (q (w 0x2fca607c005000e 0x51c3cc4c1587ee 0x2f0e17b8bc2983f 0x30a625680d702ed) (w 0x5e261ec0d5025d 0x1dda620c0d505ea 0x2092621c15902aa 0x3a435f48fd91fa)) (q (w 0x3e62fc80f8988b 0x15762ae82f716bd 0x1f42fb8b331889 0x31162998be28bf3) (w 0x186e2f0861b03d5 0x282623c25f039d 0x6b43764c4980c6 0x121c20284848ddb))) (q (q (w 0x312e15085be880b 0x1792626c3350a19 0x258c0bb4c4f8086 0x18fe31f874898a3) (w 0x314e3ce82a10fc9 0x315623a82a11029 0x315e17b82f5128d 0x1cea62cc3eb10a1)) (q (w 0x10242c04c5b835a 0x1d40524c5d847a 0x5240a585e498bf 0xfa41f5899098c3) (w 0x3196201865298c7 0x2e562288b9508a5 0x196c633c51f04cd 0x17e42f3849f0d92)))) (q (q (q (w 0x2e540c280e91326 0x212c367807d00ee 0xe9a0c2c6e30cf2 0x12844c984d50306) (w 0x1b8434688bd030a 0x8244f141839096 0xe9e25189ac830b 0xe060a283810911)) (q (w 0xe9e3df83a70e6d 0x206a2fcc1e5161d 0x62a364c7e114c6 0x1dcc60849ad826e) (w 0x1f14434876893c7 0x1ecc0418752972b 0x69c0d7870e98d3 0x1c5c214870e98d7))) (q (q (w 0x2aa2636c71b0e3e 0x2eb44f14aa981c6 0xe5435149e3801e 0x31c63b988b898df) (w 0x2f3c59d853508dd 0x31ce2aa85488a6b 0x17a63acb3b13d9 0x2e544024c778766)) (q (w 0x1f140a38804972b 0x31ee193847698f3 0x31f608781170399 0x31fe3e28209104d) (w 0x189411780470315 0x1dc42285d70bde 0x320e10b854e9903 0x2ebe0068009175d))))) (q (q (q (q (w 0x20c63481470fb1 0x11da642c18d0312 0x217223bc45d06ca 0x2cac3db4c87869a) (w 0x322619689ea9657 0x22342b683b51409 0x4e43db4c8b869a 0xb40fb4c8d8e6e)) (q (w 0x32462fb862a991f 0x153a4bac4df12e9 0x23545f24c938392 0xf264ac42102be) (w 0xf604f80a506da 0x2ef2100c20106e5 0x13e45f3436d820a 0x13e613f898086e7))) (q (q (w 0x219a4c0c2f318ad 0x132c1c04867899a 0x132e2668be88703 0x2eaa261c4c31371) (w 0x13cc51244cd83b2 0x23ae0e188ea9373 0x220a2b1c1db0ac5 0x132433444d189a2)) (q (w 0x220e0ed8c188cd3 0x642267c4cf1571 0x13245a741919132 0x12fe25f8b80944b) (w 0x14da55cc4c915c5 0xbdc44145379132 0x101626484049107 0x1f220d1c1a3097d)))) (q (q (q (w 0x132618787d1098e 0x28b2571c42d143d 0x2c045c5421f843e 0x2d3e0ee88b30ba2) (w 0x16e25c0c13d0e89 0x2edc3b045018a02 0x2ede2bc85409757 0x2ad23dac7b50f91)) (q (w 0x24006800f038e 0x2ef62108492956b 0x1f143a589ad0ed1 0x187400081ea935b) (w 0x60e186110c4e 0x427784f31719 0x614163822f04c6 0x24ec44880018412))) (q (q (w 0x51c303860b1112 0x2f9e10489c289e7 0x43c2c5844108ed 0x7da5f4c42504a2) (w 0x6bc38b41fb83f6 0x315e14d82989833 0x1ff264bc0871749 0x32663b087430346)) (q (w 0x326e1a1888f0655 0x1ef43b088470ff9 0xffc24e868e993b 0x2b32347c49b0932) (w 0x6dc0974acd810e 0xbd40074c9f819e 0xe45118bc302f2 0x28a650c0cf006e)))))) (q (q (q (q (q (w 0x114409d4ca383f6 0x36c35f86e8994b 0x329e20b858a8dd3 0x1cba654c1b702e9) (w 0x1d5a655c1ad034e 0x12cc24b4cad834e 0x32c60d38760995f 0x54c659c1a70ce9)) (q (w 0x1e3c4264cb59956 0x212c32482a9166a 0x32e601c80a0996f 0x313e0e78017189d) (w 0x2a4a65dc4b30e91 0xb8c1224a9384a2 0x70c0e28580997b 0xccc32d85e7197f))) (q (q (w 0x2c2c26380ef01d2 0x154429f4cc18812 0x15602e80549987 0x128441587d515e1) (w 0x2bc64c9884d10aa 0x2e841ba89bf0ed1 0x131c1248cc1065a 0x31fc41588271042)) (q (w 0x132437186c3007e 0x128424f88450cf6 0x33160c18868937f 0x33043ab4cc78eca) (w 0x10a43b04cc194c6 0x33043de8cc98fbe 0x332e263832d140a 0x20743e0878d198d)))) (q (q (q (w 0x26fc1808b011996 0x127424f84a107ce 0x264c42884c916ce 0x19ec2f7803f0276) (w 0x1b8c361883b108a 0x26e45c649bf85fa 0x1e5441082a709be 0x1f144158af1104e)) (q (w 0x264c25086e11276 0x1c5c0a3870e998f 0x45408589ab0dd2 0xf9c22586e31076) (w 0x20fc3874ccb90a2 0x20fc38b4ccd914e 0x225c1f04ccf914e 0x1c9c63684df0412))) (q (q (w 0x333c4348075107e 0x229c18089ab199a 0x20ec42285ef1602 0x1274370893b0dc6) (w 0x331c42883e71326 0x36c08a8c9c912f 0x26ac41f872498db 0x1ca2404c8091602)) (q (w 0x1e345808cb7107e 0x225c3e088110fa2 0x12841f38cc71012 0x264c428849d093e) (w 0xbf44df86e31076 0x225e5488c729013 0x32624dfc82b0e8e 0x131c6608ba1112e))))) (q (q (q (q (w 0x2d9c1808abd137e 0x128c25083e70992 0x20ec361849d093e 0x1b8c4c988510cf6) (w 0x4ec275803f108a 0x26fe2168956912f 0x21441f38abd1996 0x202444b84eb0016)) (q (w 0x32dc387480985fa 0x225e3a9874d0eaa 0x225c42389ab0e2d 0x20ec06d810b18da) (w 0x264c250849f0dc6 0x1dba44bc85107ce 0x2a460e081c31386 0x2a444c8833707d9))) (q (q (w 0x11f423d831f0cde 0x1ed4229845106ba 0x60c5ca43378276 0x33143b147b58ed2) (w 0x1dea4c8c7890f9e 0x3a42ec86c518ce 0x1ec43b789c101de 0x6143b446c596ce)) (q (w 0x11fc4824abd904e 0x82448889c305c2 0x2af44c88905893a 0x17c442285ef0d8a) (w 0x2d9c370893b0bae 0x128424f86e31076 0x1d824c8c3011326 0x26443de881b030a)))) (q (q (q (w 0xcdc1808c110462 0x21445b3849f0942 0x19ec41d85f11326 0x211437185d70cd6) (w 0x15cc01f800b0276 0x8c44824c6789d2 0x31b6461832a920b 0x1f144d5871708ca)) (q (w 0x328c14c4c998f76 0x8c4031807504ea 0x2af43a5870b172a 0x17c442285ef09d2) (w 0xf9c4c984a30bae 0x23746364abd90a2 0x326455e88a7193b 0x214444b849d07ce))) (q (q (w 0x2af6371883b1326 0x2af2662c5f318d9 0x319c27483011676 0x218a404c2fd1012) (w 0x319e42887c507ce 0x1e5440b83010f69 0x10a43f34ccb8faa 0x17bc3858769159a)) (q (w 0xc0442883e7108a 0xbf44048c6798ce 0x248c4d2887c999b 0x214441d849d07ce) (w 0x33344d2c6e31326 0xd7431648099012 0x10242638581151a 0x1b8c36188450cf6))))))) (q (q (q (q (q (q (w 0x1c5c2308c988c5b 0xf9c31689ab0276 0x135c26d849f0942 0x212c367868d04fe) (w 0x137c05587b10f72 0x1dc43e087bd0f7e 0x33041c087568c5b 0x1b262048a630d92)) (q (w 0x1b243b284290fc5 0x131c43487648d93 0x28142ed832d00ea 0x1c3c2308c6c9933) (w 0x1b246644cc18ebe 0x132609d84c91932 0x1d44d588691981 0x3272364c5f307c2))) (q (q (w 0x1b244df89570832 0x2c041d184c9112e 0x12841f38301114e 0x136c5b3849d093e) (w 0x1b3c3468cc709ae 0x1a0433d85ef1096 0x18b437186c3108a 0x1b12264c2fd1012)) (q (w 0x4ec4e084510702 0x9442c783ff084a 0x13a43de87710f7e 0x10a43bb43818ae6) (w 0x332c410462d8cea 0x1af44828c108ceb 0x32040c18a068d8b 0xcd428287570eea)))) (q (q (q (w 0x290418788450bde 0xc7c32d8a050d4e 0xd6c2dc830f065a 0x31b42c8844f0642) (w 0x163c4fe858907fe 0x19d445386c504a2 0x15cc274813b0602 0x2d9c370893b0bde)) (q (w 0xe0426d83e7093a 0x1a3426b849f0942 0x1b3c422867b0d02 0xbf440484c91096) (w 0x1e5c21289ec8307 0x262c212862c8d8b 0x1b144538c6d0be6 0x60c1808b3b112e))) (q (q (w 0x127c25083e70702 0x202426b84db093a 0x1b3c34684c909d2 0x1a0433d85ef1096) (w 0x214a0c1c2fd108a 0x131c578835d054e 0x20ac40b87950faa 0x214433d849f0942)) (q (w 0x13321c0c8451326 0x17ce6398915043a 0x6dc0bb83b7107d 0x1cb406786a30e16) (w 0x20643ca87d5196e 0x25443cb88210f8a 0x264c24e849f0942 0x17cc1c0813b09d6))))) (q (q (q (q (w 0x60c17e880909d6 0x21142f786748703 0x16d2316c573134a 0x7240ea81cb122a) (w 0x18b409d4675839a 0x18b61c0818305fa 0x20fc362c55713e5 0x1b265f4895711aa)) (q (w 0x19d43168425021e 0x60e40481830702 0xe06502895307b9 0x18b619383ef18d9) (w 0x2144404c3e70ad9 0x24ec104853d0aa2 0x17cc3ff84df0dc2 0x1ff427587b7100a))) (q (q (w 0xbf40c188199002 0x16441828854912f 0x2cc2482c2e10ba2 0x283448882c7054e) (w 0x26943ff8209120a 0x264c2f8849d100a 0x15cc3db87f90bae 0x192449049bf84fe)) (q (w 0x26fc44b49219096 0x31ca0c1c2fd0306 0x306a44bc915043a 0x92441349c18b96) (w 0xdd4410882b18fe 0xbf44c9849d0932 0x2e8422749f38306 0x125c24c83ff072a)))) (q (q (q (w 0x21144c9867b093a 0xe6c3cb4a078276 0x26ec24b84990846 0x60c17e89f3140e) (w 0x1ca44ba872693e7 0x42c6524a078e4a 0x235c0fb4be981b6 0x9c61388b3e9837)) (q (w 0x306c14c80c904b6 0xa6c1548a0717d2 0xf9c24b892107fe 0x60c4c98851093a) (w 0x1b8c36188450cf6 0x13ac2f986e11276 0x4ea064c2fd13e6 0xe5c3cb49f3973e))) (q (q (w 0x211433d844f1742 0x109c21082fd0276 0x32424b849907fe 0x15ba503c9bb0306) (w 0x17342b0800d0a66 0xa6c60d829909da 0x36c45389a31242 0x211433d813b08a2)) (q (w 0x125c1ff82fd0842 0x24824d1c4e9186e 0x268c0e381cb18ae 0x11444d283e701b6) (w 0x4ec422867b10a2 0x125c1ff84270842 0x60c0648a0705fa 0x241c1ee40c99376)))))) (q (q (q (q (q (w 0xbf466388048307 0x58c0b287969347 0x231c63f86da934b 0x4c40ac8a078f8a) (w 0x1e5c0aa8a06967f 0x268c4d28131167e 0x243406449a38192 0xa624d2c9a309d6)) (q (w 0x2bc45cfc29b1836 0x2fc062885107ce 0x206406489a50f2e 0x17dc4d649a585fa) (w 0x9840e787d50ed2 0x2d9c463863d061a 0x1f1432486cf0bde 0x554548884b108a))) (q (q (w 0x4c43cb80ab02ba 0xbf44d284eb121a 0x20624d1c0c91346 0x13ac2f982fd0992) (w 0x1b6a264c2fd1346 0x1af43b88209120a 0xbe432c8c469033 0x1744187835d0ac2)) (q (w 0x24fc217844f0b9a 0x5642498a5b07fe 0x2a4409d881900b6 0x211433d849d0262) (w 0x2d9c4c98851075a 0x1324064884b0d9e 0x2482482c2fd1346 0xf9c05f80c5173e)))) (q (q (q (w 0x24144c98851093a 0x315a482c9a30192 0x71c49089ab0dd2 0x4c44ae83010396) (w 0x269642586cf0896 0x267c20a88dd0655 0x23764538b01134a 0xa642208ab70ba1)) (q (w 0x20fc60d856108ee 0x2fc0638155144e 0x2c0445388dd018a 0x264c428849d07ce) (w 0x132448282fd0192 0x268c17e85f31346 0x53c3da44c989d6 0x1e5c4a888210faa))) (q (q (w 0x1ef45f3881a8f6b 0xfc11883371322 0x15cc3da88191822 0x4c436e8a9109d2) (w 0x221c2eb860f0cf2 0x127c24e88510dca 0x20ec5b389bf1326 0x163a19bc13b0dc6)) (q (w 0xcdc46ec0c5018e 0xbf426480c909d2 0x5fc0948298866f 0x8c40db8ca30142) (w 0x1c2c39686e905c2 0x53c65b82c71386 0x1f5463f849d093e 0x13402987c51042))))) (q (q (q (q (w 0x264c50385f107ce 0x175c42886dd0f2e 0x5aa094c1311522 0x4a451a8301157a) (w 0x32417e844b137e 0x237427483370992 0x4a627484c90192 0x2e8a19bcb3f0f2d)) (q (w 0xa6c14c84ed091a 0xffc22880db1242 0x206402d81590926 0x19e41f3849d1836) (w 0x4c437188511326 0x4ec19b84e9186e 0x324264812905fa 0x16c4dd8492866f))) (q (q (w 0xcdc21088d10396 0x1324274812911ba 0x183c3da41298192 0x1e5440b85d71326) (w 0x1642a58555137e 0xbf409d867500b6 0x132409485730192 0x21541f38b9e866f)) (q (w 0x162c2c880bf10a2 0xcdc246c0c5018e 0x26fa19bc4c90192 0x1642a5855518ce) (w 0x4a417e867500b6 0x1b22276c0c90992 0xcdc27680bf018e 0xcde26481290192)))) (q (q (q (w 0x1f9c24989f314c9 0x1b8c4c98679093a 0x162a276cba50276 0x12f42d78445052a) (w 0x155c27684210926 0x24342a584f70aaa 0x16c029805902b2 0x4a406482fd0cea)) (q (w 0x32424683370992 0x6bc37540c98992 0x1d8c55c87568253 0xcde0d38768852b) (w 0x1d5c222c3f70ad9 0x8242a8854106f6 0x233c3b18753171a 0x69c370893b0eb6))) (w 0x32c417e83370be6 0x13ac064830114a6 0x91b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448049600101040142),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(19,127008760782983),(30,50780788066544879878111366),(39,770203506942501000),(42,114363102224523),(48,5760867891106229390697611940495370),(56,544755279439118145865691332752),(57,95),(97,76473524235186243397812378),(100,74961887142613322434330656),(104,8117409665079062012051),(111,1012654900665982928595003260938),(124,118477903405421912725274630),(129,716156463526002742),(136,8523413693780991590534),(142,963870386017198219),(148,10201727009),(157,14362820694),(179,7490215850328657715346),(183,9335169527061367193780),(190,136904701657254),(193,1026937277166207174),(194,11585037213481465954335),(200,1135044010865787052),(201,1049465171377447046),(202,126458200121478),(205,31133529501157608485175306),(209,6107160605),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,222108060123170),(232,92918531571846),(233,95117554827398),(234,99515601338502),(239,194621209362531),(245,1324114369164140550),(249,1044962121035997319),(250,100066833784966),(251,126455112851590),(253,126455045496966),(256,128103306305670),(263,1342130966965346314),(268,102266125508746),(269,128655344099466),(271,1067478468093370536),(289,11289668611578937106450),(290,11289920813158069854226),(291,282270278373146871828672757766),(292,4243233078744483184682),(295,1040418382992457758),(298,837769598330101906),(299,1089973376620331187),(300,1089971177462849682),(301,1089973376486105234),(302,1089973376620322962),(307,13873626949019069382740),(312,139102986346675),(314,9298276039463032791218),(316,1121523863249158325),(318,15054155518791203438630),(330,856725236946700783730016108570),(331,1040449725517078711),(346,1139547606466412574),(360,8043694749126906568850),(363,9187577560622870315190),(366,1058466322915647630),(372,3689623566208507068444),(399,14499591248083033849922),(402,15369683096),(408,886401339703400408729478545442),(411,16912728097),(414,12027664488512367419398),(415,846849518089057877544720253000),(416,12027736550504451858438),(421,1837532977048485940),(437,1933513),(438,968361341193633816),(441,1094502817254269082),(443,2028466291749516073564784185065478),(448,1053962173532463302),(449,12175256455500821782538),(450,262471398731836522570574807046),(451,12175328519691929477130),(467,856725236208822013031818412063),(471,24428519505),(492,1058471270986416328),(493,113813011112134),(506,941365585442832528),(514,57491443542417847953778846112267059206),(520,12470404365078758055954),(521,12470512453668838203410),(532,10551947481162623221791),(534,133055538421906),(546,15839387793),(548,30225580694789333429927951),(568,16644751512),(570,819754099772031030),(571,9150553451042148909206),(581,117660227911766),(582,614091407984119460654503370846),(583,9335079442422691332250),(597,9335147000265996673211),(607,6107168797),(608,1540278906819895321),(609,193519348686880),(610,4026990623),(611,1540294300586926150),(613,12322888959833657655327),(614,1139547061408465069),(615,8296213655892576140887563882962958),(616,43432857034774),(624,194620672491619),(625,194621209395299),(626,16242262243),(628,15705358563),(629,16242229475),(633,5821333838919515698717910599196686),(636,711652309847171095),(640,13872496542763082080327),(656,197919140266056),(657,197920146923592),(661,1121523315976560841),(666,626472924476808980763803721880),(667,1810640),(674,4243233078744483151910),(676,1062978719843827884),(678,113260302041103),(681,24428519500),(686,9335174031210683146397),(689,136903426154641),(690,1135037413930541228),(693,129757943029905),(710,1414163272303001639),(716,8195009592078595304595242908794914),(717,112443752355270242096021554),(727,8412710711340798935190),(728,1117027414004367540),(729,138554908754100),(730,9298276039463032750258),(739,1139545411470205136),(747,3539038),(748,14351864145614343323654),(749,8486466158039661658246),(750,14499438098204019736582),(751,14647012050793696149510),(752,213311967100962),(753,34458075469069042502090770),(754,14942159955973048975366),(755,15089733908562725388294),(756,224856839192610),(757,3449143),(758,9335151499467107565724),(759,3514655),(760,3547451),(761,9335169527061300396218),(763,14942159955973921456143),(764,13208386729564038815799),(766,11437499273196134129702),(767,3514649),(768,3547417),(769,3514653),(770,3383583),(774,963869287847886934),(775,3547423),(776,216060746170402),(777,220458792681506),(778,3187043),(779,3187015),(780,15302557900),(781,30831297992210755663183878),(784,2973999),(785,51679865389070),(786,3547439),(787,4206308038458818846738),(790,1139536063943516360),(791,936862532081139847),(792,1878064824006098994),(793,13355929156955451023419),(796,3547447),(797,9335174031210079281335),(798,423371354281492506),(799,1116992773615460380),(800,1927573629823041551),(801,136905037054153),(802,3689623566208439959580),(803,80273610948675),(805,3088705),(806,2892097),(807,3547457),(808,3219805),(809,2028448957264014187361744988487686),(810,14647165200672710262850),(811,3318091),(812,14942313105852063088706),(813,15052993570294320398402),(814,127007485927569),(817,80273610948709),(818,129207784546474),(819,2892111),(820,409871001766641678),(821,3514703),(824,3187027),(826,9150679564471803920518),(828,3449175),(829,3514711),(831,264946977058585738679398146062),(832,3514715),(833,1035908187906162790),(834,247616118703174372530829410332),(837,1089951383434608754),(839,66196141802112751474311190),(840,3514721),(841,702641815480746012),(843,1116972981198831736),(844,950361788171845811),(846,445884951620042758),(847,3449191),(848,11585073225236054728730),(849,1058470170803519626),(854,3383659),(855,1630433364417462346),(856,3481963),(857,1139544311153205436),(858,15503794321),(862,1053922586415644778),(863,423355959239458838),(864,3416435),(865,3449203),(866,15772278989),(870,136355885326525),(872,4464634535077707448352),(873,1040449725315760270),(874,1135035755065368651),(875,10551929453568162258970),(876,47833453879327),(877,423371354281426970),(878,423388397919535130),(879,1040445877024596103),(880,3407966),(881,3440734),(882,3473502),(883,517970588104056911),(886,10470162465),(889,34458075469069042502090775),(905,684627416971264024),(921,100949254004974105169363023),(935,11437499272096421175334),(950,819735405792378934),(952,837749804301860922),(953,1026919683100868776),(955,927821796849270862),(956,9187527987488173162550),(957,14315123807345938333762),(959,981864992377716826),(960,1441184320109936669),(961,1876176),(963,76473745663672971553325268),(965,14832763085),(967,299613227610234533880162320418),(969,321),(971,138548264124550),(1003,13208332681419566997559),(1018,1747451634826797090),(1028,1933393),(1034,1116991675178483832),(1047,1504246261309063238),(1048,125358554357963),(1049,113813011112078),(1050,86441553801713007995387935),(1051,770202407363797126),(1052,1058459725644046478),(1053,3449209),(1054,1094503917638443206),(1055,125358755643545),(1056,23622975519),(1057,2892063),(1058,3506270),(1059,3468397745861227175958),(1060,423355959239426062),(1061,3383390),(1062,66527433572408),(1063,3088695),(1065,30226244885683271100694562),(1066,66528238878776),(1067,3481959),(1068,1058472916629209118),(1069,1103511116020621519),(1070,1026937277166174350),(1071,1026937277300465809),(1072,8412670174545636294795),(1073,16980467920),(1074,114363101986887),(1075,12322888959833724805134),(1076,10551947470165694996494),(1077,8412701700842472407194),(1078,226505704210464),(1079,1094477525801844870),(1080,8043712770668483002454),(1081,1396182408629731366),(1082,1900749),(1083,8486529211183694143622),(1084,837771247731761298),(1085,8523422700980582056135),(1086,139103993397456),(1087,8523422700980246069390),(1088,1139547611231568050),(1089,16979959965),(1090,55314591967526261657600136),(1091,3481935),(1092,3416379),(1093,6862904954082770862138),(1094,1040449725382910154),(1095,1139531116141191322),(1096,3481903),(1097,139103590367388),(1098,7822338331537795268742),(1099,1139539913509150906),(1100,229),(1101,3383607),(1102,36574286156372784414244886),(1103,8966135548799832473746),(1104,125908511481958),(1105,1292563332980850710),(1106,1292563883072208918),(1107,16980418780),(1108,2810143),(1109,28412966809682179250143254),(1110,2547999),(1111,1540278906819895327),(1112,1117010367546572857),(1113,1139536064883155144),(1114,16980418748),(1115,7600896314770914394139),(1116,1139547611231699122),(1117,16711999597),(1118,3416411),(1119,2744607),(1120,113812943519879),(1121,16980246733),(1122,990912328639307915),(1123,138548934582331),(1124,1035930179346415677),(1125,69521315270132641979064454),(1126,8633787858466026315806),(1128,1094498968963571890),(1129,73450582456316567458594962),(1130,16309330130),(1131,13960028327),(1132,8486340030308973068315),(1133,16711983288),(1134,133605830647955),(1135,201),(1136,129206173802669),(1137,119856968712225),(1138,968391031765778567),(1139,113812742193233),(1140,1135037413930401964),(1141,30225580726326077035724806),(1142,30225580694789332557447174),(1143,32342455320772237928316934),(1144,136904701354157),(1145,1693419988063002680),(1146,1360145915297710094),(1147,1117021357562339383),(1148,1630414672786972770),(1149,136349642858551),(1150,1117021362931564587),(1151,1139531115805270173),(1152,129207784284330),(1153,8412701699742960402574),(1155,125358554357967),(1156,1693419988129865753),(1157,1612345298024710199),(1158,129207784136843),(1159,71032804635591001771688075),(1160,481936841202163762),(1161,1089992620221554834),(1162,139103993348266),(1163,9187577548526832779416),(1164,968387729405624455),(1165,1089970077414260850),(1166,111834973357709642949214290),(1167,139104597278781),(1168,9335043359741816799264),(1169,139104597401820),(1170,986402128183541899),(1171,7933036814230610911367),(1172,936862535235281031),(1173,13651108582383788974135),(1174,9335079442422691348680),(1175,986406529451647123),(1176,136355885498548),(1177,1094495670428459155),(1178,968388282986668167),(1179,139104060407989),(1180,136903090577553),(1181,3416427),(1182,8043748777478558138458),(1183,1103514963975757970),(1184,113812943978638),(1185,8966176092744169717964),(1186,139102985756733),(1187,837768498281513018),(1188,810742502202261534),(1189,129757875929289),(1190,1135037413930442924),(1191,138554170474668),(1192,138553096110173),(1193,13960323275),(1194,7896026205551489368087),(1195,8486470663288824971398),(1196,125358487208136),(1197,1094495120404332698),(1198,114363102093451),(1199,118211594215559),(1200,125359158296776),(1201,15302631633),(1202,118211393175753),(1203,120410617782426),(1204,134705476894920),(1205,968389382498336903),(1206,120410819149978),(1207,1040455772025569414),(1208,125358554316999),(1209,927841589400092687),(1210,7505387898412236316570225952514151),(1211,1914089222441615402),(1212,136351656902713),(1213,1042418959786412277014991396902),(1214,139104060407869),(1215,16980476117),(1216,1139514620849135674),(1217,13356564232673705082939),(1218,133605831188693),(1219,138555177124009),(1220,1058466322915647686),(1221,118211594494102),(1222,157786227572768),(1223,10551929440923711389721),(1225,6308986912),(1226,423388948615282714),(1227,481935743771099215),(1228,1900625),(1229,10551960991959693385750),(1230,1099011915513651410),(1231,8634067138824709456076),(1232,232749654376493142173167042574),(1235,16711999696),(1236,1704041),(1237,206722145656857),(1239,1040449725517127830),(1240,423369154989801494),(1241,360331405865566240),(1242,1414162721943052317),(1243,127008761110697),(1244,59928484413474),(1246,8486488679886492393677),(1248,1139536064883155133),(1249,423370803921633306),(1250,1639509283148939306),(1251,114363102478471),(1252,968389382498762887),(1253,1630427866859126826),(1254,8486466158589753508040),(1255,1950089428668399638),(1256,51682885648454),(1257,1121523315976364201),(1258,1121529913046130869),(1259,119861130453138),(1260,73450914556265487358607560),(1261,8560329705974331457736),(1262,1040455772629557383),(1263,936862535235461255),(1264,1139547611231781084),(1265,73450656238788712510881960),(1266,8671005660219488985293),(1267,1121529911972389045),(1268,9187442435589269823671),(1269,74961333870937287085834423),(1270,9298276039463033012434),(1271,1139525616300965918),(1272,891425031574011810672575840326),(1274,1058466323049701515),(1275,11437373169657520209951),(1276,1139544312226996437),(1277,8707921672962785788108),(1278,133605831123122),(1279,136905037242576),(1280,23879015370781403396653070),(1281,70730683825120790760251596),(1282,8634058125577939419334),(1284,1139531665762771132),(1285,1040449725516931207),(1286,51681073496096),(1287,1139544860908806301),(1288,1139539913039519931),(1289,9335110971468910543052),(1290,3874275677621411282978),(1291,120410079993883),(1292,1896078671618916402),(1293,9335169527061367455956),(1294,544757697290793403921059741836),(1295,118211594018951),(1296,13430860047556111073354),(1297,1139536064882999453),(1298,7890714018136336801458602056630287),(1299,1139547061408858332),(1300,175925887434777),(1301,127008761372873),(1302,1026919682631098536),(1303,15839396041),(1304,623996742166823858302160109778),(1305,1094504467595583690),(1306,1139544311555875029),(1307,1044962120432017577),(1308,1139544311555596466),(1309,9335119975369697542350),(1310,12322848430735546228806),(1311,846853145309238580850876645446),(1312,13873572905823675138120),(1313,916177787583101432530488442964),(1314,129207784661197),(1315,62871706699349633019265160),(1316,198468560125986),(1317,1058466873409224843),(1318,8560118005452541993105),(1319,127008761258150),(1320,1139540462862295195),(1321,10604380193),(1322,139103993200841),(1323,16980467913),(1324,63475173277808086433841299),(1325,8929215044004330766538),(1326,133606435250377),(1327,129206643695786),(1328,13959536745),(1329,12618090917005437362255),(1331,1892553),(1332,120960977158219),(1333,599233709292125307270466224332),(1334,136904500150425),(1335,1139539912234213546),(1336,1026942225773822109),(1337,1044962122311057576),(1338,139104597278925),(1339,129208187199633),(1340,12618090908207934595091),(1341,129207784562893),(1342,125358554357905),(1343,136904500240588),(1344,1044962122311319758),(1345,76473229087284912872612040),(1346,1094495670428213395),(1347,1139547610493149365),(1348,1139547609687875765),(1349,120406858768467),(1350,522480785271013458),(1351,1139540462862180509),(1353,1094498968963309715),(1354,76473745663678469782593736),(1355,139104597278893),(1356,130306826453197),(1357,9335174031210213761239),(1358,6383294111765278867592),(1359,119860794875994),(1360,139104597016749),(1361,76473745663674071199154376),(1362,76473745663674071132037320),(1363,73450914551752541345202310),(1364,3468397761254389964825),(1365,1044962122311327951),(1366,1035945575999725770),(1367,129207314849999),(1368,8929215044004330725581),(1369,136351656837177),(1370,571997215260455925765106925736),(1373,8412701696994047139994),(1375,139104865837270),(1376,1094503917571063974),(1377,10551929453568162258958),(1378,777460802746696892727100358698),(1379,114363101986891),(1380,100066833784975),(1381,125359158288584),(1382,1058460275534078091),(1383,1121529913046376658),(1384,1121529913046393045),(1385,1094495119531794579),(1386,1121523315238363341),(1387,1058460275534569670),(1388,129206509478086),(1389,16711811273),(1390,1121521665769595084),(1391,1121529913046425813),(1392,139103993364684),(1393,8929206034601488801927),(1394,16644751565),(1395,136355079962836),(1396,1094503917638443174),(1397,851282596369686674),(1398,133604757094517),(1399,1026942225236975816),(1401,13208805619307515797602),(1402,544759813907237043329574289551),(1403,1058471271456186575),(1404,990912328840200339),(1405,13355924648406880313355),(1406,1040449725315375251),(1407,11807033199946923212832),(1408,1139547061408727245),(1409,74960116142570261306408990),(1410,1067478470241165512),(1411,1121530463137489065),(1412,936862535436583047),(1413,1540294300586926102),(1414,5903674262249538740366),(1415,13208386729564038815782),(1416,139102852341961),(1417,1139544861982884049),(1418,8560316192426536075464),(1419,1139547609688047821),(1420,136905641263312),(1421,9298280542513306992820),(1422,104575551798932480008347677),(1423,116009685147786),(1424,6715331001493094449206),(1425,1139539913509134509),(1426,13466420430076284846086),(1427,1094503917571096746),(1428,579421832554398342737652990090),(1429,981886983817895994),(1430,8412683685340961161351),(1431,113813010653326),(1432,4206308038458818846747),(1433,122407096840658888262115334),(1434,1441184319908610073),(1435,16980222097),(1436,15052993575241854238749),(1437,16309305557),(1438,133606435250389),(1440,1062976520887861447),(1441,262466865186225991416331493382),(1442,120960977551507),(1443,71032730812578762820239498),(1444,76472675500278829288685715),(1445,601707171482019217629267410998),(1446,1121529913046163637),(1447,76473708765677375007981749),(1448,8523422699330979070151),(1449,73450730012249808406995078),(1450,1040445877024710791),(1451,8412701704141543784598),(1452,8670996655768945770638),(1453,48060409819999336426815512),(1454,1040455773166624934),(1455,1139547611231781052),(1456,7600878270131204579382),(1457,8486321992267675230262),(1458,1040457423172321486),(1459,25233924197),(1460,9335115476167445512380),(1461,990912328102027403),(1462,1058466873409249419),(1463,7302553858654304753029742290657352),(1464,932325396946477086),(1465,127008761258153),(1466,16712040679),(1467,16980189357),(1468,6174670880),(1469,753689),(1470,655392),(1471,1712160),(1472,8633778846318163615771),(1473,16711811241),(1474,1414189110893436978),(1475,990912328639144093),(1476,1139544860908757149),(1477,9335156008563756302517),(1478,1630362445917470779),(1479,139103523446972),(1480,5839142982),(1481,136905037045961),(1482,86447494243346119557120014),(1483,14362976408),(1484,3506207),(1485,8043744286519219970071),(1486,8671001163217602461900),(1491,13355924648408021327914),(1492,13651113095330339184727),(1493,8486430102296889712670),(1494,124806650757288),(1495,1026919682631073959),(1496,1099011914909573335),(1497,123615100178952994481725446),(1498,990912328102273181),(1499,109412029908191688335450154),(1500,11437499272096421175318),(1501,1121521114201645228),(1502,1094495670428688586),(1503,810742502202212376),(1504,1053941280395296874),(1505,76472675437228434505547921),(1506,927840490828922958),(1507,1035941176207327271),(1508,981870484633411611),(1509,708167594684214036332414230542),(1510,1121523315976356008),(1511,1139547611231748280),(1512,8486484121854260568154),(1513,963870386016215063),(1514,1053944579600334891),(1515,753696),(1516,711654509138894875),(1517,7896044219949998620695),(1518,8486186851288941322263),(1519,1035926881885814886),(1520,1117019163639873575),(1521,15570952337),(1522,8966144560948835467414),(1525,11437373169657520111647),(1526,1139544311555645621),(1527,11437247068317056942099),(1528,9335174032309725307087),(1529,7674624745370176069774),(1530,837769598330101899),(1531,8744693534779314937998),(1532,7504788693721075031212815026634786),(1533,1914089222441812010),(1534,1058466873409659027),(1535,8523413693231168536719),(1536,1058466322915647623),(1537,986402681496150155),(1538,117570471193471488694116358),(1539,136905574113464),(1540,1117010365869400213),(1541,129206509478058),(1542,129207314784426),(1543,981886983952621703),(1544,8966135553199758000274),(1545,117570471175457090184601610),(1546,7637731257222756966542),(1547,139103993389225),(1548,102264782405665),(1550,139103993299061),(1551,6863008500583537827867),(1552,1139547611231649980),(1553,4243174508307478405146),(1554,423388398120861725),(1555,136905037242449),(1556,66196547657538609962229900),(1557,13283268087715086483494),(1558,1121525515335344273),(1559,767614100285683726121861111835),(1560,247607957310049702933336121350),(1561,3911169165770642325538),(1562,61479228978963046655695383447306911778),(1563,1139544311555612853),(1564,129757875871889),(1565,16980467817),(1566,55617266144289887205113992),(1567,6491148533971281232555847310458912),(1568,76472675473257231524511897),(1569,8080601732130087682126),(1570,113812943741073),(1572,62870046285209169762017416),(1573,206716307046455),(1574,13208332681419566997542),(1575,247607957051754753504219119631),(1576,68916483177718935928864908),(1577,1117005969499996217),(1578,9150404814659709632569),(1580,51682348703776),(1581,113260167282721),(1582,111829881506892948957519927),(1583,936836693155217423),(1584,122407096840672632358789126),(1585,2028466291749516082574179912728582),(1586,156546505898354161178027518096747805097990),(1588,927843788423381007),(1589,10604445729),(1590,1139536064279085256),(1591,8670987648569691291786),(1592,626472924476817994559859818664),(1594,1135043461848514770),(1595,66800715464475091397607563),(1596,1135026965347295259),(1597,136353200799896),(1598,1022435325195247754),(1599,138554170097707),(1601,1058470170803527819),(1602,5801308950768048777618012655312918),(1603,8523422700980582080654),(1604,74961333870937287085711431),(1605,8634116677871190278351),(1606,8043618171433854951451),(1607,126457193234599),(1608,11326598117526849339407),(1609,8670987639219748421766),(1610,8966104026349407748235),(1611,8671005660219421368459),(1613,626466576730762747728709083290),(1615,55616380669045303061651592),(1616,5132014178744612506526785484234889),(1619,1099011914171326642),(1620,56825306493165181198278796),(1621,10604478497),(1622,113260301500449),(1623,1139531116342124698),(1624,126454441230369),(1625,711649014735487009),(1626,6899793937529910116385),(1628,62871558931738411075223692),(1629,9335169515515353694236),(1630,92487031332919954129707026),(1631,203417369329699),(1633,1630433364417265706),(1634,626468390451547075447728242895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132665581571969 0x304411883091221 0x1da455f84e90ec6 0x2b32276c1a70ea6) (w 0xfdc66246c987ee 0xf442c885008dd3 0x154424e84d30b9a 0xdec31989970a82)) (q (w 0x1ba44ab875707fe 0x212c36787630412 0x1b9444386e11276 0x31b21e8c75f0eb6) (w 0x11841e88a7d14aa 0x69c3af87530ed2 0x294c63584ed0216 0x140606483011962))) (q (q (w 0xc1ba814b0911 0x1d5c2fd83f707ba 0x1d6c3a6875301ea 0xcb419d8335034e) (w 0x4ec2278451061e 0x33c06583ff084a 0x1404055825101fa 0x1b8c3708679117a)) (q (w 0x32ac658811f05fa 0x9fc1808c6b14a6 0x152a280c48d0192 0x1da423083d10aaa) (w 0x13b408581a70ea6 0x31ac65982d100b2 0x3242648cb114a6 0xa6c57685bc85a3)))) (q (q (q (w 0xa640fd812e87a3 0x2fc05d80c707a2 0x212c36782d1018a 0x1234280830118d6) (w 0x1a4a05dc0c9033e 0xe5c1ee41fb835a 0xcb419a875707ee 0x17cc4ba876285a3)) (q (w 0x24ec3b487650966 0x69c37186e10d86 0x32c465584eb05fa 0xf4606480bb0602) (w 0x12cc1cd84e913d9 0x2742246c4970936 0x108409d81a705a2 0x18c614848d07fe))) (q (q (w 0x32ac5298c6b033e 0x3f452c42d19962 0xb44659842704a2 0x32ac63583d105fa) (w 0xb4606480bb0602 0xb440ac81551965 0x32405d83011956 0x32626f8ba68177)) (q (w 0x3192168c1a70ebd 0xfdc60143d1881a 0x12360038ae2881b 0xf8a264c5a3194d) (w 0x10942c744ed80ae 0xe44249450184a2 0x1ba60ae8af88d27 0x1bae19383b514b5))))) (q (q (q (q (w 0x267a3afc10f1195 0x13e44aa46938d26 0x22341d98a0289f3 0x20660f288728f6b) (w 0x267a428c23510e5 0x672465c3270836 0x141d148cf811e 0x25560af8a4a920b)) (q (w 0x2b724bac5251501 0x261c5e649918f06 0x212e039884a930f 0x1f824d1c0731605) (w 0x12124d2c7ff0852 0x265a4d6c073028e 0x69c3ad49bb87fe 0x27460d38762937f))) (q (q (w 0x2e724f9c1af0e4d 0x7943114a0789ee 0x15644a4462380e6 0x292e2b7856d0a62) (w 0x12e43c5c3b90f15 0x8642a544b9887e 0x2996635899294ab 0x163a548c8e317ad)) (q (w 0x178255bc89f0182 0x6b439f4ab9854e 0x14de4b18536957b 0x224e25c82bb1126) (w 0x16ba571cb7b0e35 0x15041ff84dd156e 0x824571837b132e 0x264c15d883f13e6)))) (q (q (q (w 0x1cc370893b093a 0x23544dd880c9327 0xc044c947dd8fba 0x20fc532849d0fba) (w 0x1cc25b849d0fba 0x2b823eec8930972 0x1ab45c6480d940e 0x1fec41f8a908d5b)) (q (w 0x224c25b880d0fba 0x28323eec4b9093a 0x79437a47fb80e6 0x1cc4c6480d8e06) (w 0x235624e8bd69127 0x31aa4c6c9970f7d 0x30645eb499388ce 0x25ee150897a9377))) (q (q (w 0x281e0f28bdd0ec1 0x20fa506c1ad17ad 0x26ec5068737096e 0x1f7425c87bb093a) (w 0x1b8e03986e28f77 0x266a3eec2310b1d 0x2352452c073114a 0x26ee3dd82ff1956)) (q (w 0x1d9a532c46518d5 0x69c3a84a91834e 0x22d45328a22956f 0x23543dd82f305fe) (w 0x265225cc4b91376 0x2da42b647bb80e6 0x31c24cac8b50aaa 0x1cc36849bb975a)))))) (q (q (q (q (q (w 0x62603981888da3 0x113a0c6c0730319 0x1cc26d444f80e6 0x135e03984d689b7) (w 0x63a0c5c0730315 0x1cc243418f80e6 0x12160398484890f 0x1362241c0730905)) (q (w 0x1cc26a44d980e6 0x114e039845289ab 0x114222ac07308a9 0x1cc244445180e6) (w 0x21b6039886c8913 0xf521e9c07307a5 0x1cc1eb43d580e6 0x2126039884887af))) (q (q (w 0x26c24d0c0731341 0x1cc42a49b180e6 0x175e03985d690ab 0x2112370c0730dc1) (w 0x1cc372484580e6 0x270e03989c28dcb 0x1afa51fc073147d 0x1cc51e46bf80e6)) (q (w 0xcfe039833e947b 0x1512571c0731639 0x1cc546454580e6 0x2bb60398bca951b) (w 0x244231ec0730c79 0x1cc612491180e6 0x926039824895e3 0x1b6a36ec0730db9)))) (q (q (q (w 0x1cc55446db80e6 0x2be60398c589553 0x2132581c0731845 0x1cc642484d80e6) (w 0x2ee03980ba963b 0x211a455c0731155 0x1cc4cd484780e6 0x1a3e039868e9337)) (q (w 0x16ca039c0731241 0x16ce5ba8c070ac2 0x114a453c8a71545 0x13e43a849218cf6) (w 0xa4443c44f997a6 0x2a8e2ac856c90f3 0x1cda59fc8a908a9 0x1edc3d987bf0cfe))) (q (q (w 0x2e761c4888c8cff 0x2e7e44683f114fd 0x13625d0c06302ed 0x62a5d1c3e90942) (w 0x18144364ba5826e 0x10c405b865290db 0x194e21189ae816f 0x15b25e5c5611235)) (q (w 0xabc5264bd38ac2 0x13620f7c1ef0a52 0x15645ba46678cce 0x48405681888ab3) (w 0x7fc48d40ad81ba 0x26c17a8c9f0ade 0x33c0bb81790132 0x237c40888831446))))) (q (q (q (q (w 0xbec1398c9e9107 0x5dc0bc806b0132 0x1e2c4b042fb819e 0x67446f888305f6) (w 0x1c1c17f8811029a 0x6bc39481ad0e8e 0xbee0d38765033e 0x220e04480850d15)) (q (w 0x282526c84b0d19 0x5c404f4bdd94fa 0x204441580a7171e 0x6740a7868b0062) (w 0x1d1c38382fb1106 0x1d940d78729035a 0x2f7217dc19f034e 0x2825eec12501ae))) (q (q (w 0x204453e8127824e 0x53c5ee8177087e 0x404441868b00c6 0x1d1c38382fb01f6) (w 0x6bc0d687650e52 0xbee0cf8811034e 0x175a441c9630151 0x4ac0544bdd8c1e)) (q (w 0x2fa60368be782ee 0x300e031814f02ed 0x9ec2d8846b01b1 0x308e10489c29837) (w 0x99a612c2a900e5 0x17a4365865b06c2 0x1cc36783ad054e 0xbec4258b7d17ae)))) (q (q (q (w 0x10bc3c687d1101e 0x8a429f4c29887e 0x113c51f850b08f6 0x19c432c835d06c2) (w 0xa9440e85e1039e 0xf9c1d6830d134e 0x192442b86b10cf6 0x1b944228b7d17ae)) (q (w 0x1fcc39481af1096 0x30a44148a7f08d2 0x17342e8855105c2 0x203c40889231046) (w 0x10bc193878d0fa2 0x12fa338c43f0882 0x17ac5f54a3f835a 0xd944c446098c12))) (q (q (w 0x22f42444c2986d2 0x315e20487ba988f 0x122262cc67b098d 0xad43b34c658812) (w 0x31c626f882498cf 0xe7a592cb250aa5 0x183c0c54c738766 0x27fc4f2466d8cda)) (q (w 0x27965c989070656 0x2e02454c8a908a1 0x2ab25c0c7ff170a 0x281453f8195120a) (w 0x2c961068b24920b 0x1d2204ac0950339 0x19b41e94c818272 0xdd40988a008cdb))))))) (q (q (q (q (q (q (w 0x2a3a642c493091e 0x22cc2e84a8f8ac2 0x13f627e8bf09933 0x27ea5f8c55516d1) (w 0x174a4fdc5470762 0x158448a878b043a 0x136624e84d8843b 0x32764ed83630a25)) (q (w 0x1b82199c3330a0d 0x1b043704ca3917a 0x329e11e89b0994b 0x211265ac67b08a9) (w 0x11341eb4cb78cf6 0x1b82660c66b031e 0x7142a046318c62 0xf3c22a4cc58382))) (q (q (w 0x1b921e7c489031e 0xbfc3ac4cc7910e 0x332e0d3813b1993 0x22124bbc9770dc9) (w 0x314201ac035020e 0x14a42b748858136 0x1b41fc80a8999b 0x33460678176999f)) (q (w 0x19fa669c49d09ad 0x9cc13c467f9656 0x335635886e484f3 0x2d4266bc8570dc9) (w 0x217c1f083e30712 0x178e13185e296a3 0x30aa66cc4a3090d 0x2dfc4d34cdb8502)))) (q (q (q (w 0x337e5bf856e99bb 0x33861f38ccb16f9 0x15ba671c8630fed 0x68c6644ce599c2) (w 0x1fa42e88a230e7a 0x18341768b4f0b5a 0x15b43fb87ed0ac2 0x149c2948ce10916)) (q (w 0x1fda2d6cce50a4a 0x16b4195856d0abe 0x339467087ed0a4e 0x1fc466b85f88b5b) (w 0x2341f1473d8fe6 0x1474671873c8fd3 0x16b43f7879f19ca 0xdec4bb45ad99c2))) (q (q (w 0x15b453e86fc8e7b 0x29f42b7479f8fda 0xcac29987ed0dfa 0x22c42988bce8a67) (w 0x1e7a37ec5ad0536 0xbc42b08aa10b46 0x125a3f7c48b0b5a 0x14ca2c2c58505b2)) (q (w 0x168c306879f0abe 0x1fbc2d687ed0b4a 0x12746658bd68a67 0x1fea299c5330ba2) (w 0x122c176860d0dfa 0x332c29982e10fde 0x2f740c5448b8fee 0x16b61bd84888a67))))) (q (q (q (q (w 0xb1a306c3b307b9 0x17bc35f818b189e 0x1bf63708889108a 0x26aa399ccc70e65) (w 0x4f466c479f8d9e 0x4f417286da8fdb 0x1fc649088448fdf 0x9a447647f7866a)) (q (w 0x48c0568121002a 0xd945654015831a 0x1432056c3e107c6 0x125a090c4e303ce) (w 0x1e02091c49302ce 0x5418641678342 0x9a666a8540802b 0x131c2298b9b0eb5))) (q (q (w 0x23b615087c29163 0x1eac3b282fb1585 0x88c2e585649243 0x172e10482688acb) (w 0x1f3a4bbc23d1385 0x26ae18883150a76 0x2a8619586711055 0x14fc5cdc5510ad9)) (q (w 0x2a82664c209189f 0x24ec664882314f6 0xf841ba88110dc2 0xd343e084eb0686) (w 0x26a42854aa187c6 0xf6653e83d88a17 0x337a4d4c55713c9 0xbec4f2c84d0a3a)))) (q (q (q (w 0x332618087ab0542 0x186266acb7f10f9 0x2f5c1f3849d162e 0xbec408867116fa) (w 0x332666488291056 0xb8c1228c9110d1 0x1b6c4e1860f01d2 0x51c10485d7108e)) (q (w 0x208c41c8ae09387 0x1f4455087f31386 0x9fc1fb88110f1a 0x1d943e0882b0606) (w 0x21a24e1c2fb1992 0x270c03a8aa197ba 0x1f04664876505f6 0x13ac2878be29387))) (q (q (w 0x10341fb8c6f1312 0x17841718c3e9313 0x8bc0c5801d180a 0x212c32482091092) (w 0x175c2f8860f0c4a 0x14fc2a8844497bb 0x2f7403a83e106ea 0x208c10486e11276)) (q (w 0x9fc4e188011312 0x203c3e883f70606 0x33243b282fb0f1a 0x9fc5ee49898f82) (w 0xb1417185e09387 0x1fd2648c1871826 0x324435f89b1180a 0x32462eb85f111d6)))))) (q (q (q (q (q (w 0x125a4c4c9890e0d 0x237c1ec8a71086e 0x4c409b87070e8e 0x183c214818b1002) (w 0xbec40880830bae 0xf663f18cc90eca 0x10a604189c30605 0x270e24c83b112a5)) (q (w 0x1f8c1ec84291045 0x1e3440787d11312 0x1f04664876505f6 0x22cc42d892287b3) (w 0x243a214c3f3120e 0xec4523485b872a 0x26260708846921f 0x2586097837112c1))) (q (q (w 0x25c2523c15302e9 0xf5a4b8c5c50b52 0xa7c1464cd98106 0x285e1ba8a1699bf) (w 0x19e45eb8a8b08a1 0x29b408d4a8b8dc6 0x22fc66c411b94fe 0x55c5d048bf9336)) (q (w 0x2e860cf8cab14a6 0xf600280650079 0x13ce0a384f30315 0x167c6038469056d) (w 0x33860eb81d90ac6 0x168615685a1180d 0x301c22088df08dd 0x3396072845299c7)))) (q (q (q (w 0x339e1f283b107c5 0x7de0fb8c8f13bd 0x181c45e84871009 0x113a4efcbc915da) (w 0x43c22e4c8f87fe 0x2ac2674c34d084a 0x16a464c4ceb895e 0x10542474c998646)) (q (w 0xcd46474ced8646 0x33be04588c0991f 0x162a10fc4fb043d 0x32aa27dc5a30836) (w 0x16742c34cf1995e 0x84e109890099e7 0x1d7a67ac4af1601 0x110c60d475f800e))) (q (q (w 0x300e0d98c029837 0x1baa64cc3291931 0x231434946eb877e 0x14de44c85368d27) (w 0x33b201ec1d70079 0x22d45b443298652 0x2c760c08b1c96d3 0x2aa250ac4f11429)) (q (w 0x157c2e94aa9834a 0x2de18980b699db 0x22c25f4c1b717d1 0xc4c1e848b18896) (w 0x2c960e08b2487a3 0x16ca05dc5b70175 0x51c00045b383b2 0x269c670894c8003))))) (q (q (q (q (w 0x14b4274494d96ea 0xbc41768bac8a5b 0x17441df8b5e99c3 0x33e6150875099ef) (w 0x125a670cce10ba1 0x1b42167c2cf0b92 0x2c141f045c992f2 0xdec3db46d19066)) (q (w 0xe761d8839c960b 0x27ee2ab89fb0ad9 0x33ee38f80e10f41 0x1d5c3ec81470f65) (w 0x16b60a385ac99fb 0x62a5facbf50431 0x163a576caed191a 0x5aa646c42504a6))) (q (q (w 0x1b54402416b80a6 0x33fe13082468dab 0x1dca680c0e109a1 0x22e461089e10446) (w 0x67c0bd8caa9a07 0x341e67c87669a0b 0x284a476c8ed0f31 0xd8c1fe4a1393f6)) (q (w 0x15a42b7855f14fa 0x308411189e086c7 0x21b6436818a9a13 0x1f12685c0ff0195) (w 0x16945c448c7918e 0x1e3e3c78a149a1b 0x126a687c335089d 0x1a92489c4991226)))) (q (q (q (w 0x1432688c33f0c2e 0x1374689c6e30d3e 0x151c10f854e9a2b 0x153e1808a528a8f) (w 0x345e164823d1055 0x34663d380f10ec1 0x2c5621f89631629 0x11443d380e50e49)) (q (w 0x25642c54d1b9a1e 0x22524acc5a504e2 0x245d6800f13fa 0x22564ac800d0ee6) (w 0x113c4578b611a31 0x22be2278bab08a2 0x256638782a90ecd 0xd0c48384ed12c9))) (q (q (w 0x288c676832a89db 0x291e0678a4696c3 0x1bba585ccb71615 0x13a42c74b7196e2) (w 0x2eae128842519d2 0x149458a4b7196e2 0x33b61bd83d299d3 0x1edc09c8bd90e6d)) (q (w 0x15844a54bc99792 0x3476172873a9a33 0x1b6a660c5ef1981 0x307c3d04d1f8412) (w 0x21146608c46983f 0x311e041837b0dc2 0xb941ff87dd0c79 0x2114340813d15c6)))))))) (q (q (q (q (q (q (q (w 0x1f760038b52827b 0x2b8e3a481b30e11 0x2d4e103807b0c45 0x269a5f7c0eb17dd) (w 0x26a2660cb750776 0x139c46e49a9864e 0x1cac47d8a289a43 0x12d625a86b29453)) (q (w 0x12e2356c6ad0c91 0x174c25783b3111a 0x280c25c43b38abe 0x257c14b81f48d67) (w 0x16942e886b30842 0x346428c88d7175a 0x2b841a485271456 0x22d45c783b30656))) (q (q (w 0xece52289fa8693 0x6bc359c1ad0e19 0x308431d82f8916b 0x1ef217ccc371a12) (w 0x1ea231dc7bf09be 0x33d457048d796c6 0x2abc614832a96c7 0x83e30f820e9843)) (q (w 0x1aba30fc421143d 0x29b448b4c2986ea 0x2cf44a14d198b3a 0xfd41dc84929287) (w 0xff61b4842107fa 0x348e04481010339 0x18c06c827702f5 0x38c4234d258016)))) (q (q (q (w 0x34a60a384889a4f 0x2ea43f54d2b8812 0x13d427787f9101e 0x2ea62ce8cf68fd7) (w 0x29b41f78953138d 0x263a46dc2b311b6 0x1da439687d51862 0x7ca4a9c8170f2a)) (q (w 0xb8c4a941f38a4a 0x212403b801492a7 0x1ec43b78bdb0ea6 0x175c32787b90e2e) (w 0x170c29b85d499ef 0x2467b89530ac2 0xac43fd82e1064a 0x4ec009829b055a))) (q (q (w 0x21142f785ff11b6 0xc04635432585fa 0x1da463c898e8b87 0x26f44c849538e5a) (w 0x224c8c1f3131f 0x48c2e282f50a62 0x16a45e98437064a 0x1e0c0038c991166)) (q (w 0xc8c46d85c305fa 0x8c31745c59322 0x764474856c8047 0x26f417e800704b6) (w 0x17140f989c7072a 0x8c274829915be 0x15bc29881f71322 0xc940f989c7072a))))) (q (q (q (q (w 0x7de18088db0b86 0x20143b48d270e59 0xc9c570890484b7 0xc963c18b1108de) (w 0x1c5c3a98aa90f6d 0x7dc180832504b6 0xbf409d88db0b86 0x277c5b841f783e6)) (q (w 0x3640bb89510dee 0x278417e89d5181e 0xedc2e1842d09d2 0xdd41c48ad7076a) (w 0x2bbc03a80910376 0x271c53f846708c6 0x25ac4728b2d126a 0x1e0c0fb8117069e))) (q (q (w 0x29fa048c1f3000e 0x2dfc04841bb9132 0x249a048c8db0b86 0x22c41f885f121e) (w 0x67c18082d10062 0x30f20f9c10711ca 0xd1c23641f78556 0x7b401a802f01ae)) (q (w 0xb440fb8a9d0012 0xc40f983011956 0x2440cf854f0116 0x241c1c0402f820e) (w 0x7ce4708a5483db 0x170a12dc11712d5 0x1542a5402f805e 0x15402f42ab8732)))) (q (q (q (w 0x21c4ae838d00ce 0x2bac366858a80ab 0x53c042819c80cf 0xd1e046887e864b) (w 0xe064b7845b113d 0x11b644c8cc114fd 0x11be5d78bad02f9 0x44456480291659)) (q (w 0x339c195454f96ba 0x1ed452e8aca8b87 0x258c25c834d07ba 0x302c55182188b8b) (w 0x6cc192462f87de 0xd3445085c2864b 0x143c060845c8b87 0x1704366c5870b16))) (q (q (w 0x7145d387888e2f 0x2cd461847838382 0x228642d8c6e8f6b 0x1e3a46dcac70a7d) (w 0x2134135843506c2 0x136c1d687fb10aa 0x1f443c68a4d09ae 0x1e3e39482a9035e)) (q (w 0x29fa470cb7b0e51 0x33243b248e592ce 0x249e1828ac491d3 0x11124c8c2bb07b1) (w 0x174a4dec9391796 0x1fca4efc2f10ac2 0x157c1ff8d0f14fe 0x246c29885711476)))))) (q (q (q (q (q (w 0x2a244de87e313be 0x20444d3881d1056 0x1f04422867b1052 0x6bc5be83e71322) (w 0x1e3c39488e1093a 0x1eac17e83d88f1f 0x1f8c114873c87b3 0x97c13189bd0512)) (q (w 0x20ec48482e91052 0x175c31c86e30ff6 0x16442a885551046 0xaec1798a0f0ba6) (w 0x1d1c24e880f0f1a 0x6bc14f882b0946 0x73c57c86588f57 0xa7c0d787fb05c6))) (q (q (w 0x1ac404688da903b 0x8244c486e50eca 0x111443185511046 0x1f0440e87e307ee) (w 0x127c250882b0f56 0x6bc40787d10f1a 0x1e3c394880116f6 0xfac32d43d987b2)) (q (w 0x2e8c5eb8b7d093e 0x1c1a394c8450d22 0x2cc24443d987b2 0x211434081410d7e) (w 0x1d1c5c387c08ecb 0xc03b84cf17ba 0xb7433986771046 0x1f443c688010826)))) (q (q (q (w 0x104e1ff82fb101e 0x15b41158cc31045 0x11f4415818b10c6 0x3a407784310826) (w 0x17bc36c8453089e 0xdd437286b10cf6 0x12741f1832d07c2 0xbec422869109ae)) (q (w 0x29403183a28827 0x218c2b681b70abe 0x11e4251882b0e8e 0x11f61ec83f707c2) (w 0x20041c484610655 0x104c3f9834308fa 0x1a4417d881109ae 0xf641f183e1108a))) (q (q (w 0x19c430c441387ee 0x128c400882b111e 0x11f617d84d71022 0x264262829b193d) (w 0x33c0bc817705c2 0x127423e8747036e 0x1a2c06d813109ae 0x22c04388490316)) (q (w 0xbec1ec841300ea 0x104e42286910bde 0xabc10180d715cd 0x7dc035891b006a) (w 0x6dc01880250152 0x6dc5f3402587b2 0x1a2c01280a68407 0xf640db80cf0256))))) (q (q (q (q (w 0x1964217832a804b 0xa9c09781cf0072 0x5e417084c50536 0x24841018063004a) (w 0x20fc53687f31052 0x36c0c0881117d2 0x203c3c687d109a2 0x17bc041818b0262)) (q (w 0xfa41f383d9036e 0x104c3f18b7d07d6 0x211434884d7093a 0xb9c030402585f6) (w 0x2ce40e785f5019a 0x2ecc2f285d90cb6 0xf4c1ae801f07d2 0x4d4057808319b2))) (q (q (w 0x33646a849880c3 0x4e4400806106ea 0x62c09880250e8e 0x104c3f1808309a2) (w 0x211430185ef0cd6 0xbec40787d10f1a 0x127433383d2804b 0x18624d849706ea)) (q (w 0xdd434684d90925 0x4c40c5866d0c0a 0x94383406180c2 0xa8c146402591d2) (w 0xbee4e089228407 0x20ba1ecca5717e1 0x3a41e7441388f6 0x127403943cf8816)))) (q (q (q (w 0x133e1b08a1488fb 0xf6a1ecc3d910c5 0xafc4d844d9868a 0x63a2fac6bf0ff6) (w 0x101c2c0418f828e 0x1ae42ec86550472 0x6c2a989b90d6e 0x2c3c117835f008a)) (q (w 0x1b9442b85d70c4a 0x9a41d586e10d82 0xc8c276423989be 0x13b623f83d2880f) (w 0x155452b897f08e5 0x180e560802488e7 0x147462585250e55 0x199e39286558a32))) (q (q (w 0x19b642587f70d9e 0x1dea338c3090db5 0x1352345c49f0942 0x4841bb44138826) (w 0x185451283d706f6 0xfac1f484d30ef6 0x1a0434888570826 0x100420488450dca)) (q (w 0x21143358121866a 0xdde39087190e22 0x134c44f84050049 0x143420984dd07d6) (w 0x4c422e81e5065a 0xc0417f819d0e2a 0x1c4400381130112 0x10061ff819f0e42))))))) (q (q (q (q (q (q (w 0xa3c3fa80b90bb1 0x36c0f28b53051a 0xc044ab8c190e2a 0x1c8438c871105fe) (w 0x18e427f83c707fe 0x1c742008c6b0bae 0x1a44340866b06ee 0x31ac3728857108a)) (q (w 0x218c39640b98252 0xf541bd83e70e4e 0x2e4040833907ae 0x300a05cc8450cd6) (w 0x110c69243779a4a 0x292200c14f1806 0x214031840112c6 0x67c09486b30e46))) (q (q (w 0x120431e440598d6 0x211433583d70612 0x139c3514481847a 0xf5c1ba837b0e4e) (w 0x9435cc8450cd6 0x5340ce80750902 0x117419683530e26 0x306438a840506da)) (q (w 0x31ac35982ff0602 0x2e439283ff033e 0x47608e8324880b 0x20403d8c630825) (w 0x9439087110d72 0x19ac425868d0812 0xc2c1464413908a 0x113432a81e10903)))) (q (q (q (w 0x1c9417f8413065a 0x1b3c2eb86390172 0x47438e87151096 0x4a463586b3080a) (w 0x81c0a586708173 0x120c1e484d4880b 0x7c19785d90d16 0x19ec3408451089e)) (q (w 0x212c42284050d1a 0x265c2698cec880b 0x104e39183d90e4e 0x104a226cba90049) (w 0x67403a88450cd6 0x1c4c055840516b6 0x67c39087190e22 0x19b438e441398d6))) (q (q (w 0x36c1b6802b0052 0x1c542098089033a 0x104e635819f0602 0x118c11e88fb1361) (w 0x5ec25c8a23004a 0xc94031811d01b6 0xc0438a87230826 0xf1c23c819f18d6)) (q (w 0x120e2aa85d28827 0x1274244837b0e4e 0x4c442287bb0d02 0x25a42e644138826) (w 0x18cc39344d586d6 0x2cdc26a85510aaa 0x135637286b10e46 0x5cc1b4803b0151))))) (q (q (q (q (w 0x2efc39184d51446 0x104c0cf82f705ea 0xc0405c82ff1832 0xee0948c6b0d66) (w 0x2e620281490f75 0x29201dc03b0e59 0x1fa20a4c3f100da 0x5ce42f832b0686)) (q (w 0x18c1b68b0d0e25 0xfdc0468935014a 0x139c1d18b2e87e3 0xcb41fb87e88827) (w 0x1c940f2850d09ab 0x137462e80250826 0x215c38d808d08f2 0x104e37186c30dca))) (q (q (w 0x8641d189150e59 0x11e41fb8c1507c2 0x1c7408e84130292 0xbfc60c814907e2) (w 0xec38d808d0e2a 0x4a463586b30602 0x29c4374403b833e 0x8c1b387130656)) (q (w 0x15441fb85670fd2 0xdd437286b10a7e 0x240c0a48c190412 0x2d640ce82ff0e4e) (w 0x1c7c0a88723011a 0x1acc180811d0076 0x8e0cf812918d6 0x115419683350ccd)))) (q (q (q (w 0x36c38d83ff163e 0x524657872c8293 0x212c42286cf0cf6 0x31ac180871502a2) (w 0x8f42c6874e8293 0xd9e259872c8433 0xc2c10c8025150a 0x67404487130612)) (q (w 0x175c0a486390be2 0x31ac180871502a2 0x1c7c17f8c19033e 0xc0438e811d0076) (w 0x8c0948c6b0d66 0x108c04487128047 0x1c8c1b68b57033a 0x5261b38b6c823b))) (q (q (w 0xf404f8201129d 0xca41bb403d800a 0x18c0a4803d0966 0x544011811d010a) (w 0x31ac359803b0e3e 0x92011c19f0252 0x21b43ab403d91a2 0x157c5b4856c823b)) (q (w 0x163c01241498642 0x15b41b58b6886cf 0x1d6c5ec829486d7 0xdde47582c2852b) (w 0xffc26e857906cd 0x104e440802487e3 0x27820c7c083031d 0x18e42eb45678972)))))) (q (q (q (q (q (w 0x163e3ee80248b1b 0x1f9c299c0830a65 0x5141be84888cab 0xf3e0a083ce86fb) (w 0x169e51885a71339 0x92210c4210049 0x934012424b8496 0x16962d28024849b)) (q (w 0x922c4c5890049 0x162c01245878b0e 0x139e27380248b17 0x922d8c5730b61) (w 0x15cc272466790de 0x160e2c1802489cb 0x9212cc57304b1 0x168c012459d8b3a))) (q (q (w 0x105e20b80248b47 0x9220dc41b0049 0x15cc215441f883e 0x109e21380248857) (w 0x972212c4250049 0x15cc12b425d8ae6 0x167e2cf802484af 0x92129c2530049)) (q (w 0x256c012425184a2 0x1ace2b9893e8cdb 0x24c2275c57309d5 0x27b401246b98ae6) (w 0x1c1e4f080248dd3 0x92388c9e70049 0x15cc50d47199462 0x1c8e51a80248e3b)))) (q (q (q (w 0x923a3c83d0049 0x27f4012478d930a 0x1eae4fc80248f1f 0x923ddcad10049) (w 0x15cc53547c19466 0x1f7654d80248fa3 0x923f1c57314b5 0x2b4c01247f3954a)) (q (w 0x203e2b98a269003 0x92408c5731601 0x2cf4012481d9676 0x12ae25580249047) (w 0x92414ca850049 0xb5c012482b91a6 0x20be5a6802485af 0x92061c0c30049))) (q (q (w 0x9d4012483d9696 0x21b645c802484eb 0x922dac5b50049 0x2ec4012486f93b2) (w 0x13362b984cc9103 0x9245ccb5f0049 0x15cc0b748d19472 0x234e5e7802482df)) (q (w 0x9244fc89f0049 0xdcc01248db952a 0x23865f2802486e7 0x92474cbed0049) (w 0x27540124903986e 0x246e60880249213 0x92490cb270049 0x267401249319266))))) (q (q (q (q (w 0x24fe2b98b4e9267 0x9229ac5350049 0x1404012495b992a 0x25a654980248a03) (w 0x17ca264c4c90049 0x15cc37545f38ae6 0x26162b98cf48dd7 0x92246c5730919)) (q (w 0x237401246758cea 0x12e625c802491bb 0x92465c8cb0049 0x15740124991977a) (w 0x25ee4bd80248abb 0x306a2d9c5730b65 0x278c01249978ae6 0x1e1e3c38024933b))) (q (q (w 0x924deccf30049 0x2ba401248a7914e 0x16162c2802493ab 0x924ecc5731561) (w 0x253401245a18b42 0x27862b98b1a929b 0x10b24f1c57319d5 0x13ec012442d8ae6)) (q (w 0x279e567802489f7 0x92489c5731225 0x26ec01249ed9a12 0x27e668680249377) (w 0x345a4fecd030049 0x2eac0124a1b8ae6 0x289e6468024944b 0x9244ac8950049)))) (q (q (q (w 0x1714012413d827a 0xd261a480248b8b 0x9225ac4b50049 0x34840124a319a32) (w 0x1b3636680249467 0x924a1c9430049 0x15cc3f5406780ce 0xe061c080248fd7)) (q (w 0x921fec3fd0049 0xbe40124a3598ea 0x15ce2b98b6285f3 0x9238bc7170049) (w 0x2a9c012461f8c3e 0x159e2b380249473 0x1fea012c5a70049 0xa7c3fd45a785ca))) (q (q (w 0x17442af8b8a94ab 0x1e720eec1dd0ba6 0x137c5fd4a5b8e7a 0x1f7c3f08a5d8dca) (w 0x1cf45e8853c94d7 0x1eda542c6e50d62 0x1ea2549c7b30e7a 0x13a44844a5b94b6)) (q (w 0x15143de4a958b42 0x23345c64a9b8f7e 0x18c2552c7610ec6 0x17c411b8b8504d6) (w 0x1d44734aa78bae 0xee0d7803a91cf 0x329a558cb2b17ad 0x8f46114ac1853e))))))))) (q (q (q (q (q (q (q (q (w 0x162c2c88854958b 0x1cd40d688d4958f 0x2df41f385709593 0x29fc2af85cd0b82) (w 0x12fc3d04acf8f4a 0x6ac5648ace95a3 0x1ebc39a84670e2a 0x20fc3cf87148357)) (q (w 0x212c5be83e7130a 0x2f5c25187af0f42 0x6ac3d687350f4a 0x1fea0d5c735035a) (w 0xc8463d4ac9835a 0x267c21b87d0959f 0xd742ba844e8fa3 0x17a428e8b390b72))) (q (q (w 0x24b41ba853b0ade 0x1b3c1f38323086e 0x1ac4422867b1096 0x127403982a70dca) (w 0x2afc2a887a90c32 0x1e8c3d68ae5101e 0x122c3d2879b0ed6 0x128c3d0849d0356)) (q (w 0x1aba2bac4db0e6a 0xdd4295864311ae 0x27643d287e30656 0x235a295c4e50f52) (w 0xdd429d829b19c6 0xb8449685510ff6 0xc8c64c843712fe 0x1ea437286b10a56)))) (q (q (q (w 0x1e944ec8c2114da 0x235c5b7452b8356 0x1bac34f89ff0f4e 0x122c3d187d10dc6) (w 0x6ae3ce85b70356 0x6aa321cb1715c1 0x1e741f586590d52 0x129c3cd87a30a56)) (q (w 0xf9c2ba8643094a 0x1cd425187a109b6 0x6b452687a5093a 0x283439a41ab8e6a) (w 0x10dc3f141ab8356 0x6ac3d744a78926 0x3645c487ae8357 0xedc05e832b132e))) (q (q (w 0x56c3d2817b02f2 0x1eba295c4370356 0x2e1c295857585e6 0x69446a81ab176a) (w 0x15d40bd452b8e2a 0x11942588abb076e 0x6ac0ad87a5107e 0x2d243d744b18a56)) (q (w 0x2e1c21b842b019e 0x69c0d58bd7093a 0x3192258c4b10a56 0x17640a2818b008a) (w 0x2df45eb835d0d16 0x17bc58580e901de 0x69c295c8450d02 0x122c422867b1162))))) (q (q (q (q (w 0x1d443cd876b0f46 0x4ac05045758f42 0x1ebc24e88108257 0x20fc23381a717ae) (w 0x15d63a887a50aea 0x2b3c0368a891439 0x2e22321c2f3064e 0x36c23b46af932e)) (q (w 0x1abc0bc81310d7e 0x11c417980d1085a 0xcac38a81a50962 0x1ae40d586430f4a) (w 0x6ac17985d10882 0x190c53f40d1893a 0x6ac3d2849d01a2 0x1e8438a8aa90916))) (q (q (w 0x1c540d28bd70962 0x2a241e18a1c81a3 0x29fc22f84b70ba6 0x764038464385e6) (w 0x23542e886b904f6 0xbcc0688643159e 0x122c0d281ab0f4a 0x12c43d087151552)) (q (w 0x1d4425885750f5e 0x3460d388d480e3 0x22c409d88c3107d 0x196c254835d08f2) (w 0x1ebc30985e90d0e 0x16e44bc82a70b26 0x1e6c3b587a30b7e 0x1eb40d5816d0f4a)))) (q (q (q (w 0xf9c422867b0d9e 0x1a344208bd7075a 0x6963a881a71096 0x9ee2c9859510a5) (w 0x13fc546887d11ad 0x196c52084310f5e 0x1e8c30885e90d4e 0x212c367879b0ed6)) (q (w 0xd8413d8855054e 0xf9c1d681a50a3a 0x1a340d3884117ae 0x1dac3d187ad1096) (w 0x1c603887510f36 0x267a0d2c80916f9 0x264421083b115c2 0x15d60d787148963))) (q (q (w 0x1e94308c8df1445 0x1a1e0d687350c87 0x2245908cd10ed9 0x27c353c09b010a) (w 0x6740b88b8e8d5f 0x1a9c35780630206 0x1a9e05381718f4a 0x327c23a81ff0add)) (q (w 0x2c843b68bc31882 0x1a9c04280890206 0x310423a410382e2 0xc401b8b211786) (w 0x1a1c0cf8ab70206 0x5c40d6873482e3 0x25820b8c6f50aea 0x1eba223c327088e)))))) (q (q (q (q (q (w 0x8c42c5417182e2 0x1a1e1c789908aeb 0x22e2353c8fd0585 0x76c357c9ed1382) (w 0x2ddc45946eb8ac2 0xb8457f47e383b6 0x2f4c53e8a8f0dda 0x1f8c2e981db04fe)) (q (w 0x175c32785610f56 0x1abe2b081db0d5e 0x15c23f1c68d19a5 0x1bb446a43fb87f6) (w 0x76c459852f07f6 0x2a5a2b8c4b30ac2 0x15842b485710b82 0x1cdc4768ac88ae3))) (q (q (w 0x23f415082188b83 0x8f42f882c30c72 0x133417882e10bae 0x9fc2e086af0ae2) (w 0x133417b82f105c2 0x15c42b986af0ae2 0x1d222b8c1db0d5e 0xbdc26645c1835a)) (q (w 0x2b94517832a8d5f 0x15840ed8963087e 0x20460ec86b9152e 0x22d2458c56106d5) (w 0x19c2c580c1088e 0x29f42d185cd0872 0xbdc15c86ed0ada 0x9fc40888b105e2)))) (q (q (q (w 0x15840ed81d703b2 0x20fc45a4067833e 0x76c376856d07f2 0x15b215cc2f70ac2) (w 0x173c25c85a3120e 0x15840ed84cd0ba6 0x19e2b880670572 0x27c052803916d1)) (q (w 0x1962b0808500ca 0x2e215cc1ad0e6d 0x1d0439c87430242 0x2e655e81ad0e62) (w 0x27b42b3849d0916 0x316c372888704fe 0x225c4888b808243 0x484275823d1606))) (q (q (w 0x11142eb85f10572 0xb842b885610dda 0x19c17882f711e2 0x2e441f848a8243) (w 0x174c62d827f093a 0xae410d822700de 0x32ac0cf806505fe 0x2dd445a86e5110e)) (q (w 0x76c37683d9088a 0x15842b880670242 0x1be29783fa80cb 0x76c0378a23151d) (w 0x12dc53640b98ac2 0x19405c8129151e 0x1afa032c06703b6 0x169c3d9406781e2))))) (q (q (q (q (w 0x336c2cd41218e76 0x184c2f486c70d56 0x119c24541db853a 0x16ec325830c8437) (w 0x1945be42278542 0x1962b0856d07ce 0x4e60d081390a65 0x1e643d08aa10ea1)) (q (w 0xbc603580a88343 0xb4616886111955 0xfe6002887b12dd 0x2821fdc30102e1) (w 0xc2410c437186e2 0x10e60d780228433 0x632223c1ad0e85 0x295c45945679152))) (q (q (w 0x30447045718f4a 0x306415803d11ba 0x20fc53f85c90f59 0x1e94440859102e2) (w 0x125c24e896709d2 0x161444045a78842 0x16163d280c1007a 0x16ee3d2842111c9)) (q (w 0x8437a81b90141 0x62c06d807508ba 0x18143a881710312 0x119c26b868d02c2) (w 0x12f441e83b90782 0x16ec098815b02ca 0x30421081710dd2 0x6e63c6849d0f4a)))) (q (q (q (w 0x16bc30780db0311 0x6e426b84af0d2a 0x10840b881610ea2 0x58624e87a50182) (w 0xac28b85710b4d 0x1e94470837312be 0x10843c685bb0dd2 0x27d41fc85a68057)) (q (w 0x10844b3802b0eda 0x1e94060803d04a6 0x4c40b0402b8f1a 0x1eba015c5850056) (w 0x13a41c7816195c2 0x10843d2845d06a6 0x1d420dcc9910056 0x36c0b881130d7e))) (q (q (w 0x108424b81310372 0xe245a083568373 0x1104418832b1532 0x31422e858b06ca) (w 0x16c0dc876d017e 0x10843d28991092e 0x16442ba402b8056 0xae29b802a817f)) (q (w 0x3162aa8a5711b5 0x1a120dcc17116fd 0x1e9c68d8a630806 0x13944ba879b0f46) (w 0x5b41e383eb15c2 0x122c53683ad0356 0xd5e3d787a514fe 0x24121b2c1b9134d))))))) (q (q (q (q (q (q (w 0x2a321b9c7a508f2 0xcca1fcc403086a 0xfe4342833386c2 0x2b841b983f991ae) (w 0xd5c3ce83650f4e 0x1e8c53f848b0f5e 0x6ac0b687a50f36 0x2df45eb83ad0372)) (q (w 0x1b8c34f867902e2 0x1e8c1fc87a686af 0xeb40d5816d0f36 0x1a7c0b88b7d17ae) (w 0x102419f43658dc6 0x1e74501848b067f 0x26121b9c47909fe 0x2f5c24e87af162e))) (q (q (w 0xfe60b88b7d07ce 0x10bc1958a2b0fa1 0xf1c27283f90d0a 0x1e843d2879b0f46) (w 0xeb424e81ab02da 0xfe60b88b7d17ae 0x2aac5ae81fd0a9d 0x10c46888a40885f)) (q (w 0x185c1b944bd886a 0x122c25e86850ef6 0x20ec33c83ad085e 0x2f5c3718b7d0372) (w 0x1e8c27f8ae109ca 0x5b43d281710f36 0x1eb43d7879d0356 0xbd449f87a08373)))) (q (q (q (w 0x19742458475098e 0x139435786f5085e 0x6e4570835b06ba 0x2df41ab86790f5e) (w 0x1e940b8879d0dc6 0x2be41fc41b98356 0x11e40b081b902e2 0xd7442941618f4a)) (q (w 0xa9c41f848b098e 0x1e6c3b587a312f2 0x128424f8b7d0f4a 0xd5c3d686e30cf2) (w 0xdce3d0817117ae 0x213442a836104f5 0x1e6c3b587a306e6 0xd5c3d684a116fa))) (q (q (w 0x9ee3d0817117ae 0x23cc42683610d09 0x5b43cd87a312f2 0xeb4371883b0356) (w 0x1eb40b88bd716fa 0x11e43d2883f06e7 0x1c21fcc35704f6 0x30841b2407186ae)) (q (w 0x6dc37a41b98372 0x6ac1fc847100e2 0xf1c0dc407186ae 0x6e613d84790f4a) (w 0x5843d38c8f092d 0x20fc24581b90f3a 0x5c45eb849d0f4a 0x6ac0a886e30cf2))))) (q (q (q (q (w 0xd5c1b9827b00e2 0x692038c27b08f2 0x1ebc03881710abe 0x5862ab83c480e3) (w 0x95a0a5c14b12ed 0x13dc5b241a584de 0x6e620484c08357 0xac41568bbb1569)) (q (w 0xa8418641ab8356 0x9ee65a884484af 0xab652980871965 0x226420388610305) (w 0x21c42f83de86af 0x2f2424243659132 0x1a04244437392a2 0x1b8c11e8a1887f3))) (q (q (w 0x1af4341877109be 0x14465c832a880f 0x217c0438365071a 0x25bc20340519132) (w 0x7343b682ff0b12 0xd961048622810f 0x226422c846110b9 0x1a463b817a871b)) (q (w 0xece53d83b280d3 0x21da195c8990655 0x226441f442f9132 0x121644c896288b3) (w 0x1c6225ec8991165 0x226400744c19132 0x3644c800c801f 0x2b72004c8990011)))) (q (q (q (w 0x226457044f79132 0x15c644c87dc8a2f 0x29c22bac8990fe5 0x226458945859132) (w 0x16ee44c8a6c8b4f 0x288a2e4c89916ad 0x226443f45cf9132 0x184e44c886a8c23)) (q (w 0x30a325c8990ee5 0x226449640c39132 0x123e44c848e8d5f 0x2b2a38cc899120d) (w 0x22645c747739132 0x16be44c85ae8f1b 0x28b23d2c89911c1 0x226464347dd9132))) (q (q (w 0x204644c8aba8fe7 0x60a415c89918d9 0x226431641839132 0x20c644c8c9a8c5b) (w 0x2e7a41ec89914f9 0x2264441483f9132 0x217644c8c8490a7 0x2fc2430c8991339)) (q (w 0x2264628486b9132 0x21ee44c890490ef 0x217a056c8990159 0x22645a8485f9132) (w 0x10a644c842890ff 0x216a441c8991109 0x2264541485b9132 0x22a644c8bae910b)))))) (q (q (q (q (q (w 0x46a458c89912e1 0x2264368411b9132 0x22ce44c89ba8da3 0x2d8246dc89913f9) (w 0x226458a48e19132 0xd8e44c836291cb 0x2bda479c8991351 0x22645ac49059132)) (q (w 0x225644c8894920f 0x28c22e2c8990b89 0x2264674492d9132 0x250e44c8942927f) (w 0x11ba2a7c8990a9d 0x22640f6446f9132 0xd1e44c834683db 0xbea450c8991141))) (q (q (w 0x226461042fb9132 0x15ce44c857292bf 0x9230cc8990c31 0x22641ec40259132) (w 0x5ce44c817287b3 0x12c24b0c8991941 0x226406044b19132 0x31644c80c48183)) (q (w 0x24b2101c0e50405 0xffc2094899895e 0x26c433d823108a2 0x1d824b1c0e5108a) (w 0xcb4282851d0a32 0x80c672884d03c2 0x175c31c870f0546 0xa8e3ac88450cf6)))) (q (q (q (w 0x1e6a282c4570329 0xc442e5497185fa 0x1d522e5c7b1062a 0x2b540dd499785fe) (w 0x24ec45d89aa933b 0x213245dc5390dc2 0x1f4c15085690a3a 0x24ec4d585511176)) (q (w 0x9ea3e9c5390dc2 0xb841ec48bb81e2 0x24aa4d5c2571353 0x250a495c313062a) (w 0x60a4ddc4e714f6 0x27061a68395155e 0x34a24ecccc719b1 0x24aa4fec3130622))) (q (q (w 0x29144a1492b994a 0xc3c4ec4a0d89ce 0xc3c45d49d98622 0x145c3ea48bb8626) (w 0x22ec3e4834d15b2 0x1f1a45dc7d30f9e 0x22ee45d8a1993b2 0x1943ea4997932e)) (q (w 0x1f3c4cb84e70a92 0x155c4a147d58fa6 0x1f4e3e987cf0faa 0x155428b8ad5101d) (w 0x1f4e49587d28fab 0x1d543e982ff0f61 0x331c1eb47d39176 0x1d5465189fc9177))))) (q (q (q (q (w 0xc3c0f28d129257 0xc563e987cd062a 0x2e423e6c1f10c05 0xc4e3e48313061e) (w 0x172a3e4c3b50655 0x1f3c18a879b05fa 0x25c618a89708fa7 0x2314336848512b9)) (q (w 0x2802462c421072e 0xc4418781310106 0x22fa4cbc755034e 0x69c4cb87a501b6) (w 0x1f1c188830f0eaa 0x4544ad48bf918a 0x45618a879b117e 0x28d41f385430ad9))) (q (q (w 0x1f1c0dd85171366 0xc441878395071e 0x26443aa81a70842 0xedc05186f8861f) (w 0x11741d080210762 0x1e6c30f811704b6 0x10844c88115062a 0xec45a04311861e)) (q (w 0x1d7c1d0845d1532 0x191c512810f12d2 0x1e6c4c8830f0622 0x14dc08a8421062a) (w 0x45618a879b0602 0xc3e18a83010f35 0x1d5208ac1150625 0x1f2c3d889fd0602)))) (q (q (q (w 0xbf418a879b022a 0xc543cd88450d02 0x167453a81ba822b 0x1e6c180892a8623) (w 0x22843e54313862a 0x27644fe87cf0f8e 0x22f417e87b10b96 0x1d5408a84eb0dc2)) (q (w 0x45618a879b061e 0x1d416e83f70df1 0x12b41a28182862b 0x1ce409884991022) (w 0x17bc18a8ba50316 0xc3c3aa81a71732 0xc4c3e58395022a 0xc3c3aa8a190f62))) (q (q (w 0xc3e242888c822b 0x4563e989710229 0xc4e03c81450315 0x37608a80dd01bd) (w 0x15b206fc4b90621 0x154439e4315907a 0x16f42ca8a14876f 0x10544b644ad8b7e)) (q (w 0x191e21185c88b97 0x1aba37cc4150655 0x24d239cc32b082a 0x2dc228475587ee) (w 0x2fac0208cfe8ebf 0x18e436b8ac3051e 0x234a3cdc1150c1e 0x1e1a296c5350a5a)))))))) (q (q (q (q (q (q (q (w 0x1b642454535903a 0x194a36cc32d069a 0x98c2f44653821e 0xa7c39489b10ff6) (w 0x1e023d8c115035e 0x139c4fd41a98352 0x250c3f9845d0842 0x139c1a980271046)) (q (w 0x289c10e85488f8f 0x156c3e083930392 0x1f1c27389430cca 0x109440e84c0843b) (w 0x155c3e044c189ce 0x1f1c26081c900ba 0x17627389430cca 0x139c4e989090019))) (q (q (w 0x25bc22b889e8a93 0x2c10a82170a92 0x139c4a186650f8e 0x2fd210ac21d00ba) (w 0x275412681f503ae 0x289c280871706ce 0x17410a81c9084a 0x139c4a186650f8e)) (q (w 0x1ec2ec405d843a 0x18420ebc1150102 0x2c320fac48b01b6 0x17a439442158366) (w 0x8b43cd421d822a 0x3c442485d700fa 0x942d28932849b 0x8c42c88588804b)))) (q (q (q (w 0x71462687848a03 0x304c3454549837e 0x2f5c2f783eb0626 0x1c5e08a884516fa) (w 0x1f0614588ad0311 0x12e425d83b900a9 0x1f2e42f8acc8977 0x1f1c01483530c05)) (q (w 0x193c2f88c3e8053 0x1f3e0368ca88f8f 0x21243f883cd16f9 0x1f4e0788848879b) (w 0x1b94448844911e9 0x3fc2d74449822a 0x86618582188b5f 0x1fce0da808d0339))) (q (q (w 0x872411c10d00b9 0x794101421d966a 0x22b61bd8a208407 0x342a45fc22b0db5) (w 0x45447748c5884a 0x177e08a85de91df 0x1792001c1150005 0x4542f345e5822a)) (q (w 0x1a1608a86848bcf 0x1dea32cc1150cb1 0x45432d477b822a 0xc7e08a831e8cb7) (w 0x17722ecc1150bb1 0x45459945dd822a 0x66e08a819a9257 0x304a2fbc1150bed))))) (q (q (q (q (w 0x4544754933822a 0x24d608a8c0491d7 0x91a4adc1151671 0x4546304247822a) (w 0x25c608a8b2492db 0x324237ec1150df9 0x45400a4997822a 0x1ca608a8728802b)) (q (w 0x10123dac1150f69 0x45411c4405822a 0xdde08a83768473 0x14aa345c1150d15) (w 0x2fc4d84115822a 0x6045e440bf90aa 0xf94196844e8a57 0x14c09d83ff072e))) (q (q (w 0x108417e86e30cf2 0xbf45c8813a9367 0x60c19683ff0cda 0x60e1cb849b0836) (w 0x26cc091848507c1 0xc040c1815900a6 0x60e1cb800b05fa 0xf6a24dc40d0e15)) (q (w 0x126419484bd1062 0x60c1cb800b1226 0xd0c4a043db8936 0x1c644ae4941897a) (w 0xe5c4a08493082a 0x129c1ed80530936 0x12f20c1c3970306 0xf6c02981831066)))) (q (q (q (w 0x1a4a0c1c49b072e 0x1b5a1edc41b090a 0xab224dc0f1167e 0x2494047800b000a) (w 0xe5c24c849d17ae 0x152c55786d0811f 0x23c0298059072e 0x20342a287028da3)) (q (w 0x176c19680c10e0a 0xe5c002840d07ca 0x23c0b280530306 0x1bd2206c6d109d2) (w 0x56465546d181e2 0x249611f828e901b 0x2036047815f1019 0x16041ff86af0ed1))) (q (q (w 0x1d8c42d84dd194a 0x20cc0988ac5047a 0x14c1cb81830ea2 0x23c0b2815f0ea6) (w 0x93c1728d1e90b7 0x4c4397875310b6 0x10340af816502b2 0x1b4435f4159811e)) (q (w 0x1b4c245813110fe 0x23c0298397081a 0xf6c0ac880d0306 0xe5c490805307c2) (w 0xf6e206808f00b2 0x2f543cc891f0db5 0x12f41ff86b30936 0x20cc098800b0d5e)))))) (q (q (q (q (q (w 0x56440683e5065a 0xe5c20686d30916 0x5941ed818300a6 0x19c3d743db811e) (w 0x564406813107b6 0xe5c20686d30916 0x19e0c1808f00a6 0xf840338a5f12bd)) (q (w 0xe5c047805900a6 0x14c5fe8c9280a7 0x19e5a28053039a 0x13141f5826b1429) (w 0x69c5be8855109a 0x5662108496811f 0x21020c1c5d90ef5 0x335c587426b8d2a))) (q (q (w 0x155c155862e872f 0xeb405b42ab87de 0x15dc14540b786ba 0x2462145c2a10b7a) (w 0xdfc57d43db822e 0x14f428185be86ff 0x1ac417183051372 0x165c42a440d8dca)) (q (w 0x17640cd877b054e 0x126e4888d1f016a 0x131616180470589 0x140e31e82830d7d) (w 0xfb22bbc20d132d 0xc7c2ec866f00f2 0xc7e24f84a10d16 0x19a1f6c5d90bc1)))) (q (q (q (w 0x852033cc01072a 0x69c3a944a181f6 0x1ac17b817e8b2f 0x19be5d685468c5f) (w 0x22ea11cc23914b9 0x16cc0c846b3866a 0x1a4426b41918a4a 0xbd42e781dc8b67)) (q (w 0x14c62988bc483bb 0x1afc03f81410bcd 0x1e8c39480dd1092 0x21142f783130ed6) (w 0xf4c1d48b7881bb 0xfa6422866b07d2 0x90c15282630619 0xa962768b788487))) (q (q (w 0xcaa07cc5dd01f1 0x13d42f044ed8aae 0x8f4103857d0bb2 0x81c47546d18382) (w 0x175c2f882c50db6 0x197e2ee865e858b 0x18be067862f001d 0x1842369cc330af9)) (q (w 0x1614343438d871a 0x7340e585b48d0f 0xc2416286f68b6b 0x212c3678b670026) (w 0x21d2406c70902e2 0x1c24150884d0a3a 0x119c180845902e2 0x10b422e48338112))))) (q (q (q (q (w 0x21e461e8254885b 0xc04233880c84ab 0x20cc0ce813105fe 0x27a406c19f0226) (w 0x11640cf80a7077a 0x10e4419880d0062 0x20365328584813f 0x1b40cf80310151)) (q (w 0x27c5298cab08b2 0x20f2419c09f18d6 0x21066358a5308c2 0x125204fc09f1066) (w 0x32ca24ac42302aa 0x32ac04f849516d6 0xcda24accab101a 0x32ac211815519e2))) (q (q (w 0x32cc1c88458901b 0x1254635809f101a 0x4340ae86468723 0x11645228086892b) (w 0xc040e683d7065a 0x1a8c5278406810f 0x164404383751022 0x71c42286310cd6)) (q (w 0x17243bb807507fe 0xdb411e87f3033a 0x5c412e80110046 0x1dc418081af0182) (w 0x67c24a809f039a 0x119440840878722 0x67c082819d00ae 0xc9406d8ac0835f)))) (q (q (q (w 0xdc212ec0230252 0x9740ac858506d2 0xc04042806302e2 0x21c0d781291832) (w 0x7ea043c391033e 0x1bb4082819d010a 0x125404f8087116a 0x7ea043c391033e)) (q (w 0x1254043815f02a2 0xf52043c09f0722 0x2fc3a441af9332 0x3dc0b881ad0c7e) (w 0x20403d80030bf6 0x23743c1850f035e 0x2af406380ab1466 0x1ac4422866b065a))) (q (q (w 0x97c36940bf8dca 0x17b45b385910b62 0x70417088c70b82 0x25dc11e8ac51606) (w 0x1b8c36786c3017e 0x316c4ab84ff1096 0xae4043809f0896 0x11840b88131023e)) (q (w 0x2fe063845d116a 0x237440788c71605 0x20e427480ad076a 0x2fc1a3885f07c2) (w 0x262c230832b08ce 0x6040cc830102e2 0x22d408286ed0572 0x21c0b480c70262))))))) (q (q (q (q (q (q (w 0x134c09e8744817f 0xf5c1ea850f06f6 0x1174411832d035e 0x31e55e84250b1e) (w 0x3de2f886390431 0x21142eb866b018e 0x5c462d807503f6 0x2fc18087f3033a)) (q (w 0xae4043809f033e 0x2fe45a81050dda 0x1374368840f0b01 0x1d143a7890d03c6) (w 0x1b0c0d682e3060e 0x25dc2eb86e30c72 0x4c4562823d1606 0x347c51f8744818f))) (q (q (w 0x5a62e982e1027b 0x152c0b488c70279 0x2941b4832b0776 0x2af406384610976) (w 0xc040b882b9010e 0x164026805b0262 0x1bb405f8085033a 0x1360cf88b5020a)) (q (w 0x118402cc03b11c5 0xec49e405b810e 0x20e435e403b820a 0x222c33881730412) (w 0xc940ce82150262 0x2fe046809f033e 0xec42f805502e5 0x10e201dc087017e)))) (q (q (q (w 0x21c02c40bf820a 0x31e0a68cd080b3 0x1af41e28209076d 0x1dc43bb8665074a) (w 0x31c3bf81cd0392 0xec043809f033e 0x175a09ec06d064a 0x26343db40f781ee)) (q (w 0xffc0f980f70f66 0x33c65481a51a16 0x12dc1df8797029a 0x4f424e8c730972) (w 0xc040b8809f00b2 0x16c01d80bf064a 0x20f4026806d010e 0x262c195403b80b6))) (q (q (w 0xec22c843880b7 0x2fe0a788ce8077 0x4a4230878b0c31 0x67c0a68094827b) (w 0x41404f8011013e 0x2acc42a40958252 0xc4453a87090b22 0x5a601d813d0602)) (q (w 0x1ae20ccc03b0e15 0x66453a816908ce 0x12c0bb817b04ee 0x4f40948105033a) (w 0x67c01d8095029e 0xec0948459009a 0xf0c1de856c8097 0x2fc22c8011018e))))) (q (q (q (q (w 0x4a4082813d0096 0x27c0cf804d0076 0x2c0c1838ca68023 0xbdc17a800c8077) (w 0x13600888408097 0x2ea04ac59f0b15 0x2fe0088a91013e 0x143410284dd0cc9)) (q (w 0x2b5c03a832d0c46 0x794371869f1072 0x274462f88f4827b 0x2fc0b881e5027a) (w 0x165c0cf85d70c4a 0x1184195806d1962 0x32ac0268a5308ca 0x2fe0088c6b0022))) (q (q (w 0x3264e882090191 0x165a09ec011066d 0x32665689bf0192 0x173c064855b0e39) (w 0x4f4230846508b2 0x32ac65886e11276 0x16405f8011010e 0x4f607f858e8193)) (q (w 0x2fa20a7c39302c1 0x27441bd84890262 0x21143408459029e 0x255c1ff8a5300c6) (w 0x21c4df84b9009a 0x16409e8cb3195a 0x324655809f017e 0x494054414f8022)))) (q (q (q (w 0x5ac093412580c6 0x18c0a7812502ee 0x27c0cf8a531966 0x12e40088cab009a) (w 0x164064813d010e 0x444c94059817e 0x173c19b405980b2 0x292064c011017f)) (q (w 0x2bf404f819f012e 0xcac064806d02ee 0x134008819f08ca 0x33c02c84610016) (w 0x44655801114a6 0x5fc0b5812a80b3 0x294c655819f1a0a 0x21c232804d017e))) (q (q (w 0x27c02c8cb300c6 0x25e0088a531956 0x32ac5f480bf1955 0x21c026816b14a6) (w 0x16423084650656 0x12c19b40878022 0x25c04380a1006e 0x32ac5298cb300c6)) (q (w 0x4404f819f00b2 0x460088c6b009a 0xe41b480571891 0x259c2d785851966) (w 0x56c21081590cda 0x32ac635809f033e 0x5ea025c01114a6 0x55c3e580630972)))))) (q (q (w 0x2312026c011033e 0x32cc3338153019e 0x32ac6358011013e 0x21e22c8c6a80b3) (w 0xe4c2a583bb0151 0x85c031819f010e 0xbbc175800d006e 0x32ac0258059009a)) (q (w 0x11845298c6b0022 0x20f4054404d98d6 0xbac06b800d006e 0x12e46828ba105de) (w 0x27c0cf805f055a 0x55c005804b18d6 0x32ac02c80630022 0x5f94a6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435742199822),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14429929505),(10,435608955238972837932116600709331397296138),(17,10200817688),(18,9150643533480057020530),(19,127008760782983),(20,1058472920454586482),(21,986406528108871734),(23,113811735502881),(26,6752269527285920596103),(29,4243016879569996300310),(30,1017933926738837618),(37,986406526498258977),(38,1058464120536186913),(39,770203506942501000),(40,64080706283422559432220811),(41,14698537099),(42,936862535705043083),(44,968360790565208097),(45,968390482211733654),(46,1058472920454709362),(47,7933009772288928530465),(48,66196436616743308373516302),(50,16979959863),(51,1058466873409667279),(52,507612241893141447603477659787),(55,136905036996753),(56,12214755382),(57,1139531660124422176),(71,4464571476434170953759),(72,136903090692231),(74,1121513419297931378),(79,14429511713),(86,121509995208846),(91,2028471242300673572443619741220870),(92,1139547606533513361),(93,126456119214201),(96,8338914727845095194738),(97,9335038901779036323954),(98,1139547610694770802),(99,66496823753066854348906636),(102,120410080493600),(104,1810463),(110,55009482455701102111481881),(111,9335174017465445892210),(123,63225878470689),(124,212942008510136900825406062598),(129,42041297947469305047510936610424291382),(136,8523413693780991590534),(138,284756435538827102573830602783),(141,9187397369902893514886),(142,62265509241611548006498318),(144,7600896313666168094752),(145,66499000698567076326113426),(148,10201727009),(156,50033080918045),(157,14362820694),(158,8486470661086244921458),(164,16980222140),(165,4243160996958571937803),(172,990912328974418034),(179,1441184320109928477),(183,9335169523759611019379),(184,12214255649),(185,7933054828629254725777),(190,136904701657254),(193,247613398103517339262421909510),(194,11585037213481465954335),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,10551947481162623213590),(200,1135044010798678131),(201,1049465171377447046),(202,126458200121478),(205,3800479667736824397834),(208,65893320177534707198853134),(209,6107160605),(210,851282596369686643),(212,1441184320109912089),(213,75264155630656302309892268),(220,12618090910408098897945),(221,16711868620),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,222108060123170),(232,92918531571846),(233,95117554827398),(234,99515601338502),(235,1751943688038268943),(237,61484056204830836266097729245289046050),(238,139101644169373),(239,194621209362531),(245,1324114369164140550),(246,1053962173800898758),(247,1040432130579177617),(249,8707921659766699933834),(250,8523328107241766830103),(251,55315034689386229911437448),(256,128103306305670),(257,11437526317885521584153),(263,1819512527466618890),(265,129207784399021),(266,5866771763054372855950),(269,136901412724822),(270,792311851645796979888382803993),(271,130304208887976),(275,4464634540573118095392),(284,284758551601791832739608313890),(289,792374110107909430037184716818),(290,11289920813158069854226),(291,34456525915544701768908806),(292,517972787932512298),(293,102816485367922),(294,4206249493862887456799),(295,1040418382992457758),(296,100617327632498),(297,102816350888050),(298,3772978850558844670281758849253512),(299,1441218405239021600),(300,819754100241612915),(301,968389382498607239),(307,13873626949019069382740),(308,58830449360938),(309,28991684639),(312,139102986346675),(314,9298276030114432434290),(316,136904768463029),(317,47834259308566),(318,15054155518791203438630),(325,113650464570099624745295894),(330,7018293144695921463864569297854494),(331,1040449725517078711),(337,7895918115859816964126),(338,100948663605574354273001486),(341,129206509478074),(346,1139547606466412574),(348,102265050841121),(354,3689619063158836772870),(359,9335156003616356540603),(360,139103053266977),(363,9187577556224219463794),(366,1058466322915647630),(372,3689623566208507068444),(376,7674624745370176069768),(380,76473745587108477003858034),(381,1139544861915701437),(391,1040453024387555530),(393,10551947481160811274251),(394,15839428753),(399,16617236436734158570917707665446658054),(402,716158662482206859),(404,1139531116678127770),(405,14228750536),(408,886401339703400408729478545442),(409,13208332681419567013961),(411,16912728097),(414,12027664488512367419398),(415,846849518568709254457546358856),(416,12027736550504451858438),(420,9335092951022684307570),(421,1837532977048485940),(427,968390482010357899),(433,1139538263302324423),(434,481941788937347086),(435,124258908258418),(437,16980476092),(438,968361341193633816),(441,7018337710536597867791517217341471),(443,777456570030584209828567138310),(446,12765556771658379026443),(447,13355924648407215857675),(448,4685796232327918672635962653196402),(449,12175256455500821782538),(450,262471398731836522570574807046),(451,12175328519691929477130),(454,1040449725315358862),(459,517972787999858726),(462,1053962173599563979),(467,856725236208822013031818412063),(471,24428519505),(473,15772434637),(486,391856600438267926),(487,856757880895007686586643243027),(488,2332724718724998253256490438705158),(489,1504246261309063182),(491,1504245711217672206),(492,16980467900),(493,968387731620216967),(500,43435876941838),(502,3689583020615439302662),(504,97863179329587),(506,941365585442832528),(508,1932094273424539674),(509,10670751777),(510,8080642293117458972786),(512,66496823753066854281781387),(514,2028466291749479180067838122795026),(518,62476170238403388929706536199776428066),(520,12470404365078758055954),(521,1139547609016713330),(523,118211795902578),(525,120410819158130),(527,117112149532786),(528,120410953375858),(530,118211661160562),(531,120410684416114),(532,1139539913039552719),(533,963886882650996851),(534,8043748798918967836787),(535,1035944476555141254),(546,15839387793),(547,126454307012641),(548,264949393729511753329133477906),(550,1139547608681250930),(551,188022327492678),(552,188022327492630),(553,188022327394326),(554,1540278906820018198),(556,14430077081),(566,16711999703),(567,1121523312889266344),(568,16644751512),(569,1139547060938915992),(570,819754099772031030),(571,9150553451042148909206),(574,1139477232419799072),(576,1396146123605024790),(577,139103993299132),(578,1810641),(579,1558296054712582170),(580,1558295504352788506),(581,14362787926),(582,981902925864427635),(583,1139531116342476954),(589,1349340742479983736605079160512005069875527686),(592,5866771764703640297614),(595,990912328907702387),(597,9335070435223637811314),(598,113643491673811017206792226),(600,76472675644424257424441458),(602,1139527816330846322),(604,995415378846400626),(606,139103053766856),(607,6107168797),(608,76171477279255118398775410),(609,193519348686880),(610,1414163272303001611),(611,1540294300586926150),(612,1139528917520367730),(613,12322888959833657655327),(614,1139547057784463475),(615,472934041403162658),(616,43432857034774),(618,113810124972103),(619,23623073824),(620,127007486197961),(621,23622975520),(624,194620672491619),(625,194621209395299),(626,15705333875),(627,129208120270962),(628,15705358563),(629,15436898419),(630,130307900211400),(633,2312459644815663473045341129138190),(635,136903426433228),(636,963870386419859479),(637,1139531116543623282),(638,1139547611365777615),(640,124252666609715),(641,18136064266755552825303066),(642,126457998794886),(645,1612403022720712742),(651,16980467916),(656,197919140266056),(657,197920146923592),(661,981886983817388059),(662,626472924144713527747822157938),(664,9187528000682312695886),(665,43432857034778),(666,9335174021863693795442),(667,221),(674,517972787932479526),(675,1058470170803470504),(676,1612415116274950179),(678,113260302041103),(679,8523413693780991590568),(681,24428519500),(684,136904970133677),(686,9335174026808475754610),(689,136903426154641),(690,130307833176253),(691,3210102781589172961294),(693,129757943029905),(696,1139547609620996210),(697,1139547060938956915),(698,9335174018014933221490),(699,17780452830677163919398518066245656582),(705,134705409843314),(706,121510733349021),(707,134155586912370),(708,134155586650226),(709,134154512908402),(710,311),(711,8486470661086043594866),(715,102265185058849),(716,8195009592078595304595242908794914),(717,112443752355270242096021554),(718,139104933027954),(719,136905641074802),(720,1121523313090666610),(721,139104664330354),(722,139104664068210),(723,139104597410001),(726,104576031409769848825667615),(729,28790456352),(730,76171477031510404481728626),(733,16711778457),(736,136349911810081),(737,69823399137573463825432678),(738,1040453024588947570),(739,1139545411470205136),(740,986406529988247702),(741,120410953392282),(743,139103053611165),(747,432),(748,1751918947952836614),(749,8486466158039661658246),(750,1769933346462318598),(751,1787947744971800582),(752,213311967100962),(753,34458075482583139919085586),(754,1823976541990764550),(755,1841990940500246534),(756,224856839192610),(757,3449143),(759,3514655),(760,3547451),(761,9335169523212405391475),(762,2176968032515577339926),(763,1823976542863245327),(764,13208386729564038815799),(766,11437499273196134129702),(767,3514649),(768,3547417),(769,1058472919313989746),(770,3383583),(772,10588822942266880737311),(774,995409880751382726),(775,3547423),(776,1040449725315334286),(777,986403230916870298),(778,3187043),(779,3187015),(780,1736908),(781,30831297992210755663183878),(783,986406525491798130),(784,2973999),(785,56628540162062),(786,3547439),(787,4206308038458818846738),(790,139102114128072),(791,5131994377749018893908951772061841),(793,13355929156955451023419),(796,3547447),(797,8634112156672665083962),(798,32989308665882),(799,1116992773615460380),(800,1927573629823041551),(801,1139532213974704182),(802,3689623566208439959580),(805,98968060395688),(806,2892097),(807,3547457),(808,3219805),(809,8523382168583600005267),(810,1135020357942763546),(811,3318091),(812,1824012830304206920),(813,1837523629186318408),(814,127007485927569),(815,1472695771055865862),(817,80273610948709),(819,842271545871089778),(820,409871001766641678),(821,3514703),(823,1058456975187476648),(824,32438411862042),(826,9150643486745980616818),(828,3449175),(829,3514711),(831,4746623651378161906545765124399118),(832,3514715),(833,1035908187906162790),(834,30226576990133590396829724),(835,71032472544650382047158386),(837,1747451637243011144),(839,8080583716077746520086),(840,3514721),(841,1053963273782313099),(843,1116972981198831736),(844,950361788171845811),(846,445884951620042758),(847,3449191),(848,11585073225236054728730),(849,1058470170803519626),(851,777501306705948881646967545906),(854,1445714861195280443),(855,1139531116342493384),(856,3481963),(857,463918595677175822),(858,15503794321),(860,136355884990579),(862,1053922586415644778),(863,17594266632214),(864,3416435),(865,3449203),(866,15772278989),(868,129206508986507),(870,73753072219680453824766066),(874,1135035763588194379),(875,10551929453568162258970),(876,8523328116590299766815),(877,32989308600346),(878,50032946708506),(879,1040445877024596103),(880,416),(881,420),(882,424),(883,517970588104056911),(884,9298276030116244635762),(885,1139547609620652146),(889,34458075469069042502090775),(892,986406530055766216),(894,2028389531003455741867140741021714),(899,1139547610761887858),(904,1121511768218574962),(905,684627416971264024),(907,247615513834305568113009352727),(908,14228791503),(913,1139534964968824946),(916,1837523629656104992),(921,3948067152569081397327),(924,9335038907826619105480),(926,486447589735653418),(931,1058473471284658290),(935,11437499272096421175334),(938,118211392708743),(943,465522895184270647144995823111639943692294),(946,409868250168680467),(950,819735405792378934),(952,837749804301860922),(953,14832722120),(955,927821796849270862),(956,9187527987488173162550),(957,1747451636638908488),(959,981864992377716826),(960,1441184320109936669),(961,1630431714076123171),(963,76473745587107379573063794),(965,1810637),(966,16980254908),(967,124259109585010),(969,321),(971,138548264124550),(973,71946777681972486200700469567958466566),(975,226513354956825),(978,986406526230118514),(981,1139540462795399282),(984,30226503153601753919987734),(986,6490618679009301973763125131026438),(989,1121520566459342962),(992,16926990841650492131721238),(995,1072090532096617398152890499104),(996,130306356633800),(998,8671010155020405497970),(999,61964384938171274156474513),(1000,70730278001254218887430259),(1001,391843406298734606),(1002,76473229100792413421166707),(1003,13208332681419566997559),(1006,98967590625448),(1009,27650662432),(1012,936862535235395729),(1013,1666451723256750181),(1014,1558295503815794717),(1015,50031738830877),(1016,5839044630),(1017,7637668203529170501777),(1018,1747451634826797090),(1019,56630687948822),(1021,4026990624),(1024,986399381619105906),(1028,1933393),(1031,1139547061006073971),(1032,986399382491603098),(1034,1116991675178483832),(1036,1396182411850997810),(1038,15168348274),(1044,990912325082046578),(1045,139102449696968),(1047,1121520564580032626),(1048,76472638732920062094139546),(1050,86441553801713007995387935),(1051,770202407363797126),(1052,1058459725644046478),(1053,3449209),(1054,14228791441),(1055,9187518998432672465041),(1057,2892063),(1058,428),(1059,409860003831472150),(1060,17594266599438),(1061,413),(1062,8121024568),(1063,3088695),(1064,11437526324480443850790),(1065,995383488311033992),(1066,8121122872),(1067,3481959),(1068,1058472916629209118),(1070,42041298039091981039655947453574930446),(1071,116562259992721),(1072,8043744285425212391538),(1073,16980467920),(1074,114363101986887),(1075,12322888959833724805134),(1076,10551947470165694996494),(1077,1139539912368390332),(1078,1139547610090455154),(1079,71032952232058840738758770),(1080,8043712770668483002454),(1081,1396182408629731366),(1083,7711459685072970612876),(1085,75264266383184937218597068),(1086,139103993397456),(1088,1099002568590942322),(1089,63172277740117775260721295),(1090,9335110971468507898056),(1091,3481935),(1092,3416379),(1093,6862904954082770862138),(1094,1040449725382910154),(1095,1139531116141191322),(1096,3481903),(1097,19260997664),(1098,76472675576862014193336434),(1099,1139539913509150906),(1100,76473745564589931191795826),(1101,3383607),(1102,36574286156372784414244886),(1103,8338874179505261527154),(1104,1058470171944542394),(1105,1292563332980850710),(1106,23878351220444054044270614),(1107,9335174018564756144242),(1108,98967590600871),(1109,3210048738393644548118),(1110,110025605509579662919589964),(1111,103371644007166290231484498),(1112,9335174025161289031864),(1113,9335173996571838972018),(1115,7600896314770914394139),(1116,1139547610761625714),(1118,3416411),(1119,32989308469263),(1120,113812943519879),(1121,16980246733),(1123,138550948626493),(1124,1035930179346415677),(1125,8634067138824910782578),(1126,8633787858466026315806),(1128,1139534962686836850),(1129,1139547610493157490),(1130,1810464),(1131,8634112154473641828406),(1132,8486340030308973068315),(1133,76473745587108476802629746),(1135,201),(1136,1139527267380592797),(1138,15571067080),(1139,113812741693455),(1140,1139534963089514610),(1141,3689614557359917580294),(1142,1116994974383554617),(1143,3948053620326769246214),(1144,136904701354157),(1145,1121525514194510029),(1146,1360145915297710094),(1147,1117021357562339383),(1148,1630414672786972770),(1149,136349642858551),(1150,1117021362931564587),(1151,1139531115805270173),(1152,129207784284330),(1153,1139534962821079154),(1154,129207314817231),(1155,1058466322848104590),(1156,1121520564311597170),(1157,1612345298024710199),(1159,7564079388915934544008),(1160,58827899101234),(1161,8080637785666051260531),(1162,139103993348266),(1163,9187577548526832779416),(1164,968387729405624455),(1165,8338910223695174844530),(1166,111834973357709642949214290),(1169,139104597401820),(1170,11437499269896189689875),(1171,94904883147789598147919914),(1172,936862535235281031),(1173,14942272545964605792262),(1174,76473745564587181741637746),(1175,986406529451647123),(1176,990912327095312498),(1177,14351814606019314769930),(1178,14351832620417824284678),(1179,139104060407989),(1180,136903090577553),(1181,3416427),(1182,8043748777478558138458),(1183,136904701616328),(1185,129208120082546),(1186,139102985756733),(1187,837768498281513018),(1188,810742502202261534),(1189,129757875929289),(1190,76171514168239663975899250),(1191,138554170474668),(1192,138553096110173),(1193,708177872841491411419980816416),(1194,1058466873409265803),(1195,8486470663288824971398),(1196,1116979579207491614),(1197,1837523629790265373),(1198,114363102093451),(1199,129207314800844),(1200,626446022704158281875865084041),(1201,76473745082632192691462169),(1202,118211393175753),(1203,120410617782426),(1204,1017933924591100018),(1205,968389382498336903),(1206,14942272559708702466054),(1207,1040455772025569414),(1208,32947176530036429013794822),(1209,927841589400092687),(1210,1121523315976618190),(1211,517946396431958042),(1212,136351656902713),(1213,127243907139973097386860582),(1214,139104060407869),(1215,16980476117),(1216,1139514620849135674),(1217,13356564232673705082939),(1218,1139547059865100403),(1219,9298280538115193716918),(1220,3357573164031870754841),(1221,118211594494102),(1223,75264118759690552886296783),(1224,990912328974811250),(1226,139103993135292),(1227,2028387053913787259697558139781126),(1228,1900625),(1229,1288072926284996630),(1230,136904701567183),(1231,8634067138824709456076),(1232,16926990841650492131688462),(1233,9150404802557564420126),(1234,708172432675393188987698151455),(1235,16711999696),(1236,16980467773),(1237,11807055747080574656544),(1238,12765561280206010277919),(1239,1040449725517127830),(1240,30790016974870),(1242,1414162721943052317),(1243,127008761110697),(1244,59928484413474),(1245,129208120107122),(1246,1139547610090717298),(1247,119857371365409),(1248,1058472920723677391),(1249,120960977576090),(1250,1639509283148939306),(1251,114363102478471),(1252,968389382498762887),(1253,1630427866859126826),(1254,8486466158589753508040),(1255,1950089428668399638),(1256,128653464518689),(1257,1121523315976364201),(1258,1058473471284396146),(1259,119861130453138),(1261,8560329705974331457736),(1262,1040455772629557383),(1263,139102986395821),(1264,9298280537012527595635),(1265,9335038907277064642675),(1266,8120631328),(1267,1121520566325100658),(1268,9187442435589269823671),(1269,74961333870937287085834423),(1270,1139547609687761010),(1271,1139525616300965918),(1272,891425031574011810672575840326),(1273,128653061865505),(1274,1058466323049701515),(1275,11437373169657520209951),(1276,1139531664151781490),(1279,136905037242576),(1281,70730683825120790760251596),(1282,8634058125577939419334),(1283,8486213926214093299735),(1284,1139531665762771132),(1285,1040449725516931207),(1286,129208120205426),(1287,1139544860908806301),(1288,1139539913039519931),(1289,1139539913509388494),(1290,472934040799182882),(1291,120402764980251),(1293,94909974516707936260407322),(1295,118211594018951),(1299,1017931725836279922),(1300,11807033183452638183479),(1301,127008761372873),(1306,1135043460707532914),(1307,1044962120432017577),(1308,71032915262005098922950770),(1309,9335119975369697542350),(1310,1504253408134668358),(1313,916177787583101432530488442964),(1314,129207784661197),(1315,56826413324833400894414988),(1316,198468560125986),(1317,9187537008981078949918),(1319,127008761258150),(1320,1139540462862295195),(1321,10604380193),(1322,32989040082969),(1323,16980467913),(1324,63475173277808086433841299),(1325,70729761325728686972256298),(1326,517973337956999210),(1328,13959536745),(1331,1892553),(1332,120960977158219),(1333,70730646877534465519370282),(1335,1139539912234213546),(1337,1044962122311057576),(1338,139104597278925),(1339,129208187199633),(1340,12618090908207934595091),(1341,129207784562893),(1344,1044962122311319758),(1346,69521277926230652866912298),(1347,1139547610493149365),(1348,1139547609687875765),(1349,986372986628210710),(1350,63779392733266),(1351,139102986281117),(1352,136350046027809),(1353,65894058065284569856688170),(1354,1121524962358108274),(1356,130306826453197),(1357,70730646787462470421659686),(1358,6383294111765278867592),(1359,119860794875994),(1360,409860003831472142),(1361,15772287149),(1362,896339319089276680710371368990),(1363,517972786523103285),(1364,50033617788953),(1365,1044962122311327951),(1366,1035945575999725770),(1368,981886983817609248),(1369,136351656837177),(1372,1747463182584586274),(1375,139104865837270),(1377,10551929453568162258958),(1378,517972784979566618),(1379,945853786403782712),(1383,16644677784),(1384,981884777949036573),(1387,1058460275534569670),(1389,16711811273),(1393,1116981228945211420),(1394,16644751565),(1398,86446239720617418101612558),(1400,50033148035101),(1401,13208805619307515797602),(1402,544759813907237043329574289551),(1407,11807033199946923212832),(1409,517946946456313882),(1410,8043618144497229717562),(1411,1121530463137489065),(1412,936862535436583047),(1413,63228026216470),(1416,139102852341961),(1419,1139547609688047821),(1420,136905641263312),(1422,86446239810705903323439126),(1424,6715331001493094449206),(1425,1139539913509134509),(1428,579421832554398342737652990090),(1432,4206308038458818846747),(1434,1441184319908610073),(1435,16980222097),(1441,262466865186225991416331493382),(1442,120960977551507),(1443,71032730812578762820239498),(1449,463914196288331787),(1450,1040445877024710791),(1454,1040455773166624934),(1459,25233924197),(1465,127008761258153),(1466,16712040679),(1468,6174670880),(1469,753689),(1470,655392),(1471,1712160),(1473,16711811241),(1474,1414189110893436978),(1478,1630362445917470779),(1481,136905037045961),(1482,86447494243346119557120014),(1483,14362976408),(1484,3506207),(1485,1704045),(1486,8523382168583667310797),(1489,1585317101915709472),(1494,124806650757288),(1499,109412029908191688335450154),(1500,11437499272096421175318),(1504,1053941280395296874),(1506,927840490828922958),(1507,1035941176207327271),(1510,1121523315976356008),(1514,1053944579600334891),(1515,753696),(1517,7896044219949998620695),(1519,1035926881885814886),(1520,1117019163639873575),(1521,15570952337),(1525,11437373169657520111647),(1527,11437373171306787553299),(1529,7674624745370176069774),(1531,8744693534779314937998),(1532,7504788693721075031212815026634786),(1535,8523413693231168536719),(1536,1058466322915647623),(1539,136905574113464),(1540,1117010365869400213),(1542,129207314784426),(1547,139103993389225),(1548,102264782405665),(1550,139103993299061),(1551,8043618185727237677083),(1553,58827831918618),(1554,1139531660124225561),(1555,136905037242449),(1556,1630433370859987042),(1557,13283268087715086483494),(1558,1121525515335344273),(1559,767614100285683726121861111835),(1562,61479228978963046655695383447306911778),(1564,129757875871889),(1565,16980467817),(1568,76472675473257231524511897),(1569,8080601732130087682126),(1570,113812943741073),(1571,3948013107173992423450),(1573,206716307046455),(1575,1630417421498662954),(1577,1117005969499996217),(1578,9150404814659709632569),(1579,517964540790104090),(1580,1932107468168159302),(1582,111829881506892948957519927),(1586,12765664862997775466522),(1587,1139505274328907806),(1588,927843788423381007),(1589,10604445729),(1592,9150638968851158327395),(1596,1135026965347295259),(1598,1022435325195247754),(1599,138554170097707),(1600,9150287688078612226075),(1601,1058470170803527819),(1604,74961333870937287085711431),(1605,8634116677871190278351),(1611,8671005660219421368459),(1612,1139547609620979900),(1614,8560329705974331482318),(1615,55616380669045303061651592),(1619,517946396499173398),(1620,56825306493165181198278796),(1621,10604478497),(1622,113260301500449),(1623,1139531116342124698),(1624,126454441230369),(1625,711649014735487009),(1627,343),(1629,9335169515515353694236),(1630,92487031332919954129707026),(1631,203417369329699),(1632,16711999693),(1634,199018785882147),(1637,14362001441),(1638,15503851689),(1639,923325895078453384),(1642,139103993397280),(1644,1504245711217672223),(1646,16711999520),(1647,1396146123604959254),(1648,9335151504415446753448),(1649,1121523315171066008),(1655,113812943544455),(1660,819742001720664094),(1661,8043600154838469697559),(1662,8043708259925788049435),(1664,355814609279770649),(1667,1116992773749678110),(1671,1540287703248683087),(1674,124801482539046),(1678,927827290380279867),(1679,58827899101210),(1681,5903674260600472608903),(1685,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e06a82eb02e9 0x8440068037009d 0x55c5298063010e 0x446358cab00b2) (w 0x35c43b404f833e 0xdc050839d10be 0x1441a1832a812f 0x5d403484b901ae)) (q (w 0x25c00682ef02f6 0x21c027805f00ae 0x1640ab8063009a 0x31ac008819f0096) (w 0xb7a025ca531956 0x84417e804d84b2 0xbbc5238cb302ae 0x27c0cf81d900d6))) (q (q (w 0x294c6558c6b0022 0x333c22c404b8096 0x12c0068037033e 0x21c6558a5318d6) (w 0x446358cab02ae 0xdc429404f833e 0x33c0438177001e 0x67c0278cb302a6)) (q (w 0x32ac6358011013e 0x116201bc04b14a6 0x32ac529803700da 0x4600882ff18d6) (w 0x30201bc1d50b69 0x1ec414f893d194e 0x872025c0db06da 0x3152027c84b0c92)))) (q (q (q (w 0x82439e405188ce 0x245435e82e31372 0x1c4c02887fb0f2e 0x7240e68011009e) (w 0x7543bb81bd0cc6 0x1b7402bc1d303a2 0x4409881510efe 0x146028871280b3)) (q (w 0x15bc1b787c91021 0x172420a883d062a 0x1d41f480570efe 0x1ddc0258059033a) (w 0x1dc43b681b30022 0xc040de8663039a 0x1db414f80508097 0x20740a4817280a3))) (q (q (w 0x1fec3a782e10f2e 0x7942eb863900a2 0x1a0c0ea81d103a6 0x1dc40e6804b0222) (w 0xbfc18080110eda 0xc422180d88097 0xc341708a9d02fe 0x1ac04481b30022)) (q (w 0x1782028c0090f26 0x1f9c40b862303ae 0x8cc0e187fb057a 0x20f405340578476) (w 0x27e426480510066 0xa2425c823100ae 0x6740a880110e9e 0x79404481b30226))))) (q (q (q (q (w 0xc1416240338b1a 0x79428484ef00a3 0x14202bc6e30d3e 0x4c4009805709e2) (w 0x44c0ce89190066 0xce02580890366 0x1c5401886430205 0x1dac3d187af009e)) (q (w 0x4401987a10f3a 0x6740a889190602 0x12c04481b30226 0x1f9c17083488067) (w 0x22028c37b1a3e 0x27e41f38bf3199a 0x1224028882716fa 0x211434081310022))) (q (q (w 0x6740a889190972 0xffc20b80890366 0x146089835308ba 0x347c17083491009) (w 0x117420b80510ffe 0x5440988353085a 0x2240d98113033a 0x208425c894480a3)) (q (w 0x2b14104873d1a3e 0x1443ef87fd1036 0x6cc0ce813102a2 0x15e08980891232) (w 0x12e416282e10905 0x2d1c35140598026 0x1644bb84eb040a 0x17202cc8071042)))) (q (q (q (w 0x15c02c8353085a 0x67409881510066 0x44c04489190366 0x17202bc2ff0096) (w 0x15c3d3805100e2 0x12c08980330602 0x1462ad87068067 0x1efc422837b07f1)) (q (w 0x10b422e802907fe 0x15e3db811306a6 0x1f1441e88df1055 0x227a02cc45d086e) (w 0x16419684571a2a 0x1ecc02b87bd03ca 0x67409881511232 0x1e6404481b30226))) (q (q (w 0x243c1cf40598602 0xcb40108a9b0d46 0x79402c842d09d6 0x1e643d980570f7a) (w 0x67409881510066 0x12c04481131232 0xce17f83010366 0xcac03683bf02ed)) (q (w 0x20f418a856f06de 0x15e20c80bd0097 0x5340d9800712ae 0x1660868215011a) (w 0xcc0a681b300ad 0x11dc41e89a680af 0x15ba02fc0cf01a6 0x11040bc81a50d9a)))))) (q (q (q (q (q (w 0x32c441804b087e 0xbfc18081b300be 0x15c086814d042a 0x1002019c03300b2) (w 0x6cc05281b3090a 0xc940828063010a 0xc043b140338066 0xb1c11e81430f52)) (q (w 0x275a025c207098a 0x23dc56340578022 0x1ea44138413104a 0x2ca202cc9d10602) (w 0x95402c405f86a2 0x54402b830105fe 0x6b43a2819f1a46 0x274408087050062))) (q (q (w 0x17c36f405793e6 0xc1c3a74059800a 0x7942eb8b030c72 0x3ac202405f9036) (w 0x17c02c87e10076 0x5443ff80570812 0x1e240448d230262 0x1efc18087a91016)) (q (w 0x1c140d6874505fe 0x67c0088ccb13e6 0x78c475403b93a2 0x18e418589b1051a) (w 0xc043d4880b0bae 0x36c01f82ff0f7e 0x1c140d68745064a 0xee01d86bd13a2)))) (q (q (q (w 0x5e41e0843f0c31 0xfe0a680cf1952 0x15bc13981ff001d 0x88404c809b193e) (w 0x159404e856c80af 0xfc02b80c710a6 0x1d1401d80fb0942 0x27444f98705035a)) (q (w 0x4244b5403b833e 0x15e38b8846807f 0x17e57883c90fd9 0x1482031c2e104ad) (w 0x1512034c6590d52 0xe0a035c0190036 0x1241344085862e 0x8f41474087808e))) (q (q (w 0x2663fb87fc812f 0x1f5c147823107e1 0x11f45eb409b83ca 0x27e307899a813b) (w 0x1142050c4e71425 0x20ec2f586790516 0x2e6408a8c588153 0x2fe10685d8817b)) (q (w 0x6c02083ad0ebd 0x21245eb867b06ba 0x2df442287f10d7e 0x31e585877d0ff2) (w 0x2df43ed8775016d 0x10400d83cd17ae 0x19ec22886bf1092 0x279a00dc7f1108a))))) (q (q (q (q (w 0x192400a40b78836 0x1a2a064c5ff0bde 0x131c1ae833f0c2e 0x21145eb8b7d0cf6) (w 0x1d5c373875a8197 0x1aca069c7590ec2 0xf4403c818b0092 0x221c51e83eb1a1e)) (q (w 0x2df4077860f0cf2 0x175c37186e517ae 0x1eda06cc3350fee 0x15f42bd823d0812) (w 0x16fc427874e81f7 0x3c404b41018a3a 0x40e07883cc812f 0x1f12086c7950179))) (q (q (w 0x44e40287af106a 0x4560e081bf045d 0x2962092c7eb0195 0x109c12880fd02aa) (w 0x4ae3048ac2824f 0x91a0a4c7c70bad 0x1a6a0a6c263057e 0x204a0a7c4e30bce)) (q (w 0xf2c243415796ce 0xaa40d4416196f2 0x1d14251889282d3 0x24ec444867f0002) (w 0x2bb430588910c0e 0x151a000c1811956 0xffc4db8375004a 0x25441b98381090e)))) (q (q (q (w 0x17401480a10982 0x14ac27f800109ce 0x32ac5768607117a 0x305c40a40018302) (w 0x5ae1ec82f505ee 0x5ce47689e50f85 0x24dc5d64175828e 0x1c5c3cc4177951e)) (q (w 0x22b4405417b8f72 0x19a20ccc6b709de 0xdec12f88ef003e 0x15843df89471526) (w 0x15b44318ccd0aa2 0xf9c5ca87b9078e 0x2c744348141054a 0x17bc1e381810a66))) (q (q (w 0x69604188450cd6 0x13845468c1d066d 0x12744e885e70d36 0x26b42d6837d01de) (w 0x165c20483cf031e 0x13fc0d280111996 0x17bc0c086e1117a 0x20c08a88450cf6)) (q (w 0x7aa0c7c5d70c4a 0x14842c982e3044e 0x1aac32d85e10c3a 0x742f385d90bba) (w 0xe1c00f8cd88353 0xb042cc86570bca 0x6a447a81ad845e 0x14cc58e8143027e))))))) (q (q (q (q (q (q (w 0x1edc40184c307d2 0x4540c787f9137e 0x19ac34886250106 0x21142eb86c10bde) (w 0xf1c27f81810dc2 0xdec3b285d8831f 0xc4c3d187a90ef6 0x6620d7c8450bde)) (q (w 0x130c0d780571266 0x1a445d18161093e 0x1fc35f83130f06 0x58642285ef0316) (w 0x27420ccc4b511c1 0x332c1e380a1188e 0x51c19b81810022 0x63c0c081a50b2e))) (q (q (w 0x6be15089e4834b 0x249c04741bd8f42 0x22240de827f0412 0x13fc05087ff0dc2) (w 0x1edc3fc877d078e 0x6940c089bf1006 0x63e0d28805031e 0x7742e786b91245)) (q (w 0x153461c81a30e76 0x15540c087b31542 0x1bdc32e8980834b 0x6f60d1873707b2) (w 0x3a46328cbf0709 0x184409d840918ae 0x36c03a807700fa 0x211c55086810d82)))) (q (q (q (w 0x6f40a388450dc2 0x6960c781a50a72 0x90411b85f7039d 0x175c55085f1030a) (w 0x1f6c3ba87b30fc2 0xfdc64541bd831e 0x72405e813a8393 0x6f43dc876f0dee)) (q (w 0x49409d40bd834a 0x1b0406d80750c22 0x13fc37088471542 0x6f40c780bd024b) (w 0x26ac3ce40bd834a 0x1dcc18741a58fca 0x15da0dec7d514ae 0x211c550897701da))) (q (q (w 0x1ecc67e87e10f3a 0x74e0c087db0eea 0x19020fdc18f0fcd 0x4943e241ff8d22) (w 0x2f605e81fb031e 0x118422c871915ad 0x16cc32041258e5a 0x439d8d1d0946)) (q (w 0x60467e87b3017a 0xb840ff4001831e 0xf9c3c6811d09b6 0x4746668bc4823b) (w 0x33f40008a8f13f2 0x1ecc25c827f0302 0x18aa000c18f017a 0x98c122811d8bee))))) (q (q (q (q (w 0x308c68f80e903ff 0x409d88471542 0x33f43d9877504fe 0x2f405087e10302) (w 0xd2409d4001831e 0x17d417080f1096a 0x1e7462981210ff6 0x63c3d980bd0002)) (q (w 0x4862948a368003 0x84654789f9128d 0x197455884d7093a 0x85642286910dee) (w 0x173a10bc89710d5 0x2f410a42199622 0x88c4bf42158002 0xfbc38c878d112a))) (q (q (w 0x8860e38b5c843b 0x17144dd821d1915 0x8761a681211622 0x218c27383f3042d) (w 0x89e3068a04842f 0x1a7212ac8c31409 0x308c68f826904c6 0x1fba12cc7450412)) (q (w 0xf841ba82590456 0x51c550807500ee 0x51c45580e901de 0x85c12a832d0276) (w 0x2f40008215043a 0x2a3c666886084b3 0x9541a2825903ba 0x410b821d11aa)))) (q (q (q (w 0x347c3824259817a 0x168c46a85d105c2 0x51c12c83f70e32 0x2f40008217042a) (w 0x8560c083028003 0x7ee0fd80018002 0x347a12cc0010f89 0x1e54611876503fe)) (q (w 0xfdc1f08375028e 0x9fc27980750e16 0x26ec12c882709fe 0x85405e800103f6) (w 0x6f40e486fe8003 0x72654f8862817b 0xf8c0f0807511e9 0x26d425441fb8a36))) (q (q (w 0xa6430e82310ca2 0xa9c22481e103d6 0x27940ffc27f0536 0x7ec196844f0806) (w 0xeb406d80e901de 0xfdc5eb8b7d018e 0x18942f886ff0cf6 0x13943ff85d7108a)) (q (w 0x13fc05e813b0392 0x200c3db87f90efa 0x2f60c780010fb2 0x3a4077843103fd) (w 0xcb4229844f01b6 0x12741d6825500e6 0x19ec1fb8bd716fa 0x175c42285f10dfe)))))) (q (q (q (q (q (w 0x87410b813b0ffe 0x1fe43be84ff017a 0x43ec88030f6e 0x60008805031e) (w 0x2d7455581e10201 0x31e1b084ac817b 0x32b2000c0010429 0x5dc2f941018302)) (q (w 0x69c00041778aaa 0x63e49985e08003 0x50c09f81a90359 0x45442488450cd6) (w 0xfa429985d70c4a 0x1c2438081ad8986 0x1b0437b854d0df6 0x60442586e10d1a))) (q (q (w 0x429c847909fe 0xbec21d848e8393 0x26141ec8a570656 0x1ecc29981310f8a) (w 0x1d240b5882c842f 0x8763f28533026e 0x125c09888bf0315 0x248c2e9843b05c2)) (q (w 0x155461c84bd0656 0x9562eb860f130a 0x1a343f388170359 0x20c3f341ad9096) (w 0x87412a81ad04b3 0x72437086c1042e 0x14e4000847909fe 0x23c49a8ab8835b)))) (q (q (q (w 0x1b3c3128157022a 0x14cc42585d701de 0x2047c083079a 0x15b20d6c1ad141a) (w 0x2a20e4c5550852 0x2dfc033421781e2 0x69c00081ad11aa 0x40e08187ac835b)) (q (w 0x1eb43a4823d1369 0x1be44cf421d8f86 0x9562728a2b130a 0x13d4277831d1485) (w 0x4fc00181a90ce6 0x4541f4801d0286 0x20c26888f50a66 0x1b0c425868d0986))) (q (q (w 0x112c2eb86250dc6 0x1f9c413882d0f8a 0x423c84ff04aa 0x1f4200ec1ad01a2) (w 0x23c3e241a9930a 0x4ec0d487e7105a 0x6b400084ff003a 0x347a00ec1a701a2)) (q (w 0x14fc098855112fa 0x2d1420e8375091e 0x7ec1a284bd0656 0x278c47e870907ee) (w 0x175c31288250f86 0x13944ee86970ca6 0x1b8449d882d00a6 0x153a068c1ad0002))))) (q (q (q (q (w 0x265a0d4caab0a52 0x1b5c56181430032 0x17ac0d4813b012e 0x1eb442286e30bde) (w 0x204c3c887c301a2 0x212200cc1ad09ca 0x17dc477809781de 0xa9c4dc81cf0a7e)) (q (w 0x2ac5a2807306ea 0x16e41b0806881a3 0x4ec06887c480d3 0x2df4329849d075a) (w 0x1dbc3df877117ae 0x13944ee80530f72 0x2d7432981c684ab 0x176212ec9dd00a6))) (q (q (w 0x178402585f7012e 0x1af40558305039e 0x27742eb85f10f12 0x3312025c2a709ca) (w 0x100c24981ff06ea 0x113c06d80ef07fe 0x7ec1968a790fe2 0x11e427f80730096)) (q (w 0x17c4312805309ca 0x24ec422867b0bae 0x1122025c49d0dc2 0x1a1204bc2a70c36) (w 0x1e042df80ab86c2 0x1e5404b41ff875a 0x3bc20181ff04e7 0xcb453c87f1089e)))) (q (q (q (w 0xeb4025882703f6 0x2df426b815707ce 0x1894327847909fe 0x212c367868d0bae) (w 0x95413f88450cf6 0x4ec00c86e11276 0x6b4272801d04ba 0x1654267404b8002)) (q (w 0x23b45be8855109a 0x2f20ffc4ff0ede 0x1c205ec0710542 0x139405e813b042e) (w 0x6402581ff0dc6 0x2a2a00cc01d035a 0x69c00c401d8262 0xdd45db8c228033))) (q (q (w 0x82424786af0262 0x322442e404b87fe 0xa5c25e80831196 0x12cc53440bd8842) (w 0x24ec47e87490a82 0x14cc3708131026e 0x20943e184dd105a 0x6b40c08a910fca)) (q (w 0x12cc54741ff8002 0x240c09b88150e92 0x7fc4db882d0a66 0x60454880010032) (w 0x26ba0ffc7e50f86 0x14c210825d18fa 0x1d431088f4842f 0xdd41f181e10a82)))))))) (q (q (q (q (q (q (q (w 0x149c26c83f30a32 0x143c2b54255868a 0xfdc5c683dd0aa2 0x1b8438483751276) (w 0x1f0c26e88fd04d2 0x1a5a12ec1ad104a 0x974029896913ba 0x7fe00c800103fe)) (q (w 0x4dc172850302cd 0x15b212ec84b0c92 0x12cc13bca3b0962 0x9743a4882d0842) (w 0xa5e59b80c28517 0x414581030275 0x1f0c0c08a910032 0x40e3f281ff0f5a))) (q (q (w 0x1afc24e813102b1 0x10844d780db17ae 0x1afa152c0010517 0xab6078801d803a) (w 0x43d682a50276 0x60454881ff0206 0x12940c141038032 0x4cc09a80ef07d6)) (q (w 0x13445be8bd707d2 0x2f409d80830a66 0x6400087370f8a 0x6b43d9876f0f72) (w 0x135c04f869483ff 0x14a41b18120813f 0x1f1425988cb0422 0x6b4000801903fe)))) (q (q (q (w 0x1a4c0e686e88243 0x27a0ffc8cb1052 0x12742c2898b01b6 0x108450580bd03fe) (w 0x1e94085870c813f 0x1fec09881370552 0x405e88c70a66 0x4840818019035a)) (q (w 0x42e68e8d1e817b 0x2f40ffc7e1116e 0x2f609081ad0302 0xa9642587e302b1) (w 0x6b405e809f1886 0x6400084211416 0x2f627f808e813f 0x7fe0d6818103fe))) (q (q (w 0x48404f80bd0275 0xf9c66640bd8206 0x2f45be8bc50553 0x7fc25989f9151e) (w 0x40c090809f0276 0x1f9a05ec0010032 0x48427f80bd011e 0x69c081809f0276)) (q (w 0x27e076818c811f 0x1622047c08f0429 0x1b7c37b40bd89ba 0x1ee402980d10ee2) (w 0x12741d687c50ede 0x2df45eb893b07ce 0x1efc10b813b0dc2 0xa642888be281a3))))) (q (q (q (q (w 0x1af44b4825101fa 0x14c39387050dbe 0x4540c38c228243 0xa6c09080970386) (w 0x9fc27f8c2500e6 0x3bc07485d70c4a 0x13fc139882680e7 0x10d4055409784fe)) (q (w 0x25c42a884d02ce 0x7407480ef00e6 0xf9c24e83ad02ae 0x2df45eb86490d9e) (w 0x6b406884791096 0x23c00082170276 0x32ca039c0190206 0x31ac655802f024e))) (q (q (w 0x14c00c818100e6 0x272000c001011e 0xa8404e401991da 0x15842d28c5480e7) (w 0x852047c5d30ba2 0x168c47040018002 0xb8417285d10e6a 0x45449a85e0812f)) (q (w 0x9640c640ab8316 0x1eca068c8450bde 0x42a081c7b7074e 0x176435b410b8a66) (w 0x2ec45687650026 0x18ec5d1837b0626 0x1ecc3e187bf0f32 0x212c34687b70ede)))) (q (q (q (w 0x2692090c8450bde 0x29aa093c8450bde 0x8242b68551150a 0x284c0938b7d07ce) (w 0x24ec090800109d6 0x42758a130dc2 0x49e27585f28243 0x4c406641678002)) (q (w 0x2ec00283a10a66 0x3363d987c30f32 0x130c20681e70935 0x1d243a0820911ea) (w 0x50c1f481150e8a 0x14cc04188d9026e 0x1b3c34680010302 0x6b62eb86251096))) (q (q (w 0x6043f088b70215 0x3340d6c1ad0217 0x4090898502ce 0x209455385e083cf) (w 0x7c05d85d91026 0xdd41d08cd9000a 0x4c40a1813f0932 0x211433584d10a66)) (q (w 0x7fe37186c3197e 0x82426f891d14b9 0x1b0c0ff87e10fbe 0x12cc4cf83ff0dc6) (w 0x26140b380cd03ce 0x1bf20f3c0010242 0xb842a88a5d0582 0x8dc2c885d10b9a)))))) (q (q (q (q (q (w 0xffc2c0857b0482 0x235c0d684b3133e 0x1e9c3d1876b0f52 0x1b8c36180cd03ce) (w 0x4090898502ce 0x4863c989aa819b 0x15cc50941678f86 0x15a0d6c00109d6)) (q (w 0x34740e0873f0e82 0x40c350897704ba 0x17c442286810a56 0x19144d841038bae) (w 0x1f0c476817b04ae 0x1edc3dc876f0f66 0x5b4425864904fe 0x51c0b041038206))) (q (q (w 0x1f620b0c8450d02 0x20c1b2417b83a6 0x9fc0b087fd0ffe 0x24ec13f810302f6) (w 0x1f0a081c0010dc2 0xfb20b0c27f0032 0xb8c0f4837f01ce 0x95c43984df0bea)) (q (w 0x1d1439887410c7e 0x192413f821d0e86 0x17c437185eb1096 0x5ee12e823d0bae) (w 0x95c47b84df103d 0x16442e882e10ff6 0x267c1ff85810afe 0x1b8c361884b0c92)))) (q (q (q (w 0x12cc0bd873a83a7 0x58411e825d03a6 0x1b8449d8103130a 0x33600080cd035a) (w 0x13ac081ca7b0a2d 0xe8a0b0c0cd0002 0x1d5467789cd1186 0x2ec00286f707ee)) (q (w 0x23b44f2417b8f86 0x30a42b6417b82f6 0xfdc3aa8cef139a 0x1efc3e180bb0dee) (w 0x74e4b28738835b 0x1b8449d81ad0031 0x33400087c30c76 0x1d944b841ad82c2))) (q (q (w 0x2a8400b82690a76 0x2dfc1f041e7908e 0x24ec0f3837503d3 0x79e37086dd00ea) (w 0x20940a38aa109be 0x7fe0008803103e 0x230431683a303d1 0x21a437f41e9800a)) (q (w 0x17bc0f480750116 0x40ff80bb108a 0x85e0d68161019a 0x1ea446b81e70341) (w 0x60410b87a1183e 0x6b40b080cd0002 0x17c411e81848343 0x6bc0ff41858bae))))) (q (q (q (q (w 0x6b40d08161019a 0x209447e82688343 0x4dc65d8498835f 0x2144f841e78262) (w 0xf943528661065a 0x1d402285d90bbe 0x1afc0c580ef01d2 0xdd40e9813b03ce)) (q (w 0x1e444098479078e 0x1b8c34f88450bde 0x207c41284df035e 0x2f02042c9850002) (w 0x7740db80d7006a 0x113c39383ff0246 0x15b4196879f0ac2 0xf8c415813b097a))) (q (q (w 0xfdc3aa808b19de 0x1ea405d80070e0a 0x211433d884b0302 0x4c3cf80f88247) (w 0x634038844b0176 0x1c6441883e300ea 0x4c40a1813f0652 0x331442285ef1096)) (q (w 0x74e1ed80ba835f 0x26d40b4824101f1 0x1cd4259880e83ff 0x14ec106855103fe) (w 0x1d40e988d704d2 0x6bc35f818b002e 0x17bc42586490896 0x33142eb85f1108a)))) (q (q (q (w 0x178405f853e835f 0xa9c07780e91372 0xeb40ab809d003a 0x6bc09d8b7d09ae) (w 0x212c367868d198a 0x2ec3b640bf8246 0xf9c24e89c7168a 0x2fc1ba8b7d09ae)) (q (w 0x1cc425868d00a6 0x21400086e11276 0x3340b081ad0342 0x24d43fc85e0810b) (w 0xea45a140bf828e 0x5c62b8d2b01d2 0x58659a80f8819b 0x5820d0c0850f89))) (q (q (w 0x50c09f80ab0d66 0x344299808306ea 0x13ac40b87950d46 0x9fc31288450bde) (w 0x2ec0098821000a 0x1f9c42586490bae 0x8f440c4161905a 0x58441688210f5e)) (q (w 0x21437185eb0342 0x10c0c741618002 0x1ebc12b8a1b05c6 0x43403a813b03a6) (w 0x205c3ca8b95108e 0x19240c0880518f2 0x17c442285ef1096 0x20b43e288a10bae))))))) (q (q (q (q (q (q (w 0x584042800109d6 0x24d435b85528087 0xfdc4e3410d8a66 0xeac1ba810d0fce) (w 0x31fc5c682690e16 0x137c3ca80bb0026 0x1b8449d8821104e 0x61433b8410821b)) (q (w 0xb8c07384330bd2 0x26c44fb85810afa 0x1ebc11e82a104ae 0x193c31c86c3021a) (w 0x209c2eb84df0dc6 0x208441688170f2a 0x404280430f8a 0x2160cd84488087))) (q (q (w 0x1b2c2cd82bd1389 0x1b0c17185e90d76 0x137c3fd810d8dc6 0x2c411b86fc82c3) (w 0x7ca0c2c6bf0c7a 0x2cdc1ec8445073e 0x2ec00286f70343 0x19242aa89ab0f32)) (q (w 0x6b63e18c791096 0x4c0d7c5e70e51 0x1ee43d981750176 0x5040a287c30ede) (w 0x1f0c0bd80010f6e 0x40d68c790002 0x140d086fe82eb 0x15544d58c1f0176)))) (q (q (q (w 0x1f1a0bdc84b0c92 0x82404180ab05c6 0x189413f80bb0026 0x6840398c1e8343) (w 0x21142f785d70ff2 0x6860a3817b0ffe 0x2ec0f4808b0dfd 0x3b405f408b9006)) (q (w 0xa8412b85f505c6 0x212c32481470efa 0x6840458cfc817f 0x2fc60f818102f6) (w 0x5d463c81471006 0x24a2045c0430002 0x132c22787b3065a 0x5641ff83750276))) (q (q (w 0xf9c37b84970932 0x2ec26b8b7d093a 0x19ac425868d0f7a 0x10c00c88450cf6) (w 0x663e280010f86 0x1f9441e8c451055 0x19ac40f84cb0e12 0x1c641f140bf908a)) (q (w 0x2a3c05f881482eb 0x106c09d84b313f2 0xdd42598caf02b2 0x4c441681e70e92) (w 0x26ac27440bf826e 0x2aa0bdc02b0182 0x1a1421a8855054e 0x125c1ff844f06ba))))) (q (q (q (q (w 0x12741d6818701de 0x2df426b81571516 0x4dc23c82a50276 0x17bc42586cf0d1a) (w 0x175c31288450cf6 0x22c0988019017e 0x225a045c0010086 0x155449185d30b06)) (q (w 0x99c28f868a817f 0xc2ec84310d8e 0xdd43b284870912 0x1dc37b83f707c2) (w 0x1dbc3dc818118d2 0x1d4340884b0d9e 0x21142f7818b002e 0x1f0c3db87bd0d7e))) (q (q (w 0x686000808b0086 0x145a0d6c5330fc9 0xd0c41541e78556 0x1c8c38c81ed03ff) (w 0x6b40f381ed89d2 0x205406b8034841b 0x2a3c0db83590656 0x1a2c3a4835b13f2)) (q (w 0xf8c5eb81a3093a 0x1cac2ec83f71186 0x1d403b87e50e12 0x14cc00b80e301d2) (w 0x83409d86bf1542 0x35e40187911026 0x6b40ba871903fd 0x1cac2308aa100ea)))) (q (q (q (w 0x3c409d88031312 0x20b406b87ad0d7e 0x68404580430002 0x7cc002842e81af) (w 0x15b419583b113d6 0x248c2e98a570b46 0x1625c8555017e 0x1dc17180b10109)) (q (w 0x1dd40c58d1f1846 0x17bc3ef87e10fb6 0x21642286bf0a66 0x2f5c26d8333063d) (w 0x1f643ed87750316 0x1a7c07780e90fbe 0x1afc299868d0bde 0x4ec42588450dc6))) (q (q (w 0x214509800509ba 0x21640484da800b 0x7a405d40bf8aaa 0x17bc0c58075017e) (w 0x1442588450d1a 0x35c0008043042a 0x189a002c08b0342 0x74c32a40bf85c6)) (q (w 0x6dc01880a6835b 0x254c26d870b07ce 0x68c3a581ad0276 0x2a8403a81810176) (w 0x17bc425868d100a 0x22c0d080d7108a 0x1f9a06bc0050002 0x20143ca881700ae)))))) (q (q (q (q (q (w 0x1b401c832a80af 0x15c42f80a5014e 0x1cb43858461036e 0x974070813b0e96) (w 0x17bc06b87af0226 0x2a8442286bf00ea 0x6840458005100a 0x168c584882a800b)) (q (w 0x25a42c3877100af 0x7241f084e90922 0x31a437b805307ee 0x17bc0c580750302) (w 0x43e28019108a 0x6602180050116 0x10844c584bd04ed 0x27415381ce814b))) (q (q (w 0x29409d80e90bee 0x1f943ed87750316 0x1afc29985ef01b6 0x72c01e40a5908a) (w 0x25a4029842104b6 0x347c3158cbc81af 0x1e4441285f71846 0x308c05f8d1e8227)) (q (w 0x212c367812302ae 0x21142f7818b0226 0x35c09d86bf01d2 0x2fe13f81c909d2) (w 0xd9c2c380570395 0x29605f80a480af 0x8c401682750531 0x209c4b48c230f2e)))) (q (q (q (w 0xfdc16e83e309d2 0x20c3f3870b00a6 0x17bc06d818b00ea 0x6405288450d7e) (w 0x1404580430002 0x3c40bd813a8033 0x10c00087c30f32 0x16c1c784e8805b)) (q (w 0x118421080c11322 0x1d2409d872b0966 0x1eb412e80f101c2 0x10c40c140a581b6) (w 0x314c45780790986 0x23a03cc4d70302 0x1bf41708097188a 0x12741d682a700f2))) (q (q (w 0x1bd45be84d7013a 0x1b5c07487a30ed6 0x19ec346817b0276 0x21142f7818b002e) (w 0x212c324802d014a 0x1400c808b0d7e 0x116200bc0010086 0x3044c584e90d0e)) (q (w 0x1d2c09d872d0842 0x1ebc12e80f101c2 0x1afc06d80170f8a 0x22c02180010032) (w 0xff44314001800a 0x5e1f38066800b 0x6626b84db093a 0xb6122811d0315))))) (q (q (q (q (w 0x62a021c5a31245 0x4c434740679126 0x185434540798312 0xffc687813a8117) (w 0x2962598caf02b2 0x205fc37b0d65 0xabc3174001834e 0x258407e8c41025e)) (q (w 0xbc6598155019e 0x294c6558c6b033e 0x155c0dd40e980a6 0x208ec9ff0227) (w 0x16a441e412399ba 0x4be2aa887d0b4e 0x269c41e845f1939 0xecc4a141558a4a))) (q (q (w 0x1fc04f417b89ce 0x27e19c8cd880ff 0xc4c45686b70bb2 0x17bc335893b1746) (w 0xdec37087650d1a 0x18ec3df884b108a 0x60e3b787bd0f66 0x137c49d810d0309)) (q (w 0x1dd43f081858dc2 0x42db87df0fb6 0x60c0a385330343 0x19520c1c4eb1426) (w 0x60e0c187c5028e 0x127449184e90a69 0x68e2ce80df17ae 0x68c32a41ad8f8a)))) (q (q (q (w 0x48c0c181ad028e 0xfa44dc41478002 0x20c5c28b8d046e 0x137c08685d70be2) (w 0x16dc4028a130ffe 0x1f643fc877d0f6e 0x1b8449d87fd09d6 0x60e0a381230002)) (q (w 0x2bb42dd84b714e9 0x2114041871f0bde 0x37c09d809901c6 0x15b204cc7d90b3a) (w 0x43c2c741138226 0x60c04c8804821f 0x2660008123028e 0x24fa028c0510375))) (q (q (w 0xe3c0dd412388c6 0x182091c1230932 0x149422b81479332 0x60e29284e50a26) (w 0x16743758b0708dd 0x12142b741a38b42 0xf9c08e41ad8a4a 0x20c0c5860f04d6)) (q (w 0x60a08ec1230262 0x25d208ec11d0106 0x48e2928cd509ca 0x13940c885590355) (w 0x26408e812312ea 0x48c3f3411d8002 0x476000811d08da 0x182091c4630979))))))))) (q (q (q (q (q (q (q (q (w 0x6ec0418a99184e 0x250a0c1c0010842 0x274c4848547071e 0xacc603419189ce) (w 0x276c1958583172e 0x20c0d681471196 0x453381910a4a 0x51e04c811d0306)) (q (w 0x4740a381a30fcd 0x12f208ec0990002 0x9944dc414795b6 0xdd42bd85810a76) (w 0x51c24b849907fe 0x20f443187bf0c76 0x1b8c361876f0b96 0x51c06c813a828f))) (q (q (w 0x14cc1f481310dee 0x1dbc3dc818118d2 0x1b8449d87c50f7a 0x225c1ec40d98002) (w 0x60446c8066828f 0x48e091800080cf 0xb844648c9911c1 0x2dec18e84a88307)) (q (w 0x179c07c86890f6a 0x12641ba8cd9003e 0x4dc0a1813f022a 0x192433586250262) (w 0x175c29984d107d2 0x112c091884b108a 0x20c06c827f08f2 0x206c0f588f48247)))) (q (q (q (w 0x235424c83750d66 0x3bc2a485dd0c3a 0x18940988143027e 0x175c29984d10d3e) (w 0x51c091813b0dc6 0x364275827f0106 0x4c43c589c281b3 0x118c22f832b0a66)) (q (w 0x1aca091c0990002 0x208424e813794d2 0x14cc098813f97ae 0x364091813b0106) (w 0x19a06cc11d0132 0x6ea033c49d0966 0x437d87e7166e 0x2404298856e8247))) (q (q (w 0x11a43f08205107a 0x8dc1718b850586 0x38c055871b04be 0x17bc3d9884901de) (w 0x175c2f88625108a 0x3be00087db0df6 0x51c0d081870035 0x3bc3f387b309d6)) (q (w 0x36427581230276 0x45c08d40d9823a 0x1084077c7a512ce 0x267c1da8b18822f) (w 0x1a3426b849d1322 0x45c098818b0c0a 0xf9c08984e91102 0x604210810f00c2))))) (q (q (q (q (w 0x1f1425785ba822f 0xdd45ed81310932 0x4ec35987f70a66 0x20c0c087bd022e) (w 0x10840c080ee822f 0x44e1f3811281df 0xd9c1188c7f0591 0x10842b8811309d2)) (q (w 0x4c40c586071112 0x1084087806101de 0x234a030c1170106 0xbd429788db0562) (w 0x13a446582f9114e 0x167406280670ba2 0x19c46a813680cf 0x4ec2998131027e))) (q (q (w 0x474000808300c2 0x1f9a030c09901b2 0x14b2033c0010ae2 0x15d4459846b0562) (w 0x42c48489bd0172 0x43d980c509d2 0x36403386fb0fce 0x18608e80610132)) (q (w 0x149409784e502a9 0x186030821480cf 0x88204cc1f11151 0x239c5be40d9839a) (w 0x1e2077c6d91092 0x117c2e140799086 0x1e400c410b89fe 0x42406c4019872a)))) (q (q (q (w 0x2b944a1407981fe 0x2704479895e81b3 0x13445e3828e81ff 0x44e0e2814e821f) (w 0x17bc05882630059 0x21146118d1f0d7e 0x45e29784ec805b 0x3b4073865f0679)) (q (w 0x8d4477411b81e2 0x2124147807d047e 0x91a08ec6e30bd6 0x1f4147828d04c2) (w 0x83a020c04103ca 0x61c31180470bca 0x632023c0e701da 0x183c31c81890082))) (q (q (w 0xe241dc89908083 0xe6c4894123973a 0x9ea005c00b02be 0x2fbc08980f30136) (w 0x79419a87d716a6 0x1a7c2eb86390a72 0xda44a5409b8dc6 0x9a42a883750d5e)) (q (w 0x108426e84e9171a 0x1b8449d82090182 0x42e231810a8227 0x4de43686991379) (w 0x2df424e801712a1 0x5e422869109ae 0x4fe39681b91009 0x64a0a1c0111995)))))) (q (q (q (q (q (w 0x139a010c0a70042 0x294a053c4dd18ba 0xb440218555062a 0x49c42586491356) (w 0x43b480010ece 0x1441e88628087 0x1422002c5550f56 0x2f84371869f1876)) (q (w 0x9fc0908127903e 0x21f20a7c14709ba 0x164428e8923090a 0x218a0aac855109a) (w 0x4455f415f87ee 0x138c485414f829e 0x17a43a7832d0d36 0x18e434f82e307c6))) (q (q (w 0x1b8c3fd83f7011a 0x20840f2870b0bae 0xa843e28795102e 0x6060a780430a72) (w 0x21cc24580f311d5 0x2d4c0f28033051a 0x1f9c40b88210e16 0x175c3fd8639118e)) (q (w 0x53c021827f0f8a 0x188a0c0c1810542 0x4c4160819d00ea 0x19c415e82c48313) (w 0xa3406d80f30312 0x7942eb863910e6 0x67c3e288171042 0xb120c8c2a10286)))) (q (q (q (w 0x62606d80f30312 0x18e40f28873051a 0x6420c9c2a10bae 0x10e0218181029e) (w 0x18e414681890511 0x20b20c0c30b0bae 0xa22021c14f0086 0x15c425c414f8a02)) (q (w 0x9fc181405180a2 0x13d4277857c8313 0xa6c4b180228323 0x8e0a188d30b76) (w 0x6020d0c1310fe5 0x6060a1819f03ca 0x68e410809b0fcd 0x6ae27581030f89))) (q (q (w 0x3cc2ec82070295 0x1cb4233848b17de 0x1d3c14787f5053e 0x1e54410880503ca) (w 0x6442eb863904fe 0x52e37186c3047a 0x13ac08181ab1142 0x150c1f041ad8086)) (q (w 0xfdc046844505ae 0x145c27b870b0b3e 0x62402182ab04fe 0x3944e741ad835a) (w 0x4fc396867d053e 0x4fe52285ba81cb 0x1fd20dcca770b75 0x1acc3a78bef03ae))))) (q (q (q (q (w 0x1f9c3ca882103ca 0x175c31c823d0322 0xdd43e286e30d86 0x6ec245800b0d46) (w 0x6b4021827f148a 0x2e0c484eb028e 0x10c005814b0f89 0x259a005c4eb028e)) (q (w 0xcb422e81bb032e 0x30421084dd1216 0x9fc18186e30d3e 0xecc0dd414b9042) (w 0x1d2c019870a832f 0x65c26e890b00be 0x1a043f38821100a 0x144371869f108a))) (q (q (w 0x1440a583030f8a 0x10c0d6800b04fe 0x52e0d187c480bf 0x17c245800b035a) (w 0x14dc383405f84fe 0x2c021805f0aaa 0x1ef43eb87b280bf 0x4bc29785ce832f)) (q (w 0x6020d1c703088e 0x65c0d1809b0fb6 0x1c1c45c84dd05c2 0x1b8c34f8555028e) (w 0x50c13f80430606 0x10e0d6800b00be 0x20f418a81170add 0x50c021814a8137)))) (q (q (q (w 0x2e0d6800b00be 0x2522021c64d0109 0x10c4d5405f85ea 0x2160aa87688087) (w 0x2df208bc1670f89 0x26ac3ca85bf018e 0x1b3c32484ff0542 0x1e02063c00b1096)) (q (w 0x14e40b58749186a 0x644425864909fe 0x1e4411e86e30d86 0x2c08b80c7105a) (w 0x23b40aa87c4818f 0x78c14741178f86 0x3dc08b414b81e6 0x51a063c0c704fe))) (q (q (w 0x45e00580c709ce 0x1e545be84cf1895 0x1b3c3fd87c505c6 0x2c27f884b0542) (w 0x45e08b882d022e 0x175c42a8639029d 0x45c00880d8829f 0x7ca063c00b018e)) (q (w 0x12bc1c785d312aa 0x235449b40d98ab6 0x31c2928cd4822f 0x16ec63541558016) (w 0x1b8c36180fa82cf 0x25d426e85bb01b2 0x294c094859109fa 0x155443e812f0b4e))))))) (q (q (q (q (q (q (w 0x55400881430a4a 0x122a06cc00b018e 0x6ec4ba40fb8376 0x291400580c701fe) (w 0x2c5ba80c681ff 0x150c29b84a68253 0x3fc06381bb0252 0x3fe00580c71982)) (q (w 0x392094c0d90f89 0x4a4245823d0b76 0x36413f899d11e6 0x39600580c701fe) (w 0x205c3ca804f0e59 0x122c0538974809f 0x1b8c361804f08ce 0x9fc3e287e7100a))) (q (q (w 0x3fc06c80c70016 0x30b437b404f81ca 0x13c07b8c190b76 0x2c0bd80c70016) (w 0x192412b86a68017 0x2c2eb85f11096 0x7942fe404f847a 0x2084053c23d1222)) (q (w 0x36607880ee818f 0x5e421e80cf0855 0x1eca067c4b3195e 0x1edc632805906f6) (w 0x4c444581510112 0xcbc22740598f7e 0x8cc5638a1507fe 0x50c1848b850462)))) (q (q (q (w 0x2262eb85f1109a 0x2f8c1fb80210fd1 0x3961a2832a8043 0x862077c09d0ecd) (w 0x256c5eb40ff8966 0x8604680208253 0xdda097c1d711e9 0x2d4c04085e105c6)) (q (w 0x845f787e503ae 0x204c01981b30916 0x207c13f8be10f22 0x8462941558e12) (w 0x6d411d811303ae 0x28a448887f51006 0x1d2417287810fde 0x23d4053870902aa))) (q (q (w 0x62413f8be1103e 0x1e4441288130f86 0x1894425864911fa 0x1cc2eb85f10c72) (w 0xcc38441138016 0x6740468bfe82f3 0x1c2457181e101b6 0x175c31c874f1772)) (q (w 0x73c4b688028303 0x60447d81b1019e 0x4c40bc848b0296 0x8f456282e105c6) (w 0x62413f84e5009e 0x1e4441288130f86 0x2c03985d70c72 0x6620a5c16d0226))))) (q (q (q (q (w 0x1fec38482e10d6a 0x19741828afe82db 0x192407f89f9102a 0x4ba0bcc16d1096) (w 0x24442f0823b0502 0xc1414e85d70c4a 0x52c0b681790fca 0x204c3e1806504fe)) (q (w 0x2c0398791104a 0x4c414b412f8226 0x2bfc68f88030d6a 0x1d2417287ef009e) (w 0x212c3248113025e 0x1cc3e1882511fa 0x1bda027c00b04fe 0x18ec485819709aa))) (q (q (w 0x2c0a180f70f7a 0xa3413286f28227 0x1ef40f2885510e6 0x18e4150876f0f72) (w 0x1c040c9412f8bae 0x440cf80210e06 0x1f7a0a5c3090286 0x67c0ab81930112)) (q (w 0xa8442586cf0286 0xc2401d89110386 0x1a7c089812f0296 0x62442286e30cf6) (w 0x29ca044c00b009e 0x1fcc4b7835516e6 0x2a402c80db1a46 0x166005827f09ca)))) (q (q (q (w 0x2a632e80ff0421 0x13744658b050a75 0x173c4ed832b0aa2 0x2c35a8569166e) (w 0x147402c80a90f66 0x306415c8c4b0dee 0x50c008819f0312 0x211434086e30076)) (q (w 0x1b8449d884b0d9e 0x16602780890016 0x24445c682310179 0x17442e682e10aa2) (w 0xffc1af844e8153 0x1b3c6258ac7142a 0x8c411982a11096 0xec0a189110386))) (q (q (w 0x16407b84ff0612 0x13c422867b0112 0x55447a40598016 0x18e4312827f17c2) (w 0x23f43e185d70be2 0xc1c48840898016 0xcac2d180a8817b 0x3fe35a8b370b9e)) (q (w 0x1c242e0808901ee 0x1b8449d80590f86 0x624005804f0076 0x16611a82e8809f) (w 0x9c422681bb1259 0x21b409b826d04de 0x4be52485228113 0x18e43fd80590511)))))) (q (q (q (q (q (w 0xb9c19840598bae 0x18ec0ed87fb00b2 0x7943dc876f0b6e 0x13c37186c30d3e) (w 0x9c202cc00b0f7a 0x164436813711aa 0x13c005827f09d2 0x16ec0dd8ce280b3)) (q (w 0x2dd45e6855f03f2 0x37a0a5c5250a2a 0x337402c40df8ae2 0xc841d04059809e) (w 0xc940c188ff0042 0xad43fe80330366 0x73c4bb80ab12da 0x1d0c1718229045a))) (q (q (w 0x7940f180db0e06 0x2ee43c087fb037e 0x212c32480650e9e 0x175c31c860f0c4a) (w 0x1b8c361823d0322 0x2ae005804f00b2 0x2fbc2ec83050989 0x1fd4233848b01e6)) (q (w 0x29c14787890e4e 0x17c431c827f03ca 0x1b0c11e81910bae 0x2442053c29f0dc6) (w 0x2ac053881b060a 0x13c02c800b047a 0x2c13f84e90112 0x1660278cdd009e)))) (q (q (q (w 0x2c13f84e50295 0x44c2cb40a7809e 0x2ae02c86e30d3e 0x1944fb81130569) (w 0x1b8c34f85d70c72 0x8f402c8143009e 0x2ac11e80bd0156 0x2ae02c800b0076)) (q (w 0x9b413888990f0d 0x26f44368137086e 0x2c13f84e90156 0x2ae02c8011009e) (w 0x239453a40a7814e 0x167401180bd8642 0x1640558525014e 0x13e3e28023809e))) (q (q (w 0x175c31c8827018e 0x142a02cc00b0046 0x29e38c8175065a 0x53a055c0010ed1) (w 0x208441681e50542 0x16400584e90046 0x23ac3fa8288818f 0x1f9c5a9808103ae)) (q (w 0x2dc24580a717de 0x164274827f0182 0x1e54371869f0c72 0x175c02781e5102e) (w 0x31fc410862300ea 0xeba02cc00b0046 0x18cc39981d70d6e 0x8424587e717de))))) (q (q (q (q (w 0x1fbc3a581b30066 0x188c3858059100a 0x1e5463f882103ca 0x175c31c827f104e) (w 0x2c01186e11276 0x1660638189009e 0x2dc040c719131d 0x31e13f81728183)) (q (w 0xb8c2df84cf09b5 0x13fc15082570f2a 0x1b3c346864900b2 0x31c41680231096) (w 0xc641a540c78046 0x8cc079ca150bd2 0xb8c07941139222 0x205c62585bd0226))) (q (q (w 0xa8442586cf0f2a 0x16427f804f01ee 0x31c005803b0046 0x162063c023105a) (w 0x13a079c0c719ba 0xec370893b1306 0x9fc4c384dd01e6 0x31c02c800b0046)) (q (w 0x7340e3817c8017 0xee00580708047 0x13e21188d515e9 0x2ea02cc41f0129) (w 0x43b3802f805e 0xf9c4318768812b 0x313a063c00116fa 0x2df41f389c706ea)))) (q (q (q (w 0x2ec370893b01e7 0x82400587510ece 0x43a980c70ec6 0x6740d986f481ef) (w 0x1eba089c00b1642 0x2c5be83e710c6 0x2bfc0d08714829f 0x1cd417281691a3e)) (q (w 0x2c3d687990226 0x122a089c84b0c92 0xcb438a8453020a 0x2df41f383e30f3e) (w 0x211433d884b0f5a 0x53c3d4811301b6 0x1bd2082c00b01ee 0x2c07b8105011a))) (q (q (w 0xcc0d98020811b 0x5e37a815f002e 0x5c5ea80f30f51 0x2c370808d1276) (w 0x5e07b830101ee 0x2c00b809502e1 0x8400583fa8043 0xdd44e54017802e)) (q (w 0x8241a6888d03f6 0xd14025844e8043 0x32c0fd875b065a 0x1d7427f83c709ca) (w 0x175c31288450cf6 0x12e3b186e11276 0x164415384cf0b71 0x13fc02580a9013a)))))))) (q (q (q (q (w 0x24ec42586cf0e9a 0x1d8c5be83e70dc2 0xf9c010813b0ed2 0x2df4312893b093a) (w 0x1d8c2eb86e117ae 0x1d9c00b8753018e 0xb440bb40218002 0x294c0f787691956)) (q (w 0x84005875118d6 0x12e000801710b2 0x1394263832d03f5 0xb44074875b01fe) (w 0x1894422867b0286 0x1d8c370893b0bae 0x1da452983f71956 0x840258753002e))) (q (q (w 0x86000800b0ea2 0x51c3d7404b8602 0x2c00b803b09ce 0x57424b408d8096) (w 0x256029876d084e 0x1ebc054859100d1 0x2d5404a87a1093e 0x1b3c49d83e7075a)) (q (w 0x212c3708b7d093a 0x1e8c3cc84ff17ae 0xec00587ad0042 0x23400587a9002e) (w 0x2c01083fb0096 0x20e40dd813a802f 0x20fc41b4021819a 0x6ec085838b14de)))) (q (q (q (w 0x217c56b832a8097 0x327c2348039032a 0x24464b8cb301fa 0xacc5298cab0022) (w 0x109c209403998d6 0x72c2c4406984a2 0x2440298069039a 0x121411340698b3a)) (q (w 0x192c46989ed0a1e 0x26f420987110522 0x2362ce8b0700d2 0x82016cc790059) (w 0x2a8445e870b00ea 0x31e440288470dc2 0x228429c83c70f2a 0x6ac00b84eb0206))) (q (q (w 0x4ec5ed801c8043 0x127458b81bb0b76 0x16ac2ea409597ae 0x2a3c4c0855f128e) (w 0x24e404a8ab110f6 0x2f5c1f3849d0dee 0x25600b802116fa 0x4ec39380e30039)) (w 0x127458b81bb0b76 0x31e5be8bd707ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,9335110967620418519154),(4,98967590600839),(5,1523767),(6,98967590600843),(7,98967590600851),(8,1761313),(10,435608955238972837932116600709331397296138),(11,16644694202),(12,71032472508556702566834198),(13,927789354141868054),(14,986336149297684502),(16,71032878336980755572588575),(17,1121523310607286406),(18,9150643533480057020530),(19,127008760782983),(20,1058472920454586482),(21,986406528108871734),(22,41875103893066599008511795934519361567),(23,1035941726030602273),(25,118208171581585),(26,6752269527285920596103),(27,9298275986130812846194),(28,75264303276667035645624353),(29,12483739763),(30,1017933926738837618),(31,968389382498361479),(32,1072090532207288853195393327126),(33,9335115480009829441568),(35,262474420308425724203454652439),(37,626472924181683594133886976134),(38,465521978768795551508016021619),(39,542282724607446530055564550176),(40,9335174026811294728306),(41,14698537099),(42,936862535705043083),(43,5132009242097909916771000570167410),(44,1121513417150193778),(45,968390482211733654),(46,1058472920454709362),(47,76471531734596662999621662),(48,113262180171807),(49,1441255792728006688),(50,16979959863),(51,9335174024611666993267),(52,9335174018014664646770),(53,517972787932028935),(55,136905036996753),(56,12214755382),(57,139096341536800),(60,8523364149783419871370),(63,10551893424771143294983),(64,9187514497032538194127),(66,1058432781971292190),(67,58830448975883),(68,9335174021861546049650),(69,1598832849539784776),(70,626472924144790103237689008242),(71,626472621396632695336770355257),(72,136903090692231),(74,5132019144710717957669554852462623),(75,626464158177998570995824681014),(76,1040430481513177223),(77,136904969978001),(78,139096341544992),(79,12322888955435275247623),(80,9335110974217689612402),(82,6937210548304301207255237708800079),(83,13208823633706025279526),(84,109417121826624500352770107),(85,138555109621918),(86,121509995208846),(91,1121520566727778418),(92,1139547606533513361),(93,126456119214201),(94,139104597377229),(95,3948067152569081389070),(96,75264118791218499191169138),(97,9335038901779036323954),(98,1139547610694770802),(99,626472924144736046841241796639),(100,71288207874327752245754708907767545866),(103,5131991912145547659635698408038515),(104,1135020357942763542),(105,69521278372140895469199390),(107,8338914727846504489074),(108,69823103854494315222138911),(110,55009482455701102111481881),(111,1139547609352487026),(114,1040448076048335047),(119,9335169480869797953566),(124,212942008510136900825406062598),(125,136902889357398),(127,896345061523808851239820419131),(128,113254932422687),(133,1121523315238363278),(134,7342529416891898552301086273134626),(135,6288116491816483679071803713773590),(136,8523413693780991590534),(138,20267163662),(139,139104060088352),(141,193140409412957761349448032266),(142,2332742053813523996022276574404630),(144,1139539906461622304),(145,8523382168583600185458),(146,9298217477273439223832),(147,76473708734158223721824354),(148,1837523628380651549),(149,26296202859673312393682958),(151,4427691510631579942946),(155,76473745587089785239273586),(156,50033080918045),(157,14362820694),(158,8486470661086244921458),(159,1121525514999914649),(161,704545),(163,139103993348282),(164,34458075478080090248921120),(165,1139547610426392758),(166,4206132396422405898246),(172,990912328974418034),(176,60150000983178433051139969291317952544),(179,136902889160737),(181,9335169523212740698232),(183,9335169523759611019379),(184,12214255649),(186,116562125701262),(189,15772475506),(190,136904701657254),(194,19940752678828459972196861181534920730),(197,1288047087694594062),(198,1288047087694561294),(199,30225174866419711819833354),(202,126458200121478),(205,3800479667736824397834),(210,792358098851377520965021450272),(212,1040455773166624950),(215,247615513834210991420383248390),(220,1121525515402027153),(221,16711868620),(222,9335110974217488294003),(228,139103993290959),(231,222108060123170),(232,92918531571846),(234,99515601338502),(235,1751943688038268943),(238,139101644169373),(239,194621209362531),(243,139103993192634),(246,76473192202799566863065202),(247,1040432130579177617),(250,8523328107241766830103),(251,55315034689386229911437448),(256,128103306305670),(257,11437526317885521584153),(265,129207784399021),(269,136901412724822),(271,130304208887976),(275,8634071641874446803142),(284,284758551601791832739608313890),(289,792374110107909430037184716818),(292,517972787932512298),(293,102816485367922),(294,4206249493862887456799),(295,1040418382992457758),(296,100617327632498),(297,102816350888050),(298,69823103940073706144358442),(299,1441218405239021600),(300,138552289779727),(308,58830449360938),(316,136904768463029),(317,47834259308566),(318,15054155518791203438630),(325,69823546725036846611693599),(330,7018293144695921463864569297854494),(337,7895918115859816964126),(340,15503532113),(341,129206509478074),(342,986336150841196575),(346,1139547606466412574),(359,9335156003616356540603),(360,139103053266977),(372,3689623566208507068444),(376,7674624745370176069768),(393,10551947481160811274251),(394,15839428753),(404,1139531116678127770),(405,14228750536),(408,886401339703400408729478545442),(411,16912728097),(416,12027736550504451858438),(420,9335092951022684307570),(427,968390482010357899),(435,124258908258418),(437,16980476092),(454,1040449725315358862),(459,517972787999858726),(473,15772434637),(489,1504246261309063182),(491,1504245711217672206),(492,16980467900),(502,3689583020615439302662),(506,941365585442832528),(509,10670751777),(528,120410953375858),(530,118211661160562),(531,120410684416114),(546,15839387793),(551,188022327492678),(552,188022327492630),(553,188022327394326),(554,1540278906820018198),(556,14430077081),(566,16711999703),(568,16644751512),(569,1139547060938915992),(570,819754099772031030),(576,1396146123605024790),(578,1810641),(579,1558296054712582170),(581,14362787926),(582,981902925864427635),(597,9335070435223637811314),(598,113643491673811017206792226),(602,1139527816330846322),(604,995415378846400626),(606,139103053766856),(607,6107168797),(609,193519348686880),(612,1139528917520367730),(614,1139547057784463475),(616,43432857034774),(619,23623073824),(626,15705333875),(627,129208120270962),(628,15705358563),(629,15436898419),(635,136903426433228),(636,963870386419859479),(637,1139531116543623282),(638,1139547611365777615),(642,126457998794886),(651,16980467916),(662,626472924144713527747822157938),(665,43432857034778),(667,221),(674,517972787932479526),(678,113260302041103),(686,9335174026808475754610),(689,136903426154641),(691,3210102781589172961294),(698,9335174018014933221490),(709,134154512908402),(715,102265185058849),(716,8195009592078595304595242908794914),(718,139104933027954),(719,136905641074802),(721,139104664330354),(733,16711778457),(738,1040453024588947570),(739,1139545411470205136),(747,432),(748,1751918947952836614),(749,8486466158039661658246),(752,213311967100962),(753,34458075482583139919085586),(754,1823976541990764550),(755,1841990940500246534),(756,224856839192610),(757,3449143),(759,3514655),(763,1823976542863245327),(764,13208386729564038815799),(768,3547417),(769,1058472919313989746),(770,3383583),(775,3547423),(776,1040449725315334286),(777,986403230916870298),(783,986406525491798130),(785,56628540162062),(786,3547439),(796,3547447),(797,8634112156672665083962),(799,1116992773615460380),(805,98968060395688),(807,3547457),(810,1135020357942763546),(815,1472695771055865862),(819,842271545871089778),(821,3514703),(823,1058456975187476648),(826,9150643486745980616818),(829,3514711),(832,3514715),(833,1035908187906162790),(837,1747451637243011144),(840,3514721),(846,445884951620042758),(847,3449191),(854,1445714861195280443),(855,1139531116342493384),(856,3481963),(857,463918595677175822),(863,17594266632214),(865,3449203),(866,15772278989),(868,129206508986507),(874,1135035763588194379),(875,10551929453568162258970),(877,32989308600346),(880,416),(881,420),(882,424),(883,517970588104056911),(884,9298276030116244635762),(899,1139547610761887858),(907,247615513834305568113009352727),(908,14228791503),(913,1139534964968824946),(931,1058473471284658290),(938,118211392708743),(950,819735405792378934),(952,837749804301860922),(956,9187527987488173162550),(966,16980254908),(967,124259109585010),(973,71946777681972486200700469567958466566),(975,226513354956825),(978,986406526230118514),(981,1139540462795399282),(989,1121520566459342962),(992,16926990841650492131721238),(998,8671010155020405497970),(999,61964384938171274156474513),(1001,391843406298734606),(1006,98967590625448),(1019,56630687948822),(1021,4026990624),(1024,986399381619105906),(1034,1116991675178483832),(1038,15168348274),(1045,139102449696968),(1047,1121520564580032626),(1054,14228791441),(1058,428),(1060,17594266599438),(1061,413),(1062,8121024568),(1064,11437526324480443850790),(1066,8121122872),(1067,3481959),(1068,1058472916629209118),(1073,16980467920),(1074,114363101986887),(1075,12322888959833724805134),(1078,1139547610090455154),(1079,71032952232058840738758770),(1080,8043712770668483002454),(1081,1396182408629731366),(1085,75264266383184937218597068),(1088,1099002568590942322),(1090,9335110971468507898056),(1091,3481935),(1095,1139531116141191322),(1096,3481903),(1101,3383607),(1102,36574286156372784414244886),(1105,1292563332980850710),(1106,23878351220444054044270614),(1107,9335174018564756144242),(1108,98967590600871),(1110,110025605509579662919589964),(1112,9335174025161289031864),(1116,1139547610761625714),(1118,3416411),(1126,8633787858466026315806),(1128,1139534962686836850),(1129,1139547610493157490),(1131,8634112154473641828406),(1133,76473745587108476802629746),(1138,15571067080),(1140,1139534963089514610),(1143,3948053620326769246214),(1144,136904701354157),(1145,1121525514194510029),(1147,1117021357562339383),(1148,1630414672786972770),(1149,136349642858551),(1154,129207314817231),(1155,1058466322848104590),(1157,1612345298024710199),(1160,58827899101234),(1162,139103993348266),(1163,9187577548526832779416),(1165,8338910223695174844530),(1169,139104597401820),(1170,11437499269896189689875),(1173,14942272545964605792262),(1175,986406529451647123),(1176,990912327095312498),(1177,14351814606019314769930),(1180,136903090577553),(1181,3416427),(1183,136904701616328),(1188,810742502202261534),(1190,76171514168239663975899250),(1191,138554170474668),(1196,1116979579207491614),(1197,1837523629790265373),(1198,114363102093451),(1199,129207314800844),(1203,120410617782426),(1207,1040455772025569414),(1209,927841589400092687),(1210,1121523315976618190),(1212,136351656902713),(1213,127243907139973097386860582),(1219,9298280538115193716918),(1221,118211594494102),(1224,990912328974811250),(1226,139103993135292),(1229,1288072926284996630),(1230,136904701567183),(1232,16926990841650492131688462),(1233,9150404802557564420126),(1235,16711999696),(1236,16980467773),(1237,11807055747080574656544),(1239,1040449725517127830),(1240,30790016974870),(1244,59928484413474),(1245,129208120107122),(1246,1139547610090717298),(1247,119857371365409),(1251,114363102478471),(1252,968389382498762887),(1254,8486466158589753508040),(1256,128653464518689),(1257,1121523315976364201),(1258,1058473471284396146),(1259,119861130453138),(1263,139102986395821),(1264,9298280537012527595635),(1265,9335038907277064642675),(1266,8120631328),(1268,9187442435589269823671),(1270,1139547609687761010),(1271,1139525616300965918),(1272,891425031574011810672575840326),(1274,1058466323049701515),(1276,1139531664151781490),(1279,136905037242576),(1281,70730683825120790760251596),(1283,8486213926214093299735),(1284,1139531665762771132),(1286,129208120205426),(1287,1139544860908806301),(1288,1139539913039519931),(1289,1139539913509388494),(1291,120402764980251),(1295,118211594018951),(1299,1017931725836279922),(1301,127008761372873),(1306,1135043460707532914),(1308,71032915262005098922950770),(1313,916177787583101432530488442964),(1314,129207784661197),(1317,9187537008981078949918),(1319,127008761258150),(1320,1139540462862295195),(1321,10604380193),(1322,32989040082969),(1323,16980467913),(1325,70729761325728686972256298),(1326,517973337956999210),(1328,13959536745),(1339,129208187199633),(1341,129207784562893),(1344,1044962122311319758),(1347,1139547610493149365),(1348,1139547609687875765),(1351,139102986281117),(1352,136350046027809),(1354,1121524962358108274),(1356,130306826453197),(1361,15772287149),(1362,896339319089276680710371368990),(1364,50033617788953),(1366,1035945575999725770),(1369,136351656837177),(1377,10551929453568162258958),(1383,16644677784),(1384,981884777949036573),(1401,13208805619307515797602),(1416,139102852341961),(1419,1139547609688047821),(1425,1139539913509134509),(1432,4206308038458818846747),(1454,1040455773166624934),(1466,16712040679),(1470,655392),(1471,1712160),(1473,16711811241),(1478,1630362445917470779),(1481,136905037045961),(1482,86447494243346119557120014),(1483,14362976408),(1485,1704045),(1504,1053941280395296874),(1506,927840490828922958),(1507,1035941176207327271),(1514,1053944579600334891),(1515,753696),(1519,1035926881885814886),(1520,1117019163639873575),(1521,15570952337),(1525,11437373169657520111647),(1531,8744693534779314937998),(1532,7504788693721075031212815026634786),(1536,1058466322915647623),(1539,136905574113464),(1540,1117010365869400213),(1542,129207314784426),(1547,139103993389225),(1557,13283268087715086483494),(1559,767614100285683726121861111835),(1564,129757875871889),(1570,113812943741073),(1577,1117005969499996217),(1587,1139505274328907806),(1589,10604445729),(1592,9150638968851158327395),(1596,1135026965347295259),(1600,9150287688078612226075),(1601,1058470170803527819),(1621,10604478497),(1624,126454441230369),(1625,711649014735487009),(1627,343),(1638,15503851689),(1639,923325895078453384),(1642,139103993397280),(1644,1504245711217672223),(1646,16711999520),(1647,1396146123604959254),(1648,9335151504415446753448),(1655,113812943544455),(1660,819742001720664094),(1661,8043600154838469697559),(1664,355814609279770649),(1667,1116992773749678110),(1671,1540287703248683087),(1679,58827899101210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdd407182490e49 0x16ec09d8aad003a 0x12741f38b170376 0x82400b8bd716fa) (w 0x25400b8021018e 0xf9c58b887a812b 0x5c5eb8b7d093a 0x25604a8021018f)) (q (w 0x14bc2a888f91399 0x4c45f18445009e 0x1d4424818b01b6 0x1dc437b83f715e6) (w 0x2443df87bd0c76 0x1b8449d80530606 0x1b8c34f88450bde 0x176a027c021002e))) (q (q (w 0xfdc1f780930376 0x92438140938122 0x8241fb809306ea 0x8245cd8a5c8127) (w 0x13c41380931042 0x25401080170606 0x614410404f80a6 0x16dc3ca881718f2)) (q (w 0x13c3e28827002e 0x22c2010c0950042 0x13940be85130526 0x267429281c913c6) (w 0x2564798516809f 0x269c47884fd0ba9 0x5f44e988a90ac2 0x2c44472809509ca)))) (q (q (q (w 0x26742928a87009e 0x14945f1870a809f 0xc0c010804f002e 0x1c641134021802e) (w 0x26f440e8505114e 0x1a458881e709d2 0x1a600b83030122 0xf8a065c0210f8a)) (q (w 0x1c2c1fb81bb032a 0xc0c0488b9500ea 0x5c42285ef00d2 0x33601082ab12be) (w 0x30627480d70181 0x209c00587950059 0x8403480cd0182 0x8606580170606))) (q (q (w 0x13dc38c8a9913fd 0x944213858b0b3e 0x8e04880530046 0x234c588843713d1) (w 0x8c4ce8525011a 0x5c66e80208047 0x13ac0a387688043 0x1a43b4402d8042)) (q (w 0xb6010802d00d3 0x23602980930ad9 0x154404680c70ed1 0x1d8400b830314ba) (w 0x1d4c01687630412 0xb601080690042 0x1da2027c04f0ed1 0xb402788590046))))) (q (q (q (q (w 0x8618180170042 0x15441ba8b931399 0x32ca011ca5d0492 0x2a5402a8563001e) (w 0x82401185bb08d2 0x244658803913a2 0x24e41fb8c6b0022 0x165c1fb89a714a6)) (q (w 0x8400b830314a6 0x2c0f387ae801f 0xc342a886ac8043 0x239414d8707012e) (w 0x13a412a8525180e 0x1c42ce808909ba 0x1ea45ea8799002e 0x2c01087af0016))) (q (q (w 0x3c1fd800f0602 0xc0401d400f8016 0xd422c8c08802f 0x333c5bf82f11292) (w 0x2ec018810703ee 0x2c00087510ece 0x149c5158a808043 0x1334272894903ba)) (q (w 0x1d440f7800f07b2 0x17a011c0010016 0x7bc3b4802305ee 0x2c00087510042) (w 0x1b8449d80fe8047 0x8c0558753049e 0x1d9a010c0010042 0xb64ac802393ca)))) (q (q (q (w 0xb2010c0010042 0x860008021036e 0x8601080010ddd 0xa9c2f484c30251) (w 0x1d9c42287fb0d22 0x1d4c172875d0e9a 0x1cbc00780010eae 0x256a010c0010042)) (q (w 0x12436d402d8bd2 0x81c03d86b30612 0x2cc07a85fb0006 0x21143fb867b1a1e) (w 0x2ec00981430016 0x1d4c00587510ece 0x8400787570e9a 0x31ac08f80010ec2))) (q (q (w 0x139454040138042 0x3c42680850a3a 0x4418580010ece 0x347c1328b308063) (w 0xc2c42a83091222 0x1d9c0058031049e 0x84000875d0ea6 0x3c03040018026)) (q (w 0x244413089b88027 0x5842a0810d06f2 0x1d8c4668aa50412 0x1d343a985b7028e) (w 0x24ec3b087570eba 0x1da4275800f0dc2 0xa52010c0130002 0x12740378a4b097a)))))) (q (q (q (q (q (w 0x27b42b089ef0172 0x400782b503b2 0x1bbc01087690ea6 0x8600986e1117a) (w 0x1da415a89ef134d 0x4e00980010042 0x137c5c68a610a0d 0x2010c59713a2)) (q (w 0x1b9c4df4031827e 0x219c1f380210062 0x13ac6358cb1066a 0x1b8449d88450cd6) (w 0x20c0a186e510ae 0x8600780130202 0xc63b480b90569 0x4c0108cab14a6))) (q (q (w 0x1b40bf40218002 0x24fc2dd827901aa 0x32ac159846b13c2 0x4c0b8819f18d6) (w 0x3c03385250016 0x229a010c0010042 0x11a4190833705a2 0x294c0108c6b0b76)) (q (w 0x26e2000c0010026 0x5c0004013854e 0x861808000802f 0x1e740a88cb70149) (w 0x5c000800b001e 0x11ec0eb83d6806b 0x135c227868b0816 0x1bd4019813b066a)))) (q (q (q (w 0x1a34443867b0986 0x1e8442586e5108a 0x3c3ce87a30ed6 0xd43d740338016) (w 0xce00580010066 0x1fec5eb82a70059 0xb65be83eb05ca 0x3c3ce87a30ed6)) (q (w 0x1e6401987350f5a 0x2c56840338016 0x2c01987a6806b 0xaa45be40218042) (w 0x12cc4fc8a8f08ea 0xce010800b002e 0x1cd201cc00b0f5d 0x1e6401c8033005a))) (q (q (w 0x3c3ce87a30ed6 0x77a016c00b0f5a 0x9a42618bd70116 0x2f54422837b0d22) (w 0x13fc00b80a10f52 0x3c3ce87a30042 0x1ebc005802d0f42 0xfec00083010016)) (q (w 0x1eba010c0010016 0x5c010800b018a 0x167425980a8805b 0x1ea437286b10f5e) (w 0x1e6400b8021005a 0x1de466a40338016 0x1ebc2aa81170aba 0x8400b800b02e2))))) (q (q (q (q (w 0x22e413781368073 0x1ebc2a884dd10da 0x5c0108a5b04d2 0x3c3ce87a906f6) (w 0x1e8401c8bd50016 0x522007c00b0066 0x5c0168bd505ca 0x1cd40b887a30f32)) (q (w 0xd200bc00b001e 0x3c39a801702e2 0x275c4de400b8016 0x4180800a801f) (w 0x2005c2bb0003 0xbb400040178496 0xb617580008043 0x2019c6670001))) (q (q (w 0x58c000403582ca 0xee0ad80008073 0x2027c2d30001 0xb7c000405582a6) (w 0x186179800080bf 0x2033c2fd0001 0xb64000406985fe 0x1be16d800080db)) (q (w 0x203dc2cb0001 0x94c0004089859a 0x23616a80008117 0x2048ca110001) (w 0x2a2400040939002 0x2965288000812f 0x2054c4ab0001 0x27d400040ab905e)))) (q (q (q (w 0x2ee47480008173 0xba2060c9310001 0x320c00040c58016 0x32e1678000818f) (w 0x2066cb230001 0x338400040d78426 0x3a6513800081c7 0x2079ca0f0001)) (q (w 0x24bc00040f593be 0x3f6005879a81ef 0x207fc00b0499 0x2c1214001809a) (w 0x11e0058046809b 0x102080c00b0bc5 0x235c2c0400b8016 0x10607380b10166))) (q (q (w 0x1aba058c4211469 0x262c02d84bd1412 0x40e638881e8167 0x41603084bf0e91) (w 0x41e07080dd0f39 0x24cc08d86a513e1 0x44e5688734821b 0x45e3f28c530139)) (q (w 0x2fac07e807f18a5 0x1a0a03fc0f10c72 0x26c201ac039006a 0x1b8c2f58289140e) (w 0x2124023818a8073 0x3f6118805e808f 0x47e11a829d0511 0x24542aa808902dd))))))) (q (q (q (q (q (q (w 0x2f8209bc4eb0253 0x8fc2fb413b80e6 0x209440581cf10e6 0xf943ba413f8f12) (w 0xcb427883750472 0x137c2a2839704d2 0x188c03a8083027e 0x4fe37185eb023e)) (q (w 0x3b41cb84f111dd 0x17bc42480470082 0x17ac08f86c3108a 0x51e11581c10dc6) (w 0x17dc117413f827e 0x8fc0e780ed11de 0x206c1508873051a 0x4fc3c28807103e))) (q (q (w 0x1b94448813b023e 0xc3209dc6e30bd6 0xeac0b782e10026 0x192452e82690aa2) (w 0x1342be40139096 0xc07c85950c52 0x10400f833511de 0x8ac5f188490f3a)) (q (w 0x1b8c361884b0c92 0x1ea4105876b0dea 0x8a4284851d0a1a 0x1b9442b88d70f46) (w 0xfdc1f1404d8f4e 0x1ea4026801281f3 0x1dac3d388d70f5a 0x81407e404d8276)))) (q (q (q (w 0x794009828905c2 0x1d8c67c89a3119a 0x1d343b087510ece 0x4dc37185eb009a) (w 0x1361d985168027 0x1c145e089390fc1 0x1dd422286f081fb 0x297427882390aa2)) (q (w 0x20c07e85f90a8a 0x7940a381e50c46 0x1c9207ec6e510ae 0x340407881378436) (w 0x1c0c49c87df09a2 0x19407e813b97be 0x19463340fd80e2 0x16dc02680fd0ea2))) (q (q (w 0x63a009c4eb0026 0x11c08f828d00ee 0x20b43ca88170542 0x1b8c2f588450bde) (w 0x454023404d83ca 0x1b9444888450bde 0x192c031805e808f 0x24cc146405f8fba)) (q (w 0x1f6c3ba811f0bc2 0x20c37185eb18a6 0x4c026406380ee 0x1da400988210a72) (w 0x51e00987af0026 0x8e4105818f0239 0x1e5440b88270a8a 0x1b8c2f581e510a2))))) (q (q (q (q (w 0x82c2f3827c823b 0x2124311804101da 0x215c0f286e30d86 0xfdc43241498dca) (w 0x20c07c87e4829f 0x524384832d00ea 0x1e4408188251216 0x3e63728857023a)) (q (w 0x1141f641039042 0x116311826900d6 0x1ebc035c1030ed1 0x3ea081c013028e) (w 0x794147811d81e2 0x30aa0a3c6e30bd6 0xfdc385415183ca 0x3ee13d80fa82a7))) (q (q (w 0x54e03a815307c5 0x1aa40a884ef0bc1 0x1f42db85f70bb2 0x8fc29c804700ee) (w 0x1b9442b8147046a 0x4da0aac1470386 0x17bc4248ac301c2 0x24e43814137908a)) (q (w 0x4ea0abc0830fbe 0x40c1d980d702aa 0x2dfc525413b89d6 0x52209dc1030276) (w 0x224408a804709be 0x53c07d41498dca 0x54426f85790e0a 0x70c11f85f70d52)))) (q (q (q (w 0x29c193811d028e 0x79437288570b6e 0x23bc02240a780ea 0xa3414780b504c2) (w 0x15141af810d0d7e 0x1f6c3ba84df0bf2 0x20c03b80a70fc2 0x16dc0f2814900fa)) (q (w 0x1b8c2f586e510ae 0x802053c137008b 0x40518007025a 0x88c10f822517ee) (w 0x2f7c1fb856f0ada 0x20c0ab87df0e06 0x1da402280a700ea 0x1ebc08180130276))) (q (q (w 0x17ac24040018026 0x50c009c0f10dc6 0x4051c17103ca 0x32c2053c0011962) (w 0x4a43b440a38146 0xecc0b340fb89d6 0x8e207dc4eb01f6 0x33e414680eb11de)) (q (w 0x17ac3ae874d10a2 0x7942a2833b0dc6 0x3ac08f812e81d7 0x1d8c2fc854506be) (w 0x1b8c42b85eb01f6 0x1d743b081e50dca 0x50c0b880a70e9a 0xd7c08d40018002)))))) (q (q (q (q (q (w 0x3ee01083d8814f 0x242a081c0011042 0x51c196823f0d3a 0x97c2758a7b02a6) (w 0x11c03b807d0002 0x40c37288570a72 0x24cc11f810e821b 0x1f6c0e785e10bee)) (q (w 0x412f810d0eea 0x1dc04186e30bd6 0x43629c8103008e 0x18a087c0e71249) (w 0x1a74286832d02a6 0x1f403b810d021e 0x14e4000825f008e 0x17ac372885703ca))) (q (q (w 0x3ec3b481030dc6 0x407d87af0002 0x8b408785f681f7 0x2b605680968207) (w 0x207c09a80c504ad 0x21240c581371266 0x1d840e785e10206 0x412f8785100e)) (q (w 0x212c32488450bde 0x253a081c6e30bd6 0x1dc34e85090a3a 0x764087814900fa) (w 0x17ac372885704be 0xcc2086c1e50dc6 0x4343a6875d119a 0x412f806b0b6e)))) (q (q (q (w 0x79407d86e510ae 0x14dc04b406b8206 0x8fc00f88ee812f 0x1514439828d0472) (w 0x1d743b18c671a0e 0x1ac04b813f0e9a 0x97c0ec810303ca 0x3ec37185eb0002)) (q (w 0x66c00f850c80d7 0x62c02080870bca 0x215c42285ef1092 0x10637186c30dca) (w 0x8b411582390a19 0x235c3d481cf0082 0x1dac3d187a70ea2 0x3ec372885700d6))) (q (q (w 0x4a020c00104be 0x4e0a18cb103ca 0x16ea035c0a30081 0xb406a87670f9e) (w 0xa3427c8cab010a 0xc2c37186ef0bd6 0x4035876103ca 0xb602081710022)) (q (w 0x23340f280eb0661 0x1d343ae87610ec6 0xb437288570026 0x5c40a1800104be) (w 0x47402640018082 0x1f9c35f853914f6 0x409885331042 0x4e3d7876909d6))))) (q (q (q (q (w 0x13ac48a808d07b1 0x1512009c0130002 0x1f843ba85f9014e 0x208402280f8805b) (w 0x1d0a020c7690026 0x1a0c24384a300aa 0x257401a837510e2 0xfdc3aa83e107c6)) (q (w 0xd609887df0e06 0x3f2022c2390a89 0x1c141fb813f015a 0xfdc378404d83ca) (w 0xcb41af83e30236 0x215c02685f90a8a 0xb2026c1e50dca 0x1dc01a804d03ca))) (q (q (w 0x14cc0c5848b00ea 0x183c09886d70d7e 0x1a7c42286810bae 0x7c2f2402d8dc6) (w 0xa84439828d047e 0x18e408f81cf025e 0xd7c022820b0bae 0x1514371869f0bf2)) (q (w 0x1d343ae876303ca 0x4020802d0ec2 0x73a009c0710026 0xa3408f82a11026) (w 0x175c31c85f7045a 0x7e0c384e50296 0x6dc5ae80cf1005 0xa8447d8ab300c2)))) (q (q (q (w 0x43c4d8863f03c2 0x7c05a81410266 0x175c31c8131030e 0x7d200fc4e50296) (w 0x175c30786bf0dae 0x70c0df8c2e805b 0x1d4016801f0382 0x7e2eb86390c4a)) (q (w 0xa3201ac22d00c5 0x7c01a4041845a 0x7e27280130296 0x2052013c0270221) (w 0x12434e825f00be 0xdac2a8853d0a7e 0x1454186852905c2 0x1940f082850452))) (q (q (w 0x22b452140458262 0xc743ed86b70ce6 0xc34e84f50636 0x47c10588ef1266) (w 0x13940a58045045e 0x1b0c31c884b0c92 0x39c370893b0dc6 0x62c312811501da)) (q (w 0x212407885d70c1e 0x23dc4f288248007 0xc0138610808b 0x36c078848b008a) (w 0x7c272814b1092 0x341c04e40038026 0x19463384e50296 0xe03880130006)))))))) (q (q (q (q (q (q (q (w 0xc032812118cd 0x181432481a4803f 0x1fea013c18d09a2 0x204c5fc40459352) (w 0xa7414186c30f22 0x14e402286e30542 0xc32013c02709fe 0x9c00940459352)) (q (w 0x2f12013c003003e 0x30e44ca8021182e 0x4c01380830a9a 0xc2aa8065003e) (w 0x4c001855516ea 0x1263e9848a804f 0x6ec02580910919 0x4c00180950216))) (q (q (w 0x6f4001404b804e 0x102026c0270026 0x23ec2eb80558c72 0x200c0b58c8080bf) (w 0x175c35f864f1356 0x13424580f10392 0xc00f80270096 0x122001c0710026)) (q (w 0xa1c2c0401f88da 0x137410283ff045e 0x18945228c0d12ce 0x9e37186c30bae) (w 0x9e01384590e59 0x95c06282350b31 0x201441681391256 0x4c401387e7102e)))) (q (q (q (w 0x1894361818b022a 0x38407685ef0c9e 0x212442285d70dc6 0x7c024853909fe) (w 0xc3b480030026 0x149453b81ba803f 0x6a013c54d0026 0x7c013848b01e2)) (q (w 0xc3b4801f006a 0x13fc26184ac8037 0xd7432f8340803f 0x201466c83d30626) (w 0xa8400f40278daa 0x212c36788450d22 0x175c3128115105a 0xd43f384e5130e))) (q (q (w 0x13940018013130e 0xc3b4401b8036 0xe3402f401b8036 0x1d4009801b0216) (w 0x122c1a68124803f 0x6c42480e101e2 0x201201ac0130006 0xcb424584550812)) (q (w 0x61c0a98907003e 0x2114016867b0262 0x1d400980030036 0x364245401f806a) (w 0xd6156848a805b 0x7c27281a90059 0xc3b480130036 0x5140d7400380e2))))) (q (q (q (q (w 0xe640634013815e 0xe03380028037 0x6e4272401f834e 0x2016c52512ea) (w 0xfdc4d3400180ce 0x4401d80d28093 0x3ca000ccab0002 0x1da401dc59105a2)) (q (w 0x19c67c404b8b7a 0x1b3c01687670096 0x12a008c0111096 0x1d9c683884b0d9e) (w 0x32ac63580110092 0x19c00f800314a6 0xc00f80010023 0x7c0188caa8003))) (q (q (w 0x12a016c00314a6 0xb43b3802f1a0e 0x4442586cf0002 0x600f80031956) (w 0xe5e38cdf0e35 0x3da000c0690001 0x2e5c28b4011872a 0x46200fc00100a2)) (q (w 0xb6273805d01d2 0x183c03f89730319 0x78419684530cfa 0x139c42c8a3912de) (w 0xfd2017c48b0002 0x218c52b854b107a 0x248c2e985a30112 0x42aa80050972)))) (q (q (q (w 0xb6014802c800b 0x266c30286490089 0x1c6c55487d88063 0x1eac18a40458062) (w 0x3bc01880450df6 0x1554002848b09f2 0x7c4bc800118d6 0xa7c3ce401f80ce)) (q (w 0x139c4ba40318e36 0x21ba022c001005a 0x9419180090a52 0x2627380d70dd2) (w 0x1f6c3ba80150e35 0x20c327860f0c02 0x11442b3867d00ee 0x25e4017800907fe))) (q (q (w 0x216400f8c6b008a 0x401684f90916 0x1c3c14f87508013 0x22940f28820802b) (w 0x11c392402d8f5e 0x33ea022c0e1005f 0x11438a802b01ba 0x11601680830002)) (q (w 0x112023c09b0de9 0x2c2eb40458a72 0x1e743ef80e10093 0x4022804b8e36) (w 0x1bc60640458ed2 0x13621087a500b6 0x1c52017c29f005d 0x13467d802f01ba)))))) (q (q (q (q (q (w 0x429c84d101b6 0xc422f80150106 0x24635804512f2 0x3fc3ce402f803e) (w 0x1da4000802d008b 0xc42688014805b 0xbc24584f9005a 0x19c004801f18d6)) (q (w 0x5600080de8013 0x17142e885a30691 0xb8409880db0f4a 0x25e43fd853309a2) (w 0x1f9200fc001002a 0x7c01880df013a 0x38c46d401f8002 0xb62ce852d122e))) (q (q (w 0x122c27c84d10089 0x7e6358001003e 0x1ebc017c0e10e59 0x31ac3f384d1008b) (w 0x98c477401f803e 0x1c9c3fd86230072 0x38407687210e4a 0x2400f84d101ce)) (q (w 0x31ac00a89790106 0x1e8408388488013 0x20c00487150056 0x40258c6b0002) (w 0x1342004c01f18d6 0x3743d04015805e 0x400a87150056 0x2663580090fce)))) (q (q (q (w 0x32200ac4f909a1 0x4ac31b889b00ee 0x1e745e380310006 0x543ed87750e36) (w 0x7c004848b09f2 0xad4077400398d6 0x1d4414f876900ca 0x19c63580030e1e)) (q (w 0x2644b7400380d2 0x3344428345149e 0x19c27388d10f1e 0xd443e640098002) (w 0x6c06680330c96 0x427380090176 0x5603d84c88013 0x218c1f98719132a))) (q (q (w 0x10c3b3401f8002 0x11ca018c5550ea2 0x7e001801f012a 0x267407780010515) (w 0x1c6400a878c8073 0xe450140158002 0x26744bc801f159e 0x56001801500ce)) (q (w 0xf402b8a1f0065 0x1c640f680530842 0x54274872301d2 0x5600f80030002) (w 0xcac061806d09f5 0x29444740398002 0xe625e80390abe 0x1e82021c00101fd))))) (q (q (q (q (w 0x10c025c7151552 0xa8c3b3405180ce 0x11c2028c0510ea2 0x2e0a02bc01519ba) (w 0x207401682b70e32 0x400180670156 0x7c02b84e9002a 0x1e7c44d8202805b)) (q (w 0x1c3c3a887610ece 0x122c0548719003a 0x15c00f84e909f2 0x54000800300ce) (w 0x542458051005a 0x566358067005a 0x19c07f8be30de9 0x267424585250002))) (q (q (w 0x2534377401d80ce 0xc03389bb003a 0x272200ec0150002 0x12144c8401f8842) (w 0xd3c30f838907be 0x401e80330376 0x744337402d80a6 0x2a8c0498c0103aa)) (q (w 0x40298395120a 0x2dc016808080a3 0xc000805109d2 0x124392402d803a) (w 0x1f403b814c80a3 0x295442486bf1362 0x40288001053e 0x158c23a402f805e)))) (q (q (q (w 0x14600080ab0f76 0x1db40198059008d 0x24e402884e90d92 0x19c01786f50eaa) (w 0xc00e80150002 0x122a001c0150ed2 0x4033801d81fe 0x12c3a8402f8ed2)) (q (w 0xb4001848b005e 0x392001c01500ce 0x19c019896f0f1e 0x7f4325402d8002) (w 0x246c3a38603002e 0x1e016800706a2 0xe54008801f0ce9 0x2122008c00100a6))) (q (q (w 0x543d785d700aa 0x114033800312f2 0x543b48067002a 0x1f7a001c06918d6) (w 0x42eb84d10016 0x5600080488017 0x283200bc4670005 0x1bc2a5401f8002)) (q (w 0x16ec23583bb0c26 0x155c1c7856d0006 0x62016c0030b76 0x13200cc48b01e2) (w 0x2e433a810908c2 0xc0008421027a 0x122c078800a805f 0x7c016802f008b))))))) (q (q (q (q (q (q (w 0x7c0188768803f 0xc5437a401f805a 0x1ebc00085550f56 0x4400c401f803e) (w 0xb400f81c90ed2 0x271c1fb86f48023 0x14c04980110eda 0x19c000801f072a)) (q (w 0x66021848a8023 0x4383848510c5 0x24050401f8aaa 0x137409340098002) (w 0xb6004801f1426 0x2f5c299847f0d65 0x1e843d3879d12e6 0x14245802d0242))) (q (q (w 0x111438440058012 0x111437a40098aaa 0x155400280090242 0x7c018801f0022) (w 0x26000817a800b 0x1ebc00480170089 0x23cc2dd4009800a 0x1da40048003002e)) (q (w 0x33643f34009800a 0x7841478635110e 0x34118852913aa 0x31c012836706ea) (w 0x25bc33a832d08b6 0x17401480e901b6 0x3600084e701ae 0x3424580f101a1)))) (q (q (q (w 0x143d78009000a 0x29ec00d8006801b 0x139c06b800d0352 0x402003c0110002) (w 0x25ec43984f10386 0x39c410800d83ca 0x1b8c00587fb0bd6 0x1ebc000882d0542)) (q (w 0x260048007000a 0x2400186c508b1 0x3c400a88208013 0x1c004848b0f5e) (w 0x19c0028769000a 0x1e1508be0800b 0x1842aa82d10ba5 0x1419b80051956))) (q (q (w 0x167405e85ba800b 0x2629280030002 0xc4de846b0ae9 0x1e9424540118002) (w 0xd200ac0db01e2 0x44a6401b802e 0x1eba004c0090dea 0x6c00484e90022)) (q (w 0x5c00e4011800a 0x119c00740178002 0xc000886d0116 0x260028008801f) (w 0x1e72007c00f0f5d 0x3a00dc973017e 0x4400b800909d2 0x19415a4009800a))))) (q (q (q (q (w 0x243a8800f8ed2 0x1ec19483488013 0xd22008c00100da 0x4427d858b0196) (w 0x5d2008c0010842 0x45c01c8323068a 0x3c4268884900ea 0x4600480110916)) (q (w 0x13444248c530081 0xd2200bc6e30bd6 0x11840398803020a 0x4400480010006) (w 0x8404740118032 0xf9c07a8ccd08ea 0x2f5c5be809d093a 0x4400487ad0002))) (q (q (w 0x5409886548023 0x440048001002e 0x6409184588033 0x400e80030002) (w 0x9a00cc0110f5e 0x45407680e7110e 0x9643f386e51122 0x21142f780170896)) (q (w 0x4400c84ff0012 0x1d543854019800a 0x1e44d78425006e 0x641a6846106ae) (w 0x4400080090006 0x3c406c80168033 0x1ebc00480190916 0x228c4cd40118022)))) (q (q (q (w 0x5402780b2802f 0x1c4d0401581b6 0x562003c083002e 0x4c428e883d0b8e) (w 0x26843e0889d0a9a 0x1c6298bc70fca 0x8c444085910e46 0x142748001007a)) (q (w 0xf43918421002a 0x2400284e90002 0xfc01940078022 0x108401e800700a6) (w 0x4427480030002 0x14ca001c035000a 0x1e745eb86b3142e 0x122c00887a712e6))) (q (q (w 0x1e00180010056 0x2a44158cef0ed9 0x1bd41f3849d0182 0x1c0298b7d17ae) (w 0x1427480010006 0xab43d740038022 0x400180b10916 0x24008800509d2)) (q (w 0x200c38b87e48007 0x2c03988130f22 0x400e800103da 0xc0048011000a) (w 0xdec04f8012800f 0x25cc3ce818b1092 0x1b9444387a30ed6 0x1e843d4800103da)))))) (q (q (q (w 0x311423a400b8f4e 0x3d44fc84b51056 0x6c030849d07ce 0x122c08984d716fa) (w 0x1bd434685ef0016 0x1e843d3884b108a 0x1400080070f52 0x2122001c0030022)) (q (w 0x400640058082 0x1407388210bd6 0x192441682a104ae 0xc37185eb1096) (w 0xc3d780090022 0x468380228003 0x69c000c0670012 0x40b8800f0007))) (q (w 0x32ac01d8854800b 0x1454880031a0e 0x19c00083370002 0xd2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h62 h95 h96 h97 h108 h112 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z2065,Z3439⟩,⟨(R u23 Z319 23),Z1343,Z2294,Z3739⟩,⟨Z543,(R u127 (R u95 Z1598 95) 127),Z2597,(R Z3910 u8 8)⟩,⟨Z724,Z1872,(R (R Z2938 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4157 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z2102,Z3538⟩,⟨Z401,(R u32 Z1401 32),(R u48 Z2331 48),Z3789⟩,⟨(R Z588 u44 44),(R u98 Z1735 98),(R (R Z2670 u20 20) u56 56),Z3932⟩,⟨(R u32 Z780 32),(R Z1901 u97 97),Z2995,Z4040⟩⟩,⟨⟨(R u1 Z205 1),Z1254,(R u108 (R u98 Z2157 98) 108),Z3595⟩,⟨(R u65 Z446 65),Z1464,(R u63 (R u48 Z2388 48) 63),Z3835⟩,⟨Z631,Z1770,(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R u108 Z3111 108),Z4062⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),(R u18 Z1290 18),(R u108 Z2253 108),Z3665⟩,⟨Z518,Z1500,Z2511,Z3882⟩,⟨Z660,(R u34 Z1811 34),(R u120 Z2794 120),Z3975⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),Z3323,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1038 23),Z2076,Z3463⟩,⟨Z331,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3749⟩,⟨Z547,(R u32 (R u24 Z1620 24) 32),(R (R Z2616 u55 55) u59 59),(R Z3916 u8 8)⟩,⟨(R Z747 u31 31),Z1880,(R (R Z2960 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u24 (R u23 Z1130 23) 24),(R Z2112 u97 97),Z3559⟩,⟨(R Z405 u88 88),(R u32 Z1413 32),(R Z2354 u62 62),Z3799⟩,⟨Z605,(R u98 Z1742 98),(R u120 Z2680 120),Z3937⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),Z3003,Z4045⟩⟩,⟨⟨(R u1 Z212 1),Z1265,(R u98 Z2163 98),Z3614⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3848⟩,⟨Z637,Z1780,(R (R Z2748 u119 119) u125 125),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,Z3222,Z4081⟩⟩,⟨⟨Z282,(R u18 Z1305 18),(R u108 Z2265 108),Z3684⟩,⟨Z525,(R (R Z1525 u22 22) u62 62),(R Z2537 u97 97),Z3886⟩,⟨Z669,(R u108 (R u98 Z1836 98) 108),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z3980 u62 62)⟩,⟨Z937,(R u48 Z2013 48),Z3328,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4148,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,Z2086,Z3488⟩,⟨Z344,(R u95 Z1368 95),Z2320,Z3762⟩,⟨Z555,(R u34 (R u1 Z1666 1) 34),Z2624,Z3920⟩,⟨(R u95 Z753 95),Z1887,Z2965,Z4013⟩⟩,⟨⟨Z172,Z1235,(R u34 Z2122 34),Z3574⟩,⟨(R u1 Z420 1),Z1429,Z2364,Z3806⟩,⟨Z618,Z1752,(R u120 Z2691 120),Z3941⟩,⟨Z804,(R u98 Z1932 98),Z3015,Z4051⟩⟩,⟨⟨(R u65 Z227 65),Z1277,(R (R Z2193 u44 44) u59 59),Z3620⟩,⟨Z491,Z1478,(R u63 Z2402 63),Z3860⟩,⟨Z648,Z1791,Z2753,Z3964⟩,⟨(R u82 Z901 82),(R Z1979 u55 55),(R (R Z3226 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R (R u108 Z2272 108) u112 112),Z3697⟩,⟨Z531,Z1535,(R u34 (R u18 Z2557 18) 34),(R Z3898 u8 8)⟩,⟨Z705,(R u108 (R u98 Z1840 98) 108),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3986⟩,⟨Z953,Z2041,Z3339,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4152 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u87 87),Z2094,Z3496⟩,⟨Z380,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z559,(R u34 Z1720 34),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u95 Z764 95),Z1894,(R Z2990 u62 62),Z4034⟩⟩,⟨⟨Z185,Z1245,(R u98 Z2148 98),Z3579⟩,⟨(R u1 Z426 1),(R Z1442 u96 96),(R Z2376 u112 112),Z3813⟩,⟨Z622,Z1765,Z2700,Z3947⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1942 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z237 65),Z1285,(R u108 Z2205 108),Z3639⟩,⟨(R Z509 u66 66),(R u95 Z1485 95),(R (R u48 Z2459 48) u64 64),Z3868⟩,⟨Z653,(R Z1796 u97 97),(R u120 Z2783 120),Z3970⟩,⟨(R u82 Z910 82),Z1985,Z3317,Z4104⟩⟩,⟨⟨Z315,(R u82 Z1332 82),Z2276,Z3719⟩,⟨Z536,(R Z1547 u96 96),(R u98 (R u82 Z2583 82) 98),(R Z3904 u8 8)⟩,⟨Z720,Z1855,Z2932,Z3995⟩,⟨(R u82 Z998 82),(R u120 Z2053 120),Z3424,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4131,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1021 u88 88),Z2067,Z3456⟩,⟨(R u23 Z320 23),Z1344,(R Z2297 u61 61),Z3743⟩,⟨Z544,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2598,(R Z3912 u8 8)⟩,⟨Z726,Z1874,Z2946,Z4004⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2103,Z3540⟩,⟨(R Z402 u88 88),Z1404,(R u48 Z2333 48),Z3792⟩,⟨(R Z590 u44 44),(R u98 Z1736 98),(R (R Z2673 u20 20) u56 56),Z3933⟩,⟨(R u48 Z781 48),(R Z1903 u97 97),Z2997,Z4042⟩⟩,⟨⟨(R u1 Z206 1),Z1256,(R u108 (R u98 Z2158 98) 108),Z3596⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3837⟩,⟨Z632,Z1777,Z2732,Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R u108 Z3113 108),Z4063⟩⟩,⟨⟨Z275,(R u18 Z1293 18),(R u108 Z2257 108),Z3668⟩,⟨Z519,(R u32 Z1501 32),Z2512,Z3883⟩,⟨Z663,(R u98 Z1826 98),(R u120 Z2795 120),Z3976⟩,⟨(R u23 Z934 23),(R (R Z2009 u111 111) u119 119),Z3324,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1039 23),Z2077,Z3464⟩,⟨Z333,(R (R Z1364 u31 31) u59 59),Z2307,Z3756⟩,⟨Z548,(R u32 (R u24 Z1623 24) 32),(R (R Z2619 u55 55) u59 59),(R (R Z3917 u8 8) u62 62)⟩,⟨(R Z748 u31 31),Z1881,(R (R Z2961 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4166 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u24 (R u23 Z1132 23) 24),(R Z2114 u97 97),Z3560⟩,⟨Z406,Z1423,Z2361,Z3800⟩,⟨(R u108 Z606 108),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3938⟩,⟨(R u48 Z790 48),(R u34 Z1911 34),Z3004,Z4047⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2170,Z3616⟩,⟨Z455,(R u95 Z1474 95),(R u63 Z2398 63),Z3849⟩,⟨Z638,Z1782,(R (R Z2750 u119 119) u125 125),(R Z3960 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1962,Z3223,Z4083⟩⟩,⟨⟨Z287,(R u18 Z1306 18),(R u108 Z2269 108),Z3686⟩,⟨Z528,Z1532,(R Z2538 u97 97),(R Z3895 u8 8)⟩,⟨Z670,(R u98 Z1837 98),(R u120 (R (R Z2908 u88 88) u119 119) 120),Z3983⟩,⟨(R Z941 u20 20),(R u48 Z2016 48),Z3333,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1058,Z2089,Z3489⟩,⟨(R Z347 u87 87),(R u95 Z1372 95),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z556,(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3921⟩,⟨(R u95 Z756 95),Z1888,Z2968,Z4014⟩⟩,⟨⟨Z173,Z1236,(R u34 Z2125 34),Z3575⟩,⟨(R u1 Z421 1),Z1430,Z2365,Z3808⟩,⟨Z619,Z1754,(R u120 Z2692 120),Z3942⟩,⟨Z805,(R u98 Z1936 98),Z3016,Z4053⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R (R Z2195 u44 44) u59 59),Z3632⟩,⟨Z492,Z1479,(R u48 Z2450 48),Z3861⟩,⟨Z650,Z1792,(R (R (R Z2779 u22 22) u56 56) u62 62),Z3965⟩,⟨(R u82 Z902 82),(R Z1982 u55 55),(R (R Z3227 u125 125) u128 128),Z4099⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R u108 Z2273 108),Z3703⟩,⟨Z532,Z1536,(R u34 (R u18 Z2560 18) 34),(R Z3899 u8 8)⟩,⟨Z717,(R u98 Z1841 98),Z2912,Z3991⟩,⟨Z963,(R u120 Z2043 120),Z3341,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1075 u87 87),Z2096,Z3498⟩,⟨Z383,Z1394,(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z560,(R u34 Z1724 34),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R u95 Z767 95),Z1898,(R Z2991 u62 62),Z4036⟩⟩,⟨⟨Z186,Z1247,(R u98 Z2151 98),Z3589⟩,⟨(R u65 Z437 65),Z1447,(R Z2377 u112 112),Z3817⟩,⟨Z624,Z1766,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z238 65),Z1286,Z2211,Z3641⟩,⟨Z512,(R u95 Z1487 95),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3875⟩,⟨Z654,Z1799,Z2787,Z3971⟩,⟨(R u82 Z912 82),Z1997,Z3318,Z4106⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1334 82),Z2281,Z3722⟩,⟨Z539,(R Z1548 u96 96),(R u98 (R u82 Z2586 82) 98),(R Z3906 u8 8)⟩,⟨Z721,Z1866,(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨(R u82 Z999 82),(R u120 Z2056 120),Z3427,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2070,Z3460⟩,⟨Z328,Z1349,(R Z2299 u61 61),Z3745⟩,⟨Z545,(R u32 (R u24 Z1617 24) 32),Z2604,(R Z3913 u8 8)⟩,⟨Z729,Z1875,Z2948,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2106,Z3543⟩,⟨(R Z403 u88 88),(R u32 Z1406 32),(R u48 Z2342 48),Z3793⟩,⟨Z593,(R u98 Z1737 98),(R u120 Z2678 120),Z3934⟩,⟨(R u48 Z784 48),(R Z1904 u97 97),Z2998,Z4043⟩⟩,⟨⟨(R u1 Z207 1),Z1259,(R u98 Z2160 98),Z3602⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3842⟩,⟨Z633,Z1778,Z2736,Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R (R Z3119 u123 123) u128 128),(R Z4064 u62 62)⟩⟩,⟨⟨Z276,(R u18 Z1297 18),(R u108 Z2258 108),Z3670⟩,⟨Z522,(R u32 Z1503 32),Z2513,Z3884⟩,⟨Z664,(R u108 (R u98 Z1827 98) 108),Z2804,Z3978⟩,⟨(R u23 Z935 23),(R (R Z2010 u111 111) u119 119),Z3325,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1043,Z2080,Z3465⟩,⟨Z335,(R (R Z1366 u31 31) u59 59),Z2309,Z3758⟩,⟨Z551,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R Z749 u31 31),Z1882,(R Z2963 u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4167 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 (R u23 Z1135 23) 24),(R Z2115 u97 97),Z3561⟩,⟨(R u1 Z411 1),Z1424,Z2362,Z3801⟩,⟨(R u108 Z609 108),Z1746,Z2682,(R Z3939 u62 62)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1916 34),Z3010,Z4048⟩⟩,⟨⟨(R u65 Z225 65),Z1271,Z2185,Z3618⟩,⟨Z478,(R u95 Z1475 95),(R u63 Z2399 63),Z3854⟩,⟨Z645,Z1789,(R Z2751 u125 125),Z3961⟩,⟨(R u82 (R u65 Z866 65) 82),Z1965,(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨Z288,(R u82 Z1316 82),(R (R u108 Z2270 108) u112 112),Z3688⟩,⟨Z529,Z1533,(R Z2539 u97 97),(R Z3896 u8 8)⟩,⟨Z671,(R u98 Z1838 98),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3984⟩,⟨Z951,(R (R Z2034 u8 8) u56 56),Z3335,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4150,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1059,Z2091,Z3493⟩,⟨(R Z349 u87 87),(R u95 Z1379 95),(R Z2324 u111 111),Z3764⟩,⟨Z557,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u95 Z758 95),Z1892,Z2969,(R Z4015 u62 62)⟩⟩,⟨⟨Z175,Z1239,(R u34 Z2134 34),Z3577⟩,⟨(R u1 Z423 1),Z1436,Z2374,Z3809⟩,⟨Z620,Z1763,Z2693,Z3944⟩,⟨Z808,(R u98 Z1937 98),Z3017,Z4054⟩⟩,⟨⟨(R u65 Z232 65),Z1282,(R Z2196 u59 59),Z3633⟩,⟨Z497,Z1481,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3864⟩,⟨Z651,(R Z1794 u97 97),(R u120 Z2781 120),Z3967⟩,⟨(R u82 Z903 82),(R Z1983 u55 55),(R Z3229 u128 128),(R Z4101 u62 62)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R (R u108 Z2274 108) u112 112),Z3704⟩,⟨Z533,Z1545,(R u34 (R u18 Z2561 18) 34),(R Z3901 u8 8)⟩,⟨Z718,Z1852,Z2920,Z3993⟩,⟨(R Z964 u87 87),Z2044,Z3372,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),Z2097,Z3500⟩,⟨Z386,(R u32 Z1395 32),Z2329,Z3784⟩,⟨Z562,(R u34 Z1726 34),Z2647,Z3929⟩,⟨(R Z772 u111 111),(R Z1899 u97 97),Z2992,Z4038⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R u98 Z2152 98),Z3591⟩,⟨(R u65 Z441 65),Z1452,(R Z2381 u112 112),Z3823⟩,⟨Z628,Z1768,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z830,(R u98 Z1944 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z239 65),Z1287,(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z513,Z1490,Z2488,Z3880⟩,⟨Z657,(R u34 Z1800 34),Z2788,Z3973⟩,⟨(R u82 Z914 82),(R (R Z2005 u111 111) u119 119),Z3319,Z4107⟩⟩,⟨⟨(R u23 Z317 23),Z1337,Z2283,Z3724⟩,⟨Z541,(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2587 82) 98),(R Z3907 u8 8)⟩,⟨Z722,Z1867,(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1000 82),(R Z2059 u112 112),Z3428,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1037 23),Z2074,Z3462⟩,⟨Z330,Z1355,(R Z2300 u61 61),Z3746⟩,⟨Z546,(R u32 Z1618 32),(R (R Z2615 u55 55) u59 59),(R Z3915 u8 8)⟩,⟨Z735,Z1877,(R (R Z2959 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4161 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1126 u88 88),Z2109,Z3553⟩,⟨(R Z404 u88 88),(R u32 Z1407 32),(R u48 Z2344 48),Z3794⟩,⟨(R u108 Z600 108),(R u98 Z1739 98),(R u120 Z2679 120),Z3935⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1906 34),Z3001,Z4044⟩⟩,⟨⟨(R u1 Z211 1),Z1260,(R u98 Z2161 98),Z3613⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3847⟩,⟨Z634,Z1779,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z3220,Z4079⟩⟩,⟨⟨Z277,(R u18 Z1303 18),(R u108 Z2259 108),Z3680⟩,⟨Z524,(R u32 Z1512 32),Z2525,Z3885⟩,⟨Z665,(R u98 Z1828 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3979⟩,⟨(R u23 Z936 23),Z2011,Z3327,(R Z4113 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1048 u22 22),Z2083,Z3467⟩,⟨Z341,(R (R Z1367 u31 31) u59 59),Z2311,Z3760⟩,⟨Z554,(R u34 (R u1 Z1663 1) 34),Z2623,Z3919⟩,⟨(R Z750 u31 31),Z1886,(R (R Z2964 u123 123) u125 125),Z4012⟩⟩,⟨⟨Z139,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2117,Z3572⟩,⟨(R u1 Z417 1),Z1428,Z2363,Z3803⟩,⟨Z612,Z1751,(R u120 Z2690 120),Z3940⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1917 34),Z3013,(R Z4049 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R (R Z2191 u44 44) u59 59),Z3619⟩,⟨Z486,(R u95 Z1476 95),(R u63 Z2401 63),Z3858⟩,⟨Z646,Z1790,(R (R Z2752 u119 119) u125 125),Z3962⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1971,(R (R Z3225 u125 125) u128 128),Z4093⟩⟩,⟨⟨Z289,(R u82 Z1319 82),(R (R u108 Z2271 108) u112 112),Z3690⟩,⟨Z530,Z1534,(R u34 (R u18 Z2551 18) 34),(R Z3897 u8 8)⟩,⟨Z697,(R u108 (R u98 Z1839 98) 108),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3985⟩,⟨Z952,(R u120 Z2040 120),Z3337,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4151 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2093,Z3495⟩,⟨(R Z352 u87 87),(R u95 Z1384 95),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z558,(R u34 Z1719 34),(R Z2644 u123 123),Z3924⟩,⟨(R u95 Z762 95),Z1893,Z2981,(R Z4016 u62 62)⟩⟩,⟨⟨Z184,Z1242,(R u108 (R u98 Z2145 98) 108),Z3578⟩,⟨(R u1 Z424 1),(R Z1441 u96 96),Z2375,Z3810⟩,⟨Z621,Z1764,Z2697,Z3945⟩,⟨Z814,(R u98 Z1938 98),Z3071,Z4055⟩⟩,⟨⟨(R u65 Z233 65),Z1283,(R u108 Z2198 108),Z3635⟩,⟨Z498,(R u95 Z1484 95),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3866⟩,⟨Z652,(R Z1795 u97 97),(R u120 Z2782 120),Z3969⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4103⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1331 82),(R (R u108 Z2275 108) u112 112),Z3706⟩,⟨Z534,Z1546,(R u98 (R u82 Z2577 82) 98),(R Z3902 u8 8)⟩,⟨Z719,Z1854,Z2922,Z3994⟩,⟨(R Z966 u87 87),(R u120 Z2047 120),Z3422,(R Z4123 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),Z2100,Z3524⟩,⟨(R Z400 u88 88),(R u32 Z1400 32),(R u48 Z2330 48),Z3787⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),Z2655,Z3930⟩,⟨Z777,(R Z1900 u97 97),Z2994,Z4039⟩⟩,⟨⟨Z194,Z1251,(R u108 (R u98 Z2154 98) 108),Z3594⟩,⟨(R u65 Z443 65),Z1453,(R u63 (R u48 Z2385 48) 63),Z3830⟩,⟨Z630,Z1769,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4060⟩⟩,⟨⟨Z244,Z1288,(R u108 Z2252 108),Z3644⟩,⟨Z517,(R Z1498 u125 125),Z2499,Z3881⟩,⟨Z659,(R u34 Z1802 34),(R u120 Z2793 120),Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2006 u111 111),Z3321,Z4108⟩⟩,⟨⟨Z318,Z1341,Z2285,Z3735⟩,⟨Z542,(R u127 (R u95 Z1595 95) 127),Z2594,(R Z3908 u8 8)⟩,⟨Z723,Z1868,(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨(R u82 Z1011 82),Z2064,Z3437,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
