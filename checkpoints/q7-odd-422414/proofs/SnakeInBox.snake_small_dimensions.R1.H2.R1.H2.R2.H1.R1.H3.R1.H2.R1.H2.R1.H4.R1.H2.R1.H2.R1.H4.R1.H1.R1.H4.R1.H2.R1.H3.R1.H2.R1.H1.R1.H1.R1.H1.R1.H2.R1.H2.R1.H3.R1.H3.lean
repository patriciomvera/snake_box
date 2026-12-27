import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1305694 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 33539064422427) (lf 893029) (lf 10469212184)) (node (lf 47830433718279) (lf 56630687883271) (lf 64329148555315) (lf 12482953274)) (node (lf 1482915) (lf 53331750412305) (lf 3227941) (lf 138554169589866)) (node (lf 11142112669538808283150) (lf 12765570287955625001034) (lf 3342691) (lf 11142112669538808283150))) (node (node (lf 891803995751907463) (lf 1548349) (lf 7584161833) (lf 102265050841116)) (node (lf 14698127515) (lf 8560262142083443769480) (lf 8658002009) (lf 933955)) (node (lf 11745419399) (lf 132506252353737) (lf 3309875) (lf 11745419399)) (node (lf 11879702697) (lf 53332555767837) (lf 3441009) (lf 11879702697))) (node (node (lf 15944059559947) (lf 9298010295745849426076) (lf 68727060930667) (lf 13825761358)) (node (lf 121508719763613) (lf 129207314768011) (lf 139104597410012) (lf 15704342614)) (node (lf 58827831894059) (lf 102158438020455122562727954) (lf 3342661) (lf 58827831894059)) (node (lf 12148170899) (lf 8265136760400524181660) (lf 3187075) (lf 12148170899))) (node (node (lf 1812127763) (lf 811075) (lf 9298226494919463764140) (lf 16912769148)) (node (lf 1319057) (lf 15906611405) (lf 3293443) (lf 131956428636256)) (node (lf 7315365933) (lf 52232775721031) (lf 3473751) (lf 7315365933)) (node (lf 1515699) (lf 106390194929471083827036192) (lf 85771570872336) (lf 1515699)))) (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 1941733) (lf 13825064984)) (node (lf 31337759301653) (lf 13826056326) (lf 1666395641519685682) (lf 15369453626)) (node (lf 1482925) (lf 62127843418129) (lf 3162407) (lf 1482925)) (node (lf 11812593834) (lf 121510733373595) (lf 3457383) (lf 11812593834))) (node (node (lf 92918464454791) (lf 68723570745373) (lf 1925227) (lf 123155772080156)) (node (lf 14698111123) (lf 43435877294091) (lf 1693423836420964408) (lf 123159127523406)) (node (lf 2751782921) (lf 8265082710607389065360) (lf 3391803) (lf 2751782921)) (node (lf 16174686381) (lf 68725718556701) (lf 3539313) (lf 16174686381))) (node (node (lf 918828892453732493) (lf 12685090977) (lf 68726792478765) (lf 14631067738)) (node (lf 10738679958) (lf 6241755211) (lf 1056863) (lf 123159932829786)) (node (lf 129205167038635) (lf 1744981) (lf 3342667) (lf 129205167038635)) (node (lf 1482805) (lf 9298167940976408625308) (lf 3416479) (lf 1482805))) (node (node (lf 10403111059) (lf 1876169) (lf 13577380161132188991568) (lf 11677646894)) (node (lf 15100813469) (lf 12322848423588720623686) (lf 3449251) (lf 15705350250)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 3391835) (lf 12685025453)) (node (lf 12013854871) (lf 123709622460577) (lf 102264245534736) (lf 12013854871)))) (node (node (node (lf 1105927) (lf 103916399648923) (lf 1612345848116297766) (lf 1875992)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 7852679253) (lf 12483182650)) (node (lf 1368103) (lf 62128917192721) (lf 3408175) (lf 1368103)) (node (lf 26941189365777) (lf 120960977551514) (lf 3441003) (lf 26941189365777))) (node (node (lf 5033287691) (lf 16980091067) (lf 1630362445917274154) (lf 131951865233436)) (node (lf 120409073868939) (lf 58829979607051) (lf 68727329366109) (lf 131955220676686)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3522875) (lf 15637749927)) (node (lf 132503030800529) (lf 139103322218715) (lf 3506547) (lf 132503030800529))) (node (node (lf 43433863553039) (lf 12617973936) (lf 110016824868412175078228012) (lf 835619)) (node (lf 1318945) (lf 7315628109) (lf 1056893) (lf 128657491050586)) (node (lf 129205167022219) (lf 14832804051) (lf 3457359) (lf 129205167022219)) (node (lf 12416622771) (lf 6376087639) (lf 3359103) (lf 12416622771))) (node (node (lf 14161436819) (lf 125358554317000) (lf 132507057856721) (lf 15369355310)) (node (lf 417827) (lf 114363102478534) (lf 3383707) (lf 16912449637)) (node (lf 15906349229) (lf 6510288983) (lf 3318163) (lf 15906349229)) (node (lf 1515577) (lf 123709555343520) (lf 123154966773776) (lf 1515577)))) (node (node (node (lf 4765048839) (lf 103366643826858) (lf 7584161895) (lf 933912)) (node (lf 50031738724379) (lf 14564335817) (lf 139104664330421) (lf 15033172035)) (node (lf 10847144904496058220550) (lf 132505178595529) (lf 3522863) (lf 10847144904496058220550)) (node (lf 62125695639569) (lf 53332555816989) (lf 3342701) (lf 62125695639569))) (node (node (lf 11476885643) (lf 16980091061) (lf 129758144512170) (lf 11678277678)) (node (lf 85837127663781805736280084) (lf 129207314784459) (lf 14020102025498824769596) (lf 15033172054)) (node (lf 15637749897) (lf 63227623530515) (lf 3178821) (lf 15637749897)) (node (lf 63225878454323) (lf 139103322218709) (lf 3424633) (lf 63225878454323))) (node (node (lf 114910844690577) (lf 103366442483872) (lf 139104127639725) (lf 16107462768)) (node (lf 53328528744465) (lf 15906480331) (lf 1056865) (lf 15033213024)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3342675) (lf 8633913990596238000266)) (node (lf 16443187381) (lf 106390194929471084095537232) (lf 3473791) (lf 16443187381))) (node (node (lf 98966516703378) (lf 56630687899719) (lf 132506990543024) (lf 11677876270)) (node (lf 1466531) (lf 1712209) (lf 3375389) (lf 933990)) (node (lf 34637770711055) (lf 15034163412) (lf 3473761) (lf 34637770711055)) (node (lf 1515701) (lf 15302680738) (lf 128652524994576) (lf 1515701))))) (node (node (node (node (lf 1138823) (lf 34638576115755) (lf 958565) (lf 1335320)) (node (lf 1237139) (lf 98530627489893313900199942) (lf 64329148424243) (lf 119859250413626)) (node (lf 1417385) (lf 62127843434513) (lf 3260709) (lf 16107061360)) (node (lf 97318524510375) (lf 12765570287955625000986) (lf 3359079) (lf 97318524510375))) (node (node (lf 13745036271623) (lf 33539064438813) (lf 132506789159081) (lf 113260167282716)) (node (lf 120407060603027) (lf 1663051) (lf 7852597305) (lf 16912449603)) (node (lf 783718705347707014) (lf 123709085524113) (lf 3326259) (lf 783718705347707014)) (node (lf 11879702673) (lf 68725987057741) (lf 3457393) (lf 11879702673))) (node (node (lf 24740957921293) (lf 4228341807) (lf 62129722712141) (lf 704547)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 139104597409980) (lf 16107044950)) (node (lf 90067113590792198824411146) (lf 120410819158163) (lf 3211591) (lf 90067113590792198824411146)) (node (lf 102816485367955) (lf 9298167940976811344028) (lf 3219847) (lf 102816485367955))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 102266258800686)) (node (lf 15100813457) (lf 1695823) (lf 3326211) (lf 15033319520)) (node (lf 11879686315) (lf 52232641470535) (lf 3490135) (lf 11879686315)) (node (lf 12416508055) (lf 106390194929469984315408416) (lf 9663963152) (lf 12416508055)))) (node (node (node (lf 1335435) (lf 11584825526706189451290) (lf 2007269) (lf 704536)) (node (lf 31337759301641) (lf 1646665) (lf 1666395090623021106) (lf 12483084346)) (node (lf 1876141) (lf 62128917192777) (lf 3211559) (lf 1876141)) (node (lf 11812593830) (lf 120410684874907) (lf 3506535) (lf 11812593830))) (node (node (lf 92368641532038) (lf 12685107381) (lf 59930565173323) (lf 15369207836)) (node (lf 12550627467) (lf 58829979639883) (lf 1693423836420833336) (lf 15369617486)) (node (lf 3825606697) (lf 8855378520966094717072) (lf 3440955) (lf 3825606697)) (node (lf 132503030833297) (lf 68725718491165) (lf 3359091) (lf 132503030833297))) (node (node (lf 25839664226315) (lf 12685025441) (lf 68727060930637) (lf 15033172003)) (node (lf 1310874) (lf 7315497035) (lf 1056831) (lf 14630559834)) (node (lf 102816082649227) (lf 6241820755) (lf 3359055) (lf 102816082649227)) (node (lf 3825639475) (lf 6510338139) (lf 3441021) (lf 3825639475))) (node (node (lf 14161207443) (lf 1745101) (lf 13577380161132188991536) (lf 119858445107246)) (node (lf 15100813457) (lf 12322848423588720623630) (lf 3482023) (lf 16107044965)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 3440987) (lf 11879686285)) (node (lf 1466519) (lf 123709823844560) (lf 113259361976336) (lf 1466519)))) (node (node (node (lf 1006706695) (lf 103916399583387) (lf 1612345848116068390) (lf 835608)) (node (lf 1269787) (lf 14564270279) (lf 7852679221) (lf 138550948364346)) (node (lf 56628003282983) (lf 123709085573325) (lf 3440943) (lf 56628003282983)) (node (lf 26941189333009) (lf 120410617757850) (lf 3457387) (lf 26941189333009))) (node (node (lf 5033385995) (lf 139100906021045) (lf 1630361895557480490) (lf 10469916700)) (node (lf 8043618171440365453450) (lf 99740291233316286277107722) (lf 68726792364093) (lf 13825359950)) (node (lf 12416589993) (lf 1728595) (lf 3162431) (lf 12416589993)) (node (lf 16174686353) (lf 123709890977949) (lf 3252619) (lf 16174686353))) (node (node (lf 26939175854093) (lf 12617973920) (lf 139104396091627) (lf 1335398)) (node (lf 18143888220177) (lf 7315496973) (lf 8658067569) (lf 131956025983066)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3490127) (lf 6862972516324592599178)) (node (lf 12685058227) (lf 6376087631) (lf 3383707) (lf 12685058227))) (node (node (lf 15944596496403) (lf 1630279) (lf 132507057660081) (lf 11677777966)) (node (lf 811043) (lf 13960339658) (lf 3522833) (lf 16913309820)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 3375457) (lf 8707709976289488486540)) (node (lf 3825639449) (lf 63229100089443) (lf 9664503824) (lf 3825639449)))) (node (node (node (lf 11208417415) (lf 103366643826842) (lf 7047274569) (lf 16912449560)) (node (lf 10537361555) (lf 15638077641) (lf 138554908639412) (lf 1876035)) (node (lf 11745435815) (lf 132506252353743) (lf 3211569) (lf 11745435815)) (node (lf 11215841098488869093392) (lf 68725718605901) (lf 3285391) (lf 11215841098488869093392))) (node (node (lf 13624369291) (lf 12684992669) (lf 129758144315562) (lf 12482723875)) (node (lf 85837127663781805736280076) (lf 129207314800843) (lf 14020102025498287898684) (lf 827478)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3195205) (lf 8560118009301034123400)) (node (lf 63225878437907) (lf 139103322218701) (lf 3449251) (lf 63225878437907))) (node (node (lf 792721505079361672) (lf 581699) (lf 139104396091597) (lf 933923)) (node (lf 10805813393) (lf 14832771277) (lf 8657969249) (lf 15369764960)) (node (lf 8633913991695749628042) (lf 14832803989) (lf 3359063) (lf 8633913991695749628042)) (node (lf 16443220149) (lf 106389051217826615441096736) (lf 3506559) (lf 16443220149))) (node (node (lf 116560313360530) (lf 56630687948871) (lf 132506722107568) (lf 138550143057966)) (node (lf 1859747) (lf 62127843434573) (lf 3522845) (lf 16912449638)) (node (lf 11142112670088899674150) (lf 14564360392) (lf 3490145) (lf 11142112670088899674150)) (node (lf 1515689) (lf 1876069) (lf 131951059927056) (lf 1515689))))) (node (node (node (node (lf 1204359) (lf 11584834534455804051498) (lf 1876195) (lf 11677319192)) (node (lf 1237127) (lf 113812943986823) (lf 1666395641519816786) (lf 123157785346106)) (node (lf 1482921) (lf 62128917192781) (lf 3309861) (lf 138554572243056)) (node (lf 96768768688294) (lf 12765570287955624935450) (lf 3408231) (lf 96768768688294))) (node (node (lf 22541666230281) (lf 68723570860061) (lf 131957033566376) (lf 10469687324)) (node (lf 120409073885339) (lf 50033081294923) (lf 8657903705) (lf 13825130574)) (node (lf 1384489) (lf 132505178546321) (lf 3211577) (lf 1384489)) (node (lf 16174686383) (lf 53332555702301) (lf 3482023) (lf 16174686383))) (node (node (lf 42333143965709) (lf 174826577149998) (lf 62129722712109) (lf 1335382)) (node (lf 8117414157133615939724) (lf 1053955576194228362) (lf 139104597278908) (lf 933974)) (node (lf 102816082665643) (lf 14228807826) (lf 3424585) (lf 102816082665643)) (node (lf 12550824083) (lf 9298167940976811278492) (lf 3375485) (lf 12550824083))) (node (node (lf 5570224147) (lf 1679561) (lf 1974385) (lf 11677491246)) (node (lf 1843361) (lf 44535523139599) (lf 3350935) (lf 138553498501216)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 3539287) (lf 12684992683)) (node (lf 1515687) (lf 123709890961569) (lf 10939924496) (lf 1515687)))) (node (node (node (lf 1335443) (lf 11584834533905444192282) (lf 57731273482311) (lf 14630469656)) (node (lf 31337759285257) (lf 7047028807) (lf 2007157) (lf 128655343566906)) (node (lf 1876149) (lf 53331750363153) (lf 3260711) (lf 1876149)) (node (lf 11745444006) (lf 120960977617098) (lf 3359083) (lf 11745444006))) (node (node (lf 109962438189190) (lf 12685107373) (lf 1630362445917470794) (lf 10469818396)) (node (lf 14698111115) (lf 50033081278475) (lf 1693423835615526968) (lf 13825261646)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 3473723) (lf 11879653543)) (node (lf 11879653521) (lf 123709890978005) (lf 3391859) (lf 11879653521))) (node (node (lf 43431850270731) (lf 12416589985) (lf 68727060930605) (lf 15033720928)) (node (lf 1310870) (lf 6241787981) (lf 778303) (lf 15369715802)) (node (lf 129205167055019) (lf 7852499029) (lf 3408207) (lf 129205167055019)) (node (lf 7852171315) (lf 6510338135) (lf 3506557) (lf 7852171315))) (node (node (lf 12013756563) (lf 1876173) (lf 13577380161132188794928) (lf 123156980039726)) (node (lf 319523) (lf 12322848423588720590862) (lf 3514795) (lf 16108003440)) (node (lf 15906250925) (lf 1777753) (lf 3473755) (lf 15906250925)) (node (lf 1368215) (lf 123709823844512) (lf 9664380944) (lf 1368215)))) (node (node (node (lf 1543626759) (lf 102816351084699) (lf 1612345298024710182) (lf 15704342552)) (node (lf 32437539397651) (lf 15638012103) (lf 8389566549) (lf 704579)) (node (lf 56628003266567) (lf 132505178595533) (lf 3457327) (lf 56628003266567)) (node (lf 62125695688721) (lf 1810525) (lf 3539307) (lf 62125695688721))) (node (node (lf 5033517067) (lf 139100906021037) (lf 130307900137643) (lf 138548935098396)) (node (lf 85835946946058649289785356) (lf 120410416455883) (lf 14020102025498824900700) (lf 138552290541646)) (node (lf 11879653513) (lf 50033618231379) (lf 3350935) (lf 11879653513)) (node (lf 8855234388183685070992) (lf 139103053766869) (lf 3375481) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849072136) (lf 12617908384) (lf 132507057873101) (lf 15704809578)) (node (lf 53328528777241) (lf 14027432139) (lf 8658067553) (lf 14630666330)) (node (lf 8633913991695816810658) (lf 14832836821) (lf 3539279) (lf 8633913991695816810658)) (node (lf 16443154611) (lf 6376054863) (lf 3408255) (lf 16443154611))) (node (node (lf 29139004497941) (lf 47834058006599) (lf 132506990739664) (lf 128654538260526)) (node (lf 1368227) (lf 13960339654) (lf 3375385) (lf 15704342630)) (node (lf 1433647) (lf 5973401625) (lf 3408225) (lf 1433647)) (node (lf 3825541145) (lf 106993846205060452603936802) (lf 15369109520) (lf 3825541145)))) (node (node (node (lf 13355901063) (lf 103366643761306) (lf 7047274537) (lf 10940022812)) (node (lf 10537361547) (lf 14027399305) (lf 134705476960436) (lf 835651)) (node (lf 96218610196615) (lf 132506252353741) (lf 3162419) (lf 96218610196615)) (node (lf 11879702701) (lf 51133398229021) (lf 3375473) (lf 11879702701))) (node (node (lf 13624500363) (lf 16980091053) (lf 129207784521898) (lf 12483584058)) (node (lf 85837127663781805736230924) (lf 120410416439435) (lf 139104664527037) (lf 1876054)) (node (lf 1400875) (lf 50033618214931) (lf 3260741) (lf 1400875)) (node (lf 11289668610479358230546) (lf 123709890863261) (lf 3473785) (lf 11289668610479358230546))) (node (node (lf 936845490254913676) (lf 614467) (lf 139104396091565) (lf 1335410)) (node (lf 1319069) (lf 15906513101) (lf 3162371) (lf 15033221216)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3408215) (lf 1417261)) (node (lf 12416606375) (lf 106390194929471084095537184) (lf 3539327) (lf 12416606375))) (node (node (lf 1237015) (lf 47834057990151) (lf 1085497268139327664) (lf 12482797626)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 3178789) (lf 131957099724906)) (node (lf 11142049619144025096206) (lf 15034163400) (lf 3514795) (lf 11142049619144025096206)) (node (lf 1531963) (lf 827491) (lf 9664610320) (lf 1531963))))) (node (node (node (node (lf 1335431) (lf 11584834534455804051482) (lf 1908965) (lf 12482723864)) (node (lf 13745439023113) (lf 13423403142) (lf 1666395641519816754) (lf 12483076154)) (node (lf 1876137) (lf 53331750395921) (lf 3326245) (lf 16912449650)) (node (lf 96768768688294) (lf 12765570287405265141786) (lf 3424615) (lf 96768768688294))) (node (node (lf 40133852274697) (lf 68723570810909) (lf 128108407095464) (lf 119857237147676)) (node (lf 12550627475) (lf 58829174317131) (lf 1693423836420964440) (lf 119860592590926)) (node (lf 3288670247) (lf 132506252353681) (lf 3359035) (lf 3288670247)) (node (lf 11879686289) (lf 68725987057693) (lf 3506545) (lf 11879686289))) (node (node (lf 918828892453707914) (lf 12685090993) (lf 68726792478797) (lf 14630469667)) (node (lf 10805797015) (lf 1053962173263995018) (lf 139104060407996) (lf 16912449622)) (node (lf 129204361732267) (lf 14631461010) (lf 3490121) (lf 129204361732267)) (node (lf 837768498751226002) (lf 9298154428528259072156) (lf 3391869) (lf 837768498751226002))) (node (node (lf 5570453523) (lf 1745097) (lf 62129722695761) (lf 113261375242286)) (node (lf 10805813393) (lf 44535523106831) (lf 3416479) (lf 1876070)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3359067) (lf 15906218155)) (node (lf 1515671) (lf 123709890896033) (lf 95667175669776) (lf 1515671)))) (node (node (node (lf 89070240874630) (lf 103916399648939) (lf 1612345848116297798) (lf 15033171992)) (node (lf 84628054252200188107210772) (lf 99135754527527676485877768) (lf 8389566579) (lf 131953878499386)) (node (lf 1026919682631073954) (lf 62127843385361) (lf 3162411) (lf 1026919682631073954)) (node (lf 1450033) (lf 120960977617050) (lf 3391851) (lf 1450033))) (node (node (lf 1138699) (lf 12685107357) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 14698373275) (lf 58829174300683) (lf 2072701) (lf 128656685744206)) (node (lf 12416524455) (lf 8855446076609906933904) (lf 3506491) (lf 12416524455)) (node (lf 16174686377) (lf 123709890977997) (lf 3424627) (lf 16174686377))) (node (node (lf 43431850270727) (lf 103366442483872) (lf 110016382146554406048989228) (lf 1876003)) (node (lf 1261718) (lf 7315529805) (lf 210015311609918) (lf 14630568026)) (node (lf 129204361715851) (lf 14564368595) (lf 3440975) (lf 129204361715851)) (node (lf 7852204085) (lf 6510338127) (lf 3539325) (lf 7852204085))) (node (node (lf 14161240211) (lf 1876181) (lf 13577380161131920359472) (lf 11677769774)) (node (lf 352291) (lf 114912858300615) (lf 3547567) (lf 1876082)) (node (lf 12684992653) (lf 5973401685) (lf 3490139) (lf 12684992653)) (node (lf 101167016493206) (lf 123709823778976) (lf 119856431841296) (lf 101167016493206)))) (node (node (node (lf 2617368583) (lf 846779546229620890) (lf 1908841) (lf 16107044888)) (node (lf 50029725442067) (lf 13490512009) (lf 8389566517) (lf 14630469699)) (node (lf 10846892702916925472774) (lf 123709085573321) (lf 3506479) (lf 10846892702916925472774)) (node (lf 62125695672337) (lf 68725987057755) (lf 3244397) (lf 62125695672337))) (node (node (lf 10403029131) (lf 12685058205) (lf 129758144512202) (lf 11677319203)) (node (lf 85837127537679366701088780) (lf 129206509478091) (lf 14020102025498824900668) (lf 14630469718)) (node (lf 15637815465) (lf 63227757764691) (lf 3547567) (lf 15637815465)) (node (lf 1466419) (lf 139103053766861) (lf 3408249) (lf 1466419))) (node (node (lf 82209907429036952849055752) (lf 12349472928) (lf 139104127639757) (lf 16107044899)) (node (lf 53328528777233) (lf 14832738507) (lf 1056881) (lf 138553095848026)) (node (lf 8633859947400709554314) (lf 16443449557) (lf 3277139) (lf 8633859947400709554314)) (node (lf 12685090997) (lf 1843297) (lf 3441023) (lf 12685090997))) (node (node (lf 46731190542357) (lf 56630151028807) (lf 132506990739632) (lf 131953073193006)) (node (lf 1400995) (lf 13893189830) (lf 3522841) (lf 16107044966)) (node (lf 34637770743847) (lf 6510288921) (lf 3440993) (lf 34637770743847)) (node (lf 1405154423310975000) (lf 106994141370980030466244642) (lf 9664512016) (lf 1405154423310975000)))) (node (node (node (lf 13356032135) (lf 102816283967642) (lf 7584161865) (lf 95667980976156)) (node (lf 12550643867) (lf 15638143177) (lf 8658002025) (lf 16107044931)) (node (lf 11342766215) (lf 123709085556881) (lf 3277107) (lf 11342766215)) (node (lf 132503030849709) (lf 68725718605853) (lf 3408241) (lf 132503030849709))) (node (node (lf 909820593553113227) (lf 16980091037) (lf 1941613) (lf 13825064995)) (node (lf 121506840682651) (lf 129206509461643) (lf 139104127525053) (lf 835670)) (node (lf 32438747504683) (lf 63227757748243) (lf 3293509) (lf 32438747504683)) (node (lf 12550840499) (lf 139103322218653) (lf 3506553) (lf 12550840499))) (node (node (lf 1204243) (lf 680003) (lf 8855504637150434525356) (lf 16912449571)) (node (lf 15100813469) (lf 14027432077) (lf 3187075) (lf 128657893703776)) (node (lf 7315267629) (lf 52232775721043) (lf 3424599) (lf 7315267629)) (node (lf 12416606359) (lf 106390194929471084095471648) (lf 9663873040) (lf 12416606359))) (node (node (lf 47830433718291) (lf 56630151012359) (lf 64329148555347) (lf 113262180548666)) (node (lf 1384611) (lf 62128917192783) (lf 3195173) (lf 15704408170)) (node (lf 11142112670088899674126) (lf 1794139) (lf 3539297) (lf 11142112670088899674126)) (node (lf 33539064487963) (lf 860261) (lf 138548129792016) (lf 33539064487963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c262f881950cd9 0x103a228c40108a1 0x1042385c25b04c2 0x9c2386c0ed01e6) (w 0xa44179470f8532 0x174c2c1471185ee 0x1c5620c86dc8e27 0x185a38bc3770c25)) (q (w 0x1b7238cc6e106ee 0x24c10d47178e2e 0x1c762dd85b88e37 0x1c7e2dc85bb0b41) (w 0x16ec2bb472188de 0xf84392c5b90e47 0x129a394c4ab0e4f 0x1744267472b8832))) (q (q (w 0x174c2da472d89e2 0x1cc62e985728e5f 0x15cc399c5d30ba1 0x1cde1f08735899e) (w 0x17da39cc7130b69 0x162239dc6f70622 0x1ccc2da473d89d6 0x1cac39fc4cf0e67)) (q (w 0x1d0e1bb860a8e83 0x1c3a3a2c2bb0719 0x174c2ce474785aa 0x15cc1f047498ba2) (w 0x1d36390872a8e97 0x18c23a7c3750c1d 0x133a3a8c6d30732 0x9cc17b47538bb6)))) (q (q (q (w 0x1d5e13982f48eab 0x1d6618880d907c1 0x1d6e1e583cd0d6d 0x1d6c35c83d10d91) (w 0x1d760a0817e8eb7 0x109a28ec5c10a39 0x1c7c235475f852a 0x110420c8761895a)) (q (w 0x88438d476389a2 0x1d9607280cc8e37 0x1d1a3b3c45308e9 0xe3c1f683ef069e) (w 0x17242ba47478722 0xc6c1f847698b8e 0x1db6322800e8ed7 0x15ea3b7c4f10b89))) (q (q (w 0x16942a847718afa 0x1dce0d782568aa3 0x154a3bac32107e1 0x1dde28b85538afa) (w 0x15cc2b3c5d30acd 0x13b6276852e8ef3 0x15ba297c5c90a51 0x192400744ed89da)) (q (w 0x1dee2b385c48c93 0x3a3bec661001d 0x18f4007477f8c9a 0x98c27285408c7b) (w 0xc5c13847818a0e 0xfc41dd83b90f07 0xebc3c1478587da 0x175e2eb84ce8f07))))) (q (q (q (q (w 0xeee1dd83b904e1 0x131c3c3c16d04a9 0xad41c84789847a 0xf5435b478b876e) (w 0x13ac28a478d87a6 0xf3c1ea86b88a2b 0x1e4618982708f1f 0x1e4e05480ad001d)) (q (w 0x1e56204840b0981 0x156a3cbc5bb0abd 0x1e662da855b8ba6 0x9c424e82dd0981) (w 0x1e762d285d88f37 0x95228cc4ef0a31 0x9c23cfc23d033a 0x156c2b947a1876e))) (q (q (w 0x1e962e485c68f47 0x19ec3d3c19d021d 0x1d1a3d4c6f30cc2 0x68433d47ab8f2a) (w 0x191408747a98f52 0x102c26147ad8d7a 0x198408747af8812 0x7b40c646618de6)) (q (w 0x3f427285068f63 0x141e035838e89cb 0x33a3d3c1a10f4d 0xf3434047b3815e) (w 0x29c32447b58d0a 0x61a3dbc0af0156 0x2ac06747b9829a 0x1ef60d282508f77)))) (q (q (q (w 0x1efe04180a90191 0x152a3e0c3cd07bd 0x1f0e2b9854b8ba6 0x17242b447c585da) (w 0xe0c3e3c55d0ad3 0x1cf639e85608f93 0x1f361b487cb8826 0x8f43e7c1a904a9)) (q (w 0x1f4e15e838c8fa3 0x1f5637c833b0d9d 0x67c23c8167030d 0x106420947d78636) (w 0x1f6e31c800e8fb3 0x1b7a320c641001d 0x3d409147dd87e6 0x11dc14d84268247))) (q (q (w 0x6840c547df88f2 0x15f42ed47e18236 0x135c26c86e08bb7 0x8ac0df82188fc7) (w 0xa6414f847a8fcb 0x168e27585a28fcf 0x1b223f4c3710cd1 0x1fae31486e5073e)) (q (w 0x1fb620482dd08c5 0x1fbe133826b0661 0x62a3f8c7630db9 0x1fc40c787f383ca) (w 0x1fc61e681f106ea 0x16d43fac5d30b19 0x1fe638f84ac8fef 0x1fc61e687f10c1d)))))) (q (q (q (q (q (w 0x1fca3fdc1e70199 0x1b7c3f886e1034a 0x8223f8c3cd0dca 0x1a1431482250282) (w 0x133404980af0142 0x1fcc0f380ce8fe7 0x123c37147fd8a4e 0x1ff427885b50956)) (q (w 0x7c4264860f06ea 0x19b436f86e50eb6 0x16ba3f8c3cd0fe2 0xb5416347fd8b76) (w 0x1b823ffc2f505ee 0x200621f844108ee 0x16aa401c7f10d71 0x75c12045d38ba6))) (q (q (w 0x12e427485ca900b 0x12ac11285b98b72 0x1182403c48f0f6a 0xe9c40348098812) (w 0x33c31286c5015e 0x7c426480dd03ce 0xddc3fd87f11006 0x1e942db48039006)) (q (w 0x1fc4401860a900f 0x1fc63f886c70eb6 0x1372401c2a30ea9 0x427e880b8b82) (w 0x17242d6480d81fa 0x121c2e985b4901f 0x7bc08884149023 0x121c24281b706c6)))) (q (q (q (w 0x16121b1c5830b56 0x7ba2c1c5ad0b92 0x22d5c111036e 0xa1a26ec4df09ba) (w 0xbdc26fc2f30522 0x204e00182bd0b5b 0x20560428083001d 0x205e05080dd0195)) (q (w 0x55c116816304a1 0x1634218415b82b6 0x17141c984f10546 0x205240cc4bb00d6) (w 0x2076067881b9026 0x1d6c322878f0d4a 0x20863d2859e903f 0x624128816502b1))) (q (q (w 0x19a40d2847a9047 0x50417c86c3082e 0x8241f1872b094e 0x139c29385750b6e) (w 0x12e42e285c709e2 0x1b1435f848f06ee 0x24c05787b5044a 0x18941d380d5103e)) (q (w 0x1ae436086c70c16 0x1d6c40b84cd0992 0x1dfc400881887c7 0x33c087801b0262) (w 0x204c0ac80af0456 0x624128813d02ca 0x19343ad84c90316 0x1e3c35486df0db6))))) (q (q (q (q (w 0x167c38a846a9003 0x110425d85c709ce 0x20040c781a50dc2 0xe3a2cfc6df0992) (w 0xad43f783c9068a 0x1dfc00e82f705ea 0x86c06788130386 0x3840d287a7015e)) (q (w 0x89412982510d0a 0x18a437286db0442 0xbd2400c64d102e 0xd143bf87ef003a) (w 0x86c067838f0386 0x204c0ac80af0456 0x141c06741c38c9a 0x6740e145078152))) (q (q (w 0x62c0c681a50f4e 0x33c065801b01c2 0x1934409877f0db6 0x5a40ac48198a0e) (w 0x6c1298257031a 0x4840c6401b818e 0x6943d3819d0386 0x6c06680e10db6)) (q (w 0x141c3bf8819015e 0x1aa4409859f072a 0xf34326875b0f1e 0xe5440c80af1046) (w 0x1b943f888010b3e 0xf34354864d1026 0x6e3ad878f07c6 0x2d427e807309b9)))) (q (q (q (w 0x64c029804b01fa 0x13340bd81810322 0x14c08881ee80a7 0x13c427384f90a22) (w 0x14a40a081c903a6 0x31c34282410a4e 0x1d6c04980af0fe6 0x1b9436c86990c96)) (q (w 0x34411083cd0c52 0x14c40a80ce80a7 0x19b430788170dbe 0x141c3bf80110036) (w 0x1e3c354864d1026 0x3842f882510eb6 0xf8c1e687f104ae 0x1cac397836280a7))) (q (q (w 0x123c1ba86e107e6 0x2143ef86e30dba 0x944029810302e2 0x1b9436d87f10992) (w 0x141c3bf860f0dbe 0x1d6c3c786a91026 0x121a029c3e3079a 0x14442d7817b0b56)) (q (w 0x14ac0a084e709d2 0x2bc3f986850a52 0x1b74067848f07e6 0x1d6c26680850dc6) (w 0x1dfc029818f0303 0x19b436f86e50a0e 0x1e3c35488130036 0x1fc41f183cd0eb6))))))) (q (q (q (q (q (q (w 0x646054877e80a7 0x63c40a8181019e 0xf34354864d1026 0xd8a0c0c75b0f1e) (w 0x123c1f984b90ede 0x132440a86e30dba 0x94411083cd0c9a 0x19b402983950302)) (q (w 0x1b7c35488130036 0x1fc41f183cd0dca 0x56200dc75b0f1e 0x1724288405382c6) (w 0x71c0f741818a52 0x14c0c54193823e 0x3dc0c64053831a 0x942029c05301ea))) (q (q (w 0x4140e1c1af0482 0x37412943638206 0x137618c827087c7 0x12e2274c4ef0a61) (w 0xfe421b44ef891e 0x86c06083c905c2 0xd1403580710192 0x2bc1c9839106a2)) (q (w 0x1af435286810576 0xf341e7801b0eb6 0x1c603e80ce80d7 0x3060c581a50fd9) (w 0x54c3b6812105e6 0x1ac0fe80390152 0x3dc1fc843702ce 0xf3c35282bb0d7a)))) (q (q (q (w 0x1ae00d875b079a 0xd141e4c083019d 0x13e61c9839106a2 0x1d6c35282bb00d6) (w 0x1ae1e683cf0036 0x1a9415d83f90879 0xf3c00d86bd0c8a 0xfe2035c06b079a)) (q (w 0x1d6a293c0fb080a 0xec21e406b80d6 0x3040a9452b8072 0x10f421b801f02ce) (w 0x1aa415d82f705e6 0x193400d85270f1e 0x2b43bf875b00d6 0x1d6c03580af0152))) (q (q (w 0x1aa2060c75b09f2 0x1d6c06082bb0f1e 0x1a9200dc01b00d6 0xaec035c6a9079a) (w 0x11ba060c78f0eb6 0x10e227cc311032a 0x1234260453188a6 0x16ae00f818a8b3f)) (q (w 0x11ba2d7c14d0311 0x114c260472f8ff2 0x1e9e01c80ca8edf 0x2bc00785ab02a5) (w 0x1641c885071026 0x115c1388331076a 0x3dc204845908a6 0xbcc148843d086e))))) (q (q (q (q (w 0xed43d0405985ee 0x1622d5c38d08af 0x1d6c060801b0a4e 0x1ae3c7806a80b3) (w 0xf343bf405980b2 0x1aa00ec01d0eda 0x2b4054801d05ee 0x1d6c06080cb019a)) (q (w 0xd5c24e405980b2 0x1e3e0ea84c48183 0x167e242843f0b3d 0x164a3d0c48d0989) (w 0x1fce29687f18b4a 0x1fe626381db0981 0x20060b3816d0311 0x20560b281690311))) (q (q (w 0x63240cc801098e 0x208e029881f8072 0x10ba412c5c90b1d 0x1fce0a082090fe6) (w 0x10fc41183f30cd2 0x130400f86bf0442 0xd4c3b687b5098a 0xd1404980ad015e)) (q (w 0x115c1c685070722 0x133436086bd0d8a 0xa443ad80590036 0x209e03582f705e6) (w 0x1b7433683f30fe5 0x7c110843f1046 0x3c3da84c50982 0x24c05680af06a6)))) (q (q (q (w 0xe342838391068a 0x1b6c36f84570dc6 0xa4441383cd0c9a 0x6c26682f705e6) (w 0xa46035875b00b2 0x1b840f7824d08f5 0x83420b8715036e 0x13ac2c2852d081e)) (q (w 0x10cc2c7859309ce 0xa4415184cd07e6 0x50404986dd019a 0x16436f88230cda) (w 0x1d6c06780af0f6a 0xbbc00e801f0dc6 0x1934283800f04e6 0xa443ad806b057a))) (q (q (w 0xd4c11884c4803b 0x141c057838f068a 0x824049881c8b0b 0x10c42c984eb0a5a) (w 0x11cc0c4866d0282 0x10fc0b8815908be 0x133426284c10442 0xaf415a82a30036)) (q (w 0x1b6c326875b0522 0x7417a80590dbe 0xd123f9c7b500d6 0x7ec128482786a6) (w 0x12f4239810f1053 0x1b6c326801b08ba 0x4e440d8020897b 0x43c0d784770262)))))) (q (q (q (q (q (w 0x40c0b487de8273 0x1b6c25e84c70272 0xbd42c287f30932 0x1934283800f003a) (w 0x1d6c0358291057a 0x6a09cc3cd0036 0x6b402d44bd847a 0x11c087802901c2)) (q (w 0x3c36d82b5097a 0x1ac15e864d0a0e 0x11a2014c2910eb6 0x1634278859d0e2a) (w 0x200433681410862 0xa4263843f08be 0x126409c83310dc2 0x1b6c15184c904ce))) (q (q (w 0x2843da82f90dbe 0x16143f98827071e 0x1ac15a801d05ea 0x141c1e6801b00b2) (w 0x1272014c75b0522 0xa4415a845f0212 0x16436d806b0eb6 0x131c0ed849c808f)) (q (w 0xa41388319008e 0x7417a85850fe6 0x1ac14882b50036 0x761e686db0eb6) (w 0x2072014c31905e9 0xf34326801d0712 0x76148806b0eb6 0x2072023c47308bd)))) (q (q (q (w 0x19143ad806b015e 0x206c0354139803a 0x12f600e86450eb6 0x10c4110843f098d) (w 0x163c29484cd0412 0x43c02387f889e3 0x62400f811d05ea 0x50433488231032)) (q (w 0x191435e86c1027a 0x1eb41248192823b 0x33c06680a90c8a 0x10fc26081db047a) (w 0x14b427585930862 0x47426682210412 0xaf432280a9001e 0x1d6c1c4806b056a))) (q (q (w 0x1ed425e80cf0126 0x16400e86c10272 0x64e00d82910546 0x7c0b6804705e9) (w 0x12ac0f881ef04a2 0x6dc30586bd06ee 0x164c275852d041a 0x131421f848d0862)) (q (w 0x139c2db8193098e 0xe24007811d09e2 0x12f406780930152 0x1b0432281390f6a) (w 0xad415e801d0d72 0x1d6c03582910546 0x16400d84cd0992 0x7627482048037))))) (q (q (q (q (w 0x32202cc359098d 0x123c35a406b81ca 0xfc41d68782823b 0xa5409d413987da) (w 0x110425d413b852e 0x816220846c8327 0x9c2148c5bb0b0d 0xebc1c64297875e)) (q (w 0x139e1aa8270897b 0x11d423c8137084d 0x13ae06f83ee826f 0xa5a278c29304e1) (w 0xdd42554297875a 0x161e2cf842c8b0b 0x1e422c6c14f0319 0x5c43c34317862e))) (q (q (w 0xf443b6458f8fda 0x180c007459f8c92 0x95c0eb82548c07 0x440585388c8b) (w 0x9c011853984c6 0x23c048807700e6 0x3fc007402381a6 0x1de1908270804f)) (q (w 0x23e1f882db07d9 0x3fe132826b06f6 0x1e3435383d10d49 0x32c03487648c9b) (w 0x1af41ea86aa8eb7 0x19041ea876c8f07 0x1e063c080fc8f0f 0x1e361f7829907d9)))) (q (q (q (w 0x19a23c8c3570981 0x19aa3dac66707aa 0xa1a3f6c66907a2 0x38c065413b8276) (w 0xf0c13583c48fe7 0xf1618883e08787 0xbc23fcc57d0b4d 0xec426248018576)) (q (w 0x133c39984aa9017 0xf7240cc48f0e67 0x15a42ea481b8e6a 0x24240ec4cf0702) (w 0x14e2048c02503ea 0xb12156c2a5055a 0x209e1c7838d0076 0x86a230c2e108c1))) (q (q (w 0x1104216482b815e 0xda43d183e0905b 0xcf419a8538905f 0x1de18e8076866b) (w 0x11ec23a816d08c1 0x164c2d2856c88c3 0x12b22c9c4330702 0x169620c83770e4e)) (q (w 0xf72393c03b05e5 0x16c2418c3830ef2 0x16c62b784850afa 0x32a3fcc7f90af5) (w 0x1f0c17448338142 0xe6430f483587c2 0x157c39183dc906f 0x1c8e1bb83dc8abf)))))))) (q (q (q (q (q (q (q (w 0x48a41cc3951035 0x364302483b825a 0x176c2b1483d8bce 0x175426745db899e) (w 0x21061d3881a907f 0x171e2e385c90ba9 0x210e25a85d5899e 0x18122a0c54104c5)) (q (w 0x1e742c4484586ea 0x19dc20c840f099e 0x174439883d88b13 0x158e2be85628ba3) (w 0x11a2398c2250c3d 0x18e43c9479d85f2 0x133c2e384b68c73 0x81e11282068b8f))) (q (q (w 0x12ea2ecc5d9099d 0x15ee2bd857d0b9a 0x19aa2e6c1af04a1 0xdec1f54793871a) (w 0x21263bc83de908f 0x103a3a4c749099d 0x1e5c1b3484b8832 0x11cc12b484d8aee)) (q (w 0x11a441084b4909f 0x14a42e4883e90a3 0xa8c17945298412 0xc5c15b82f28b93) (w 0xae425e485384e2 0xda43d183d8897b 0x14fe29f82628f47 0x133a42ac725094d)))) (q (q (q (w 0x1f0c1ef45d18ba2 0x1f141f0485785d6 0x15be2be856e8f8b 0x19da058c0b10725) (w 0x162433948598e82 0x216642c86728b13 0x10e421b803d0585 0x19cc425867690b7)) (q (w 0x1d141d6866c90bb 0x217e33487ed079a 0xf7a430c4c10cf5 0x211433447358e6a) (w 0xfbc1aa83f0908b 0x219620b847690c7 0x6c3da885f10a5 0x9ec17448538ce2))) (q (q (w 0x211e16a884690bf 0x71a3ccc79906c9 0x102c24e41c781f2 0x54e07b8152893b) (w 0x5620aac0f702a9 0x3dc0ab415981ee 0x1d7e203875e82af 0x117a24dc40b0935)) (q (w 0x101c212445f8812 0x118e2048462884b 0x302213c407084d 0x3ec1fc40c18816) (w 0x1cae26b872a87f3 0x6f2159c25d0565 0x3b408b40f181e2 0x6f6200844e822f))))) (q (q (q (q (w 0x50a1a0c25f0681 0x3b408c414381de 0xa0e12d82828233 0xfda1fac0f307e9) (w 0x102402343f781e6 0x113e26d8758808f 0xf120adc0f702b5 0xf3441743c589b6)) (q (w 0x97612e82ac8eb3 0xcd2156c3cf1069 0xf343d1433584be 0xf2e1e588308f47) (w 0x1e6a2d2c4d90b49 0x1384000479b8f2a 0x6271800089c3 0x3f2271c4fd01f9))) (q (q (w 0x140407e44fd89fe 0x140628180fc89ff 0x91207ec50501f9 0x14ec13142458a66) (w 0x98e29e82628a07 0xa3a282c547051d 0x1774267428f8a8a 0xa3e2dd828e899f)) (q (w 0x13ca282c57d0a09 0x14dc27b44f38a6e 0x13ee29b84fa89ef 0x143a284c5c10a11) (w 0x1704122450f8b82 0x13f62e184fc848b 0x13fa281c5c30a05 0x166c28644ff8b66)))) (q (q (q (w 0x14062cd85008a1b 0x1382131c59b04c5 0x15c429f44e18ae2 0x148e29a85228a67) (w 0x3a000c5350001 0x40400740f581ea 0x3ee07d800e8203 0x3a07bc0f7001d)) (q (w 0x194c00740f981f2 0x14de32e800e8a6b 0x3a29dc659001d 0x1954007453d8c3a) (w 0x3e2f2800e8a7f 0x43a003c007021d 0x34087400b8016 0x43e13083f4801b))) (q (q (w 0x43a1fac26107ed 0xff41fa410f87fa 0xfde098875e87eb 0x103a023c2dd008d) (w 0x9cc17845458e7a 0x151e3cc872a85e3 0x199c2b8c2ab10bd 0x15362b4854c8afb)) (q (w 0x15f617c831b0af9 0x5b4081842708f5 0x264103459b9012 0x2c00380f8840f) (w 0x16ce1ca83ee81f3 0x20722ddc569107d 0x201c39545c18556 0x106c20e87808b87)))))) (q (q (q (q (q (w 0x179639884b88bbb 0xe0a30ec03902ad 0x17142b484b90e36 0x11b2329c72d107e) (w 0x80421846558e92 0x15a441284b7070e 0x806396883f0b8a 0x1482218c0e507dd)) (q (w 0xad4179452189c2 0x197604980ca8cb3 0x11d423d816d1011 0x13140b8845e8e37) (w 0x1cf63bd83848e63 0xcd23a4c09d0195 0x24c1c283870736 0x9f413a804d0196))) (q (q (w 0xc9c17482eb0bce 0x18dc33783ef05f2 0xcd6135837a84eb 0x2c00680070fb5) (w 0x1d7e00280b28737 0x131a3ccc5bb0709 0x110432a481d8462 0x20be19983668cab)) (q (w 0x95219ac33507d5 0x11bc25c818f0442 0x15b42b385a30b8a 0xa8c32e83848adb) (w 0x15b4429866b086e 0xf9c29383510b1e 0xbe442884410cea 0x19ec33b8395075a)))) (q (q (q (w 0x106433882710772 0x19ec33c848f0cee 0x19cc33882710772 0x13c13f82ec8adb) (w 0x1c7442284aa84ff 0x12d412b85cb03e2 0x123c42d843f08e6 0x197618d85270cf2)) (q (w 0xcec2be854d0701 0xc6c33382ab07a6 0xe5432e86750cd2 0xf9c1dc867b0cf2) (w 0xeb4335856d0ce6 0xfc21f3c67104e2 0x9c41aa854d81ca 0x1dec1c1456d8ce2))) (q (q (w 0xf9e1f3856c8cbb 0x12e22b6c5d50971 0x20c611280990cba 0x12d241ac2250ad9) (w 0x1e941c084850856 0x16d42db85670ba6 0x81c24183828857 0x6dc24442078972)) (q (w 0x120e41f8653101e 0x194e04280830fb5 0x118a428c3530989 0x10dc21e885382ce) (w 0x219e1f383ec90bf 0xf9c434c0e507d9 0x21b603e876490d7 0x1cac2da855b06ce))))) (q (q (q (q (w 0x21be33b848f0ce6 0xd9c438c07d0199 0x11a42ce855b10e7 0x130421f86730832) (w 0xcec33b886f0cf6 0xdb41f3886305f2 0x9c4435866906ae 0x12aa437c6790ce2)) (q (w 0x39443745b98b72 0x21d6407848490df 0x19d40f8884f10b5 0x15442da857d0956) (w 0x9ec1b285610ab6 0xdfc33883f90ce6 0x1d922bec31b0cce 0x1304239825703ce))) (q (q (w 0x218c2be848f0cf6 0xcec1ab836d07ce 0x19e433882710cd2 0x216a2bec86f10ce) (w 0x9ec339484f88a6 0x1582437c36510cf 0x3942be45618fe2 0x21de04280cc8afb)) (q (w 0xe3401d80a90fb6 0x21ac1a78879871e 0x21ae1f3867104e2 0xfcc39587f71059) (w 0x39443547f7891e 0x21e22bec57d0cd6 0xe2c179482d81ca 0x21ae24788588717)))) (q (q (q (w 0x1f6a43cc2f907dd 0x1f6e0548765010a 0x1f6a43dc0e510ed 0x1fb43da838f0fa6) (w 0x9c42be8869069e 0x20c21f3c3e70ce2 0x1e5c439457d873e 0x112c3c047b58ad6)) (q (w 0x63c237444b889a 0x11360f884a304ae 0x95c12981690369 0x16d422684ac8fa7) (w 0x9e42a0444d8b3a 0x16d422684a68fb7 0x24c03e80c8889b 0x6a411682548fdb))) (q (q (w 0x1cc639884c09063 0x81a42fc2bb10bd 0x2182103c39f0132 0x131a430c48d091e) (w 0x76c24e487383b6 0xf9c072808e90fb 0x16c62d88380811f 0x11d243fc0ff07cd)) (q (w 0x1cfc2534881882e 0x123c22a8475082e 0x130443e84c69107 0x221613e853890fb) (w 0x17421cdc6710735 0xcec43745d185fe 0x199c2eb87970cd2 0x19b43f4866b0cf2))))))) (q (q (q (q (q (q (w 0x1e461aa879090df 0x6ae0d881ab0735 0x12d20d8c79110f9 0xb8c43748878882) (w 0x9521bfc37f07ae 0x165c0de486f847e 0x165e0d98254837b 0x3542f3861f047e)) (q (w 0x11da444c0d101b2 0x181214dc4790536 0x209a444c67b1112 0xb8c445c45308b6) (w 0x4a40098116911b 0x106c14782ed0826 0x19bc286826305fa 0xf8a009c2910cca))) (q (q (w 0x206425b81f10442 0x4c2ab8341091e 0x19ec1d383a30c3e 0xe54335843f111a) (w 0x1d4c2a9883f0f4a 0xda4032834b0666 0x9ec2eb879706ca 0xb3416482e88253)) (q (w 0x11dc0d5832884c7 0x21f4133826b08ea 0x12340ed84a7082e 0x20d5c4c70982) (w 0xba42f38031009e 0x11d417c832505da 0x4da147c6370cca 0x2164c67105f2)))) (q (q (q (w 0xbb41748031002a 0x5414782c8802b 0x1fa41b4836500ca 0x199431b866904f6) (w 0x129c20b841b0a82 0xd040d5867b091e 0x4a413180130aae 0xd941b4834b00ca)) (q (w 0x1d4c3cb871d0aa6 0x1994337827b0bae 0xe541bf83d705c6 0x1562009c7e90cd2) (w 0xda40328341002a 0xd4c43e403186ca 0x4c33940658982 0x4a60d6839a8027))) (q (q (w 0xc20d5c0d50c09 0x1cac2c4836508fe 0x18dc332867304f6 0xbfc3f4866906fe) (w 0x154c2eb871d0f2e 0xc600986770ea6 0x2162131c23f07c5 0x1fa40098031069a)) (q (w 0x39c0d982568027 0x8840d982588063 0x206424784b903e2 0xf6418085e71112) (w 0x206c3d2877101a2 0x174433b883f0ea6 0xf72009c6790026 0x221a12cc4b90ed2))))) (q (q (q (q (w 0x6ac30f428f891e 0x4e3f480128593 0x1d9a166c84d07b9 0xd1217ec299053e) (w 0x12f4192c39100de 0xae613583af0572 0xd06009882d0cd9 0xe541d988350c3d)) (q (w 0xd2e009866d091e 0x19c41a6c0e50e8d 0xd1403780130cda 0xd2c1a0c34106ff) (w 0x19b415c83e704ce 0xae633d86790026 0xc74047836d1105 0x23e009866d07ce))) (q (q (w 0x4c33680df10fd 0xe8e03b83ee8697 0x19b406f878d0695 0x123c2be861f0026) (w 0x19a4335833b0cf6 0xe0c0ff84b88697 0x1ff42b487a50912 0xd2c1ca85d7107e)) (q (w 0x19a415c866b0676 0x7fe33d8679091e 0x9ac15cc0e50745 0xd2e009866d0ce2) (w 0xf9c413826706fd 0x4c33682e30696 0x9ac1a2838c8697 0x1d1c1f382d50146)))) (q (q (q (w 0x187c074878d07de 0x19dc22084b7044a 0x19e424786710696 0x19b433a883f0f4a) (w 0xecc2f240a38026 0x4c33680a3072a 0x20fc3d28679091e 0x37c13a86768147)) (q (w 0x8041ca861f0882 0xcec15585c10afa 0x15a42a980a30cd6 0x7fc33a883f0ea6) (w 0x123c33480130cda 0x1c6a051c67b0cf2 0x28c33141ff853e 0x7fe0ff83f08147))) (q (q (w 0xcd2047c08f0cf1 0x1702100c3e7063a 0xe541d7866b0676 0xf9c04786750402) (w 0x19e433480130cda 0x8061338340811f 0xe2410d81bf0735 0x10dc14d81a9035e)) (q (w 0x12e425a8221087e 0xe54293883f0f4a 0x23c33c848f0402 0xae213ac0a30cf6) (w 0x4c33682670ce2 0xae41ca84828573 0x19a413a866b0676 0x28c0478679091e)))))) (q (q (q (q (q (w 0x7c439940a38cf6 0x3941f8825306da 0x8041ca84b90442 0x19b41908679091e) (w 0x1e9433d808f0026 0xe5415c4201907e 0x804335833b0b82 0x19ec04780a30cea)) (q (w 0xd92047c6790cd2 0xdd443540a384f6 0x806334867b0c0a 0x872047c08f0cf2) (w 0x21f213ac22d0292 0xfbc1f382dd04d6 0x9f412e42b98f1a 0x1f41b3836b06de))) (q (q (w 0xe0404980970192 0x20fc3cb85690706 0x18dc337833b0bae 0x187c33586690516) (w 0xe541dd83bf0762 0x19b404786710572 0x21f2047c6790026 0xb141c8409788b6)) (q (w 0x209c1a2800900de 0x4c072866c8013 0xb844294013811e 0x10b2047c437087a) (w 0xccc15184850962 0x187c050838f0722 0x15ec1ef425d874e 0x161a15cc3a7044a)))) (q (q (q (w 0xe3c1c883330546 0xc8622a8436858b 0xcd61aa82db0e1d 0x131a192c3250719) (w 0x50a1a0c459046a 0x12120a1c4e30a1e 0xf9a1a5c5d70ffa 0xe121b7c26704d6)) (q (w 0x28a1bfc3dd0ef2 0x10fc26140a38676 0x106e22e84c287c7 0x187a241c22d04a1) (w 0xa8c178448981ba 0x81e112820685e3 0x159c1b282f10701 0x9ac19242f18ab6))) (q (q (w 0xc92047c85f011e 0xe0a258c745069e 0x158c2b783670fda 0x20cc30f44bd81a2) (w 0x181406880d50a1b 0x1d4c25e881a8a1f 0xad419244bd8676 0x155e0b38152856b)) (q (w 0xf7a2acc4590985 0x23a1efc31101ae 0x1fe4236408f8576 0xade15b83208adf) (w 0xaec3a2838b0721 0xccc3aa83648643 0xf722c3c2bb0e8a 0x140c2a145898e4a))))) (q (q (q (q (w 0x8f411c839a8a87 0xbc619d82f08b83 0x12f440d850f0cd5 0x19b43f486790cd2) (w 0x143e3958672897b 0x20ba273c2d709cd 0xb6423a45e580fa 0x137618a84dc8e1f)) (q (w 0x114c17e879104e1 0x1d9e01d80ca85fb 0xb642cd476985ee 0x1e4609b82f30b37) (w 0x4da387c70f0e35 0x1cfc256459b8b36 0x1fb61b883e08e7f 0xf842b9855b0b0d))) (q (q (w 0xe5419082f90cda 0xc860098667097a 0x20fc412880f04b9 0xe4415d867507e6) (w 0xe541d3861f0142 0x19b425e83970cd6 0x19e433980130cce 0x21541f040a18cf6)) (q (w 0xd9417c875684bb 0x1d4c2b9856307c2 0x19b400986670e5a 0x19ac33c86690676) (w 0x25e13580968b0f 0x19b433483710b0d 0x119c23a86768b0f 0x10fc139840f082e)))) (q (q (q (w 0xf8421682f905ea 0x175c2b988250522 0x19d41f9872d107e 0x19b41c687450546) (w 0x4c33384bd072a 0x1d1633c86730b0e 0xf8416282f90715 0x20fc2b98825101e)) (q (w 0xe2e33a83f30e5a 0xe2c2c383210cd1 0x12f41ca866d0e8a 0x4c33385870142) (w 0x19b2190c6790ce6 0x117a190c3210fd2 0x1fe4237438b84d6 0xd9a2c3c311078a))) (q (q (w 0xcec1b247458676 0x1fe620c846e8eaf 0x95426281d90251 0x34411f878904a6) (w 0x28441e81ab0c3e 0x19b425e83950642 0xdbc18b84ea8143 0x19c400986670142)) (q (w 0x26c04180c88253 0xc8614982f48193 0x4a41de83e707e2 0x199c050836f062e) (w 0x28406f86710026 0x9cc2ed875681bf 0xc5c1b6866905ea 0x4c33380a106de))))))))) (q (q (q (q (q (q (q (q (w 0x822094c66b0ce2 0xb5c17943bd89da 0xc5c09483eb078e 0x4c333867106de) (w 0x1c6a06fc0df0142 0xf9c14f82931002 0x4a6338836f062e 0x80409483af0569)) (q (w 0x4c33380a106de 0xdbc18b854d01be 0x19c400986670142 0xeec21840df8cf2) (w 0xdbc18b80df0253 0x28400986670ce2 0x2841b783170642 0x153433880130cce))) (q (q (w 0x199c338836f062e 0x94a009c0a10026 0x170412840a18b82 0x80626c866c81bf) (w 0xad600984d10cf5 0x4c25ec4d70ced 0x19c414f812889d7 0x13b60fc82528253)) (q (w 0x17041cd843107ca 0x11d423d845d035e 0x4c100854d0252 0xe1a094c4eb056a) (w 0x198c15580990f6a 0x8fc11886750c3e 0x19a419d84c505fa 0x199c1b683e906ae)))) (q (q (q (w 0x19c403b83b9063a 0x1dc1dc88690cf2 0x19c415a84eb0252 0x80600982010cd6) (w 0x4a1abc8750ab9 0xc6c21844eb89b2 0x80426b86770863 0xeec275866d0026)) (q (w 0x135c33b831b0642 0x19b410080130ce2 0x1e123dac2b509d6 0xad433887b501ca) (w 0x806275866d0402 0x9c415ac34f104d 0x19c40d8845b08a6 0x4a414c84bd0762))) (q (q (w 0x13ac33684d10cf6 0x10c2094c2010026 0x19b433d86770762 0x4a426c84d109ae) (w 0x21a2094c2010026 0x804268867b0762 0x4c26c866d0252 0x4a60b684c28027)) (q (w 0x8061d3857b07b9 0xa66188856f0789 0x962218c3a704b1 0x143a12cc3a701ae) (w 0x179c1e284bd8e4a 0xf72275c0d101ce 0x13ac30f83a7097a 0x34400984cb091e))))) (q (q (q (q (w 0x6ac1ee44bd8cf2 0x13ae20c874c8357 0x3c2287c48f0cf1 0x43c24284870672) (w 0x139427185810a3a 0x7d4302410f8896 0xe6a19cc30b0896 0x14760eb823b03f6)) (q (w 0x15be265848f0b71 0x143c255457b8cf2 0xf74287c5770e3a 0x125c24a844a8b73) (w 0x108420f810e8e4b 0x1cac1148227044a 0x12e414784b5094e 0x15cc2e984cb091e))) (q (q (w 0x15dc38e85750f4a 0x11ac19c84ac821f 0x18dc332866f08de 0x1084256812b0996) (w 0x7d425643398996 0x1ed626584210e9b 0x132c185841f08dd 0x203c19c8724901f)) (q (w 0x12e425d8497092a 0x15dc2d187a50e3a 0x199433785790aea 0x95c0c784cb0c6e) (w 0xce600982530442 0x6b41cd82370591 0xf741ec83110bce 0x95c0b484cb0672)))) (q (q (q (w 0x19aa19cc01304a6 0x12561cb83a70a1a 0x19dc24a87e90671 0xce425e86768673) (w 0xe0a19cc67b0cda 0xdcc33444978132 0x12f607085e686e7 0xce633687e90671)) (q (w 0x143a244c3a70911 0xe6a286c0130996 0x179c0d3850f83f2 0x4cc28683d90622) (w 0x7c400984cb04aa 0x187c28681aa901f 0x4c265880f0a3a 0x1fa433b849503e2))) (q (q (w 0x4c26585b88357 0x6ac06881f10cf6 0x122433d866d0672 0x19ec33683390356) (w 0x6ae336860506e6 0x112a19cc2250975 0x87a1b9c41f0842 0xddc40d444b82a2)) (q (w 0x12561cc83ca8913 0x1f22286c19f0311 0x12c22dcc7570676 0x1bc1c644b18576) (w 0x1c74253406f8722 0xe1c3e38364871b 0x10e416c82c28f8f 0x1f0c17542c3887a)))))) (q (q (q (q (q (w 0xde4133837c8f87 0xbd416b84f086f3 0x8dc129437d85e6 0x12b439c841289e3) (w 0x1f261a9849c8e73 0xbec17482cb08d1 0x1c4c2ce858b0aa6 0xbee22b838e85d3)) (q (w 0x1f7a2c1c5830909 0x6320cfc103033e 0x8223f4c0f701ea 0x2b40c841818302) (w 0x10f42ab84368323 0x203e05680ca8aaf 0x44e08a81131019 0x131426182e10781))) (q (q (w 0x20be0ca85e8905b 0xa0a41ac82108dd 0xcc2141c25b0a86 0x14640bd454385b6) (w 0x9841fe880c907b 0xff60d4848284c3 0x1e02426c17108c5 0x1db2429c4910926)) (q (w 0xe4242ac0850106 0x2c6058834506a2 0x944261816d08bd 0x201e40384b686a3) (w 0xbea014c2850051 0xa1613383b510a2 0x10ba428c319050d 0x1b4442cc14107e6)))) (q (q (q (w 0x214041859e90bf 0x21ae19083ba8b3f 0x110425b4875866a 0x220e149828690ff) (w 0x1ec601e87b1019d 0x10602080431019 0x10f2021c3f3090d 0xbb2406c43905b2)) (q (w 0xbfc2f5488784f6 0x2236181846e9113 0x210638288410c61 0x872447c3a707b9) (w 0x213410e4891815e 0x133a426c80d0872 0x5e4396401d803a 0x152c38982ed0826))) (q (q (w 0x21241c2417984f6 0x212626684cb0732 0x1bbc00580070a6d 0x6840ce80069127) (w 0x6840ce80f8912b 0x2c003863c912f 0x3d40c348998d12 0x226e005800701ee)) (q (w 0xf2a44ec3710795 0x3444c489f8676 0x226e006889a9133 0x228626183590939) (w 0x1cf40c948a3898e 0x1cf626684cb0556 0x2022254c8110951 0xb7623b847b05ba))))) (q (q (q (q (w 0x204615583011091 0x162425548a58132 0xc0415588568b13 0x86242bc4cd0996) (w 0xfe40f0843902e2 0xcec2be43f98292 0x4cc09781868afb 0x11644508340825f)) (q (w 0xcec44e4235846a 0x16424e43418996 0x22761cc885680b3 0x126a0cfc45d033d) (w 0xc44358405980b2 0xe6431a48a18602 0x22241f048a7872e 0x222626684cb078a))) (q (q (w 0x133426581950531 0x181c06a86209153 0x125626584949157 0x1f12408c8110ce9) (w 0x1f1626684cb0602 0x364456c3110b49 0x19cc3368677115f 0x1882458c6050bce)) (q (w 0x32a459c6850732 0x204433648b59046 0x179c33586670c3e 0x189c1d386d69023) (w 0x47435948a7914e 0x22de24786fe823b 0x22e62ff848f0bf9 0x162626684cb0b11)))) (q (q (q (w 0x1d1245dc0ab0195 0x132c166455f8abe 0x8ac12942cd899a 0x22fe170845e917b) (w 0xf1a44ec0d71139 0x1faa460c26504ce 0x23043c647eb914e 0x130c45f84c4914f)) (q (w 0xfb20ecc1d9117f 0xa62461c39506da 0x9c2462c37701b2 0xfc218fc31f0646) (w 0x994197432385f2 0x1064235432d865a 0x72c03180f0865f 0x72e118825080c7))) (q (q (w 0x11ae22988730edd 0x72a439c07707d5 0x114c26148c7835e 0x232e15583849193) (w 0x10ba2c1c583081d 0xaec17948cd8282 0x134426c86e4919f 0x90c04c879891a3)) (q (w 0x234e1ba86068f33 0x21542c6c58d1169 0x1ae4072876503da 0xdd442ac60b06ee) (w 0x23560fe8243108a 0x2140f6858d0c05 0x183c07280cd0106 0x7f442a88d506e2))))))) (q (q (q (q (q (q (w 0x125a2c6c243108a 0xdd430148558676 0x235e0b887de91ab 0xdc43a748d98216) (w 0x1d0e3a186b88e9f 0x68446dc1fb04ad 0x99c135832a91bb 0x2a405680f491bf)) (q (w 0x1d0e3a7874291c3 0x238e0ce823d04a1 0xb1e13282c70e21 0xbe41c287790f81) (w 0xf4417b82f50546 0x1f0613d87588ef3 0x1eec07a80a7019d 0x1dc18f81b491cb))) (q (q (w 0x239e24c8270863f 0x812023c16d008d 0x3407c420589a6 0x13be26884ee81f3) (w 0x1d120c9c4d30325 0x42c0cf474587a2 0x15c61e98570833f 0x6aa051c3d30145)) (q (w 0x3cc13041ab8036 0x98608583f881e7 0xdf211ac1090469 0x9bc142437d86aa) (w 0xfe606b88a4850b 0x20623a0c4d70e81 0x136c2e8481989a2 0x1f1e1e887c68ba3)))) (q (q (q (w 0xdca14cc4db0531 0x135412c437387fe 0x1c96200872484b3 0x1772076c0ed0225) (w 0x6c458411387fe 0x97626c825c8bbb 0x1132452c4d91189 0xf443ab444d89ae)) (q (w 0xa3e26b828e8eaf 0x1742458c33506f9 0x135415c43cf879e 0x13561e885b88573) (w 0xbc20bcc3d502f1 0x14417643d187a2 0xf361e6827b0602 0x73407880330a41))) (q (q (w 0xe0c1c080610102 0xcec3a2848b090a 0x2262019c4cd07e6 0xe7c27740618d12) (w 0xe0619d8494839b 0x1334027827d05d9 0x132c0388758809f 0xe940b0878080e3)) (q (w 0x1cc05b80b50742 0x26444f4095812a 0x2d20b0c399016b 0x104205ac58d0996) (w 0xc3af427d87e6 0x226c1cd42ed819e 0x11ec23c840702e2 0x95432281fb0a43))))) (q (q (q (q (w 0xbe412185b984ae 0xe9c3b883dc8ba3 0x1174256867b0b7e 0x7c40fd81f90736) (w 0x163412184cd0996 0x133426582008d13 0x1fd42e4842c8403 0x133426583dd0ae6)) (q (w 0x90c33983f30b1a 0x103c00c81168b93 0x10b42c882910822 0x140c28582f30546) (w 0x19e41f985c90742 0x170433a81250ce6 0x884100867b08a6 0xc34333868904a2))) (q (q (w 0x19b430f8301060e 0x163433786650bce 0x11ec20b80dd01a2 0x3840728479087e) (w 0x6617c82430ba2 0x45e0fc823904a1 0x140e3f083079136 0xc042ff450b88ba)) (q (w 0xc0431145c98d6a 0x89410046898bc2 0x16342e486890eb3 0xf40b381588ebf) (w 0x1e061798189086a 0x1b8c2478807094d 0x18a4112858d0996 0x142c3c0875f0dca)))) (q (q (q (w 0x105c203843f0032 0x39406e847b08f2 0x34417c81fd01c2 0x16343ac40198ba2) (w 0x17460fc82508a17 0x7e444d47599136 0x2304439475f83f6 0x99440448079002)) (q (w 0x10542c083f49013 0x156c38980150146 0xf643d185730a96 0x1f7a1fac4cd0996) (w 0x214417b441582ce 0x7b40c5458185e6 0x42c20a47a3819e 0x1c220ac7e10312))) (q (q (w 0x344072866d10ce 0x90c3d186690196 0x1f7a3d1c0190b1a 0x1aa4311850b087e) (w 0x34407280dd0d6a 0x226c12b82510472 0x1aac3f084150ebe 0x90c3d186670a17)) (q (w 0x196c1fa86e28f47 0x97c3ea833b04f6 0x1ae415c86c690a3 0x1e5c05148678c4a) (w 0xf2c2b586dd0dc6 0x133426588510706 0x1b2415c86d690a3 0x1fac02f88510c4e)))))) (q (q (q (q (q (w 0x16340fe84cd0166 0x10fc43388e10126 0x133444d87df0472 0x94409081110032) (w 0xca4290485183ca 0x2144086826904da 0x34412181e504a2 0xe40ac842901c2)) (q (w 0x78c066415983fa 0x3940ac41e384ae 0x105428581e301ba 0x1e8c0c581890fc2) (w 0x142e0f884ac82b3 0x59423b8251082e 0x7f4265815302ce 0xae433d45218b1a))) (q (q (w 0x102428c43f08ba 0x2ec03980750e9a 0x8f433d83a70172 0xca416f81730442) (w 0x11dc23c829b082e 0x1994337863710a2 0x1c742bf84fb0c0a 0x15cc2a5804f0aee)) (q (w 0x1334265858d07c2 0x179c33486670cda 0x1f7a027c0190486 0x1ce33884770262) (w 0x18e40f2811f01bd 0xae433d84531022 0x642668073087e 0x90c30f866d0126)))) (q (q (q (w 0x1482039c0e101a2 0x7ec28740758072 0x74c03681c68177 0x13c05d825103de) (w 0x187c04981fd00e6 0x1c7403a80c701c2 0x163406883e10aee 0x19b426680190996)) (q (w 0x2194256404f8486 0xf84039c5770e3a 0x7c405d81710592 0x1334265825704aa) (w 0x13c12180190b1a 0x952027c2430cda 0x1d606e82570a3a 0x170407f83c70745))) (q (q (w 0x95404281fb0c72 0x3941b7876504ae 0x5643388075009e 0x13e12184cb0f46) (w 0x37e072831b0b71 0xb241f0885100e5 0x133426581f10176 0x90c30f80190b1a)) (q (w 0x19c408188d680e7 0x19c43ef41598486 0x115c33541738486 0x21841ca8669016a) (w 0x5cc08282410cf2 0x56433881fd0536 0x1cc128825701a2 0x1d430f80df0cda))))) (q (q (q (q (w 0x200c21641598486 0x19d433983f3081e 0xae433d84530cf2 0x187c2538159087e) (w 0x1c742b987f50e26 0x95c06883e10aee 0x132c2c6807500e6 0x37c33684cd0032)) (q (w 0x1e4a0acc243009e 0xa8c24583330676 0x19a4217842d0406 0x19e433a867307e6) (w 0xae433d8453097e 0x174c3fa8243087e 0x132c2c683e10ae6 0x105c0ac4173899a))) (q (q (w 0x944068817308ee 0x187c336807304ae 0x13c06f801900ea 0x11c417a40198486) (w 0x10d416e407387ee 0x4343ef858100e6 0x10543f081890482 0x62c0f180dd0242)) (q (w 0x101c204847680e7 0x94411c807280eb 0x105403a875f1136 0x7f402780190fc2) (w 0x11dc14d84268033 0x1ce0828122809f 0x109a06fc11b0fbd 0x132c21841599012)))) (q (q (q (w 0x9ec0384173899a 0xae601e85ac8407 0x19ac05ac3990169 0x187c33686790cd2) (w 0x22842fd42c98486 0x133426583e11112 0x9ec3e580a285bf 0xfde26687cc8653)) (q (w 0x103a20ac08301ed 0x1b0a218c36508fe 0x3442c680c70406 0x132c3e042038602) (w 0x143e1ca887888e3 0x62a28ec4190df5 0x132c39c41e383c6 0x1ae43ab86c88a43))) (q (q (w 0x158c37180cf0152 0x104c07a858b0106 0xbcc0c48273007a 0x17c418186a905ea) (w 0x4442c687150dba 0x384072818b0242 0x17ba2dcc2f903c6 0xf7405486398732)) (q (w 0x162c0418771019e 0x9cc01e841301ea 0x106417a82f30312 0xbfc18885eb0bc2) (w 0x133426585b90e76 0x48408880190b1a 0x38406e80d10316 0x1c0a2dcc2f903c6)))))))) (q (q (q (q (q (q (q (w 0x2a436186d3016a 0xf429d8083019e 0x17ec45082f30312 0xbe42dc86310dc2) (w 0x3440c581210032 0x78c07080dd01ca 0x1de415184de8b73 0x1b0c36983991092)) (q (w 0x132c06780930152 0x9ec1fa44df8106 0x16341fc83990d86 0x1bdc34f86570222) (w 0xfe605480ce87eb 0x137c35883f50da6 0x62c090805f0106 0x3842fd80dd0c62))) (q (q (w 0x34400c80e50dc2 0x33a26fc5b903c6 0x1b0a39cc8e10406 0x26424a83f5067a) (w 0x163435887390da6 0x1b8437b80d10242 0xae40c4433d8bf6 0x18c426f853b067a)) (q (w 0x3940c581210032 0x16e40f180e101ba 0x125608786d487eb 0x191c34b86cb0dae) (w 0x133426583e11092 0x1b2426a86e289bf 0xbc431947398d72 0x137c2b986250c4e)))) (q (q (q (w 0x21f43f5873907c2 0x1e0413282670782 0x132c13982ef050e 0x3442c681fd099a) (w 0x16e40f180dd01ca 0xa8c054809307ea 0x3d404180cf0b5a 0x62c09081890572)) (q (w 0x18a43bc862685df 0x13ba39cc4cb0c4a 0x1b8c37283850ef6 0x88439c84df0d92) (w 0x1d7c43e82510fd6 0x51c21a83c104d2 0x1ffc16a87ef0662 0x16b415182ef05ea))) (q (q (w 0x20c06780930152 0x13340c482b901ea 0x62c09080190b1a 0x38406e80e501a2) (w 0x3d61fa85b903c6 0x541b283370a81 0x154c2b185050dc6 0xfdc2c582e90116)) (q (w 0x1ae413d85210826 0x1b6436e860f0d52 0x132c38a864b0d32 0x51e02f858d099a) (w 0x1f643ea80a900e1 0x15cc389855b06ca 0x9a626684cb07c2 0x89415cc48f04b1))))) (q (q (q (q (w 0x1b3a174c58d099a 0x20c37c80b507f2 0x1ad422b84c085df 0x10fc05a82e90d4e) (w 0x11a435585eb0d66 0x1cac20c827b091a 0x15e42d1826905de 0x16341f085770e3a)) (q (w 0xa2415084cd0996 0xac00c8425065a 0x51c1bc811b01c2 0x3941fa80f50242) (w 0x78c068818b0222 0xaa422842698b72 0x1342cc83f305d6 0x1c9407984e50d8a))) (q (q (w 0x11bc23481f302be 0x169413b827f0822 0x1ed439584190fb2 0x182c35f86a50bda) (w 0x9a432186950d76 0x152c38985a30e3a 0xf842b985790aee 0x1334265805f028e)) (q (w 0x3440c581110b1a 0x16e40f180e101ca 0x25202fc0f507ea 0x1244270854105a6) (w 0x100c3b686c5005e 0x7dc352827704fe 0x13f428d85250336 0x4ac0e780fd09ca)))) (q (q (q (w 0x11bc23484ad02be 0x1c743ec870b0e1a 0x13ec2a587130b46 0x15cc2bc85770806) (w 0x132c1f0825d0afe 0x4442c68243099a 0x1ae435f84190242 0x78c07280d10316)) (q (w 0x17c07a83f50b72 0x138403f8366812b 0x190407e847f005e 0x4ac0e786090d66) (w 0x9ec140840302be 0x11a4256870b0e1a 0x1f64395841108de 0x156c26684cb0832))) (q (q (w 0x15e42d185730e26 0xbea079c5770e3a 0x1bec47080cf0bca 0x1be405a82e90d9e) (w 0x156c07986e70bee 0x133426583e10ae6 0x3ce09081110b1a 0x1b2403e8191019d)) (q (w 0x1b8c13d832907ee 0x3cc38a86dd0d52 0x25414483790542 0x34421281110b1a) (w 0x62c08d81210056 0x3d419683f50b72 0x78c072801901c2 0x9ec312405f80be)))))) (q (q (q (q (q (w 0xf842b987130fb2 0x17c31686230c52 0x3742dc83f501ea 0x163426684cb01ca) (w 0x78c068818b0222 0xe54277867880bf 0x88407f83e70f1a 0x16dc3d280e504aa)) (q (w 0x6433b8419095a 0x1634265824300be 0x90c02f80190356 0x90c02f8673095e) (w 0x95411e80ba812b 0x12442a040f384ae 0x39407085dc81eb 0x6404a867b01e6))) (q (q (w 0x15a04ac24300be 0x1f6c42e412b8082 0x19bc33b83f30886 0x54a0a3c6730cca) (w 0x66e21c8437007a 0x57c27281470cea 0x1244234846f087e 0x19e433484190e56)) (q (w 0x168c38e85270ce6 0x15cc2bc85770e26 0x4940f98311089e 0x170433686050bce) (w 0x94407280e1047a 0x163426684cb01e6 0x18dc00c867703fa 0x7c4121805f0cde)))) (q (q (q (w 0x39412b40f3812a 0x7c407981ab028f 0x90c00c805f012a 0x17e05d82528033) (w 0x3840d681a70b82 0x3ce06e84f0812b 0x57e2c684cb0a15 0x73e33883950745)) (q (w 0x78e1b786710745 0x22404080410179 0x199c13d836900fe 0xa4c302880101a6) (w 0x118422a83e7078e 0x78c18f854d08ea 0x1c742538417083a 0x17142e584fb0ab6))) (q (q (w 0x73c25c856f0b9e 0x88433c8669091e 0xdbc05082530cf6 0x163426684cb01ca) (w 0x199433786370ce2 0x7240d985e70ce6 0x6bc1cd80f30c3e 0x90c00c81a90176)) (q (w 0x19ec17486788083 0x6cc2f380a10113 0x6bc1cd80f30c3e 0x19b400c81a90176) (w 0x19b205ec2430082 0x3cc30f80410112 0x6a405d81af0736 0x90c00c81b30bce))))) (q (q (q (q (w 0x7060e081ee839f 0x194c01481230202 0xa9c33a41e39026 0xa8c05685410aae) (w 0x1c403f8015066e 0x9ec2388365055a 0xa2c0f186670602 0x19e433482c908ae)) (q (w 0x152c2ad81cf0a4e 0x132c1ca83dd0ae6 0x18dc338858d099a 0x35c33986650cde) (w 0x3cc30f80410cda 0x6a405d81af0736 0x181400c81b30bce 0x9c200ac24303fa))) (q (q (w 0x126422d800903c6 0x2ec33884c5098e 0x6a40d7839b08d6 0x10433680d70592) (w 0x6bc1cd80f30c3e 0x6cc2f381a90176 0x90c05e80190496 0x1043368089002a)) (q (w 0x6bc1cd80f30c3e 0x6cc2f381a90176 0x22c200ac2430032 0x19ea020c2430ce2) (w 0x6b4247815f0142 0x156c2f385470b6a 0x199c051830304f6 0xbe42a683ef0082)))) (q (q (q (w 0xcec00c858d099a 0x1064334866b0cf2 0x39400a86770ce6 0x16cc1e840418486) (w 0x156c0518667062e 0x3941b78041089a 0x19ac338858d0996 0x19cc20c86690cf2)) (q (w 0x10612180150cee 0xf640af8263106d 0x169c2d087710e3a 0x163426684cb08de) (w 0x1c61218019031e 0x1c418880950bcd 0x1064020866d0356 0x19dc33980190cd6))) (q (q (w 0x1772020c243002a 0x1fe2038c24303e2 0x35c1e285790b46 0xc4403882630c3e) (w 0x19b40d580950bce 0x63c2c684cd0996 0x5433b86730032 0x1e343cd40718486)) (q (w 0x2261d8823907de 0x5a407288330481 0x123c2e184ee812b 0xc7c1f78679072a) (w 0x22433d8095020a 0x19c4129822102d2 0x22607286770ce6 0x187c33d82250af5))))))) (q (q (q (q (q (w 0x1e341ca83b30762 0x2240f880ff07ce 0x10403880e506de 0x642c684cb002a) (w 0xdfa00ac24303fa 0x4843f440418732 0xe2415d85071046 0x20c04287e880e3)) (q (w 0xbcc39387b08113 0x2d403885ee812b 0x33c06880dd0bc2 0x17b404a8089019a) (w 0x68c17981fd0bfa 0x332038c0150032 0x1c42f540a18112 0x6418882ff0346))) (q (q (w 0x1d92038c2f9002a 0xc0c35440bd8112 0x7b440f415f8be2 0x57c07287650196) (w 0x5400c80950346 0x2f404ac07105f2 0xcec3e341cf802a 0x644090882283c7)) (q (w 0x24c0f186c90576 0x22413982a3019e 0x1ae40af82f505e6 0x7f40d181cf0dc6) (w 0xbe400a80190b1a 0x7ba038c09500e2 0x8942774095838e 0xcc415d871082bf)))) (q (q (q (w 0x130c16d83c1008e 0x73e3f7832d098a 0x123c0fbc38d0b41 0x1c5437186e508de) (w 0x640c7858d0996 0xba4316425d80e2 0x9a620c85f70df2 0x168c23782778a3a)) (q (w 0x73c12e83e10af2 0x63c2c684cd0996 0x9fe03884650032 0x11b421f84c304ed) (w 0xf842bc85a308de 0x63c2c684cd0996 0x1b2213bc0710032 0xa4e17982bb05e2))) (q (q (w 0xa4c354827b0861 0x1c4c38e8351094e 0x16841ca82e10ab6 0x11bc26284c30b3a) (w 0x1b7437186b904ba 0x92c13f82770e2a 0x163426684cb01a2 0x68c0388465031e)) (q (w 0x28212ec0150032 0x2034231414f829e 0x149c0a782778872 0x3340f688b484ff) (w 0x8e4084827f84fe 0x11940fe825d04a6 0x1be2149c0f3002a 0x39413f42a78832))))) (q (w 0xa4c07282530472 0x424232801503fa 0x2c00687e884ff 0xa4e0ce81a1112a) (w 0x154c1f3115d 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(4,8634067138824843673804),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(10,11677458491),(12,11811676219),(13,1835103),(14,38689094494810157191938090),(17,3122240455364105195389349438561857214248787978),(19,92918531571846),(20,132505044328583),(24,132503500464273),(25,2268352339660451890939053325606752926706107787283620184089),(32,2596388618048149642761230625251354),(33,13651113095330943262770),(35,130307833077937),(39,132506990280872),(41,1053944579131490442),(44,134706013634740),(47,846772399001305134),(48,837768498281513018),(49,1378133375638200343),(50,139104060408019),(53,15100756118),(55,120960977551507),(56,62127843303483),(57,99517480624262),(58,16175112368),(59,1085492869623087313),(68,11745288330),(71,9298240006267967594703),(72,84628054184646193696653329),(74,6863017556718577172626),(75,139104395952333),(80,11745362058),(81,103367400792108542938767439),(88,8080583734224185606283),(90,284755528844462387205580783645),(93,101716503920686),(94,15100928138),(96,16443449524),(100,10738704531),(111,8892393618396201476263),(118,2089335797133173826439968242941962),(120,1378133375302656018),(121,12349513885),(122,123314750656774361684967490),(123,94018043199622),(124,1026919683100868776),(125,124804368777350),(126,14905419600110310195234),(127,15101173920),(128,99515601338502),(135,480499473612556158816159750003381940535325),(137,259998541189180248672323338274),(139,16980025520),(140,1324114368224616454),(142,138552290484302),(145,95668787273862),(148,1139544858761240749),(149,203543699298603833271004418297796624095009789439967238),(151,101716571013289),(155,1085497267870892232),(156,8412728727938734350496),(157,7342632900436203716742),(161,2028384577127457100133599765872650),(163,15101001904),(167,129204361715872),(169,837765199746654346),(170,1053944579064430763),(171,1053937981860438154),(172,9298226494919799046312),(173,1053943479552794762),(175,14020088509200773636125),(176,2596433184796258281169247512297501),(185,309520072249178594676352221213),(188,1022577161913338461127598268463),(192,11179006164834193850394),(200,1008926723457204320),(201,14020088508102268911676),(205,8707921672960638042284),(207,139104395583661),(213,1135039062526509102),(216,139104060408025),(222,14610325769466728251436),(224,828761848379785363),(225,623994624443480996675914637468),(227,102266662445202),(229,139100771778736),(230,14020088509200706535453),(231,5132053817006858142411265802469520),(236,76473413581726355199271084),(241,34759975017706604842237978),(251,1661898639029370968),(255,623994626214553090732064317600),(256,309517654397539365418002808861),(257,39880105715385409693652691735254884369),(258,13577366650333239574576),(259,517286693199637728055689100903967705489437),(282,139103993028781),(290,213859239936046),(300,309520072249205630018011766801),(302,604182445806290977819168596027),(304,129205167136941),(305,16980050077),(308,386280818198739755334967484475),(314,129205167038618),(315,9298240006267967209642),(318,13208386729564038815782),(319,9002839869815083491387),(321,247614002861602096447494873094),(322,1139531116543705242),(327,14020088509202183315548),(328,3449191),(329,125356406612143),(331,1026944424931451080),(332,279807093454717274161278091281),(333,132506990485680),(339,7651336297),(340,34155954870293302811500561),(342,316941969755170293510409076768),(345,12175328519691929477130),(346,70730278001255868624650444),(347,1085496717980852429),(348,309519770017750726360718090257),(353,8670987648019868237962),(354,7505387898412236316570225952514146),(355,1053962173465305226),(358,240188176162233725026115518486),(366,9298244509318241452204),(367,871582330806791721326362484768),(374,981886983818363015),(382,9335137998015148269772),(387,9335079418780842295464),(395,1026944424327389391),(400,119310971953353),(401,123709554950225),(402,120960977633482),(406,1080987069898670224),(407,13577380161132188983344),(410,125359158403281),(412,114852675792881974466011165),(414,2676394351055606664510409844686525828128268317),(416,284755528881373902945917337626),(421,38689906390261073732845630),(422,1026944424864342170),(427,1544798451580813394),(433,9298244482926741102748),(441,309519165997612314212440637474),(444,1835225),(446,1026942225639669967),(448,2332717292293872877564855278870554),(453,1080994218402029740),(461,810743601982406702),(465,8892357587952868163744),(477,1139536065151606984),(478,12802319643320634392602),(481,1135030266232520860),(484,1261715),(485,316941969902793790644325449754),(486,100949106403997718168330257),(487,4169401060405654708286),(488,1022601344229814078840305811543),(495,871548477452536443168008413201),(497,139104597016685),(499,8301953677456122576942),(507,257522661258232982507863982102),(508,14698070163),(510,132503702012077),(522,94018378743942),(525,1139544862318100653),(530,16108036264),(531,15638003880),(533,62642465759313500837753139731270164562),(549,1058448728715903115),(550,15200837754806436823120),(555,1139536064883155144),(559,1080994218401956012),(561,1135039063399170220),(565,1139543212648267957),(568,2089328376143321542761969745133590),(577,102816686669997),(580,38689205319407379912327193),(586,3936378274536089636861533962397485437844471837),(587,104575551798932480008347677),(589,16913440948),(590,16443408564),(596,38689906390264372535951410),(600,1058466873409741007),(606,95668316520464),(615,237503102304318),(618,34760011924706101771681818),(622,1085492868750647503),(624,14942159955973048975366),(625,14315123789751604543522),(627,1026942225639629000),(628,3547451),(629,38689906381256622854504496),(630,12617949344),(631,1711436585595797564),(632,101167217770653),(633,3547409),(635,3547417),(636,111225898279992692725637137),(637,3547421),(639,14647165183078376472610),(640,14794739135668052885538),(641,1139536061862895788),(643,14765744275),(644,3186983),(646,132502896615594),(647,123705796304977),(650,3481903),(652,3547439),(654,138546787524713),(657,3350835),(659,227),(660,38689094494810157191872538),(661,129207784136843),(663,3416379),(664,1139543212648317098),(665,14942313105852063088706),(666,80273610948710),(667,80273610948722),(668,2028448957264014187361744988487686),(669,1080944184179867760),(670,702641815480746012),(671,1053922586415644778),(672,15052993570294320398402),(673,8855446083207178027152),(674,1544791853705740358),(677,3383631),(678,15101264080),(680,3481935),(681,3514703),(683,8670987639222433071242),(684,1139544861915447469),(685,3383639),(687,21269980649851854681295169527417667606),(688,2974039),(689,3514711),(691,3383643),(692,3416411),(694,38690238436155800974508092),(695,37783175028473663364497464),(696,100949254004974105169363023),(702,2596457949340327102683570799861789),(704,132505044336774),(705,35063091988392191936053318),(706,13872528067959399579673),(707,2596428235151942711924780267995153),(708,35062427851554094177517600),(710,5973205051),(711,1135039063399211168),(713,264948790558054204299589271594),(715,132503768924305),(717,76171219020332837100937416),(719,119856901996639),(721,3481969),(722,279805582297442751477300068377),(725,9335079442422691348680),(726,13893189766),(727,129205167063215),(728,287236849347507371761057022026),(729,123709018079325),(733,190773858123838),(737,1715935237286715480),(739,38690238436163497690120252),(740,9298086833846011830353),(742,132503769120937),(744,12617949360),(745,3383667),(746,209465555796030),(747,230906032537662),(748,233105055793214),(749,188574834868286),(769,80273610948632),(782,1053937981860438171),(796,8043428987816261165072),(798,837749804301860922),(800,927821796849270862),(802,12148146336),(804,981864992377716826),(806,14631419999),(810,316950433158366405036788400176),(812,120410483581133),(814,14056842373115293614106),(816,1135006073687965820),(836,7600761199081552486428),(900,8264925050529462878257),(903,9298244509318241714379),(904,13893189833),(905,3383655),(906,123152886472800),(907,15033221209),(908,131956428636249),(909,9298244509318241714380),(910,3449209),(911,3088753),(912,13909421554458692288560),(913,106390194929471084095078425),(916,316947712484917911668748910624),(917,1693417239149863000),(918,227057741840446),(919,38689795660251537076584496),(920,9335151511563212128460),(921,4722888952109372784696),(922,38689205319407381120532512),(923,38689205319405182097276960),(925,1080943082252017745),(926,2535581007247497584407427622076442),(927,4722834908913844338744),(928,4280153588489666625598),(929,1835097),(930,12618090910408166268950),(931,8412728728488691105946),(932,10738704523),(933,124524082223690521447628832),(935,15033114711),(936,8855419025868775497821),(937,235304079048766),(938,13893189703),(939,12618090910408166268998),(940,8412562071110269894824),(941,15100805267),(942,91277847263391892245962766),(943,1026922431678636204),(944,38689795678274732215959600),(945,37783101309059610951745584),(946,1843350),(947,13624410251),(948,113812742340747),(949,1085491219751624864),(950,80273610948694),(951,1139544862318485724),(952,3514721),(953,132503500562592),(954,1085491219751575712),(955,2744623),(958,1134987379708313724),(959,1008886590141939808),(961,15369617503),(962,9335079445721628926112),(963,927821796849270879),(964,139102986281120),(965,1139531116141191322),(966,123709823721632),(967,1139531664621740211),(968,76171219020332837100970184),(970,16980418780),(971,3449175),(972,316941063208429071974319644701),(973,9335043409777314562228),(974,13577744960948678787176),(975,139099966382240),(976,139102986403957),(978,3416445),(979,11476926603),(980,1135006074023149614),(981,9335065932174168686746),(982,98967590600790),(983,16980418748),(985,14698373270),(987,102814740168794),(988,1058448728581857446),(989,12550586507),(990,132503769120943),(991,14698152083),(993,13023824698389683585038),(994,240186966904296145429062623246),(996,16443400372),(999,132503769030816),(1000,139104395567264),(1001,8855265913380808163472),(1002,119853613244499),(1003,8892344067255361183910),(1006,8634085096041432768608),(1008,1433769),(1009,16107962497),(1010,12550840490),(1011,132505715417264),(1013,1135030266030686301),(1014,106390194929471083759927328),(1015,1080987070167130256),(1016,3481963),(1017,15100756113),(1018,3383659),(1019,37783175123059703584325706),(1021,1515680),(1022,3449203),(1026,9298010295746184970396),(1027,2810221966267267623222123037917913611664670876),(1029,1139544861244612796),(1031,14698152075),(1033,14698537099),(1034,12685009069),(1035,1794205),(1036,4612203984067488104504),(1037,38689205319407381657403424),(1038,139104060407995),(1040,3121521),(1042,3416427),(1043,8634067138824709456076),(1044,12617908393),(1045,120409141239986),(1046,76473561110659443088392348),(1047,6862837375892594237487),(1048,132503701921952),(1050,14056995507048368701488),(1052,66797874337091978355261472),(1053,97318457368710),(1054,15975159617400802197542),(1055,228707009282110),(1056,41875550031805708413145556999003947040),(1057,38690238436163497690366014),(1058,11677671470),(1059,8302025741649311260872),(1061,1612350795918622790),(1062,76171182131347188388020378),(1063,76473450479738995181469900),(1065,2373326680062230796825448426045474),(1066,856689267271199337875698573341),(1067,2170458015767001613512579800506382),(1068,109412029912708484048576559),(1069,8707921672962785788108),(1071,7342811698350990658017191619158063),(1073,123709354016928),(1074,132506990280809),(1076,15101296856),(1077,76472970819354333613261007),(1078,1843223),(1079,139100033384605),(1080,1310743),(1082,9335079445721964552399),(1083,1310855),(1084,123709823385681),(1085,1843335),(1087,114852675792886373922201660),(1088,132506990542953),(1089,14564253830),(1090,136127403826747570550662301185919206703114),(1091,100949106390486919353589774),(1093,76473450488742895968469198),(1094,111225898279992691517685777),(1095,871548477895258300936769241117),(1096,120409141239978),(1097,810742502202163314),(1098,1026919682966675591),(1099,8412526043962652614802),(1101,8412526042313250930856),(1102,264948488215860274008162443278),(1104,1080977166776803345),(1105,139104060145844),(1106,34156139337734039571472401),(1107,9298172442926029996188),(1108,279807093454690238819551412241),(1109,837755299107913761),(1110,279805582297442738281549864977),(1111,34155954870293303012827153),(1113,8264979100320718872634),(1115,128651250016362),(1116,138548129734672),(1117,12550668427),(1118,102816686710944),(1119,9335151511563211866284),(1121,123705796304985),(1123,1139543209426747561),(1124,1139544862318485692),(1125,104576031423286146071388186),(1126,13355929156955920621615),(1127,129207314809039),(1128,16913268865),(1129,102260554784826),(1130,657601420891725911),(1132,1085471425857691816),(1133,11812544672),(1134,11745435808),(1135,1080981022584717456),(1136,120407731691654),(1137,139100570378413),(1138,102815545606278),(1139,9335156008563756302517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305694,get4 s1305694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97607280dd04b9 0x6400a827f0525 0xec442a86cc8593 0xe5431583d90db6) (w 0x123c3d4879504c6 0x16843b8871d0e56 0x113423785670b4e 0xb2437386ef0832)) (q (w 0x132c0ce81a10f5a 0x63c2c68243099a 0x9fc03880150032 0x132c275424384ba) (w 0x1c400c818f0b1a 0x132c0fb846e84bb 0x1c400c818f0b1a 0x2c006853483ef))) (q (q (w 0x9fe0d0819d112a 0xb26090808503dd 0x115c144832d0541 0x20c1fc42899026) (w 0xac14485350543 0x1bec36784c70592 0xde413480b5087e 0x34407286dd0532)) (q (w 0x76c07982530c5a 0x1afc0fb827f03aa 0x133412e85f70df2 0x68c205818f0b1a) (w 0x90c24681a1084a 0xae2328019002a 0x102c44a81d50591 0x1634265872e83ab)))) (q (q (q (w 0x1c60388019031e 0x76e37381f904fd 0x76c0f8841900e1 0xae00c80150056) (w 0x1c600182bf0b59 0x94a0fbc4410531 0x1d1435c424381ca 0x1b1a12ec6e30d92)) (q (w 0x10ca134c6c5091e 0xbe42b842898556 0x13342658040857f 0xaec0e782f28083) (w 0x7541258053011e 0x14ec06685270242 0x2b40548089017a 0x1bb414981f90346))) (q (q (w 0xd0436141cf834a 0x1b8406883990e06 0x69404480bd019a 0x2f600c80150056) (w 0xc01dc03b0b59 0x73c36980bd0007 0xac0d281fd0c62 0x2f60498019002a)) (q (w 0x2f406e809d0141 0x26402040a1802a 0x18c415182bd0da6 0x39406e85ad0dc2) (w 0x32c042808901a2 0xac2c680a1019e 0x10600c8015034a 0x32c10180e50dc1))))) (q (q (q (q (w 0x1bdc0d185fb019e 0x540d280410d62 0x1352050c02b0032 0x1c0c370827b0732) (w 0x1d9436186d30c62 0x14ec04180a90136 0x10435886f70b1a 0xac0d280a10126)) (q (w 0x15a04dc019002a 0xacc07e8045004a 0x138410585490446 0x1fc27984e90002) (w 0x11c4156857f009a 0xb7c05a87c50c2e 0x344180863104f6 0x1b8438180f30d86))) (q (q (w 0x6dc09e814f0852 0xb240c680530eca 0x26c0088121010a 0x132c14981c903f2) (w 0x17ec0c7858d03fa 0x1bb434f86570346 0x10435886f70dd6 0xac00c8015034a)) (q (w 0x332008c0a10126 0x1d943708301067a 0x10435881a30bf6 0x2743188039031a) (w 0x540d280a10022 0x8a012c02b0032 0x12ec1c284a30596 0x8e4382839f0972)))) (q (q (q (w 0x15a43d282530442 0xfdc2b2855d09ee 0x185c361827b06d2 0x444012807d018e) (w 0x7e40c686d30c62 0x2c01c80ad013a 0x2840498011005e 0x1bac37b80410d62)) (q (w 0x17ec32b869f0dda 0x68c0d2819d0342 0x642c684cd0996 0x1622008c02b002a) (w 0x77410c401586ee 0x8b4115889a8033 0x1f9430e821a8047 0x7ba012c22b0212))) (q (q (w 0x14034802b8246 0x136229881c8083 0x106a034c1af1051 0x162204dc45d00b2) (w 0x11ba050c377074e 0x10143af40b58a1e 0x1bbc24786f2817b 0x1df42478892839f)) (q (w 0x73c003800b001a 0x6600c8184839f 0x1c005800d01f5 0x6fc07c40fb880a) (w 0x1c142478702830b 0x1f940c1825083ab 0x132c1ef41dd8456 0x47c0f74203899a)))))) (q (q (q (q (q (w 0x812111c1b50417 0x7620c9c1931042 0x132c25441d98212 0x133426587228527) (w 0xace1cf873c855b 0x1272169c3750e89 0xb7e45f88a30716 0x132c1bb83110e51)) (q (w 0x197427742e9899a 0xbbe19d84cd073e 0xbc616f816d1145 0xbee13b816d0871) (w 0xb4a0acc15905b9 0x22c09542dd8ab6 0x1c7425384ad0926 0x11bc2d485a109e6))) (q (q (w 0x4ae1ba87408117 0xc7e26885d509dd 0x86a194c31b08f5 0x3430142338466) (w 0x184400386110016 0x2c003853e865b 0x3da198c6e9001a 0x190219ec00d000e)) (q (w 0x1aac006800b000e 0xaac3e183da86a3 0x44331436f80a2 0xe641b7437f8026) (w 0x1a1434185e90cfe 0xdbe00d868d0c42 0xe2e35482ab0d91 0x226a1c6c2310431)))) (q (q (q (w 0x14435943c580ea 0x186426c8488878f 0x1dfa1ecc01b0dc6 0xf6e005800d000e) (w 0x1c29e80d7001d 0x177a1efc00b001a 0x3a1fac0d701aa 0x1b6c1ed43f78016)) (q (w 0x34003853487b7 0x94a1fcc6e70016 0x3444944058472 0x5fc3bb82ea8817) (w 0x106e41e84ce8827 0xf5c33f830106dd 0x35e31085e901ae 0xdbe00884d30bb1))) (q (q (w 0x95220ec0e104a9 0xef41c24425834e 0x10c607280ca877b 0x1d02227c09f0195) (w 0x5c08c44518e86 0x1cca00bc17b02fe 0x142400b41198e86 0x1d0c40d401789c6)) (q (w 0x115606a817282f7 0x1cb2100c0d50401 0x13fc0de44618022 0x11a626e8478837b) (w 0x18941d383010e69 0x11fe11d87ac88e3 0x11fa189c3130cb1 0xe9c39a447f846e))))) (q (q (q (q (w 0x134c00d86b90622 0x74c0e887bc8913 0xa6e14d845683a3 0x206a08cc01b0231) (w 0x150c17944a38022 0x39412a44a98e22 0x137e11e87ac899b 0x11e43f382e104e1)) (q (w 0x440a0801c89c3 0x24c03e806a803b 0x137e11c84de89cb 0x2232270c35509c1) (w 0x14435244eb8b3a 0xeee1dd83ec89ef 0x61a00bc141002d 0x209421940df81be))) (q (q (w 0x1d7227ec3f3107e 0x1eb20c0c1410302 0x7e40fd847f084a 0x95c0d6847e89ff) (w 0x109227fc4ff04a6 0x7e40fd87ad09be 0x95c0d684de8a0b 0x18d2282c50504a6)) (q (w 0x1d2a284c633091e 0xdc41ee43018602 0x96c12f836a8a17 0x143e188870486d7) (w 0x1fb228dc6890fd9 0x142c28d83a70b92 0x17ac17f85fa8a17 0x43c101451b9142)))) (q (q (q (w 0xe5c2b64203874e 0x149608d818a8a43 0x1c0a19ec00b0679 0x102a2a1c5fd0532) (w 0xe5c2f7440b8dde 0xe842a045478bfe 0x19c07843a5874a 0x100c1ff84a680cf)) (q (w 0x1c00683f681e3 0x1c006853c87ef 0x3429d44038016 0x1b422a0c00b000e) (w 0x14e22a4c701072e 0x5c423b4565866e 0xb7c0d780f888ef 0x1bd22b6c2310f5e))) (q (q (w 0x26a2b8c6af0146 0x11c4363457b847a 0xdc439944718bda 0x1bd41e685f88b17) (w 0x1a2c1e685e88b1b 0x8f411c80fa8b33 0x11c623886a48b4f 0x6d22d4c1950bfd)) (q (w 0x1a3a2dcc1050212 0x1c5444645c1905e 0x177616080268b9f 0x9422f2c8590c59) (w 0x1c32445eb8352 0x1cda305c00d0016 0x1bb42a046118622 0x187617f87368a83))))))) (q (q (q (q (q (q (w 0x182a320c33d0431 0x69c20e460b8d9a 0x61419e838c883b 0x1cda324c7af0c87) (w 0x17d41fb46538a36 0x180406c85e087ef 0x35420143f587ea 0x8f420e465d865a)) (q (w 0x19961bb86068cc7 0x199e31183a70d69 0x19ae38283a70c61 0x19c60d381b30a81) (w 0x1dca0bdc7eb02f5 0x1442f7469f83f6 0x35431146ab8d4e 0x206420546cd8c12))) (q (q (w 0x185c06a86308dd7 0x18aa1e7c6cd079e 0x197632e832d01aa 0x188c35383810d65) (w 0x125436946cd8d4a 0x1a5c31386d70c8e 0x1b1c13484b8892b 0x3141ad807a8d2f)) (q (w 0x69c127407b8186 0x210c23384a68187 0x182a062c5d70e3a 0x7da1adc23b046e) (w 0x151c2a486d3032a 0x15ea0fbc4af072e 0x114c0cd44af8212 0x15ee25785270a93)))) (q (q (q (w 0x143a27fc0e709fd 0xf841ee854703ee 0x143e375866083ef 0x1b0c35f82690e81) (w 0x206438145478e86 0xbfc33346eb8e0a 0x147217fc3dd07c2 0x1ccc2568509074e)) (q (w 0x1c02333c5d70e3a 0x1baa385c6930282 0x92333c3dd0cce 0x18741a84025837e) (w 0x22e4395461d8a82 0x1b9a386c73b0bf6 0x15040c281cf0e82 0x8f42f54711837e))) (q (q (w 0x1c8e11c878e8bd7 0x7ec4634725838e 0x4a609488be8e4f 0x17a22acc23d0ab1) (w 0x1ca6345868f115e 0x1562397c8390989 0x16611e845900b2 0x189408a83a10505)) (q (w 0x119c27f8411081e 0xc4418288cd0bda 0xfcc18588250522 0x20fc2eb87371036) (w 0x1afc36186810d82 0x1a0a08ac6bb0d8a 0x5b40da42839166 0x93e120824e860b))))) (q (q (q (q (w 0x93a185c41909f1 0x93e0828103035a 0x17e42fd8441065d 0x75402143a18bfe) (w 0x22da27cc7030dfa 0x123c43f44ff8882 0x1bdc37d86f90dea 0xaec03885568bf3)) (q (w 0x1cd60ca85868d77 0xb1239cc1ad0805 0xbfc420473b87e6 0x11c217fc72d0ae6) (w 0x1cb42b984718a16 0x100e31584028a17 0x1cdc38683110cd5 0x19ae39685b51036))) (q (q (w 0x1b0c31284890d8d 0xf5c33583710bda 0x120c0a482fa8913 0x10e02186e68293) (w 0x1ce2061c22d0185 0x94c12b822b045a 0xf5c0bd462b8c56 0x70e08181c28e73)) (q (w 0x66c008843f0b8d 0x6bc0308661039e 0x94c12b82210476 0x149c0ba80dd01e6) (w 0x1ce435d850a8b8f 0x142e1fa852702ea 0x6a439ec43f0335 0x8843d28251096a)))) (q (q (q (w 0x123c15681730aea 0x1a4c3108691074e 0xfd428580110c0e 0xf5c0ba87430b8e) (w 0xe9c34445c78a4e 0x172640d87370b92 0x1cb42b983f508e1 0x148440b835a88e3)) (q (w 0x18433081cf0022 0x95c110823b035e 0xd6e06e80f304a6 0x1c0437d84fd0e0d) (w 0xc941d382a30e16 0x109c25382670a12 0xbe432c871b082e 0x206c39b85b5072a))) (q (q (w 0x1d0c39684710e72 0x19a238c3f507ae 0x140424384850a3e 0x7d40f982290ba6) (w 0xab42c481730ae6 0x1a441f983a7091e 0x1a4c346868b0c42 0x44303863b0d0e)) (q (w 0xd6c1fa836308e2 0x19e1eb85c70e86 0x18c21adc4411149 0x146a280c5e10622) (w 0x19fa284c2f905ea 0x1c1228fc6810b32 0x1222290c5ff0c22 0x6541ad459987ea)))))) (q (q (q (q (q (w 0x181c2f4868d0d1e 0x54e3d3815286b7 0x9cc29d87690d61 0xda41d0830b079a) (w 0x15443d287970bf2 0x176441f85d70b46 0xe861eb87430a8e 0xe84008835b0d25)) (q (w 0x1f4042815304ee 0x63c293812d03de 0x1f4c0e382210476 0x324079825304ae) (w 0xd6e033817501ba 0x168c1bb830b0bbd 0x19ac2ec87170e32 0xfd403383d70743))) (q (q (w 0x1994101454786b6 0x4433e86870c76 0x17a431086910d1e 0x1c122e3c0110d26) (w 0x151a2efc5ff0e6a 0x19e033835b0b8e 0xd6e382851d0bbd 0x14d42a3c48f0e81)) (q (w 0x14ec3be80110e86 0x3243a485370c7a 0x38443b83d70062 0xe9c18f403180ce) (w 0x18f43be853d0022 0xbbc34145c78a6e 0x171a2efc6810c42 0x18f43be853d044a)))) (q (q (q (w 0xf3e1e7881a8b8f 0x4434985df0d21 0x1fac2d68093079e 0x171c40787670196) (w 0x9040e981ef0106 0x48c11081a70366 0x93c12982570e86 0x19c07088770062)) (q (w 0x181a018c3d702ea 0x169431640678e52 0x952127c6010c62 0xb21e7c1a908ee) (w 0xb602d805d053a 0x106402dc0110e7d 0x14d431e853b053b 0x1df4008881888ef))) (q (q (w 0x2822d2c5370c7a 0x1a4c3488621091e 0x11c22efc0110c0e 0x11c62ef81fb0a16) (w 0xc40f880d101ba 0x34406e85df0742 0xe8601881f107ae 0x1692285c23b0f9d)) (q (w 0x1cca2d2c0c90e92 0x1840e7801106ee 0x7e40f8850b065a 0xdde01883a103f6) (w 0x7c41bb83f508e1 0x21dc2d243778062 0xddc03380110b32 0x7c41eb83a10e86))))) (q (q (q (q (w 0x22ac2ef43778062 0x1d0c2d243a18022 0x332238c0e110ee 0x16961bb80e10106) (w 0xdc01681a70a1d 0x1d0c2d285c70196 0x11c41d080e110ee 0xf5c0fc81fb06ee)) (q (w 0x17f2018c03103e2 0x13dc2f64377878e 0xf1e35583770abe 0x5619681cf0029) (w 0x182431f80330d4d 0x1f5413d86af0d66 0xb36166836906d6 0x1b0435b889d0d49))) (q (q (w 0xf1c16685ed0c4a 0x15cc2e985670ab6 0x6b433842cd87ba 0x8260088208878f) (w 0x912106c0110419 0x443ae42458022 0x9fe373827e88e3 0x7621eac3d5110d)) (q (w 0x42402c41d983ae 0x36e06d874880b3 0x602197c4d7065d 0x135c18541818022) (w 0x26e084809a8617 0xf220a1c0ef0285 0x1b402043c9814e 0x1b606a80a08083)))) (q (q (q (w 0xba2050c0110779 0x10040de40d581b2 0xba626d8586837b 0x81a1dec0110a51) (w 0x1b2c24a42078022 0xce00880328803 0x232a24ac0e50eb5 0x7e40ee43d387a6)) (q (w 0x134e269865483bb 0x22a26dc07509c1 0x1fac166408b89ae 0x3c15c877c859b) (w 0xb3215cc5370a7a 0xf417b85c90162 0xcf409d82b902a2 0x884125822b00ea))) (q (q (w 0x7b40f5821f0436 0x38406e80d103fa 0x31c03e83d70e86 0xc41fe8083010a) (w 0x9240ef821a8277 0x4ee01880c70276 0x33a0efc0310f66 0xd042f642cd8276)) (q (w 0x5f402883770d56 0x4f410a81ef0222 0x149c40d82c30d9a 0x1fac1ee857f0a32) (w 0x3e20bec09307ae 0x1f9421c82190812 0x15c04680b68587 0x8a40fa81bd008a)))))))) (q (q (q (q (q (q (q (w 0x123c2778585096a 0x182c36b86270392 0x1b542f7860d0d6e 0xa8c17c83850c8e) (w 0x48c00f82f705ea 0x5f4161821503de 0x1194128818f035e 0xff409d80e10a4e)) (q (w 0x159c2bf84fb09e6 0x1c742ba87a50ae6 0x77c3f583dd0aee 0x5d43a180d101ba) (w 0xb34055809307ae 0x1a022c0310852 0xae40f78075023e 0x844125822b00af))) (q (q (w 0x38406e80450442 0xff409d83d70e86 0xc416680a70156 0x102c0e78042808b) (w 0x6bc0db80f90662 0x10e1fe82510432 0x884108824b00ad 0x11401281570086)) (q (w 0x174c16680ab014e 0x77c3f583dd0ae6 0x38406e80d107fa 0xf5c0ba80310e86) (w 0xf3436740438276 0x15e0f0821a808b 0x1d40f082610c81 0x14442b8044811b)))) (q (q (q (w 0x162413488b90b1a 0x1161eb87eb0d9a 0x11416384dd0f21 0x23440d80150216) (w 0xf741ae85730a96 0x1fac1e1834700f2 0x24c05780ab014e 0x934124849b059a)) (q (w 0x10c0f881fb03f2 0xde407080dd01a2 0x10e1eb80310e86 0x1cb42fa83df02e5) (w 0x13bc1b885c504b2 0x73c20187ad074e 0x6bc0d986610816 0x95c110822f0456))) (q (q (w 0x223a022c83104a6 0x1dc422784030cba 0x73c3a184ab0b7e 0x7c40fd81f90cc2) (w 0x10c41883d7008a 0x21420a40438062 0x1ab408e872a808b 0x11406740798d62)) (q (w 0xc4293884d02a2 0x13fc0ea408d8086 0x1bda05bc4b90976 0xc4438640f989f2) (w 0x11bc20c86f4823b 0x3e409dc11d040a 0x86c07cc18f036e 0x1c7405b822104a2))))) (q (q (q (q (w 0x15dc2e985a30f4a 0x7dc2b985790aea 0x5ce1ad83d70fd6 0x87c0ad803d0161) (w 0x2340b9808303d6 0x3840ba83d70e86 0xc402180d101ba 0x3e410c408d819e)) (q (w 0x1c7405b822104a2 0x15dc2e985a30f4a 0xd6c2b985790aea 0x3440ad874307ba) (w 0x2bc3f580ab01c2 0xf5c06e8031011a 0x94205bc1750086 0x84c10a80f70446))) (q (q (w 0x2dc293814904ee 0x23406380ab014e 0x5d4018804301c2 0x1bdc01986fc811b) (w 0x43a05bc6570d86 0x93c2fe85f30bc6 0x168c08e813b032a 0xd6c2bb871d0af2)) (q (w 0x1c0c05b861681f3 0xf5c3a1866b01f2 0x15cc2e985670ab6 0x7dc20083cb04be) (w 0x19ac04980af0fd6 0x34402b83d70e86 0xc402180e101ba 0x15e046824903e2)))) (q (q (q (w 0x193c34d82030be9 0x102c201871107f6 0x86c13a81850a82 0x19ac1308014816f) (w 0xd6c05b80af0fd6 0x38406e80d100ae 0x9240fc81fb03e2 0xc4021808d0e86)) (q (w 0x1d5c34a405787ae 0x1612046c25b0d42 0x2de30b86c303aa 0x14d207cc0af0195) (w 0xe0c2b5871d0e56 0x14dc1b8848f0676 0x1edc29d876d0efa 0x32c04980ab014e))) (q (q (w 0x3e443b83d70fd6 0x15c0218031089e 0x9540b581b48063 0x27c11780c900f6) (w 0x14ea021c1f903f6 0x15e301800f114a 0x8c410d81eb019d 0x15b410c407b8062)) (q (w 0x94451816d02ae 0xcbc369410f8462 0x159c2d183850d9e 0x4ee1ee85730af2) (w 0xa642f681e30bdd 0x9cc151813b0ea2 0x15c10a8021087a 0x4d421f81ef0a86)))))) (q (q (q (q (q (w 0x16e40da88a3025a 0x24c1eb8743031e 0x12641e040218a4e 0xcf421b84c305ae) (w 0x14c40d78453009a 0x43c11a85270042 0x31c05780ab014e 0x1ebc1eb817500f6)) (q (w 0x38406e80d10462 0xcf2010c0310396 0xd042f7405782ce 0x18c203dc5fd0bda) (w 0x1c0c36986c30702 0x17841cc807a826b 0x1ee09a88a90bde 0x1d4428083110c71))) (q (q (w 0x1ec09ac81b0e6e 0x8740c2809308ba 0x10fc02b82191122 0x7ec0fc88a30e86) (w 0x34406e80e10042 0xc411887af07ae 0x7e411a86428043 0x94c12a810f03f6)) (q (w 0x8c43d780211176 0xbc2010c03102ea 0x584030407b8b72 0x182c3d6840b0806) (w 0x99416d8136821f 0x131c26183590782 0xf4406b413b821a 0x4434086910d06)))) (q (q (q (w 0x35e1ee881b0ae6 0x52631985e50c5d 0xe64367885f0da9 0x20fc41281498292) (w 0x11c06b82830022 0xf5c087813b087e 0x1cba023c17500f6 0x35e030849d0022)) (q (w 0x147c25384dd1101 0x15dc008854b0e3a 0x12341ee881b0ae6 0x43426384c3072a) (w 0x58604181c082af 0x204c014863d0246 0x15cc008854b0a3e 0x5ae0ba83dd1036))) (q (q (w 0xd1401480830055 0xe541c787230012 0x55c22d827102d6 0x11c14280d7021a) (w 0x5d403d85eb035e 0x1d0c07080dd01a2 0x84018825107ae 0x1a3c14c85e88057)) (q (w 0xe5424e84c482af 0x5ae09a881b050a 0x66c21f81570022 0x1642bd85b90a4e) (w 0x5d4128818f0056 0x37406880210062 0xae1eb874301c2 0x6540b9c41905d1))))) (q (q (q (q (w 0x5f6347868b0bd2 0x75609a81c18022 0x1a3c345830b0bd1 0x206c2bc80110b46) (w 0x117c03241df87ba 0x4439b851b0f16 0x77c1ca838f02fa 0x1874008806080cb)) (q (w 0x19603281d483bf 0x156c2b385d30065 0x1a0c14182ad0ae6 0x1a2c348863b0c0e) (w 0x4434686810cfa 0x522019c3d70e86 0x209417c8479087e 0x206c41f87370506))) (q (q (w 0x5261eb87430066 0xb141da84bf08d1 0x152c3fa85d30a3e 0x122a0f1c68b07e6) (w 0x1e5c3fe836700c6 0x10b420b8591095a 0xccc21f847b0a46 0xe3c23c83a50546)) (q (w 0xe5417c830d0722 0x15cc2da83dd07c2 0x18842f483f303c6 0x19f434586910d0e) (w 0x18e083868d0d02 0x1b14360873b0d7d 0x71c0f7807d06ce 0x4c421182710686)))) (q (q (q (w 0x25c1c7833308f6 0x1e5c3fe882505f2 0x175c41f8737072a 0x52403180111036) (w 0x8f4032824b020e 0xf5c3a1802b0472 0x8406880dd01c2 0xfcc29a40638062)) (q (w 0xb14006800b000e 0xe543fe88250f2a 0x4440d85d7107e 0x43c030840b0662) (w 0x374068802100c6 0x8f411c83d70e86 0x194a015c0310056 0x128c1ca83910576))) (q (q (w 0x15ec0be8011026a 0x214a031c03102ea 0x574221841f0842 0x65445482e901aa) (w 0x1a1c2f4860700c2 0x1a3c33e86910c76 0x5ac098c0110d1a 0x78e04d806082d7)) (q (w 0x26c087828501ad 0x7ec0fc824902d6 0xc4031802b03e2 0x38406e80d10042) (w 0x9a015c3d70e86 0x2b405481c70416 0x5ae08281d501af 0x7bc091801f0a11))))))) (q (q (q (q (q (q (w 0x1cdc05483950e4a 0x5ac0e081351036 0x344010803102ea 0xf5c3a180e101ba) (w 0x10f200fc02b018e 0x71c0f7811f0bba 0x77a0e0c1050a4e 0x12342c541f78d76)) (q (w 0x146c17184c5022a 0x4c440d8737072a 0x38406880210062 0x7ec0f883d70e86) (w 0x45600f824903f2 0x3ec00881f70269 0x7e408a805900c2 0xc40ba801f03f6))) (q (q (w 0x38406e80d10042 0x52200fc3d70e86 0x34408281af01ae 0x15ec01580c701ba) (w 0x5d40108031003e 0x8e402385d081af 0x38406e80d1021e 0x5d42bd83d70e86)) (q (w 0xc400f85eb0042 0x1e54003404781ae 0x7bc40d8123072a 0x45603081c70022) (w 0x115c262809711cd 0x152c180410d821a 0x434014851f0cfe 0x22091c5e90c7a)))) (q (q (q (w 0x40408684990052 0x206c1ca84c5012e 0x45411c81230022 0x34402380ad0152) (w 0x31c1eb874301c2 0x840ba857b0056 0x35c018801f0bd6 0x1eb43d0858a8057)) (q (w 0x4440d83950136 0x7ec0fc824903c6 0x1d0c00f802b03e2 0x8401883d701a2) (w 0x7540d6810e803f 0x8e412b82630042 0xc400f8253047a 0x9a015c3d70e86))) (q (q (w 0x2b4054816b010a 0x98c01081ad00ca 0x7c129823d04ae 0xef2015c0310056) (w 0xcc40a080cb0126 0x84015804780c2 0x94c11e82390442 0xfd2015c031003e)) (q (w 0x197412b8263035a 0x8f43a1802b00cb 0xf5c13182530472 0x3a015c01f0062) (w 0x3400580070622 0xe543c487950a82 0x3e098881b0e6e 0x233404984810419))))) (q (q (q (q (w 0x119c06584e9104a 0x504267883f0e6e 0xcc4008858b0e7e 0x198c2a080610816) (w 0xf5c3a1800f0a0a 0x8fc03d8254801f 0x123445f40d787ea 0x1974008858b047e)) (q (w 0x35c282866300c2 0x7c40fd81f9001e 0x8401881750056 0x2140e0400f803e) (w 0x4d42ab80a90bba 0x18c0be852b0022 0x98c0ba8527035a 0x1aec087402b8062))) (q (q (w 0x54c01585a703be 0x98c010800f00b2 0x5d41eb874304ae 0xc400f82530472) (w 0x98c129823900ca 0xc40078059003e 0x11a007c01f0ff6 0x95c1108239035e)) (q (w 0x14d2015c2530bd6 0x2c003843f10b2 0xe543ca84c1001a 0x20fc40d848d104a) (w 0x102c19880110b16 0x7ec0f880610f5a 0x15ec015874303f2 0x8400f800f02ea)))) (q (q (q (w 0x2162023c3d70062 0x130c2cb85f7087e 0x209432e80d9047e 0x162c41f8047091a) (w 0x102c198832d0022 0x7e43e880610f5a 0x15ec01581f103f6 0xc40ba801f001e)) (q (w 0x16e42e8400f8042 0x654238401f8472 0x236a010c6c10d86 0x7e4202402b835a) (w 0x11e0c7886e8063 0xea42538373096d 0xc7c0f9871d0f4a 0x89440c85d7107e))) (q (q (w 0xf42031c48f0022 0x1b7c04786c90fd6 0x11bc22086a905f2 0x16f42d1832f111a) (w 0x1c5436e84a70b6a 0x374371848f0a4e 0x1b9435c874f0be2 0x5d407086e10e12)) (q (w 0xd92032c0e5001e 0xcec2c940a986ae 0x16b436487eb0716 0x87c09e803d0162) (w 0x21404181eb0efe 0x1b741f986b9018e 0x1d541c5403d8dc6 0xcec2d880a90546)))))) (q (q (q (q (q (w 0x123c35c86c90fd6 0x1ecc37183f30dca 0xf636e86df007a 0x20c0f5844b0efd) (w 0x1212054c0c7010a 0x1ff4058c4a7081a 0xe0c26a856b0e3a 0x2c43ab40d78676)) (q (w 0x172c2ad85d30e3a 0x612058c33b0b8a 0x88410d81e10b9a 0x24c13a80b109de) (w 0x1b6c36487eb01ae 0x1ecc36e86e5091e 0x1d3c06e803d0152 0xf607286e30d72))) (q (q (w 0x574224819b0dbd 0x129c25b8113087e 0x17140f983ab0752 0x118440c831f0b6a) (w 0xf43428011044a 0x1b8c24785270dba 0x1a6406e862902ea 0x1ae43a7864b0c1e)) (q (w 0x19400780e50dca 0x9439383da807b 0x11f2032c2310136 0x103c0c782f9082e) (w 0x14413d847107aa 0x1fbc1e886a881af 0x156c364882d0146 0xe4a06cc4c5072a)))) (q (q (q (w 0xa144488345086a 0x7bc0e280d9015e 0xc14096848d0152 0x1c740e5872b00f6) (w 0x1d842ce85a103e2 0x8c4451843f065e 0x1b8c35c874f01ba 0x384384801f0dba)) (q (w 0x1ee07286e10e2a 0x3f40cd84450dbd 0xc3c2618533047a 0xcbc237843f0612) (w 0x1234249849103ea 0x11843a0873f0b3a 0x1c5403d86850022 0x3842f886e10e12))) (q (q (w 0x1b64325860f0d32 0x149c37186b90e9e 0x4ea03dc0e50dba 0x114c45181bf1056) (w 0x3d2032c23100ca 0x2041a582790002 0xcec3ab82b100fe 0x192c34c86c904ba)) (q (w 0x1b8c1f986b90db2 0xa6a000c5d70f2e 0x130c26080a98496 0x11d418c85aa81b3) (w 0x129c1a584170666 0x1aa400080d9091a 0x10fc15182cb01ae 0x20942a9842f09fa))))) (q (q (q (q (w 0xfcc0a085190522 0x175c41f87530b6a 0x4423086df099e 0x1ec03286850af6) (w 0x3740ba86e30dba 0x1b6c30780e10be2 0x3c07286b90e9e 0x6e40894001807a)) (q (w 0x121c2238449066e 0x123c1f988cd0696 0x175c3fe85d90fe2 0x1962be860c807b) (w 0xfcc21781770821 0x167438987f50e5a 0x97203dc441065e 0x1cac2da855b10e2))) (q (q (w 0x35e37080f90e86 0x35c342801108a1 0x1b8437186e5091e 0x35e00780010dba) (w 0xf6c06cc1f91179 0x12da07ac69f1062 0x1b7c11081690e7a 0x7c401e825304ae)) (q (w 0x5d43a18119094e 0x123c35c864b0d32 0x17142da80110dca 0x3d434286dd08c2) (w 0x3c3718527001e 0x1b4201ec00101ae 0x1ec3d2862f039a 0x123c39584190b6e)))) (q (q (q (w 0xe7c05884ee81af 0x123c06b86310da6 0xc0c1e886ac8163 0xe7c2e2819305f2) (w 0x1bdc37a86cf0bf2 0x35e05885f70c5a 0x185407ac41900f5 0xdd4309861701fb)) (q (w 0x11406640d781ae 0x35c13b8151021f 0x43a089c2210a4e 0x64c37f82fb00e2) (w 0xe7c43182f90656 0x18cc38186d504e2 0x88407f85270226 0x43e07c88a7031e))) (q (q (w 0x1d14140807f0115 0xbe4226855b0eae 0x34c138837510c6 0x1c1436b851d0df6) (w 0x1bc438385ff0c36 0x43c35186350cbe 0x63c0838125114e 0x95c3e9822d045e)) (q (w 0x3fc0ba80f904a6 0xf42045c001007a 0x1b442b884b305f2 0x10643b1832f08de) (w 0xe7c147410f8ab6 0x43c31686f50d9e 0x16dc2de87a50b46 0x43e24784ab0b6a))))))))) (q (q (q (q (q (q (q (q (w 0x43c1ba80fd0c25 0xcec1cf842a81fb 0x1bf431886d3016e 0x35e24780d701fa) (w 0xdd41cf856f1031 0x8b419684030c16 0x78410c40fd8442 0x3f412a81b502c6)) (q (w 0x7e40fd81f101f2 0x5d4000808b0086 0x12b417c8720821f 0x6541ba811390c6) (w 0x186c382851d04e2 0x44a08ac6f30bfe 0x9c41ba8195054e 0x1bbc30c85fd0e06))) (q (q (w 0x10c4538115021e 0x5d407c808b03e2 0x22e000803d01fe 0x218c34b82f91069) (w 0x229c3128271073e 0x1b1c129844f0442 0x43e35b86c30d7a 0x7ec0fc82610f59)) (q (w 0x106403d86c1021e 0x17b435f86c3032a 0x3fc04586c70d8a 0x1ee00080f9007a) (w 0x22e1f8886306f5 0x43e29a80f50a7d 0x44e07f832b0115 0x171430382dd0d05)))) (q (q (q (w 0x45618f84ef0022 0x176a091c749004d 0x1a4c36b82d30022 0x3d436041258c36) (w 0x4c636386bf0d86 0x71c0f780850245 0x16e409682410192 0x94c12b87d302d2)) (q (w 0x48e0ba807b0002 0x88418f88c31031 0x63c2e082550022 0x4ee43d810e825b) (w 0x1a3c05b84610b69 0x32404e813a816f 0x79c035409d8002 0x4b409880d7013a))) (q (q (w 0xf409181f1016e 0x16a04ec07b0002 0x186c349851d06ea 0x2dc04e86c700b7) (w 0x27603d812303e2 0x3260da816305f5 0x95440281650871 0x229c045858f0192)) (q (w 0x58c21c40c983f6 0x35e12a81b5060a 0x441ba88190cc1 0x8ec23f8061065a) (w 0xf404e80c901ae 0x5d4293807b0002 0x48c0fc81fb03e2 0x1a2c07a868c813b))))) (q (q (q (q (w 0x185419182048193 0x1ccc2d1836d06ea 0x123c064801106de 0x16a202dc13100b6) (w 0x16e05b805b025a 0x58c21d83890195 0x1a0205bc1b5060a 0xc7c008856f11a6)) (q (w 0x5940b884388193 0xecc05b8255100a 0x16c04781130f1a 0x5d4000803d013a) (w 0x7ec0f8852700f6 0xa9c39f405b8246 0x1a4438183750022 0x7c402d86190d8a))) (q (q (w 0x180202dc07b0246 0x123c1ba88d300ca 0x1ee1cf831e80cb 0x1ea04ec0110b75) (w 0x11fc03dc6250022 0x88436386810d6e 0x32c04982ee816f 0x182c3d6839f063e)) (q (w 0x8ac315840b0cc2 0x30c1298221045e 0x2c006810e8187 0xcc41ba87630dce) (w 0xf1c330832d0f5a 0x35e12a841d031e 0x8bc33080fd0f59 0x29c07b40f5845a)))) (q (q (q (w 0x118c45d80cb0872 0x149c07a841d01ae 0x35e116841c8197 0x7c40fc80cb0815) (w 0xac43b80ff0186 0x16c06b800101f2 0x36c08740c3807a 0x134a065c2410a82)) (q (w 0x1bd4367862d0566 0x2c417c86ad0dee 0x19404582870ed2 0x32c07988a70166) (w 0x5d43f980930082 0x5a40c7822110ee 0xac12980b704ae 0x26431a40418002))) (q (q (w 0x1c2c07983bd0163 0x10434986d70cc2 0x88402d80c30056 0xf4129825702d2) (w 0x149c0cd40418002 0x11042d1832e816f 0x1c0c37c86ff06de 0x2dc02086910e0e)) (q (w 0x118c0c780c302ea 0x3fc129825702d2 0x1882020c001007a 0x125a065c683073e) (w 0x1d0429a409d813a 0x18f446a848f0022 0x14dc3b6853b0efa 0x21dc020880f0f7e)))))) (q (q (q (q (q (w 0x1cca020c0010186 0x73c3d6801106ea 0x107406bc061065a 0x35c0b7802c81b7) (w 0x7e406d824710ee 0x30c015804103e2 0x100a016c00100b6 0x24c04f8383073e)) (q (w 0x159c169807d00d6 0x161419d85b50ab6 0xcb40e7860b0f5a 0x7c40fc840b0cc2) (w 0xb4c27283828083 0x13bc2e2855b0ace 0x182c3d6839f0676 0x100c2058661065a))) (q (q (w 0x94c110822f0456 0x1a7c41880f90082 0x7e40d480d68083 0x1a7c129825503e2) (w 0x401e802d0082 0x158c43682d280b7 0x1eb403080110ea6 0x1a7c04fc32d0c16)) (q (w 0x30e000825702d2 0x191c353833f1109 0xda4017828d05a2 0x12dc3a2836b06ce) (w 0x1e5c08084a701e2 0x175c1a485b50b8a 0xfb4008837b0e5a 0x20c08a83950196)))) (q (q (q (w 0xbe032848f00fa 0x1ce0e9807303dd 0x1f4453802f0249 0xbe0ba822100e6) (w 0x1b1c340807b0d6d 0x229c045831b005e 0x21ec11080c301e6 0x4016804100b6)) (q (w 0x6f419c402f807a 0x13d42e282a50122 0xef43968799027e 0xc6c1bb86b30302) (w 0x22c04c839f01a6 0x1cc453863300fa 0xdd400881c901e6 0x1a44383840b0daa))) (q (q (w 0x196c30c86c50bfa 0x63c0b4887b005e 0x1a7c232817504ae 0x401e802d0082) (w 0x32a017c05b0442 0x19406487330022 0x219439f4065891e 0x186c34983750022)) (q (w 0x35c285817100ca 0xe7c06440658442 0x1b1c35b847f0c4a 0x1bfa032c22100ca) (w 0x1e640a082a30876 0x18cc04c839f077a 0x1b54285816502e2 0x19434887070816))))) (q (q (q (q (w 0x1a7c0f881f9048e 0x401e802d0082 0xba02dc05b0442 0x402d82570366) (w 0x203c080402f805a 0x1961d6807680b7 0x5a440b805b0481 0x1efc129825710f6)) (q (w 0x6a446c825480e7 0x7c40fc80d700f7 0x1a7c020802f00e6 0xb6000803d005a) (w 0xbe39f88190a39 0x1b8c37287eb063d 0x7c40fd80d6807b 0xcb41ba87ac8083))) (q (q (w 0x40c05b40738a1e 0x7c40fc80728123 0x6e402580ec80e7 0x11c4222841b0376) (w 0x24436f8141003a 0x167428a832f087e 0x1cb42ec85f10dba 0x1a141ed80110056)) (q (w 0x1a6436c86e30dc2 0x94c110800f02ea 0x6c200ec257031e 0x9a025c45f10ea) (w 0x1e140258071092a 0x94c11e887b020e 0xc0c0bc844c8097 0x12c33f40b78832)))) (q (q (q (w 0x1a3c34588d3016e 0x3fc01586810bd2 0x188a05bc2530462 0x30e35386a510aa) (w 0xda43a2827b0d9d 0x184c15f860c8193 0xdb41ba83f10c2a 0x14401040c98192)) (q (w 0x1d9403e80c90bda 0xe5425f80910186 0x5d402581130f1a 0x8c407f802b047e) (w 0x2b4013402184a6 0x841d887bf0e8e 0x1e5c2b485150aa2 0x442eb883f0bb2))) (q (q (w 0x7443d8107016e 0xc41298231047a 0x1aca010c001005a 0x63c025872d09d6) (w 0x4401585fd04ae 0x8c438182a70d22 0x7407f802104a6 0xc41298231047a)) (q (w 0x11b2010c001005a 0x12e21f84bf10f2 0xec4048c1b107d9 0x125c1ca8090816f) (w 0x12c05b860b0676 0x1cb441f859d0ad2 0x102c2a084030022 0x7401084df00c2))))))) (q (q (q (q (q (q (w 0x8c411e823f031e 0xb4018825304ae 0x6141c6401d8002 0x228c178845900ae) (w 0x106400b40218f5e 0x1b7c24985150842 0x16408c85d90e7e 0xf6c3a1801102ba)) (q (w 0x1b6437186e10d0a 0x27c20540178c96 0xfb406084c48097 0x12c02c81288123) (w 0x2441dc849d0762 0x9540c78021002e 0x3c00e81f103f6 0x5e000802d0062))) (q (q (w 0xe7401a80ef0a71 0xe1c03f8081077a 0xb4c04c808d092e 0x175c3cb83750676) (w 0x12e008883f0ad2 0x1c005800d08ed 0x12c30583b10f2a 0x1ccc1ff841f0922)) (q (w 0x100c1ba80110e7e 0x102c2a0832d00c2 0x8f411f84df07b6 0x7ec00b82210462) (w 0xc4007801d03e2 0x182003c001005a 0x100c19d8649013a 0xe541d883bf0c16)))) (q (q (q (w 0x102c00783db0122 0x2e018869f0fa2 0x26430583b10f55 0xcc40a083bd0126) (w 0x8fc2bd80610806 0x1eb400582210462 0x1c3e8869f07b6 0xb4018800f02ea)) (q (w 0xc8404540018002 0x1c5439f400787e2 0xec41f7400b8e86 0xcbc38f872a801b) (w 0x43f081aa802f 0x46c3dc401d81ca 0x7bc10a80ce805b 0x12e0c1814b008a))) (q (q (w 0x239406381e9042d 0x934025818d0242 0xce01986848097 0x37406880110096) (w 0x134c24780c48097 0xf6437286e10dbe 0x3440c7804b0cd6 0x1d0c06e87eb01c2)) (q (w 0x1fe0a280188097 0x7c41ed801500e5 0xce0088032802b 0xcc335800b0dd5) (w 0x9440f8801500fe 0x74068804b0ba2 0x1fac07080010356 0x5a00ac74301ba))))) (q (q (q (q (w 0x1b7c36e8441091e 0x5e37286e30dc2 0x1a3434984410d1d 0x354196403382ae) (w 0x1eca025c1cf0a82 0xcc448814b008a 0x5c06884890022 0x68c3a180dd031e)) (q (w 0x40d58251002a 0x12c2fa833c802f 0xe8403f88910067 0x12e0f880d10912) (w 0x29410e81450065 0x472019c01100ce 0x1cb439b86eb0b6a 0x7c4068804b0066))) (q (q (w 0x1b420140338e86 0x12e0e78661065a 0x7e40f883a100fe 0x1cb42b9866680e7) (w 0x34401980e700e6 0x1d0c12681f903e2 0x6dc0a282188067 0xfcc00882930d0a)) (q (w 0x1b7424788190e2a 0x1b9437186e10dbe 0x7e40f8803307b6 0x7400a80170e86) (w 0xb0a00ac0010356 0x5cc3424017829a 0x44347868b0bd2 0xe5c08e86d28067)))) (q (q (q (w 0x206c29087370b6a 0x1ce3a180d10e5a 0x1b8c37085470db9 0xcc039807f8dca) (w 0x1a12046c0d10e86 0x44019868106e2 0x9440c7808c8067 0x146c3a18736811b)) (q (w 0x173c354409d81a2 0x167404e86e10be2 0xcc046808f0e5a 0x9440c7852701a2) (w 0x9440ce81a3002e 0x16bc033408d8a4e 0x98434240678022 0x9841d0409f87b6))) (q (q (w 0x27c03380e70096 0x9340fc81f10022 0x1cc047809c80cf 0x206437140738a4e) (w 0x23c17f409d8dca 0x27403980e702f6 0x7c429380d100ce 0x5400e808d0e86)) (q (w 0xa9a00ac0010356 0x184a017c73f005e 0x16ba033c6bf06ea 0x186a039c017033a) (w 0x236300861902be 0x1b1c31282250d2d 0xfac1ca808d06ea 0x16742e2846f05f2)))))) (q (q (q (q (q (w 0xdb400884190e5a 0x560728014811b 0x198419684550911 0x8b41ed8403039e) (w 0x2763a182210456 0x1a142f482030c41 0x1a3c343867d0c76 0x27e00886930d22)) (q (w 0x183c31480630d09 0x192c37286e30dc2 0x27404f84890d32 0x34406e80e10e86) (w 0x8b40a68276813b 0x5400e809c814b 0x1c7439583f8802b 0x11041ba84b70b96))) (q (q (w 0x73c3308541065a 0x8ac11683310f5a 0x8b41cd401d8442 0x5204ec37f0456) (w 0x7d4036401581ca 0x18dc336848f09c6 0x89c11486790cde 0x226c0b3801880db)) (q (w 0x7e402780750033 0x2de03487bd034a 0x964009824500d9 0x179c302861f091e) (w 0x2dc33c867b0cda 0x543a180dd01c2 0xe84342406d8002 0x59c0c440b78022)))) (q (q (q (w 0x7e402780751136 0x1b41bf87bd034a 0x1b6000801500d2 0x181430f848f08a9) (w 0x19e4009867b0cda 0x1d43f080228187 0x43a180c30496 0x1b41178221002a)) (q (w 0x30e0ac804e8047 0x1a1431082010c0d 0xf2062c0110d26 0x7b406785c90322) (w 0xdfc0c484350b02 0x384164818b0002 0x314068800106fe 0x5c412081d10186))) (q (q (w 0x92c110804f087e 0xd8c3a1800106fe 0x5403682490046 0xf6a00ac0e501ba) (w 0x7e4011c50f0096 0x6740d0825303e2 0x76052801c807b 0x1d0c29381a1007a)) (q (w 0x7c40fd8022807b 0x191412a8257045a 0x8e0d58743007a 0x1cc2a087630661) (w 0x6740ed87430f52 0x7c40fc8133031e 0x8c117825304aa 0x40d580150a4e))))) (q (q (q (q (w 0x7c40fc80d68047 0x1fa01ec19d0342 0x1d0c0d1809f0b32 0x2dc01786ea8097) (w 0x12c12b81f10e86 0x9fc0088740805f 0x8dc0308541039e 0xbc3a1803d04a6)) (q (w 0x102025c19d0342 0x191412a82570476 0x6ac011802f0096 0x229a011c0150002) (w 0x3fc00083e701f2 0x1d8a017c0150046 0xcb42a087ad06ea 0x7e40ed83310f52))) (q (q (w 0x63c129807303e2 0x74025c19d0342 0x4293802f0342 0x69c021402f802a) (w 0x10e09981f90736 0x94c02185270095 0x54000802f045e 0x2ec05e801c805f)) (q (w 0x95412b822d03f6 0x7600a8001005e 0x223417c800700f1 0x16d42ce8419089a) (w 0x1c141ca84ee800f 0xdb404683ed0e06 0x168c05a84ee805f 0x1cac2db85bd0f4a)))) (q (q (q (w 0x1a2c469848f0832 0x1a0434986910d1e 0x1c45c40438022 0x16a003c72d0e82) (w 0x1a3c10386d30f7e 0x1c38187050c62 0x20fc2e2852f0ad2 0x67412081a30e5a)) (q (w 0x21ec0c782210086 0xdfc00a803d04a6 0x1e00e80230002 0x184c31680630d15) (w 0x1a7437d86f90dee 0x1e00e80070ca2 0xe5401788d30d2d 0x19c2ea836d07da))) (q (q (w 0x63c0118043000e 0xdfc01e82530442 0x1e00a8001003a 0x15040e780110255) (w 0x11fc030827f065a 0xf41298007046e 0x741bf819d0342 0x102003c0150002)) (q (w 0x400e837f102a 0x1c12b82550c8a 0x27402f4007802a 0x69432283c4803b) (w 0x37a00ec69f003a 0x9541bf817102ca 0x7408581a91062 0x1e0008015000e)))))))) (q (q (q (q (q (w 0x5609380350285 0x70a011c1f909e1 0x10ba017c10503f6 0x1fd4208842d002a) (w 0x1d8424985b50e26 0x6dc1ba8293095a 0x15c0f8838d0c0a 0x40c0ae8483087e)) (q (w 0xb7c45182f107e6 0x1ebc0fe80250cea 0x106433c866f0462 0xba425e40158cee) (w 0x19cc20c80d10cda 0x2114072818f0cee 0x5402c80bb04a2 0x433480130ce6))) (q (q (w 0x8200ac0070462 0x95406c825303f6 0x560038231002a 0xe2416b80e50781) (w 0x2fc26184370932 0x8cc012804d08a6 0x26c32481850062 0x8c403487af0a4e)) (q (w 0x228a00ac007002a 0x72c2e881fb0032 0x7ba00cc2310f5e 0x61411981dd018e) (w 0x9340ce81a105e2 0x1c11887af0032 0x6840164019802a 0x5e1188059002e)))) (q (q (q (w 0x6412a80d905e1 0x5429380170462 0x67c3ac4017800e 0x5400b8069034a) (w 0x5600382310f5e 0x1b7436f871504f9 0xdfa00bc6e10dc6 0x138a000c0150002)) (q (w 0x17a40cb81990552 0x18ec34586070d0a 0x914019868f0d0e 0x48447040198022) (w 0x204c0298089019e 0x8609a87370a36 0x123445f824b0315 0x1b7400b87410222))) (q (q (w 0x175c14880210dc2 0x39407087430032 0x4471817501a2 0x5e00a800704c6) (w 0x9cc13d82f506a1 0x11bc14882f91096 0x4420c859d0bae 0x1842a083f308c2)) (q (w 0x68420587ad0662 0xc412b827f031e 0x1c4718015002e 0x1fbc19240178002) (w 0x194c15d88cf0952 0x1c00b8263026a 0x39407080190e86 0x54000817501a2))))) (q (q (q (q (w 0x92c1f1832e805b 0x1f841ed4033831e 0x123401982510472 0x1b7423087410b3a) (w 0x238c01686850dc2 0x38400c8743000e 0x40ba80d101ca 0x53c21c402d802a)) (q (w 0x17642d1832f087e 0x68403085410022 0xc412b827f031e 0x542938017005a) (w 0x5e000800711c6 0x7c4010800b0dc1 0x38400c874301ba 0x5d406880e5002e))) (q (q (w 0x17d2005c0150002 0x226c1fc83db115a 0x2c02c832d0a82 0x7e40f88001000e) (w 0x38407280d103f6 0xa72005c017049a 0x1842a083f906ea 0x2c3cf832d0f5a)) (q (w 0x5c0f881f903f6 0x2e0008015000e 0x563cf88dd0a81 0x6940cf80750a05) (w 0x6003800b0002 0xc411882f104a9 0xefc11f8090800f 0x5e11e84248017)))) (q (q (w 0x6615e80ad0721 0x861e487bb0a75 0xb605580a70a75 0xa6a019c3150091) (w 0x99c2cd4035897e 0x11ac3e4403d84de 0xcfc2b240418ede 0x12609c801a8087)) (q (w 0x12e04287650035 0x13e1af83610b05 0x14e00d859f0ec9 0xd1202bc14b043d) (w 0x6c1c98391075a 0xb7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1048670),(1,13892804747),(3,1139542662825074848),(4,8634067138824843673804),(5,1139534412863766685),(6,1139534415481405600),(7,70375254507567),(8,516155),(9,95663820357678),(10,9335133464175393898608),(11,139099832058001),(12,120960977592459),(13,1835103),(14,1085462078934466606),(15,1139542659268198544),(16,1080966724973543536),(17,12148015261),(18,128655411290286),(19,92918531571846),(20,132505044328583),(21,11342708881),(22,1080966725309087856),(23,1135039609732145308),(24,16980025504),(25,72845492303143909704466573),(26,76473450448211049077776560),(29,113809856487558),(30,9298244509316966645963),(32,1139543212648267987),(33,19109680895795185690677187267669344262),(34,11476852874),(35,139098959618097),(36,8412701704691098320991),(37,1106015),(38,1139543212648267963),(39,287236849568908836341021352023),(41,14630862943),(43,842270998598467723),(44,16980467885),(45,986399379404505183),(48,837768498281513018),(50,8892357587952935330001),(52,16174776489),(53,15100756118),(55,120960977551507),(56,15772278923),(58,16175112368),(59,1085492869623087313),(61,132502762356896),(69,123709018407072),(71,9298240006267967594703),(74,6863017556718577172626),(75,139104395952333),(77,139104395690157),(80,232760536037143348928926007322),(81,103367400792108542938767439),(84,626470506366924345523414999201),(88,9297861642867312123931),(93,101716503920686),(96,16443449524),(97,9298244509314483323048),(108,12550840480),(125,124806650757288),(127,15101173920),(128,99515601338502),(134,9335137989217175961781),(137,8855450578559863881872),(139,16980025520),(148,9335151511563211866289),(151,101716571013289),(155,1085497267870892232),(163,15101001904),(169,837765199746654368),(170,1053944579064430763),(173,1053943479552794762),(176,101167217819795),(192,32340979549718945017839630),(194,1026923531391565992),(205,8707921672960638042284),(207,139104395583661),(216,139104060408025),(236,1139542662825058485),(255,623994626214553090732064317600),(260,1414163272302936090),(281,1139513522210095258),(282,139103993028781),(289,15101034680),(302,12618581872587074895894),(324,13355924648408021327914),(331,1026944424931451080),(336,1794195),(346,70730278001255868624650444),(347,1085496717980852429),(367,9335133493863080427692),(374,981886983818363015),(382,9335137998015148269772),(387,9335079418780842295464),(393,123709756661965),(395,1026944424327389391),(402,120960977633482),(404,1085495068646301872),(408,1053941280395296874),(410,125359158403281),(414,1026919682631098536),(422,1026944424864342170),(424,927840490828922958),(427,1544798451580813394),(446,1026942225639669967),(447,102266259095598),(453,8265123242997524987979),(454,139100771729578),(465,8892357587952868163744),(477,9335079445721628868768),(487,132506721820832),(489,12765628834750780792858),(490,12322888959833724805134),(493,1008905284121591904),(507,810742502202146832),(513,810742502202245148),(517,98967590600818),(521,1906744597028558015456429025345550),(531,15638003880),(536,1843354),(555,1139536064883155144),(559,1080994218401956012),(568,11142315338119512449038),(586,1843347),(599,16980517037),(600,1058466873409741007),(614,15101034672),(618,34760011924706101771681818),(621,1085489020795486384),(627,1026942225639629000),(628,3547451),(630,12617949344),(633,3547409),(637,3547421),(641,1139536061862895788),(643,14765744275),(646,132502896615594),(658,11812593833),(659,227),(666,80273610948710),(667,80273610948722),(669,1080944184179867760),(671,1053922586415644778),(672,1080962878159519856),(674,1544791853705740358),(676,76473450479738993033724076),(678,15101264080),(680,3481935),(681,3514703),(684,139104597401773),(688,2974039),(692,3416411),(701,1139543212647989422),(705,35063091988392191936053318),(715,132503768924305),(717,76171219020332837100937416),(721,3481969),(726,13893189766),(729,123709018079325),(737,1715935237286715480),(744,12617949360),(773,981883686357368922),(802,12148146336),(804,9334899280843396972712),(806,14631419999),(816,1135006073687965820),(847,16174620832),(885,76171181577331859809353784),(901,9298212957725321977899),(903,9298244509318241714379),(917,1693417239149863000),(920,9335151511563212128460),(929,1835097),(946,1843350),(949,1085491219751624864),(950,80273610948694),(954,1085491219751575712),(958,1134987379708313724),(961,15369617503),(962,9335079445721628926112),(963,927821796849270879),(964,139102986281120),(966,123709823721632),(970,16980418780),(971,3449175),(973,9335043409777314562228),(974,13577744960948678787176),(975,139099966382240),(983,16980418748),(990,132503769120943),(991,14698152083),(1000,139104395567264),(1003,8892344067255361183910),(1006,8634085096041432768608),(1008,1433769),(1009,16107962497),(1011,132505715417264),(1019,37783175123059703584325706),(1027,2810221966267267623222123037917913611664670876),(1029,1139544861244612796),(1031,14698152075),(1033,14698537099),(1042,3416427),(1043,8634067138824709456076),(1048,132503701921952),(1053,97318457368710),(1059,8302025741649311260872),(1063,76473450479738995181469900),(1069,8707921672962785788108),(1076,15101296856),(1077,76472970819354333613261007),(1089,14564253830),(1093,76473450488742895968469198),(1099,8412526043962652614802),(1101,8412526042313250930856),(1105,139104060145844),(1107,9298172442926029996188),(1124,1139544862318485692),(1126,13355929156955920621615),(1128,16913268865),(1134,11745435808),(1135,1080981022584717456),(1137,139100570378413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x16f417985a30f39 0xdb43fb872b0546 0x17e20c84410992 0x4240b880c11015) (w 0x117a031c3b10362 0xec40d880630962 0x122033c01b0626 0xec4033879501ca)) (q (w 0xb6419240498036 0x2b43c3406784d6 0x1e1a036c06f00b6 0x117c037c2c10a0e) (w 0x1b40d8806300ce 0x12c00d83b10092 0x237c037800880c7 0xfac1f682d501c6))) (q (q (w 0xec4024806d00c6 0x17a024c04b0036 0x14fc29a8537091e 0x12c283877d0a76) (w 0x642938049011e 0x170a00cc01b10d2 0x12d420c83f3009e 0x14d429b848f0882)) (q (w 0x1df429d876d0a7e 0xaf402d404f8992 0x12c150804f015a 0xe542938049011e) (w 0x99442340198032 0x2b421840498036 0x12c15087870036 0xec21840198032)))) (q (q (q (w 0x64029804b0036 0x1c3a00cc0190c9a 0xbd201dc59b080e 0xa7c387404f9106) (w 0xee17982bb0076 0xc6c025804f0a99 0x11d2027c0190036 0x22029c4070812)) (q (w 0x25c17e8827069e 0x193400d80190762 0x2202dc04f0f06 0x1b402d806f007a) (w 0x13c00c804b0c9a 0xf41358048807b 0x13c326804b00da 0x1efc4078786807b))) (q (q (w 0x12c01e83e50093 0xf6027801b0c9a 0xf41f880e50035 0xfa4024403d8036) (w 0x21a400d864d0096 0x1e0c01e8077075a 0x13c00d80190c9a 0x165427482088033)) (q (w 0x135c26887048037 0x12605886d6807b 0x12e16d82e1026d 0x1bf2027c4d70d61) (w 0x135c369405b89ae 0x18e26c86a880bf 0x1b7a033c4d907b5 0x7f41bf814109b2))))) (q (q (q (q (w 0x135c37b406d8032 0x1ce00c836480df 0xda203cc0190709 0x64175407f8032) (w 0x4e00c80128113 0xdfa046c0190825 0x64050408f8032 0x3e00c800e8123)) (q (w 0x7204ec0190dd5 0x64000401d8032 0x662b480788003 0x24203cc54500e5) (w 0x50404640918132 0xf4000408d8556 0x28626b8000813f 0xfa052c4d10001))) (q (q (w 0x22019c2f30066 0xd5c039403f8762 0x29e3ba83ba80e7 0x9ec2c184a500e5) (w 0xbe404440ab87e6 0x10dc16a885a8113 0x15640948254815b 0x3a401140b1847a)) (q (w 0x2de11884cc816b 0x2f613882970569 0xec42ae801900bd 0xb94361803d00fe) (w 0xdb41be86b105ce 0xfc403e8093072a 0x3943b2843107de 0xf200cc2f90dda)))) (q (q (q (w 0xf2062c3ef077e 0x60437e40c98762 0x54c29380990872 0x8c425f818f0d1e) (w 0x7ec12982570442 0x2c433b80310a82 0xfc401880c107de 0xf401880150da6)) (q (w 0xfbc06280c90c62 0x394370801905f2 0x48401040158dc2 0x4bc0b485408033) (w 0x8600c81d7030e 0x860108213019d 0x840f7820f0319 0x640c640218032))) (q (q (w 0x31626580008163 0x43f180b70079 0x1bb40df81c5112e 0x2740ec82de816f) (w 0x514010861706ea 0x7c436180b1029a 0x6406280b703de 0x14ec01680568033)) (q (w 0x8600c8083010a 0x6401081e90319 0x840a580448043 0xe7c31740198032) (w 0x12bc3f140218e02 0xfba016c00111a2 0xcd426d40458112 0x2263ee86dc80af)))))) (q (q (q (q (q (w 0xf6c05d84d9001d 0x1a1204ec1fb03f2 0x226a058c06d09b2 0x135c2a040b78a4a) (w 0xac01880170177 0x5e3f1803d01d6 0xc5c064c86b07dd 0x21429d40cb8f0a)) (q (w 0x1cc403880cd092a 0x3fc06080cb06aa 0x135c08280e50f0a 0x13c083803d0fc6) (w 0x8c00540718002 0x3943c4400b81d2 0x32e07280308183 0x33601e87e30a82))) (q (q (w 0xbd404c827309a9 0xee41d8831700be 0xdd406680c1072a 0x1b0c38186310c2e) (w 0x2c26b86ed0d1e 0x402787e3007a 0x1344330400b80e2 0x1c607288d0809f)) (q (w 0x6a44538023009d 0xbcc01d84db09ce 0x14c038876b07de 0x2c00088d10636) (w 0xee46880008047 0x8c017869f01d2 0x27412940238016 0xbe11f80dd0fa2)))) (q (q (q (w 0x1a7c3e8803100cd 0x1c626c800080cf 0x1408f80850129 0x204c0134005820a) (w 0x26406786c90106 0x165427482090126 0x142d682a30866 0x1a1403482210112)) (q (w 0x1636f800b0dc6 0x972001c003019d 0xa8c15e84330ac2 0x1f406380330e86) (w 0x20ec0b081010006 0x21408682ec8007 0xa013c2390052 0x9c36f86e30112))) (q (q (w 0x141ed81170366 0x2740aa80710c52 0x15ec0588067005e 0x12bc00580230002) (w 0x1e12001c00b0046 0x1618d80530192 0x2c011800301ca 0x1f4401883508007)) (q (w 0xc00580e50d3e 0x8c05286b48047 0x18c00740238006 0x4c00180230d52) (w 0x18c0004003818a 0xc0d28146801f 0x1f42011c00f0016 0x29444d86b501ca))))) (q (q (q (q (w 0x3c01181f903f6 0x2c00181a500ea 0x226c0f287d6801f 0x69403a81f903f6) (w 0x8c25788d08047 0x7e40fd80011136 0xc1a011c1a500ea 0x1d401d802791c6)) (q (w 0xa63f081a50046 0x69403a8105016d 0x1f9c14a8806805f 0xca403a842704ce) (w 0xbc01380c30636 0xc6c074847902e2 0x8c3de82570052 0xc0d28075001e))) (q (q (w 0x1f8c00040038016 0xc05080188017 0x8d40728006801f 0x5c00f81fb0176) (w 0x8c41218001007a 0x2c0018001007a 0xe241e04007801e 0x114c21b80bf06b2)) (q (w 0x56c02682b71192 0xcf401c81f90f7a 0x149c0c2838d0436 0x8c425780690f5e) (w 0x1c00180630076 0x8ac027400f8002 0x3e072800e8033 0x7e027801909d9)))) (q (q (q (w 0xc4033800506a1 0x3c34f8831003e 0xe00380030002 0x209a002c3530011) (w 0xedc04b40078666 0x8e03a8056801f 0x12a00cc2310031 0x44046402784ca)) (q (w 0xa612f80428023 0x1ca013c26d004d 0xfcc1d8827b000e 0x1a3434286810d16) (w 0x29a003c2e30d22 0xce3ca802f81ca 0xcc35c80ab0db9 0x209c0048333069e))) (q (q (w 0xc000800f05c6 0x1b6c05480668013 0x400483b1097e 0x102c072869e8067) (w 0x12bc11c80330dc6 0x1b8c065840a8067 0xabc04080288073 0x10cc03f83d5059e)) (q (w 0x1e5c2a9860f119a 0x14442898517104a 0x2c42f8805102fe 0x1ef40c781b3011e) (w 0x7e42e8828b00e6 0x2241ed845704f6 0x1b6432586b90dba 0x1a401c80090762))))))) (q (q (q (q (q (q (w 0x12bc26580330f5e 0xc000800f000e 0x209c1a7802e800f 0x1ba436f83b1007e) (w 0xc171800f000e 0x127c2508078800f 0x9ec36f80890156 0x136437186b90dba)) (q (w 0xa603483da8013 0x10400183330011 0xa22004c00111a2 0x1f8403680990036) (w 0x8fc1ed86850c52 0xc11082390462 0x1d0c051401b8dbe 0x10b42c886b90f2e))) (q (q (w 0xe2c00d84c7087e 0x1b8c42780890dbe 0x1b242938097095e 0xec000800305c6) (w 0x116c002401b8dba 0x131c26284531116 0x209a002c00305c6 0xc171800f0012)) (q (w 0x1f842bd40098fc6 0x8c411e83db0012 0x1f8c26c80050472 0x6a002c03b0002) (w 0x1400087e309b2 0x6940cf8502800b 0x8c404d40098076 0x12343a18006801f)))) (q (q (q (w 0x2334364843f0986 0x14441f988250512 0x2c436f817f0dc6 0x8e436e81fd0af6) (w 0x6cc2f88051031e 0x4c001803b022e 0x132c26c86db0012 0x213a003c00b0002)) (q (w 0x9c29384370712 0x6fc012823308a6 0xc17180070d0a 0x1b6c004803b000a) (w 0x1e005800109b2 0xec118800f0051 0x1c005800109b2 0x1c01683da801f))) (q (q (w 0x242003c00109b2 0x18a401a86c90716 0x1a40d78221047e 0x1a1405886df000e) (w 0x1b6c004800f0af6 0x2c000803b09b2 0xc1718005072a 0x1407281fe800b)) (q (w 0x13a003c001007a 0x94c12a81f90352 0x1940034009807a 0xebc1d686f304e2) (w 0x41d8803d09a2 0x8c2a64007800a 0x214035400b834a 0x10f416083890efa))))) (q (q (q (q (w 0x6a400f81530f7e 0x3941f8869f0046 0x134437980770016 0xf40038527075a) (w 0x1e00280010762 0x2f2005c0e50009 0x3fc434800305c6 0x1c3c684d10de6)) (q (w 0x3e002800101ca 0x5d432284730335 0xf3c293801d0cc2 0x1a7c3c68427001e) (w 0xf400380e507de 0x3e002800109a2 0x1bcc00780af0699 0x1c002800109a2))) (q (q (w 0x5626b8014801f 0x209a00dc4d70bf5 0xe8c18e834f05fa 0x1e6a011c00d0f2a) (w 0x1e34011801711be 0xb8c00683ed0062 0x1400780010006 0x1e00280e5000e)) (q (w 0x17fa006c4d10dad 0xdc059400f89a2 0x6411f8431092a 0x174322816f009e) (w 0xac19381b30b2e 0x2c0038005002e 0x3c01883f68033 0x64001801d00a2)))) (q (q (q (w 0x4a011c00b0d3e 0x2402881650a1a 0x1a7c01187d1001e 0x64265800b0006) (w 0x23743cf80ba801f 0xf402880310026 0x132c00c800f0036 0x3e000800b0006)) (q (w 0x1c0438582ab0121 0x1a4a009c4d10c6a 0x1a7c03d401989a2 0x134402440238016) (w 0x640108012804b 0x11cc17180ac8027 0x4c00288a70116 0x63c00c80250302))) (q (q (w 0x884007804f0c8a 0x3434f801f0012 0x8c00e8001000e 0x2629380030016) (w 0x14b41ca85510089 0x3604c82090122 0x14442b485b307a5 0x4e008847105f2)) (q (w 0x341108255031e 0x26419882ab0282 0x3ec0ba80610a92 0x661188648801b) (w 0xc43058403001a 0x3c00380050012 0x2c011801d0d3e 0x11c02740098006)))))) (q (q (q (q (w 0x3c00180010026 0x2405a860b003a 0x2c34f8007000a 0x13c000400d8046) (w 0x740ba85490027 0x1400480b501f6 0x76005869f0046 0xcc400680930861)) (q (w 0x2405a8061003a 0x8c005869f000a 0x3400c8012801b 0x1a7c0118009016a) (w 0x2004c00b000a 0x27a006c0090176 0x8b412a816d1146 0x4e00580d90012))) (q (q (w 0x7ec1298231013d 0x2c06c8013001a 0x135c318400d8012 0x4cc3c480ba8027) (w 0x8fc1df825504a6 0x401e8031000a 0x1a3a00cc00b0012 0x21c03f401d89ae)) (q (w 0x13ec3cb80b900aa 0x15542a7839509e6 0xf543c6837501a6 0x1b0c089861704f6) (w 0x8840c7806f0142 0xb8c0fd825304ae 0x5400d800f0016 0xc00283d7002e)))) (q (q (w 0x17c00c80130132 0x34000801d000e 0x16402d40138012 0x954047818f0022) (w 0x4c05d823d0f3e 0xf400a8031003a 0x24006800100be 0xf5c003800b001e)) (w 0x3000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h96 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1305694 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1455,(R u34 (R u18 Z2560 18) 34),(R Z3918 u76 76)⟩,⟨Z521,Z1766,Z2921,(R Z4054 u107 107)⟩,⟨(R u82 Z903 82),Z2020,Z3491,Z4161⟩,⟨(R Z1155 u55 55),(R Z2297 u61 61),Z3774,(R Z1155 u55 55)⟩⟩,⟨⟨(R Z139 u71 71),Z1500,(R u60 Z2665 60),Z3945⟩,⟨(R u79 Z648 79),Z1850,(R u60 Z3083 60),(R Z4097 u121 121)⟩,⟨(R u91 Z960 91),Z2054,Z3560,(R u91 Z960 91)⟩,⟨(R u96 Z1213 96),Z2342,Z3828,(R u96 Z1213 96)⟩⟩,⟨⟨Z249,Z1551,Z2755,Z3994⟩,⟨Z713,Z1898,(R (R Z3224 u125 125) u128 128),(R Z4119 u107 107)⟩,⟨Z1038,Z2089,Z3641,Z1038⟩,⟨(R u91 Z1264 91),Z2377,Z3866,(R u91 Z1264 91)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),Z2804,Z4016⟩,⟨(R u96 (R u79 Z811 79) 96),(R u98 Z1948 98),Z3325,Z4137⟩,⟨(R u18 Z1094 18),Z2175,Z3721,(R u18 Z1094 18)⟩,⟨(R u123 (R u91 Z1371 91) 123),Z2460,Z3896,(R u123 (R u91 Z1371 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),(R u98 (R u82 Z2586 82) 98),(R Z3928 u76 76)⟩,⟨Z568,(R (R (R Z1798 u97 97) u107 107) u115 115),(R (R Z2935 u59 59) u61 61),Z4058⟩,⟨(R u82 Z910 82),Z2027,Z3498,(R u82 Z910 82)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2311,Z3789,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z173,Z1520,Z2700,Z3952⟩,⟨(R u79 Z657 79),Z1856,(R u60 (R Z3093 u59 59) 60),Z4105⟩,⟨(R u18 Z973 18),Z2059,Z3591,(R u18 Z973 18)⟩,⟨(R u96 Z1223 96),Z2348,Z3832,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u96 Z1644 96),Z2762,Z3998⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1910 34),(R u63 Z3235 63),Z4124⟩,⟨Z1058,Z2117,Z3670,Z1058⟩,⟨Z1288,Z2381,Z3875,Z1288⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1737 98),(R Z2880 u55 55),(R Z4023 u107 107)⟩,⟨(R u96 Z819 96),(R Z1979 u55 55),Z3333,Z4144⟩,⟨(R u82 Z1113 82),(R Z2195 u59 59),Z3735,(R u82 Z1113 82)⟩,⟨(R u91 Z1381 91),Z2479,Z3902,(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨Z88,Z1479,(R (R Z2616 u55 55) u59 59),(R Z3933 u76 76)⟩,⟨Z590,(R u98 Z1826 98),(R u60 Z2968 60),(R Z4062 u121 121)⟩,⟨Z917,Z2031,Z3538,Z917⟩,⟨Z1185,(R (R Z2326 u111 111) u125 125),Z3805,Z1185⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1530 96),(R (R Z2724 u55 55) u61 61),Z3957⟩,⟨Z664,Z1872,Z3194,Z4110⟩,⟨(R u82 Z1000 82),Z2063,Z3596,(R u82 Z1000 82)⟩,⟨Z1227,Z2358,Z3840,Z1227⟩⟩,⟨⟨Z310,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2778,(R Z4005 u115 115)⟩,⟨Z777,(R u34 Z1922 34),(R u63 (R u60 Z3265 60) 63),Z4128⟩,⟨Z1069,(R u98 Z2148 98),Z3684,Z1069⟩,⟨(R u82 Z1316 82),(R u63 Z2394 63),Z3880,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,Z4027⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),Z3341,Z4151⟩,⟨(R u82 Z1120 82),(R u60 Z2229 60),Z3756,(R u82 Z1120 82)⟩,⟨Z1394,(R (R Z2486 u111 111) u128 128),Z3909,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1495 u95 95) u125 125),(R u60 Z2652 60),(R (R Z3937 u76 76) u121 121)⟩,⟨Z628,(R u98 Z1836 98),Z3010,Z4085⟩,⟨(R Z941 u27 27),Z2043,Z3543,(R Z941 u27 27)⟩,⟨Z1201,Z2333,Z3817,Z1201⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1539 96),(R (R Z2748 u119 119) u125 125),Z3982⟩,⟨Z694,Z1886,(R Z3200 u61 61),(R Z4115 u107 107)⟩,⟨(R u82 Z1012 82),Z2074,Z3632,(R u82 Z1012 82)⟩,⟨Z1242,Z2367,Z3860,Z1242⟩⟩,⟨⟨Z399,(R (R u96 Z1658 96) u128 128),Z2788,Z4010⟩,⟨Z795,(R u98 Z1937 98),(R u63 (R u60 Z3270 60) 63),Z4133⟩,⟨Z1074,(R u98 Z2160 98),Z3706,Z1074⟩,⟨(R u82 Z1329 82),Z2456,Z3884,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z1754,(R (R Z2909 u119 119) u128 128),(R Z4031 u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3451,(R (R Z4155 u115 115) u121 121)⟩,⟨Z1146,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3761,Z1146⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3913,(R u96 (R u91 Z1421 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1458,(R u34 (R u18 Z2561 18) 34),(R Z3921 u76 76)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1768,Z2922,Z4055⟩,⟨(R u82 Z906 82),Z2021,Z3493,(R Z4162 u121 121)⟩,⟨Z1156,(R Z2299 u61 61),Z3784,Z1156⟩⟩,⟨⟨Z146,Z1508,Z2692,Z3949⟩,⟨Z651,Z1852,(R u60 Z3086 60),Z4101⟩,⟨(R Z966 u115 115),Z2055,Z3561,(R Z966 u115 115)⟩,⟨(R u96 Z1216 96),Z2343,Z3829,(R u96 Z1216 96)⟩⟩,⟨⟨Z261,(R u63 Z1568 63),Z2756,(R Z3995 u107 107)⟩,⟨Z718,(R Z1900 u97 97),(R (R Z3225 u125 125) u128 128),(R Z4120 u107 107)⟩,⟨Z1044,Z2097,Z3644,Z1044⟩,⟨Z1267,Z2378,Z3868,Z1267⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2805,Z4018⟩,⟨(R u79 Z812 79),Z1958,Z3327,(R Z4138 u121 121)⟩,⟨(R u82 Z1103 82),Z2181,Z3722,(R u82 Z1103 82)⟩,⟨(R u91 Z1375 91),Z2461,Z3898,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1472 u61 61),(R u98 (R u82 Z2587 82) 98),(R (R Z3929 u76 76) u107 107)⟩,⟨Z573,Z1799,(R (R Z2938 u59 59) u61 61),(R Z4059 u115 115)⟩,⟨(R u82 Z912 82),Z2028,Z3500,(R u82 Z912 82)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2320,Z3791,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u96 Z1527 96),Z2706,Z3954⟩,⟨(R u79 Z658 79),Z1866,(R u60 (R Z3094 u59 59) 60),Z4107⟩,⟨(R u18 Z981 18),Z2060,Z3593,(R u18 Z981 18)⟩,⟨Z1224,Z2349,Z3833,Z1224⟩⟩,⟨⟨Z303,(R u96 Z1646 96),Z2767,Z3999⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u34 Z1911 34),(R u63 Z3236 63),Z4125⟩,⟨Z1063,(R u34 Z2122 34),Z3680,Z1063⟩,⟨(R u18 Z1290 18),(R u63 Z2385 63),Z3876,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1739 98),(R Z2881 u55 55),Z4024⟩,⟨(R u96 Z823 96),(R Z1982 u55 55),Z3335,Z4145⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),Z3737,(R u82 Z1114 82)⟩,⟨(R u123 (R u91 Z1383 91) 123),(R (R Z2482 u111 111) u128 128),Z3906,(R u123 (R u91 Z1383 91) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1481,(R (R Z2619 u55 55) u59 59),(R (R Z3934 u76 76) u115 115)⟩,⟨Z618,(R u98 Z1827 98),(R u60 Z2969 60),Z4064⟩,⟨Z924,Z2039,Z3539,Z924⟩,⟨Z1188,(R (R Z2328 u111 111) u125 125),Z3806,Z1188⟩⟩,⟨⟨(R u1 Z212 1),Z1533,(R (R Z2726 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨Z669,Z1877,Z3197,(R Z4111 u121 121)⟩,⟨(R u82 Z1007 82),Z2064,Z3606,(R u82 Z1007 82)⟩,⟨(R u96 Z1228 96),Z2359,Z3854,(R u96 Z1228 96)⟩⟩,⟨⟨Z356,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2781,(R Z4006 u115 115)⟩,⟨Z788,(R u34 Z1924 34),(R u63 Z3266 63),Z4129⟩,⟨Z1070,(R u98 Z2151 98),Z3686,Z1070⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),Z3881,(R u82 Z1319 82)⟩⟩,⟨⟨Z460,Z1746,Z2901,(R Z4028 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3399,Z4152⟩,⟨Z1126,Z2230,Z3758,Z1126⟩,⟨(R u60 Z1410 60),Z2499,Z3910,(R u60 Z1410 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1496 u95 95) u125 125),(R u60 Z2655 60),(R Z3939 u76 76)⟩,⟨(R u79 Z645 79),(R u98 Z1837 98),(R (R Z3013 u121 121) u124 124),Z4088⟩,⟨(R u91 Z948 91),Z2045,Z3546,(R u91 Z948 91)⟩,⟨(R Z1203 u32 32),Z2337,Z3823,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1540 96),(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨Z695,Z1892,(R Z3201 u61 61),(R Z4116 u107 107)⟩,⟨Z1021,Z2076,Z3633,Z1021⟩,⟨Z1254,Z2369,Z3861,Z1254⟩⟩,⟨⟨(R Z400 u71 71),(R u34 (R u1 Z1663 1) 34),Z2793,(R Z4011 u121 121)⟩,⟨(R u79 Z805 79),(R u98 Z1942 98),(R u63 Z3272 63),Z4134⟩,⟨Z1075,(R u98 Z2161 98),Z3716,Z1075⟩,⟨(R u82 Z1332 82),Z2457,Z3885,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1763,(R (R Z2910 u119 119) u128 128),Z4033⟩,⟨(R u82 (R u65 Z866 65) 82),Z2014,Z3458,(R Z4157 u115 115)⟩,⟨(R Z1151 u55 55),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3762,(R Z1151 u55 55)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z2541,Z3914,(R u96 (R u91 Z1425 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1469 u61 61),(R u98 (R u82 Z2577 82) 98),(R Z3922 u76 76)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1779,(R (R Z2933 u59 59) u61 61),Z4056⟩,⟨(R u82 Z907 82),Z2025,Z3495,Z4164⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2300 u61 61),Z3786,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z158,Z1510,(R (R Z2695 u115 115) u124 124),(R Z3950 u107 107)⟩,⟨Z654,Z1854,(R u60 Z3088 60),(R Z4103 u107 107)⟩,⟨Z970,Z2056,Z3582,Z970⟩,⟨(R u96 Z1217 96),Z2344,Z3830,(R u96 Z1217 96)⟩⟩,⟨⟨Z262,(R (R (R Z1574 u15 15) u27 27) u32 32),Z2757,(R Z3996 u107 107)⟩,⟨Z721,(R Z1901 u97 97),(R (R Z3226 u125 125) u128 128),(R (R Z4121 u107 107) u121 121)⟩,⟨Z1051,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3654,Z1051⟩,⟨(R u91 Z1273 91),Z2379,Z3873,(R u91 Z1273 91)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),Z2859,Z4020⟩,⟨(R u96 (R u79 Z813 79) 96),Z1962,Z3328,Z4140⟩,⟨(R u82 Z1107 82),(R Z2191 u59 59),Z3724,(R u82 Z1107 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),Z2474,Z3899,(R u123 (R u91 Z1376 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1473 u61 61),Z2597,(R Z3930 u76 76)⟩,⟨Z579,(R u34 Z1802 34),Z2965,Z4060⟩,⟨(R u82 Z914 82),Z2029,Z3503,(R u82 Z914 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3801,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u96 Z1528 96),(R (R Z2721 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨(R u79 Z659 79),Z1867,(R u60 (R Z3096 u59 59) 60),(R Z4108 u115 115)⟩,⟨(R u82 Z997 82),Z2061,Z3594,(R u82 Z997 82)⟩,⟨(R u96 Z1225 96),Z2356,Z3835,(R u96 Z1225 96)⟩⟩,⟨⟨Z304,(R u96 Z1649 96),Z2768,Z4000⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u34 Z1916 34),(R u63 Z3246 63),Z4126⟩,⟨Z1064,(R u34 Z2134 34),Z3682,Z1064⟩,⟨(R u18 Z1297 18),(R u63 Z2388 63),Z3878,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1740 98),(R Z2883 u55 55),Z4025⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1983 u55 55),Z3337,Z4146⟩,⟨(R u82 Z1115 82),Z2223,Z3738,(R u82 Z1115 82)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z2484 u111 111) u128 128),(R Z3907 u107 107),(R u123 (R u91 Z1387 91) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1490,(R (R Z2620 u55 55) u59 59),(R Z3935 u76 76)⟩,⟨Z624,(R u98 Z1828 98),(R u60 Z2977 60),(R Z4081 u107 107)⟩,⟨Z936,Z2040,Z3540,Z936⟩,⟨Z1192,Z2329,Z3809,Z1192⟩⟩,⟨⟨(R u1 Z213 1),Z1535,Z2736,Z3960⟩,⟨Z692,Z1880,(R Z3198 u61 61),Z4113⟩,⟨(R u82 Z1008 82),Z2065,Z3613,(R u82 Z1008 82)⟩,⟨Z1231,Z2361,Z3858,Z1231⟩⟩,⟨⟨Z378,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2782,Z4008⟩,⟨Z790,(R u98 Z1932 98),(R u63 Z3267 63),(R Z4130 u121 121)⟩,⟨Z1071,(R u98 Z2154 98),Z3688,Z1071⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),Z3882,(R u82 Z1323 82)⟩⟩,⟨⟨Z471,Z1751,(R (R Z2906 u119 119) u128 128),Z4029⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3432,(R Z4153 u115 115)⟩,⟨Z1129,(R u60 Z2233 60),Z3759,Z1129⟩,⟨(R u60 Z1414 60),Z2511,Z3911,(R u60 Z1414 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1497 u95 95) u125 125),(R u60 Z2656 60),Z3942⟩,⟨(R u79 Z646 79),(R u98 Z1838 98),(R (R Z3015 u121 121) u124 124),(R Z4091 u115 115)⟩,⟨Z949,Z2051,Z3553,Z949⟩,⟨(R u96 Z1210 96),Z2338,Z3826,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1541 96),(R (R Z2752 u119 119) u125 125),Z3986⟩,⟨Z697,Z1893,Z3221,(R Z4117 u107 107)⟩,⟨Z1023,Z2077,Z3637,Z1023⟩,⟨(R Z1256 u27 27),Z2370,Z3862,(R Z1256 u27 27)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R u1 Z1666 1) 34),Z2794,(R Z4012 u121 121)⟩,⟨(R u96 (R u79 Z806 79) 96),(R u98 Z1943 98),Z3317,(R Z4135 u115 115)⟩,⟨Z1076,Z2166,Z3718,Z1076⟩,⟨(R u91 Z1369 91),Z2458,Z3886,(R u91 Z1369 91)⟩⟩,⟨⟨Z512,Z1764,(R Z2911 u128 128),Z4051⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,Z3488,Z4158⟩,⟨(R Z1152 u55 55),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3763,(R Z1152 u55 55)⟩,⟨Z1447,(R u34 (R u18 Z2551 18) 34),(R Z3915 u121 121),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1470 u61 61),(R u98 (R u82 Z2583 82) 98),(R Z3924 u76 76)⟩,⟨Z567,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨(R u82 Z909 82),Z2026,Z3496,(R Z4166 u121 121)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2302 u61 61),Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z159,Z1519,(R (R Z2697 u115 115) u124 124),Z3951⟩,⟨(R u79 Z656 79),Z1855,(R u60 (R Z3092 u59 59) 60),Z4104⟩,⟨(R u18 Z971 18),Z2057,Z3589,(R u18 Z971 18)⟩,⟨(R u96 Z1222 96),Z2345,Z3831,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1643 96),Z2761,Z3997⟩,⟨(R u79 Z751 79),(R Z1903 u97 97),(R (R Z3227 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨Z1053,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3658,Z1053⟩,⟨(R Z1286 u121 121),Z2380,Z3874,(R Z1286 u121 121)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1736 98),Z2871,Z4022⟩,⟨(R u96 Z817 96),Z1965,Z3331,(R Z4142 u115 115)⟩,⟨(R u82 Z1109 82),(R Z2193 u59 59),Z3733,(R u82 Z1109 82)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z2476,Z3900,(R u123 (R u91 Z1377 91) 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1478,(R (R Z2615 u55 55) u59 59),(R Z3931 u76 76)⟩,⟨Z588,Z1824,(R u60 Z2966 60),Z4061⟩,⟨(R u82 (R Z916 u66 66) 82),Z2030,Z3517,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3803,Z1182⟩⟩,⟨⟨Z194,(R u96 Z1529 96),(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨(R u79 Z660 79),Z1868,Z3177,Z4109⟩,⟨(R u82 Z998 82),Z2062,Z3595,(R u82 Z998 82)⟩,⟨(R u96 Z1226 96),Z2357,Z3837,(R u96 Z1226 96)⟩⟩,⟨⟨Z307,(R u96 (R Z1653 u95 95) 96),Z2776,Z4002⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1917 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4127 u115 115)⟩,⟨Z1065,(R u98 Z2145 98),Z3683,Z1065⟩,⟨(R u18 Z1303 18),(R u63 Z2390 63),Z3879,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1742 98),(R Z2884 u55 55),Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3339,(R Z4148 u121 121)⟩,⟨(R u82 Z1119 82),(R u60 Z2226 60),Z3739,(R u82 Z1119 82)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z2485 u111 111) u128 128),Z3908,(R (R u91 Z1388 91) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1494 u95 95),Z2647,(R Z3936 u76 76)⟩,⟨Z625,(R u98 Z1829 98),(R u60 Z2978 60),Z4083⟩,⟨(R Z938 u27 27),Z2042,Z3542,(R Z938 u27 27)⟩,⟨Z1198,Z2332,Z3813,Z1198⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1538 96),(R (R Z2747 u119 119) u125 125),Z3981⟩,⟨Z693,Z1881,(R Z3199 u61 61),(R Z4114 u107 107)⟩,⟨(R u82 Z1009 82),Z2067,Z3620,(R u82 Z1009 82)⟩,⟨Z1235,Z2363,Z3859,Z1235⟩⟩,⟨⟨Z379,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2787,Z4009⟩,⟨Z792,(R u98 Z1936 98),(R u63 (R u60 Z3269 60) 63),Z4132⟩,⟨Z1072,(R u98 Z2157 98),Z3703,Z1072⟩,⟨(R u82 Z1325 82),Z2435,Z3883,(R u82 Z1325 82)⟩⟩,⟨⟨Z472,Z1752,(R (R Z2907 u119 119) u128 128),Z4030⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3439,(R Z4154 u115 115)⟩,⟨Z1140,(R u60 Z2242 60),Z3760,Z1140⟩,⟨(R (R Z1415 u27 27) u32 32),Z2513,(R Z3912 u115 115),(R (R Z1415 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1499 u95 95) u125 125),(R u60 Z2664 60),Z3943⟩,⟨(R u79 Z647 79),(R u98 Z1839 98),(R u60 Z3082 60),Z4095⟩,⟨(R u91 Z951 91),Z2052,Z3559,(R u91 Z951 91)⟩,⟨Z1212,Z2339,Z3827,Z1212⟩⟩,⟨⟨(R Z244 u71 71),(R u96 Z1542 96),Z2753,Z3993⟩,⟨Z701,Z1894,Z3223,(R (R Z4118 u107 107) u115 115)⟩,⟨Z1025,Z2080,Z3639,Z1025⟩,⟨(R u91 Z1262 91),Z2371,Z3863,(R u91 Z1262 91)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2802,Z4015⟩,⟨(R u79 Z807 79),(R u98 Z1944 98),Z3318,Z4136⟩,⟨(R u18 Z1089 18),Z2171,Z3719,(R u18 Z1089 18)⟩,⟨(R u91 Z1370 91),Z2459,(R Z3895 u76 76),(R u91 Z1370 91)⟩⟩,⟨⟨Z516,Z1765,Z2920,Z4053⟩,⟨(R u82 Z901 82),Z2019,Z3489,(R Z4159 u121 121)⟩,⟨(R Z1153 u55 55),Z2276,Z3764,(R Z1153 u55 55)⟩,⟨Z1453,(R u34 (R u18 Z2557 18) 34),Z3917,Z1453⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
