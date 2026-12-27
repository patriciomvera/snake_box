import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2534327 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 1414163272303001642) (lf 16242229475) (lf 113262180548666)) (node (lf 6107144219) (lf 15638077641) (lf 68727597867093) (lf 6107144219)) (node (lf 15637749897) (lf 123709085573321) (lf 3440927) (lf 15637749897)) (node (lf 63225878470707) (lf 136904298930391) (lf 3514795) (lf 63225878470707))) (node (node (lf 94568470151309) (lf 68723570860077) (lf 136904835915945) (lf 1753174)) (node (lf 8117288054694580748428) (lf 129207314800843) (lf 1693419987324829752) (lf 8117288054694580748428)) (node (lf 1417261) (lf 133605092925651) (lf 3457327) (lf 1417261)) (node (lf 4094107701) (lf 120960977551514) (lf 3506547) (lf 4094107701))) (node (node (lf 114910844559501) (lf 21475295280) (lf 129207784521898) (lf 138553901154406)) (node (lf 12081004712) (lf 15906480331) (lf 16980549821) (lf 12081004712)) (node (lf 15906349229) (lf 14295916693) (lf 3408193) (lf 15906349229)) (node (lf 1396146674501828630) (lf 123709890978005) (lf 3473791) (lf 1396146674501828630))) (node (node (lf 1237015) (lf 15503794375) (lf 1666395641519816754) (lf 1237015)) (node (lf 1384489) (lf 114363102478534) (lf 3350935) (lf 1384489)) (node (lf 96218677297294) (lf 1777753) (lf 3490127) (lf 96218677297294)) (node (lf 66524279136297) (lf 778331) (lf 119857237147676) (lf 66524279136297)))) (node (node (node (lf 1368207) (lf 103916399648939) (lf 1612345848116297766) (lf 128655343566906)) (node (lf 6107127819) (lf 8560262142083443769480) (lf 136905641320661) (lf 6107127819)) (node (lf 58827831894059) (lf 1008921229322158224) (lf 3178789) (lf 58827831894059)) (node (lf 11289920815357093109778) (lf 51133398278171) (lf 3457383) (lf 11289920815357093109778))) (node (node (lf 1140973579) (lf 8389107757) (lf 136355079848104) (lf 126458467762266)) (node (lf 1812127759) (lf 1679437) (lf 16711884985) (lf 1812127759)) (node (lf 4094042157) (lf 133055269994707) (lf 3277107) (lf 4094042157)) (node (lf 7852236853) (lf 53332555817037) (lf 3424633) (lf 7852236853))) (node (node (lf 7674638247921714299016) (lf 1745101) (lf 1639370194860736556) (lf 2031736)) (node (lf 56628540203047) (lf 14027432077) (lf 2072825) (lf 56628540203047)) (node (lf 25841409253391) (lf 1761367) (lf 3547567) (lf 25841409253391)) (node (lf 100617327796375) (lf 139103053766869) (lf 100065222246416) (lf 100617327796375))) (node (node (lf 712727) (lf 15503909063) (lf 134706483716275) (lf 712727)) (node (lf 3825606697) (lf 113813011087502) (lf 3547567) (lf 3825606697)) (node (lf 3288719377) (lf 66526963769431) (lf 3342675) (lf 3288719377)) (node (lf 466985) (lf 1585320401457348696) (lf 138548935098396) (lf 466985)))) (node (node (node (lf 1630375) (lf 103366643761306) (lf 127558852821158) (lf 119860592590926)) (node (lf 12483526811) (lf 50033081278475) (lf 1117027414004367540) (lf 12483526811)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 3309861) (lf 10994736881380184383498)) (node (lf 133603213631667) (lf 12765570287405265141786) (lf 3391851) (lf 133603213631667))) (node (node (lf 5301723147) (lf 103916399599773) (lf 1630362445917470762) (lf 138553095848026)) (node (lf 1288081172219478030) (lf 5167996941) (lf 68727329366109) (lf 1288081172219478030)) (node (lf 11879686315) (lf 6241820755) (lf 3424567) (lf 11879686315)) (node (lf 16443154611) (lf 68725718605901) (lf 3375485) (lf 16443154611))) (node (node (lf 1812111379) (lf 56630687948871) (lf 138554371817676) (lf 138555109113976)) (node (lf 11745435815) (lf 44535523106831) (lf 3162371) (lf 11745435815)) (node (lf 1360112928808026126) (lf 12617996332616565440534) (lf 3342661) (lf 1360112928808026126)) (node (lf 828762948696850582) (lf 139103053766813) (lf 126453501706256) (lf 828762948696850582))) (node (node (lf 14429905047) (lf 7047028807) (lf 134156727894194) (lf 14429905047)) (node (lf 7046897705) (lf 53331750412361) (lf 3424537) (lf 7046897705)) (node (lf 97318524526737) (lf 66526963769429) (lf 3359067) (lf 97318524526737)) (node (lf 136901614297257) (lf 15101305041) (lf 117659958689846) (lf 136901614297257)))) (node (node (node (lf 5033287691) (lf 4094124085) (lf 66527500754985) (lf 136353267253326)) (node (lf 51131384569877) (lf 12175328519691929477130) (lf 66528305946681) (lf 51131384569877)) (node (lf 129205167055019) (lf 63227757748243) (lf 3309863) (lf 129205167055019)) (node (lf 1482805) (lf 120410684874907) (lf 3285391) (lf 1482805))) (node (node (lf 13892722831) (lf 1135011022027194524) (lf 130307900137643) (lf 136354475212896)) (node (lf 160532187676712) (lf 7315628109) (lf 1711436585662906428) (lf 160532187676712)) (node (lf 12685025453) (lf 7852499029) (lf 3391803) (lf 12685025453)) (node (lf 1499191) (lf 68725987057741) (lf 3359103) (lf 1499191))) (node (node (lf 3422773267) (lf 127007486189767) (lf 1990771) (lf 3422773267)) (node (lf 12282355879) (lf 12322848423588720590862) (lf 3260675) (lf 12282355879)) (node (lf 96768768688294) (lf 118761685926086) (lf 3244363) (lf 96768768688294)) (node (lf 3825655861) (lf 6510338127) (lf 136349106503696) (lf 3825655861))) (node (node (lf 1269787) (lf 14564270279) (lf 68727597867123) (lf 1269787)) (node (lf 12416589993) (lf 53331750363153) (lf 3391773) (lf 12416589993)) (node (lf 97318323159184) (lf 8120967257) (lf 3318163) (lf 97318323159184)) (node (lf 1531963) (lf 63229100089443) (lf 128655075131446) (lf 1531963))))) (node (node (node (node (lf 1237129) (lf 1414163272303001626) (lf 16242262243) (lf 119859250413626)) (node (lf 3959644179) (lf 15638143177) (lf 68727597867061) (lf 3959644179)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3473695) (lf 8560118009301034123400)) (node (lf 63225610002451) (lf 136903762043081) (lf 3539297) (lf 63225610002451))) (node (node (lf 112161729937549) (lf 4094074909) (lf 136355080093896) (lf 136353804124246)) (node (lf 8117414157133615939732) (lf 119860593524939) (lf 16712114361) (lf 8117414157133615939732)) (node (lf 3288703019) (lf 133605361361107) (lf 3522863) (lf 3288703019)) (node (lf 3825639445) (lf 120410617757850) (lf 3309941) (lf 3825639445))) (node (node (lf 114910844559497) (lf 178126521466952) (lf 1941613) (lf 1917034)) (node (lf 1368103) (lf 13758980237) (lf 16980484285) (lf 1368103)) (node (lf 1433647) (lf 14832836821) (lf 3440961) (lf 1433647)) (node (lf 1396146674501730326) (lf 123709890977997) (lf 3506559) (lf 1396146674501730326))) (node (node (lf 188435) (lf 127008023109831) (lf 1666395641519685682) (lf 188435)) (node (lf 3288670247) (lf 936862535504150670) (lf 3449251) (lf 3288670247)) (node (lf 1450033) (lf 53332287348821) (lf 3539279) (lf 1450033)) (node (lf 8120639543) (lf 6376054863) (lf 123155772080156) (lf 8120639543)))) (node (node (node (lf 1630351) (lf 102816351084699) (lf 1612345298024710182) (lf 1523770)) (node (lf 6107389979) (lf 1663051) (lf 136905641320629) (lf 6107389979)) (node (lf 58827026554891) (lf 1008921229187940496) (lf 3195173) (lf 58827026554891)) (node (lf 102816619602099) (lf 12765570287955625001034) (lf 3178857) (lf 102816619602099))) (node (node (lf 3154255887) (lf 8389107741) (lf 1925227) (lf 1785946)) (node (lf 157236471218198) (lf 5436448843) (lf 136904835801273) (lf 157236471218198)) (node (lf 3288702989) (lf 133055538430163) (lf 3309875) (lf 3288702989)) (node (lf 12416622771) (lf 68725987057755) (lf 3449251) (lf 12416622771))) (node (node (lf 7674638256168252850316) (lf 14228750536) (lf 1639378441399271468) (lf 2064508)) (node (lf 1324114368627277863) (lf 8707854109071898132620) (lf 2072801) (lf 1324114368627277863)) (node (lf 1360113478899417126) (lf 12617996333166656897094) (lf 3178821) (lf 1360113478899417126)) (node (lf 828762948696850582) (lf 121510733455517) (lf 102264245534736) (lf 828762948696850582))) (node (node (lf 3691175955) (lf 1646665) (lf 134706483585203) (lf 3691175955)) (node (lf 3288670217) (lf 1712209) (lf 3383707) (lf 3288670217)) (node (lf 3288702993) (lf 6510288983) (lf 3359063) (lf 3288702993)) (node (lf 8120639529) (lf 1585320401457348688) (lf 1425454) (lf 8120639529)))) (node (node (node (lf 891803995751956616) (lf 846779546229620890) (lf 127558852591782) (lf 123159127523406)) (node (lf 14631010459) (lf 58829174300683) (lf 1135041812513849524) (lf 14631010459)) (node (lf 102816082665643) (lf 63228026200147) (lf 3326245) (lf 102816082665643)) (node (lf 102266796671155) (lf 121510733439179) (lf 3457387) (lf 102266796671155))) (node (node (lf 5301985295) (lf 139100906021037) (lf 1630362445917274154) (lf 126458870415456)) (node (lf 123705863938193) (lf 6241787981) (lf 68727329366077) (lf 123705863938193)) (node (lf 12684992683) (lf 6241853525) (lf 3506487) (lf 12684992683)) (node (lf 12685090997) (lf 68725718605853) (lf 3391869) (lf 12685090997))) (node (node (lf 1812127763) (lf 1468220762757857351) (lf 138554371817644) (lf 1812127763)) (node (lf 127005338443943) (lf 43435743043599) (lf 3187075) (lf 127005338443943)) (node (lf 97318524477583) (lf 119311441748167) (lf 3162439) (lf 97318524477583)) (node (lf 101167352037526) (lf 139103053717661) (lf 128652524994576) (lf 101167352037526))) (node (node (lf 14362787991) (lf 5973352521) (lf 134156727763122) (lf 14362787991)) (node (lf 11879653543) (lf 44535523123217) (lf 3490073) (lf 11879653543)) (node (lf 97318524493969) (lf 6510288981) (lf 3391835) (lf 97318524493969)) (node (lf 136351858475188) (lf 15101206689) (lf 119858981978166) (lf 136351858475188)))) (node (node (node (lf 2885902347) (lf 4094124077) (lf 1621353597059530792) (lf 138552290541646)) (node (lf 10478164998020038606868) (lf 120410416455883) (lf 1693419988130267224) (lf 10478164998020038606868)) (node (lf 102266259734699) (lf 63228026183699) (lf 3244331) (lf 102266259734699)) (node (lf 3825639475) (lf 120960977617098) (lf 3482023) (lf 3825639475))) (node (node (lf 113811198713999) (lf 175925887434800) (lf 129207851638955) (lf 138553498501216)) (node (lf 1417385) (lf 7315496973) (lf 1711436585126035516) (lf 1417385)) (node (lf 11879686285) (lf 14564368595) (lf 3522875) (lf 11879686285)) (node (lf 31339772698647) (lf 53332555702301) (lf 3383707) (lf 31339772698647))) (node (node (lf 5570256915) (lf 13893181639) (lf 64329148424243) (lf 5570256915)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 3285391) (lf 127005875364007)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3342667) (lf 792729753094504590)) (node (lf 3825655849) (lf 794719) (lf 138548129792016) (lf 3825655849))) (node (node (lf 1946378259) (lf 15638012103) (lf 66528306159701) (lf 1946378259)) (node (lf 11879653513) (lf 12396576851988690042896) (lf 3490077) (lf 11879653513)) (node (lf 1466419) (lf 123709622509781) (lf 3375457) (lf 1466419)) (node (lf 33539064487963) (lf 194620672491619) (lf 1490998) (lf 33539064487963))))) (node (node (node (node (lf 1630345) (lf 1414163272302936090) (lf 1892455) (lf 123157785346106)) (node (lf 6107127827) (lf 14564270217) (lf 13724918087124272185396) (lf 6107127827)) (node (lf 1400875) (lf 123709085573265) (lf 3490079) (lf 1400875)) (node (lf 11289668611578937106450) (lf 1117015867454554312) (lf 3342691) (lf 11289668611578937106450))) (node (node (lf 112161730035853) (lf 8389107765) (lf 136355080093864) (lf 138552827412566)) (node (lf 8117414157133615939724) (lf 128656686547147) (lf 16712016089) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 133605361377491) (lf 3211569) (lf 4094009387)) (node (lf 7852204085) (lf 1810525) (lf 3252619) (lf 7852204085))) (node (node (lf 114910844690577) (lf 1679561) (lf 68726792478797) (lf 136355146301546)) (node (lf 56628003282983) (lf 14832771277) (lf 1139544861982818492) (lf 56628003282983)) (node (lf 26941189349391) (lf 16443449557) (lf 3506497) (lf 26941189349391)) (node (lf 1396146124410372118) (lf 139103322218715) (lf 3539327) (lf 1396146124410372118))) (node (node (lf 5838659603) (lf 14430101703) (lf 1666395090623021106) (lf 5838659603)) (node (lf 3825541159) (lf 114363102478478) (lf 3482023) (lf 3825541159)) (node (lf 3288719405) (lf 66526426882133) (lf 3244369) (lf 3288719405)) (node (lf 466997) (lf 778327) (lf 126454307012636) (lf 466997)))) (node (node (node (lf 1368215) (lf 103366643826858) (lf 128108608643239) (lf 136351925076026)) (node (lf 85232590957988797898440714) (lf 50033081294923) (lf 139104664576213) (lf 85232590957988797898440714)) (node (lf 10994520702001000833034) (lf 1728595) (lf 3227941) (lf 10994520702001000833034)) (node (lf 133602945179827) (lf 12765570287955625000986) (lf 3211625) (lf 133602945179827))) (node (node (lf 5301739535) (lf 103916399665309) (lf 58830516477995) (lf 133055537627226)) (node (lf 157236471218190) (lf 6241755211) (lf 1121530463204868280) (lf 157236471218190)) (node (lf 7315267629) (lf 133055538446547) (lf 3326259) (lf 7315267629)) (node (lf 12685058227) (lf 53332555816989) (lf 3187075) (lf 12685058227))) (node (node (lf 7674638256168252850312) (lf 1630279) (lf 139104127639757) (lf 136355683172466)) (node (lf 1324114369164148775) (lf 1695823) (lf 2040033) (lf 1324114369164148775)) (node (lf 1360113478899417102) (lf 12617996333166656897046) (lf 3227973) (lf 1360113478899417102)) (node (lf 101167352135846) (lf 139103053766861) (lf 117657408552976) (lf 101167352135846))) (node (node (lf 5838659603) (lf 5436416071) (lf 133605898215603) (lf 5838659603)) (node (lf 7046832169) (lf 53331750412365) (lf 3244303) (lf 7046832169)) (node (lf 3288670225) (lf 66526426882121) (lf 3424599) (lf 3288670225)) (node (lf 991289) (lf 1585320401457315920) (lf 102266795671606) (lf 991289)))) (node (node (node (lf 1812062219) (lf 102816283967642) (lf 127008761233574) (lf 126457662455886)) (node (lf 14631256219) (lf 58829979607051) (lf 1135043461982617780) (lf 14631256219)) (node (lf 129204361732267) (lf 63228026216531) (lf 3162407) (lf 129204361732267)) (node (lf 133053122248883) (lf 121510733439131) (lf 3244397) (lf 133053122248883))) (node (node (lf 9961593105863934074890) (lf 139100906021021) (lf 1630361895557480490) (lf 128657893703776)) (node (lf 15033704604) (lf 7315529805) (lf 1711436585663037532) (lf 15033704604)) (node (lf 11611234445) (lf 7852466261) (lf 3522871) (lf 11611234445)) (node (lf 16443187381) (lf 68725987057749) (lf 3416479) (lf 16443187381))) (node (node (lf 3422740499) (lf 1468229558850879559) (lf 130307833036972) (lf 3422740499)) (node (lf 12282306727) (lf 12322848423588720623686) (lf 3195139) (lf 12282306727)) (node (lf 96218744414351) (lf 119311441748119) (lf 3211591) (lf 96218744414351)) (node (lf 100617260679318) (lf 6510338139) (lf 1179664) (lf 100617260679318))) (node (node (lf 1261056277933637652) (lf 7047094345) (lf 133605831098546) (lf 1261056277933637652)) (node (lf 12416524455) (lf 53331750412305) (lf 3522841) (lf 12416524455)) (node (lf 97318457409680) (lf 66526963769417) (lf 3490139) (lf 97318457409680)) (node (lf 136351858475176) (lf 1013430876934635680) (lf 123157516910646) (lf 136351858475176)))) (node (node (node (lf 5033385995) (lf 4094124061) (lf 1621361843598065704) (lf 119861129461846)) (node (lf 10478164998020038606860) (lf 129206509478091) (lf 1693419988130267192) (lf 10478164998020038606860)) (node (lf 128654538801323) (lf 12470512453668838203410) (lf 3309867) (lf 128654538801323)) (node (lf 4094074931) (lf 990912328639266970) (lf 3391859) (lf 4094074931))) (node (node (lf 13892968591) (lf 21475328056) (lf 129758144512202) (lf 1884262)) (node (lf 1482921) (lf 14027432139) (lf 16980549869) (lf 1482921)) (node (lf 15906250925) (lf 14832804051) (lf 3350935) (lf 15906250925)) (node (lf 30239992635415) (lf 68725987057693) (lf 3408255) (lf 30239992635415))) (node (node (lf 5570453523) (lf 127008023060679) (lf 63228563054643) (lf 5570453523)) (node (lf 15503581351) (lf 114912858300615) (lf 3293443) (lf 15503581351)) (node (lf 96768768688270) (lf 118761685827734) (lf 3359055) (lf 96768768688270)) (node (lf 466999) (lf 6376087639) (lf 100066027552796) (lf 466999))) (node (node (lf 1946378251) (lf 13490512009) (lf 66528306159669) (lf 1946378251)) (node (lf 15637815465) (lf 123709085573325) (lf 3359007) (lf 15637815465)) (node (lf 63225610018867) (lf 136903762043093) (lf 3440993) (lf 63225610018867)) (node (lf 33539064422427) (lf 133606435250403) (lf 136351656640566) (lf 33539064422427))))) (node (node (node (node (lf 1237135) (lf 1414162721943142426) (lf 1612345848116297798) (lf 126456320278586)) (node (lf 3959644171) (lf 15638012041) (lf 13724936101522781667380) (lf 3959644171)) (node (lf 58827026571307) (lf 1008921229322190992) (lf 3522847) (lf 58827026571307)) (node (lf 11289920813158069854226) (lf 1794139) (lf 3424615) (lf 11289920813158069854226))) (node (node (lf 1171471) (lf 4094009373) (lf 128108541313192) (lf 123159932829786)) (node (lf 8117414155484147122316) (lf 128657491853515) (lf 16712016057) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 119861130461395) (lf 3162419) (lf 7315234859)) (node (lf 4094074901) (lf 53332555817045) (lf 3375481) (lf 4094074901))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 68726792478765) (lf 1982578)) (node (lf 56628540153895) (lf 15906513101) (lf 3129438) (lf 56628540153895)) (node (lf 26941189316623) (lf 14832803989) (lf 3522881) (lf 26941189316623)) (node (lf 101717107957911) (lf 123709890977949) (lf 85771570872336) (lf 101717107957911))) (node (node (lf 450583) (lf 15503843527) (lf 134706483716307) (lf 450583)) (node (lf 7046766631) (lf 114363102445710) (lf 3514795) (lf 7046766631)) (node (lf 3288719401) (lf 53332287348809) (lf 3260753) (lf 3288719401)) (node (lf 8120639541) (lf 778319) (lf 1277980) (lf 8120639541)))) (node (node (node (lf 1630359) (lf 103366643826842) (lf 127558852821190) (lf 138550948364346)) (node (lf 120409073885339) (lf 58829979639883) (lf 139104664576181) (lf 120409073885339)) (node (lf 10994736874783114616842) (lf 50033618231379) (lf 3260709) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 12765570287955624935450) (lf 3342697) (lf 133603213615283))) (node (node (lf 3154239499) (lf 139100906021045) (lf 1630362445917470794) (lf 136354072559706)) (node (lf 157236471185422) (lf 7315497035) (lf 2072701) (lf 157236471185422)) (node (lf 7315365933) (lf 5973385299) (lf 3359031) (lf 7315365933)) (node (lf 12148170901) (lf 68725718605909) (lf 3219847) (lf 12148170901))) (node (node (lf 7674638256168252833928) (lf 47834058006599) (lf 139104127639725) (lf 138554706460786)) (node (lf 100617059377319) (lf 44535523139599) (lf 16913465568) (lf 100617059377319)) (node (lf 1360113478899384334) (lf 12617996333166656798742) (lf 3293509) (lf 1360113478899384334)) (node (lf 101167352135830) (lf 121510733389981) (lf 119856431841296) (lf 101167352135830))) (node (node (lf 5838921751) (lf 5973286983) (lf 134156727894226) (lf 5838921751)) (node (lf 3825541129) (lf 44535523155985) (lf 3490065) (lf 3825541129)) (node (lf 11215841098488869093392) (lf 8120901719) (lf 3490135) (lf 11215841098488869093392)) (node (lf 136901614297269) (lf 15101305049) (lf 113261912113206) (lf 136901614297269)))) (node (node (node (lf 2885804043) (lf 1548349) (lf 66527500755017) (lf 1687630)) (node (lf 1286173) (lf 12175256455500821782538) (lf 2039929) (lf 1286173)) (node (lf 129205167038635) (lf 50033618214931) (lf 3211559) (lf 129205167038635)) (node (lf 133053390684339) (lf 121510733373595) (lf 3342701) (lf 133053390684339))) (node (node (lf 11745239183) (lf 1135011022429913260) (lf 130307900334283) (lf 1835104)) (node (lf 15033704592) (lf 5436448781) (lf 1711436585663037500) (lf 15033704592)) (node (lf 15906218155) (lf 5973385237) (lf 3359035) (lf 15906218155)) (node (lf 9002857885867424759956) (lf 53332555767837) (lf 3539325) (lf 9002857885867424759956))) (node (node (lf 5570224147) (lf 118211393167559) (lf 138554371571884) (lf 5570224147)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 3227907) (lf 127005875314855)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3342663) (lf 792729753094504590)) (node (lf 1515577) (lf 6510338135) (lf 133050571571216) (lf 1515577))) (node (node (lf 1261056277933637640) (lf 14027399367) (lf 2007157) (lf 1261056277933637640)) (node (lf 15637749927) (lf 53331750395921) (lf 3244315) (lf 15637749927)) (node (lf 97318457376912) (lf 6510288969) (lf 3244381) (lf 97318457376912)) (node (lf 136351858458792) (lf 1859683) (lf 126456051843126) (lf 136351858458792)))) (node (node (node (lf 95118293082253) (lf 8389107771) (lf 136904835915977) (lf 123159664394326)) (node (lf 6936696433977169445004) (lf 129207314784459) (lf 1693419988130136120) (lf 6936696433977169445004)) (node (lf 128655344107691) (lf 120410953392339) (lf 3359023) (lf 128655344107691)) (node (lf 7852171315) (lf 120960977617050) (lf 3424627) (lf 7852171315))) (node (node (lf 10035389090457605734408) (lf 21475328048) (lf 129758144512170) (lf 136354877866086)) (node (lf 1482925) (lf 14832738507) (lf 16980549853) (lf 1482925)) (node (lf 12684992653) (lf 16443416787) (lf 3375425) (lf 12684992653)) (node (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3441023) (lf 1396146674501828646))) (node (node (lf 14228553877) (lf 14430052551) (lf 1666395641519816786) (lf 14228553877)) (node (lf 15503646887) (lf 113813078204559) (lf 3326211) (lf 15503646887)) (node (lf 96768768655502) (lf 118211594469526) (lf 3457359) (lf 96768768655502)) (node (lf 8120639543) (lf 6376087631) (lf 102265050841116) (lf 8120639543))) (node (node (lf 3959660571) (lf 14564335817) (lf 68727329415221) (lf 3959660571)) (node (lf 15637881001) (lf 114912858316945) (lf 3408159) (lf 15637881001)) (node (lf 63225878454323) (lf 123709622509769) (lf 3490145) (lf 63225878454323)) (node (lf 32439015923739) (lf 15705358563) (lf 138550679928886) (lf 32439015923739))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92a329c32506b1 0xb9c14e865584fe 0x9dc172465785d2 0x16ec27e465985d2) (w 0x2ac32ec53f0cb7 0x19862dd853e8cbf 0x198e32483790c6d 0xb92332c08b0155)) (q (w 0x13a42a3466785fe 0x90427385448a8f 0x132433146698a0a 0x1e410746638996) (w 0x19b62d585a88cd7 0x9fc1c245438a86 0x10f4170846706b2 0x123425e84cb0992))) (q (q (w 0x19c61fe840e8cdf 0xd72339c4cb0c6d 0x19de1738675800e 0x147a33cc2810506) (w 0x196c2d3451f8b76 0x77c033849f015e 0x192431585fb07aa 0xd54013800903aa)) (q (w 0x15f233dc4770cae 0x127c1f685a90b56 0x17ec1ea867d83be 0xfb233fc6490c56) (w 0xbac33f468187b6 0xd7400180710512 0x132423b846b0cf6 0x19e415086730cc6)))) (q (q (q (w 0x19bc246829d0496 0xd7c00386568cc7 0x195e246866306b2 0x131a331c65b0af5) (w 0x1414273866f8b86 0x131a33dc0af0cf3 0x169c33fc4eb0b72 0x198e33186808d07)) (q (w 0x1a162bd85bb0b71 0x1a261f68687898e 0x14da345c62f07aa 0x150c12045378b76) (w 0x13942c4468d893e 0x2aa347c40b0b13 0x99432b46918cc6 0x1a4e150839a8caf))) (q (q (w 0x10a232bc6570c41 0x1c173469581ee 0x195615e86548d2f 0x195c321469985ce) (w 0xc0e181824a8caf 0x19f42fd469b85fe 0x1a2a33ec36907ae 0x75431b867d06d6)) (q (w 0x119c23482eb0d26 0x92c14e843d05ca 0x96c008800f0016 0x12fc26584c908ee) (w 0x141a233c4bd091a 0xa74181446989d2 0xc0e01c82e905ce 0x58225ec58109dd))))) (q (q (q (q (w 0x13be06c84bf8232 0x1922283c0c90295 0x7b424f467d8992 0x15f62be84e30b52) (w 0x75c0ef81d30bf5 0x242f581690d1a 0x16a61738007007a 0x16a4175857d07d9)) (q (w 0xf5e1b483d708ee 0xf5a277c03d09dd 0xf5e265863708ce 0x8322bec0790421) (w 0xf5c2ea45a98322 0x195c23383030cfa 0x179a181c48d0c86 0x127a1ebc62b075a))) (q (q (w 0x8742f344678d06 0x19f603081ce8caf 0xba2341c08b0159 0x3fc0e6468b8d32) (w 0x532346c0d70826 0x37420946998212 0x1a7e18282e68d3b 0x1424293c5ad0a4d)) (q (w 0x6fa350c0b9030e 0x6d424a46a383be 0x19ae10b866a836b 0x14fa352c067015d) (w 0xcec32a46a78a6e 0x1aa606d84108cab 0x15fa275c4eb0b61 0x15162a2857f8b02)))) (q (q (q (w 0x15822afc59b0abd 0x138c29845618b02 0x13ae27584fc89c7 0x13f62d985b50a81) (w 0x15ec298c5bb0ae1 0x1aae2da85388ae3 0x13842a846ad89fe 0x92a357c5130486)) (q (w 0x131a358c3c30602 0xa6c1d045bf8b7e 0x139429046b3879a 0x1ad617e824a89cb) (w 0x127a297c5bb0a5d 0x14bc29f46b78a86 0x70c27385328a5f 0x16ac2b645338a0a))) (q (q (w 0xd3c35cc5010adb 0x15ae2dd856a8d77 0x170235ec4e30a01 0x148626385210b36) (w 0x13a429146bf829e 0x1b0606d81d48a47 0x16ca361c3cd0495 0x139c28246c58b6a)) (q (w 0x17d40ef863889cf 0x62426d85288a0b 0x152c12144db8a1e 0x2e427085128a1f) (w 0x90c0d1855109c3 0x144e2a2823e8347 0x15722a2c3fd087d 0x15ca2aec57b0b76)))))) (q (q (q (q (q (w 0x36c20945738b6a 0x1b1e06d81608b77 0x87610f821d0bd1 0x131c11f86610b71) (w 0x2ba330c22b0b73 0xfe431a46c98cd2 0x170e2c085c28d97 0xba413f82bd0615)) (q (w 0xecc31346cd85ce 0xc2a1d9c5e30c76 0xb9a185c2470492 0x2f40f946cf84ce) (w 0x16ac2cf41f383ea 0x167e15e82a683eb 0xe7c1d182bf0549 0x12e427e823c8da3))) (q (q (w 0x1b5613282e88da7 0x83a36bc5a70941 0x80a36cc1ab0366 0x1342353c23d0d4e) (w 0x428486db8b5a 0x41c08586dd8172 0x1b8623d849e8dbf 0x5422cec5b50b39)) (q (w 0x5ec0e546e38212 0x134c26880008397 0x134e00782e689a3 0x47a372c47908c5) (w 0x13a429d411f8262 0x14ee29b85b089d3 0x1b0a373c2a105d1 0x1b0e1cd83c98792)))) (q (q (q (w 0x14be11e852f0381 0x5722c9c59b0b25 0x5722cdc1330272 0x16d42c846e981e6) (w 0x1bae27482008b23 0x1752358c3c10d61 0x1bbe2f586ed82d2 0xb9a378c3f305cd)) (q (w 0x16ac2c346f38012 0x1bd613182e88b0f 0x92a37bc3c30741 0xf0c1cd46f98786) (w 0x34008835e8df7 0x1bfe13c835a8dfb 0x5e2380c2bf073d 0x19541ae4703817e))) (q (q (w 0xdec1bf824a8cab 0x1c1e132835e8e0b 0x127a384c3c10df1 0x2ec0ba470b86de) (w 0xb741ac417582ee 0xb762c9843282ef 0x152a219c3010d69 0x152e12180010db6)) (q (w 0x85235ac19103a9 0x1abc05c46db8322 0x144e28983e88d5f 0xe82386c32506b5) (w 0xb82387c3cd053e 0x1bfc1af47118542 0x136e26d80b88dff 0x2aa380c7010745))))) (q (q (q (q (w 0x11d2389c3e500d2 0x11e423347158322 0x1c6634383e88e2f 0xe2c38dc5730b79) (w 0xa442a5471d898e 0x9dc209428d851a 0x8ac11e42918502 0x6c423584908e3f)) (q (w 0x1ade35b823c8e43 0x7fe21a81ff08c9 0xc3e18b830f0a95 0xa8a391c07f0155) (w 0xd7a392c24b063e 0xeac1c7472784c6 0x1ba637481608e53 0x11c2395c44d0879))) (q (q (w 0x85c108472d8322 0x1cc635e81c08e5f 0x1aee03786bb0155 0x15ba1f6c2f107d9) (w 0x19922e1c4c70b86 0x16f426347338cf2 0x1cde1de87188e6b 0x16f239cc3ab0e31)) (q (w 0x16ce26385b30b6a 0x154412144b5896a 0x16f62e084c68aa3 0x17122b7c5810add) (w 0x1706263820709d2 0x171429ac5490a69 0xd6a39dc4c70382 0xb8239ec359001e)))) (q (q (q (w 0xba239fc2e50016 0x16d439a4741800e 0x1d1629a81c48e87 0x1d1e008800f03a5) (w 0x7343a4c00d039d 0x1d3603780aa8e97 0x121c2a785790b45 0x3c0ea44878486)) (q (w 0x1d4606b84108e9f 0x10522a6c54d0485 0x1a5420a475384ce 0x1d0c29c4695881e) (w 0x81a3a1c2050a73 0xa7439f42078116 0x1d5e12584330eab 0x90a37dc29f0df5))) (q (q (w 0xf8426342438a9e 0x11d40d884948a9f 0x39c20e449588de 0x15d2073c4070816) (w 0x1bc0e045758b02 0x1d6e151843c8eb3 0x8f229cc5390405 0x1a141f545438a86)) (q (w 0xe322a7c3ab0a9e 0xd62342c4c70e36 0x14ec25c471b84c6 0x1d7601680ac8a77) (w 0x1992352c3db0d49 0xf54394466587c2 0x1ce61ea87388e53 0x153a348c3db0d21))))))) (q (q (q (q (q (q (w 0x1374000454f87b6 0x137e26f800089bb 0x226ac4d50001 0x136400044d789ae) (w 0x136628480b88003 0x2e2284c50b0171 0x144405c450b8a1a 0x131e2e284c68173)) (q (w 0x13c227cc5b509f1 0x160427944f18b56 0x13ee2c084fa89e7 0x154a27ac54909e9) (w 0x16b428a450d8b5a 0x13562d784d48a23 0x135a284c5af0a11 0x169428544d78b4a))) (q (q (w 0x14562d2854c8a17 0x22a4c5990acd 0x15e426e40018b32 0x90e2bc824289bb) (w 0x137a296c53d0a59 0xcfc39044df8a7a 0x15361f2874c8a7b 0xe441a880a905b5)) (q (w 0x16f42b9856d0abe 0xc9a2a9c7350b7e 0xa3c38e456784d2 0x105c20c86ae8af3) (w 0x166633f853e8b03 0x1cfa2d2c4dd0a55 0xcfc23a45ab8536 0x1b426f45ad88e2)))) (q (q (q (w 0x13822dac0af0b5f 0x166412045c58452 0x1c8607f84288e3b 0x2aa2b4c4df0ad1) (w 0x9a41af474d8cf2 0xc6e18d828c8ebf 0x8f23b0c5470479 0x116c25c45998b32)) (q (w 0x110409b84568ec7 0x19f23b3c43d0ecb 0x163420d467d82f6 0x155c12a458d8a12) (w 0x1e41d0455789be 0xa843b347698516 0x1db6186835a8ed7 0xd7a3b7c21f0b71))) (q (q (w 0x9241c247718016 0x165e2708596870b 0x11223b9c32b06b1 0xff424a44498b2a) (w 0x1dd61fe843c8b2b 0x1dde246832108dd 0x1de615982ad05a9 0xefa3bdc2c10549)) (q (w 0x1d7a1dfc5150aee 0xab4217457780e2 0xc9439e477d8572 0x12460d884908eff) (w 0x9ee20a827b0821 0x1e0610a82330239 0xd723c1c08f041d 0x6b40ca478584d2))))) (q (q (q (q (w 0x1e2610a82110f0f 0x11c21c2c2450709 0x902247c48f031e 0x16cc25c478b8a7e) (w 0x1e3e128834a8f1b 0x1db23c8c4990971 0xa2c1d0476d80c2 0xa9615283a08f27)) (q (w 0x92a3cac1910399 0x43a1e5c3cf0796 0xfaa087c50b0a36 0x97c1ae43cf8d0e) (w 0x12c6258842e84bf 0x7540e981ab032d 0xc6403683508d0f 0xe0c1be824a8f2f))) (q (q (w 0xe0e038878486fb 0x8f23ccc3290735 0xa7c395479b843e 0x6560ca820c8e57) (w 0x117e2df81f508bd 0x1e3a18dc3130635 0x2aa2e1c5c3062a 0xb14125478f80ce)) (q (w 0x1e760c8820e858b 0x1e7e245818f08e5 0x1a4a3d0c263081d 0xa6c3cc47a38676) (w 0x1e9614e824a8f33 0x14923d3c1370235 0x19da0b7c16f0a12 0x9243cc452584ca)))) (q (q (q (w 0x2b403e85b48cef 0x1e661e583a080fb 0x1e8a12ac2550695 0x96417047a38686) (w 0x1eae29e84c48f53 0x10223d6c4790971 0x2ba20cc419018e 0x66c35047af80de)) (q (w 0x90c2d184848d43 0x1226244846e890b 0xa7433345a38642 0xd4e1a982e08ccf) (w 0x199214ec29d05c1 0x14a40c247b180de 0x1ed60bd84648f67 0x1d4a3dbc26705d1))) (q (q (w 0x99c20947b981be 0xcec19547bb81be 0x103c14186948f7b 0x16862b785a08f7f) (w 0xd323e0c25b05cd 0xc541a547c3862a 0x1ade23c86b68f8b 0x70a3e3c17b0399)) (q (w 0xb0c01147c98a6a 0x1a561fe86948587 0x4640af80dd07fd 0x1f36132835c8f97) (w 0x4ac15b83370345 0x26e04e809b01d2 0x852095c1ed0bf9 0x340af41a38232)))))) (q (q (q (q (q (w 0xba417f82a6856f 0xd7419d868a85ff 0x137a19bc70704ca 0x8f23e7c083010e) (w 0x12e23e8c1e7044a 0x696112823d034a 0x1f4e0b2816709b1 0x1f56042808909b9)) (q (w 0x79610c81e50479 0x1f5e0b281670171 0x1f6610881ad0429 0x11ba3edc08f0421) (w 0x57a3eec3450676 0x46410847df806e 0x1f8e1fe87dc8fc3 0x1be23f2c01102c1))) (q (q (w 0x47c0b046f98686 0x34c208411f82be 0xfa42b8838a8fcf 0x10fc16082a28fd3) (w 0xff43b247eb8882 0x122c23847658eea 0x34c0ac448b831e 0x28c09f80228eeb)) (q (w 0x12a41ae40a38142 0xe4171413f83a6 0xe417344a984ca 0xf241cf47ed84ca) (w 0x92c1a1839e8fdf 0x1fce28585588fe3 0x18da3fac00d06b9 0x1c043f847f787b6)))) (q (q (q (w 0xd6e1af835b04f2 0x8e609c81ad0471 0xb12380c7bd06b9 0x9dc1d183a1067a) (w 0x11bc0d8819284ef 0x167c17342c588ea 0x195632a82e68b3f 0x11d23f8c447096d)) (q (w 0x6c423a47f9864a 0x1b720d8c32508de 0x64c23a4125824a 0x74a0d8c3250362) (w 0xcec1ae47fb81b6 0x10f23fec2650e0e 0x104a3d3c4410f4e 0x98c20a47ff8506))) (q (q (w 0xba413b82e49003 0x200e12e824a84ef 0x1b72402c30d08c9 0x167423140c5818a) (w 0x201e291814a88c7 0x1c9a404c181037d 0x195613186f50caa 0x10520a0c14108ad)) (q (w 0x83a405c0090016 0x440e947818f02 0x203e19e8328901b 0x1182408c20b03a9) (w 0xb04220481387f2 0x94416c42c1887e 0x2056019867a85b3 0x205e31d822b0bc5))))) (q (q (q (q (w 0x179a37bc29f0ded 0xfa240cc60b00fe 0x94416d481b877a 0x84240ec6170c7a) (w 0x506160843f0282 0x1bae10f86eb098d 0x43440fc4dd0a39 0x5740048158821b)) (q (w 0x11c42d681b49043 0xa1c13e8412836b 0x208e1fe841484fb 0x832412c3fd0821) (w 0x3d40ac48278366 0x8cc0ca482981f2 0x20b619e83269057 0x4560b08115023d))) (q (q (w 0x842227c44f087d 0x209a417c1130b36 0xbd430b48278356 0xeac1d685e89063) (w 0x17a60d581d4875b 0x75216ac28f05a9 0x3640b0483381b2 0x17841de8630906b)) (q (w 0xfe42fb43ad875a 0x1fae08c87ea8bef 0x57a1d6c3ad0765 0x20de40583b381ba) (w 0xada41cc0d10fbd 0x91418442b7800e 0x8d43ed4245860e 0x19bc2b082d6860f)))) (q (q (q (w 0xe7a184c3df051e 0xa0c21447db811e 0x19c241dc4ab01fe 0x104241ec28304f2) (w 0x129c0e9483f8842 0xc1401d82e49083 0x21160ee871c9087 0x1a3e1fc868f0b79)) (q (w 0x18e2423c2810851 0x187a424c36f06d6 0xde6424862306f2 0x55a425c1970399) (w 0x1192426c105004e 0x168618a87c30b42 0x213e07e80f702bd 0x1be22f8c0690be1))) (q (q (w 0xf743e1437f86fe 0x1f0e03888328df3 0x1a0a3aec3e70eb9 0xf943cb468387c2) (w 0x1ebe1f287ae8f2f 0x170a419c3db0cdd 0x1c3b845c387be 0x16d61f285b48ee3)) (q (w 0x1f122a9c3e70aa5 0xf7c2bc47c587ba 0x214609b84548af3 0xd626b84ed0069) (w 0x1a1a1cbc397054d 0xe941cf44ed81b2 0x2156150827690a7 0x215e01380c302bd)))))))) (q (q (q (q (q (q (q (w 0x10a242cc00703a5 0x10fa42dc41104f6 0xf4269411b8236 0x10fc160845690bb) (w 0x2186147843490bf 0x3020dac1910369 0x11e432348638316 0xcfc0db48658c96)) (q (w 0x1a437c41b78682 0x1ede01e87b690cf 0x218a434c08f0741 0x21ae10a82110462) (w 0x1d260c887490f29 0x3406a8863039d 0x21b641381f68f2b 0x2162437c2690825))) (q (q (w 0x4f421f48598012 0xa2c1d1413d90be 0x21c606d81cc90bf 0x218a439c30d10a5) (w 0x21d60e781d301ae 0x1cfa2d9c5b30f59 0x7c406047ad8542 0x158416d487783de)) (q (w 0xe4c17048798cde 0x2042ef42e186b2 0x17c603385f08727 0xd6a403c807098d) (w 0x1bc0e1435b864a 0x52c00b812490f7 0x45c227487d829e 0x6d4251872c889f)))) (q (q (q (w 0x128e0ee823c836b 0x1c7243fc79503a5 0x3440af471d83be 0x220e1da82429103) (w 0x1712442c1ed0479 0x4f441045c5844a 0x5c088413d8232 0xee41da8550910f)) (q (w 0x52c443814e9113 0xdd61ba83ec910f 0x1d4a1f6c3b91105 0x3340a5475381ba) (w 0x1044427885a9107 0x216c005884e8823 0x222e35480db082a 0x220e26c85111105))) (q (q (w 0x10c2446c0390d9d 0xf408f488f8b26 0x36c0eb87c69123 0x224e04384d08f8f) (w 0x112241fc0d3107d 0xf6c2cc44498a16 0x11d42d6832687b7 0x55e061815688eb)) (q (w 0x1d720adc10502b5 0x9c420e450b8cf2 0x224a138c4090816 0x107626c840b8106) (w 0x13722ccc06b09a1 0x42410045ad805e 0x80402c86a08cf3 0xadc3fd4201840a))))) (q (q (q (q (w 0x224e1fc84648d43 0x112a3a8c0ff0ea1 0x164421a444b8b2e 0x9c22cbc3f90e6a) (w 0x732138c4e10b1e 0x1f5a0d6c1ad0366 0x16940c448958b5a 0x135c27b808c8313)) (q (w 0x13de01e815e811b 0x51c2d2c15f0bd5 0x225e0b180270186 0xeca0c4c0590311) (w 0x5b412043b3807a 0x1bc398854c82db 0x22661d584b88e63 0x175244dc03d02c1))) (q (q (w 0x1084209489d9062 0x2286016867a913f 0x5723c6c3ab0f19 0x4aa0aec11302e2) (w 0xcc057412b83ba 0x5cc067815e9147 0x1e963d2843c914b 0xd3235fc0c90d7d)) (q (w 0x1c643a6856f0712 0x77c2e443898cde 0x10e43bd48a78bb2 0x176c1d585ce8ef7) (w 0x179c115864a9153 0xeec1db85509157 0xeee06b884a876f 0x1d0c27381450d05)))) (q (q (q (w 0x22c10f866f0ede 0x30c0eb81d29097 0x17ca456c14f0482 0x152a457c61d00de) (w 0xaac1c748b1810a 0xea439a83cf0ae6 0x22d6455823c9167 0x33245bc5c51111)) (q (w 0x14e245cc7d30a22 0xc6c1c648bb8302 0x5c26e431b871e 0x92c22687a4871f) (w 0xc46188854a889b 0xe42103c109040d 0x30214ac089052a 0x42432147a58262))) (q (q (w 0x1a41c448bd8c16 0x94431e438986d6 0x192c1de85e6917f 0x18961b586249183) (w 0x27c052834700bd 0xd1e15087a6814b 0x1252461c0070d69 0x22c31848c58fba)) (q (w 0x1efc1ae48c78c1e 0x232e01c83369193 0xac2e7808b0b95 0x23222e5c0af0156) (w 0x211c17348c984c6 0x233e006885a919b 0xd721ddc0bd0775 0x19fc36b48d184c6)))))) (q (q (q (q (q (w 0x190c43288128daf 0x19942f048138c8e 0xc6404645e18e46 0x23561b5862091a7) (w 0x235e17582e71139 0xe5a46cc3250ee1 0xf8c16c42bf857e 0xb561ef82d485b3)) (q (w 0xdd214ac3e10529 0xf9435d437587b2 0xf661f38814872f 0x142a1f1c3df10f1) (w 0xf9403e450b87ce 0xf761ee85a080fb 0xc6a1eac3d50f19 0xbd416b431b87be))) (q (q (w 0x1924409863c87bf 0xcf412482a48b43 0x1c2a152c6d10652 0x1aee324862110ca) (w 0x1c063b8800b0e01 0x47209bc1370181 0xdbc2ec41318262 0x1c8e03487228e17)) (q (w 0x1eca3b8c0db10b5 0x3dc46740018002 0x3de3d088011192 0x38c28485170199) (w 0x8140a88129033a 0x13940848699040e 0x22c27f85030d56 0x11f623e8580840f)))) (q (q (q (w 0xe7a281c1130181 0xe3c05c450987a2 0x1a6610c8186871f 0x5b23c6c3151125) (w 0xfe4430416d83d6 0xc4618c83108f43 0x10021f2c3e50c41 0xa8437387a704ce)) (q (w 0xca619d83288f67 0x224240ac7050fed 0xf9c30b487981b2 0x58407c850287cf) (w 0x21d40cb489182be 0x20ec05e80bb03a2 0xf84315483b8852 0x1ff4195870687c3))) (q (q (w 0x5de0bb839a8657 0xeea449c31f0865 0xa6c38243bb8ea2 0xd4c1cd47518fee) (w 0xf9a1a9c3e70ea2 0xd4e1f283530a4a 0xbf440a889302ed 0xf943fb83e706a6)) (q (w 0x58c0ac417787c2 0xb8412b824a86a7 0x1fdc1e083c307de 0x5da12bc17707ce) (w 0xf9412b87f707e2 0x32431e417787c2 0x9212bc5fb0d46 0x11e023804d0276))))) (q (q (q (q (w 0x194a026c2570bd5 0xb1c21e413b9006 0xb1e0bb867e84af 0xe32170c00b0ce9) (w 0x197a1c6c1770116 0xf060bb84a300ce 0x1e421e1c1770edd 0x1cd438c83db0d8a)) (q (w 0x14840a843e182ee 0x190a1f2c1770192 0x31c0e143e7851e 0x5dc1e741e183c2) (w 0xfbe0f384d8879f 0x9ea12fc07104bd 0x22c101427b8fea 0x1486095824087e3))) (q (q (w 0x844107818f0a05 0x194e06e87de8a07 0x197e06f80710d69 0x227a33ac2690d39) (w 0x37420a467f81a6 0xf9c16d475184d2 0x19c45143e782ee 0x20823b7c1770bf6)) (q (w 0xd0c39e479182c6 0x3242fd4343867a 0x14cc45147df8c7a 0x14ce064806702ee) (w 0x18f23c8c7910481 0x19242fd81df0a66 0x5dc34245338c2e 0x75c0bd86a68d0b)))) (q (q (q (w 0x1a9e06d87fb03aa 0x2ba055c1770155 0x5dc1a540af82ee 0xfa60bb83e88697) (w 0x2c2056c1770159 0x5dc1c540b182ee 0xfae0bb83ea8717 0xd421a7c177069d)) (q (w 0x5dc1a6435182ee 0xe460bb8390869b 0xb6a16bc17705ad 0x5dc33d42db82ee) (w 0x1b260bb86c88cf7 0x1c62330c1770cc1 0x5dc289471982ee 0x1c5e0bb87168a27))) (q (q (w 0x119a39dc1770e75 0x5dc263446782ee 0x16fe0bb85be898f 0x19ba39ac1770e69) (w 0x5dc2de466f82ee 0x17060bb85c08b7b 0x1de23a6c1770e99 0x5dc12a477982ee)) (q (w 0x1fde0bb881c84ab 0x1baa344c1770d11 0x5dc34746eb82ee 0x117e0bb845e8d1f) (w 0x1e3a401c1771089 0x5dc25a478f82ee 0x16ce0bb85b2896b 0x1c7229cc1770a71))))))) (q (q (q (q (q (q (w 0x5dc2dc471d82ee 0x165e0bb85968b73 0x1afa403c177100d 0x5dc45946bf82ee) (w 0x1d0e0bb8742902b 0x212a40ec1771141 0x5dc1c4484582ee 0x212e0bb88ba8713)) (q (w 0x17821efc17707bd 0x5dc2e545e182ee 0x1c8e0bb87228b97 0x1b5a40dc1771035) (w 0x5dc39b46d782ee 0x1cce0bb87328e6f 0x1fa244fc1771145 0x1c0b0417782ee))) (q (q (w 0x1c41a41c98392 0x20d62b7834e8fd3 0xe4a450c74705cd 0x17321c9c0ab0cca) (w 0xb405745cd8056 0x1c0600387009147 0xdce1b983770aa1 0xfaa1bbc0710f99)) (q (w 0x2b23e6c2ed0752 0x18c26f48b380fe 0x233e047886a9177 0x236e198805b0a95) (w 0x4920a5c0e50295 0x534029801b01ca 0x148c05780ad029e 0x137a092c1a108d2)))) (q (q (q (w 0x2b40a680530036 0xcc32d851f113e 0x15762ae83ea8a3f 0x8fa0a5c14b1105) (w 0x4962a38241024a 0x18c03a80510155 0x151c29188ac80a3 0x220e23484c680c7)) (q (w 0x151c26348ad8162 0x1314264849091bb 0x237e08c86e88923 0x1c42470c1090b81) (w 0xd32388c27f04f2 0x167c174456b8ad6 0x239606c81d291c7 0x1f12473c0db0829))) (q (q (w 0xc541c848e98ade 0x158c23480ac91d7 0x23b611982108ac7 0xb9a477c1810c15) (w 0x49c10248f1800a 0x158c16b48f3825e 0x1e2e163878a8ac7 0xe4e2f083930c05)) (q (w 0xfaa2f0c1f50b7d 0x4643c848f5874a 0x23e611a820c91ef 0x1d3247dc56f0cdd) (w 0x118c39a48fd80de 0xe4414a88b088c7 0x93c2b983b1075e 0xa3c2a987350af2))))) (q (q (q (q (w 0xb4c1a8424f862a 0x1e3a058c3910162 0x1d8426340818102 0xb4e47b85ea852b) (w 0xfa216ec2dd0b79 0x197405543af8756 0x154e33480ac8763 0x136a334c5930b79)) (q (w 0x37444d44db833a 0x3b6076858c8ec3 0x30216ec28f05b9 0xe422c6c231045a) (w 0x17bc2fc8315051e 0xaac14b48b18be6 0xd8c1b3855091ef 0x24061de83ce91ff))) (q (q (w 0x94441ac8350cdd 0x4a40d386dc9207 0x904028807501d6 0x11e425a405180ee) (w 0x3ae048839e80ef 0x3020d3c3f908bd 0x56441484b58272 0x15f43ae41b38366)) (q (w 0x58c120853f0cb6 0x185c0eb81590366 0x224401b85d5007a 0x6ce472818b01b2) (w 0x11840d482af0895 0x8f42188435095e 0x164c0b5881307f2 0x1e2c31e81f50a8e)))) (q (q (q (w 0x3842df84c70b7a 0x190c20188631016 0x6cc08281190226 0x191c44880370baa) (w 0x23940eb818b02f6 0x38606c86b50c92 0x7c406081130365 0x7540c588e501c2)) (q (w 0x14411e40e181b2 0x13cc273853f00a3 0x19bc163874d002a 0x18841b781b38cf6) (w 0x75c03086490f86 0x13ce43b80e1038e 0x1e41d8c3b10479 0x1841068215042e))) (q (q (w 0x44c07081c703ae 0x7b40d941c789e6 0x184038862106de 0x1d220d9c0e10c92) (w 0x1cdc46941c7838e 0x5446a8389069a 0x192c31b874d0cf6 0x7e41a484c9099a)) (q (w 0x15bc0d980e100c2 0x18840e386470cde 0x10d2070c0e100e2 0x77c30641b38cd2) (w 0x18ac045860a838f 0x13ce3a284c6886b 0x12a2bec1810b81 0x19c399404b816a)))))) (q (q (q (q (q (w 0x1b761e888688cd3 0x19623a2c3990e79 0xcfc26246598542 0x8d41e887db0922) (w 0x77403386c8867f 0x1b2601982da8923 0xd32365c6cb0c65 0x1d342b6802f11a6)) (q (w 0xdac39b85bf0cf6 0x226230ec61d0c4e 0xd3227ec23f09fa 0x16fc2b6871910e6) (w 0x1d3403c88d51027 0x18dc03880610c42 0x187630e862c90e7 0x15fc30e88d5075d))) (q (q (w 0x189437c461d8cde 0x15b430e864f0c62 0x3842f586370b7e 0x1840fc84c90c42) (w 0x18760c8887300e2 0x12602481350239 0x18da30ec4cd0c39 0x22ac11f462591aa)) (q (w 0x193e44e86368c5b 0x10fa164c2c905c5 0x220c34142e38232 0x1c8c35683f0887f) (w 0x181430f85e30c4e 0x178e23480aa87e3 0x3d607a86d90181 0x187e06d880b0229)))) (q (q (q (w 0x1ab621987c10ead 0xaf617482bd05cd 0x1732379c0110de5 0x2262385c02b0e16) (w 0x80c1c6c38d08b6 0x13fc35585730d8a 0x1c8e1d586830116 0x19f63a6867d0a71)) (q (w 0xd2a30ec61d03a5 0x3c35a4757861a 0x129c21446b58022 0x1f0634684130522) (w 0x6d41cc84c10f39 0xa9c1ff871508e2 0x133a260c7490322 0x24c11a823110ee))) (q (q (w 0x11d421d85a9042a 0xba43e084c10dce 0x1c400382e7057a 0x1ad43a48191001a) (w 0x30411880928e2b 0x16a410a88270463 0x1b9c06a87490876 0x1ad40c881d50012)) (q (w 0x11c418181b490e7 0xba4260842b10e6 0x75400480df057a 0x1ad43a481910e2a) (w 0x75406a82308e2b 0x237411d42318322 0x8c43f485eb0dda 0x16a410a8827042e))))) (q (q (q (q (w 0x1ad40c886e70876 0x1f02118c74903ae 0x1a7c11884c101be 0x64417382bd05d2) (w 0x1c5426581b50d6a 0x2446141b58e92 0x8c40da86168463 0x1b6c09980f4836b)) (q (w 0x6440e781d50f3a 0x4ce1e6867681eb 0x13a11dc0bf1055 0x8ec22a404f816a) (w 0xa6c174423b90a2 0xfa21e6c03d04ca 0xda4340445586d2 0x16a630e81cc8983))) (q (q (w 0x1876123831f0fdd 0x19de06a81f10b51 0x1e0a2b5c56b0a7d 0x82c0e44715846a) (w 0x8ee11d84508393 0x1882141c2831075 0x543d744518a9a 0xf44404749811a)) (q (w 0x1e7600181028f07 0x8be119822f0181 0xecc07e803d1199 0x622119c2670d3a) (w 0x15343ac8223002a 0x11a429a823d0f5e 0x225c43d43b38a8e 0x1fbe34d87ec8f83)))) (q (q (q (w 0x1b92110c2210fe1 0xdac34047f1862a 0x20ae0ee8294904f 0x183241dc0670bfd) (w 0x3f43ba487383da 0x19a430247758fce 0x2b2313c6270bea 0xbd41e746699106)) (q (w 0x6260cd81888fcf 0x1e6a0cdc1c70bd9 0x198c05641c783be 0x198e1d5861a8bdb) (w 0x183a43bc0330c2d 0x87610e85df0456 0xd2a2efc6630c21 0x203c1d1466384a2))) (q (q (w 0x4dc220480f8742 0x22fc30b4137887a 0xd3435c8392887b 0x1ae637785b88727) (w 0xfa434082f11111 0x69409684d89103 0x8fc11e80e90976 0x26e139809a9113)) (q (w 0x18f244ec1090e85 0x191c31586430f1a 0xad4217478d8c42 0x39420442b58556) (w 0x20f413d40f181e2 0x181a13dc3fd04ba 0x17e2204c60907f2 0xda434445f78bee))))))))) (q (q (q (q (q (q (q (q (w 0x230e00888e2917f 0x1e8e3d187110495 0xb6a102c53b0409 0x1474088453b8ac2) (w 0x234e47d8350919b 0x1efa46ac3050dd9 0x92a207c40f094a 0x1a4a3dfc7e3107a)) (q (w 0x215419180910796 0x17842324091848e 0x1f8e16681b48bc3 0x20f60b181d70f15) (w 0xabc09787f3052d 0x52c11385e4825f 0x394097843107f2 0x148c0a688070032))) (q (q (w 0x6842de8593098e 0x1744158803e81cb 0x3c407788f7052e 0xc6426f86df0ab6) (w 0x42c106817b08ca 0x16240728105085a 0x68439a859d0b7a 0xfe2dc82170f16)) (q (w 0x175c072c02b0249 0xfe263803f01df 0x1b7c10683190f69 0xfe42cb80f1020a) (w 0x1cd42ce85bd0b12 0x42e07284c681e3 0x3bc08580f10ba1 0x1e2c0d08621098e)))) (q (q (q (w 0x188401f85b9042e 0x3ba01fc387011e 0x4842e6814b01e2 0x844082811d029a) (w 0x1e2c2dc81a1042e 0x131c29185eb0372 0x6e401f880f0516 0x100c3dc866f097a)) (q (w 0xb340da80e10bd6 0xfe07085eb0dda 0x174c072c16901c9 0x3842f584c7007e) (w 0x88c0628886807f 0x1bb4113851d0ba2 0x171c26e82670d72 0x9c015802f0dce))) (q (q (w 0x148c31080ad00da 0x19bc263874d09ce 0x1e421585eb03f2 0x316150880f011e) (w 0x1c42c88410e41 0x99c3dd82910dce 0x3be150873f01be 0x6d407080c5007d)) (q (w 0x2044220403f859a 0x203c2008011001e 0x6d415080ef0dce 0x1a22062c039059a) (w 0x1a02077c63706f2 0xc14337857f0c4a 0x3c6182863705d6 0xf1c1fa8329073d))))) (q (q (q (q (w 0x47601c88f08217 0x1a7a024c1310091 0x75c2698039101a 0x131c2a38039116a) (w 0x23c059810a8243 0x3c416681b50242 0x12410840b3807e 0xa540b1821702be)) (q (w 0x3c0e981d70f16 0xe41738011000a 0xfc07880c5011e 0x16ac05a8046800b) (w 0x1d1a023c11d0072 0xe407882e703ae 0x140234049807e 0x2252002c0f10166))) (q (q (w 0x179c03680ad0446 0x17ac03c85e30c42 0x9409a889b0422 0xa540b182170096) (w 0x3c402480390f16 0x19bc27380050266 0x11e16681b5098e 0x1c541838851067d)) (q (w 0x1409980c5008e 0x1426582cd036a 0x1601f80f10de6 0xf7201fc4a70b51) (w 0x18ac324806106de 0x1a3443a817b0c8e 0xfc42380bb01fe 0x3fc436404781be)))) (q (q (q (w 0x1b3c39f88590876 0x100c310803f008e 0x99c3dd87b907ee 0x1416681b501be) (w 0x3fc2538424808f 0x19dc2134049808e 0x1fc42ed404b8846 0x2ce2eb85cf0bb2)) (q (w 0x1d1c17382810095 0x126023804910b2 0xc2c0c584930959 0x1324266874b0d9a) (w 0x1d1c17382cd036a 0x394059404b90b2 0x167426385eb0c42 0x12c16681b50e6a))) (q (q (w 0x13bc3a5817b0092 0xba400282bd054e 0x218a025c8590e8e 0x10043a5804b089e) (w 0xa9c16681b5008e 0x1d1c1748005057a 0x1e7443f404790b2 0x5d402380bb01aa)) (q (w 0xaf415384ef0092 0x21643a382e9000a 0x238c0c5874e808f 0xf406c84ef1122) (w 0x17ac376878a8093 0x1402381d70092 0xa2c03c88ea808f 0x1752024c4410422)))))) (q (q (q (q (q (w 0xc14077402b8056 0x11f2025c04705d6 0x127c32381290672 0x7b425088850f16) (w 0xb1c2d384c70a8e 0x2ce34487190566 0x2cc31183890c5d 0x18f41bc8637000a)) (q (w 0x7b426586ba8167 0x2ce05982c70b4e 0x188c32688670c5d 0x14337856f0166) (w 0x19241b786208167 0x1b3a059c7e30166 0x11c01c80b30096 0x15fc41386368097))) (q (q (w 0x1a7c37982eb0cde 0xe42d487470c42 0x122059c04b008e 0x1942f14049822e) (w 0x1f4c293818500b2 0xa540dc878d033a 0x188439a859d098e 0x188431580490f16)) (q (w 0xa542ba82170c8e 0x3040da84010cde 0x7e405981d703de 0xb342f58677000a) (w 0xfc3dd40058096 0x16025800501be 0x3640af883d0b51 0x11c01c804b000a)))) (q (q (q (w 0x1408a80c0800b 0xfc201cc03d01b2 0x11e1d6821d0a26 0xb2401140498c4a) (w 0x25402480a50586 0x2dc0bd86e7046e 0x22940e687470992 0x47c08a803901f2)) (q (w 0x3640af8163000a 0x10404f4039807a 0x57c0bc885d008a 0x74c0d680bd007a) (w 0x3640f781cd035e 0x1d1c3738095022a 0x7bc01e80d9023e 0xfc2020c0050072))) (q (q (w 0x10410e804706d6 0x5ec0af81630c42 0x7bc3a386e7039a 0x364002811f0072) (w 0x131a01cc4c9007a 0x102c389404181ca 0x151c30581e50fa6 0x19bc263878b09ce)) (q (w 0xbac45040458bd6 0x18dc31288590d12 0x11c0eb8044808f 0xe600280390c42) (w 0x1163cd865d0cc9 0x134a023c8c70e25 0x1c44654049800e 0xddc13286cc8097))))) (q (q (q (q (w 0x4fa025c04b099a 0x1c4132804b0012 0x1c1a01cc4cd0072 0x2f4381404b80e2) (w 0x1c6424c83d480cb 0x231439e409f852a 0x202c06e8410814b 0xa1c08084288167)) (q (w 0x9043e087ae816b 0x3162a384690a6a 0x2406ac00d066d 0x15c41c540e59002) (w 0x3c60c6847481df 0x2aa080c4cd10e5 0x79420e410b8816 0x4861b4881a823b))) (q (q (w 0x1a241d382f10aa1 0x15fc3e683730e32 0x15c1c8412f8cde 0x19bc2ba80850e9a) (w 0xe942ae82d680af 0x4c61d1839f0516 0xa2c2bd88f50735 0x1e405685630cb6)) (q (w 0x13ec04d41318262 0x19bc39b8901052a 0x1c25f409b877a 0x1b40584133801a) (w 0x6ac36040b1862e 0x4fe13a80ec826b 0xfb412183710e31 0x5ac17c82f70172)))) (q (q (q (w 0xb1c29f87d102da 0x3f407984128297 0x3f617e829c81e7 0x1d3414a81fb0e75) (w 0x5ae10b84c482d3 0x191a0b6c7490155 0xea4287418b9046 0x1fe432341a1874e)) (q (w 0x172401685ee8357 0xc541b7862e805b 0x191a0d6c34f06a2 0x238c3fc81b307f2) (w 0x464105864507fe 0xba4145863f020a 0x226a0d7c265007a 0x35601e81af01aa))) (q (q (w 0x99401e86e70129 0x11dc2628650835f 0x10bc23084430966 0x16fc2de81f50b26) (w 0x6041fc884b042e 0x21e40d885fd0c8e 0x19141ff88e3057e 0xba414580790c7e)) (q (w 0x6bc3068265007a 0x23f42fe40d581aa 0x188c03c8349000a 0x1ba206ac76101aa) (w 0xf42cd41af807a 0x6bc3ec82110182 0xc2431740d581aa 0x4ac29741af8c8a))))))) (q (q (q (q (q (q (w 0x8442fe821700ce 0x7ee10a817b0db6 0xd4c11bc2170b71 0x8440fd878701b2) (w 0x90e08c81fb842a 0x90c30c80790a15 0xdc08c80d50bb2 0xf7c3b4875c81ab)) (q (w 0x19bc1d2855f09ce 0x90e17a83cf0b7a 0x35446c84030ea1 0xe941158888850f) (w 0x19441d0808d09a2 0x6cc265828b0526 0x18fc0fd83f9020a 0x1d7403c8053050e))) (q (q (w 0x14fc2d884e70c72 0xb1c337881d0486 0x9c0fc88d90c8e 0xe1c06a86190c8a) (w 0x2072121c0370bb2 0xdc2ec861900d2 0x69a121c2430c46 0x239c2bc863f0672)) (q (w 0x3d432384030626 0x134428780670bfa 0x1d7412680790112 0x157c273806105b6) (w 0x207402b82f305de 0xa3c0d785bd0cde 0x186401386450c5e 0x176206ac24301aa)))) (q (q (q (w 0x17f206ac0d5006e 0xf406a41a780ce 0x182c32b85b881ab 0x1a142d88762835f) (w 0x19a2121c2c70a72 0x211430042878066 0xa46143861b0c22 0x190c325824f0c55)) (q (w 0x22c10f8202852f 0x2c604280b0853b 0x15f40c0814909e5 0xac62a286468293) (w 0x65a15fc3250c8d 0x634323419788b2 0x63e0c78646831b 0x191a161c4710c8d))) (q (q (w 0x11cc32342c988de 0xbce1fe864685df 0x191a17ac4590805 0x123432342f788da) (w 0xc0e181864685f3 0x191a184c3210c8d 0x116419643138646 0xc662358646862f)) (q (w 0x10020c8c1910c8d 0x1254323432188b2 0xc962ca86468647 0x191a194c4590ee5) (w 0x19c4323432d8eee 0xd262d18646867f 0x191a1a8c6950c8d 0x6c432343538fba))))) (q (q (q (q (w 0xdae22c86868363 0x191a1b7c7650c8d 0x1dfc32343898916 0xeb622c88648747) (w 0x191a1dec72d0c8d 0xb1432343d58f3e 0xf763868646858b 0x191a1adc35b0c8d)) (q (w 0x11d432343df891e 0xfd622c85a087e3 0xcaa1fec4590e01 0x1164141432b88b2) (w 0x100622c87b28507 0x191a1ddc4590775 0x140c32344038cbe 0x4ee09d86468823))) (q (q (w 0xa92211c6db0c8d 0x11640ca42a588b2 0x10964128646832b 0x191a11dc4590475) (w 0x3d432341b5836a 0x109e22c878881eb 0x191a214c4590f79 0x1ad432342318462)) (q (w 0x11062448646885b 0x191a221c459101d 0x3c4323427b84f6 0x11ae3df864681e3) (w 0x191a22cc45909d9 0x24432340a5814a 0x11b632b860a8123 0x11be163853f0a41)))) (q (q (q (w 0x1b42214c4290df9 0x60439d4471857e 0x16f41fc888e88e7 0x19e40d4846288eb) (w 0x118e26384e902fe 0x23aa23ec8fb0df1 0x134404480ad0032 0x1a2438c826d0342)) (q (w 0x15d4273847d00da 0x5ec17740198cde 0x122e179813c8913 0x1272246c16704e1) (w 0x6fa247c1df0a86 0x9e43ff40cb8196 0x5260a488ac84f3 0xafc1c084cb0645))) (q (q (w 0x11dc244432386a6 0x122626f837286a7 0x30212ac31504a9 0x1840314493909e) (w 0x12560ef823c80c7 0xcaa22cc07108b1 0x17c053432b80e2 0x29e07783ea80bf)) (q (w 0xde2077c35506ed 0x15b41a6870b060a 0x21e42f5867b0b7e 0x1c02486210dce) (w 0xc340308039000a 0x1a7c1bc449981de 0x15b4273834d0b96 0x17ac31085bf0cde)))))) (q (q (q (q (q (w 0xde40508392895b 0x16e205bc621016e 0x132c0508393843a 0x8e01180b70de2) (w 0x210c12083790ad5 0x3c40e6843b03ae 0x8c45280c1031a 0x21e43f4811502c6)) (q (w 0x25431084ad02be 0x18401c8005000e 0x924416800d061a 0x126418b83270682) (w 0xa9c174402381de 0x8e00780228143 0x28e124833d0145 0xba4175828b014d))) (q (q (w 0x126003800f0092 0x1fba039c02300e5 0x18aa053c0730612 0x30205bc60b0e66) (w 0x5d40f98103089e 0x3be26480b707be 0x18ac32583ab0091 0x8bc10640f18c6e)) (q (w 0xbdc0ba81f30206 0x132407780b70876 0x29c186806101e2 0xa04174800d0006) (w 0xd5c00382bd0496 0xd5401185250612 0x10ec44d400380e6 0x64c18182c2816f)))) (q (q (q (w 0x2dc27b842b00ca 0x180c085850e816f 0x139c46383ab0772 0x19bc3a686890666) (w 0x18431380b7079e 0xbac174800d014e 0x1c15e824b04d6 0xd54292830906ae)) (q (w 0x8c001813300e6 0xca418585248007 0x1cc1aa83570006 0x1a241d484888007) (w 0x19ec3a68057002a 0xbac31b80610092 0xc3f6830d0c56 0xd5c00382e90516))) (q (q (w 0x1c373400380e6 0xe03983570006 0x12603983570e81 0x1842f5802b015d) (w 0x2053c66f09ce 0x7fc00a819f00b2 0x19ec3a6845f08ca 0x16fc0fa85f90bee)) (q (w 0x200a057c7350b22 0x29c05784f702c6 0x2004145830d00c2 0xc17a8049001a) (w 0x12603982bf0046 0xd5c024869b0d2d 0x238a024c073063e 0x1cc0248357000e))))) (q (q (q (q (w 0x224c17340038006 0xb9c17e80a08093 0x1cc1ab80070092 0x58c1c940a18006) (w 0x132c1f984f70146 0x12fc2198341060a 0xb9c37384bf012a 0x14fc46a8520812b)) (q (w 0x2542f584cd058e 0x34050800705ce 0xc03983570046 0x16c2b4831c8007) (w 0x94448188d3065e 0x8e33d874d002a 0x2fc0f787950b51 0x1ce0dd878a80b7))) (q (q (w 0x25638d800311a1 0xafc05240a186fa 0xf4132868a8147 0x29e01e8336814b) (w 0xf7c22787750181 0x2be179848b0232 0xe7a05bc0fd0e09 0x1a2a077c29f0e4a)) (q (w 0x3c6131809506f6 0x1fd412383270649 0xbcc266840f06a2 0x216a07ec4cb0316) (w 0xbcc22b80bb0022 0x3f416082b10207 0x42e26584cd05e6 0x3f426685670649)))) (q (q (q (w 0x99c3ad41758996 0x3f417981750492 0x132c124836e81fb 0x5d408580fd0872) (w 0xc404480ac81fb 0x124c11684108217 0xf4c2624175909e 0x19dc0604193868a)) (q (w 0x7fe070860a83e7 0x74c11f81c90e5d 0x196c0eb853f039a 0x9c0b180ad0aa6) (w 0x36c08c84bf02b2 0xa8412b87ac8393 0x59c27041cd8ed6 0xa7c125420d82ca))) (q (q (w 0x37c13c831f0f32 0xe7a117c3830aee 0x302123c31f0686 0x46446f882f0fb2) (w 0x21ec00a81888493 0x14d42a687af038a 0xe9c243418988d2 0x59c22542578752)) (q (w 0x1bec382426b825a 0xd42140c2bf0746 0x9a413d833f094a 0x71c305427b8f0a) (w 0x71e32585fb0c92 0x9a420782f706bd 0x4ac14a42b18f0a 0x54400d80ac85fb)))))))) (q (q (q (q (q (q (q (w 0x1f4c3eb85990b5a 0x1340e18055033a 0x1c7427184e509ce 0x16fc2de866f05fa) (w 0x19242fd81430fbe 0x19c33d404d8256 0x1362185c5fb0607 0x70c0df8599033a)) (q (w 0x59c1858147005e 0xbf438e84e302ca 0x4ac32485fb0b7e 0x1e2c0a381888617) (w 0x626037867b098e 0x155a18bc4c90c95 0x234c1b38015010a 0xc5423e867b0e9a))) (q (q (w 0x101c137849a863b 0x16c0f9426f882e 0x543bc854a83e7 0xa341f1838b0722) (w 0xa3618a836d06ca 0x153401380790491 0x1af405543258f5e 0x9a40c543298382)) (q (w 0x1bd2197c27b001a 0x1dbc30b43338b3e 0x5d403c80aa867b 0x104c19e85eb02ba) (w 0x228c04085d50bce 0x185c20185fb04d2 0x1c00683331106 0xcbc134862b00c2)))) (q (q (q (w 0xd841d58176801b 0xf5c08288f88103 0x20432585790366 0x12c2040c62b051e) (w 0x119c2de85790b26 0xe04095864b0c92 0xfdc04086370996 0x18ac14782b1081e)) (q (w 0xd8419786430806 0x341af830d0f0a 0x1bb4248408184d2 0x1fbc013803d0bd6) (w 0xc2404086170caa 0x9a42fd800d06be 0x13ac25d400d8806 0x20632588ab015a))) (q (q (w 0x2740d282bb0891 0x1b1427c88ab0102 0x192c38f80e909fe 0x196c29f862d0bce) (w 0x18b4040812d015a 0x206056865b0a7e 0x22ca04ec46d0529 0x6bc3a184e7028a)) (q (w 0x11b42f3860b0cde 0x3a41c788b2828b 0x6bc273817f0246 0x19bc29c8743013a) (w 0x27623685e70c16 0x8fc11e80e90401 0x1a220aec54709d2 0x18940bac83505a2))))) (q (q (q (q (w 0x18dc31080690cf6 0x27640c809c82ef 0x239c06d82df023d 0x1b8c44a880682ff) (w 0x2020d7c5bd09ca 0x1bac32542019032 0xb461fc86428577 0x192a16fc1770c2d)) (q (w 0x60419443098996 0x95a197c60b086a 0x127c1f483af033e 0x196c136866d0af6) (w 0xe5c34887310a02 0x17ec095806f0a9a 0x9d412b433d8c92 0x12841f483af033e))) (q (q (w 0x196c336857b093e 0x2ac34883290a02 0x42c01482fa833f 0x68428a85990aca) (w 0x1ce418b4029874e 0x1f7c3e484c684af 0x5ba13ac5fb0bd6 0x128c3c5819d0252)) (q (w 0x70406480c71146 0x139c30b863d0386 0x14d4163853f0cde 0x19c2fd81dd098e) (w 0x5405540c98bf6 0x11a427a80510d4a 0xfa40ee85830a8e 0x18403883a50bf6)))) (q (q (q (w 0xd8415f835b073e 0x2641f440518746 0x196c278857b00ea 0x19c1e0878f0a02) (w 0x1c40ea407583ba 0x1d42f340998322 0x18dc0288079011e 0x2642fd83a306c2)) (q (w 0xe8a028c2bf0dfa 0x14403ac39f06fe 0x1e43a64099857e 0xffa04cc0610132) (w 0xd7c19182690502 0xafc028809907ba 0x5ec03381c080a3 0x11dc1de82c30bf6))) (q (q (w 0xffc2df846709c6 0x160204cc1ed06c2 0xa5424184810452 0x132c32586d708ce) (w 0xaa41b0827b0c7a 0xe0432481ed0e0a 0x3404c86488323 0x2660c8838100a2)) (q (w 0x32621682650191 0x144006809906ba 0x64643b85ea8133 0x1441ae800d0191) (w 0xa0616780ac8193 0x42c268808500ae 0x1c6417884e70342 0x3241b086890cde)))))) (q (q (q (q (q (w 0x26431b80510c56 0x2942f5410b8c2e 0x343fe804d014b 0x95c08582cd036a) (w 0x26431b80c906c2 0x238a026c0510c56 0x340ee82750266 0x184028800f000e)) (q (w 0xb340da85fb009a 0x119c1a9873a801b 0x266335829480a3 0x18439d817b0156) (w 0x77433784e7009a 0x21dc33d40c98bf6 0x3406480e10bd6 0x742006c04d00c2))) (q (q (w 0x211c05e80ff032e 0x8fc0fe814c809b 0x151c29180ad0193 0x3fe33784c709ce) (w 0x17ea085c1630b71 0x53633d813380de 0x1d320cbc06f0cf5 0x60c0e241d18be2)) (q (w 0xd9c1b183be83fb 0x157c1e786810ef2 0x95e163857b0b7a 0xbc40d4812901d9) (w 0x119c36b83db0f16 0x49c08640ed917e 0x4361478861085e 0x49e13682b311b5)))) (q (q (q (w 0x77c24f845b0381 0x8a40f584d88253 0x14fc3e885b90f16 0xaec0ff41a9858e) (w 0x5ec0fb8829020a 0x21640ea84cb031a 0xdac00380d9099a 0x722003c00701b2)) (q (w 0x4f4108832100f2 0x20a406084cb0272 0x56401b80650462 0x216406c80070232) (w 0x74c07c80c0800f 0x36408a85e902be 0x36400384bf03a6 0x2ac0f4811c822b))) (q (q (w 0x16e43c581010436 0xb1c263853f08d2 0x454030815f02c6 0x1e06c8007097e) (w 0x512080c071066d 0x166426c41159032 0xcba0a2c60b0432 0x16e20e4c1dd00ce)) (q (w 0x19ba04dc22b0136 0x1e8a0fbc2510a76 0x17ea0ffc095070a 0x19c194422b91de) (w 0x4d43fd41e383c6 0x78e0c081e2826b 0x225c0dd80990159 0x1ce33784e700e6))))) (q (q (q (q (w 0xbb416b82ad079d 0x18aa04cc66f0ac2 0xa418d41bb87ce 0xbb4178874d015a) (w 0xa6337857509ce 0x86410d80e302dd 0x8c624a871d0d46 0x105213ac2870bd5)) (q (w 0x131a156c0df04d2 0x8cc2f542bb824a 0xb5e26a85548587 0x57c0b080f90f49) (w 0x57e37f824a81f3 0x69417883350909 0x1ce444c8243013e 0x205410f83ab0a9e))) (q (q (w 0xb1c29f87350d8a 0x223413382fe813f 0x1d343b686848487 0x135c2ac829885ff) (w 0x6c00e81b28533 0xc6e3ea87d6862f 0x17aa089c1130bd5 0x19fc2f54323905e)) (q (w 0xcbe01186288653 0x19ea19ac21f1055 0x87c35b417582ea 0x2ce05985ea867f) (w 0x17aa0cfc08b033d 0x1e442f54341864a 0x92612485ea8687 0x138c2b681290699)))) (q (q (q (w 0x2bc2f541298cda 0x20cc00c88e8815f 0x1c6409386888033 0xd343a6867b002a) (w 0x1102093c66f0ade 0x49c1a743458626 0x19bc481856f0c26 0x18540ba8632824f)) (q (w 0x14340d04127824e 0x15bc3e2826d04aa 0x68633787190d12 0xc4056801d03ed) (w 0x1de417886630622 0x1a24234856d0abe 0x131c2df85bd0e32 0x1e42f641f784a2))) (q (q (w 0xbc61dd877084ab 0xc461bc81f70c79 0xc7440a85af11fd 0x6431541a18342) (w 0x17ac3768124869b 0x1ec4307434f898e 0x17ca1a9c6310bfe 0xd4a127c5f9049e)) (q (w 0x22c2192c5ff064a 0x58c11f43538a9a 0xd5e07c87fa86ab 0xd7e31f80230c31) (w 0xd5a1b1c16502b9 0x9c09ac0db026a 0x139c3a680ad00c2 0x123c06643578cde))))))) (q (q (q (q (q (q (w 0x145c20d847b0432 0x13542c785510fa6 0xd960b384df09a2 0xa721b6c0610d4d) (w 0x13fc35580450f8e 0x22c10f836d0cca 0x1bc13d8620808b 0x7ac3c5436d80c2)) (q (w 0x66c38b860e86df 0x151c11f437b8c1a 0x211402285ea8703 0x61c2d6852a808b) (w 0x156399819d00aa 0x1a0a0c3c2f30f71 0x22c1ab4207840e 0x1b0213ac08b04ea))) (q (q (w 0x1c409a438580c2 0x9d613a8616826b 0xe3e14383570bd5 0x9d630582750c55) (w 0x9d40e4c1c90bf5 0xe4603385fa84eb 0xbc32a81a10c41 0x6862f58061004e)) (q (w 0x6821c9c0710ca9 0x101421f873306ae 0x9d431b808b059a 0xc220d0c62b0c16) (w 0x18ac30581a1008a 0x98c05b40458392 0x3c431040b7812a 0x10fc399802700de)))) (q (q (q (w 0xe3c1c8873281e3 0x185c30584350c56 0x726179888a8343 0x238444e8055040d) (w 0x61c32188790bd6 0x6e4202860b086a 0x15631581a1008a 0xde201dc03b0665)) (q (w 0xdb4001819f04f6 0x18dc2fd812b058a 0x3f402a81a10c92 0x3f6305804505e6) (w 0x98c01d803d0d99 0xee18585eb012a 0xec31083790679 0x1540d080450c6e))) (q (q (w 0xee305808b01fa 0x182c01d80f10bf5 0xee31580550342 0xfaa022c16302b5) (w 0x220202ac2ed0772 0x3bc3cc40f186e6 0x2064117817681df 0x5de01d80fd80f2)) (q (w 0x196c29f81ed0481 0x36c1b580610156 0x5de0bb82870bd6 0x17ac06d82b706d5) (w 0x5dc0b180fd050e 0x178207ec6490076 0xc343e7858507f6 0x10ac03c88190a12))))) (q (q (q (q (w 0xec11585fb03c6 0x182c07e84050c92 0xe3a07ec4cf0c2e 0x102c1f7417780f2) (w 0x3fc0b3816501da 0x3b61b48033050e 0x4ea0bac36902e9 0x3b4310413b865a)) (q (w 0x1014395846b0276 0x7242f5803b05e6 0x182c07e8649099e 0x4cc0ba86488277) (w 0xec09d81b10c42 0x185c31b80fd05e6 0x9c175825481fb 0xa8422187ad0802))) (q (q (w 0x19240ff862106d2 0x18dc01d80fd0466 0x4a603781288277 0x4ec1798753068d) (w 0x183a07ec03b01fa 0xf1c1e2821d0b66 0x5dc1d0413b874a 0xec209dc6010276)) (q (w 0xd7403f806103da 0xdfc12e85e7043a 0xec38483c7078a 0xcfc1c7861a82eb) (w 0xe0c1b084cb03da 0x4ec0ba83a100f2 0x4ee01d80fd0c92 0x4ec14f87050705)))) (q (q (q (w 0xf6209dc03b01fa 0x3f400385eb00d2 0x1e30b813b0c42 0x17ec0ef806708e5) (w 0x1e00386490c16 0x216c08180bb0235 0x1e9c14f80df0316 0x3f426581c905e6)) (q (w 0x5a2033c0070076 0x19242fd80bb83be 0x6c431081330c16 0xec003806705e6) (w 0x1c2435887a8800f 0xc02687ac80cf 0x19c06f87bb0d26 0x1bc0a4404d8542))) (q (q (w 0x1342a985fb0336 0xba41a885eb004e 0x99c03c87b70dde 0x1eb41d08301060a) (w 0xa8405b862100ce 0x1e01d80fd000e 0x1922026c819071d 0x14fc0e3406788aa)) (q (w 0x102c3e940b7858e 0x190c1b286e281fb 0x3fc04c80870106 0x1014019838f06ea) (w 0xb1c2bd84c70a46 0x192430586370c2e 0x1c17a82f10bd6 0x102c14380ca8207)))))) (q (q (q (q (q (w 0x86407184d90a22 0x1c7424a88090436 0x185c2fd812b0456 0x16fc27182c70a7e) (w 0x101408186490c16 0x15441b888808197 0x1ee2081c05506ea 0x1464066411b85ea)) (q (w 0x3fc2dc85ad10fa 0x1e43ab839c8267 0x239c1ab817f049a 0x6ba09dc66f0ade) (w 0x7ac0f381331172 0x46c06541098212 0x4a42fd4133800e 0x1d62094c5bf06d2))) (q (q (w 0x4a42fa85050302 0x138c099860b0c92 0xbd407b86210b7e 0x1c9a065c0cb000e) (w 0x15da07bc2bf00e2 0xbdc1c24129857e 0xe9403c839f1026 0xda4099c71906ae)) (q (w 0x52644581290c42 0x4a431080ed0c2d 0xec20281490bd6 0x18dc30586490196) (w 0x2ee03780ba81db 0xafc0b480610ebd 0x17ea094c5fb03be 0x182c09486210176)))) (q (q (q (w 0x3b432480cb0076 0x1d3403c881281db 0xe94099813a8253 0x4fc36b41338e32) (w 0x131c29181090f16 0x4241ed82190436 0x182c09985eb0c86 0x131c094852300da)) (q (w 0x3dc3108369117e 0x6e401d8007080a 0x18dc32480cb01da 0x1c9c030805081ef) (w 0x17ec15f836103be 0x17c40944051812a 0x32c028862106d2 0x3dc07686490076))) (q (q (w 0x14405d8620812b 0x3b404a86050bea 0xec065864901ee 0x2561b4812880a3) (w 0x2ee05680fd0191 0x1e6a064c4cb00a1 0x20c32586430212 0x182c0648877015a)) (q (w 0x148c17885eb0c92 0x19bc263853f09ce 0xbd40dc8405058e 0x13430b4083800e) (w 0x18433d404d878e 0x47c17b80270d82 0xd5c4458079073e 0x87c0ae40cb81b6))))) (q (q (q (q (w 0x3fc3258165117a 0x32c2f5860b10ee 0x1c06484c7009a 0xec04181b900a2) (w 0x20e003811b009b 0x19bc27388190159 0x1c2412c82e7004e 0x13402883c70d62)) (q (w 0x87c1b1404d8076 0x182c32588bd0786 0x32c028c5eb098e 0x20c003804d0372) (w 0x2da003c0c90076 0x17aa003c0070192 0x55c2f5403b82b6 0x10d41438616809b))) (q (q (w 0x2de1b4834c8107 0x11642fd40c98c42 0x192404185eb0192 0x2b4426857c8107) (w 0x1a8c0b180c3086a 0x14cc2f586490e3a 0x139c04181b90302 0x1c2df84e30cde)) (q (w 0xcac06440838c6e 0x9c0a3803a8193 0x38c20e80ad0afa 0x58c10c821b0186) (w 0x60438e84950d46 0x14fc32480c90bf6 0x138c33784e7058e 0x182c04186370b7e)))) (q (q (q (w 0x20e18886208077 0x17ac43b81e50175 0x139c163853f08b2 0x32626385230cde) (w 0x31c3ae80870289 0x5a440482310436 0x17ec095822b092a 0x18f404180c90a66)) (q (w 0x139c163853f0c2e 0x1c2df84e30cde 0x21e30586490107 0x93431083790ead) (w 0x196437386d50d86 0x21c1a382a1007a 0xec190866f0ade 0x112a063c637000e))) (q (q (w 0x118c479826b06de 0xe6c1d0830d00f2 0x6cc218828b055e 0x45445e83f907a2) (w 0x13a4257863d0c86 0x192439a8591098e 0x1c43c85eb0c16 0x18419b86208193)) (q (w 0x17ac0b48759007a 0xc2c095822b0bf6 0x32430585bf09c6 0x18dc01d80c7010e) (w 0x1b141c6829c8077 0x14fc2a085370a62 0x7ac0874087843e 0x1b4c00b81230fa2)))))))))) (q (q (q (q (w 0x1c8c27e8205010e 0x87c23c808b0756 0x5e324862b108a 0x192419081cd0105) (w 0x1c305864b002e 0xa5200bc03b0856 0x18ec041c21f03da 0xec00b86050c72)) (q (w 0x11140a582fa802f 0x40c0d48077079e 0x14b4293854907da 0xf3a03bc5290a56) (w 0x22dc1b88581056a 0x10641bd849d0452 0x6140dc81df092a 0x9bc230805d00ee))) (q (q (w 0x161c0fa85910fa2 0x1cd42a3857f0b4e 0x19bc22f82c70b7e 0x181c20484c708f2) (w 0x1de30686090c1e 0x18f435783f904dd 0xee41da812d0c86 0x11e43e883e1096e)) (q (w 0xf0c3cd80e90c92 0x16c42c3864b043e 0xb1c2df853f0b4e 0x5c01d800700ee) (w 0x1df419886ae80ef 0x1f44137822101d2 0x161c2c882950b66 0x117c29f85a70b62)))) (q (q (q (w 0x16fc39a821f0786 0x18cc31d8479058e 0x1b2c31a86050c72 0x1c01d801700ee) (w 0x182a00bc64b0996 0x5c01dc6490106 0xafc28485e6802f 0x17ac472812a80ef)) (q (w 0x119c0eb81e70176 0xd2c13683bf0672 0x184054839f061a 0x115440983a50566) (w 0x1dc3108369117e 0x15ec29f807f070e 0x19bc2b784e7058e 0x182c32484c70a46))) (q (q (w 0x19cc00b843500f2 0x1c41ad40778c96 0x74c0c680f880ff 0x20e03880d90f86) (w 0x21e47280d901f1 0x5ec3c580450b81 0x239406c87c303ae 0x2ee0eb867c808b)) (w 0x364043818d03a9 0x1d3403088770bd6 0x19bc27380ad004e 0x31e03b8017010f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(1,14161666199),(2,117661637238967),(3,16644890810),(6,14429937778),(11,16644522099),(12,517967289569181783),(17,4206321569051259297814),(20,34760196392142990039506970),(21,9664061455),(22,927841588460568591),(26,2877899250978227609610),(28,16711803063),(29,16644522109),(31,1121524412870746278),(32,385041),(34,64986515100829703528210458),(35,10552672637127211581527),(36,68010157995617108115374222),(37,118211594543287),(38,792727002435403815),(39,67707520536673203013124232),(40,9298212957728677969974),(42,1585335794821357645),(43,6107512851),(45,136901748514997),(47,66498742345067553988231308),(49,15975704552955713871886),(50,12148154512),(51,1585403414786572375),(57,842270990544461847),(58,8302021239699286474866),(59,136351925108763),(62,1842129483596013582),(63,986406528176308338),(64,9297861632971774312462),(65,968374536943812722),(67,113261979516954),(70,3320675157441081655306),(72,71032472535644281364398194),(74,986354845357891606),(76,53331616178190),(77,68725986533402),(78,102265051308050),(79,4612122917624323989530),(80,1121523315238363340),(81,9298276030116714438770),(82,977399330868158510),(83,118211392954518),(85,19193348118),(86,19193348110),(87,1058472918575366190),(88,104584702257691367991533587),(89,136354945843246),(90,16644907145),(91,981851246938562647),(92,222104838832168),(93,824191721117523994),(98,238050106343479),(99,1117005969769291900),(106,1116995523670302840),(112,12550856879),(114,127008761372879),(115,108816532174561988473061446),(117,990912328639135900),(119,581898317464849825274986209434),(120,15054128499941815476300),(121,127006882013353),(122,842273745968218226),(124,833264898855452814),(127,32438814629902),(128,118211393020046),(129,15054128499943426236495),(133,1450044),(134,7342497225312352008643822783447050),(137,102815948431406),(141,1053969320290738291),(142,1441184319304695835),(143,1053944579131490446),(144,12987070844371909402653),(146,238047489024014),(147,8486511193478528688150),(149,16644489273),(151,224306882371663),(152,8080619713538214715406),(154,1040449723704926350),(155,1058470170803470504),(158,1135036313881764015),(160,9298217483319410770074),(166,12214525966),(175,968390482211733654),(181,1139544861982818365),(182,708128906512173554241028407314),(183,1918682085339255078928),(196,4206249493862954754095),(197,1058472919313989746),(198,100617462112370),(199,102816485367922),(200,13825851407),(201,9335115470120399896733),(202,6936818044912748806259),(203,5838921742),(209,1058448728716075162),(210,1711543788650594357),(211,136351656640535),(213,1017933926738837618),(214,103372308143959300899389462),(216,8338914727845095194738),(217,58830449360938),(218,102816619053134),(219,7859263338288086687922),(221,12323479003402854776846),(229,828762947891413043),(230,1135036313882026191),(232,14362787866),(240,11437526317883373985814),(249,136901748514988),(250,3449203),(251,4243215061047036272719),(253,9150427329908933083256),(254,11437499269896189689875),(256,9297996768449326186510),(262,224853617942575),(283,1548336),(284,1135011021960126620),(285,8744810645413869043827),(289,8634116677870652891278),(290,123159329751184),(291,120410953392282),(292,1058448727105191982),(295,579421831557904821954267439158),(299,307038449514705753353537241116),(303,118761685852343),(311,113652235457531251960594505),(312,886401339703391376240919511078),(315,986402131404865678),(316,127008157278374),(318,127007083249801),(320,1288074028951101466),(321,614088687937914312288799735923),(323,5301985306),(326,57495885442121480643095490469447647250),(328,9298140911130561077274),(330,491576),(331,9298212975316904370255),(332,3911115109379363454986),(338,8634062632476034154611),(342,127008761372855),(344,1040449723436286066),(347,11812593815),(349,3221610510),(350,113813212414094),(351,120410953375858),(352,129207784546474),(353,136354945687598),(355,413),(356,134155586912370),(360,128650578813027),(361,1441281085924638766),(362,12322906976431257542726),(363,21944745994),(364,12322888959833724805134),(365,1504245711217672206),(366,486447589735653418),(367,15034138830),(368,14497276047),(369,1062978719843836079),(375,134154512908402),(378,15705333875),(379,124808731189362),(380,139104664330354),(382,16644489276),(383,972895723186774042),(385,450574),(387,1139531114798727325),(389,16644489263),(391,3357699280217553043466),(393,120410819158130),(395,58830448975883),(396,134704335839346),(397,409856156681756699),(398,34760380886610822994444310),(400,15436898419),(401,842268248410013742),(402,708177873468824838309864767575),(404,1121523314097201198),(405,981902930159788147),(406,1139534964968824946),(407,69521277921717156292714518),(410,8389091383),(411,118211392749710),(416,10552596058884471709742),(417,175933269409838),(418,1121520566727778418),(420,1121520566459342962),(421,1540279456911474758),(423,11678121998),(425,7018421895296153359916521843515418),(426,21476286524),(431,614087780320775510529334239254),(442,1585333595798102089),(443,118761685901495),(446,136903762043084),(448,29058629680),(449,127008090284215),(452,1121520564580032626),(453,1558296054712647754),(455,127005874577434),(456,1490967),(457,1040449725315604622),(465,120411020517490),(470,138546586230899),(473,130870426222777471116697629),(475,1837521980522823709),(484,139103053766856),(485,121510733349021),(486,986406529787338927),(487,6510313552),(490,1121511768487010418),(492,5301985302),(494,986407080079573106),(498,463901001343385614),(504,1017933376915914866),(506,111834936590387714158649394),(510,119861197004915),(519,127008761389254),(520,6936818041063652671602),(524,13208413748962376736809),(529,842273747041992818),(530,1058473471284396146),(531,842273197286178931),(532,981904030208155763),(542,126457662332999),(543,6107389966),(545,986405979695562867),(549,4575283464424284061736),(550,9335110971468507898056),(552,157244524519450),(554,1585333595798208599),(556,968376186748395635),(559,63779392733266),(564,3547423),(567,16644489264),(568,8634062633025789968498),(570,517973337956999210),(582,7261399774850182154168361883631654),(586,175929981108279),(596,968388282987135121),(602,103915929870504),(608,1585333595798167632),(611,432),(616,26105495562),(619,26642366474),(620,213308745809960),(621,34456636623030742931537938),(622,27179237386),(623,27447672842),(624,224853617901608),(625,3449143),(626,3481903),(627,3514655),(635,113811266068646),(643,11142297321521979711530),(644,1139531116342124698),(647,213310893555784),(648,3186983),(655,1860211501533888559),(657,3547439),(659,3186995),(666,3547447),(668,32989308665882),(670,136355885244595),(675,3547457),(678,157236001693722),(679,68725987041360),(688,3514703),(695,3514711),(697,3416411),(698,3514715),(700,481935743771099215),(703,3514721),(707,3449191),(708,3481959),(710,103916399558813),(713,3481963),(715,517972787932512298),(716,213858702778378),(722,96768164479022),(724,1121499123901980838),(726,222654258888719),(729,563016481593065532),(730,1842129483595890698),(732,491568),(733,1044962120432017583),(734,424),(735,420),(737,4243215057748501389391),(738,224858516987944),(751,9298140911124588765262),(760,14362787863),(782,1139531116678127770),(783,8523413677836462317741),(790,175938773155888),(807,123159127916625),(809,127005405601937),(810,1040449725315334286),(812,1058466322848489614),(813,3383583),(816,8389001245),(819,1058459725644046478),(823,428),(825,2072672),(826,127558852731055),(827,136901748514985),(829,180238),(839,517972787932479526),(844,92487031332919954129707026),(845,116562259992721),(846,127558852591791),(847,1013423728900579470),(848,1040432681274704047),(852,1044962122311065775),(853,3416379),(854,1058469621718966414),(856,1013431426891784399),(857,1139531116141191322),(863,463901001410535438),(865,1139531116342493384),(867,1040432130981970062),(868,1504245711217672239),(871,127007553347726),(872,1053962723422486682),(876,102816753819802),(878,1139531115805499549),(880,13872496542212319518776),(882,13651153631026661179442),(883,1058466322848465038),(884,96218677321870),(886,9664077871),(891,1058469622188712090),(895,118211594494102),(898,123709622509772),(903,1139539913039519898),(904,1058466323519627465),(906,1139531114798792861),(910,8120623152),(911,175930249510941),(915,1040449725517127830),(916,12765709902292852490266),(922,416),(924,68725987041368),(925,30790016974870),(926,14497276114),(927,13960339658),(930,986407080080007323),(934,213014),(936,127008761372847),(937,127008761307311),(938,129206576603341),(940,1396163716999209010),(947,1135036313881903306),(957,130305953980587),(960,9335106446426121814170),(961,113811266068649),(965,458800),(969,120960977158219),(971,1540294300318351379),(976,109412029908202684592807978),(978,98967926169768),(981,76473708738656327737770163),(983,157236001693710),(997,8375664079363223412878),(998,1585320401255915597),(999,27448008731),(1000,175930250043445),(1001,213308745850927),(1002,27179835419),(1003,222104838873135),(1004,102816485294234),(1005,990912328639144093),(1007,126456051392551),(1008,1058449279075868826),(1010,109413152407694),(1011,53332488609809),(1013,8670987648019868377263),(1018,118761685827751),(1019,12323460982407812431886),(1026,1666447868322136114),(1035,1135030261869445181),(1036,12483526683),(1038,5301780497),(1039,20065697802),(1040,11812593834),(1048,113256207884305),(1051,127008761053359),(1052,96768768680081),(1053,138550679928855),(1055,1121523315976298665),(1056,1121524412602171542),(1060,136354474958935),(1064,130307833036971),(1065,120410617364573),(1066,1058466322848104590),(1067,96768767614991),(1071,120410617364555),(1076,990912328102273181),(1077,6899906535768945041562),(1079,127558852731046),(1080,1040432681274720431),(1083,13824811023),(1084,1053956124741918895),(1089,287),(1091,747805852612901954708832616486),(1092,14316384944987262648380),(1094,127007553347729),(1100,14020088509750865256508),(1101,113811198918822),(1102,481918149437284378),(1103,157235464757270),(1105,157235464552465),(1107,1116992772810154000),(1108,9298140877039728304144),(1109,16912711741),(1111,981902378725490711),(1114,175938773155896),(1117,27447713802),(1120,138548934877277),(1121,1053962173465026702),(1124,9150625516333104226454),(1126,14905446625006609326090),(1127,8080516178031825715357),(1129,47834259308566),(1131,891791900586811473),(1133,3431468238265322266634),(1136,481917599077490714),(1137,1053962173465280654),(1142,1139513521673158810),(1151,1837521980254511180),(1152,68725986951197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2534327,get4 s2534327 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2534327 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17ea064c3910e99 0x322065c6210a9a 0x14e2063c077018e 0xb240bd843702d6) (w 0x92c18682f905de 0xb9c126825b0696 0xe9417587550e7e 0x18841b484550982)) (q (w 0x15bc163857b0202 0x18419b40d98cde 0x139c05680270e9a 0x238432140e38cde) (w 0x17ac07183f102f6 0x9c06c83ff10f2 0x31c33784e7015a 0x1c00b860b0c92))) (q (q (w 0x17aa06cc67300ee 0x18418580a7814e 0x1dc06c874d018e 0x19bc27380770196) (w 0x40414840c781b2 0x1d3403080450bd6 0x1140238620808b 0x139c318843f004e)) (q (w 0x31c03b860b0cde 0x1dc063874d1076 0x22742958698808b 0x642023c5ad11c2) (w 0x139c05680270106 0x20e15f804b0cde 0xc3435688490695 0x1b9c361824d0122)))) (q (q (q (w 0x19bc2b782a10cb2 0x190a048c621004e 0x24443c85eb008e 0x20c310806d010e) (w 0x19bc3a684e7015a 0x5c305864b0372 0x57a023c04500ee 0x3ac14f84370326)) (q (w 0xffc1e486c3042e 0x6c41ee86ff092a 0x69c2f882bf0bf6 0xb1c29f8017008a) (w 0x1c023874d00c2 0x11c3a6883b00ee 0xdc2f5400780ee 0xde05d8294802f))) (q (q (w 0xeac39c836105fd 0xaac00e8298808b 0x136a023c2d905b6 0x138c114805903c2) (w 0x1662df82950e76 0xa32003c03b000d 0x139c2e182510162 0x19bc2ba856f0ac2)) (q (w 0x1b626480068077 0x192a03bc1cb0405 0x182c30b808b013e 0x18dc00384c90c56) (w 0x21e06f886e8107 0x22e1d283cb0401 0x20640c88c10101 0x13fc35584ab00ed))))) (q (q (q (q (w 0x1c403c8383015a 0x10ac045808101de 0x1de325821f083e 0x9c01981350bd5) (w 0x1c156840d00ee 0x206013813080ef 0x1b43058077010d 0xbd415640778106)) (q (w 0x1de30b82df00ee 0x10940c5800f1081 0x193c040400f81be 0x187c0b886c705ee) (w 0x21c40c680c10f4a 0x20621084a70d42 0x2042dd800b023d 0x6e4028800f01b6))) (q (q (w 0x1dc003806d001e 0x7da007c6170106 0x59408e405191fe 0xcc14380ff02ce) (w 0xb1c29f84590bd6 0x1f3c02840778c16 0x19bc2738099015a 0x25c17682568103)) (q (w 0x9443cb809d00a2 0x142045c66f0ade 0xc426f808b00aa 0x15ec12887970102) (w 0x18f4337856f058e 0xe1c30580770c42 0xc630b800f0106 0x87c03f8079006d)))) (q (q (q (w 0xc4264860b0c96 0x8a01bc0070106 0xdc310863d00d2 0x20c018800f070e) (w 0x192a007c6370c2e 0x17ec30584c9066a 0x1e4a007c007001e 0x93412e86c90792)) (q (w 0xde03c81d08063 0x165a03bc7e505d1 0x215c0e2407f8516 0x2062df84e30cf6) (w 0x94a028c5b500a1 0x20e037806b05ae 0x6c09184dd1199 0x1ac05483e50d7e))) (q (q (w 0xc3442f81b28117 0x2462df81f508ca 0x17aa04ec0cf0bd5 0xf42f5409f8232) (w 0x2c606e85ea807b 0x17aa05dc0d10bd5 0x5642f540c78d3a 0x33e0b085ea8197)) (q (w 0x17aa068c0db0bd5 0x54c2f540d982aa 0x34e06985ea81b7 0x17aa06ec1730bd5) (w 0x1f2c2f540e38dd2 0x3ae0a1878081d3 0x17aa076c8210bd5 0xadc2f540ef8fd6)))))) (q (q (q (q (q (w 0x3f635485ea81ef 0x17aa07fc89b0bd5 0x20fc2f541018822 0x43e3a885ea8213) (w 0x17aa08ac6530bd5 0x1f842f541198cea 0x47e0d185ea823b 0x17aa070c0e10bd5)) (q (w 0xf342f5412985c6 0x4c63c185ea825b 0x17aa099c8390bd5 0x4f42f54135906e) (w 0x4f627b85ea8277 0x17aa09fc1fb0bd5 0x1d4c2f540d581aa 0x50e0a1834e828b))) (q (q (w 0x17aa07cc0f90bd5 0x2042f54149864a 0x1de03b85ea8103 0x8a0a5c1630b49) (w 0xdf41ac402380de 0x29c132812d0006 0x54e168863c825b 0x28613182bd0141)) (q (w 0x182c19a806d0c95 0x556266800680db 0x41e08381650a0d 0x8f43c582250919) (w 0x16fc2c382c70a7e 0x5660ed827082af 0x1a036c06d0bf5 0x554007806d0072)))) (q (q (q (w 0xb4a007c1f9000f 0x1c163853f0256 0xa8401e807680db 0x1a0aac007013e) (w 0x56e03680e181c2 0x2410b810b0195 0x1c04f8249023a 0x179c330864a8013)) (q (w 0x24076808f02c6 0x1c0ad84c9013e 0xabc111844a8013 0x11d424a82270366) (w 0x179c32181530832 0x14fc2fd863d0c92 0x42e2de8589058e 0x1acc29e823b0989))) (q (q (w 0x8d438a83d10a12 0x11ba0adc007011e 0x56c085415d82c6 0x56e0828009095e) (w 0xf44284877b0f55 0x23c11a86dd0e2a 0x56c085815f800e 0x56e0828009095e)) (q (w 0x14fc0ad812b0685 0x1a0adc4cf058e 0x13240ad4161884e 0x18f403f844282d3) (w 0x414047812d00ff 0xfe4320416b800e 0x222403d84d082e3 0x2304455809b062e))))) (q (q (q (q (w 0x14fc32581530bce 0x190c0b582c70b62 0x18dc0b4815b0012 0x5ae0c7800680f7) (w 0x1a0b9c22d000d 0x27c0034117822e 0x23e0478006813f 0x1a0bac20b000d)) (q (w 0x84c00341778422 0x606107800682ff 0x1a0c3c235000d 0x3c088418b842a) (w 0x61600781848223 0x1a089c113000d 0x3a4003418d8412 0x5060a0800681d3))) (q (q (w 0x1a0c7c389000d 0x3bc00340eb81d6 0x646191800681df 0x1a0c9c7db000d) (w 0x1b64003419b860e 0x6864358006833f 0x1a0d1c00f110d 0x3c04641a787aa)) (q (w 0x4060808006811b 0x1a0d4c869000d 0x65400341af8846 0x47608e8006832b) (w 0x1a08fc11f000d 0x163400341b1919e 0x4a60948006838f 0x1a0dac1b5000d)))) (q (q (q (w 0x19dc00341c98e2a 0x74e00783b28397 0x1a0efc5a9000d 0x3c00040f581ea) (w 0x4ee09d80068003 0x1a01fc03f000d 0x3c0b64005800a 0x4fe09f800682db)) (q (w 0x1a0f0c7d9000d 0x16c00340d581aa 0x2be057800680b7 0x6220f1c1f3000d) (w 0x23b40034189801e 0x7ae1a0800683cb 0x432006c00d000d 0x1cc003410d801e))) (q (q (w 0x1660078058800f 0x190a007c00f0115 0x23414040738012 0x2441d28183079e) (w 0xe1c04b808f0352 0xa4c14584c708d2 0x76c0b7408b8366 0x18b438f81a50fce)) (q (w 0x111c04585e71182 0x18f4325815308ea 0x16c429f85fb0c2e 0x1cc0b48637058e) (w 0x1ce03d81050012 0x7840c880e30181 0x1ebc03c802700f7 0x2362fd808b8a9a))))))) (q (q (q (q (q (q (w 0x18dc325809b0bcd 0x13240b08079011e 0x1312039c15b00e6 0x1acc28488510632) (w 0x23c0c381c907a2 0x179c0e98620812f 0x25c2fd800d0256 0x25e0048073098e)) (q (w 0x17f42ff81210bb9 0x1534037805881c7 0x18f4324864b0256 0x16626384690bf6) (w 0xf3a04bc097099d 0x4c46b800310a6 0x9dc14d824b04b6 0x3741a280370c6e))) (q (q (w 0x4b409880bb01f6 0x25c0c780c1007a 0x44c039800907fe 0x6ac0ba8470806f) (w 0x18dc04a835e812f 0x18841c385fb00de 0x2ee06e8132812b 0x1b44186843d11a5)) (q (w 0x11a4037854d00f2 0x25c31085fb098e 0x1cc004803707fe 0xcb405283a2806f) (w 0x131c234808c812f 0xffc04b808d8c42 0x25e01b80730012 0x23c06ec03d00f5)))) (q (q (q (w 0x17d2071c08b01c6 0x28c31080e30116 0xb1c263857b08d2 0xdc039800907fe) (w 0x4b40464009812e 0x252004c0370012 0x24039800d0992 0x136013804c8117)) (q (w 0x712046c0730019 0x11a403787af009a 0x85c1aa404d8a6a 0x25402685fa812b) (w 0x1360bb818b02f6 0x15342ff809b0bb9 0x13403c808f012b 0x11a4163853f0c42))) (q (q (w 0x8c309404d898e 0xe1c02685f50c66 0x24045808d0c42 0x260708073006e) (w 0x131c23480270159 0x7c404e81de8047 0x1360378080806f 0x205c26384690129)) (q (w 0x4a2039c4c70702 0x206190811d0986 0x22e01e88c30279 0x2060ae80090102) (w 0x23625781870215 0x136310804d0bf5 0x4600884290fe9 0x5ec02683fd0b4a))))) (q (q (q (q (w 0x3bc082808d0302 0x57400480810642 0x85c095823c809b 0x131c2a3804d02ee) (w 0x20624a85fa809b 0x1882026c04d099d 0x17ec095800d018a 0x22a026c04d098e)) (q (w 0x27c2fd871d02c6 0x1c126868e8117 0x17f4322874d11c6 0x2404580d50c7e) (w 0x27c026817500f2 0x17ec0068450800f 0x131c23480790117 0x230a003c007009a))) (q (q (w 0x1b407680ff01b6 0x185a003c0070012 0x190c31e862b0f42 0x164c082809f00db) (w 0x23600380090b7a 0x18840138011019d 0x131c2348353015a 0x23403c866f0aea)) (q (w 0x134003832101de 0x11a404540078012 0x13403c8007098e 0x234c18a862a800f) (w 0x9c471824d0023 0x131c234806f0f5e 0x22e2648006809b 0x20c046c58b01cd)))) (q (q (q (w 0x93404640838b32 0x19ec01388e309a2 0x153c39c82730106 0x18f42fd81530c96) (w 0xb3424b80850112 0xc8409d85bd0b12 0x11441d40838c56 0x131c23480830156)) (q (w 0x1342fd40838c56 0xc8409d80830c42 0x13604580070012 0x22bc14587290291) (w 0x9c19b80770c42 0x15cc2348061015a 0x27c39a84c70e9a 0x2404f80dd00f2))) (q (q (w 0x29439e40778116 0x20e1a480a70006 0xa9c46982a9061d 0x9c47182e5049a) (w 0x131c234806f0f5e 0xd9c2fd854d0112 0x192c2a7873905d6 0x188426384690c56)) (q (w 0x13403b83ff0106 0x1e04580070012 0x54c30b810d0c85 0x4ec02280850112) (w 0x1162de85930642 0x2241c582cf0069 0xd4c18a87af010a 0xeac41880450c42)))))) (q (q (q (q (q (w 0x15d4325862b0a9e 0x131c33785fb08d2 0x3401ac3210276 0x116004808b000e) (w 0x114310888303d5 0xcbc30840458bf6 0xeac1878578809b 0x185c32586430f9a)) (q (w 0x49c00a8367009a 0x18842a6806f0f5e 0xb1c234857b001a 0xd402285fb098e) (w 0x18dc004808b000e 0x261b48018800f 0x77a003c0e1000d 0x44c06c80c103de))) (q (q (w 0x1ac41cf4015806e 0x6613282e70092 0x41400c807f0c85 0x1c0aa803d02c2) (w 0x24437281708033 0x20410b818102f6 0xb1c29f86430c92 0xc3426585bf03ea)) (q (w 0x584082809f0da2 0x1d200cc0070032 0x16201ac007057e 0x6401a86210996) (w 0x132c09d4019800e 0x132c00340358642 0x18842f881ac808b 0xf4471824d04ca)))) (q (q (q (w 0x6401a866f0ade 0x4140364049800e 0x12401a85bd0b26 0xfd200cc0070032) (w 0x20410b817f02f6 0x7d4163853f027e 0xd400c84cb0b7e 0x5343104019800e)) (q (w 0x12600c800c806b 0x6402480590c41 0x1e40644019808a 0x2ec06040198032) (w 0x133400c40458226 0x52a003c0e1000e 0x1a00cc5b9004e 0xbf2024c2f50166))) (q (q (w 0x122026c181042e 0x3cc07b4049813e 0x229a02cc2b104d2 0x2a43ac8617103a) (w 0x131c01a8535005a 0x11402c862103a2 0x1240b581010586 0x1340bd8007031a)) (q (w 0x85c04080d4805b 0x151c016817700f6 0x43c152402d898e 0x11604f82f5000e) (w 0x1262ff824f0bdd 0x18405680270025 0x2d4337874d09ce 0x1e4058811904d2))))) (q (q (q (q (w 0x1e40e88007005a 0x8c067402d805a 0x384016404d8162 0x2a40ed81c0805b) (w 0x1f542bc845d0172 0x111c0dd80290756 0xa3c0d982dd05aa 0x190c30b864b0c56)) (q (w 0x18dc2b085350bf6 0x27c082866f098e 0x12403780108053 0x10540228621049a) (w 0x13240588145021e 0x27c17a8007005a 0x18840b180728023 0x1324047810f026a))) (q (q (w 0x133403c809f05ea 0x4601680070022 0x51420a824d0051 0x3040cc84c90162) (w 0x44c04f82f50212 0xb400384cd0022 0x19409c81948023 0x5c005832902f2)) (q (w 0x4405880cf0196 0x532008c02d000e 0xbdc0c082170032 0x228c45440178c42) (w 0xf3c273806f0bbe 0x193c31b866f0bf6 0x6400b86d08033 0x99c05d82690c42)))) (q (q (q (w 0x304084832901a6 0xb426684c90226 0x5e0038011015e 0x2c06583290969) (w 0x5c0bb807b0162 0x74200bc007005a 0xb4194807904c6 0x23c0394029800e)) (q (w 0x3a431081630032 0xa400580bb04d2 0x44c06081090652 0x1c01684cd0992) (w 0x1e4026801700f2 0x19200bc007002e 0x1b3c00180130086 0x2c4133803d027a))) (q (q (w 0x4e11b81008007 0x31c25282e10069 0x58c07480270016 0x1c05e81e10026) (w 0x440168017031e 0x17ec0eb80c48017 0x188419381b7098e 0x5ac0b9808f001a)) (q (w 0xb400b81a70016 0x1cc31040138022 0x9f413c82888033 0xb2c125841f04c2) (w 0x58c08a82450042 0xc4c1cc83950032 0xc0098093057e 0x133400580790162)))))))) (q (q (q (q (q (q (w 0x5c05f8453034e 0x44057802d0992 0x68411c4003800e 0x3f2005c11f023a) (w 0x32c00582f5007e 0x540d784c9006e 0x3440ef81ef01f2 0x2e0018007005a)) (q (w 0x3e400580790045 0x34401681df03de 0xc2c001c0070006 0x19ec00780ac800f) (w 0x3e26480068017 0x460be81d9037d 0x1f5c2dc82290345 0x15c26b85ad0a36))) (q (q (w 0x199c31587670516 0x9c43b802f039a 0x1754325842b0016 0x2e2de84e50082) (w 0x190c083815902ad 0x138c008800b02a6 0x16fc27384e50b12 0x192c3ef866f0b7a)) (q (w 0xc8400785fb0c7a 0x1e00384970006 0x16cc25b82b911b5 0xc5c02e8001033a) (w 0x16c433784e7015a 0x9bc2df81f508c2 0xb1c2d385bd0b12 0x6c40f81108003)))) (q (q (q (w 0x4603581fc8017 0x18431086550c2d 0xcc013874d0a9a 0x70a009c4c708d2) (w 0xc40dd4015828e 0x188200bc003049a 0x14d400a4019832e 0x560ee84c708de)) (q (w 0x53c0a881230015 0xc43b83028017 0x11940de800a8037 0x39439383f7061a) (w 0x1ac03780ad0c42 0x139c29181f500c2 0x19bc26385bf0cf6 0x62005c42b0006))) (q (q (w 0x2e00582f501ca 0x6c00180a10029 0x18da00ac027000e 0x18ac185831d099a) (w 0x2a442a80150c42 0x1014001801300f2 0x6c0058027059a 0x440b64015800e)) (q (w 0xbac06186371202 0x99c44684150d3e 0x14d433784e7070e 0x2a40158243098e) (w 0xbd407280130c42 0xc0058027002a 0x1c007801b0c96 0xa0c04340078bf6))))) (q (q (q (q (w 0x2e06f80710706 0x1882007c15f0335 0xeda008c4c90016 0x192403e806706ea) (w 0x4443b86170c6e 0xc33784e70afe 0x1c264800f0bce 0x1c264800a8023)) (q (w 0x18dc05b86488027 0x132400880130c42 0x37c01f80868023 0x1c00884cf05be) (w 0x7c406b81de8023 0x131c03183d88027 0x133400540158066 0x21dc034867a8017))) (q (q (w 0x44001800b0c42 0x45c060400b800e 0x7540c5819f01ae 0x1f4418d4011839e) (w 0x192c324862b0033 0x131c2a38015071e 0xdf43a282a2802b 0x4dc08b81410582)) (q (w 0x13240e5805b03c6 0x6e003800b0642 0x97c13f8285009d 0x1874387824b004a) (w 0x137c097400f801e 0x792010c0530112 0x84315800f022e 0xa1c0a1816300f2)))) (q (q (q (w 0x185c31b867b0576 0x6c001800710ee 0x1f441068102801f 0x18dc32482bb0043) (w 0x151c43b86170c96 0x3c33784c70afe 0x132c007c0030036 0x1c1412f824a8037)) (q (w 0x2b403c86f7048e 0x3c33784e710ee 0xaea011c003000e 0x192431580ad0032) (w 0x151c01188770c96 0x6c33784c709ce 0x3e001800f099a 0x264056801d00a1))) (q (q (w 0x18dc310863d0fee 0x139c2b088770c2e 0x3c00580030cde 0x10f40234019899a) (w 0x1924310863d0076 0xcc1ec828700a6 0x6430b866f0ac2 0x2c2158003001e)) (q (w 0x5c207835c8017 0x19ec030856105ea 0xc337828700f2 0xa94315400f8c2e) (w 0x18dc00786210012 0x185c14380790c92 0xdc437040098006 0x134426c850f03ce)))))) (q (q (q (q (q (w 0xdd40048153062e 0x169c0b2816700a6 0x26433d82870afe 0x192433782c70576) (w 0x185c31b86430992 0x26005800310ee 0x17a007c0f10c6d 0x64c0e3801f063e)) (q (w 0x30425c83a51182 0x3c270819908fe 0x14fc32d80ad00f2 0x5943768013047a) (w 0x1542db800302ce 0x5e32586370b06 0x3e31b8055001d 0x5c23f88990c55))) (q (q (w 0x16dc00785c509c2 0x59431b864b0b06 0x54200bc00302ce 0x6e40d88105019a) (w 0x643ea862a8033 0x8943eb87d30a22 0x11a411e88b5015a 0x185c00b85470a46)) (q (w 0x59c00984050c96 0x37c0ef40138006 0x1712009c01303ae 0x14fc11f824103d2) (w 0x4942c1800f0a3e 0x192c30b80030026 0xa1c03c82a4801f 0x4e30b8621052e)))) (q (q (q (w 0x15fc18b88bb01e1 0x19bc04c867b050e 0x185c001800f02a6 0x3e32186370c96) (w 0xaec2a3857f0041 0x3c32484c70cde 0x185c32586370026 0xc003800910ee)) (q (w 0x1b4400a40098016 0x149c0c286e5061a 0x132c32587d10fa6 0x151c0fa807900a6) (w 0x16fc15d867b050e 0x6e42668649098e 0x117a007c6170006 0x132c1d6864b0002))) (q (q (w 0x54c31e84cd0c92 0x2443b8643001e 0x2c00180070372 0x2600380390003) (w 0x1c9c1fb817b1009 0x1e400288c90022 0x139c0fa8061015a 0x2433785bf0cf6)) (q (w 0x12005c001000e 0x1c00580270726 0x1c000811b0002 0x1c4422681cc8017) (w 0x12c1bb832b063e 0x3aa007c321000a 0x12a41d6817b0732 0x54c34d845f08ca))))) (q (q (w 0xcec02086490baa 0x12c1bb832b061a 0x16fc0fa800f000a 0x1c00080030016) (w 0x1e407a40018012 0xc44f80ad00c2 0xc0198001036a 0x164418001036a)) (q (w 0x17c430b83d90005 0x26000800c800f 0x622002c005000e 0x17ec001800103ba) (w 0xb340da80090c42 0x1000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h67 h69 h76 h79 h95 h96 h97 h120 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u16 := (R u32 (R u15 (R u12 Z783 12) 15) 32)
  have good : Claims4 f s2534327 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4053⟩,⟨(R u15 Z622 15),(R u98 Z1837 98),Z2977,(R u15 Z622 15)⟩,⟨(R u82 Z1012 82),Z2042,Z3463,(R u82 Z1012 82)⟩,⟨Z1248,Z2255,Z3763,Z1248⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1509,Z2682,(R (R Z4120 u56 56) u120 120)⟩,⟨Z719,Z1892,(R (R Z3096 u59 59) u64 64),Z719⟩,⟨Z1076,Z2093,Z3540,Z1076⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3840,(R u18 Z1299 18)⟩⟩,⟨⟨Z395,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2752 u119 119) u125 125),Z4157⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R u128 Z3216 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3615,(R u82 Z1120 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2356,Z3884,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z512,(R u67 Z1782 67),(R (R Z2934 u59 59) u61 61),Z512⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3328,Z970⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3686,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1403,(R u63 (R u15 Z2398 15) 63),Z3951,Z1403⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1478,(R (R Z2616 u55 55) u59 59),Z4060⟩,⟨(R u15 Z633 15),Z1850,Z2994,(R u15 Z633 15)⟩,⟨Z1038,(R Z2062 u120 120),Z3488,Z1038⟩,⟨(R Z1260 u17 17),Z2283,Z3789,(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1515 32),(R (R Z2699 u114 114) u120 120),Z4127⟩,⟨(R u15 Z735 15),Z1905,(R u128 Z3116 128),(R u15 Z735 15)⟩,⟨(R u18 Z1087 18),(R (R Z2114 u73 73) u97 97),Z3559,(R u18 Z1087 18)⟩,⟨(R u18 Z1306 18),Z2331,Z3860,(R u18 Z1306 18)⟩⟩,⟨⟨Z402,(R u98 Z1739 98),(R (R Z2776 u50 50) u56 56),(R (R Z4163 u56 56) u120 120)⟩,⟨Z935,(R u98 Z1944 98),(R u128 (R u127 Z3291 127) 128),Z935⟩,⟨Z1141,Z2170,Z3620,Z1141⟩,⟨Z1381,Z2361,Z3901,Z1381⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R u67 Z1792 67),Z2947,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3339,(R u18 Z981 18)⟩,⟨(R u32 Z1190 32),Z2229,Z3706,(R u32 Z1190 32)⟩,⟨(R u32 (R u12 Z1411 12) 32),(R (R Z2458 u16 16) u64 64),Z3960,(R u32 (R u12 Z1411 12) 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4104⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1867,(R Z3015 u114 114),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R Z1048 u17 17),Z2067,Z3495,(R Z1048 u17 17)⟩,⟨Z1274,(R Z2302 u61 61),Z3803,Z1274⟩⟩,⟨⟨(R u15 Z315 15),Z1534,(R (R Z2722 u55 55) u61 61),Z4132⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1912 34),Z3194,(R (R u15 Z750 15) u31 31)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3575,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),Z2337,Z3873,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1763,(R (R Z2800 u114 114) u120 120),Z4167⟩,⟨(R u67 Z949 67),Z1965,Z3317,(R u67 Z949 67)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3641,(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1391 u123 123),Z2365,Z3912,(R Z1391 u123 123)⟩⟩,⟨⟨(R u67 Z558 67),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R u67 Z558 67)⟩,⟨(R u18 Z985 18),Z2016,Z3434,(R u18 Z985 18)⟩,⟨Z1211,Z2235,Z3733,Z1211⟩,⟨Z1429,(R u128 Z2475 128),Z4039,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u32 Z1501 32),Z2656,Z4112⟩,⟨Z690,(R Z1877 u33 33),Z3087,Z690⟩,⟨Z1064,Z2080,Z3505,Z1064⟩,⟨Z1288,Z2320,Z3823,Z1288⟩⟩,⟨⟨(R u67 Z333 67),(R Z1552 u96 96),Z2736,Z4139⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3591,(R u82 Z1113 82)⟩,⟨Z1341,Z2343,Z3880,Z1341⟩⟩,⟨⟨(R u1 Z423 1),Z1778,Z2912,(R u1 Z423 1)⟩,⟨(R u67 Z960 67),(R Z1983 u55 55),Z3323,(R u67 Z960 67)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3665,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1395 32),(R u63 Z2390 63),Z3916,(R u32 Z1395 32)⟩⟩,⟨⟨Z618,(R u98 Z1827 98),Z2966,Z618⟩,⟨(R u82 Z1007 82),Z2029,Z3452,(R u82 Z1007 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u12 Z2242 12),Z3756,(R (R Z1234 u96 96) u120 120)⟩,⟨Z1447,Z2499,Z4045,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4055⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),Z2978,(R u15 Z630 15)⟩,⟨Z1021,Z2044,Z3464,Z1021⟩,⟨Z1251,Z2257,Z3764,Z1251⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1512 32),(R (R Z2694 u114 114) u120 120),Z4122⟩,⟨Z720,(R (R Z1900 u69 69) u97 97),(R u128 Z3110 128),Z720⟩,⟨(R u18 Z1077 18),Z2096,Z3543,(R u18 Z1077 18)⟩,⟨(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3848,(R u18 Z1302 18)⟩⟩,⟨⟨Z398,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,(R (R Z4158 u56 56) u120 120)⟩,⟨Z917,(R u98 Z1938 98),(R u128 Z3218 128),Z917⟩,⟨Z1129,(R u98 Z2154 98),Z3616,Z1129⟩,⟨(R (R Z1366 u31 31) u59 59),Z2357,Z3885,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z1789,(R (R Z2935 u59 59) u61 61),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3333,(R u18 Z971 18)⟩,⟨Z1182,Z2224,Z3688,Z1182⟩,⟨(R u12 Z1404 12),(R u63 Z2399 63),Z3952,(R u12 Z1404 12)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1490,(R (R Z2620 u55 55) u59 59),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u15 Z634 15),Z1852,Z2995,(R u15 Z634 15)⟩,⟨Z1039,(R Z2063 u120 120),Z3489,Z1039⟩,⟨Z1262,(R Z2297 u61 61),Z3793,Z1262⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1516 32),Z2700,(R (R Z4129 u56 56) u120 120)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u34 Z1906 34),Z3117,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u18 Z1088 18),(R (R Z2115 u73 73) u97 97),Z3560,(R u18 Z1088 18)⟩,⟨(R u82 Z1316 82),Z2332,Z3861,(R u82 Z1316 82)⟩⟩,⟨⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2779 u50 50) u56 56),(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z940 u3 3) u17 17),Z1955,(R u128 (R u127 Z3293 127) 128),(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2191 u59 59),Z3632,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1388 u95 95),Z2362,Z3902,(R Z1388 u95 95)⟩⟩,⟨⟨(R u15 Z524 15),Z1799,Z2948,(R u15 Z524 15)⟩,⟨(R u18 Z982 18),Z2011,Z3341,(R u18 Z982 18)⟩,⟨(R u32 Z1196 32),(R u12 Z2230 12),Z3716,(R u32 Z1196 32)⟩,⟨(R u32 Z1412 32),(R (R Z2459 u16 16) u64 64),(R (R Z4030 u56 56) u120 120),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z4105⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1868,(R Z3016 u114 114),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1051,Z2070,Z3496,Z1051⟩,⟨(R (R Z1282 u73 73) u81 81),Z2307,Z3806,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z320 15),Z1535,(R (R Z2724 u55 55) u61 61),Z4135⟩,⟨Z818,(R u34 Z1916 34),Z3195,Z818⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3578,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),Z2339,Z3874,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1768 u3 3) u33 33),(R (R Z2801 u114 114) u120 120),(R u1 Z417 1)⟩,⟨Z950,Z1971,Z3318,Z950⟩,⟨Z1161,Z2198,Z3642,Z1161⟩,⟨(R (R Z1392 u95 95) u123 123),Z2374,Z3913,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z561 u73 73) u76 76) u79 79),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R (R (R Z561 u73 73) u76 76) u79 79)⟩,⟨(R u82 Z997 82),Z2018,Z3437,(R u82 Z997 82)⟩,⟨Z1214,(R u12 Z2236 12),Z3735,Z1214⟩,⟨(R (R Z1443 u76 76) u96 96),(R u128 Z2481 128),Z4040,(R (R Z1443 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1502 32),(R (R Z2670 u50 50) u56 56),Z4113⟩,⟨(R Z694 u16 16),Z1880,(R (R Z3092 u59 59) u64 64),(R Z694 u16 16)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2083,Z3521,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3830,(R u18 Z1290 18)⟩⟩,⟨⟨Z336,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2745,Z4140⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),(R (R Z3201 u61 61) u64 64),(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3596,(R u82 Z1114 82)⟩,⟨Z1349,Z2344,Z3881,Z1349⟩⟩,⟨⟨(R u1 Z424 1),(R u67 Z1779 67),Z2922,(R u1 Z424 1)⟩,⟨Z961,(R Z1984 u55 55),Z3324,Z961⟩,⟨(R Z1178 u119 119),(R (R Z2219 u111 111) u123 123),Z3670,(R Z1178 u119 119)⟩,⟨(R u32 Z1399 32),(R u63 (R u15 Z2392 15) 63),Z3917,(R u32 Z1399 32)⟩⟩,⟨⟨(R u15 Z619 15),(R u98 Z1828 98),Z2968,(R u15 Z619 15)⟩,⟨(R u82 Z1008 82),(R Z2034 u56 56),Z3456,(R u82 Z1008 82)⟩,⟨Z1235,Z2250,Z3758,Z1235⟩,⟨Z1453,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4046 u56 56) u120 120),Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1471 u31 31) u61 61),Z2594,Z4056⟩,⟨(R u15 Z631 15),(R u98 Z1840 98),(R Z2989 u50 50),(R u15 Z631 15)⟩,⟨Z1023,Z2046,Z3465,Z1023⟩,⟨(R Z1256 u17 17),(R Z2275 u76 76),Z3774,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1513 32),(R (R Z2695 u114 114) u120 120),Z4123⟩,⟨Z721,(R (R Z1901 u69 69) u97 97),(R u128 Z3114 128),Z721⟩,⟨(R u18 Z1081 18),Z2102,Z3546,(R u18 Z1081 18)⟩,⟨(R u18 Z1303 18),Z2329,Z3854,(R u18 Z1303 18)⟩⟩,⟨⟨Z399,(R u98 Z1735 98),Z2761,Z4160⟩,⟨Z924,(R u98 Z1942 98),(R Z3228 u125 125),Z924⟩,⟨Z1132,(R u98 Z2157 98),Z3618,Z1132⟩,⟨(R (R Z1367 u31 31) u59 59),Z2358,Z3886,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u12 Z516 12),(R u67 Z1790 67),(R (R Z2938 u59 59) u61 61),(R u12 Z516 12)⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3335,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),Z2226,Z3691,(R u32 Z1184 32)⟩,⟨(R u32 (R u12 Z1406 12) 32),(R u63 (R u15 Z2401 15) 63),Z3955,(R u32 (R u12 Z1406 12) 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1495 u95 95) u125 125),Z2624,Z4063⟩,⟨Z643,Z1854,Z2997,Z643⟩,⟨(R Z1044 u17 17),Z2064,Z3491,(R Z1044 u17 17)⟩,⟨Z1265,(R Z2299 u61 61),Z3794,Z1265⟩⟩,⟨⟨(R u15 Z309 15),Z1532,Z2719,Z4130⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u34 Z1910 34),(R Z3121 u123 123),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u18 Z1089 18),(R (R Z2116 u73 73) u97 97),Z3561,(R u18 Z1089 18)⟩,⟨(R u82 Z1319 82),Z2333,Z3866,(R u82 Z1319 82)⟩⟩,⟨⟨Z404,Z1746,Z2787,Z4165⟩,⟨(R (R Z941 u3 3) u17 17),Z1958,(R u128 (R u127 Z3296 127) 128),(R (R Z941 u3 3) u17 17)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2193 u59 59),Z3635,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2363,Z3907,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z525 15),(R u34 Z1800 34),Z2958,(R u15 Z525 15)⟩,⟨(R u18 Z983 18),Z2013,Z3385,(R u18 Z983 18)⟩,⟨(R u32 Z1199 32),Z2231,Z3719,(R u32 Z1199 32)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R (R Z2460 u16 16) u64 64),Z4034,(R u32 (R u12 Z1413 12) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4108⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1872,(R Z3017 u114 114),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨Z1053,Z2076,Z3498,Z1053⟩,⟨(R (R Z1285 u73 73) u81 81),Z2309,Z3813,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R Z323 u3 3),Z1536,(R (R Z2726 u55 55) u61 61),Z4136⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),(R (R (R Z826 u76 76) u79 79) u96 96)⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),Z3579,(R u82 Z1108 82)⟩,⟨(R u82 Z1329 82),Z2341,Z3875,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1769 u3 3) u33 33),(R (R Z2802 u114 114) u120 120),(R u1 Z420 1)⟩,⟨(R u67 Z951 67),(R Z1979 u55 55),Z3319,(R u67 Z951 67)⟩,⟨Z1167,Z2200,Z3644,Z1167⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2385 63),(R (R Z3914 u56 56) u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R (R u12 Z588 12) u16 16)⟩,⟨(R u82 Z998 82),Z2020,Z3439,(R u82 Z998 82)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2240,Z3739,(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z2483 u111 111),Z4041,(R (R Z1445 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u32 Z1503 32),(R (R Z2673 u50 50) u56 56),Z4114⟩,⟨(R Z695 u16 16),Z1881,(R (R Z3093 u59 59) u64 64),(R Z695 u16 16)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2089 u33 33),Z3524,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),(R Z2324 u111 111),Z3835,(R u18 Z1293 18)⟩⟩,⟨⟨(R u67 Z345 67),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u128 Z3214 128),(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3613,(R u82 Z1115 82)⟩,⟨Z1355,Z2345,Z3882,Z1355⟩⟩,⟨⟨(R u1 Z426 1),Z1780,Z2932,(R u1 Z426 1)⟩,⟨(R u67 Z962 67),Z1985,Z3325,(R u67 Z962 67)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3680,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R u63 Z2394 63),Z3944,(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨(R u15 Z620 15),(R u98 Z1829 98),Z2969,(R u15 Z620 15)⟩,⟨(R u82 Z1009 82),Z2039,Z3460,(R u82 Z1009 82)⟩,⟨Z1239,Z2252,Z3760,Z1239⟩,⟨Z1455,Z2525,Z4048,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z4059⟩,⟨(R u15 Z632 15),(R u98 Z1841 98),(R Z2990 u50 50),(R u15 Z632 15)⟩,⟨Z1027,(R Z2061 u120 120),Z3467,Z1027⟩,⟨(R Z1259 u17 17),Z2276,Z3787,(R Z1259 u17 17)⟩⟩,⟨⟨Z300,(R u32 Z1514 32),(R (R Z2696 u114 114) u120 120),Z4124⟩,⟨Z722,(R (R Z1903 u69 69) u97 97),(R u128 Z3115 128),Z722⟩,⟨(R u18 Z1083 18),(R (R Z2112 u73 73) u97 97),Z3553,(R u18 Z1083 18)⟩,⟨(R u18 Z1305 18),Z2330,Z3858,(R u18 Z1305 18)⟩⟩,⟨⟨Z401,(R u98 Z1736 98),Z2762,(R (R Z4162 u56 56) u120 120)⟩,⟨Z926,(R u98 Z1943 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z926⟩,⟨Z1135,(R u98 Z2161 98),Z3619,Z1135⟩,⟨Z1370,Z2359,Z3896,Z1370⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R u67 Z1791 67),Z2946,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u18 Z974 18),(R (R Z2009 u111 111) u119 119),Z3337,(R u18 Z974 18)⟩,⟨(R u32 Z1187 32),Z2228,Z3692,(R u32 Z1187 32)⟩,⟨(R u32 Z1407 32),(R u63 (R u15 Z2402 15) 63),(R (R Z3957 u56 56) u120 120),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4064⟩,⟨Z654,Z1866,Z2998,Z654⟩,⟨(R Z1046 u17 17),Z2065,Z3493,(R Z1046 u17 17)⟩,⟨Z1268,(R Z2300 u61 61),Z3800,Z1268⟩⟩,⟨⟨(R u15 Z314 15),Z1533,(R (R Z2721 u55 55) u61 61),Z4131⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u34 Z1911 34),Z3177,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3572,(R u18 Z1094 18)⟩,⟨(R u82 Z1322 82),Z2335,Z3868,(R u82 Z1322 82)⟩⟩,⟨⟨Z405,Z1751,Z2788,Z4166⟩,⟨Z948,Z1962,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z948⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3639,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2364,Z3908,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R u15 Z531 15)⟩,⟨(R u18 Z984 18),Z2015,Z3397,(R u18 Z984 18)⟩,⟨(R Z1205 u56 56),(R u12 Z2233 12),Z3722,(R Z1205 u56 56)⟩,⟨Z1424,(R u128 Z2473 128),Z4038,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1500,Z2655,(R (R Z4110 u56 56) u120 120)⟩,⟨Z671,(R Z1874 u33 33),Z3071,Z671⟩,⟨Z1058,Z2077,Z3500,Z1058⟩,⟨(R (R Z1286 u73 73) u81 81),Z2311,Z3817,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z332 67),(R Z1548 u96 96),Z2732,(R (R Z4137 u56 56) u120 120)⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),(R (R (R Z828 u76 76) u79 79) u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3589,(R u82 Z1109 82)⟩,⟨Z1337,Z2342,Z3879,Z1337⟩⟩,⟨⟨(R u1 Z421 1),Z1777,(R (R Z2805 u114 114) u120 120),(R u1 Z421 1)⟩,⟨Z952,(R Z1982 u55 55),Z3321,Z952⟩,⟨(R Z1176 u95 95),Z2211,Z3651,(R Z1176 u95 95)⟩,⟨Z1394,(R u63 Z2388 63),Z3915,Z1394⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R u98 Z1826 98),Z2965,(R (R u12 Z590 12) u16 16)⟩,⟨(R u82 Z1000 82),Z2026,Z3445,(R u82 Z1000 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u12 Z2241 12),Z3745,(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2488,Z4044,(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z287,(R u32 Z1504 32),Z2681,Z4115⟩,⟨Z718,Z1886,(R (R Z3094 u59 59) u64 64),Z718⟩,⟨(R (R Z1074 u69 69) u81 81),Z2091,Z3536,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3837,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z379 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z4156⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u128 Z3215 128),(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3614,(R u82 Z1119 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2354,Z3883,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u67 Z1781 67),(R (R Z2933 u59 59) u61 61),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u67 Z963 67),Z1997,Z3327,(R u67 Z963 67)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3684,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R u63 Z2396 63),Z3945,(R u32 Z1401 32)⟩⟩,⟨⟨(R u15 Z621 15),(R u98 Z1836 98),Z2972,(R u15 Z621 15)⟩,⟨(R u82 Z1011 82),Z2041,Z3462,(R u82 Z1011 82)⟩,⟨Z1242,Z2254,Z3762,Z1242⟩,⟨Z1464,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4049,Z1464⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
