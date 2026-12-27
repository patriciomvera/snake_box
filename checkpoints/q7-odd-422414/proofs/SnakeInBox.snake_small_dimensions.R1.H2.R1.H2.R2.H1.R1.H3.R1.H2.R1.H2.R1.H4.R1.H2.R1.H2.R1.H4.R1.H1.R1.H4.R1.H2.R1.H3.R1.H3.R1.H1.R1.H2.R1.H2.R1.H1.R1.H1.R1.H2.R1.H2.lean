import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2456980 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 66524279136297) (lf 127008761233574) (lf 136350046027806)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 139104664576213) (lf 138552827412566)) (node (lf 53330676293649) (lf 133055269994707) (lf 3309867) (lf 53330676293649)) (node (lf 12684992653) (lf 1558295504352788506) (lf 3449251) (lf 12684992653))) (node (node (lf 111062084173964) (lf 1414163272302936090) (lf 129758144512170) (lf 117659958689846)) (node (lf 50031738740763) (lf 1486246156249423938) (lf 2072701) (lf 138553498501216)) (node (lf 811043) (lf 14564368533) (lf 3440961) (lf 811043)) (node (lf 97318323159184) (lf 123709890978005) (lf 9664200720) (lf 97318323159184))) (node (node (lf 936845490254913672) (lf 68723839311917) (lf 876647) (lf 15369453626)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3187075) (lf 136354877866086)) (node (lf 127005875314855) (lf 118761685827734) (lf 3342681) (lf 127005875314855)) (node (lf 3825639475) (lf 53332555800609) (lf 123155503644696) (lf 3825639475))) (node (node (lf 47830836387863) (lf 581699) (lf 134706483716307) (lf 16643981376)) (node (lf 53328528793629) (lf 15101206733) (lf 3391773) (lf 53328528793629)) (node (lf 1417387) (lf 136903762043093) (lf 3342691) (lf 1417387)) (node (lf 1396146674501828630) (lf 133056343867619) (lf 128653330300956) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 66524816023593) (lf 66528037642281) (lf 524323)) (node (lf 119307280490633) (lf 5973352521) (lf 2039929) (lf 126458467762266)) (node (lf 88521357598865) (lf 7852433491) (lf 3408183) (lf 88521357598865)) (node (lf 11812552870) (lf 120960977551514) (lf 3375485) (lf 11812552870))) (node (node (lf 13758505101) (lf 103366643761306) (lf 1941613) (lf 15369420854)) (node (lf 14698127515) (lf 15772377291) (lf 1711436585662906428) (lf 15705350250)) (node (lf 1417385) (lf 1761367) (lf 3547567) (lf 1417385)) (node (lf 63225878454323) (lf 121510733455517) (lf 128652524994576) (lf 63225878454323))) (node (node (lf 1812127763) (lf 103916399599773) (lf 7584161873) (lf 133053390143546)) (node (lf 1302559) (lf 8707854109071898132620) (lf 3293443) (lf 136355146301546)) (node (lf 3825606697) (lf 53332287348809) (lf 3490139) (lf 3825606697)) (node (lf 7852236853) (lf 1585320401054597152) (lf 133051108442136) (lf 7852236853))) (node (node (lf 30238650327047) (lf 11953940565911115726914) (lf 134156727894194) (lf 15704342595)) (node (lf 35736342749201) (lf 15101206673) (lf 3408159) (lf 35736342749201)) (node (lf 1925291) (lf 136903762043081) (lf 3359091) (lf 1925291)) (node (lf 101717107859607) (lf 893029) (lf 138548935098396) (lf 101717107859607)))) (node (node (node (lf 109962438246537) (lf 101717107875993) (lf 1925227) (lf 15704342563)) (node (lf 7969822190145161576584) (lf 15638012103) (lf 1693419988130267192) (lf 136354072559706)) (node (lf 123705863938201) (lf 7852499029) (lf 3359035) (lf 123705863938201)) (node (lf 1450033) (lf 53332555817037) (lf 3506557) (lf 1450033))) (node (node (lf 148435143614470) (lf 35738222026797) (lf 68727060930605) (lf 133053121708086)) (node (lf 14698373275) (lf 1679437) (lf 16980549821) (lf 16242221170)) (node (lf 1876141) (lf 1540279456911376406) (lf 3211591) (lf 1876141)) (node (lf 102816619602099) (lf 139103322218701) (lf 138548129792016) (lf 102816619602099))) (node (node (lf 99516339658901) (lf 1135011022429913260) (lf 13577312604388730732592) (lf 14630469696)) (node (lf 87971601793174) (lf 1704134) (lf 3449251) (lf 16912449648)) (node (lf 15637749927) (lf 66526426882073) (lf 3408225) (lf 15637749927)) (node (lf 16443154611) (lf 123709622460577) (lf 100066027552796) (lf 16443154611))) (node (node (lf 118209782161559) (lf 1745101) (lf 68727597867123) (lf 123159664394326)) (node (lf 35736342732825) (lf 1728595) (lf 3178789) (lf 35736342732825)) (node (lf 4094009387) (lf 136903762026649) (lf 3539315) (lf 4094009387)) (node (lf 101167352037526) (lf 1941733) (lf 117658348077086) (lf 101167352037526)))) (node (node (node (lf 1663117) (lf 1116994424628740264) (lf 130307900334283) (lf 16912449571)) (node (lf 50029859676187) (lf 14027399305) (lf 16712114393) (lf 128657893703776)) (node (lf 1008894837821505680) (lf 16443416787) (lf 3522875) (lf 1008894837821505680)) (node (lf 62126769446953) (lf 68725718605853) (lf 85771570872336) (lf 62126769446953))) (node (node (lf 114910844690577) (lf 68723570860077) (lf 130307900154029) (lf 117660227125306)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 2072801) (lf 16913309820)) (node (lf 56628540153895) (lf 119311441649815) (lf 3408215) (lf 56628540153895)) (node (lf 102266796671155) (lf 139103053652125) (lf 102264782405656) (lf 102266796671155))) (node (node (lf 116560313417877) (lf 1441187618913452080) (lf 1666395641519816786) (lf 15435874368)) (node (lf 1318945) (lf 53331750395921) (lf 3383707) (lf 1318945)) (node (lf 15637881001) (lf 53332287234073) (lf 3539297) (lf 15637881001)) (node (lf 16443220149) (lf 106993846205060452603936802) (lf 119857237147676) (lf 16443220149))) (node (node (lf 117659959230615) (lf 1630279) (lf 112434676543674628493180980) (lf 128657222615126)) (node (lf 53330676293661) (lf 133605092925651) (lf 3326245) (lf 53330676293661)) (node (lf 12684992683) (lf 51133398278171) (lf 3252619) (lf 12684992683)) (node (lf 66524279136309) (lf 127008828350631) (lf 126454441230366) (lf 66524279136309))))) (node (node (node (node (lf 1543626759) (lf 66524279136281) (lf 1908841) (lf 138549069316126)) (node (lf 101715094462613) (lf 15503909063) (lf 139104664576181) (lf 123159932829786)) (node (lf 88521357631641) (lf 133055538430163) (lf 3326251) (lf 88521357631641)) (node (lf 15906349229) (lf 121510733439131) (lf 3539321) (lf 15906349229))) (node (node (lf 42333143965709) (lf 1414162721943142426) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 10671595675) (lf 14698520779) (lf 68727329366109) (lf 15435874405)) (node (lf 368681) (lf 16443482325) (lf 3473729) (lf 368681)) (node (lf 1466419) (lf 123709890977997) (lf 119856431841296) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 68723839311901) (lf 7584194665) (lf 126456320278586)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3195139) (lf 138553901154406)) (node (lf 15503646887) (lf 118211594469526) (lf 3359067) (lf 15503646887)) (node (lf 7852171315) (lf 1585320401323098192) (lf 126454038577176) (lf 7852171315))) (node (node (lf 47832447000599) (lf 614467) (lf 134706483716275) (lf 16912449600)) (node (lf 18144022437905) (lf 14027432081) (lf 3490077) (lf 18144022437905)) (node (lf 15772000427) (lf 119311441764505) (lf 3309933) (lf 15772000427)) (node (lf 1396146674501730326) (lf 133056612303075) (lf 10469900316) (lf 1396146674501730326)))) (node (node (node (lf 4765048839) (lf 66524816023577) (lf 136904835915977) (lf 14362001443)) (node (lf 6789122479188201341064) (lf 7047094345) (lf 66528306077785) (lf 128657491050586)) (node (lf 123705863954585) (lf 6241853525) (lf 3424567) (lf 123705863954585)) (node (lf 1441962) (lf 120410617757850) (lf 3391869) (lf 1441962))) (node (node (lf 95118293082253) (lf 102816283967642) (lf 68727060930667) (lf 126456051843126)) (node (lf 120409073885339) (lf 1794251) (lf 1711436585126035516) (lf 917605)) (node (lf 1482921) (lf 48934106587159) (lf 3178821) (lf 1482921)) (node (lf 63225878470707) (lf 139103053766861) (lf 9664593936) (lf 63225878470707))) (node (node (lf 5570224147) (lf 139100906021037) (lf 7584161841) (lf 136351925076026)) (node (lf 1288047087694594070) (lf 13960298694) (lf 3318163) (lf 138554169589866)) (node (lf 7046897705) (lf 66526963769431) (lf 3539291) (lf 7046897705)) (node (lf 12416622771) (lf 15101305041) (lf 136349643374616) (lf 12416622771))) (node (node (lf 47832447049751) (lf 1679561) (lf 134156727763122) (lf 917571)) (node (lf 53328528793617) (lf 123709085556881) (lf 3440927) (lf 53328528793617)) (node (lf 15772115115) (lf 119311441666201) (lf 3391859) (lf 15772115115)) (node (lf 100617327796375) (lf 958565) (lf 100066161770526) (lf 100617327796375)))) (node (node (node (lf 109962438312073) (lf 136901614297257) (lf 7315742795) (lf 917539)) (node (lf 7969822190145161560200) (lf 13490512009) (lf 1693419988130136120) (lf 138553095848026)) (node (lf 123705863938193) (lf 7852433429) (lf 3391803) (lf 123705863938193)) (node (lf 35737416605713) (lf 68725987057755) (lf 3539325) (lf 35737416605713))) (node (node (lf 114908697043081) (lf 35738222026781) (lf 110016824868412175078228012) (lf 136351656640566)) (node (lf 1286173) (lf 6241755211) (lf 16980484285) (lf 16643981413)) (node (lf 1876149) (lf 1540278906820018198) (lf 3342663) (lf 1876149)) (node (lf 133602945179827) (lf 123709890863261) (lf 85772107743256) (lf 133602945179827))) (node (node (lf 117108525703317) (lf 1135011022429913244) (lf 1990771) (lf 15033172032)) (node (lf 10738720922) (lf 1654982) (lf 3482023) (lf 136355683172466)) (node (lf 12416589993) (lf 66526963769429) (lf 3440993) (lf 12416589993)) (node (lf 12685090997) (lf 15101206689) (lf 102265050841116) (lf 12685090997))) (node (node (lf 118209782210711) (lf 1876173) (lf 66528306159701) (lf 14362124374)) (node (lf 53328528777241) (lf 50033618231379) (lf 3227941) (lf 53328528777241)) (node (lf 3020251149) (lf 123709622395033) (lf 3277173) (lf 3020251149)) (node (lf 100617260679318) (lf 2007269) (lf 119857371365406) (lf 100617260679318)))) (node (node (node (lf 1400987) (lf 1531963) (lf 130307900334251) (lf 102266795671606)) (node (lf 50031738724379) (lf 15638143177) (lf 16712114361) (lf 15033303136)) (node (lf 1008894837687255184) (lf 14295916693) (lf 3350935) (lf 1008894837687255184)) (node (lf 62126769446929) (lf 68725987057749) (lf 86871082516496) (lf 62126769446929))) (node (node (lf 792721505079361672) (lf 68723570860061) (lf 1135037413527748780) (lf 119859250413626)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 2040033) (lf 128658296356966)) (node (lf 10847144904496058220550) (lf 118211661586583) (lf 3424599) (lf 10847144904496058220550)) (node (lf 133053122248883) (lf 9298154428528259072156) (lf 10201071640) (lf 133053122248883))) (node (node (lf 1237015) (lf 1441187618913452064) (lf 1666395641519816754) (lf 15704342592)) (node (lf 18144022470681) (lf 62128917192777) (lf 3244303) (lf 18144022470681)) (node (lf 1400875) (lf 66526963769369) (lf 3162467) (lf 1400875)) (node (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 123155772080156) (lf 9002857885867424759956))) (node (node (lf 117659959279767) (lf 12027736542807803314182) (lf 112434676557187076642734132) (lf 14362214486)) (node (lf 35736342700049) (lf 133605361361107) (lf 3309863) (lf 35736342700049)) (node (lf 15906218155) (lf 1558296054712647754) (lf 3375481) (lf 15906218155)) (node (lf 35737953558569) (lf 127558852821190) (lf 128653464518686) (lf 35737953558569))))) (node (node (node (node (lf 2617368583) (lf 35737953542169) (lf 66528037642343) (lf 12214255651)) (node (lf 119307280507029) (lf 126458200129735) (lf 9298262528114529304756) (lf 14630559834)) (node (lf 88521357631633) (lf 133055538446547) (lf 3277107) (lf 88521357631633)) (node (lf 15906218125) (lf 120960977617098) (lf 3187075) (lf 15906218125))) (node (node (lf 10537279629) (lf 103366643826858) (lf 129758144315562) (lf 123157516910646)) (node (lf 102815008792731) (lf 15772262603) (lf 1711436585663037532) (lf 15436914790)) (node (lf 434221) (lf 14832803989) (lf 3506497) (lf 434221)) (node (lf 32439284441139) (lf 123709890977949) (lf 123154966773776) (lf 32439284441139))) (node (node (lf 1543675923) (lf 103916399665309) (lf 7584194641) (lf 128655343566906)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3227907) (lf 15704391786)) (node (lf 126456052383911) (lf 1777753) (lf 3391835) (lf 126456052383911)) (node (lf 3825639445) (lf 1585320401323098144) (lf 128653061865496) (lf 3825639445))) (node (node (lf 30238650327059) (lf 811075) (lf 133605898215603) (lf 14362001475)) (node (lf 35736342749209) (lf 15101206729) (lf 3522845) (lf 35736342749209)) (node (lf 1532075) (lf 123709622509769) (lf 3285391) (lf 1532075)) (node (lf 1396146124410372118) (lf 827491) (lf 133051376877596) (lf 1396146124410372118)))) (node (node (node (lf 92919001391241) (lf 101717107974297) (lf 136904835915945) (lf 14630469667)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 66528305946681) (lf 14630649946)) (node (lf 123705863954577) (lf 7852466261) (lf 3506487) (lf 123705863954577)) (node (lf 1441958) (lf 1810525) (lf 3416479) (lf 1441958))) (node (node (lf 112710479126669) (lf 1548349) (lf 68726792478765) (lf 128655075131446)) (node (lf 12550660251) (lf 1925323) (lf 16980549869) (lf 1876080)) (node (lf 1876137) (lf 1540279456911474758) (lf 3293509) (lf 1876137)) (node (lf 63225878437907) (lf 139103322218709) (lf 133050571571216) (lf 63225878437907))) (node (node (lf 5570453523) (lf 139100905971869) (lf 7583965233) (lf 138550948364346)) (node (lf 1288047087694594062) (lf 13960298694) (lf 3326211) (lf 16241279088)) (node (lf 11879653543) (lf 53332287348761) (lf 3318163) (lf 11879653543)) (node (lf 12685058227) (lf 15101304993) (lf 138548666662936) (lf 12685058227))) (node (node (lf 100615985504407) (lf 1745097) (lf 133605831098546) (lf 16241279043)) (node (lf 53330676293663) (lf 123709085524113) (lf 3490079) (lf 53330676293663)) (node (lf 1417261) (lf 136903762043033) (lf 3424627) (lf 1417261)) (node (lf 101167352135846) (lf 1876195) (lf 102265185058846) (lf 101167352135846)))) (node (node (node (lf 1269901) (lf 136901614297241) (lf 59930564976683) (lf 16241279011)) (node (lf 1269787) (lf 14564335817) (lf 1693419987324829752) (lf 15369764960)) (node (lf 123705863905425) (lf 14564368595) (lf 3440955) (lf 123705863905425)) (node (lf 62126769446957) (lf 53332555816989) (lf 3383707) (lf 62126769446957))) (node (node (lf 114910844559501) (lf 68723839311931) (lf 139104127639757) (lf 138550679928886)) (node (lf 51129237069845) (lf 7315529805) (lf 1139544861982818492) (lf 16644874360)) (node (lf 125356406571176) (lf 119311441748167) (lf 3342667) (lf 125356406571176)) (node (lf 133603213615283) (lf 139103322218653) (lf 86871619387416) (lf 133603213615283))) (node (node (lf 117110136316053) (lf 1135011022429847708) (lf 64329148555315) (lf 827456)) (node (lf 10738720918) (lf 1712209) (lf 3514795) (lf 138554706460786)) (node (lf 11879653513) (lf 53332287332377) (lf 3490145) (lf 11879653513)) (node (lf 12416622741) (lf 1013430876934635680) (lf 10469507100) (lf 12416622741))) (node (node (lf 100066162573463) (lf 1876181) (lf 68727597867061) (lf 15369683030)) (node (lf 35736342732817) (lf 63228026216531) (lf 3260709) (lf 35736342732817)) (node (lf 3288702989) (lf 136903761928345) (lf 3309941) (lf 3288702989)) (node (lf 1515577) (lf 1892455) (lf 123155906297886) (lf 1515577)))) (node (node (node (lf 1663131) (lf 1414163272303001642) (lf 129207851638955) (lf 12214337590)) (node (lf 32437673615379) (lf 14564270217) (lf 16712016057) (lf 133055940280416)) (node (lf 319523) (lf 14832836821) (lf 3375425) (lf 319523)) (node (lf 11879686289) (lf 68725987057741) (lf 100065222246416) (lf 11879686289))) (node (node (lf 936836693155217544) (lf 68723839311925) (lf 925803) (lf 123157785346106)) (node (lf 6936696433977169445004) (lf 14832738507) (lf 16913465568) (lf 15435956326)) (node (lf 12282306727) (lf 118761685926086) (lf 3490135) (lf 12282306727)) (node (lf 133053390684339) (lf 1843297) (lf 117657945423896) (lf 133053390684339))) (node (node (lf 17044108140563) (lf 1441187618913386528) (lf 1666395641519685682) (lf 917568)) (node (lf 18144022470673) (lf 53331750363153) (lf 3277077) (lf 18144022470673)) (node (lf 1342130966025822242) (lf 103971162662587912732344344) (lf 3260771) (lf 1342130966025822242)) (node (lf 1499191) (lf 133606435250403) (lf 15369207836) (lf 1499191))) (node (node (lf 48930482233367) (lf 14430052551) (lf 136905641320661) (lf 133055269191766)) (node (lf 53328528744465) (lf 133605361377491) (lf 3326247) (lf 53328528744465)) (node (lf 12685025453) (lf 1558296054712647706) (lf 3408249) (lf 12685025453)) (node (lf 35737953558553) (lf 127558852821158) (lf 10604118046) (lf 35737953558553))))) (node (node (node (node (lf 2617434119) (lf 66524816023605) (lf 66528037642313) (lf 12482723875)) (node (lf 119307817394327) (lf 5436416071) (lf 9298276040562678857908) (lf 15369715802)) (node (lf 123705863954589) (lf 6241820755) (lf 3359031) (lf 123705863954589)) (node (lf 11812552870) (lf 120960977617050) (lf 3219847) (lf 11812552870))) (node (node (lf 11611021453) (lf 103366643826842) (lf 129207784521898) (lf 12214640694)) (node (lf 12550643867) (lf 1679563) (lf 1711436585663037500) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 9003002018649834406036) (lf 3522881) (lf 10773348927599370633250)) (node (lf 63225610018867) (lf 139103053766869) (lf 126453501706256) (lf 63225610018867))) (node (node (lf 5570207763) (lf 139100906021045) (lf 7584194609) (lf 12483166266)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3285391) (lf 133056611369066)) (node (lf 1384489) (lf 53332287348821) (lf 3440987) (lf 1384489)) (node (lf 7852204085) (lf 1585320401323032608) (lf 10201464856) (lf 7852204085))) (node (node (lf 47830836371475) (lf 630857) (lf 134156727894226) (lf 15435874371)) (node (lf 53328528793625) (lf 14027399313) (lf 3359007) (lf 53328528793625)) (node (lf 15772115115) (lf 123709622509721) (lf 3457393) (lf 15772115115)) (node (lf 101717107957911) (lf 860261) (lf 136349911810076) (lf 101717107957911)))) (node (node (node (lf 110511187435657) (lf 136901614297269) (lf 1117020815994978472) (lf 15435874339)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 1693419988130267224) (lf 133055537627226)) (node (lf 88521223381137) (lf 5973385237) (lf 3522871) (lf 88521223381137)) (node (lf 1392806) (lf 53332555817045) (lf 3441021) (lf 1392806))) (node (node (lf 17043571204103) (lf 35738222026805) (lf 68727060930637) (lf 12214730806)) (node (lf 14698143899) (lf 15772377291) (lf 16980549853) (lf 16241279077)) (node (lf 1482925) (lf 1540279456911474710) (lf 3342661) (lf 1482925)) (node (lf 92487031319405306755432466) (lf 123709890928797) (lf 136349106503696) (lf 92487031319405306755432466))) (node (node (lf 10182981059645284720658) (lf 139100905906333) (lf 62129722695729) (lf 14362001472)) (node (lf 1288047087694561294) (lf 1704138) (lf 3350935) (lf 16643981424)) (node (lf 12416524455) (lf 66526426882121) (lf 3375457) (lf 12416524455)) (node (lf 12148170901) (lf 15101272273) (lf 86871887822876) (lf 12148170901))) (node (node (lf 118208171548823) (lf 1876169) (lf 2007157) (lf 119861129461846)) (node (lf 18143888220177) (lf 1008921229187940496) (lf 3522847) (lf 18143888220177)) (node (lf 3288703019) (lf 123709622493337) (lf 3506547) (lf 3288703019)) (node (lf 101167352135830) (lf 1908965) (lf 10603724830) (lf 101167352135830)))) (node (node (node (lf 1400973) (lf 833265998702641304) (lf 7181262891) (lf 16643981347)) (node (lf 32437673631771) (lf 15638077641) (lf 16712114409) (lf 126458870415456)) (node (lf 1008894837821505688) (lf 14832804051) (lf 3506491) (lf 1008894837821505688)) (node (lf 35737416572945) (lf 51133398229021) (lf 83572547584016) (lf 35737416572945))) (node (node (lf 114910844559497) (lf 68723570860085) (lf 139104127639725) (lf 12482773050)) (node (lf 51131384569877) (lf 5436448781) (lf 2072825) (lf 16912449637)) (node (lf 1368103) (lf 119311441748119) (lf 3359063) (lf 1368103)) (node (lf 133603213631667) (lf 139103053717661) (lf 100065759117336) (lf 133603213631667))) (node (node (lf 116560313385109) (lf 35738222010417) (lf 64329148424243) (lf 1876032)) (node (lf 10671571094) (lf 62128917192781) (lf 3547567) (lf 138555109113976)) (node (lf 15637815465) (lf 66526963769417) (lf 3514795) (lf 15637815465)) (node (lf 16443187381) (lf 1859683) (lf 117658213859356) (lf 16443187381))) (node (node (lf 117658348617879) (lf 125358554317000) (lf 112434528969722038816768052) (lf 126458199326806)) (node (lf 53328528777233) (lf 63227757748243) (lf 3309861) (lf 53328528777233)) (node (lf 11879686315) (lf 8265118743802991411352) (lf 3342709) (lf 11879686315)) (node (lf 35737953558581) (lf 128108608643271) (lf 15369224222) (lf 35737953558581)))) (node (node (node (lf 1663147) (lf 1414163272303001626) (lf 129758144512202) (lf 12214362166)) (node (lf 50029859659795) (lf 1663051) (lf 1121530463204868280) (lf 136354475212896)) (node (lf 352291) (lf 16443449557) (lf 3408193) (lf 352291)) (node (lf 11879653521) (lf 68725987057693) (lf 102264245534736) (lf 11879653521))) (node (node (lf 936845490254913676) (lf 35738221912093) (lf 925799) (lf 12483076154)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 3162371) (lf 133056342933606)) (node (lf 15503532199) (lf 118761685926038) (lf 3539287) (lf 15503532199)) (node (lf 1482805) (lf 53332555800657) (lf 119856968712216) (lf 1482805))) (node (node (lf 30238650343447) (lf 1441187618644951072) (lf 1666395090623021106) (lf 16241279040)) (node (lf 35736342749213) (lf 62128917192721) (lf 3490073) (lf 35736342749213)) (node (lf 12550774955) (lf 123709622509781) (lf 3309923) (lf 12550774955)) (node (lf 1396146674501828646) (lf 128658297356515) (lf 126454307012636) (lf 1396146674501828646))) (node (node (lf 48932092846101) (lf 15503794375) (lf 136905641320629) (lf 136353804124246)) (node (lf 53330676293657) (lf 119861130461395) (lf 3244331) (lf 53330676293657)) (node (lf 15906250925) (lf 1558296054712582170) (lf 3424633) (lf 15906250925)) (node (lf 66524816023607) (lf 127558852591782) (lf 133051511095326) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da219c3e90865 0xb4415286d9852a 0xa3416746db85a6 0x165427346dd85a6) (w 0x32c36fc51d09cf 0x1b8e0b484248dc3 0x32a372c5950a39 0xb8c16746e78142)) (q (w 0x149e26b85268dd3 0x1484375c5810afd 0x1184156841e8ddb 0x1bc6050863c8ddf) (w 0x1a5a379c3dd07f5 0x1b6c19e46f5887e 0x1bde1b582768db7 0x12b41f986ef0db5))) (q (q (w 0x16042a946db8902 0x1be607683c88ddf 0x123a37dc43f0bf1 0x139c2a74405880a) (w 0x1bfe2ca854e8dfb 0x153c288c5950a21 0x17f416f859a8e03 0x14b42a684f68e07)) (q (w 0x1c1e1348705824e 0x1b8a384c1630269 0x9f413b82a5095a 0x1bd434d470b87e6) (w 0x120438586da8deb 0xfec0a887088db7 0xfcc384c27f0802 0x1c3621f86768e17)))) (q (q (q (w 0x108433d84830e16 0xfcc24082a504ee 0x1c2e25686db083e 0x1c32387c2a90709) (w 0x1b6c33d870b07ba 0x1c2e0a8840e8db7 0x10041fd82cb052e 0x1aea388c4b70506)) (q (w 0x19e43888713887e 0x1c4636d86c507e6 0xb4438ac2bb0db1 0x9da38cc33d0e2f) (w 0x1c7613e871b854e 0xb4414b83fb0e25 0x1c4438e82a704ee 0x19e4362848107e6))) (q (q (w 0x1c6416947118db6 0x1c441ef84610506 0x12041f986db0cf2 0x18b40a183fe8e23) (w 0x1aec0ff84030e27 0x15fc2028493091e 0x4041e4855309a2 0xb8c17382768e33)) (q (w 0xb5438c85a90e3b 0x1c6623783f30596 0x13dc09a816d024d 0x14b40f884cb0282) (w 0x81c20382690c5a 0x1aec0a581f503fe 0x124c24782f300b6 0x15fc1968331080a))))) (q (q (q (q (w 0x154c26c84d10a6e 0x16a408083c90a9e 0xa3413b82b105c6 0x184423783f305aa) (w 0x9e41a586a70cd2 0xe143458719059e 0x1b142418481095e 0x1a6425b86c90696)) (q (w 0x1c6a0a5c7110972 0xfcc21f86bb04fe 0xac60a586c50902 0x1c4a179c01d01a5) (w 0x101424986bb03fe 0xf242a984d10afe 0xb9c14b85a90202 0xa9c168827705aa))) (q (q (w 0x52c158846f07e6 0x1b241a586c50902 0x1c4425c8699096e 0x13642a783c88297) (w 0xb3c29b80ed05aa 0x9e4057832d0bf6 0xbfc15587190712 0x1a641a5814b05e2)) (q (w 0x12e425b86c50d92 0x1c441948481095e 0xb4c36e82848297 0xab420f83dd0563) (w 0x12be21f86c0880b 0xca420244cb8d9e 0x13be26b84ee880b 0x169a2bfc167031d)))) (q (q (q (w 0x101438845a7887e 0x178a0a5c14b095a 0x1b9a202c68d072a 0x1c4607686c180d6) (w 0x1a6a389c2330bc5 0x10fc3234719887e 0x5340a2471b8c86 0x19620a2c18b031e)) (q (w 0x1c8632e871f887e 0x108424187090296 0x12b420f82a504ee 0xfcc240814b0cb6) (w 0x12b41ee871e895b 0x52e0a5865b0cba 0x12b621e84410d79 0xb4a384c0a10199))) (q (q (w 0x5640f647178e2e 0x3b407485a48e3f 0x1c9621e86468e47 0x352393c2e905a1) (w 0x7fc0ef4729821a 0x1cb611a82588e57 0x129a0ebc1d7090d 0x6e2397c475046e)) (q (w 0x144428e47318396 0x1c5618a87148e67 0x33a39ac14307f9 0x35239bc25d0dbe) (w 0x13642c4473980de 0x1cf62ab85548e77 0x1d061e3873f8a4a 0xf1a268c4d10a15)))))) (q (q (q (q (q (w 0x163428f450b8dfa 0x16542a147438b16 0x145a3a3c54f0e8b 0x1634289474989aa) (w 0x15223a5c4e90a27 0x1d142c447498e92 0x1d3e3a0825c8e9b 0x49c26e856509e9)) (q (w 0xa0c165404f809e 0xec41d6827689bb 0xec61b186f6875b 0x9da37bc73f04b9) (w 0x1654283475185c2 0x1d56293825c8ea7 0x78c3abc7530a39 0x1d6e26a850c8eb3))) (q (q (w 0x14ea3aec4ed03c6 0x1d86275875f8b02 0x165429b47638662 0x1d9626884ea8a6f) (w 0x193c31081ff0cfd 0x1da60a181f28ecf 0x18ca1d5c3ab04ed 0x1dae31286210696)) (q (w 0x162a3b6c5370a9d 0x1354276458b8b1a 0x194c0ff869e89ab 0x12e431a44ed8c4a) (w 0x6bc26385048edf 0x19d409a41af89ea 0x13d62958268898f 0x13e2282c6b90269)))) (q (q (q (w 0x1c12267c127099e 0x63a27cc269038a 0xaac1c4470582ca 0xfb41f984688ee3) (w 0x1dd628985088ee7 0x15123bbc1e5043e 0x1dee29c87798b1a 0x17ea3bec2f506f9)) (q (w 0x63a3bfc5fd087a 0x1e0e00f87818286 0x1e1616882cf050a 0x1e1e11a82330bd1) (w 0x190e32182330bbd 0x1e262f282330c91 0x1a0a0e7c1cf00b1 0x62a3c5c5db0132))) (q (q (w 0x10e4211478d82ca 0x1b12211c2a502c6 0xbba21cc441087e 0xb4416982950576) (w 0x134e26985668f1f 0x159e00e842507c5 0x176c35083990d05 0xfc4161843a8f23)) (q (w 0x9b413882ee8f27 0x15b62c0856c8f2b 0x16542b445158a2a 0x8622cac51d0b03) (w 0x96a3cbc129025e 0x14223ccc4a90e86 0x15a23cdc56b0b1a 0xb5416845698e76))))) (q (q (q (q (w 0x72c0e982268e77 0x15f62c5857c8f3b 0x1e7e12d8733043d 0x13c43d0c585097d) (w 0x18023d1c1270002 0x16342b547a588e2 0xc8619080588ad7 0x180a14ec29d0021)) (q (w 0x12fc00047a58f4a 0x141c0f044bf8982 0x11c422e44c189b2 0x7f40ff85ca89b3) (w 0x1ea639982208f4f 0x12a226bc4d70a31 0xfb41f0451988e2 0x1eae288858887c3))) (q (q (w 0x1eb600d801d084d 0xb4a3d7c2430ca5 0x56c0c747b18552 0x59c0c547b3826e) (w 0x1ede3ba81de8f6b 0xeaa3dcc1ff0bdd 0x7821d3c385074e 0x62a1d5c25b0eae)) (q (w 0x1ef60bc87bb82fa 0x87a3dfc14d0315 0x4dc0f147c18356 0x1f1610186608f87) (w 0x1f1e1b2827d0681 0x9da3e4c28305a5 0x8ec2ea47cb8746 0x62c00d80d28f9b)))) (q (q (q (w 0x1f4618e82768f9f 0xd023e9c12f0341 0xd9413b47158e2a 0xc5c13b47d586be) (w 0x1f2e1d087ca8faf 0xb3a1e6c3cd01a5 0x1f6e1e687d9803a 0x1d423eec169031d)) (q (w 0x1e84295475185ca 0x8aa295c2690002 0xfb41ef47a1836e 0x1bde37b83c487bf) (w 0x119a3efc2df0791 0xaa416547e18646 0x6be0d781268fc7 0x62a3f2c761065d))) (q (q (w 0x18406547e78322 0x1fae0db846c8fd3 0x13a23f6c3f907c1 0xa341ff47ef8b1a) (w 0x1d2c11047f1852e 0x1fd614980128fe7 0xcc43fbc76d0791 0x15163f785448ff3)) (q (w 0xdbe1b9836f04ed 0x7460e881d90449 0x3341b9c6fd0791 0x1fbe04b80ca8dfb) (w 0xdfa3fdc2830685 0x52c23547fd8726 0x1efe3df818e8fff 0x1d1e1be87470789))))))) (q (q (q (q (q (q (w 0xa84266851b0a69 0x10d420f48018002 0x6dc2344803854a 0x201e1568426900b) (w 0x7823adc75b0a79 0x202606587658eca 0x14ee29d86ef0789 0x32a1b9c3730195)) (q (w 0x1d8e03586ef8ec6 0x9a2405c16b0f41 0x1bfc283452f8a5e 0x1bfe3a184aa8a0f) (w 0x1e229ec5570a79 0x14a428747438216 0x155c2c884aa8a1f 0x8ec10f45558aaa))) (q (q (w 0x2036141833c8b23 0x15d2407c06b0195 0x9a423c852d0a9a 0x204e0a981f09023) (w 0x100240ac14107f9 0x89a385c3fb0e16 0x2541bf41d983b2 0x2066050837e902f)) (q (w 0x1522134c52d04d1 0x2c41c5452d8aae 0x150e37285428a93 0xc9a372c06b03c1) (w 0xe84387432780a6 0x12161f984848743 0x121a0ebc3f303ad 0xfbc207448787e6)))) (q (q (q (w 0x10ee1f8843a881f 0x11e20aec11f02b9 0x98c150447987d6 0x11ee1f5847a8543) (w 0x4ea23bc3eb08ed 0x98413d411d823a 0x98609083d88277 0x2002090c12107b5)) (q (w 0x1324000426384c6 0xf66266800084f7 0x21edc4c30001 0x13c40934001898a) (w 0x131627981268987 0x1382093c4f7024d 0x155c26f44c98b1a 0x137e2ab84e2899b))) (q (q (w 0x156a270c52909c9 0x161c1ed44e38b0a 0x62bc800087b7 0x1572262c5790989) (w 0x153413d44e58aca 0x9a62a6826884f7 0x140a278c51b09f9 0x146c1ec44f38a36)) (q (w 0x986132826087b3 0x982090c2650241 0xf94090426187ca 0x9961f683e28243) (w 0x16421f1c01b0acd 0x79c39843e58136 0x13de119825a83cf 0x1f8227ec50f03c1))))) (q (q (q (q (w 0xc642364503862e 0x15141c0446d88d2 0x12ac3a6837e8a37 0x14a611d83990136) (w 0x12522a6c6ff04b9 0x11aa2abc25f0dda 0x4dc1ff455b85e2 0x1d521ffc2790806)) (q (w 0x1d341be455d8322 0x159e22184908acb 0x12a22bcc54506f9 0x159611d809b0aca) (w 0x161616982790665 0x10ea2c3c1ab1011 0x1636213817b82f6 0x18c1974591883e))) (q (q (w 0x1cc615483888ddb 0x1ce23a6c0e30fd1 0xe642b247398216 0x10c421787068acb) (w 0x16461548590885f 0xede1db83b904ed 0x107a1dcc3030679 0xbe423347e187ba)) (q (w 0x1cfc1e248018902 0x13ec08e481b84b6 0x100414883fc903b 0x8a40e681ba8523) (w 0x142c065481f8456 0x208605382288a17 0x824396482382d6 0x113c24848258332)))) (q (q (q (w 0x9b414083b8904f 0x16602c80929053 0x107c21382c502f5 0x131427f815c82f7) (w 0x13162aa83c6858b 0x9da27fc39f0476 0xfea2aac36906c2 0xdc413b440b8816)) (q (w 0xb0436c437586ea 0xc041c246d9863a 0x20b611a825a9057 0x892417c23504b9) (w 0xb0413b41bb8376 0x89e0db82269063 0x130a419c2ff08cd 0x20aa41ac12109c6))) (q (q (w 0x5ee2c8817b04e2 0x1c3a41bc28307f5 0xa8c4154839862a 0x14cc133813a9057) (w 0x2402483d904c6 0xcbc196837b06fa 0x1261a686ec8013 0x5ea133c2711055)) (q (w 0x110c252417b8552 0x22299c471091e 0x9f41dc400985ea 0xab416746ed84da) (w 0xc7618e88389077 0x154c2c586eb0a65 0x97a299c3c30aa2 0x1c2a41cc4950896)))))) (q (q (q (q (q (w 0x664267483d8536 0x15f4247483f832a 0x14cc2228449094a 0x115c0f0453388e2) (w 0x210e03580ce9083 0x11de134857508ed 0x11da422c2bd0fa1 0x12ac25281c9061a)) (q (w 0x11de15286e88393 0xb4a374c2a50595 0x9f4168484785e6 0x1f5e15e87d69093) (w 0x153c29b87450011 0x68c2344009878a 0x21361a583c89097 0xeaa427c2790e75))) (q (q (w 0xc0a1d5c2350356 0x20f41fd4303862a 0x214629e856e907b 0x9da205c27f0815) (w 0xbd419748538586 0x215e17a832c90ab 0xcca165c2cb04f2 0x20aa42cc37b0ef6)) (q (w 0x26c1be43a38746 0x216e05180d29057 0x188442ec33b05a5 0xf142a78537065e) (w 0xe2c1c482f1071a 0xaac05780d700b6 0x218621e862e90bf 0x219615688638c5a)))) (q (q (q (w 0x219e315843f0c5d 0x9e43fc86210506 0x219416782d305aa 0x1bda434c0d700b6) (w 0x62c1ca82330322 0x2b400d85d10c36 0x217c31188690146 0x714023804e90bf)) (q (w 0x5240ba807f061e 0x97405d80b906fa 0x149c270874504b6 0x11e11985590a9e) (w 0x11c1e382d50fb1 0x186c311839510be 0x28c05680af0ba2 0x13e3138605012a))) (q (q (w 0x5d415b830f09f1 0x1fe05d80b90292 0x3b42e8885b0bd5 0x18b20bac0d901f2) (w 0x716214842b084a 0xc3e121839f0ded 0x16da105c20b0c65 0x59c11544f980de)) (q (w 0xe4c3a0882e90d3 0x1dac1ad84f890d7 0x13a27cc3bd0c66 0x109a436c61d02ea) (w 0x18c4315886f87ba 0x105c17a843f0c5a 0x1bc310852906fa 0x20bc11080f10b6e))))) (q (q (q (q (w 0x162429384d70e8a 0xe640e284ab0b26 0x187431a87870c5e 0x188c43686250972) (w 0x74057861b0ba2 0x25405680a30036 0xe643b78624882f 0x6c3f34529872a)) (q (w 0x56c0c54417882e 0x1872436c4d70442 0x1ca4312804f809e 0x105c06a80d90b3a) (w 0x15640c8886c882f 0x101c204842e90db 0x21ce37f882e90e3 0x6c00e861b038a))) (q (q (w 0x105c317819b015a 0x90c05786230a52 0x189425c86350c3a 0x13e05185d1009e) (w 0x28c2e880f50c39 0x18b2027c417009e 0x5ae114816b087a 0x10f40e2c83b0c59)) (q (w 0x13c069862f07a6 0x71643081c4882f 0x13c06980d910bd 0x14a620b86250c3a) (w 0x17440cd839f0e9d 0x36408481030b3a 0x81421784aa90c3 0x162c12d825d0292)))) (q (q (q (w 0xf1c2ac85510a4e 0x36431386050c3e 0x105c31288610b6e 0x154602780d30c3a) (w 0xe341c987710c45 0x189e20b8625009e 0x16dc1ac83550aa1 0x189431780d310c2)) (q (w 0xd5630e804f082e 0x8b411a816b0c35 0x14a4317862706aa 0x71416a861d009e) (w 0x12dc27c885e82d7 0x36406b816b0c6a 0x189430e804f01a6 0x2741ec404f882e))) (q (q (w 0x8d43d4882e82d7 0xd563f3825c838b 0x149c0b38229045a 0x186c40b861d0ab2) (w 0x188c2a787451032 0x13c2f5829f0552 0x105e04f827a86b3 0x13e61d983af04ed)) (q (w 0x816117820504b5 0x8a4294c1cd0455 0x189e31481348aa3 0x1d1a3d4c6290e2d) (w 0xc542334747872a 0x59c1144467863e 0x20661e782d0902f 0xe02233c3dd08cd)))))))) (q (q (q (q (q (q (q (w 0x16da42fc2f504c6 0xd6431980e706e2 0xd141c983c30a66 0x10fc31584670c62) (w 0x1564116855c86b3 0x5d437c84b50316 0x20f430e8419083a 0x18ac1ac8635096e)) (q (w 0xc7c169862f087e 0xd1440c86250f52 0x18a416886d905aa 0x1c5a0bac04f0bd6) (w 0x1b9a18ec629063a 0x188a18fc2f50fca 0x5d6431831d02ea 0x109c0ba83f9031d))) (q (q (w 0x10f4315862d02d2 0x5120bac62f087e 0x21940ba431d82d2 0xd6622987ec82eb) (w 0xcb21e1c13f07f9 0x1fd2196c3810ef6 0x106601e803f02aa 0x14ce3f083dd0b19)) (q (w 0x15760da847f08d1 0x173a2c6c27f04ed 0x1d6412f47a981ee 0xe2418b88308eb3) (w 0x1c5416847e58716 0x1fd60b2881e8e2b 0x51240cc14303e1 0xb3c1418831803e)))) (q (q (q (w 0x7f43ac486185a2 0x8cc07a825c8eb3 0x1ede3db821e90cb 0x1f92200c2830801) (w 0xa3616982cf051a 0xbba3f2c1ab08b9 0x6ac0ef48758582 0xfbc41b86a490ef)) (q (w 0x1c543fd487987da 0x1c5a38ac2830f92 0xd0219ac315066a 0xc5c1c442818502) (w 0x129a180c5490602 0x8dc10e45498afa 0xafc2134237834a 0x1ac197457d8842))) (q (q (w 0x17bc07585a090f7 0x10fc352487d8ca6 0xa5c24f487f8d5a 0x1ac409a4295852a) (w 0x220e2fb81349103 0x4d22a4c5490921 0x11b40eb48858cae 0x74c11241d788d2)) (q (w 0x54c0a78186910f 0x222e00d818e9113 0xbfa0ddc24b0375 0x10dc210488d862e) (w 0x1ef4114488f82c6 0x72c443489182be 0xe4c1ca85e8910f 0x225608580d49127))))) (q (q (q (q (w 0x225e31e83950ba5 0x224c2ec839f0d25 0x14ee29d88549127 0xc8604883210115) (w 0xeea2adc46f0ab5 0x1e421ddc26b04da 0xbb413b47919126 0x2a41c442eb85d6)) (q (w 0x11042fd42af855e 0xa6c14786f285db 0xf0e20683c28537 0x109a206c2c31075) (w 0xf74379c2ad02d2 0x226615482ce9127 0x95244dc2e9059d 0x2162129c253025e))) (q (q (w 0xa5c207425585ea 0xd2c1a885c090b3 0x172c1a6869e913b 0xd6c2de489d913a) (w 0x227e44e867f0ce2 0x228634c834d0b89 0x17fa0dec1bd03d9 0x5440c648a39126)) (q (w 0x59411448a582ae 0x14d62798534914f 0x17d2149c2930021 0x1c8e391859b0202) (w 0xb0e15d82c30849 0x1d3e11980f90e9d 0x9ae135827106ed 0x1f6a1bbc72310f9)))) (q (q (q (w 0xfb41f147238796 0xc3e07c830e87c7 0x21c21f4c3e9085d 0xda4376442f87ce) (w 0x11e04d804686d3 0x121e236848708d1 0xa32376c38d070d 0x94c0ed47db8552)) (q (w 0x94e00f82b083b7 0xb3c13c829f0659 0x21c607985d4865b 0x103a43ec01b0315) (w 0x10ea148c3fd0522 0x4d2207c4210afa 0xab415848a98d6a 0x19f423886809157))) (q (q (w 0x22be03881ee915b 0x4d20ebc1b703ad 0x50c14848b187da 0x17941cc868e9167) (w 0x22de2388632916b 0xf1a45cc01d0451 0x6dc11248bb85be 0xd0c14787d0917b)) (q (w 0x1ef411247d1867e 0x103c0bf8420917f 0x230e0a181ec9183 0x1462376c2f10dd9) (w 0x156c25445198ad2 0x224c2fd455b86fa 0x782462c5ff0ad3 0x222445848c78356)))))) (q (q (q (q (q (w 0x7644024887910e 0x28404b85d883b3 0x4dc0ad81869113 0x1ac02f85bc9193) (w 0x26c05085ce8b7b 0x233604c85d29197 0x16f42db80610c41 0x234603581e2919f)) (q (w 0x75e0eb849b1009 0x61e443817d030d 0x20160fe80e504b5 0x11bc2678431094d) (w 0xf5c09084690ac2 0x221e0ae821c8243 0x1a6a163c2c70875 0x1f92469c699087a))) (q (q (w 0xde425447e585ea 0x15ac2c5821f08ba 0x1eac44343798a26 0x10f42238195094e) (w 0x1cb432d47ab846a 0x1bfc39648d58d96 0x235e21e867a8dff 0x11d623884751069)) (q (w 0x62a41ac2a90cdd 0x23660b388c19182 0x128411a88db8c72 0x17c442d85d691bb) (w 0x237e06c80ed01f2 0x34a470c43f0cf5 0x14ba052c5d7014a 0x1242471c39d0736)))) (q (q (q (w 0x110c21884cf0412 0xde437584a70352 0x8d428f85210b16 0x4ac14841a988e2) (w 0x7d43b38143037a 0x5ec33781a90e5a 0xf5c305867308a6 0x158433c84a10cee)) (q (w 0x12ec33f88e104c2 0x212a0d4c67b0c72 0x10c4248888708de 0x1bac28e85110886) (w 0x56c20743798a42 0x10c6443821d02da 0x129c090820906f1 0x11a4243846f037e))) (q (q (w 0x14442c584310346 0x12841eb851d0a3e 0x5a42074121846a 0x81c267816d0413) (w 0x182c339872d104a 0x158433c84a107ae 0x19fc33d88e104c2 0x48433e416d8976)) (q (w 0x19e430586730352 0x2384130856109e6 0x5b425d867f0cf6 0x12841eb88d90c72) (w 0xe4c33741218cf2 0x114c22a817b0952 0x131a0b6c4a107ae 0x9dc1fe8423027e))))) (q (q (q (q (w 0x11a4236849708fe 0x102c0d1816d0cfa 0x19dc1eb86750862 0x158427986790942) (w 0x162c25e88e104c2 0x128428e851f0a22 0x20ba0b6c2350ce2 0x484338816d11be)) (q (w 0x56c097840e8243 0x11a40d1821d0372 0x48609086388353 0x19e425083d711b1) (w 0x2942f841218242 0x29606c80ed01f2 0x11d410388270e5d 0x19fc0ca8199107e))) (q (q (w 0x19cc0b684bb0cf6 0x238413085610c16 0x1bac28f858b0242 0x12841eb88db0a42) (w 0x7043d5416d8cf2 0x20fc46f825b038e 0x19cc25d86710cf6 0x70611a84f30c16)) (q (w 0xff40d1871f0c41 0x135c09f8431046e 0x56c0b18583098e 0x10a422784210922) (w 0x19e4250867707ae 0x2384130856109e6 0x18820e3c1bf0cf6 0x135c39a8431034a)))) (q (q (q (w 0x1cbc2a485930806 0x20fc23a8207038e 0x19cc33d8825032a 0x128433b83d70c16) (w 0x19fc11a84f30cf2 0x1584090816d0382 0xf5c46d88e104c2 0x48646b86790942)) (q (w 0xd720b6c1430319 0x55c0b6407d80fa 0x55e39a81430522 0x12dc470867707ae) (w 0xd5c15c8268832b 0x11141e483c706a6 0x221c091811c8383 0x231c0d58877000e))) (q (q (w 0x201a091c5110ea6 0x11a40d1821d02b6 0x48c33e86db038f 0x6543b3862107ae) (w 0x19e40908681096e 0x9842b084f309e2 0x97c28e851111c2 0x237c25b81950ece)) (q (w 0x48434084b90ce2 0xd4c43b8478840f 0xa4424a8491026e 0x8bc26781470812) (w 0x1d4c37582070462 0x19cc12f851d0a42 0x19ec33b83d70c16 0x12e433888df0cfe))))))) (q (q (q (q (q (q (w 0x12dc0ca87670c42 0x15cc2b081210d02 0x51e470826109ca 0x1cac0f080070239) (w 0x69412d851d0ea6 0x51c0cc883f045e 0x19cc130856109e2 0x19fc33d88e10c16)) (q (w 0x188425c867111be 0x1a0425b81950ece 0x18e433d843d0242 0x108425988b8823b) (w 0xf5c0a3c167084e 0x19e408e81210d02 0xa4208ec67b087a 0x133a090c3fd114a))) (q (q (w 0x193a0cac20103f2 0x4bc104411d823a 0x125c24e81c7037a 0x10fc33b87350286) (w 0x144425b88d90c72 0x1a0446e825d0a3a 0x12ec33888df096e 0x6960b288be8333)) (q (w 0x6640e3c43d0cf1 0x6640ab870c8333 0x21ac41a41998c9e 0x7e62148445083e) (w 0xe4c0d4817b0cdd 0x7e425384ab08de 0x147428886810c72 0x237412e851f0b16)))) (q (q (q (w 0x237c25b868111b2 0x7e60e384bb0ce2 0x18e423781a91159 0x10840ad82368353) (w 0x1024214830b07d2 0x129c2548493080e 0x162c37581a90922 0x147428f85210a22)) (q (w 0x236446e863904b2 0x19fc310860b0cca 0x6a60e384a103f2 0x8b4092812308f1) (w 0xe3415c84b50866 0x158c2ba846f0622 0x12441e384fb0a02 0x10fc22184450382))) (q (q (w 0x59c31c81238852 0x19cc33284290842 0x1cf429086eb0a3a 0x19c446f825f0a4a) (w 0x49633c86810972 0x9dc33e81a308d9 0x114416a883a8383 0x21dc0e081de838f)) (q (w 0xff41fd813704fe 0x1d4c33a81c70806 0x97c29184d30a3a 0x10fc33b867911be) (w 0x7040a386388383 0x19e425c86711006 0x6a421e8681024a 0x18840fc867f0ece))))) (q (q (q (q (w 0x1cc2092c64f0332 0xbc422c40ab8156 0x19bc1c684a30e1e 0x474222886b078e) (w 0x51e41785250e7a 0x162c3758567094d 0x66612c851f0a42 0x19dc0d4c1430fb9)) (q (w 0x71e33c81c1887e 0x129c2488307085d 0xe4c387866e83bf 0x147c2c584ab071a) (w 0x19c446f8147105e 0xbc4456867f0976 0x8d40d5845f08b6 0x51e340867d023a))) (q (q (w 0xe7c33780ab0bad 0x175a055c38d0726 0x97411682431046 0x1cec1e385590a4e) (w 0x237c2bf87ed0156 0x10fc33b83dd0c9e 0x8b40cc40ab824a 0x22b422d81a3044a)) (q (w 0x19c425d867f0ece 0x51c31c81670156 0x1604327811d0d02 0x19dc1ee867d0c42) (w 0x1142055c125087e 0x14aa0a3c3c90916 0x11cc0a382d705b6 0x117c22d80070096)))) (q (q (q (w 0x6ac46388770246 0x47430586730cca 0x19c425085810ea6 0x1e25b867f0972) (w 0x8941258247098d 0x4dc09f872b0346 0x1c31c81670afe 0x149437584d30e7a)) (q (w 0x237c12f85210a46 0x12dc338867f0ece 0xf7433e80ab0972 0x19e43a9843f0cee) (w 0x193c09281c70c42 0x1bac0ef84a8800f 0x96428f85210b16 0x68c0d38225045a))) (q (q (w 0x19f4456845908b6 0x1a0408e860b0cca 0x1e21e80068097 0x12ec055c1c10ecd) (w 0x1c28e864f0e5a 0x237c338411d8d02 0x1474327882f023a 0x175a08ec681000e)) (q (w 0x8b41218229014e 0x2960b380a504ba 0x782091c1430afd 0x68c2a0830b00fa) (w 0x143c11284cf094a 0x9042048443080e 0x124c2b8822d047a 0x12c12c825f0922)))))) (q (q (q (q (q (w 0x22b409186210ece 0x29433884bb0cfe 0x10fc33b83dd02ce 0x494327860b0ce6) (w 0x1c2c4857b0a3a 0x19e408e86390d02 0x237c055825e8097 0x19c4003851d0c9e)) (q (w 0x19e402584b70972 0x5a40c54007887a 0x19e400381910097 0xe4c1e34007887a) (w 0x1e003867a80fb 0x1092052c2ab059d 0x25406b40ab854a 0x12ac20a837e823b))) (q (q (w 0x162c3bc855a8247 0x51e13883a2824b 0x1dda0ccc2df00f9 0x12fa0d3c13700b6) (w 0x3c27c406980d2 0xc144852a8383 0x12a415b8313008a 0x33406583c5078e)) (q (w 0x1cf42c480bb0172 0x145c28884df09aa 0x8ec04b839f043e 0xb7c3a0825e808b) (w 0x71e1ca882a8173 0x9820efc30908f5 0x14443e041e18ac2 0x21d416741f98a3a)))) (q (q (q (w 0x27425f42018dba 0x1960328068840f 0x117a034c4e304c1 0x15dc130845b03be) (w 0x77e26184cf09c6 0xa32104c8cf0be1 0x88211bc4270036 0x5fc21241238246)) (q (w 0x56440a423d82ee 0x1254186847882b3 0x74c0f6424b8922 0x4f40de4269839a) (w 0x12b421c86ba827b 0xade0ff825a8523 0x136215cc1ff0ba1 0xbd422e430785ea))) (q (q (w 0xc2e0b288208613 0xc362f0843d0bc5 0x332188c43f0bc5 0x4dc0c643138dbe) (w 0x10f4346435d8322 0x7ec0cb825e86f3 0x17f444986fa832f 0x1d9440743a38efe)) (q (w 0x1ac260440380d6 0xe4c25444078a3a 0x196c21e865c8813 0x108e21e8698882b) (w 0x57c217c19d0315 0x1e9c10585b682bf 0x1e9c3e285ba8417 0x233c03185b48863))))) (q (q (q (q (w 0x10d405544338652 0x10e60ff86ce8157 0x167209dc5310275 0x1f92221c5af03fe) (w 0x206a228c7c10a2a 0x6f222ac34b03fe 0xf9c24741bd8282 0x1ac31143e787d6)) (q (w 0xac06143eb8cde 0x30e01680be8057 0x302015c24f0055 0xea127c051049a) (w 0x9401e445b804a 0x3e4080859888bb 0x924122888288db 0xae615c85e688df))) (q (q (w 0x11ce31381ff1151 0x117a23ac0530125 0x1c1a23cc1ab05ea 0x11ee30986ab0cd6) (w 0x11fe36583930d15 0x6061288181017d 0x78a245c7550ae1 0x1752247c13700b6)) (q (w 0xe542ea449781c2 0x5de0bb8134893b 0x128e07080eb0b31 0x128e25187a90b35) (w 0x1972252c0dd0bb5 0x16ea254c5c701fe 0x16d2259c0ed01ce 0x16ca25fc0ed01fe)))) (q (q (q (w 0x173a073c0e701c2 0x39e07385b501e6 0x178a079c6ad0269 0x1372260c6d1073e) (w 0x1c2c42c88290556 0xa0c43c8837107a 0x4ac0de44d387ea 0x13661f783fa837b)) (q (w 0xd0226fc7930849 0x225c31d44e58506 0x1fbc37385d889e3 0x171c1a6867a89e7) (w 0x1406450867889f7 0x4a28ac0af01a5 0xee01d803f0532 0x10ca0c2c185058d))) (q (q (w 0x41442d429983ba 0x6c60d881d8858f 0x1bfa022c0e10089 0x26c3a340e1846a) (w 0x10ce04d85e883b3 0x148e31d83990ba5 0x1712207c183081d 0x18f2295c67906a2)) (q (w 0x17d2298c6390696 0x128e25185a5094a 0x4f2252c0db0bb5 0x544269413d8256) (w 0x1a6a0a8c8370802 0x134e367867b0696 0x1f7a298c5310c95 0x137c41d40eb81d6))))))))) (q (q (q (q (q (q (q (q (w 0x12fc2f744df855a 0x3f42d045418966 0x15261de84bc81fb 0x1094167817f0f25) (w 0x5fe0b482ad0316 0xfa6308866907d1 0x156e05680a70b9d 0x17ba07ec0fd0b75)) (q (w 0x22ac1484497892e 0x159e40382908ac7 0x8421a803505dd 0x10940c582cf0dba) (w 0xef41488169055a 0xbe423545738a92 0x9dc24181b30aeb 0x1a9421a83e11162))) (q (q (w 0x1094213823d0f7e 0x10fc2b1818b0dba 0x15cc00d801d0522 0x1bac41c44838a92) (w 0x154e2ac85530a4e 0xf2422684490aad 0x127432844498aa6 0x3e407685ce893b)) (q (w 0x3b42fc4497892e 0xa7404545538cb2 0x8f40d0408b811e 0x3c01e429d8f7e) (w 0x6cc17c87fe8aaf 0x10dc1f08277026a 0x109c3df86dd086a 0xa442568563084a)))) (q (q (q (w 0x1ab42a4801d0036 0xb3a212c5730906 0x5a44604437803e 0x152628d87088907) (w 0x17e22b9c10f011d 0x7415842ed85da 0x40407f85968b07 0x182e07688848baf)) (q (w 0x1682310c0a7092d 0x3de23685d501ee 0x11b62fb80ed0cad 0x15d231cc0af01ad) (w 0x2c418044818902 0x15d605787708603 0x6f226cc4d91079 0x165422c415982b2))) (q (q (w 0x193e04a87c0837b 0x822180c2ab0601 0xab426e42098532 0xfa621583e88533) (w 0x166226ec0f50b2d 0x16ca32cc0f101f6 0x11c43cc44dd89ba 0x5940a246658486)) (q (w 0x19c635682768cdf 0x13721bcc3790d15 0x10c430e44dd8cb2 0x10ce21986928cb3) (w 0x166607480df0b31 0xdf2339c43d0bf9 0x1b9c2a286778142 0x19ee21e86a88a8b))))) (q (q (q (q (w 0x1a0634c80ed0cb5 0x16a235dc0ed0ca1 0x1aec2f946db8202 0x1a0634085fa8d77) (w 0x1bfe2f980df0bb1 0x17542dd80db0bdd 0x1c1e07285b281b7 0x1c2e402805f0dc1)) (q (w 0x169236dc6db0d31 0x175e2eb85c101f6 0x1c1a386c6bb0d05 0x37c2fa470781be) (w 0x1c3e24b86530bb6 0x92a38fc75d0195 0x3f4329424b8aee 0x1c4c32e40fd8bae))) (q (q (w 0x16d407885ce8aef 0x191206dc0db0e0e 0x3d42cd45d78e4a 0x1f9c12f47138b9e) (w 0x178c07c869a8e4b 0x1a7c07686008e5f 0x189407685ea8e63 0x89c00d88bc8e83)) (q (w 0x1c4e2cc8712844f 0x7cc0fa81a30f3d 0x32a3a3c1431032 0x8242f5475589de) (w 0x1d841994209919e 0x1d863a4882a8ebb 0x1d9606586e71199 0x1d9e0b388b9084d)))) (q (q (q (w 0x20ba3b8c025017d 0x6440b647938a3a 0xc4c432416d84ba 0x66c2d64313812e) (w 0x1e7e0a9813c8f33 0x17fc2f282c70b59 0x197c07680f90202 0xd601a80c68f53)) (q (w 0x1c8e3d487230d39 0xb4413f843f0d7d 0x1ea434e86b109f2 0x17fc06f85e50796) (w 0x1ea434e865f0e46 0xa9436343cb8d9a 0x1ac41b786cd087a 0xa41b742c98592))) (q (q (w 0xb243d4869d0d62 0xf2c06c83d506de 0xb263d4869d0d62 0xdbc16482bf059d) (w 0x1ac41e580d907aa 0x31a15fc7a90d3a 0x60e21d81850306 0x1ea434e82e9057d)) (q (w 0x2fc0448042830b 0x10e1ea836f005a 0x3a42ff80d901a5 0x28c32f81850b5a) (w 0x3a407a85ff0bca 0x61632f81850b5a 0x16b407882c70bc9 0x172407285ff01f6)))))) (q (q (q (q (q (w 0x2fa0c2c65f030a 0x220215fc0250146 0x1be432f42c9841a 0x1be606584e70a9e) (w 0x1c8e0b281eb031d 0x59444887bf0269 0xbbe01c82ee8f53 0xe023d5c1ab0805)) (q (w 0x214419947c585ea 0x16ec031861c8fbf 0x196610586588fcf 0x7923dbc1ab0f6d) (w 0x2842a447ff8356 0x192412a863a8a93 0x13cc3b2863a84ab 0x17043c5870a89e7))) (q (q (w 0x1c2a3b2c6530c4a 0x59c392470b81ca 0xa8429a815c8e4b 0xe040b882b302bb) (w 0x14b4111821f0cee 0x117c2b8856f09ae 0xe6409241718142 0xa860b1842e824b)) (q (w 0x30a159c0e50fd1 0xe4c1e240c38766 0x14d638e803c8767 0xb3c16882a30b19) (w 0x9fc3f1458d8e3a 0xe541bf478b84ee 0x12ac209837e8fc7 0x231c24687e48827)))) (q (q (q (w 0x152c287806b10f6 0xbd42a3856d0ebe 0xd1c1a4852e8a8f 0xf243b688548fd3) (w 0x26c3f1476d869a 0x159623885648fc7 0xb6616c82dd09e9 0xb3c168828f1089)) (q (w 0xe1400e8386851f 0xe1e076865c85bb 0x102370c6e104b5 0x1172021c0430382) (w 0xdbc1ea84f9001e 0x3cc061c0510186 0xba4021819f033a 0x37c2d585c70bc6))) (q (q (w 0x1ab406c80e901ca 0x10e06985fd0cba 0x4d2079c43f0d11 0xeea061c2e90186) (w 0x8ac0ed41c18556 0x7ac430807a83b7 0x1942047c08f03b6 0x235432241db8dfe)) (q (w 0xdec2a58527087a 0x1c1e581db05ea 0x8340e5886108d6 0x63c04781f50f3a) (w 0xc9409a801f055a 0x1f2c3eb82770646 0xe3415e828f0382 0xba444d829f0972))))) (q (q (q (q (w 0x10e02180c301a6 0xdba061c43d0bc1 0x10c1ea81eb854e 0xf52021c2e91136) (w 0x7fc31b428f86de 0x1f64021437b8c96 0xba43ec404385d2 0x7ae0f5889a8797)) (q (w 0x1ac12a88890e3d 0x186c21580e084ab 0x18bc3b7861d0c5a 0x1c235877f04aa) (w 0x1e7410681cb10c2 0xc8c192808f03ea 0x3c27c87d704ee 0x640c7803d026e))) (q (q (w 0x9e414f84b9086e 0xe341e5804305a2 0x226c17483d5057a 0x6740c881eb026a) (w 0x10fc3664043833e 0x20ec021408f8d7e 0x7043e5404385d2 0xa8c1b783d5074a)) (q (w 0x10a070c4b905d2 0x10e44d80e105e6 0x38633080df0bcd 0x70634680a10c8d) (w 0x176a0f5c4b30ca5 0x1d6c463420d8f5e 0x1c5433e42558662 0x32a15ec05b0547)))) (q (q (q (w 0x10f436343238eba 0x16c03582a2864b 0xaa411b42a38d62 0x62c0a6857e846f) (w 0xe401a43a582ce 0x17d407281ea806b 0x1e3a0f5c5410b82 0x1a6a1e5c2d107a2)) (q (w 0x11b434a43d189f6 0x2c4053879088db 0x1f2415682648967 0x9c01d44fb8802) (w 0xee0b38420804f 0x22aa2a0c0630661 0x160a344c0730352 0x1f6237fc01b0f02))) (q (q (w 0xb423c7c87d0072 0x102215dc2d30576 0x7c2204c67708ae 0x1f6411541f18e46) (w 0x16642fe4457886e 0x10f42b4479d8cba 0x1ebe21e865a8ad3 0x12e432983950a15)) (q (w 0x32c27481250cc6 0x200e2f786510baa 0x14741aac01b06a9 0x16642b48284900b) (w 0x36c17488af0f3a 0xe541e345698e1e 0x1cf430184b90bea 0xd5428f8525024a))))))) (q (q (q (q (q (q (w 0x139c065855b0be6 0x8b40db8569100a 0x29c04a82d5044e 0x7436e80b1015a) (w 0x1c3c17485a0824b 0x17bc2ea880301ba 0x2c400e82d3024a 0x8b404a80a7015a)) (q (w 0x6dc22b82d5044e 0x49638281e900b6 0xac41ef833b0fd5 0xfcc09a41e985a6) (w 0x5041fc84690362 0x5e400f82d303d2 0x1c1409287a11016 0x75a092c227036e))) (q (q (w 0x5060db84690962 0x74c0a081a51161 0x4940f981ef029e 0x6ea092c1b7044e) (w 0x7c40f6412f825e 0x17bc06e85a08283 0xafa06ec7130baa 0x4540214105820a)) (q (w 0x9e09480268087 0xc4a08ac11f0589 0x2b43d4411f81be 0x6c6244842482f3) (w 0x1a520dbc7b90bd5 0xd7446841bb8972 0x1b7442982ce83af 0x7b604d85da83d3)))) (q (q (q (w 0x13fa0f7c6fb0bf9 0x79c23541f18856 0x39c25285c083cf 0x7ce2a9869681cf) (w 0x17ba060c1810181 0x17cc2f6860310d6 0x5360a688128303 0x1802113c7310cc1)) (q (w 0xdec30d42bf836e 0x18bc21c865c858b 0xd560ff882c8627 0x166a1bdc2350e15) (w 0x10ae2f785fd0336 0x46419041818302 0x174c121864c8643 0x8d443944398f0e))) (q (q (w 0x1296155828c88af 0x1f740a283f9084d 0x1a24423801d0036 0xcca258c0d501a6) (w 0x68227fc1e50eb6 0xe414e8163029a 0x10fc361414d81aa 0x1cc0a6429d8da2)) (q (w 0x20ec15688ab028a 0x536148887d0036 0x154e06b808701a5 0x16922adc8b50da9) (w 0x3dc2ed865301ea 0x15a621c863681ef 0x4522ccc19d06ed 0x1fa0b7c21d02de))))) (q (q (q (q (w 0x67c441407f8512 0x1a5e3c68289833a 0xa243da813f05d9 0xa240c6846f048a) (w 0x1dfa122c0db048a 0x36c12282ed9046 0x226c00c803e848b 0x1b0e06c870f05d2)) (q (w 0x1b0a34bc12b0d2d 0x17dc361c70f0086 0x11bc1764245848a 0x48a122c2450d2e) (w 0xe8c2ff41238476 0xe8e3a487c085db 0xc4611983110c85 0x17dc2ee80df0cad))) (q (q (w 0x2440ea808c88df 0x190e06f825e83ab 0x26604c88cb0ba5 0xeb61da85dd0759) (w 0x26644480990c75 0x16722bcc5790195 0x168a32bc61d01d2 0x20aa34bc65101d2)) (q (w 0x1bee17a88550ef6 0x16cc2e080f90b75 0x3c607885da8b67 0x1c2e31284030be9) (w 0x19742d580e90bf9 0x195e32b85ea8e63 0x1d6e17a85470ced 0xa0c3bdc2ad05a5)))) (q (q (q (w 0x1ea623887e48f3b 0xa6e233829b04ed 0x171218ac3150119 0xace33c85fb0566) (w 0x168c2d783070b61 0x119e34b85f2860f 0x168e2ff86f90d39 0x1b9a33cc4b90da1)) (q (w 0xc5234bc82d0dbe 0xab437143158636 0xa421b80208dbf 0xb3a371c7d9054e) (w 0xba4021803f0032 0x1b0c06d46f981b2 0x1c4a237c46f01ba 0x1c3c38385dd0df2))) (q (q (w 0x4ac3e946c38b9e 0x1f741fc86f28257 0x10f421f85e10bbe 0xab406145df85a6) (w 0x97a061c5e30bbe 0x75e293850f03ae 0x96612c844f094d 0x1e2a227c0d901a9)) (q (w 0x116417883a10ea2 0x114c0a3817b07ae 0xe862078420828f 0x103e223844d0989) (w 0x20b2068c0a301a1 0x59429444218e7e 0x196a0bcc8a702f2 0x9da262c5a90336)))))) (q (q (q (q (q (w 0x14a614188790576 0x127a2efc80d05f2 0x10f436441e783ce 0x1c1e21e86ce8df3) (w 0x33c065802f040d 0x44c3cc865e840f 0x10a406f854c8e27 0x2b41f182430bfe)) (q (w 0x29c05885e50ab6 0x90e0b382290daa 0x1a721f1c2a30c61 0x6a435f44298976) (w 0x19f22a6c6cd087e 0x112239fc34b0f3a 0x18c439f865f03fe 0x12dc36981850a9a))) (q (q (w 0x1536366843f0d7e 0x1e2e2a684b90d39 0x1b32081c10310b5 0x5e23ccc6c7087a) (w 0x207a3dcc0ad0d62 0x1c8e0b288690e46 0x742bf87ed05a5 0x1c8e3cc87230f5a)) (q (w 0x78a3e9c25d0cbd 0xa8c3f747eb8406 0x884318851709aa 0x62c0c6815b0286) (w 0x23c04b823b01b2 0x17fc2f286490daa 0x1e041f187ee8547 0x71428e815b09ce)))) (q (q (q (w 0x64404b823b04ba 0x364151808f0cbe 0x19242f285ff0daa 0x152c29387d28547) (w 0x1a3c2ad809b06fe 0x364167829f1132 0x10f436381910476 0x1a3a1f1c6d50bca)) (q (w 0x25404d87ef8fb6 0x8c0ae48038d62 0x2ec110837f02e6 0x8e26485130ef2) (w 0x2ee06c851f0fa5 0x1a3c0aec0af0fb5 0x36435880bb0046 0x156a0b9c6c71006))) (q (q (w 0xe42d6817302ba 0x64421e86c707c6 0x1b542f2823b0d62 0x10f440186c682bb) (w 0x16b40cd81c502e7 0x43606c810d0cbe 0x88420785130175 0x1a741cf817301b2)) (q (w 0x5740c5815b021a 0x19242f2823b0d9a 0x150205dc2a30daa 0xdbc32c410d86a2) (w 0xe340b684bb07aa 0x12ac35f82e908ee 0x111c21f86c70b5a 0x96c358843d0336))))) (q (q (q (q (w 0x1e8a0aec6cd0cbe 0x8140c9800300ba 0x17242d680cd0196 0x41c08881130bfe) (w 0x1abc33686150176 0x96c0a4815d0436 0x144426a851d0b12 0x71411a82210a2e)) (q (w 0x1a3a02ec4a10cbe 0x17941c68393055e 0x10f41cf86c7019b 0x71411a86cd081e) (w 0x57602e869d0cbe 0xc940ae878b0da9 0x1e2c3cc416d8d9a 0x206410882c882e7))) (q (q (w 0x18403585c90c62 0x174324406180b6 0x1e0202ec15b02ce 0x1ac030863102c6) (w 0x71606485a30327 0x20620e5c1cb0ed1 0x7c169420580da 0xd6c25b86d28423)) (q (w 0x20b4324423b8b92 0xa8e0ff81850e4a 0xabe16987ed084d 0x149c32f878904b9) (w 0xaa434787e30a96 0x6140c782af053e 0x1e64059821b0322 0x20bc2a187fc8167)))) (q (q (q (w 0x1b4c10584488593 0x8ec3c084b70d9a 0x61416486d5011e 0xa7c154868f0cbe) (w 0x1e640c8818f055e 0x56c05985e50206 0x17920b6c18502da 0x1e6408181690166)) (q (w 0x1f72059c7b90c92 0x18c432f8759026e 0x16c05985c90d12 0x5b404a879901ae) (w 0x6140c887b90c92 0x14fa059c7990096 0x2843f7416d83ae 0x1e743cc41d78c92))) (q (q (w 0x153436a423b8cfa 0x6140c5815b02ba 0x57605985ff0142 0x1922164c6b10fb5) (w 0xb24347815d0f6a 0xaf20aec87d0f32 0x61435885a3038a 0x1afc05985ff077a)) (q (w 0x1bba0e2c6cd087e 0x16b433e819d00c2 0x1cec16f82790506 0x2cc2ff8185038a) (w 0x1b3421f86bf02ba 0x6740308754838b 0x7242d6867d0b26 0xb6c16f83bf0532)))))))) (q (q (q (q (q (q (q (w 0x19b416a844505ae 0x2cc2ff81850d5e 0x1b4c25b86d502ba 0x10fc35f81c50e7e) (w 0xe7c06640618d9a 0x2cc2ff81850a16 0x1cfc36984b70daa 0x1b3421f86bf038a)) (q (w 0x64c33e406180c2 0xd14030805b09ca 0x1b3421f86bf038a 0x8f2030c0b30bfe) (w 0x1924050868f0552 0x2cc2ff817d102e 0x336030809502ba 0x8ac0e683a51101))) (q (q (w 0x18404a8167102e 0x17fc35881d7019a 0x18603080950166 0x153c198884f0791) (w 0x2ce27584e70ebe 0x1cf41cd82d90791 0x20bc11a85250dee 0x1860308798819b)) (q (w 0x1d320aec2e10dd1 0x17fc28e80a109ce 0x41c41785ad0b92 0x2ec38981130222) (w 0x1924030869d030a 0x18421440bb8daa 0x25402e818e8227 0x1ac43d887db0fda)))) (q (q (q (w 0x5ec030869d030a 0x5ee36a823b0652 0x25405080d30bfd 0x63c24780d48327) (w 0x139c3a986c10bfe 0x18c415181ff0a3a 0x2ec0c9805d0f02 0x1b5432f817b0d1e)) (q (w 0x8ec030869d030a 0x1b3408986d30c92 0x176030869d0972 0x68446887290bfd) (w 0x15fc1d287bd026e 0x7fc28e87530f6a 0x18c425d86d30546 0x1c8c11d80610d3a))) (q (q (w 0x1740b9865f0daa 0x50c0c3881880c3 0x23640b3872300c2 0x90a030c05d02e6) (w 0x197c03087b50322 0x1e6402e817311b2 0xbd40b8405d811e 0x23e0d4841480c3)) (q (w 0xa0c16840bb8e42 0x5ce0d188c28227 0x170a0bdc0ad02f1 0x10f421f85c50f3a) (w 0xcac1be41858b8e 0xe4427a41878782 0x216c2d94193871e 0x71606c85c1097e))))) (q (q (q (q (w 0xb8c15d802d0831 0x1c7442482768393 0x7160e285ba839b 0x13fa0ebc05f0309) (w 0x75c2de423b85ea 0x90e00e82d283af 0x1c1c36442998506 0x13411f81ae8547)) (q (w 0x9740fd81f705ea 0x147433081e50666 0x13ac27384d10ebe 0x9e4035880f0e3e) (w 0x63c1698633026e 0x19fc07086910bce 0x2c4053801d0dfe 0x1acc05682990c02))) (q (q (w 0x64410d80950c2e 0x22a2026c4cb0316 0x1efc2a882290f76 0x12ec387404d809a) (w 0x1de42c5841281c3 0x67c3058288835f 0x67409a421b833a 0x1cb42f6419d833e)) (q (w 0x165a0cfc5ef0c06 0x16d2114c59b01ca 0x3ee11480fb01d2 0x8a60508235043d) (w 0x5240d581f702dd 0x5be3ba82228293 0x17211fc2fd00b9 0x6d402e41b38366)))) (q (q (q (w 0xa26234805c836b 0x17214cc46b00b9 0x114c24242bd87ba 0x99622982648593) (w 0x17216bc46300b9 0x118402e42d988ca 0x52e0a5805c85b7 0x17217cc2f900b9)) (q (w 0x114c18242fb85f6 0xc1623e805c85fb 0xee2192c45307c1 0x200402e432988a6) (w 0xd6e281805c8657 0x1721b7c7e100b9 0x114c1b4437d9066 0xdfe299805c86d3))) (q (q (w 0x1fd21cdc55d00b9 0x121c02e43a588a6 0xf06437805c8773 0x4f20a8c45302a1) (w 0x120402e413d88a6 0x566229815887bb 0x172180c4530601 0x114c3cf43e18f42)) (q (w 0x99e229826687c7 0x207a092c12500b9 0x114c181441388a6 0x106622984fa8607) (w 0x4ba214c77300b9 0xa6c02e412f88a6 0x79e0f3805c8537 0xaba02ec5df00b9)))))) (q (q (q (q (q (w 0x110c2d042af88a6 0x114e2bb86468887 0x48a230c1ff0cc9 0xf92091c09b0732) (w 0xaf424143e58ec2 0x119605180d688c7 0x11a637b886d0789 0x11ae3e4801f0315)) (q (w 0x11f628e8753118d 0x1206341834b0d21 0xe540ec8047078d 0x185c34f86610bce) (w 0x179a1cac64b0d66 0x1962242c69f038e 0x12e431244878216 0x12fe30e80f9091f))) (q (q (w 0x216c264c7410c39 0x12fc2e883b509eb 0x12e426443b581b2 0x13ee029871c8993) (w 0x28c015824f0c4d 0x67422d400d801a 0x132400680a3049e 0x3631483b501b2)) (q (w 0x3600684bf0ba1 0x16dc30e80ff091d 0x39430e400d801a 0x1874080848e8057) (w 0x17aa006c00d0b3a 0x187406f80a3809e 0x36422e424f8ba2 0xf3c23a43b5849e)))) (q (q (q (w 0x4143a0445b85d6 0x18a404986d90c3a 0x116c27d824f01b2 0x93c06c8629076a) (w 0xed6012824e820b 0x94222dc2eb07a9 0x2fc06381d3014e 0x36425d83af0f2e)) (q (w 0x942006c24f001a 0xb1c3a040c782fa 0x20c1da824f001a 0x216c3a0400d820a) (w 0x1874006803d05d6 0xed412780d90c52 0xed43148534801b 0x364006808d00a6))) (q (q (w 0xf52006c24f02ea 0x36443e803702ea 0x93c006800f09f2 0x22422d40838c52) (w 0x22600784f900a6 0x13e40168033051d 0x20c05f402d801e 0x18a427c8089005a)) (q (w 0x34007824f01b2 0x93c06c84f4801b 0x13c32b400d801a 0xac2db400d801a) (w 0x9ea006c0a3001a 0x1c2437381ad0006 0x98446c855f0c36 0xc2417a845907ae))))) (q (q (q (q (w 0x1e740a380070c46 0x12e425d8635116e 0x187c30284e70b02 0x13c2f5800d0c52) (w 0x10f4431886707ea 0x111c25340038c5e 0xae11a882f001f 0x186c0b380a70825)) (q (w 0x18d430e88b70056 0x218c00684b90976 0xc2c4851d0c5e 0x218c231862a8007) (w 0xc31784b9087e 0xce1d684b48057 0x18dc2e980f90c79 0x22624286908107))) (q (q (w 0x1a42046c1ed0d05 0x3c2051c5e70136 0x21c432940f181fe 0x4d2078c1c501e2) (w 0x14643d440ff914a 0x51e05683a4820b 0x59e32381d90bc5 0x1220d6c3a3038d)) (q (w 0x10f41e8404985ea 0x147429b83310a02 0x50c38241c584ba 0x143c0f1886283a7) (w 0x74c0a341ed8a7e 0x74e0f68330828f 0x7b621c87cd0cc5 0x6ea127c3990ef9)))) (q (q (q (w 0xcc35c41bb877a 0x9bc11682350466 0xdf2019c3f107e6 0x94613a83f307da) (w 0xfb421f87350d49 0x1ab2137c6ad07de 0x6ac1be428f887e 0x190401980a10eee)) (q (w 0x9d41f983ed0076 0x131c035868707e2 0x9d609681330262 0x9d4354843d0d59) (w 0x4cc0968885106e 0x4dc13786290262 0x9d61f683ef07fa 0x4b409984bb08e5))) (q (q (w 0x9d435242eb8262 0xa3c43c4275851e 0xa3c1fe86a48613 0x1eda1d6c3ef07da) (w 0x34c32080950066 0x3641848251028e 0x4c4099888505d6 0x4dc13a85f70c52)) (q (w 0x9bc14786a5075a 0x1d5c15b43af825a 0x51c320803310ee 0x2214175862904a2) (w 0x12ec35a81310266 0xeb409b82750bee 0x4b4137828f0d4a 0xce1478879075e))))))) (q (q (q (q (q (q (w 0x1ab421e85910d51 0x6ec0a3c27307da 0x6e421440338066 0x11220ddc26f0266) (w 0x19d2128c1ff0696 0x12dc35a42738612 0x4cc096888504a2 0x1ab401986950262)) (q (w 0x11b442d85dc84eb 0x18a413a80d901f2 0x4cc096888504de 0x9cc01986950262) (w 0x177423285f684df 0x13fc1f2805b00d6 0xe4c43c84c705ea 0x18a40d581470d0e))) (q (q (w 0xfec09b82790e6a 0x1a541f783ed07fa 0x9bc28286410066 0xfd40998131025a) (w 0x19ea019c1bb10fe 0x1ab41f883ed0076 0xc0417e40338066 0x5a43bf403b824a)) (q (w 0xb32096c1ef0f02 0x28428d41318e3a 0x10643f8805c8267 0x4cc373414787ea) (w 0x7c3c082908267 0x7405f41bb855a 0x4cc31e426f8032 0x6ec16942738d06)))) (q (q (q (w 0x4c601981308377 0x9d601983830949 0x254054846f0645 0x9e417882750712) (w 0x4b402d80070556 0x1dc213ac1bb0676 0x5941f0410f821e 0x32c04a810f09e6)) (q (w 0xb3600d8780851f 0x13bc147846f021e 0xbc400383330a7e 0xbf418d888d04f2) (w 0xa3e17f826d050a 0x23a175c43d0b51 0x12e41bf82eb01d2 0x364237873104de))) (q (q (w 0x2fc00b878085d7 0x32c27980950222 0xec00382eb0eba 0x9c417e888d05e2) (w 0x1e1201dc2ff0636 0xa3c01d826d0f2a 0x9d417f826d050a 0x1dc13c812d00b6)) (q (w 0x15a201dc1bb0676 0x1fdc19740bf83da 0x44636486990696 0x1ea079c0f30d19) (w 0xcec3bd412d8076 0x26428541bb825a 0x217409641ed84e6 0x6ec3bf42738556))))) (q (q (q (q (w 0x13c4099837884eb 0x43c1d2870f03da 0x1e54169829f003a 0x16c03a82d105aa) (w 0x6ec13a803b05e2 0xcec19483170636 0x43e139812d066e 0xa5c41b82d90455)) (q (w 0xfd4169805d003e 0xcdc148824305a2 0x4b419d810f0376 0xde409985d683db) (w 0x7b417882d3053e 0x9d40dd827300b6 0x9da099c12d0676 0x4c415380190aae))) (q (q (w 0x3641bb80330e3a 0xcec01d80750266 0x43e096810f05f2 0x99425d81510289) (w 0xb4400f875105f2 0xcec087877b05a6 0xee019803b025a 0xec19d83d3108d)) (q (w 0x43c2ba82fc821f 0xcc01d8751062e 0x6e41fc83b8821f 0x6c2c1812b031e) (w 0x34c05688470f9e 0xba425c84bb07a6 0x1d4408782f90076 0xcec3a1410f8066)))) (q (q (q (w 0xec3ec82d101a6 0x9b43c2410f821e 0x43c03980a505fe 0x1bfc06940a58076) (w 0x50c129412d87a6 0x4b40524131831a 0x29601d810f00e6 0xbfa087c1310315)) (q (w 0x1e12096c033094a 0x4b4136827105de 0x29437f80d3021e 0x198a087c03b00e6) (w 0x196c32e863703e2 0xab4469412d8ca6 0xbbc0694131814a 0x4ce41b829708d6))) (q (q (w 0xe340f18507078d 0x1ef414a80c50862 0x46c027821700ae 0x1efc069812b0342) (w 0x73417c82d508d6 0x99416d82f900ba 0x44c0a381370266 0x29402d829107ea)) (q (w 0xcc01d8337021e 0x741538019003e 0x43c03c8131055a 0x176044864a8033) (w 0xfe427f81a30511 0xb42044c13704f2 0x63c02780890f2a 0x20c400f831905e2)))))) (q (q (q (q (q (w 0x29402d80d30212 0xbfc17e810f000e 0xec00c806f003a 0xcc14680198556) (w 0xcec19980068227 0x4c6178805b04f2 0x44e01d80af0225 0x4441e384b708fd)) (q (w 0x1f434d41118d32 0x1f625b86d106f2 0x17434d834b0ff1 0x10f403e810302f6) (w 0x16c16782d50222 0x64052803b05e2 0x44c03c800704f2 0x153c29c87790676))) (q (q (w 0xcc08781310a6e 0x1740b483c080bb 0xbf417f826d050a 0xb4c08980190676) (w 0xc6c13740198032 0x3c417381cd0fae 0xb4c16882bb01fa 0x43c05280790676)) (q (w 0x176019801901b2 0x63a03ec0d9108d 0xa14069801b0112 0xbfc136831900fa) (w 0x364178805b05fa 0xec02e806f000e 0x1760878019001a 0xec00c80d90a29)))) (q (q (q (w 0xd8c38b401980ba 0x9da01dc0330672 0xcc1d8405d8066 0x226019875080fb) (w 0x1c5a052c0330fa9 0xcc09a410f8066 0x44e01985548223 0xeda098c03306e9)) (q (w 0xcc38a41338066 0x51e019828c826b 0xcd20bdc033074d 0xcc3e841bb8066) (w 0x78e01987ca839b 0x10a0f6c03309f1 0xcc0bb40438066 0x7c6019871c82ef))) (q (q (w 0x7a210bc033046d 0xcc2c641e98066 0x8de019829a8457 0x6720bcc03302f1) (w 0xcc016419d8066 0xce01980fe805b 0x1faa028c0510179 0x96424840bd80c6)) (q (w 0x160411685ef0af6 0xf5c0538459102e 0x1dfc23884a111b2 0x3fe2c785210bfa) (w 0x17bc0cf8235001d 0x17b42c785210942 0x11c417a80ff001f 0x1e742f840ff8bfa))))) (q (q (q (q (w 0x1dfc1cc85cf01fe 0x3fe2fe843f0bf2 0xaa43e48301001d 0x1dfc23880ff0be6) (w 0x3e2fe843f0bf2 0x3fe2f7842b04b9 0x67e406801909c9 0x10fc33341138226)) (q (w 0xaf437942438cd6 0x96621e866884a7 0xab4136c2af031d 0x19ac21e866902d2) (w 0x5760ae80a484df 0x964121826f04a5 0xaf40ab42438cd6 0x9be25b817e84b3))) (q (q (w 0xa0c108c2110f01 0x67c1af810e84e7 0x12e4241410f8506 0x3b43314275857a) (w 0x106c195805c84ef 0x1fcc0654285886a 0x168407185ee851b 0x832071c0fb0b76)) (q (w 0x3ee11686a10616 0x2e20c0c7030301 0xe3c40840b98202 0xa02106c2430722) (w 0xcfa140c05d046e 0x8de11b828105f2 0x15f400f840d06dd 0x136200fc2bd046e)))) (q (q (q (w 0xdb40a842378506 0xe1c2fe4281833e 0x2241e3869a851f 0x11f427b429585aa) (w 0x104016803e852f 0x1cc4016c2e90086 0x7041bd40418b8e 0x15ac3f2429b8c8e)) (q (w 0x191c0e08586854f 0xabe0d784e88553 0x18bc189806b0dc1 0x70c10642d98cba) (w 0x153c24983c50766 0x13ac27382870dd6 0x203c3b183730806 0x197418980ed00d6))) (q (q (w 0xb6e367862f0d56 0xa2c10642e789a6 0x12541e283b30386 0x139c375854f0926) (w 0x32c1b9880909d6 0x612180008387 0xf62106c24304f5 0x90c297427b8486)) (q (w 0xbae12183da8517 0x22177c243082d 0x90c0b540098486 0xbc612188e282d7) (w 0x192022c2430089 0x90c3f440658486 0x5f3 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218255339962374),(1,1013409982253522998),(3,1753174),(4,19109802627395240610011181250072821792),(6,12214255649),(7,1039917390181825225978125156382),(12,1728663),(15,1058472920454709362),(17,69288159443515199456957103638206169105),(19,792728652911673489),(21,123707273224246),(22,1013397887625928849),(25,15637840044),(26,66498631664601462463430801),(29,119311441272983),(32,68007981023081538437521432),(33,123706937647249),(34,309515236545769524621889232925),(35,58654213782778251633642296189116481565),(36,103367400765086945107173401),(37,1925296),(38,136351992594552),(39,12215115830),(40,56826191963904516446953612),(44,534854176828936409132123234440),(46,14228750536),(48,284758249185828964745806757919),(50,1751930493898842135),(52,213862125977699),(62,119311441690777),(63,25942769225122153660669548427196984680334556897306),(65,1008908581581832225),(68,15101231313),(69,55616786528941771532173456),(70,8265123215508995792923),(71,15503646784),(76,8043618172539943247899),(81,9150566931048664883227),(82,123709622509772),(85,139103993176234),(89,10588867995857487921174),(92,34155733486830477442940945),(93,1499200),(94,11437526309087280939033),(95,138550948626493),(96,623988277582909994478114914452),(97,1277980),(99,1135011022429913265),(102,528139004677211781937263213393462801203217),(104,87971601817750),(109,86871888822305),(110,86871888756769),(112,136899802136609),(113,86871620321313),(115,8264852999535111446559),(117,12987016787981636984849),(120,123155772538913),(121,15436824666),(123,123155772473377),(125,1135030263949819965),(126,123155504037921),(127,11806627855084101566494),(129,10671595673),(130,2535600816705977789725482202652727),(134,12618117929805699014681),(135,15503990999),(136,12081004712),(137,136904701567180),(138,3911160132179417456680),(142,10671538203),(143,19647221500728248306376718),(144,136354945843366),(145,940939013525403961419945697309),(146,12550856818),(147,14905419600110310195234),(149,12148154512),(150,623992510225258172893209296925),(151,9334894774494520754291),(152,136903761952921),(153,139103053611165),(154,15503909014),(157,1765467133854670854),(158,837770698042974323),(160,102816686727334),(162,15436529834),(163,14698496154),(164,52174531574135881825911143057186021425),(165,139104663519338),(166,15436341403),(168,1117019716349255795),(171,136354945843383),(172,8523413677836462268531),(174,1058469622054576326),(175,12550774929),(179,460560846853634004508767567904),(181,15089702383366206349318),(182,103668599058188042988945439),(183,1400651923061030938),(184,284758249185828961997027688479),(185,127005942538291),(186,14564114486),(187,98967926169768),(188,12550660250),(189,1139531116342493384),(191,2064619),(192,623987673119901099171604856862),(193,76171071383316655280201876),(194,14429650968),(195,856683826994317094600625569815),(201,117269494288334069109948482),(202,123617129618052973334986786),(203,11806208971389213605905),(204,106390084321065885076029457),(206,12081045649),(207,15503917271),(210,12550815917),(211,50478224155869445255217178),(212,15772475575),(214,2332717292293651395036583345496090),(215,126035128862779262621941786),(216,126456119107681),(217,100617462112370),(218,102816485367922),(219,819742001720664094),(221,14564384979),(222,1445719259778662482),(224,981886980864598043),(225,1349350269887736214376938461898709597021224982),(226,318541518162692394696279579037572241031190),(227,12765583798204147130397),(228,923325895078510737),(229,1040433231030558870),(230,995413729243398294),(231,116560246309013),(232,134702725243050),(233,579410947757369242907366965270),(234,7969808679346279465096),(235,83566574952471),(236,29319808829438023770046493),(237,981871590655082529),(239,4125806661722910743014263376384913609589063714),(240,224307486441571),(241,123709890977992),(243,616567892599378012461369319538),(244,15906537674),(245,123155906756641),(246,123709890822301),(247,15436333086),(248,14228791441),(249,1035951070201561121),(252,11843327642267988451354),(256,123160135024784),(258,1040432681274564761),(259,7890565457472423925014783756255249),(260,963870386419859479),(261,1116992773347090489),(262,222653386473478),(264,15503769783),(267,15772434651),(269,6641625090540633333793),(275,1117015863494377505),(276,94905288935630121780789279),(277,127008291586193),(283,1117019716349272279),(285,284753715308082447079826571286),(286,129206173704365),(287,120410953375858),(289,67),(290,842260001467932702),(293,1010272715659251607974130942004),(295,104576695600647841765367834),(296,36574175444400187866800160),(297,15772475506),(298,284752808613717738307371589654),(300,1117021915707793522),(304,194620672491619),(305,3911052058432072990726),(306,15705333875),(307,990912328907726963),(308,103916131229862),(309,1008925627905581208),(310,129206173646963),(311,2040043),(313,15503909047),(314,129208120254578),(315,1134975282328117279),(317,224852409729030),(320,1040455773166182515),(322,76473302905780356982857842),(324,134155586650226),(325,1837523629186318408),(326,18136064199188913963876374),(327,86868935581729),(328,1917158),(329,109412682432649),(330,12987462705919008931872),(331,284745856257174233466464870422),(332,134154512908402),(333,539798076791228337436114542617),(334,16913318012),(336,15772000401),(337,16644915320),(339,126034796857414182844719159),(340,4422025842051427950707680817176598),(343,86745039725303814443991066),(344,15436792010),(345,708172432527603088907829780506),(347,11806461178467179749408),(348,9150404801458388541468),(349,1679558),(350,129208120270962),(351,1116992773749678110),(353,129206643695786),(354,1116994974383554617),(355,10671595665),(356,1135041810500321395),(357,103370832332375810365915223),(358,15503646875),(363,134705409581170),(364,614073269742803600643432112154),(365,41209759550164439123129315812410908698),(366,14765744338),(371,337597330710339233214384632903416863252506),(373,216056316706822),(374,10604134430),(375,14942272545964605792262),(376,15053106169082507141192),(377,13624410271),(380,15052993577442018517068),(381,120410819158130),(385,119861331779699),(386,136905641074802),(387,7505115550092362133623752429551632),(389,12617998493),(390,15704752156),(391,4612122915974116933661),(392,8486340029203354198075),(393,136351656575033),(394,7859263322892843270280),(398,15772467382),(399,284753715345052498618726211606),(400,4543715367559922951336616822702216),(402,15436898419),(403,73752592536779443454320793),(406,62871484833978003927744538),(426,96718677800160054364004384),(428,124807925784691),(429,124259646742642),(430,401447),(436,1121516168412733555),(441,29319698112917294823981078),(443,123155906691105),(444,15705260122),(446,9003029041347177382002),(458,5030592235064020652215315697631264),(461,1121520564580032626),(464,1135036313881780394),(465,12802558334100885135386),(469,309519768837001462063827255318),(473,12987070831177367224352),(477,1135028616763613340),(481,136904701657257),(485,119310300487824),(486,123709890486426),(488,1008923974476628057),(494,1139528917520367730),(495,15705358563),(497,837770147884507251),(498,37782326473739374294351901),(499,206716307021912),(500,579393721486876025016562384936),(501,8043744286519219970071),(511,127000640020519),(512,127008761372838),(513,26296202859679909463449626),(514,981870488190722141),(515,11843201539279130345503),(516,517286689366230118061172669833153459150879),(517,136904701657289),(519,37783101264017565484982304),(521,842273197286178931),(522,1916992),(528,13023964301730452537376),(529,128657893761120),(530,136354878382177),(535,11611226257),(537,9298140883638609731611),(539,1704107),(541,138554371571884),(545,1116992772810154000),(548,36574175444400737622622240),(551,10671538209),(552,287236849089221411937397956634),(553,102265051283517),(554,299610809352780439751368302624),(555,37782916774043986778521632),(560,309521584070553915114050027549),(561,138554237575282),(562,10671595670),(563,981871589849776161),(564,240188176162134633739417026586),(565,15503909040),(567,10604478497),(571,15772262545),(572,111829881506892948957519927),(573,33853022344527157685223464),(575,9298212975316300472413),(576,9150593986729276547159),(579,9150598470542459920441),(581,1670871199909281824),(587,86871888371745),(590,981870487184056384),(593,1008893188419747873),(596,83570400698401),(598,1884267),(599,136354877866097),(600,15771893919),(601,1135030263950303325),(608,1134992875521319005),(609,14315123789751604543522),(610,1053921485226065969),(613,16644882552),(614,3514649),(615,15089887040847405711394),(616,3449143),(617,1117015867252408409),(618,3514655),(619,3547451),(622,702645114417717281),(623,138554237092010),(624,3547421),(625,3187043),(627,3383583),(630,1117015865104793657),(631,3547423),(638,1950089428668399638),(640,8634085150470546735193),(645,29319845686869884500394006),(647,3547447),(648,3383611),(649,3416379),(657,8043618171438351753274),(659,3547457),(660,1040449725651288166),(661,8634040080387332194393),(662,3514715),(664,9150593984536695742522),(667,3383639),(669,284755528881373903497283764246),(670,3514711),(674,27808651527885493341773846),(675,859166961513258265664530341919),(676,27506087995559712257204238),(680,102816485294234),(681,119307683184793),(689,1884374),(690,37783396492986989851140125),(691,15436890282),(694,3449203),(697,65288783368158364753363089),(700,27808651527870649867649046),(706,1540342129074257942),(707,284744042757759830836367278102),(709,3416445),(714,3039553),(716,1008903634921177121),(723,126453501796368),(747,15704997946),(784,842260002139545633),(796,14698143894),(801,11806208971939439173661),(807,11585253399457786454071),(812,136351656902713),(823,15436570806),(824,116561924391024),(825,10604077086),(827,12765561280206010277919),(828,15100510320),(832,1053965468711075873),(836,129204898488471),(843,309512515282083774287235506198),(861,981871586695659553),(864,86441553801713007995387935),(865,711654507393851420),(877,8634085111984552419361),(878,1654985),(879,1933547),(880,19647258430245742634549270),(881,13960323217),(882,11437373169657520209951),(883,10551947470165694996502),(885,3449209),(886,120406858768467),(887,26599578080260235488083990),(888,8264979067335235330075),(889,1925346),(890,15436873824),(892,136355146301553),(893,284754017687192385712879280150),(894,29319698112917294823981070),(895,14362796187),(896,2892091),(900,10551947470165694996494),(901,4543710409148386094868209466605594),(902,1008926173902356513),(903,123155906789409),(904,708131022280062442320593084447),(908,15033229408),(909,15436562490),(912,1884224),(915,15101116561),(916,123705729663121),(917,11437526296992653131814),(919,1008892085954682913),(920,86871083188257),(921,2629947),(923,19647258394216945615552526),(924,123709487833241),(925,1622097),(926,3514721),(930,3383643),(931,571983612040409045366091284506),(932,2842939),(933,2580767),(935,29319845686888028321480733),(937,3383607),(941,299616249518986732075724759071),(942,1292580927314640918),(943,3449175),(946,4543799548086983461980589080707103),(947,129207784407227),(949,9150593984536427307062),(950,284755528844462396549617623062),(951,123707272953910),(955,18136064257745605194104854),(956,3416411),(957,1925318),(958,12765664863547799822362),(959,15704768542),(960,15503646890),(961,15503810743),(963,1134992872366907451),(966,1532080),(967,10805797009),(968,1135030266030686301),(969,15200680102428179562528),(970,123159598211216),(971,136351858475181),(973,3039543),(974,15772475607),(978,9298275992726473170974),(979,1116976274834137143),(980,916113412467674390415538610231),(981,284752505349182113926925770778),(982,15772434587),(983,15704399936),(985,352295),(990,1548461),(991,1392809),(992,11585073225236054728730),(993,1396207697464320022),(994,12765664862997775466522),(995,123709488177302),(996,15503909066),(1004,1704091),(1007,1670883296013762582),(1010,111829918476942290041921591),(1011,819738700904136727),(1021,127008023134358),(1023,11437499272096353927190),(1028,16926990841650492131721238),(1031,10551929453568162258970),(1036,127005942538390),(1038,1819510327235371014),(1046,11806479192865622130720),(1047,11806479192865622065184),(1053,1925328),(1055,123616834470152191827386402),(1056,93696068076206599713513494),(1057,10551929453568162258958),(1059,13288865951),(1062,12987052816778589241376),(1067,12618090910408166268998),(1069,10738720925),(1071,57491443557272826046161021473946484742),(1072,14430109878),(1073,15704965174),(1074,11806208973588706598929),(1075,15436529718),(1083,11437499272096421175334),(1085,12617969311018801094687),(1086,1441947),(1093,1360027),(1095,139103993348269),(1096,12550774938),(1098,123705729687702),(1101,15101149329),(1102,1117015863091470423),(1103,1117015867252736089),(1105,1058472916629209118),(1109,15772467414),(1113,1117019716348993704),(1116,111613048217770),(1117,12987016787981905428497),(1121,127005942538418),(1122,1040418382992457758),(1123,11437499272096421175318),(1124,11811512359),(1127,963870386016215063),(1128,11437373169657520111647),(1129,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456980,get4 s2456980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x81a03fc24300fd 0x90c06642078486 0x64e1218192819b 0x178a056c0ad02f1) (w 0x324073417981ea 0x266064809881cf 0x1fea073c0e70ec9 0xe2a121c19f0606)) (q (w 0xaac05786390032 0x8fe11f86fe85fb 0x1b7217fc2ab028d 0xb043ec43018556) (w 0xc0e17f823f05ba 0x137c100823d004d 0x22ac0e68071022e 0xc0c02e835b07be))) (q (q (w 0x78c155817b0036 0x8fc05482dd0602 0xbfc16682fd05fe 0x1c61f181a0804f) (w 0x6c3c083250acd 0x9e1558027028e 0xaac3e4801b0289 0x45e1558147004e)) (q (w 0x82415980cb0ce5 0x126424d84e70122 0x4b425e825d0a3a 0x46425180c3017e) (w 0x233c44e86ee839b 0x12dc10c877f0642 0x4ac0dc8289039a 0xb04251801104ce)))) (q (q (q (w 0x9e436e805d03e2 0x25400382cf05aa 0x2bc03d80b10152 0x21f40c887bf004e) (w 0x6c0c783f9042e 0xaac08b82b105a6 0x227432c81d28373 0x12f40bd83150412)) (q (w 0x8240e2417b800e 0x4c40ea41c5800e 0x12dc05f812d038a 0xdc0ce870f02f6) (w 0x6e413887950f1e 0xb3c16a82790dba 0x9c057807b0162 0x21f40c880a90186))) (q (q (w 0x63c1fc8217026e 0x45c15882d30036 0x1964370412d8556 0x1dfc18a8415119e) (w 0x441c280bf01ba 0x78c04484b907a6 0x85c096889b0976 0xb4c3df818f07f2)) (q (w 0xaac15882cf0dba 0x2c4054801b012a 0x45c01380af00f6 0x1ac3ae880e8023) (w 0x1dfc0358862804f 0xaac00881468153 0x1a8413b8602815f 0x1bcc3c083248163))))) (q (q (q (q (w 0x2104249411782d2 0x7e412e412d83fe 0x51e09a80068263 0xaa4201817b80b6) (w 0x6e60e086470356 0xf120e2c3250de5 0x14dc39e832f0dda 0x196a0e6c51d0a4a)) (q (w 0x74e32e843d0962 0xddc0f1c0d910b5 0xbd43ef40f781ee 0x7e61eb82bd08f2) (w 0x30a10bc3bd01ed 0x3640e980f903c6 0x14b40c38856847b 0x7e423c856f0a7a))) (q (q (w 0x3404a842707ae 0x1e0435d8021000e 0x2bc15682790506 0x17b43bd8169004a) (w 0x8f424b88a3048a 0x7e42134187842e 0x1aec01086210c6e 0x9405782ad00d6)) (q (w 0x9e4141800702d2 0x3b411e8497042e 0x3b405d800d0ef6 0x3b42f64021830e) (w 0x93401a41878c6e 0x1df201ac4970436 0x7920fcc2210e92 0x17c404421780b6)))) (q (q (q (w 0x72c40c42038406 0x1cac3d982228397 0x80e0d582028437 0x8fe3e08733056d) (w 0x145c39588c90445 0x5bc43b42458a1a 0x28431b416f82b6 0xec0cf424d8ca2)) (q (w 0x3bc2ea403b826a 0x18f2077c4dd0b42 0x54c0bb4187830e 0x1a02133c18d031e) (w 0x1bc2274277887a 0x7c416740f181e2 0xaae1a2819e8553 0x4a156c2c701e1))) (q (q (w 0x4e01e803f02aa 0xab407e806f01a1 0x61201ec0d901e2 0xf40f1873901de) (w 0x1be0378728807f 0xf341dd80150025 0xa4009401587aa 0xb1c00a8365014a)) (q (w 0xba406c84b900de 0x4e057803d007e 0x5646280e90b51 0x67c0f9843f051d) (w 0x1f40cf81f30e32 0x4c0f5837705c6 0x1cc407485a68053 0x4c0718367033e)))))) (q (q (q (q (q (w 0x17ea01ec02905d2 0x1cc401e843d0dbe 0x12e417281ed0306 0xb8406c808900a6) (w 0x4c17480e301ba 0xd9c0cf87210052 0x4c01482e901c6 0x9f400c833c8053)) (q (w 0xf540f6803d8f8e 0xddc06e8367007f 0x11ba037c0d901c6 0x3641ea803d03da) (w 0x1a0201ec0130052 0x7cc01484411076 0x17201ec013007a 0x1bc1b583630dc6))) (q (q (w 0xf6009803d0052 0x36c0e480a5007d 0x364037803d03d6 0x67c014c0290026) (w 0xd8c1b58528807b 0xa601483f5007a 0x38c01e81c90149 0x4c01481eb01b6)) (q (w 0x9f402e401381b2 0xf63df81108053 0xfe22180e9057d 0x1761a081bb0685) (w 0x1b6c07c82c70bc1 0x1be1de865b0d02 0xefc168827904a9 0x1bc059408985aa)))) (q (q (q (w 0xcc414383c8814b 0x3461ce82f105f2 0x1d4c421800503c9 0x1f02002c06b09ce) (w 0x144c04080b5016e 0x231c2868509099a 0x1a4c18786828103 0xeca05ac5d90ca2)) (q (w 0x1bac1f340b78842 0x1b9c05084eb0386 0x3be16d82ec81c7 0x13443af812d065d) (w 0xe4c2a240f18dd6 0x84c09e40f985ea 0x4b6378868281fb 0x231c09ec2570291))) (q (q (w 0x1474002816a8293 0x6ac41f882f0262 0xd2c37c4155846a 0x564459418389a6) (w 0x1acc0c9857882b3 0xd2403582f50142 0x1c3b584810696 0x6ee128868c830b)) (q (w 0x143c26b8149105d 0x11242fe41498a4e 0x72615081808387 0x134a0f1c06b0ffd) (w 0x70a0f2c34b095e 0x70e2f78601057e 0x19120f9c06b063d 0x1a2c316865b0e22))))) (q (q (q (q (w 0x4ee175813a8427 0x17420f6c1ed07a9 0x8d42b2823f0056 0x95613388188057) (w 0x1b2a0ddc1bb0d21 0x81212bc6d1087a 0x72c12a4205842a 0x8cc11f41cb8286)) (q (w 0x1b5c11a87c084ab 0x1d1a143c6610c66 0x7d40b942a180b6 0x13a428986970452) (w 0x28411a82a10dce 0xa86291846082e7 0x16c035801f000d 0xaae1558006803f))) (q (q (w 0xa7c16a875f0595 0x1c242a486fd09d6 0x172a156c2f50142 0x1a7c1b9807d00be) (w 0x7fc385405f868a 0x1f63b5834b0356 0x7ca158c32d05a1 0x1b040bd42b38696)) (q (w 0xa1c28b84d50dce 0x14c2143c0a10c66 0x1e0215bc345033e 0x226c0ac8265083a) (w 0x56408b8264857f 0x2ce05986e6822f 0x1a160c1a904c9 0xb2e1a2834b033e)))) (q (q (q (w 0xc4c0dc42cd8892 0x18f20dcc1170c5e 0xadc32582c50892 0x13bc03286e6856f) (w 0x6ac26181df0ae2 0x100c0bd880880cb 0x8c4117806503f6 0x2841fa819b0262)) (q (w 0x1a40c240658356 0x1c17a81f302e2 0x1a631981ab0d3e 0x67c141873b00bd) (w 0x1942d7847700d2 0x18cc14386c90942 0x10f41fa86b30c2e 0x45c0dc82b70142))) (q (q (w 0xe443a2885e80bf 0x242a7802f00ce 0x1dac42682ad063e 0x5d416f819f000e) (w 0x7fc27684430c0a 0x1a615b80a107ea 0x9440bdc2ab0891 0x18920c2c59d0b4a)) (q (w 0x1c03e806b01d6 0x1cf4373805b026a 0x97c28e852509ce 0x32403481850336) (w 0x15ca034c2b70142 0x16c0f885d100a6 0xbd418f82b103b2 0x5d401d80070ed6))))))) (q (q (q (q (q (q (w 0x7d40ff820b09da 0x16c2c340eb8142 0x6160cf813502ea 0x1f40f984490c49) (w 0x1a40758185000e 0x10f415b80a100be 0x17e08b80c90372 0x188c12881ff02f5)) (q (w 0x17c348868d0d06 0x75c404405f822e 0x192c25c828680d3 0x67c141815c80fb) (w 0x2c1a7813a81d7 0x234443d809f0666 0x1c17a880f00d6 0x139c3a9853701d6))) (q (q (w 0x66c12f85d70a3a 0xcca005c60707ea 0x1c17a806b02da 0xba4168810f04f2) (w 0x186c162800b0b3e 0x45c02f81b900fa 0xe5c03382628017 0x1d1401186e70f8a)) (q (w 0xbc28e851f09ce 0x1c119811f10ca 0xc0cd80eb0ba2 0x7fc221860510c6) (w 0x27e21e80a100fa 0x5d41b381ab00d1 0xe5c1314069833e 0x19c3a280230f8a)))) (q (q (q (w 0x1b84017851d0a3e 0x66c119811f0c86 0x1814001859d0ba2 0x1a400387ab0142) (w 0xe050843d013e 0xbd4013802b0edd 0x43c393800704f2 0x1f400580a10006)) (q (w 0xe02f81170372 0xfac1d584b90d25 0x1a4431181ff021e 0x45c02f80030c76) (w 0x10f40d486808007 0x2e076869b0192 0x143414f853d0b09 0x1ac2a388c70702))) (q (q (w 0xbd4005800d09da 0x61c113870d025a 0x4c07680070192 0x364020400b8006) (w 0x167c01685b88047 0x231c3cd8306804f 0x4c003803f0972 0x7b2015c00d0356)) (q (w 0xac4168834504fe 0x9c050802b05d2 0x45c006806b0d86 0x1c06c80c905ea) (w 0x4c07280df01d2 0x16fa013c00b0006 0x9c0ed8467005a 0xc06c80e50016))))) (q (q (q (q (w 0xec00340038192 0x187410185bb0566 0x93432886530176 0x1234153400b8c6e) (w 0x7cc360840309d2 0x10f432d80eb000e 0x2c05d861d0356 0x2e31b824d0ca2)) (q (w 0x196a013c0030175 0x14c21e80350096 0xe4c16782a90162 0xe340f583770ca6) (w 0x1b940ca85608057 0x8e40b8850f04c2 0x1ea4228843d0ae2 0xac25c866308e2))) (q (q (w 0x151c3ad87c5053e 0xbd4013800d0356 0x2c009800708de 0x93431b86610cba) (w 0xc30486550ca2 0x72a001c3f50192 0x8dc0cf400b80b6 0x9e400586ee804f)) (q (w 0x9cc108800709a6 0x9e4377400b8382 0x7d440c805b0422 0x1c34c81830892) (w 0x28437c8273087a 0xc00582590bae 0x2c13a85d68017 0x12e412b402b8006)))) (q (q (q (w 0x2c13a802b02e6 0x9641bc400b8006 0x191a005c00b0006 0x133c17c402b856e) (w 0xee0018252806b 0xfe312876b0891 0x4d2020c03b0bad 0x67c1a280e300b6)) (q (w 0x14e317869b0d9e 0xc4c02982e7000d 0x28400580030d36 0x7fc43140538082) (w 0x17c224842280bf 0x108a033c19f068a 0x17c01f806984a2 0x14c37c8067000e))) (q (q (w 0x19e201fc03b0016 0x43c00382d9046a 0xfc02080a10016 0x1a5c25c86ca80a7) (w 0x17c431806b087a 0x14c37c810f000e 0x2c01d8041007e 0x9c1288006807f)) (q (w 0x1a3413a82bd0d06 0xfc31183790d22 0x2ec005c0030016 0x1c1a580b2807f) (w 0xaf400f8653004e 0x18dc328800304ea 0x2c01f861d0cc2 0x2e005865d0f5e)))))) (q (q (q (q (q (w 0x9403b826900a1 0x1e040e5819d0036 0x1a6a00dc143031a 0x7e07680c904ee) (w 0x394064802308dd 0x5401685c48047 0xec00f8023087a 0x2c23780d901ca)) (q (w 0x1eba001c0030192 0xe001865d0076 0xa005c06b01e1 0x20740f14003815e) (w 0x14743a98005041a 0xd2002c1ab04ba 0xf1c25582b5085a 0x1be200ac5930ab2))) (q (q (w 0xc3200fc31303fe 0x2fc37085d7012e 0x960c882448047 0x1cac11181390229) (w 0x1c6a016c7530a22 0x5bc0c540358006 0x147412f819106ba 0x104435586bd005a)) (q (w 0x7fc11f8231045e 0xb60d580f30142 0xee3a985110435 0x20fc1e383910515) (w 0x14742a7825f089a 0x183c1a983570076 0xb421f84490d46 0x6ac0ff823f045e)))) (q (q (q (w 0x3cc05081b110ce 0xc01a84cb0dea 0xee0cd80b8805b 0xc14880af0059) (w 0x162c2048228805b 0x147428f85110e8a 0x12e414e403f846a 0x5fa016c02d0006)) (q (w 0xb4020c2910942 0xb600187210006 0x14625c81b10de9 0x1741ee80ab0051) (w 0x87c11081a302b6 0x1b8428e805b0a22 0x112c125402984b6 0x1a8c30786bd107e))) (q (q (w 0xa9413e867080a7 0x11ea02fc2cf05a2 0xe442d58357032e 0xa540f883c9071e) (w 0x14c21f805f05aa 0x1bac28e854f04be 0x7fc14884eb09ce 0x97c0d1802480a7)) (q (w 0x1354029851d07ba 0x12d2012c1ff09ce 0x51413e82850266 0x94065805b00ba) (w 0x8bc11883110296 0xa442568029045a 0x9643381ff0142 0x1c0f2825101dd))))) (q (q (q (q (w 0x132c06486f5004a 0x2840018867005a 0x14407984b9006a 0xc14e80030996) (w 0xc0204025815e 0xc3904025804a 0xc2b14025804a 0x262012c0250026)) (q (w 0x1842014c0950182 0x1ac0a3402d887a 0xd84294403580b6 0x78a020c3f5033e) (w 0xe641f240518a1e 0x176037869880a7 0x136c17888bb0061 0x191a000c00104f6))) (q (q (w 0x18ec2cf864d0332 0x17e3d680d28063 0x1a4a033c3690081 0x1712024c5cd0092) (w 0x1a037c6c9021a 0x1e943f2407d8026 0xf5c23c82bc812f 0x27e1ff80bc8133)) (q (w 0x8ea055c1370eed 0x16c09b837904f2 0x2ce01281ee8163 0xc7205cc05b0239) (w 0x2e411f40bb83ba 0x7fc2f48787052e 0x144432780d68173 0x20b41d5851d00b6)))) (q (q (q (w 0xb1c2cf40bd846a 0x18f431b80830202 0x171c0fe80b68107 0x3e432840b787a2) (w 0x1d2c11440c18ca6 0x1ac06040c98d82 0x18c27e40c18bde 0x1242e6853f03fa)) (q (w 0x17a421981ac8093 0xbd40248103017e 0x6ac33186a10d26 0x1f9c1a6853a8093) (w 0x18e2ea81030b76 0x96a024c0490c99 0x2540e640cb880e 0xae015863681bf))) (q (q (w 0x18042fa834b0385 0x1f9c044876c81c7 0x127408186590b76 0x194c328834b0012) (w 0x260ee86090cc2 0x226081807908c9 0x6ec34140e583ba 0x8cc226813081d3)) (q (w 0x134c2f380a3072a 0x1c07482f50596 0x76412885e68147 0x3a417a80a302ce) (w 0x23412a40a3800e 0x236051869f0bb6 0x1c071800901ca 0xac05783f50822)))))))) (q (q (q (q (q (q (q (w 0x1e740ee80bb0006 0x3ac05d40098176 0x16541aa402b8012 0x17cc25c8603012e) (w 0x17bc3008007015e 0x2405d80030bda 0x41c42d40a38056 0x3a625c800881cb)) (q (w 0x2bc07482a10c99 0x28c00480e50ba6 0x1bea074c6370c96 0x2bc1a886510102) (w 0x121c2dd87e70baa 0x19840e9810b020e 0x2e2040c1dd000e 0x1b5a05cc0bd0972))) (q (q (w 0x39405e80b90972 0xae402986d68173 0x1a4417a81030972 0x2bc05c87a703fe) (w 0x28c07481ab0102 0x77401580070012 0x2401085f48013 0x3a010c0bb0006)) (q (w 0x25c11a81050ada 0x17cc25c86010c06 0x18040db807d015e 0x17b401085ef03ba) (w 0x3e00480bb0006 0x34c00e816904d9 0x2600480d9001e 0x1d3c1e387010279)))) (q (q (q (w 0x35c0848078801f 0x12c3d6805f0342 0xaf44478121027e 0xaf400188a3004e) (w 0x8600481dd0176 0x8405d800908c5 0x1e5c0a781108013 0x67a010c09103aa)) (q (w 0x12dc004402786da 0x17e06086628057 0x18630180610d25 0x34417b840f0009) (w 0x15642b8815508be 0x5240fb81fb0a7e 0x17cc30683eb0196 0x774003868d0d0a))) (q (q (w 0x122a002c2350356 0xe4c04c85fd081e 0xfd420880050192 0x8d41eb81ab000e) (w 0x17d4064868280f3 0x104402f806100f2 0x1e61eb81ab000e 0x1b7a040c083030d)) (q (w 0xbba041c02b0876 0xd428580cf005e 0x90408181270bda 0x13bc2dc825d017e) (w 0x7dc0fe81fb0a4e 0xb7c01d819b0ab2 0x18ec2cf83930062 0x18dc323863d0c9a))))) (q (q (q (q (w 0xc605d86070c7e 0x2ea01ac1810be9 0x78201dc00900ce 0x1a0c306800502aa) (w 0x1c34686850d26 0x1b4403285b0800b 0x1406486190d6e 0x17c1e18111037e)) (q (w 0xd401d800700f2 0x122405d83f50822 0x11dc01881ab0012 0x19601580af0106) (w 0x2fc3c881f90169 0x9ac2a98103012a 0x54c164849f068a 0x6340c881a10256))) (q (q (w 0x107c0ad83f707f2 0xb3c16984770586 0xa9413881e900ce 0xc40328067000e) (w 0x11dc057802b0012 0x11dc07b80bb0106 0x2bc01d40658106 0xbd402980628077)) (q (w 0xe4c01d800700be 0x194c33186510356 0x2bc01581dd0c6e 0xac217803080bf) (w 0xc6057806502c6 0x138c2bc83490325 0x98405081f300d6 0x1a4c030860305ea)))) (q (q (q (w 0x12030c1ab0d6e 0x6ac06480cb03ee 0x724002c235000e 0x1c03283f500c2) (w 0xec018841100be 0x18605d802b015e 0x18435080050be9 0xac05d83f50822)) (q (w 0xec018805f015e 0x1d4c10b80d6800b 0x20bc098851d012a 0x63c11a8191026e) (w 0x1c00280490316 0x17c01881ab0076 0x1940158163015e 0x152c09b8050800b))) (q (q (w 0x16642f786770312 0x1944258839305ea 0xac31b86530cc6 0x2bc002807d01b2) (w 0x62a018c06502c6 0xee11e81630b32 0x1ac09680ab0311 0x58c03e85990bea)) (q (w 0x14c2ed885b0102 0x1a84341823505ea 0xc404081ab0076 0x1f406c80650056) (w 0x2425d80af000a 0x1e92002c0bb04a6 0x8d407f4009804a 0x14148402b8c06)))))) (q (q (q (q (q (w 0xee00284148063 0x175c05780890119 0x9940a880030efe 0x12e40ee8031000a) (w 0x102c02040038076 0x26c1d1404184ca 0x175c1868453038e 0x12dc0014049800a)) (q (w 0x1dfc25b80248007 0x2bc058884680a3 0x14406980d51116 0x36403e85d70356) (w 0xde2001c0050006 0x1c0648051815e 0xc43bf80250082 0x175c0d5800304ae))) (q (q (w 0x115a029c005082a 0xe7c207800f088a 0x1a642e28103061a 0x7f411a843d0d4e) (w 0xbd4024400f817a 0x171c057810306f2 0x1c0fe800f0d36 0x14c05e801f0082)) (q (w 0x175c20a800304ae 0x12ec0ee80050062 0x105402980bd003e 0x140ee82570bae) (w 0x12ec012400f8006 0x12a4081828e8083 0x17421e869b0e5e 0x1043bf4049882a)))) (q (q (q (w 0x69c44540538092 0x14c06980d5012a 0x175c20a82350356 0xc00780d904ae) (w 0xaec0894003800a 0x1f0c445400f8506 0x142eb405f80b6 0x7fc166869880c3)) (q (w 0x1401d82a3087a 0xe41e540638062 0x67c2358861108e 0x101422a40658506) (w 0x194003808908a6 0x1a6c32e81dd015e 0x18c01285fd0d9e 0x10f402e40638062))) (q (q (w 0x17f202ec00500c6 0x17432e872f10b6 0x176012806301b2 0x17c0694063896e) (w 0xdc417d832680bf 0x19611583050752 0x19e002806304ad 0x16a4421802f0001)) (q (w 0x27403284e70e7a 0x1b84011851d0a4a 0x18c0168235105a 0x3c003806b0d4e) (w 0xec0188067087a 0x14001806100ba 0xa640d180448003 0x19418282fb0186))))) (q (q (q (q (w 0x5ac40740238456 0x147401782f109ce 0x16a4417873708ae 0x7ec1f48023098a) (w 0x8d41a483470002 0x1c03586a7005a 0xc4033843d001e 0xc030805d0076)) (q (w 0x37c370402f800a 0x81a022c235105a 0x13142d480cd014a 0x2011c6a70046) (w 0x8c1a4802f03ee 0x3c003806b005a 0xec0188067087a 0x14001806100ba))) (q (q (w 0x139c20787928003 0x140ee821308fe 0x112011c43d046a 0x428085c503fa) (w 0x1c031806b0046 0xc4033843d001e 0x14030805d0076 0x115c222874e8003)) (q (w 0x8e11a839f081e 0x231401180890619 0x77421e800f0002 0xec02e80610006) (w 0x600280670062 0x7043608393055d 0x9c00380af06f2 0x19c11a803100ba)))) (q (q (q (w 0x4362803b00c2 0x2bc14d4003800a 0x19c01d80030b8e 0x138400a40038002) (w 0x20bc0fb81fb00fe 0x11c28f83c7105a 0x130404d8469035e 0x1aac30982350bc6)) (q (w 0x5408180b6802b 0x3c00380af06f2 0x436280030bfa 0x14031806100ce) (w 0x234c018803b00ba 0x60028049000a 0x17c44a40038972 0x27c24a40158216))) (q (q (w 0x1c29585c500de 0x8c09180508047 0x1bac072830d002a 0x144429b87450b16) (w 0x147428f85210ea6 0x95c1518355021e 0x94018801f0efe 0xec000806103ba)) (q (w 0x425d80050006 0x5600280530007 0x7e2d480f50bc1 0x7c011c2f31135) (w 0x4002843d01ca 0xec00a800301b2 0x16ac42d8178800b 0xec002802301b2))))))) (q (q (q (q (q (q (w 0x5400180d90002 0x13c21286f48003 0x219a001c0010166 0x6a42f540058002) (w 0x5600180250002 0x72a00fc001009d 0x5400f80238d12 0x56443140158006)) (q (w 0xc000801504ca 0x96402788a2802b 0xc00a877f004f 0x218a016c001004a) (w 0x940018015004e 0xf2431e40158002 0x1494288873d043a 0x68c116825d0a3a))) (q (q (w 0x99c02b88c3018a 0x46c100812b0f2a 0x64444f82d50072 0x56c00b843701a6) (w 0x1e0c0c6807300da 0x23c0e587811116 0xc01680150286 0x56148826f0007)) (q (w 0x20ba013c4b70005 0x8d41c9840f007e 0x2bc31180270c6a 0x186c31786250bd6) (w 0x6a4013c0010c3a 0xdc4049402d802a 0x85402a80370072 0x1dc0bb807103e2)))) (q (q (q (w 0x1e040c68161086e 0x99420080fd0396 0x54013802d0286 0x7e00f80278006) (w 0x34c21b803900e1 0x1e04445818d02c2 0x54013801f0286 0x7c1298862803f)) (q (w 0xa32013c001002a 0x21c01480c5017e 0x80416b81e7010a 0x31c01983c3006a) (w 0x230c0d98111033a 0x1bfc00b8077042a 0x16c00c815b02c2 0x72c3c0818d0f06))) (q (q (w 0x94c05782730bae 0x5401384b70286 0x31200cc003003e 0x80408d8057018e) (w 0x5c01c87950256 0x6343c180d3086e 0x64102888b031e 0x540138143096e)) (q (w 0x4c45540038006 0x1c3a00ac2910006 0x4c06c83770036 0x34a009c001001a) (w 0x50c00980179116 0xc06c800d002a 0x2cc25d80038002 0x1a240a680d68027))))) (q (q (q (q (w 0x161488013000a 0x400180410bd5 0x6f2009c001009e 0xf5c2f9802b05ea) (w 0x2bc00485ed057e 0x23c012825902b2 0xc07580070972 0xc25d80050026)) (q (w 0x2600980050046 0x12ec00480250efd 0xf4c06940098006 0x240c7888b086e) (w 0x1400180130286 0xc0d4800c8007 0xa004c0050002 0x50c00b800900a6))) (q (q (w 0x1400180d9001a 0xe33780018002 0x2002c1b50001 0x29c0004009848e) (w 0x4e1128000801b 0x200ac1650001 0x1e3400040178492 0x6e0e880008033)) (q (w 0x200fc39b0001 0x22e400040239122 0x9e0d28000804b 0x2014c15f0001) (w 0x1d9c000402b8616 0xbe0928000805b 0x2018c1410001 0x12cc00040338826)))) (q (q (q (w 0xde0978000806b 0x201cc0ad0001 0x134000403b8aa2 0x607d8000807f) (w 0x8e01d80230079 0xba020c00d08dd 0xe1488003038a 0x1892019c0150065)) (q (w 0x116329869b00d2 0x134a011c0150045 0x13ac20a800b00d2 0x2e0038863101e) (w 0x95c1bc8779049d 0x1dfc431880f09d2 0x2c07140478186 0x2e00382a30972))) (q (q (w 0x5401b80090079 0x63c1ac82d2806f 0xdc012c02d004a 0x5f426f402d802a) (w 0x1c9c0d040378316 0x4fc1ac804b0f7a 0xb41d084bd031e 0xb600a8003004a)) (q (w 0xb413281510015 0x11c0018023012a 0xc0a88007001a 0xb41328023012a) (w 0x10c0c5400b815e 0x3438780db01ba 0x2e00580150046 0x241fc87270979)))))) (q (q (q (q (w 0x1400d80130512 0x16014818f007a 0x22c1a5820906e5 0x1ec01381cf008a) (w 0x86416a8795000e 0x1efc3ec87c9007a 0x1dfc01f8095003a 0x12e40c5812b0232)) (q (w 0x94c00a8005001a 0x2601180030016 0x218c05486591011 0x1ec01380210346) (w 0xf4c1e78293000e 0xb4c3e4818f007a 0x25400e87bf0fb2 0x6409584bd0efe))) (q (q (w 0x5401180050012 0x104001800b04a6 0xb040ab40058046 0x140178003000a) (w 0x90c1408074800b 0x2402380068013 0x12dc01b8024800f 0x1a004c015000a)) (q (w 0x34008800904ca 0x2540018005096e 0xa401e40078066 0x2425d83768013) (w 0xec00a8007000a 0x34070400b802a 0x1e00280070016 0x39a005c0170055)))) (q (q (q (w 0x164104850b0002 0xa4c1be84990936 0xb4c16a879507f2 0x743ec80350efe) (w 0x464007818f0022 0x2401e81290016 0x94c00284bb096e 0x8c04a8003000e)) (q (w 0x1425d8049002a 0x6001800704a6 0x2600080150075 0x740c783f905a5) (w 0x2400f8003002a 0x600380050002 0x14018820f04cd 0xe400180010286))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h55 h59 h61 h67 h69 h87 h95 h96 h97 h103 h111 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u103 (R u87 (R u69 Z342 69) 87) 103)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456980 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1403,(R (R Z2646 u119 119) u123 123),Z3979⟩,⟨Z588,Z1780,Z2997,Z4123⟩,⟨Z797,(R (R Z2114 u73 73) u97 97),Z3524,Z797⟩,⟨(R u82 Z1119 82),(R (R Z2302 u47 47) u61 61),Z3861,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨Z634,(R (R Z1875 u5 5) u39 39),Z3177,Z4140⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),Z3616,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2356,(R Z3903 u96 96),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R Z404 u71 71),Z1515,(R u63 (R u55 Z2817 55) 63),Z4058⟩,⟨Z720,(R u98 Z1942 98),Z3318,Z4156⟩,⟨Z952,(R (R Z2221 u111 111) u123 123),Z3732,Z952⟩,⟨(R u18 Z1290 18),Z2448,Z3931,(R u18 Z1290 18)⟩⟩,⟨⟨Z519,(R u34 (R u1 Z1663 1) 34),Z2946,(R Z4077 u96 96)⟩,⟨Z781,(R u103 Z2039 103),Z3452,Z781⟩,⟨(R u87 (R u69 Z1052 69) 87),Z2252,Z3774,(R u87 (R u69 Z1052 69) 87)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2538 u81 81) u97 97),Z3956,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1412,Z2665,(R Z3987 u96 96)⟩,⟨Z606,(R u34 Z1810 34),Z3071,Z4127⟩,⟨Z808,(R u34 Z2125 34),Z3574,Z808⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R Z2326 u111 111) u125 125),Z3873,(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1497 u95 95) u125 125),Z2753,Z4043⟩,⟨(R u69 Z653 69),(R u103 Z1892 103),(R (R Z3200 u61 61) u64 64),Z4144⟩,⟨(R u82 Z906 82),Z2170,Z3620,(R u82 Z906 82)⟩,⟨Z1242,Z2362,Z3913,Z1242⟩⟩,⟨⟨(R u1 Z417 1),Z1534,(R u55 Z2865 55),Z4062⟩,⟨Z724,Z1955,Z3325,Z4160⟩,⟨(R u18 Z981 18),Z2228,Z3739,(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R (R Z2460 u47 47) u64 64),Z3937,(R u18 Z1306 18)⟩⟩,⟨⟨Z529,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4093⟩,⟨Z785,(R u103 Z2046 103),Z3462,Z785⟩,⟨(R u87 (R u69 Z1065 69) 87),Z2257,Z3833,(R u87 (R u69 Z1065 69) 87)⟩,⟨Z1375,(R u34 (R u18 Z2560 18) 34),Z3960,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1428,Z2700,Z4007⟩,⟨Z616,(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4131⟩,⟨Z816,(R u34 Z2134 34),Z3589,Z816⟩,⟨Z1182,Z2331,Z3878,Z1182⟩⟩,⟨⟨(R (R (R Z323 u5 5) u23 23) u39 39),Z1502,Z2768,Z4047⟩,⟨(R u69 Z664 69),Z1905,(R u128 Z3216 128),Z4148⟩,⟨(R u82 Z912 82),(R (R Z2195 u47 47) u59 59),Z3644,(R u82 Z912 82)⟩,⟨Z1262,Z2369,Z3917,Z1262⟩⟩,⟨⟨Z497,(R Z1548 u96 96),(R Z2885 u64 64),(R Z4069 u96 96)⟩,⟨(R (R Z772 u71 71) u111 111),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3333,(R Z4164 u120 120)⟩,⟨(R u82 Z1000 82),Z2233,Z3759,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2479,Z3944,(R u82 Z1323 82)⟩⟩,⟨⟨Z548,(R u98 Z1739 98),Z2966,Z4115⟩,⟨Z789,Z2064,Z3488,Z789⟩,⟨(R u18 Z1081 18),Z2265,Z3841,(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3970,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1442 u96 96),Z2732,Z4015⟩,⟨Z622,(R u98 Z1838 98),(R u128 Z3109 128),Z4136⟩,⟨(R Z827 u96 96),(R u98 Z2151 98),Z3596,(R Z827 u96 96)⟩,⟨Z1200,Z2339,Z3896,Z1200⟩⟩,⟨⟨Z399,Z1509,Z2789,Z4054⟩,⟨Z694,(R u34 Z1922 34),(R u128 (R u127 Z3293 127) 128),Z4152⟩,⟨Z926,Z2205,Z3718,Z926⟩,⟨(R (R Z1282 u73 73) u81 81),Z2375,Z3924,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1628 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),(R Z4073 u96 96)⟩,⟨Z777,Z2026,Z3341,Z777⟩,⟨(R u82 Z1011 82),Z2241,Z3764,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z2511,Z3951,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1746,Z2990,Z4119⟩,⟨Z793,Z2093,Z3496,Z793⟩,⟨(R u82 Z1107 82),Z2283,Z3854,(R u82 Z1107 82)⟩,⟨Z1398,Z2636,Z3975,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1404,Z2647,Z3980⟩,⟨Z594,(R u103 Z1789 103),Z2998,Z4124⟩,⟨Z804,(R (R Z2115 u73 73) u97 97),Z3525,Z804⟩,⟨(R u82 Z1120 82),Z2309,Z3864,(R u82 Z1120 82)⟩⟩,⟨⟨Z262,(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z4040⟩,⟨(R u69 Z646 69),(R u103 Z1880 103),Z3194,Z4141⟩,⟨(R u18 Z890 18),(R u98 Z2160 98),Z3617,(R u18 Z890 18)⟩,⟨Z1235,Z2357,Z3908,Z1235⟩⟩,⟨⟨Z405,Z1516,(R u55 Z2860 55),Z4059⟩,⟨Z721,(R u98 Z1943 98),Z3319,Z4157⟩,⟨(R u87 Z961 87),(R (R Z2222 u111 111) u123 123),Z3733,(R u87 Z961 87)⟩,⟨(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),Z3934,(R u18 Z1297 18)⟩⟩,⟨⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2947,(R Z4078 u96 96)⟩,⟨Z782,(R u103 Z2041 103),Z3456,Z782⟩,⟨(R u87 Z1053 87),Z2253,Z3816,(R u87 Z1053 87)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2539 u81 81) u97 97),(R Z3957 u120 120),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1413,Z2681,Z3995⟩,⟨Z612,(R u34 Z1811 34),Z3085,Z4128⟩,⟨Z810,(R u34 Z2128 34),Z3575,Z810⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3874,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨Z287,(R (R Z1499 u95 95) u125 125),Z2755,Z4044⟩,⟨Z654,(R u103 (R u69 Z1893 69) 103),(R (R Z3201 u61 61) u64 64),(R Z4145 u120 120)⟩,⟨(R u82 Z907 82),Z2174,Z3632,(R u82 Z907 82)⟩,⟨Z1248,Z2363,(R Z3914 u120 120),Z1248⟩⟩,⟨⟨(R u1 Z421 1),Z1535,(R u55 Z2866 55),Z4063⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3326,Z4161⟩,⟨(R u18 Z985 18),Z2229,Z3741,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R u128 Z2475 128),Z3938,(R u82 Z1316 82)⟩⟩,⟨⟨Z531,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z4095 u120 120)⟩,⟨Z786,Z2052,Z3463,Z786⟩,⟨(R u69 Z1069 69),Z2258,Z3835,(R u69 Z1069 69)⟩,⟨Z1381,(R u34 (R u18 Z2561 18) 34),Z3964,Z1381⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1429,(R u55 Z2703 55),(R Z4009 u120 120)⟩,⟨Z617,(R u98 Z1829 98),(R (R Z3094 u59 59) u64 64),Z4132⟩,⟨Z818,(R u34 Z2137 34),Z3591,Z818⟩,⟨Z1196,Z2332,Z3879,Z1196⟩⟩,⟨⟨Z392,Z1503,Z2778,Z4048⟩,⟨Z671,(R u34 Z1910 34),(R u128 Z3218 128),Z4149⟩,⟨(R u82 Z914 82),(R (R Z2196 u47 47) u59 59),Z3651,(R u82 Z914 82)⟩,⟨Z1265,Z2370,Z3918,Z1265⟩⟩,⟨⟨Z498,(R Z1549 u96 96),Z2912,(R Z4070 u96 96)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3335,Z4165⟩,⟨(R u82 Z1007 82),Z2235,Z3760,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R u128 Z2481 128),Z3945,(R u82 Z1325 82)⟩⟩,⟨⟨Z557,(R u98 Z1740 98),Z2968,Z4116⟩,⟨Z790,Z2065,Z3491,Z790⟩,⟨(R u18 Z1082 18),Z2267,Z3847,(R u18 Z1082 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3971,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1447,Z2733,Z4034⟩,⟨Z628,(R u98 Z1839 98),(R u128 Z3110 128),(R Z4137 u120 120)⟩,⟨(R Z829 u96 96),(R u98 Z2152 98),Z3613,(R Z829 u96 96)⟩,⟨Z1202,Z2341,Z3897,Z1202⟩⟩,⟨⟨(R Z400 u71 71),Z1510,(R Z2805 u120 120),Z4055⟩,⟨Z695,(R u98 Z1932 98),(R u128 (R u127 Z3296 127) 128),Z4153⟩,⟨(R Z940 u23 23),Z2211,Z3719,(R Z940 u23 23)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2380,(R Z3925 u96 96),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z512,(R (R Z1629 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),(R Z4074 u96 96)⟩,⟨Z778,Z2028,Z3385,Z778⟩,⟨Z1023,Z2242,Z3765,Z1023⟩,⟨Z1337,Z2513,Z3952,Z1337⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z1769 u39 39),Z2991,(R Z4120 u120 120)⟩,⟨Z794,Z2096,Z3505,Z794⟩,⟨(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3858,(R u82 Z1109 82)⟩,⟨Z1399,(R (R Z2641 u119 119) u123 123),Z3976,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1406,Z2652,Z3983⟩,⟨Z595,(R (R Z1796 u67 67) u97 97),Z3016,Z4125⟩,⟨Z805,(R (R Z2116 u73 73) u97 97),Z3559,Z805⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3866,(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4041⟩,⟨Z647,(R u103 Z1881 103),(R (R Z3198 u61 61) u64 64),Z4142⟩,⟨(R u18 Z894 18),(R u98 Z2161 98),Z3618,(R u18 Z894 18)⟩,⟨Z1236,Z2359,Z3909,Z1236⟩⟩,⟨⟨(R u1 Z408 1),Z1532,(R u55 Z2862 55),Z4060⟩,⟨Z722,(R u98 Z1948 98),Z3321,(R Z4158 u120 120)⟩,⟨(R (R Z967 u67 67) u81 81),Z2223,Z3735,(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1302 18),(R (R Z2458 u47 47) u64 64),Z3935,(R u18 Z1302 18)⟩⟩,⟨⟨Z524,(R u34 (R u1 Z1669 1) 34),Z2958,Z4081⟩,⟨Z783,(R u103 Z2042 103),Z3458,Z783⟩,⟨(R u87 (R u69 Z1063 69) 87),Z2254,Z3823,(R u87 (R u69 Z1063 69) 87)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3958,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z1423,Z2682,Z3997⟩,⟨Z613,(R u98 Z1826 98),Z3087,(R Z4129 u120 120)⟩,⟨Z812,(R u34 Z2131 34),Z3578,Z812⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2329,Z3875,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1500,Z2762,Z4045⟩,⟨(R u69 Z658 69),(R u103 (R u69 Z1894 69) 103),(R u128 Z3214 128),(R Z4146 u120 120)⟩,⟨(R u82 Z909 82),(R (R Z2191 u47 47) u59 59),Z3639,(R u82 Z909 82)⟩,⟨Z1254,Z2367,Z3915,Z1254⟩⟩,⟨⟨(R u1 Z426 1),Z1545,(R u55 Z2869 55),Z4064⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3327,(R Z4162 u120 120)⟩,⟨(R u82 Z997 82),Z2230,Z3756,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R u128 Z2477 128),Z3939,(R u82 Z1319 82)⟩⟩,⟨⟨Z544,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4097⟩,⟨Z787,Z2055,Z3465,Z787⟩,⟨Z1076,Z2259,Z3837,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3965,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1430,Z2710,Z4011⟩,⟨Z618,(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64),Z4134⟩,⟨Z821,(R u98 Z2145 98),Z3593,Z821⟩,⟨Z1197,Z2333,Z3881,Z1197⟩⟩,⟨⟨Z395,Z1504,Z2787,Z4049⟩,⟨Z678,(R u34 Z1917 34),(R Z3228 u125 125),Z4150⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2198,Z3670,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1268,Z2371,Z3919,Z1268⟩⟩,⟨⟨Z501,(R Z1550 u96 96),Z2921,(R Z4071 u96 96)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z2011,Z3337,Z4166⟩,⟨(R u82 Z1008 82),Z2236,Z3762,(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),(R Z2483 u111 111),(R Z3946 u96 96),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u98 Z1742 98),Z2978,Z4117⟩,⟨Z791,Z2076,Z3493,Z791⟩,⟨(R u18 Z1088 18),Z2269,Z3848,(R u18 Z1088 18)⟩,⟨Z1394,Z2594,Z3972,Z1394⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1469 u31 31) u61 61),Z2745,(R Z4035 u96 96)⟩,⟨Z630,(R u98 Z1840 98),(R u128 Z3115 128),Z4138⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3614,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u87 Z1211 87),Z2343,Z3901,(R u87 Z1211 87)⟩⟩,⟨⟨(R Z401 u71 71),Z1513,(R u63 (R u55 Z2808 55) 63),Z4056⟩,⟨Z718,(R u98 Z1936 98),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z4154 u120 120)⟩,⟨(R u87 Z948 87),(R (R Z2217 u111 111) u123 123),Z3722,(R u87 Z948 87)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2435,Z3929,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z513,(R (R Z1630 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),(R (R Z4075 u96 96) u120 120)⟩,⟨Z779,Z2029,Z3417,Z779⟩,⟨(R (R Z1046 u5 5) u23 23),Z2245,Z3771,(R (R Z1046 u5 5) u23 23)⟩,⟨Z1341,Z2525,Z3954,Z1341⟩⟩,⟨⟨Z572,(R u103 Z1777 103),Z2994,Z4121⟩,⟨Z795,Z2102,Z3506,Z795⟩,⟨(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),Z3859,(R u82 Z1113 82)⟩,⟨Z1400,(R (R Z2642 u119 119) u123 123),(R Z3977 u120 120),Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1407,Z2664,Z3985⟩,⟨Z598,(R u34 Z1800 34),Z3017,Z4126⟩,⟨Z807,(R u34 Z2122 34),Z3572,Z807⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3868,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4042⟩,⟨(R u69 Z652 69),(R u103 (R u69 Z1882 69) 103),(R (R Z3199 u61 61) u64 64),Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),Z2166,Z3619,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1239,Z2361,Z3912,Z1239⟩⟩,⟨⟨(R u1 Z415 1),Z1533,(R u55 Z2863 55),(R Z4061 u120 120)⟩,⟨Z723,(R u98 Z1950 98),Z3324,Z4159⟩,⟨Z970,Z2224,Z3737,Z970⟩,⟨(R u18 Z1303 18),(R (R Z2459 u47 47) u64 64),(R Z3936 u120 120),(R u18 Z1303 18)⟩⟩,⟨⟨Z525,(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),Z4091⟩,⟨Z784,(R u103 Z2044 103),Z3460,Z784⟩,⟨(R u87 Z1064 87),Z2256,Z3829,(R u87 Z1064 87)⟩,⟨Z1370,(R u34 (R u18 Z2557 18) 34),Z3959,Z1370⟩⟩⟩,⟨⟨⟨Z185,Z1424,(R Z2699 u120 120),Z4005⟩,⟨Z614,(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),Z4130⟩,⟨Z814,(R u34 Z2132 34),Z3579,Z814⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2330,Z3876,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨Z305,Z1501,Z2767,(R Z4046 u120 120)⟩,⟨(R u69 Z659 69),(R u69 Z1898 69),(R u128 Z3215 128),Z4147⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3641,(R u82 Z910 82)⟩,⟨Z1260,Z2368,Z3916,Z1260⟩⟩,⟨⟨(R Z483 u2 2),Z1546,Z2872,(R Z4068 u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3328,(R Z4163 u120 120)⟩,⟨(R u82 Z998 82),Z2231,Z3758,(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R u128 Z2478 128),Z3940,(R u82 Z1322 82)⟩⟩,⟨⟨Z545,(R u98 Z1737 98),Z2965,Z4114⟩,⟨Z788,(R Z2063 u120 120),Z3467,Z788⟩,⟨(R u18 Z1077 18),Z2262,Z3840,(R u18 Z1077 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3966 u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1441 u96 96),(R u55 Z2716 55),Z4013⟩,⟨Z621,(R u98 Z1837 98),(R u128 Z3108 128),Z4135⟩,⟨(R Z826 u96 96),(R u98 Z2148 98),Z3595,(R Z826 u96 96)⟩,⟨Z1199,Z2338,Z3895,Z1199⟩⟩,⟨⟨Z398,Z1507,Z2788,(R Z4050 u96 96)⟩,⟨Z690,(R u34 Z1918 34),(R u128 (R u127 Z3291 127) 128),Z4151⟩,⟨Z917,Z2200,Z3716,Z917⟩,⟨Z1274,Z2374,Z3923,Z1274⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1617,Z2922,(R Z4072 u96 96)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2025,Z3339,Z4167⟩,⟨(R u82 Z1009 82),Z2240,Z3763,(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z2488,Z3950,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4118⟩,⟨Z792,Z2080,Z3495,Z792⟩,⟨(R u82 Z1103 82),Z2271,Z3849,(R u82 Z1103 82)⟩,⟨Z1395,Z2623,Z3974,Z1395⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4036⟩,⟨Z631,Z1852,(R Z3121 u123 123),Z4139⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3615,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u87 Z1214 87),Z2345,Z3902,(R u87 Z1214 87)⟩⟩,⟨⟨(R Z403 u71 71),Z1514,(R u63 (R u55 Z2811 55) 63),Z4057⟩,⟨Z719,(R u98 Z1937 98),Z3317,Z4155⟩,⟨(R u87 Z950 87),(R (R Z2219 u111 111) u123 123),Z3724,(R u87 Z950 87)⟩,⟨Z1288,Z2446,Z3930,Z1288⟩⟩,⟨⟨Z518,(R (R Z1631 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),(R Z4076 u96 96)⟩,⟨Z780,Z2031,Z3437,Z780⟩,⟨(R u87 Z1051 87),Z2250,Z3773,(R u87 Z1051 87)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2537 u81 81) u97 97),Z3955,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z581,(R u103 Z1778 103),Z2995,Z4122⟩,⟨Z796,(R (R Z2112 u73 73) u97 97),Z3521,Z796⟩,⟨(R u82 Z1115 82),(R (R Z2300 u47 47) u61 61),Z3860,(R u82 Z1115 82)⟩,⟨Z1401,(R (R Z2645 u119 119) u123 123),Z3978,Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
