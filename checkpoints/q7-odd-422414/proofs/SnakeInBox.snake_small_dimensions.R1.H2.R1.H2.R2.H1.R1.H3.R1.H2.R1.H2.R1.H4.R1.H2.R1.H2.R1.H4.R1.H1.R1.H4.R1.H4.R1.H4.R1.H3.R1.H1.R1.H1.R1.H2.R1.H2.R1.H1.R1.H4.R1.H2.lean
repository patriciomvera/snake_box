import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955220676686) (lf 90119) (lf 90119)) (lf 166029477363750) (lf 16309182611) (lf 3309867)) (node (lf 113810124955787) (lf 1515577) (lf 1585337444088922204) (lf 3514795)) (node (lf 50031738707987) (lf 598083) (lf 129758144315562) (lf 9664225296)) (node (lf 1482915) (lf 15906480331) (lf 1693423836756607080) (lf 1335363))) (node (node (node (lf 4764917767) (lf 15435874405) (lf 4764917767) (lf 4764917767)) (lf 132503030800529) (lf 14094483606) (lf 3522871)) (node (lf 14161207443) (lf 1116994424494424216) (lf 958565) (lf 3441003)) (node (lf 8043618172539944263826) (lf 15503794375) (lf 1974385) (lf 10201071640)) (node (lf 819747502366670982) (lf 936862535504150670) (lf 8658034785) (lf 16643981347))) (node (node (lf 5033287691) (lf 133603213631667) (lf 1117015867118911640) (lf 3178821)) (node (lf 30238650327059) (lf 103916399583387) (lf 66528037642343) (lf 3359091)) (node (lf 1302683) (lf 1908937) (lf 64329148555347) (lf 10469507100)) (node (lf 15637881001) (lf 62127843385361) (lf 3482023) (lf 113262180548666))) (node (node (lf 17043571204107) (lf 12685058227) (lf 14698496154) (lf 3244369)) (node (lf 1253513) (lf 12685107357) (lf 136905372803241) (lf 3416479)) (node (lf 123155906756752) (lf 129207314800843) (lf 2007157) (lf 113260301500446)) (node (lf 4094009387) (lf 132506252353681) (lf 3440927) (lf 16107044928)))) (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 6241820755) (lf 3440943)) (node (lf 11879456911) (lf 66524816023607) (lf 1859683) (lf 3342691)) (node (lf 120407194837147) (lf 1679561) (lf 13429720636300764741676) (lf 9664503824)) (node (lf 98967590600866) (lf 1062963875027697804) (lf 16712114409) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 1843401) (lf 3506491)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 1612345848116297798) (lf 3178861)) (node (lf 51131384569883) (lf 127007486173319) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 3288670247) (lf 1712209) (lf 8657838145) (lf 12214362166))) (node (node (lf 10403045515) (lf 8929061901273753084066) (lf 51133398278171) (lf 3342661)) (node (lf 100615582834835) (lf 1548349) (lf 66527500754985) (lf 3277173)) (node (lf 10671595665) (lf 58829979639883) (lf 1666395641519816754) (lf 10469810204)) (node (lf 58827831877675) (lf 132505178595533) (lf 3178765) (lf 126456320278586))) (node (node (lf 5301739535) (lf 1499191) (lf 53332555817037) (lf 3391835)) (node (lf 32437673631771) (lf 1532087) (lf 1117024664621220008) (lf 3441023)) (node (lf 352291) (lf 981897982156300426) (lf 13724918087123332661300) (lf 126454441230366)) (node (lf 7315365933) (lf 1728595) (lf 3178789) (lf 14630469699)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 7583703081) (lf 1745107) (lf 3162419)) (node (lf 1812127763) (lf 66524816023605) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 120407060603019) (lf 1630279) (lf 132507057873069) (lf 133050571571216)) (node (lf 56628540153895) (lf 52232104534087) (lf 1999084) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 1646745) (lf 3350935)) (node (lf 46732801187861) (lf 1414163272303001626) (lf 128108608643271) (lf 3285391)) (node (lf 10478164998020038557708) (lf 7047028807) (lf 132507057660081) (lf 131951596797976)) (node (lf 7046832169) (lf 62127843434569) (lf 3227907) (lf 12214640694))) (node (node (lf 13624369291) (lf 3825639475) (lf 12765570287955625001034) (lf 3244363)) (node (lf 12282175639) (lf 33539064504349) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 15100797073) (lf 99740291179273090748661770) (lf 134706483716275) (lf 133051376877596)) (node (lf 58827831861259) (lf 114912858284177) (lf 3277079) (lf 136351925076026))) (node (node (lf 2080497671) (lf 30239992635415) (lf 12839352759550854397980) (lf 3178845)) (node (lf 32437539397643) (lf 35738222010417) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 1400995) (lf 1679437) (lf 16443662549) (lf 136350046027806)) (node (lf 15906218155) (lf 12470404363979179180050) (lf 3309861) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 1728711) (lf 3408183)) (node (lf 5570256915) (lf 66524279021593) (lf 133056612294818) (lf 3309929)) (node (lf 120409073901723) (lf 12027736542807803314182) (lf 16175177933) (lf 10200834072)) (node (lf 88859811120682653817520134) (lf 12322848423038629232654) (lf 16376496316) (lf 16107044899))) (node (node (node (lf 40133852274697) (lf 133057014022256) (lf 40133852274697) (lf 40133852274697)) (lf 92487031301390908245950482) (lf 16711852185) (lf 3473729)) (node (lf 30238247673875) (lf 12685107371) (lf 127558852821158) (lf 3457393)) (node (lf 1288081172555055126) (lf 1646791) (lf 132506990543024) (lf 10469269532)) (node (lf 12416524455) (lf 62128917192781) (lf 3326211) (lf 133053121708086))) (node (node (lf 9887797121270329483274) (lf 7852204085) (lf 120410684874907) (lf 3457359)) (node (lf 12282224791) (lf 11658617006051033448476) (lf 132506789404841) (lf 3473785)) (node (lf 15100747921) (lf 113813212455051) (lf 134156727894194) (lf 100066161770526)) (node (lf 837764100167843978) (lf 132506252353741) (lf 3391773) (lf 15033172032))) (node (node (lf 81605370651179753903570950) (lf 1396146124410372118) (lf 6376087631) (lf 3375457)) (node (lf 50029859659795) (lf 581699) (lf 130307900334251) (lf 10939924496)) (node (lf 434221) (lf 6241787981) (lf 16443416757) (lf 12483584058)) (node (lf 3288686631) (lf 14295916691) (lf 3309863) (lf 123159127523406))))) (node (node (node (node (node (lf 155655) (lf 133054732320846) (lf 155655) (lf 155655)) (lf 166029477363726) (lf 133605361344659) (lf 3391789)) (node (lf 113810124955783) (lf 35737953558581) (lf 12987084341976450695248) (lf 3539297)) (node (lf 50031738707979) (lf 827469) (lf 129207784521898) (lf 113259361976336)) (node (lf 1417385) (lf 13758980237) (lf 13872528070710125199416) (lf 13825064995))) (node (node (node (lf 4765048839) (lf 15704342629) (lf 4765048839) (lf 4765048839)) (lf 97318323159184) (lf 1843413) (lf 3359035)) (node (lf 12013756563) (lf 1531963) (lf 1892455) (lf 3457387)) (node (lf 8043618172539944263818) (lf 13490512007) (lf 62129722695761) (lf 10201096216)) (node (lf 1035920284480454790) (lf 114363102478478) (lf 8658034753) (lf 16644333688))) (node (node (lf 2885902347) (lf 133602945163411) (lf 1794139) (lf 3195205)) (node (lf 30238650327047) (lf 12550824107) (lf 62129454243913) (lf 3391859)) (node (lf 1302679) (lf 1646729) (lf 64329148424243) (lf 113260167282716)) (node (lf 1400875) (lf 62128917192721) (lf 3514795) (lf 119859250413626))) (node (node (lf 1140973575) (lf 16443154611) (lf 120410617757850) (lf 3277139)) (node (lf 1269787) (lf 12685058205) (lf 132506789159081) (lf 3359103)) (node (lf 123155772539024) (lf 120410416439435) (lf 66528306159701) (lf 119857371365406)) (node (lf 7315234859) (lf 8855446076609906966728) (lf 3473695) (lf 16241279040)))) (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 4362477613) (lf 7852433491) (lf 3457327)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 63229100089443) (lf 3359079)) (node (lf 102814874558611) (lf 1745097) (lf 13429734148748914294828) (lf 126453501706256)) (node (lf 1368103) (lf 1695823) (lf 16712114361) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 128658296356966) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 2040033) (lf 3522875)) (node (lf 15944596496403) (lf 32439015923739) (lf 1612345848116297766) (lf 3244397)) (node (lf 51131384569877) (lf 15503777927) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 3825541159) (lf 53331750412365) (lf 3162371) (lf 113261912113206))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 51133398212635) (lf 3211591)) (node (lf 10268893331) (lf 35738222026805) (lf 66528037642313) (lf 3309941)) (node (lf 15100797085) (lf 58829174300683) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 3959775243) (lf 114912858316945) (lf 3162383) (lf 128655343566906))) (node (node (lf 2080497675) (lf 31339772796967) (lf 53332555816989) (lf 3440987)) (node (lf 50029859676187) (lf 1532063) (lf 1925227) (lf 3473791)) (node (lf 417827) (lf 1053955576194228362) (lf 16712114419) (lf 128653464518686)) (node (lf 90673421238059478307651596) (lf 63228026200147) (lf 3195173) (lf 15033172035)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 4362477585) (lf 16443416787) (lf 3277107)) (node (lf 3422740499) (lf 35737953443865) (lf 133606435250403) (lf 3506535)) (node (lf 120409073885339) (lf 56630151028807) (lf 15906726093) (lf 136349106503696)) (node (lf 3691307015) (lf 12322848423588720623686) (lf 16376496316) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 131957099724906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610002451) (lf 2039961) (lf 3375425)) (node (lf 954862087519273109) (lf 1414163272302936090) (lf 128108608643239) (lf 3375473)) (node (lf 12684861595) (lf 7047094345) (lf 132506789224625) (lf 133051108442136)) (node (lf 7046897705) (lf 62128917192783) (lf 3260675) (lf 126456051843126))) (node (node (lf 13624500363) (lf 4094074931) (lf 12765570287955625000986) (lf 3293515)) (node (lf 10671546515) (lf 33539064438813) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 10537345169) (lf 99740291233316286277107722) (lf 134706483585203) (lf 136349911810076)) (node (lf 90068884532266470469812234) (lf 132506252353743) (lf 3424537) (lf 548928))) (node (node (lf 43432789794823) (lf 1396146674501828646) (lf 6510338139) (lf 3244381)) (node (lf 50029725442059) (lf 1441222253865304120) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 1466531) (lf 5436448843) (lf 16443662517) (lf 12214255651)) (node (lf 12685025453) (lf 12470512450370236071954) (lf 3326245) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 62126769446953) (lf 1728663) (lf 3424567)) (node (lf 5570453523) (lf 136901614297269) (lf 827491) (lf 3342697)) (node (lf 120409073868947) (lf 13893181639) (lf 16175177901) (lf 10939990040)) (node (lf 127005875314855) (lf 114912858300615) (lf 1056863) (lf 16107462768))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 92487031319405306755432466) (lf 16711950537) (lf 3506497)) (node (lf 17044108140551) (lf 12685107355) (lf 127558852591782) (lf 3482023)) (node (lf 1288081172555055118) (lf 15638012103) (lf 132506722107568) (lf 10940022812)) (node (lf 15637749927) (lf 62127843418129) (lf 3350935) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 4094074901) (lf 14698561738) (lf 3490127)) (node (lf 12282159239) (lf 11658630518499183001628) (lf 136904835915977) (lf 3539321)) (node (lf 86871888822416) (lf 129207314784459) (lf 134156727763122) (lf 102265185058846)) (node (lf 1053936882281627786) (lf 132505178579089) (lf 3490077) (lf 827456))) (node (node (lf 113809185431691) (lf 12282388631) (lf 6376087583) (lf 3440993)) (node (lf 32437673615371) (lf 614467) (lf 130307900137643) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 1117027414004367540) (lf 524323)) (node (lf 3288686607) (lf 133605361361107) (lf 3457321) (lf 13825253454))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353267253326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 166029477330958) (lf 1089990970819895442) (lf 3359023)) (node (lf 711647915559436422) (lf 35737953558569) (lf 1585337444088922192) (lf 3162467)) (node (lf 87421711769747) (lf 827477) (lf 1941613) (lf 119856431841296)) (node (lf 1482921) (lf 15906513101) (lf 1693423836756607032) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 16107044965) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 2040021) (lf 3391803)) (node (lf 14161240211) (lf 33539064487979) (lf 57731273252903) (lf 3506539)) (node (lf 8043618172539877081226) (lf 15503843527) (lf 62129722695729) (lf 113259898847256)) (node (lf 1035927981061849222) (lf 114363102445710) (lf 8657969249) (lf 102266795671606))) (node (node (lf 5033385995) (lf 133603213598867) (lf 52233044189259) (lf 3227973)) (node (lf 10256524826167014998022) (lf 12550824091) (lf 62129454243881) (lf 3424627)) (node (lf 1302671) (lf 1663051) (lf 63228563054643) (lf 119857237147676)) (node (lf 3959791659) (lf 101553901283135817486237712) (lf 3547567) (lf 123157785346106))) (node (node (lf 2080514063) (lf 12685090997) (lf 120410617757850) (lf 3342675)) (node (lf 17044376608787) (lf 12684992669) (lf 1080992019110232232) (lf 3383707)) (node (lf 1335331) (lf 129206509461643) (lf 66528306159669) (lf 123155906297886)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 3490079) (lf 16643981376)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 7583703085) (lf 7852499029) (lf 3506479)) (node (lf 1204243) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 120407060603027) (lf 1745101) (lf 16175177963) (lf 128652524994576)) (node (lf 3691323431) (lf 44535523139599) (lf 16712016057) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 63225475784723) (lf 1843353) (lf 3277117)) (node (lf 29139004497941) (lf 11584825526706189451290) (lf 1612345848116068390) (lf 3309933)) (node (lf 10478164998020038606868) (lf 1035941177416278150) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 3825606697) (lf 62127843434573) (lf 3187075) (lf 119858981978166))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 52232909840411) (lf 3342663)) (node (lf 10671562903) (lf 35738222026797) (lf 66528037642281) (lf 3342709)) (node (lf 10671562897) (lf 58829979607051) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 7181131819) (lf 123709085573321) (lf 3211535) (lf 131953878499386))) (node (node (lf 43432789794827) (lf 31339772796951) (lf 53332555767837) (lf 3473755)) (node (lf 32437539397651) (lf 1499295) (lf 59930564976683) (lf 3506559)) (node (lf 811043) (lf 1053962173263995018) (lf 136905641320661) (lf 131951999451166)) (node (lf 11879686315) (lf 63227623530515) (lf 3227941) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 15033213024) (lf 1105927) (lf 1105927)) (lf 7583834161) (lf 2007253) (lf 3309875)) (node (lf 5570224147) (lf 66524816023593) (lf 128658297348258) (lf 3178857)) (node (lf 120407194820755) (lf 56630151012359) (lf 15906726061) (lf 85772107743256)) (node (lf 6912663591) (lf 12322848423588720623630) (lf 1999036) (lf 15704342563))) (node (node (node (lf 13745036271623) (lf 133056611369066) (lf 13745036271623) (lf 13745036271623)) (lf 63225878437907) (lf 16711950549) (lf 3408193)) (node (lf 1237015) (lf 1414162721943142426) (lf 127008828350631) (lf 3408241)) (node (lf 1302559) (lf 5436416009) (lf 132506990739664) (lf 136349643374616)) (node (lf 89464347826477860678582280) (lf 53331750412305) (lf 3285391) (lf 128655075131446))) (node (node (lf 15944059559947) (lf 7852171315) (lf 12765570287955624935450) (lf 3342667)) (node (lf 12282159251) (lf 35738221977629) (lf 136905372803303) (lf 3424633)) (node (lf 15100780697) (lf 120410416455883) (lf 133605898215603) (lf 10603487262)) (node (lf 129204227498123) (lf 123709085573265) (lf 3490073) (lf 13825065024))) (node (node (lf 5301723143) (lf 1396146674501828630) (lf 6510338127) (lf 3342685)) (node (lf 50031738724379) (lf 1441222253865304112) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 1859747) (lf 6241755211) (lf 16712114389) (lf 12215148598)) (node (lf 15906250925) (lf 14698586323) (lf 3162407) (lf 16643981379)))) (node (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 62126769446929) (lf 1630359) (lf 3473719)) (node (lf 10403111059) (lf 136901614297257) (lf 860261) (lf 3359083)) (node (lf 120409073868939) (lf 127007486189767) (lf 15906480301) (lf 100065759117336)) (node (lf 127004935774343) (lf 113813078204559) (lf 25636634718) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 133602945179827) (lf 16711950489) (lf 3522881)) (node (lf 30238650343447) (lf 103916399648939) (lf 127008761233574) (lf 3506545)) (node (lf 1288081172555022350) (lf 1712329) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 12416589993) (lf 62128917192777) (lf 3416479) (lf 12482773050))) (node (node (lf 112711552868493) (lf 7852236853) (lf 120410617757850) (lf 3539279)) (node (lf 1261038683667218452) (lf 12685107381) (lf 136904835915945) (lf 3187075)) (node (lf 123155906789528) (lf 120410282221707) (lf 1099011914909499570) (lf 10603724830)) (node (lf 1417261) (lf 132506252353737) (lf 3359007) (lf 15435874368))) (node (node (lf 113809185431687) (lf 12282290327) (lf 6375989279) (lf 3473761)) (node (lf 50029859659787) (lf 680003) (lf 129758144512202) (lf 102264245534736)) (node (lf 1384611) (lf 7315628109) (lf 2039929) (lf 1335360)) (node (lf 3288653839) (lf 16309248211) (lf 3162411) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 166029074677774) (lf 1744981) (lf 3408175)) (node (lf 1187857) (lf 35737953558553) (lf 1843409) (lf 3309923)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 62129722712109) (lf 123154966773776)) (node (lf 1482925) (lf 15906480269) (lf 1693423836756508728) (lf 14630469667))) (node (node (node (lf 10134610055) (lf 16241279077) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 1745049) (lf 3473723)) (node (lf 14161436819) (lf 33539064487963) (lf 56631493189671) (lf 3539307)) (node (lf 1286173) (lf 13893165191) (lf 62129454063665) (lf 119856968712216)) (node (lf 1384489) (lf 113813011087502) (lf 8657969217) (lf 12214337590))) (node (node (lf 10403029131) (lf 6863008549520194945170) (lf 51133398278219) (lf 3293509)) (node (lf 10256632912558071889926) (lf 846779546229620890) (lf 66527500755017) (lf 3539315)) (node (lf 10671595673) (lf 58829174317131) (lf 1666395641519816786) (lf 123155772080156)) (node (lf 7181017131) (lf 123709085573325) (lf 3383707) (lf 12483076154))) (node (node (lf 43432789811215) (lf 16443220149) (lf 53332555817045) (lf 3359067)) (node (lf 17044376608779) (lf 851282596235411612) (lf 1117020816129196200) (lf 3408255)) (node (lf 319523) (lf 129207314768011) (lf 13724904574675183108148) (lf 10604027934)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3522847) (lf 13825065027)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 4362477609) (lf 6241820693) (lf 3522863)) (node (lf 1812111379) (lf 35737953542169) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 102814874558603) (lf 14228750536) (lf 132507057873101) (lf 131951059927056)) (node (lf 6912548903) (lf 44535523106831) (lf 136905574121656) (lf 1335397))) (node (node (node (lf 13355901063) (lf 133056342933606) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 2040009) (lf 3309885)) (node (lf 46731190542357) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3342701)) (node (lf 10478164998020038606860) (lf 5436416071) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 3288670217) (lf 53331750412361) (lf 3195139) (lf 123157516910646))) (node (node (lf 11476885643) (lf 1482805) (lf 50033349713947) (lf 3162443)) (node (lf 10268893319) (lf 35738222026781) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 15100797081) (lf 99739700883462732043010058) (lf 134706483716307) (lf 131951865233436)) (node (lf 7181000715) (lf 132505178595529) (lf 3211543) (lf 133053390143546))) (node (node (lf 5301723147) (lf 31339772698647) (lf 53332555702301) (lf 3490139)) (node (lf 50029725442067) (lf 12483739806) (lf 1630362445917470794) (lf 3539327)) (node (lf 1368227) (lf 1053962173398212746) (lf 136905641320629) (lf 133051511095326)) (node (lf 12684992683) (lf 63228026183699) (lf 3260709) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 126458870415456) (lf 1006706695) (lf 1006706695)) (lf 7583703057) (lf 1745045) (lf 3359031)) (node (lf 3422773267) (lf 66524816023577) (lf 133056343859362) (lf 3211625)) (node (lf 120407194820747) (lf 12027628456416746422278) (lf 130307900154029) (lf 86871619387416)) (node (lf 6912532487) (lf 12322848423588720590862) (lf 1933500) (lf 15704809578))) (node (node (node (lf 22541666230281) (lf 136355146301546) (lf 22541666230281) (lf 22541666230281)) (lf 92484965266054652776169490) (lf 15101239449) (lf 3440961)) (node (lf 17044108140563) (lf 12685107379) (lf 127558852821190) (lf 3441009)) (node (lf 17044242358287) (lf 14027399367) (lf 132506990739632) (lf 86871887822876)) (node (lf 11879653543) (lf 62127843434513) (lf 3293443) (lf 131953610063926))) (node (node (lf 24740957921293) (lf 4094107701) (lf 12765570287405265141786) (lf 3359055)) (node (lf 10671546503) (lf 35738221912093) (lf 132506789404873) (lf 3449251)) (node (lf 15100780689) (lf 129206509478091) (lf 134156727894226) (lf 10940039198)) (node (lf 129205167022219) (lf 132505178595473) (lf 3522841) (lf 14630469696))) (node (node (lf 5301854223) (lf 1396146674501730326) (lf 6510338079) (lf 3318163)) (node (lf 32437673615379) (lf 1441222253865271344) (lf 130307900334283) (lf 9663963152)) (node (lf 368681) (lf 7315497035) (lf 16712114357) (lf 12482723875)) (node (lf 15906349229) (lf 16309199059) (lf 3211559) (lf 119860592590926)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 14161600663) (lf 3506487)) (node (lf 12013723795) (lf 136901614297241) (lf 893029) (lf 3391851)) (node (lf 6862900449933387776138) (lf 113812943986823) (lf 1080994218401956012) (lf 102264782405656)) (node (lf 127005875298439) (lf 114363102478534) (lf 8658034801) (lf 16241680498))) (node (node (lf 2885804043) (lf 133603213615283) (lf 16711753881) (lf 3547567)) (node (lf 30238247673863) (lf 103916399648923) (lf 1908841) (lf 3539313)) (node (lf 10671579279) (lf 15638077641) (lf 1990771) (lf 102265050841116)) (node (lf 15637815465) (lf 53331750363153) (lf 3449251) (lf 12482797626))) (node (node (lf 1171471) (lf 12416622771) (lf 14698561690) (lf 3178833)) (node (lf 1261038683667218440) (lf 12685107373) (lf 136905372803273) (lf 3219847)) (node (lf 123155906789520) (lf 129206375243915) (lf 133605831098546) (lf 10603749406)) (node (lf 3288703019) (lf 132505178546321) (lf 3408159) (lf 15704342592))) (node (node (lf 113810124972175) (lf 828762948696850582) (lf 1843297) (lf 3490145)) (node (lf 50031738740763) (lf 811075) (lf 129758144512170) (lf 9664200720)) (node (lf 1417379) (lf 14027432139) (lf 66528306077753) (lf 548899)) (node (lf 2886000655) (lf 14698569875) (lf 3244331) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142241fc2170e0d 0x85437f4841893e 0x11d41c94843842e 0xbfc25448458766) (w 0x5b4255484785f2 0xcf4187484982ce 0x21361d483a29097 0x213e1d383370745)) (q (w 0x1a2a428c0650405 0x1b942ee48538dca 0x4e442ac6330bbb 0x216636b860890af) (w 0x216e40b84c1103d 0xbd242ec6e50c65 0x3fc09c485f90aa 0x1dc43e8847310c3))) (q (q (w 0x12c04248639026 0x219e1e583a290cb 0x18ea434c5c50c79 0x21ae2f282f70b86) (w 0x18dc436c6d70da9 0x1b5436b86b690df 0x21ce10e82f690e3 0x12da43ac0ff0f89)) (q (w 0x10c418748778926 0x21ee372860490f3 0x19ee36a86d70cf5 0x11dc24246d5890a) (w 0x21fe260858090fb 0x1672440c5dd0cf1 0x17942e186ed8dda 0x1672442c13d1107)))) (q (q (q (w 0x1b44443c5c70dc6 0x222e37286d09113 0x1b8a446c88110f9 0x223e2ce86790dca) (w 0x1b943114891890a 0x20b41e1870a9127 0x1db41e186f4912b 0x191c33b85f0912f)) (q (w 0x161244cc30702f6 0x1704348489b9112 0x4e244fc4af113b 0x222443f488d911a) (w 0x181642e86049143 0x222c30b485d85ee 0x228e1b0845a9117 0x116a452c1bb09d1))) (q (q (w 0xdfc42548a787fa 0x1aca454c3a51097 0x14bc37188ab8dca 0xc3a371c4c10b3a) (w 0x1212456c3cb07a2 0x17142f348af8cf2 0x17b436786aa8bcf 0x802284c17b0a12)) (q (w 0x21ec35948b1832a 0x22d610a82f69167 0x22de407846b0e9d 0x22e630586bb0bc5) (w 0x1d3a42ec85d0401 0xf0c24248bb859e 0x22fe07f813a917b 0x1182454c8a9074d))))) (q (q (q (q (w 0x11dc3b148c18092 0x11ec3b248c388e6 0x80a461c8c3100e 0x231e3ad88c5839a) (w 0x23260b982450025 0x1842465c3251015 0x5ec11c85e90dba 0x233614482728c23)) (q (w 0xc3a345c8ab0d15 0xcdc19688ab8792 0x234645c813a919f 0x91a469c0bd0279) (w 0x7c42c9425f84be 0x224c31948d583de 0x2366286853491af 0x236e2e0860b0409))) (q (q (w 0x212a46ec13d0bc6 0x15ac2ad48df8822 0x238e340867e91c3 0x1aec32c48e58c76) (w 0x1d942d4875c8cb3 0x196e340865a91cf 0x16fc30d48e98c1a 0x43408880128b7f)) (q (w 0x19e4372866691d7 0x23b637086248ccf 0x23be3de85a90f89 0x23c640385a90fad) (w 0x4a3c4c7890025 0x1e3400948f38efa 0x1de63bc801291eb 0x167247bc325073d)))) (q (q (q (w 0xd8c3ea46e98dd2 0x23ee1aa846091f3 0xbd243cc42710f1 0x170430548fd91ca) (w 0x236e46d863891ff 0x486091800d0241 0xc3a091c05108b5 0x240e3ea8901878e)) (q (w 0x241608a81170025 0x9da483c6e50c2d 0x21bc2c249099116 0x9dc48386329217) (w 0x243e2e1861e921b 0x1782488c5e504ee 0x171435f49138b7e 0x18f631e89158a5e))) (q (q (w 0x243e2f2890f04f1 0xbd448bc8870c65 0x1dd63ba80129233 0x167430586bb0dd5) (w 0x183a48dc2050c17 0x247e102891d8b8a 0x207a2e1c5c30bc9 0x1ebc2f2c7d90512)) (q (w 0x8ec2da86129243 0x190418345b58bde 0x5ec2dd85f29247 0x17ce1b184608b77) (w 0x23ca492c88f0905 0x146429a49278102 0x249e49387d49253 0x13fa495c56b0ab1)))))) (q (q (q (q (q (w 0x1b9432b492d8926 0x1b8433446578cf2 0x24c618d83a4925f 0x24ce2cf85a70fc9) (w 0x14e249ac6590bc5 0x16843f249378a32 0x168c40f49398fb2 0x186a49cc9390b52)) (q (w 0x134042461b90b2 0x116a042c3a5073e 0xb3c3a5485986c6 0xb3c3e7493b8f92) (w 0x11ec409493d8ea2 0x1304256493f8ee2 0x1dc423e88049283 0x21ae435813c9287))) (q (q (w 0x4a345c68b0a5d 0x11dc3b447858f0a 0x122c3b54945902e 0x20624a4c76f128f) (w 0x11dc40e894b8916 0x11dc3ab494d9292 0x5bc0d1478d8f1a 0x6dc0dd853a8347)) (q (w 0x14dc19f84e6929f 0xd0429d49518a72 0xdfc1f34953867a 0xf9e1d283a7067a) (w 0x12624aac5c10d71 0x14024abc0510a02 0x1a724acc1ef03ee 0xca41d2495b8dca)))) (q (q (q (w 0x257e0e682b292bb 0xbda4b0c21305ed 0x258e2cd821311b6 0x1b024b2c6d70d89) (w 0x6f411146c18dca 0x259e19380328dcb 0xe9a4b4c19512c5 0x34c009496b864e)) (q (w 0xea41d2496d81ae 0x81c30d827292df 0x201a30dc231039a 0x16aa4b8c7f908f2) (w 0x142f489738dba 0x71c0e7897582f6 0x25e62b1858492ef 0x1b42361c6e10d85))) (q (q (w 0x734103497b8d82 0x20dc14487de92fb 0x80c30282f492ff 0x16b42d580049303) (w 0x171c30b82748b57 0xe922d6c6d1044a 0x222c2c34983805e 0x235c17a498584ee)) (q (w 0x26263708606930f 0x262e14382890e69 0x1f424c6c8d70565 0x11d4401498f839a) (w 0x11d43d54991903a 0x11d440249938f5e 0x46422f4995903e 0x11cc23a87f6932f))))) (q (q (q (q (w 0xf3c187497192e2 0x9c04e80129333 0x17162e2862a9337 0x12ba315c28d0b09) (w 0x5d424b499d832a 0x267e2e0861c892f 0x140a4d0c361074d 0xbda4d1c04b009a)) (q (w 0x85c29749a58512 0x26a62cd89a78786 0x161a4b1c28912c5 0x143427f49ab8982) (w 0x17062e08638935b 0x26be23a84770ec1 0x26bc3fc847d0ec9 0x26c64618361135f))) (q (q (w 0x1ae24d9c5610b21 0x26d617b85c18b82 0x15844dbc2c90b29 0x26ee28685909373) (w 0x26f638b84770e51 0x1d624dfc2890eb9 0x15324e0c7af08ee 0x241423249c38462)) (q (w 0x1e363c68012938b 0x186a4e3c4150af5 0x98c2ca49c9832a 0x151c28289b29397) (w 0x273e2b08594939b 0x1daa4e8c11b08bd 0x1a8a4e9c81908ee 0x189e31389d58d76)))) (q (q (q (w 0x275e2cb82670b21 0x12bc139899f0d21 0x267e11882b08d23 0x16424ecc6270565) (w 0x1b8434f49db8a0a 0x23d423a878493bb 0xacc31384f093bf 0x27861e783a48c4f)) (q (w 0x165a4f1c48b09e9 0x279e16489e58a0a 0x13bc36286d70d41 0x171415746c58a8e) (w 0x27ae26b853493d3 0x85c4d488b30405 0x1a7e4c4869e9167 0x1f124c4c4f50406))) (q (q (w 0x14d24d4c7c308e6 0x11cc40549ed8a0a 0x11cc40649ef902e 0x11d43fe49f19032) (w 0x11d43ea49f3902e 0x17964ca85e50512 0x193a4cac5610b09 0xd84232464f8dba)) (q (w 0x27de25f858693eb 0x1652439c59b10e5 0x84c38749f98aea 0x166c4d549fb842a) (w 0x29408b88f293fb 0x11824ffc45b08c2 0xa343f24a01920a 0xacc4f384f29407))))))) (q (q (q (q (q (q (w 0x2816211830e93cf 0xffc503c4210636 0x1f5c1b183550026 0x1f5a504c75d08f6) (w 0x1d74479847b06c6 0x2822505c0d901aa 0x28263be8a0b05da 0x11f4505c2ed0eb9)) (q (w 0x2824507c7d5141b 0x282e23b8a0a9413 0x281c508c411061d 0x28243ec4a138852) (w 0xe943ea4a099416 0x1084208884b141a 0x2824014802d0062 0xc401483a71413))) (q (q (w 0xff42324a0b941e 0x1a3e36b868e941f 0x240a50ac325074d 0xe8a50bc7d5079a) (w 0x285c2308a198092 0x1f541ff83f511e6 0x11ec3ec87d708b6 0x2834176875d08ee)) (q (w 0x285a504ca091416 0x28361c58a0b8846 0x286e01680310841 0x11dc3eb875d138a) (w 0x1df450687d908e6 0x283622d87d6938b 0x23dc504877d0349 0xc41d04a1d938a)))) (q (q (q (w 0x271450e8a1f8052 0x1f5423c8a0c938b 0xc6c1cf49c5938a 0x1f540418926941b) (w 0x23dc50f81a4924f 0x28243be87d5142e 0x26e41584a1d8846 0x16f436886250b0a)) (q (w 0x9cc30b86190b8e 0x38c08c87bd0462 0x1c843f2828d08c2 0x62c2cd842d0856) (w 0x11f43ae8a090f4e 0x11e43eb83fd0fc6 0xe9a2dec9c5143a 0xffc49387d50062))) (q (q (w 0x1f5c23b875d08ea 0x27142de87d908e6 0x11dc3eb875d13fe 0x16f62de87d908e6) (w 0x69230bc3551409 0xc4504877d064a 0x23cc1ae830e8c33 0xc8422f83ff07ea)) (q (w 0x1df40188905034a 0x11f423c875d0fae 0x16f450486190faa 0x27161aa830e8c33) (w 0x11f43ec86170fa9 0x1084069875d08ee 0x185e30c85bd07fe 0xc3c1ab8499096d))))) (q (q (q (q (w 0x10840dd840107f2 0x1f543ae896d0342 0x185c3eb847908f6 0x13400986191412) (w 0x1f6250ec77d0b7a 0x28862398a1f8852 0x10a43ae84770fb1 0x1f5c1ff842101a6)) (q (w 0x4c30c8a1d1442 0x28763be85bd009a 0xffc510c11508bd 0x1df450e81a49447) (w 0x282c1d241a59412 0x11cc3ea87d9143b 0x186430b87d708f2 0x185e3be8013034a))) (q (q (w 0xe92512c09d08bd 0xe92513c7d5142e 0x11d450f4a29867a 0x185c51487d5143f) (w 0x1f6230bc1a50c32 0xd8c1e687d708e6 0x16f450f87d5074a 0x287e30b81a50c32)) (q (w 0x11cc23a88f90fad 0x18641c58a1c91f3 0x185c47c87d9034a 0xd7450241a58b7a) (w 0x1f6450f84790fae 0x185e2de861711f2 0x69630b81a50fa9 0x6942de88df1435)))) (q (q (q (w 0x6940148619074a 0x1f7c034861a8c2f 0xa341ad86ff0f7a 0xc3c3f2815105d6) (w 0x10a421587e30e42 0x286c1fa83fd085a 0x16f450487a70316 0x1f6423e875d034a)) (q (w 0x1f5423c87d708ea 0xb9c2cb41a58c2e 0x188c34e89e68b7b 0x14e40df84e68c2f) (w 0x105418744e78a6a 0xd540a081208c33 0x1f5423c87d68c37 0xc3a311c35706b6))) (q (q (w 0x1f6434ec4230852 0x1f624f3c7d508ea 0xd843eb84731426 0xb9a4f3c62313ce) (w 0x5043ae4a0583e6 0x186e30d87d508fa 0xc9c23b89050eb9 0x116450387d90842)) (q (w 0x1df430d836b06da 0x108230dc9e700a2 0x11644758905864e 0x52c3ae48eb8efa) (w 0x1f5c239847b0fb2 0x1d7423e87d49413 0x23ae504810911d6 0xdbc23e81190eb9)))))) (q (q (q (q (q (w 0x23ca1b7c0510faa 0x116408d8a09920a 0xbac3ae4a1d80a2 0xdbc50e87d708f6) (w 0xdbe4f388eb0c36 0x12644e484bd0fb9 0xc3c14686230fbe 0x10ac21484190fca)) (q (w 0xff41fa80690fc6 0x1c8422f87bd0f4e 0x53c17582ed0dfe 0x1d743ec87d702a2) (w 0x1df423e847508f2 0x259a30dc36f034a 0xffc18788f30686 0x117c1aa836307ea))) (q (q (w 0x186c3ea836f034a 0x10ee21d830e86df 0x2652311c339061d 0xa342e385910da2) (w 0x10ac0e687e50c2e 0xe041ab80f50fbe 0x1ef43d387410e42 0xbb40a5814f1426)) (q (w 0x11ec3ec875d05d6 0x1f541b787d708e6 0xdbe1a2859b0c36 0xdbc23d81450eb9) (w 0xd5434e45c78fae 0x249a2e3c5c70c2f 0x11dc3eb875d07fe 0x171c3ec842108e6)))) (q (q (q (w 0xdbe1b7838b073a 0x1f522e3c1830541 0x11821b7c36f0c36 0x1d741b7861b8282) (w 0x121c1d087d508fa 0x4fc23048eb86de 0x7343de413f86de 0x11f41cf87d4932b)) (q (w 0xdbc475813f0eba 0x3840b1413f890e 0xc3c08489670796 0xe8419e846113fe) (w 0xffc3ea875d124e 0x108423a847707ea 0xdbc0d2813f0fb2 0xfe450b839e81c3))) (q (q (w 0x11cc3ec83a7124e 0x1d7423c87d506de 0x108407087d708f6 0x4fe052845a81c3) (w 0x1f5c20c836f08b5 0xbb43d341a581c2 0x249e0a283a291d7 0x1d7423c87d506de)) (q (w 0x282c0d2c1a508f6 0x11e430d87d692cf 0x281a30dc36f12ce 0x1f5450b83c707ea) (w 0x1d7423d847d0fae 0x28020d2c1a50c36 0x1df423b875d064e 0x1f5423987d706de))))) (q (q (q (q (w 0x69407087d908ea 0x20420f83a681c3 0x1d743be896d11f2 0x1f6423a87d508ee) (w 0x23e408b846501c2 0x1f6423b875d12da 0x1f7a0d2c0e10efa 0x1d721b7c7dd0916)) (q (w 0x1f5423e861b8286 0x240c1aa83a091f3 0xbc21484230d3a 0x1df44cd809d11e6) (w 0x1d7423e845f0faa 0x694070877d12da 0xbc091845e805f 0x1f5450b83a0805f))) (q (q (w 0x45c024875d08fa 0x2734277490380a2 0x11841b188f892cf 0x38420f81a51206) (w 0x289a47cc02f07ea 0x23cc3ae802708fa 0x2841fa88f912da 0x1df40d2802f083e)) (q (w 0x11ec30d402f81c2 0xbe01787d701c2 0x2402050c9d509e5 0x23fc10140e1879a) (w 0xf3648a860e834b 0x190220fc71b0025 0x183e183800512e6 0x2bc0558039006a)))) (q (q (q (w 0x25d201ac0dd01be 0x12aa01cc227045e 0x2be26081950d16 0x186e40284791025) (w 0x4a057c59b015d 0xf74187417d82fa 0x1eb423c87aa87bb 0x1c9423c87268c83)) (q (w 0x1c6e24485588d17 0x165a3bec2090a79 0x10542c848f98592 0x1ffc23a88189203) (w 0x16a447e84809207 0x1af634086bc922b 0x117a4b6c35b08c1 0xd841cf497387f6))) (q (q (w 0x272619c84209337 0x5ea4f3c0650df5 0x220424045b58b6a 0xafc08f49ff8272) (w 0x9042af4a018146 0x285e25a84969417 0x120250ec6e10bbd 0x124c2ab488f911e)) (q (w 0x16540fb8590943f 0x116c028836a944f 0x244c09e4a2988be 0x154c2bd491384ea) (w 0x242c1794a2b84c6 0xaac2a6490b8b46 0x15842c04a2d89ea 0x135429d4a2f897e)))))))) (q (q (q (q (q (q (q (w 0x19a650e86689463 0x1aec375c6eb0b39 0x28ce25f853a943b 0xa5c17b85870412) (w 0x10ee21a843a946b 0x11521eec3d907b9 0x19b251bc34901d6 0x13d422886a30d76)) (q (w 0x2204242466d8692 0x19e03383b50276 0x1a8e26086d50b0d 0x1b5618783f506d1) (w 0x212440c3250841 0x286251cc3a50052 0x199c2404a1980a2 0x18c432a466788a6))) (q (q (w 0x195600283510b72 0xd5c51dc51309f9 0x19fe35e867e947b 0x1af624286570725) (w 0x12e2441c8830271 0x121251fc19b09b2 0x6dc0d14a41875e 0x291607f88829487)) (q (w 0xc1a373c6e70b39 0x287435c46498c92 0xad42e286ee8d73 0x1b843734a1d8b3a) (w 0x188631f8620948f 0x29262ce82750dde 0x292e1d1802b073d 0x24141938027074d)))) (q (q (q (w 0x293e1d9852c949b 0xc3a528c0ff1439 0x19dc3654a538a26 0x295618385670c8e) (w 0x12e252bc4c10951 0xc1a52cc4dd0336 0xca425e46458c8a 0x12dc45284bc94b7)) (q (w 0x18965238624914b 0x15ac2c84a478566 0x70c1a2850094bb 0x29861ad845a94bf) (w 0x1392531c0ff0569 0x3fc22a44e58376 0x1084068844094cb 0x191e323830694cf))) (q (q (w 0x1602444c8890b0d 0xf242734a698cf6 0x19be340866e94d7 0xda2312c6250561) (w 0x29b627f84fd00a6 0x762537c5710b21 0x14d2538c2bd03de 0xa5c4854a7389aa)) (q (w 0x29de14382f694eb 0x93224ac1750929 0x5bc0d0424d82e6 0x12660ba84988343) (w 0x762125c1730495 0x5c40ed41d982e2 0x9260b9824883b7 0x97a123c173048d))))) (q (q (q (q (w 0x5cc538425f82e6 0x21fe2cf887e94e3 0x159a267c49d099d 0x16a443e45678942) (w 0xc6617c831890fb 0xd421a9c2fb06a5 0xbec1a7435185f6 0x74e0b481d2869f)) (q (w 0x134a268c49d09a1 0x12842b444d3893a 0x8ee0b5823a8ad3 0x8da11cc16b0471) (w 0x127c285423782d6 0xfc617e83f08a17 0x6621f9c2fd07e5 0xbe418b419982ce))) (q (q (w 0x123e0b6848e862f 0x1242246c16d0919 0x11dc469449182da 0x18ae2d0862a91a7) (w 0x22f2430c47b10c1 0x11dc45f48bd8b4a 0x18460b5861094f3 0x255a32ac2fb0ca9)) (q (w 0x5a44bb495782ea 0x1af623a86bc92ef 0x2232033c47d00cd 0x11cc333488d88ee) (w 0x1a8e2d086a28ccf 0x12457c5a3115d 0x16e400245b78b6e 0x16be2d780048b73)))) (q (q (q (w 0x122d8c5b10009 0x17a40bd40058b66 0x17a62f5817a8b67 0x5ea2f5c5ed02f5) (w 0x17c40bd45ed8bde 0x6d62fd81b482f7 0xc1a0f5c60303d5 0x1bbc2ce43078c86)) (q (w 0x176637085d88b3b 0x174a0f5c6e103d5 0x1aec0da45d38dae 0x175634085d4836b) (w 0x175a2edc6810bb5 0x1b7434245d78c7e 0x172e36e85ca8bdf 0x17f22f8c6dd0be9))) (q (q (w 0x1b7c2d745f58dba 0x17a636f85e88b5f 0x16c2183c6df060d 0x1b3c2f545b18d9e) (w 0x17ee36786448bd7 0x17b2002c6b10009 0x19dc32945ed8d62 0x16de33b85b68bfb)) (q (w 0x16e2301c6770c8d 0x5bc00945b98c62 0x6060c0801282df 0x4a0bac1750025) (w 0x5c4009416582ca 0x5ce0b9801282e3 0x4a0bfc17f0025 0x1e3c00946318f02)))))) (q (q (q (q (q (w 0x190e3ab80128c7f 0x4a322c7930025 0x1e6c00946478f3e 0x19de39d80128ca7) (w 0x4a340c7a30025 0x1be400946858f2e 0x2e00581888027 0x622007c00f0311)) (q (w 0xbfc24740118022 0x123617f848c8313 0x622247c2ff0921 0x126c24641898936) (w 0x123e24d848e891b 0x255a248c4131455 0xc441cf46b1809e 0x61c0cf82468d77))) (q (q (w 0xb0c19581d9097a 0x160a367c0a702e6 0x2c0b946d785e2 0x26dc17946dd801e) (w 0x1b8616782f28dbf 0x139a377c5190b21 0x132444c46f98a32 0x16dc30a473b898e)) (q (w 0x1e061ae84608eaf 0x9d23c7c56b0aad 0x104c2af47938c42 0x24d409d47978ab2) (w 0x1341b6479b8732 0x1e8e1d2839f0f3f 0x16442ca81f70a3d 0x255e48b82f6926b)))) (q (q (q (w 0x624515c5b90d11 0x29f60d885ba94f7 0x29fe17b886f0b0d 0x14e429a8209097e) (w 0x1c6e112871a9503 0x88a541c3810b2d 0x14e42cb84d903e6 0x242a542c5190a6a)) (q (w 0x2a1e2cb85610592 0x2a2607183e908bd 0x1082545c4010841 0x13544944a8d8656) (w 0x2a3e48b82f29253 0x1652548c4130b29 0x15842a34a9385c2 0x17a434b84ce952b))) (q (q (w 0x2a5e08c84608d2f 0x118254cc5751269 0x15d42c84a9b81c6 0x2a7e1a2845a953b) (w 0x165a31ec63d05ed 0x99c2bd4aa184ce 0x19ae4b2866a84cf 0x165a551c02b0841)) (q (w 0xc62133c59104ce 0x82417a4aa58c96 0x78c2854aa78a6e 0x16ec3574aa989de) (w 0x2ab648082669557 0x12da557c3b31121 0x2ace1908ab189ae 0x14d255ac0730b71))))) (q (q (q (q (w 0x14da19bc33b066e 0x13f255bc539067e 0x9642b34ab98926 0xfdc2ab45678b0e) (w 0x2af61878abb882a 0x16020cdc19b0975 0x15cc2ac45678ace 0x143428c8a28957f)) (q (w 0x2b0e14a817a9583 0x11c2562c38106d5 0xfc2339c5fb0ce6 0x26e2a485470136) (w 0xfc6287835b09f9 0x2a32563c3b30909 0x2acc1874a8d81b6 0xdf41ba84ee9593))) (q (q (w 0x2b362dd869a9597 0x135c4e4827d0975 0x7bc0ec427d8642 0x2b461b38460959f) (w 0x2b4e25e833b0971 0x245256ac2bb0b2d 0xd0446c4ad7859e 0x8fc2ac4ad9867a)) (q (w 0x18cc17b4adb8ae6 0x2b7e2f7818895bb 0x99a570c34508c1 0xbca571c30d0a32) (w 0xa5c572c89b1372 0xbd2573c59d10d2 0x212c2304ae991f2 0x2bb611a854a95d7)))) (q (q (q (w 0x259a018c0310341 0x117c23083e9068a 0x12e401884b692cf 0x2bbe140858e8063) (w 0xc3a578c50f09f9 0x762579c42f084a 0x13f42818517009e 0x2bd626d84b68a2f)) (q (w 0x10e621f8439061d 0xaca21fc50f0a69 0x25642cb4af781d2 0x43422f49598a2a) (w 0x15dc14d858e95f3 0x28ee1ad8a3a95f7 0x165257ec2df0b2d 0x2b5257fc57705ba))) (q (q (w 0x151a580c96d0a26 0x165a581c6e912ca 0x2362582c51505ca 0x144c2c84b0787ba) (w 0x2c2e2c48af31613 0x14e221fc3dd087d 0x100c2af4b0d8752 0x2c462828592961f)) (q (w 0x116a589c0bd0271 0xff45798b158702 0x146452e4b1794ba 0x143c1874b19861e) (w 0x2c7619284b69637 0x76258fc4111145 0xd5c1874b218572 0x2c960f881d89647))))))) (q (q (q (q (q (q (w 0x2c9e188848b0951 0x151c2a682550ad1 0x2cae20988a29653 0xc3a54cca99061d) (w 0x144c1334a9d953a 0x2b642734b2d861e 0x12c1d14b2f8a1a 0x2cc61b285030097)) (q (w 0xc3a578c35715e1 0xe6c22d4b339202 0xc1e183864a8737 0x2cd610c821b0b75) (w 0x2cde26481910955 0xe8a59cc2510c21 0xa40d04b3b868a 0x2cfe1b283a2967b))) (q (q (w 0x14d2433c35710cd 0xf2426a88f70702 0x2d0e1ab839e9683 0x28324ccc3c91331) (w 0x2b645994a0d879e 0x1e7c1d24b338a1a 0x1e8a3cfc32511ee 0x9841234b458636)) (q (w 0x2d263098236968f 0x25ba5a5c6030d95 0x74427a4b4d8622 0x296e0cf8a5a969f) (w 0x2be25a8c19f0975 0x10442024af98806 0x2d5620a859896a7 0x2d5e052809d1101)))) (q (q (q (w 0x2d6625b83411149 0x2bd2534ca690909 0x6dc0d04af5863a 0x2d765a58b2896b7) (w 0x163a5afc385061d 0xe7a5b0c4dd053a 0xc3428f4b638702 0x161c29382f68a3f)) (q (w 0x238c4368633090a 0x149e37686e9110e 0xe9233fc67f0a5d 0x2b643d14b65863e) (w 0x16525b3c3090672 0x15dc2c74b698aee 0x2db62b9859496d7 0x9da5b7c65b0d49))) (q (q (w 0x16242c84b718c42 0x28a25b9c5190a6a 0x12125bac30f0822 0x124c452467f8cfe) (w 0x2de60a486fa96ef 0x24625bdc887115d 0xa5c3dd4b7d859e 0x2e0616782f496ff)) (q (w 0xc9c5c1c4111151 0x18141014b85920a 0x3dc07d85b88c0b 0x82c10785b2970f) (w 0x3e407e85b69713 0x2e362358ad69717 0x2e3e165828f05e5 0x5ea5c8c3db126d))))) (q (q (q (q (w 0x1dd25c9c20b041e 0x2d6a5cac011001e 0x2c5ca4b5b8052 0x2e5e2498aba972b) (w 0x14d25ccc3850a01 0x14fc50b4b9b8962 0x4fe09f8460942f 0x2c325cec2e30b29)) (q (w 0x195c1ca4b0d8a0a 0x2d2e5a58566973f 0x29fa5d0c5a90dd9 0x1dd253fc2150982) (w 0xc3a5d1c07d00f6 0x7cc29c4ba58682 0x3ac23d813a974f 0x2eae45184949753))) (q (q (w 0x24845d6c4330e51 0x6543484baf850e 0x47c04e84210622 0x11644d78363024e) (w 0x26c44e9848b1186 0x2402348c2310546 0x13bc4548bb18a0a 0x9c13a861d13aa)) (q (w 0x1e341938905016a 0x8c43488737021a 0xa3422c8363068a 0x21e44de8af30ee2) (w 0x11dc46189af06aa 0x1a464d889d30916 0x18845d9c19504ed 0x141427786a7176b)))) (q (q (q (w 0x1e3448280b5155a 0x122c348875b13a2 0x11641b183450a7e 0x1dc414689b113a6) (w 0xd5443c89bd15e6 0x1a4623b88c3135e 0x241436d80b50f25 0x28c2b0878d0c56)) (q (w 0x1dbc2af8557044a 0x26c425184950d22 0x1dc4146845906c6 0xd5443c89bd15e6) (w 0x1a4623b88c3135e 0x10542c385ad0ab5 0x12ec4548499097e 0x1e3450d8027097a))) (q (q (w 0x22045ab8325016a 0x26f414686910ed2 0x116457988790ee2 0x166c4d8835506c6) (w 0x16b623b88c3135e 0x14043b681c31165 0x126425f83c9070a 0x12f425d86f5061e)) (q (w 0x1f41fe83f5067a 0x1243c68a4d0052 0x23dc19283a700be 0x11dc46189af16ae) (w 0x13f419e8b5e8d23 0xba44e047939336 0x231c10281951167 0x1bd41e4876d042e)))))) (q (q (q (q (q (w 0xcf402f807d061e 0x274c4a28a4b074e 0x1a441fe84970f26 0x11dc193890507ea) (w 0x151a5dbc9af1186 0x2eee3638bb99366 0x125c48e8793129a 0xe143488bb7128a)) (q (w 0x292c19e830f08c2 0xfa41fe83f50ede 0x230c4d78327120a 0xb241594bb78eca) (w 0x2eee5dd85970b8a 0x116a1cdc39b0841 0x230c5dec30f07ea 0x1e3406d89c0977f))) (q (q (w 0x117c5e0c09d0b5a 0x26bc1cd8bbf06c6 0x230c18783f50eca 0xe6e4d783cb07a2) (w 0xf4622e809d0f19 0x2a525dfc45b1185 0xb24350859512ca 0x14140e6862709e2)) (q (w 0x38c08e83890eb6 0x1ec1d14bc387d2 0xe825e2c39b135e 0x2efa5e3c32700fa) (w 0x1e325dfc8c307fe 0x26bc5e38bbf178a 0x1f41d24bbf8736 0x4340ae4bc5864e)))) (q (q (q (w 0xe9418d830f084e 0xe6c5e2878d06aa 0x26bc4618bbf06c6 0x2f143c683ff08be) (w 0x26bc5df83630736 0x28942104bc79186 0x1e341ff8bc7073a 0x2efc1b1839b178a)) (q (w 0x1e321cdc9af1186 0x259a1cec0d501b6 0x1082512c9dd0d86 0x26bc46183631782) (w 0x27740e684f4977f 0x253426084a90d1a 0x274c25184951576 0x1a8434784aa9783))) (q (q (w 0x26bc52683d0978f 0x12422e43d19186 0xe7a22ec363074e 0x9c5db4a4d879e) (w 0xc3c1c28b30976f 0x13f4193831b0f1a 0x125c3c989b1135e 0x228c1ff83fd07ea)) (q (w 0x2f2646189af1362 0xe9c5db88c10f19 0x230646183ff135e 0x2eea328c5eb0ca1) (w 0x38c1f48bc3070a 0x4743ad81cd008e 0x25343b789d308c2 0x1e342518bc907fa))))) (q (q (q (q (w 0xc6c18783ff064e 0x230c1fa89af1182 0xb2417a802e808f 0x85c29685050b2e) (w 0xba460c59b0786 0xf3c2178771146a 0x1b4c35a88c10eda 0x21e44de8a250c6a)) (q (w 0x11c1aa8459061e 0xff41fa876f129a 0x1bd43b289af0b36 0x2f244e988c30736) (w 0x16b422f40478946 0x2122d6c8c308b6 0xf3c4e483a5004e 0xb3c31346b58636))) (q (q (w 0x24040e687370a0a 0x25343ad802f021a 0xc9c55d82e90f1a 0x38c5df830f1382) (w 0x117c1aa83630b5a 0x1d944d786b508b6 0x12544e988c30736 0xe6e02384a31792)) (q (w 0x46c3b88bc10eb5 0xc6c3c68a99061e 0xd545df8311064e 0x216422d845f068a) (w 0x2f244618765135e 0xe6c3b680470946 0xe742d689c0808f 0xc943b2888108ba)))) (q (q (q (w 0x230c4d780470ed2 0xc3c5598b588737 0x26c41aa849915e6 0x26bc0238769064a) (w 0x16b646183f507fa 0x1d942d6869108c1 0xe6c46180470ed2 0x12fc0c58984808f)) (q (w 0x27da1cdc4b7097a 0x286c48384bb0da2 0x89404f817304ea 0xa341cd84990ab6) (w 0x105421289bd103e 0x2d4451859b084e 0xc9422e839d1382 0x2204461804708ee))) (q (q (w 0x62c484439b935e 0x207c25d828d0b0a 0x15841878af30682 0x166c507855b06aa) (w 0x2d5c1ce89c1016a 0x1e3406589bd013e 0x11741cd88a9004e 0x230c0238477064a)) (q (w 0xf422d6c9af1102 0x12dc1a0830f06aa 0x11741cd85ad0932 0x26bc19288811146) (w 0xf44210439b9186 0xf464d788c308ba 0x12fc2c38bb50db5 0x11dc40f89450b36))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc4a245ad808e 0x207c14680b50736 0x11741ce89c115e6 0xd5443c89bd0842) (w 0x11dc46189af07a2 0x2ec42774627808e 0x274c313861d13aa 0x228c4a683d1068a)) (q (w 0xe6c4a289af1186 0x141429a881a8c4f 0x275436884ef13fa 0x212c5d9861d120e) (w 0x25144a685ad0c4e 0x2d445189d30736 0x2bcc40f828d068a 0x108422e839d1382))) (q (q (w 0xf441aa8879137a 0x11c23b88c3135e 0x27c0138172873b 0xe7455d855f1152) (w 0x228c210849508ba 0x27e1cd88c3135e 0x26bc1cec35508b5 0xe6c5e443d19186)) (q (w 0x117424a8aba88bb 0xc6c1cd83d1061e 0x13d21e8c9af013e 0xbc0e682cf13b2) (w 0x1f14071810d0e8e 0x116c4e8845f068a 0x274c02384771186 0xe6c4a283d1129a)))) (q (q (q (w 0x26bc04f83270f1a 0xf46485802e8737 0x26bc46188590735 0xe6e4d788c3163e) (w 0xc6c1cd839d061d 0x27e4d788c3013e 0x151a1cdc5051559 0x2ee21cec87f12f6)) (q (w 0x20741f486070d86 0x11dc461809f07fa 0xba43e2445d808e 0x80c0ca81cd1382) (w 0x11dc41f845d040a 0x1e4c4e9894d008e 0x17c1fe84a3092e 0xe7c19e830f070a))) (q (q (w 0x1243c6807d08b2 0x230c1fa88a907fe 0x11764d7809f0832 0x70c2d6c91d0405) (w 0x126429785010d7e 0x205c25d84bd097e 0x1f41c2883f08ba 0xcf43c6830f0052)) (q (w 0xe7c02f80490752 0x26bc2cd84591152 0xff41ff804708ee 0x27c20c88c307ea) (w 0x230c4d8846088b3 0x166c1e6820488bb 0xe7c1e583a9107e 0x12fc0c58af306aa))))) (q (q (q (q (w 0x17c25b84bd16b2 0x11c23b89af1152 0x27c20c88c307ea 0x17cc4d743cd8a42) (w 0x2baa30ec4591186 0x1164461809f07ea 0x1f1405788b28c4f 0x262457981cd103e)) (q (w 0x189c1cf834506aa 0x25344e98419135e 0xff424c83cd128a 0x116422e88c3013e) (w 0x2be0238477107e 0x16ec14c8a7f005d 0xe742b185650c92 0x2bcc0e389bd103e))) (q (q (w 0xd141aa898910f2 0xea41dd83c1073e 0x1f4383883f015e 0x26bc2cd861d0f1a) (w 0xfa43c588150fd6 0x274c20c881d07fe 0x12641e68945129a 0x27c1fe804708ee)) (q (w 0x17c22c845d1186 0x13bc0c58bc6815f 0xd0c42d839b0066 0xd8c1878af30f1a) (w 0x2bc230834506aa 0x12641e68945129a 0x26bc22c845d13a6 0xff41ff804708ee)))) (q (q (q (w 0x106c20c88c307ea 0x27b42774033813e 0x21b451a87d8815f 0x166c35386a110d2) (w 0x26f44258af3103e 0xfd44d7835510f2 0x11c23b80331036 0x253405788c3013e)) (q (w 0xc3c5598341128a 0xd5442589d30932 0x206c1fe83451362 0x26bc46183f50066) (w 0x2be04f804708ee 0x2bc1cf8a0d1155 0x26bc20c80331036 0x27c1fa804708ee))) (q (q (w 0xdfc1f240339186 0x27e4c682f4808f 0x91a057c90d05ed 0xd0e2af855704c6) (w 0xcb21cdc8df0749 0xffc196c4210672 0xeee1fe855e873b 0xff42ab82630abd)) (q (w 0xf360f089748783 0xff41e082470abd 0x2be14380ae88b3 0x12dc25e81bb0341) (w 0x203c1eb87048343 0x108222ec2150426 0x9dc05a861d9706 0xa1c17b8633120e)))))) (q (q (q (q (q (w 0xdfc22e88790e4e 0x1c9a22ec3a7074a 0x258c14388130866 0x17c03f870512d2) (w 0x654017859b08ba 0x1c1222ec2ed0f5a 0x189e02f807f12c6 0x233c27383810745)) (q (w 0x1a4453f880e8d23 0x10cc40982890c4e 0x6542cd8879084e 0x123a313c31b064e) (w 0x6404982311456 0x9cc25781cd0396 0x214c100820504ee 0xbdc319887b120e))) (q (q (w 0x1eba247c1950b36 0x104448246b5975e 0x1e3624484f48da7 0x205c3c9c32b0979) (w 0x13f241fc18b032a 0x12ea425c503164a 0xc9425e48ab8682 0x230618884ae9167)) (q (w 0x25d2461c3250341 0x151a484c197031e 0x504019490b8916 0x25160a18032921b) (w 0x107a247c311091d 0x117c1ff8b850be6 0xd5443c494d8e4e 0x17d42d9496388c2)))) (q (q (q (w 0xbe418383168beb 0x25ee10a80ae860f 0x1dd24c2c4bf0955 0x2e1423083ff06c6) (w 0x1eb40a182ed08be 0x243417687af08e6 0x1b0c2a549898066 0x26be48e8200931b)) (q (w 0x26c638384730e09 0x26f639484730e4d 0x2e1422f83ff0ef1 0x274e1ff845e9383) (w 0x2e1422f83fd0c8d 0x241c139823113a6 0x270414382f70c66 0x276611882729383))) (q (q (w 0x258c4a685f31381 0x11724a6c2eb0886 0xbac3f487c3091e 0x18cc43d820102d2) (w 0xcc017859b05ee 0xdc0da448f832a 0x17342d98079098a 0x16bc2d581c5044e)) (q (w 0x11cc3f588150f8a 0x9cc0b4803f091e 0x21ec4838201040a 0x2e405f86330c72) (w 0x166c143897b05ee 0x654175838b026a 0xde019802f042a 0x173c14280c504ed))))) (q (q (q (q (w 0x89c2d785b702f6 0x7140e58063045e 0x224c10082050562 0x3d4319887b120e) (w 0x1f143a382cf1702 0x11cc3f588150f16 0x18e01981350b36 0x26c4031862708b9)) (q (w 0xdc4de8147029a 0x166c0ca8215129a 0xbc17589890946 0xde019890d128a) (w 0xc3c322816f15a5 0xd841aa83630932 0x11841fe83f507fe 0x24340a18b8508be))) (q (q (w 0x29da031c0370066 0x11cc3d640c5842a 0x237c44041b58f5e 0xc9450a83a5128a) (w 0xde01b806313de 0xc9450a839b1101 0x104420c88a880c7 0x206c239880e8397)) (q (w 0x734104885c844f 0x26f44f88539050e 0xe8c21983570702 0x166c18788cf0d22) (w 0xbc5c28037044e 0x27bc0ca82eb1352 0x108417681b500c6 0xde01981cb1392)))) (q (q (q (w 0x157440e84731021 0x12bc11282310912 0x654483885304e6 0x89c31986de844f) (w 0x109c21284151316 0x72c2108311006e 0xbc17681b50b36 0x18c4f782eb1352)) (q (w 0x126c4ba40378066 0xd1427a41b585fe 0xe6e19284ba844f 0xde0198143006d) (w 0x243401b81cb08bd 0xbc17686b4806f 0x12e44f941438066 0x15340c581950912))) (q (q (w 0x50423089708397 0x9ca22ec033006e 0x18cc48386c10396 0xbc2cd814305ee) (w 0x264c17587c50462 0x152a0a1c03305da 0x23b436182af1372 0x20fc0e682010c0e)) (q (w 0xd6c4ef84991206 0x50c1a0830f06ba 0x1f1411883f507d2 0x117c1fe899105d6) (w 0xbb44c989710282 0x7e415741438066 0x18cc483889304e6 0x72e14382cf05e6))))))) (q (q (q (q (q (q (w 0x5340a487290e8e 0x8c40a182130e0e 0x264c175859b0f8a 0xff44c8802f05da) (w 0x25c4019814108be 0x1c940e587428287 0x84c381814d0292 0xc3c1ae87848397)) (q (w 0x27cc25e8ab30656 0x123e4b8818b032a 0x179414384330e49 0x1534244848f04e6) (w 0x1d0a247c9070d82 0x15761678725028e 0x18cc17b82f5050e 0x200411881cb091e))) (q (q (w 0x11740a184750f82 0xbb44c982eb0b36 0x26441fa83e9005e 0xcc0a0845f07fa) (w 0xbd20e5c03712e2 0x117610a80c50aba 0x73428284ff1205 0xf0c157852d0386)) (q (w 0x5343a18703059e 0x854019859b028e 0x1e043c2448f88ea 0x12f4569832b061e) (w 0x9cc0c5819513e6 0x12242478725050e 0x224c36089550a9a 0x11743198639120e)))) (q (q (q (w 0x166c23a87c10462 0xfa4176899305d6 0x117c1fe899107ea 0xbc0e589710282) (w 0x11820e5c0370066 0xcc0a081cb0286 0xcc511803712e2 0xcc0a2803712e2)) (q (w 0xa401584bc8067 0xc2419e8b448057 0x50e4a9830e806f 0x1eba084c10908c1) (w 0x279427941cb85da 0x123e0ca881688bb 0xc3a18fc31f13c1 0x2a4422f455d92e6))) (q (q (w 0x181e26a84b88bcb 0x2572313c3a91465 0x122c27846918106 0x141c0f546df839a) (w 0x7ae16b81c700ae 0x66241fc48b1019 0x25d242ec5af0bee 0x4b202ac05500ae)) (q (w 0x165202bc0ef0156 0x3be2b58559056e 0x3bc12f8ba50b1d 0x15ac2ac8557014e) (w 0x3be2b58b091576 0x97e27f83810a05 0x224e03480770de9 0x224c3b080650e05))))) (q (q (q (q (w 0x237e21580329127 0x81a481c3b70a5d 0x1dc442460b8c16 0x246e0ca891a921b) (w 0x1212247c48f0f5d 0x25162d283b3173e 0x1d0a4a6c5a5158d 0x258e3e0876101d2)) (q (w 0x1f343b680e90e9d 0x25ce10a87d492e3 0x1d724bdc9e90b39 0x191a4c4c7d500ee) (w 0x1de24c8c00f0016 0x264e008800f0016 0x44005800f0c85 0x3c00888f29353))) (q (q (w 0x51c3a049b18016 0x26f624984bc9373 0x27061da83c31001 0x1cfa4efc3c30d45) (w 0x14da4f0c7c508d6 0x2fc01a49e98a1a 0x27b61a48394806b 0xc3a4f7c4010659)) (q (w 0xe0434e43f987f2 0x27ce2b5859293e3 0x13924fbc48b0f65 0x1182272c58f0682) (w 0xf92507c3670222 0x13042954a1b861a 0x26a2512c2151447 0x26a2515c21f0442)))) (q (q (q (w 0x14d429d851b036e 0x143455089ba9467 0x2a4626a853694ef 0x2ada550c51b0b2d) (w 0x2b1e28d8aa103e6 0x57c28d890107b9 0x57e28d859705ca 0x47a575c46b111d)) (q (w 0x2c7e22d845f00a2 0x1dc429b84bf14d1 0x16a454e85910ac2 0xf841ed80330eca) (w 0x165c0f9875d02be 0x57e28d83a9158e 0x29a62bb82dd0b25 0x11fc01985a9111d))) (q (q (w 0x56e170815a958f 0x2bca592c5a9151d 0xcc48b4b458a32 0x165c1648aa708fe) (w 0x1d7427085a9168a 0x165c515815a954f 0x10f41ec85190a7a 0x138455387650876)) (q (w 0x164a0adcaff1352 0x2d142c8443d8a1a 0x1d72553c5891457 0x1d942c78281164a) (w 0xb2428c843b0066 0x13c2592c5950b22 0x16a40e686e713ba 0xcc3b2875d1292)))))) (q (q (q (q (q (w 0x12e421d85050ed2 0x12645b985351466 0x23643b58b250ad6 0x23f424249498eb6) (w 0xf7446f87650b52 0xea42cb89010592 0x252410485310eba 0x21a457782f291fb)) (q (w 0x1d742d484850d06 0x1d942ba85950592 0x146421d830f0066 0xcf41d488fd0a6e) (w 0x56e553815b1292 0x163a47ec5770b21 0x56c2bb859504ca 0xd2422a415b954e))) (q (q (w 0x25261ef830e8aef 0x16340e0834109d1 0x16360e684f08383 0x28ce1a0833910ed) (w 0x2a9e0c184e90061 0x165a592c05303b1 0x13ec5928b8383de 0x2e7c15e8596973f)) (q (w 0x100432142bd89f6 0x14c15e855f0656 0xc8455e42bd8926 0xaf624982bd04be) (w 0xaf455c8b9714a5 0x294e11e8abe857b 0x24b215ec3210579 0x29644d4851511aa)))) (q (q (q (w 0x15ac0778559047a 0x135c187423d8926 0x294c4d448d58a1e 0x6ec00381d50342) (w 0xaf443b8493097a 0x156411f81d883ab 0x7c44d4823f8ae6 0x21dc24984bd0376)) (q (w 0x8fa55ec1d5057a 0x7560ea8493030e 0x26a40f78abd0b2d 0x124c25e81bb03aa) (w 0x2d620eac2bd10ee 0x13fc15e823d0a1a 0xe8a0eac49303aa 0xa1c4ab423d86c2))) (q (q (w 0x227c375423f8b52 0xcfc27442bd8916 0x227e1f4855e867f 0xe8a55ec4950abd) (w 0x7543b74b9f81c2 0xc241b6884e974b 0x2ec62528204975f 0x2ece17482ed0eb5)) (q (w 0x2ed63db83b30f55 0xc3a5dbc0770f55 0xe1430c4bb98af2 0x186619e85970b2a) (w 0xe1e1c3805b0b79 0x1b722dec47b14c9 0x11e451b46dd8022 0x22fe23d88be946f))))) (q (q (q (q (w 0x2e82532c33d16cd 0x5b40da4b6788ee 0x28962cf8a24836b 0x22825d0c5a905e5) (w 0x11e433648a18b3e 0x24260b389088cdb 0xe1a39dc49d0e75 0x168c540405d80ba)) (q (w 0x253623a894c870f 0x2e3251ac5a31469 0x11d44a24a8188e6 0x3162d380c4928b) (w 0x2a8a53fc5a714fd 0x2408f4aa3804e 0x122c255411f800e 0x2eee1b08460971b))) (q (q (w 0x1bfa5dfc14b0e81 0x2b4c2744bc182a2 0x15042544bc38972 0x13fc59284fc8a83) (w 0x14c0f681d8964b 0x13425e3c92d1572 0xedc3fc4bc9959a 0x130441b4bcb8e0e)) (q (w 0x443404bcd9056 0x115a5e7c00b001e 0xd2427a4bd18692 0x2f56068871697a7) (w 0x2c007801102e9 0x2f66008816e97af 0x2f6e38883b71005 0x160a316c5ed0c59)))) (q (q (q (w 0x2b402a4bdd8982 0x156097812d0156 0x16e2055c3fd0aad 0x16e2056c0e701ca) (w 0x44c230412d8176 0x16602c8130825f 0x1652098cb350c91 0x147c2bd44918922)) (q (w 0x119228fc5950b2e 0x7543b54465868a 0xa745eb41d58ede 0x196c1cc429d8536) (w 0x65448f4bdf8dda 0x3c008841e923f 0x2c3424be18016 0x5c25f1c011001e))) (q (q (w 0x1e125f2c0110016 0x2f9e008800f0016 0x2fa63fe81950f55 0xc3c5f5c5190b2d) (w 0x2fbe074874497db 0xc25f8c13b117e 0x15ac2c7403189aa 0x2fd6245880a97e7)) (q (w 0x2fde3fc8349100d 0x200a5f7c0ff17dd 0x7343da4bf980d2 0x16844924bfb8f4a) (w 0x23d4235878897fb 0x2c47a4bff8cee 0x2242600c00f0022 0x3fc39b4c038b42)))))))) (q (q (q (q (q (q (q (w 0x11ec3b04c0581ea 0x2f43964c0788f2 0x27b43d54c09832a 0x22e445f49ed8f6a) (w 0x2c3224c0b8406 0x2642606c00f0022 0x23a41ca49918022 0x19460548e98406)) (q (w 0x26be4d7859c981f 0x30463dd81951061 0x303a609c065117d 0xf5c29d4c0f839a) (w 0x305e1fe845e982b 0xf323cdc47d0f35 0x30661028201007e 0x289260dc8410a55))) (q (q (w 0x1c6a4dac215136a 0x160c46684ab0ac2 0x1c6e43685bf0d1e 0xbd260ec29714fd) (w 0xa1c1794c1f842a 0x308e03b87f89843 0x4f2612c07711b9 0x1944354c2780ee)) (q (w 0x210c3f04c298426 0x168c41d4c2b93f6 0xa244ab4c2d8b4e 0x171e0c385c692af) (w 0x30be07f80650275 0x74a618c2971741 0x30ce1008205007e 0x804101801b0331)))) (q (q (q (w 0x25722f8c5b30be2 0x17c59d4c3580fa 0x30de4ea84f09677 0x292a61cc361027d) (w 0xd8c1d14c3b86c2 0x3ec2d54c3d80f6 0x310626a858e987f 0x140223bc477151d)) (q (w 0x31162878c4386ae 0x240a623c3e10a75 0x30c2d54c49843a 0x313626c89e89897) (w 0x4c2627c56b0b29 0x19a451b41318772 0x102e20585688cd3 0x26ea4e5c2611395))) (q (q (w 0x8c43124c518ac2 0x315616985b298a7 0x29ca62bc59f17b9 0xcc42694c598752) (w 0x9ca62dc4ab095e 0x9e2145c28b031a 0x30fa62ec207026e 0x317e2d98c3f81ee)) (q (w 0x25ea625c0c11895 0x1464187497b839a 0x1524205854c98c3 0x17bc366848d0817) (w 0x3ba631c5b30b76 0x15942a44c658926 0x319e343817b091a 0x31a6185830d1531))))) (q (q (q (q (w 0x31ae038806b0b6d 0x1652636c1c50401 0xccc2684c6f8ae2 0x7940f4852d0a56) (w 0x31c6286853889a3 0x11da45cc8b90405 0x13c23044778b52 0x7d42804c738a06)) (q (w 0xf6c4a44c7583da 0x31de0e682ae9293 0xacc15780971671 0x166616485989673) (w 0x22d263cc2950a11 0x7bc5504917922e 0x31f659c82f298f7 0x142a555caab0a15))) (q (q (w 0xf7c29d4c7f86ee 0x85448c4c8189ae 0x32161a283a09907 0x102a1edc3db1539) (w 0x30fa643c2350d9a 0x81c09d8885003e 0x23fc37685c300ee 0x1a6c62d4c898dd6)) (q (w 0x2c6c29c4c8b8b76 0x323603b88be9637 0xc3a647cc6b1725 0x90c58744e389c6) (w 0x130436b8a22961f 0x2cec27946d78b46 0x324e03482029923 0x8ea64ac2890e79)))) (q (q (q (w 0x84c4d2423b8eae 0x305626c8c148eaf 0x2d9a64bc5b71725 0x25c11d4c998b86) (w 0x16b42ce423b82d6 0x18b631682d89937 0xa0c2d94c9d84a6 0x7dc0f98a90993f)) (q (w 0x1d744c488849943 0x1c0c1d9870e9947 0x3ac4ff49c19382 0x32960388b8a93ff) (w 0x2582653c2091231 0x14ea654c8870c66 0x32ae1eb84e10442 0x1c725dbcbb70eb1))) (q (q (w 0x1c825bfc98b16fe 0x2f92501c98b1406 0x144c6214be5801e 0x32b659184fc9887) (w 0x32be10f82210db9 0x1bea4ffc46b13fd 0x84c658c7130512 0x2a3a659c2f505e6)) (q (w 0x13ec5624cb58512 0x8545274ac580a6 0x1f5403486fe949f 0x32e610a8988996f) (w 0x32ee3a780eb101d 0x2ea265ec5ab0d51 0x2ea623586698cd2 0x11be237846d0c91)))))) (q (q (q (q (q (w 0x32d63ac8cb50ee1 0x326409d82a91935 0x128424e85809937 0xa54166817a997f) (w 0x258448c86030522 0x32646464cc1877e 0x330e15482029933 0x18a417a81fb0565)) (q (w 0x3e430746298c76 0x24bc1b98454998b 0xdce23486e7124a 0x303a663c0ff0f49) (w 0x4343c24cc98426 0x263c41b4ccb8222 0x326e2d48c9a999b 0x85441287f1192d))) (q (q (w 0x173e2e780c6992f 0x2e2409d82a91911 0x16a45b38c9b0b86 0x255a154c2cb00ee) (w 0x3052644c5a3042a 0x169c6414c158442 0x325664a87529907 0x326e3d582891009)) (q (w 0x3c00580110ca5 0x2df62d48b7c999f 0x20243c387e91131 0x334e233864899a3) (w 0x335608081030b6d 0x32b618785131959 0x1922231c3e908c5 0x1c409b85b906e6)))) (q (q (q (w 0x7345284cd780d6 0x90611282410f7a 0x1d02528c1cd14c5 0x11ac51b4a6388d6) (w 0x6fc0f68be4946f 0x1f2c51b873e99b3 0x336e0ca8b8c946f 0x1f2c3b58c2f0e19)) (q (w 0x1f345ee87d0985f 0x7344194cdd8f92 0x1dc3ad4cdf8f9a 0x30bc4064ce18f82) (w 0x338e6468716985f 0x339639287270e3e 0x44007800b0f11 0x13340b3885c8023))) (q (q (w 0x217610b852f040a 0x339e3e68c8d101d 0x1c12674c3110975 0x812675c7f700d2) (w 0x203c3828ceb042e 0x33b61b0884a99d7 0x2d2a677c6dd1255 0xef41bc886d081a)) (q (w 0x223c37484c11142 0x14345924cf19806 0x12d625a842099e7 0x5d267ac30d0881) (w 0x251267bc0d501b6 0xc945ac494580ee 0x33ee0eb850299f3 0x1f446668af70ea5))))) (q (q (q (q (w 0x3c0058bd895ef 0x139c18582668017 0x338407f87f697b3 0x33f609e813900ee) (w 0x33fe21083390881 0x2222272c56b09c9 0xc944544d018982 0x27864f087c29a07)) (q (w 0x1e8a682c31114cd 0xc9447b85390702 0x28e651c88b29a0f 0x342639f80eb0f85) (w 0x2172685c10d0d01 0x1ae4481485d803e 0x13044d346b9842e 0x1f444bd8836934f))) (q (q (w 0x3ec07b885c9a1b 0xf0c442813b040a 0x1bb42e18065042e 0x1674359891d134e) (w 0x24244d7485d910e 0x259e24589669a1f 0xd14688c1cd13c5 0x34560b885029a27)) (q (w 0x305a468c8d10405 0x2fe43884d17822e 0x31262d38c4897f3 0x22d2612c47d1849) (w 0x11d452048b58b4e 0x288e2cf8a2288eb 0x2f224d3c59f134d 0x127c5554a41893a)))) (q (q (q (w 0x26d62d389b49557 0xe20bbc17709a1 0x11cc4ff403982d6 0x243623e890c89a3) (w 0x2d2a4ffc47917bd 0x11cc5754b4b997e 0x11d62d0847488e7 0x24d22bbc4790aed)) (q (w 0x169c5274bc98ae2 0x1d5e2d18756949f 0x2a824abc5a312ad 0x11ec1204bdf85ca) (w 0x34661da83948483 0x2a8a185c30b1435 0x7c45f24a1b96a6 0x16545718bb89a37))) (q (q (w 0x347e2a284f49a3b 0x34863a580f51015 0x21c6511887110fd 0x160243fc0051691) (w 0x130448186b710da 0xc1e2b183068d6f 0x226626284c31131 0xff45a4ca610d39)) (q (w 0xc941e98a389a47 0x17dc00181989473 0xe0b585e90c22 0xc24d849f0b19) (w 0x81c0f282530352 0x7344628a510566 0x23b44ee88ff0007 0x17a607f85df0bc6))))))) (q (q (q (q (q (q (w 0x1d82463c8c70ed5 0x1dc43b486f50d6e 0x2c4451146b78eda 0x349e23588129a4b) (w 0x3232694c0691189 0x33fa695c0770bd2 0x90c06a855b082a 0x307420f4d2d8802)) (q (w 0x107e32288f30ca6 0x32e61008cb9040d 0x1f52697c28104fd 0x1c46624d31955e) (w 0x220c2b18469077a 0x22844478c03110a 0x34ce0a98740998b 0x1c643958cc50e65))) (q (q (w 0x2892662c7270e46 0x1acc2b082c91622 0x85444388a11232 0xc6c47d830e9a6b) (w 0x34e62f987d49a6f 0xa5c395872319e1 0x24ec6414d3b94fe 0x14fc66287169a7b)) (q (w 0x331653f8d3b052e 0x1f243b48a451015 0x334a662ccc51a77 0x121424085b9077a) (w 0x11ac6994cd3816e 0x1c466987210902 0x19e42e186ff117e 0x221c376885d06e6)))) (q (q (q (w 0x1d743eb80ff148a 0x1f4c3ed877b0f7a 0xee46694d338076 0x22d431d88e310fa) (w 0x1da440582970176 0x1e443f688210e5a 0x331601d8cc51a6a 0x1c2a69fc07b167d)) (q (w 0x1d2c3f6885d02a6 0x1da440582151502 0x34cc6628d350f92 0x217617482ed04d2) (w 0x1ff2540caaf1a71 0x11841a28363128a 0x21745408d350ed2 0x1744063485d85da))) (q (q (w 0x1c40358cd3000a 0xdcc33c85c3117e 0x3fc52288870dda 0xd8468887de928b) (w 0x1f4c6788461068a 0x34c437389dd0fb6 0xbb43ae89450fae 0x1dec3ed87d304d2)) (q (w 0x1f74479808d0f7a 0x1cb242ec85d05d2 0x22d414b8a8182a6 0x300c319893b112a) (w 0xba469a88871906 0x2c9c3ef485d90ba 0xea43ea8d3f0742 0x1f4c6018cf1155e))))) (q (q (q (q (w 0x1ba434784c10fb6 0x221c35989a70dfe 0x225602880490fba 0x11ac3ae81050e81) (w 0x1dec3ed87d3128a 0x344c3ef4945811a 0x25143eb88a3027e 0x223c6788aaf0faa)) (q (w 0x277405287db0fa6 0x9a444a88f30dce 0x22d244ac7dd0f7a 0x119c1de86031586) (w 0xdcc31982cd0596 0x221c641888f1806 0xecc50c87fc928b 0x225469a8b7b0752))) (q (q (w 0x2512561c2e910ba 0x1f2441087ed0f22 0x43469e49459a6a 0x34d432289451016) (w 0xba442e889501c6 0x27ec660485d9586 0x22dc23381490e1e 0x1e64601888f06f2)) (q (w 0x221c31988250fe2 0x325c6874895901e 0xacc1298093059a 0x1e644198cdf14a2) (w 0x16742e288250fe2 0x21f24a2c7cd01fe 0x1c3c4a28d3f0752 0x2b0e609880100e2)))) (q (q (q (w 0x203c6738a4514f2 0x19e401d87cd0fc2 0x2c9e37685c3110e 0x1dc10384a70731) (w 0x20cc66f880109ea 0x2dee1a2836706c6 0xb3c5be81fb148d 0x118264bc74f0276)) (q (w 0xbb43b68b2716f6 0x1b9c32d891d13ba 0x20b417486ed0b3a 0x339c5614b2790ba) (w 0x22543b688830276 0xec3e687e1101e 0x170c443867901c6 0x1db244ac82d0dda))) (q (q (w 0x225408b8111192e 0x1f343f086ed0b86 0xba442e8b2701c6 0x1cc414b8960912b) (w 0x2b0e0a481470e1e 0x1f8456188b7111d 0x1502561c8870c66 0x300c2c08567065e)) (q (w 0x115c2338cd7098e 0x1b2c27586550b7a 0x1ac6358373128a 0x291453c80ff00e2) (w 0x203c561876d19ce 0x20943f887990fc2 0x221c368808d0f9a 0x1a3c376866f0b86)))))) (q (q (q (q (q (w 0x150632989d30dd2 0x41608a8105116d 0x131c4448297018d 0x1432f85d1078a) (w 0x1dc038806b0b56 0x1db4441813b00ca 0x223c2e18379020a 0x1fc43cc86ed1806)) (q (w 0x194c2a080e3011a 0xba43f08269112a 0x2f52063c85d105a 0x156a082c0b51106) (w 0x298c3eb44c787ee 0x1f5c5e887d48a83 0xb3439d45d18fbe 0xa5c6188b8f1112))) (q (q (w 0x16aa32ac8870c66 0x19e445e465f8126 0x242460c485d910e 0x54c39a80b70526) (w 0x1dc443188bf00e2 0x85441487f50f42 0xb2c166803b1076 0x52440987d10fca)) (q (w 0x1bb42e1885d0e26 0x1d4c641859d123a 0x22d410a87d116fa 0x1f9441d88870c66) (w 0x13d425389ae912b 0x201441b8ccd108a 0x11841a2836306ce 0x1b9c32d89dd112a)))) (q (q (q (w 0x1f9441d82150dda 0x129e06382e91062 0x804262898f1835 0x31ac48486ad02f6) (w 0x3fc45f837300d6 0x217438981490ee2 0x23441487f50f42 0x1bb42e188870d66)) (q (w 0xb2c166859d123a 0x1f445be87531906 0x204a422c7e5042a 0x129c340884513a6) (w 0x31c418883b05d2 0xb341658898894f 0x21164aa82f50a5e 0x1214341867d10d2))) (q (q (w 0x18cc42285e290bb 0x54c38948458bba 0x1d4c5758812912b 0x31c087811d1133) (w 0xea442e4945894e 0x20a43fa87a11432 0x2114646485d8fa2 0x85442e88050766)) (q (w 0x1f4441487f50f42 0x1d4c08387711026 0x223c233846b08d2 0x129c4a288311026) (w 0x41e063883b0fca 0xb3c57b8215130d 0x1dc441d87d10ea6 0x320c41d48458fca))))) (q (q (q (q (w 0x41c0888753059e 0x31c3f289450fa2 0x46c44c4107894e 0x31c08386810216) (w 0x335c45f485d894e 0x29142e18467077a 0x1e84376888f1122 0x1dc404688290fea)) (q (w 0x1f44409883b05da 0x217406381070d02 0x2114451832c9133 0x217444c8115021a) (w 0x41c340809d014a 0x1532083c4a7018e 0x12a253c16b02da 0xaf43ef404b80a6))) (q (q (w 0x1d72422c7dd0fc6 0x1c5a42ec7bd148a 0x28d4082871f01fe 0x2d406c80d110ba) (w 0x221c31986e910da 0x1f5244ccc030752 0x323445f84f51676 0x1f7c3ae81cd0916)) (q (w 0x21e438b49458f7a 0x263e43c871e930f 0x122c0e682270745 0x17c43c872f19ca) (w 0x28d44c3898f117e 0x170c57182ed128a 0x18cc374886d0dda 0xea437389dd110e)))) (q (q (q (w 0x34ea113c1071806 0x1cb24a2c0b501b2 0x1f745718a3510f2 0x195443c8732931f) (w 0x1f3c3f9879d15c6 0xea44c782270fc6 0x223c601846708d2 0x18cc374886d020e)) (q (w 0xcb2113c2e9110e 0x2cc444c898f96a6 0x125c0068c030752 0x22661748227020e) (w 0x1d543af86550e2d 0x28d438f46558eb6 0x251442e8655148a 0x1ba443680b501a2))) (q (q (w 0x11a423388870c66 0x195660183a9111e 0x2874164844b08b9 0x117611281cd12f6) (w 0x10c437cc6f9061d 0x21763de8a350e3e 0x88413f845d185d 0x146c521800f037a)) (q (w 0x1be41a085350a76 0x19541d4885d14a6 0x1254083888f1806 0x1ba443686ed0b86) (w 0x1b9c4ee88870c66 0x12541768abb001f 0x236222ec2e91132 0x21b41d489bb145e)))))))))) (q (q (q (w 0x41c42ec6e91806 0x10042af445d88ba 0x12543bc88998486 0x190c6468784928b) (w 0x1be401b89c90802 0x25141768abb0caa 0x117408384850752 0x221c33c8227092a)) (q (w 0x89e17486ed0b86 0x33cc32acc7b1359 0x89c1748497128b 0x5c44d64a2f820e) (w 0x143c5354a4382ea 0x34b419688790862 0x28bc521840101aa 0x1174083847f044e))) (w 0x44f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4036862325767564787853464871448049600101040142),(2,14794586003383372562438),(5,98967590600871),(7,12455259603793495961867796077800503109856348006173234543968347),(8,981883686357368922),(9,657604719695413264),(21,127008760782983),(23,778304),(24,9187564043226314096808),(25,1835103),(26,3122240453370060352856836095339397995703648263),(27,128657491878089),(28,2028404386284037923462673126735878),(35,8265082710607321956496),(37,114363102224523),(42,3166841946425577600608726120151796729356886022),(43,85837127803408787347546131),(44,47193029763942231168648880212066566154),(46,923340190273118349),(49,127007485771918),(51,4722803375466290036753),(66,7674777888648294695046),(77,111838108835827811588194388),(79,38688024574646132289126426),(80,1914089222441615402),(85,134156727894235),(86,123615100178952994481725446),(87,38688024552122086167093270),(98,1441214007528054809),(99,594280738843722256833753915486),(112,123709286916303),(119,1121529913650462902),(130,55314186098610495746687000),(131,614090803521052000414520320094),(132,120410080534685),(143,837756402579759239),(144,981886983952629915),(145,120410617372811),(150,1012654900665982928595003260938),(151,120410080764061),(152,153824247165813226898073070772647151149090),(159,14698496147),(161,132505379897520),(173,1121528809910419486),(175,1085482420772519966),(178,80273610948643),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,911232676960712175905661231149),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(196,194621209362531),(204,10847144912192706764806),(205,1044962120432017577),(208,1040455772025569414),(209,126455112851590),(210,233649442471950),(218,29922832695026112912244742),(224,16108036281),(229,123155973406774),(233,10994736881380184383498),(234,1040418382992457758),(236,102266125508746),(237,128654404575370),(245,1032476148866307254680977383441),(275,41210733363338402373192634910674501723),(283,11289668611578937106450),(284,11289920813158069854226),(285,282270278373146871828672757766),(286,1058466322915647630),(287,3579091724402445123609),(288,601694174053453080856019599391),(291,837769598330101906),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(303,129207784546474),(307,136355684122836),(318,1085494517883805879),(325,1396182408629731369),(334,1121521114201645228),(340,16617317573799608729180576988619096095),(350,38689869460746878073749542),(387,2454461274771351914339831692976134),(389,1008923428546789520),(395,1468216364308684806),(396,1468229558448218118),(399,1085481323139809415),(406,1035943376841785478),(411,132506990485703),(415,1117024664621293736),(417,8966135548799832473746),(423,12175256455500821782538),(424,12175328513094859710474),(425,12175328519691929477130),(439,1053968764360220736),(441,4722803383716654194714),(451,8892393607397393309752),(461,127558852665510),(462,8486488675484553076870),(477,133605831172274),(480,133605831172277),(486,16616688737389691836617105506075492358),(488,544999332962074680),(493,9187564045973952462993),(494,132506252378321),(499,8855446075509857976462),(504,1085496717980950733),(505,1522279351851835410),(508,116012168577171),(517,112443752355270242096021554),(527,72544035363779073847378041),(540,16711778457),(541,16711950540),(542,134156593750204),(543,8892389116998885998797),(556,8966135553747634798738),(561,120410080493651),(562,120410617364555),(567,123314123386407213708361757),(569,70375254482973),(570,1585333595798102089),(571,436884902009831455),(582,194620672491619),(583,1035951071812124711),(584,136353603354803),(586,15705358563),(587,16242229475),(588,16242262243),(595,203417369329699),(602,1040456322586566806),(611,134156727787698),(615,13282160193960348811304),(616,4722803382063359827990),(617,13282196226605859799080),(625,1085495617529675945),(626,9187573055373639614631),(627,9150670557827942711496),(644,269902968788123804504984715298),(645,1639371844329504812),(651,8670987640872774353051),(655,74962330121231250302075052),(659,38690090848694061817667640),(672,981870487184056384),(686,1094495119666118810),(691,113652751997893262736949332),(692,1675405039931916340),(699,12765628834750780792858),(710,1630362445917470779),(716,16376496189),(718,28992077918),(725,14351864145614343323654),(726,238047488983054),(727,14499438098204019736582),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,12765561280205473407007),(735,3449143),(736,3023169),(737,3514655),(738,3547451),(739,136351858401432),(741,3186959),(743,14462490561363849658374),(744,856725237389638815380067057690),(745,3449113),(746,3514649),(747,3547417),(748,3416349),(749,3514653),(750,3383583),(754,120410818969754),(755,3547423),(756,5821333838919515698717910599196686),(757,14647165183078376472610),(758,14794739135668052885538),(759,3187043),(760,50180425894264476946820392258879422498),(761,120410416038027),(762,11031603344631304355874),(765,14647165200672710262850),(766,3318091),(769,14942313105852063088706),(770,176474837827598),(771,1121528813870399654),(773,576512432168812558),(775,2028448957264014187361744988487686),(776,282280554095039643588122443794),(779,123709756661963),(780,1712316),(781,1117012568180719711),(782,113812742258830),(784,3547447),(785,14228750535),(786,4722789854223926706202),(787,132502963167313),(788,129359785358015156426326031),(789,13872496542762679066649),(790,247606446115881701997610811420),(792,80273610948675),(798,38689795660247138023440432),(799,80273610948709),(800,981897980679020598),(801,711649014735487006),(802,1035908187906162790),(803,1089951383434608754),(804,15052993570294320398402),(807,3187019),(808,12212194965348715659298),(809,1080944184179867760),(810,132506923581613),(811,2892111),(812,3481935),(813,3514703),(815,117570471157442691138142214),(819,4722803382617142607898),(820,32342160285471891861512206),(821,3039579),(822,32342381650910976496230442),(823,3514715),(825,247616118703174372530829410332),(827,702641815480746012),(829,3088737),(831,38689795660256485818630192),(832,1116972981198831736),(834,1053922586415644778),(837,981897978665754648),(839,3449191),(840,1040445877024710791),(843,2271889873848535090615370251567138),(846,1843404),(847,2973999),(849,36574175471427285135523896),(856,1090000867430719627),(858,1008906378532102201),(859,41210936217151952041724562080182698014),(860,4722875446808451604497),(861,114363102478407),(862,4722803376019267469382),(864,3383667),(865,3416435),(866,35063092006408789468790858),(871,8523413691580089196682),(873,117111881121927),(874,7785453852792479875210),(875,7627097171416228316220263823319101),(878,98968060395688),(879,13355960682703672369211),(880,11806492703664504242205),(881,38690090848697360352673840),(882,101716705247376),(883,27918336094),(884,28186771550),(885,28455207006),(886,28723642462),(887,16376537293),(892,9150670554528199868616),(909,69955552220664109067963232467118645286),(925,2454431560583041301546289728946210),(939,1441218405574565905),(954,819735405792378934),(956,837749804301860922),(958,1085497268139327537),(960,120410281820299),(962,927821796849270862),(964,981864992377716826),(966,1630427866859126826),(967,136905506963666),(969,127008760971399),(971,133605831123122),(973,2914918868503522131982),(975,8634116677870720508108),(977,8634058125577939419334),(1055,8634058074443668545626),(1056,1639370194860736556),(1057,9664602161),(1058,599233709660650295198338252838),(1059,196819561537603),(1060,196819561537571),(1061,1058470170803519626),(1062,113813010628689),(1063,113813011112078),(1064,1360113478563782673),(1065,3383655),(1066,2629919),(1067,1445707159513022486),(1068,120410617798795),(1069,9150621011627119288416),(1070,8892389059817301090398),(1071,1292603466162077744),(1072,1288079525166702614),(1073,708176663915671796788658708502),(1074,770202407363797126),(1075,1058459725644046478),(1076,3547457),(1077,316941062212147251711515475982),(1078,3449209),(1079,3088705),(1080,4464634545524142039088),(1081,11806425166163170754577),(1082,8264979067335235330075),(1083,1094503917638443206),(1084,1671321),(1085,3383599),(1086,1585320400517603359),(1087,1338782651207984607975840436797446),(1088,127007687565462),(1089,576512431430516758),(1090,576512431430483982),(1091,27717009502),(1092,576527279736995896),(1093,3088695),(1094,4722803376016045850646),(1095,70375254507612),(1096,70375254507600),(1097,113260302041103),(1098,1116979029519302672),(1099,8855148803293056737310),(1100,133605830877331),(1101,576527280542302264),(1102,3481959),(1103,133605830836307),(1104,544999334170386526),(1105,129207314825423),(1106,9150666051479267770566),(1107,16309248202),(1108,116562125701262),(1109,127007083511974),(1110,116562259992721),(1111,15200662105624205197377),(1112,1360143716006101034),(1113,127008761307302),(1114,175929444278328),(1115,8855419025868775497821),(1116,157783140155406),(1117,8855139778499468304443),(1118,1585329197751713809),(1119,1288079525166702606),(1120,1612398074918617126),(1121,1040455772629549190),(1122,1360145915297792014),(1123,91282533294887394091450382),(1124,1094477525801844870),(1125,981898531575742554),(1126,11437526296992653131814),(1127,8892366588004559020166),(1128,3468204081731334258702),(1129,10551974489564368805902),(1130,8892398125847945208020),(1131,2629947),(1132,132506923630800),(1133,176474837794830),(1134,3468204079532310970382),(1135,2039903),(1136,136905506832562),(1137,3514721),(1138,2892097),(1139,123155906568222),(1140,28412708595820634847920142),(1141,10670833718),(1142,3416379),(1143,123157785616442),(1144,123159933100122),(1145,80273610948672),(1146,1008886590141939808),(1147,127007553347786),(1148,1933373),(1149,120410416455834),(1150,16712040629),(1151,3481903),(1152,1933525),(1153,111225898279992691517685777),(1154,115462613680263),(1155,3383607),(1156,255045873673483131460744527882),(1157,13651113095330943262802),(1158,70374046031894),(1159,1292563332980850710),(1160,1292563883072208918),(1161,28411823044005510452002830),(1162,3579091739246523285552),(1163,576522881019158584),(1164,576512433712496688),(1165,4722830405312002261006),(1166,3547439),(1167,1950115267191635982),(1168,1117015865104793657),(1169,14315123807345938333762),(1170,576514084926357584),(1171,114363102478495),(1172,1121528813870252237),(1173,136905506963634),(1174,1094504467595583658),(1175,3416411),(1176,114363102470286),(1177,16644055153),(1178,134156526633164),(1179,132505111470256),(1180,16644833409),(1181,8486340029205837258813),(1182,8929061886975671803965),(1183,1117012564959494239),(1184,13208413754460270542886),(1185,1117005967889727583),(1186,132506923581626),(1187,8633787858466026315806),(1188,132505379938449),(1189,8634085096041432768608),(1190,193521630584911),(1191,132505111175335),(1192,9150670557827942449320),(1193,16174882992),(1194,3481969),(1195,544987236320862256),(1196,15772237997),(1197,3383659),(1198,1040445877024571527),(1199,1414189110893436954),(1200,1441222253865271313),(1201,7600896314770914394139),(1202,3449203),(1203,111838994743435552883564647),(1204,31133345029215471859277838),(1205,113813010628743),(1206,129207314784410),(1207,113812742193233),(1208,8855274911783164182555),(1209,113257281601585),(1210,2028404384168011861222355525255174),(1211,264949393987766173110248816646),(1212,13872528070710057934904),(1213,4722848419710847377458),(1214,1360145915297710094),(1215,1117021357562339383),(1216,4722659249833994698766),(1217,936862532081139847),(1218,1612416766616289318),(1219,112160789479448),(1220,113260301385743),(1221,1116976274834137143),(1222,1878064824006098994),(1223,73148498570856949995421830),(1224,1089970077414260850),(1225,837768498281513018),(1226,102261762555947),(1227,120410617634975),(1228,132505379938511),(1229,1058466322915647686),(1230,1612345298024710199),(1231,11585073225236054728730),(1232,1058466322848465038),(1233,129207784038539),(1234,11806492734451232464944),(1235,13577348635934461796369),(1236,810742502202261534),(1237,13872528070709923864632),(1238,132506923581610),(1239,576512432571498534),(1240,98967590600768),(1241,1933429),(1242,4464621031976145002552),(1243,1998909),(1244,87421442588700),(1245,16376537323),(1246,1094503917571063974),(1247,711635265403674654),(1248,1080977169931051089),(1249,13651108582383788974135),(1250,986404880519880904),(1251,136355885498548),(1252,14094508182),(1253,1482931),(1254,1666395091361349714),(1255,1540213),(1256,120410617634963),(1257,14698102931),(1258,3481963),(1259,1933493),(1260,11437499272096421175334),(1261,1998957),(1262,3416427),(1263,36574175471427285135327249),(1264,8265123232005697019962),(1265,13355960682153647882282),(1266,1540205),(1267,819734300642762767),(1268,132506923630768),(1269,1085497268072218825),(1270,6774904225824438227951665614864398),(1271,8966153560996902494342),(1272,15906644171),(1273,136905507045564),(1274,1058466323049865370),(1275,8486321992267675230262),(1276,16711852220),(1277,131951059542065),(1278,13872496541113814605880),(1279,4722776353871411855374),(1280,6973675491067398676618),(1281,136349642858551),(1282,851282596235452572),(1283,1013425378772484246),(1284,7748564838554048479296),(1285,1094498968359362743),(1286,132505044336841),(1287,129207314391179),(1288,14161641672),(1289,123708951330966),(1290,127007486197902),(1291,124807925784691),(1292,114363102093451),(1293,1089990966390153351),(1294,4722789853673566847002),(1295,1099011915513651410),(1296,120410617405587),(1297,13577348635934797389872),(1298,13577348635934797389889),(1299,1999021),(1300,1053962723422486732),(1301,16712106225),(1302,7505387856700126030729720984199195),(1304,1121528813870252208),(1305,133606435250377),(1306,113650834045464184061698073),(1307,7018293135022669957784852675117087),(1308,72846304045480686325579920),(1309,129207784661197),(1310,129207784562893),(1311,1085494518957400233),(1312,297137347494716228791800496162),(1313,1085496712611577990),(1314,4722789871266356781078),(1315,4722789854223926640666),(1316,4722789852024635015190),(1317,114363102478471),(1318,1085481323207401670),(1319,13577312604388260962369),(1320,11585037213481465954335),(1321,133605830877365),(1322,289712427268365160154757873716),(1323,13208413754460270772294),(1324,1121523315976364201),(1325,1040455772629557383),(1326,16712098028),(1327,129758143275051),(1328,129207314825421),(1330,132505782575305),(1331,74961665912330613857763511),(1332,136905036882101),(1334,8707921672962785788108),(1335,16309387477),(1336,103915862712458),(1337,1121528814205984976),(1338,544999330948808729),(1339,16175161525),(1340,10551974509357457203214),(1341,282281160218219458583758716934),(1342,123616539322239865447612450),(1343,544997684231544888),(1344,1035914235689615384),(1345,13758980284),(1346,1085494517749620880),(1347,1103511659198554168),(1348,14697521179),(1349,133603951558803),(1350,127007687368839),(1351,576512433712496696),(1352,1121528814205984944),(1353,16376094877),(1354,1666466560019808338),(1355,120410080764063),(1356,1121528264315732168),(1357,14698496027),(1358,136905037021384),(1359,14698561611),(1360,16174776493),(1361,14094033031),(1362,1765467133854670854),(1363,74962256293718161576345773),(1364,901329760518984575619112189995),(1365,33853944681719847509622818),(1366,16644980972),(1367,576522881220722767),(1368,1085494518957547718),(1369,132506655146185),(1370,1012658830855501810954313785354),(1371,132506990485680),(1372,1094504467595583690),(1373,16309305557),(1374,1094503367748239538),(1375,133605830860978),(1376,1085497817022742734),(1378,130305953980587),(1379,6510313537),(1380,1085494518957637836),(1381,1630361895557636173),(1382,13318999609771288756258),(1383,103916332474506),(1384,129207314366603),(1385,127008761258150),(1386,15839223963),(1387,29319919527907518688133149),(1388,16175161545),(1389,133605830910133),(1390,1855553419583356976),(1391,213862662848611),(1392,14698102859),(1393,136355684163789),(1394,11806492734453178703928),(1395,576527279065669657),(1396,1441281631721103408),(1398,13651113095329265180691),(1399,136905574121529),(1400,1085496717980852429),(1401,2040012),(1402,1121523315976560841),(1404,133605360902291),(1405,136904768413877),(1406,15839223981),(1407,16711639221),(1408,129207314784443),(1409,4722888963654916227154),(1410,15772000413),(1411,1085496718383653076),(1412,16376488141),(1413,16712032489),(1414,132502963200081),(1415,1094498968963309715),(1416,16376103021),(1417,10551960978765486702617),(1418,130306826453197),(1419,16712098011),(1420,1121529914053001416),(1421,8892389106002628772016),(1422,127558852821199),(1423,8080619762471717273746),(1424,103915392950410),(1425,1058462474557808840),(1426,1062978719843827884),(1428,112443752355270242096283730),(1429,1103511116020621519),(1430,1117025764267163848),(1431,1117025214511497424),(1433,16175161548),(1434,123616834470152191827386402),(1435,13208413748962376736809),(1436,52174511276858908223245567086349860904),(1438,100066833784975),(1439,1058460275534053515),(1440,1121528813870244045),(1441,1058460275534569670),(1442,16712081645),(1443,851282596369686674),(1444,129207717552338),(1445,7626502960197297506166424807735362),(1446,113808983597127),(1447,13355924648406880313355),(1448,1044962120432017543),(1449,133055538421906),(1450,15839436988),(1451,127007485812883),(1452,1117024664487215302),(1453,100067437764751),(1454,61479228978961233119319965065135325250),(1455,130306356682952),(1456,1121530463137489065),(1457,1067467474789310662),(1458,936862535436583047),(1459,235301998436383),(1460,16711647413),(1461,136904768422069),(1462,16308994229),(1463,2974031),(1464,1950089428668301334),(1465,136905372598477),(1466,1053962723154034888),(1467,74962367014719950362837190),(1468,819742553892372496),(1470,3579091724402713559069),(1471,1116992773347090489),(1472,11806492703664504176669),(1473,15839109291),(1474,113809520967815),(1475,123615100291544634567647238),(1476,14315123796898967068706),(1477,122407096840658888262115334),(1478,13208386729564038815782),(1479,11806492703664504217625),(1480,132504909906065),(1481,14905419607257672720418),(1482,819754099772031030),(1483,133606435250389),(1484,1058460825156141226),(1485,8892393620048891740359),(1486,16376045725),(1487,1013426478284095630),(1488,1441205211435073592),(1489,7637771781922016583734),(1490,1058472916629209118),(1491,1085497266528559277),(1492,32342344752912628957028366),(1493,1035952723563528399),(1494,136904230830104),(1495,8634058125027780444298),(1496,11142306355111057031182),(1497,12281397278),(1498,8855364996965891448886),(1499,927841589400092687),(1500,134703866249397),(1501,129207314800794),(1502,120410215104712),(1503,123705728958492),(1504,123705728958480),(1505,9150666051479267508390),(1506,114363102011527),(1507,8966180598543021457585),(1508,1094506666551582924),(1509,8265069165717538734161),(1510,9150639029324163661929),(1511,1116991675178483832),(1513,13355924648408021327914),(1515,124806650757288),(1516,9150675064176751984848),(1517,8929151952371149840465),(1518,113643749955257346237980728),(1519,16174653597),(1520,810742502202212376),(1521,1053941280395296874),(1522,98967590625448),(1523,927840490828922958),(1524,1035941176207327271),(1525,16174915772),(1526,132505379864764),(1527,981870484633411611),(1528,86446239585475346231975950),(1529,136905507012792),(1530,8486484121854260568154),(1531,8265123242997524987979),(1532,1089984369185931279),(1533,1053944579600334891),(1534,544988887534764112),(1535,67707889381477186628796509),(1536,1008905284121591904),(1537,66526963810384),(1538,711654509138894875),(1539,113260301639771),(1540,8486186851288941322263),(1541,3357573160184251146254),(1542,1035926881885814886),(1543,3948013091778749259793),(1544,1117019163639873575),(1545,1288079525166702609),(1546,1085494517682217105),(1547,16309248154),(1548,411077715929231053555777610326019267510278),(1550,544997684231544857),(1551,1441222257086570556),(1552,11806492703664571342873),(1553,1008919572671356943),(1554,355810761391726614),(1555,1288081175776321558),(1556,38689094508318755171516433),(1557,16107307057),(1558,136355549028417),(1559,708172432675303145588157923422),(1560,11806461196059701379097),(1561,91284894117785883143143462),(1562,1040445877024596103),(1563,1914089222441812010),(1564,129207314800787),(1565,1058466322915647623),(1566,986402681496150155),(1567,117570471193471488694116358),(1568,1121530463808970936),(1569,129206509478058),(1570,1085496716705767594),(1571,1085495068646047889),(1572,13577312602188029632529),(1573,117570471175457090184601610),(1574,1085496718316142761),(1575,16712097980),(1576,16175161461),(1577,38689869402176441069002778),(1578,960671695881713977011655163933),(1579,13872496542763753201720),(1580,1121528814205984849),(1581,891425031574052344718489354278),(1582,767614100285683726121861111835),(1583,16616688732437931716369072554770653190),(1584,132507057684680),(1585,503637843795665278203456558679590902759458),(1586,1121529913650503862),(1587,549957784193497929607120731413282958934050),(1588,136905305702613),(1589,14942159955973921456143),(1590,1360119526280503334),(1591,16309199036),(1592,132506923434160),(1593,1058470171944501387),(1594,129206173704365),(1595,1414189110893436978),(1596,20106784481367164887935140564314718242),(1598,3568546647687712776216950294539738709804531752),(1599,1639371844329496620),(1600,1085494517279621265),(1601,62128715735100),(1602,936862535235256395),(1603,1010270902122921203043815292947),(1604,544997683627565111),(1605,487304290122605574901487157182466651111458),(1606,1288079526509109279),(1607,2028404388097315963407477214691343),(1608,109415461452963107158966287),(1609,1360130521396756497),(1610,9150404801458388541468),(1612,3579078221300815585311),(1613,9150512902143969075257),(1614,247606446115877198397983440924),(1615,960671696029278924051612762146),(1616,1121528813870096557),(1617,7600770197484512739350),(1618,122407096840658888262115343),(1619,797207509097521212),(1620,576512433712463889),(1621,1121528812259319953),(1622,1058470171474780360),(1623,1085466478256726161),(1624,9150404794861318774800),(1625,96723215973965199523192892),(1626,614073271440088721703345553438),(1627,113259361861647),(1628,11142761248912809738278),(1629,8855419025868774957083),(1630,13466420430076284846086),(1631,206716776947813),(1633,11142108172536653242382),(1635,6863008500583537827867),(1636,3948013095078022340625),(1637,8080601732130087682126),(1638,1117021362931564587),(1639,1080962878159519856),(1640,539769061058762446553242501160),(1642,122407096840672632358789126),(1644,128105185681579),(1645,13208386729564038815799),(1646,7626800101776549144912080545464376),(1647,1080992565912535083),(1648,927843788423381007),(1649,86444025958170454651265048),(1652,127558852329543),(1653,91282754799957861403934758),(1654,8670987648569691291786),(1655,9187573047673702678696),(1656,2596448045215476163395107301343298),(1657,1085496717980680364),(1658,1117015866649149592),(1659,124806851911818),(1660,1117024664487215311),(1661,1058470170803527819),(1662,708167596529302829299073802262),(1663,9150593983438795243670),(1664,4722911480553876996152),(1665,127007821783182),(1666,74961665912330613857640519),(1667,72846414748459278496555184),(1668,8043618171433854951451),(1669,74961481197161656525832312),(1670,614088988508761394305948942386),(1674,8670987639219748421766),(1675,133605360918667),(1676,100948885029553636389298190),(1677,130304208887976),(1678,9150675064174335721653),(1679,109412029908191688335450154),(1680,8486484144393913065499),(1681,133606435201243),(1682,111230178262397112317435952),(1683,9150566911255912357917),(1684,11142315349115366932497),(1685,282282671486287056044932120607),(1687,824256599484973113),(1691,986404880519848090),(1695,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c184838109cd 0xf2437c44318f46 0xea45ec445d861a 0x73427885051122) (w 0x203424586e713ba 0x41c24b87c3128a 0xba411388111016 0x221c3198ae4945f)) (q (w 0x14ec1548ca694c7 0x1d8c01b83410fee 0x125455d82ed0df2 0x1f5c44883a910ba) (w 0x1f0c3c388090fd2 0x89c5178037820e 0x7bc679422785d2 0x259c3ef4a6b935a))) (q (q (w 0x1b9c42e896513ba 0x21763ee87e30dd2 0x1cb439989670e5d 0x68e4a781a292cf) (w 0x9fc05389cb0499 0xa5c4b380d10346 0xea422f8a630502 0x2594113885d1122)) (q (w 0x251437389dd0dd2 0x305c1748107092e 0x214c4604227844e 0xa040d1827e90bb) (w 0x28d40828d2e9183 0xbb40b9816f14c6 0x18cc0718a1911e6 0x328a4b3c8870da2)))) (q (q (q (w 0x41605a810515ce 0x1f743de86df0fc5 0xb24248827e8dbf 0x124653189190502) (w 0x82424886df0fbd 0x4141a081a30a76 0x141437389dd01c6 0x28a41fa8267061e)) (q (w 0x41657182ed12ce 0x10542ca826505cd 0x68c28d8cff04fe 0x2940868aad10f2) (w 0x2b8c08280a3013a 0x11fc11388910752 0x25140838a2f05d2 0x416083849705d2))) (q (q (w 0x68e05180a50abd 0x2aec176800f0249 0x41411382e9006e 0x41411381a3092a) (w 0x48c0b9400f892a 0x3c0d183fd0776 0x3e1138105092a 0x224444d83a91181)) (q (w 0x13c2868500806f 0x41c1138a4300a2 0x158401b400f801e 0x28c04e80a50ab6) (w 0x4141138107001e 0xde1eb8d3e801f 0x3332027c48b17a5 0x4161098203128a))))) (q (q (q (q (w 0x20dc666834513c5 0x20144a283d70746 0x304c646805f0e26 0x277417487d114f2) (w 0x204c37686e70b86 0x20c41768771020e 0x48e007883d092e 0x412092c3d71879)) (q (w 0x8ac484410580ca 0x1fd46668d0d040e 0x1f442ce891d1052 0x246407b820b128a) (w 0x201403b82a90276 0x1f440828713024a 0x16742e1891d05d2 0x1fd43d081070dda))) (q (q (w 0x1f9417687711052 0x125c41886810076 0xee091800f107a 0x294422b8225113d) (w 0xe8c24a8837068a 0x1c4c40283d7006e 0x29e46098c8d00be 0x171417487d101fe)) (q (w 0x1bb42ce85c30cde 0xec1768771020e 0x305c00786811026 0x11741b640378076) (w 0x25145d783d70746 0x3234389805f100a 0xba43e8810514f2 0x1bb42ce85c3123a)))) (q (q (q (w 0xbb43b881071026 0x125c01b800d0fca 0x274c01b403b801e 0x266437c403b8076) (w 0x35405489c9082e 0xec12181070802 0x32644024037806e 0x204c17487d1006e)) (q (w 0x3c17687710fca 0x47a01bc03b182e 0x23ec54c403b85da 0x1d8c23e87f6820b) (w 0x89e1768123980e 0x26844258329092d 0x382132c00706c2 0xea154c3c71792))) (q (q (w 0x117c58a85970266 0xcc1fe8a0b0d3a 0xc3c1aa8a4a8077 0x36c21486d301c2) (w 0x1a7401944178066 0x1ff443888008923 0xbc4fd86b708fa 0x16542b089430b36)) (q (w 0x118408f81570266 0xc3413385050702 0x237c01984170922 0x1c5a08fc4950076) (w 0x1ff2099c76d183a 0x200220bc76908fa 0x47a35bc76d08fa 0x1c9208fc2ed05d2)))))) (q (q (q (q (q (w 0x2b8a36fc71708fa 0x124446f84950076 0x126425e403b823e 0x67c546832b07fa) (w 0x2984248403b8076 0xd6c28b411f87fa 0x47c24b849112da 0x93228bc2e90076)) (q (w 0x7040c2827f05d2 0x31d40ec418589d2 0xba4274c5390a02 0xd6c0c288d507ba) (w 0x12ec1fa84290922 0x145c0cf8a8d0656 0xcc06d803b023e 0xee46f8009000e))) (q (q (w 0x616405847b0ed1 0x11ec4078c1d0e4d 0x237c49f802f0266 0x4ce019842d030a) (w 0x11e43fe45178076 0x101448248719016 0x286a44fc0090da6 0xbb428b48c18012)) (q (w 0x203c23c88008a2f 0x274e193843092cf 0x89a4f1c4790e09 0xcc24883d913a6) (w 0x274e28b803b11be 0xc9c1e98b430d39 0xcc01d82ed0246 0x9fa28bc51713a6)))) (q (q (q (w 0x22cc2aa84bb0382 0xcac0cf80db044e 0xec0198423080a 0x70628b8a8d0012) (w 0xf7461a86e51a0d 0x171c09184930066 0x12f42aa827f05da 0x10b421184050382)) (q (w 0x145c0cf8a8d0656 0x2446f803b01b6 0x21640b9403b8066 0xff42af8b0f0076) (w 0x70413d832c8383 0x7061fe803b0abe 0x125213dc36708b5 0xcc1fe81c11692))) (q (q (w 0x190c23d87888383 0x203c23d876c880b 0x131e2b884c68a2f 0x1556393847b0e2d) (w 0xe7a321cc1d005d 0x190c2aa46e58832 0x4ce0e081328f13 0xf1c07083f7140d)) (q (w 0x4ce17681328383 0xec34080d1083d 0x16540aa82e681a3 0x9fc4e382e90542) (w 0x6040b7813301a2 0xcc0be817f02e6 0x346019842b0076 0x4fc1968355140d))))) (q (q (q (q (w 0xec06880d507fe 0xa5c4da40d18066 0xfe4503417f8a0a 0x5fc13341818852) (w 0x614099893f005e 0x10b42aa830d0a2e 0xcc09180d50302 0xcc06884050856)) (q (w 0x11ec3b540d18076 0x1245cf4133901a 0xd8c42c846107ea 0x2c54556417f8066) (w 0x606019841b0d3a 0x250c21686430dbd 0x5fc35b84170066 0x116a068c8df01a2))) (q (q (w 0x11f4401417f86ba 0x1dac23e87fe8543 0xa86150876e86bb 0x145c0c2842d0f11) (w 0x346068893f0066 0xfe6408847b0edd 0xbb4019842b01a1 0x108c21486f881a3)) (q (w 0x107e1e984058856 0x3541ce46438066 0xcc20280d0873b 0x10141ec869c880b) (w 0x236a068c03301a2 0x2a2a202c8b5042a 0x1e2624c817519ee 0x341c04482ed1471)))) (q (q (q (w 0xd545a18789114a 0x13421584290d3a 0xcc47b8325074a 0x274201dc0d10076) (w 0x1264452478987fe 0x29d2452c3fd0832 0x165c01785610592 0x1a7446dcb150b22)) (q (w 0xcc21686df1286 0x10a406888a50076 0xff459640d18066 0x10a434e80d114c2) (w 0x28a2068c0330846 0xbb4068417f82fe 0x5ea068c0330856 0x1f9c3ff8603038e))) (q (q (w 0x11e41db8704936b 0x25e42b289b493a3 0x33ac5fc816908f2 0x32fc2c282050402) (w 0x166c2c384cb099a 0x278c38149b592ce 0xec068822693a7 0x1d0c23c874481a3)) (q (w 0x1a742158ae2844f 0x34601980d108f3 0x1b7c06883fd11b5 0x10ac4a1842d0d3a) (w 0xec17681230066 0x34613d8a288077 0x10ac34e83851559 0xec243803284f7))))))) (q (q (q (q (q (q (w 0x236e1e3869c8077 0xec3ac847d0f55 0x11e623c803288fb 0x11e413388a51629) (w 0x10ac34e84290846 0x10a42118b2d0066 0xc1a452c0330856 0x242c1c8832f0942)) (q (w 0x14141f484ef0a52 0x8c0c082670842 0x255452b84ab0622 0x1b64429895b0d82) (w 0x1adc26089fd0da2 0x166c1ae848b08f2 0x1a741b884230542 0x250c21686df051a))) (q (q (w 0x105c23e80330856 0x108c2148b2d114a 0xba0c0c0330856 0xc1e23e82a18512) (w 0x116a1aec5ad0d8d 0xe4601986170dca 0x606019827b0302 0x1e7c1c08b5b0a71)) (q (w 0x9ee47b88b31a06 0xec3ac847b0f59 0x11e61ab869c882f 0x105a23dc50f0d39) (w 0x9ec67c42a18542 0xe04556427b8932 0xc443d1839f08fb 0x27f4368885314ae)))) (q (q (q (w 0x61424586430a2e 0xec21182a104f6 0x4cc019812307f2 0xcc2158181127e) (w 0x604019812311b6 0x108c2148b2c8267 0x4ce09980330856 0x1cda0c0c387005d)) (q (w 0xb241e842a182ae 0x165c18383d18ac2 0x250c5148b150b22 0x116c30b813307fa) (w 0xc1e019813307fa 0xc1a154c3d30551 0x47c099430791be 0xe040c0411f860e))) (q (q (w 0xcc34e864311ee 0x60605a88808267 0xe042c883d10b2d 0x1a7409188f7060f) (w 0x24fc2168555051a 0x47c01984170856 0xc440ca894087a3 0x214c091839f07f3)) (q (w 0x155414689fd0da2 0xcc215893f085a 0x1a74183811f082e 0x4cc1e881850a2e) (w 0x105c2168555051a 0x48c019842b127e 0xf1c2484133823e 0xcc08f81230266))))) (q (q (q (q (w 0x1182091c141023f 0x47c55681410702 0x117a099c0330d3a 0x48e09983fd0246) (w 0xbc099c519070d 0x12e40c589b48283 0x21ec10e849906e2 0x12fc4fe88710c66)) (q (w 0x21cc31b886d0b0e 0x274c34e814112ce 0x186c2cd802f02a2 0xec09186411406) (w 0x506019811f085a 0x1bba0c2c1951199 0xc1e0178519150e 0x11144918adf09dd))) (q (q (w 0x401a43d1881a 0x3cc53d84ee8003 0x15c0008055089a 0x1e0c3fb87ff07a2) (w 0xb2429689d10fce 0x15842c885950a0a 0x161465f84cd0996 0x174c4aa89fd0b0e)) (q (w 0x18e44ad85d910da 0x21cc31986350c6e 0x14fc1838967043a 0x280c34e83710282) (w 0x186c113868b13a6 0x54401781230c82 0x47c01d859b0296 0xe1a01ac033085a)))) (q (q (q (w 0x2cb202ac03308f6 0xd402bc4231a46 0x158458440f38066 0x21cc31b886d0b0a) (w 0x274c017805512ce 0xd408f859b02a2 0x10b4345828d0d3a 0x186c01d86410066)) (q (w 0xfec514403581e6 0x5146814055861a 0x3ce0198423023e 0x48e3db81851059) (w 0x98420082eb048d 0xec2ca85570ab2 0x5060798495023e 0x304410082eb1999))) (q (q (w 0x21b40a085610b0a 0xbdc319863710f6 0x2dfc079864313f6 0x166c2168151005e) (w 0xd408f803b0066 0x18cc42e83a081e7 0x6544b4896100be 0x11f401d87b70b36)) (q (w 0x20cc387882d0916 0x47c01781511072 0x7ac0bd41418066 0x13344bc85650c06) (w 0x1e44385882f0996 0x32fc2c3874b0fda 0x18dc436858513fa 0x166c4fd82f70c6a)))))) (q (q (q (q (q (w 0x1cbc60e882a83d7 0x13144bb41eb83d6 0x9cc25580b90452 0x424580af0402) (w 0x1d4c38988311822 0x20a441b883d0e6a 0x174c3dd87a10fea 0x7ac43d890710a6)) (q (w 0x27ec17b86330c6e 0xbc3218b7f0282 0x52c0a8827b06e2 0x166c21684230d3a) (w 0xd408f803b0066 0x11e4493400181e6 0x408f80350066 0x41c880348003))) (q (q (w 0x5bc0be8bc28003 0x42148032805f 0xd608b8ad08003 0xe7a000c8df0001) (w 0x31243db403b89ee 0x29b2079c7ab0df6 0x121c000411f8a1a 0x280c3d340018066)) (q (w 0x5060008cb48067 0x7ae00080ff08a5 0x238c113c0010dd9 0x9860498610848f) (w 0x215a13dc001111d 0xc1e0008c21017a 0xe1e00081950c15 0xe46110821f0021)))) (q (q (q (w 0x203a1d0c0011249 0x1d921e8c7f70766 0x1f8220bc807191a 0x221a222c933185a) (w 0x143455b444d8002 0x16942d487e088a7 0x12464ad858c88f7 0xbda265c8bb0fc1)) (q (w 0x424044cd96fe 0x145e00089188903 0x320a2aac001151d 0x3ac589459b8002) (w 0x1cd43a987710f76 0x65437d45ad8002 0xe1c3d345d98e16 0x5d2305c9890fba))) (q (q (w 0xecc41946118216 0x43e08786108c37 0xe641cb83490c35 0x6e425d46118002) (w 0x1bec05e86f08373 0x18d6144871a8c37 0x19060ca8c090ed1 0x1eda321c001122d)) (q (w 0x2ba345c82d032a 0x97431640af817a 0x1b060008bfc8d6f 0x309a36cc0010dd1) (w 0x255a36fc0011222 0x14342cb46e58002 0x1bb65eb8cee8dd3 0x4e238dc4e10a69))))) (q (q (q (q (w 0x409e41398002 0x12160008484827b 0x22f209dc0010275 0x422a48538002) (w 0x1146000845088ab 0x115a241c0010905 0x445744578002 0xe56000839490af)) (q (w 0xe4a1cbc001072d 0x41cc43938002 0x217600088848733 0x21aa438c00111b9) (w 0x4489486b8002 0x2216000891490e7 0x2922351c0010d45 0x444d48878002))) (q (q (w 0x1676000859c911f 0x1baa373c0010dcd 0x450e46eb8002 0x220e00088829137) (w 0xaf2448c0011121 0x458142bd8002 0x22be00089de914b 0x2b5a11fc001047d)) (q (w 0x445048bb8002 0x22f60008b129143 0x23a246dc00113d9 0x45f848dd8002) (w 0x1896000862491bf 0x25ea474c0011805 0x44d7490b8002 0x244e000891a9223)))) (q (q (q (w 0xdca48ac0011945 0x452343738002 0x24660008c28922f 0x322248dc00116f9) (w 0x462949258002 0x24ce0008cf0924f 0x234249fc001185d 0x468048d18002)) (q (w 0x1ae600086b89287 0x22224abc0011a31 0x467e48898002 0x19fe000867e92b7) (w 0x32a2007c001001d 0x442249678002 0x174600085d0908b 0x31a083c001020d))) (q (q (w 0x455740c78002 0x149e000852692d3 0x2912371c0010dc5 0x4613497b8002) (w 0x26d60008a62935f 0x89a000c001006d 0x2dcc21d40378cde 0x274421a83dc93a3)) (q (w 0x144463a853893a3 0x1f2c334873e93a7 0x23da334c7c30f82 0xf2c57949df86aa) (w 0x73446e49e391ee 0xf6449448dd8692 0x2e0442a813a93db 0x311c41c49fd81d2)))))))) (q (q (q (q (q (q (q (w 0xe92503c209042a 0x55c3a84a0b80f6 0x28760a987509437 0x2872517c81d08d6) (w 0xdf42964a3981d6 0xee433c86b30906 0x291603b83969487 0x120e1d584690905)) (q (w 0x4f2523c0e90275 0x19e424248b99172 0x2643074a498bba 0x6ac1004a638812) (w 0x103c047860e94eb 0x7c0d583cc881f 0x81410180910086 0x179c48e813d0276))) (q (q (w 0xffc44043cd84ae 0x29e628d8ba68c1f 0x7d653981f51461 0x290253dc1cd1081) (w 0x29d42f84a418366 0xbdc1e682f4950f 0x170c09c43cd90d2 0x37404781389517)) (q (w 0x179c2ce408f816e 0x2abe0e6889a951f 0x1ccc14382ed0f71 0xf0c49b88389587) (w 0x24f410481490e22 0xea415182f305ee 0x10cc561844d0c66 0x168c4da493795e6)))) (q (q (q (w 0x1ccc568c2971587 0x10d621a8437107a 0x1b3432483330acd 0x82c10782910b76) (w 0x145c4da86d106f2 0x16a4226889104f6 0x101c3ce87f3104e 0x207420a85950592)) (q (w 0x2bcc41e4435886a 0x1f3a21ac30d086a 0x144c579443785d2 0x214610b88508acf) (w 0x115a4dac3b70dfd 0xf6a335c54d0cd6 0x55c37f43db87be 0x10fc26c86f887bf))) (q (q (w 0x10fe184830d07b2 0x1dc2271c4e3160d 0x122c41b4ad782b6 0x2b960ac870e95bf) (w 0x4ea573ccbd0a15 0x3002575c65d0bce 0x1d9257bc9b10b52 0x2c0e3838819181e)) (q (w 0x1bfc3ef8c0f0eb9 0x1f62581cb030b52 0x11ee23d881b0b4e 0x11ea589c51b0b21) (w 0x266429a85890dde 0x10ac23d842515e6 0x10ac23d8af30a32 0x164c16f8af6964f))))) (q (q (q (q (w 0x2a141874a6994d2 0xf4c21184290df2 0x2c9e5938939088a 0x1f72534c4e114d1) (w 0x1f7a598c8170b52 0x1e9a59dc8190b52 0x2bda5a4c7af0b52 0x2dee2cb89d714f2)) (q (w 0x2df640e85a90fc5 0x2e065e785a31361 0x340a5cfc13b11cd 0xc3428c85390112) (w 0x2c9c21584450d3a 0x2e9c20f8444974f 0x2d145bd4ba78856 0x24e4593847b1956))) (q (q (w 0xf5423d4b7b974e 0xbba593cb2707ae 0x2c9c5bd4ba784fe 0x1f542d487f8964f) (w 0x7345e94b7b964e 0x2dec254868d13ba 0xfbc22b4baf8916 0x1aa435685ab19aa)) (q (w 0x5a40e881c90a16 0x1a3433789dd17a6 0x19aa346c3490d26 0x2b9a335c3ef046a) (w 0xaca349c1d10392 0x1a9c2e285998b32 0xd24335869317a6 0x2594206854695cf)))) (q (q (q (w 0x2f4c1f586a10cda 0x4042d586931246 0x1a344248ae70206 0x2ebc17c8313062a) (w 0x2dec23d8521093e 0x1034362466d8916 0x1a844b284491652 0x16a43ed468d89de)) (q (w 0x7442cc46c5902a 0x40433545998206 0x115c34684508cd7 0x16e4366864907d6) (w 0x8c18985990cd6 0x211c42484ab0952 0x1a942e2868f0cde 0x19b427786a70d42))) (q (q (w 0x146429a84bf0b12 0x11ec2458af306e2 0xd2436289390afa 0x15ac515402396f6) (w 0x24e4478802316fa 0x2dcc5ba402388f6 0x2c9c59d8023085e 0x8e598847b1272)) (q (w 0x24e40118b731665 0x1624534402388f6 0x2d1423d89390a6a 0x11ec49c802311de) (w 0x8c5a28a728047 0x1c1a011c47b1272 0x2c9c0348cb70b52 0xba4477431396f6)))))) (q (q (q (q (q (w 0x12a615b859688a3 0xbb453885011605 0x23c459380470b2e 0x3405180a708be) (w 0x12a4477824d0492 0x14c447e8a5d0412 0x8c19e893908f6 0x7342808b3a814f)) (q (w 0x9fc05a88b90386 0x162c4738af7036e 0x165c2c882ed03e6 0x11ec29888fd0412) (w 0x2c9c011833d008e 0x29e2288939014e 0xe54598891f0cb9 0x2cec24c83490972))) (q (q (w 0x118415c88f10a02 0x7cc57b8ad5036e 0x8241d48b7b0b2e 0x14cc29888fd14ba) (w 0xcf4023893908f6 0x29c5a48b270046 0x70c1ae85488493 0x2cec67985010912)) (q (w 0xbbc08488f111ba 0x16440f9856105ce 0x92447782310b2e 0x2c9c02380a71692) (w 0x82419e83a916f6 0x14c452e8b7d11fa 0x29e011893908f6 0x29c110821f15ed)))) (q (q (q (w 0x11ec49c853111fa 0x10944a440a78046 0x8c23d89390493 0x2a5c4af88ee849b) (w 0x1b1c2f385c5173e 0xb242b0848b0a8e 0x164459d83e901c6 0xfc422d84610b2e)) (q (w 0x2df41f28385008e 0x11ec593830b1632 0x2dbc27a435d9272 0x122c1a481cd072a) (w 0x11ec4778a6b1676 0xb840b1445196f6 0x23c4219859708a2 0x2a44598849706ba))) (q (q (w 0xf9458c838516fa 0x2c9c053824d0616 0xcf41d4847b1272 0x92418940a78046) (w 0x8c23d8939014e 0x8a053c4870047 0x78c15941638846 0x2dfc019424d83d2)) (q (w 0xc4e34e80228067 0xd760a882130e25 0x27440b184a30df1 0x58e1a08023014e) (w 0xd0641885a30fb9 0xd0426c8a791701 0x8c4e880a702c6 0x29c29a859713ae))))) (q (q (q (q (w 0x29c28c8312814f 0x58e17687b6814f 0x8c053842b0889 0x29e0ac87208047) (w 0x165a189c3f5061d 0x2bac1ca434183e6 0x117c1a280e307cb 0x38c3cd444588b6)) (q (w 0x114622d845f068a 0x2b7223dc0e30275 0x14c601184a9889a 0x1d1a2c5c0650275) (w 0x8c3ec87c50dc2 0x13f41bf8a6c8b33 0x15244b286d88cd7 0x1ac62581388cdb))) (q (q (w 0x1a864aa86ea8d1b 0x14b2352cc9b0fa9 0x2a2c30f46c5843a 0x89c2e1813a8c3f) (w 0x1b9a46ec0770d8f 0x5b427a48e7931a 0x3ac45e48ef82d2 0x23f6011851691e3)) (q (w 0x14e248fc6590dd5 0x284375493987ae 0x257e1e6859c8143 0x19a24c6c4d90a75) (w 0x2754375466993c2 0x29a60fe827693a3 0x85445a80770c09 0x2be10a80ae8c0b)))) (q (q (q (w 0x16d2536c5a70c85 0x151422b45b584a6 0x158428286d68a8b 0x1a5e0d886969517) (w 0x126254bc26b18b5 0xa344474ad58dd2 0x2b9e5ad83a495bb 0x28203fc07f0749)) (q (w 0xb7c55040a18692 0x154c162845e95d7 0x3ce07987a68aa7 0x25d257bca570fb9) (w 0xacc01f80190392 0x89c2e188830276 0x1eca581c6e711da 0x26ae3dd859f1356))) (q (q (w 0x28d631986d11469 0xec61d883ad0c91 0x2c9e07a82cf122d 0x23f2594c21d0a2d) (w 0x96c4ba4b31859e 0x3740d7801703ca 0x4f406f82f7011e 0x15e2148056802f)) (q (w 0x1b9a00bc01705e5 0x274427a408f8046 0x1f4414487bc835f 0x8c254875c84b7) (w 0x203c07f87cc92eb 0x60c28d895093a3 0x2cee118889a92a3 0x1fba5a4c2150401))))))) (q (q (q (q (q (q (w 0x2dbe17d82ff09de 0x1f8a5bac0231221 0xe8c1ac830f086a 0x6d21acc3a50636) (w 0x63c0358257059a 0x80c2548517032e 0x14e425f8209095a 0x6bc27985050a6a)) (q (w 0x23fc36c868f039a 0x10d41874b7b8dd6 0x27745bd883515e2 0x1dbc01187e3011e) (w 0xc441d1834505da 0x20bc3e784970636 0xc9c323808d064a 0x2dac41e4647874a))) (q (q (w 0x12a437289910502 0x14ec1048221043e 0x1b6434784ad097e 0x1ee40ca80230fc6) (w 0xc9441783110c8e 0x20f21acc359074a 0x1b5c187864793f2 0x165c2b085050702)) (q (w 0x21b44aa82c90b2a 0x1f8c36c86eb0b36 0xd6441c86d78046 0xc9441783a30636) (w 0xf0c4484359874a 0x20ba5b5c5a513f3 0xe8c192831b0dae 0x252458d46d7874a)))) (q (q (q (w 0x1ee44928838905f 0x1d4258dc7e305da 0x1c440a582131662 0x1f8c17587cf02a2) (w 0xea4474881c96f7 0x12fc388853b140e 0x1b9444482090426 0xbb43dc82890046)) (q (w 0x224229dcb1b0fc6 0x8c17587cf126e 0x20f43f18b7b103a 0x1704527453b8a76) (w 0x165c0f784fe8b83 0x20d40e68910926f 0x8c4af4a078f9e 0x2f6c0ab881c92bf))) (q (q (w 0x165c282852d0766 0x145c35982c9127a 0x24f60118803089a 0xea436b805f12bd) (w 0xb242cb85050a5a 0x1fcc22685170d66 0x14ec3b7879d104e 0x204236bc93d0046)) (q (w 0x1dbc07180ff1776 0x85436b493d8a76 0x20e41eb83588daf 0x2a3c45f43598dae) (w 0x1dbc1ac805f12bf 0xd6601187cf0a76 0x266c24b84b111b1 0x49609283d719da))))) (q (q (q (q (w 0x30fc5c482cb18f9 0x4ec105820f003e 0x734462885d040e 0x179c48e844d0c66) (w 0x12c6011859d0b8a 0x88410f89d71321 0xd1427985051272 0x2774258805f0746)) (q (w 0x49441a81cd0dce 0xbbc13483591022 0x1e7441387f307ae 0x8c3e7853b0ede) (w 0x12c2092c6d71072 0xbbc032821f84d2 0xb3462f813a86b3 0x179c0618283050a))) (q (q (w 0x167442e84a90a2e 0x2d403144b18046 0xac416585b29637 0x327a5bdc1371896) (w 0x2dec4418887187e 0x8c2ce85c50072 0x1fcc1ac88348073 0x14ec3b7879d104e)) (q (w 0xd6609287110f9e 0x1b1c29d80650edd 0x8c29d876f127a 0x1f3c092871106b2) (w 0xd6616486e8824b 0xc3450786d508bd 0x1d44229882f08c2 0x204407180e90e22)))) (q (q (q (w 0x323409d82090426 0x1dc2ce85e7079a 0x1dbc3ce88270fe6 0x200c41c80230a76) (w 0x1dc10f82ee88a7 0x1b40398038843f 0xbdc25882cd050a 0x8c226863305ea)) (q (w 0x9cc15282f28963 0x1b1e01181a9035a 0x1e7429d821f0edd 0x114c41a87f3104e) (w 0x1f3c09288030dae 0x87e0ac8710824b 0x26ea092c1250fc5 0x31ca229c9991656))) (q (q (w 0x2f44bd46d586c2 0x17062e08c1e8daf 0x6fe63881bf11b1 0x20be14380bd10d5) (w 0x257249ec2091899 0xecc3514b2b8752 0x163c2ba86228d47 0x2dee03b83988c47)) (q (w 0x9da5bec06510e1 0x122c3364b7f850e 0x252e4a588168cdb 0x2e625c0c2c90b35) (w 0x1a842974b9986fe 0x2e7e01182268d43 0x20025d7c9fb0a2d 0x166c3b6497392e6)))))) (q (q (q (q (q (w 0x2f4603b87689787 0x27064e08bcb1035 0x1fe440c834907c9 0x3fc2f4813a9797) (w 0x2f561db83968bd3 0x3102520c3331481 0xe9214dc29b0ade 0x10825ecc3a706fe)) (q (w 0x2f6e192840101aa 0x1f8a5f8c6431071 0x8c3ef87dd0cda 0x2fe61fa845e8cdb) (w 0xeec1fe84b50929 0x15c41fd855a896b 0x282e505808497fb 0x2f22601c21519bd))) (q (q (w 0x241ce4bc9861a 0x301e2d38c1e873b 0x5fa007c5a1001d 0x2164068417f90b2) (w 0x290e2d28a4281a3 0x19fa4adc13512b5 0x127434b467f8b4a 0x17062d485c08d2f)) (q (w 0x282a057c5a7015d 0x169c31e4a0b800e 0x18f62cf86e28b4f 0x31a371c2fd14c5) (w 0x16a429340c78b4a 0x16a60b486928a4f 0x18d2349c1e314f5 0x8c17a45a38b46)))) (q (q (q (w 0x3e2be800e85eb 0x211231ac59f1285 0x16944b448458046 0x15e21580568b4b) (w 0x182a48ac0231229 0x8c120460b8046 0x16862d084728483 0x4ea001c0ff0005)) (q (w 0x217e032821310be 0x2f5a346c68d0275 0x1d624a1c2df05ba 0x82c34b4969937e) (w 0x298e1958174937f 0x298a53dc49d0955 0x345c60b8421022a 0x22b45e24a6387fa))) (q (q (w 0xaee15d845e981f 0x304e461802b1a05 0x213e4278b5f0745 0x27c655689f108c1) (w 0x14d25afc0b50279 0x143c335853919b2 0x2f43d6466b84be 0xa5c3e84c1b8e4e)) (q (w 0x2f44d74c1d8e3e 0x1fdc07f87c0983f 0x342409d4c278ec2 0x9142af48df91be) (w 0x25a43b842458802 0x96e12d87a49853 0x1edc3f082891075 0x1da45ee8770985b))))) (q (q (q (q (w 0x47e335811e97bb 0x1f743f286a30fc1 0x22ba351c7d90faa 0x1c5c3b686f5051a) (w 0x1d943b487590ee2 0x1d945e58806915f 0x1fe4302881a9797 0x1b9441d46058eca)) (q (w 0x20ea617c7b70fc2 0x7dc52e4c358b4a 0x87437a4c3d989e 0x292409d4c478eda) (w 0x308e61187649493 0x31364908ac3103d 0x314e3b680771001 0x2e72123c023048d))) (q (q (w 0x1cec34b4b9d8ae6 0x31d610987048e77 0x140e27e8d1b0a05 0x140263dc42909cd) (w 0xecc3ea4acf959e 0xecc3e64c7d8fc2 0x1c6e287871a9907 0x15cc4e58a110ab5)) (q (w 0x2f5c3cb830e9423 0x1dc2508ca110dba 0x2af2644c717052e 0x2af6121840117b6) (w 0x1f7c3da89a5106d 0xde01b8576934b 0x1cfa64bc3490729 0x2fbc3e180eb180a)))) (q (q (q (w 0x27ae28d89ea97df 0x30163a182cf0fa9 0x166a64cc1cd122d 0x55c3824c9b859e) (w 0x143453784e2993f 0x1c4c260870a89c7 0x329e66387ac9947 0x1fc40118c2b0799)) (q (w 0x32a63f08799104a 0x8c1798c071859 0x1b161db86c4996b 0x1d0265ec2150a59) (w 0xc6c5914cbf852e 0x201461a881e9983 0x177433c8480998b 0x27be00489ee998f))) (q (q (w 0x1d4c669c1490e25 0x32fe65f871499af 0xa145c48c6d0b65 0x6ac2554c6d8506) (w 0x145449b4cd98366 0x1f644fe87c48a2b 0x2e8249bc7470eca 0x18ca4fec7e51406)) (q (w 0x2db45eb44918922 0x2acc4f584bb129e 0x2fac187832109ae 0xfc433549eb8c32) (w 0x1f2c24587c88cd7 0x27de4fb87b49407 0x2cca559c1cd1161 0x8c2ce4b6d95c6))))))))) (q (q (q (q (q (q (q (q (w 0x1ac19a840e9743 0x37c06e82770036 0x175c31088d30272 0x12041bc8ba10bce) (w 0x1f4c3ed8023090a 0x1c8412380bd0ef6 0x2d0a06fc0330f4e 0x33c47943358792)) (q (w 0x18040e9440f8196 0x33961fe8aa28baf 0x181c54881b70061 0x339e2608cda836f) (w 0x2e5e5cb8a33061d 0xcf41fe804708b5 0x33be1da889099d7 0x1f62678c1530a81))) (q (q (w 0x3fc22b40a7814e 0x11ee23d846099e7 0xddc0f48651069d 0x1941e6434f893e) (w 0x1fcc3b787110ca3 0x1946109865099fb 0x340638780650ed9 0x1672684c9fb0951)) (q (w 0x9c4c14d0d8ca2 0x10cc04181609307 0x10ac06d8b85178a 0x343c1e48af29a1f) (w 0x2bcc1c08a5c9a1f 0x227a688c3a91496 0xea45258d11138a 0x224421780db0da6)))) (q (q (q (w 0x36c5c249c58046 0xf9a688c07d1497 0x344421583271a1e 0x20c68687649a27) (w 0x8c68887071a26 0x27143c588150fd6 0x27e437f49c58856 0x1f6406d86d3181e)) (q (w 0x10ac01189c50fc2 0x266421846d39a1e 0x1bfc42987e08863 0x85433f49c58fb2) (w 0x27e606d89048cff 0x12e1b2804b0a01 0x2532687c1590de5 0x1162472c8b511ca))) (q (q (w 0x305c53181150232 0x298e0348c968233 0x181e0058bd70c0d 0x2c74459853315cd) (w 0xb45c24ae7864a 0xb645988c3167a 0x76259ecbd9061d 0xf24622835713a6)) (q (w 0x15642008b4693a7 0x22023c7c56b0f1e 0x2040ba840101a6 0x5d2040cd030106) (w 0x117c06b80d3022e 0x313a041c3fd0232 0xc9459e40d38f1e 0x5b45e987948233))))) (q (q (q (q (w 0xdc3fc416d82d2 0x2e3c62f40379032 0x1b5636a8cec8f1f 0x1bac42e89d51921) (w 0x1f8c14b8a6c967b 0x1034199873a968f 0x223c444825d03ca 0x12141bc85550952)) (q (w 0x1fcc3ce82470902 0x2d1c3f182970046 0x14ec3b7473b8e66 0x2e161518124968f) (w 0x26442708b450a79 0x20f41048aff15d6 0x22441d48b850f9e 0xba43dc44e18046))) (q (q (w 0x1f3c270823f0a7b 0x1cec39987e3170a 0x1ee4174812489c3 0x20e410a823f024b) (w 0x13863f1873309c2 0x10de3f182cd086d 0x224423383af0c91 0x89c471848304f6)) (q (w 0x82c21b85168e77 0x12a221bc0230fc6 0x259a41ec20f0526 0x1c443f189678046) (w 0x2e1614381249323 0x26463f187331322 0x31c262fc5310fc5 0x20741f08c5f0412)))) (q (q (q (w 0x8c5f8899109c2 0x1f8c3998b850fc6 0xa3c16a85549323 0x1d4407385ab1712) (w 0x4ec05b80bb02ae 0x179c03b890d079a 0x14ec3b786510e22 0x16743ce87f3104e)) (q (w 0x1ccc270881d0046 0x30840924b858fc6 0x1ccc011859d10d2 0x39450d4bf18fc6) (w 0x16cc2d580b71106 0xf3421b806b00e2 0xa1c14782f10f72 0x1dbc3288711107a))) (q (q (w 0x1e743f988270a76 0x1f8c39980230b3a 0x10de5f884e1103a 0x286e42e81fb1679) (w 0x141450d80bd0249 0x12a441c82091272 0x200c1ea84370c86 0x1dbc3288711170a)) (q (w 0x264441a859d0a76 0x1e7439984e1103a 0x1f8c01188270fe6 0x1f8c109821e824b) (w 0x53c67e421f824a 0x8c413879d02b2 0x167410f81250fc6 0x54c092421f8046)))))) (q (q (q (q (q (w 0x1a3407285aa886f 0x191a254c2850b66 0x13861d488ad11d2 0x1d4416b84a90a79) (w 0x89c2e1812502a6 0x1ac321859b04ae 0x1fcc2ce83cd00e2 0x8c413879d042a)) (q (w 0x138440e44a98fc6 0x1f8c10f859b0592 0x220c32f8aae89c3 0x281c0d585b3187e) (w 0xb34270823d106a 0x166c12b84a90f9e 0x1c4035805f0c86 0x16741e680771006))) (q (q (w 0x209c3ce82150fe6 0x982254c7e30046 0x281c52881ab04de 0x1f3c4bd8827106a) (w 0xef465e42618046 0x16ac35689231082 0x115c233809518d6 0x13ac1d183450b7a)) (q (w 0xb344bd80ff04c2 0x2554113866f0f9e 0x290c37388ed0dd6 0x166c12b881d089a) (w 0x1c4035805f0c86 0x16741e680771006 0x1e7410f82150fe6 0x9863f18023104e)))) (q (q (q (w 0x18040bd81ab1865 0x220c04a845689c3 0x13845c585b70a77 0x19bc27583a3068a) (w 0x138637588ff044e 0x227c0318433020d 0x220c05a80c10f72 0x87c40e802301f2)) (q (w 0x115229ec811024a 0x3ac100852b09da 0xb640d581b308d6 0x2074270883502f6) (w 0x23fc4aa82270cde 0x190c2cd82570dd6 0x200c038806b00be 0x1fcc2ce83cd00ee))) (q (q (w 0x209c3ce821f042a 0xa8c31787e30046 0xb5c50e426184c2 0x9843f1859b024a) (w 0x12a429e8c6b1022 0x148402f80771006 0x8543f9859d079a 0x1e743f18023104e)) (q (w 0x9841d4889084c3 0x98610f881d0046 0x89c33780f90a75 0x49410f8a2e85af) (w 0xc6c213830e85b3 0xe941d18355024a 0x28e422a44a987ae 0xd14254881105b2))))) (q (q (q (q (w 0x89c33781250746 0x98441c83d70046 0x23ec21a814285b3 0x2074240846b1022) (w 0x28743f1821f0046 0xf3409d820901c6 0x1fcc3ce82d900be 0x20e43f18125104e)) (q (w 0x238c2e1859d04c2 0x162092c023044e 0x2e4c2e480b105aa 0x16dc2d5864908de) (w 0xcbc01083ab015a 0x82c03b8b7b072a 0x204457080e70122 0x38c21b875101d6))) (q (q (w 0x1dc48683cd0276 0x170c32d81251006 0x1e74113859d0bb6 0x207401188270fe6) (w 0x166043821f0fc6 0x209c3f9879d1a19 0x16438887e30046 0xdec2844059968e)) (q (w 0x2b65628596810f 0x2932058c3330d2d 0xf1c5a14125863a 0x155415388868287) (w 0x155210fc0231106 0x1d02113c0230afe 0xd14516426181ea 0x117c1f4846105b3)))) (q (q (q (w 0x8b41f6854c878f 0x1aa435585ab0bf6 0x6c4292850b1556 0xcc4020801d03ce) (w 0x24745c682071222 0x1b0c375889d0b3a 0x122c0d783770dce 0xfb629f8b2c845b)) (q (w 0x2564280804b1641 0x1a741ab85130b2e 0x10645b144358e4a 0x22842b085570b22) (w 0x125421180e10d3a 0x1cd4392841f0e62 0x295a20fc72d0856 0x167c375889d0d76))) (q (q (w 0x1cd4211872501c2 0x1174398847d0856 0x1cb420f80590916 0x1c9434e842b0852) (w 0xbb4042441f8e5e 0x22cc6838b5b0112 0x14fc24c88c119f2 0xd5468183250856)) (q (w 0x108c070841f11ee 0x1c5a042c69d0e4a 0x8240a28721079a 0x1cac39187191a0e) (w 0xd542ce8d0300be 0x108c070841f11ee 0x220221bc69d0e4a 0x1c5c2c8854f16be))))))) (q (q (q (q (q (q (w 0x179c21b8b590102 0xe04192842b0b3a 0x107c47b8d0300be 0x1a74392842301c2) (w 0x10d4011808500b2 0x216211872501c2 0x141422686b31449 0x2ba220fc7350b3e)) (q (w 0x107c10a859d10d2 0x1c8421587350b3e 0x143c63d441f8e5a 0x10ac20f873107ba) (w 0x2c8220fc4230d3a 0x13f4496851506be 0x2cb428985970926 0x1a74215841f0846))) (q (q (w 0xcc561441f8852 0x1cd439082e90853 0x305c4f844358856 0x1b1437844378856) (w 0x141428c81570e62 0xb2416785970e2a 0x1a7422686b31932 0x10d438f80850e5e)) (q (w 0x1c8421b80e3083e 0xbb4671441f8046 0x1c8439a8ac30066 0x10ac011859d0bce) (w 0x107c39384350e3e 0xafc2cb4085810a 0x10d62258394883f 0x10de16482f11a49)))) (q (q (q (w 0x11f601180330aa9 0x248a254c9bd00b1 0x162270c46708d2 0x3bc02c4509989e) (w 0xeee1dd805881df 0x8c459d8a8911cd 0x1d8452487f88a17 0x1dc447487648a77)) (q (w 0x167605e80848a7b 0x1622cfc9c9061d 0x15402c455f8abe 0x17264b28c6280ab) (w 0x2a3a2edc8e100b1 0x14cc19f46438046 0x1d4a299c4b7074a 0x27bc02c464782ae))) (q (q (w 0x1a36011885c8cbf 0x1a5e3ae8c4712e9 0x1f343f084cb0a2d 0x8c46e45178046) (w 0x1a8601186a08d5b 0x1f8235dcbcd1065 0x24b402c46e795ee 0x8c4e78adc8de3)) (q (w 0xff61fe80588e23 0x1622b7c56f00b1 0x156402c45738ae6 0x155e2ab80588ab3) (w 0x1622adc55b00b1 0x14fc2bd44938926 0x1c6646480588af7 0x16224cc53f0931))))) (q (q (q (q (w 0x153c02c45518aa2 0xbde01182f68a9f 0x1212125c53f0495 0x8c24044858046) (w 0x15ae2b580588903 0x16122b8c57100b1 0x8c2c345858046 0x160601185808b0f)) (q (w 0x1622c1c0230b05 0xfec02c43f787ee 0x100e201805887f7 0x14b2200c40100b1) (w 0x8c294452d8046 0x14ae011852a8a53 0x1622b6c56d00b1 0x8c17942438486))) (q (q (w 0x14be011852e85e7 0x1ac2399c02310d5 0x14fc24b46b18a7e 0x1d460118978892f) (w 0x1af213dc02304f5 0x8c03346bd8046 0x1dbe011888680cf 0x22323ceca5d00b1)) (q (w 0x29bc02c47b98046 0x199e01186668f9f 0x99a3f1cbc900b1 0x2aec02c42678a7e) (w 0x200e43b80588fe7 0x223a226c0230899 0x8c36c48118046 0x1bae01186ea8db3)))) (q (q (q (w 0x16240ec0231135 0x8c44147978f2e 0x20d655c8058904f 0x2ab241ccb1700b1) (w 0x14fc571485d8a7e 0x21de5bb805890d7 0x162441c023171d 0x8c4c0488795f2)) (q (w 0x116622c8058911b 0x22421e0c3c100b1 0x157402c488f8046 0x22460118b4a8abb) (w 0x229215ec0230579 0x8c481489b8046 0x23264958058914b 0xe82055c0ab00b1))) (q (q (w 0x27cc02c43a18046 0x238655f805891bb 0x16228fc53f0a3d 0xd0c02c48fb97e6) (w 0x189601186248687 0x162481cc1700b1 0x8c4ff491195b6 0x242e011890a9257)) (q (w 0x162496cbc700b1 0x319402c497594a6 0x5de011817692f3 0x18a20a0c0230281) (w 0x8c26846298046 0x2586011896089a3 0x2432489c0231225 0x8c1b9490d8046)))))) (q (q (q (q (q (w 0x245e011891686e7 0x337248cc0231231 0x90402c49818046 0x249e01189268483) (w 0x271a499c0231265 0x8c35c49918a7e 0x26f650f80588d73 0x1624e3c53f1a39)) (q (w 0x139402c49ef9a46 0x2226011888889cb 0x21124f8cd1700b1 0x8c08348458a7e) (w 0x226644c8058820f 0x1624f9cb0f00b1 0x8c4bd44c7898e 0x230629f88c092f7))) (q (q (w 0x16244fc53f113d 0x14fc4c741c18382 0x99629f8264931f 0x162000c0230001) (w 0x8c18341a38346 0xe1e0118386860f 0x162266c0230999 0x168c02c48a7914e)) (q (w 0x120e01184828b47 0x1621e6c0230799 0x8c37049ff9632 0x281e0118b3a8dc3) (w 0x1b5a50dc0231605 0x8c41746d78046 0x28760118cb2905f 0x6ba00bc023002d)))) (q (q (q (w 0x154c02c41af8046 0x28601180a08aa7 0x2b52239c02308e5 0xa6c02c4a1f8a7e) (w 0x28be29f8b528537 0x162336c53f0cd9 0x8c47344b5896a 0x28e65fe805891cf)) (q (w 0x16242fc02310bd 0x8c5244a4d97b6 0x294e61e80589493 0x162376c6ed00b1) (w 0x2e7402c44e389c6 0x29be0118bae94bb 0x2ca2544c023164d 0x8c2aa4a8f8046))) (q (q (w 0x1b1601186c48aab 0x2f72556c023155d 0x8c56e4aaf8046 0x257e011895e9573) (w 0x16249bc023126d 0x91402c4abb957a 0x28465088058848b 0x269255ec023198d)) (q (w 0x27ac02c49a58046 0x34e069805893d7 0x20f255fcc6f00b1 0x8c686483d8046) (w 0x28ce5198058958b 0x16256ac0231931 0x20402c4adb972e 0xde01180368103))))) (q (q (q (q (w 0x1cea56ec0231a11 0x8c328473b8046 0x2b8e67580588ca3 0x1e3a574c0231979) (w 0xaa402c478f8046 0x2bde0118cee8553 0x2db2041c08300b1 0x339402c453f8a7e)) (q (w 0xb5e01182d680b3 0x8b204fc023013d 0x8c48f422d8046 0x142e011850a923f) (w 0x812011c0230a75 0x77c17a453b9086 0x9b42d982cd055a 0x171443482850506))) (q (q (w 0x132e26587cc855b 0x1552421c21d0a61 0x349c40f4af9859e 0x24be497808e9607) (w 0x1212587c2870aa9 0x155258bc63b11c6 0x14645dc4b198592 0x30da590c5970b2a)) (q (w 0x1ffc593c6eb0916 0x2fd42784b298ffa 0x2cb637589d50142 0x2cee3e080a10f85) (w 0x1da43b589470b19 0x31dc12e88e6967b 0x2d1e5d085c50456 0x14aa5a5c4c11719)))) (q (q (q (w 0x25ba520c52d1482 0x336c3d2496f80be 0x4c25a9c7cb0f92 0x8c43364131877a) (w 0x336c3d34b598f4e 0x2d7e364840a96b7 0x2d6e3ee8b5b0fbd 0x1f145b1c5a50f81)) (q (w 0x16943d54b6d8f9a 0x2e161188aac96ef 0x1edc20c839f16ed 0x14641c28381162a) (w 0x2bcc21587af0b2e 0x14642cd87b6873f 0x1df43db4b778592 0x223c2cd88fd0752))) (q (q (w 0xb245bb85910b12 0x10ac3d787a7073e 0x11cc3d6439f95e6 0x10ac3d7839f0efb) (w 0x2e8c1d24b778e7a 0xf0c3d586fb064a 0x1e9a5c7c3a90b4a 0x21ac43c871d146a)) (q (w 0x223c1d48b8f0f6e 0x11ac3d68789089a 0x2ddc3dd873d04f6 0x2e3e21487a68f13) (w 0x1eec3c487af085a 0x21e4214478996ee 0x10da214c7a70f76 0x22842cd86b30ac2)))))))) (q (q (q (q (q (q (q (w 0x1edc21bca7f089a 0x1ecc3d3842910d6 0x10a65bb87bb0f12 0x4c43c4c86b0f6d) (w 0x9ec447829108da 0x1ec43dd85551236 0x1e9416787a90ee6 0x2dcc3db4a7f8e7a)) (q (w 0x223c14781310752 0x1dcc3d885551236 0x1e9423682cf0f52 0x29fc219871d0e7a) (w 0x11f2098c27b0852 0x4c43d7842b085a 0x10a43d2873d059e 0x2bcc43c847c8263))) (q (q (w 0x10a43d2873d059e 0x33d2098c7a70262 0x53c01944298612 0x29fe071882688db) (w 0x5542158b8f0f75 0x14c25c7c13116ef 0x15fc32482cd14fa 0x89e2b18565044e)) (q (w 0xea42d285390f6d 0x29f65c787af111e 0xc3c2118b3307c5 0xcf41fe837f1452) (w 0x8942ad43e3914e 0x2e760198966972f 0xaba5d7c2810a61 0x11343194bb9999a)))) (q (q (q (w 0x2f2644e86ea978f 0x26644a48047114d 0x7cc55b8a7907ba 0x2ade28d87cf0b2e) (w 0x2e342aa826b0a91 0x1f243de87cb1406 0x2f3636c89650d1e 0x249c2a580e308c5)) (q (w 0x29e41bf8bcd0462 0x12fc36c89650ac2 0x125c4d684df153a 0x165c1648ca103de) (w 0x289c55b8aeb0a36 0x146c2cb81f30a6e 0x1ef412d855488c7 0x29e658c8aa089bf))) (q (q (w 0xabc53c82891999 0xb7c1648ba10b8a 0x2adc11884631542 0x2a7614482f294f3) (w 0x8c453c890b0fbd 0x137c55b8aa10592 0x2a8416f82c904d2 0x2adc231853f08c6)) (q (w 0x60e0c1803088c7 0x20c219bc3371561 0x244a26fc7d11566 0x2a5c2054a7980ca) (w 0x17b42dd86c90d36 0x1552364c283050a 0x1f1c3bb86c911f2 0x1a3c28d81dd0a42))))) (q (q (q (q (w 0x322a54bc6d912ca 0x65453d8195041e 0x1a3c0ee85210a62 0x9ac53d4ab18db2) (w 0x5ac1148ab10d92 0xb7c2c985610a92 0x146c0ee8521152e 0x29ee36c89650d1e)) (q (w 0x146c53d8afd1405 0x29ee24b86550afa 0x146c53d8afd0f79 0xb242aa87bc94f7) (w 0x146c5508afd04b6 0x29ec57e87c8952f 0x29ee28d8269152e 0x1d2c3ee82cf124d))) (q (q (w 0x20fc3644a979a42 0x5a40e18809135a 0x267c157828901ea 0x77429082cf0dc2) (w 0x17144348231092e 0x1b644b2868f1742 0x118c5ef8a7b152e 0x164c2b08b58907f)) (q (w 0x249c0e182c9135a 0x20fc3eb80f5140e 0x125c231851b04d2 0x122c3a640f594f6) (w 0x15544d682890d92 0x1d2455082c903de 0x2a5c07a87390e82 0x29ec36c868f12ca)))) (q (q (q (w 0x2f7c0ee8521092e 0x82454840f588c6 0x20fe2aa88fd192a 0x15222ccc9210b31) (w 0x259424489279366 0x9843eb4a7b8db2 0x15842c1828904c3 0x29ec4d68ccd144e)) (q (w 0x267c1578537097e 0xb2465081f303de 0x146c15182311542 0x2e842e280f517be) (w 0x7be23186d910da 0x60e0c18ca1143d 0x18dc43689b30b05 0x1f4412d87bd05e6))) (q (q (w 0xbca157c537097e 0xaba437c58310de 0x2bf416481f303de 0x9a407a81831542) (w 0xa2443740f58a36 0x60c581883e8307 0x118c13483a10a82 0xea429b84bf17be)) (q (w 0x7be28d89510a72 0x7bc40f81830fb1 0x294c28d8537097e 0x7be28d834101ea) (w 0x7be0f785611625 0x165c0f983dd0a71 0x3d40f7851b0f9e 0x1ab207ac51b11f2)))))) (q (q (q (q (q (w 0x257c3ac40eb81d6 0x22aa0f7c7a50f5a 0x12ec3ee41f38672 0x12fc29d8bd5094a) (w 0x2e7c350891d0cb6 0xedc2908c2b1742 0x255429542af8dfe 0xd0660382150c72)) (q (w 0x68e22c81a31205 0x117a045ccaf0115 0xff434e8b15083e 0x154c055441f8776) (w 0x1eda055c1a30776 0x1af41d483b309ce 0xd6c27b87af15e6 0xcac3d5849513de))) (q (q (w 0x108448283110646 0x229c1a280ab07fa 0x35c41387588157 0x117c07180ab016a) (w 0x2edc3cd40ab87fa 0x105418783550f56 0x10842ad83110672 0x45404e80a30eb2)) (q (w 0x38c02880ab0eea 0xff4453845f068a 0x35e2b08b968157 0x14343e78337061d) (w 0x1e72191c49307e2 0xea444743378a1a 0xfc660987aa8673 0x29cc4354415861a)))) (q (q (q (w 0x10541d987b70a32 0x1ebc44783a90932 0x2dcc4354415971e 0x1edc44783a908b3) (w 0x118e5c787af0b4a 0x118c33984071591 0x49c3d487b10932 0x1edc13d83790262)) (q (w 0x2e3c3d7888f0b4a 0x22cc0dd802c88c7 0x89c35b4553963a 0x20440d881e50666) (w 0xcc2668c311112 0x1eec3d388790e3a 0x223c57984690c66 0x1ec43d6827b089a))) (q (q (w 0x4c409387a90ee6 0x19ca113cb8f0f5e 0xcc3a888890666 0x4c409387a90f62) (w 0x223c1bc86d910da 0x1eec5c787af04f6 0x2bcc113844310f2 0x6cc12b862c844f)) (q (w 0x22d4603867f03d2 0x1a0c43483b3149e 0x1ade4a6867d12aa 0xc344fb846307e1) (w 0x28ec2448443044e 0x103420485470912 0x49c3d487b10ce6 0x110c113813106e2))))) (q (q (q (q (w 0x25945c787af04f6 0x11643db43f18db2 0x223c1d483f1077a 0xfc61138b8f0f5e) (w 0x2e3c21481530261 0xf0c3c44459844e 0x1ebc44784590df6 0x2d72231c227171e)) (q (w 0xefc2338965088e 0x223c13d86d9035e 0x1ed43d487b113ee 0x121432b88da877f) (w 0x304c3d583b500d2 0xefe24c8bfb077e 0x214c1d4871b0f6d 0xbd431d88e3090a))) (q (q (w 0x2e5416487a70426 0x144c58289d70b2e 0x15f41b8830d077e 0x2e541108a7c877f) (w 0x2f7c28c859705c6 0x2e3c3d783b30f6e 0x6ba32bc2270262 0x1ed45fd841513ee)) (q (w 0x1056113834506ae 0x144c3da8bfb164d 0x23dc1c487b30a0a 0xea432b87ab082a) (w 0x118c1df86fb00b6 0x89c09883f10f5a 0x1ebc4478b8f0f5e 0x1adc3d3405b971e)))) (q (q (q (w 0xefe15187730f62 0x277444d844709dd 0xe7c3d6827b011e 0x27dc3da85050ac2) (w 0x2a4c1df87ab11ee 0xc241868bed0f6e 0xe040938b8f0f5e 0xb842cb8513070a)) (q (w 0xe16113813100b6 0x223c1e184590df5 0xb845f687b7070a 0x2e3c3d7813100b6) (w 0x16e113830d0612 0x1b62098c31117a9 0xb34631422792ca 0xe7e14b8966870b))) (q (q (w 0x1ebc383828712cd 0x22da1dfc7d90e52 0x9dc3dd43f18292 0x105643685bf0b06) (w 0x15620f1c1e303a5 0x36c44f4447844a 0xf0c10e852c88b3 0x195e10b8a7888c7)) (q (w 0x1ef2339c0b50d19 0x29b235bc7cd14da 0x27ec17a46bd8502 0x37e06f875c8e37) (w 0x1db43ae8c2914d9 0x1e260e683868ea3 0x1d7241fc1490a81 0x109c45441418282))))))) (q (q (q (q (q (w 0x2bc4335441d883a 0x16ac1688c548cd7 0x8c407880ed1216 0x3c60c68193170a) (w 0x1ea2429c26f0a61 0x247c5bd486f85d2 0x1fd42198722913f 0x22ae3e986e5105e)) (q (w 0xbec46dc1cd035d 0x21e248fc7bf05fe 0x254647b85390702 0x27741c98b0d16dd) (w 0xbe45cf808f0cb6 0x1fd24d9c4eb05f6 0xea428286e514e6 0x196c4ee839316de))) (q (q (w 0xbec17c8b9f011e 0x26cc10487d309d6 0x19445543938fce 0x14dc1eb82090e02) (w 0x2bca455c75f0a6a 0x135445549b39682 0x23c4ee8b6f0a0a 0x2222513c4eb0726)) (q (w 0x1fd414488ab097e 0x2dbc28287d3144e 0x13ac1c9808f13ba 0x2a721c9c91f05d6) (w 0xbfc4e148ab86b2 0x2bc456d49c385fa 0xbec6794a278926 0x89c4e14a4f85fa)))) (q (q (q (w 0xbec17c889e9387 0xc9419a8b32913f 0x1f9a19ac3930fde 0xcd619a8a79913e) (w 0x29ee19a82eb0ebd 0x29ec24980f51649 0x1fbc28683930fde 0x2d0442e43938726)) (q (w 0xe4a53dc50d1666 0xbac3df43939386 0xcd619a875f0726 0x12ba1c9c3fd1145) (w 0xcd43f681951792 0x23ea19ac2ff05f2 0x176c26e84190372 0xb7c16e82b70dda))) (q (q (w 0xcd449287f08373 0x31439144dd8fea 0x1fc422686330866 0x1f4c26e87d3066a) (w 0x13760ce84a8866b 0x1b52376cbc914ad 0x1fcc60949c38926 0x24bc5274a7d8926)) (q (w 0x89e113854c9523 0xc3a0a1c1430d39 0x18c40cf8ad30ae2 0x27cc4de8a6101a2) (w 0x34619a87a90926 0xba4187835b1095 0x27cc318819f15a6 0x26f619a87a90926))))) (q (q (q (q (w 0xfec4de836718e5 0x247a068c49301a2 0x1fbc19a87a905d2 0x1bb2068c0d107f7) (w 0x1bb63f682ff05f2 0x166c3f7c2c90a11 0x1bb43fa87d3123f 0x27bc1fd40d181a2)) (q (w 0x21be19a886e8ddb 0x2162068c0d10fe1 0x1dc3cd485987fa 0x1d7c17d82f901c6) (w 0x27c442c87e71206 0x3441ad8b3285f7 0x22c380479b914e 0x19c012837f0706))) (q (q (w 0x1f9c1b583bb0782 0x36c4fc84950842 0xcd43d48059151a 0x1d7c17d86ed0fd6) (w 0x117c07188a701a2 0x2e6a012c79b07fa 0xdac2108b1506fe 0x2aec06a89f3073a)) (q (w 0x229c3cd80250c62 0xff406883350f52 0xcd43d482ed05f6 0xcd417687a8804b) (w 0x22e176875e80cf 0x943f487bf149e 0x19bc17483350f52 0x9619a87a9173e)))) (q (q (q (w 0x1d7a068c56b1455 0xcd43d482ed1522 0xbf417f822681b7 0x1af413f4227804a) (w 0x1c041eb8a170fe2 0x17c032823d1342 0x1f4c033875f004a 0x89423d83350f52)) (q (w 0x1d7c5b382270b86 0xd843f587d300ce 0x27d211ec0db0fd2 0x8f405a841b14fe) (w 0x36c3f480670ebe 0x1efc06d87e90daa 0x21bc033875f14f2 0x108c454406787f6))) (q (q (w 0x9544df40db864a 0x226c2988a6d1112 0x1fd43918297044e 0x1dfc17f842b085a) (w 0x943e9830105fa 0x2dba012c4a300ce 0xf4c29a850511b2 0x10ac3fa422780ce)) (w 0x12fc11387f114ae 0x1b644ee868f108e 0x19c17f82f9011e 0x12c0250fda))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150620989089882620001),(1,492781045625923436017268661065435742199822),(2,14794586003383372562438),(5,98967590600871),(7,1035928528602734689),(8,981883686357368922),(9,657604719695413264),(11,3568508561317665513108070039277691316413317130),(17,67707446668590328943165454),(18,1695811),(21,127008760782983),(22,1040455772629549224),(23,74962256293718157952106630),(24,9187564043226314096808),(25,136351656902713),(26,129207314407563),(27,70730425516595134570651674),(28,1115127105272572548936901141727481802067623942),(29,8744815161659289624774),(35,8265082710607321956496),(37,1062978718636040331),(39,109412029908202684592807978),(42,1053962723623813234),(43,15772426459),(44,120406120915058),(45,12214755382),(46,923340190273118349),(49,127007485771918),(63,936862535235395729),(64,8523418195731351330930),(65,8523418199577964306546),(66,15100739608),(67,269902968788146322503121567778),(69,12281471006),(71,416),(77,111838108835827811588194388),(79,2398346977998698528794),(80,486447589735653418),(83,79721035989016),(85,120408737988662),(86,113263322300587),(87,4169256924873257902105),(88,277330306866190676790396420130),(98,1441214007528054809),(99,72544035503384064085074017),(104,16712081522),(105,1121520564512931954),(107,115456573587507),(109,127008694198414),(111,9150404802563738968128),(112,123709286916303),(117,50033080918045),(119,1121525514999611506),(120,2332742053813929896458838541090845),(121,111230030769542853118722102),(122,16174653495),(130,75264487762128769931346074),(131,9150666050926625734753),(132,120410080534685),(135,1022419930287661190),(140,1040448076048302222),(143,8892389113699881304244),(144,981886983952629915),(145,767595368392434643754484768818),(146,1085494517682487497),(150,1012654900665982928595003260938),(151,120410080764061),(152,12323321319691535917070),(153,8892267504958559494200),(156,157232243359766),(157,157232243359758),(158,157232243326990),(159,14698496147),(160,1116992773749702686),(161,129207717454022),(173,1121528809910419486),(175,1085482420772519966),(177,131952066560054),(178,80273610948643),(182,1630431714076123171),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,111234457600773039487164461),(189,14905419600110310195234),(190,92918531571846),(191,128657559011467),(192,127007687565335),(193,4464634540573453680695),(194,11437526317884045189170),(196,194621209362531),(204,10847144912192706764806),(205,1044962120432017577),(208,1040455772025569414),(209,1017933924792713330),(210,233649442471950),(215,58830449360938),(218,29922832695026112912244742),(219,9187564045975429071030),(220,1121523313493368946),(223,132506923434153),(224,1013424829016227954),(229,123155973406774),(233,10994736881380184383498),(234,1040418382992457758),(236,102266125508746),(237,128654404575370),(241,10994750418568285085706),(245,12765561280206010277919),(247,8043618185734217187342),(249,15503794342),(250,1121528813870252205),(271,2398342472750273388566),(278,19109863487005265641663498873737625634),(283,11289668611578937106450),(284,11289920813158069854226),(285,282270278373146871828672757766),(287,436884901674221593),(288,55314960695216860262039583),(289,100617327632498),(290,124257364500594),(291,353),(292,136905372606609),(293,819754100241612915),(294,1414190210337841178),(301,1116994974383554617),(303,129207784546474),(304,981870484969185307),(306,71032472508611135775236211),(307,136355281272947),(317,794716),(318,1085494517883805879),(325,1396182408629731369),(333,9187564043223428407410),(334,1121521114201645228),(336,1013396787307986972),(340,1053966021890269298),(342,71952335094392443547660377490425331735),(343,59847953038537089769537550),(349,120410617651387),(350,517972787932479526),(363,50032745373715),(364,7505387883296789250697935456788507),(377,175926223011896),(378,175926223011888),(379,175926222979120),(387,2398346975798534291481),(389,1008923428546789520),(393,120410684883144),(395,1468216364308684806),(396,1468229558448218118),(399,1085481323139809415),(401,1085496718316494962),(406,1035943376841785478),(410,548919),(411,136905372819570),(412,1712225),(415,1117024664621293736),(416,508966138500620348),(417,8338874179505261527154),(423,2211005499581924213504224828604426),(424,12175328513094859710474),(425,12175328519691929477130),(428,16175161405),(430,9150598457895323967537),(439,1053968764360220736),(441,53332421484570),(450,33798563564536544944477934455751495146680673959970),(451,56628540162062),(456,8892312527214696603738),(457,129207314800754),(458,1504246261309063182),(459,1504246261309030414),(460,1504245711217672206),(461,127558852665510),(463,66524815761425),(464,6510313552),(472,123314603015258981840576578),(477,124259512238194),(479,1008906382290845792),(483,7505387888133931411227947395670043),(486,1072086299601892661888010149902),(488,8855419053355559501905),(493,1121528814205804689),(494,132506252378321),(495,123705594740752),(497,120410550681714),(498,2951834876848101343246),(499,8855446075509857976462),(502,1117021914432864371),(504,72543592673445950708785245),(505,1522279351851835410),(507,14295916658),(508,13208765039629923311671),(510,14698569842),(512,14161174642),(513,120410684416114),(514,508942495779176462),(517,112443752355270242096021554),(519,84122774093888),(522,1042420473194243616039309197334),(523,86446461225662594499076155),(526,113809722368142),(527,1017937225542230130),(532,136354475909272),(536,614091105900292572029103235270),(538,100948737442090797922213902),(539,66528037625921),(540,16711778457),(541,16711950540),(542,134156593750204),(543,9150670557277851328681),(546,8080619704192298377230),(547,134155586125875),(550,413),(552,8080619703641938583566),(553,1085496717511106767),(554,1558296054712582170),(555,1558295504352788506),(556,981898530502271091),(558,9150670554527864299720),(561,13577312604388260847633),(562,120410617364555),(566,1117016414861123641),(567,123314123386407213708361757),(569,6510305309),(570,1585333595798102089),(571,436884902009831455),(572,129207717454027),(574,1116992773347090492),(576,23623114844),(577,1585320401255915597),(578,23623114832),(582,194620672491619),(583,1035951071812124711),(584,1445714861195280443),(585,129208120270962),(586,15705358563),(587,15436898419),(588,15705333875),(595,203417369329699),(596,1058472919313989746),(600,2028436574841048498591740620718111),(602,8634062612682207576178),(611,14295646322),(613,1080966175620202557),(614,11807033199947460124720),(615,13282160193960348811304),(616,436899193714614294),(617,13282196226605859799080),(622,8671010155020405497970),(623,747790745615525802462866235440),(624,117269494288334069109948482),(625,8892389113149185663090),(626,9187559539074112217202),(627,9150670557827942711496),(628,72846488553444473883279498),(641,1058470170803470504),(644,16711647346),(645,8080196385067437056042),(650,15772434605),(651,1080966175620202544),(655,74962256307208068395270259),(659,544997683828891704),(660,1657386792527921232),(661,1657386792527921200),(662,1657386792527724592),(663,1657386792259289136),(664,4362534960),(665,614088083290492036487918715022),(669,1360166259886702606),(670,1117015863494049822),(671,136355617005683),(672,981870487184056384),(674,104576326593708772664172570),(679,134705409843314),(680,134705409581170),(681,127008761307318),(682,4362567736),(683,134155586912370),(684,134155586650226),(685,134154512908402),(686,986400482003206258),(687,124258908258418),(691,16712048875),(692,1675405039931916340),(693,16712114290),(694,136905641074802),(695,136905640812658),(696,16443416690),(697,16443154546),(699,12765628834750780792858),(701,1117027411990839411),(704,206716307144808),(705,1693419988130267192),(706,206716307144760),(707,206716307046456),(709,157232243359761),(710,1630362445917470779),(716,96723216163139477241561184),(717,7583834172),(718,1013393482733314071),(719,116562327077014),(720,66526963785757),(721,1042382087290659613793833115686),(722,7584096335),(723,4169432579004432842800),(724,2271899778879121177442568313651206),(725,14351864145614343323654),(726,708176662587380121594640662619),(727,14499438098204019736582),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442301262406305528384630046738),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,12765561280205473407007),(735,3449143),(736,4169450602749730758716),(737,3514655),(738,3547451),(739,136351858401432),(740,573055446647536724749984978595671617896482),(741,3186959),(743,14462490561363849658374),(744,104580717454789893650120730),(745,3449113),(746,3514649),(747,14905446625006609326090),(748,1035927979517337616),(749,136903291977842),(750,3383583),(754,120410818969754),(755,3547423),(756,282282671486287045049480110094),(757,14647165183078376472610),(758,14794739135668052885538),(759,3187043),(760,50180425894264476946820392258879422498),(761,120410416038027),(762,11031603344631304355874),(765,14647165200672710262850),(766,3318091),(769,14942313105852063088706),(770,594278926303651131075743645738),(771,9187564043223227007144),(773,8486430115495793917994),(775,1040451924338589843),(776,827016490425324027076103684110),(779,123709756661963),(780,1712316),(781,6715299469140554866704),(782,113812742258830),(783,170976138706966),(784,3547447),(785,1121523864255914168),(786,32989308665882),(787,132502963167313),(788,15790705694060463734799),(789,13872496542762679066649),(790,247606446115881701997610811420),(794,66528037625912),(798,544997684231667760),(799,80273610948709),(800,8486213926214093299735),(801,287),(802,1035908187906162790),(803,1117016412377776156),(804,15052993570294320398402),(807,3187019),(808,130869909619371661888577553),(809,1080944184179867760),(810,132506923581613),(811,508963386432938001),(812,3481935),(813,3514703),(815,1035941174060408946),(819,436899747497394202),(820,4746638510286148794877766455779342),(821,1085496717980836020),(822,8634112118189757825074),(823,3514715),(825,10133692430),(827,702641815480746012),(829,3088737),(831,508963939007725633),(832,1116972981198831736),(834,1053922586415644778),(837,1080990366620844071),(838,2080555022),(839,3449191),(840,1040445877024710791),(841,1639370192847331371),(843,1080950781651648542),(846,1843404),(847,2973999),(848,62129386946608),(849,74962256289213462839033912),(850,1117005969499996217),(854,5301854234),(856,1062974317032202355),(858,1008906378532102201),(859,131953878057016),(860,62129386938385),(861,9150666053128802877545),(864,66526963794000),(865,3416435),(866,13577312604387052888081),(867,792375319292005981896594251817),(868,33801217360022313011377338762068873468206637219874),(871,8523413691580089196682),(873,136903090692231),(874,1058470171944542394),(875,409860005374976025),(876,420),(878,98968060395688),(879,2914837795464362057750),(880,1441187618846343197),(881,2028471242300489109506482273075206),(882,66524816007216),(883,108207716328559133046915136),(884,16175161532),(885,424),(887,16376537293),(888,1062978720179241074),(892,9150670554528199868616),(904,103362213634073),(908,842271545871089778),(909,1441283831818100796),(921,2398328957551734079502),(925,15052993577442152669250),(936,1117024661198323742),(939,1441218405574565905),(951,30790016974870),(954,819735405792378934),(956,837749804301860922),(958,981884780834897949),(960,120410281820299),(962,927821796849270862),(964,481941788937347086),(966,1630427866859126826),(967,3568255355679117545971117879083974054243409926),(969,127008760971399),(971,124259109585010),(974,16712040562),(975,8634116677870720508108),(977,8634058125577939419334),(988,436893146400636950),(999,15839436914),(1009,131957100552306),(1015,16711041085),(1017,15168348274),(1025,1058473471284658290),(1032,8121122872),(1038,32438948806682),(1043,2080587798),(1047,2398324453952106733582),(1050,1062978720179503218),(1052,16711901298),(1054,4362412057),(1055,8043496568199219748928),(1056,1639370194860736556),(1057,62126769504273),(1058,8634112117636982112294),(1060,196819561537571),(1061,1058470170803519626),(1062,113813010628689),(1063,1067469673812541582),(1064,1360149212691685393),(1065,292764215570391063),(1066,2629919),(1067,1855549573440340033),(1069,9150621011627119288416),(1070,16644931699),(1071,292766963208503313),(1072,1288079525166702614),(1073,708176663915671796788658708502),(1074,770202407363797126),(1075,1058459725644046478),(1076,3547457),(1077,136355616759923),(1078,3449209),(1080,216193674915266574),(1081,2066283061724846407694),(1082,8264979067335235330075),(1083,74962256311735308865028210),(1084,1671321),(1085,3383599),(1086,1585320400517603359),(1087,1338782651207984607975840436797446),(1088,127007687565462),(1089,1441187618846318617),(1090,436899745752383536),(1091,120407060537458),(1092,8121024568),(1093,3088695),(1094,292766964349485070),(1095,794704),(1096,930967483754975378608289808450),(1097,113260302041103),(1098,1116979029519302672),(1099,8855148803293056737310),(1100,124257096065138),(1101,63779392733266),(1102,3481959),(1103,5302149151),(1104,66528239034471),(1105,129207314825423),(1106,13577312602188029493265),(1107,14698496114),(1109,11807001703885046292535),(1110,116562259992721),(1111,5030631862445970836599073125040158),(1112,1360143716006101034),(1113,127008761307302),(1114,175929444278328),(1115,8855419025868775497821),(1116,216195873938522126),(1117,3579082717203458818077),(1118,1288059732078313497),(1119,1288079525166702606),(1120,119856365101171),(1121,1040455772629549190),(1122,1360145915297792014),(1123,91282533294887394091450382),(1124,136904365719666),(1125,981898531575742554),(1126,11437526296992653131814),(1127,8892366588004559020166),(1128,216195873938554894),(1129,10551974489564368805902),(1130,8892398125847945208020),(1131,2629947),(1132,132506923630800),(1133,58830449360955),(1134,136905036890226),(1135,10552519497145680912398),(1136,124256962101362),(1137,3514721),(1138,508960089508945976),(1139,63779392602162),(1140,8120967248),(1141,10670833718),(1142,3416379),(1143,199018785882147),(1144,10551947467966604615705),(1145,80273610948672),(1146,1008886590141939808),(1147,127007553347786),(1148,1933373),(1149,136904768422002),(1150,4362567728),(1151,3481903),(1152,1933525),(1153,14698102898),(1154,115462613680263),(1155,3383607),(1156,255045873673483131460744527882),(1157,58827899101234),(1158,5301854230),(1159,1292563332980850710),(1160,124257364779122),(1161,56628540211214),(1162,113260301385750),(1163,32989308600346),(1164,292764764185214993),(1165,436884901942657053),(1166,3547439),(1167,136896848994369),(1168,1117015865104793657),(1169,14315123807345938333762),(1170,66528037314615),(1171,1666461612217483314),(1172,1121528813870252237),(1173,409871001766641678),(1174,8707921675709417136242),(1175,347),(1176,114363102470286),(1177,36574212409954727766007874),(1178,134156526633164),(1179,67706708798869163211096078),(1180,1085497266461343889),(1181,8486340029205837258813),(1182,1085496718316085297),(1183,86446830160559466014179434),(1184,13208413754460270542886),(1185,124807254859944),(1186,132506923581626),(1187,8633787858466026315806),(1188,132505379938449),(1189,8634112177563386011744),(1190,193521630584911),(1191,132505111175335),(1192,8892371089405028728985),(1193,16174882992),(1194,3481969),(1195,12322861933837510909966),(1196,15772237997),(1197,10552519508142810456086),(1198,1040445877024571527),(1199,50031738740750),(1200,175926222979089),(1201,7600896314770914394139),(1202,3449203),(1203,4362534929),(1204,819742001720664094),(1205,113813010628743),(1206,129207314784410),(1207,113812741693455),(1208,8855274911783164182555),(1209,131955220398129),(1210,124257096343666),(1211,264949393987766173110248816646),(1212,1121525515335155826),(1213,50031738740758),(1214,1360145915297710094),(1215,1117021357562339383),(1216,931005871798895159290219675704),(1217,114363102060679),(1218,1612416766616289318),(1219,112160789479448),(1220,113260301385743),(1221,1116976274834137143),(1222,1085494517749383337),(1223,69521278336081311319507059),(1224,136355884990579),(1225,837768498281513018),(1226,102261762555947),(1227,120410617634975),(1228,132505379938511),(1229,1058466322915647686),(1230,1612345298024710199),(1231,11585073225236054728730),(1233,129207784038539),(1234,11807033228536776048688),(1235,13577348635934461796369),(1236,810742502202261534),(1237,113648177664763679797084214),(1238,132506923581610),(1239,157235464626198),(1240,98967590600768),(1241,136905372786895),(1242,648580474184785984),(1243,1998909),(1244,87421442588700),(1245,16376537323),(1248,1080987069696835665),(1249,8671010166567828144242),(1250,1585399025263312960),(1251,9150670538033914617971),(1252,14094508182),(1253,1482931),(1254,1666395091361349714),(1255,1540213),(1256,8855419042361449373723),(1257,8892389103253648261258),(1258,3481963),(1259,1933493),(1260,11437499272096421175334),(1261,1998957),(1262,3416427),(1263,1040451924406165709),(1264,8265123232005697019962),(1265,1121523314701451409),(1266,1540205),(1267,819734300642762767),(1268,132506923630768),(1269,1085494518017917042),(1270,1121528813870391501),(1271,129207717552242),(1273,1017933924591100018),(1275,8634112154473641828406),(1276,115462613950599),(1277,131951059542065),(1278,96723215838844014482128951),(1279,1121528812595118194),(1280,6973675491067398676618),(1281,8634112156672665083962),(1282,851282596235452572),(1283,517946396431958042),(1284,7748564838554048479296),(1285,936862535235387531),(1286,132505044336841),(1287,129207314391179),(1288,918844286690459762),(1289,123708951330966),(1290,127007486197902),(1292,114363102093451),(1293,145657469730896578290034604044681771958290),(1294,11807033199946923253820),(1295,132506386399347),(1296,120410617405587),(1297,13577348635934797389872),(1298,13577348635934797389889),(1299,1085496718316396658),(1300,1053962723422486732),(1302,7505387856700126030729720984199195),(1303,119860928594035),(1304,1121528813870252208),(1305,129208120057970),(1306,15201202598604196814873),(1307,7018293135022669957784852675117087),(1308,120410818887794),(1309,129207784661197),(1310,129207784562893),(1311,1085494518957400233),(1312,61146921975065661993044060364001869858),(1313,1855545175393804336),(1314,1504246261309030431),(1315,1288061931101593614),(1316,436893146400636942),(1317,113811735560327),(1318,1040445325658185842),(1320,11585037213481465954335),(1321,16711524466),(1322,289712427268365160154757873716),(1323,13208413754460270772294),(1324,1121523315976364201),(1325,1040455772629557383),(1326,12147990642),(1327,129758143275051),(1328,129207314825421),(1329,12322906976431257542673),(1330,132505782575305),(1331,74961665912330613857763511),(1332,11437233557518913028111),(1333,1085496717980704954),(1334,7583834168),(1335,131951059542076),(1336,103915862712458),(1337,1121528814205984976),(1338,1360118426768850985),(1339,16175161525),(1341,1085496718316396659),(1342,1058472919918100594),(1343,10402127894),(1344,1035914235689615384),(1345,13758980284),(1346,1085494517749620880),(1347,50180425894265383714990096123265630242),(1348,409863304178384925),(1349,7627097208897392872371151748735037),(1350,127007687368839),(1351,62126769537041),(1353,16376094877),(1354,1666466560019808338),(1356,1121528264315732168),(1357,14698496027),(1358,1441218405574606903),(1359,14698561611),(1361,14094033031),(1362,1765467133854670854),(1363,74962256293718161576345773),(1364,901329760518984575619112189995),(1365,33853944681719847509622818),(1366,58827831918618),(1367,931005871429635980159749652510),(1369,11142315362309506523184),(1370,1012658830855501810954313785354),(1372,66528238559257),(1374,19261038684),(1375,14295728242),(1376,1085497817022742734),(1377,8120705080),(1378,3689646088053726634001),(1379,6510313537),(1380,1085494518957637836),(1381,1630361895557636173),(1382,13318999609771288756258),(1383,8707921659766699933834),(1384,8120705049),(1385,127008761258150),(1386,58827899101210),(1387,1085462078800461854),(1388,16175161545),(1389,129208120082546),(1390,131951059542072),(1391,9150638968851158327395),(1392,14698102859),(1393,8265127748253063970930),(1394,1080987615895617552),(1395,8892371099300633428145),(1396,1657386792527724609),(1397,16174768301),(1398,13651113095329265180691),(1399,136905574121529),(1400,1085496717980852429),(1401,2040012),(1402,1121523315976560841),(1403,6510206993),(1404,35738087784477),(1405,136904768413877),(1407,16711639221),(1408,129207314784443),(1411,1085496718383653076),(1412,16376488141),(1413,16712032489),(1415,35738154885145),(1416,16376103021),(1418,130306826453197),(1419,21542740048),(1421,127007485706263),(1422,127558852821199),(1423,8080619762471717273746),(1424,132504574460085),(1425,1058462474557808840),(1426,1062978719843827884),(1427,517973337956999210),(1428,70730646877534465519370282),(1429,1040445322906624081),(1430,69521277926230652866912298),(1431,1117025214511497424),(1432,35738087718941),(1433,16175161548),(1434,123616834470152191827386402),(1435,13208413748962376736809),(1436,52174511276858908223245567086349860904),(1437,65894058065284569856688170),(1438,896339319089276680710371368990),(1439,1058460275534053515),(1441,1058460275534569670),(1442,16712081645),(1443,517972786523103285),(1444,1360149214235279398),(1445,108203325485551235583762470),(1446,113808983597127),(1447,13355924648406880313355),(1448,1044962120432017543),(1449,886435798775119776134854410298),(1450,15839436988),(1451,127007485812883),(1453,108207494967663784778072128),(1455,120906233092572646318964786),(1456,1121530463137489065),(1457,927843785403801658),(1458,936862535436583047),(1460,16711647413),(1461,7584096273),(1462,1080987069697179706),(1464,1950089428668301334),(1465,136905372598477),(1466,3221569574),(1467,123707273224246),(1468,819742553892372496),(1469,1504245711217672223),(1470,216193674915266577),(1471,11437274089914821189654),(1472,12684501057),(1473,15839109291),(1474,517972784979566618),(1475,123615100291544634567647238),(1476,14315123796898967068706),(1477,122407096840658888262115334),(1478,13208386729564038815782),(1480,132504909906065),(1481,14905419607257672720418),(1484,129206643695786),(1486,1116992773347090449),(1487,428),(1488,432),(1489,7637771781922016583734),(1490,1058472916629209118),(1491,6863017555619065610390),(1492,32342344752912628957028366),(1493,1035952723563528399),(1494,136904230830104),(1495,12415672368),(1496,11142306355111057031182),(1497,12281397278),(1498,8855364996965891448886),(1499,927841589400092687),(1500,777501306705948881646967545906),(1501,129207314800794),(1502,120410215104712),(1503,123705728958492),(1504,123705728958480),(1505,1080950776350081054),(1506,114363102011527),(1507,321),(1508,359),(1509,4746638510286148668743993016926222),(1511,1116991675178483832),(1512,1035914782559559695),(1513,13355924648408021327914),(1514,12322933991431280402446),(1515,124806650757288),(1516,113813212414094),(1519,16174653597),(1520,810742502202212376),(1521,1053941280395296874),(1522,98967590625448),(1523,927840490828922958),(1524,1035941176207327271),(1525,16174915772),(1526,132505379864764),(1527,8043618172539943247899),(1531,8265123242997524987979),(1532,14698586266),(1533,1053944579600334891),(1535,67707889381477186628796509),(1536,1008905284121591904),(1537,8855491099952333332523),(1538,927827290380279867),(1539,175929444278332),(1540,8486186851288941322263),(1541,3357573160184251146254),(1542,1035926881885814886),(1543,116562125267079),(1544,1117019163639873575),(1545,1040455772965298358),(1546,1085494517682217105),(1548,411077715929231053555777610326019267510278),(1549,8043600154838469697559),(1550,9150422813657874776121),(1551,1288072927828500505),(1553,1008919576832638991),(1554,355810761391726614),(1555,8043708259925788049435),(1556,1116992773749678110),(1557,16107307057),(1558,1117024661197946937),(1559,1117024661197946928),(1560,11806461196059701379097),(1561,91284894117785883143143462),(1562,1117024657037074511),(1564,129207314800787),(1565,1058466322915647623),(1567,117570471193471488694116358),(1568,1121530463808970936),(1569,129206509478058),(1570,1085496716705767594),(1572,13577312602188029632529),(1573,117570471175457090184601610),(1574,1117015865104793665),(1576,16175161461),(1577,1080977170870697999),(1579,13872496542763753201720),(1580,1121528814205984849),(1581,891425031574052344718489354278),(1582,767614100285683726121861111835),(1584,132507057684680),(1585,503637843795665278203456558679590902759458),(1587,549957784193497929607120731413282958934050),(1588,136905305702613),(1589,14942159955973921456143),(1590,7870322672226120327016601966919714),(1592,132506923434160),(1594,981863889644298289),(1595,1414189110893436978),(1596,20106784481367164887935140564314718242),(1598,1080977166776803392),(1599,1639371844329496620),(1600,1085494517279621265),(1601,8855274878243026100282),(1602,936862535235256395),(1603,1010270902122921203043815292947),(1604,9150296712868308394014),(1606,1288079526509109279),(1607,2028404388097315963407477214691343),(1609,1360130521396756497),(1610,9150404801458388541468),(1613,62126769528861),(1614,247606446115877198397983440924),(1615,1013429773462618128),(1617,9150620967646654177296),(1618,122407096840658888262115343),(1619,8043618185727237677083),(1620,15975961310915394265102),(1621,1121528812259319953),(1622,1058470171474780360),(1624,9150404794861318774800),(1626,11807033231835310596156),(1627,113259361861647),(1628,11142761248912809738278),(1629,8855419025868774957083),(1631,702645112874147868),(1632,1058462474557808839),(1633,11142108172536653242382),(1634,1117024664017289336),(1636,3948013095078022340625),(1637,8080601732130087682126),(1638,1117021362931564587),(1639,1080962878159519856),(1640,539769061058762446553242501160),(1641,1116980129299365904),(1642,122407096840672632358789126),(1643,1116980126815584272),(1644,1612345298024603689),(1645,13208386729564038815799),(1647,1080992565912535083),(1648,927843788423381007),(1651,108203325485551235583762487),(1652,127558852329543),(1656,8043469546601455525952),(1659,124806851911818),(1660,1117024664487215311),(1661,1058470170803527819),(1663,9150593983438795243670),(1664,1080950781652107279),(1666,74961665912330613857640519),(1667,72846414748459278496555184),(1669,74961481197161656525832312),(1671,1013395688333213712),(1674,8670987639219748421766),(1679,109412029908191688335450154),(1684,11142315349115366932497),(1685,282282671486287056044932120607),(1691,986404880519848090),(1695,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd43d4889f0115 0xcfa012c0250fce 0xda44ae80e10ada 0x140c378825f0a22) (w 0xd0c13182c30dba 0x200c0dd85570abe 0x124c0158009000e 0x1fca033c4a9033e)) (q (w 0x16b460d408b8926 0x21b420a85c30b0a 0x2e9410086090c1a 0xcc17581570ac2) (w 0x82449682230ab2 0x14e40e186cf03da 0x21dc12f83d911aa 0x22c2168a33061e))) (q (q (w 0x6ec25f818b00ce 0x67c00384931006 0x67c24980ef0952 0x97c56d40678952) (w 0x19c24981a08117 0x7b6249808a80cf 0x7b402989750a05 0x12a440181bb0926)) (q (w 0x13ec5c141bb80ce 0x124c174884b03b2 0x124c04581bb00ce 0x22e2898ada80cf) (w 0x2c8a033c41900cd 0x29c42af41bb863a 0x20d402980670b2e 0x14e0f684930116)))) (q (q (q (w 0x1b4033c0fd0275 0x9405b812c8117 0x1a3407c8ab4825b 0x1cec045812d0272) (w 0x1f643bd87db0e42 0x945d085e70eba 0x1254120855e83b3 0x110c27585d107d2)) (q (w 0x6ba0f6c75d01fe 0x7b2113c4eb06de 0x89c1c5860b125e 0xbb40f6c349039a) (w 0x98447c8ad4847b 0x5240f642418886 0x1e9c1c3838b196e 0x9040e687dd047a))) (q (q (w 0x7b60e680a10a0a 0x73412085050141 0x1d9405e88268143 0x215417b423d8e52) (w 0x23e417a42418276 0xbe65e88be884c7 0x295217dc3d71789 0xbf6012846908ce)) (q (w 0x4fa17fc0d50c1d 0x83c5554301868a 0x2b6a19ac1e7042a 0x29aa19fc4931476) (w 0x21dc28685970572 0x12a412f819f01de 0x124c1958a3315b6 0x223c23583d08687))))) (q (q (q (q (w 0x1954553438384f6 0x91444c8b250612 0x20d41af879d02e2 0x124c56d825f0a26) (w 0x18cc65a41718686 0x1a94536435f889a 0x1ec41e6439d9002 0x1dc102816710a6)) (q (w 0x1bac47f8ba1121a 0x56424743c1804a 0x18f426083b301e6 0x81460886e50f66) (w 0x85437588ff12aa 0x3ce5368033073a 0x18f41d981590f5d 0xcc10a87bb0f66))) (q (q (w 0xfee0ac803287b3 0x32c41ec8925198a 0xe7453680f300d2 0x1d403785aa81e7) (w 0x10c625406f804a 0x1db203ac0250d5a 0x1f3403a83d985d6 0x2e240378207054a)) (q (w 0x9cc372809304a6 0x1a2c41d8c2d04ee 0x3cc41287990f6e 0x23fc36c85bf073a) (w 0x1f3203ac35f0dd6 0xbac26540f385d6 0x30b456e8149082b 0x10c09d446986be)))) (q (q (q (w 0x1d446258c6b040e 0x94c5c48b9308d2 0x170c09182770126 0xd7c37285bf11fe) (w 0x1a2c36c86eb173e 0x20ec3db8799104a 0x1002091c025185a 0x22b43298b430932)) (q (w 0x104443c807b00fa 0x33e43988063064a 0x1a3405a80bd1102 0x94c2d9407b8f6e) (w 0x1ac13b82731896 0x27ec107807b03fa 0xd7c37285bf0416 0x1edc3cc88250db2))) (q (q (w 0x940918c2d1076 0x4f4652813880f7 0x55c3874469804a 0x12a60a886fc88f7) (w 0x161a288c3111281 0x312c27045358982 0x9ec2e183af0116 0x15b60128b9f111e)) (q (w 0xe642d783af1549 0x1a3432d80c3072a 0x47a1ccc025173e 0x187c13a411f94ee) (w 0x183e0a4870e84eb 0x15b4346461f8e9e 0x20943cc876d18a6 0x2b1a318c38b0f6e)))))) (q (q (q (q (q (w 0xfc6407863107e2 0x1c3c4e08b1712c1 0x206c398828707e2 0xfc63f0838b0f6e) (w 0xfc40a383830e9d 0xe2c40d880f0c62 0xfc62198cf88707 0x18c608d811d0ca5)) (q (w 0x1af63f084cb0aa9 0x170c367c1fb148d 0x1db45cf8517122e 0x145e265874f0f9a) (w 0x43408a811b01c6 0xeec5d5865e822b 0x27605280a3013a 0x209c35e826d0c49))) (q (q (w 0x2ce2051c4cb0f9a 0x171417a82f3035a 0x824446465f90d2 0x45608a845e8ddb) (w 0x1db2380c40308bd 0x323c5ba472385da 0x9437588ff12fa 0x4561ff81148ebf)) (q (w 0x1c6a3bfc48b1065 0x1f840a68147082a 0x258220ac44d0c66 0x1b8430f471b850e) (w 0x18cc3f082870e36 0x1cc417687b7089a 0x11ea079c0f3082a 0x944128799158a)))) (q (q (q (w 0x1056079876d0fc2 0x9d223dc0251589 0x187e3e689d10462 0x1c6e3db859d104d) (w 0x1e6e1a48aa917a5 0x1db465d82e90a2d 0x1c6c0798415022a 0x4543b68cbb085a)) (q (w 0x20ca20ac0f3082a 0x29340b888011a56 0x1db41348115101e 0x23ea38dc4a301e6) (w 0x9fc27288c90966 0x3260648243053e 0x105440d871b020d 0x32400482e90f9a))) (q (q (w 0x100412185da8193 0xa7c2638cfe853f 0x1054121840101aa 0xccc17e40c98192) (w 0x16142c3848104aa 0x17842ee886d0cf2 0xa7e09c87b904ea 0x1c6412e82b10f99)) (q (w 0xccc2ad82fd044a 0x16142c384850ac2 0x1774476886d0cf2 0x3400485df0bc2) (w 0x206c41d8401104a 0x3608a880f082a 0x198404580610789 0x119c27085fb1896))))) (q (q (q (q (w 0xccc44442b1804a 0x20943cc84850562 0x4ec1238371101e 0x2f43988879001a) (w 0x105440d883b053e 0x1db44128115101e 0x3606487b701e6 0x91e20a827b1035)) (q (w 0x3241238c2d0019 0xb2418387e0801b 0x10cc39842478a12 0x34123c247053f) (w 0x3cc3b680c90f6e 0xac60128976801b 0x1217ec0250b61 0x942db4005804a))) (q (q (w 0x105601285b8878b 0x248a259c0250c05 0x9432444e5804a 0x16ae01285aa8b63) (w 0x2e2a2d7c0250b5d 0x945c345b7804a 0x17ee01288908b73 0x3062301c0251211)) (q (w 0x946354649804a 0x1c6e0128c4a8cc3 0x11ba3d4c025187d 0x9411d446f804a) (w 0x1efe0128cd48477 0xf323e9c0251265 0x942d443cd804a 0x1f9e0128a1a8b53)))) (q (q (q (w 0x5a01cc0250071 0x942584017804a 0xec601283b08963 0x194239dc0250e75) (w 0x943c74651804a 0x1fa6012887e8f1f 0x1382116c0250459 0x9407844e1804a)) (q (w 0x3c6143829e804b 0x21a417982e90f6e 0x22dc3f084810d06 0x110c28482c905c2) (w 0x1fb65b88ba08fd7 0x240a3f8c7b70d16 0x4ac24046318c62 0x17742e9867901ba))) (q (q (w 0x2f418388bd0bc2 0x314c22840dd850e 0x241421088010622 0x1d3c06e8731019e) (w 0x4d448180e30226 0xba43db881b0fc2 0x37631883d907fa 0x44e05a8a7f1205)) (q (w 0xff408989970ed9 0xcac4f784948257 0x4ac3188421083e 0x20ea06ec3fd01ba) (w 0x10b4398842b15a2 0xba41c1412b8fc2 0xf66400812b01ba 0x20420fc07b0ed9))))))) (q (q (q (q (q (q (w 0x48c67c888107ee 0x1fac1ec82e90fc2 0x4ac40d80dd101e 0xa1c14f8c2c8247) (w 0x48c05a87e10fe2 0x107a095c2e90f6e 0x48c3f08433019a 0x162441d43d985d2)) (q (w 0x62c2b0839b1572 0x16fc11282770ab6 0x1cc414386d90ede 0x106c05a87e107b2) (w 0x4ac17487b70246 0x204406b876e8257 0x20ec61680b50836 0x48c06e83830856))) (q (q (w 0x35e3db812b1002 0x3643b68c530d19 0x48c05a812b01ae 0x36609a8bee81af) (w 0x2ab2063c521018d 0x2dac3ec40dd846a 0x190c52341238dfe 0xbd2095c7bd0e82)) (q (w 0x247409d83839986 0x2e7c5d085c310d2 0xf6665f87528737 0x1d7437a8213118d) (w 0x45c5e1875c883f 0x217c2cd870e822f 0x245a08bc11701c6 0x48c3f0458981d2)))) (q (q (q (w 0x3842cb82c9022e 0x28644278999115a 0x1241b1845b07ea 0x87465840498be6) (w 0x2e8443488fd05e6 0x48e1198278822f 0x5d40248c391a29 0x2d421b1c13f0092)) (q (w 0x84c64945d38656 0x17ce5e48b8c8bc3 0xf24287804b13a5 0x143e1e68ba08097) (w 0x1bd2318c1571125 0x25c428b470f82ae 0xd2e1a58b4e8a2f 0x9b6312826d104d))) (q (q (w 0xb3444e89650d91 0x1bac36c85310916 0x209441986e511fa 0x2f430f47eb8f32) (w 0x1b1c01c47f5850e 0x257c319862103a2 0x1b1e2268ba1140e 0x1e64412882d0fd6)) (q (w 0x1b1c25848039066 0x209440183f11002 0xfc624c88330f32 0x203c1f882cd0aa9) (w 0x187c06187f50e62 0x1f7a1f8c7cd13a2 0x16ac2d9461f932a 0x30ec1b083628d8f))))) (q (q (q (q (w 0x1fd65eb850286c7 0x2c9a401c3b30889 0x19e44a64835845a 0x267c46b8a9c908f) (w 0x215647184809097 0x105242cc2e31641 0x1a34413807301f2 0x1dcc3d8873b025a)) (q (w 0x21be5cf85c30116 0xeac1ca83750741 0x26321bacb9f0cb6 0x94c17943ab8442) (w 0xbca11bc237051e 0x9762b4828f04ba 0xe5a2b4c0b70789 0x1ef21cbc61107a2))) (q (q (w 0x1b02308c7d701fe 0x16bc2e74435886a 0x67e0cf87928b9f 0x1ca2360c0bd1219) (w 0x19840bd4793810a 0x21fe2d7864a90ef 0xe8a20ec41d00c5 0x86c2d94891915a)) (q (w 0x92e12582c69133 0x1cc2037c06f0b65 0x10cc35a87250b4a 0x227e289879c8d6b) (w 0x2f2a454c5a50fa9 0x85428748b79846 0x22f606789048a1f 0x2222463c56d12f5)))) (q (q (q (w 0x2a72313c88f0c4e 0x1a6426748d58592 0x3e441348d78966 0x6c00e82bc920b) (w 0x10c02281ae803b 0x6b60d68a749213 0x2a1a06fc0df0fb1 0x124c08f4923859a)) (q (w 0xea41048a30925b 0x17e61e285f8925f 0x292243ac875100d 0x222c4ec493381c6) (w 0x194a445c4bf0b0e 0x149c3b6495d822a 0x25863ae87711852 0xaba4bbc3bd111d))) (q (q (w 0x32a41e686ff0262 0x8140c58b9f0cb6 0x4c65d0891d1856 0xabe0b48167040d) (w 0x1ecc3d887d30f75 0x15cc171843c932b 0x14c44bf87b4887b 0x300c1024997835e)) (q (w 0xe3422a49a1840e 0x364356438d8742 0x26f614b86e08743 0x1d3440c846b1579) (w 0x277447686690006 0x237c2f188ff0bbe 0x2f3a001c4a3125a 0xb8c17282f5127a)))))) (q (q (q (q (q (w 0x189a171c6e90592 0x1f4429885df8412 0x21d430880ff04b6 0x2f7c4eb8bd68cd3) (w 0x1f1c2b687a4927b 0x20a42b687ba937f 0x126c3cd882293a7 0x8449549f18d52)) (q (w 0x2cec1a4824f0562 0x141428d87cb1326 0xe2c29c8c71131a 0x83c1d4851b8f8e) (w 0x1f441e684350412 0x21d430880f90f8e 0xe2c356895b117e 0xabc5cf865b0b86))) (q (q (w 0x10d65d0891d00ee 0x158c16581830331 0x16c45c485f7099e 0x10542d585af0d36) (w 0x2dea0c1c20f003e 0x17f41e283530042 0x25f410382ab18ce 0x3dc107820b0306)) (q (w 0x1ab44ad838301f6 0x1f5c409847506ea 0x10d440488070f86 0x21a448e8077055e) (w 0x1b0c2e1865b11c6 0x128c0478b9f1742 0x1f121a9c38b0a42 0xb5c2d544cf937e)))) (q (q (q (w 0x1ec43da84e50692 0x17de5cf85c30116 0x17dc463871b13e1 0xe344e9846708ea) (w 0x22c0b688e30906 0x170c09d8073104e 0x2afc5f6416d973e 0x1bb22fbc2c9071b)) (q (w 0x14de2cb85370592 0x21a41648c310e4d 0xc3c3538abf084e 0x14dc28285190b1a) (w 0x1dc0cd84890642 0x440e684d9147e 0x24b452e8bdf101a 0xa242ef40118716))) (q (q (w 0x443d685378dca 0x201c3eb88130f86 0x461d08353086a 0x146a1a9c1590df9) (w 0x3e437e820907c2 0x243423d83cd041e 0x1ddc3e380770d5a 0xe8600887bd1742)) (q (w 0x55c5c889d71409 0x121c34e8a850a32 0xe8221ac42313d6 0xe865cf85c3191a) (w 0x1dc23d8c9f11bd 0x2e7c2e188090f0e 0x4600883a10fae 0x257c1d0c05f1635))))) (q (q (q (q (w 0xa54298451b92f6 0x19840bd8b930bfb 0x2b5411a822b059a 0x2e844af85c514a2) (w 0x1f0461388050ffe 0x4d43ea87fb0f06 0x224299469b8022 0x1bf41eb83251a0e)) (q (w 0x1f1c3bb87bd08f6 0x14fc24c869b147e 0x14ce29f869b0a36 0x1f5440288ab0f55) (w 0x2e84434801114f6 0x74401c469b8a66 0x276406182cd0352 0x257c42586e5140e))) (q (q (w 0x1ffc3d586a512f6 0x1e0c3e08c27100a 0x188409a87d50ff6 0x21e411e41d19742) (w 0xea41e4888f10ea 0x4d4573805b1a0e 0x21ac3d146a78932 0x74435383d3064a)) (q (w 0xf4e00885330d36 0x2642299c8e30c51 0x2f5a34dc59510b2 0x18a2353cbdf14ba) (w 0x1d0c602846b10aa 0x1f043ea83d30006 0x443fc8135184e 0x121416485328007)))) (q (q (q (w 0x1fe41d486190046 0x8c1d58be68047 0x309c0018bdf14ba 0x1c0c21a8269026a) (w 0x24b43ff87d51992 0xe00883d30f82 0x8e611c86610c29 0x15541648abf13d5)) (q (w 0xf4c00186a5090b 0x1a72001c0110faa 0x13640cd41338266 0x2f7c52e89928a67) (w 0x13441f481808c2b 0x3644f0873f0cce 0x10d43e285330c2a 0x14644eb4181864a))) (q (q (w 0x4d40c082ee89a3 0x19da0c0c00307a6 0x82447a8bff1176 0xe946838a8500fa) (w 0x1466192879f1416 0x186450881f71201 0x22ca0fbc3c91332 0x1f435383c982de)) (q (w 0x282c1d28519150a 0x289c21a81f70f3e 0xc942998a65149a 0x2a1403e88f2886b) (w 0x7dc3cf8a0b074a 0x29942998a27086a 0x6040fbc325149a 0xe1e98003026a)))))))) (q (q (q (q (q (q (q (w 0x25ec12980930471 0x4d400182ee8303 0xf5c1048d068007 0x73448e87050402) (w 0x22cc0c58ba108f6 0x1e1c53d8499101a 0x17c4be43d39012 0x10d625e83a50316)) (q (w 0x1fdc3eb83d30f85 0x4d40fb80110006 0x4400187f70f86 0x2c740c5888a8007) (w 0x4d417740119166 0x23a2001c00303ef 0x1f143e683d38766 0x14663e087d1097b))) (q (q (w 0xb5a30ac0ff0d59 0x173c32781cd06a2 0xb3448e85b3150e 0x1c414b8291052a) (w 0x25ec5d0837300d6 0x8542878a6d0b36 0x1fec3c1880506a3 0x9a425186151002)) (q (w 0x1ab43fc462981fe 0x18a607f86290c9f 0x204c40783d3100d 0x146431486778fee) (w 0x1c6c2d946298006 0x1e6441288c68d4f 0x1bb62d280030f6e 0x201439fc6a50a4d)))) (q (q (q (w 0x18a45b686ed1002 0x86c01c46ed8006 0x30c4af86e500da 0x8c44258275059a) (w 0x1e2c40a881f1036 0x1bb43fc87af1242 0x18a40018b6d01fe 0x1bb62d288068c53)) (q (w 0xc31487f7101e 0x1e8e09b850e8c53 0x1f34425c6ad121a 0x21563e387770f82) (w 0x18c460248598006 0x2e844af8869180e 0x216430a8801026a 0x216631486318006))) (q (q (w 0x165c28286c5193d 0x301c35682c901b2 0x1acc5d08869101e 0x2164445c7f7089a) (w 0x215a314c0030c52 0x307400b48578786 0x1a3402f841d0e3e 0x170c2ea87770f8e)) (q (w 0x1e8c5d08869173e 0x5e3bb87c701fa 0x5c41383a10275 0x5e3e68b9f0b86) (w 0x1f1c2eac47b0df9 0x56460e47a38eee 0x1f0a3d1c7a314da 0x5e3148003002e))))) (q (q (q (q (w 0xf0c42cc05f1491 0xf9e40f871307ce 0x18c50a836519ed 0xe861d0897a9177) (w 0x18a245dc8bb19f1 0x6ea46fc0170a36 0x334440681bb880e 0xef40e683a50746)) (q (w 0xa545438a430752 0x29b410a88e900be 0x301c16682cb0a1e 0x2e842268869123a) (w 0x5c13486290946 0x203c40988090f0e 0x101e46f88070006 0x18a628b81571a01))) (q (q (w 0x1c4a480c13512be 0x1c12323c2cf0c8e 0x5540ab8727073e 0x21a460382cf0e8a) (w 0xe7e40788131742 0xc00b840711be 0x96c29387c4802f 0xa2429344078fa2)) (q (w 0x50e19281428e4f 0x1eb2495c05f01b5 0x2636409880f124a 0x5e001801711be) (w 0x184446fc6ad0fa9 0x216642c841c9323 0x1ef44c9c51b0fad 0x5e00b89bf9322)))) (q (q (q (w 0x274e4e886ad1001 0x2b942ce49f18006 0x5ec23384b293eb 0x201430a87d08967) (w 0x285e2d287c4940b 0xd443fc4a1b8c2a 0x1fec3c187c1184e 0x128c09a8a051436)) (q (w 0x22621a8c67704d2 0x14c438d82cd0596 0x205449087af0aaa 0x25ec03685a50f16) (w 0x27c41a88a1712be 0x1cfc3fc46778006 0x27c41a88677100a 0x1bb43fb43518006))) (q (q (w 0x18c41a8c9f106a2 0xd461a880031116 0x102420a866507e5 0x70c28286f087e7) (w 0xb341658a871482 0x23fc3198c07116a 0x128c2f185dd12aa 0x2852204c21504d2)) (q (w 0x296c32983651346 0x17a2006c00d0926 0x20cc5568ad50302 0x1f343cc89d1001a) (w 0x13c2006c2690946 0x16ec291818903c2 0x16c42fd8c070bde 0x21a436889dd09ca)))))) (q (q (q (q (q (w 0xa541dc83bd08ce 0x2e84226808f0522 0x1f2c293888f04f6 0x1f1c3bb87d10f8a) (w 0xe841cd41818946 0x340b88181042a 0x361a880170006 0x1e8c00bc9010f99)) (q (w 0x14aa0c0c003001a 0xe6a1d0c49d093e 0x5c0c082151256 0x361a88003001a) (w 0xe941d181bb19a1 0x17c1d483b9077a 0x23a41488295059a 0x29b42cd82150736))) (q (q (w 0x2a1a00bc80f1026 0x29b410a8181839a 0x247460382cd0596 0x20340ddcba110d2) (w 0x9a4251801709cb 0x1f0c404878706a2 0x5e001800d101e 0x1f0c00b839f100d)) (q (w 0x1f32006c003001a 0x1f443d28017924a 0xd421cfc00d0006 0x1cf21a8c39f0a36) (w 0x26321cfcb7715f2 0x26fc001800d06a2 0x3629f85188007 0xd4600680770735)))) (q (q (q (w 0x12345c985651135 0x542dc83c50d12 0x117c50783e90ca6 0x38c07d80f712e2) (w 0x1e6409a84eb0946 0xd443568115104a 0xf4c006853f0006 0x2bb21a8c53f186a)) (q (w 0x16c441380950ac6 0x16cc2dd87a90b56 0x1c403582cd0d86 0xa4414a83b9077a) (w 0x23a4287859b011e 0x1e0c402852394da 0x14fc1a888010ff6 0x1e2c425400d801a))) (q (q (w 0x1eba1a8c81b102a 0xd443fc4563924a 0x3629f800d06a3 0x36006833f0005) (w 0x86c03680730071 0x17a6258868d0432 0xd84286845309d1 0x3400184e98092)) (q (w 0x17c1d489328bdf 0xd8445d88f71776 0x11841328d0a8bf7 0x143c48d805f0ea6) (w 0x20a40248361042a 0x2132318c7d10f42 0x17bc2fd466580be 0x23d233bc003001a))))) (q (q (q (q (w 0x11841328747021a 0x143c2cd805f059e 0x1f143c588151036 0x1241b085ef0cee) (w 0xd8a086c003001a 0x18c441d426588a6 0xea44744453903e 0x206a33bc3630c63)) (q (w 0x17bc22986770ac6 0x270c001800d021a 0x1ab2006c003001a 0x1434133410d9536) (w 0x114e001845b07ea 0x842dc864d0631 0x19e432d847516f6 0x1ab4486844d173e))) (q (q (w 0x114c1a287d50ef6 0x1f643f287bd0946 0xc660018323001a 0x1f84191c5a50fb1) (w 0xc6600687d50632 0xc643ec84e90bf5 0x2162229c00d0006 0x23dc5dd83a901c6)) (q (w 0x114c06f856386c2 0xc6400687d9026a 0x3600180570006 0x28a456483f50005) (w 0x3424c800310d6 0x117c3c0831280af 0x17e40cc41118222 0x80a0ccc1a9003e)))) (q (q (q (w 0x1dc10a884710f6 0x201440f883b199a 0xc6625e87c08627 0x2094419818312f9) (w 0xdd407d80f7042a 0x243423a839b055e 0x247425180770d5a 0x60e22686791742)) (q (w 0x1fec3c185231001 0x143a0c1c18308a7 0x205440d84bd9846 0xc4c18c81830f16) (w 0x60e02b800d026a 0x3dc462819912f9 0x1ab44c4890d01f6 0x1dec251813504d2))) (q (q (w 0x6665d0891d0faa 0x15c2dcc5a50fc1 0x60e0c187d50fb2 0x126452d82ff0d01) (w 0x17be00680030092 0x17bc58e84d90059 0x235a016c00d0932 0x16062c082950666)) (q (w 0x12445982ff02dd 0x12640c1816f94b6 0x5ba17fc003001a 0x17e600185ef8932) (w 0x22240f285650161 0x223c3728a9d1022 0x1ddc3e287a504b6 0xa2400840b18946))))))) (q (q (q (q (q (q (w 0x21a417f80b100b6 0x1264290802d1742 0x126467c8183001a 0x2ab2016c183001a) (w 0x116c07183451a3e 0x2c61f481cd08be 0x223c43c83a913bd 0x126400180110066)) (q (w 0x1f943de8183001a 0x17bc01687a70fb2 0x4600680030306 0x1dc02a8d0508a1) (w 0x13d2016c3fd04fa 0x38c4ee8ccd15c2 0x20dc24486ad011e 0x156001800d100a))) (q (q (w 0x3a45e78bdf0ea5 0x15451f86ad12ea 0xc4c40287d10022 0x33dc4404055801a) (w 0x60e02483fd02de 0x13d402f869f12f9 0x12ec1a283a50316 0xc7426b8125079e)) (q (w 0xc0c18054824b 0x9b437040558022 0x113431980e9059e 0x2b041f1853884db) (w 0x12c413ec20907fa 0xbfe40288290f42 0xa189cb910ab9 0x1eec3e8801105fe)))) (q (q (q (w 0x240a17fccc500aa 0x44c44043cf81c6 0x9b43dd411387fa 0x1ee402c8b2a89af) (w 0x117c44380e30d02 0xff444080b50092 0x15417f84d70ea6 0xc00887d1103e)) (q (w 0x166016800280ab 0xbfe00687c10022 0x4d41fe8ce10889 0xbfc3e683b30f82) (w 0xc00887c10f8a 0x44006805885ff 0x258c6028ad480b3 0x3409a80590ffe))) (q (q (w 0x332c481405985fe 0x2a340068059005a 0xb6008800307fa 0x11141d98115163d) (w 0x27a02cc13500ee 0x301440081cd042a 0x4d402c87ff12c6 0x5cc0ba83ba80b3)) (q (w 0x135e1fe888702fe 0xc1fe8a8d00b2 0xb417f8011001a 0x1e2c09a84bc80b3) (w 0x1641a842ff902a 0x9f43724059805a 0x4402a80590156 0x101c3e6427d8006))))) (q (q (q (q (w 0x14e613e8059097b 0xcac29384d70145 0x2d4481842101c6 0x2ac14483fd043e) (w 0x15400880030a72 0x28e006827d00b2 0x68c1e284890695 0x3044ee82cb02f6)) (q (w 0x155410c821b0186 0x206c25885e9011e 0x20543fc87af1242 0x28c40c87c50f16) (w 0x44006800304fa 0x12242ac405980b2 0x1640c180028147 0x2d243cc40598022))) (q (q (w 0xa24561421982ce 0x260a195c0ab04fb 0x2d5c3dc81750752 0xd2e48180b501c6) (w 0x4402a80590655 0xff422240558006 0xc008802d18fa 0x4d44c487d50fb2)) (q (w 0xc008818300aa 0x212c41d401183ee 0xb641487a1100a 0x10b456182970109) (w 0xabc3d48b8880ab 0xb202cc13b0706 0x156008805700aa 0x1543de81990fbd)))) (q (q (q (w 0x171c13f4055801a 0x280417380d5096a 0x275c2cb842d163e 0x2a340bf8b1509ae) (w 0x341fe89031452 0x4d400180550022 0x4400685f88023 0x1540c1801080ab)) (q (w 0x96c56140038006 0x4d400182ee8023 0x4600887d08007 0x1f1202ac86b0d39) (w 0x15e3e187c1146e 0x1d3201bc037100d 0x60e406881908e6 0xb5c00a85ab0d51))) (q (q (w 0xd24045800f0f36 0x1f2c3d28a030906 0x1ddc3e087d10f8a 0x170c22686790f86) (w 0x32343ff4199973e 0x9fe5cf85c3101a 0xcb400080a5131d 0x14145968b288003)) (q (w 0x28bc4e481cd09ce 0x223c1d480010012 0x13bc03985a88003 0x2b2c4af8bd305ae) (w 0x21d45fb87f9006e 0x2d4000894b100e 0x170c290827f12b6 0x277424b811f173e)))))) (q (q (q (q (q (w 0x5b2000c003011e 0x1eb43d787ab194e 0x19bc4ee81990002 0x125c08f8b9f011e) (w 0x1622000c5210006 0x125c4a24009859e 0x432039c003006f 0x1e94007800706d6)) (q (w 0x2963e087d10f8a 0x20a441b8b471711 0x1c010800f0b56 0x11841a2836b16f6) (w 0x38c07d80f70736 0x196c48686ad00ee 0x1b644b284a7173e 0x122c4e68b26821b))) (q (q (w 0x4343ff87fd039a 0x28a41f486d912ca 0x25f40cb8058821b 0x205440b8c23168e) (w 0x28a41f4810d1032 0x170c2268633026a 0x2945d0891d173e 0xc000886b00e6)) (q (w 0xa5415587e6821b 0xb242828477164e 0x8ac2b085950b22 0xfa42a68547046a) (w 0x1dcc3da89f71452 0x1ecc3d787b10f76 0x1b644b280a5021a 0xc000886b00e6)))) (q (q (q (w 0x2965e388aa8003 0x666000810d8fa2 0x26ec13fc5610a15 0x26b408f81c30332) (w 0x6660008003092e 0x5a43a28749118d 0x267c503826d180a 0x9a406c80570b32)) (q (w 0x2e7c337844d0c66 0x327202bcba10b8a 0x13c59b876f03be 0x280c26786e5153a) (w 0x1f443e5825b0f92 0x1f0c3e387770f82 0x1a3c226863304d2 0xc04789dd0db2))) (q (q (w 0x5b2027c057024e 0x15e5cf866f01fe 0x1e220b6c1d10fed 0x15c405880d00ee) (w 0x13c0b6841704d2 0x27745cf85c304d2 0x13e0018135011e 0x20c2008c2690021)) (q (w 0x155454e897f0916 0x152c2b085950592 0x18cc51483e90a9a 0x8c436c8965089a) (w 0x664027886b0022 0x629080030002 0x125c008caf11665 0x1bf2027c0010006))))) (q (q (q (q (w 0x1f1c007847b05f6 0x1b9202bc7d10eee 0x15c3d2825b0bbe 0x1f443e2800100af) (w 0x28345de416d8006 0x16a20e8c3450333 0x640d784ef05ae 0xe8a155c97b12be)) (q (w 0x277415583450672 0x122c047837300be 0x20c441b80ff12be 0xb9e29080031026) (w 0xc7c22e836d12d5 0x31d41cd431f800e 0xc7c02f807d117e 0xb9c0078b9f0b86))) (q (q (w 0x5b402780010006 0x16f41be82aa865b 0x3324383433989de 0xce41a283a307ae) (w 0x23c337805f13ba 0x201c40c8b9f12be 0xe8a19cc5211296 0x277415583450c62)) (q (w 0x7bc02f808f06e6 0x1eb465387b513ee 0x4d419c82e7065a 0x13c00085210006) (w 0x14dc17342ab82da 0x5b4155804f0002 0x21d45c2881885cf 0x5b402782ab05ce)))) (q (q (q (w 0x20dc66681ae8557 0x20c441b848b03a2 0x1c32173c86b0006 0x1e54007847b05f6) (w 0x173a196c7b51046 0x16c0078015146a 0x34dc1d2805f027a 0x3ec07b8bf91332)) (q (w 0x2e7c2e1844d01c6 0x292c007433991de 0xe0e11a85ce86fb 0x27dc277850510b9) (w 0xce409d805f06fa 0x7441968b9f0b86 0x23c4ee827d10d6 0x5b415582e70006))) (q (q (w 0x236a0e8c001009e 0xb620ccc199068a 0x38c1e342d987d2 0x252c0cc881885cf) (w 0x5b4155886b03a2 0x60018001009e 0x101c063807d06f9 0x113442b86fd16da)) (q (w 0xc3e887c50f9a 0xf4c4e8404f8002 0x114a063c135184e 0xb4063c0c70d5a) (w 0x9a403a416d8002 0x5b420b87f88333 0x5b65cf85c3026a 0x22d20e8ca4b020d))))))))) (q (q (q (q (q (q (q (q (w 0x30401f85ab055a 0x17c0e887bb140e 0x218c07f895f0032 0x20a43d088131076) (w 0x11343198ba1026a 0x3a0e8cb9f0b86 0xb3463c42ab88b2 0xd7c5368a250596)) (q (w 0x1eb465387b706e6 0x1acc3d987b10ee6 0x16ca196c003089a 0xce607f87a91012) (w 0xce41b9c1fd0275 0xb340b3801f0352 0x2a74466821f0596 0xcb411886e50512))) (q (q (w 0x113431981d10556 0x1b642df8b9f0b86 0x10dc40d401f8006 0x5b400f881f102e) (w 0x13c27580010006 0x125c36a802c803f 0x5b65b187cc809f 0x7c24b86d50002)) (q (w 0x220c2e741d18006 0x1ab402c80fb01ee 0x3c00a890d18a6 0x1134319813504d2) (w 0x2e8448e8b9f0b86 0xaae41287991002 0x148a196c00300ea 0x23a41d987fb0f06)))) (q (q (q (w 0x7c027832d078f 0x74600181d10002 0xcb629483a906c5 0x7c24b86d503a1) (w 0x41a841d18006 0x1414196435183a2 0x1acc1a8836109fa 0x205c40d844d0982)) (q (w 0xc24b804f03a2 0xc6200fc01f0002 0x13e000802d018e 0xc0008459020d) (w 0x3fc5c2404f809e 0x31e40988370f76 0x74661683f10f6d 0x294403582970705))) (q (q (w 0x7bc4bd801d14da 0x1ed43d987730f5a 0x7445d085c5026a 0x7c02784bd018e) (w 0x74439380010006 0x7c02784bd018e 0x8d4301404f8002 0x294403585070596)) (q (w 0x257c5a58a250b36 0x205440f88171036 0x13c40388190f8a 0x1b64347844d0d66) (w 0x400f8ba10b8a 0xaac28c404f8006 0x146401683c7005a 0x403a80010006))))) (q (q (q (q (w 0xd3c0d740c78006 0xa4414a806b03fe 0x143c5128b4b0b36 0x1f343e48a030d6e) (w 0x1f1c3bb87d10f96 0x1b64347844d0d66 0x33641a741d18006 0x6bc278806b0596)) (q (w 0x143c245859b14da 0x20c441b883b199a 0x1b6434788290f42 0xcd42fe8aaa83df) (w 0xfa40718b47049a 0xd141bb845b08c2 0x337c24581af09e2 0x17143cc882d1066))) (q (q (w 0x93604789dd1742 0x20ac41087910301 0x1a4c11a881c8303 0x16cc35787a90b56) (w 0x2894424849f0b76 0xa5403581810982 0xb2c166839b1486 0x9342cd821514da)) (q (w 0x41c00a81d103de 0x1a3c22686b304d2 0x27745d0891d0db2 0xe2c2218003011e) (w 0x116c1aa893483a3 0x15242a6856107d2 0x20dc3dd848b0462 0x7be36c89651062)))) (q (q (q (w 0x93641689250f65 0x6bc165806b069d 0xd7c2878a25031e 0x1ec44fb8b4b17f6) (w 0x11341c586b30f6a 0x1a3c12684c11092 0x1ec39380030db2 0x31c0e884bd03de)) (q (w 0x110c0018001003e 0x187417f40c7809e 0x4ec18880b500be 0x206c1738a57104e) (w 0x20643e2881f102e 0x277402780c71296 0x23c2e1868f12ca 0x400f8b9f0db2))) (q (q (w 0x180c3af40018006 0x3ec07b822b003f 0x20a46668ad51216 0x6ba027c8370f42) (w 0x102c15284f118fe 0xb342dd86af0d9a 0x31e36c89650596 0x38c07f845f1025)) (q (w 0xfa411a822b0fce 0x1e84414889b0a92 0x13c20e8c6d912ca 0x13c0e4c1c903ce) (w 0x20a466c80c711fa 0x20dc24585210f42 0x14fc36c868f1062 0x6a42f9404f8fa2)))))) (q (q (q (q (q (w 0x155429880c70362 0x277402781a98916 0x148429f8837011e 0xc41887a11052) (w 0x144c34e404f8fa2 0x79e2cd82c90b2e 0x64020c0410789 0xa94413813b035e)) (q (w 0x1b342058235054e 0xb2c16685bb02f6 0x1b644b28b9f0b86 0xd1454d881283df) (w 0x10343f38a2d03d6 0x102c12e82350a86 0x2cd40ac86cd0e6a 0x74410e82590e26))) (q (q (w 0x20a466c81ef11fa 0x19bc22686330f42 0x1b644b2868f173e 0x86c0f741d18916) (w 0x122c0e885550a62 0x23c4ee81e7106e 0x20c43e8804f1076 0x400188290f42)) (q (w 0x15602a8000809f 0x288c29781e9010d 0x1304148829505e2 0x7464e78980810f) (w 0x23f460e821d06a5 0x5642ea41e78aaa 0x7443bb87c7183a 0x43e681e70592)))) (q (q (q (w 0xc22686d100aa 0x7ae45a84ca83a3 0x18cc0f5815713f5 0x1cc20f5c531089a) (w 0x343a12ec297042a 0x22155c74f043a 0x265cf85c30d9e 0x97400481550555)) (q (w 0x1bca004c55511fa 0x1ce43a4815908f6 0x2140aa8297010a 0x240f582cf052e) (w 0x154027800103a2 0x38c23086108003 0x24c11587e68013 0x117a027c8270c4a))) (q (q (w 0x38c308800905b2 0xa944e7866c80ab 0xb243ef87dd164e 0xc3de82c913ca) (w 0x1ef20e8c00100e6 0x277436c896500aa 0x74456a8055811e 0x1ef4039836f0fbe)) (q (w 0x1f5a039c0010006 0xe944cd805f12be 0x1b9c188863103a3 0x1f6436c868f0fca) (w 0x2eec30841eb8faa 0xc444a0837301c6 0x288c29483a903a2 0x207212ec4c10f7a))))) (q (q (q (q (w 0x70c3eb86110a8a 0x13f427f834506c2 0xa5e5cf866f0f7a 0x7ac14b850504b9) (w 0x125c3ec85a50faa 0x1f743f287e10f7a 0x2e7c2e1844d0d66 0xc03986d90d1e)) (q (w 0x55c09541eb8002 0x1f541db838f0dfe 0x1f843de831103a2 0xea40f5800100e6) (w 0x2e7c2e183728257 0x55c4da87d483a3 0x3a4004874106c2 0x4ac4a081d10c22))) (q (q (w 0x13043de8a230a52 0x1acc3ee87e50fc2 0x1cc36c868f089a 0x2600081eb0006) (w 0x117c2c8841304cd 0x13fa095c0e30c22 0x279416489170386 0x125c00485050256)) (q (w 0x2600180010f7a 0x15840278cd90b05 0x14142cb85910592 0xdbc3ef80550b1a) (w 0x1b4434789dd0012 0x113436c808f0982 0x1f6c3bd80730fc2 0x43ee87e50f7a)))) (q (q (q (w 0xda456740018006 0x265c886e91272 0x138a039c7d313a1 0x105439d412b887e) (w 0x19a4007801503a3 0x1f443bb87c70f82 0xc3e180f901fa 0xc3e8805708fe)) (q (w 0x1f243e887c700e6 0x2b0a02bc0030002 0x1ce3e88155183a 0xb242cb8a8b0b29) (w 0x1f120f3c1e701f3 0x15e06c805700e6 0x11ec38283910011 0x10f4653800f000e))) (q (q (w 0x1e1c06c850d1156 0x2622686331012 0x1640bc82cb0cbd 0x3c00a81cd00ee) (w 0x329a00ac91d04d2 0x2e84404801504fa 0x2e7c2e1844d0c66 0x5607f8009101a)) (q (w 0xc7c23d807d0e09 0x204c4048787001e 0xce40c888cc80e7 0x79416582a70186) (w 0x1b941448a9d043e 0x113431980ff0f0e 0x309a0bcc6d90b7e 0x4d4004801500e6))))))) (q (q (q (q (q (q (w 0x204c4058179194e 0x1f4c407400981fe 0x204c40588090012 0x11ec382400981fe) (w 0x21c536401582ae 0x113435984eb0b36 0x2400a887480e7 0x15c07f87871012)) (q (w 0x26000800301b2 0x1f1200ac0011205 0x26641d2405783ce 0x24071801481b3) (w 0x165c2a78a6a8013 0x115a0bcc50d1376 0xd1416b845507e6 0x1ac37e83d70746))) (q (q (w 0x1ddc09a858b19c2 0x4ec00c805f0cde 0x6464138b9f0b86 0x1f243e387d300ad) (w 0x1f3422686d10d66 0x43e887c30322 0x169a02bc0030012 0xc3a0c8c3c3043a)) (q (w 0x1c4a0f3c8ad1262 0xb24273885f1292 0x26ec2cb8ad90ae2 0x1ab440241eb8a1a) (w 0x97618d86f8843f 0x12543f989990862 0x7ae10f81eb04cf 0xc9c41d8c0f07cd)))) (q (q (q (w 0x11fc08389f907ee 0x156c2b980b2820f 0x100406a84c70152 0x34fc09086810486) (w 0x5641ea8157178a 0x20a409a847b0e26 0xb4083881f0f42 0x191c04f40a983d6)) (q (w 0x2a441b8ccd1992 0xb4083881f042a 0x2a60f5883b1026 0x87c06c899904b9) (w 0x1cd4213895f00be 0x2a43dd88130dae 0x18438d82ac8167 0x22544138ba11086))) (q (q (w 0x1d4c39a80b31076 0x1eec4af826d0dae 0x20a43d088130152 0x15c00480010006) (w 0x2b3c00388ce80c3 0xc3c1ee837f14ce 0x165c56c857109ce 0x1e28681791376)) (q (w 0xb2c1668093003d 0x73456a8aad00d6 0x1ffc3fd87830276 0x209c35685c30ffa) (w 0x1e00380a9973e 0x99c025c04b1665 0x1cb40ac870a8167 0x2cc00340d5902e))))) (q (q (q (q (w 0x1e001800103ee 0x1ff43fd8783010d 0x314c3568c07116a 0x11343598633026a) (w 0x13ac321813b01b3 0x18400380030152 0x206a054c00900ae 0xdf2083c7b713ea)) (q (w 0x2e7c2e1813b00be 0x2400180610152 0x194c0e08b3e8243 0x32652580c91036) (w 0x205c3c5881500e5 0x70423c83a280e7 0x1ce02f80c900e6 0x602064c6291035))) (q (q (w 0x85416582cd01f2 0x1cc064859b14da 0x113436886b304d2 0x4ec05a8ba1123a) (w 0x209c09a8b9f0b86 0x1c00080030242 0x2a4004805700c2 0x2f4540874a80e7)) (q (w 0x3263d9870b04da 0x32452b849b0fa5 0x1b64347861d0622 0x113442b80b500be) (w 0x184003800100f6 0x4ec41380a900ae 0xc0398b9f0b86 0xfec3d740c98012)))) (q (q (q (w 0x1ec4928a6d13ce 0x3245cf85c30276 0x2400380a900e6 0x1be2003c06100ae) (w 0x338202bc57116ca 0x27e43bc4061826a 0x18402483fd013a 0x545cf85c30276)) (q (w 0x400380090006 0xf8c56084e6802b 0x209c05a83fd1392 0x27e40b983ba80c3) (w 0x1ce4f9804907fa 0x157c2ab805702e5 0x13a424a807280af 0x364016406180c2))) (q (q (w 0x2e7c2e1813b09d6 0x89447c8624805b 0x12541b583bb162a 0xff422d8051005a) (w 0x5d4039402d9206 0x116c028802d13f2 0x1841fe8903013a 0x240008003002a)) (q (w 0xd6c24a4015800e 0xff40d188a70b3e 0x1eec05e8735084e 0x2d542cf402d816a) (w 0x116c164835b09ee 0x2ac0d18a9d092a 0x4003802d07fa 0x209c05a844d0c66)))))) (q (q (q (q (q (w 0x1e0048003002a 0xf8a004cae3165d 0x237a00acb2f04ca 0x400386110166) (w 0x43e9402d8006 0x1f843ee87e50fb6 0x1f64001802d805a 0x219c5094051800e)) (q (w 0x264402f80650dfe 0x1f5c4bd80b512be 0x14600380510f7a 0xb600180070059) (w 0x15dc036809507e5 0x18443bd87d50ba2 0x25ec4af80190fbe 0x2e7c33787bd0fae))) (q (q (w 0x165416487e680c3 0x158412c8299016e 0x10b445086350e42 0x1ef43ef87db0ef6) (w 0x1f6403082670fc2 0x1844028897b005a 0x1f943de80010fae 0xb600180070fba)) (q (w 0xb400080030029 0x1c3ec87d50b72 0x5601680010726 0x54016800113dd) (w 0xb41e786ac802b 0x1cc0d140518002 0x401680510faa 0x1c00a8003092a)))) (q (q (q (w 0x8241ac88fc8003 0x426a800393d2 0x14341ed88d8800f 0x4d42198160802b) (w 0x253c111402d8002 0xc2028c1f51462 0x7d41d5860715f6 0xb4018c24909aa)) (q (w 0x1e00080070932 0x1440de81f31421 0x23ec0fa8a311252 0xcf4630402d89aa) (w 0x15ac016830b0b22 0x1462a88ba6805b 0xb600080070059 0x181c2b78baf0b1d))) (q (q (w 0x7d451883ab0412 0xb4000800709aa 0x1e000802d0492 0xb644788750479) (w 0x18648e82af0799 0x1a4a016c02d00b5 0xa3c52085eb0d56 0x9044aa81c50526)) (q (w 0xeb410a85e311a2 0x21d440d8793117e 0x1e2c40a87f9100e 0x1202036cc230f8a) (w 0x218405b85ab09c2 0x1ac03885dd11c6 0x1c9412086330c76 0x1fec3e08783184e))))) (q (q (q (q (w 0xecc1de8215116a 0x7142594073826a 0x199a04ec09f110a 0x16ec2d883eb08ce) (w 0xa4c147809d059a 0x1e0c613872500e6 0xef410a87fb0f82 0x274c09a83b30772)) (q (w 0x15f409a806d07a2 0x421980070946 0x27446298a4880db 0x1abc349409d826a) (w 0x1e0c392812d150e 0x184670807700d6 0x2ba424e825703d2 0x85433f88b5180e))) (q (q (w 0x256c5798371013a 0x21a448e85e712aa 0x4d443e86830cfa 0x144c52f409d8866) (w 0x22dc1f282151816 0x21d440d8c2315e6 0x2743e287f9100e 0x27e13484a3026a)) (q (w 0x27c09a84330059 0xb6000800700da 0x1f02036c21b05ed 0x227c419409f9906) (w 0x9a42518af31a56 0x12fc57740a99002 0x10cc164834100e6 0x15ac3ce85090a0a)))) (q (q (q (w 0x1ce1e8809f0152 0x323469584091031 0x20543fc88071036 0x9a425187c50f16) (w 0x2a4039809c8153 0x1ce251857d04d2 0x10cc16483070e49 0x3fc12383b30a12)) (q (w 0x2765da83d1013e 0x142416483071759 0x223a04fc8750f5e 0x1ce039809f013a) (w 0x1ca036c28500d9 0x1e0008007005a 0x16ac016c31516f5 0x120c045879b0d52))) (q (q (w 0x19e42e1865b13ba 0x2e7c1a4808f05ae 0x1f0450187cb089a 0x13a039c7770f92) (w 0x27740d48cd9018e 0x1b64047848b0d1e 0x1ff43fd87830ffe 0x3fc35680010afa)) (q (w 0x125c290811f00e6 0x13e000800701a2 0x163411583751555 0x2e842e2807718ee) (w 0x336406388fd0392 0x47c406848b0352 0x1e1c3e185210afa 0x1a3c24b87f71012)))))))) (q (q (q (q (q (w 0x23c4ee880b0db2 0x1e02780070002 0x13e07d80f70c05 0x1e000800701a1) (w 0x21da039c61510a9 0x220c05b883d059a 0x18cc2198725180e 0x1e0c226897b12be)) (q (w 0x215403987fb1002 0x203a039c0070002 0x1e1c40487f71096 0x2bca003c00700e6) (w 0x21d43274073913e 0x14cc3fa4007800e 0x29141a2831112b2 0xea41e6865d12ae))) (q (q (w 0x236457d82090dfa 0x1ddc3e389e9002a 0xd6c579409d89aa 0x338404e8000813f) (w 0x114204ec7c1026a 0x126425b83110832 0x4d467084d50153 0x27604e80010f82)) (q (w 0x15ac5298b610c0d 0x404e80b38536 0x21f204ec00710aa 0x21a413140c98d06) (w 0x236410483a90192 0x1dc054850d13d2 0x366000800709aa 0x24a41bf8a9b0045)))) (q (q (q (w 0x1c09a80d915e6 0xe22011c09d0002 0x2bcc289835b00ba 0x17657d83a91382) (w 0x38c217896d061d 0x3241fa85e70276 0x1c03b805d088a 0x1760008b0b0002)) (q (w 0x276329811102b9 0x10cc1d98115033e 0x409a84db0932 0x19fc09a809c8193) (w 0x111400383ff033e 0x10cc25f84db0192 0x17424c800700ee 0x57204ec0010046))) (q (q (w 0x2a6428e859705ca 0x12da064c3b3199e 0x10bc06484450832 0x126452c809d15f6) (w 0x4d4219807700ba 0x1760118001000e 0xa7428986230335 0x11844ac86b117ce)) (q (w 0x4fa04ecafb06ce 0x2964281409f813e 0x27c3c28367013a 0x27658585d315f6) (w 0x2da42cb851d17cd 0x29644008a991702 0x17404e842f0932 0x8e00380010046))))) (q (q (q (q (w 0x1dc58a8c590889 0x200a02ec3fd15e6 0x1740bf895d00ee 0x419f83fd151a) (w 0xd0202ec0070046 0xb242828afb097e 0x294c284879d17ce 0x2cc400856b16c2)) (q (w 0x8e000802300ba 0x153427782551555 0x11841f483450a8e 0x31c43e58a0308be) (w 0x1ddc2908bf91292 0x83c10586d912ca 0xdd407186fd0412 0x3384356847b079a))) (q (q (w 0x2e843bb87c7026a 0x11c202ec08f13ba 0x19d43c78ac7060a 0x2dec01084150b9e) (w 0x82c1578461068a 0x3a407d80f7041e 0x18cc32d891d01c6 0x1ab4486839b06ea)) (q (w 0x110c2268b9f1742 0x1c03b805d04d2 0x2ec3c7405d8046 0x83c10588250e62) (w 0x2434157839b042a 0x247421980770d5a 0x42268ba10c66 0x2a5202ec05d10aa)))) (q (q (q (w 0x1ffc377848b0162 0x125c3e0894515e6 0x277436c89650ffa 0x2760038001011e) (w 0x1e3c0bd8569104d 0x1ac14982cb059a 0x29b42cd872500e2 0x1fec00084330a1e)) (q (w 0x1f0422686330f06 0x8c02e809d1002 0x8c41c80008047 0x283c0be4023800e) (w 0x82449b893d013e 0x25144f4850d0ba6 0x4d461180a909aa 0x1c00084d50ff2))) (q (q (w 0x283c47a405d8046 0x3a422f874707fe 0xdc4420409d81c6 0x16ec5208af30d5e) (w 0x9040e2828f0526 0x15f42e9809d11a2 0x18435f84a30f16 0x2c2c2758815042a)) (q (w 0x3dc05d86c6813b 0xa3c14982cd01f6 0x181444688d11172 0x1ca404e8819039a) (w 0x4d42198c23042a 0x17440d88150f16 0x8c3e280070002 0xbb))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,132506923630657),(2,1805962143481282566),(3,8265123243002826334239),(4,5030634339837428231991516984377458),(5,98967590600871),(6,1117021915707818015),(7,1035928528602734689),(8,132506923581647),(9,657604719695413264),(10,1121528814138884241),(11,8855274891436091719735),(14,517972787932028935),(15,1193230081073228214747435902632605035847106570),(17,67707446794747744633757727),(18,284758551490926711916334432285),(21,127008760782983),(22,12322888955435275247623),(23,74962256293718157952106630),(24,1121528813870399633),(25,136351656902713),(26,129207314407563),(27,1085496718249115763),(28,136123747942639491146247041674447245361158),(29,8744815161659289624774),(32,14942200488369695350790),(35,8265082710607321956496),(36,14698537099),(37,132506923425978),(39,255045873415228714428810911771),(40,606659232653117013927694352498),(41,1058472921126355058),(42,56219293845156250314334235),(43,337600155644457797560260334780218801733746),(44,53175245827228865735690668002408251398),(45,12214755382),(46,571996005596640434749237108767),(48,15975330763532558131214),(49,127007485771918),(51,1288079523287515147),(54,1441214007528054825),(55,247611886060673007947937366031),(57,16712032370),(58,9150666050928169631809),(61,74962256185607575357104159),(63,936862535235395729),(64,8523418195731351330930),(65,8523418199577964306546),(66,15100739608),(67,61146942257474661218891827075759939618),(69,1288079526508879883),(71,416),(77,111838108835827811588194388),(80,5755866086190589935675),(81,134152364900451),(82,1085496710933258295),(83,79721035989016),(85,120408737988662),(86,113263322300587),(87,4169256924873257902105),(89,1121528813870047346),(98,1441214007528054809),(99,4036598235580089173313597255656979784693776418),(104,16712081522),(105,1121520564512931954),(106,1035883995830878224),(107,131953945624688),(109,127008694198414),(110,517972784979329043),(111,9150593966942631166016),(112,123709286916303),(117,50033080918045),(119,1121525514999611506),(120,9187559474194939322423),(121,16107430000),(122,16174653495),(130,75264487762128769931346074),(131,72542264296176517663350800),(132,120410080534685),(134,74962293205198708211662903),(135,1022419930287661190),(137,1040451924338294815),(139,9150404794864540065852),(140,1040448076048302222),(143,1085496717980942542),(145,11437499269896189689875),(146,596756922039493366207522234410),(149,9150670557277851033714),(151,120410080764061),(152,72540862289574374561538062),(153,8892344067801492234296),(156,157232243359766),(157,157232243359758),(158,157232243326990),(160,1116992773749702686),(161,129208120254671),(173,1121528809910419486),(175,1085482420772519966),(177,131952066560054),(178,80273610948643),(182,1080977172749623354),(183,1040455773435060407),(184,15772475506),(185,98416089710726),(186,124804368777350),(187,111234457600773039487164461),(189,14905419600110310195234),(192,50183103494211076549645555246727299116),(193,1053965472738017386),(194,11437526317884045189170),(196,194621209362531),(200,4169432588350281678865),(204,9150666050928168673335),(208,1040455772025569414),(209,1017933924792713330),(210,233649442471950),(212,492748808054210104164368166968831292932130),(214,166030081343529),(215,58830449360938),(218,29922832695026112912244742),(219,9187564045975429071030),(220,1121523313493368946),(221,279806791407756820195198812194),(223,132506923434153),(228,13355924648405873598509),(229,123155973406774),(232,247617327665864934215917846534),(233,10994736881380184383498),(234,1040418382992457758),(236,8264852997331994927168),(237,128654404575370),(241,10994750418568285085706),(243,954876934147416206),(246,8485984209099603574843),(247,163354645944955315847759547251088553164831),(250,1121528813870252205),(268,1360219033223643171),(275,8486020246692380016682),(278,2332747007691072466023374716715042),(283,792374110366181863118170431506),(284,282266651374322586111426314255),(285,34456525915544701768908806),(287,436884901674221593),(289,100617327632498),(290,124257364500594),(293,465521978768795551508016021619),(294,8855473083358559125569),(301,1116994974383554617),(303,129207784546474),(304,981870484969185307),(307,74962293200719308108980338),(314,2066283061724846440470),(317,794716),(318,8120705079),(319,9039890947661952901162),(325,1396182408629731369),(335,136905304703000),(336,1013396787307986972),(340,1053966021890269298),(343,20267163662),(344,32342455257716895141478406),(349,120410617651387),(350,517972787932479526),(369,792356587435848599388837314625),(371,916185044938048404438043287579),(377,175926223011896),(378,175926223011888),(380,69520835506141546326319119),(381,132505043869831),(382,1787947744971800582),(384,14698045515),(393,72845861206502385392951410),(395,1468216364308684806),(401,123152886259776),(405,986388382073372737),(410,4021732517377980375074),(411,136905372819570),(417,129208119517298),(421,4685798709417697686643500005466143),(423,2211005499581924213504224828604426),(430,9150598457895323967537),(431,1117024661197561916),(439,1053968764360220736),(442,53331616178190),(446,8486434619644103827553),(450,33798563564536544944477934455751495146680673959970),(451,56628540162062),(454,132504574460018),(457,129207314800754),(458,1504246261309063182),(459,6774919089568719059797132448415758),(460,16949624535606124955602604514762407946),(461,292766414593581070),(462,9150666037732418633793),(463,8301854524039567441974),(464,202317723639856),(469,1085494517749325969),(472,15053052125886106181711),(477,124259512238194),(479,1008906382290845792),(480,819698567253196831),(482,1823976541990764550),(484,8523413689378851078278),(486,130869909614858716412370958),(487,14697775131),(492,1116978479695863836),(495,123705594740752),(502,1117021914432864371),(508,13208765039629923311671),(510,14698569842),(512,14161174642),(513,120410684416114),(514,508942495779176462),(515,74961665795221624543780922),(517,112443752355270242096021554),(519,84122774093888),(522,1841990940500246534),(526,127007485796494),(527,91282533294887400533901326),(532,136354475909272),(538,747785607533317614725862613051),(540,16711778457),(541,16711950540),(547,134155586125875),(550,413),(554,1558296054712582170),(561,13577312604388260847633),(562,120410617364555),(564,14943150779228225789974),(566,1117016414861123641),(567,15052993577442286829597),(569,6510305309),(570,1585333595798102089),(573,450395699146907665),(574,1116992773347090492),(576,23623114844),(578,1085494511440240696),(582,194620672491619),(583,1035951071812124711),(584,1445714861195280443),(585,129208120270962),(586,15705358563),(587,15436898419),(588,15705333875),(596,1013412181410529296),(601,16617317571327355797035062049118683170),(606,74962256262170972743278650),(611,14295646322),(613,1080966175620202557),(614,11807033199947460124720),(616,16174915765),(617,13282196226605859799080),(622,8671010155020405497970),(623,747790745615525802462866235440),(626,38884340721807665523239066631598948386),(644,16711647346),(647,4169414556357505572878),(648,13208765039629923311654),(650,15772434605),(651,1080966175754780784),(653,1040445319483449375),(655,74962256307208068395270259),(660,1657386792527921232),(661,1657386792527921200),(662,1657386792527724592),(664,4362534960),(666,1693419987928932408),(669,1360166259886702606),(670,1117015863494049822),(671,136355617005683),(672,981870487184056384),(679,134705409843314),(680,134705409581170),(681,127008761307318),(682,4362567736),(684,134155586650226),(687,124258908258418),(689,71032915284523645942898719),(691,16712048875),(693,16712114290),(694,247617327665864945761863852055),(696,16443416690),(701,1117027411990839411),(704,511804786775564539325184901353314569429049),(706,206716307144760),(707,206716307046456),(709,157232243359761),(710,1630362445917470779),(717,7583834172),(718,1013393482733314071),(719,116562327077014),(720,66526963785757),(721,1042382087290659613793833115686),(722,7584096335),(725,1751918947952836614),(726,708176662587380121594640662619),(727,1769933346462318598),(728,1837523629186318408),(729,14315123789751604543522),(730,2312442301262406305528384630046738),(731,14942272545964605792262),(733,15089887040847405711394),(735,3449143),(736,4169450602749730758716),(737,3514655),(738,3547451),(740,573055446647536724749984978595671617896482),(741,3186959),(743,16321753051493542756696070),(747,14905446625006609326090),(748,1035927979517337616),(749,136903291977842),(750,3383583),(752,1360130522537607185),(754,120410818969754),(755,3547423),(758,14794739135668052885538),(760,50180425894264476946820392258879422498),(761,517972787999858726),(762,11031603344631304355874),(763,132504573853757),(769,31133529438102815655477258),(773,8486430115495793917994),(775,1080951332280336400),(776,981886977643372571),(779,123709756661963),(780,1712316),(781,6715299469140554866704),(782,113812742258830),(783,128655343222827),(784,3547447),(785,1121523864255914168),(787,1085464275340501048),(789,13872496542762679066649),(790,247606446115881701997610811420),(792,14026743905),(794,66528037625912),(798,544997684231667760),(799,80273610948709),(800,8486213926214093299735),(802,1035908187906162790),(804,50180385232885341968700090921890496518),(808,15975330763531618607121),(810,132506923581613),(811,508963386432938001),(812,3481935),(813,3514703),(816,1823976542863245327),(818,113813010128911),(821,1085496717980836020),(822,8634112118189757825074),(823,3514715),(825,10133692430),(829,3088737),(834,1053922586415644778),(837,1080990366620844071),(838,2080555022),(839,3449191),(840,1040445877024710791),(841,1639370192847331371),(843,1080950781651648542),(845,9150670538033914421363),(846,1843404),(848,62129386946608),(849,74962256289213462839033912),(850,1117005969499996217),(851,2028377149487147582856308617043978),(854,5301854234),(858,616566683378365441255284351000),(859,131953878057016),(860,62129386938385),(861,9150666053128802877545),(862,1080966175620202552),(864,43434400538649),(865,3416435),(866,13577312604387052888081),(868,33801217360022313011377338762068873468206637219874),(873,136903090692231),(874,1058470171944542394),(875,409860005374976025),(876,420),(878,98968060395688),(879,2914837795464362057750),(880,1441187618846343197),(881,2028471242300489109506482273075206),(882,66524816007216),(884,16175161532),(885,424),(896,120406859210866),(903,1013396788113293328),(904,103362213634073),(908,842271545871089778),(909,14351814606019314769930),(913,131953677172766),(921,2398328957551734079502),(936,1117024661198323742),(939,1441218405574565905),(951,30790016974870),(954,819735405792378934),(956,837749804301860922),(958,981884780834897949),(959,8855491060922825105507),(966,1630427866859126826),(971,124259109585010),(973,901329760518984575620118863948),(974,16712040562),(975,8634116677870720508108),(980,14351832620417824284678),(991,14942272559708702466054),(999,15839436914),(1001,4464625538324551729249),(1009,131957100552306),(1012,143617366974359995321851920390),(1013,4868357695575536308215592518082608),(1014,30790016876566),(1015,16711041085),(1016,8855473083357954768918),(1017,15168348274),(1038,32438948806682),(1043,2080587798),(1047,2398324453952106733582),(1050,284758551601791832739608313890),(1052,16711901298),(1054,4362412057),(1055,8043496568199219748928),(1058,8634112117636982112294),(1059,226506979418191),(1061,4169414564056167366687),(1063,1067469673812541582),(1064,1360149212691685393),(1065,292764215570391063),(1066,8855364999162767032351),(1067,15200662114420499423249),(1069,9150621011627119288416),(1074,770202407363797126),(1075,1058459725644046478),(1077,136355616759923),(1078,3449209),(1079,55009703870686927526289433),(1080,216193674915266574),(1081,2066283061724846407694),(1082,8265123232001669980187),(1084,1671321),(1085,3383599),(1086,1585320400517603359),(1087,1472695771055865862),(1088,127007687565462),(1092,8121024568),(1095,794704),(1096,954876934013198478),(1097,113260302041103),(1099,8855148803293056737310),(1102,3481959),(1105,129207314825423),(1106,13577312602188029493265),(1108,113257281757248),(1109,11807001703885046292535),(1110,116562259992721),(1111,5030631862445970836599073125040158),(1112,1360143716006101034),(1113,127008761307302),(1114,175929444278328),(1118,115462613704839),(1120,119856365101171),(1121,1040455772629549190),(1122,1360145915297792014),(1124,136904365719666),(1125,981898531575742554),(1126,11437526296992653131814),(1129,10551974489564368805902),(1130,1441255792728088631),(1132,132506923630800),(1134,136905036890226),(1136,124256962101362),(1137,3514721),(1138,508960089508945976),(1139,63779392602162),(1140,8120967248),(1141,10670833718),(1142,3416379),(1144,10551947467966604615705),(1145,80273610948672),(1147,127007553347786),(1149,136904768422002),(1150,4362567728),(1151,3481903),(1153,14698102898),(1154,50029859618835),(1155,3383607),(1156,58830448975883),(1157,58827899101234),(1158,5301854230),(1159,1292563332980850710),(1160,124257364779122),(1161,56628540211214),(1162,113260301385750),(1163,32989308600346),(1164,292764764185214993),(1165,436884901942657053),(1166,3547439),(1167,136896848994369),(1168,1117015865104793657),(1169,3367551376800496292247190837712636264982069282),(1170,66528037314615),(1171,1666461612217483314),(1174,8892389116448660373618),(1175,1121528813869211697),(1178,134156526633164),(1180,1085497266461343889),(1181,8486340029205837258813),(1183,86446830160559466014179434),(1184,13208413754460270542886),(1185,124807254859944),(1186,132506923581626),(1187,8633787858466026315806),(1188,132505379938449),(1189,8634112177563386011744),(1190,193521630584911),(1192,8892371089405028728985),(1193,16174882992),(1194,3481969),(1198,1080984316354281584),(1199,50031738740750),(1200,9150666024536668643358),(1202,3449203),(1203,4362534929),(1204,819742001720664094),(1206,129207314784410),(1207,113812741693455),(1209,131955220398129),(1211,7584096329),(1212,1121525515335155826),(1214,1360145915297710094),(1215,1117021357562339383),(1218,1612416766616289318),(1219,112160789479448),(1220,113260301385743),(1221,1116976274834137143),(1225,8523377660576328540191),(1226,74961887138098727153836086),(1227,614088988361052308436737720362),(1228,132505379938511),(1230,1612345298024710199),(1232,91282754872004455023558670),(1234,11807033228536776048688),(1235,13577348635934461796369),(1236,810742502202261534),(1237,113648177664763679797084214),(1238,132506923581610),(1239,157235464626198),(1240,98967590600768),(1241,136905372786895),(1243,1998909),(1244,87421442588700),(1245,16376537323),(1246,11806461178467112427545),(1249,8671010166567828144242),(1250,1585399025263312960),(1251,9150670538033914617971),(1253,1482931),(1256,8855419042361449373723),(1258,3481963),(1260,11437499272096421175334),(1261,1998957),(1262,3416427),(1264,8265123232005697019962),(1265,1121523314701451409),(1266,1540205),(1267,819734300642762767),(1269,1085494518017917042),(1270,1121528813870391501),(1271,129207717552242),(1273,1017933924591100018),(1275,8634112154473641828406),(1277,131951059542065),(1278,96723215838844014482128951),(1279,1121528812595118194),(1281,8634112156672665083962),(1283,517946396431958042),(1284,7748564838554048479296),(1285,936862535235387531),(1292,114363102093451),(1294,11807033199946923253820),(1295,132506386399347),(1296,120410617405587),(1297,13577348635934797389872),(1308,120410818887794),(1309,129207784661197),(1310,129207784562893),(1312,61146921975065661993044060364001869858),(1315,1288061931101593614),(1321,16711524466),(1323,13208413754460270772294),(1328,129207314825421),(1329,12322906976431257542673),(1330,132505782575305),(1332,11437233557518913028111),(1334,7583834168),(1335,131951059542076),(1337,1121528814205984976),(1339,16175161525),(1341,1085496718316396659),(1342,1058472919918100594),(1345,13758980284),(1346,1085494517749620880),(1348,409863304178384925),(1351,62126769537041),(1353,16376094877),(1358,1441218405574606903),(1359,14698561611),(1361,14094033031),(1365,33853944681719847509622818),(1366,58827831918618),(1367,931005871429635980159749652510),(1369,11142315362309506523184),(1372,66528238559257),(1377,8120705080),(1382,13318999609771288756258),(1383,8707921659766699933834),(1385,127008761258150),(1386,58827899101210),(1387,1085462078800461854),(1388,16175161545),(1390,131951059542072),(1391,9150638968851158327395),(1392,14698102859),(1395,8892371099300633428145),(1397,16174768301),(1401,2040012),(1402,1121523315976560841),(1403,6510206993),(1407,16711639221),(1408,129207314784443),(1411,1085496718383653076),(1412,16376488141),(1415,35738154885145),(1416,16376103021),(1418,130306826453197),(1421,127007485706263),(1424,132504574460085),(1426,1062978719843827884),(1427,517973337956999210),(1431,1117025214511497424),(1432,35738087718941),(1433,16175161548),(1438,896339319089276680710371368990),(1441,1058460275534569670),(1442,16712081645),(1443,517972786523103285),(1444,1360149214235279398),(1445,108203325485551235583762470),(1446,113808983597127),(1449,886435798775119776134854410298),(1453,108207494967663784778072128),(1455,120906233092572646318964786),(1460,16711647413),(1462,1080987069697179706),(1465,136905372598477),(1466,3221569574),(1467,123707273224246),(1468,819742553892372496),(1469,1504245711217672223),(1470,216193674915266577),(1471,11437274089914821189654),(1474,517972784979566618),(1476,14315123796898967068706),(1481,14905419607257672720418),(1484,129206643695786),(1486,1116992773347090449),(1487,428),(1488,432),(1489,7637771781922016583734),(1490,1058472916629209118),(1492,32342344752912628957028366),(1496,11142306355111057031182),(1497,12281397278),(1498,8855364996965891448886),(1499,927841589400092687),(1500,777501306705948881646967545906),(1501,129207314800794),(1503,123705728958492),(1504,123705728958480),(1511,1116991675178483832),(1514,12322933991431280402446),(1515,124806650757288),(1516,113813212414094),(1519,16174653597),(1520,810742502202212376),(1521,1053941280395296874),(1522,98967590625448),(1524,1035941176207327271),(1525,16174915772),(1533,1053944579600334891),(1536,1008905284121591904),(1538,927827290380279867),(1539,175929444278332),(1540,8486186851288941322263),(1542,1035926881885814886),(1543,116562125267079),(1544,1117019163639873575),(1545,1040455772965298358),(1546,1085494517682217105),(1550,9150422813657874776121),(1551,1288072927828500505),(1553,1008919576832638991),(1554,355810761391726614),(1556,1116992773749678110),(1557,16107307057),(1558,1117024661197946937),(1559,1117024661197946928),(1561,91284894117785883143143462),(1568,1121530463808970936),(1569,129206509478058),(1570,1085496716705767594),(1572,13577312602188029632529),(1574,1117015865104793665),(1576,16175161461),(1577,1080977170870697999),(1579,13872496542763753201720),(1581,891425031574052344718489354278),(1582,767614100285683726121861111835),(1585,503637843795665278203456558679590902759458),(1587,549957784193497929607120731413282958934050),(1588,136905305702613),(1590,7870322672226120327016601966919714),(1598,1080977166776803392),(1600,1085494517279621265),(1602,936862535235256395),(1603,1010270902122921203043815292947),(1604,9150296712868308394014),(1610,9150404801458388541468),(1613,62126769528861),(1617,9150620967646654177296),(1620,15975961310915394265102),(1621,1121528812259319953),(1622,1058470171474780360),(1624,9150404794861318774800),(1627,113259361861647),(1628,11142761248912809738278),(1632,1058462474557808839),(1634,1117024664017289336),(1638,1117021362931564587),(1641,1116980129299365904),(1643,1116980126815584272),(1644,1612345298024603689),(1645,13208386729564038815799),(1647,1080992565912535083),(1651,108203325485551235583762487),(1652,127558852329543),(1656,8043469546601455525952),(1660,1117024664487215311),(1661,1058470170803527819),(1667,72846414748459278496555184),(1684,11142315349115366932497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a04ec84b1035 0x251435688191296 0x1b644b284970f8a 0x1e2c003809d0ff2) (w 0x23c4ee87f9102a 0x1c41c802300ba 0x126401840238002 0x1c7a018c4d5002a)) (q (w 0x724364405d8866 0x2dca04ec48b0352 0x19e4579887d0752 0x2db404fc001089a) (w 0xfa45308af28153 0x2c624484990a9a 0xe62064ca3b15e5 0x3ec07b82af15c2))) (q (q (w 0x128c356807701c6 0xe206ccba1123a 0x166c07d8071059a 0x18cc0368b850a1e) (w 0x1e0c40087ff089a 0x2c406480d90ff6 0x1b644b2805b0462 0x1c04f80230152)) (q (w 0xa1c35a40398002 0x1b642df816713b2 0x36606480008163 0x2094419809d0fd5) (w 0x15f406c85a5105a 0x277436c89650d1e 0x2760008497011e 0xfa449a8b150b21)))) (q (q (q (w 0x122c2a4854d0ac2 0x2743fe80c90ffe 0x16c05482310162 0x1c36c8965013e) (w 0x401c84970046 0xc445708b7a8073 0x2e0ce800a813b 0x223a04fc1750791)) (q (w 0x462054c68d12de 0x1241a540b1884a 0x27a06cc3fd1102 0x110204fc0cb019e) (w 0x2204208899912a2 0x158447340cb92a6 0x62c25f8ce8819f 0x3e610288a517aa))) (q (q (w 0x4ea07fc3c50c5d 0x170c04982530472 0x2e7c5568ad5104e 0x30443f83168223) (w 0x8a415841158186 0x1a3413c80710466 0x8ea08cc6d90b7e 0x1c413c827704a2)) (q (w 0x175a090c03d032a 0x244c02181df078a 0x3040618137070e 0x4b651e88788087) (w 0x188409c81210279 0xa342c341218bce 0x1e42d785cc827b 0xfa4451413f8032))))) (q (q (q (q (w 0x26720b0c4890a9a 0x15845884179845a 0x112422588e709e6 0xad20bec08f13ba) (w 0x17141158b47089e 0x1efc06e417f9742 0xd340bf817b0c06 0x27dc59384f50a0e)) (q (w 0x23c4ee87730f62 0x3763d98197031e 0x65e3b085a50ed9 0x25f20bcc1790b19) (w 0xb4416980ed00de 0x8c44858b85004a 0x1252037cba1123a 0x6ba041c1a30106))) (q (q (w 0x68c1fe8489153e 0x10bc05840ed839a 0x65e0cb87648163 0x4f638f813d0fa1) (w 0x15341f48465035d 0x14f20cdc6d912ca 0x5d4017419d876a 0x5860b086d4805f)) (q (w 0x1db20cfc3b714c5 0x1da41348c290c6a 0x1dc20d1c0010ee2 0x68c000875d014a) (w 0x6f624b86d48347 0xf0c37f83f900fd 0x13fc28285290752 0x4fc13c41c18982)))) (q (q (q (w 0x4040ca89a7070e 0x7040e18a070206 0x1b6435986210d1e 0x1f5c118844d1742) (w 0x1dec3ee87d90fc2 0x125c0d180010f7a 0x18840c241018716 0x8c41348ba1049a)) (q (w 0x6f40808269097a 0x40e0a3898a8203 0x13fc03c850508c5 0x6401f81c30b96) (w 0x244c458827918da 0xe2c10a88b5032a 0x113435986330462 0x20c45d08621123a))) (q (q (w 0x207c3d088291076 0x408087d10fca 0x22a43f04079892e 0x4fe0cc81018fb2) (w 0x1e624b894500f2 0x278409e867b0901 0xe4c3e28149029a 0x1f1403c81910dfa)) (q (w 0x1304134825b0f7a 0x1f340d187c90fa2 0x1f843ed87d2827b 0x1e43ee87e50fb2) (w 0x616144888880f3 0x2b740c8c1490d79 0x6f614489250333 0x335a0e0c0790346)))))) (q (q (q (q (q (w 0x18cc29886e1043a 0x53408b41c9889a 0x262c0a38753059e 0x4f40d182690392) (w 0x4fc0e0883b00f2 0x12fc31888d880f3 0x65436c868f0956 0x252459741178fba)) (q (w 0x45c3ec40098012 0x1e44a284890fca 0x4f603c80a5022f 0x2628687cf0011) (w 0x1a3c25584bf0005 0x4f44188c110db2 0x25142448269022e 0xb3c150400380f2))) (q (q (w 0x2943ae85550d2e 0xc1348c290eba 0x12a203cc0010eb6 0x22ac3e68117843a) (w 0x1ef422686e50c66 0x111a09ec0790006 0x315c4ec82730ac2 0x2e84310844d0da2)) (q (w 0x13040ca84ab0912 0x1f8423686d90d1e 0x1af209fc2690fba 0x52c09f8289124a) (w 0x6544c28b06827f 0x122424b87dd0f9e 0x4fc28689451156 0x1b64319868f027a)))) (q (q (q (w 0x1e603c8003089a 0x1b8409ec14b0ea5 0x9a4236844d0c66 0x1dc43f287d10006) (w 0x2bca001c0790002 0x4fe24b8079947a 0x1b5c0d1c4330e41 0x1ef409f83930fae)) (q (w 0x1f843ec88a90006 0x1e424b80728383 0x7043ae41c98006 0x77e09f80028383) (w 0xc24b80c9000d 0x1cc0e081c9032e 0x1c432440c98006 0x72613482ee8383))) (q (q (w 0x271444783a900fd 0x1f743ec899d0622 0x1b64347844d0cf2 0x1fc48f80f280ff) (w 0x3240ef80ef0912 0x152203fc00304d2 0x1ad2064c4a10936 0x18cc0628a6d04d2)) (q (w 0x2762077c101089a 0x3bc3e6868b01e2 0x2e8431082690202 0x10ac001807f00e6) (w 0x53c38f407f8006 0x2c2421d40ef850e 0xde01b807e81e3 0xdc001833700fd))))) (q (q (q (q (w 0xde4b087648007 0x1d4203fc4070f79 0x5c3de40f384d2 0x5244e240178fa2) (w 0x77e2a0827a8203 0x8c40b08c7d11d1 0x4040ef86d912ca 0x1f943ec844d0cf2)) (q (w 0x5c001800d01e6 0x6446158c2e82c3 0xc00680f304d2 0x3ce0b089250512) (w 0xa1414182cd0b91 0x646536859b0db2 0x3cc3d088291076 0xc25184eb02c2))) (q (q (w 0xfb200bc0170462 0xc2434e40f38846 0x152200bc01701e6 0x25944a2848918a2) (w 0x5c3de82310db2 0xa0c1058c6281e7 0x1d4c370891b050a 0x18cc25184eb05c6)) (q (w 0x1b644b280c9089a 0x29440f87a10462 0x3cc00b8003021a 0x3cc0528016821b) (w 0x54450e41618fa2 0x1dc41718753059e 0x58422686331156 0xc0068269021a)))) (q (q (q (w 0xa006c0f3002e 0x36006801782e2 0x32079c0bd0345 0x17c058410d95e6) (w 0x165c01a8ace82c3 0x724086851306b6 0x159c28a8b24806b 0x7a610a852a821b)) (q (w 0x2712086c10d0019 0x113433c827b107e 0x1f34062805c83d7 0x8c449341f3801a) (w 0x2594579851303e6 0x3422686d90c66 0xd408681eb0912 0x8c40c840358392))) (q (q (w 0x1f643c588151036 0x128c27580350f8a 0xd600680030afa 0xea4219888f077d) (w 0xd426a88d9002a 0x10ac001800d04d2 0xa0c1c24003801a 0x36536859b00da)) (q (w 0x14c200ac0ef0f79 0x5a00ac015022e 0x401b40038006 0x10ac000401784d2) (w 0x20b200ac0150eb6 0x543de40358efe 0x2a745dc40158f9a 0x2e842e2844d0c66))))))) (q (q (q (q (q (q (w 0x2d7a01bc2310006 0x3be15885ed0466 0x26845a481e1003a 0x13042628c070506) (w 0x1ef43e686b7032a 0x1f245018b530f96 0x18cc13487770f8e 0x1a3c5d0891d089a)) (q (w 0x43600186d912ca 0x2d6c55985250b19 0x1f743f087df06de 0x10cc397411784d2) (w 0x31441b80030323 0x11343198833124a 0x23c4ee810d022e 0x2e8448e86d90d1e))) (q (q (w 0xbc44ec41eb8006 0x8c448581951566 0x29b44f28a4083e7 0x7cc416824d042a) (w 0x86416482cb059a 0x45c0f581cd1216 0x1acc134810d0462 0x2e84310891d089a)) (q (w 0x23c4ee86d90d1e 0x25343ea410d8006 0x7ae0b48218822f 0x10e41868c1302d9) (w 0x18cc3e688b504b6 0x1f120b6c7bd089a 0x31438f816d029e 0x126413487bd0f9a)))) (q (q (q (w 0xc2268633021a 0x4043a0416d8392 0xa2c67c87d500de 0x19e408684990fca) (w 0x7245d08621089a 0x1dec36c89650192 0x5b411880030fbe 0x5f60be827a83ef)) (q (w 0x126457a81050fae 0x7dc08b80e30fbe 0x113433c810d0fb2 0xb245c281cd0fc2) (w 0x8c400187df1216 0x1bc5df411782da 0x1f9467c828b0faa 0x3245d086210932))) (q (q (w 0x1f7c3bd86d912ca 0x414130406f8462 0x7de0718af50296 0xf7a10dc27f0b29) (w 0x86c3eb8261033e 0x45c03781f70faa 0x7345c2890b0592 0x43424c87e10fbe)) (q (w 0x7240018b9f0cb6 0x2692037c16d0462 0x325208bc833042a 0x85445a84cd028e) (w 0xd7c167844d0c66 0x5244fd419f84d2 0x67c3a7883b0dca 0x67e134835f059e))))) (q (q (q (q (w 0x1134319800d1065 0x1b644b282310192 0x365d0891d03d6 0x16ac04c80cf0b25) (w 0x29040c9803d0a0a 0x22d45a488c50b66 0x1acc319821500da 0x1b644b280c9089a)) (q (w 0x7345d0891d03d6 0xb3416582c9170a 0x203a04cc2311216 0x126457a810502fa) (w 0x178430740cf81c6 0x206c3a780cf1002 0x242c16482cf0132 0x15f400681cd170a))) (q (q (w 0x2e8448e84a3033e 0x249404c40cf8462 0x55c61586e48133 0xb3c04c874f1076) (w 0x18cc134835f022e 0x52c3a74105889a 0x344858099059e 0x1bc06781050afa)) (q (w 0x724001810d0946 0x34a006c16d0462 0x172037c00d04d2 0x15ac4db87bd161e) (w 0x3413487cd00fe 0x14143ce4015802a 0xe5202ec7ef0b82 0x1b1403483b709da)))) (q (q (q (w 0x61441b407f8bc2 0x5344fe40998d76 0x1f643e987e4819f 0x137a082c7db0fba) (w 0x4144928099042a 0xc5d0891d001a 0x1f840de883a8133 0x413487510132)) (q (w 0x40404181de8133 0x238c00b800d04d2 0x5e3ec8003173e 0x265c48487bf069d) (w 0x64c1358189155a 0x2d24520817b0d12 0xa0c16685bb108e 0x1b4414881f199a))) (q (q (w 0x2494536859b022e 0x247400b81eb042a 0x11345d086330d66 0x54006800304d2) (w 0x1db200bc0990946 0x5c3f08c2d0332 0x213a00bc00104d2 0x85c69440838702)) (q (w 0x1f7c4ed858c8133 0xcd2080c4890ad6 0xb242aa88fd0506 0x13d4282837711ba) (w 0x247c4198cdf0b1a 0x24744ee810103d6 0x3400a8ba1011e 0x5c037c06f0912)))))) (q (q (q (q (q (w 0x1743b040178006 0x4063ae87650eda 0x164449a81450105 0x1f8c0e48ab90ac2) (w 0x2f02006c003001a 0x1c8400687d50132 0x1f843ef87e5029e 0x5c00181c9002a)) (q (w 0x27ec0ab874e801b 0x53c01984cd14da 0x2474006835f059e 0x9a42268ba10c66) (w 0x1bc0e48017002a 0x4a44dc400d8006 0x2e14000875d04f6 0x1f7c3de82311216))) (q (q (w 0x12fc25c40158006 0x62c0ca88890fba 0x126400a803313b2 0x18843f287bd04d2) (w 0x1f5200ac0031742 0x1f5c3ef81ed04ce 0x20457380ca802f 0x40a3875c80df)) (q (w 0x1bc05087d48103 0x3343eb8017084e 0x1ef4006826901da 0xc3ef80010eba) (w 0x23ca00ac7d9002a 0x20400a406f8e02 0xf400d8414802b 0x231410085b1045e)))) (q (q (q (w 0xccc206890b15aa 0x9ec164820906f2 0x2224388862711d2 0x5401987210c56) (w 0x1f6c3bd82690fb2 0x1b443de81cd0fca 0x1f7c5d0891d089a 0x1d0200ac003001a)) (q (w 0x1dec4ec814b004a 0x6e5d086210fb6 0xcc00d80ed002d 0x1d7400a8269029e) (w 0x1ef400187df0002 0x121c5424017801a 0x5c00681510d3a 0x56000875d002a))) (q (q (w 0x30a400bcac30ee1 0x5400082690037 0xf6237827a804b 0x334a040c27d0029) (w 0xb3c06740838426 0x84c38980830ea6 0x1f44012801509be 0x1134319881f106e)) (q (w 0xc0408ba1123a 0x40c4b38cd68107 0x49c0408025002a 0x824640838c8133) (w 0x155429887130592 0x38c18940a192ce 0x287456a88131902 0xb3c5448209006e))))) (q (q (q (q (w 0x20c04c87531236 0x207c666844d0c66 0x9a404087d1106e 0x20e00a800d0006) (w 0x242c2c682250145 0x16542c882c90a0a 0x541ae84de8133 0x20dc5d0891d004a)) (q (w 0x4f2051c0030106 0x9400a8037059e 0x9604087d10106 0xde05081551315) (w 0x1b8450e81591315 0x9401b8753059e 0x1f4422686330146 0x9a404180150102))) (q (q (w 0x8a43164015801a 0xea45b98af2804b 0x2063e28037911e 0x134a041c015001a) (w 0x83c01240a1959a 0x1554298827303ca 0x22c2012cba10c42 0x6da051c1c70416)) (q (w 0x24bc29840cb968a 0x10cc39640cd911e 0x7340ca8178819f 0x1dec3ef87dd06de) (w 0x32404789dd0d1e 0x3b636c89650462 0x7f402c814902b5 0x64c385874b0596)))) (q (q (q (w 0x1b842aa8531032a 0x18cc07a89d912ce 0x18842f3891d089a 0x259411880c91742) (w 0x20c00680ed0db2 0x64202cc003002a 0x2e84310891d03e6 0x1e440da80c68207)) (q (w 0x3ec62e82cd0326 0x734556890b01ee 0x24742be81031056 0x23c4ee8ba10c42) (w 0x1b644b282310192 0x40e1438102821b 0x1cb448581471275 0x4340ad81031056))) (q (q (w 0x1641418287050a 0x1484001823101da 0x54006808301ea 0xc134849501a6) (w 0x2643ef4059802a 0x2062076c08f13ba 0xa0407680cd0132 0x32c24c856b11f6)) (q (w 0x23c4ee805909aa 0x3400182690106 0xe00a842b002a 0x16a006c9ed0875) (w 0x11b41cf40158006 0x16600187a50f4e 0x29b422686b3010d 0x215c5bc408386be)))))))) (q (q (q (q (q (q (q (w 0xcc39e814f0f5e 0xd7c536844d059e 0x1e943db87bb0eb2 0x33600080030f4e) (w 0x5543b28153112d 0x18f45988c890e6e 0x1d743b4821514da 0x43b687710eb6)) (q (w 0x33606682ed01db 0x55464489670e1d 0x1bd2081c0010eba 0xbd438b821302b2) (w 0x40c39b82cf137a 0x18cc3ae875b0ee2 0x1dc2081c001089a 0x1d94001875906fa))) (q (q (w 0x164a086c0010206 0x1434164849700a2 0x84c14088fd128a 0x1f401486f512ce) (w 0x3c3ae810d004e 0x1dc406681030eca 0x9e00080030eb2 0x43402f807d083d)) (q (w 0x40c3b2800f004e 0x1d643b88ba1123a 0x1bea007c0010006 0x1e9c0a48147173a) (w 0x53438e40278006 0x1cf416789bd143a 0x1eec3d287a7004e 0x3c22686330006)))) (q (q (q (w 0x1a4a007c00f05da 0x15fc0f486a106f6 0x1a24357848d0a92 0x25942f885bb054a) (w 0xb3414a86b3123a 0x11345d086d90596 0x9e10a859b14da 0x9c3b68a7b1749)) (q (w 0x1d543b384eb174a 0x1d6c3ae80030946 0xa6000800f0ee2 0x29b448e82cb1245) (w 0x14610a8ba10b36 0x23dc21a83450f19 0x27741d481cd064a 0x2e8404788e9123a))) (q (q (w 0x3c3ad80290ed6 0x1d92014c0010ee2 0xa600080290206 0x1dcc3d280270f4d) (w 0x12ca03ec0030f62 0x714165829506f2 0x29b44bb88e904f6 0x270c3d680510b36)) (q (w 0x1e9c27584a300fa 0xc3d887730f4a 0xc3db87bb0f5e 0xbb4014407d801e) (w 0x251203ec07d019b 0x1f400780150926 0x100c510407d819a 0x1602081c0490eea))))) (q (q (q (q (w 0x119c04c8ac30ac2 0xde434881030f5a 0x223c36889dd0752 0x14413d844d011e) (w 0x1dcc3d287a70946 0xc3dd80290f62 0x2fec3da800f002a 0x33403e80030f5e)) (q (w 0x3c02c8028801f 0x1cf2007c02905da 0x2bca014cb771936 0x1e4007405990ce) (w 0x247c007407d892e 0x3c03e8072819b 0x310c4f188648207 0x43657980b106ae))) (q (q (w 0x49e3de89930eb9 0x3c17786d30219 0x4f628d880e8253 0x2242081c1290205) (w 0x31a409d86ff00be 0xd1448e805510a2 0x2e7c0d785c31742 0x1d743ef861f06de)) (q (w 0x3c369895d0206 0x102a02ac04905de 0x1ac33087e90d96 0x1b0c12b812980e2) (w 0x234047859b0a1e 0x1f1c50186b70ef2 0x40c2be80030eee 0xbbc00786d312ba)))) (q (q (q (w 0xcec31141458092 0x22441d28355061e 0x23400f4147915a 0x1c340098709039a) (w 0x1ac0f58181028e 0xb34140805f00ca 0x29b41cd891d0596 0x8540018ba10b36)) (q (w 0xbbc02486d312ba 0x514007810318d2 0x279459e401380aa 0x4c4ee82c90eb6) (w 0x2574081808f0b36 0x124177800f0da6 0x1c407f401380aa 0xd34283823505b6))) (q (q (w 0x2ab40bf847312be 0x1f5c0d78b2715aa 0x187c3ec836f0c22 0x1f843ee875d0fbe) (w 0x4c08187bd0ef6 0xfbc049854c803f 0x1b0c12b8129120a 0x1f0c047859b0a1e)) (q (w 0x1f343ad8a030d6e 0x15f400187770f8e 0xc5a02ac103001e 0x131425686a1065e) (w 0x1b64347860302f6 0x1c433085af0c96 0x113435983a100d6 0x209c05b819081ff)))))) (q (q (q (q (q (w 0x3c11a80f7155a 0xb3407f8180816f 0x166c536839b04ae 0x24741c58003042a) (w 0x7bc15940f79742 0xd44e881a9035a 0x20944168cdf1066 0x24740f580b701ee)) (q (w 0x23c5d088ed13ba 0x154081800f0afa 0x180a05bc013003e 0x1b0c1a685bb190e) (w 0x6bc12b82cd031e 0x14c447e8b75011e 0x1d8c3b58215039a 0x1d9c3b68769128e))) (q (q (w 0x7c02a80b70eaa 0x4c081800f0afa 0xb2c166804e8027 0x166c0e6811116ea) (w 0x19140b2863f042a 0x257434288f30ef2 0x1b4c001804913e6 0x44200fc495001e)) (q (w 0x1ef43bd87df0c22 0x247c3e6404f8006 0x274440e4055801e 0x2324112891f19be) (w 0x7c0278055092a 0x4c08182ef001e 0x1d7448f876c803f 0x4e0078013003e)))) (q (q (q (w 0xbbc24c816f024d 0x1ba00fc1030026 0x44402780e30092 0xbbc3698003003e) (w 0x1f7c3bd87bd001e 0x584287401f8206 0x24740f587c70f9a 0xe6a027c00f1742)) (q (w 0x1244ae821502c2 0x139202ac00f0da6 0xc10a83a10a36 0x4f422686b30946) (w 0x24740f5804f00aa 0x40c009801f1742 0x100c2ed401f85de 0x5cc2ac404f8486))) (q (q (w 0x1b4c024804f02ea 0x6ec3b5404f8ad6 0x1d543b3875d0eda 0x4c251801f0eb6) (w 0x3c21581030006 0x122c0d681ee8027 0x7e5d0891d039a 0x4624b80110025)) (q (w 0x15600780810025 0x187c113830111e5 0x2062037c0490fbe 0xdc0094081806e) (w 0x7c48b4037801e 0x205c4a581a905ce 0x73401b88150f16 0x2774361806f0102))))) (q (q (q (q (w 0xbbc369857d011e 0x3c00980110a42 0x199409d406f80aa 0x89c308888f068a) (w 0x170c3ef861f0fb2 0x13445f14081973e 0x60c6558bdf15e6 0x170c009806f127e)) (q (w 0x2de008800f173e 0x21d40d4801f15a9 0xdc40a878b102e 0x23c4ee8081016e) (w 0x4c00885210afa 0x26cc0378055001e 0x27fa008c013001e 0x299408184950fe6))) (q (q (w 0x4c00782ef009e 0x2cc177401f8022 0x440078013003e 0x4401b87648023) (w 0x2eca008c00f0856 0xc3d28011026a 0xd1408487ac8027 0x2dd40d7873d01ba)) (q (w 0x2fec3da82151662 0xc3d387b713ee 0xbb4008401f8022 0x4c03e801f006f) (w 0x4400188ea8027 0xc0668162803f 0x4e009801f0022 0x4c007801512f1)))) (q (q (q (w 0x14200fc01105da 0x1dcc3d887b717f6 0x128c00187a70f4a 0x44176801f0026) (w 0xbcc28284908023 0x3104140879d0bee 0x34c2448495024a 0x1e9c007805b0ad6)) (q (w 0xc3da8bfb0f4a 0x3e01b80110096 0x1e9c3d280290f6d 0xe43d740118006) (w 0x1a009c7a70eb2 0x7e3d387590156 0x4e00780030025 0x7e0078003003d))) (q (q (w 0x1f843ec800f1151 0xa401181968053 0xa2009c013001e 0x4c00f800f0046) (w 0x23a40808770803f 0x1d843b687650766 0x4e0078013003e 0x4c00ac2ed0029)) (q (w 0xde1768012803f 0xc5da88e90f75 0x1eaa025c037001e 0x7c007800300ba) (w 0x4c176804b0052 0x7c01b87b6803f 0xc00981cb0006 0x7e0ac87148027))))))) (q (q (q (q (q (q (w 0x3c3818c05151d 0xde00180aa8053 0x1d6a008c0110025 0x1d02025c00f10aa) (w 0x1ef43ae8989148e 0x10ac009404f801e 0x12945ea405581da 0x54402a406f8a76)) (q (w 0x52c265407d8026 0x32dc03786b88103 0xb3c1ec406f8dfe 0x2de0a5859b14da) (w 0x1f72066c4a50d71 0x3c3f087d500de 0x1a45d88bd480df 0x1f043e486fd1892))) (q (q (w 0x33449d40d3801e 0xa40348bd5040a 0x34c167814b0de6 0x30ac4aa80550026) (w 0x23fc32c806f14de 0x29bc040807d0dd6 0x23fc32c807d00de 0xa602a80130dd6)) (q (w 0x1440e6802703a9 0x1d743b387550946 0x400187710eb6 0x1bfc65b80f8804f) (w 0x9c00981511856 0x2e7c32d87d50052 0x3c37588ff12aa 0x53c05b8c1c80ab)))) (q (q (q (w 0xa4013801314da 0x44000872300aa 0x13c0ab8130804f 0x1f6c3ae87d51312) (w 0x2e7c2e180130ef6 0x55c00f404f801e 0x20f40d582051126 0x85437588ff001e)) (q (w 0x318c46e401f94da 0xa945208505003e 0xb2c16782cd039a 0x29b41d080510592) (w 0x85402581eb0b36 0x128c0098003009e 0x23fc4aa857d0052 0x9c36c89650dd6))) (q (q (w 0x32a200fc01105da 0x1db4629851702ae 0x7c176800f1742 0x1d92008c0130022) (w 0x14c410481570c4e 0x440a98c890ee2 0x1d92009c0010eba 0x3c37a8761033a)) (q (w 0x32244b3401f8002 0x1bd43ae801f02aa 0xf2009c0010026 0x16ec0ac876508ea) (w 0xa54109820b0dea 0x155447e88e30522 0x1d9c3aa8771173e 0x1d843ad875d059e))))) (q (q (q (q (w 0x1554644800f0002 0x1d740098737059e 0x2aa000c0010eb6 0x8c00387af0072) (w 0x2003c00f0006 0xdbc2a340138866 0xebc371840d128a 0x223c13d849708e2)) (q (w 0x1ea436189030ce2 0x38c07d80e90c22 0x76404783750176 0x1ef400889150d5a) (w 0x1f643ea87db0ef6 0x4c390800f1312 0x4e000842b000e 0xd1c48582511555))) (q (q (w 0x6a466c84f5018e 0x1dac4a38b3d039a 0x14840ad894503ba 0x1d543ad857d0022) (w 0x1da43b0875d0ece 0x1bac44e808f13ba 0x4c0008497001e 0x8e529815a803f)) (q (w 0x4c00f80010022 0x3c57b87d48027 0x1f6400880310dfe 0x7e00380010026) (w 0x7c00380b30f4d 0x4c00080110006 0x40098011001a 0x56c0af81f4800f)))) (q (q (q (w 0x40098011001b 0xa4419a4001800e 0x4e00a8000800f 0x1eec37d83b511d1) (w 0x1ebc00787ab0292 0xda007c0010006 0xc3be40158026 0x1ebc007873d002a)) (q (w 0x53c23e400f8006 0x2ddc39e82cf0002 0xc3d287a7001e 0x3c1768000801f) (w 0x440098337001f 0x27542b580988023 0x3c00887b50dd6 0xbb400187a50026))) (q (q (w 0xe15180018002 0x3e3f08a230fc9 0x2008c2dd0001 0x1c64000401383ae) (w 0x7e08e8000802b 0x2013c11b0001 0x42c0004029857e 0xde16380008063)) (q (w 0x74a01cc2e10001 0xba4000403d8006 0x13e17580008097 0x2028c2c30001) (w 0xadc0004055858a 0x1be15c800080d3 0x203ec2df0001 0x2c0400040818582)))))) (q (q (q (q (q (w 0x2ce57f80008133 0x205bc0031865 0x43c00040bb9222 0x33667d8000818f) (w 0x2069c2bb0001 0x91400040dd9286 0x3b6549800081d3 0x78a07bcaeb0001)) (q (w 0x6e400040f98006 0x3fe097800081f7 0x206bc0d70001 0xc11b40018496) (w 0x10e00180428203 0x482081c0030b69 0xc01241098006 0xe0018128804b))) (q (q (w 0x2b601c80ad01fd 0x24c04a89f70a99 0x2a0c22d40938182 0x2b7c41840ff8b3e) (w 0xe423987528217 0x1d64372875c821f 0x2f443787aa8223 0x44608887708237)) (q (w 0x170c09d8019104d 0x7c322411d973e 0x16b4409401f804e 0x9cc320876e804f) (w 0x182a090c6d90b7e 0x70c164835f1776 0x17942bd8594824b 0x23c40534125824a)))) (q (q (q (w 0x1e9c3eb87410b42 0xe43a8835f0fca 0x29e5cf85c30592 0x304414480830f65) (w 0x2d240f58a6d0742 0x23fc22686b3042a 0x13ec2cb41278dd6 0x250402f8311074e)) (q (w 0x1e9c3058195070e 0x70c09387dd0fca 0x29c375889d09d6 0x1ec03a4125824a) (w 0x1d4409281298fc2 0x76c024860a824b 0x70c164807d06be 0x165c0f8851e80fb))) (q (q (w 0x4ba03ec07d025f 0x1f6092807d014e 0x1a2c2ec88510ea1 0x30ac3758b7511fe) (w 0xbe203ec1c300fa 0x8545a482031162 0x49603a860a814f 0x4ea097c07b0fc1)) (q (w 0x2d3429440438086 0x13040ca805f095a 0x1f743f287a7070e 0x227422686b3024e) (w 0x49e282812f0dd6 0x1d44275812509fe 0x10e021868c825f 0x7ec27f8505001d))))) (q (q (q (q (w 0x13ac3ee87a70086 0x1acc5cf85c30ea2 0x702007c169089a 0x854287825703fe) (w 0x69c03d80c914da 0x145411286dd011a 0x1d416480370002 0x4bc0b4800f06be)) (q (w 0x1bac3a886c311fe 0x3e03e8497011e 0x1f943d38ce70fbd 0x6cc0f4412f8fba) (w 0x165c0ee850502f6 0x1ac04683c50a3e 0xe84287800100e2 0x8540f582c904ae))) (q (q (w 0x1acc097835f14da 0x1bac44e88ff089a 0x1f400787510252 0x1f61128036801f) (w 0x10c02f80591311 0x2e7c2e1800f09d6 0x1e9c3ee877b0eba 0x20d4079811880b3)) (q (w 0x1f7c5ad8845098a 0x195c0ca86ff00b2 0x1f743d3877b0fb6 0x1bac44e800f0eba) (w 0x125c03c80a680b3 0x40468648814f 0x29c0e181ff01e7 0xb24319800f00da)))) (q (q (q (w 0x1c42cd8a6d04ae 0x23fc0f58ba1079a 0x1acc10a83a10dd6 0x1eaa053c059089a) (w 0x125c1e080a700f2 0x29e02c8215001e 0x2de0f085f5016d 0x1d640ca88b100da)) (q (w 0x18cc27580a70ed2 0x95c37588ff03d6 0x8541d0859b14da 0x29e22686b300b2) (w 0x23fc0e188b1019d 0x18cc06282150dd6 0x6540bb4129889a 0xf14324869902f6))) (q (q (w 0x1b40948001011a 0xb24319800f0afa 0x1c42cd8a6d04ae 0x7ac5d083cd00d6) (w 0x8541d086eb11fe 0x4a602c844d0d66 0x1eb40e180970335 0x24c4828001104e)) (q (w 0x27dc3da8003011a 0x3c2be83cd0252 0x7ac04786c31742 0x95c16486eb11fe) (w 0x8541d0859b14da 0x29c22686b300b2 0x70c00e80f28007 0x654458891300da))))))))) (q (q (q (q (q (q (q (q (w 0xc3b487590ed6 0xb2412b83a1014e 0x166c536821503d6 0x18cc35988ff00b2) (w 0x314a001c44d0dd6 0x2e7c2e1804300f2 0x1db43cc800f092e 0x13ac001882d0f6e)) (q (w 0x30c16a82b080b3 0x1fc42aa820f0126 0x28c36480250a62 0x1b0c47f889d106a) (w 0x20cc04786eb057a 0x1a2c3f08059006a 0x20943b687b7105a 0x3c2be80030f32))) (q (q (w 0x8a414182728007 0x14340378596801f 0x960018497135a 0xac411485650cd9) (w 0x20d408c80930186 0x2d6c0ca84c9057a 0x1e9c3bd87db0fbe 0x22743ae87dd0fca)) (q (w 0x16636c89650dd6 0x198203cc27d1821 0x208c5c988cd0466 0x1e0a053c795106e) (w 0x12741a28835074e 0xaf42f981af0622 0x17c03b80a70916 0x1bac47f83871162)))) (q (q (q (w 0x29e36c85bf001e 0x83c2f9849d0561 0x244c02180930186 0x25945cf85c30d1a) (w 0x5a436c85bf001e 0x20a408586c881e7 0x14c447e86e503c2 0x29c0b480f303f6)) (q (w 0x2594375889d0a42 0x198410340a78db2 0x8cc5c980c30562 0x233437281a704ee) (w 0x20c44158c0d0512 0x3c05387911042 0x1bac47f80f500f2 0xbca03cc6d90b7e))) (q (q (w 0x165c16488fd000e 0x2c9c0d7850506ee 0x182003c44d0c66 0x1522085c1ff03f2) (w 0x173c2b286130202 0x24c01082b1000a 0x113431981fb0d1a 0x73c3b986d912ca)) (q (w 0x12ac26484af0f6a 0x27dc5d087b10216 0x4063d986eb113a 0x1eac02f83d70749) (w 0xc4408083c1079a 0x1bec003810b095e 0x27dc3dd87b50ca2 0x1e43b987b10f66))))) (q (q (q (q (w 0x1e6375889d1742 0x9cc16481c300f9 0x5044a38195000e 0x1d643b8876b12d2) (w 0x16403c87550ed2 0xc01286d90b7e 0x963358b32800f 0x73c62d871b0d29)) (q (w 0x26c441a81a70232 0xdbc0ca80f5133a 0x1e9c3bd87db0fbe 0x2274290875d0fba) (w 0x32ac3ff40798dd6 0x1bda03ec70d17c6 0x20d428287831272 0x336c15e8b27093a))) (q (q (w 0x1dc032820900fa 0x4060ca83871162 0x336c051849d0d91 0x7ec03e85310916) (w 0x5a4079807700ca 0x15f429081950202 0x2594375889d11fe 0x1b04067407d8db2)) (q (w 0x19443858cab0ffa 0x1f43c88821181a 0x1f602d8ba101ea 0x1f43ac80f515ad) (w 0x1c2be802500f2 0x10a001c003092e 0x23fc5cf85c3055e 0x235401b40078dd6)))) (q (q (q (w 0x965f289b10dba 0x1b945c4871b04ed 0x1a943fd8783001e 0x1dc36c85bf1312) (w 0xcc418b404380d6 0x1e60ca899d0956 0xe1c0d881c70141 0x49c2c940a19226)) (q (w 0x49451e81e70af2 0x442758c2b03f6 0x272c01b40cf80be 0x125c0678b750386) (w 0x1c0ca80030022 0x20a4324400789d6 0x249441840cf83d6 0x2cc003882d0fba))) (q (q (w 0x2dc5a440078006 0x8542cd88b5050a 0x1db43ae8195016f 0x1c3aa87670ed2) (w 0x11343198003049e 0x16c27586eb11fe 0x3ce1988114800f 0x46466d82bd039e)) (q (w 0x2d24178838b0742 0x22d40f58285022e 0x1641af807500f6 0x1acc319801116d2) (w 0x1bac44e88ff089a 0x2da44184101832a 0x166c45a82890592 0x18cc080882d0fba)))))) (q (q (q (q (q (w 0x2542a64101889a 0x74158823304f2 0x1d7410a8b491226 0x251c0ca8cdb098a) (w 0x1d9c3b4876d0ed6 0x227447f824f0202 0x1b644b285bf0dd6 0xea464281ae812b)) (q (w 0x295c31e81ff0622 0x17c375889d1696 0x4045b487ba8203 0x143c10a82c9176e) (w 0x27dc3da87a70b36 0x1ec43d987590f6e 0xc00380950ee6 0x2560ca8b74800f))) (q (q (w 0xa080c1a50dd5 0x48a08cc00714ee 0x63435341238182 0x81434681c7039e) (w 0x49637588ff0202 0x1cb407381530e95 0x1a3409d80bd0e36 0x39e3c88b9f0b86)) (q (w 0x39c0fe81230cc1 0x11ec5c98b890e16 0x1b943ee40e78fba 0x1da407380b31062) (w 0xc12787911042 0x1f7a073c6d90b7e 0x122c01e81e105ea 0x10542ff864d00f2)))) (q (q (q (w 0x48c038807705fa 0x56c01f8169032a 0x29c02c403f830e 0x894139803f1852) (w 0x25448981c3006e 0x1bac44e844d0c66 0x440ca86d90b7e 0x8cc01082b0807f)) (q (w 0xaf44668277106a 0x1d9c3b58ad71852 0x16410780a70eaa 0x39c0ca803f0166) (w 0x1c001824f030e 0xfe08c86d90b7e 0x73c0e380930c05 0x23fc08082050d1a))) (q (q (w 0x16636c89650dd6 0xc4427a810b0579 0xf5c1d183a5068a 0x17c5db89e70f4e) (w 0x27545d0824f00b2 0x1d643d987b10dd6 0x12ba02cc7b513ee 0x24241e286030042)) (q (w 0x170c346813b0126 0x2594375889d173e 0x20d425740798db2 0x2e4c03c81fd03f6) (w 0x1ed402c87a70416 0x1ec43d9875913ee 0x1bac44e803f0ee6 0xc12780070232))))) (q (q (q (q (w 0x143404085968007 0x1922003c497135a 0xfe036828304de 0x1f7445a8c07042a) (w 0x1663c88821105a 0x1f843f285110c39 0x85403680ce80f3 0x1ec1af800f124a)) (q (w 0x1640ca813f00f2 0x23fc2268633023a 0x1b642df86eb113a 0x17c41380c1016a) (w 0x1c5cf85c30276 0xf203cc00301c6 0x262465c8c0703c2 0x314c3c186610c02))) (q (q (w 0x4ec035807917d2 0x170c31988ff0182 0x2e7c22686eb104e 0xc07186ad000e) (w 0x22ac56b403d89d6 0x3c05b876d0caa 0x1b6431988ff0b7e 0x1d54275844d0dd6)) (q (w 0x1da40ca875d0ece 0x1eea01ec497007a 0x29b42cd8087027e 0x11343d586b30f4e) (w 0x1dcc27580e30d5a 0x1edc3d987590f62 0x1e01e8003000e 0x336c15e84c30229)))) (q (q (q (w 0x267407984aa807b 0x1bac44e8799006a 0x3cc15e4035832a 0x1e63ff878319b6) (w 0x115423580310e95 0x7c1a288cb0c8a 0xbec1d183a51432 0x1c2c06a805907ae)) (q (w 0xaf200fc0e30ffa 0x2cc03e4031906a 0x1660ca87df014e 0xe9408a83d70ded) (w 0x336c15e83110662 0x654375889d00b2 0x1e60ca807880b3 0x1f60b482190ef5))) (q (q (w 0x2da01ec1950079 0xf441187df001e 0x1e402c803500fa 0x17c035801f032a) (w 0x47409d8093017a 0x38c413858b0d5a 0x179c48e844d0c66 0x2e7c3378ba10c42)) (q (w 0x7e36c89650d1e 0x1b9429881b301dd 0x336c4b2801d03f6 0xc40e386d90d1e) (w 0x2e843108195001e 0x8cc01083c4803b 0x28414488cd04ee 0x7410282151726))))))) (q (q (q (q (q (q (w 0x2e84310891d001e 0x336c1988031039e 0x65415e86d90d1e 0x1d9c3b589470eba) (w 0xc00f87690eaa 0x166a001c05b000e 0x20044b988b5007e 0x30403187fb0faa)) (q (w 0x1c402f8827016a 0x1f4226863300ee 0x33e2003cba1123a 0x5dc0bd401d8162) (w 0x2b43a1401f8d32 0x23407287f70002 0x2da400f866108d2 0x166c03682830592))) (q (q (w 0x20041ce88b5124a 0x18cc03b87fb0faa 0x1f42f3844d0d66 0x4dc0718ba1123a) (w 0x862db801e8003 0x128c003801d0001 0x602f84990006 0xe94008831d1641)) (q (w 0x1f9460a83d7004a 0x18cc032805f0dfe 0x126406580f5089a 0x2e4c100401181c6) (w 0xa2414288290562 0x22ca018c277001e 0x1c433080310316 0x32c5d08621123a)))) (q (q (q (w 0xc600881370932 0x32544c581531961 0xc404b80e50ede 0x32c03281370022) (w 0x2c6c41340118932 0x5ac0b38c5c8063 0x17c018801102d2 0x465d08621123a)) (q (w 0x201402181fd0dc9 0x29a201ac0770faa 0x4409b89a512fe 0x406580350062) (w 0x11345d086330c42 0x602f84990006 0x74008c02b1185 0xae0ac8322803b))) (q (q (w 0x30ac05e87210fc2 0x20945c940318d1a 0xf140188215001e 0x81c10281cf12e6) (w 0x1a3406180c10c42 0xc65d0891d055e 0x10cc3f285650b09 0xabc22686d1024a)) (q (w 0x25940648ba1123a 0x1a3405e87210db2 0xf40158c2a807b 0x2f43ea87210fc2) (w 0x1a34018827104de 0xc4404e83968057 0x10cc4448cc4807b 0x11fc01e84bb097e))))) (q (q (q (q (w 0x22d44b981070e62 0x324015847b00c2 0xc40c5827104de 0x2e7c32d844d0c66) (w 0xabc05e86d912ca 0x179c09d80e3123a 0x1264346801d1742 0x208c28787de8057)) (q (w 0x2474157802b1066 0x21ac43c402b9742 0xac24c80cb0e42 0x812018c68d017a) (w 0x945e7403d90a6 0x13cc02281b5049e 0xb242cb850509e2 0x7e425c82f309b2))) (q (q (w 0x38c07a818b04de 0x26a012c20f0416 0x1fec35486630f36 0x6d42508303060a) (w 0x73c158871b000a 0x83c0128207001e 0x1484018803d0416 0x18cc24c802b0196)) (q (w 0x1b644b28621089a 0x30c060808f13ba 0x179c09d891d055e 0x2062002c68d1742) (w 0x82438681590c4e 0x26944bf883708f6 0x18cc41187df0e5e 0x440314025889a)))) (q (q (q (w 0x2f41578025000a 0x2e84346891d016a 0x401584990196 0x211c3b240018006) (w 0x1fc38b86f502b2 0x1d743598633018a 0x196c5d0891d089a 0x43b6876b173e)) (q (w 0x1400e8760800b 0x1600084990006 0x12e426c89c71351 0x261a008c4990316) (w 0x9cc11982b1017e 0x1cdc16a8011040e 0x188448e87670d36 0x83c07a876b1742))) (q (q (w 0x30a41648beb0eba 0x4441048c810282 0x1d5c37a84990196 0x113431980f515ae) (w 0x1400180010eba 0x940088276804b 0xb246148ba10c42 0x4441048c810282)) (q (w 0x1d5c37a84990196 0x113431980f515ae 0x1400180010eba 0x8cc02084f2800b) (w 0x9cc28280191726 0x7ec2cb8277001e 0x4443ae82c903fa 0xc0658c290282)))))) (q (q (q (q (q (w 0x18843b387550932 0x1dac04789dd1742 0x308a007c0050002 0x31438b81590b4a) (w 0x1db422686330eba 0x14008c7611126 0x3c00e8001001e 0x602d84990006)) (q (w 0x1d7407a80a515ad 0x9ac63140058002 0x24744b281e1016e 0x40414282830c66) (w 0x11345d0859b0db2 0x128c10a86e50a62 0x1d743b3875509d6 0x143b680030002))) (q (q (w 0x3c0028010801f 0x4405887508023 0xc002800f00be 0x3e29f8000800b) (w 0xcf4187806f1731 0x29cc2c88575143e 0x4286800f0196 0x25b443c400f8006)) (q (w 0x41c2b6880f0023 0x84c07188250e62 0xf435682af042a 0x1a341ce891d017a) (w 0x3c00280011742 0x319c11485b28033 0xec200ec211041a 0x9c4296854d07d6)))) (q (q (q (w 0x74080820501f2 0x10543438601091a 0x1f5c04585b70e36 0x259407187210022) (w 0x24742f380c10186 0x1b6435686c10d66 0x128c2268ba10d1a 0x143ed877b09d6)) (q (w 0x1f9400787e10faa 0xd400180010032 0x85414f4011800a 0x1a3448e80bd007a) (w 0x4400780051742 0x1f5436081a28033 0x6600880050032 0x11a421c80990fed))) (q (q (w 0xa1c141801f0e4a 0x1acc2f38137050a 0x2e840038a6d0b36 0x1fec2be84a3089a) (w 0x262462980770f06 0x400780110032 0x2302007c0050006 0x2c4579810d0132)) (q (w 0x4600780030002 0x310c5a183cb10c9 0x107443c85631182 0x4400280df0fb2) (w 0xc19280010286 0x247401e4019801e 0x1ec10a868d1742 0x1ec4c58a6c803b))))) (q (q (q (q (w 0x6400e805f083a 0x14001800114f6 0x165a000c011001e 0x402d400381ba) (w 0x24407e81d08003 0x127c0f48824800b 0xd94066400f893a 0x13c02580008023)) (q (w 0x29b42d289208003 0x2dfc3924019873a 0x3b40ae401d97d2 0x15ac07880010ad6) (w 0xc840d0401f8002 0x1a8a012c0010926 0x7c019817100ea 0x2524023402b8002))) (q (q (w 0x1bc0df8ad90a02 0x26ec2cb8bd70ae2 0x2408f8a7701ee 0x5c4004c0010a1a) (w 0xae00f802b0002 0xc600089ef00a5 0x1f7405e81950dbd 0xd63ae87a70faa)) (q (w 0x2abc60f8be9015d 0x1a744d58b090ac2 0x21b431985dd0062 0x21401a88b50c6e) (w 0x7c019802b0062 0x4ac001811e8063 0x27bc01880d70a1a 0xe015801f0002)))) (q (q (q (w 0x241c5db80770039 0x22d410a86330e66 0x7e4728764803b 0x1eaa001c04b0005) (w 0x2e82015c725050e 0xd605e80318212 0xf639287ab0ffa 0x2ac39e80eb0f59)) (q (w 0x1b043ae403f96ee 0x10639087d50f4e 0x174394882f0f5d 0x406880d7042a) (w 0x6406b404380ee 0x10c01984850002 0x2b0c40240458002 0xac536880101a2))) (q (q (w 0x1160208001008a 0x7600e8c090809 0xe1c09082530561 0x1cbc5f081a70aaa) (w 0x2f4061872b0e5a 0x35c07a890d0182 0x11424a80bb003a 0xcc03b80010006)) (q (w 0x1a32001c0410086 0x1ebc05587ad0236 0x403b80030e3a 0xe0228001007a) (w 0x1d64143800d002d 0x7c06b400d8e2e 0xa1c3b08001001a 0xc38b80410eb2)))))))) (q (q (q (q (w 0x1c5c14387ec801b 0x4841058102803b 0x2e441e8b0f047e 0x343b48195003a) (w 0x1d943b387550002 0x1c5c0208759050e 0x167448640038006 0xc3d387d5001b)) (q (w 0x4006803e803b 0xf840998804801b 0x29b438180d701a2 0x1eac015859d1232) (w 0x740018001001a 0x1dc42438132801b 0x4536876d0046 0x1d743ac8717050e))) (q (q (w 0x13c0258003001a 0x207c42d85a28007 0x43d7848f102e 0x760008072801b) (w 0x7401985350fc9 0x1f7405e81090db6 0x29f43ae87210f4e 0x7e00180010096)) (q (w 0x164419e831b0075 0x16540378c43061e 0xe4c01385850ac2 0x8e00084c70096) (w 0xe401b84f90b2d 0x234c3dd40278046 0x2abc2c2805f0e6a 0xc6c2b0841b0c3a)))) (q (q (q (w 0x29f465685590abe 0xae00084c70096 0x22bc2c5861b0271 0x9c07180c7181e) (w 0x35c263802b0046 0x74000804b14fa 0x42a885948047 0x118c65181e8804f)) (q (w 0x13fc00a8505181e 0x14401387f30022 0x18cc2ee802300d2 0x29f431b800d10da) (w 0x74266863912aa 0x406b82150096 0x7401980d7003e 0x3600080030096))) (q (q (w 0x42426086db0b0d 0x1e9c3ee87e5017a 0x40258a7d0eba 0xe8c66083a4803f) (w 0x70c621869c8047 0x384011805f0406 0x22d4319887b0846 0x34042801f042a)) (w 0x12c06b801d0066 0x6c0010006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1687704),(2,2028481148238765541103946965377030),(3,8855477517133157711887),(4,9150670557278187028686),(5,1040430481513177223),(6,131957167210648),(7,202326246465601),(8,129207784562827),(9,15771984011),(10,98415552807026),(11,1116979573369012254),(12,74962256262181967859949633),(13,1116992773749743646),(14,2040043),(16,33615875857147258489749970348750086727150963220486),(18,1058472919515447430),(20,12685041819),(22,12322888955435275247623),(23,9150666051473898553478),(24,513466986060308502),(25,136351656902713),(26,513466986060308505),(28,1548445),(36,14698537099),(37,183),(39,159),(42,1466523),(43,337600155644457797560260334780218801733746),(51,1288079523287515147),(52,1548467),(54,1441214007528054825),(55,1548459),(58,9150666050928169631809),(62,20268843043),(65,41210936098284016936283127655235592226),(79,1040445323644952714),(81,11142315362309909176365),(84,932353981026656278),(85,120408737988662),(93,15168086130),(104,16712081522),(105,14698561725),(107,16107061360),(108,69823841890956424474533919),(109,127008694198414),(110,15235260584),(116,15167807602),(122,16174653495),(125,136904701354098),(127,986404880721084566),(129,282280554353289553171869614098),(130,9150621011627186462784),(132,15975393834818532007958),(135,1116996619490566235),(137,1040451924338294815),(138,193140409412957761349448032266),(139,96723216235223459558146113),(150,129207784562841),(157,157232243359758),(160,1116992773749702686),(208,1040455772025569414),(303,129207784546474),(307,74962293200719308108980338),(314,2066283061724846440470),(317,794716),(318,8120705079),(340,1053966021890269298),(405,986388382073372737),(417,129208119517298),(431,1117024661197561916),(469,1085494517749325969),(477,124259512238194),(487,14697775131),(510,14698569842),(512,14161174642),(519,84122774093888),(526,127007485796494),(532,136354475909272),(550,413),(583,1035951071812124711),(585,129208120270962),(586,15705358563),(611,14295646322),(622,8671010155020405497970),(644,16711647346),(647,4169414556357505572878),(650,15772434605),(679,134705409843314),(681,127008761307318),(694,247617327665864945761863852055),(721,1042382087290659613793833115686),(735,3449143),(737,3514655),(748,1035927979517337616),(779,123709756661963),(780,1712316),(812,3481935),(825,10133692430),(838,2080555022),(839,3449191),(846,1843404),(850,1117005969499996217),(851,2028377149487147582856308617043978),(876,420),(878,98968060395688),(884,16175161532),(885,424),(921,2398328957551734079502),(971,124259109585010),(974,16712040562),(975,8634116677870720508108),(1001,4464625538324551729249),(1017,15168348274),(1064,1360149212691685393),(1075,1058459725644046478),(1080,216193674915266574),(1081,2066283061724846407694),(1084,1671321),(1085,3383599),(1088,127007687565462),(1096,954876934013198478),(1108,113257281757248),(1112,1360143716006101034),(1114,175929444278328),(1118,115462613704839),(1126,11437526296992653131814),(1134,136905036890226),(1136,124256962101362),(1140,8120967248),(1147,127007553347786),(1151,3481903),(1153,14698102898),(1155,3383607),(1158,5301854230),(1159,1292563332980850710),(1162,113260301385750),(1164,292764764185214993),(1167,136896848994369),(1170,66528037314615),(1174,8892389116448660373618),(1226,74961887138098727153836086),(1228,132505379938511),(1239,157235464626198),(1241,136905372786895),(1250,1585399025263312960),(1269,1085494518017917042),(1284,7748564838554048479296),(1285,936862535235387531),(1308,120410818887794),(1328,129207314825421),(1334,7583834168),(1346,1085494517749620880),(1358,1441218405574606903),(1361,14094033031),(1385,127008761258150),(1401,2040012),(1431,1117025214511497424),(1444,1360149214235279398),(1470,216193674915266577),(1487,428),(1488,432),(1489,7637771781922016583734),(1492,32342344752912628957028366),(1498,8855364996965891448886),(1499,927841589400092687),(1516,113813212414094),(1524,1035941176207327271),(1536,1008905284121591904),(1544,1117019163639873575),(1554,355810761391726614),(1556,1116992773749678110),(1569,129206509478058),(1570,1085496716705767594),(1574,1117015865104793665),(1622,1058470171474780360),(1656,8043469546601455525952),(1667,72846414748459278496555184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc74569800b0341 0x23843cb8515195a 0x2e000804b0926 0x5436e832909b9) (w 0x2c05d80110a2a 0x3112005c0010926 0x143457988dd00de 0x1a426340118002)) (q (w 0x2cbc4cc86e9003f 0x4600580010022 0x1422006c003001a 0x2a2011c00101f6) (w 0x1c843d387d9017a 0x9e192804b0eba 0x12c01980d714da 0x502015c0010006))) (q (q (w 0x153c16484210ce6 0x17c1c085910b2e 0xaa406d869d11ee 0x154c19280230056) (w 0x400680030096 0x1e9c01a87dc8047 0x4025875d0e42 0x8c06b891f0057)) (q (w 0x29b401540358002 0x35c01180350066 0xa011c0010096 0xcac40f4027804e) (w 0x26cc025855301b2 0x5e4d980170002 0x44cc801f0c31 0x9c00b879e803f)))) (q (q (q (w 0x26cc019800d0852 0xc011801f0096 0x2a140448d06802f 0xe9400b861706da) (w 0xc9400f88f71416 0x5e0118003001a 0x52013c00101a1 0xff41dd80571546)) (q (w 0x266401382670092 0x5c24a87f301d2 0x3400180010046 0x4243fe4003809e) (w 0x360008ba1121a 0x21e200bc0010061 0xc00083fd14c2 0xc3c009825e8047))) (q (q (w 0x3a43f98025005e 0x7400084930686 0x4c00081048027 0x30944024025803a) (w 0x2fa413b40279822 0x1ccc3198077120e 0x8540138289116a 0xae4338878804f)) (q (w 0x2df4438871300be 0x1762017c0031822 0x17c48382770056 0x22d448c87330c66) (w 0xc013802f0512 0x17c0334027842a 0xc442618bd9022a 0x1a3c2e184af0956))))) (q (q (q (q (w 0x204c45886090c1a 0xe2c41887a11822 0x17c44885d88057 0x21ec5a4820310a2) (w 0xac14488b50c66 0x122462183570386 0x109c00c812d10f2 0x740118003004e)) (q (w 0x9e01282150026 0x1ec43d980830f75 0x13ac01280270ee6 0x18da012c01d0026) (w 0x22d40ca84c10b46 0x1d6461487690ee2 0x7400080250eba 0x406b40138026))) (q (q (w 0x1e72009c04b0026 0x24b200ec50d0002 0x7400480010016 0x2600980230022) (w 0x24005c42d0005 0x461448c108013 0x22a2009c4330005 0x1f643f080010226)) (q (w 0x35c0898018803b 0x271200cc01d0002 0x1f64001827b19e2 0x1a00ec44d0cf2) (w 0x204c14180710042 0x2494536850f00da 0x3c319835f0946 0x23fc03e844d0d66)))) (q (q (q (w 0x7400080d70dd6 0x2aa003c0130032 0x100444040198002 0x10740268ba3013e) (w 0x1bec001800111ee 0x23a41d48bb50786 0x1c3d787bb0f6e 0x15422f40078026)) (q (w 0x3fa00ec00107fa 0x44c0698915016a 0x41fe801d1472 0x1f542b689148043) (w 0x372011c7db0ef6 0x27ac00f8a850756 0x8c2a98879084e 0xc00080210fae))) (q (q (w 0x27aa010c0070fb2 0xff400e8a3901a6 0x27aa00ec0070002 0x109c13e8813021e) (w 0x8462680010006 0x76003801d0026 0x341c06e82211509 0x21e421389eb003e)) (q (w 0x7e00080030aa6 0x27aa00cc01d0031 0x2ea439e8039084e 0xc00f8bb70f56) (w 0x1eb400487b50002 0x1c00e87af0032 0x6648789ae800f 0x2d4481802901fd)))))) (q (q (q (q (w 0x41fe8019003b 0x103c504401f844a 0x65400f87d50092 0x41fe80030fba) (w 0x640088872803f 0xf3c13a401180ee 0xeec11280110d4a 0x7400484950002)) (q (w 0x41dd87f307fa 0xeec00f8009092a 0x125400087f301d2 0x4600380090026) (w 0x4402488bd0029 0xc00083fd0776 0x2ac0048007092a 0x1f4c06b40038002))) (q (q (w 0x1f743eb802304ce 0x43ed87d90fca 0xc00980070012 0x204c2b688048023) (w 0x5613e88290f42 0x233454e81a70205 0x123c40f8c010146 0x20543c58819102e)) (q (w 0x1d406080f5002a 0x16fc2268633001a 0x2ec37588ff0db2 0x1a9a006c4950002) (w 0xa0c03580170146 0x29b4287806d1062 0x45c007807d124a 0x4006826701ae)))) (q (q (w 0x23fc22686b30c66 0x1c00480110dd6 0x12006c0030026 0x4ec3468349005a) (w 0x1ec43b98bb70f56 0x35a002c6eb0cb2 0x40028267132a 0x170c3d987ad0f6a)) (q (w 0x2400687af173e 0x60018013000e 0x4c000801b0eb9 0x27800b0096) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h55 h59 h61 h80 h95 h96 h97 h107 h108 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4110,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u107 Z2106 107),Z3524⟩,⟨Z341,Z1394,(R (R Z2458 u16 16) u44 44),Z3763⟩,⟨Z637,(R u34 Z1714 34),(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R (R Z3092 u44 44) u59 59),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1227,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3579⟩,⟨(R u65 Z447 65),(R Z1446 u96 96),(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨Z667,(R u107 Z1780 107),Z2859,(R Z3925 u96 96)⟩,⟨(R Z964 u87 87),(R Z2006 u111 111),(R u63 Z3270 63),Z4013⟩⟩,⟨⟨(R u1 Z207 1),Z1274,(R u108 Z2275 108),Z3632⟩,⟨Z524,Z1481,Z2652,Z3833⟩,⟨(R u95 (R u80 Z753 80) 95),(R u108 (R u98 Z1839 98) 108),Z2920,(R Z3946 u96 96)⟩,⟨(R u82 Z1011 82),Z2030,Z3335,Z4053⟩⟩,⟨⟨Z302,(R u82 Z1319 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3691⟩,⟨(R u108 (R u80 Z609 80) 108),(R u126 Z1536 126),Z2691,Z3875⟩,⟨(R (R u80 Z828 80) u96 96),Z1892,Z2965,Z3969⟩,⟨(R u18 Z1081 18),Z2057,Z3463,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u34 Z2122 34),Z3539⟩,⟨(R u80 Z387 80),Z1401,Z2488,Z3774⟩,⟨Z648,(R u98 Z1735 98),(R Z2778 u62 62),Z3910⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1955 u110 110),(R u108 Z3111 108),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R u108 (R u107 Z2254 107) 108),Z3595⟩,⟨Z455,Z1455,(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z681,Z1791,(R Z2880 u55 55),Z3931⟩,⟨(R u18 Z971 18),Z2011,(R u63 Z3274 63),Z4036⟩⟩,⟨⟨(R u65 Z231 65),Z1283,Z2283,Z3641⟩,⟨Z541,Z1500,Z2656,Z3847⟩,⟨(R u80 Z805 80),Z1866,(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z1032,Z2040,Z3372,Z4059⟩⟩,⟨⟨(R u23 Z310 23),Z1341,Z2331,Z3735⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),(R Z2699 u114 114),Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u97 97),(R Z2991 u62 62),Z3975⟩,⟨(R u18 Z1094 18),Z2064,Z3488,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1189 23),(R u108 (R u98 Z2145 98) 108),Z3553⟩,⟨(R u1 Z417 1),Z1407,Z2513,Z3789⟩,⟨Z653,Z1746,Z2783,Z3915⟩,⟨Z926,Z1969,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,(R u108 (R u107 Z2258 107) 108),Z3613⟩,⟨Z478,(R (R Z1470 u31 31) u61 61),Z2623,Z3823⟩,⟨(R Z697 u16 16),(R u34 Z1802 34),Z2901,Z3936⟩,⟨(R u18 Z983 18),Z2017,Z3321,Z4042⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R Z2297 u61 61),Z3665⟩,⟨(R u107 Z548 107),Z1506,Z2671,Z3858⟩,⟨(R u80 Z812 80),Z1875,Z2947,Z3958⟩,⟨Z1043,Z2044,Z3427,Z4063⟩⟩,⟨⟨(R u23 Z317 23),Z1355,(R Z2354 u62 62),Z3742⟩,⟨Z626,Z1617,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R u126 Z2997 126),Z3979⟩,⟨(R u82 Z1109 82),(R Z2086 u43 43),Z3495,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,(R u108 (R u107 Z2198 107) 108),Z3574⟩,⟨(R u1 Z424 1),Z1414,(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨Z660,(R Z1770 u43 43),(R u126 Z2793 126),Z3920⟩,⟨Z941,(R Z1984 u55 55),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4009⟩⟩,⟨⟨⟨Z159,Z4162,Z159,Z159⟩,Z1259,(R u108 Z2265 108),Z3617⟩,⟨Z515,(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R (R Z747 u16 16) u31 31),(R u108 (R u98 Z1827 98) 108),(R (R Z2909 u119 119) u128 128),Z3941⟩,⟨(R u82 Z998 82),Z2025,Z3327,Z4047⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1303 18),Z2320,Z3684⟩,⟨(R u107 Z557 107),(R Z1525 u62 62),Z2680,Z3862⟩,⟨(R u80 Z821 80),Z1882,(R (R Z2960 u123 123) u125 125),Z3964⟩,⟨(R Z1070 u87 87),Z2051,Z3452,(R Z4070 u96 96)⟩⟩,⟨⟨Z322,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3758⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z2733,Z3899⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),(R u126 Z3010 126),Z3986⟩,⟨(R u23 Z1130 23),(R u107 Z2094 107),Z3505,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4111,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2109,Z3528⟩,⟨Z344,Z1395,(R Z2459 u16 16),Z3764⟩,⟨Z638,(R u34 Z1724 34),(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R Z3093 u59 59),Z3993⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1229 u87 87) u96 96),(R u108 (R u107 Z2250 107) 108),Z3589⟩,⟨(R u65 Z449 65),Z1447,Z2594,Z3806⟩,⟨Z668,(R u107 Z1781 107),Z2871,Z3926⟩,⟨(R Z966 u87 87),(R (R Z2008 u111 111) u119 119),(R u63 Z3271 63),Z4014⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2276,Z3633⟩,⟨Z529,(R u95 Z1484 95),Z2653,Z3835⟩,⟨(R u95 (R u80 Z756 80) 95),(R u108 (R u98 Z1840 98) 108),Z2922,Z3949⟩,⟨Z1023,Z2031,Z3337,Z4055⟩⟩,⟨⟨(R u23 Z306 23),(R u82 Z1323 82),(R (R Z2327 u110 110) u125 125),Z3703⟩,⟨Z618,(R u126 Z1545 126),Z2692,Z3880⟩,⟨(R (R u80 Z829 80) u96 96),Z1893,Z2968,Z3971⟩,⟨(R u18 Z1083 18),Z2058,Z3464,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1184 23),(R u34 Z2125 34),Z3540⟩,⟨Z402,Z1403,Z2499,Z3784⟩,⟨Z650,(R u98 Z1736 98),(R Z2779 u62 62),Z3912⟩,⟨Z917,Z1958,(R u108 Z3113 108),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R u108 (R u107 Z2255 107) 108),Z3596⟩,⟨Z460,Z1464,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z690,(R u107 Z1792 107),(R Z2881 u55 55),Z3932⟩,⟨(R u18 Z972 18),Z2013,Z3317,Z4038⟩⟩,⟨⟨(R u65 Z232 65),Z1285,Z2285,Z3644⟩,⟨(R u107 Z542 107),Z1501,Z2664,Z3848⟩,⟨(R u80 Z807 80),Z1868,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u23 Z1037 23),Z2041,Z3382,Z4060⟩⟩,⟨⟨(R u23 Z314 23),Z1343,Z2333,Z3737⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),Z2700,Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u97 97),(R u126 Z2992 126),Z3976⟩,⟨Z1100,Z2070,Z3489,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1190 23),(R u98 Z2151 98),Z3559⟩,⟨(R u1 Z420 1),Z1411,Z2525,Z3791⟩,⟨Z654,Z1752,(R u126 Z2787 126),Z3916⟩,⟨(R u23 Z934 23),(R Z1979 u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4006⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,Z1251,(R u108 (R u107 Z2259 107) 108),Z3614⟩,⟨(R Z511 u66 66),(R (R Z1471 u31 31) u61 61),Z2624,Z3826⟩,⟨(R u80 Z700 80),(R u34 Z1811 34),Z2904,Z3937⟩,⟨(R u18 Z985 18),Z2019,Z3323,Z4044⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R Z2299 u61 61),Z3668⟩,⟨(R u107 Z551 107),Z1508,Z2673,Z3859⟩,⟨(R u80 Z814 80),Z1877,Z2948,Z3959⟩,⟨Z1048,Z2045,Z3434,(R Z4065 u96 96)⟩⟩,⟨⟨Z318,(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3745⟩,⟨Z627,(R (R Z1629 u16 16) u31 31),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R u126 Z2998 126),Z3983⟩,⟨(R u82 Z1113 82),(R Z2088 u43 43),Z3496,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1200,(R u108 (R u107 Z2200 107) 108),Z3575⟩,⟨(R u1 Z426 1),Z1424,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z663,(R u107 Z1777 107),(R u126 Z2794 126),Z3921⟩,⟨Z952,Z1985,(R u63 Z3235 63),Z4010⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,Z1260,(R u108 Z2266 108),Z3618⟩,⟨Z517,(R u95 Z1476 95),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z3942⟩,⟨(R u82 Z1000 82),Z2027,Z3328,Z4048⟩⟩,⟨⟨Z288,(R u18 Z1305 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3686⟩,⟨(R u107 Z558 107),(R Z1526 u62 62),Z2681,Z3864⟩,⟨(R (R u80 Z824 80) u96 96),Z1886,(R (R Z2961 u123 123) u125 125),Z3965⟩,⟨(R Z1072 u87 87),Z2053,Z3456,(R Z4071 u96 96)⟩⟩,⟨⟨Z330,(R u95 Z1379 95),(R u63 Z2398 63),Z3760⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2736,Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),(R Z3015 u114 114),(R Z3987 u96 96)⟩,⟨(R u23 Z1132 23),Z2096,Z3512,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4112,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2115 u97 97),Z3536⟩,⟨(R Z347 u87 87),Z1399,(R (R Z2460 u16 16) u44 44),Z3765⟩,⟨Z645,(R u34 Z1726 34),Z2753,Z3908⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R (R Z3094 u44 44) u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4145,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u108 (R u107 Z2252 107) 108),Z3591⟩,⟨(R u65 Z450 65),Z1452,Z2604,Z3808⟩,⟨Z670,(R u107 Z1789 107),Z2872,Z3928⟩,⟨(R Z969 u87 87),(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63),Z4034⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2278,Z3635⟩,⟨(R Z534 u43 43),(R u95 Z1485 95),Z2654,Z3837⟩,⟨(R u95 (R u80 Z758 80) 95),Z1852,Z2932,Z3951⟩,⟨(R u23 Z1025 23),Z2034,Z3339,Z4056⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z619,(R u126 Z1546 126),(R Z2696 u114 114),Z3881⟩,⟨Z830,Z1894,Z2969,Z3972⟩,⟨(R u18 Z1087 18),Z2059,Z3465,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1186 23),(R u34 Z2134 34),Z3542⟩,⟨Z406,Z1404,Z2511,Z3786⟩,⟨Z651,(R u98 Z1739 98),(R u126 Z2781 126),Z3913⟩,⟨(R u23 Z922 23),Z1962,(R u108 Z3117 108),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1245,(R u108 (R u107 Z2256 107) 108),Z3602⟩,⟨Z471,(R Z1468 u31 31),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R Z694 u16 16),(R Z1795 u97 97),(R Z2883 u55 55),Z3934⟩,⟨(R u18 Z981 18),Z2014,Z3318,Z4040⟩⟩,⟨⟨(R u65 Z233 65),Z1286,Z2291,Z3651⟩,⟨(R u107 Z545 107),Z1502,Z2665,Z3849⟩,⟨(R u80 Z808 80),Z1872,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u23 Z1038 23),Z2042,Z3384,Z4061⟩⟩,⟨⟨Z315,Z1344,Z2342,Z3738⟩,⟨Z624,(R u127 (R u95 Z1598 95) 127),Z2710,Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1903 u97 97),Z2994,Z3977⟩,⟨(R u82 Z1103 82),Z2074,Z3491,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u23 Z1191 23),(R u108 (R u98 Z2157 98) 108),Z3560⟩,⟨(R u1 Z421 1),Z1412,(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨Z657,Z1765,(R u126 Z2788 126),Z3918⟩,⟨(R u23 Z935 23),(R Z1982 u55 55),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4007⟩⟩,⟨⟨⟨Z146,Z4159,Z146,Z146⟩,Z1254,(R u108 Z2261 108),Z3615⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),Z2636,Z3827⟩,⟨Z724,(R u34 Z1812 34),(R (R Z2906 u119 119) u128 128),Z3938⟩,⟨Z995,Z2020,Z3324,Z4045⟩⟩,⟨⟨Z249,(R u18 Z1297 18),(R Z2300 u61 61),Z3670⟩,⟨(R u107 Z554 107),Z1512,Z2678,Z3860⟩,⟨(R u80 Z816 80),Z1880,Z2958,Z3961⟩,⟨Z1059,Z2046,Z3437,(R Z4067 u96 96)⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1364 u31 31) u59 59),(R u63 Z2390 63),Z3749⟩,⟨Z628,(R (R Z1630 u16 16) u31 31),(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u126 Z3003 126),Z3984⟩,⟨(R u82 Z1115 82),(R u107 Z2091 107),Z3498,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1202,(R u108 (R u107 Z2205 107) 108),Z3577⟩,⟨(R u65 Z443 65),Z1429,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z664,Z1778,(R u126 Z2799 126),Z3923⟩,⟨Z953,Z1997,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1265,(R u108 Z2268 108),Z3619⟩,⟨Z518,Z1478,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R (R Z749 u16 16) u31 31),(R u108 (R u98 Z1836 98) 108),(R Z2911 u128 128),Z3944⟩,⟨(R u82 Z1007 82),Z2028,Z3331,(R Z4050 u96 96)⟩⟩,⟨⟨Z289,(R u18 Z1306 18),(R (R Z2324 u110 110) u111 111),Z3688⟩,⟨(R (R Z588 u16 16) u44 44),(R u126 Z1533 126),Z2682,Z3866⟩,⟨(R (R u80 Z826 80) u96 96),Z1887,(R Z2963 u125 125),(R Z3966 u96 96)⟩,⟨Z1076,Z2054,Z3460,(R Z4073 u96 96)⟩⟩,⟨⟨Z333,(R u95 Z1384 95),(R u63 Z2402 63),Z3761⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3071,(R Z3988 u96 96)⟩,⟨(R u23 Z1135 23),(R u107 Z2102 107),Z3517,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2117,Z3538⟩,⟨Z353,Z1400,(R u108 (R u80 Z2479 80) 108),Z3773⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),Z2757,Z3909⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R Z3096 u44 44) u59 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u108 (R u107 Z2253 107) 108),Z3594⟩,⟨(R u65 Z452 65),Z1453,Z2610,Z3809⟩,⟨Z671,(R u107 Z1790 107),Z2878,Z3930⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),(R u63 Z3273 63),(R Z4035 u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1282,Z2281,Z3639⟩,⟨(R Z536 u43 43),(R Z1498 u125 125),Z2655,Z3841⟩,⟨(R u80 Z804 80),Z1855,(R (R Z2933 u59 59) u61 61),Z3952⟩,⟨(R u23 Z1027 23),Z2039,Z3341,Z4057⟩⟩,⟨⟨Z309,(R u82 Z1332 82),Z2330,Z3733⟩,⟨Z620,(R Z1547 u96 96),(R Z2697 u114 114),Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R Z2990 u62 62),Z3973⟩,⟨(R u18 Z1089 18),Z2063,Z3467,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1187 23),(R u34 Z2135 34),Z3543⟩,⟨(R u1 Z411 1),Z1406,Z2512,Z3787⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z3914⟩,⟨(R u23 Z924 23),Z1965,(R (R Z3119 u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R u108 (R u107 Z2257 107) 108),Z3603⟩,⟨Z472,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R Z695 u16 16),(R u34 Z1800 34),(R Z2884 u55 55),Z3935⟩,⟨(R u18 Z982 18),Z2016,Z3319,Z4041⟩⟩,⟨⟨(R u65 Z237 65),Z1288,Z2294,Z3661⟩,⟨(R u107 Z547 107),Z1503,Z2670,Z3854⟩,⟨(R u80 Z810 80),Z1874,Z2946,Z3957⟩,⟨(R u23 Z1039 23),Z2043,Z3424,Z4062⟩⟩,⟨⟨(R u23 Z316 23),Z1349,Z2344,Z3739⟩,⟨Z625,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1904 u97 97),Z2995,Z3978⟩,⟨(R u82 Z1107 82),Z2083,Z3493,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4135,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1192 23),(R u108 (R u98 Z2158 98) 108),Z3572⟩,⟨(R u1 Z423 1),Z1413,(R (R Z2538 u97 97) u114 114),Z3794⟩,⟨Z659,(R Z1768 u43 43),Z2789,Z3919⟩,⟨(R u23 Z936 23),(R Z1983 u55 55),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4008⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,Z1256,(R u108 Z2262 108),Z3616⟩,⟨Z513,(R u95 Z1474 95),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z735,(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3940⟩,⟨(R u82 Z997 82),Z2021,Z3325,Z4046⟩⟩,⟨⟨Z261,(R u18 Z1299 18),(R Z2302 u61 61),Z3680⟩,⟨(R u107 Z556 107),Z1514,Z2679,Z3861⟩,⟨(R u80 Z818 80),Z1881,(R (R Z2959 u123 123) u125 125),Z3962⟩,⟨Z1069,Z2047,Z3439,(R Z4069 u96 96)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z1366 u31 31) u59 59),(R u63 Z2392 63),Z3756⟩,⟨Z630,(R (R Z1631 u16 16) u31 31),Z2732,Z3898⟩,⟨(R u18 Z890 18),(R u34 Z1911 34),(R u126 Z3004 126),Z3985⟩,⟨(R u82 Z1120 82),(R u107 Z2093 107),Z3500,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,(R u107 Z2211 107),Z3578⟩,⟨(R u65 Z446 65),Z1430,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z665,Z1779,(R Z2802 u114 114),Z3924⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63),Z4012⟩⟩,⟨⟨(R u1 Z206 1),Z1268,(R u108 Z2269 108),Z3620⟩,⟨Z520,Z1479,Z2647,Z3832⟩,⟨(R u80 Z752 80),(R u98 Z1837 98),Z2912,Z3945⟩,⟨(R u82 Z1009 82),Z2029,Z3333,Z4051⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3689⟩,⟨(R (R Z590 u16 16) u44 44),(R u126 Z1535 126),Z2690,Z3868⟩,⟨(R (R u80 Z827 80) u96 96),Z1888,(R (R Z2964 u123 123) u125 125),Z3967⟩,⟨(R u18 Z1077 18),Z2056,Z3462,(R Z4074 u96 96)⟩⟩,⟨⟨Z335,(R Z1391 u123 123),Z2435,Z3762⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3903 u96 96)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3086,Z3989⟩,⟨(R u23 Z1141 23),(R u107 Z2103 107),Z3521,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
