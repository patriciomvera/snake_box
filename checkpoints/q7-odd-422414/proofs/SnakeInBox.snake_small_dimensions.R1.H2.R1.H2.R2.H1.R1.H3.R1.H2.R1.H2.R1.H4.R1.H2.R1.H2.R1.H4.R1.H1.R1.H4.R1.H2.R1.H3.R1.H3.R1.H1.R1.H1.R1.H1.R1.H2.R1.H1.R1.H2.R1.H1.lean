import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723570860061) (lf 194621209395299) (lf 3408231)) (node (lf 48929945346057) (lf 129207314800843) (lf 132507057627309) (lf 119856968712216)) (node (lf 58827831894059) (lf 1744981) (lf 1135041812513849524) (lf 133055537627226)) (node (lf 1482805) (lf 12765570287955625001034) (lf 3260709) (lf 1482805))) (node (node (lf 1138699) (lf 1745097) (lf 15504007367) (lf 3441009)) (node (lf 51129237069837) (lf 15906611405) (lf 1974385) (lf 131951865233436)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 136905574121656) (lf 136355548954736)) (node (lf 34638441930803) (lf 51133398229021) (lf 3522871) (lf 34638441930803))) (node (node (lf 1433739) (lf 127008023044231) (lf 132506789159081) (lf 3424633)) (node (lf 1417385) (lf 53331750412305) (lf 63228563054643) (lf 123157785346106)) (node (lf 1433767) (lf 53332287348761) (lf 139104597409980) (lf 1433767)) (node (lf 66524279119897) (lf 123709890928797) (lf 3408207) (lf 66524279119897))) (node (node (lf 5570256915) (lf 14564335817) (lf 15772246187) (lf 85771570872336)) (node (lf 1035927981531652230) (lf 63227623530515) (lf 68727329415253) (lf 119860592590926)) (node (lf 32439284424723) (lf 136903762043081) (lf 3187075) (lf 32439284424723)) (node (lf 32439015923739) (lf 6376087631) (lf 3490139) (lf 32439015923739)))) (node (node (node (lf 9799024774) (lf 139100906021045) (lf 1892455) (lf 3309929)) (node (lf 12416393365) (lf 981897982156300426) (lf 1135039063399170220) (lf 131951596797976)) (node (lf 102815948431499) (lf 7852466261) (lf 70926621024313) (lf 131956428636256)) (node (lf 7852204085) (lf 121510733439179) (lf 3359023) (lf 7852204085))) (node (node (lf 1155211) (lf 47834058006599) (lf 66528037642343) (lf 3539313)) (node (lf 121508719730837) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 102266795671606)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 1121530463204868280) (lf 15906250925)) (node (lf 11437260579666835849238) (lf 68725987057693) (lf 3473723) (lf 11437260579666835849238))) (node (node (lf 1695919) (lf 1646665) (lf 1117020816129196200) (lf 3391869)) (node (lf 1368103) (lf 62128917192721) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 26941189333009) (lf 53332287332377) (lf 1139544861982818492) (lf 26941189333009)) (node (lf 136901614297269) (lf 139103053717661) (lf 3539279) (lf 136901614297269))) (node (node (lf 115460667506835) (lf 8560262142083443769480) (lf 62129722712141) (lf 119856431841296)) (node (lf 11879653543) (lf 133605092925651) (lf 13724918087124272185396) (lf 131955220676686)) (node (lf 102816619602099) (lf 123709622493337) (lf 3350935) (lf 102816619602099)) (node (lf 11584834533905444192282) (lf 12987084341976450695256) (lf 3375457) (lf 11584834533905444192282)))) (node (node (node (lf 1122439) (lf 851282596235411612) (lf 56631493189671) (lf 3457387)) (node (lf 972878684850651272) (lf 6241787981) (lf 1974447) (lf 100066027552796)) (node (lf 129205167022219) (lf 16443416787) (lf 13872528070710125068344) (lf 131956831289446)) (node (lf 12148170901) (lf 14765744330) (lf 3506479) (lf 12148170901))) (node (node (lf 13624500363) (lf 56630151012359) (lf 66528037642313) (lf 3473779)) (node (lf 1843357) (lf 14027448523) (lf 16175177961) (lf 119858981978166)) (node (lf 11142112670088899674150) (lf 14497276114) (lf 14020102025498824900668) (lf 11142112670088899674150)) (node (lf 101167352135846) (lf 139103322218715) (lf 3547567) (lf 101167352135846))) (node (node (lf 1225023080250834952) (lf 4899528713) (lf 1630362445917470794) (lf 3359103)) (node (lf 56628003266567) (lf 123709085556881) (lf 134156727894226) (lf 1835104)) (node (lf 132503030833297) (lf 66526963769369) (lf 210015311609918) (lf 132503030833297)) (node (lf 136901614280857) (lf 9298167940976811344028) (lf 3424599) (lf 136901614280857))) (node (node (lf 954862087519248530) (lf 58829979639883) (lf 68727060930605) (lf 131951059927056)) (node (lf 12416589993) (lf 133605361377491) (lf 136905641320661) (lf 119861129461846)) (node (lf 102816619585683) (lf 136904298930329) (lf 3514795) (lf 102816619585683)) (node (lf 12617998514) (lf 15101305049) (lf 3490145) (lf 12617998514)))) (node (node (node (lf 13745036271623) (lf 4228341807) (lf 1612345298024710182) (lf 3342701)) (node (lf 50031738707987) (lf 14832738507) (lf 1892559) (lf 119857237147676)) (node (lf 7315234859) (lf 14564368533) (lf 136905641238713) (lf 131957099724906)) (node (lf 16443187381) (lf 53332555817037) (lf 3359031) (lf 16443187381))) (node (node (lf 1187979) (lf 127007486189767) (lf 136904835915977) (lf 3309941)) (node (lf 15100780689) (lf 1712209) (lf 16175145137) (lf 133053121708086)) (node (lf 1450159) (lf 53332287348821) (lf 139104664527037) (lf 1450159)) (node (lf 1515577) (lf 139103053766861) (lf 3293509) (lf 1515577))) (node (node (lf 1204243) (lf 14027399367) (lf 15906726091) (lf 3473791)) (node (lf 100617059360903) (lf 132505178546321) (lf 2007157) (lf 1982578)) (node (lf 1466419) (lf 119311441764505) (lf 8658034801) (lf 1466419)) (node (lf 1116994424628740248) (lf 6510338139) (lf 3359067) (lf 1116994424628740248))) (node (node (lf 47832447000599) (lf 120410416455883) (lf 139104127639757) (lf 100065759117336)) (node (lf 1400875) (lf 1089990970954121427) (lf 139104933028053) (lf 138552827412566)) (node (lf 837769598330101906) (lf 9150593986187708924056) (lf 3522833) (lf 837769598330101906)) (node (lf 33539064504349) (lf 1859683) (lf 3260771) (lf 33539064504349))))) (node (node (node (node (lf 1138823) (lf 68723570810909) (lf 15705358563) (lf 3424615)) (node (lf 48932092846089) (lf 120410416439435) (lf 139104127393965) (lf 123155503644696)) (node (lf 58827026554891) (lf 6241820755) (lf 1135043461982617780) (lf 138553095848026)) (node (lf 3825639475) (lf 12765570287955625000986) (lf 3309861) (lf 3825639475))) (node (node (lf 2885787659) (lf 1745101) (lf 15503777959) (lf 3457393)) (node (lf 51131384569883) (lf 8707854109071898132620) (lf 70926084186217) (lf 136349911810076)) (node (lf 11611234445) (lf 1761367) (lf 136905573990584) (lf 138554572243056)) (node (lf 31339772796951) (lf 68725718605853) (lf 3277113) (lf 31339772796951))) (node (node (lf 1695883) (lf 963883583378350214) (lf 136904835670185) (lf 3449251)) (node (lf 1482921) (lf 62127843434513) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 1450033) (lf 48934106505241) (lf 139104597278908) (lf 1450033)) (node (lf 66524279021593) (lf 139103322218701) (lf 3440975) (lf 66524279021593))) (node (node (lf 12013707411) (lf 15638077641) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 1384489) (lf 63228026216531) (lf 68727329415221) (lf 123159127523406)) (node (lf 63225878470707) (lf 119311441666201) (lf 3227907) (lf 63225878470707)) (node (lf 11584834534455804051498) (lf 6376054863) (lf 3539291) (lf 11584834534455804051498)))) (node (node (node (lf 1105927) (lf 103916399599773) (lf 57731273482311) (lf 3359083)) (node (lf 14563877013) (lf 1053955576194228362) (lf 1974507) (lf 133051108442136)) (node (lf 129205167038635) (lf 7852499029) (lf 66527500640313) (lf 136354475212896)) (node (lf 7852236853) (lf 120960977617098) (lf 3408175) (lf 7852236853))) (node (node (lf 11476770955) (lf 56630151028807) (lf 62129454243913) (lf 3359091)) (node (lf 990895282651824268) (lf 1504253957957607498) (lf 13577312604388730732592) (lf 1490998)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 2072701) (lf 15906349229)) (node (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3506491) (lf 11437260579116744491030))) (node (node (lf 927837190414745734) (lf 5436416071) (lf 1925227) (lf 3416479)) (node (lf 56628003282983) (lf 123709085573325) (lf 134706483716307) (lf 1687630)) (node (lf 62125695688745) (lf 66526426865689) (lf 1056863) (lf 62125695688745)) (node (lf 101717107875993) (lf 139103053652125) (lf 3162451) (lf 101717107875993))) (node (node (lf 15944596496403) (lf 1663051) (lf 62129722712109) (lf 123154966773776)) (node (lf 12416524455) (lf 118211795902611) (lf 13724936101522781667380) (lf 133054732320846)) (node (lf 100617462112403) (lf 136903762026649) (lf 3416479) (lf 100617462112403)) (node (lf 103916399648939) (lf 12987084341976450695248) (lf 3408225) (lf 103916399648939)))) (node (node (node (lf 1368199) (lf 1135011022429913244) (lf 1612345848116297798) (lf 3506539)) (node (lf 50029725442067) (lf 7315529805) (lf 1925351) (lf 1277980)) (node (lf 1053937981860438154) (lf 14295916693) (lf 13872496542763149099064) (lf 133056342933606)) (node (lf 16443154611) (lf 14698561738) (lf 3522863) (lf 16443154611))) (node (node (lf 112711552835723) (lf 56630687883271) (lf 66528037642281) (lf 3506547)) (node (lf 1253521) (lf 13893198023) (lf 16175177937) (lf 123157516910646)) (node (lf 1360121175547961386) (lf 14497276102) (lf 14020102025498824769596) (lf 1360121175547961386)) (node (lf 12349530290) (lf 123709890977949) (lf 3178821) (lf 12349530290))) (node (node (lf 1225023082331250700) (lf 5973352521) (lf 1630362445917470762) (lf 3383707)) (node (lf 100617059377319) (lf 132505178579089) (lf 134156727894194) (lf 1884262)) (node (lf 132503030800529) (lf 66526426767385) (lf 8658067577) (lf 132503030800529)) (node (lf 136901614182553) (lf 9298167940976811278492) (lf 3473751) (lf 136901614182553))) (node (node (lf 954862087519273109) (lf 50033081278475) (lf 13429788191944845393964) (lf 133050571571216)) (node (lf 15637815465) (lf 120410953375891) (lf 136905641320629) (lf 123159664394326)) (node (lf 133603213631667) (lf 136903761928345) (lf 3547567) (lf 133603213631667)) (node (lf 12617998506) (lf 15101305041) (lf 3514795) (lf 12617998506)))) (node (node (node (lf 110512261243017) (lf 4228309039) (lf 15638257891) (lf 3285391)) (node (lf 50031738707979) (lf 15906480331) (lf 1892527) (lf 123155772080156)) (node (lf 4094042157) (lf 16443482325) (lf 136905641107641) (lf 133056611369066)) (node (lf 12685058197) (lf 68725987057755) (lf 3408183) (lf 12685058197))) (node (node (lf 1187975) (lf 127008023060679) (lf 136904835915945) (lf 3252619)) (node (lf 15100747921) (lf 53331750412365) (lf 132507057856721) (lf 136351656640566)) (node (lf 11745452199) (lf 48934106603545) (lf 139104664395965) (lf 11745452199)) (node (lf 66524279136309) (lf 121510733389981) (lf 3342661) (lf 66524279136309))) (node (node (lf 1812127763) (lf 14564270279) (lf 15906726059) (lf 3506559)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 68727597867123) (lf 2031736)) (node (lf 32439284441139) (lf 123709622509769) (lf 8658034785) (lf 32439284441139)) (node (lf 1116994424628641944) (lf 6510338135) (lf 3391835) (lf 1116994424628641944))) (node (node (lf 47832446984211) (lf 129206509478091) (lf 139104127639725) (lf 1245208)) (node (lf 58827026571307) (lf 981902380739747986) (lf 139104933028021) (lf 123159932829786)) (node (lf 1089973376620331187) (lf 1794139) (lf 3522841) (lf 1089973376620331187)) (node (lf 68723570860085) (lf 63229100089443) (lf 3309923) (lf 68723570860085))))) (node (node (node (node (lf 1204359) (lf 68723570745373) (lf 16242229475) (lf 3457383)) (node (lf 10330573011789929414664) (lf 129207314768011) (lf 1080994218401956012) (lf 126454038577176)) (node (lf 10994520702001000833034) (lf 7852433491) (lf 2039929) (lf 126458870415456)) (node (lf 7852171315) (lf 12765570287955624935450) (lf 3326245) (lf 7852171315))) (node (node (lf 2885902347) (lf 14228750536) (lf 1044962122311188646) (lf 3482023)) (node (lf 12684861589) (lf 1695823) (lf 62129722695729) (lf 138548935098396)) (node (lf 15906218155) (lf 48934106488855) (lf 1121530463204868280) (lf 136355683172466)) (node (lf 11437260579666835947558) (lf 68725987057749) (lf 3359035) (lf 11437260579666835947558))) (node (node (lf 1433735) (lf 1035941177416278150) (lf 1117024664621465768) (lf 3187075)) (node (lf 1482925) (lf 62128917192781) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 26941189365777) (lf 66526426882073) (lf 139104060407996) (lf 26941189365777)) (node (lf 11511025036863824265240) (lf 123709890863261) (lf 3457359) (lf 11511025036863824265240))) (node (node (lf 14161191059) (lf 15638143177) (lf 1941613) (lf 1179664)) (node (lf 3825606697) (lf 12470512451469814947858) (lf 68727597867093) (lf 126457662455886)) (node (lf 63225610002451) (lf 136903762043033) (lf 3293443) (lf 63225610002451)) (node (lf 11584834534455804051482) (lf 1843297) (lf 3244381) (lf 11584834534455804051482)))) (node (node (node (lf 2617319431) (lf 139100906021037) (lf 57731273482279) (lf 3391851)) (node (lf 12416393353) (lf 1679437) (lf 1974503) (lf 136349643374616)) (node (lf 102816082649227) (lf 14564368595) (lf 13872528070710125199448) (lf 138553498501216)) (node (lf 12416622771) (lf 120960977617098) (lf 3440943) (lf 12416622771))) (node (node (lf 1400971) (lf 56630687948871) (lf 62129454243881) (lf 3391859)) (node (lf 1286297) (lf 1504253957957607494) (lf 13577380161132188794928) (lf 113261912113206)) (node (lf 8707709976289488486540) (lf 12617996332616565440534) (lf 68727329366109) (lf 8707709976289488486540)) (node (lf 101717107957927) (lf 123709890978005) (lf 3522875) (lf 101717107957927))) (node (node (lf 1187857) (lf 5973286983) (lf 59930565173323) (lf 3441021)) (node (lf 56628540153895) (lf 123709085573321) (lf 134706483585203) (lf 1753174)) (node (lf 62125695688721) (lf 66526963769417) (lf 1056831) (lf 62125695688721)) (node (lf 136901614297257) (lf 9298167940976811344076) (lf 3359063) (lf 136901614297257))) (node (node (lf 810733705035423890) (lf 50033081294923) (lf 68726792478765) (lf 126453501706256)) (node (lf 11342766217) (lf 133605361361107) (lf 13724936103172250435636) (lf 136353267253326)) (node (lf 133602945179827) (lf 136904298930377) (lf 3449251) (lf 133602945179827)) (node (lf 103366643826858) (lf 12987084341976450662480) (lf 3440993) (lf 103366643826858)))) (node (node (node (lf 1630343) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3539307)) (node (lf 50029725442059) (lf 7315628109) (lf 1925327) (lf 113260167282716)) (node (lf 1053944579064422538) (lf 14832836821) (lf 13872528070709319761976) (lf 136354877866086)) (node (lf 12685090997) (lf 1810525) (lf 3162419) (lf 12685090997))) (node (node (lf 918820095555379338) (lf 12027736546106405347334) (lf 13282196226605859799080) (lf 3539315)) (node (lf 1843353) (lf 1695947) (lf 16175177905) (lf 126456051843126)) (node (lf 1360121175547961382) (lf 14430126278) (lf 14020102025498287898684) (lf 1360121175547961382)) (node (lf 12349530278) (lf 139103053766869) (lf 3227973) (lf 12349530278))) (node (node (lf 1225023082331250696) (lf 7047159881) (lf 1630362445917274154) (lf 3408255)) (node (lf 100616656707719) (lf 132506252353737) (lf 134156727763122) (lf 1917034)) (node (lf 1080961229026328720) (lf 123709622509781) (lf 8658067569) (lf 1080961229026328720)) (node (lf 833265998702641304) (lf 9298154428528259072156) (lf 3490135) (lf 833265998702641304))) (node (node (lf 47830433718291) (lf 58829174300683) (lf 13429788193594314162220) (lf 136349106503696)) (node (lf 12416524425) (lf 133605092909203) (lf 139104664576213) (lf 131955757547606)) (node (lf 133602945163411) (lf 9150593986187843240088) (lf 3383707) (lf 133602945163411)) (node (lf 12550815914) (lf 15101272273) (lf 3539297) (lf 12550815914)))) (node (node (node (lf 756688309946753158) (lf 178126521466952) (lf 128108608643271) (lf 3375473)) (node (lf 10404224881745549475850) (lf 14832771277) (lf 1695919) (lf 126454307012636)) (node (lf 7315267629) (lf 14832803989) (lf 136904835801273) (lf 138554169589866)) (node (lf 16443220149) (lf 53332555816989) (lf 3424567) (lf 16443220149))) (node (node (lf 1433745) (lf 118210990497927) (lf 136905372803273) (lf 3375481)) (node (lf 123155772539024) (lf 53331750412361) (lf 1085497268139327664) (lf 1523770)) (node (lf 11745452199) (lf 53332287348809) (lf 139104127525053) (lf 11745452199)) (node (lf 66524279136297) (lf 139103053766813) (lf 3162439) (lf 66524279136297))) (node (node (lf 3422740499) (lf 15638012103) (lf 130307900137643) (lf 3539327)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 66528306159701) (lf 2064508)) (node (lf 63225610018867) (lf 136904298930391) (lf 8657969249) (lf 63225610018867)) (node (lf 1116994424494424216) (lf 6510338127) (lf 3440987) (lf 1116994424494424216))) (node (node (lf 47832446984199) (lf 129207314784459) (lf 139104396091597) (lf 113259898847256)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 1135043461982863540) (lf 126458467762266)) (node (lf 1089971177462849682) (lf 51133398278171) (lf 3244315) (lf 1089971177462849682)) (node (lf 33539064438813) (lf 194620672491619) (lf 3342691) (lf 33539064438813))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 16242262243) (lf 3506535)) (node (lf 10330573028832560988168) (lf 1053962173398221003) (lf 1135037413930401964) (lf 128653061865496)) (node (lf 102816082665643) (lf 6241853525) (lf 66528305946681) (lf 128657893703776)) (node (lf 4094107701) (lf 12765570287405265141786) (lf 3309867) (lf 4094107701))) (node (node (lf 5033385995) (lf 1630279) (lf 1908841) (lf 3506545)) (node (lf 14832607389) (lf 52232104534087) (lf 13577380161132188991568) (lf 1425454)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 136904768684216) (lf 138555109113976)) (node (lf 11437260579666835947542) (lf 68725987057741) (lf 3391803) (lf 11437260579666835947542))) (node (node (lf 1695879) (lf 1035945575865442438) (lf 1080992019110232232) (lf 3375485)) (node (lf 12081004712) (lf 62128917192777) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 62125695688749) (lf 66526963769429) (lf 1139544861982818492) (lf 62125695688749)) (node (lf 101717107974297) (lf 139103322218653) (lf 3490127) (lf 101717107974297))) (node (node (lf 14161436819) (lf 15638012041) (lf 68727060930667) (lf 113259361976336)) (node (lf 7046832169) (lf 120410953392339) (lf 68727597867061) (lf 128656685744206)) (node (lf 11289668611578937106450) (lf 136904298930389) (lf 3326211) (lf 11289668611578937106450)) (node (lf 11584834534455803985946) (lf 106390194929471084095537232) (lf 3318163) (lf 11584834534455803985946)))) (node (node (node (lf 4764917767) (lf 139100906021021) (lf 57731273252903) (lf 3441003)) (node (lf 14564139161) (lf 7315497035) (lf 1974479) (lf 138548666662936)) (node (lf 129205167055019) (lf 14832804051) (lf 13872528070710125199416) (lf 128658296356966)) (node (lf 12685058227) (lf 14765744338) (lf 3457327) (lf 12685058227))) (node (node (lf 1663115) (lf 47834057990151) (lf 66527500754985) (lf 3424627)) (node (lf 1286289) (lf 1504253957890457670) (lf 13577380161131920359472) (lf 117659958689846)) (node (lf 1433647) (lf 118761685926086) (lf 14020102025498824900700) (lf 1433647)) (node (lf 101167352135846) (lf 123709890977997) (lf 3350935) (lf 101167352135846))) (node (node (lf 44533509398537) (lf 7047028807) (lf 59930564976683) (lf 3506557)) (node (lf 56628540203047) (lf 132506252353741) (lf 133605898215603) (lf 1785946)) (node (lf 62125695639569) (lf 53332287234073) (lf 778303) (lf 62125695639569)) (node (lf 136901614297241) (lf 8265136760400524181660) (lf 3408215) (lf 136901614297241))) (node (node (lf 954862087250813074) (lf 58829174317131) (lf 68727060930637) (lf 128652524994576)) (node (lf 15637749927) (lf 120410819158163) (lf 139104933028083) (lf 138552290541646)) (node (lf 133603213615283) (lf 123709622395033) (lf 3482023) (lf 133603213615283)) (node (lf 103366643826858) (lf 123709890961617) (lf 3473761) (lf 103366643826858)))) (node (node (node (lf 13356032135) (lf 4228341815) (lf 1612345848116068390) (lf 3244397)) (node (lf 50031738724379) (lf 14027432139) (lf 1925295) (lf 117658213859356)) (node (lf 1417261) (lf 16443449557) (lf 136905641238745) (lf 138553901154406)) (node (lf 12416622741) (lf 53332555817045) (lf 3309875) (lf 12416622741))) (node (node (lf 918828891648401546) (lf 118211393167559) (lf 136905372803303) (lf 3277173)) (node (lf 1843345) (lf 1695943) (lf 16175145169) (lf 131953610063926)) (node (lf 1360121175480811558) (lf 1777753) (lf 139104664527069) (lf 1360121175480811558)) (node (lf 12282380454) (lf 121510733455517) (lf 3260741) (lf 12282380454))) (node (node (lf 11879456905) (lf 5973286921) (lf 1630361895557480490) (lf 3441023)) (node (lf 127005875314855) (lf 123709085524113) (lf 133605831098546) (lf 1966192)) (node (lf 1080961229026295952) (lf 136903762043093) (lf 8658067553) (lf 1080961229026295952)) (node (lf 1116994424628740264) (lf 9298167940976408625308) (lf 3539287) (lf 1116994424628740264))) (node (node (lf 47830433718279) (lf 58829979607051) (lf 139104396091627) (lf 138548129792016)) (node (lf 15637881001) (lf 133605361344659) (lf 139104664576181) (lf 136353804124246)) (node (lf 133603213598867) (lf 9150593986187843141784) (lf 3490065) (lf 133603213598867)) (node (lf 1548349) (lf 123709823844560) (lf 3228003) (lf 1548349)))) (node (node (node (lf 900812294115631238) (lf 1679561) (lf 15638257863) (lf 3408241)) (node (lf 1286173) (lf 15906513101) (lf 1080992568866095278) (lf 128653330300956)) (node (lf 11879686315) (lf 16443416725) (lf 136905574121688) (lf 133057014022256)) (node (lf 1499191) (lf 51133398294557) (lf 3473719) (lf 1499191))) (node (node (lf 1695889) (lf 127008023109831) (lf 136905372803241) (lf 3408249)) (node (lf 160532187676712) (lf 62128917192783) (lf 1990771) (lf 113262180548666)) (node (lf 1433771) (lf 66526963769431) (lf 139104597410012) (lf 1433771)) (node (lf 66524279136281) (lf 139103322218709) (lf 3359055) (lf 66524279136281))) (node (node (lf 3422773267) (lf 13490512009) (lf 15772442795) (lf 83572547584016)) (node (lf 1035923583082487942) (lf 1728595) (lf 66528306159669) (lf 117661569302606)) (node (lf 63225878454323) (lf 123709622509721) (lf 3162371) (lf 63225878454323)) (node (lf 1531963) (lf 6376087639) (lf 3473755) (lf 1531963))) (node (node (lf 1253401) (lf 120410282221707) (lf 139104396091565) (lf 117657945423896)) (node (lf 32438747488267) (lf 1089990970819895442) (lf 1117027414004367540) (lf 131956025983066)) (node (lf 1089973376486105234) (lf 51133398212635) (lf 3178789) (lf 1089973376486105234)) (node (lf 68723570860077) (lf 194621209362531) (lf 3359079) (lf 68723570860077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9a394c2f1065d 0xaa2395c665029a 0x892396c2bf07ba 0x194c2ff472f84c2) (w 0x1cce1a886848e63 0x1c8438483510d11 0x1c5439987048d13 0x1cce32186408e2b)) (q (w 0x1cd632086430c41 0x16221b1c3630449 0x190c2f647378ca6 0x1cee1f686410e73) (w 0x10a4286473d8a22 0x1d0632d85508e7f 0x19442a847438ae2 0x1d1e31e87458aea))) (q (q (w 0x17a23a4c6530c79 0x194c328474b8ca6 0xfb43a6c5510bd2 0x1d46398863c8e9f) (w 0x19b22d2c6530b49 0x160a3a9c7110592 0x87405f85b90bce 0x1d5e3a385108eab)) (q (w 0x1064302c56f0c09 0x1d6e07581b28eb3 0x16623aec7470e7d 0x2b434b47498e92) (w 0x1d7e01780088d2f 0x19443b0c6530c39 0x10a42a884af0ec7 0x1d9e14183908ecb)))) (q (q (q (w 0x11cc2da863b0c2d 0x17cc2bb4769843a 0x4c23b5c6270aef 0x3e40f9476d819e) (w 0x1dc60b981b28edf 0x197239bc7370c39 0x1a9a3b9c5510ae6 0xcc436647758432)) (q (w 0x1de619b833f0eef 0x1bc23bdc3330d99 0x4ca3bec3d907b6 0xe7434b477f8202) (w 0xcfc1a886f10cfe 0x2234bc3ed07d6 0x19142ca46f182ee 0x1e060cc85028b2b))) (q (q (w 0x154c27381fb0a61 0x52c21984a88f07 0x96413083328f0b 0x5c11d80de8f0f) (w 0x129c3b085fe8f13 0x154c2338429082e 0x145439a84a88bff 0x1e2e2a984670852)) (q (w 0x5e2211c4230665 0x4942a0478d831a 0xec436e478f8242 0x149a3c8c6cf0da2) (w 0x13bc26a479386ca 0x1b7410786bc8f2b 0x192432585ea8f2f 0x1e6e2f985f08f33))))) (q (q (q (q (w 0x171a3cec6250b89 0x16462c885c78be6 0x17622cec56d0b39 0x1e862f4879f8ca6) (w 0x1e8e2f085710b55 0x15423d2c79f0c8d 0x1dcc2d046578cae 0xf0c1df82248ee7)) (q (w 0x1ea614186ca8f4f 0x163a1acc35906c5 0x10c00443638ade 0x1b441ed86cc8f57) (w 0x1ebe24e86a68f5b 0xb2c11247b18d96 0x16623dac6cb0f67 0x190c2e845998ca6))) (q (q (w 0x173632985cc8f6f 0x1ee625785730c51 0x15442c786250cb1 0x164a3ddc1350b1f) (w 0x1efe09a87bd8ae6 0x1edc2e147c18bae 0x1f16156832b0f87 0x17a23e3c3b90449)) (q (w 0x192c32447c98b9a 0x1f360e781b28f97 0x15c62b885f107d5 0x16123e7c5b30439) (w 0x148a2b4c0bf0ad2 0xb40fa458589de 0x1f4e08680088fa3 0x1b2a3eac2f30661)))) (q (q (q (w 0x86c35347d78f56 0x1b2c35580490fb3 0x1f7627784d28fb7 0x17a43efc6530b7d) (w 0x176a3f1c2ad0fc3 0x1f962e785db8c96 0xfda3f3c5530db5 0x10f43d38225059e)) (q (w 0x148c29387e989f2 0x1fb6277851e8fd7 0x1b6a3f7c5590db5 0x174a3f8c6d10ab6) (w 0x1fd620b87f38c0a 0x66c18e80a900e1 0xc7632185c28153 0x1fde38982e30df9))) (q (q (w 0x1b2a3fcc429082d 0x1c23e2c6cd0f8a 0xbac19840718322 0x196e2f9865a8323) (w 0x188a3fdc1710365 0xe8c37d456f8ade 0x182a311c69b0e1a 0x1cd428a460b8ca6)) (q (w 0x76c06181d88e1b 0x76e321862e83b3 0x852329c6530c55 0x3140eb4735832a) (w 0xa6414547fd8182 0x1243ffc38f0726 0x200e31e85149003 0x1904299856d0c99)))))) (q (q (q (q (q (w 0x6340ca81f08c83 0x18fe3e5863e8c9b 0x7d4402c1210225 0x19142af480783e2) (w 0x2fc000857f1013 0x203607d81031017 0x18b2407c4dd0a21 0x40409b48118c96)) (q (w 0x205606484189027 0x1806316864b0c01 0x20d7c159035d 0x187a2afc5610abe) (w 0x136c26345618f96 0x6a43a485148c3f 0x205e325858a8e93 0xc3c1eb48198b4e))) (q (q (w 0x20760fb876e9037 0x16b240fc0cf0351 0x136c29945738ae6 0x208606784188b5b) (w 0x12ba401c4291005 0x1452411c2c9029a 0x1d842df48258852 0x1d8626c853e8b7f)) (q (w 0x1f1a386c70d095d 0x209e1c587c7876a 0x18b2414c31709fd 0x11943b0462d902e) (w 0x189430847618986 0x14fa416c5a91057 0x13fa417c545033a 0x20c62a2853f033a)))) (q (q (q (w 0x79a419c10108a9 0x20b60808455105a 0x166c41ac64b0c19 0x20e626c8540906f) (w 0x151241dc31105f9 0x190c307483d88ca 0x130c228862f8c5e 0x130c3178456907f)) (q (w 0x210e2b981e29083 0x183239bc7370265 0x33c0d24817902e 0x211e18d8544908b) (w 0x172e2d986450b95 0x14d2424c54b1049 0x19c3ad484b88ce 0x12641c980e101be))) (q (q (w 0xf8c36580490fae 0x213636683df0d9e 0x2132427c4270a3d 0x1b341f186cb008e) (w 0x214628184d2909b 0x382429c1bf0db5 0x1b2a42ac49d0932 0x213436683e3056a)) (q (w 0x65c18c8072909b 0x96c122419780d2 0xcd442cc33110af 0x12c17980db10b7) (w 0x1b3c01780b70012 0x217642686cb07c2 0x217242fc2b30669 0xbcc42f485d856a))))) (q (q (q (q (w 0x1b3c36582830012 0x1b4242fc3d907ba 0x4c426885f10ba 0x115c153841890bb) (w 0x15ac2b6860d0c06 0x40409b858b0b1a 0x118a153c54f07f6 0x1e2401680c10912)) (q (w 0x2420281410916 0xbc411283330846 0xc3c1d783f105e6 0x1e261c883930762) (w 0x108a42fc2f10725 0x12b2430c39107e2 0x2184369486388ce 0x1b5406486a7054e))) (q (q (w 0x1b641ee86d10f12 0xf84367801310be 0xcc2153c84d10ba 0x8521c6c38d07e2) (w 0x5a41d880df0182 0x7d40f9839110c2 0xb402082a70d7a 0x2c41c682f30012)) (q (w 0xf741f086d10d9e 0xa9e009885d109a 0xcd21c6c6430c05 0x213415386cb056e) (w 0x1d6e3ad80de8c87 0x37a3c4c17f0365 0x19c0d980eb0932 0x4c32187d70092)))) (q (q (q (w 0x1ed2153c2a70d96 0xe42321c6cb059a 0xebc11247b5875e 0x21861d7838a90bb) (w 0xcd2432c2010d25 0xc541124867802e 0x21ae1c986ce90d3 0xa9c436c49d01c1)) (q (w 0x21aa437c0130932 0x21ae43786cb07c2 0x1f5e36580470fad 0x2154437c0170665) (w 0xd5436783e10d96 0x21ac153884d05ce 0x1264009886c90e3 0xcca436c2a70d96))) (q (q (w 0x10407088738476 0x241d7822506b6 0xbcc43882a70722 0x21ac43683e10d9e) (w 0x1ed411240e1909a 0xf84367887106b6 0x5c199884d10da 0x1f5a070c84d01c2)) (q (w 0xf74436c6cf05e6 0x21ac07086d107b2 0x147c36d40e1909a 0x2162435c4d909b6) (w 0xbc00482f30566 0xa641c74871802e 0xcc41aa822510eb 0x1b3c17988710476))))))) (q (q (q (q (q (q (w 0x241ee83e10da2 0x5c159802f0d96 0xcd2438c0e1109a 0x2136438884d05e6) (w 0x1b3c1f088550d95 0xbc00482a7109a 0x1b3a070c01301c2 0x9ec13e86cb07c2)) (q (w 0xd541ad822484f7 0x21360938210854f 0x6fc42ac1b50d55 0x123c36b48718372) (w 0xa5c12c822490ef 0x89243cc3f70666 0x5640db487b86da 0x21b61ec886c90fb))) (q (q (w 0x109c161872b0e19 0x152c24684250dae 0x772386c66501c2 0x6d410a887f8182) (w 0x63c414817d0a7e 0x40435e81f503e6 0x14fc36e482981f2 0x20a442084d909b6)) (q (w 0x21c438686d307f6 0x1b5420386a70162 0x19ec36d803b008a 0x1b64004829b04f6) (w 0xcdc153835f06ba 0xb7c17882f30712 0x9ac07083350666 0x1b3c1ee86d1005e)))) (q (q (q (w 0x1b2c1f186cd07c2 0x21d4153427b856a 0x5400482f30662 0xf74368802f04f6) (w 0xf8c36683e10d9e 0xcca13dc2b50d96 0x9ec1c842b5854e 0x20a608086bc8e1b)) (q (w 0x210623184930809 0x1d4420a48818daa 0x6fc06784291092 0x1aac1fd867b0db6) (w 0x1b5419b835f06ba 0x12541fb81b70dae 0x1b6424c86d3091e 0x19c17582f50c86))) (q (q (w 0x12435387d701c2 0xf7c36683d90da2 0x1c3436783e10d96 0x1b3c1ef86cd066a) (w 0xfc39542eb8e1a 0x1b6c36e88710f16 0xd7c1ae83c30cf6 0xcdc43686d1054e)) (q (w 0xcd419986d70daa 0x1b4c24e848f092a 0xbac07086cb0932 0x1b3c1d782b486bf) (w 0xd7c1ee83e10da2 0x8cc40642b585d6 0x114c20c842d09c6 0x183430184a90a5e))))) (q (q (q (q (w 0x15ac2b6861d0c8e 0x16242c5858d0aea 0x1aac1fd80cf026a 0x19c17b81b70db2) (w 0x1b541c984670e56 0x125402c86d30dae 0x1f5c01f8499091e 0x1b3c3c8849d0f5e)) (q (w 0xf8c1ef83db0d96 0xbac1ca82b50d9a 0x9ec070854f0a96 0x149c0cc8500856b) (w 0xb400442eb8a3e 0x7c40f9801500ce 0x7dc10086bd0726 0x1b341f187d686bf))) (q (q (w 0xe4a2b5c2f105ee 0x1f44004456d84f6 0x1b340b182f30d7a 0x131c0ac81b70d56) (w 0xf8c32385750c56 0xadc43586cb0a66 0xb7c2b586d9002a 0x96c12e835f0ada)) (q (w 0xeb41d78693044a 0x152c1ca87910766 0xf9415a827b01c2 0x1b3c13d83910d9e) (w 0xd7e1d6885c81c3 0xf8436582b70569 0x7c435e40e181c2 0x55c0608154856b)))) (q (q (q (w 0x55e1c886ce82ab 0x1b3c13d886d0725 0x1eb436883dd07b2 0xfec36a40e181c2) (w 0x3c40ea427b8da6 0xece3b08450875b 0x109c2a5c4d90a3d 0x15b60c681d48ad7)) (q (w 0x147c29180f7088d 0x183641584548b13 0x164a166c2cd0f65 0x3ac06f45938f72) (w 0x1c363ad81b68c57 0x15d62ba86470a69 0x87400088090b65 0x1d4624b84028b67))) (q (q (w 0x67428147618936 0xb54112478b8a76 0x1ece0b981b68f5b 0x14fa3dcc17303e9) (w 0x12cc1128809862e 0x110c28f4849859e 0x21ae2ab86dc90bb 0xf4a436c25b0485)) (q (w 0xfb21e8c3d10446 0x17cc31343d38592 0x221607580c69107 0xe42443c2f10661) (w 0x222e1dc888984fa 0x1342446c3590665 0xec42a1488f8636 0x110c1b0851e9123)))))) (q (q (q (q (q (w 0x147c07b85229127 0x21d643a8392912b 0x6ca44bc17309ad 0x136c3ab416b82d6) (w 0x226e3a683e89133 0xe0444ec5db0ca9 0x9cc2d9489f8aa2 0xd74198426d84da)) (q (w 0x228e09580c69143 0x148c44a853f032a 0x64c26684fe914b 0x121e1508486914f) (w 0x78622b81e10991 0x15d61c085750bb1 0xfb22ecc46708a1 0x8923e4c32b0f92))) (q (q (w 0x21ea1b4c36f06d2 0xb3c3d6436f86ce 0x184431285de859f 0x9c422b83810c23) (w 0x64c0ce81ee8f5b 0xd4439d851490f7 0x8fc19a473b8852 0x195632a85509153)) (q (w 0x22ae1c187a107d1 0x178426185f30c65 0x1d0e3a185e0915b 0x134a441c8830be1) (w 0xb1c25348af82e6 0x1dcc0d348b18856 0x196632c85508ee7 0xabc2e2c5c50c4a)))) (q (q (q (w 0x174439c83e88c4b 0x1ce615f84a68ba3 0xfb2459c1110f71 0xe5444d48b5857a) (w 0x154432d85d4916f 0x22e61d4889a8cb7 0x1924325c64b0ca9 0x226a45dc52f0c93)) (q (w 0x16ec10e48bd8736 0x19443a583e68b77 0x17562f985d48ca3 0x19723a5c1110de1) (w 0x7a62a881e90ae6 0x14d22d0c5b10b41 0x17c62f885f30c9e 0xfda327c35d0b11))) (q (q (w 0x1e841f548bf86ba 0x6260c484ea9183 0x13ae150829f07ed 0x104a3b1c7630aa1) (w 0x5b426948c38852 0x22942a148c589e6 0x16d62da821c914b 0x79c2d3c64b0b4d)) (q (w 0x231e0ce81f08c97 0x147a464c1eb02f1 0xc4428f48cb886e 0x233e277853e919b) (w 0x2182468c51b0365 0x3bc223486184fa 0x16e62dc821c91a7 0x134426b81930a05))))) (q (q (q (q (w 0x47608e87688a07 0xfaa328c6510aa1 0x8723b4c2ab0fc2 0x1f8c1f645cb8b96) (w 0x17862f985e08fc7 0xcc22d3c5a703c9 0xc7430145f386aa 0x180e1df853e863b)) (q (w 0x1d341f548d589ea 0x154444e838291af 0x23663d3853e913b 0xab246dc22d0551) (w 0x18c03848dd844e 0x1e2e18d878a80e3 0x1e1239fc5590e7d 0x15741e947858ab2))) (q (q (w 0x1a5e3be869687a7 0x21223bec3db0f91 0xf6445e43ef87de 0x21261ec88aa8f93) (w 0x1f1239dc55b0e75 0x159400047c581c2 0x159e2b380008acb 0x2fa000c5630001)) (q (w 0x160405f45638afe 0x2fe2c180be8aff 0x154210ec5b70439 0x16c42bc45518cba) (w 0x15ee2d8857a8af3 0x17da2c0c6450b79 0x18ec00045838c76 0x16c631d85b48003)))) (q (q (q (w 0x15fa2dac61b0bf1 0x186c10e457f8c36 0x15962f38564843b 0x159a2dbc5e70b71) (w 0xc4445345678b5e 0x16e62ad86968b5f 0x1f221f7c2d507dd 0x48406345bd8aae)) (q (w 0x17de13888da8bcf 0x9122fcc5db0b81 0x4c0db461b802a 0xbec03384d28c77) (w 0x94e12987548c8b 0x85232ec0050e19 0x3ac0ee46978242 0x201640281f08f93))) (q (q (w 0x12b2453c007100d 0x9fc1c848ab8ec6 0x22f63e182ae84ff 0x135a447c30f111d) (w 0x121246dc4d30622 0x180c46fc5430256 0x14d43d283848c07 0x1e9610083a3012e)) (q (w 0x129a465c4f11195 0xfe426b48e18ec6 0x159e2b385fc91c7 0x44a2e2c5c50555) (w 0xb7c26a48e5805a 0x238a474c15911cf 0xe12471c15905be 0x119c45547438e86)))))))) (q (q (q (q (q (q (q (w 0x23ae16f838e9157 0x20160b988050f71 0x22fc17882970715 0xbd419a48ed875e) (w 0x23c6120833491df 0x170a465c3671195 0xe02479c4c303b6 0x178431348f58bf2)) (q (w 0x15d2313c4a70702 0x181a2bac46704e2 0x8b420983810bc2 0x1e7415748f784e2) (w 0x23ee03c832891f3 0x1822320c6410a21 0x204426146098b6e 0x114441585d291fb))) (q (q (w 0x9c411683fb064e 0x11bc3aa48ff85c6 0x119c253490188e2 0x233625b88cc9207) (w 0x6540634905871e 0x237e46f853e920f 0x13e429f490989f2 0x243616f83309217)) (q (w 0x7c232ec0670cb9 0x76c2ee490f82b2 0x22b645683809223 0x227a489c0150669) (w 0x172c172489f84e2 0x172e15f865085cb 0xf261e483cb0449 0x1862328c2e90661)))) (q (q (q (w 0xc5440446198ad2 0x54c0a880c69013 0x2456404883082a7 0xcca48bc4670a5d) (w 0x62428a4919844e 0x13d417484d08313 0x6260c4850c85d3 0xa2a27bc4f709a5)) (q (w 0x59a48dc02f0536 0x17941d541a38346 0xbcc00443ab8b62 0x12bc14a811c8b63) (w 0xfa22f2c429094e 0x245a3ccc5330f32 0xa141c8491d89b6 0x24860388090923f))) (q (q (w 0x248e0fa820d0225 0xcca492c7810365 0x63c0be42418482 0x24a60fa81f3124f) (w 0xc9a1d7c3af1111 0x19c4534889845a 0x129a495c2fd114f 0xb7c263446f88de)) (q (w 0xe42497c159125b 0xbf400389318516 0x5cc0d84933871e 0x24de10680c6926b) (w 0xede1dd83b70449 0x12b249cc23d0665 0x17c41f5493b8b7e 0x14fa2f8c3a90402))))) (q (q (q (q (w 0x9ac1d9493d88fa 0xece1c7839105be 0x6dc0da818d02fd 0x6e419b8522927f) (w 0x237646e83329283 0x250e1b083570449 0xdae1b9836b0449 0x1cba4a2c31b05d5)) (q (w 0xbaa397c315053a 0x31a4a3c221087a 0x6e40d7494983a6 0x11ec1068544835f) (w 0x13ec10485429297 0x195c0ed84c2929b 0x6da4a8c3fb129f 0x15ac253495382e2))) (q (q (w 0x1f2c2f7856f0a5e 0x67428049558bd6 0x255e0e680c6833b 0x10ec4acc1cd0a4d) (w 0x2576078852692b7 0x140622380c30a01 0x22224aac95507d5 0x196e32d888985c6)) (q (w 0x7ba468c8d109a5 0x12f24afc1730216 0x150a0a8c48102a2 0xa6c1c549618256) (w 0xee446749638542 0xbc44b1894292cb 0x25a614e822492cf 0x240a4b5c17303e1)))) (q (q (q (w 0x259c4b24903857e 0x11fc2a049659286 0x89423e88ce92cf 0x25be17687c712db) (w 0x1622322c64509a1 0x23ea4b8c22109f2 0x242411248fb8682 0x1f1c48582249213)) (q (w 0x25ce44184ac9217 0x8d24bac3b70721 0x8d61948327001e 0x20c211fc23f0665) (w 0xcd24bbc22508f2 0x8841e7497985be 0x10bc066841492f7 0x16dc31c84e8819b))) (q (q (w 0x62e0c58309085f 0x13424bec2f50661 0x62c297497f89e2 0x100c322418b8a6a) (w 0x260e201888e9303 0x14524c2c17703e9 0x10e428f47478e8e 0x26262db8638930f)) (q (w 0xbfa177c2ef071d 0x11f4418498b861a 0x220c257498d8446 0x263e16483d31107) (w 0xc9a4c8c2e30651 0x1bc40f8499385c6 0x200e3a28802932b 0x1f961c087e50659)))))) (q (q (q (q (q (w 0xdba3d1c7a303cd 0x1e9c4bb47b58f6a 0x265e29b851e92ef 0x17da4ccc4fb0a45) (w 0x184a4cdc27111ea 0x23f42e7499d8b8e 0x267e2d081a891fb 0xf4a4d0c30d071d)) (q (w 0x1e624b9c2c912e6 0x6840b349a38752 0xff426184c505c2 0x15a42b185fd0b2a) (w 0x80421984311202 0x143439f82050406 0x14cc48e852f0a22 0x17a4329854d09b6))) (q (q (w 0x17b439985eb0f96 0x68604b838282cf 0xe3a101c3a90b59 0x1d341e94205916e) (w 0xcd4159839285c3 0x43c0fa43fd85e6 0x10ce10085348863 0xf061e283c10449)) (q (w 0x14460f9818f03e9 0x13422b1c39d1091 0x7ca18bc317061a 0xc3417d4595841e) (w 0x1d360c785428bd7 0x1e861f487a10701 0x22de11688bd1111 0xdda45ec7e10555)))) (q (q (q (w 0x6221bac3750442 0x5dc0f841899312 0x49c094854486ef 0x5bc27984d29203) (w 0x2626137845482df 0x9a24d2c0150665 0xe4c14582b30562 0xac61c787c70772)) (q (w 0xe3a159c7c7071d 0x147a4d3c225062a 0x14042c44945928a 0x1804261450185d6) (w 0x14924d5c4191353 0x64c0be452589b2 0x187423284ac935b 0x26c63de8132935f))) (q (q (w 0x1cda2c9c5930269 0xb6a39bc8630202 0x63c10a49b3852e 0x26de4c58332936b) (w 0xe4c1c8830f12d1 0x26e6236853092d3 0x24a24ddc2f310b5 0x96c4d349bd821a)) (q (w 0x269e19a833110ea 0x12224dfc81903cd 0x20640f144898542 0x205e40b84549383) (w 0x1e224e1c23b0449 0x24fc06f80c301d6 0x344065880a8f13 0xf3a405c4170197))))) (q (q (q (q (w 0x27162a185410542 0x224e3c163098d 0x204426349c98506 0x27363de81309397) (w 0xcca4e7c1630349 0x7524e8c26504ba 0x274e2918895032a 0x215a0cec53b0339)) (q (w 0x215e19a8331002a 0x9f41c882a108c5 0x27064e0813684fb 0x150248cc3371231) (w 0x7cc0f8845b0b5e 0x275e26d850e93ab 0xe42491c92303e1 0x27661c982fd061e))) (q (q (w 0x18fc29842838506 0x276e06787048c7f 0x190626d83510c81 0x85c0ad81fb03c5) (w 0x7ee241854482b7 0x277608083fb08a5 0x22ba43ec0c910f9 0x232423149df89de)) (q (w 0x14fc2a08299031e 0x7ac23148c988f2 0xe2629f85410712 0x116c1c8853d03e5) (w 0x14843c6838908b2 0x8944a182650c8a 0x134c26880671192 0x15021c4c31709de)))) (q (q (q (w 0x634063847b041a 0xe2429188950f1a 0x13bc26984d100ce 0x116611682ac8713) (w 0x4da22dc2c3095d 0xd74368458f8b1e 0x1f663ec86aa9193 0x1aca4f0c5bd0d9d)) (q (w 0x22f41f649db93b6 0x1c8c45c86a0917b 0x211642286a693c7 0x1ce24f2c0f10a41) (w 0x210c2a847398aba 0xe7446083849087 0x161a460c54f0a9a 0xaaa082c1050aca))) (q (q (w 0x1e6c31945878bf2 0x150418d84fe93cf 0x153431f850e93d3 0x27ae08380c68c7f) (w 0x18fa4f6c0d9036d 0x1e0231fc4670852 0x1b643c0c4d311b6 0x27c6022800893df)) (q (w 0x84e3d980ad0425 0x2d432382030da1 0x6dc0ac84c50ca6 0x80e26d81f70a9a) (w 0x86435e820b0d26 0x18fc36b84910d4e 0x84c36c84db07f6 0x1b6c0fb86d30a56))))))) (q (q (q (q (q (q (w 0x4c06f4213818e 0x136c31f86d70922 0x84c0d687810db2 0x1b4c29581b90396) (w 0x6540fb844b0806 0x2b410a42138db6 0x65429582130ffa 0x23c1d489548427)) (q (w 0x2d416184670da2 0x1f6c24886650dae 0x1af41058693007a 0x1f6435580c7042e) (w 0x65410981cf03a6 0x1af2109c54f0a9a 0x1aac10b863f83e6 0x1af43ec89eb0ffb))) (q (q (w 0x1ff24aac6ab042e 0x1ff63ec8213027e 0x23024f9c21303e1 0x27c2460c2710582) (w 0x124436b49f58082 0x194c31e850f0852 0x1b6426d83fb098a 0x6e42a6815902ea)) (q (w 0x1ff40e786db0da6 0x1af410c86a7036e 0xfaa4fbc7fd12a6 0x199436883a90582) (w 0x2b405980b50d26 0x1314319879b0fae 0x1ecc36c84db07f6 0x27d435382190d7a)))) (q (q (q (w 0x6dc0ac854f0a9a 0x1ff40e786db13ee 0x6b43c047fd8da6 0x136c36c85050a56) (w 0x75c0c6878093ef 0x14ac26d86d913ee 0x1ff4075844b0806 0x27cc35e49f78a0a)) (q (w 0x1aac0eb8217031a 0x27ce28287fd01d6 0x26ae11682e31355 0xe6c4fcc0b50da1) (w 0x21624fdc54f115a 0xb7c42cc33510ce 0xfec4d586cd13f6 0x9c415280c90da6))) (q (q (w 0x1b4404b88c090cf 0x2cc05a86930cca 0x219c4f748c1815a 0x1ff44f981ad0a0a) (w 0x14ac225840313ee 0x4c02480de90cf 0x3ac43386cb1357 0xcfc36648678ffa)) (q (w 0xbcc4d1c9a313f7 0x1a4c36880690402 0x2b405a80890d7a 0x37c09d89f503da) (w 0x6b443386cf0026 0x153c2a689f713e6 0x2263fe80eb0426 0x1b6c0e781d112a9))))) (q (q (q (q (w 0x84c3fe80eb0112 0x6340ca82b48113 0x75e35581d7042e 0x1af40fa812103e1) (w 0x36c06386a70432 0x3ac0eb81c7035a 0x7d4033839283af 0xaac13582710d9e)) (q (w 0xb041f585e90fbe 0xea43ed813b13ea 0x1af434986650da2 0x85c05680b3016a) (w 0x153c2a687d90d56 0xb0413887688427 0x75a3b4c54f0a9a 0x75e0448213039e))) (q (q (w 0x1af2109c4990d95 0x126c35347758eea 0x1cd2433c2190ffb 0x19c0fa81f1020e) (w 0x1ecc17e473593ea 0x1f6402588a70482 0xe4c1c8830f0e6a 0x5cc46e82fc8e6b)) (q (w 0x10418781f50fb2 0xe4c1c88007005a 0x9ac43386bd0e6a 0x1f7c3b482ab0d9e) (w 0xa9416083eb0bd2 0x199436883a90426 0x2cc05a808f0d26 0x14ac2a7854d015a)))) (q (q (q (w 0x2260eb80890896 0x7d20ebc9f50fb1 0xccc4d14735835a 0x5405a808f0da2) (w 0x1a4c0fb854f0a9a 0x1b6426d81f30416 0x1cd40e786db0f66 0x31c04486d50216)) (q (w 0x1af43ec81cb038e 0x80a433c6a70432 0x24017846307f2 0x82c095869310ce) (w 0x6dc36c817103e6 0x1b6c08587350f66 0x73c0e586bd018e 0x1a9c3ec8219038e))) (q (q (w 0x1b32101c0890daa 0x80a433c6d3045a 0x22604486d5092e 0x7ba101c4970da9) (w 0x27a44a54955832a 0x7bc0b9820d08f6 0x1af4063810b041a 0x8640e381cf0396)) (q (w 0x1b7424b86a70fb2 0x135c36c41c78112 0x268e10681f283df 0x1f624f4c30f05f5) (w 0x13fa4f9c171027e 0x1e3c0928847908e 0x5f40e781cb018e 0x1b740f981f113e6)))))) (q (q (q (q (q (w 0x124424249f38112 0x150c2a081130542 0x6340f849f78f1e 0xe744cd49f393e6) (w 0xac436686cf05c6 0x1b44047885b0586 0xf405a80670cca 0x7d40be80450082)) (q (w 0x1b640e386d50a9e 0x3dc0ef87970d26 0x4bc3d8849d01ea 0x124436b849b0da6) (w 0x83406381cb0fb2 0x27cc0ca80890dba 0x31c0e587d9027e 0x1b744f98195041a))) (q (q (w 0xb440249f38112 0x75a402c13f0fb2 0x71c40289850f72 0x258429f480593e6) (w 0x6dc03382b092c3 0x1044fa81410d9e 0x1114047808d1182 0x73c0e5849b0922)) (q (w 0x86435586a70f62 0x1b5440286bd042e 0x22604486dd038e 0x2360fa810b114d) (w 0x101a0e3c39d0ed1 0x2552158c4250926 0x211c27e4805831a 0xb0416486e889fb)))) (q (q (q (w 0xe6c1ce86a48dd3 0x211e47888568d4b 0x230605e835d03b9 0x215c4aac0db0095) (w 0x26ae45489aa93e7 0x1e924fec76109a5 0x15342b147a584e2 0x27fe4e8851e8ac7)) (q (w 0x153c2a682c10fc5 0x280601e86648fc7 0x215c0338141036d 0x10400480490936) (w 0x1143ba4a038eea 0x146c2684a039406 0x85c3554a058662 0x1f8a503c6bd042f))) (q (q (w 0xcc419a8337044e 0x282e3ef82aa9413 0x17f62b485fd07fd 0x216a506c2710551) (w 0x280c5034a0f85ea 0x65e0cb83309423 0x11400482f31001 0x177a400c10f021a)) (q (w 0x23e61c0822711f2 0x28263ed8a090da1 0x284e00289f312a5 0x284c0ec835d1411) (w 0x104500804d0662 0x2244fa8a110092 0x280603381f483b3 0x284409f89f503b2))))) (q (q (q (q (w 0x1f6439a8a1083b3 0x22fc05e473583b2 0x123406382dd0416 0x28263ec8089039a) (w 0x1b6436d839b0c81 0x19ec36786d10f2e 0x2240dc854d017a 0xb72320c1f703be)) (q (w 0x282432083f7091a 0x2401c8043048a 0xc341878333002a 0x1ecc17f82210446) (w 0x6dc508818d12a6 0x20c2504c1d90fb2 0x126424983911236 0x77406082150762))) (q (q (w 0x83420f82ea9237 0x7341ae80c70666 0x6dc0c687b31236 0x186a48dc7d90112) (w 0x83417582b704ba 0x7341ae80c70666 0x1f640db818d0f66 0x284e14d82a68c37)) (q (w 0xec41c8883110f2 0x186c0ee80c1042a 0x6343d980b11236 0x186e3ec8089036e) (w 0xe443cc03b0011 0x1f5c16088bc9237 0x153c2a686650da2 0x279e4f384c6917b)))) (q (q (q (w 0x5419983371179 0xe44135802f0012 0xb9c30d80bd014e 0x2244a9891b1412) (w 0x186e0ec87d91422 0x2f4320820b12ad 0xaba320c7d90112 0x9c40a682c31276)) (q (w 0x1b543eb86a70dae 0x20c423286650d9e 0x12340608493042a 0xd541ae83f11182) (w 0xe4c12286410162 0x54004802f0086 0xcc419a822704b6 0x153c2a6891b0c36))) (q (q (w 0x63450889530f66 0x7643ec8089036e 0x544db88468c37 0x186c0f94641808e) (w 0x1b5a39aca110e6a 0x5400448478916 0x24ee19a88bd805a 0x3ac4d580af13e5)) (q (w 0x1c0b88953032e 0x31a0cbc93b000a 0x5c4046893b8c9a 0x65c4a980eb0fb2) (w 0x28440ec87d90e6a 0xedc055408d8112 0x31c46083610246 0x279a1dbc08903ba))))))))) (q (q (q (q (q (q (q (q (w 0x1b7436d83e909b6 0x153c2a686d10db2 0xdc0558395077a 0xcdc0588379043e) (w 0x26ae1d782a6806f 0x7340898037017a 0x63403783b70182 0x6dc30d82ff02b2)) (q (w 0xccc009830d0f66 0xb448d88bd0012 0x1f6439a819705be 0x2340448a1103b2) (w 0x2360be81f0806f 0x65e2a788f5055d 0x1c0a046c64d0119 0x76635286990752))) (q (q (w 0xede33b84db0ce5 0x186e245848d0805 0x150234cc17d03e9 0x17444c846a589de) (w 0x1c0e15084848ba3 0x1b6239ac4d911cd 0x8841ea48bd89aa 0x76431143d5843e)) (q (w 0x150438185428c47 0x239e1a889728e07 0xb4616882d70449 0x1484291826511a5) (w 0x61c148825285af 0x14bc253811b01ca 0x46e2aa84a90a62 0xfaa0c3c22305b5)))) (q (q (q (w 0x10a42544253857e 0xc9c3e182a88523 0x60c02e81a28a5f 0x60e21e84bc80bb) (w 0x68e1f082710b89 0x171625e848d0891 0x234e27d82090a81 0xe1247ac2cf07ed)) (q (w 0xb64112497384e2 0xc7618e8412936f 0x9124d4c9a90825 0x279e17f8333000a) (w 0x23862aa846711c1 0x4d24f9c10108a5 0x10e41124a098b22 0x21ae43586d09423))) (q (q (w 0x1d661fd87590cb1 0x1d0e10c80970e85 0x285635d83450cf1 0x1a0e19f83450d05) (w 0x1a0c34683410e15 0x1bcc1a8867e8d1b 0x1334033817e8cff 0x180426446f38326)) (q (w 0x1b3c1fd82e30826 0x8b424b87ff0daa 0x5d403386d90d96 0x27d402481b702b2) (w 0x109c36686d30082 0x88c16e46018936 0xbac1fb870b8442 0x23cc2fb4a17928a))))) (q (q (q (q (w 0x28661fd854f05c6 0xfcc1c882971265 0x286c3c883f69437 0x14ac27c8a190d9e) (w 0x1ec436b82c3142e 0x125c36a849d0922 0x2dc33282190db2 0x147c24d86d309b2)) (q (w 0xab250cc6cd0da2 0x119c29886470fbe 0x1b5436b822d0586 0x153424b84910f62) (w 0x1b7410082190a9e 0x126c3698a1909de 0x1b34300851f09b2 0x2dc33280b10d26))) (q (q (w 0x1f7436c42198da2 0x1b6c0a082188a9f 0xcdc36683450682 0x77c501867b042e) (w 0x19fc37b4219842e 0x187425346018d1a 0x77c10c87748cff 0xcfc44686cc8433)) (q (w 0x99c12f85270db6 0x34c06c801f043e 0x1b6a346c337036a 0xc7c198852313f6) (w 0x1a3404880710626 0x6cc19b80b3015a 0x1dd40448a070da2 0x86405a821903be)))) (q (q (q (w 0x866075893a80e3 0x672189c12f0f61 0xb4c0a8419d8636 0xc7e2aa886282a3) (w 0x212a2d6c5530b59 0xf7c4c8468d8aaa 0x17de1f085f68def 0x94a425c3e11111)) (q (w 0x157448142538aba 0x196e1f0865a90c7 0x22623aec5590eb9 0xf843d648898aa6) (w 0x172e2ae85ca8f5b 0x14ba3f2c3df0fc9 0x156c473452f87c6 0x230604788c09133))) (q (q (w 0x22c2473c3e311ed 0xf6c47d48b18aba 0xf7e1ef899291ef 0x2472129c3dd04a5) (w 0x1c4de48fb8ab2 0x172e1ee85ca9207 0x17c244fc3e1113d 0xf8c45b45f18aae)) (q (w 0x24761f1899a916f 0x1cda47fc3e311fd 0x15642f247378aaa 0x24ee09284848bcb) (w 0xf6c11682c10559 0x214646d885087b7 0x158a4c8c0d9127d 0xfec20a456385c6)))))) (q (q (q (q (q (w 0x1bbc16086769327 0x198416086949337 0x26f611684168cc3 0x1ffc3678271116d) (w 0x27ee36a80490d96 0x216a501c18f0365 0x1406f4a0780ce 0x9141994a1982fe)) (q (w 0x19c4fd86d89437 0x1b344fa804102ea 0x1c40da81b7006e 0x125c24d86d3042e) (w 0x1dd40a081df0eea 0x10a4393407183be 0xb741fb42178e2e 0x27ee1108223061e))) (q (q (w 0x3660da80d90011 0x19ae33582c30dc5 0x1c9638984290e49 0x115a50ec271070d) (w 0xdc0d94a1f84e2 0x288e42d86cc9443 0x1e020e1c1c30ea9 0x13f44b3478182e6)) (q (w 0xf1415344fd88fe 0x259e214845a878b 0x4b2512c4270849 0x1dac02a4a27806a) (w 0x28a60b480c68ed7 0x19ce33982c30dd5 0x28ae39184db0e3d 0x1aba516c49b0805)))) (q (q (q (w 0xc6c28046af942a 0x1406214850e8637 0x2856514820b03e5 0x1a342b0c561063d) (w 0x285650a81f48d1b 0x6ca0b3c16707d1 0x21a2517c0d51452 0x96e198833504b6)) (q (w 0xc7a1bac3f106e9 0xd1437b48698586 0x28ce00981b49463 0x28d613182610a4d) (w 0x239a346c2c30d19 0x35c5144a3785c6 0x16b251cc1b3036a 0x14ca2a9c5530c92))) (q (q (w 0x178432383830e6a 0x1d222d6c7410e8a 0x19260df834500f2 0x7c239ac1c912ad) (w 0x231c45747498412 0x217e018885e918f 0x7ca4abc8a709a9 0x205c3bf4a3b820e)) (q (w 0x131240bc0710202 0x18be1fd89f30c5e 0x18b40984a3d82c6 0x1c4416462d898a) (w 0x1b8c13886fa905b 0x1c410d86a88df7 0x27cc41b81a4947f 0x58c10d83fb019e))))) (q (q (q (q (w 0xa3c1828608906f 0x131412780e7086a 0x105420c84570992 0xfec08088370262) (w 0x167c415860506c6 0x58c0d2859b1022 0x289a073c21b019e 0x156c46b4115822a)) (q (w 0xa3e2ad874e849f 0xaaa21ac071139d 0x15422cdc1330b22 0xbc44d34609939a) (w 0x1c42aa8658906f 0x169e03885a6934f 0x1fc20b0c1610355 0x271a4e6c86b09f6))) (q (q (w 0x1cac36b49c785c6 0x289e23389f2939f 0x13524a4c1d11291 0x117c0894a4182e6) (w 0x31443f4a438ec2 0x155416188aa90ff 0x1e8e3d183849157 0x11ba2dbc3a50b6d)) (q (w 0xe942dd446f858a 0xd3445a43a5874e 0x16de1d385b68b77 0x15a245ac0dd0369) (w 0x6ee23881bd0376 0x114a0dec0cf0829 0xe6c1f545699056 0x291e0388744948b)))) (q (q (q (w 0x29262338569134d 0x236e26b88db05f5 0x14d629a844f0709 0x29162aa82c91489) (w 0xdba525c2cd07ed 0xe740d04a4d88fa 0x24b626c892c949f 0x1cea528c4ef0a85)) (q (w 0x15642804a53857e 0x1c41ce88d68a03 0x295e1a683e694ab 0x210e03881011085) (w 0xdba52cc06702f1 0xb4c4db4a5b88f2 0x297608081e2936f 0x297e0cc81950a81))) (q (q (w 0x13da530c3fb0991 0x186423a44f782da 0x186627d870288eb 0xfec32a883508ad) (w 0x20ce138883294c7 0x1dfa532c0c90369 0x1b724dfc101137e 0x4340f94a6793c2)) (q (w 0x7c434b81f494d3 0x208611688208d2f 0x1b52535c4430a4d 0xafc3384a6d84e2) (w 0x26d2333c6e90cce 0x148a374c1f30256 0x214c33d4a6f833a 0x29c6277864490a7))))))) (q (q (q (q (q (q (w 0x1d623ddc0cf0f75 0x1d3a539c0cf045a 0x220c1294a75857e 0x282422c4883857e) (w 0x5642d34a09819e 0x1b8404b869494ef 0x29ee08086d494f3 0x29f60638a290e91)) (q (w 0x27253fc4f90a45 0x1a7a540c0010afa 0xaf452b4a8384e2 0x26f606789bc94af) (w 0x148241ec83d08a9 0x1e32542c1d30876 0x2a1e26884d300ce 0x2a2604c809b0ac9))) (q (q (w 0x1a4a545c7970d25 0x33c4c94a8d873a 0x2a3e0fb85449327 0x2702490c9210365) (w 0x88449049c18202 0x19f41a886ec9523 0x2a560e489989527 0x1c9e34783510e4d)) (q (w 0x1bbe34a83a90ddd 0x1be634783410df1 0xfac54982bf0d11 0x1912549c3e507d2) (w 0xc2c0c44a97862e 0xc2e42c81b48313 0x1c7a42cc3170a05 0x1bba54cc7231112)))) (q (q (q (w 0x1bbe1f483ed057e 0x197449f80170f11 0x25e611389789537 0x1cfa54cca990e41) (w 0x19d43a98671076e 0x17a41608a0a8ce3 0x1d14296867e8ceb 0xafc214875d0b96)) (q (w 0xb1416381888a5b 0xa3c44d875d0c7a 0x116a0c4c4290e8a 0x208a33fc14d0ec6) (w 0x5c06f47538852 0x87423888b0802f 0x139c0e285a30afe 0x18f439f874709ca))) (q (q (w 0x1d1430e842908de 0x6cc50c81b4838b 0x11c60a6898e843b 0x278a1d9c3fb0765) (w 0x13963a285e90dde 0x912273c4671175 0x28cc06f45a39522 0xea433046ef836a)) (q (w 0xb8439146619336 0x22d400442e18cee 0x1c8e26d875c8cef 0x273a39fc02f0095) (w 0x1c40f24763825e 0x79e03881e683cb 0x1dfa0f1c07103c5 0xf8c22c477f80e2))))) (q (q (q (q (w 0x208e1f08a0c88b3 0x231a45dc3d9149d 0x155423748c782d2 0x16ee1ee85ba88df) (w 0x2912148c5590521 0x1c44df498f87b2 0x26fe2ad8a569337 0x180a3a9c5590ea5)) (q (w 0x6545014603877e 0x13f606284fc939f 0x1cda4f1c30d13f5 0x1c43d1473780e2) (w 0x255e0bb89568f47 0x7a23ddc21b0f75 0x156c39e41e980e2 0x192e038864a8e7b))) (q (q (w 0x29ca1ecc3d90ba1 0xf8431243e387c6 0x18962ab889a8ba3 0x26fa2ddc55b0b75) (w 0xf844b943dd87ba 0x25ce0388a5c87c3 0x220a301c4f50c05 0x86c1f148838aba)) (q (w 0x26fe10d8a0887c7 0x27624fdc2c10555 0x8840c34a03805e 0x28264e489d8830f) (w 0x24c2338c2c90ce1 0x1ffc17e830f0446 0x282e50180089263 0xc9a506c42908e1)))) (q (q (q (w 0x1c50148fd91fa 0x291621384bc9433 0xa222b0c56111f5 0xa4247dc841092a) (w 0x222410b42918ade 0x8b437e4a4f8e8e 0x17f252bc32b0dee 0x119c51387850f06)) (q (w 0x1e0e16184588bfb 0x1bf239bc2c30e6d 0x22513c69d012e 0x136c3924a5d82e2) (w 0x1cf43998515042e 0x85e1e982c90bda 0x18f41cd86710dfd 0x1d1444d82e10e9e))) (q (q (w 0x1d1c527872485c3 0x19c608d850e8a2b 0x1c5a28ac5151531 0x20c28647178312) (w 0x15e439980550a1e 0xb0c22d86290c42 0x5c402080d88107 0x87206cca21006e)) (q (w 0x682310c1b501d2 0x16943cf81e511d2 0x1c960a687368c53 0xa8a39bc3371219) (w 0xcfc38440338066 0x1fe237ac7210dea 0x1062474c2270192 0xb7c11384c910fa)))))) (q (q (q (q (q (w 0x59a20cc3310666 0x7dc41641678752 0x1a2c21489d6905b 0x1c5439386890c7a) (w 0x145628a874506a2 0x1992345c2bf08b1 0x1a9c36986d7141a 0x1b640b386928e2b)) (q (w 0x1c5405786d70dba 0xb84504866682cf 0xb861f28601051e 0x226c272828303b1) (w 0x3b406f41d9815e 0x1b7439186d88507 0xb840ec80088e47 0x1fec1f2860102ce))) (q (q (w 0x13943b3862283b3 0x226c1ca83e5015e 0x1b4c39186d685c3 0x1452391c77509cb) (w 0x1c8c0ec81b902ce 0x220ecc3e50c02 0x21f60ec87678082 0x1cf41db82171455)) (q (w 0x6e4024803d0cce 0xf94300887d0ff6 0x1c435e41d983b2 0x180427281d9042f) (w 0x1c427241d987ca 0x4f443d43b78d7a 0x27f43c08851126a 0x214239ec1730ec2)))) (q (q (q (w 0x5cc4598403118e 0x5cc3ad87b28f03 0x76439ec73d0eb7 0xa3c164866490f7) (w 0x1c5a170c6d705c2 0x85c170471793c2 0xb861f2860110f6 0xb8400482f70409)) (q (w 0x85c25f86d70e2e 0xf9430081d910f6 0x81653a831283b3 0x36433d835102cd) (w 0x5c4386416783b2 0xc4e1a8867a85c3 0x46a0b3c16709ca 0x1c9c344868708ce))) (q (q (w 0x142c2838351068e 0x1454272861d0c8e 0x59a08dc3e50e8a 0xc4c39141678e7a) (w 0x46e10b811b092e 0x1c5c1ca82f1071d 0x85c25f86d71136 0xc4c0b381d90236)) (q (w 0x59e3fd80088237 0x76604487fb0ecd 0x2b401689b503e5 0x6d400480df0182) (w 0x76404487fb0366 0x139627281d98236 0x136c198892f0e19 0xcdc36e86d90d9a))))) (q (q (q (q (w 0x19544088507867e 0x19c2285c4e503b2 0x1b5421484db08ce 0x125c36986dd0db2) (w 0x191c31e861d068e 0xb7c4a845158e8a 0x1bd424b83310e32 0x14543888a2b0e3e)) (q (w 0x76427283370a16 0x1c8c0ecc73d07ca 0x143c06481ae89cb 0x10a43fc84db098e) (w 0x6be36986dd0db2 0x1b341998a9b0661 0x1394285c337067e 0x7641db44e583b2))) (q (q (w 0x6dc033893e876f 0x20441c681ae8a2b 0x1d1432a86570c7a 0xcc4199822705be) (w 0x85c19f86cd066e 0x1c620d7c1d9076e 0x1c4438f8759092e 0x89c28a80c9035e)) (q (w 0xcfc36683310666 0x139410b83b7066e 0x125436a41af83b2 0x1b2c2b7878508ce) (w 0x1af429689a7038a 0x67c03f86d30dba 0x46c0ec82170d4e 0x119c0728290876f)))) (q (q (q (w 0x1b540e28803134e 0x125c36986dd0d7a 0x85c03f819f076e 0x1fe36b811b03b2) (w 0x12742ff803d0ccd 0x125c0da86c50192 0x22436486c70d86 0xccc11380710eea)) (q (w 0x34404c855e81cb 0x11bc3fc83830f9e 0x1d042b786050bc2 0x10a44d380210736) (w 0x1b7435e80090d9e 0xd341a386a70da6 0xccc11382df12fa 0x1b34072833105e2))) (q (q (w 0x6bc03f8337067e 0x1ec204cc11b03b2 0x1b3c36a839b113e 0x26424b812f0dba) (w 0x39419882f105be 0x1fc19b833f0d9a 0x1b5c08d81d9035e 0x266170800880ff)) (q (w 0x168a068c7150072 0x6d405680430506 0xb8419980370012 0xcfc1a886cd0cf6) (w 0xe42068c0d1066e 0xc445788db0a76 0x22cc0f881f50806 0x21c452986ca81cb)))))))) (q (q (q (q (q (q (q (w 0x29f208dc0d3093a 0x46c0d7c1f3041a 0x4f4402411b821a 0x254c0d980d303ba) (w 0x19ec08d800902e2 0x4f61ce83d88237 0x7160fa874913d5 0x6ba08dc11b0da5)) (q (w 0x59c0da810d01a6 0x2f2086c11b0112 0x434068411b807a 0x1b5c03886bd00fe) (w 0x3960b980e481a3 0x242086c0390011 0x29f2054c3590152 0x3920b3c1af0212))) (q (q (w 0x11942a340e5800e 0xb42ca80bc835f 0x29740f841d98072 0x1994214867e8523) (w 0xe435386d30fae 0x2a4a1acc0d1000e 0x2cc057803f151a 0x17a430e87530cca)) (q (w 0xff436643b78e8a 0xfc3328471067e 0x19ec1a88a7487fb 0xff402586cb0166) (w 0x2435383b70d9e 0xd6406886d30852 0xede02083598dae 0x5c40e280d312a5)))) (q (q (q (w 0x23a428a41c58012 0x1b344be87790666 0x241028337067e 0x7143698657071a) (w 0xedc1ac80d100fe 0x3460b881f480ff 0xa420e2ca8d0d9d 0x28743654205841e)) (q (w 0x1b5a1acc6d50d9e 0x3943c0407f80fe 0x1fe03f86da876f 0x1f7c33283db0fad) (w 0xe741f485e90072 0xff636786d3000e 0x219c16082710a5d 0x1b3417180430d96))) (q (q (w 0x122c36a80af0cca 0x1b3419f83fd0d26 0x1baa1fec6d90d9e 0xff403f446f845a) (w 0xc3450d43b7876e 0xff642b82ff0442 0x1c02080430eb6 0xb8c53043b7876e)) (q (w 0x12441db809888e3 0x11bc38943b780fe 0x19f2237c6f70656 0x1a1a272c695015a) (w 0xf6c332452d815a 0xdfc41e45478d96 0x40442181e903ee 0x56436a85a3872a))))) (q (q (q (q (w 0x226c35e86dd0e1a 0x1a9c32a88350b7a 0x1c9a2dec3b70eea 0x227c3eb45ff815a) (w 0x14b6296869e8c03 0x1d042f088bb0c02 0xe6c2ff86228c03 0x14b22ffc3e50c02)) (q (w 0x178445d84e5113e 0x168c29644e58e82 0x22ec2ff848f09ca 0x1c3416f81590d7a) (w 0x1fc00383510ef2 0x195441a87410bc2 0x16f41db87750d4e 0x122c03f44e58082))) (q (q (w 0x9dc53144e589ca 0x1f3c36a855f0202 0x1bdc1ef800f0496 0x17543c480590db2) (w 0xfa41cc83970e82 0x1dd43a285e907da 0xedc35e86cd0d4e 0x26c13a83868a5b)) (q (w 0x1f3c2c0855f046a 0x1bdc1ef800f0496 0x1c4c3fb870f00b2 0x1754366852d0012) (w 0x139435e87410bc2 0xfa41cc839707da 0xedc3ba87450bd2 0x1974247885a801f)))) (q (q (q (w 0x1fc272800f0012 0x135a007c3b70a16 0x2404dc1750cba 0x122c272800f0806) (w 0x124403f400f80fe 0x1b52007c6cf001e 0x1c4ec42358916 0x7cc148824b8062)) (q (w 0x2411687a88733 0xe4416f88a711fa 0x7dc3cc8395071e 0x1b6436a83fb0732) (w 0x23aa1dbc4910d9a 0x139644d894f072a 0xb0431983950ae1 0xbc33284c50722))) (q (q (w 0x28843eb803902b2 0xedc24882e10132 0x1fc36a83fb09ca 0x1fc24586d90da6) (w 0x26636c84db001e 0x22430288150369 0xfec261894f0c62 0xb7c24586d30daa)) (q (w 0x19ec1998331044e 0xcdc19f83510d9a 0x1b6436e84db0132 0x2243e4409980fe) (w 0x76c20c43b78c9a 0x248a20cc3fb071a 0xee405444e594ba 0x7640f983910506)))))) (q (q (q (q (q (w 0xdc016802f036a 0xf9427280071432 0xa0e113888c8153 0x1b52054c48b0151) (w 0xe540ed88350766 0x226c32b86550916 0x2a41d9c6d30db2 0x26603f800f0132)) (q (w 0x123c490825f0489 0x2b419882e70666 0xcdc33d86cd0112 0x8d420c86568153) (w 0xcdc36986d90d9a 0x26419f83510152 0x1fc248807f001e 0xa142d886cc8133))) (q (q (w 0xfec20586d5064e 0xe3c1c882df129e 0x136c44d850d072a 0x175435e8a470c7a) (w 0x1b6436e85070e82 0x1dd4369865703b6 0x6ca054c00f0132 0x1244054425f80ce)) (q (w 0x64c3a640a980fe 0x2a41d9800e8327 0x2a604c877500fe 0x1b3419b87d50f11) (w 0x3c04c80a9067e 0x104024828a8133 0x1fc24880988153 0xece3c080088133)))) (q (q (q (w 0xc9c43389c90d95 0x1b3419f87410baa 0x219c365440b8eea 0xecc3b3840a8833) (w 0xe4416f82f705e2 0x102e0078099071e 0x7c417b878b1481 0x1b321d9c1730766)) (q (w 0x139619b833f110e 0x3c04c85079136 0x85a285c40b072a 0x102c285800f0766) (w 0x217c07242178132 0x5cc3dc848b1246 0x24017839081cb 0x3c04c838f05ee))) (q (q (w 0xecc1ca85068767 0x85c03f80e50eea 0x1fc248800f0132 0x1b741d48692801f) (w 0x1af44ee86d88133 0xe2a072c6d50da6 0xcc210bc2df072a 0xfec50f438b862a)) (q (w 0x1b3c36a83b38d96 0x3c36d440b8db2 0x142e01681f28a0f 0xbf20afc15f0195) (w 0x14320452d93c6 0x87c23c88d88abf 0x1606278864e8ae3 0x135a2d1c7a707ed))))) (q (q (q (q (w 0x248a2dec17505ea 0x7413445ff82e2 0x180614d8390803b 0xe3c0a089530a29) (w 0x101c47780088283 0x1906179838e8c47 0x193e24d873f0721 0x1f42338c955036d)) (q (w 0x8dc3d3468982e6 0xc6e18d85888d93 0x25dc15382f110c1 0x20040fa46f586aa) (w 0x1c5e176838e8e2b 0x79a38cc4990805 0x270c394472394f2 0x22542b684d28e4f))) (q (q (w 0x274c528456d8a46 0x3843a2472989de 0x1cfe42986aa8e7b 0x1e92143c299050d) (w 0x1b2c36e84670aaa 0x1b5c34986cf0daa 0x2694122474981c2 0xd443a3474d8666)) (q (w 0x1cfc36d867b0da2 0x8043d1474781c2 0x9c43b3c0e1012e 0x1c453b85ac8ef3) (w 0x1a9a2d6c09701c2 0x1de408087818922 0xe5436786d50d26 0x122c05886dd0d96)))) (q (q (q (w 0x87c11083cc8f0b 0x115c47183808f13 0x1694138810112e6 0x1696070860b0f3e) (w 0x384160867507d5 0x19d607088dc8c17 0xb043ccc0af0cc9 0x1b443a085c70cea)) (q (w 0xf44038886b0d96 0x163a3c2c0e10f0a 0x25622c7c0e1019e 0x3842ba47a5887e) (w 0x1ea61ea874c8aeb 0x1a4c2d6c2010b59 0x1f3e05886928f93 0x1992402c3950b5a))) (q (q (w 0x2bc36b86d1131e 0x38403887410f36 0x20163c2880507a2 0x201440ac5550dad) (w 0x107426847858f0a 0x1e14367441d8a3e 0x1f9c3e447858dba 0x1e141ca86cf06ba)) (q (w 0x18921e2c785078a 0xf1407086d100e2 0xf161ca8785066e 0x1b72312c5cb0dad) (w 0x68434f43c5878a 0x176c0708071113e 0x1a7e07080710caa 0x1e1625e884d0a81))))))) (q (q (q (q (q (q (w 0xcc416f869f0d9d 0xf141e383950d96 0x15e02b82688f93 0xabc22b8411026d) (w 0x1e74415810104e2 0x178c2ef86d50f7a 0x1c436986930342 0x24342efc0e10d4e)) (q (w 0xf1c1ca8491091a 0x1fbe3f786d6900b 0x1f2436586cf100a 0x227c36a47c9878a) (w 0x1fc41ca86cf100b 0x1c419882df0d96 0x22ec34a47c98f92 0x1a4a41ec6e30dc2))) (q (q (w 0x176c19882df0342 0x38403883950caa 0x214e24587ee909b 0x1b42426c7c9109a) (w 0x1b3c42683c5078e 0x217e10f897a909b 0x38424589a500fd 0x1ce408e84ae90c3)) (q (w 0xafc2e58429068e 0x1a8c350869d07ba 0x18742f081a1107a 0x1c43a287410bd2) (w 0xa3436780e107ca 0xcc416f830f079e 0x14ac1ca848b0926 0xf143e488530896)))) (q (q (q (w 0x105a08ec84d07ca 0x10a406787470506 0x1b4c36d86d70d56 0xf2c1f284970d4e) (w 0x214c4308657071a 0x213408e848b0926 0x38403883c50f92 0x147c4e887a6823b)) (q (w 0x107c199428389de 0x217c3a684ef0a3e 0xf761e2811d0506 0x147c1ee89d10791) (w 0x4761e2811d09de 0x1e9a1eec55d0dad 0x123442b441f86b6 0x1fc4365869f05be))) (q (q (w 0x4741e2841f072a 0x96a34ec48b0d9e 0x1b54365889f05be 0x1fc4038869f872a) (w 0x1a741e283c70796 0x1b2a34ec48b0d9e 0x1c41ca86d10c4a 0xf1420f869d066e)) (q (w 0x28b43ee4625823a 0x15cc35381e502b2 0xf843d185e30202 0x1c1c34d86fb012e) (w 0x178e070835d0dc6 0x147421f84910ddd 0x63c17a878502f2 0x123420187dd09a2))))) (q (q (q (q (w 0xf1427789c503be 0xc541e782a1053a 0xa7608e862506ba 0x17a42b985a50e45) (w 0x1b5a2d2c1010bea 0xf9c34dc6cb057e 0x1b521f3c0e107ba 0x2a0c41e45a58b4a)) (q (w 0x134416f81a10702 0x1694353849b0806 0xa741f385e90f3e 0x27140fb85e3066e) (w 0x18941ae84ef062a 0x3841ca83c5023a 0x169604b8628853b 0xf141e4829d0d9d))) (q (q (w 0xa7608e862506c2 0x17a434980e10b49 0xcdc464848b07ce 0x271436781f709de) (w 0xf1414e84ef062a 0x474312835d072a 0x47431283610792 0x2014365411d878a)) (q (w 0x1f9c36e429d8fb2 0x12443ba889e878b 0x1afc362833105be 0x24921f3c3c5072a) (w 0x124414e88af02e6 0x1234198840305be 0x4741f383c5072a 0xa741878330853b)))) (q (q (q (w 0x199214ec3d107e2 0x1b5405b87631156 0x1f6436e86cb0dae 0x1a2400443e781c2) (w 0xf9c4be82410b4b 0x47435e849b0d4e 0xf4414e83f107a2 0x10a4161862687cf)) (q (w 0x1b4c332827108ce 0x1b2c36d86d70daa 0xf141ca80b70dba 0x100c28182df01c2) (w 0xa7614e83d107ce 0xf4414e830f0be5 0xf9e08e86bc853b 0x1b5c33289670da5))) (q (q (w 0x1d1430e86cb0db6 0x1d6a281c0e10fb2 0x140c2f1c7b310de 0x1a9c1e280b70ec6) (w 0x122c1e883f1092e 0x1b3c14e849307ce 0x1b5413882ae853b 0x1e74281c0e10d96)) (q (w 0x15b426686968be7 0x178c0b7835d016a 0x100c08e86bd0922 0xf441ae848d1142) (w 0xb0c2cd456d853a 0x1b5436b866504e2 0x15d2312c0e10ec6 0x1b5436b8625103a)))))) (q (q (q (q (q (w 0xcc436582df102a 0x1af42d287d90dba 0xd7405b897d0482 0xe5424d86a70936) (w 0xf4414e856d023a 0x1a5c35e45758d9e 0xd742c484cd09e6 0xf5408e85751142)) (q (w 0x13362b683d1053a 0x15b633680cf0cc5 0xd7426684930f51 0x182a14ec3d1053a) (w 0x29a44ca44cd84e2 0x1b5426686648aeb 0x1bc440346278d96 0xccc16f88f88c53))) (q (q (w 0x1eca331c0e10662 0x2c414e40dd81ba 0x1b4405786268cdb 0xa74058886b072a) (w 0x1a760b988d08d13 0x25aa344c6890d9d 0x6c2350c8af0f16 0x1a8e0b9873501ae)) (q (w 0x1b72362c6f103e9 0xc3c1c546ef902a 0x1bee4d280088717 0x2142391c48b0d11) (w 0x7c40fa820708be 0x118c4d2874a840f 0xde41988207099e 0xa8414c838b015a)))) (q (q (q (w 0xf9c14e838b079a 0x81e33686890f12 0x132c23181110df5 0xa76198858905ea) (w 0xe5436b85cb0da1 0xa7436583370fb2 0xa6415082070916 0xe2c1e683e7092e)) (q (w 0x1a2433687890926 0x1d3419b85ca853b 0x1b1c1ca84970eea 0x47436087230d7e) (w 0x19b434484930f12 0x1a7422f87b886f3 0x124c14e84970bc6 0x81e1bc8689040e))) (q (q (w 0x198a14ec0e10cad 0x1b2c36786d504e2 0xde61038395083e 0x38444f87371135) (w 0x1b3c3f886d10daa 0xf361ca83790d96 0x1e7c41189790701 0xafc12985e90fbe)) (q (w 0x1f6c36b80e104e2 0x1b4436787d90922 0xe541bc83cd0daa 0x1d8c161859286f3) (w 0x2dc1e6c6d70cca 0x1b6c36b80cf0852 0x1a9c36587ef0da6 0xde4249848b092e))))) (q (q (q (q (w 0xde424b87d90d56 0x11cc2c1861688c7 0x15bc20a87390802 0x17a42f781470e62) (w 0x1b5c21482531106 0x1a9c146848b019e 0xe541c58497079e 0x112c103852b097e)) (q (w 0x1b4436d86d30d96 0x118c1bc84930d56 0xf3e24b87d886f3 0x7c43a589d51225) (w 0x1a7c103820f03e6 0x1b3c3f883e70796 0x118e1038379078e 0x118c3ec80450ae9))) (q (q (w 0xf9c1038379041e 0x118e070889c86f3 0x46a141c35d0505 0x124424d858906ca) (w 0xde4141885f09de 0xec05e411b840e 0x46c4ab81d90012 0xde414183e709de)) (q (w 0x24dc4e2411b840e 0xde427783e70716 0x161444a81d1040e 0x13bc141811b06ca) (w 0xde208dc20706f2 0x1b120e8c2070506 0x117c05e80390076 0x834063889506ca)))) (q (q (q (w 0x7441c589c50412 0x13bc08d838907ce 0x27fa08dc379040e 0xf241e584ef1286) (w 0x46e10383790236 0x38413885870701 0xf9c06e85a483a3 0x100c35040dd8236)) (q (w 0x37608d83e701ba 0x16f4311842110b5 0x374002800705ea 0x4c3ad40dd8236) (w 0x8344af42838f66 0x124c24b828286f3 0x37608d83e701ba 0x82410686a3018d))) (q (q (w 0x1cd40d9428392d6 0x5cc141840306f2 0x46c06e83e713be 0xe2c4f340dd840e) (w 0xc9a08dc0dd0662 0x3841f6428381c2 0xde607083e8864f 0xe0a1c2c0e10709)) (q (w 0x3841c0438381c2 0xe2e07083ea8703 0xcb2195c0e10655 0x384194432d81c2) (w 0xe1e07083868653 0xab2155c0e10555 0x38415442ad81c2 0xabe07082ae8553)))))))))) (q (q (q (w 0xf4a1e4c0e11135 0x38444443d381c2 0xfa6070873a87cf 0x1d5a1f5c0e10ee5) (w 0x3842a843ed81c2 0x117e07086548843 0x1962239c0e10e81 0x38445644cb81c2)) (q (w 0x7a607081e88aa3 0x1d3a2bac0e10be1 0x3843a1458381c2 0x68607081a08b0f) (w 0x1d622c4c0e111c1 0x3844a7459381c2 0x178e07088988b4b 0x1d722f7c0e111ad))) (q (w 0x3842cd45f181c2 0x154e07085528b37 0x1e8a2d3c0e10b4d 0x384455461781c2) (w 0xa3e070828e8c47 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(7,614087779472288341232139903070),(11,1035937327380496551),(14,4706053881015717925517962442309766),(25,71334740861516989502693515),(27,14429921343),(43,70125667467947571359916177),(46,1378133375638200343),(56,516155),(63,614090803521052000414520320094),(65,2596448045819939077694473355075601),(68,12416393279),(70,8929070911222122463378),(76,138548934877277),(77,8966153571994233585811),(84,128656552321199),(95,222104838832168),(101,31131758528153741401669642),(102,13208413748962376736809),(104,102816619511955),(108,968376736504209471),(110,1094496220117393614),(112,95),(114,109416715953224384858914863),(115,2434173912501107104681488659439663),(130,17531121683048928624328710),(134,9799082118),(138,321265438430319699119964784956359499186314),(141,69521389070625237620080840),(142,8966113035201688485947),(158,316947410253449497213042663446),(160,8929215044002250088595),(168,1085495067303846033),(169,132503232192657),(170,131953275027600),(171,14765604954),(173,11585118260682304167978),(175,2332732137901572505995236178280458),(176,93694038682141518159069203),(179,1139513522344231051),(181,101167352160403),(183,1121529913046163637),(193,9187564045973885362352),(195,1008923428546789520),(196,21270163250965454835942610633312895038),(197,63140926257734053179022696360545189960),(200,118761685950611),(201,139102986346675),(203,27808651527896491276943423),(206,134706416558269),(208,12765561280206010277917),(209,4722848418062922276926),(215,1139544860908814445),(221,123617277286611945135743031),(222,13208337187768711438383),(225,299606879753503323454850826265),(226,119857237205085),(227,32342344752912631104512017),(232,3948017612972844777551),(235,12215009343),(236,1139533863577649291),(237,3449203),(240,7505387856700126030729720984199195),(241,1414163272303001642),(242,1414163272303001626),(243,1414163272302936090),(244,576493191252230170),(247,124258908258418),(253,1139531665762648237),(257,1433706),(258,9334894775043202564230),(259,9298253509369731408078),(265,1892430),(267,120410079993939),(268,102816753746087),(270,599232499111769452597506064552),(282,1974378),(287,127008090284239),(288,127008090284167),(293,1089991520709599371),(295,4464548966684787605566),(297,1585329197751697487),(301,121510464995532),(303,116010826260627),(310,27506161805062804009533446),(317,128658296430691),(318,1058470171944525994),(319,120960977576075),(321,1540279456911474758),(323,1053963823470985419),(327,544988887132012606),(328,846779546564903046),(334,28186771518),(339,123709622509772),(340,1504246261309063238),(341,183623811194954),(342,183623811194950),(343,183623744045126),(344,1089998668676251814),(345,139102919475400),(346,12617924666),(358,123709286916303),(359,132506252378321),(360,123709286916241),(363,9187577558973266985127),(368,8486344547653704114310),(370,34457559077345613054541842),(372,1139544311555875029),(373,9298280542513307254996),(375,120960977641619),(389,8486470663288825249975),(393,83571004678233),(395,133605831155925),(397,623997044361407791259945992392),(398,1508763056686776390),(399,13577366650333239574576),(403,1585337444088873040),(404,1540279456911474710),(405,1540279456911376406),(406,1540278906820018198),(428,104580717454789894455574554),(431,123709890977992),(433,3481903),(436,123709622419609),(437,136903761952921),(439,136904298930380),(442,1117014218187128984),(443,133603280773267),(444,1585337444088905816),(448,1558296054712647754),(449,1558296054712647706),(450,1558296054712582170),(451,1558295504352788506),(452,9335174031210683580598),(453,1585337444088905808),(454,3449191),(460,73148092724463036754485382),(466,1837537373954220104),(469,37480131907821365445066780),(470,833265998702715032),(471,129207717552333),(473,109415387251655096578826282),(475,1116995524341588031),(480,123709890822301),(482,16913465473),(484,576514084792107070),(486,594254744909323559267631226918),(487,15772074047),(488,1135030266232520860),(489,1585329197751664657),(490,1135028616763613340),(492,316947410253454002462005059606),(493,12322888965331752706065),(494,16107184225),(495,12618090910408166268998),(496,12765628834750780792858),(497,316947410622438421332469669935),(499,4612231017210124419128),(500,36574175471427284195803161),(501,4722645736836559159318),(502,4722911482202137542712),(503,1139543211977154769),(510,73148498570861901555843206),(517,109416715953217789131284522),(524,126458200178759),(526,75264635376620353927921863),(527,1139534415615697111),(528,28992077886),(529,127008090284199),(535,36272091640008665385730100),(536,129205167079599),(537,114852675792881974466011165),(538,11437499272096421175334),(556,1504258906229702735),(557,111225898279992691517685777),(559,27918336062),(561,4722780864068645797914),(567,6937183316948720518830955654995990),(568,111829881547431942942285874),(569,28723642430),(570,37480832969660159670714408),(579,1135037413930541228),(580,1135039063399309484),(613,28455206974),(614,38689574267799654932013073),(626,1094495114095239257),(627,316950433269073898224575283262),(629,130307229155533),(635,1139544311555612853),(638,9335169527061702738093),(640,13872496542763753201720),(641,1504330932227366982),(643,74961887142613322904117342),(645,12617998475),(648,12550840490),(650,1089987120784138406),(658,1121523865061097589),(662,599235522865299650303516360848),(663,26599578134329822517215302),(666,517286689427102108695301729244003095109658),(675,12323352861932969009239),(677,136904768684149),(679,1139547610090455154),(680,35063091961364546388115530),(681,4612231017210392854588),(687,133055538454663),(688,309521584070648513798452412464),(689,284755528844466903999616098330),(690,222652312666118),(691,195164521971718),(692,1914089222441812010),(693,136903694131305),(694,8486322008206566809616),(695,3481969),(696,1139544861915750605),(697,3547451),(698,4612172460518827057181),(699,3514641),(700,3547409),(701,3547417),(703,220455571390504),(704,616567590663134072626495529160),(705,576514084523606078),(706,1139547611231617208),(707,38689020838445948128845853),(708,4612194984016132833342),(711,4722830387719816208426),(712,2744623),(713,38689869460746876463071270),(714,139100771664029),(716,3383607),(717,24181431311156690110767146),(718,3449143),(720,3547447),(721,1139534415280079048),(722,4722888963654916128830),(723,576493741612089370),(726,73446966471072129072193565),(727,136355885244595),(728,986406530055225478),(729,3099395317538511470598),(730,3285347),(731,1824026575072108616),(732,12987489730266156245072),(733,1585333595798102089),(734,1094498968694874259),(735,3023183),(738,74962293209714411527602344),(739,3514703),(741,4169401060405654708286),(742,3383639),(744,4722776353871411855422),(746,3514711),(748,13356005721448725102666),(749,3416411),(751,4746653352266591105898675878617147),(752,3514715),(753,36574175493945280184918033),(754,61147003124512628533347499552801423432),(755,103915929821352),(757,981904030141407378),(759,576514084792041534),(760,4464634545523806371902),(761,1914158498318082118),(763,100949254004974105169363023),(764,2842959),(766,4237642543515028428393852329292736487647207468),(767,76473192009125538680692874),(768,130306893635789),(769,76473524289237686672859340),(770,3481959),(772,38689094494803559316799526),(773,4722803382616337235985),(774,1914089222441615402),(776,2974043),(779,27808651491857247890653210),(780,76473745650166568704188588),(781,1974499),(783,13651153631026661179442),(784,599232499111769452597506089134),(785,37783101309046415067316241),(786,594281946330502151987611951146),(787,70729761154602896651419739),(788,8966171564951662051462),(789,1035929630799093894),(790,2353044269853599608671035514503206),(791,287236849716500806075570077743),(797,12282380423),(799,12617859130),(800,120960977658003),(801,123709286916174),(802,9003105606939157643476),(804,316949223900415307494430392345),(805,4722789854223926640666),(806,12550873269),(807,8523386674382183202950),(808,133605160050901),(809,3383667),(813,316947410474810426097557692478),(814,1035943925054292115),(816,76169927396920719559073873),(817,7969961764346053386314),(819,1080977169931051089),(821,8265069165717538734161),(824,69823066965559801183027334),(825,8929151952371149840465),(826,1504321037226606671),(827,1040432681274458250),(831,316946806048807612779791245329),(833,1008889887535603799),(837,12322934004627232448591),(838,309519165923766788373264859153),(843,1135009922515615900),(844,8929066404873380380818),(845,131955220553809),(850,1139547611231781052),(855,9150548930945954291766),(868,9335065932723656450247),(884,9298226469077651898524),(887,16913399937),(888,1094477525801844870),(889,134704335896755),(890,626472621950201671078523887816),(891,12618090910408166268950),(892,9298122867041077305433),(893,118761685401738),(897,9335151511563211866284),(901,1080981022584717456),(902,1035928531555958918),(906,986406528444940463),(907,133605428519125),(908,15705333967),(914,37783101309046414865981457),(915,73450766923757856256327884),(916,76473745663669672883962008),(917,95667176218673),(918,12322934001327489499206),(919,14832836817),(921,3449209),(922,136901614297260),(923,14429134931),(924,13577312604388730871887),(926,27717009470),(927,136351656902713),(932,76171182126839191989092411),(936,15436898479),(937,111225640025575111036100625),(938,3099395317540793450536),(941,8966153550553756844166),(943,13624295558),(944,1859759),(945,131951059410991),(946,316949224232528776009104212016),(947,37782326473734976247775261),(948,32342344757422828875669521),(949,1661872246186188808),(950,91277699689437103546294314),(951,12617998379),(952,133603213639863),(955,14497235030),(956,309517351981630540618521722909),(957,14497136726),(958,38689205292383034577305622),(959,1360145915297792047),(960,1974318),(961,12322934004626561294353),(963,14430118089),(966,837771247731761298),(967,139104596893867),(968,121504357154906),(969,1121523864993988761),(970,1139547611231568050),(971,103914385932346),(972,1286160),(973,3514721),(974,3481935),(976,316941969976585272188461531210),(978,1121528812863414441),(979,139103322218696),(981,13892731014),(982,32342381650910976496230442),(983,1695790),(984,639022),(985,133603213631654),(986,1121520016971997386),(987,3449175),(988,133603213631658),(989,4722830405312002261039),(990,3547439),(991,1950092726733496358),(992,1544768760270151718),(993,2810191),(994,7896134253454807318550),(995,139103053766856),(997,3416445),(998,136901480038553),(999,1843228),(1000,12550815883),(1001,842269349062525062),(1002,120411020517523),(1003,1196110),(1004,12215238719),(1005,12214452287),(1006,1139547611231699122),(1007,3383631),(1008,2892111),(1009,3579064710502269050897),(1010,27808651550416138681237526),(1012,76473745672688418151997656),(1013,9335174030110500782264),(1014,1139547611231748312),(1015,16644964481),(1016,16644833409),(1017,2941271),(1018,1544791853705510950),(1019,8929260079443331440723),(1020,13208413754460270542886),(1021,102816686727315),(1022,1892398),(1023,1053962723422486666),(1024,986406528444915883),(1025,316949224232528776009641082936),(1027,1053945129088696458),(1028,139104060383445),(1029,7261360160767892004330337663598602),(1030,32340684347767820887670790),(1031,113643749955256794804297784),(1032,3416435),(1033,11142315339769518088230),(1035,3984978645767281836079),(1036,2580783),(1037,9298167940976341516444),(1039,93695551328666912121282582),(1040,108202661326189092844003375),(1041,12322906976431257542726),(1042,113643749955255696299327544),(1043,1139531116342493384),(1044,102261762416683),(1045,3481963),(1046,57125729955436995786694682),(1047,139104060407989),(1048,9335169527061367455956),(1049,109411771653779054783848495),(1050,3416427),(1051,16309248215),(1052,139104060145781),(1053,1103514963975757970),(1055,35063092006408789468790858),(1056,1090000867967975594),(1057,38689574254271261716135983),(1058,93698170950976262201860146),(1059,1925232),(1060,38689205310399632647012378),(1061,103367400792108542938767439),(1063,136905573990505),(1066,12349390902),(1067,126458267320526),(1068,9298276039463033053394),(1069,1035946125889749126),(1070,1121530462131003561),(1073,111225787599529900205940815),(1074,85770296074299),(1075,126458199138375),(1076,111225787599529898527817745),(1077,16913268865),(1078,977398780709625990),(1081,127008090284233),(1082,14698561741),(1083,1695856),(1084,9799082122),(1087,136351858401432),(1088,1090000865753120874),(1090,101716906573991),(1091,133605361385687),(1093,139103993290957),(1095,133605831188693),(1096,1139544861244612796),(1097,1121530462063894697),(1098,136905573990569),(1099,1094498968359362743),(1103,38689574245281106435366974),(1104,136904298914002),(1105,130304812941480),(1106,1139547611298758872),(1107,1053958323832209555),(1108,127008023134415),(1111,1099011914909311159),(1112,13577312604388663763017),(1113,1094503914618151051),(1114,127005942538375),(1115,34760417753075723381891146),(1116,38690238350587407786033181),(1117,12765583798204147130397),(1118,134154512908402),(1119,1121520017039089872),(1120,65592158647310226220613776),(1121,13208413754460270772294),(1122,1121529913046130869),(1125,9187573055923462873301),(1126,9187564034979104710865),(1127,1139547611231781084),(1129,1139547610761617589),(1130,1139544312227045589),(1132,1139544861982859464),(1133,8966135553199758000274),(1135,9335151511563212128460),(1138,128654538801323),(1139,2170475350252355925755882562535503),(1141,14765744211),(1142,9187573047126564462797),(1144,127008023134343),(1145,1508769654561849426),(1146,1085491220020134100),(1147,12618009843415447429145),(1149,73148720008353628869181578),(1151,284758853980834210783664201807),(1152,139102986313901),(1153,1089973926376104075),(1154,75264524592566523171348689),(1155,103916265373864),(1156,76473745650166570851860680),(1157,9335174027361318961352),(1158,14497275987),(1159,12617998387),(1160,3039579),(1161,14430126215),(1162,9335169527061367455961),(1163,114852675792886373922201692),(1164,14429134919),(1165,1196177),(1166,264950301641537240492568870991),(1167,129207382007947),(1168,65289816507440175504367752),(1169,9335106446426121814154),(1171,1089975025887764626),(1172,1089973926376063122),(1173,73148646126798443791212718),(1174,1666466566462398514),(1176,73148646149317541103812746),(1177,599233709292125307270466224332),(1178,1094477526137757862),(1179,1139514622124392616),(1180,118761685852295),(1181,1080994218401956011),(1182,1139544862318362829),(1183,1089973376687325330),(1184,136905572950073),(1185,136903762043084),(1186,9298280542513307295960),(1187,9298280542513911234761),(1188,136901614207129),(1189,1139539913106481325),(1190,1139547609687875765),(1193,102816619479187),(1195,9003105611335123452051),(1197,1121523315305275561),(1198,1121523865061040297),(1200,139104597278893),(1201,130306826453197),(1202,9335174031209609765079),(1204,120410550649032),(1205,133603280773303),(1206,76473745663681218024734920),(1207,76473745663681217957617864),(1208,9335174029561080512725),(1209,11585037196439035723823),(1210,120410080870557),(1214,133605160050835),(1215,1121529913046376658),(1216,73753441168080973772538068),(1217,1094503367748329685),(1218,133603213525139),(1219,1121530463137759433),(1220,13355929156954645700650),(1221,1089990971155439762),(1222,9335169527061703000269),(1224,8929061901823173083271),(1225,108203104088588605979025455),(1227,9335174027911947329752),(1228,1139547609419415733),(1229,3947873480190300905498),(1230,2974031),(1231,15975159621799385546774),(1232,120960977674453),(1233,139100771688618),(1234,14497276039),(1235,1909594969065898043),(1236,35063091988392191936053318),(1237,1058469622188810455),(1238,1103514961828012178),(1239,15201184540224685473840),(1240,1950092726733496362),(1241,8265082710607321956496),(1242,1135011021960085660),(1243,132505379938449),(1244,114852675792886373519163437),(1245,8486488680436113498246),(1246,108202698242195238399959087),(1247,255044061059643080644877484079),(1248,32341053341204886998868006),(1251,111829918476942290041921591),(1253,1878064824006098994),(1254,134705208270977),(1255,12685074613),(1256,15638126793),(1260,1089991520709853330),(1261,8486511180284925698087),(1263,9335174031210079281335),(1265,8855450582408893153424),(1266,1121530463204548777),(1267,4908912642396202648349303235002568),(1268,995415378779332754),(1270,100617260753031),(1271,9298276030114432434290),(1272,11745247370),(1273,13355929156955920621615),(1274,1433746),(1275,9335151508261589835914),(1276,1253472),(1277,12322861942084184129553),(1280,116011027480723),(1281,1089991520709394571),(1282,9187573047676051800249),(1283,8486470661087989751942),(1285,1089991520709394566),(1287,8966153565948462915718),(1288,1121524415823773900),(1289,1067476821309317323),(1290,842273747042107549),(1291,5111783787408652635010875847721104),(1292,133055605555339),(1295,13355924648408021327914),(1296,118209782366271),(1297,1035943376841654358),(1298,1040455772025438313),(1299,8486484144393913065499),(1300,842273747646120104),(1302,15705333935),(1303,6899911046515666509959),(1304,103367622207080622914215958),(1305,12349530247),(1306,136903225057464),(1307,2332742055024220950795652145274959),(1308,1040434330609311916),(1309,103366643802285),(1310,287236849716500806075570118703),(1311,102266795712559),(1313,124806113878154),(1314,1085497266528452713),(1316,37783101309056862575353898),(1317,1013430876934668495),(1318,9335174030111306162393),(1320,1139547611231649980),(1322,38689205319406831364694045),(1323,6937153602757642903437406078885910),(1324,950361788171845811),(1325,9335174027912148689113),(1326,842273747645841542),(1327,139104060121269),(1329,316947410622438425180424880170),(1330,12349530151),(1331,1135026959375073342),(1333,1121515067961442473),(1334,128648968003659),(1335,9187568541327712297144),(1336,76473745663672971553325268),(1338,38689795628729638756933694),(1341,128646820257835),(1343,1139547609419653304),(1344,2139948428184489377798),(1346,1121530463137374361),(1347,9003105606937009922230),(1348,1824007880823758854),(1349,103912170799132),(1351,139104060407869),(1354,1139547609419407541),(1355,9003105606939157668054),(1357,73148498539327906729353390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269a127c0e1049d 0x384524465581c2 0x14d607085348caf 0x295232cc0e11085) (w 0x384531466d81c2 0x182607086088d13 0x26fa34ec0e10f75 0x384325469f81c2)) (q (w 0x62607081888c97 0x139a350c0e11005 0x38433f44e781c2 0x1a8e0708a568cff) (w 0x22e2360c0e113f5 0x38400746c581c2 0xd660708358801f 0x1fa237c0e108dd))) (q (q (w 0x38453a407f81c2 0x1cc607087648e47 0x141a39dc0e10f41 0x9c415740e181c2) (w 0xd7c08d4507845a 0x1d0652684bc8237 0xcaa3a1c2cf11ea 0x186c26847458baa)) (q (w 0x3c430084bc8e8f 0x634167836f03aa 0xa0a28ec3710a3a 0x1b4c06784190fea) (w 0x148421386cd0d56 0x123c1ae83370a3a 0x25cc10087ce8a3b 0x1af414185d70ae6)))) (q (q (q (w 0x1b3436e84190daa 0x1244353851d115e 0x564246848f0916 0xb7c30d84d30c8a) (w 0x25b41ae83370e8e 0xe8c3b3451d86da 0x1d3613888168e97 0x1e406787c10655)) (q (w 0x140c0ab474f8a9a 0x1d2a3abc5d30f3a 0x1b3c35e82710202 0xb7c3558963112e) (w 0x1d5c195828300f2 0x1d2e36586d50536 0x8043bf881912e5 0x1dc40d986bd02b2))) (q (q (w 0x12f40a1874f0d56 0x1b5420c86930e96 0x1b7436986cd0806 0x19ec16780b1066e) (w 0x123c24886a706de 0x25b41b8835d091a 0x147428d851706da 0xfda28ec8f50916)) (q (w 0x147a3a5c51d06ce 0xd9c278874b096e 0x140a28ec6d90a3a 0x26f4303874b8b8e) (w 0xeb425e4607845a 0x1aac30384270a4e 0x1d2c36743ad8d96 0x1af410089728c0f))))) (q (q (q (q (w 0x1d2e36e86d50d26 0x225c0ac86070b56 0xeb404d82fb11b6 0x8b435386cf016a) (w 0x13cc36686d30d96 0x1b6428e888f0c8a 0x1244447822509d6 0x123c245861b091a)) (q (w 0xeb628e83c10db2 0x14741d680b107a9 0x1dc40ac874a875b 0x172435585730366) (w 0x12f40a185030e9e 0x1a9c11685170a36 0x186c24886cb0c8a 0x1b34367848f0916))) (q (q (w 0x19ec24686d3066e 0xd9c1b683c106e2 0xeb41b782a10db2 0x25c30b43ad8a3a) (w 0xeb424782068783 0x260a103c6d90a3a 0x81c16788cb0916 0x12f2103c51d0db2)) (q (w 0xeb606080f1090e 0x9a200ec2470039 0x72243c0150022 0x2dc05a8487106e) (w 0x123c245848d075a 0xdb416a843d0a4e 0x147436c820706be 0xec430d8644803b)))) (q (q (q (w 0x1e9a103c4ef077e 0x81c1ae851f087a 0x267c2eb420789de 0x1474103801c85ab) (w 0x24141fb42078db2 0x29bc1fb43ad91ea 0x6660cc81d489e7 0x147613881010b35)) (q (w 0x10ec4ad886d0849 0xe2c14a84ac8877 0xa5616285e90c3a 0x111a019c4810065) (w 0x5c40f6444793a2 0x1432e885a83db 0x166e3e5845e8903 0x1b420f4c10103d1))) (q (q (w 0x2bc05b8693073a 0x181e3ce82ae8b57 0x8b4138832d0ba6 0x19ec04080508c2f) (w 0xcdc1fb80b50572 0x1edc1ac82830142 0x17042e185790bb6 0xe5415282af0b92)) (q (w 0x102a3abc7cf06f6 0x1b6c41a80f914a2 0x83c19f85c103e6 0x1b74349852f0bee) (w 0x1b441cd839d0582 0xa9403886bd0eae 0x8b41bd844b04e2 0x199230bc3950c2e)))))) (q (q (q (q (q (w 0x9c40cb86170b56 0x15e402a4197845a 0x1a9c3b182a90b92 0xfdc24b848b0572) (w 0x1d403b808104da 0xd0c19d8337009a 0x1a9a026c3410da2 0x1d8c4d74081892e)) (q (w 0x210416087df0dae 0x1a9c33285470916 0x1b4c02187d7005e 0x153424980410072) (w 0xcee4598111000e 0xd0433d80891465 0xec43386650fc6 0xc8c0b880090fae))) (q (q (w 0x151e31d870c8687 0x124c1a181f5021e 0x1e0c36b410f8676 0x19340ee433b8da6) (w 0x185e17181968b57 0x80a0f6c20b03d9 0x82e36582e3032e 0x1b4431dc3a30f9d)) (q (w 0xb0c15547578736 0x16fc15547598cca 0x1d8c161831f0b7f 0x1d7636b86cb0cca) (w 0x25ac06b89cf0bcd 0x24c23b2c7b30f72 0x280c15287678926 0x31c06b89530fae)))) (q (q (q (w 0x1d941918a390c9a 0x1d9a326c0710d7a 0x1d9e0018005008e 0x4840fa81711415) (w 0x19343b387718732 0x1c435e83230eca 0xdbc2138a168c9b 0x6d430e887f095e)) (q (w 0x1e0c36887df016a 0x1d8c1a1820d0586 0x9f40fa81f30dae 0x1994353810b0916) (w 0xec02287d71262 0xc00280470026 0x1af4191854d0ee2 0x193420286d300e2))) (q (q (w 0xec4296838e84fb 0x1b4405882150916 0x19340fa81690686 0x11c498803b04fa) (w 0x1403886bd0006 0x7ac0db44058646 0x1c435e8013080a 0x224441d838e880b)) (q (w 0x11841c8452d8762 0x1b6c26d80828ecf 0x110422186d70ec6 0xfcc1af8269084e) (w 0x14b436e876707e2 0xd0c36880b50cf6 0x10140f981f11452 0x1f5c49886650d4e))))) (q (q (q (q (w 0xec02280150022 0x15340018005008e 0x193403886bd0646 0x6ca008c27d0db2) (w 0x2a41704083839a 0xbbc418845d0536 0x2c410a83b10722 0x31c04180e10da2)) (q (w 0x282c0b881f5139e 0x153413e80110732 0x193403886bd0646 0x1ee409d85468023) (w 0x193400881730f66 0x7d2008c0710d7a 0x44054c7d9027e 0x1ffa13ec0710d7a))) (q (q (w 0x75c13e8067092e 0x443ec80490082 0x9f62a6860a8023 0x16ca008c0110d9d) (w 0x144297807704a2 0xe841cf83451462 0x19ec04a80a10126 0x1b4405880b50d26)) (q (w 0x17a41c083870b72 0x1f7c2bc85db0f6e 0xaac2e485c10b86 0x44171837b0646) (w 0x24c03b85b280a3 0xe1c37b839f012a 0x170c2ed87b70702 0x1b4a04ac2e30b82)))) (q (q (q (w 0xcdc45b80a1891a 0xb0436b86d107ee 0x4402882b90586 0x1b54161884680a3) (w 0x212a128c01104e2 0x1b4a170c4590f86 0xd0e17082ef8926 0x4405a867b068a)) (q (w 0x94400882710daa 0x1d433d439980a2 0xe5c349826d015a 0x131a1cbc011073a) (w 0x203c26e859700ba 0x1534038826d0aca 0xe5c1c1405d84e6 0x1ccc37b805d00b6))) (q (q (w 0x17b4114822f0b9a 0xcfc2dc87e30bd2 0xdec19183990da2 0x144128801105c6) (w 0x106202dc8110bb6 0x16c2e082ad0926 0x14413886d504a2 0x14615280110646)) (q (w 0x1ccc1ef822900b9 0x17a42f685cd0ca6 0x24c03b873b06f2 0x1a4c09e8563073a) (w 0x2bc368867b0d06 0xb8c2a680b70166 0x82c369405b8022 0x24e152805d8022))))))) (q (q (q (q (q (q (w 0x14602d80510cc9 0x1f5c09ec1710a8d 0x1f6403886bd0932 0x144105c6cb093a) (w 0x1dc13b8a8080a3 0x1b541ec873b1092 0x7b436e810b0736 0x31c1a0809f040a)) (q (w 0x2240e4867b017a 0x1640b881b30106 0x1f5c0238043007e 0x4417180710d7a) (w 0xa943ec854d0da2 0x1d454088488107 0x1bdc139839703db 0x8a43ef85cd0556))) (q (q (w 0x27c19387e30bd2 0x19ec05e82c10682 0x28cc01d80890cca 0xb8c2a680710016) (w 0xf62005c6d10022 0x1f8c1cd822f03da 0x840ec83410dba 0x2b4332804b0cf6)) (q (w 0x1c435e809f015e 0x1b44365801105c6 0x124c36a409f8a9a 0xd0439d827103db) (w 0x1a4c1ce854d0cf6 0x189a117c6d10022 0x8bc05982518926 0x2c04f8693073a)))) (q (q (q (w 0x4417184990d96 0x2e3ec854d0da2 0x1b2c30b810f0da9 0x4403886bd0106) (w 0x2c36987d90da2 0x126c04987b08017 0x24e0058083825e 0x1b6a02ec49b00b9)) (q (w 0xb82049c0510126 0x296c420409f8586 0x3bc017802d0a4e 0x73451981b50012) (w 0x1c435e894b018e 0x1ba4420410f8fb2 0x24017802d0162 0xcb2117c0710d7a))) (q (q (w 0x170c17087b7009a 0x199433d87830586 0x8bc519803b0112 0x1b5424586d7021e) (w 0x5c43eb8867032e 0x1af4369854702d2 0xb8c25f832300e2 0x20c3ec80930022)) (q (w 0x12ba026c0510db6 0x109c36b82c30b7e 0x1234332876304e2 0x5401d87d7084a) (w 0x43e2a680050026 0x1d72139c0d70875 0x9cc0b386dd091a 0xc8c15282710096))))) (q (q (q (q (w 0x124c36a810f016e 0x1af400886a70fb2 0x101c109810f80e2 0x14436d804d0926) (w 0x13625f80930106 0x1f640b987650a8d 0x2a2a028c0710d7a 0x20e0388757073a)) (q (w 0x1d5c48b40938ed2 0x136427787cb0dba 0xb7c2fb84d10b82 0x1b5436b81970586) (w 0x124433286d30806 0x14401e849b092e 0x13436c80110a9a 0x174c3ce85068427))) (q (q (w 0xd14008822d0656 0x9de24d86d284e7 0x1aac3ec807904e6 0x9ce36d80b50cf6) (w 0x1ecc0d980eb0b55 0xe0e03886bd02e6 0xe0a139c0b504e6 0x9cc36a83cf016a)) (q (w 0x1ecc1db81b284e7 0xe0e03886bd02e6 0x24c1bb4397879e 0x1af401e81d70cca) (w 0x1b4400887d900e2 0x84c1cb86d504e6 0x84c1c1804d0db2 0x142049c04d0db2)))) (q (q (q (w 0x1b6404986cb0092 0x654442404d809a 0x25ac028c1b30242 0x24e0b987b30f72) (w 0x7c2109c0710d7a 0x1c435e81f500a2 0x11c30b86ca80a3 0x1b5433b80090da6)) (q (w 0x1c435e810b0212 0x42610986d90022 0x424517802d0521 0x1c435e817103d6) (w 0x2202084c051035a 0xbc10a81970a7a 0x1b4c00480a70fae 0x13406080d701aa))) (q (q (w 0x4410986d905c6 0x65e03886bd03e6 0x1d8c36a82c30ac1 0x1a9c11786db0dae) (w 0x4c27985c50cca 0xfcc05b89f50fae 0x1b741e883d507e2 0x2854095820d024e)) (q (w 0x4240f981971452 0x1440b48171035a 0x441bd80710d7a 0x84c36c804d072a) (w 0x185c08786d280a3 0x2c00886d5080e 0x122c18d41098db2 0xf541f881090926)))))) (q (q (q (q (q (w 0x28a40ee820d0016 0x441bd80710d7a 0x29c0c680890db2 0x74436a400b809a) (w 0x91c161810f8926 0x121c25e82690dae 0x199405e87a707e6 0x1b6c1ba853d00b6)) (q (w 0x3c407b80f5042a 0x29c00580c1039a 0xb8c02683950646 0x63404480110db2) (w 0x27c369400b854a 0x122c21283450dae 0x3dc4728a430db6 0x13601680c1039a))) (q (q (w 0x31c0ee810b0211 0x5401d8665009a 0x2c0f9802d0012 0x1b6400889f50fae) (w 0x1c435e89530426 0x22433d81b7031a 0x1b62005c051036a 0x2c3ec804900ba)) (q (w 0x75c09f89848023 0x1af4008800b0fb2 0xfd4019400b80e2 0x1d7433183f1054e) (w 0x28e401786a704e2 0x35c0b386dd0eae 0x12c0da821307fa 0x1f5c15280d91466)))) (q (q (q (w 0x1b3c05b80370ff6 0x1c435e800b0d9a 0x4411786d48023 0x28841fe80d702ce) (w 0x28cc0258213036a 0x1fec3eb82a501b2 0x2c36680b7006e 0x5a008c0710d7a)) (q (w 0xccc21189b50182 0x142c1c883f10762 0x28cc025802f0022 0x1fec3eb81b5054a) (w 0x2c401b80d91442 0x1af400586cd016e 0x2a435e401180e2 0x215a00bc01100e2))) (q (q (w 0x2c36680490936 0x75a019c0110fb2 0x4400b803300ce 0xe6c3b482028023) (w 0x5e00886d10d9e 0xe4c1ca826b04f9 0x19c3328017071e 0x1b440eb87db007a)) (q (w 0x5e36e87d90022 0x248430f83650db5 0x17a4060801f0ca6 0xe2c05e89b5043e) (w 0xb7c1ca80a707ae 0x7cc1c9839105ce 0x1b6436e81590a9a 0x28cc025802f005a))))) (q (q (q (q (w 0x199416080d9054a 0x1fec0b987d71236 0x1b3403886bd006e 0x4436880170016) (w 0xff41cd82508067 0x246c15280330d9e 0x1fec0b987d71466 0xdc2a686dd002e)) (q (w 0x1c435e800b0d9a 0x38200bc0110da2 0x59c06b80ef0f26 0x246c152804b03b2) (w 0x1fec0da87d71466 0x1b3401b854d01b2 0x1b4403886bd0016 0x29b200bc0170022))) (q (q (w 0x9ac1c986cf092e 0x75c3ec87db00ce 0x1dbc2054033802e 0x20d436784970106) (w 0xaac1ca85c1071e 0x126c369803304fa 0x5dc03386650582 0x1240eb87db007a)) (q (w 0x5c3ec80110da2 0x7c200bc0710d7a 0x1b442a684cd0106 0x10c436a820b0022) (w 0x199400b8a210fb2 0x1af400586cd015e 0x71c332403380e2 0x82c00886d1007a)))) (q (q (q (w 0xcc34984310daa 0x28843ec87150d9e 0x1af400586cd002e 0xb8c231400b80e2) (w 0x5e1ed86cc8023 0xce16c82d31215 0xe3a01bc3fb11cd 0x122c377404d9256)) (q (w 0x9c424786ca80a3 0x123c246841880b7 0x1b3417183370506 0xf14377801d06ba) (w 0x16c1c0405d90d6 0x18ec02e85cf0bb6 0xb8c02886dd0daa 0x1bbc00e835d0d9a))) (q (q (w 0xa0a028c86b078a 0xabc2e187b711d6 0xcdc20c87b504d6 0x1b3c1af835d0d9a) (w 0x21ac1e2836d00a2 0x123c377848d0d96 0x123c37740518dde 0x17614c828880b7)) (q (w 0x208a041c1350d4d 0x1b3c15c82e311e6 0x147c1d683f709b2 0x8b402884bf128a) (w 0xfec366805b0d96 0x122c36a848d0da6 0x21ac1e286ef003a 0xd7c51b86ce8113)))))))) (q (q (q (q (q (q (q (w 0x109c25b83f7072a 0x1b4c36a83fb0112 0x1b2c246848b128e 0x7425f86cd00b6) (w 0x14443583c50dde 0x23d446683f680b7 0x123c24683310236 0x8c406581048113)) (q (w 0x9408c805f030a 0x1324209841503c2 0xe1c50f84510986 0x176c41a8811071a) (w 0x9c41fd85c10b86 0x12fc4a38088804b 0xf14028805b003a 0x1b4200ec86b0dde))) (q (q (w 0x1b24199405187ba 0x123c02882cd07ee 0x8fc4b8405b803a 0x27e24787ef003a) (w 0x1b5436c80e70d55 0x27c02d40a98da6 0x27e247805080b7 0x150202dc05b06ba)) (q (w 0x32e00e88d3126e 0x16c06cc48f0fdd 0x1274247815480b7 0x41627c851e81cf) (w 0x179a084c64300a1 0x15242918195112a 0x42427c83bf1276 0xa9400e80510596)))) (q (q (q (w 0x46e21f80ca8233 0x46606c848f0231 0x14ac36682e30f21 0x18d20b9c3dd003a) (w 0x71e2a681979362 0x1e3c38189070a45 0x71c26184d910ba 0x1b5436987a707f6)) (q (w 0x1441fb80f9003a 0xfdc0b9849d0d4e 0x29c436c41d780a2 0x1a9c3b181d703b3) (w 0xfdc1df8403093a 0x36408c848f00a2 0x125424c801d00b6 0x75e1e086928233))) (q (q (w 0x14dc09680290229 0xf1c1e1852309e6 0x5544d1858507ee 0x36424780510232) (w 0xa624a849d003a 0x4564e389110341 0xa40638a6b0f4d 0x1441fb801d01b2)) (q (w 0x7406c8999091e 0x1a9c2d0881e8053 0x5cc196849d0bae 0x89c11c86d90da6) (w 0x19ec13487ed00f2 0x15340e980f501ee 0x1b3401481b901b2 0xfdc00e87a700b6))))) (q (q (q (q (w 0x1c0a07ac48f00a2 0x31c27d8195092a 0xa406c86ab01ea 0x36439a848f003a) (w 0x18440d040298052 0x5cc0f986bd01ca 0x150432284650db2 0x10e4201849d0d4e)) (q (w 0x1b3c1df83950a3e 0x1441fb83c70d26 0x20a207ac01d092a 0xfec26181c703e6) (w 0x5cc3d886d30e56 0x13bc36c8499093a 0x16c15280f509b2 0x1b543d386d70232))) (q (q (w 0x123c02883f7092a 0x266a07ac0d9003a 0x1af43d8872b012e 0x3d40fb820d093a) (w 0x1b5c15284950daa 0x741e386930d9e 0x123c02883f70052 0x36424c89708053)) (q (w 0xa940148109003a 0xed44524029891e 0x292a07ac01d09f2 0x3d424780510762) (w 0xa606c8029003a 0x3663f7836d00a1 0x14207ac029091e 0x9e424787ef06de)))) (q (q (q (w 0xec41c841098052 0x123c084801d00a2 0x46639a80a88213 0x33c03c82d50651) (w 0x65406381cd0d56 0x5ce3f7854d0372 0x1e420a87f30651 0x14842138855019e)) (q (w 0x14fc241817305ae 0x1441e187ef0a86 0x5ce17186d3003a 0x1aac3eb80430bfd) (w 0x40437b86bd00f2 0x130c31981c70baa 0xb8c1fd817309b2 0x100c3958a710db2))) (q (q (w 0x1b4c24e87b10daa 0x7419b82a5092a 0x1b3407a8367044a 0x19ec08486cf00b6) (w 0x1fbc014805106e2 0x123c36b8499091e 0x104c25184508053 0x3d604b87ce80b7)) (q (w 0xa604f80b70051 0x25c30985e107c1 0xf2c34986cb0816 0xa400e8943023a) (w 0x4041ca86cf0fe2 0xa4365409f8daa 0x18543de877e8213 0x39636a81df01ca)))))) (q (q (q (q (q (w 0x23fc36c84ef152d 0x1fc419b801d0d9e 0x44a08ec6cd0212 0x14dc49941738496) (w 0x7343c6419589de 0x13440c68067018e 0x6363f8801d0fba 0x141429081b90232)) (q (w 0x122c24684a10fe2 0x14424886a70c36 0x92c4fb41198d7a 0x654499853d03e6) (w 0xa43f880510916 0x211435541a1803a 0xb7c14185d70b42 0x1f7426888af02b2))) (q (q (w 0x148408c81b90342 0x742a6847f032a 0x122c3f883370052 0x1b3411684910c36) (w 0x424028848d0da6 0x1fc44f280ca832b 0x3040b981f28197 0x5ce02884910916)) (q (w 0x5cc063811f03e5 0x32c27789330a76 0x1fc4014801d11a6 0x5ce0ca80510916) (w 0x1a940d0c1270231 0x5cc35e80e509de 0x4740ca84bd0286 0x87c110826506c2)))) (q (q (q (w 0x1b4c30d87f1003a 0x1a9c24586d5091a 0x462072c0510922 0x1f1c29f89610962) (w 0x24f208cc051003a 0x46408e8943013e 0x1b4c30d87f1003a 0x1a9c24586d5091a)) (q (w 0x27e35e80510922 0x18bc0ac81b30d55 0x13bc28d86d9147a 0x7435e809f09b2) (w 0x1b5424686d30fe2 0x14424886a70916 0x1efc30a409f81ca 0xfec2a6827108a2))) (q (q (w 0x1f1c13f88068233 0x1b4c08481190d9e 0x1a9c24586d5091a 0x50c00e80510922) (w 0x1a9c24686d3019e 0x18d208cc0510922 0x46435541738f7e 0x1f1c1c841198366)) (q (w 0x114413582710d9e 0x56426286311056 0x11f41fd84bd0232 0x145c28d82250db2) (w 0x7426c84f909de 0x123436981090fe2 0x394028848b0daa 0x12d40654119813e))))) (q (q (q (q (w 0x12f2065c0510972 0x46e02887f10236 0x89408e83151341 0x32c08d847d1286) (w 0x74072809f0232 0x1234369861b0fe2 0x27e028848b0daa 0x1b3c080827103ad)) (q (w 0xe541e583b90d7a 0x14fc08d822503ee 0x12f428b82650a82 0x122c36a81090fe2) (w 0x202402884910d4e 0x39600e809f08ca 0x7406581a10a81 0x18b2065c0510972))) (q (q (w 0x4662a680cf02c6 0x40408c86210d55 0xfec0a186a70d7a 0x131208cc6d30db2) (w 0x50c2a68159032e 0x1b341b088268237 0x208413586cf05be 0xe3422b8a1f0986)) (q (w 0x162c2c688351022 0x6cc35580cf0262 0x124435381090236 0x146c26c81430a9a) (w 0x32c27786d907f6 0x7404f846501ca 0x1b5424686d30fe2 0x1b3208dc0510916)))) (q (q (q (w 0xa3414989430d3e 0x14ac262815d08ea 0xfec0a181090942 0x1a9c07d86d30db2) (w 0x268c06380e30d56 0x146c08c811b01f2 0x122c36a84d909de 0x13ec028848d0922)) (q (w 0x27c23280e50196 0x33c0b9801d0fe2 0x153435386d30d56 0x123424880e50286) (w 0x299409a40fb80a2 0x56426286350f7a 0x1b641fd80fb0366 0x32c26c84ef0a36))) (q (q (w 0x27c23280e50286 0x124436986d50d4e 0x742a6848d0916 0x1b3a04fc0510fe2) (w 0xcc36986d905c2 0x1fc400e848d119e 0x12cc15c810900a2 0x1fc44db83570d9a)) (q (w 0x27c02883370e5e 0xa44d989688067 0x122c53d81e68197 0x39635e805103ee) (w 0x404155899d08ad 0x122c36a83fb04e2 0x3ee08480510d7a 0x151407d820f0179))))))) (q (q (q (q (q (q (w 0x1b3c17086cd06ca 0x1b6424686d30196 0x61c16d896d053e 0xcdc014801d0066) (w 0xae408480510fe2 0x1e0404f82610e5e 0xfbc00e403380a2 0x186c18b409f8066)) (q (w 0x19ec03c86aa81f7 0x119447f80a08233 0x1b540848337122a 0xd5436680fb0db2) (w 0xc34245838f0d9e 0xcc1b3801d062a 0x46e1d8893281f7 0x176c48a83950701))) (q (q (w 0x23fc17185cf08ca 0x46c36782711096 0x7415386d30d9a 0xa43658033066e) (w 0xf0c4c6411d8daa 0x122c246811c8263 0x1b6407d801d0262 0xcc1b7811d8066)) (q (w 0x1b4c1fd823482e7 0x61e2e788110986 0x3a403c81b50d59 0x1ad20cac0c70cfa) (w 0x1a140748079036a 0x11bc0ca884b018e 0x1b3401482e3030e 0x31c07481b4830f)))) (q (q (q (w 0x1c0254195824e 0x65e0148927000a 0x686340874f0d61 0x1340e3c0b10421) (w 0x50c35381a1009b 0xdc40938187032a 0x136428d85170e86 0x20bc2a28491127a)) (q (w 0x74246847d0786 0x1b6408e835d02e6 0x8b419b80fb0066 0x4741ae86cd0212) (w 0x13437e41958066 0x1d0c0938187032a 0x124426c85170a36 0x11f449e882f0a8a))) (q (q (w 0x740b9848d0786 0xd7436c80fb066e 0x122c019811d06e2 0x18f428986da809b) (w 0x136419b88450b32 0x1cfc2a6801d0a7e 0x13425f82070d56 0xc4151411d8066)) (q (w 0x56440381f50056 0x24d41128427023a 0x12440e380ef01ee 0x102422480c101f6) (w 0x12fc103882f04ca 0x1342a28033013e 0x28401980b5003a 0x3be05a80328057))))) (q (q (q (q (w 0x5640e387d1100d 0x4d42c6859d108a 0x1b4c39f86ab019e 0x20bc2a2812701de) (w 0x153424886a7003a 0xac24684bd0286 0x13425f8207013e 0x3c407481b50066)) (q (w 0x20bc2a28127018e 0x27c01584bd003a 0x284116874e8057 0x1aac01486cb066e) (w 0x27e01982a70d9a 0x13425f82070db5 0x9c40ab40ef8066 0x174c3ce82af04d6))) (q (q (w 0x1b3a078c0290d96 0x225c1c786bd0e9a 0x1064078828305be 0x1b2c19b848d0c36) (w 0x1b3423286d50052 0xda433d809f054e 0xac23e86a70066 0x202a04fc04d003a)) (q (w 0x14240e0806b04ea 0x18140438085055e 0x174c027857b0f3a 0x106419587c50bae) (w 0x20ca027c1450052 0xe3c3678503133a 0x1af410885430b5e 0x1b2c00e81b70f66)))) (q (q (q (w 0x2fa035c6d50052 0x1af42b289c103f2 0x6cc3ad802102b2 0x32407580d50012) (w 0x13dc04d80c700d6 0x153435386d5003a 0x1dc03a81190d26 0x1a4c0a48145009e)) (q (w 0x106405b80b10cca 0x27c246861b0da6 0xcdc35380ef0cf6 0x119436a80290d96) (w 0xa9c366836908fe 0x81c00e802b08fa 0x1244019804d097e 0x8601983f10916))) (q (q (w 0xd9c1ae8a2d14e1 0x7401980210fde 0x9da015c37b0896 0xcdc01586d9116e) (w 0xcc3f7835d0d9a 0xe1a015c2710042 0x8a42ed8095013a 0xaac297857d0b82)) (q (w 0x40408182c30002 0xcdc36b86250cca 0x1a9c138844b051a 0x1d4171854d0056) (w 0xd7436680b700ee 0x36411283710cf6 0xcc01087ef06ce 0xae01086d68003)))))) (q (q (q (q (q (w 0xae01580b70eb1 0x419485d30f3a 0xd7436682e3066e 0x9c401080330fde) (w 0x184c2e3802a8003 0x29c423283f908a2 0xd7400086d9119e 0x1fbc1b382250786)) (q (w 0x74019802101b2 0x892000c27106f6 0x3643f7836710ea 0x436780330042) (w 0x14bc32784188057 0x1405b86650586 0x9ac01582df05fa 0x1b3419b80290722))) (q (q (w 0xd9c11283c306ba 0x1b3c01980d90fde 0x8436b801d0002 0xf0c30088ce8057) (w 0x3643f78367044a 0xac00e80330042 0xd0a000c0010d9e 0xcdc05b86650586)) (q (w 0x1b3c36c86d70d9a 0xf0c23c88cf075e 0xd9c112835d003a 0x436a80d90fde) (w 0x601980210212 0x4d2010c7c30659 0x4199402b8a9a 0x84155403384b2)))) (q (q (q (w 0x124c0a084190232 0xcc366893305fa 0x9ac38580b50572 0xa5c16e82630fda) (w 0x41fb8029016e 0xec41c782df0fde 0x12a019c01d00a2 0x24cc17e8285000a)) (q (w 0xb7413187ed0e16 0xa43f783f7052e 0x400e83b1016e 0xe3c019833300a2) (w 0xa414b82dd04b2 0x741d880b707ee 0xec41c880510002 0x1b52019c051003a))) (q (q (w 0x16a4420879d1046 0x7dc10881e50242 0x58c00e882f0a8a 0xae436786bd012e) (w 0x89c36c80b10d26 0x1e1c11284eb0666 0xa405b870b0066 0x136000805107ee)) (q (w 0x1704408890d098d 0x1cac07c8132809f 0x153424b88410d4e 0x203400c805480d7) (w 0x1534353872b0c4a 0x199401986cf0dae 0x1417f40198daa 0x6424d88a1048a))))) (q (q (q (q (w 0x15e40b2815d00d6 0xab42e4804f0f7a 0x136410680c701c6 0x1344a6853f0a8a) (w 0xccc112822709d6 0x1ca438586d90f0e 0xae405a80b70cf6 0x4014801d07ee)) (q (w 0x1fbc01986d700a2 0xfec02d40198d56 0xe3403586d504e2 0x17042e187bd106a) (w 0x147c29b82ad0b92 0x1994113825d0586 0x2dc36c83330da6 0x743d380dd10e6))) (q (q (w 0x1b5c02880010052 0x1363f780330d9e 0x1c03386710489 0x13ac46782ff000a) (w 0xccc3c38331044a 0xfdc00c80b70e16 0x4014801d009a 0x6601980510fde)) (q (w 0x13612c80150485 0x109429f85190369 0x13e00e8493080e 0x1cac01585910555) (w 0x13c06480db0d4e 0xb0c24986d504e2 0xfec479404f8cca 0xab202dc2e30bee)))) (q (q (q (w 0x1994161806b0b22 0x16c2b5802480d7 0x106403586d50bee 0x1fbc00080290da6) (w 0xb8c36b86650586 0x1b3c00c86cd0db2 0x13402740258066 0x1fbc000802907ee)) (q (w 0xcc36786d700a2 0x1341ca81d0809b 0x199416184930daa 0x1b3436c82e30dae) (w 0x271a026c0330d9e 0xe54087404f9222 0xb8c36b86650586 0x1af2035c0330d9e))) (q (q (w 0x189428e80f903ea 0x126c353872b032e 0x1994161854d0a8a 0x7424986d50dae) (w 0x1b6403580330d9e 0x643668025009a 0x3042498484804b 0x14740d682b4809b)) (q (w 0x1cac36a8407084a 0x31c24d847b0d4e 0x13ec29c804d03aa 0x10e412c8a350a3e) (w 0x15341fb82dd016a 0x1b3c3f78029003a 0x1b5c33282c30066 0x136000805109d6))))))))) (q (q (q (q (q (q (q (q (w 0x1343d38537130d 0x1443f78001003a 0x130c20684aa809b 0x1874353872b0056) (w 0x1f7c24b87bd1022 0xab436a85c90b82 0x199416184d900b6 0x12aa015c46505c6)) (q (w 0x1f7c24b861d0e56 0xe5448e82ad0daa 0x147c213826307ee 0x1b4c20c82250056) (w 0x1194275804d12e2 0x7436c82e3004a 0x1443f780010052 0x6436680330d9e))) (q (q (w 0x9636b86650586 0x29c415683f90639 0xa44b886d30832 0x1b5c33282c30066) (w 0x1fbc00087ed084e 0x13ac46c402b803a 0x124c21c87a71212 0x943f684ef0056)) (q (w 0x1443f78001003a 0x6602880b70032 0xb8c15485f90701 0x12fc17f8a23045a) (w 0x2dc33282c30d9e 0xefc1ca826b0dae 0x1c001801d00a2 0x64014803300ba)))) (q (q (q (w 0x37401540258812 0xa420480250db2 0xbbc02880b70066 0x640198029050e) (w 0xcc0178288804b 0xfdc0148019052e 0x660008051004a 0xb8c16f80010eed)) (q (w 0xae0008330804b 0x7436c84ef0e8d 0xe142fc85028067 0x9c43f8802901ea) (w 0x17cc2cf404d8daa 0x1aac39f8119034e 0x56402686bd112e 0x1534245840309ae))) (q (q (w 0x1b4c1168395016a 0x23d406e86cd091a 0x64000801d11aa 0x1b64014837b0fe2) (w 0x6416f80250066 0x18c0c9806c809b 0xefc27a832109aa 0xdec204898080a3)) (q (w 0x23d429b80a10646 0x2c405a847700a2 0x13400087f10db2 0xb7c0128033003a) (w 0x12cc1fb40518032 0x13402886cd01ba 0x9401987f10db2 0x64000802906f6))))) (q (q (q (q (w 0xec41c7402585be 0x743f886cf009b 0xe4c017828a80a3 0xe3c1dc80290916) (w 0x297c294405d803a 0x1ae000801d139a 0xb7c012805d0d9d 0xc434c40258032)) (q (w 0x17400c406d800e 0x13641fd883e80bb 0x1194246851f0da6 0x43f686d90daa) (w 0x7423b826b0fe2 0x1fc4000851e80eb 0x1dc29b839080ef 0x64258801d00ea))) (q (q (w 0x9c0af4075804a 0x78c20a845700be 0x15cc302882b01ca 0x130c08086350c62) (w 0xfec08b86bd0d4e 0x31c0fb820d0922 0x151436c84d90daa 0x1b4c49e848b105e)) (q (w 0x10dc48587c712de 0x1fc4213843d087e 0x32c25e4027803a 0xee40a88545024e) (w 0x24ca02fc01d043e 0x12f424582590666 0x1fb40148545024e 0x17c48582210002)))) (q (q (q (w 0x147a02fc7f1003a 0x151c05440778a76 0x124429386a70372 0x1414250848d0916) (w 0x743f880010fda 0x1dc2a086f3010b 0x743f8800100be 0x21435e40778d7a)) (q (w 0x31c3d2817b010f 0x9c3f6806b00ee 0x64012805d00ea 0x1de00e87f10002) (w 0x124445389ad100d 0x31c3d2806d0916 0x1fb429f805f0722 0x174013806b0002))) (q (q (w 0x7403a8019004a 0x2202fc0770fe2 0x2343d281671272 0x149c453892b0a76) (w 0x1fb424584910a3e 0x1dc02f87c7076a 0x7402e8075004e 0x1fc401280190002)) (q (w 0x21440386bc804f 0x1c03384910916 0x43f6830f05fe 0x21a02ec01d0fe2) (w 0x13e417f8067114e 0x1fb424584910a7e 0x17400e87f10002 0xbe202ec0270032)))))) (q (q (q (q (q (w 0x14fc27c805f93ce 0x4014801d119e 0x17421b843d004e 0x29c2035c7f10032) (w 0xc3c02f80dd0c36 0x17421e843700d6 0x640008029003a 0x161202ec0270fe2)) (q (w 0x1fc4000801d031a 0xe1c1188a8880d7 0xe342f086390826 0x20fc307861309da) (w 0x1ac36c83fb08a2 0xc3c0c0894d0d7a 0x1b4c201830109f2 0x10fc21b8225018e))) (q (q (w 0x742958427087a 0x9c43f885050032 0x152c41f406b8daa 0x1fb436c827107f6) (w 0x1b600e87f10002 0x11dc36a806b0142 0x174232847f08fa 0x1b3c0128019003a)) (q (w 0x123400c405d804e 0x49c52289a880d7 0x1b3426c80c7045a 0xac2a2853f105e) (w 0x1b541fd8025003a 0xcc03586d30916 0x1d600c87f100ba 0x14fc36684d900b5)))) (q (q (q (w 0x1d415c805b8056 0x1b5436986cf003a 0x174019806b0916 0x1d600c80270fe2) (w 0x1b4c367805b0039 0xcc035848b0daa 0x6401387f100ba 0xae44ae84bc80b7)) (q (w 0x403a843f00b6 0xda02dc0190fe2 0x154436684d9109e 0xfec02d83950056) (w 0x424586d504e2 0x1ac36986cf004a 0x9c3f8805d0066 0x8b43bb402b8032))) (q (q (w 0x109c307838d0826 0x9c41fd806d08a2 0xac23284770daa 0x174019806b0da6) (w 0x743f880270d9e 0x9e01280190002 0xae21e84bb0b45 0x64015899711e9)) (q (w 0x414013801d0002 0x400c80270056 0x41447a402b803a 0x1b3c13885508067) (w 0x64103802507f6 0x136401383b1072a 0x122c36a86d3003a 0x400c80270066))))) (q (q (q (q (w 0x1234000851f003a 0x10f446c40338032 0x9c01580330fd2 0xae00e80010032) (w 0x132407c815903e9 0x177c1fd86bd0f5a 0x2c424684910da6 0x17740ed8019004e)) (q (w 0x9436a82710702 0x1b3c00c848b072a 0xde259853e8067 0x64013803307ee) (w 0x1dda019c01d0002 0x1e7415c83110bee 0xe5431883f711ea 0x9c41fd85510986))) (q (q (w 0x123424586d30daa 0x4367803309b2 0xce01380250032 0xfdc47a8311006d) (w 0xcc1bd83b100a2 0x7400080190056 0x9c4416402b804e 0x1b3c232854301ea)) (q (w 0xefc38b88d509ea 0xac36c801d004e 0x177c36740338daa 0xcc47a83950762) (w 0x2c401280190d4e 0x1ac00e8001004e 0xce00c86bd0922 0x17dc08c822d0041)))) (q (q (q (w 0xba436788af0d9a 0x23d415c871709ea 0x6405a802507ee 0x1b64013801d0002) (w 0x100c36a86d30056 0xbea000c03300d6 0x46444b8491114e 0x9c4366822d0fca)) (q (w 0xec41df86cf01ba 0x100c0198001072a 0x2d401280290daa 0x1b64013801d0032) (w 0x122c03586d30056 0x265c25e40018032 0x7615c82aa8033 0xcb2000c0010211))) (q (q (w 0x42f7402185c6 0x13140ed829c804b 0x12bc39e861c804f 0xae07984448053) (w 0x117a019c3a30b59 0x423940378002 0x16e00083ea80a3 0x14c202ec5d50659)) (q (w 0x1754028406b8b36 0x1d64e5845e80db 0xe4a03bc79d0995 0x183426540858502) (w 0x23613886c0810f 0x25628f81990a4d 0x1aa04dc82b0995 0x1a72035c4670aaa))))))) (q (q (q (q (q (q (w 0x19c0be409d8002 0x286164838a813f 0x1cf2054c2bf064d 0x31430c40cb8002) (w 0x21e138808681b3 0x2452071c0010841 0xa6c41840e5883e 0x1ffc1c882e70516)) (q (w 0x209435a40eb8762 0x17da077c6bb0ab2 0xea42f740f180ee 0x42c140f38aae) (w 0xa7207bc07101eb 0xd6c37a40fb8002 0x274441b82ea8207 0x404d8456820b))) (q (q (w 0x42600086588137 0x12b2087c0010c11 0x229c3ff41178b7e 0x194048411d800e) (w 0xdac0e9879305fa 0x110c110821f0036 0x83c1de85448037 0x4d608881f28243)) (q (w 0x16c20a0c2bf07d1 0xe4a0a2c331134a 0x9a0a4c3911036 0x11c436f402787f6) (w 0x1b8437586e70dca 0x86116802082a3 0x55e1e1820d03f5 0x57e000800b08e5)))) (q (q (q (w 0x1a8c37041738e8a 0x6061b38a7e82f7 0x61e333866b0e11 0xcaa0c6c2c30559) (w 0x4070419580f2 0x1b6423886ce81c3 0x65e36a86d30d9a 0x1b5436980270db1)) (q (w 0xa9c47a40278002 0x16bc0fa41998762 0xe4413f803111be 0xde2018c3b1071e) (w 0x1c2ff41a1867e 0x88417382b2834f 0x8944a189388367 0x7460e681b4838f))) (q (q (w 0x13bc26840d581aa 0x756111860283a7 0x26ea0ebc3b91319 0x86c3b641dd800a) (w 0x2862ae80a083c3 0x3a054c55d0151 0xe8c3bc400f8ab6 0x7962ae829483c7)) (q (w 0x14720fcc2210b01 0x2c21041fb80e2 0x82e2aa84e6840f 0x1cc2109c5570d89) (w 0x2c01342158ab2 0x88e00583cc804f 0x742082c3610209 0x1414007422981ae))))) (q (q (q (q (w 0x8be2ac86a0801f 0x1c8a10dc21b0b1d 0xd7408142318aba 0x8e601686fa8207) (w 0xe42121c1ff1371 0x3961d880e51426 0x15d20ccc2e70331 0x1dc3c1424588ce)) (q (w 0x160c33083c8848f 0x1be41cd86808497 0xc8c193838b0682 0x986278841c84a3) (w 0x98e52888a3119d 0x1b6c33d81410dad 0x50636886cb0da6 0x996528812b119d))) (q (q (w 0x70a134c22d0505 0x7061a583530382 0x2420e1c2bf0d8d 0x1b437b426784ce) (w 0x3be35780ee80db 0x227a139c14d0d3d 0xefc50842758002 0x9e648082778786)) (q (w 0x2c17188390b49 0x9f609381290002 0x4451381f30d85 0x2c13e83fb0002) (w 0xf1c1ca811f024e 0x1b5413c89010762 0x187422d86e084fb 0x40aa873d093a)))) (q (q (q (w 0x109c0a180b70cd2 0x9f43d3843d0dfe 0x9f600589010762 0x19ca13fc0010995) (w 0x9fc3ce85f7016e 0xec4380871f054a 0x2dc0aa42819202 0x1c6c14086eb093a)) (q (w 0x49c09486a50e26 0x1e9c21e827d0016 0x9743bd890104f2 0x4520aac9010f4e) (w 0x1afc34a86ad05c6 0x42c341158dc2 0x1a4435886a904f3 0x26f4302827e84fb))) (q (q (w 0x1b0c02783808503 0x9f414086fd0fee 0x1ae2027ca3f022a 0x13c38986eb0502) (w 0x87436686a7147e 0x23ec24a8333026a 0x1e9c21c825d092e 0x150413584d90a32)) (q (w 0x31421381551082 0xf1c1ca811f0182 0x49c09486a50786 0x1b62027c9010762) (w 0x49c09481158d4a 0x24041e3869282ab 0xe5404b8010843b 0x410e86cf00e2)))))) (q (q (q (q (q (w 0x4648083b102aa 0x44093811f0c7d 0x4e432e40118d9a 0x2d404a825b07fa) (w 0x1e9c11d8237047a 0x1a9402780110666 0xf0c09381290182 0x1502008c9010762)) (q (w 0x24041df801109fe 0x13e0628129024e 0x1264015805701cd 0x374166848f046e) (w 0xec41df87a7009e 0x132a015c0111202 0x9c4155404f8c0e 0x8b41fd88c280af))) (q (q (w 0x256277889480e3 0x1b4a073c1010c95 0x114208fc6d7045e 0x1b5413884cb1056) (w 0x7ca093c0010d9e 0x4a61068545024a 0x9a092c1251345 0x150426c81f102b2)) (q (w 0x125424c820d024a 0x42c09a88fa824b 0xec4106815708f6 0x28ec24f41398252) (w 0x4960928139041a 0x1d209cc2a710e5 0x83400582e3121e 0x55636684d90002)))) (q (q (q (w 0x8340aa878f03e5 0xf9429587910db2 0x4e43d341558252 0x4a40ab812502aa) (w 0x1e9c1678182824b 0x11fc1b78011077e 0x55c094812509fa 0x22d2008c093041a)) (q (w 0x1d8c4344125839e 0x283a094c6d70cca 0x3fc10d4139800a 0x55603d816081ff) (w 0x95412b876b095d 0x161404a890682af 0x2a1c291409594a2 0x29444ef821082c3))) (q (q (w 0x160a0c1c4f704ca 0x4040f04211867e 0x1e4408183f683c3 0x40e368837b0dba) (w 0x19c19a82b710b5 0x12fc1bd855f03ea 0x2402183fc843b 0xdec25f855f043a)) (q (w 0x8de2e382ae843b 0x1b5a11dc0071251 0x7142f48253091a 0x2dc057873d0da2) (w 0x2c00086cb0096 0x8f450088a8847b 0x157c10e823b0012 0x281a10ec37b097e))))) (q (q (q (q (w 0x1244fa81f50936 0xdec25f855f043a 0x8ee24c823c843b 0x4fc353821b0da6) (w 0x157c10e80f9005a 0xdec25f80010d56 0x8660858218843b 0x254c09d823b0c55)) (q (w 0x157c01680090ff6 0x8ee1bd84bf043a 0x262c19a82270ba1 0x1b3c13887570cc6) (w 0x8f636a800b0002 0x123436b87630d19 0xe44285839503ee 0x59c06f86dd047a))) (q (q (w 0xbc36a80930182 0x1a9c3eb80130012 0x34448d866513ea 0x224c070879081bf) (w 0x28a429587c71472 0x29c0ce89b5035a 0xdec1c8850b03ea 0x29e01780130126)) (q (w 0x8f406b81670db9 0x10c06f80a707fa 0x4c06880090fae 0xb0c0d140d18126) (w 0x157c1fe848d0dae 0x2c36a80010d9e 0x246c33287d7054a 0x39447a803081af)))) (q (q (q (w 0x72c05e83b101d6 0x6cc1068a29039a 0x37e0ef86dd0f2e 0x2c41f383510da1) (w 0x72c4da86db0cf6 0x6e400580c1039a 0x4141af40e18a56 0x154c36d81cf017a)) (q (w 0x240178391072a 0x230419889a505ce 0x37c29580e1142a 0xa9406b81f303ee) (w 0x6d43eb891b02d2 0x2c0688953036e 0x1d7a068c0930db2 0x4ac4608841134a))) (q (q (w 0x28a408581f3142a 0xcdc0a240d782d2 0x6dc070813507ce 0x73436d800b0372) (w 0x119409040df836a 0x40c1f285e3017a 0x1b5c3b182250f0e 0x1b7411a888b0366)) (q (w 0x72c36d867b01be 0x24c36c80d7039a 0x1a9c0da81b70896 0x254c48d866513ea) (w 0x157c24983fc81af 0x254c3eb82a501ae 0x4ac51c40d78126 0xa9401783fd1082)))))))) (q (q (q (q (w 0x5c40d687d70012 0x1b3c11d81f503e6 0x35c00980930db2 0x4d4095884081bf) (w 0x24c016802f014e 0x7d2053c0df01ae 0x243fd81710432 0x29e06b8013014e)) (q (w 0x1bc0e383bb0155 0x23c460830d10fe 0x2411c89131466 0x7ac06081231236) (w 0x201c472817102d2 0xb411d86cf1002 0x24c36c80a701a2 0x1de000807680df))) (q (q (w 0x1b2c3eb82f70109 0x4433804e810b 0x20dc249804f8016 0x2417b839304d6) (w 0x211a047c03b0072 0x2c3668001048e 0x23c33282ef014f 0x1d8a042c837010a)) (q (w 0x1b4c000869d0916 0xec02286a70926 0x1b441cd85ca811f 0x1b5c08f86db06ba) (w 0xcdc00586cf0916 0x1b6c0e682628157 0x2ac36e8235023e 0x151c0da816d0372)))) (q (q (q (w 0xccc19b808f0d56 0x124c005844b01ba 0x1140428013002a 0x29c00287d7008e) (w 0x1401d87d70cca 0x252042c4930da6 0x9c4027408f84ca 0x264a04ac6cf0daa)) (q (w 0x2c14740a78852 0x410840ab867e 0x34602380088183 0x35e36b8763063d) (w 0x346001800501a1 0x264206fc5d50651 0x410340e1800a 0x40e42c833081d7))) (q (q (w 0x250c1128261065d 0x8b419f832a820b 0x4860df81a8823f 0x652079c2bf01e5) (w 0x34c0e84123868a 0x1de03b882281a7 0x4a202bc2c300ad 0x27e433d41458072)) (w 0x8a436d8345067e 0x12340a286dd02ce 0xb4c6cb0ffa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129),(5,63),(7,1035928528602734689),(8,1139534413333717165),(11,12323388868189596803089),(12,626472924403049029917168238768),(13,9187568535829147361433),(14,183632468238410),(16,103367400792108542871592982),(18,53332488618046),(19,1089999768120098866),(20,4722875446807511941168),(21,9335065929974877135021),(24,626472622134709647510934610059),(25,8965694149300729634845),(27,3407934),(38,139103322202322),(39,126458199138378),(40,3506238),(43,12322934006825852985361),(45,279253966913945622),(46,1932092074401251350),(47,599232500292505204447992463560),(53,4612208498113751007292),(54,4243161012903638188054),(55,14429937847),(56,886401642377635721902182555727),(58,4722888963653842223154),(59,3948013103325702045758),(63,74962256289190918019350625),(64,1925166),(65,1360182749138649126),(66,16309379207),(67,38689611206323248063561770),(68,9187564039927108395208),(70,12322906979730530623505),(71,1139547611231650008),(73,16308986039),(74,1053968771273375823),(76,138548934877277),(77,481939041164967978),(78,56628540211247),(79,1089987120515678387),(80,1585329197751697425),(83,886401642377635721902182293551),(84,1585329197751664719),(85,66526963753040),(95,222104838832168),(96,544988887064903742),(101,3383358),(102,13208413748962376736809),(104,1695879),(105,136901480013993),(106,136901479964807),(107,111230030490288337657135151),(108,9335174029561348718773),(110,1094496220117393614),(111,1932092624492707862),(112,1089973376687399047),(113,3539006),(114,76473708765680674818171095),(115,4722848401019082498074),(117,432),(119,7626800098753644282063944331755574),(120,316944992623171196288982704190),(121,4612194978516896825373),(122,53332220182590),(123,53332220182587),(125,3440702),(127,4722830386070548766731),(129,9298276039463033037010),(130,75264598429080214484648136),(132,481918149437308975),(134,9799082118),(135,279249568330498086),(138,1139547610761625714),(139,38689795678261537472593968),(140,100065759387671),(141,5132048863433349210006662137102540),(142,8634062628076712738963),(143,103367622153040725921095702),(144,93696215411453014768295958),(145,12618117929805699014681),(146,1121523313090437255),(147,8634058070595042140222),(148,111230030490288337657126959),(152,9335169527061703041229),(154,129205234262155),(156,1094501167718318227),(158,1035930730914758803),(160,74962256289213462839754808),(162,111230030467770339520274479),(164,9298167939876360110236),(168,7505090787060779112545627602010162),(169,132503232192657),(170,93694961032858202682998803),(171,38689795592693144149688337),(173,11585118260682304167978),(175,428),(176,75264635376617605148655798),(179,1139513522344231051),(180,7464498724708544178371716786626647),(181,101167352160403),(183,1121529913046163637),(185,48384350666774),(189,6937153602761000305435512970862614),(192,1139547610023633080),(193,76473745663672971687288988),(195,1080987069696835665),(196,2596455474971368998528150712025150),(197,63140926257734053179022696360545189960),(198,1504264403250888721),(200,118761685950611),(201,139102986346675),(203,111834567592453645356679218),(204,76473450434699150415782092),(208,12987084355170791555159),(209,4722848418062922276926),(211,9335106446426457358483),(215,1139544860908814445),(221,123617277286611945135743031),(222,13208337187768711438383),(224,4464512927989814886425),(225,8855274878243026100282),(226,119857237205085),(233,1139547611231699154),(234,9335147007963584798933),(235,9335169527061702992077),(236,76473745587107379573063794),(237,3449203),(238,1035948325248549011),(240,91277847448039477437923375),(241,37782879876059936313393181),(242,1855545175393804336),(243,1414163272302936090),(244,4722848400468722704410),(246,1892458),(247,124258908258418),(252,75264598469620858474914005),(253,32342123342444150420537391),(257,1433706),(258,9334894775043202564230),(261,4612208498113751253054),(265,563003285641347101),(266,4464621029225822404656),(267,120410079993939),(269,576517380843626538),(270,968376736436609115),(273,72540862415688911043289126),(276,136904701305001),(279,4464621029226359275576),(280,508960090113040446),(282,1974378),(283,235850546364486),(287,127008090284239),(288,127008090284167),(289,114852675792886373519155245),(290,37783101309056311880015901),(291,38689795655747387626340369),(293,623984045235574551670631891006),(295,544988887400448062),(296,871585958027008468822969213008),(297,1585329197751697487),(303,116010826260627),(305,9335174031209676570792),(306,1139547611231649965),(307,8597155626381430956180),(308,12618036865563303231567),(310,27506161805062804009533446),(313,279805581928444819058503049233),(314,3948017612972844769342),(315,9335174025712856998109),(316,3394610777814538248221),(317,128658296430691),(319,3473470),(339,123709622509772),(340,1504246261309063238),(341,183623811194954),(342,183623811194950),(343,183623744045126),(344,1089998668676251814),(359,132506252378321),(360,123709286916241),(370,34457559077345613054541842),(372,1139544311555875029),(373,9298280542513307254996),(389,8486470663288825249975),(393,83571004678233),(403,1585337444088873040),(405,1540279456911376406),(413,12323506031598225711121),(428,12766200861180406939674),(433,3481903),(437,136903761952921),(439,136904298930380),(444,1585337444088905816),(448,1558296054712647754),(452,9335174031210683580598),(453,1585337444088905808),(454,3449191),(466,1837537373954220104),(469,37480131907821365445066780),(471,129207717552333),(473,109415387251655096578826282),(489,1585329197751664657),(490,1135028616763613340),(493,12322888965331752706065),(495,12618090910408166268998),(496,12765628834750780792858),(497,316947410622438421332469669935),(502,4722911482202137542712),(510,73148498570861901555843206),(524,126458200178759),(528,28992077886),(529,127008090284199),(535,36272091640008665385730100),(537,114852675792881974466011165),(538,11437499272096421175334),(547,1080992019110355112),(576,8486470661088258408595),(580,1135039063399309484),(626,1094495114095239257),(640,13872496542763753201720),(648,12550840490),(650,1089987120784138406),(658,1121523865061097589),(666,63145347830456800377835441619514777626),(679,1139547610090455154),(691,195164521971718),(692,1914089222441812010),(694,8486322008206566809616),(695,3481969),(696,1139544861915750605),(697,3547451),(699,3514641),(703,220455571390504),(708,4612194984016132833342),(713,38689869460746876463071270),(714,139100771664029),(720,3547447),(723,576493741612089370),(729,3099395317538511470598),(730,3285347),(731,1824026575072108616),(733,1585333595798102089),(734,1094498968694874259),(739,3514703),(741,4169401060405654708286),(746,3514711),(748,13356005721448725102666),(752,3514715),(754,61147003124512628533347499552801423432),(757,981904030141407378),(760,4464634545523806371902),(766,4237642543515028428393852329292736487647207468),(770,3481959),(781,1974499),(785,37783101309046415067316241),(788,8966171564951662051462),(800,120960977658003),(804,316949223900415307494430392345),(808,133605160050901),(810,233104854622267),(811,4612194984015730008106),(813,316947410474810426097557692478),(814,1035943925054292115),(822,4722803382066648408093),(826,1504321037226606671),(831,38689795660246588066226193),(836,38689869460746876731506730),(837,12322934004627232448591),(843,1135009922515615900),(845,131955220553809),(888,1094477525801844870),(902,1035928531555958918),(907,133605428519125),(908,15705333967),(914,37783101309046414865981457),(915,73450766923757856256327884),(917,95667176218673),(918,12322934001327489499206),(923,14429134931),(924,13577312604388730871887),(926,27717009470),(927,136351656902713),(928,626472924403049032116258603184),(932,76171182126839191989092411),(933,94909975052706117683920943),(936,15436898479),(937,111225640025575111036100625),(938,3099395317540793450536),(944,1859759),(945,131951059410991),(958,38689205292383034577305622),(959,1360145915297792047),(960,1974318),(961,12322934004626561294353),(970,1139547611231568050),(972,1286160),(973,3514721),(974,3481935),(979,139103322218696),(981,13892731014),(983,1695790),(985,133603213631654),(987,3449175),(988,133603213631658),(990,3547439),(995,139103053766856),(998,136901480038553),(999,1843228),(1001,842269349062525062),(1002,120411020517523),(1003,1196110),(1008,2892111),(1013,9335174030110500782264),(1014,1139547611231748312),(1020,13208413754460270542886),(1022,1892398),(1023,1053962723422486666),(1027,1053945129088696458),(1030,32340684347767820887670790),(1033,11142315339769518088230),(1040,108202661326189092844003375),(1044,102261762416683),(1045,3481963),(1050,3416427),(1051,16309248215),(1056,1090000867967975594),(1067,126458267320526),(1069,1035946125889749126),(1073,111225787599529900205940815),(1074,85770296074299),(1075,126458199138375),(1083,1695856),(1084,9799082122),(1087,136351858401432),(1091,133605361385687),(1096,1139544861244612796),(1104,136904298914002),(1107,1053958323832209555),(1112,13577312604388663763017),(1117,12765583798204147130397),(1118,134154512908402),(1119,1121520017039089872),(1121,13208413754460270772294),(1122,1121529913046130869),(1127,1139547611231781084),(1132,1139544861982859464),(1135,9335151511563212128460),(1141,14765744211),(1142,9187573047126564462797),(1144,127008023134343),(1146,1085491220020134100),(1147,12618009843415447429145),(1153,1089973926376104075),(1164,14429134919),(1165,1196177),(1167,129207382007947),(1169,9335106446426121814154),(1172,1089973926376063122),(1174,1666466566462398514),(1176,73148646149317541103812746),(1182,1139544862318362829),(1183,1089973376687325330),(1184,136905572950073),(1185,136903762043084),(1188,136901614207129),(1193,102816619479187),(1195,9003105611335123452051),(1201,130306826453197),(1202,9335174031209609765079),(1207,76473745663681217957617864),(1210,120410080870557),(1214,133605160050835),(1215,1121529913046376658),(1220,13355929156954645700650),(1221,1089990971155439762),(1225,108203104088588605979025455),(1233,139100771688618),(1234,14497276039),(1237,1058469622188810455),(1240,1950092726733496362),(1242,1135011021960085660),(1243,132505379938449),(1260,1089991520709853330),(1261,8486511180284925698087),(1265,8855450582408893153424),(1268,995415378779332754),(1270,100617260753031),(1271,9298276030114432434290),(1272,11745247370),(1273,13355929156955920621615),(1274,1433746),(1282,9187573047676051800249),(1292,133055605555339),(1298,1040455772025438313),(1303,6899911046515666509959),(1304,103367622207080622914215958),(1309,103366643802285),(1324,950361788171845811),(1326,842273747645841542),(1331,1135026959375073342),(1346,1121530463137374361),(1351,139104060407869),(1354,1139547609419407541),(1357,73148498539327906729353390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe436780570cc9 0x1b5c36a86cb0062 0xc405486d08063 0x51436e81670452) (w 0x17a4365848d0dae 0x18740b4815f0b8e 0x400587fd0e7a 0x1a4a018c6d50d9a)) (q (w 0x1d8c3bf4145812e 0xc435e848d0072 0x2c00084210f7a 0x17c2018c6d50ffa) (w 0x194447a41698016 0x12c11f813c82db 0x1fb20b8c9a50012 0x1b620cac08f04ee))) (q (q (w 0x23ac03a419d8712 0x156c19341a982c6 0xfe426081ee8367 0xb7c06f41bf85be) (w 0x71e3ca86d881bf 0x38a0e5c2c304e5 0x77e0d581d18b42 0x1af209cc1390db1)) (q (w 0x401441eb8e92 0x81e17886d88053 0x1b620bfc4bf02fd 0x134436c421189a6) (w 0x89637886d88433 0x5f211cc4cf0db1 0x12fc17f417d897e 0x8f600083268477)))) (q (q (q (w 0x1b6211fc00106f1 0x4286425789de 0x976000850e84b7 0xbf2130c2ed0db1) (w 0xbdc36c4273897e 0x9f617a86d884ef 0x129a140c0010959 0x425442838002)) (q (w 0xa26000838a850f 0x1b62146c0010a65 0x5d436c417782ee 0xa3e000877c82eb) (w 0x1b62148c4bf05d5 0x1ecc36c4293919e 0x7560ea86d8852b 0x1b6214bc8ed0db1))) (q (q (w 0x41f6429985d2 0x62e000818a853b 0x1b6214fc9650db1 0x25f436c42a392de) (w 0xad6000865a8567 0x1b6215bc4bf127d 0x12fc481416f82de 0xb2e50286d8857f)) (q (w 0x164a0d1c0010345 0x432442cd8002 0xb5600085a685a7 0x1b6216bc8370db1) (w 0x12fc42042d992ae 0xb76000853485b7 0x19b2170c8c50db1 0x434442e78002))))) (q (q (q (q (w 0xbae00083e285d3 0x19fa0c4c0010311 0x12fc54d42ed8002 0xbc6000843285df) (w 0x1b6217ac4bf1431 0x403f41f983f2 0xbde2de86d880ff 0x14520ebc4bf03ad)) (q (w 0x12fc1fe42f9897e 0x37606e86d885f7 0x1b6210dc0010435 0x411142fd8e2e) (w 0xbfe39386d88447 0xce36c80010065 0x4c2180c6290db1 0x12fc1584131897e))) (q (q (w 0xc3e3dc86d88563 0x46a188c4bf1261 0x12fc02f411b897e 0x74e0e986d880bf) (w 0x45a18ac7ed0db1 0x404341178002 0x6e25f801a810f 0x682078c00101e1)) (q (w 0x412841a18002 0x24e04986d884a3 0x5420cbc4bf032d 0x12fc0134151897e) (w 0x39625f80e4804f 0x262a18bc4bf1251 0x4125431b897e 0x1d600080748497)))) (q (q (q (w 0x90a123c001048d 0x25fc36c42438002 0xc7e25f89d8863b 0x1b62132c2650db1) (w 0x98c36c4321910e 0x7a600081e884c7 0x55a193c4e50db1 0x407f41578002)) (q (w 0x39e00080e681ff 0x1b62082c1050db1 0x12fc0704085810a 0x23e04786d881c3) (w 0x1b6204fc4bf013d 0x40c36c416182c2 0x60e0c186d88207 0x1b620b6c16d0db1))) (q (q (w 0x40d44195832a 0x20e39580828003 0x24407680b3003d 0x3b60d68063000a) (w 0x5fc076806304cd 0x18e0e78a950a4e 0x3b636983b30d9d 0xc64052819b00e5)) (q (w 0x1a619880690116 0x7c2039c21d0d9d 0x1cc13e406980d2 0x1ca045c19f05e6) (w 0x5dc0344073833e 0x112c04587ff00e6 0x1264f880490406 0x104024806f0d55)))))) (q (q (q (q (q (w 0x80416e81e68093 0x92034c0970746 0x136414640738582 0x1ce03986ca8117) (w 0x15a204bc395151d 0x1a4a052c27f07f6 0x5de36a86cb03c6 0x9e3558163004d)) (q (w 0x1b4c36a89930d55 0x66e0b181e882ff 0x45a0d4c4270561 0x56445e41ad84e2) (w 0x961cd802483c7 0x2c36880730cc9 0x6f60de86d283cf 0x1b3a0f4c00b00b5))) (q (q (w 0xcdc0b04145828a 0x25604a86ca82c3 0x63420782b10da5 0x1ef42e384270106) (w 0x2c07180510052 0xb0c35384a10ec6 0x4c00a82950cca 0x8063eb803b13ea)) (q (w 0x201c11c8a250051 0xc152800b0ffe 0x19941618013002a 0x27436980850fae) (w 0x128401d87630d56 0x1b3a101c9f50d4e 0x21436a82030346 0xec33282c30016)))) (q (q (q (w 0x6a401441a38fae 0x1aac04e86d30346 0x1d8c00980150016 0xb0c4fa86a70942) (w 0x8043eb803b0cca 0xa0423282da8053 0x32c369861d0062 0x1bc18786cd048e)) (q (w 0xc616182a50016 0xa04155844f03d9 0x1ef430e85c70266 0x2c07180cb00a2) (w 0xb0c35384a10ec6 0xa400480390cca 0x1b4a0d1c7d713ea 0xc435581a3013a))) (q (q (w 0xbc01686650ec6 0x1a9c01480090072 0xa625089f50fae 0x32a017c4d903c5) (w 0x32e2f480318016 0x2c07a41a3847e 0x14602e805081eb 0x29202ec8650db9)) (q (w 0xcdc12d40a588ce 0x14600580508353 0x30636880c10db5 0x1b7202ec05d0d79) (w 0x1b5436b86bd048a 0x5e20f1c6930da2 0x8ec06e41798326 0x8064d880e28327))))) (q (q (q (q (w 0x23a090c0790241 0x6d2101c337072a 0x87606281c9145e 0x95c047893d1285) (w 0x87406a80c68477 0x87629b83f681ab 0x16c03684d91281 0x9ec04d405b80ea)) (q (w 0x22fa11fc44b0016 0x25c073424585a2 0xdec349814504f2 0xabc2088812812f) (w 0x38c04d85c70f7a 0x404369800b02be 0x37411d40e384e2 0x1b74138809681cf))) (q (q (w 0xa94225810102ee 0x25c2328086812f 0x12a043c1010016 0x25e0038005015e) (w 0x8420b9c22d02e5 0x7420bbc15909b2 0xcfc0d941d18016 0x8ee1a0823c8367)) (q (w 0xda11ec33904d9 0x32c14440378016 0x2c06781208197 0x99e005829c8243) (w 0x4da099c00b0265 0x2c0d241378016 0x6ae00581aa834b 0x3ea136c00b0b95)))) (q (q (q (w 0x2c13f40fb8016 0x9d6005827484f3 0x162213ec00b0569 0x2c166427f8016) (w 0xa5600582d28503 0x93a14ec00b0c45 0x2c174424f8016 0x43e005810e855f)) (q (w 0x8ba0c4c00b0311 0x2c105422f8016 0xac600582ec8417 0x8c2109c00b0425) (w 0x2c10a42318016 0xad60058a66842b 0x26a035c00b00d5 0x2c078409b8016))) (q (q (w 0x92e005824a81e3 0x91a03ac00b00e9 0x2c09342478016 0x5560058154824f) (w 0x2079c00b01e5 0x2c03b40018016 0x20e005808280ef 0x802060c00b0181)) (q (w 0x2c03942018016 0x29600580a480e7 0x92036c00b00d9 0x2c40940258016) (w 0x77e00581de859b 0x68a005c00b00b5 0x124353405b872a 0x99c01781e88093))))))) (q (q (q (q (q (q (w 0x64e0c989e8805f 0x7a611789190ff1 0x8e6201823911e1 0xa1a168c3250559) (w 0xc4087861d081a 0x9ce4f18272821f 0x1b520d8c9ef0361 0x8dc0af42d39052)) (q (w 0x10342624237845a 0x77e4ed81de85bb 0x1b52174c0cf03d1 0x1b443328085011a) (w 0xc6c19a40858d9e 0x21c36a408d8666 0xbce0ac810885db 0xa4a187c365011d))) (q (q (w 0x2464156431988f2 0x1b44365869b0462 0x1c72156c15f0b8e 0xe5426c853b051a) (w 0x88417f431b83ee 0x1a9a082c943020a 0x10e43e34107820e 0x6fa110c08f062a)) (q (w 0x33c41081ab02b2 0x1ac413e86b4837f 0x37c01742ff8d5a 0x5cc369402f82be) (w 0x5ce130831c81bf 0x1e43db806d02f5 0x1c42036c2ff01f6 0x3d20bdc6e50462)))) (q (q (q (w 0xcfc0c44261858e 0xbfe34d80f4858f 0xc7612981a10dd9 0xa22192c5670801) (w 0x1b32144c2bb074e 0x2ec33240c18182 0x68418e87208177 0xca61fc8210863b)) (q (w 0x90c23684d908a6 0x6e40f4424381fa 0xbec17c825f0192 0x17920f4c0e110b6) (w 0x97e30e8347069a 0x3f607e846d08a5 0x12f41fb84270351 0xcb614d88de8353))) (q (q (w 0xc9c0d0821704d1 0x2a419b83208343 0x47c05487108643 0xe54045411f867e) (w 0x8c412f824e8117 0x70c35f425f8062 0xc3e06e830e8387 0x23a0b5c1c902d5)) (q (w 0x6218cc3191286 0x1d440e94019887a 0x81c14f8330864f 0x237c4b1853e853f) (w 0x131426484d905be 0x81c14b8104865f 0x62e162818a820b 0x2032130c34d04c1))))) (q (q (q (q (w 0x6ba0aec16502ba 0xdfc03a845509b2 0xdc41a839506fa 0x6be19f823082cb) (w 0xa5e0038285063d 0xb16055803d030d 0x1f418180ff0b65 0x9a40e182bb00f6)) (q (w 0x2ac18e811f02f6 0x1e6c2dd85d5067e 0x1684090407b82be 0x6fc02840ab8bae) (w 0x3fc0aa832500fa 0x112c067822d1042 0x3ec1c680eb0b42 0xb1403d86a681ff))) (q (q (w 0x8c410180ca80f7 0x119c1d482f0823f 0x153c52c81d28243 0x5ee16b86cc82ab) (w 0xb7412e41c38476 0x80e0b184db086a 0x8b607d838d05d1 0x3c211dc4290529)) (q (w 0x4bc025425d8586 0x44e09781128097 0x1a9a06dc0db0d4d 0x4fc35340418082) (w 0x4ee09d86a6827f 0x1a9a134c12f093d 0x4bc45342958ec2 0xb16097865c8577)))) (q (q (q (w 0x1a9a16ec12f0e19 0x4bc49142bf857e 0xbc64fa86a685d3 0x1a9a181c9ed0d4d) (w 0x28ec353403d807a 0xb6609782d8863b 0x4f2177c12f05dd 0x4bc403413d825e)) (q (w 0xc060978300864b 0x69a19ac12f0901 0x4bc08e41a7825e 0x11602286a6823b) (w 0x20a0b8c12f02e1 0x1f4c3534083825e 0x25e09780968687 0x1a9a069c0d30d4d))) (q (q (w 0xc9c353412f83d2 0x38607086a683d3 0x90a005c2e30015 0x7fe2fe81ff05e6) (w 0x1b5c34d825f0d95 0x14ac22586d30da2 0x90e24586db092a 0xa0c19081bb0405)) (q (w 0x18f42d081db074a 0x93c2b786cd0bd2 0xc407580fb04c2 0x9432a86cf00f6) (w 0x1a6c36e86cb0852 0x1af436986d10dae 0x122c36d84950486 0x5de0bb81a480f7)))))) (q (q (q (q (q (w 0xc431e8501086a 0x10541fc80eb0b42 0x3ec1c68429019e 0x6ec05a873e8377) (w 0x122c0cf86d30dae 0x1b6c040807b0d7a 0x148c496833080f7 0xc6414f80dc8377)) (q (w 0x6e40dd86cc8407 0x6940d5833705a2 0x1a6c0b180cf0462 0x1b4c36886d70d96) (w 0x171c07585a10d7a 0x69607d81db02be 0x1af436980ff0d95 0x69410186cd01ff))) (q (q (w 0x69603d8081092a 0x4620ddc35d0375 0x6ec36681cb0176 0x33c21a81ab0372) (w 0x67c36986d70d96 0x3ec0ed80eb0b42 0x69424a86bd02c6 0x6f205dc07b0102)) (q (w 0xfe41b78315084e 0x2ec12b819d0ae2 0x69404080fb071a 0x149205dc07b033e) (w 0xb7c20b8075084e 0xe341998331044e 0x1a2c0dc86cd01f6 0x33c1188435066e)))) (q (q (q (w 0x58c36986d70d96 0x57c2e380eb0b42 0x20436886bd092a 0x2d408c407580f6) (w 0x6ac0dc81bb0d9a 0x58c36980cf086a 0x168403a819f0d7a 0x20407d81db01d6)) (q (w 0x10ac3aa407580f6 0x1b2c19086cc80f7 0x1b4403a86d701fe 0x125404080310bd2) (w 0x1a6c01286ce833b 0x67424a81a58dba 0x5ea0cec0bb0da2 0x1d4040849501fe))) (q (q (w 0x1b3c01987ce81ff 0x67435e80ff0dba 0x1992019c0bb00ea 0x2b401e809900e6) (w 0xce245803280e7 0x1a4c03ac0ad0cf5 0x1b3c11882e706a2 0x1b4436b869b0d96)) (q (w 0x6bc36540bb8db6 0x3fe36d86d10dae 0x3ac13385a102ed 0xce249803282ef) (w 0x58c26482df0725 0x1b420bdc0fb03b6 0xe54197419d834a 0x1b4434d827b0196))))) (q (q (q (q (w 0xcc0b180fb03b6 0x13220d7c6bd0f5e 0x9ec0cb80a90e6e 0x17a436886d70d96) (w 0x6bc07d81db0062 0x1af40b180330f5e 0x13241358216835f 0x1b5413d85d904a6)) (q (w 0x1b4436e86d70d96 0x3ec0ed80310bd2 0xcc3d78037106a 0x6e60d786bd02c6) (w 0x6bc0dc87af0339 0xec413d832e835f 0x6bc01980fb03b6 0x1ea0dcc6bd02c6))) (q (q (w 0xa74137827f029e 0x176427184e10586 0x9ec013866501fa 0x1b7436b86cb0daa) (w 0x2dc01b88350da6 0x67c35e81b90f5e 0x1d5203dc1af0066 0x230c06684df0456)) (q (w 0xb7c18288a10db6 0x65c264846b08d2 0x1b5413d8027024e 0x67c36986d70d96) (w 0x3ec0ed8163071a 0x1af403d81af0066 0x91c33740278f5e 0x27ca03dc6e70e1e)))) (q (q (q (w 0x9ec0bf81e1094a 0x67c36986d70daa 0xe3407587bd0d7a 0xcc01b883501f6) (w 0x1040044027804e 0x11340bd86ce819b 0x1ce4396807704d6 0xc430e8255049a)) (q (w 0x1de36b815f0b8e 0x2e36781190015 0x207ec7fd004d 0x11a44c4400189b2) (w 0xc1c0b280a30756 0x1a6c054825300ee 0x9c36884990d96 0xdc41a80310bd2))) (q (q (w 0x66c08086d70a56 0xcc36a810903ee 0x1de07e86bd02c6 0x61d880011121) (w 0x51402b80b90cc9 0x126436580010d9e 0x66c08481f700ee 0x171c01386d70daa)) (q (w 0x58c01980fd02be 0xb2406b40018d7a 0x2bc013c6d70cca 0x1d2c018861d0da2) (w 0x1b740b180eb0ae6 0xcc35e86d50002 0x15cc3a580b101fa 0x58c01980fd01d6)))))))) (q (q (q (q (q (q (q (w 0x362000c0010d7a 0x67c2a78155031e 0xa5403bc0010066 0x1dc3fe84028147) (w 0x68c18484e88173 0x22ec34940d78416 0x19ec36782df015a 0xcdc1a882d70662)) (q (w 0x1b6c16381890d9a 0x1af429586d30da2 0x1b5c0af85e10002 0x126416b80ba81fb) (w 0x2ee00080fd0d7a 0x3fa093c7af01fd 0x2ec0a7c6cd0932 0x5343bf40bb81fa))) (q (q (w 0x1b2c34d811e81fb 0x28e05180ba829b 0xcc05d871900ed 0xcdc11086ce82ab) (w 0x1b44365826d04e2 0xa4c1ca81550dae 0x26c41a89f308ca 0x28c36a8101006e)) (q (w 0x2ec03b83f90806 0x1de35e80010066 0x1ebc21488630d95 0x1b4c36e86d10db6) (w 0xc430e86d70daa 0x26e3fe803300ee 0x404051c21b0da5 0x2ee35e80330daa)))) (q (q (q (w 0x7fc36d41558136 0x1b540aa84090dba 0x187432388350dae 0x404d8031006e) (w 0x26e01980770d7a 0x1ebc0ce869b0385 0x48434980ad0cf6 0x401885e90c8e)) (q (w 0xcc36a86d70d7a 0x55636880770dba 0x15fc2db863701ad 0x56c0a58147017e) (w 0x18742b9810f1162 0x1b4c01880eb0cae 0x1b4404d85050002 0x1b5c03b86dd08ce))) (q (q (w 0x1b5435e81550202 0x9244ba40bf8066 0x35c1cd85b70d9e 0x16d4349826b0c6e) (w 0x4840ad84550bf6 0x191c2b9883507fe 0xc407580370cae 0x2fc204810108ce)) (q (w 0x26c28286bd0002 0x1b7401986d50dae 0x1de0aa86d100ee 0xacc10880dd02f1) (w 0xd1436687af05ae 0x140411784d9066e 0x1b4c05a867b0e7e 0x67c36d87fd0806))))) (q (q (q (q (w 0x18f403b80010dae 0xcc05c80330062 0x2e605a80768137 0xb5c36780690f9d) (w 0x1cfc11783450d9a 0x436980b90cf6 0x1b5436b80770d7a 0xc432386db0dba)) (q (w 0x57c2f080eb0ae6 0x26c3fe8033033e 0xcac26c816080d3 0x1b3420c806b0232) (w 0x1b7405882d700ba 0x1ac058874880d7 0x67c20180b90f5e 0x26c36a86d70d7a))) (q (q (w 0x175403b80690002 0x63fe803302be 0x1b5407e80b70cc9 0xcc00086bd0dae) (w 0x607587bd00ee 0x2019c0b70251 0x6641c740698f02 0x5da035c3b103ae)) (q (w 0x1de20186d3019e 0x564194409b891a 0x7dc232810913e6 0x39a05cc5430a7e) (w 0x16c05c40bf853e 0xdc41a86d50da2 0x16e05d8068806f 0x9d4172806107c1)))) (q (q (q (w 0x4246805a80c3 0x62a02dc6ab0003 0xec33240699162 0x1b6c368875300fe) (w 0x4ca03fc6d70da6 0x125401f876305a6 0x123c3d780eb0f7a 0x17ac4f4808e8177)) (q (w 0x5d413b81c6811f 0x39e05d820281af 0x171c05d86750d95 0x1a2c366410182be) (w 0x8c42e383370202 0x1a6c3fe86d302be 0x40605d86d70d96 0x36c17d81dd0199))) (q (q (w 0x33605d80e1056e 0xbba06dc1010da1 0xccc19882f90846 0x16c3658231066e) (w 0x1e6206dc0bb01b6 0x262070c1e30e4a 0x1f340da8063015a 0xcdc1a0867b039e)) (q (w 0x1a6c11880ff0196 0x1b3402d80bb0d96 0x18e36886d701b6 0x1ff405d813905e1) (w 0x47c03940db80c6 0xcfc1a086db0cf6 0x1a6c06d86cd01ee 0x18c05d86bd0d96)))))) (q (q (q (q (q (w 0x20411c830280e7 0x81c185885b0596 0xc430e807e81b7 0x67203fc07300b6) (w 0x1b3c07186d501ce 0x2ec35e86cb05ae 0x39e03f806300e6 0x32c1a080750131)) (q (w 0x1b2c34d80f7023e 0x1b3405d80630d7a 0x7ea03ac07f01ce 0x1fe04380af0ec6) (w 0x124c36a82d70d9e 0x2ec35e86cb0d36 0x304031807500e6 0x1992043c0bb0d36))) (q (q (w 0x17d43de80fd1236 0x35c11083370152 0x1b72054c4930daa 0x124c36a80a901c2) (w 0x1af403a807300c6 0x1a6c00086ab0d96 0x1af2031c0870176 0x7b405d86cb00fe)) (q (w 0x2ec34d807500e6 0x1cc03186ce80e7 0x332031c6d10dae 0x1b52039c0bb03ba) (w 0x181403880758102 0x1b2c36986db04f2 0x1cc038c6cd0176 0x4bc36d407f80b6)))) (q (q (q (w 0x181402d80bb0da6 0x1b5c038807f04f2 0x403986aa80e3 0x2dc12386648003) (w 0x18c36680bb0d96 0x4b2000c6d30002 0xa0409d80350636 0x32410f88bf043a)) (q (w 0x89c12c80810056 0xa4417c805f0a3e 0x64445084470666 0x1c058816b018e) (w 0xc4323835d019a 0x1d2015c0d30176 0x1b3c33282c301e2 0xac36680bb0d96))) (q (q (w 0x18c038805b007a 0x636b86d30002 0x912015c3b10305 0x76201ac1f901ba) (w 0x81c42b405f83aa 0x113446140718176 0x1e7430282830552 0x20436a82790ade)) (q (w 0x10a401e86650586 0x1b2c36986db0832 0x1b5c00080710176 0xf43c1866480e7) (w 0x36c36686cb0da6 0x1b5c13c879d0176 0x1ce000807300b6 0x5a428081fd0381))))) (q (q (q (q (w 0x8640ac84d905aa 0x19ec16f83a103de 0x51405a835907c2 0x1b3c36a80b10d26) (w 0x1b5c36586d30db6 0xc431e84030d7a 0x20405d815f0bc2 0x1d6031800100e6)) (q (w 0x64a03fc0b100c5 0x7540c1805f05ee 0x7ac040840303d2 0x4031808100fe) (w 0x1d405d805b00e6 0x20c207818c8003 0x18a02fc6650562 0x17c3694073816e))) (q (q (w 0x1cc05d86d70d96 0x413c83630f3a 0x7b202fc7fd0003 0xd8c05b866501fa) (w 0x402f806304f2 0xc7a000c6d70d7a 0x1e04000405f84d6 0x1ce245800080c7)) (q (w 0x8d203ac48d0001 0x415b80c9059a 0x28c433d407f8d7a 0xf6c34240878d9e) (w 0x1a12054c67d0cbe 0x8633e86810042 0x1fe05d833500fd 0x3061c982c5063d)))) (q (q (q (w 0x8fc076826b00fe 0x3ac3de82d30daa 0x1cc05d82791056 0x4246805b00c6) (w 0x13a038c07100e7 0x1b4436981a104d6 0x1b3405d86cb0db6 0x57c2ea80310bd2)) (q (w 0x212038c07300e2 0x1b6c368800f0076 0x9e43ce80710d96 0x3e05d807300b6) (w 0x96c232840d13e5 0x23d426c81a9066e 0xec417e80b9059e 0x6c201dc00100e6))) (q (q (w 0x50c01d874b02b2 0x1b5409b81330192 0x2c435e86d305a6 0x15cc018863d0c36) (w 0x1ef436d82791056 0x43c0848b01d6 0x3e007805b00e6 0x1b3c36a80e30f01)) (q (w 0x122c05d86bd0d96 0x3e03a800f0002 0x1af436582ed0d9d 0xb5c00b403b8176) (w 0x2ec36580af0cca 0x4039848d0da6 0x81c165830a802f 0x54c19b801880e3))))))) (q (q (q (q (q (q (w 0x95c0c180370f8e 0x26dc00b82e10d7a 0x1c436683db0cca 0x1e7436586d100c6) (w 0x1b4c24580bb04f2 0x16c30d8173091a 0x66000800f00e6 0xcf419c8185085d)) (q (w 0x1d2c1098289051a 0x6436e809900ba 0x15cc3ce80170d26 0x3ac13c85e90c8e) (w 0x122c36585050062 0x1c436686d100c6 0x16c000848d0c36 0x5e05d8073001e))) (q (q (w 0x5c367848d01c5 0x1af436586d500c6 0x5e000848b0176 0x84200cc08f03a5) (w 0x56432383910116 0x8dc084803104d6 0x1b2c36a86dd0da6 0xac02e80630916)) (q (w 0x1c436680170162 0x16c000848d0c36 0x1af405d8073001e 0x18c245803a801f) (w 0x400b80b1001e 0xafc04f87fe8003 0x3e000851103ea 0x200bc2090001)))) (q (q (q (w 0x444000402b8216 0xee1128000806f 0x202dc1f30001 0x7d4000405d841e) (w 0x1c6083800080c7 0x2039c20d0001 0x5bc00040758576 0x216174800080ff)) (q (w 0x2045c9530001 0xc74000408f8b2a 0x2e616c8000813f 0x205dc13d0001) (w 0x1a5c00040c9840a 0x33619280008197 0x206bc3010001 0x59c00040db834e))) (q (q (w 0x38e08e800081c3 0x2073c1350001 0xc5c00040938126 0x3c60f8800081db) (w 0x2008c0110001 0x5c4000406f80de 0x3f61a1800081ef 0x2024c0490001)) (q (w 0xa40004101857e 0x41e52e80008053 0x206ac0d50001 0x81c08140019346) (w 0x31c0e481b48207 0x34e06980710276 0x27e0638073013d 0x1243668781024d))))) (q (q (q (q (w 0xaac15786e48213 0x1ec3e3839104d6 0x27c0c386d70036 0xf408480170f02) (w 0x52200dc06701e2 0x24400f821f0516 0x32c12580c3066e 0x2a405689490036)) (q (w 0x19401e86ab11ee 0x3f43ff82df00ce 0x3c08080f900e2 0x17542e386cd0212) (w 0x1ebc040804902be 0x9dc07e80628037 0x6c02087ff0076 0x1b4402287af0102))) (q (q (w 0x7e1a0806c8037 0x6c3d780810129 0x7c010401b8092 0xf602081068043) (w 0x42402280d300c6 0xcb41c8401b8036 0x95c1d887810a7e 0x4fc00740658102)) (q (w 0x21c36d400f8f5e 0x19e33d86ab00f2 0x48a036c0ef0d6d 0x1c633d86db0832) (w 0x18f405a873f00da 0x1b340af80310baa 0x1e043d7801b0092 0x32c022803a80db)))) (q (q (q (w 0x3c058807f00ca 0x104201801b00da 0x974332400f8102 0x1b5436b86cb0d9e) (w 0x2dc3d7800f0da6 0x12436680810036 0xa74332400f8f02 0x3f409d808a8037)) (q (w 0xf4031800f008a 0x1b72007c00f008a 0x1b5436b86cb0036 0x3e3fe800e8037) (w 0xee35581190355 0x1b6c35580a70da9 0x8cc0ae403d8da6 0x294140842d0356))) (q (q (w 0x1b7436a817f019e 0xdc16d40418da6 0x4ac2444045850a 0x247c01b804500b6) (w 0x11429e805a8093 0x201bc037123e 0x5c06c40018056 0x9ac00e83f6802f)) (q (w 0xec408d831f061a 0x76098806b009a 0x1b2c36881c504a5 0x1b5c0af879b0057) (w 0x3c06d8878808b 0x196249822901c2 0x1ae36682ad0dad 0xc002817d0109)))))) (q (q (q (q (q (w 0x2409280bc80db 0x384249800f01b6 0x38c015407b8452 0x1e6c007810d0dae) (w 0x3c03680af02be 0x1fe07c820080db 0x3a040c76301da 0x1c00280878096)) (q (w 0x1b4040c00f0102 0x1ec03f808e80db 0x1b40328763001e 0x1960078493002e) (w 0x46434d8341051d 0xc8c36884190cf6 0x1b6032806b0166 0x202015c02b0dad))) (q (q (w 0x1184031406d80da 0x3c01b80c1020e 0x3c1348045006f 0x17401540458192) (w 0x57c3cd804501ce 0xde0078269006e 0x9a401b800101a9 0x1ac191806500da)) (q (w 0x3cc3684001801e 0x44a01bc6cb0dba 0x334076817d018a 0x1761758706808b) (w 0x1b5c04b80370d25 0xa601486d6806f 0x6000800f006e 0x1eac00040378932)))) (q (q (q (w 0x3401185b280c7 0x1540298157060e 0x79416480a107a6 0x1ef404189db0ada) (w 0xc410085770f36 0xfc3b1815f01d6 0x400786d700b2 0x40238063006e)) (q (w 0x2424c80ba801b 0x344011c00f0086 0x1b2a000c00d0002 0xb4076400d809e) (w 0x2b4189402d8012 0x1b4401586db0462 0x3fa015c6cb0dae 0x2cc02540378002))) (q (q (w 0xab4366404f800e 0xa201bc6d7006e 0x126401e4053800a 0x3ec1c68495007b) (w 0x1b5c01b8001001e 0x1b3401180fe806f 0x14c01b800100de 0x215c24580748003)) (q (w 0x122c0714037891a 0x14e0078001005a 0xb8c1cd823d0701 0x1a3c03e82bd04fa) (w 0x19e433e86850d02 0x175400f802104a2 0x860af879b0bc2 0x19e434282eb0d0d))))) (q (q (q (q (w 0x1acc03c81de80ab 0x76c0a88055003e 0x1c1200fc6cd01f6 0x8437186b300ba) (w 0x123400f8159010a 0xdc36680530916 0xb40038059009e 0x200fc001001e)) (q (w 0x3c02280218916 0x7e00f80050006 0x1bc01bc2f50621 0x8400f800f01c6) (w 0x14e037801e809f 0x76c16e8159032d 0x13c007848d01f6 0x14c000801f0042))) (q (q (w 0x14e2468094803f 0x7c0028015011a 0x123c0008021009e 0x44c02d40018002) (w 0x860718036803f 0xde320891f0011 0x1f5424580490011 0xebc15380370762)) (q (w 0x2dc02540378002 0x13e05b80008093 0xdc14b8055810e 0x1c24982fa806f) (w 0x400780b70096 0x1b3419d86648097 0x124c0af85c70d96 0xdc027804b0916)))) (q (q (q (w 0x12e2458028806f 0x15201bc495006d 0x1d02016c02d000e 0x1fac21f80e9059e) (w 0x73413481b50302 0x1b3a027c00f0452 0x199436a86d700ae 0x171c139804d0d96)) (q (w 0x7404a405582be 0x12340af85c70d96 0xe4070804f00aa 0x1d8c00d401d8002) (w 0x3402f8094809f 0xe40274055891a 0x1bc004801d00aa 0x760078037005a))) (q (q (w 0x3c00e80070091 0xb63d5801d8002 0x21da024c0751141 0x3ec1c68049007a) (w 0x400e8037001e 0x2c355403d805a 0x1c04281590d9a 0x17540338075009a)) (q (w 0x1d402686cd02be 0xb401b8001001e 0x10436b4007807a 0x16840078499091e) (w 0x1aac07d838d01d6 0x1c00e86cd0232 0x74011803d006e 0x2e1ae89a4800f))))))))) (q (q (q (q (q (q (w 0x124c00780a30d55 0x1c00280ed01f2 0x14001800f008a 0x14c027401d800e) (w 0x2c008804b0042 0x11c05b800501aa 0x3dc4d5808c8017 0x1b3a008c001001e)) (q (w 0x341ef826b063e 0x12341a285d510ce 0x1b3401486db02be 0xc008867b0d96) (w 0x5402380b7000a 0x4003801d0016 0x26d400f400d801e 0x6d40db80e510fe))) (q (q (w 0x1400180f7011a 0x4c00a80b1016e 0xc02a80288007 0x74023800b001a) (w 0x40078007000a 0xc05a80008007 0x19940e586d68003 0xe35586cb0da6)) (q (w 0x2ac03840058d9a 0x24a003c67b0da6 0xb5c0d2400b8002 0x42458203001b) (w 0x40a686d68023 0x182006c001001a 0xad41cd8349069e 0x1e6c14482d70d9e)))) (q (q (q (w 0x2fc36e815f0bc2 0x400886d5001a 0x502008c3230d96 0xbfa009c48b0926) (w 0x19ec36886db06a2 0x1b6c1a880130136 0x3c00080110e7e 0x4636886ab0cf6)) (q (w 0x19ec368834101e9 0x1a6c24680de8027 0xd0408c86cb0026 0x19ec36880110d9a) (w 0xd43b1809c8023 0x4245800f05ae 0xa009c4930da6 0x124c00986cd016e))) (q (q (w 0x44355800f0916 0xae43b181168027 0x22fc138803908ce 0x37436780090dba) (w 0x9a40828241032a 0x1b54365800f0dae 0x26000835d0566 0x2240b682d707a9)) (q (w 0xd7400480b1017e 0x6b436740098002 0x1d8c33283910586 0x236405b84650536) (w 0x6541b6836f0f4e 0x1b5c36a86cb04ae 0x56007800104d2 0x1b74018861d0065))))) (q (q (q (q (w 0x1b2c0078015003b 0xe340df40158daa 0x3ac07d80510b42 0x5424686d30832) (w 0x4c00486cd0232 0x44355800f0d96 0x10a405b82228013 0x3c24986d3019e)) (q (w 0x4435586cb0dae 0x1b32009c0090db6 0x122c0094007800e 0x56103804c8027) (w 0x1b3c0af85c700ad 0x405b8665002a 0x1b54007801d0daa 0xd14017401d8dae))) (q (q (w 0x400e86cd0232 0x44355867b0d96 0x4c00486db0e7e 0xfdc19b8076803b) (w 0xa6400a82cf01ba 0x42468403001e 0x1dc19b816c802b 0x3c00a810301ba)) (q (w 0x123420186db0d56 0x7424680070002 0x2439f86db0026 0x2c00786ab0022) (w 0x1b6c067823a800f 0x19ec35586d70da6 0x2e24c80068013 0x1f5a008c495000d)))) (q (q (q (w 0xa9400782570172 0x56401d40138002 0x10c16b80cd0d9a 0x40038093001e) (w 0xe6c0348024802b 0x191c30e8001056a 0x1b5423386cf0062 0xd742f5401d8dba)) (q (w 0x136428f80b90432 0xe8c143820b084e 0x2c401f86930ec6 0x1b5c233801d0da2) (w 0xc430e84030a0a 0x1b4c36a80130dba 0x4e367800f0002 0x4c06781d10029))) (q (q (w 0x3c04986ab0da6 0x1c247800b0022 0x8b436640118002 0x1aac39f80090dae) (w 0x4436d80010126 0x123c007800b0da6 0x10a41114007800e 0xee413140098dae)) (q (w 0x88412b836b150a 0x2e0038001002e 0xa8c1b9843d0629 0x46003800103a6) (w 0xc52009c00105ad 0x45420d82a106d6 0xc3c13280730032 0x2a1405c8499018e)))))) (q (q (q (q (w 0x3c0058257002e 0x9a005c001000e 0x1b74018861d0166 0x3c00386d10daa) (w 0x10c02380d6802b 0x124c0058014802f 0x2c009814e8017 0x17a424c802a8027)) (q (w 0x1234009800b0062 0x400b800e8017 0x1b3405980028027 0x1c00784950406) (w 0x9a2001c0010016 0x2c00780030026 0x5605980068007 0x1b6c36580cf0011))) (q (q (w 0x5400586ab0da6 0x199416482148013 0x1b4436986db0dae 0x3c00180150ec6) (w 0x3400240038016 0x5400786d1092a 0x125400780090016 0x1d8c009801a800b)) (q (w 0x3c0018005002a 0x400880188007 0x262458002800b 0x2fc12b80b90009) (w 0x79a002c001001e 0x100c00286d10132 0x5400580030012 0x712002c007015a)))) (q (q (w 0x5436881e705ae 0x1f840d940098002 0x1b2c36d82c107b6 0x1b3436886d30cca) (w 0x1c0568008801b 0x540058005001a 0x1c05a8003091e 0x10126)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h77 h79 h95 h96 h97 h111 h119 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u95 95) u111 111)
  have u71 := (R (R (R u79 (R (R Z776 u75 75) u77 77) 79) u95 95) u111 111)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1510,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3786⟩,⟨Z574,Z1892,Z2795,Z3930⟩,⟨Z1038,Z2117,(R Z3016 u114 114),Z4130⟩,⟨Z1288,(R Z2297 u61 61),Z3493,Z1288⟩⟩,⟨⟨Z194,(R u98 Z1736 98),(R u119 Z2632 119),Z3828⟩,⟨Z680,(R u98 Z1948 98),Z2859,Z3957⟩,⟨(R u82 Z1107 82),Z2166,(R (R Z3119 u123 123) u128 128),Z4163⟩,⟨Z1342,Z2338,Z3579,Z1342⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1792,Z2692,Z3860⟩,⟨(R u82 Z906 82),Z2020,Z2932,Z4056⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2230,(R (R Z3225 u125 125) u128 128),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1410,Z2368,Z3682,Z1410⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1836 98),(R u119 Z2742 119),Z3896⟩,⟨(R Z969 u81 81),Z2074,Z2971,Z4104⟩,⟨Z1247,Z2257,Z3318,Z1247⟩,⟨Z1464,(R u63 Z2396 63),Z3739,Z1464⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1533,Z2594,Z3799⟩,⟨(R u80 Z603 80),(R Z1900 u97 97),(R Z2805 u114 114),Z3936⟩,⟨Z1057,(R u34 Z2131 34),Z3089,Z4137⟩,⟨(R u18 Z1303 18),Z2307,Z3536,(R u18 Z1303 18)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1751,Z2652,Z3832⟩,⟨Z716,(R Z1979 u55 55),(R Z2881 u55 55),Z4034⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),(R Z3123 u128 128),(R u82 Z1115 82)⟩,⟨(R Z1366 u59 59),Z2345,Z3594,(R Z1366 u59 59)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1799,(R Z2697 u114 114),Z3874⟩,⟨Z917,Z2031,(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨Z1188,Z2236,(R Z3229 u128 128),Z1188⟩,⟨Z1424,Z2374,Z3688,Z1424⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1850,Z2756,Z3908⟩,⟨(R u82 Z997 82),Z2093,(R Z2989 u50 50),Z4110⟩,⟨Z1262,Z2262,Z3328,Z1262⟩,⟨(R Z1473 u61 61),(R Z2458 u16 16),Z3758,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1547 u96 96),Z2610,Z3806⟩,⟨(R Z615 u75 75),(R u34 Z1916 34),(R u127 (R u119 Z2841 119) 127),Z3944⟩,⟨Z1069,(R u98 Z2151 98),(R Z3094 u59 59),Z4154⟩,⟨(R u82 Z1322 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3542,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1765,Z2664,Z3839⟩,⟨(R u80 (R u79 Z807 79) 80),(R u71 Z1988 71),(R u119 Z2886 119),Z4040⟩,⟨(R Z1151 u55 55),(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3199 u61 61),(R Z1151 u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2358,Z3620,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),(R u34 Z1803 34),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z936,Z2052,(R (R Z2959 u123 123) u125 125),(R (R Z4070 u32 32) u96 96)⟩,⟨Z1224,Z2242,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1224⟩,⟨Z1436,Z2378,Z3719,Z1436⟩⟩,⟨⟨(R Z510 u66 66),Z1866,Z2768,Z3914⟩,⟨(R u82 Z1007 82),Z2102,Z2994,Z4114⟩,⟨Z1273,Z2268,Z3337,Z1273⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),(R u80 Z2474 80),Z3762,(R (R (R Z1496 u77 77) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z146,(R u63 Z1568 63),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨Z637,(R u98 Z1936 98),(R u127 (R u119 Z2849 119) 127),Z3951⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),Z3112,Z4158⟩,⟨(R u82 Z1329 82),Z2331,Z3572,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1778,Z2681,Z3848⟩,⟨(R u80 Z818 80),Z2011,(R u119 Z2892 119),Z4047⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2224,Z3221,(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1394,Z2363,Z3639,Z1394⟩⟩,⟨⟨Z406,(R u98 Z1826 98),(R u119 Z2729 119),Z3884⟩,⟨Z960,Z2056,Z2965,(R (R Z4076 u32 32) u96 96)⟩,⟨Z1235,Z2253,(R u63 Z3269 63),Z1235⟩,⟨(R Z1443 u96 96),(R u63 Z2385 63),Z3733,(R Z1443 u96 96)⟩⟩,⟨⟨Z522,Z1880,Z2787,Z3923⟩,⟨Z1023,(R Z2111 u97 97),Z3003,Z4123⟩,⟨(R Z1282 u81 81),Z2275,Z3399,(R Z1282 u81 81)⟩,⟨Z1506,Z2488,Z3771,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1519,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨Z585,Z1893,Z2799,Z3931⟩,⟨Z1039,(R u34 Z2122 34),(R Z3017 u114 114),Z4132⟩,⟨(R u18 Z1290 18),(R Z2299 u61 61),Z3495,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1739 98),(R u119 Z2639 119),Z3829⟩,⟨Z681,Z1955,Z2870,Z3959⟩,⟨(R u82 Z1108 82),Z2170,(R (R Z3120 u123 123) u128 128),Z4164⟩,⟨Z1344,Z2339,Z3585,Z1344⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R Z1794 u97 97),Z2693,Z3861⟩,⟨(R u82 Z907 82),Z2021,(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨Z1182,Z2232,(R (R Z3226 u125 125) u128 128),Z1182⟩,⟨Z1414,Z2369,Z3683,Z1414⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1837 98),(R Z2751 u125 125),Z3901⟩,⟨Z970,Z2076,Z2972,Z4105⟩,⟨Z1248,Z2258,Z3321,Z1248⟩,⟨(R Z1469 u61 61),(R u63 Z2399 63),Z3741,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z1534,Z2597,Z3801⟩,⟨(R u80 Z604 80),(R Z1901 u97 97),(R u127 (R u119 Z2834 119) 127),Z3937⟩,⟨Z1058,(R u34 Z2134 34),Z3091,Z4139⟩,⟨(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3538,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1752,Z2653,Z3833⟩,⟨(R Z722 u77 77),(R (R Z1982 u7 7) u55 55),(R Z2882 u55 55),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3177,(R u82 Z1120 82)⟩,⟨(R Z1367 u59 59),Z2354,Z3595,(R Z1367 u59 59)⟩⟩,⟨⟨(R u71 Z349 71),(R u34 Z1800 34),Z2700,Z3875⟩,⟨Z924,Z2039,Z2946,(R (R Z4067 u32 32) u96 96)⟩,⟨Z1189,Z2239,(R u63 Z3235 63),Z1189⟩,⟨Z1428,Z2375,Z3697,Z1428⟩⟩,⟨⟨Z460,Z1852,Z2757,Z3909⟩,⟨(R u82 Z998 82),Z2094,(R Z2990 u50 50),Z4111⟩,⟨Z1264,Z2265,Z3331,Z1264⟩,⟨Z1478,(R Z2459 u16 16),Z3759,Z1478⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1549 u96 96),(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨Z625,(R u34 Z1917 34),(R u127 (R u119 Z2843 119) 127),(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z1072 u81 81),(R u98 Z2152 98),(R Z3095 u59 59),Z4155⟩,⟨(R u82 Z1323 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3543,(R u82 Z1323 82)⟩⟩,⟨⟨Z283,Z1766,Z2665,Z3840⟩,⟨(R u80 (R u79 Z808 79) 80),(R u71 Z1997 71),(R u119 Z2888 119),Z4041⟩,⟨(R (R Z1153 u7 7) u55 55),(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3200 u61 61),(R (R Z1153 u7 7) u55 55)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2359,Z3632,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z948,Z2053,(R (R Z2960 u123 123) u125 125),(R (R Z4073 u32 32) u96 96)⟩,⟨Z1227,Z2243,(R u63 Z3265 63),Z1227⟩,⟨Z1440,Z2379,Z3721,Z1440⟩⟩,⟨⟨(R Z511 u66 66),Z1867,(R Z2778 u50 50),Z3915⟩,⟨(R u82 Z1009 82),Z2103,Z2995,Z4115⟩,⟨Z1274,Z2269,Z3339,Z1274⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),(R u80 Z2476 80),Z3763,(R (R (R Z1497 u77 77) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z187,(R u63 Z1571 63),(R u119 Z2621 119),Z3823⟩,⟨Z638,(R u98 Z1937 98),(R u127 (R u119 Z2850 119) 127),Z3952⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3113,Z4159⟩,⟨(R u82 Z1331 82),Z2332,Z3574,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z1780,Z2682,Z3854⟩,⟨(R u80 Z821 80),Z2013,Z2897,Z4048⟩,⟨(R u71 Z1167 71),Z2227,Z3222,(R u71 Z1167 71)⟩,⟨Z1398,Z2364,Z3641,Z1398⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1827 98),(R u119 Z2730 119),Z3885⟩,⟨Z961,Z2059,Z2966,(R (R Z4077 u32 32) u96 96)⟩,⟨Z1236,Z2254,(R u63 Z3270 63),Z1236⟩,⟨(R Z1445 u96 96),(R u63 Z2388 63),Z3735,(R Z1445 u96 96)⟩⟩,⟨⟨Z528,Z1881,Z2788,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1027,(R Z2112 u97 97),Z3004,Z4124⟩,⟨(R Z1283 u81 81),Z2276,Z3439,(R Z1283 u81 81)⟩,⟨Z1507,Z2499,Z3773,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1520,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨(R Z587 u16 16),Z1898,(R Z2802 u114 114),Z3934⟩,⟨(R Z1044 u17 17),(R u34 Z2125 34),Z3071,Z4135⟩,⟨(R u18 Z1297 18),(R Z2300 u61 61),Z3496,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3830⟩,⟨(R u80 Z709 80),Z1958,Z2872,Z3960⟩,⟨(R u82 Z1109 82),Z2179,(R Z3121 u123 123),Z4165⟩,⟨(R Z1363 u59 59),Z2341,Z3589,(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R Z1795 u97 97),(R Z2695 u114 114),Z3866⟩,⟨(R u82 Z910 82),Z2025,(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨Z1185,Z2233,(R (R Z3227 u125 125) u128 128),Z1185⟩,⟨(R Z1415 u32 32),Z2370,Z3684,(R Z1415 u32 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1839 98),Z2753,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z981 18),(R Z2088 u33 33),Z2977,Z4108⟩,⟨Z1251,Z2259,Z3325,Z1251⟩,⟨(R Z1470 u61 61),Z2435,Z3745,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1535,Z2598,Z3803⟩,⟨(R u80 Z608 80),Z1905,(R u127 (R u119 Z2837 119) 127),Z3938⟩,⟨Z1063,(R u98 Z2145 98),(R Z3092 u59 59),Z4140⟩,⟨(R u82 Z1316 82),(R (R Z2324 u77 77) u111 111),Z3539,(R u82 Z1316 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1763,Z2654,Z3835⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z1983 u7 7) u55 55),(R Z2883 u55 55),Z4038⟩,⟨Z1126,(R Z2196 u59 59),Z3194,Z1126⟩,⟨Z1369,Z2356,Z3596,Z1369⟩⟩,⟨⟨Z353,(R u34 Z1801 34),Z2706,Z3876⟩,⟨Z926,Z2042,Z2948,(R (R Z4068 u32 32) u96 96)⟩,⟨Z1192,Z2240,(R u63 Z3236 63),Z1192⟩,⟨Z1429,Z2376,Z3716,Z1429⟩⟩,⟨⟨(R Z506 u66 66),Z1854,Z2762,Z3912⟩,⟨(R u82 Z999 82),Z2096,(R Z2991 u50 50),Z4112⟩,⟨Z1265,Z2266,Z3333,Z1265⟩,⟨(R (R Z1494 u77 77) u95 95),(R Z2460 u16 16),Z3760,(R (R Z1494 u77 77) u95 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨Z627,(R u34 Z1922 34),(R u127 (R u119 Z2846 119) 127),Z3949⟩,⟨(R Z1075 u81 81),(R u98 Z2154 98),(R Z3096 u59 59),Z4156⟩,⟨(R u82 Z1325 82),Z2329,Z3553,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1769 u33 33),(R Z2673 u50 50),Z3841⟩,⟨(R u80 (R u79 Z810 79) 80),(R u119 (R u71 Z2000 71) 119),(R u119 Z2889 119),Z4044⟩,⟨(R (R Z1154 u7 7) u55 55),(R (R (R Z2222 u75 75) u111 111) u123 123),(R Z3201 u61 61),(R (R Z1154 u7 7) u55 55)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2361,Z3635,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z951,Z2054,(R (R Z2961 u123 123) u125 125),(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z1232 u96 96),Z2250,(R u63 Z3266 63),(R Z1232 u96 96)⟩,⟨(R Z1441 u96 96),Z2380,Z3722,(R Z1441 u96 96)⟩⟩,⟨⟨Z516,Z1868,(R Z2779 u50 50),Z3916⟩,⟨(R u82 Z1010 82),Z2106,Z2997,Z4120⟩,⟨Z1277,Z2272,Z3341,Z1277⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R u80 Z2479 80),Z3764,(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3826⟩,⟨(R Z639 u15 15),(R u98 Z1942 98),(R u127 (R u119 Z2852 119) 127),Z3955⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3117,Z4161⟩,⟨(R u82 Z1332 82),Z2333,Z3575,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1781,Z2690,Z3858⟩,⟨(R (R u80 Z829 80) u96 96),Z2016,(R Z2911 u128 128),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u119 Z1168 119),Z2228,Z3223,(R u119 Z1168 119)⟩,⟨Z1403,Z2365,Z3642,Z1403⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1828 98),Z2736,Z3886⟩,⟨Z963,Z2060,Z2968,(R (R Z4078 u32 32) u96 96)⟩,⟨Z1239,Z2255,(R u63 Z3272 63),Z1239⟩,⟨(R Z1446 u96 96),(R u63 Z2390 63),Z3737,(R Z1446 u96 96)⟩⟩,⟨⟨Z532,Z1886,Z2793,Z3928⟩,⟨Z1032,(R Z2114 u97 97),(R Z3013 u114 114),Z4127⟩,⟨(R Z1285 u81 81),Z2283,Z3445,(R Z1285 u81 81)⟩,⟨Z1508,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3774,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩,⟨(R Z590 u16 16),(R Z1899 u97 97),(R Z2804 u114 114),Z3935⟩,⟨Z1051,(R u34 Z2128 34),Z3087,Z4136⟩,⟨(R u18 Z1299 18),(R Z2302 u61 61),Z3524,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1746,Z2647,Z3831⟩,⟨(R u80 Z713 80),Z1969,(R Z2880 u55 55),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),(R (R Z3122 u123 123) u128 128),Z4167⟩,⟨(R Z1364 u59 59),Z2343,Z3591,(R Z1364 u59 59)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R Z1798 u97 97),(R Z2696 u114 114),Z3873⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨Z1186,Z2235,(R Z3228 u125 125),Z1186⟩,⟨Z1423,Z2371,Z3686,Z1423⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1841 98),Z2755,Z3906⟩,⟨(R u18 Z983 18),Z2091,Z2978,Z4109⟩,⟨(R Z1256 u17 17),Z2261,Z3327,(R Z1256 u17 17)⟩,⟨(R Z1471 u61 61),Z2456,Z3756,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1536,Z2604,Z3805⟩,⟨(R u80 Z610 80),(R u34 Z1911 34),(R u127 (R u119 Z2840 119) 127),Z3939⟩,⟨Z1064,(R u98 Z2148 98),(R Z3093 u59 59),Z4153⟩,⟨(R u82 Z1319 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3540,(R u82 Z1319 82)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1764,Z2656,Z3837⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z1984 u7 7) u55 55),(R Z2884 u55 55),Z4039⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),(R Z3198 u61 61),Z1129⟩,⟨(R (R Z1388 u75 75) u95 95),Z2357,Z3613,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z372,(R u34 Z1802 34),Z2710,Z3878⟩,⟨Z935,Z2051,Z2958,(R (R Z4069 u32 32) u96 96)⟩,⟨Z1201,Z2241,(R u63 Z3246 63),Z1201⟩,⟨Z1430,Z2377,Z3718,Z1430⟩⟩,⟨⟨(R Z509 u66 66),Z1855,Z2767,Z3913⟩,⟨(R u82 Z1000 82),Z2097,Z2992,Z4113⟩,⟨Z1268,Z2267,Z3335,Z1268⟩,⟨(R (R Z1495 u95 95) u125 125),Z2472,Z3761,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z1566 63),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨Z628,(R u98 Z1932 98),(R u127 (R u119 Z2847 119) 127),Z3950⟩,⟨Z1076,(R u98 Z2157 98),Z3111,Z4157⟩,⟨(R u82 Z1328 82),Z2330,Z3560,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1777,Z2678,Z3847⟩,⟨(R u80 (R u79 Z812 79) 80),(R u119 (R u71 Z2003 71) 119),(R u119 Z2891 119),Z4046⟩,⟨(R (R Z1155 u7 7) u55 55),Z2223,Z3220,(R (R Z1155 u7 7) u55 55)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2362,Z3637,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u80 Z396 80),(R u34 Z1814 34),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z952,Z2055,(R (R Z2964 u123 123) u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z1233 u96 96),Z2252,(R u63 Z3267 63),(R Z1233 u96 96)⟩,⟨(R Z1442 u96 96),Z2381,Z3724,(R Z1442 u96 96)⟩⟩,⟨⟨Z521,Z1872,Z2781,Z3917⟩,⟨(R u82 Z1011 82),Z2109,Z2998,Z4122⟩,⟨Z1280,Z2274,Z3397,Z1280⟩,⟨Z1500,(R (R Z2482 u111 111) u128 128),Z3769,Z1500⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u98 Z1735 98),(R u119 Z2626 119),Z3827⟩,⟨Z671,(R u98 Z1943 98),(R u119 Z2855 119),Z3956⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128),Z4162⟩,⟨Z1341,Z2336,Z3577,Z1341⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1789,Z2691,Z3859⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2019,Z2912,Z4053⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2229,(R (R Z3224 u125 125) u128 128),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1404,Z2367,Z3680,Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1829 98),(R u119 Z2739 119),Z3895⟩,⟨(R Z966 u81 81),Z2064,Z2969,Z4103⟩,⟨Z1242,Z2256,Z3317,Z1242⟩,⟨Z1447,(R u63 Z2394 63),Z3738,Z1447⟩⟩,⟨⟨Z565,Z1887,Z2794,Z3929⟩,⟨Z1037,(R Z2115 u97 97),(R Z3015 u114 114),Z4129⟩,⟨(R Z1286 u81 81),Z2285,Z3488,(R Z1286 u81 81)⟩,⟨Z1509,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3784,Z1509⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
