import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 129207314800843) (lf 1711436585663037500)) (node (node (lf 9961593105863934033926) (lf 128656685744206) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 3288719405) (lf 8929206034056095482002) (lf 3309875)) (node (lf 17044376608787) (lf 31339772698647) (lf 8634112179769926238370) (lf 3391851)) (node (lf 10671571094) (lf 139100905906333) (lf 139104127639757) (lf 1876120))) (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 14832738507) (lf 3219847)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 12765570287955625001034) (lf 3408193)) (node (lf 102815008792731) (lf 466985) (lf 1612345848116297766) (lf 3375481)) (node (lf 88521290514576) (lf 1630403) (lf 1657386792259289136) (lf 119857237147676))) (node (node (node (lf 900812294115631238) (lf 113262180548666) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 13960339658) (lf 3211543)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031319405306755432466) (lf 8389369947) (lf 3195211)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 132506789404841) (lf 3539327)) (node (lf 1417385) (lf 1468229558381068294) (lf 16443662547) (lf 119857371365406))) (node (node (node (lf 95118293082253) (lf 1597541) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 132505178579089) (lf 3326245)) (node (lf 118208171532435) (lf 3825639445) (lf 995415378645057692) (lf 3375457)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 129207784521898) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 1990887) (lf 13825064995)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (lf 15637749927) (lf 8043708269824413548682) (lf 139104664527037)) (node (node (lf 114910844559501) (lf 14631485530) (lf 114910844559501) (lf 114910844559501)) (lf 3288702993) (lf 16443482325) (lf 3424567)) (node (lf 32437539397643) (lf 1396146674501730326) (lf 827491) (lf 3244397)) (node (lf 2214846481) (lf 4094107697) (lf 9298240007368016167116) (lf 16241590386))) (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 15906513101) (lf 3293443)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 121510733439179) (lf 3522881)) (node (lf 102814874558603) (lf 101717040857240) (lf 128108608413863) (lf 3219847)) (node (lf 352291) (lf 178127595208770) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 352267) (lf 15369453626) (lf 352267) (lf 352267)) (lf 3288702989) (lf 5436465229) (lf 3391773)) (node (node (lf 1252017190627065862) (lf 133057014022256) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 133603213615283) (lf 68725718605853) (lf 3211601)) (node (lf 121506840682651) (lf 846779546229620890) (lf 1049465172316979368) (lf 9663963152)) (node (lf 1876141) (lf 118210990497927) (lf 16309313715) (lf 128653464518686))) (node (node (node (lf 2080514059) (lf 15704342595) (lf 2080514059) (lf 2080514059)) (lf 26941189349415) (lf 1728595) (lf 3326247)) (node (lf 7895918115861830975622) (lf 12148170901) (lf 778271) (lf 3162467)) (node (lf 1302559) (lf 4094074909) (lf 62129722712109) (lf 138548129792016)) (node (lf 127005338443943) (lf 58829979639883) (lf 1892535) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 14362722350) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 6241755211) (lf 139104597278908)) (node (node (lf 936845489248239752) (lf 15705227370) (lf 936845489248239752) (lf 936845489248239752)) (lf 7583703057) (lf 14430134471) (lf 3391803)) (node (lf 32437673615371) (lf 828762948696850582) (lf 1876195) (lf 3375473)) (node (lf 2214830097) (lf 175925887434800) (lf 9298240007367613317292) (lf 10940022812))) (node (node (node (lf 891803995751907463) (lf 15369420854) (lf 891803995751907463) (lf 891803995751907463)) (lf 102816082649227) (lf 1695823) (lf 3449251)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 63225610018867) (lf 120960977617098) (lf 3227973)) (node (lf 120407194820755) (lf 33539064487979) (lf 15503777959) (lf 3441021)) (node (lf 1400995) (lf 1679561) (lf 64329148555347) (lf 10603487262))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 5436448785) (lf 3440927)) (node (lf 118207768879251) (lf 133603213598867) (lf 12839492372788972978204) (lf 3293523)) (node (lf 121506572230797) (lf 846779546229620890) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 7852679221) (lf 11677319203))) (node (node (node (lf 5301985297) (lf 16241279043) (lf 5301985297) (lf 5301985297)) (lf 1360113478899417126) (lf 120410953392339) (lf 3309867)) (node (lf 101715094462613) (lf 16443187381) (lf 761889) (lf 3408231)) (node (lf 2080595991) (lf 8389107741) (lf 68727060930637) (lf 11678187566)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 958521) (lf 1876131)))) (node (node (node (node (lf 188423) (lf 126455514972206) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 5436448781) (lf 3129438)) (node (node (lf 1204243) (lf 14630559834) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 118211594469526) (lf 3522875)) (node (lf 50031738707979) (lf 3825655849) (lf 1892455) (lf 3391859)) (node (lf 88521357631633) (lf 581699) (lf 62129454063665) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 133053121708086) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 12322848423588720623686) (lf 3383707)) (node (node (lf 117108257235091) (lf 16913309820) (lf 117108257235091) (lf 117108257235091)) (lf 63225610002451) (lf 990912328639266970) (lf 3162439)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 7047274537) (lf 3408255)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 1666395641519816786) (lf 102265185058846))) (node (node (node (lf 13624369291) (lf 1753155) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 114912858316945) (lf 3195173)) (node (lf 100615582834823) (lf 1482805) (lf 121510733389981) (lf 3473755)) (node (lf 121506572181645) (lf 4094124077) (lf 130307900137643) (lf 14362476560)) (node (lf 56628540203047) (lf 13490512009) (lf 139104664576181) (lf 12482723875))) (node (node (node (lf 3154370567) (lf 119860592590926) (lf 3154370567) (lf 3154370567)) (lf 11812593834) (lf 120410953375891) (lf 3522863)) (node (lf 828746454143238280) (lf 9002857885867424759956) (lf 63229100089443) (lf 3211625)) (node (lf 87971601793174) (lf 103916399599773) (lf 110016824881924623227781164) (lf 13825671246)) (node (lf 1384489) (lf 129206509478091) (lf 68727329366109) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 120410416439435) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 14832804051) (lf 3326259)) (node (lf 32437673631771) (lf 30239992635415) (lf 8929260084949279064226) (lf 3441003)) (node (lf 1318945) (lf 851282596235411612) (lf 139104127639725) (lf 15436284006))) (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 15906480331) (lf 3227907)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 797232803100295312) (lf 12765570287955625000986) (lf 3440961)) (node (lf 120407194837147) (lf 101717107974297) (lf 1612345848116068390) (lf 3424633)) (node (lf 88521156264080) (lf 1663171) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 1138699) (lf 14362820666) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 13960339654) (lf 3293463)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 6241869853) (lf 3244363)) (node (lf 1286173) (lf 103916399648923) (lf 132506789159081) (lf 10201726992)) (node (lf 1482921) (lf 118211393167559) (lf 16443662515) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 1876163) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 132505178546321) (lf 3162407)) (node (lf 100615985488007) (lf 7852236853) (lf 1135028616360984732) (lf 3490145)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 1941613) (lf 128652524994576)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 1990871) (lf 13825761358)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 8634004080183119200394) (lf 139104127525053)) (node (node (lf 114910844690577) (lf 1753189) (lf 114910844690577) (lf 114910844690577)) (lf 7583703085) (lf 14832803989) (lf 3473719)) (node (lf 50031738724379) (lf 1396146124410372118) (lf 860261) (lf 3309933)) (node (lf 2214846481) (lf 4094107681) (lf 9298240007368016167084) (lf 16912679036))) (node (node (node (lf 11208417415) (lf 14362787894) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 14027432077) (lf 3326211)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 1080961228892078224) (lf 121510733439131) (lf 3547567)) (node (lf 120407060603019) (lf 101717040758936) (lf 15504007367) (lf 3375485)) (node (lf 417827) (lf 1646787) (lf 132506990543024) (lf 131951865233436))) (node (node (node (lf 614411) (lf 126456320278586) (lf 614411) (lf 614411)) (lf 7315267629) (lf 7583965263) (lf 3490077)) (node (node (lf 1252030384766599174) (lf 138554572243056) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 102816619585683) (lf 8389369933) (lf 3260753)) (node (lf 86322065875085) (lf 103366643826858) (lf 1925227) (lf 10939924496)) (node (lf 1876149) (lf 127008023109831) (lf 1099011914909499570) (lf 131951999451166))) (node (node (node (lf 2080514055) (lf 15705071722) (lf 2080514055) (lf 2080514055)) (lf 3288719403) (lf 63228026183699) (lf 3162411)) (node (lf 7896026202252887867526) (lf 16443154611) (lf 6376087631) (lf 3309923)) (node (lf 18144022454295) (lf 8389107765) (lf 68726792478797) (lf 10470227996)) (node (lf 100616656707719) (lf 50033081278475) (lf 1761463) (lf 14631067738)))) (node (node (node (node (lf 1597587) (lf 119858445107246) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 7315497035) (lf 139104060407996)) (node (node (lf 936845490254913676) (lf 16107880560) (lf 936845490254913676) (lf 936845490254913676)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3440955)) (node (lf 50029859659787) (lf 1515577) (lf 1908965) (lf 3457393)) (node (lf 270365) (lf 175925887434784) (lf 1974385) (lf 95667980976156))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 44535523139655) (lf 3482023)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 63225878454323) (lf 990912328639266970) (lf 3260741)) (node (lf 102815008776331) (lf 33539064487963) (lf 1908841) (lf 3539325)) (node (lf 1466531) (lf 1745097) (lf 64329148555315) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 138550948364346) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 7583965201) (lf 3490079)) (node (lf 87421443301511) (lf 8929061901273753084066) (lf 139103053766869) (lf 3342675)) (node (lf 121508719730843) (lf 102816283967642) (lf 1630362445917470762) (lf 9664225296)) (node (lf 56628003282983) (lf 8486466154191170060422) (lf 8389566517) (lf 11678277678))) (node (node (node (lf 3154370571) (lf 16241942642) (lf 3154370571) (lf 3154370571)) (lf 97318524510375) (lf 118211795902611) (lf 3326251)) (node (lf 6789122479188201341064) (lf 12685058197) (lf 6241787937) (lf 3424615)) (node (lf 10551960966121102983190) (lf 95509714816837451367415836) (lf 68727060930605) (lf 12215058486)) (node (lf 8486322024707362447522) (lf 99740291179273090748661770) (lf 860217) (lf 15435874339)))) (node (node (node (node (lf 319495) (lf 128654538260526) (lf 319495) (lf 319495)) (lf 32438747488267) (lf 7315628109) (lf 3162371)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1794139) (lf 3277117)) (node (lf 85232590957988797898440714) (lf 466999) (lf 57731273482311) (lf 3424627)) (node (lf 88521357598865) (lf 614467) (lf 1657386792527921232) (lf 13087506460))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 114912858300615) (lf 3211535)) (node (node (lf 117110136283283) (lf 128658296356966) (lf 117110136283283) (lf 117110136283283)) (lf 63225878437907) (lf 120410617757850) (lf 3211591)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 7584161833) (lf 3441023)) (node (lf 1384611) (lf 1630279) (lf 1666395641519816754) (lf 13087522846))) (node (node (node (lf 13624500363) (lf 1753283) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 132505178595529) (lf 3227941)) (node (lf 118207768879239) (lf 3825639475) (lf 139103053766813) (lf 3490139)) (node (lf 121508719730837) (lf 4094124061) (lf 129758144512202) (lf 119856431841296)) (node (lf 56628003266567) (lf 15638077641) (lf 139104664330421) (lf 12483584058))) (node (node (node (lf 5301854215) (lf 13825253454) (lf 5301854215) (lf 5301854215)) (lf 11812593830) (lf 8043744303020015894674) (lf 3211569)) (node (lf 828750302635278472) (lf 1499191) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 87971601793174) (lf 139100906021037) (lf 139104396091627) (lf 1753240)) (node (lf 3288670247) (lf 129207314784459) (lf 68727329366077) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 129206509461643) (lf 1711436585126035516)) (node (node (lf 5436219409) (lf 133054732320846) (lf 5436219409) (lf 5436219409)) (lf 3288719377) (lf 16443416787) (lf 3359031)) (node (lf 50029859676187) (lf 1396146674501828646) (lf 8929278099347788546210) (lf 3457387)) (node (lf 2214846493) (lf 1135011022429913260) (lf 139104396091597) (lf 15704719466))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (lf 90068884478223274941366282) (lf 13758980237) (lf 3260675)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 12765570287955624935450) (lf 3473729)) (node (lf 102814874558611) (lf 101717107875993) (lf 1612345298024710182) (lf 3449251)) (node (lf 1335331) (lf 1728707) (lf 132507057660081) (lf 15369207836))) (node (node (node (lf 106507) (lf 119859250413626) (lf 106507) (lf 106507)) (lf 7315234859) (lf 13893189830) (lf 3244315)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 100617462112403) (lf 68725718605901) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 1080992019110461640) (lf 85771570872336)) (node (lf 1876137) (lf 113812943986823) (lf 134706483585203) (lf 15369224222))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 1080978823360118984) (lf 3211559)) (node (lf 118208171532423) (lf 12416622771) (lf 778331) (lf 3514795)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 68727060930667) (lf 131951059927056)) (node (lf 100617059377319) (lf 58829174317131) (lf 1990839) (lf 1753123)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 8634058123378647646346) (lf 139104597410012)) (node (node (lf 792721505079361672) (lf 1876182) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288670225) (lf 16443416725) (lf 3522871)) (node (lf 32437673615379) (lf 100617327796375) (lf 893029) (lf 3342701)) (node (lf 270367) (lf 4094042145) (lf 8855504637150434525356) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 15906611405) (lf 3350935)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 121510733373595) (lf 3178821)) (node (lf 120409073885339) (lf 101716906541208) (lf 15504007335) (lf 3391869)) (node (lf 811043) (lf 1679555) (lf 132506722107568) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 5436465169) (lf 3359007)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 133603213631667) (lf 6241755165) (lf 3162451)) (node (lf 103914386186389) (lf 103366643826842) (lf 59930565173323) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 3154370577) (lf 16107044931) (lf 3154370577) (lf 3154370577)) (lf 3288719399) (lf 1522266157645053970) (lf 3244331)) (node (lf 7896026205551422750854) (lf 12685090997) (lf 6376087583) (lf 3342691)) (node (lf 2214846491) (lf 4094009373) (lf 68726792478765) (lf 10604445726)) (node (lf 100617059360903) (lf 58829174300683) (lf 133056343752886) (lf 1876003)))) (node (node (node (node (lf 873787397950750854) (lf 11677769774) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400875) (lf 6241787981) (lf 1139544861982818492)) (node (node (lf 936845490254913672) (lf 16242098290) (lf 936845490254913672) (lf 936845490254913672)) (lf 97318524526737) (lf 14430134423) (lf 3473723)) (node (lf 50031738740763) (lf 3825655861) (lf 1941733) (lf 3482023)) (node (lf 270353) (lf 175925887369248) (lf 62129722695729) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 128655075131446) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 5436465227) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 16242221170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284424723) (lf 120960977617050) (lf 3293509)) (node (lf 120407194820747) (lf 33539064422427) (lf 7584161895) (lf 3359103)) (node (lf 1859747) (lf 1745101) (lf 64329148424243) (lf 95668115193886))) (node (node (node (lf 13624254603) (lf 13825065027) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 12396716465226540220432) (lf 3522847)) (node (lf 100615985504407) (lf 8929043885775664726162) (lf 121510733455517) (lf 3359067)) (node (lf 121506840682645) (lf 1548349) (lf 1630362445917274154) (lf 13087408144)) (node (lf 56628540153895) (lf 14027399367) (lf 13724936101522781798452) (lf 12214255651))) (node (node (node (lf 5301854219) (lf 16913031292) (lf 5301854219) (lf 5301854219)) (lf 96768768688294) (lf 133605361361107) (lf 3359023)) (node (lf 720660063086346376) (lf 16443220149) (lf 1585318752055590944) (lf 3457383)) (node (lf 88521357615255) (lf 103916399665309) (lf 110016382146554406048989228) (lf 12483493946)) (node (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 206715971502136) (lf 15436374118)))) (node (node (node (node (lf 581639) (lf 131953073193006) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 7315496973) (lf 3187075)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 51133398278219) (lf 3350935)) (node (lf 87421711769747) (lf 3825655849) (lf 57731273482279) (lf 3342709)) (node (lf 88521223381137) (lf 680003) (lf 1657386792527921200) (lf 113260167282716))) (node (node (node (lf 110512261177481) (lf 12482797626) (lf 110512261177481) (lf 110512261177481)) (lf 8633913990596238000266) (lf 114363102478534) (lf 3244303)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 1810525) (lf 3342663)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 13282160193960349040680) (lf 3473791)) (node (lf 1417379) (lf 56630151012359) (lf 1666395641519685682) (lf 113260301500446))) (node (node (node (lf 909820593553113227) (lf 14631329882) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906250925) (lf 114912858284177) (lf 3260709)) (node (lf 118209782161559) (lf 4094074931) (lf 139103053717661) (lf 3244381)) (node (lf 6936696433977169445004) (lf 8389107771) (lf 129758144512170) (lf 9664503824)) (node (lf 56628540137479) (lf 14027399305) (lf 1135041812513980596) (lf 1597475))) (node (node (node (lf 5301985287) (lf 15369617486) (lf 5301985287) (lf 5301985287)) (lf 11745444006) (lf 8929188018558074372242) (lf 3162419)) (node (lf 828750302635262088) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 10738720922) (lf 139100906021021) (lf 132507057873101) (lf 14630977626)) (node (lf 3825541159) (lf 120410282221707) (lf 68726792364093) (lf 16107462768))))) (node (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 129207314768011) (lf 139104664527069)) (node (node (lf 97316510998665) (lf 138552290541646) (lf 97316510998665) (lf 97316510998665)) (lf 7583703087) (lf 14295916693) (lf 3408183)) (node (lf 32437539397651) (lf 1396146674501828630) (lf 1876069) (lf 3178861)) (node (lf 2214846493) (lf 1135011022027194524) (lf 139104396091565) (lf 16107372656))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 14832771277) (lf 3285391)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328720) (lf 12765570287405265141786) (lf 3506497)) (node (lf 120407060603027) (lf 101717040857256) (lf 15638257831) (lf 3187075)) (node (lf 319523) (lf 1859779) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 221195) (lf 12483076154) (lf 221195) (lf 221195)) (lf 4094042157) (lf 1712209) (lf 3375389)) (node (node (lf 30238650327047) (lf 138554169589866) (lf 30238650327047) (lf 30238650327047)) (lf 102816485367955) (lf 51133398229021) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 8855486620552901755048) (lf 86871082516496)) (node (lf 1482925) (lf 127008023060679) (lf 16309313747) (lf 126454441230366))) (node (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 1080978823225868432) (lf 3309863)) (node (lf 118209782210711) (lf 12685058227) (lf 778319) (lf 3539297)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 62129722712141) (lf 133050571571216)) (node (lf 96218610196615) (lf 58829979623499) (lf 1892567) (lf 1753251)))) (node (node (node (node (lf 1597579) (lf 113261375242286) (lf 1597579) (lf 1597579)) (lf 15637881001) (lf 5436448843) (lf 139104597409980)) (node (node (lf 936836693155217544) (lf 15436791910) (lf 936836693155217544) (lf 936836693155217544)) (lf 7583703081) (lf 1098999269653364884) (lf 3359035)) (node (lf 50029859659795) (lf 12282388647) (lf 958565) (lf 3285391)) (node (lf 2214830097) (lf 3825606689) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 15906480269) (lf 3416479)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 120410684874907) (lf 3195205)) (node (lf 102815008776339) (lf 1531963) (lf 127008828350631) (lf 3416479)) (node (lf 1368227) (lf 1745091) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 7583965261) (lf 3408159)) (node (lf 100615582834835) (lf 133602945163411) (lf 8389369885) (lf 3277139)) (node (lf 121506572230805) (lf 103366643761306) (lf 59930565173291) (lf 100065222246416)) (node (lf 1368103) (lf 127007486173319) (lf 8389566579) (lf 138549069316126))) (node (node (node (lf 5301854225) (lf 16107724912) (lf 5301854225) (lf 5301854225)) (lf 3154468903) (lf 1522279351784587282) (lf 3260715)) (node (lf 84122774184073) (lf 12416622741) (lf 761937) (lf 3359079)) (node (lf 2214846487) (lf 8389107757) (lf 59930564993069) (lf 1335448)) (node (lf 127005875364007) (lf 58829979607051) (lf 958569) (lf 1335397)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 7315529805) (lf 1139544861982818492)) (node (node (lf 7674638256168252833928) (lf 16913186940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 14430036119) (lf 3506491)) (node (lf 50031738707987) (lf 3825655861) (lf 2007269) (lf 3359091)) (node (lf 88521357631641) (lf 175925618933792) (lf 62129722499121) (lf 102265050841116))) (node (node (node (lf 110511187370119) (lf 131953610063926) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 5302214727) (lf 3547567)) (node (node (lf 86321931657363) (lf 16912449637) (lf 86321931657363) (lf 86321931657363)) (lf 63225878470707) (lf 120960977551514) (lf 3342661)) (node (lf 120409073901723) (lf 32439015923739) (lf 62129454243881) (lf 3383707)) (node (lf 368681) (lf 1876181) (lf 63228563054643) (lf 100066161770526))) (node (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 132505178595533) (lf 3178789)) (node (lf 118208171548823) (lf 8929061901273685835922) (lf 139103053766861) (lf 3391835)) (node (lf 121508719763613) (lf 4094124085) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 30239724199943) (lf 15638012103) (lf 139104664576213) (lf 12215148598))) (node (node (node (lf 5301985291) (lf 14362984526) (lf 5301985291) (lf 5301985291)) (lf 96768768688294) (lf 133605361377491) (lf 3457327)) (node (lf 828750302635278484) (lf 16443154581) (lf 1859683) (lf 3178857)) (node (lf 87971601793174) (lf 139100906021045) (lf 110016824868412175078228012) (lf 1597592)) (node (lf 8486322021408760414342) (lf 120410416455883) (lf 2072701) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 14027432139) (lf 3195139)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 51133398212635) (lf 3375425)) (node (lf 87421711769739) (lf 466997) (lf 1612345848116297798) (lf 3252619)) (node (lf 88521290514584) (lf 811075) (lf 1657386792527724592) (lf 14362574876))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (lf 8633913991695749628042) (lf 114363102478534) (lf 3162391)) (node (node (lf 117108525703317) (lf 133056342933606) (lf 117108525703317) (lf 117108525703317)) (lf 92487031301390908245950482) (lf 6241869901) (lf 3162443)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 132506789404873) (lf 3506559)) (node (lf 1482915) (lf 1468216364241534982) (lf 1666395090623021106) (lf 14362591262))) (node (node (node (lf 86321394720907) (lf 1876035) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 132505178595473) (lf 3309861)) (node (lf 100615985488019) (lf 4094107701) (lf 139103053652125) (lf 3318163)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 129758144315562) (lf 15369109520)) (node (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 1103514964915290292) (lf 1597603))) (node (node (node (lf 5301985311) (lf 126457662455886) (lf 5301985311) (lf 5301985311)) (lf 1450033) (lf 8929206032956583854226) (lf 3277107)) (node (lf 1269787) (lf 31339772796951) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 10738720918) (lf 139100905971869) (lf 132507057873069) (lf 1245285)) (node (lf 3825606697) (lf 129206375243915) (lf 1711436585663037532) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d32467c50d0aed 0x10e2468c291050e 0x235622588d389ce 0x235e1cc839f0a3d) (w 0x23660d381ad0a41 0x110246dc4470881 0x193246ec44507aa 0x237e34f864d8e6e)) (q (w 0x5ca470c7370d3d 0x116422048e3822a 0x1aa631b86a891cb 0x1a8c391c7250e45) (w 0x23a61cb85f511cf 0x19d2475c3db0885 0x193437046758e6e 0x18e439a861891db))) (q (q (w 0x23c639b873491df 0x23d630c88f38dc2 0x197a47bc7370d1d 0x23e60dc86b50dbe) (w 0x18cc37a48fb8752 0x1c8247fc52511fb 0x17d2478c61911e2 0x100425849018e42)) (q (w 0xe8c1d3855a9207 0x241e1dd8444920b 0x54484c3cd0889 0x243620f84429217) (w 0x243e39a87370e21 0xee2488c6190b42 0xc2489c45908ba 0x18dc32a491587ba)))) (q (q (q (w 0x246638f8708922f 0x246e0dc85770cb6 0xea42bb89190d61 0x2466119827c8aef) (w 0xd3a48ec1d904e1 0x111c221491f842a 0x248e14383969243 0x249645084c30f55)) (q (w 0x1d0239fc73f0c31 0x1954493c6190c6e 0x24a61ad87aa8cab 0x5f2495c3bb0885) (w 0x1ee2496c17f0152 0x5fa497c7b50466 0x1394444493181a6 0x24d620184449267))) (q (q (w 0x24de27284e90f81 0x1dec26181970f3d 0x24e60c184f51112 0xe5c49dc5f30b41) (w 0x5249ec69f0e22 0x227249fc1b305a2 0x19f24a0c8890796 0xafc32b867d8e4e)) (q (w 0x39c0c042bf8372 0x251618d83049287 0x251e1eb85290a91 0x9e24a4c35d0721) (w 0x95c307494b852e 0x23dc34f494d84a6 0x25462bd85a6929f 0x1e843ce84010f51))))) (q (q (q (q (w 0x25562bd855a92a7 0x5fa4abc37d0699 0x35c0bd495981ae 0x20aa4adc7b51022) (w 0x25760bd80d501ae 0x257e42d87e70029 0x3ca4b0c6390e55 0x1b943714963864a)) (q (w 0x1b1a4b2c6a70dc7 0x18c434446c78dca 0x23b647684f492cf 0x25a6396872f0d41) (w 0x25ae093812b0029 0x1b8436ac7370da9 0x25be31a869692db 0x1b6a4b8c72f0d21))) (q (q (w 0x25ac422496f92de 0x524b9c83f0fb6 0x4a44bac85d0fd6 0x25ce4b9812d024a) (w 0x25de40288750029 0x25e641f87db0029 0x18624bdc11d023e 0x249c346473b8e76)) (q (w 0x135c1fb84b6924f 0x25fe0f7827692fb 0x4f233bc6330ced 0x5209ec00f0026) (w 0x26061dc87f18fe2 0x4c44c1c1350029 0xe8c1d284b0930b 0x2626272889a930f)))) (q (q (q (w 0x1a124c5c4e51149 0x145c306498d8e6e 0x259c328498f8a2a 0x209c3eb80148ca3) (w 0x264e38a873c9323 0x20aa33cc6370cf1 0x135c1dc49958636 0x2666397872c932f)) (q (w 0x5f231ac6350ca5 0x189c33f46538266 0x732313c65d0582 0xea24cdc88d0fce) (w 0x145c307499d8d5a 0x20140e6499f8a2a 0x18b433049a19172 0xb8447c462d8372))) (q (q (w 0x100c25b42e18752 0x23e605684b48cc3 0x4bc4d1c0cd02f5 0x269e09b8180934b) (w 0x4dc099812f12e9 0x26ae09981809353 0x26b6099812f0029 0x26be19d89710d0d)) (q (w 0x9ea4d8c13102f5 0x1cbc36b49b383de 0x26de1e18442936b 0xbcc245815b0181) (w 0xf4e1d083d282b7 0x122e3df84ed1111 0x1eba4dcc4030961 0x1cd24ddc35d06b6)))))) (q (q (q (q (q (w 0x1cd630c839511c2 0xd6c3d349bd86e2 0xd6c42849bf9096 0x14d429149c18f5a) (w 0x1f4c40680149387 0x215c3f18014938b 0x272627487be938f 0x1f224e5c4e90f8d)) (q (w 0x273e3e689cd89f2 0x13a43e249d189d2 0x275627487b293a7 0x7d24ebc23104f1) (w 0xf6c2a441f5835e 0x1c4a4ecc5ab0b52 0x9842af49db8c66 0xed423349dd84a6))) (q (q (w 0x1cdc37f49df8766 0x34c066898293c3 0x110a4f1c17f02fa 0x87419e49e5879e) (w 0xca24f4c36713cf 0xe5a194c32b0386 0x153c300432b850a 0x27ae23484988a9f)) (q (w 0x9fc13d49ed8776 0xd3c05782d493df 0x1c9438d49f18696 0x14e029808c93e7) (w 0x163a39bc7370e2d 0x83c2d685a90852 0xf3422149f5838a 0x35c0cb817a93ef)))) (q (q (q (w 0xe4c47086fe93f3 0x7040e383268dff 0x12ec248844491c3 0x13a427389370f7a) (w 0x27f606b818093f7 0xe4a4ffc20b0545 0xdc44b4c60312d2 0x76444e4a01899e)) (q (w 0x14d42cd4a03905a 0x18e43e587110aca 0x16e41dc871708b6 0x1264223846908e2) (w 0x173c1e680db0886 0x28163dd85e30f9a 0x1caa503c1931401 0x1cbc34349e193c2))) (q (q (w 0x258438b4a098e32 0xadc1b385bb0c06 0x1ef4502876c92c3 0x138a502c4e909ce) (w 0xebc4c384bb0246 0xebe1d183a5075a 0xf7a4b0c4cf12c1 0x38400a4a0b841e)) (q (w 0x6042018a0d81ca 0x178c4644a0f8976 0x14542c74a119126 0x179c2f188be8b1f) (w 0x223c2f088949427 0x3944c14a159426 0x260e0bf817d0152 0x285e17282ed0699))))) (q (q (q (q (w 0x283e0c08495141d 0x241a50cc22904f1 0x253c19d490787c2 0x1dea50ec3931437) (w 0x1f9c0c189e393c6 0xd4c129823a943f 0x1c9c30d4a21869a 0x6e400086571447)) (q (w 0x289e10b821f144b 0x1c62514c5330be9 0x28241834a2b8e5e 0x173c44b4a2d8b76) (w 0xc2a518ca15145f 0x1f3a504c5bb1412 0x179444a4a338b9e 0x178c41c4a359056))) (q (q (w 0x251aca350bd6 0x285230dc61d0c36 0xf541e9461d856e 0x111422085e9146f) (w 0xc005840301d6 0x38c06f80149473 0x28f64b886f09477 0x110a51cca390301)) (q (w 0x23e40c04a3f805a 0x4d451c48f98262 0x111451b84409473 0x2906128823c946f) (w 0x28ee06a8a391475 0x85413f82791021 0x1d6419e8395050a 0x18bc0cd868f0d42)))) (q (q (q (w 0x1cac396877b0c72 0x28d40bf85cf0c06 0x287c3f382fb1476 0x32251dc4cf06ba) (w 0x73c31083090c82 0x44ca827d0c3e 0x85410e82211022 0x1a3c19d833d056a)) (q (w 0x5c3f288590d0a 0x26541c946219056 0x18e4522c69f1487 0x18861ae81690c42) (w 0x291e13e8a4104f5 0x210c3cf8a3b0c41 0x4dc0988123002a 0x1f9c44880ff026a))) (q (q (w 0x287c2738877112e 0x188649989c9075e 0x12dc213848309c5 0x257c20184410976) (w 0x6040cb80d3019a 0xd541c94a1f82fa 0x188450f877a9493 0x139c49989c910ee)) (q (w 0x6bc0d8827c8c43 0xcf2523ca47143f 0xd741c98a4b929e 0x1e5c2e78a06949b) (w 0x155a526ca4d10a2 0x214c27c835b0dfe 0x231c46088cd0f5e 0x178c2f3831b149a))))))) (q (q (q (q (q (q (w 0x18842f587730c42 0x22c0d14a4d842a 0x110c1f08a4d04f2 0x48c00a83cd088a) (w 0x3fc09a81370262 0x287c4c18a0f0306 0x7ca0d1c3af0c42 0x173c4b041f3835e)) (q (w 0x20043c887db09f2 0x543fc87d70fea 0xc6c403496192ee 0x293e18d8a06949b) (w 0xf3422284af0931 0x48c4b080e514a3 0x17ac09a81370262 0xebc31085e30bce))) (q (q (w 0x1f6c15b8a0894a7 0xd4c0ec84f90b9e 0x1f5c3fa88010fa6 0x6c40d988050ff2) (w 0x294c0c08a0f0186 0x178c2f385eb0346 0x25820d1c3af0c42 0x4dc098812314a2)) (q (w 0x68c06b8181026a 0x18842f185e70bd6 0x293c3ce41a3875e 0x2212402c5cf09ce) (w 0x139c414496189ce 0x294627388869413 0x25842f588051411 0xadc51648058bc6)))) (q (q (q (w 0x21fc42084f90636 0x16c1a784e71102 0x12ec0ab84d90816 0x5f40618495096a) (w 0x179c40281230302 0x25842e785eb1412 0x16c25d48058bc6 0x68c4028a5094a7)) (q (w 0x21e20d1c621075e 0xd4a402c4e509ce 0x11144ba82ad00b6 0x125c07280e1145a) (w 0x20b409081810186 0x29562f188a30bd6 0x18c407f86930675 0x16ec061871b0302))) (q (q (w 0x211415b835d145a 0xc6c50387a114aa 0x227445184f90b9e 0x17ac272889f105a) (w 0x262c40285e30bce 0x155a0d1c6210346 0xd5410a860313c2 0x247a4f0c34d06a6)) (q (w 0x1c0c301855706aa 0x1c6c31c86310e56 0x278415685bb0e2e 0x12d425d84bd07c2) (w 0x247e13f83968e2f 0x180a4f0c3f70889 0xd2c3c68355099e 0xadc3dc8717025a))))) (q (q (q (q (w 0x1ed2503c4e9055a 0x28b60e781d904fa 0x149406183bb0931 0x28b434386f10616) (w 0x281c2dd87190c5e 0x1f342e785eb0f6e 0x1ee238cc5e309d2 0x180c3c6813906ce)) (q (w 0x15c25e896b002a 0x11144fd84b1079a 0x1c6410a855707c2 0x275449b87030e62) (w 0x139c3de85e71396 0x13a43e685cf0f76 0xfdc50247198bc6 0x4ec00a83cd088a))) (q (q (w 0xadc3dc87170272 0x1c64318871b0b76 0x272c4ea89d3126e 0x1edc27387bd0bce) (w 0x1f342e787bb0bd6 0x1f2a38bc5e309d2 0x116c38cc5510aca 0xfdc31883b90e06)) (q (w 0x1114221871b07c2 0x11a424884710b72 0x1eec3e685cf0e2e 0x13a43de87cf0f92) (w 0x274c4e589d109ce 0x179c2f181a3126e 0x116c1dc41a38c42 0x10b421e85910c43)))) (q (q (q (w 0x12ec25b849108e2 0x1c5e15b833e8e07 0x1c5c31bc6370d31 0x4e42ff87b90e66) (w 0xf342588015097a 0x3fc02b84450922 0x158c12b82150e06 0x1f342ad85610b9e)) (q (w 0x178c20085030f6e 0x1f3c3dd85eb0bce 0x24dc4e989d50f7a 0x13a427381a31392) (w 0x156c2b186048d33 0x1e7c28184cf06ce 0xf341e7888d112e 0x173c3014731888a))) (q (q (w 0x1e7426783670e67 0x54398896b94a2 0x68c1d781310246 0x1cc62d7869909ce) (w 0x180408e83670f41 0xf342e7856312ea 0x179c28184450ab6 0x26244c5880510ba)) (q (w 0x13940d187311266 0x180a398c5af0d32 0x12624fdc4cf06ce 0x4744ba80e5079a) (w 0x16f423489fb0f42 0x24cc4c588050b9e 0x1cac15b869909ca 0x18c438d868f0c72)))))) (q (q (q (q (q (w 0x48c4b54a058d26 0x15c3988a050802 0x6c434c84e70346 0x1cc634786390e56) (w 0x604061831b060d 0x1a1c15b86990e62 0x156a398c6910c5e 0x294c00a496b89ee)) (q (w 0x3940708a05892a 0x6c434c83af0302 0x281c1ae898a940f 0x281c1ae8896940f) (w 0x1cc438b833901fe 0x140a398c215056e 0x109c2ad843d0a56 0xd340ab84e3085a))) (q (q (w 0x11f405680b302f6 0x4dc25d84b70906 0x216c43b88430802 0x139c0d18933111a) (w 0x3840c044e38d32 0x16bc39884e3140f 0x1a62516c6990362 0x3945024a538302)) (q (w 0x1cc42718a2d14a6 0x1a641d781b10b5e 0x28b62008908940b 0x15c0988841002a) (w 0x68c1d78a05026e 0x1cc4271869909ce 0x1e82502c1b10b5e 0x13942e78121149e)))) (q (q (q (w 0x294e0618180949f 0x211452789fd0ef9 0x1cc42718a051316 0x16bc0d8869909ca) (w 0x24cc2f5882c8e63 0x242e098890a93fb 0x156c12b870300ae 0x20a4381c5030802)) (q (w 0x6c42f585e71062 0x48c51d879e940b 0x20ac271889701fe 0xebc50288770362) (w 0x27f427386990b5e 0x138e0d184e50e62 0x120c23e80df0301 0x100427184bb096e))) (q (q (w 0xebc50288771056 0x68c2d7873113fa 0x138e34c84e709ca 0x16441dc845b0881) (w 0x171c2ad8257085a 0xebc25d84b708ea 0x147a398c1a30802 0x18142f7856312d6)) (q (w 0x18bc39586f113f6 0xeec34786910c72 0x133c1b38445067a 0x4dc09188430f3e) (w 0x2254200873101fe 0x68c446889710ee 0x285410a869909ce 0x22d438146f189c6))))) (q (q (q (q (w 0xebc37885e3110a 0x6c434c84e70346 0x1bc62718a150a32 0x1c0e49985e31145) (w 0x138e27284e30de2 0x200420085030ac1 0x1492378c885116a 0x1bbc408873183b2)) (q (w 0xeec017863904fa 0xd9c30284450e56 0x12f4421879f12be 0x4dc0988123026a) (w 0x171c2b184bb0962 0x10042b0855f09ee 0x1bc42f1889710ee 0x28d428c8703075e))) (q (q (w 0x139c27281a3142a 0x1112377c4e30d32 0x10042b085030a56 0x68c44687e710ee) (w 0x1bbc2d784e309ce 0x140a378c699075e 0x6024b5c1b50a22 0x28ee3f18a05941a)) (q (w 0x158420384e70802 0x1bbc2d785e712d6 0xebc37881a309c6 0x23dc3954a558d32) (w 0xadc1b389fb0676 0x4dc09188410f3a 0x29442e78a5501fe 0x25ac2b084011412)))) (q (q (q (w 0xebc37885eb0bce 0x138c34c84e70346 0xcea1d7c6ef0b5e 0x1cac31c868f06ba) (w 0x293c42282b701fe 0xd74300468f89ca 0x293c422868f0de3 0x28340c084e50b9e)) (q (w 0x15742b08563080a 0x1fac4fe85e70a06 0x26244c5880510ba 0x1bbc2d783af1266) (w 0x68c272869909c6 0x15c02c85608347 0x138e10a833c875f 0x21da347c4010889))) (q (q (w 0x1a6627389330802 0x28ea377c31b072d 0x100420383a309ce 0x15ec2ae498b8d32) (w 0x13943f58a0493f7 0xe8c4c58805080a 0x13a43de498b8d32 0x24dc2008a0589ce)) (q (w 0x293e2e6860c9477 0x2872528c02f04f5 0x12242704a1d86b6 0x8cc13c4a558c26) (w 0x295652a860e94af 0x1faa52cca0d02fd 0x296452dc7e30802 0x262c02c84e509ce)))))))) (q (q (q (q (q (q (q (w 0x297651d83a30d32 0x297e2e683550c21 0x1e74530c2b71439 0x4dc0918a639082) (w 0x17ac4028a0912c2 0x139c07f86990bc6 0x28ec4c58a5d0306 0x299e2bd860c94cb)) (q (w 0x11fc241848513be 0x4bc1e684430932 0x1e824efc5e31352 0xadc50e877d032e) (w 0x3fc0c189df108a 0x283452e89fd0e06 0x1642738a5b0746 0x68c34c8a3b1316))) (q (q (w 0x262e532840109ca 0x10044c5819b0ef9 0x28ec52e84e514ca 0x277e18d89fc9317) (w 0x277c200831b1411 0x1a642f584e51316 0x262e274876c8d33 0x242e50781351215)) (q (w 0xe541ad89a71085 0x166c38986330d4a 0x224c29a84530522 0x158c2bd87590f3e) (w 0x156c06a819b032e 0x1f9c42d85030ef6 0x17a42f5888f111a 0x16bc0c186990346)))) (q (q (q (w 0x20a2389c31b146a 0x209c41587d71216 0xc6c34c84e70e26 0x242e27487b68e27) (w 0xc6c38989c90bd6 0x287618d87b68e27 0x6c44c14a3b89d2 0x178c2f3896b0ac2)) (q (w 0x260c18d88269307 0x216c3f389e294b7 0x1a643898a5b13c7 0x297615b85be94b7) (w 0x272251dca5b1475 0x1c4c51d85eb13c6 0x17942f485028e27 0x6d41d3850293c7))) (q (q (w 0x1c4c27289de9477 0x6c402b8a588e27 0x29844224a5b82fa 0x66407f89a90f42) (w 0xf0c24b84670302 0x60c2228441079a 0x21744fe870314b6 0x201449b871309ca)) (q (w 0x156c2c0857b0ac2 0x24cc2f385e31476 0x296e0d186991312 0x111422083c308cd) (w 0x25ac0d8856094cb 0xe942f385e3141e 0x17bc2dc4a698976 0x54528823894d7))))) (q (q (q (q (w 0x12dc47c8a39026e 0x119c269819b0116 0x160c2bd85810772 0x15842ad81b10a2a) (w 0x111422083d50742 0x265e269899688cf 0x17b42e38a398962 0x6d428889e30a56)) (q (w 0x11041ea83a108ce 0x135c4c04467888a 0x12c409a813109a6 0x119c2488a69079a) (w 0x111422083a107aa 0x119e52d86990346 0x12441e489850975 0x12ec0ba84988a57))) (q (q (w 0x156c28a83b90a56 0x6c40d184d709a6 0x178c2f3896b0ac2 0x6020bac69914b6) (w 0x215a2e3c4ab092a 0x171c0ba498189ce 0x5d6233898114b6 0x4dc09184e714c5)) (q (w 0x25840ba84b701fe 0x1a642f585e31412 0x119c0c18a5b0e26 0x171e273887682eb) (w 0xee20bac46702ea 0x12441e184b109a6 0x160450284450742 0x179c2f18a3b0ab6)))) (q (q (q (w 0x5d4233c9c913a6 0x5d652d86990346 0x296c34c84670345 0x125c016895e88cf) (w 0x26044c185c68e27 0x4d40988713088a 0x1a64233817d02fe 0x1eea0bac17514b6)) (q (w 0x119e4ea801509d2 0x1a660e385df1299 0x1c4e23c80a90931 0x155c18d81930dfd) (w 0x13a43e487b70f1a 0x179c4e589d10bd6 0xd544e485e302ea 0x1bfe49b81a309b6))) (q (q (w 0x18424a6c0d10931 0x260e1a589f105d6 0x184c4c182570475 0x16e42b18a4e930b) (w 0x28ee34c823a93e3 0x28ec4c1837705a9 0x100c25784a91442 0x124423c8471088a)) (q (w 0x12624c1c5e30bd6 0x134c05583b90786 0x12ec25a82d50746 0x178c2f5897d06a6) (w 0x183422d858c949f 0x1ed2528c5df0772 0x9fc1c84a5b89d2 0x1bd429085330426)))))) (q (q (q (q (q (w 0x1a2c31c86330d3e 0x9418483290d0a 0x126406180db0056 0x4e423383cd0636) (w 0xdec0e6823b149e 0x178c4e8835506ee 0x296c2f5890b03b2 0x28144c185e71396)) (q (w 0x272449b89d313aa 0x12d2012c1a302ea 0x119c26986398272 0xfdc1e183cd0772) (w 0x27240d184410886 0x1a1650289d3126e 0x253424c80db08cd 0x1a2e50289c90876))) (q (q (w 0x111409c83cd08cd 0x281449b89c90976 0xd3c2698a3a949f 0x12b44c24a63896a) (w 0x17ac0128a4f14c6 0x275450289830bc6 0x5d44e4893713a6 0x100c25d40258346)) (q (w 0x68c4c180250276 0x274c49b89c902ea 0x26e2012ca0513aa 0x111424883c3132e) (w 0x265a4c1c00f0806 0x111425883a10786 0x293e27487c8930b 0xf0c221868b1315)))) (q (q (q (w 0xe8c4c184d30772 0x27244e9898507ee 0x1a2e50289370346 0x1a5438ac7150e09) (w 0x87438b85571317 0x13a43e687b914c7 0xf8434584b501fe 0x274c49b81a3130a)) (q (w 0x179c4e589d1140a 0x27242f5890b0bc6 0x9452d8175149e 0x7040e18a50804b) (w 0x12a41dc891503e6 0x1114221846707ee 0x1254248847908e2 0x17ac0ba8025074a))) (q (q (w 0x28144c185e30bce 0x68c4e4893713a6 0x184c17a860c804b 0x116c528858d03e7) (w 0x974306468b8772 0x71c34c85df04f2 0x11c425484430d16 0xfdc1d185e30922)) (q (w 0x95c12e82788d17 0x94c12c82789217 0x272e4858613122b 0xac523834504f9) (w 0x184c24c80a908ce 0x274c502898302ea 0x12d401281a31392 0xac24c49d1926e))))) (q (q (q (q (w 0x169413d871308ce 0x260c21d89d10b1a 0x24dc1fb868b096a 0x5d44e489d3140a) (w 0x119e0d180251396 0x7dc389c20504f1 0x1a141e68a47047a 0x27544e584670886)) (q (w 0xe8c4c185e70bd6 0x274c50280250d16 0x68c0ba89c9126e 0x81401581f688cf) (w 0x177a342c27904fa 0x1bfc1a6860f05d6 0x85434c858d047a 0x110c22d84990d0a))) (q (q (w 0x134c25683b90786 0xf841fb868b08ce 0x17ac4ea81750746 0x28144c185e30bce) (w 0x68c4e4893713a6 0x12444c24025804a 0x274c5028025088a 0x960d189c9126e)) (q (w 0x4d409887f11309 0x125c0c084910742 0x13943f54467879a 0x1a6653087a08d17) (w 0x3fc0128975023a 0x1c0c42289fd0306 0x47c34c46ff89ca 0x1c0c4ef88450dfe)))) (q (q (q (w 0x60c07f84e513fa 0x60434589ad02fe 0x1a2e1d08025092e 0x291c34cc05704f9) (w 0xf34233868a8dff 0xee2233c0250346 0x139c3f1887d0a56 0x201425884d309ae)) (q (w 0xe8401281a308ce 0xbd42ef44678922 0x14ae21186130c1a 0x102c43e84ad076a) (w 0x178c0ba81a3100a 0x1084295468b80b2 0x68c4c4840d076a 0x1c5a295c5e302ea))) (q (q (w 0x76410e8525147a 0x287c3e987db09f2 0x1fe43eb87f51002 0x1a2c1e689a9002a) (w 0x17ac0ba84e509ce 0x3fc1dd85e30bce 0x119c02c852b0262 0x9424b81810742)) (q (w 0x1a2e15b833a88cf 0x12bc01280e50931 0x1c0e23380590a56 0x1c5e00a8a1f1389) (w 0x16429581310e06 0x283424c4703804a 0x1c0c53187db0fc7 0x12bc012813701fe))))))) (q (q (q (q (q (q (w 0x119c1f080590a56 0x1f6e3fc87e28e07 0x12bc01281750e06 0x1c0e23380590a56) (w 0x179c27c87f50fc5 0x16429584af004a 0x5d43ed870308ce 0x16429584af004a)) (q (w 0x20043f1470388ce 0x14ac25780250bc6 0x1f8a3edc46700b2 0x12bc3ed87030fae) (w 0x17ac01280590a56 0x13943be452b88ce 0x1c0c50787788e07 0x14ac0c080d709ce))) (q (q (w 0x1cbc3804703804a 0x35c3b787028faf 0x14ae012852b0302 0x1c0e0c084950975) (w 0xcea3edc4e7138d 0x1c6c318869306b6 0xadc24c84690b7e 0x21fc420879d09f2)) (q (w 0x179c0ba84e71102 0x178c4b085eb1412 0x394091813701fe 0x1c0c09a81310fb6) (w 0x14ac2228805004a 0x11144c0452b88ce 0x119e233852b0746 0x18bc34389950609)))) (q (q (q (w 0x14ae17d833f0d22 0x1a1e26984750961 0x10a425885c10c19 0x170634383b909ae) (w 0x20440ec821d0a55 0xf3c15b86ff111e 0x4dc4af8843005e 0x23e425b80ff026a)) (q (w 0x22540ba8891004a 0xe841ea888d0b82 0x24cc2e38441088a 0x154a295c4670346) (w 0x204410e833d1316 0xd542b186ff09f2 0x1844306802f111e 0x12144af88430bd2))) (q (q (w 0x3fc09a81371056 0x23e425b852b08fa 0x170444a89970962 0x5d40d18891111a) (w 0xf541d08933004a 0x119c2e384450882 0x1a541ad833c8a57 0x11f22e0c7050c66)) (q (w 0x17042aa4687890a 0x1c6e22d84428b83 0x523edc5a50b19 0x1f8e3bd80d3019a) (w 0xe8c01281370302 0x24cc2e3852b0806 0x923f5c4670fce 0x14ac20183a30fc6))))) (q (q (q (q (w 0x119c3f389330b8e 0x20162b186128fc7 0x1a4419e855506aa 0x1f6c0f946918e02) (w 0xbc0f38443039a 0x204437f89cb04f2 0x22344488215043a 0x79c4cd47018fce)) (q (w 0x1d6247cc6ff1396 0xe54142877b0336 0x183417a88f91022 0x18cc38285550ac6) (w 0x60c1aa833d0d2a 0x1a4431786a102fe 0x1f9c09880150e02 0x171c1fb83a30806))) (q (q (w 0x60407f8933095a 0x1fac42180250fc6 0xf840ba84671122 0x1702317c1a30a56) (w 0x1c0431786130ac6 0x48c25680150f3e 0x1f8c0c080ff0262 0x22443f387eb1086)) (q (w 0xe8c1f083f70806 0x119c49985c70a56 0x9601281750346 0xc120bac6370671) (w 0x15420d1c6310d12 0x122430944678ac6 0xe8c1d284ba8a57 0x171e39386cc8b83)))) (q (q (q (w 0x1c9c35f462f8d5a 0x18c61d483f10d5a 0x12ea319c5cf110d 0x6c451046898802) (w 0xa143b2469186a6 0x99c1438695903a 0x1a5646886948d7f 0x167a366c5650c09)) (q (w 0x1c9437947018aca 0x1c161e584448de7 0x10f2392c02f087d 0x4c40c047e38786) (w 0x1fae0e382aa8fcf 0x169c2d5820d0a91 0xaa40e082a691f3 0xaa602c8440854f))) (q (q (w 0x111249bc7150aa9 0x1dbc00a49618742 0xe8c4b0476f8eee 0x451186ac92c3) (w 0xad451246ad8752 0x6ec00a4981855e 0x26261ed83b88377 0xd4a4c5c13502f9)) (q (w 0xd5430949ad859a 0x27460ec888e9393 0xee2280c5110a01 0x12da01ec1c5007a) (w 0x1d3a4e9c4d707f6 0x184441049d580da 0x189e31381b893bf 0xc8420e824f11f5)))))) (q (q (q (q (q (w 0xe4c0a38605063e 0x107634f86470e56 0x191e25d84210969 0x193a297c52f12d5) (w 0x26d439c49fd8e5e 0x282630c84a1140b 0x140a506c4e50982 0x1ab2281c5e30bce)) (q (w 0x10721f1c3e307d6 0xfae0c28371020a 0x12d425880590815 0x283e1b88392883b) (w 0x288617585c50bbd 0x288e2ab83370b7d 0x1b5a51ec5650aa1 0x45425288e313fa))) (q (q (w 0x27f629985ac8daf 0x293e1f481050949 0x294617582f50695 0x129252dc10302e5) (w 0x1c4c13e4a618982 0x298e1f084408e27 0x5fa2c0c5810ab5 0x4840be4a698336)) (q (w 0x249e493830694db 0x5ca0bbc19b02ed 0xd541a74a6f8caa 0x29ce225859a94e3) (w 0x186232ac65511c5 0xdf43c947398e72 0x29d626084c31042 0x1ce24efc4c113be)))) (q (q (q (w 0x17fc396c72d0e5e 0x277e25e89de94ef 0x1dc235bc6b70751 0x264c37a4a7981ee) (w 0x207429a851f0c32 0x264e06e87708deb 0x29ee3a6806f0f69 0xcfc53ec6370e81)) (q (w 0x60c0be4a7f8c32 0x1a36355868c9503 0x1aae1dd84470879 0xc2a541c5e31021) (w 0x243c30c4a858d1a 0x2a1e29a851e921f 0x1102358c6b10751 0x45419f4a89880a))) (q (q (w 0x2a3608a84a49517 0x186235ac6b50751 0x92c2bb4a8f89da 0x1cf639e86188aef) (w 0x1ed43c9811f14b1 0x60c0c6819312b6 0xea23e9c80d0fa6 0x1b9436d462f8c5e)) (q (w 0x296609d84ba8db7 0x206253eca7d0c31 0x2fc24746f58dea 0x2a4606a817e891f) (w 0x2932549ca7d0675 0x239c1c949939326 0x1304306882091cf 0x23cc27a4a95897a))))) (q (q (q (q (w 0x13d2479c4c1151e 0x28142514a8f91ea 0xe9c4b54a058c32 0x14be1d0852e92d7) (w 0x11ea280c1b50a01 0x145c2ef447b874a 0x14160da85048bbf 0x11fa16ac1b305a9)) (q (w 0x6c411c447f874a 0x8f60d8823c8473 0x102211dc1b10475 0xe9423e44098746) (w 0x12061d2848088fb 0xb5a0fbc1af03ed 0x144c4a342d78366 0xf461d083d0928f))) (q (q (w 0xb4a2eec5170bb9 0x6c411f42d38366 0x10361d1840c847f 0x102a2c6c5150b19) (w 0x144c2a2440b8746 0x151e28985468a8b 0x16222c8c5150b21 0x14542c545898a2a)) (q (w 0x152628985488b17 0x2902343c3a50d0d 0x6d44f14a418362 0x288628b8a2093c7) (w 0x892281c1b50a05 0x142c29e42258352 0x175628785d48a7b 0xfd21e0c3990781)))) (q (q (q (w 0xe6c1f943f58736 0xfc61cd83f087e7 0xb02113c1a9044d 0x6ac15e42c18356) (w 0x77e0d381de857b 0x15d22bcc50d0af1 0xe7423645758a1a 0x11be1ce846e88db)) (q (w 0x78a111c1a90445 0x69c0f041e3834e 0xefe1cc83be83c3 0x13ea27ec1ad09f9) (w 0x6b427f44fb835a 0x1f6e28a87da89ff 0x2982471c4ed11c5 0x287c3424a6189ca))) (q (q (w 0xafe0d582be8d0b 0x289a499c9331271 0xe6c1f149398352 0x287e0d88a3a87c7) (w 0x2479c4e911e5 0x18ac00046298c52 0x187e30f80008c57 0x2311c6230001)) (q (w 0x195c0dc40018c4a 0x195e32c81b88c4b 0x6e232cc65b0371 0x197c0dc465b8cba) (w 0x197635783a88373 0x18621d4c6b30751 0x1cbc32446198e82 0x192e372864a8c93))))))))) (q (q (q (q (q (q (q (q (w 0x1ae232fc7270dd1 0x1c9c31f46af8e4e 0x198e39386628c7f 0x1b02335c7270cd5) (w 0x1ca430f46b38e52 0x195e39486568c3f 0x188a32ec7290cb9 0x1c7c32c46238e3e)) (q (w 0x1ac638f86b08cb3 0x1b2a337c70f0cdd 0x1c3c00046b98e1e 0x196e387865a8003) (w 0x190a1d4c70f0751 0x1b7c36846438dbe 0x18a636f86288d83 0x19a235ac6df0d69))) (q (q (w 0x1a7433946698d3a 0x1a0e34e86828ce7 0x52315c69d0c55 0x6fc00a41af835e) (w 0x6d60da8014837f 0x520d2c1a50029 0x6cc00a41b18362 0x6f60de80148367)) (q (w 0x5234ec7ef0029 0x1fd400a46cb8f66 0x1b7e40080148da3 0x52372c7fd0029) (w 0x1fe400a46e98f22 0x563a580148e1f 0x732003c0070399 0x440e6400d801a)))) (q (q (q (w 0x7363ef81cc8023 0x13ea27ec39f09f9 0xe7c27f44fb873e 0x13f628484fc89ff) (w 0x13fa27dc50909f5 0x218c3f844ff8a12 0x1c9e1d385008e3f 0x251a282c5110a09)) (q (w 0xe9c4f147298412 0x1d062428a208e5f 0x6d2281c3a70a05 0x1f740d241b5874e) (w 0x1a76430869c834b 0x1f6a0e6c8630399 0x1eec365474b8852 0x1b4643386d08d97))) (q (q (w 0x1b9236fc8730dbd 0x1e6c37446e590de 0x1c3e435870e8dd3 0x1b5a00ac7550029) (w 0x15242d646d789da 0x1e462c7825d0382 0xe242fa47b391f2 0x2664390859d0c02)) (q (w 0x1cf439c88ef13b6 0x3400381b28fb7 0x1fbe1ad83928fbf 0x28223f8c9b50e71) (w 0x14e447d47f587d2 0x1ff602b823a8ff3 0x167a400c8ef0d3d 0x161447c4863921e))))) (q (q (q (q (w 0x16b412e858e90cf 0x1c5439e49478b4e 0x278e40d881d147a 0x288630882610b19) (w 0x5f2513c36f0c59 0x243c2cd4a3b823e 0x2a5e056847a921f 0xe5a54cc0e502fd)) (q (w 0x1a7c1ca4a9b9002 0x4400389c4953b 0x15944314a9f801a 0x2a8623484b490c7) (w 0x128c252846b07c5 0x1cb430143e389d6 0x2a9640083929547 0x12842dc854d0bfd))) (q (q (w 0xf4c221454d9332 0x1842553c40d0006 0x5cc3da4aa9890a 0x2ab61be86109557) (w 0x1584557c2570b21 0x264c53c4ab18ab6 0x1ad438549938626 0x934559c57514f3)) (q (w 0x2ade2f38818956b 0x1be632b86f90a79 0x110255cc0e302fd 0x36c4e24abb895e) (w 0x15c447d4abd929a 0x28843064abf8ae6 0x2b062008ab09443 0x1cd2561c3450471)))) (q (q (q (w 0x13242514ac586ba 0xbd43094ac7820a 0x184c17a85de9593 0x10842ad42f58c1a) (w 0x154412285789597 0x2a7a567c557159b 0x18bc2374a9f902e 0x12f453a861288df)) (q (w 0xf0600e83c094eb 0x90419e48d591aa 0x18440dc880906aa 0x20542e685d113be) (w 0x16e2568c4bd0fa2 0x127c27d8ad1093a 0x1aec37588d507d2 0x14d429d865d0d6a))) (q (q (w 0x202c40a859b0b3e 0x186431b844b097e 0x1cfc363873b13e6 0x154246ac8ef0e22) (w 0x15ec40d83e909f2 0x264c1c94ad18ac6 0xbd4309848d06aa 0xf0254ac4bd152a)) (q (w 0xfa42a8843909f2 0x235440e857b1036 0x1f5c3638a950ac6 0x186439c873f0d52) (w 0x13bc32e86bb0b5e 0x202c40a84bf09e2 0x137c1dc48d59022 0x3fc0bc4ad389ba)))))) (q (q (q (q (q (w 0x264c17b860e95ab 0x2a7c1ca839706aa 0x1d3413f82a1053e 0x13d4223844d0b56) (w 0x2a7e3e984f49327 0x2a0c40f4ad78896 0x2b6e316870c95b3 0x129a56eca5d1011)) (q (w 0x1aec1e04a239446 0x2b7e277865d0872 0x14ec2d081ff0be9 0x17d429a84fa95c3) (w 0x6e416e82df0b76 0x15c435a86eb15c2 0x276c2ff86030ae6 0x1cf44f987231332))) (q (q (w 0x112c2e7873b0e72 0x2b962b285fe95c7 0x266426085cf15c6 0x234449e4ae38e72) (w 0x130c3c98771033a 0x2b5a468c18309ea 0x20443b8873f0dc6 0x2b8c46a882095af)) (q (w 0x234440a880b0fa2 0x112c477873f0dc6 0x7ec0dc48d195ae 0x1dc43e9881091ab) (w 0x264e2bd899295c7 0x17fc301824d0ae9 0x264c41085cf15cf 0x13d422486b10e12)))) (q (q (q (w 0x2074405881515c6 0x1ce44cc86190d52 0xf8a4c9c81b1022 0x1ed40828a6f0032) (w 0x1d340ce819b0f26 0x20540c184f5089a 0x1c242ba4ae38fa2 0x13d40b6895a95d3)) (q (w 0x13e4567416d81fe 0x1ce43eb85e71032 0x2bae2f388f892b7 0x17ac2d38a4d1451) (w 0x256c2e785ff0ac6 0x266439d8723103a 0x1ac438483e90e72 0x12940b684470892))) (q (q (w 0x1dc4571899307d2 0x234440588151022 0x5b639f86e30db6 0x2b4440d83e915bd) (w 0x12fc40588150af6 0x29ea384c4c11042 0x208454a819d032e 0x204426187930982)) (q (w 0x1f5c384877109e2 0x186439c86c70d52 0x20740b685af0e7e 0x169a0b6cad911a2) (w 0x16a21ebc3d707aa 0x10e21edc5ab07b6 0x108c20543c18782 0x1ac436e84d08e13))))) (q (q (q (q (w 0x16e4051846c89a3 0x4ac4e246dd8b76 0x234625884b708f2 0xfd621c804b07e9) (w 0x146c2fa85eb1499 0x13bc55b84f907ea 0x202c40a86b10d86 0x1b1c36e85cf0996)) (q (w 0x1cec39f89f30e46 0x132c2e7899d0b8e 0x2aaa1fac80b102a 0x204221cc0c301ae) (w 0x106c2bb451b956e 0x15de29a859b0b42 0x94c2038ac30969 0x184c2ad855d090a))) (q (q (w 0x20742bd8a6705ea 0x202c40a854b0aee 0x14644b58821097a 0x17c452486108d63) (w 0x26742e386dd0b9a 0x256e27c880b102a 0x264e20d84110aa1 0x27cc30c86a912b5)) (q (w 0x13e44c9881b0e76 0x276c28d86b11036 0x208439c873d0fae 0x204425e85af07ea) (w 0x13bc278816d1026 0xfd640885e3103e 0x146e35a870b15cd 0x152c28d8449153d)))) (q (q (q (w 0x164c3b8880b102a 0x18bc36e46b18b9e 0x206c27c856b0c5f 0x266437185ff0d62) (w 0x1cec39c873f13e6 0x207c2e785e71032 0xfd42f1880b102a 0x8e2358c16d1022)) (q (w 0x12d4309834504a6 0xf5c55e849892b7 0x205c406895b132e 0x11c425482f492b7) (w 0x156c2ae840712b6 0x12a62bd85e712d6 0x18941f2856f0aa1 0x15bc024822292b7))) (q (q (w 0xea41f285510aae 0x1b7415b86cf0cde 0xea640588150b76 0x186a337c95b1339) (w 0x249c4e282b90086 0x202c06180d101b6 0x12ac17a46cf8fa2 0x287c2a883530ac6)) (q (w 0x186c404804307da 0x16fc15682b9056e 0x1b3c24c846908e2 0xeec1de81d50cde) (w 0x17c42e8851f0a42 0x17ac40383a90bde 0x1f5c2f3881909f2 0x1cec39c86f313e6))))))) (q (q (q (q (q (q (w 0x205c40f84a91036 0x20443e8880b102a 0x20840b688130ee2 0x5b640885e30d62) (w 0x5b440e83f515ad 0xea62e78ae482db 0xfd61a9837b0475 0x171630885c50699)) (q (w 0xb52337c12d0699 0xd4c358c34f05ce 0x23b647681728d9f 0x8dc4adc129069d) (w 0x36c06889c4943f 0x12dc058847c9453 0x2a562f8860294f7 0xe421f5c4c907d5))) (q (q (w 0x174c55f8321051e 0x16f2555c6050c06 0x12da55ec4b508d2 0x2c0588ac38816) (w 0xe4a568c41d08fa 0x27241ca4a5f94be 0x136426a83b89393 0x15842168aae89b3)) (q (w 0x19b41124aaf8ab6 0x6640be4ad78cb2 0x29ee53d84b095b3 0x27762c189dd0c25) (w 0xe5256fc35d0725 0xfec2c04ae386ba 0xd3c05782d487f7 0xf8453d45818696)))) (q (q (q (w 0x1894335822295cb 0x1cec4f985b895cf 0x2bbe299852295db 0x184a578c18302fd) (w 0x3ea2c1c5830702 0x9441514af38072 0x884235862a95eb 0x29d435b88091446)) (q (w 0x1f444058815097e 0x20262a885630aae 0x1e4a511c183011d 0x160e25e84c30b06) (w 0x12c257bc3590c49 0xee257cc42d0846 0x1840464afb884e 0x2bfe2c3860e95fb))) (q (q (w 0x2c0627f865f0c49 0x2b0455783b514f5 0x2c1620084409607 0x29ea318c0510c61) (w 0x95c11c4a7b87ee 0x2c2627c851e960f 0x2c2e14986570cf5 0x240a586c3e10889)) (q (w 0x29ea587c489090a 0x10045814a7b876a 0x18563a086149607 0x10044818abb096d) (w 0x2c4605c80b49577 0x2c4e35d844f0cb9 0xefa58ac65d0d75 0x18b2589c4f51626))))) (q (q (q (q (w 0xe5c58bc28b051e 0x205427a844f0d6e 0x17d42e887d11016 0x1b8439087d3149a) (w 0x1dc42f588ef0d3e 0x179c40c881d0a6a 0x146c20b8a9e949b 0x2054370872b0bfe)) (q (w 0x173c47785931016 0x2baa28dc8210a96 0x282254fc3c30876 0x28a454f849908d2) (w 0x156c40983e1080a 0x1dc428d857b0952 0x205c281881f149a 0x2c4a254c16d101e))) (q (q (w 0x14d429080230fa6 0x202c40a881d0dea 0x23bc37084f902da 0x20643b8873b0de6) (w 0x754290451b8bce 0xbf42fa4a098a72 0x247c2d642fd8a42 0x17cc3e984f5088e)) (q (w 0x1a7c2dd82fd0a66 0x146c3b887210dc2 0x23bc39d89f30de6 0x201c2f3881909f2) (w 0x2c342a842fd8bd6 0x1aec32e86570ade 0x14841dd8023077e 0xbf42e885ef0a3e)))) (q (q (q (w 0x1ce437987d71412 0x12a440d84f90e76 0x17ac2f388071032 0x203c3e8880b102a) (w 0x236a17ec81f02da 0xbf440844a98802 0xafe16d82be85fb 0x271228dc3bb0a3d)) (q (w 0x117422183c51512 0x1f461fc88e48adf 0x205c406856f0772 0x148401183be8adf) (w 0x239621185a68fa7 0x1f8a310c4570c41 0x28430d47e388b6 0x116c4db491f8c4a))) (q (q (w 0x1e462118790938b 0x23e2472c8e5128d 0x117c22147918f22 0xbf654182fc9453) (w 0x154a526c67f0579 0x1ce44f187d70c62 0x5b4405881509f2 0x18c640d881d0aca)) (q (w 0x12f4200890911a1 0x130440984cf0f26 0x1e4e0b6880f05fa 0x132c3c98631156d) (w 0x208440f82fd0982 0x1e4e1e784448c63 0x2042318c6311021 0x115c22d83b908e2)))))) (q (q (q (q (q (w 0x205c4068abb1206 0xbf42608813097a 0x18ba468c16d101e 0x13e439c8a2b0b9e) (w 0x205440885e71032 0xbf426084cb1016 0x18c4468881b1042 0x155a317c821103e)) (q (w 0x178c31746318442 0x101411c462f9022 0x160c53a855b0aba 0x13bc2bb45838af6) (w 0x160c40e88ef0e22 0x152c2f3881912d6 0x204c2fb880b102a 0x160e0b6880f05fa))) (q (q (w 0x1bd640c84f90de9 0xefc01185350a41 0x207437a899d0d5e 0xbf425f880b102a) (w 0x1cec37984f902da 0x1ac40446f59032 0x35c21c87b5093e 0x277c56e88068873)) (q (w 0x12642f58469090a 0x1d341dc87710872 0x110c22f845708b6 0x13e44098817101a) (w 0x127456744399036 0x1ad438585ef0b72 0x164c21c83bb0a3e 0x1f5c51586f30dea)))) (q (q (q (w 0x1ce439d86350db6 0x179c40c84f90e7e 0x205440885831036 0x17dc0b6880f1016) (w 0x204c40f84bf0c5e 0x161417a443985fa 0x179c4084583876a 0x1a1c2b78a648deb)) (q (w 0x8e41a28611161e 0x156c1d780b10af6 0xfec4ee84b70ac2 0x203c25e89030802) (w 0x25ac317843902da 0xee21fdc2fd0dea 0x1f4c28f456f8852 0x1abc2e386dd0bde))) (q (q (w 0x264c4058815133a 0x1cec3eb8a2b0de6 0xfec40d84f90e72 0x206421c816d0936) (w 0x5b617e881f0dea 0x18b21fdc8670771 0xed42c64439863e 0x20442f1816c8c5f)) (q (w 0x5b427882fc82db 0xbf606f817a82db 0x1ada37ac96f0679 0xcf23a6c2bd0d06) (w 0x2cc23e47718c6e 0x1f4e07281808f6b 0x130c41d837d0f29 0x8d42af48098982))))) (q (q (q (q (w 0x203e118834e901b 0x7fc124841905c1 0x26420a2c147028a 0x35c3b942e1823a) (w 0x204e11983528833 0x252220cc4191055 0x85413c48159002 0x2afa40cc33d102f)) (q (w 0x47c170481b8a76 0x208611b835285c3 0x20a2433c0cd0ee5 0x1bc14948d180fe) (w 0x1102149c6570cf6 0x444315467b88be 0xdac1c94903821a 0xa0c3124909863e))) (q (q (w 0x1e430d49dd8502 0x43c089862893bf 0x278e20b85788227 0x299614082830371) (w 0xd4a53ac1370975 0x2a7e1a78a8385ce 0x2a76477835b1539 0x20c4008800d1321)) (q (w 0x2aee190862c956f 0x2ada567c12d069d 0xa7413c4ab7800e 0x1c4c0fb827c95bb) (w 0x2c4e1738610961b 0x2c6625b80b10961 0x9ea58dc40d0881 0x172c2f64b1d853a)))) (q (q (q (w 0x107c2064b1f8a02 0x2642590c443088a 0x1022591c133025e 0x2c962b0855d0846) (w 0x4b41be85c50969 0x20c455b4b2789b6 0x2b6449882e0956f 0x1e543db87731653)) (q (w 0x2cae0c18193031a 0x582596c2d10699 0x20aa597c37d024a 0x14c40fb4b318bce) (w 0x2cd610481f69667 0xd2a59bc1e904ed 0x9f259cc34f015e 0xd541ca4b3b839e))) (q (q (w 0x2cfe4cb84b4967b 0x10f25a0c2b70b75 0x158c2a94b4388b6 0x2d1e17582d4968b) (w 0x2762361c6590d85 0x1f9a5a4c1c1052e 0x2ac0d94b4b81c2 0x12dc2418afa969b)) (q (w 0x70411e4afb8976 0x15c5238b0d03ee 0x15b43004b4f961a 0x26c607089b096a3) (w 0x1b3a5a9c2431449 0x7b45234b558462 0x6c40d7827c96af 0x2d6e070817e96b3)))))))) (q (q (q (q (q (q (q (w 0x63e1ad818f0729 0x156a5aec0b701ed 0x5ea583c561160e 0x3843b74b5f81c2) (w 0x136c3cf4b618ef6 0xf5457d4b6386b6 0x158257dc4450882 0x74c5124b658802)) (q (w 0x19ac31241db83b6 0xe6458a83be8cd7 0x2d9e51585bc962b 0xc125b4c67904e1) (w 0xbac3074b6b856e 0xe7c2848a2496db 0x2dc62e785f496df 0x12da5b9c28515c5))) (q (q (w 0x2dde0918b7589b6 0x2de607180df12bd 0x12da1fac3f50699 0x296652c847d0906) (w 0x3ae001800b01d5 0x1d625bdc48308f9 0xf1438d4b7d850a 0xee423a8b3e8e37)) (q (w 0x134c5548b3e88eb 0x9c2269c5c10766 0xd8419c4aa9839e 0x14c413e4b7f855e) (w 0x2e0e27c85ba9703 0x2e162ae84230ac1 0x21043de81030f39 0x1f2c08187aa970f)))) (q (q (q (w 0x15fc2ae4b89909e 0x5d60ba86188aff 0x18a43384b8b86ba 0x1c36f4b8d8446) (w 0x9da5c7c8b5001a 0x73400680070362 0x2e460068007035e 0x2e4e0d881af04ed)) (q (w 0x268a5c8c1cd1721 0xd1413c4b958262 0x1324309883a972f 0x445c84b99897a) (w 0x12ac241847e9723 0x1c00686ca9737 0x2e763e280110f8a 0x184c30784890bbd))) (q (q (w 0x16b4214858e973f 0x81c13d4ba18b52 0x4bc0c04ba38416 0x24541a74ba5819a) (w 0x2e9e05984ba922b 0x16025d4c2ed0695 0x120c23d4bab86f6 0x14ae29585de88f7)) (q (w 0x24525d6c5871691 0xb945d449158452 0x14ae29585dc9753 0x177622684531105) (w 0x2ebe26084c30f5d 0x16a25d8c4c30f2d 0x1bfc0be4bb38af6 0x2d7e08e8b5e8dff))))) (q (q (q (q (w 0x22b43b182950fbd 0x12ec323840a976b 0x1f4c5a581b0976f 0x2d2e11881370b82) (w 0x2ee650b82d50699 0x2ebc3d084cf1149 0x2ef627c88329777 0x23404a842b00cd)) (q (w 0x2f06216858c977f 0x9ea5e1c3770695 0x2f1e5ce8bc583ce 0x1582592c2331649) (w 0xac48c4bc98466 0x2c7e2f08b1e9797 0x172c11985e10a01 0x4c59680b11672))) (q (q (w 0x2cb62b287c88a03 0x2f063078bc10c21 0x12ac23d4bcd85e2 0x12ae0f8827a88f7) (w 0x8a41188bc70361 0x9ea5e3c2790f76 0xa5c5ce4bcf8056 0x265c2704bd18536)) (q (w 0x13862448ad3084e 0x25ac115c22b0afd 0xb1616782c50022 0x7fc16f841511f5) (w 0x18042ff859b048e 0x4ac25b42cf8b3a 0x13d25eac40717a7 0x14d42ce4bd78896)))) (q (q (q (w 0x2e725edc28717b3 0x3d25eec29f0542 0xdf45674bdf8076 0x2f863578624959f) (w 0x2b262bd8ac914cd 0x138630784e10c25 0x183a5f1c447151d 0xfa42524be58af6)) (q (w 0x2fa623183b897cf 0x243a5f5c12d0969 0x8742a9490f8aca 0x2fbe26087c097db) (w 0x1cf25f8c4bd0c25 0x1dea47fc4f911fe 0x17ac4af4bf38bd6 0x2fde10a827497eb))) (q (q (w 0x9e25fcc5eb0f7d 0x10bc0324bfb846a 0x834104827a80cb 0xec420688dc97fb) (w 0x1c9c0f48b9097ff 0x8c45a647278a22 0x1d1a600c34d069e 0x167a601c18d032a)) (q (w 0x20a2602c4bd100a 0x19a603c8370896 0x2f407e4c0980aa 0x1adc039862a9817) (w 0x303e2ed83b8981b 0x1cba282c3a70a09 0x1444281472f8a22 0x1d2e12e874a8a07)))))) (q (q (q (q (q (w 0x2de25cdc0b11735 0xbc59940e781ce 0x2cc62f48b309667 0x219a546c4ed1519) (w 0x443ef486781be 0x2de60698a688fbf 0x293a5d6c1c91759 0x13b45634a4f89d6)) (q (w 0x2b1e274873e89db 0x2dba608c19902fd 0x261c20e4b6f835a 0x11be1ce846e883b) (w 0x134a5c6c1a91719 0x143455f44d3876e 0x206e285881a957f 0x1fe20edc1a703b5))) (q (q (w 0x21ac5da47f98a16 0x2b464c38ad0976b 0x156c2ae805b0811 0x1f7e0e687de9827) (w 0x1402273c4e717ad 0x7245a442d185a2 0x2d260058b548a03 0x16323fac4eb0fe9)) (q (w 0x18f40404b5584ae 0x12b4206463d8c46 0x93447d4bd780b2 0x305e40b8552982b) (w 0x2bea60cc4f90a41 0x14a459a4c1b8802 0x8c0ef4529805e 0x221c2268768983b)))) (q (q (q (w 0x1d14226879c983f 0x16c12b823c9843 0xec42c74c238ab2 0x9ec0f28b908b1f) (w 0x309611e82789723 0x16a2613c1cf04f5 0x1402614c5130a2a 0x986130825312fe)) (q (w 0x9ec0f781e513b1 0x163e2c7854892ff 0xf4a615c11d05f9 0x2302616cb2117fe) (w 0x17ac4474c2f8a6a 0x30ce06a817a9863 0x8e261ac0610125 0x157461bc55b00b6))) (q (q (w 0x30ee1f0843e9873 0x37e06f80e316b1 0x10045234c3d82fe 0x310620088dc987f) (w 0x164261ec2351879 0x22fa2c8c55d170a 0x14d445d4c438a6a 0x340088b58988b)) (q (w 0xc2028a36988f 0x312e51788949893 0x3e2626c3e90aad 0x8a44a540b98172) (w 0x313e054813e9297 0xc42217c42f00cd 0x2a41a64c5183ca 0x31562c3861298a7))))) (q (q (q (q (w 0x14ae2c3852b15fd 0x315e45a85cf1171 0x444bb85cf171d 0x315e62b8007001a) (w 0x6d262cc2330ab9 0x1444003800d0022 0x317616187de98b7 0x232262fc011035d)) (q (w 0x2b9a630c8cb0b9e 0x196c34d4c638486 0x121c24282f88cb7 0xd3c02c813e8d37) (w 0x14d42fa4c659672 0x4e45d3834c98cf 0x31a60f8896a974f 0x3172635c12d096d))) (q (q (w 0x31b61a9834f06f2 0x1ada637c4470125 0x2f3c3654c71962e 0x31d60f6827a98e7) (w 0x184263bc1c71799 0x177a63cc7411736 0x18be5e08b9f0c5e 0x2e7a63dc4ad18c9)) (q (w 0x157263ec62f04ba 0x9ea63fc59104ba 0x163c5d04c8183ca 0x320e1f084ba8b1f) (w 0x18ba642c05b0881 0x1cb43994c878586 0x322615b83068e5b 0x2d82645c3770699)))) (q (q (q (w 0x8a459c4b6181ca 0x4400381b0991b 0x21fc0ec8828991f 0x324e03889c69923) (w 0x227264ac1030f41 0x11841dc4c9789f2 0x325608a8c949933 0x221264dc1cf17ed)) (q (w 0x20d264ec76700e2 0x25d264fc823043a 0x3092650c6e90986 0x4543c64c258006) (w 0x3400a4ca38216 0x4400386d0994b 0x2e3a653c8a9001a 0x2da430c4b8f8022))) (q (q (w 0x32a622f85ac96d3 0x2d4e138804916a5 0x2462655c2330e25 0xa1c1ca4cad83da) (w 0x26c15a830a995f 0x32ce63f82789963 0xce419d804d0449 0x34406d81b0996b)) (q (w 0x17d428e8b6a996f 0x23bc30c87210d1a 0x2a6e18d8a9a9973 0x24a37ac6f50949) (w 0x1efa65dc26304ba 0x17d265ec75900da 0x1c2c2ba48f191e2 0x173c2e98b008aeb))))))) (q (q (q (q (q (q (w 0x174e30186050496 0x6e42f8824b0c01 0x13c435a89090726 0x1aa44cc85d30996) (w 0x289a2e9c6190e72 0x47c4af4a2786d6 0x113c60a4b0182fa 0x13d265fc5a10b3a)) (q (w 0x330635b844f0aee 0x5fa113c049044d 0x24ac2914cc381ce 0x175458b871c9257) (w 0x17561c985f505c6 0x1ada113c22704e1 0x101c2b0471d8996 0x331e26586b4998b))) (q (q (w 0x78a664c2871021 0xd320f1c2710036 0x6dc0f04ccb858e 0xadc5b5801f196a) (w 0x6de47b898d1912 0x2aea666c01f03c1 0xe54491835906ae 0xc5c3164abb850e)) (q (w 0x4944af4317863a 0x268e08e89a2999f 0x78e312866303c5 0x266a55dcabb0d6d) (w 0x2d02668c37b06ee 0x2afa5a0c8951896 0x30742904cd38642 0x78260ec535150e)))) (q (q (q (w 0x257a0f0c6250cc6 0x1c842ea4cd5978a 0x336638a855299af 0x2a9266dc4cf0f3d) (w 0x13a41ae8cdd932a 0x44430d4cdf831a 0x338e0128b8a99c3 0x21da32cc65915d1)) (q (w 0x15642204ae980de 0x337e66f87be99cb 0x266a3b8c7710c31 0x2a92673c29b052e) (w 0x338a674c4e9031a 0x1844cd4ceb842a 0x33be13f827899db 0x18a43338671036d))) (q (q (w 0x5ac1c941b7809a 0x23bc54989270d3e 0x199e00d830a82d7 0x29ba66fccdf1085) (w 0x2a4a678ca9305fe 0x1efc444848b022a 0x26c00f81b699e7 0x32245b5833b0672)) (q (w 0xe4c34f898d11ee 0x9447741b7856e 0xe4c67bc69f19eb 0x2c8267dc35d19f3) (w 0x2c340018cfd805e 0x3fc2714cff84fa 0x138e0bf817d0d0a 0x2f3a680ccfb1085))))) (q (q (q (q (w 0x8d44af894904fe 0x23dc34280a90d3e 0x60c271817f02fa 0x337c421835d1a02) (w 0x252602b895e89c7 0x2a437f86850056 0x60c0bf817d0dff 0x265466f84e31a02)) (q (w 0x9454944e38bc2 0x2b1410a8cee9a03 0xadc42180251716 0x340e4158843112a) (w 0xebc4af89310ef5 0x5fc0be80a90dfe 0x1bfe4b58d030306 0x266419c854f1681))) (q (q (w 0x1a7c35088f70e6e 0x1f9442c81b70726 0x28c444a82b706ba 0x32220dbc31b0bee) (w 0x5f406180ff135e 0xc6c0db818302fe 0x225415b835d04ce 0x20ac27186ff0a32)) (q (w 0x25220dbccdf1086 0x138e0548279179e 0x20620f4c1e904f5 0x73c4a2454f94fa) (w 0x20662148b048dff 0x266a4a4c0c70c35 0x2eca4d7c37f0702 0xf6c5694a318a82)))) (q (q (q (w 0x2a6a53ec5870c26 0x158c5f84cdf84fe 0x276c371859f09ea 0xe5a681c6a50d4e) (w 0x340e2298d03132a 0x3372682ccdf1055 0x18845744d0786aa 0xee44cd85430b5a)) (q (w 0x184c2eb85d90b0a 0x225c42d888d0c22 0x17840fb4ae9836e 0x2a5c07c4d098386) (w 0x1c9c01f8ba30b96 0x9ec6128d091336 0x5541ed86070af6 0x2ba426d84dd15a6))) (q (q (w 0x225c42d888d14fa 0x1efc6828d07036e 0x556012819d0eb2 0x55444982911a05) (w 0x67401287591a0e 0x28520aac1b7112e 0x1682393c5f50a6a 0x276c39384530bde)) (q (w 0x290c35186a50e46 0xa644498759132a 0x16bc1aa89af0536 0x122c682472784fe) (w 0x17643088a9789b6 0x225c14b829b1336 0x114c2cf4ae9836e 0xa64352875913b6)))))) (q (q (q (q (q (w 0x9744ca899b072e 0x184430985d90ac6 0x2ba44498a9704fe 0x1a960db88970e4e) (w 0xd543df899519d1 0x3f405b80ec8e4f 0x2e8c01f8c2501f6 0x16142bd83b91336)) (q (w 0x184430985d70bb2 0x216c0db889714fa 0x2f8c2d6403f911a 0x9ec61285e1166a) (w 0x2b4c24583db0af6 0x29f401f84bd09b6 0x6dc44b885b111a 0x23c629a88f0807f))) (q (q (w 0x23c453ec5af1429 0x184444985cd004a 0x23c64ca81b7112e 0x335a54bc44f18e1) (w 0x2a6c47785350d3e 0x136c245899514fa 0x1c9c01f889311e2 0x1f9444581550d4a)) (q (w 0x16bc0db88971056 0x5562f0888e807f 0x1e7c13f80251539 0x153a245c843007e) (w 0x210c3cf810306b6 0xfc24587bf004a 0x122e1ed8996807f 0x20ac2a7c02519bd)))) (q (q (q (w 0x941aa8aa48d4b 0xfe01f877a8e4f 0x674478c03b0129 0x2a96012873494fb) (w 0x198c3124ae984fe 0x2cd60128a9a8cc7 0x322400f81fb03c1 0xd5c1ac82b7128a)) (q (w 0x774063830a83c3 0x2cdc312888f0c36 0x44419c82150482 0x25c43468315021a) (w 0x186439a816b1526 0x1f9444588590e72 0x2cde0fc8895056e 0x26be59b89af0c21))) (q (q (w 0x2a4c51580ff1579 0x225415b8cf30e72 0x1efc4d785cd1056 0x6dc44b86a5004a) (w 0x7824d7c8431056 0x222c4ca8a9b1972 0x16ec30c868d0fca 0x225415b87391456)) (q (w 0x18442e682671056 0x210c0db889706aa 0x78601f8025135e 0x34024d7c0250e71) (w 0x225415b87bf0206 0x7843cf835b1056 0x5aa0f0c843007e 0xab44158843132a))))) (q (q (q (w 0x5ae0f087bf004a 0x59430b819d00c9 0x29c0e382eb02c2 0xb5c169800b015e) (w 0x1942e1861080cb 0x5ac1aa835b0f3e 0x6dc44b884303c2 0xadc01f889480cb)) (q (w 0xfe4158843055a 0x1ab2032c0650ef5 0x31c02580af881e 0x238c54684f5018a) (w 0x1a5c31a86db0dc6 0x136c44481150676 0x1f944458859004a 0x286a0b2c4bd0f7e))) (q (w 0x11430d416b8206 0x189452d80c5018e 0x192c31a81470492 0xc6418a833b0d2e) (w 0x222c42c83950726 0x40c25e882b0fca 0x20ac0b2879f02d6 0x22c0250f7e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,95),(30,7822338328240803946633),(31,64684394357929430852460576),(34,5131996863905483431167381545041952),(41,6494024117452704669832),(50,66498816123037750291316768),(87,247612491372232118545357553670),(92,7859141721854412218504),(111,7158160955549053804682),(115,100615985488010),(117,963870386017198219),(137,122407096840658888262115334),(158,878304192523108507),(162,3166841946425881851614106844371096164492353562),(170,16309207142),(173,121508719665298),(182,11677712430),(186,423371354281492522),(187,716157013416132753),(199,1441184319573041169),(209,1896046233139953702),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,963872587053916285),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(230,107214464712872),(237,2089335797133173826439968242941962),(239,10846928735012546469894),(241,411078048925814595148352666896638757109794),(244,127005405601961),(249,139104060407989),(250,1035923583082487942),(251,1035927981128999046),(273,10994520702001000833034),(274,10994736874783114616842),(275,747805852612901954708832616486),(277,1085496717980590253),(284,837765199746654346),(285,1053937981860438154),(286,1053944578930204810),(287,1053944579064422538),(304,8892181924474703437997),(329,18611220377559431438428876180721778719),(339,131953275027600),(340,114363102093451),(350,11289668611578937106450),(351,282280554205729115229634494482),(352,11289920815357093109778),(354,4888642615820163868296429094371475),(359,517290344743221007296195358900780291006498),(360,9003105586046356021395),(361,1089973376620331187),(362,1089971177462849682),(368,6715331001493094449206),(378,1139543762471190740),(382,824246703410593939),(395,15089887043596923011106),(404,12416630936),(405,1441182670238515217),(468,14020088509202183315548),(471,129207784136843),(479,179225630400518),(480,100957333674376439123271754),(488,1035941177416278150),(489,1035945575462789254),(491,132506990485703),(493,132506990485680),(497,7017998479299053705295266750611462),(501,1020100374992774982272754638877),(504,12175256455500821782538),(505,12175328513094859710474),(506,76473192009122789901680778),(509,626470506145563411690359947458),(516,981897982156300426),(517,1053955576194228362),(518,1053962173263995018),(524,100066229674038),(526,8634067138824709456076),(535,1067447680156934282),(540,15089887043596184780834),(563,1630433364417462346),(566,185823505571858),(567,513465338672283666),(570,626471110534645705914879328410),(573,995413179554291858),(574,1089988771796639890),(575,1089990970819895442),(576,1089990970954113170),(581,626470506366924345523415040176),(583,9003002017000365203609),(596,129207314800721),(597,127005405601927),(616,37480390175752494795735068),(617,1139531116543705242),(620,8412710713539151020189),(624,76473265980763713637466300),(625,963867089025851543),(627,1585329197416046624),(630,12765709898993713274909),(637,194620672491619),(638,194621209362531),(639,194621209395299),(640,1085497268004839597),(641,1859799),(642,16242262243),(653,1612398074985767010),(660,128106460790951),(661,9335142504910625865901),(663,133056142303399),(670,1621357445551800360),(674,131957033582792),(675,1080992019110232232),(676,128108541313192),(678,567652471836953652352421959925243681923154),(679,11878719520),(695,8744783628215627874498),(698,14905473674646081077292),(699,7464233777429623068103407508783170),(700,13429788193594314162220),(703,1085496717980573866),(704,8929070911221921120426),(705,1139543762806735053),(708,1135039063399416012),(709,1135039063399415980),(710,1080994218401956012),(711,623994626325274099663716581544),(712,9298240006267967209642),(736,14698438810),(738,76473524199153047258488986),(739,3187027),(745,20771337617175229830583597198855176226),(746,511837851484223921021587538403284887027744),(750,131955220422673),(751,134706416484532),(778,9335115471769533120691),(780,3539038),(781,14351864145614343323654),(782,56079052890163),(783,14499438098204019736582),(784,8892357580805304344770),(785,14647012050793696149510),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,76473487395749536770457772),(792,13355924648406880313355),(793,1135020363647705166),(794,3514655),(795,3547451),(796,990912328639144083),(798,193138595101796551330933850118),(799,3186967),(801,3318039),(803,120410617782426),(804,3416349),(805,3514653),(806,3383583),(808,2547999),(809,102815075917963),(810,3468397745861227175958),(811,14499591230488700059682),(812,2271899778577775211286597128749090),(813,11695686131284848214050),(814,216060746367042),(815,3187043),(816,990912328437547147),(817,10884029392041627942946),(819,1396146124410241031),(820,3350823),(821,11031603344631304355874),(823,986391685037965469),(825,3350827),(826,3383599),(827,3481903),(828,3547439),(829,132505044336785),(830,3186995),(833,3350835),(834,1035927981598785687),(835,1103514963975757970),(836,1058466323049865370),(837,11585073225236054728730),(838,3547447),(839,129207314800838),(840,8633918497494601515146),(842,131953073455153),(844,96218408771723),(845,7859263338288086687922),(846,80273610948709),(850,117659959435296),(852,3547457),(853,113813010128967),(855,3187015),(856,73146911988722182323912850),(857,3219787),(858,222657816133698),(859,224307083575362),(860,3285329),(863,131951059410991),(864,3318099),(865,12212194965348715659298),(867,3514703),(869,711649014735487006),(870,14020088508102268911676),(871,8929066404872709161106),(872,1035908187906162790),(874,3383643),(875,27808651491856696322809878),(877,3514715),(878,13652112894998512156762),(879,1089951383434608754),(881,3514721),(882,1080944184179867760),(884,702641815480746012),(887,175925551824928),(888,1711436585663037499),(889,3449191),(890,232760536037143348928926007322),(892,277330306866276245182980882466),(895,170435509936178),(896,13577366650333239574576),(897,986406529451417754),(898,127008023109834),(900,1067481768373346442),(903,1053922586415644778),(905,11745444009),(906,3481963),(907,873778601320824878),(908,896341129821526332853537292318),(909,132505044328583),(910,1837537374155546690),(911,125903880405126),(913,3449209),(914,936862535503896711),(915,12684034080),(916,15637995687),(918,563013181648896060),(919,1859767),(920,13208332681418425950255),(921,1711436585595797564),(922,51681073430560),(923,3383667),(924,3407966),(925,3440734),(926,3473502),(927,3506270),(928,16443400371),(933,130307833077937),(934,247610979882880189132496592914),(951,83572682735750),(952,423371354281426970),(968,623994626214575619725585899720),(969,127007486197895),(985,623994626214575619725585907912),(986,1089988771796639923),(1000,129206509478033),(1001,118208171556999),(1003,3416427),(1005,4612208498113818460254),(1007,1026919683100868776),(1009,1085485721589465289),(1011,120407194779795),(1013,1080963428250878096),(1015,1441184320109936669),(1016,2842718),(1018,481935743771099215),(1020,31738103136473059057565730),(1022,1053937981860438171),(1024,2629726),(1026,139102986403949),(1028,6973711533054328791094),(1030,1062978718233125003),(1031,846779546028163211),(1033,1058448728716075162),(1034,563001634427699248),(1035,11812593707),(1036,1067482319001608397),(1037,37783101318067908241686562),(1040,1058448728715903115),(1073,4612194984015461744688),(1075,87421309050934),(1127,13429788191944845393964),(1128,927841582420713503),(1129,1504246261309063238),(1130,122105197364106410166902818),(1131,196819561537603),(1132,196819561537571),(1133,13893189713),(1134,13893189833),(1135,2629919),(1136,12416630957),(1137,10551947470165694996502),(1138,9298244509318241714379),(1139,207261968826400),(1140,522474735138111520),(1141,128106997817542),(1142,28413151322158912619364374),(1143,3383390),(1144,7674750854956036858001),(1145,562999986569347103),(1146,2891870),(1147,3383611),(1148,8892393619499203035336),(1149,30225949692731098881392674),(1150,3481959),(1151,4243233078744483151910),(1152,226507180802104),(1153,123615100291544634567647238),(1154,15839617219),(1155,13892149319),(1156,175930249486368),(1157,15906234541),(1158,113813212455110),(1159,4612194984016132948048),(1160,508963938806399024),(1161,8412670175645416308881),(1162,102816082665626),(1163,3547423),(1164,129205167055014),(1165,2515288693821595256373964144181282),(1166,11142297321521979711530),(1167,16616688715106468934918845048620662790),(1168,13893156945),(1169,1441214006924009504),(1170,1080983767806247005),(1171,423369154989801494),(1172,1080949679992578107),(1173,13208805619304965660710),(1174,10738720915),(1175,8670739917045080899614),(1176,87971601784967),(1177,12987489730268841107536),(1178,120410416398475),(1179,1914089222441615402),(1180,2170465435547780508135207559380998),(1181,1657386790648487984),(1182,1855545174252716064),(1183,8965991420966902775942),(1184,981898531575742554),(1185,118209782210714),(1186,170427993702438),(1187,9298244509318241714380),(1188,963137299869344482792256454666),(1189,132503701938349),(1190,968389381894381715),(1191,2629947),(1192,1139543212648366288),(1193,7490080713748104462364),(1194,1139543212648317130),(1195,1139513522008596634),(1196,118208238706841),(1197,846779545692643467),(1198,720663361889706038),(1199,117657543196806),(1200,1695939),(1201,55314591967526261657600136),(1202,2892097),(1203,3449143),(1204,4612208486565724749856),(1205,16242229475),(1206,2892123),(1207,2842939),(1208,3416379),(1209,707150362641645626),(1210,981864992377716826),(1211,1134987379708313724),(1212,837749804301860922),(1213,6862904954082770862138),(1214,1139531116141191322),(1215,8892393618396671246511),(1216,16616688732438838669006218255830958086),(1217,9335079442423026933899),(1218,76472970792329436844384458),(1219,14765744323),(1220,8597209675625951494338),(1221,120407261962379),(1222,3383607),(1223,16980418780),(1224,819735405792378934),(1225,1630361895557636173),(1226,14362787897),(1227,9335079443522806939842),(1228,3416445),(1229,117659825176744),(1230,213311967297602),(1231,16980418748),(1232,1135006073687965820),(1233,720663362091032723),(1234,842261101920067731),(1235,120409073901718),(1236,842260551895662682),(1237,102815008735371),(1238,1094477526070542490),(1239,416),(1240,986406526632845459),(1241,127005875372207),(1242,3416411),(1243,118211460325577),(1244,990912328639307915),(1245,138548934582331),(1246,563001633689305117),(1247,1035930179346415677),(1248,1089973374874959933),(1249,1612350795918393382),(1250,132505581248713),(1251,927821796849270862),(1252,11807055747636974190624),(1253,139102986297517),(1254,8633787858466026315806),(1255,8929278060856559296542),(1256,1035945565730758695),(1257,1139539913039519898),(1258,819734300642893855),(1259,102816149790859),(1260,8892393619499202773160),(1261,3481969),(1262,14315123789751940145186),(1263,117570471139428293165596682),(1264,120410416455878),(1265,13429788193594314203180),(1266,127007553347719),(1267,11585037196439035699226),(1268,94905289007684416478355482),(1269,118210788769875),(1270,118207566995527),(1271,11745411121),(1272,111834973357709642949214290),(1273,3449203),(1274,76171219020309195453202601),(1275,118211460325511),(1276,968361341596418201),(1277,1139543212648317098),(1278,132505111232617),(1279,833263249520951440),(1280,563013728854081565),(1281,8486484158686758821927),(1282,423388948615282714),(1283,118208171557011),(1284,1612345298024587305),(1285,7674750867052342616200),(1286,68725584314442),(1287,1441220603993653277),(1288,16107061360),(1289,14429339750),(1290,933990),(1291,102816753819802),(1292,102816149790893),(1294,100066161795102),(1295,1058449279075721355),(1296,9335151511563212128460),(1297,936828446482432033),(1298,2028404384168011861222355525255174),(1299,15089999657227509891106),(1300,132505044304017),(1301,3416435),(1302,1058466323385409671),(1303,138552827355251),(1304,9335137998015349260457),(1305,1134993975368638494),(1306,933942),(1307,1035945575932575878),(1308,76472970792326687528386754),(1309,87971601817739),(1310,13356005721448725102666),(1311,114363102060679),(1312,1053944579265749130),(1313,1441269540717035552),(1314,1855600706435121184),(1315,1053944579131490442),(1316,175934544478240),(1317,1445688469694529562),(1318,14757656497436332810258),(1319,104576031414278396255133725),(1320,134702725243050),(1321,10671570967),(1322,9335115470669551730844),(1323,129205167063215),(1324,599229175598864247485581377675),(1326,13651108582383788974135),(1327,11807055738833969020960),(1328,1558314196654440474),(1329,13960339531),(1330,14905419600110645796898),(1331,1139544862318485724),(1332,87421443293329),(1333,1666395091092914258),(1334,102815075917981),(1335,423355959239458838),(1336,102815746965565),(1337,1657386792527921231),(1338,986403780672577695),(1339,563013732344250460),(1340,200667583578178),(1341,8929215044004330725581),(1342,7674750854955835531409),(1343,423370803921633306),(1344,10671570977),(1345,851283146058317978),(1346,1950088878576943126),(1347,1612350795918622790),(1348,129206576603275),(1349,11584965138294637936671),(1350,12765561280205473407007),(1351,51683221176352),(1352,100616052662425),(1353,423371354281492506),(1354,1711436584052031545),(1355,34155844117755873286561826),(1356,118208238706823),(1357,51680737886240),(1358,423370803787333661),(1359,102816485294234),(1360,120960977158227),(1361,563013731404709948),(1362,4026925088),(1363,4746653365566915466453483746058440),(1364,1360178899908419626),(1365,7708107968795878682004255698026530),(1366,1139544860908806301),(1367,9298240006267967611082),(1368,9298240006267967471818),(1369,33853944816854226757500972),(1370,33853944816854226757500989),(1371,819754099772031030),(1372,100616052662407),(1373,6490650877843362724340194986967072),(1375,37783101318046466825322530),(1376,76171182131347190535807180),(1377,70730278001249820706291850),(1378,563001634427633696),(1379,3506207),(1380,1139543212648267957),(1381,1062978719844114637),(1382,7383693401798483610300883088785451),(1383,1139531114798727325),(1384,599233709292125307270466224332),(1385,9335079443521531822237),(1386,87971601760283),(1387,2150183021712667094620374800023562),(1388,87421711761553),(1389,13466573562360965169186),(1390,132502896590993),(1391,1441220604195176480),(1392,13873608931871713525801),(1393,1441220604195110944),(1394,8929215044004330766411),(1395,2028384577127457100133599765872650),(1396,11878760480),(1397,8892393618398818992328),(1398,522480785271013458),(1399,1612416766616059942),(1400,10671538209),(1401,6789163015433339715729),(1402,797232803033186448),(1403,117269494126185788209430562),(1404,130306826453197),(1405,8412701699742960730266),(1406,6494033124652764766344),(1407,1139544862318100653),(1408,7895927126909779067014),(1409,623994928667413969166757707983),(1410,129207314809039),(1411,8670987639222433071242),(1412,13208386729564038815814),(1413,2271877479334687806636249575604240),(1414,1035927981598785670),(1415,1103511116020621519),(1416,64383048328715367900954771),(1417,1139544860908757171),(1418,450402848791388166),(1419,15089945614031377539106),(1420,120960977551507),(1421,8634058125577939419274),(1422,132502896558225),(1423,604188190048847275151204991154),(1424,1053962173465280650),(1425,6899902026121131114550),(1426,71032730812578761746538634),(1427,1139544311085883549),(1428,55012028466727877189181494),(1429,100065289355297),(1430,8633787863964255625246),(1431,76472675500278829288685715),(1432,1892406),(1433,109413622153383),(1434,3691380768),(1436,103366643761299),(1437,11745443879),(1438,175934544412704),(1439,76472970792326687394119834),(1440,111834936563355112419319863),(1441,1085481323207401670),(1442,1630433364417462314),(1443,1103514961828012178),(1444,8929066404873044705419),(1445,8080642281020750913695),(1446,873796744135131270),(1447,70730646787499311108415622),(1448,14020088509751536091181),(1449,3367548648892260790728930442054176270729756678),(1450,1080994218401956011),(1451,8633913996643820191879),(1452,873794544776331398),(1453,118208238706835),(1454,6789122481387425939603),(1455,968361891486474387),(1456,968361341260849290),(1457,9335047917225567035451),(1458,1058470171944542378),(1459,1878064824006098994),(1460,423364756406353958),(1461,11437499272096421175334),(1462,1139540460714762419),(1463,29922832695026112912244742),(1464,1693422187086413880),(1465,11806479189566281744401),(1466,1139531115805253786),(1467,1139531115805270173),(1468,87421443252359),(1469,1089992620221554834),(1470,117657408249903),(1471,11585118260682304167978),(1472,127006949105834),(1473,13651113095330943262770),(1474,129207784546474),(1475,7600896314770914394139),(1476,8855274911783164182555),(1477,563001634427650090),(1478,163425616307353245215308726278),(1479,8929251051358054056050),(1480,8412539555311223431340),(1481,7158129430350789689478),(1482,986376289995923603),(1483,851283145722814619),(1484,71333560152741101678542877),(1485,133055739748507),(1486,810742502202261534),(1487,1139543762470928564),(1488,9298244509318241452204),(1490,102815008759955),(1491,986399381686542483),(1492,102816753819818),(1493,76473487157030168680571050),(1494,1139543212312354989),(1495,138548934844507),(1496,837755298839748666),(1497,1139543212648366256),(1498,4746529559774594979481672800354320),(1499,8634062630277010899082),(1500,73146948904731627220058258),(1501,138553096110173),(1502,8486321992267675230262),(1503,53199082463666751790989448),(1504,9335151511563211866284),(1505,1139513522210095274),(1506,96768768680071),(1507,56523923687580201645129758),(1508,1058470170803527855),(1509,1058448728514551943),(1510,76473413581726355199271084),(1511,96768768532615),(1512,8892141388779454971934),(1513,990912328102027403),(1514,1058466873409249419),(1515,1053963822531436699),(1516,1657386792527913008),(1517,1657386792527913007),(1518,8892141388778314014750),(1519,7416311777694326096017),(1520,12064621012759039246370),(1522,1139544862318485692),(1523,104576031423286146071388186),(1524,72846193301957052991029393),(1525,990912328639144093),(1526,13355929156955920621615),(1527,981871588574732318),(1528,139104060145757),(1529,1499288),(1530,100615112966278),(1531,96768768655403),(1532,12282216478),(1533,129204428857483),(1534,15637799081),(1535,1053962173465305226),(1536,58639839069350577686372486),(1537,10604380193),(1538,111230510303786039700488240),(1539,1080977172481056822),(1540,918845935957803149),(1541,6789217058629136621704),(1542,247610979882830638540069683206),(1543,76473598022154291630325941),(1544,87421711728785),(1545,8707921672962785788108),(1546,269901154513905635975229669410),(1547,13356235439114648641634),(1548,13208386729564038815782),(1549,8670996655768946098330),(1550,886453928345502037371785691176),(1551,1135020365459718225),(1552,927827294809628700),(1553,130305752514731),(1554,8633913992795529773191),(1555,11812593703),(1556,16175112368),(1557,824246703410618515),(1558,70730646931632093517660294),(1559,1135033558256984169),(1560,15436537958),(1561,824246703410593945),(1562,7674638263316085186705),(1563,71335294344893546842390699),(1564,8707921672960638042284),(1565,114363102445643),(1566,71031550063315013873172639),(1567,66196326490280453752537226),(1568,129207314800841),(1569,1089997561312190569),(1570,1053968764226060393),(1571,68915929865478614002499718),(1572,1058472370632253579),(1573,138554707198069),(1574,13355924648408021327914),(1575,8043492070650799120522),(1576,6789226075725204103318),(1577,846779546229465235),(1578,1139543211641372845),(1579,9298248983227028275317),(1580,1062978719843836079),(1581,124806650757288),(1582,8412557571359201657000),(1583,564559297457987292910505246854),(1584,1135040163111411824),(1585,2028392006581302911773276692037642),(1586,65893947393870761792094364),(1587,1693417239149862968),(1588,1089995916138832007),(1589,990912328102273181),(1590,68915671624569631903293594),(1591,792721505079361617),(1593,53199193135121246081597470),(1594,100617126535303),(1595,9335133493863080468661),(1596,9335142488417951441051),(1597,547230857286301562250231775387),(1598,76473487395749536770457777),(1599,9298240006267967250602),(1600,100617126535337),(1601,120410617364555),(1602,114363102224523),(1603,5132048865247069841195498869252268),(1604,11437499272096421175318),(1605,1139513522210095258),(1606,846779546028318867),(1607,68915929865476964667949194),(1608,8486430115490425069607),(1609,7600716159789226647569),(1610,981870484633411611),(1611,8486484121854260568154),(1612,72846193301957052722593937),(1613,96768767647783),(1614,1089984369185931311),(1615,8633913996085943459883),(1616,8043483057952845250653),(1617,711654509138894875),(1618,564555065922452710034360025104),(1619,1035926881885814886),(1620,1085495067438088337),(1621,129205167055017),(1622,1058448729051619463),(1623,1441214007192444960),(1624,11437247068317056983059),(1625,9298240006267967234218),(1626,777516413555760094553181634604),(1627,7932973744041330139274),(1629,1067467472507240593),(1630,117658348552239),(1631,61146779975913096544427459618130952226),(1632,555401974442492902273577275773670172147744),(1633,100616052662410),(1634,1058470171944239243),(1635,1824026575273435202),(1636,117659422040113),(1637,846779546430816403),(1638,10847144907794660253719),(1639,7896048723000072159366),(1640,1139528366154014888),(1641,37783101318046467160965154),(1642,7895999193300715323530),(1644,1914089222441812010),(1645,117658214178909),(1646,963870382124138528),(1648,963137300016918435382201303046),(1649,68723436568618),(1650,1067482318263410859),(1651,1085485170021507247),(1652,4026990623),(1653,94016633266226),(1654,7896017203850128793741),(1655,11745443889),(1656,232750863449918247233860657178),(1658,413),(1659,321),(1660,4026990624),(1661,68723436617760),(1662,8634058125025498710151),(1663,70730646931628243549544618),(1664,32989308665882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140638049015d 0x5cc19f8a8d09ea 0x193447b86d50dc6 0x2be08a869f0d4e) (w 0x12c19f896f1519 0x314063861b0092 0x23c20b2c11502e6 0x1d64449819d08c6)) (q (w 0x594312828d051e 0x9fc3f2888b10b2 0xa341f4845482cb 0x6e458b86c9044a) (w 0x1ad435b865d0ce2 0x2a3427a8051081e 0x25c44da86e1067e 0xe5c0b2864f0c9a))) (q (q (w 0x222408a80af132a 0xd5c3cf84db15a6 0x2164022835906b6 0x216c3f2888d1116) (w 0x12f43df82671056 0xfc032877b004a 0x6340db88971086 0x9430c403f8f7e)) (q (w 0x1143548a42808b 0x268c4988b0080a3 0x2be271817c80cb 0xfc032c19700c9) (w 0x59667b8396807f 0x1734533416b84fe 0x2be057817e836f 0x1dea0f0c11914fd)))) (q (q (q (w 0xd6c66e403f807e 0x94421803f0f3e 0x92618d8392844b 0x9416bc6190d52) (w 0x1e7c0c9822489c7 0xadc549403f807e 0x170e0cd877a844b 0x2a3a356c3630c49)) (q (w 0x4444ef48f18986 0x1cd467889dd021a 0x33a24b7c18d19d2 0x21da4b7c96f062a) (w 0xa1c56249df80fe 0x2164012896e9437 0x204441587e51116 0x210c3df889706ba))) (q (q (w 0x640644a43807e 0xad44ee863f14b7 0x7641828309055e 0x17842e98b40957b) (w 0x1f9444588590a96 0x205439d89f306ba 0x174e4478025112e 0x224410e861d1715)) (q (w 0x1a3455e82830ba6 0x222c3f281690c32 0x26540128897102a 0x20ac01f88111486) (w 0xeec57745d39086 0xad46588a928c3b 0xc1215ac6190d1a 0xc2a40ac31d03a2))))) (q (q (q (q (w 0x4346704a4382e2 0x75c0e886251527 0xce45bf8a4306ca 0x186431b868d14fe) (w 0x252606289489487 0xe420bac21d02e9 0x1864354868d157a 0xf6c4e9847495df)) (q (w 0x224c3cf857b0246 0xe4c13f82870326 0x11d642d888d0722 0x21644ca896f15dd) (w 0x20ac01287e51116 0x25be01f88111086 0xabc0dc864314b5 0x251418482830502))) (q (q (w 0xad4354868d0722 0x1f94445861919d2 0xfc408882b1086 0x155c44842b5804a) (w 0x197c44484fd08ea 0x26044ee8119009e 0x9a419c833d055e 0x1aa43df83910502)) (q (w 0x186467489710fae 0x222c42c85af0e72 0x942e988430fca 0x204441581d103ae) (w 0x9a41c8404f807e 0x18644b886a90672 0x13c44a82b70e72 0x20444158843056a)))) (q (q (q (w 0x1efa027c025007e 0x265402742af831a 0x1cc55e404f92de 0x9c400c82831302) (w 0x1a344a283090662 0xd640ec86190cf2 0x13c4ca8155056b 0x20ac01f8811004a)) (q (w 0x216444587e51086 0x18a410d81e082ab 0x28ac2df809f08da 0x3220f0c6c10e72) (w 0x87453f8a930136 0x190c32f81e109f6 0x20540eb81b90c4a 0x1864493868d16d6))) (q (q (w 0xad40aa8895056e 0x20ac3f2888b10b2 0xd64012803f1022 0x2654421804f06ae) (w 0x13ec2e885ba807f 0x18a2027c6eb0372 0x18420aac07900e6 0x15ec2d541e18bae)) (q (w 0xad603887588437 0x179401f447590ee 0x174e0c18a9089fb 0x210c1ae89690ef6) (w 0x19466d465f807e 0xd7467487bf0cbe 0x13f4625877b1086 0x15c57d465f912e)))))) (q (q (q (q (q (w 0x331c53248158ac2 0x48c0cb895c92df 0x130426788890f3e 0x92c316871c92bb) (w 0x23bc562872b0c02 0x21640c6835d0e5a 0x210c01287e51116 0x257439649d3912a)) (q (w 0x225462589d30f7e 0xc8418f877b09fa 0x9401f82fb0cbe 0x197e421889706ba) (w 0x2fa24aec29d0b55 0x87419c49d388c2 0xce405082be94b7 0x2f3c4af42bf867a))) (q (q (w 0x14ac14b8260957b 0x98619183251336 0x30c1aa8b6d0621 0x2b2425e86d70dea) (w 0xfc14d82731336 0x210c08a82150af6 0xbc4176860e8daf 0x2cde640899a95df)) (q (w 0x29bc04f806b0195 0x154c19883350b7e 0x27642b18c16866b 0x13e439c87d70386) (w 0x2b245b188889683 0x9fc67386d70e6a 0x2ff44ec46d79086 0xf8436b8b639766)))) (q (q (q (w 0x22342bd89fb0ab6 0x278c2a946d7975a 0x12f42dd8a8f0662 0x17dc30786130b9a) (w 0x158c19a4b6d86aa 0x6e4386864316da 0xb641ac83210c5a 0x339c39a83970eb2)) (q (w 0x1f94445827f053a 0x1f5c449803f05f6 0xcd642187391456 0x13e419a8b41166d) (w 0x1a7c13086d71122 0x223c5d688ef0ef6 0x17a42f2872f146a 0x9417d888d0f7e))) (q (q (w 0x138219ac893007e 0x1dea321c5ab07b6 0x98601f85e504c2 0xb140a484ad0281) (w 0x9cc56483110302 0x223461e829b19ce 0x8d407385e910b6 0x27ec2ad8b63007e)) (q (w 0x1cbc2f4888d0af6 0x17cc2904149807e 0x1bcc27c827b039e 0x9fc44788910e76) (w 0x1e7c1ad8a9d0726 0x23bc3bd869f00ca 0x9842f48a350292 0xfc17d8843066a))))) (q (q (q (q (w 0x526449865f004a 0x1a7c39085d5072d 0xd5c3168cc084c3 0x257a162c28f0516) (w 0x198c60e4335819e 0x13e4147828b06ae 0x98437983970726 0x14d4477873b0d3e)) (q (w 0xbec3f2888b111e 0x246a130c843007e 0x2f6422785d58642 0x24f41ac8357072e) (w 0x23bc39a869f0e22 0x210c3f2888b0daf 0xb146744b378a96 0xb1647787110dc2))) (q (q (w 0xb1418f8b171981 0x152c3f2888b10b2 0xb1647787110dc2 0x1efc3ac85c3015d) (w 0x2cdc162827f0522 0x9442185e9111e 0x2be01f88110bee 0x9fc162ccbf0e69)) (q (w 0x1c443f2888b10b2 0x14d416245c391de 0xafa162c8ef0e22 0x199460e84f9102e) (w 0x222c14583890cae 0xfc40882fb0fca 0x186431b831f0642 0x210c012873b0de6)))) (q (q (q (w 0xc8418f85c3058a 0x216444782610a6a 0x17dc01287e51116 0xfc05788910bd2) (w 0x2be40881490cbe 0x1f9444586d7111d 0x25ac61b89fa8293 0x15ec13381c709fa)) (q (w 0x14aa130c0af0cbe 0x156c02d823904a6 0x98427e896b13f6 0x197c2bd80af04ce) (w 0x210a11cc03f0bd2 0x152c2fb80250292 0x8e444982870cbe 0x17a401f4149815e))) (q (q (w 0x15e20a4c1490473 0xd5c190826195b6 0x1a7c39a839706b2 0x29e42bc42bf91de) (w 0x104c15f8281058b 0x225427c8bed0aae 0x222c42c859309fa 0x223c10e85f70fca)) (q (w 0x210c01287390fae 0x24f42278aba857f 0x1a7c15f8893050e 0x1f94445885911de) (w 0x8e44488843004a 0x2be057865f0292 0x155a0a4c5351221 0x8e627c87390fae))))))) (q (q (q (q (q (q (w 0x6343df8a910ef5 0x2be01f80af0306 0x302a15fca630aa9 0x56404744fd8646) (w 0xc6c3ca415981fa 0x18661148ba08b87 0x256a32bc2850ddd 0xa5450c465f8462)) (q (w 0xd4c12983868daf 0x191408d4911869a 0xa341cb411b8c46 0xdca4adc3190c8b) (w 0x196e16e83738cb6 0x46a50cc3150c49 0x1d92531c07500f6 0x17762ee87570896))) (q (q (w 0x1cd23abc07f1109 0x1a7c1954a7984fe 0x1304551432b91de 0x234646887b69547) (w 0x320255dc31b0ee5 0xa1c39a4adb8532 0x7340068c8e966f 0x2d8e03687669683)) (q (w 0x2db6008800d027d 0x2b4c1dc85850c25 0x103c03c8c0c96ff 0x26d425184a508d6) (w 0x4142618739151e 0xa7c15087de9717 0x2e3e45a8b8e9747 0xa145f1c31b0e9d)))) (q (q (q (w 0x1f2a5f4c3950726 0x15643844c0d80fe 0x101c2af470980b6 0x29424680c0982f) (w 0x1da4260875a814b 0x2fbe5f787ce983b 0x30de3d583711195 0xd4a61ec61b0e0d)) (q (w 0x1ada638c7df1682 0x32dc07c44cd899a 0x323e1b4862c9903 0x315216bc2d70f6d) (w 0x105c55a4c558702 0x30d255ac5ff0c06 0x103c252429f853e 0x12fc39c8a8f136a))) (q (q (w 0x32c6116834e986b 0x1f944448b8b0f3d 0x32e644a88591116 0x23a65fc129199d) (w 0x1840b14cc1888e 0xc002813e999f 0xe4c4918c36827f 0x3462e8c8a99af)) (q (w 0x3376513871c99b7 0x329600380111949 0x333a66fc1151045 0x2fc0af4ccf8702) (w 0x2f40794ce189aa 0x2bce1928af299e3 0x1d12320c6410195 0xa1c54d474586b6))))) (q (q (q (q (w 0x33ce02f808e9537 0x5da067c0cf0d95 0x1243144d0381fe 0xde41ba8b9c9a0b) (w 0x22042b288829a0f 0x342e1ba899a9a13 0x2ada686c31b1051 0x47c0bb4d0f8636)) (q (w 0x2a760c98a9c9a23 0x1b92689c4db0c25 0x345600680070022 0x1fec457886d11f5) (w 0x231c260889e9a2f 0xe1412f815e9a33 0x346e12e808c870b 0x45e08b81190c51))) (q (q (w 0x293a08cc21d1515 0x9445a04a4f8986 0x1e5a68ec20d1517 0x3062527c84d149e) (w 0x1fc3e34d1f83b2 0x212c633884e9a43 0x303660688829a47 0x3496427821d1185)) (q (w 0x3452693c18d0ed9 0x11343a14d159162 0x3292694c4f50ef2 0x13043c5475f8ebe) (w 0x112c3c34ca59a52 0x23d647a84f50ef2 0x180a695c121069d 0x30e2696c8971896)))) (q (q (q (w 0x134c3da4c398af6 0x4b426d8beb069a 0x1ed6652877c89a7 0x329642981151149) (w 0x34be442844d0ecd 0x34c6429821d118d 0x340e6800718bd 0x2ec65d8884498bf)) (q (w 0x2c1a0fac02f03e9 0x31845c14d338802 0x1c0269ac8c91186 0x159453b470188a6) (w 0x34e626783a89a6f 0x162c2c484291975 0x162e02c8a368853 0x10ba5ebc42117ad))) (q (q (w 0xbdc052426384c6 0x10be06b8b60814b 0x268a5b0c2ed18ed 0x66451d49a3832e) (w 0x2ae0558c5298ef 0x14aa4eccc2913b1 0x6a4573452b838e 0x314e0d48c6295cf)) (q (w 0x1962559c50d1565 0x143413046598a1a 0x13a627488ec84c3 0x134a476c1ab1301) (w 0x31ec1a744d386fa 0x2e2e2728b8a9303 0x2a8a275c4eb17cd 0x61c5c544e589ca)))))) (q (q (q (q (q (w 0x2e2e69a88bc9547 0x11f424183b51585 0x2f64450447d976e 0x2f9e12b8b409587) (w 0x303a631c4f90da1 0x72c4cb86110b06 0x32ee128823a98f7 0x15364da8a2b0a99)) (q (w 0x293269ac56517b1 0x163c4ec40018002 0x276616e87f88b1f 0x293629080231629) (w 0x231a35ec6bd077d 0x2afc1674d3b89f2 0x34f6081833a859f 0x2b0c44e4d3f86ce))) (q (q (w 0x350603787509587 0x2a1a6a1c1cf148d 0x6c42c84d458776 0x351e1aa8b368b23) (w 0xbf26a4c28704e1 0x4cc3b74d4b825e 0x352c693818302fa 0x32ca6a5c1831a4e)) (q (w 0x66c4d24cb38466 0x353e0908c329a9b 0x17d26a8c5eb1125 0x242429a87db19a6) (w 0x1f9442c888f1896 0x1a7c39085eb112e 0x6345fc4cd391de 0x2fcc6a88cd30ba6)))) (q (q (q (w 0x17ac0574cd38bca 0x10045578b189aa7 0xd3c1bd8cda955f 0x2d664b08b589633) (w 0x2c6658c822d19b5 0x6cc50f822d0c5d 0xd3416582c3059a 0xee2166c37d069e)) (q (w 0x321a66dc3c312fa 0xd3c1a68237045a 0x5b46a38cd30bca 0xd3416581b0845b) (w 0x37419a4c87869e 0xc4433a8aa8866b 0x2d041ca83250d3e 0x22341aa837b042a))) (q (q (w 0x17ac64383531916 0xcd45fa80130596 0x5b41438cd3045a 0x32e43df422d97e6) (w 0x4ec2f285eb064b 0x19d60b681330252 0x4e4092812f0649 0x19d42f28bf50bd6)) (q (w 0xb32116c16d045a 0x334c619878d0f76 0x6340c9818317e6 0x4a43c642cd845a) (w 0x35406746758266 0x4bc09086e8819f 0x1e3409286ca9553 0x63416686751552))))) (q (q (q (q (w 0x354c6a8822d0326 0x5841bf8010845b 0xe401d8ad3199e 0x33c0bd42cd816e) (w 0x1daa067c76f0d96 0x1e1a33ac11f01aa 0x29e413a4bf38336 0x35606a877a9a8f)) (q (w 0x22243cf84c309cd 0x9fc4eb4d5590ee 0x8c41a783550e6a 0x8d46624d579aa6) (w 0x355e6ab822c9ab3 0x1b842f58a371aa9 0x164094813b11de 0x31426aacd571aa6))) (q (q (w 0xdec1c980110626 0x321c19a8c8b06aa 0x216c3bd888d0596 0x1a7c2f58c5192be) (w 0x8b46698d5311de 0xb2c1a94d579aaa 0x18fc0654d5b8466 0x30d4537899d0032)) (q (w 0x32e444888b0f7e 0x1cec37988d70bd6 0x4bc61882fb0a6a 0x2fd404c80ff0272) (w 0x30c66a98d571aaa 0x35560c9818d0f19 0xdf432f818d019d 0x60c6a585d31aaa)))) (q (q (q (w 0x355e0c687bc819f 0x354a6aec4db0969 0x6343e340cf819e 0x35861be8c869abf) (w 0x2c17e8d551aa6 0x8b466980cf0026 0x3552067cc310306 0x8b66a585d30252)) (q (w 0x354a17ec1930ed5 0x60c661422d845a 0x30c406785d3845a 0x334e0c686ca9987) (w 0x354c6a5cd55024a 0x30c4067822d1986 0xd540f28d46819f 0x8b6118834f1632))) (q (q (w 0x3542618c09d0c35 0x6468240cf819e 0x330e19082410372 0x17ac3df80d50301) (w 0x32e665c816c81ab 0x1e7c1f5822d112d 0x1f9442c888d1116 0x8b62f28cb911de)) (q (w 0x16fa1f5c4bf0d6d 0x2d1265cc1ab035a 0x105c3a64d05842a 0x153453b85bb08d6) (w 0x34b444b8c4b06d6 0x1cac39d89f30e72 0x2254445885911de 0x70c6828b9e8a9b)))))))) (q (q (q (q (q (q (q (w 0x1d3658c837d069e 0x225c260854d11e5 0x225444884f90e9a 0x1ce43eb888f111a) (w 0x1d362f2832f05f6 0x1cac44b84c11a59 0x287c4fd835511de 0x33c116874d046e)) (q (w 0x22242f2896b01aa 0x13e42a640d58bd6 0x2eec547888f1122 0x257c16583f5112a) (w 0x2a3a116c32f05f6 0x224426084f90a9a 0x153644b888f112a 0x216c6b0474d85f6))) (q (q (w 0x17ac197822d0e9a 0x2ad4547422d81aa 0x21644458c4b0982 0x1d36477872b112e) (w 0xc9439a8d4d16f9 0x358464383550ef6 0x15ec2ad83a30362 0x8b42a5874d13f6)) (q (w 0x5b44b580cf0b26 0x6ca116c0d50bd6 0x8cc1a985610746 0x200462843259ab6) (w 0xcbc17d854d0e9b 0x3544b5822d064a 0x222206ac5e50bd6 0x2bc06a822d8bd6)))) (q (q (q (w 0xc8432240d58bd6 0x27ec129852a8a9b 0x115c1fd42539872 0x79413b43fb876a) (w 0x2c52c46458536 0x203c643480180b6 0x16c53c8278901f 0xd3a53cc00b14b2)) (q (w 0x20062e08c871002 0xd54301896f0e69 0x21644458c4b1212 0x1a7c44b88010fca) (w 0x5b42f588ef0e56 0x2a84576496f81aa 0x224439684f9097a 0x225c44788951896))) (q (q (w 0x25bc40783550bd6 0x3312550c0d50b82 0x2a844b783250466 0x22424b7c0d512d6) (w 0x2a3c27c84470436 0x18b42e384cd0dba 0xe4c2f8831f13ba 0xa04141869f13e6)) (q (w 0x1cd4477873b04fe 0x22543cf888b06aa 0x134c44787e510b2 0x5b42f5849b1002) (w 0x1cd6067896f01aa 0x30a4245c60b0915 0x17ac53c874c8c17 0x25bc39a880f06aa))))) (q (q (q (q (w 0x3566a980d50b82 0x221239ac2eb1625 0x1884221474d8886 0xf661ec80f89003) (w 0xf7a06ac5e501a9 0x128a01ec543007a 0x130c53786db013e 0x1e7c3df873f0196)) (q (w 0x32e2f5888910b2 0xbec5fa81330252 0x32a407c0d501fe 0xbec407812f024a) (w 0x2fd2065c0d501fe 0x35406581390276 0x1d0a065c5eb015e 0x13ac3de40d5832a))) (q (q (w 0x30cc157480f8f92 0x17ac06581830ef6 0x4cc0c98aa8855f 0xabc2e980ca91df) (w 0x35540948d4a8ba7 0x174c2f580af12df 0x1ba2065c0cb055e 0x174e09182af8326)) (q (w 0x29e6095812719a5 0x1f12550c4f91899 0xec64c4b13831a 0x17c0298ce10126) (w 0x2c6614e800f15ba 0x63a5bec0e30301 0x82c1554a4b9496 0x30ce1e7868e9853)))) (q (q (q (w 0xfd609c82cb07e9 0x296261cc6871441 0x10f252cc00b0276 0x198221ec3a10746) (w 0x144c4724661826a 0x144c3d947918f22 0x1e4422047b3928e 0x314611982a2928f)) (q (w 0x321e28985150b4d 0x167264cc4790c71 0x101c2584cc5850e 0x297c2fa4d2d883a) (w 0x29662018a5894bf 0x15826a3c3710d99 0x324c00a4d4b98ca 0x356e0ec89449927))) (q (q (w 0x29a26b0c2b11289 0x356c45e4d6381ae 0x6f42c84d5b906e 0xdc42e789688b23) (w 0x16460da859092d3 0x23c04a825b00cd 0x20766ad881c9acb 0x20d43ca89e91045)) (q (w 0x8341288c5093d3 0x31462d5855d0b4e 0x291c11e81c11665 0x224c6a388969ab7) (w 0x1b926a3c79f1122 0x1b7a6b3c12f0266 0x8c45864d698ca6 0x35b64c586de9ad7)))))) (q (q (q (q (q (w 0x22926b7c57b1825 0x35c6463888709d6 0x128a16bc02505ad 0x1d8a251c025022a) (w 0x6343e04d73832a 0x35de0c687c89aeb 0x1fc2562c0251589 0xd9c37a47f1804a)) (q (w 0x2a521b3c0250216 0x9439c8ce91332 0xc740ea83088e73 0x35e621b8a86952b) (w 0x1f2a6bdcc770e1d 0x945474b2d965a 0x286e0128a1a951f 0x35f605b80d101e9))) (q (q (w 0x1f2a6bfc57b07b5 0xe5a6c0c7bd0896 0x7643a74d839576 0x8a43ef4d858ec2) (w 0x358c3a84d878592 0xd3c6c3834c9b13 0x4a40928b929b0f 0x17c030823a9727)) (q (w 0x363614d8bc49b17 0x27e2623c007188d 0x34242a94d8f8242 0x1f4a684c8871102) (w 0x8c40d84d918242 0x22f40ec88369b27 0x1cee012873a9b2b 0x1eaa677ccef072d)))) (q (q (q (w 0x6343db4d978326 0x23d601288f49b33 0x23e2502c0251409 0x366e4cf857b09c2) (w 0x12920b9c02502e5 0x9425044a5804a 0x13d601284f48943 0x26f2253c025094d)) (q (w 0x9449349bd804a 0x1f6e01287da924f 0x1cf239fc0250e7d 0x941e0473d804a) (w 0x29fe0128a7e8783 0x5b2537c02514dd 0x94487416d804a 0x23fe01288fe921f))) (q (q (w 0x29da576c02515d9 0x943964a77804a 0x1bd601286f48e5b 0x218a0bac02502e9) (w 0x945214863804a 0x23c601288f09487 0x2da211cc0250471 0x9461a4b69804a)) (q (w 0x1dc60128770986b 0x2a72694c0251a51 0x9454d4a9d804a 0x2cde0128b369537) (w 0x34da112c0250449 0x943da4d37804a 0x32e01280ca8f6b 0x33a195c0250655))))) (q (q (q (q (w 0x940a440cf804a 0x9601286548293 0xd9a32ac27902d9 0x239422043678992) (w 0x367613d816c91cb 0x1eea6cfc10b0de9 0x4f42e04da180fe 0x36866d08856827b)) (q (w 0x266a5b6cb6d18e1 0x8cc6a54c718452 0x368e11482649a97 0x11044f284030dbd) (w 0x13d420d859e9b4b 0x369e22786e10e22 0x36a622484bf09e9 0x31b26d5cad302cd))) (q (q (w 0x10fc4424c6d825a 0x9c60fe8270887f 0x36b6090819902f5 0x233e10e8ae3119d) (w 0x1b7a0f1c27103c5 0x2de4138c17b023a 0x1eb40ca87671a22 0x6343e687890326)) (q (w 0x31dc36f4ae38306 0x1d9c57180cd01a6 0x6543e687890f5a 0x1b7a571c18d0326) (w 0x59a688c0d3019a 0x4cc41040898112 0x36be67a872a9043 0x33d4354872b1555)))) (q (q (q (w 0x29fa555c35d008a 0x179c1e84db1843a 0x25b64b684a49b67 0x36d609c80ad176d) (w 0x8c438989150019 0xcb650b832c9b6f 0x15e26dcc2ed0c21 0x10842044579987a)) (q (w 0x24402a82628813 0x321458d4c3d8882 0x36ee5d485809637 0x5b26dec2b7109d) (w 0x8642bc4dbf84fa 0x1cbc58f45798442 0x91419e45cb8b96 0x30407a4b1f849a))) (q (q (w 0x3c00980148183 0x76427c88389b83 0x29ba6e1c5230a3e 0x259427a4dc581fe) (w 0x15ec48284e092cb 0x156c20f8c129b8f 0x279e08589e6883f 0x614039894902e5)) (q (w 0x168467a87109b93 0x37361d88c129b97 0x1cf40b289db1275 0x36be6d786009277) (w 0x26ba6e7c28702c9 0x6b42ab4b6796ce 0xb246344dd18352 0x117c2d54c699232))))))) (q (q (q (q (q (q (w 0x37561428aa49ba7 0x26526ebc3e10949 0xcc04a4dd98bca 0x257c65f8cca9bb7) (w 0x31dc6a6895e9997 0x6343bd87bf16f2 0x24de49b873c9a9b 0x1e7a511c0331445)) (q (w 0x353605781931a9a 0x1efc0c189a31601 0x1d640c8879f0316 0x1efc4988d4d0ef6) (w 0x1d640c1877b0316 0x194c4af41919a9a 0xd406c89629603 0x3cc1898cf892c7))) (q (q (w 0x19345224d4d8322 0x258c6a680c302e6 0xdd40a6899b006a 0x1efc0c8835506f2) (w 0x29ba0a6ccbf01fe 0x1943df81910186 0x2f140b6496381fe 0x3d26a6ccbd148b)) (q (w 0x1946a6808d0296 0x82c0578cbf006a 0xd44b180fb12c6 0x266a01ac0af197e) (w 0x258e05e814b1a36 0x6440b980c301ea 0x9fc6ed4d1b81fe 0x1adc5138319072e)))) (q (q (q (w 0x181427a8447081e 0x224a6a6c4c1094a 0xcc4b14cc99992 0x59c1788cec9bbb) (w 0x12f43088ddd01fa 0x9fc6ed844709ea 0x3f20b3c0330322 0x59c1cb831312c6)) (q (w 0x1a7c3708d4d112e 0x193c32689b51332 0x1f9444585631a36 0x3fc3df819110b2) (w 0x1940a6812d1112 0x32fc01980351056 0x33042744167815e 0x330427a464f8186))) (q (q (w 0xc4c1cb86a70dc6 0x225c260864f01f6 0x6440a5814f0c26 0xcc096888901fe) (w 0x237c0b9414f997e 0x3d418980c3072e 0x3fc0c8814f01fa 0x5343df8cbf0066)) (q (w 0x53e0b380af00ca 0x25c6d189d31991 0x2fc05e814b1336 0x32fc019888d10b6) (w 0x184c44b414b84fe 0x23427481510982 0x3d46ed80c3088e 0x59c0a7827f0296))))) (q (q (q (q (w 0x222407f87bf0322 0xd4032814d025a 0xd60578cbf0066 0xd20a5c3791a15) (w 0x15042d6414d833a 0x18c2308096829f 0x59e05b815e82a3 0x247a327c9951491)) (q (w 0xc2400d804705ba 0x13a4373868d060e 0x91c0b084bd09ea 0x13a61cb839306aa) (w 0x46c1f5c62b07d5 0x13d400d80470142 0x1b8c0b983070612 0x1a7c353864d131a))) (q (q (w 0x30c04a844709d2 0x3f407a83130416 0x64442c87e51116 0x6740a1832f1056) (w 0x53401f803903f2 0xf54018411b8f7e 0x17c03181bb0772 0x3c41058207011a)) (q (w 0x2dc05f8039033a 0x84c031898881e3 0x244c4ef414d811a 0x53414c88110427) (w 0x3c407d80ed0056 0xe40ce888d10b6 0x46c05b80bf0f7e 0xee401683de81e3)))) (q (q (q (w 0x17c03180fb0376 0x254047820b041a 0x46c05f80b701e2 0xe40ce888d10b6) (w 0x285c60540f180ca 0xd346c382d5007e 0x3c40a5819d111a 0xd40198005007e)) (q (w 0x332c638411b833a 0xd408d865f069e 0xfc078814b033a 0x2dc658895e8237) (w 0x3c40a5806102ba 0x5360ce8035007e 0x2f40ae805f1995 0x52c0ce80351336))) (q (q (w 0x5360a6803f01e2 0x5740308a171335 0x3c40a5819d006a 0x1844cd8c0b007e) (w 0xfc078814b02ba 0x534019819d006a 0x184109808e806b 0xd405f80bd1336)) (q (w 0x1943df888d10b6 0x67408d881101e2 0x30201ac14d0066 0xd43bd40c18766) (w 0x70c0e382a481e3 0x52e38a873c8237 0x2c020a6c5651b5d 0x84e5d2819b16f2)))))) (q (q (q (q (q (w 0x2654143819102c9 0x130427344e99022 0x237e078879e8dcf 0x13d248fc191137a) (w 0x12f4547496388a6 0xb7404e86269313 0x1a341c983050612 0x114147828b0d52)) (q (w 0x8cc677462782ca 0x1f9444586269493 0x22546ec832f0322 0x68a313c03f1056) (w 0xa3c1b9873b05ba 0x1a7c1c98397048e 0x1f94445814319ea 0x68e2fb832f0322))) (q (q (w 0x223a580cc350d69 0x252402582390956 0x4e409b895f0f7e 0x129a255c8590fca) (w 0x31c61f48c4d0b6e 0x8542558b011111 0xd341a580ff00ae 0x259c1828309055a)) (q (w 0x22440dc86250e76 0x91c1b4827f051e 0xe4c1cb8a4906aa 0x21643f2888b0d3e) (w 0x26540d1879f0322 0xfc41584e90c4e 0x3c43ac41a399ea 0x283c148879f01e3)))) (q (q (q (w 0x225c67a869f02ca 0x68e0c889950346 0x1e7c44b84cf1a8d 0x1a7c0c8864e8957) (w 0x13342278a8e8c4f 0xda40dc862d0d6a 0x2cd41c9828f0516 0x21643f2888b132a)) (q (w 0x237c34f882b0322 0x114c60289628c9f 0x64432787590522 0x189e31387110dc2) (w 0x12ac07882910e01 0x152c2c98627112e 0x3c667a872b0e22 0x73c07889191121))) (q (q (w 0x3c601f84e90346 0x68e4cd8ce703d1 0x183a274c1911669 0x20aa313c37714a2) (w 0x8cc4fd44e989d2 0x9ec29884448c9f 0x285c178861117ae 0x193c47081a306ee)) (q (w 0x1c0601f80f11126 0xb1c2ed80bb05f1 0x18842c381a306ee 0x149c4af85ad0b52) (w 0x275c446885b03e2 0x3c4449870104f6 0x2ee274827f007e 0x25120d1c2010df1))))) (q (q (q (q (w 0x11242d986b511aa 0x12f42b18a8f0aa6 0x17d42e686110c1e 0x1f9444582d90346) (w 0x1a34390851910b2 0xd5439e8715008a 0x33d434f8393048e 0x8a40f4899b0322)) (q (w 0x33d434f8cef042a 0x20ac0c880bb10ee 0x224c3278891112a 0x13a413f803f01e2) (w 0x158c32140bb932a 0x33bc1aa82150aa6 0x1cf434f87150726 0x2ec44784f919ea))) (q (q (w 0x216c274827f132a 0x224444a888d0322 0xfc07888930c9e 0x68e2d182788177) (w 0x8cc2ae85a514ad 0x7c60c8854e83d3 0x13a613c82f99056 0x193e4ca8cf51201)) (q (w 0x8cc1148ba10a66 0x9e40788893007e 0x173c05d882b03e2 0x2ee44a80bb112e) (w 0x2ec282823309d1 0x131c25240bb807e 0xd4c23686b501fe 0x16ec2dc82ad0572)))) (q (q (q (w 0x14f437b86fb0b8e 0xf8442c888b0bea 0x299c25e84f489d3 0x1b8c4ca84e90b9a) (w 0x1a9c36a87370e46 0x111c1ca869f0d46 0xdf44a8827f0f3e 0x7e42a08a3106aa)) (q (w 0x189c5d5899b0b02 0x13dc44a882b0322 0xfc2af896b0a32 0x3c444985050af6) (w 0x274c1518d7e89d3 0x14cc47444f789c2 0x1bde2d585a704fe 0x64442d899509ee))) (q (q (w 0x184c24485cd111a 0x3c4449857b0c1e 0x70c2bd8b9e89ef 0x2c3c44446f98a0a) (w 0x13d425e84c314ce 0x1a9c43b86e30c42 0xdf41ca80710f3e 0x1d6422386f906aa)) (q (w 0x216c2a082a112a2 0x25ac282888d0322 0xddc27b407184fe 0x28c227bc03f1336) (w 0x2ec40884f700e2 0x8bc4b580f11126 0x1c6282803f09d2 0x1dec01a80651979))))))))) (q (q (q (q (q (q (q (q (w 0x28043cf80bb1022 0x20ac18d88970322 0x1332032c0711896 0xe4c01a879f191e) (w 0xa0c14089950ef6 0x64442c87e51116 0x1a7c4158b351022 0x111c0c88a8f19ea)) (q (w 0x204443b82b50176 0x265419540718176 0x1d6405d88110322 0x3c4449807108be) (w 0x8bc10684f680e3 0xfc4fd821b12a2 0x2ec03280f11126 0x836625864e80cb))) (q (q (w 0x247c15a44e98a66 0x13a42d6827f056b 0x19444b80f11126 0x1c443b80bb1022) (w 0x2ec15a881080cb 0x9fc27485ac856b 0x154215ac897056a 0x12f41f487f50b62)) (q (w 0x176c63d86111112 0x266c1dc864f06ee 0x347c447814f0a7e 0x14cc2b185850b0e) (w 0xfc0f885ad0b56 0x224c446882b10b6 0x2244038889501e2 0x19439e871511fa)))) (q (q (q (w 0xad405d881110ee 0x1c4078889310ee 0x224c17c85ac80cb 0x183a0f8c07101e2) (w 0x1bdc2e68c4b19a2 0x84c3df42b58322 0x2b4c3bd879f1546 0xcac44486110eb2)) (q (w 0x266c1bb8c7b0bb6 0x216c3f2888b0b0e 0x2254446819110b2 0x265415a820d1022) (w 0x14cc03880bb007e 0x224c0f8853f0a82 0x161410644e981e2 0x13a41dc8995056a))) (q (q (w 0x216c01f85410a7e 0x1c40788893111a 0x1cea106c1f10a66 0x23f449542b58de6) (w 0x7c429980650e7a 0x834447882b03b2 0x19605d881100e2 0xb246c3847b0b95)) (q (w 0x24da038c2d10386 0x8c466a40bb87d2 0x1c44cd8ce704f2 0x184430782d10af6) (w 0x302038c88d10b6 0x12e2060c3dd0342 0x2af406041f18b8a 0x7c409681370272))))) (q (q (q (q (w 0x102c3bd80bb1112 0x16b431089d310ee 0x161430383b90a86 0x8542eb888d0ac6) (w 0x9e411988910462 0x190c42d85d919ce 0x1c42ec899b19ce 0xfc032888d10b6)) (q (w 0x142038c0f11126 0x146038819106aa 0x1bdc31089d308e9 0x22340c8885b0c12) (w 0x259432b40718b9a 0x12f422389d30eb2 0x64442d86130dee 0x274c2d640c1911a))) (q (q (w 0x195c1cb875904fe 0xee42a18cf703e3 0x265403880c10b0a 0x64442d85cd0bae) (w 0x3c4449888d1056 0x1c6028881100ca 0x22340c8885b03e1 0x216c1dc854319ee)) (q (w 0x183c308842d111a 0x53c4e841f19022 0x1a34223827f060a 0xab40228a8f166a) (w 0x216c0f884830b96 0x15ec30884bd0322 0x1c9c18d88110c1e 0x20ac078889300ca)))) (q (q (q (w 0x266c03889950322 0x1ff41a5407180a2 0xddc27b8c8b029f 0x19403881c30592) (w 0xd32028c051007e 0x26540604071829e 0x252c2e685d71022 0x1441bd858715fe)) (q (w 0x19407888931056 0x33dc5074051807e 0x163a060c8970322 0x3020a7c2330bc2) (w 0x33dc32b40c180a2 0x3043cf80350eb2 0x26543bd882b0322 0x252c0a78278806b))) (q (q (w 0x144032803502da 0x2ff401f80f11126 0x19401a881080cb 0x3060ec8b6880cb) (w 0x1960c886a500c9 0x9e20a7c4c1151d 0x1440328a570c32 0x204417c80f11126)) (q (w 0x2a9a01ac03f006a 0x289201fc4410842 0xcf402480190432 0x1464d7897114de) (w 0x8541a287711045 0x2642032c0ff06aa 0x178c07280e11692 0x2d242f0868481c3)))))) (q (q (q (q (q (w 0x38401a40f18462 0x1dca0f8cb230302 0x1292069c18101a6 0xd7436d883b17e2) (w 0x3fc3b880650e7e 0x8cc2ac8823042a 0x34c001882d1642 0x11141f0802b04fa)) (q (w 0x4dc61f4065805a 0xac016844500ca 0x1dca032c0d30006 0x5060a0820d832e) (w 0x5fc06980050006 0x292a168c91900ca 0x1e54045874f06b6 0x208c1688123160a))) (q (q (w 0x9ec48c821504fe 0x5fc06980ff04fa 0x25b427a42d180ca 0xf840c180ff0986) (w 0x1a3c222882d088e 0x110c06981210f2a 0x1940bf82d1005e 0xb44017868f0282)) (q (w 0x5fc06980050006 0x133c547414180ca 0x30943a581f285a3 0x291c0f389cb156e) (w 0xb4441d42f98006 0x48c3ca82f907bb 0x110c59084ad088e 0xc523802f088a)))) (q (q (q (w 0x1940bf818301a6 0x13841ee42f98282 0x209c41884470e96 0x2ffc032817f0306) (w 0xd1413d81210f2a 0x4dc590802f04fa 0x34c17c81410006 0x15943c8883680cb)) (q (w 0x20ec36c87150aaa 0xf843098b99094a 0x2c6c220803f0846 0x9f410a834500ca) (w 0x1e541e683cf005e 0x4844168b2117fe 0x50441a82f9026e 0xfe00180d301fe))) (q (q (w 0xd2032cb811619 0x356c02b8181092e 0x34e01f81f100ca 0x291c0e08b3103ed) (w 0x34c222805b047a 0xd2069c03f03e2 0x34c58681418bce 0x22c15540d3807e)) (q (w 0x242c389817d03ef 0x2c34296855d0b4a 0x19413c844304fa 0x5fa11ec03f01a6) (w 0x264411e80a903ee 0x1574202890b0b4a 0x19429684450886 0x9e4586827d0e26))))) (q (q (q (q (w 0x20b2032c0d3007e 0xb843ca813111e2 0x2644054817f0306 0xfc0698065046a) (w 0x219c0c041f7888e 0x19411a899103ee 0x26420fbc03f01a6 0xd5452a423d90ce)) (q (w 0x130c1b38d9f1076 0x60217cc82d0f2a 0x208c17c811d047a 0x8d44c8821503e2) (w 0xfe41f08b05007e 0x1940fb84410ab2 0x854586403f81a6 0x34e07889aa80cb))) (q (q (w 0x3c63b989590069 0x10e20f8c19b0ee5 0x63c3f78289051a 0x1d3c22684f5099a) (w 0x33d434f86e103e2 0x60c3ea8825105e 0x20d43f884ea831f 0x4dc4168b250986)) (q (w 0x20a4281818f1046 0x3fc00180f1007e 0x7c601a80e50302 0x3c40f8820d0f29) (w 0x7de10680f083e3 0x208c59180e10301 0x7c40fb8795031e 0xfc414803501e2)))) (q (q (q (w 0xec0438daa807f 0x3862e78a76810f 0xd4a078c1850fdd 0x4a4372418f861e) (w 0x2d8431741f1824a 0x52e0a5855683ef 0x8364508115109d 0x8f641082370d61)) (q (w 0x11217ccb2709a5 0x28ac4d7430f950a 0x5b21e7c5bb06cf 0x173c37843dd852e) (w 0x10b615b8a7e87f3 0x2144462821d16d1 0x11362f388948873 0x252419d83570c49))) (q (q (w 0x2a4c50c417182e2 0x23b40b88a6f124e 0x1ec0b8c0450c6e 0xe5c1ac831900ea) (w 0x11d667a869f072a 0x7fc18283310725 0x2c3c533447b83f6 0x120e22d8621132e)) (q (w 0x3e225cc4011029 0x6745ef44d3806e 0x13de1be8d1289d3 0xcd2282c37d1a55) (w 0x4940ae433581b2 0x22604580888a5b 0x86c2308dd31825 0xa5c3ef44618af6))))))) (q (q (q (q (q (q (w 0xb0c3228277052f 0x14fe2128c0884ef 0x150604882550475 0x26f22c3cb83113d) (w 0x30dc1ca45b1850a 0x157e1ff855e8b8b 0x172e0c1808d1805 0x1f343e389cf079d)) (q (w 0x162e001858a879f 0x2c322f0c5a50555 0x3b411886078bce 0x186648684448c13) (w 0x29ea0fac1f50885 0x71c5d5464389ae 0x16365aa858d0c9f 0x2782342c13716f9))) (q (q (w 0x2c1fa468f879a 0xecc2388b3e87eb 0x1a9e06d84d28d4b 0x24c0488033033d) (w 0x1b6605581808d63 0x3552378c51517cd 0x248c0b646f99aba 0x19be1be866e8df7)) (q (w 0x15fa380c1331551 0x135c2c1457f845e 0x39e33a80e689af 0x36d233ac9b91a59) (w 0x358c10947278016 0x1a961db86a48427 0x138239bcc8711f1 0xe8466d44e1933e)))) (q (q (q (w 0x7360e68c468e97 0x16223f2c1a915ad 0xecc01e45898b1a 0x16360998db6807b) (w 0x8f2232c3b308c9 0x67458c423d8016 0x15e60d485788ffb 0x12e2122c245119d)) (q (w 0xeb41fd44b9801e 0xf6231803c875b 0x1ff21fdc3b508c9 0xddc62d44658256) (w 0x31416047fd86f6 0x23742b784408583 0xd961b28b508adf 0x169a408c7350fbd))) (q (q (w 0x15f420f85ab1a3a 0xe140b0441f970a 0x21e408a8840870b 0x1fc4407457d8f7a) (w 0x208a3f8c7c117de 0xc6c41b480f8636 0x107e20f8d6e902b 0x2d2410c31b15bd)) (q (w 0xdc4429486781a2 0xa5a467c9bb0f2e 0xf3459042978536 0x12dc5bd84ba91ab) (w 0x156c378856091bb 0xd7415b88cc8de3 0x213a19ec33d067e 0x9043f248df8896))))) (q (q (q (q (w 0x13619d8339009a 0x2e723f2c5e3015d 0x184a14ac2950532 0x2ac07a48e184c6) (w 0x3f2055c37d016e 0x2f1c13d80b7040e 0x60c6aa82950072 0x31fa103cd270386)) (q (w 0xa541a586cb18d2 0x295c50f8b39053a 0x23a61978267125e 0xe2c43184f30d99) (w 0x3cc0618307071e 0x1cec019899912ce 0xb943db86cb135e 0x60c15682c3058e))) (q (q (w 0x1e4c3e3438f817a 0x154c2aa89cf07c2 0x26bc05d87d70f7a 0x178c3df44f38f92) (w 0x4943e086cb09e6 0xd2c1a68215025a 0x1f3c3e58b2d071e 0x341c32f88e90f92)) (q (w 0xe3e6938d55040e 0x2e4c6ed845f0fe1 0xa743dd80ff025a 0xb1c63980f689e7) (w 0xa74279834d142e 0x349c0c180bd071e 0x3554683865f11d2 0x252c214438f840e)))) (q (q (q (w 0x2e74114806104ca 0x23a40c1838f052a 0x9966aa82071a0e 0x3f21c7c0b70a59) (w 0x341c05e81c7179a 0x1b2c5e580f28853 0x99c4978b391752 0xa740438429065e)) (q (w 0x341c32f87bb0f8a 0xcc07e4087817a 0xbac1788c8b1726 0x71c5e087bb017a) (w 0x32dc07640f394ae 0x13a427e8ddb0156 0x137456989d30076 0x2ae05e87bb0f8a))) (q (q (w 0x176c36589d31bb5 0x9e40558aad165e 0x1f1405e808701e6 0x21e683865f0f76) (w 0x3234365803315f9 0x197c0438295173a 0x81c6aa8d0704ca 0x110a043c1831a4e)) (q (w 0x158c39b40ab8a52 0x71e037874481e7 0x1682103c6ef1069 0x13e454342658a6a) (w 0x3ec17780f4852b 0x414651879685df 0x1e72214cc95108a 0x8743b844f386b6)))))) (q (q (q (q (q (w 0x14b666f882c8a53 0x197e1c98caf1029 0x6163e581850f55 0xa9a377c2870b3d) (w 0x147a12dc25b011e 0xbc46dc42a7949a 0x103c20b855085e3 0x80c0fe8520881f)) (q (w 0x78626e81e08407 0x1d1642684f91095 0x24723c9cbbd1069 0x140c2b047f1843a) (w 0x23b649f881291d3 0x23e62bd8acb1add 0x1f2a233c3e108cd 0x349a0c4c7650312))) (q (q (w 0x146a480c1831572 0xb4188451b8a66 0x179446e8445068e 0x2302486c1ed04fa) (w 0x247e2aa82390aca 0xf840b283131219 0x22440c888950472 0x85413f85e9111e)) (q (w 0x7b413e827b195a 0x1b0c1f842398bca 0xfc62868413049a 0x5b2361c1371979) (w 0x1b0c5be890d997a 0x184211cc23902da 0x15bc1a28997161e 0x156c2b08b030a2a)))) (q (q (q (w 0x310446e896b08be 0x17942008c33160a 0x30e451c456f8012 0x1b0e00489970bca) (w 0x24ae22f84591441 0xc418981ed0df5 0x1dec06c803301f2 0x12345f58d551126)) (q (w 0x1aa4342892b0d0e 0x265c48985e5008a 0x2422e856f08be 0x1a1c21d86c28d0f) (w 0x116422e845f0ade 0x2a3c25e898e88b3 0x1a1422c87c5031a 0x12f45724459888e))) (q (q (w 0x13e40c68a8f147a 0x22b43e288b11172 0x1c541db88b51152 0x31ac25546878e7a) (w 0x992361ccf50e56 0xc40f6816d050e 0x224c3bd80d90066 0x10ec4478cf50e22)) (q (w 0x17a4223845f0d86 0x1b0e05f80f484cb 0x12f426c8d55151d 0x117422c868704ca) (w 0x1a14004844708be 0x9962f2856f0bd2 0xf8438a8ba30e31 0x237404a873d0586))))) (q (q (q (q (w 0x1f244e787cf0d22 0x357c0968033010e 0x2c4c6aa8d27031a 0x15bc2f486850306) (w 0x21e11c82650bca 0x266a22cccbb0a81 0xd3c1618cbb0532 0x2a9418983550622)) (q (w 0x23c13f806102ca 0xbc014802d012a 0x29c459b45418886 0x2e3a343c16d08b2) (w 0xa6410a8bb5123e 0x1a1c13e827b0dae 0x20c15682c31716 0x26bc515873d0e2a))) (q (q (w 0xa6419640838bd2 0x20c348831104f6 0x110c0178029005a 0x20e2f28541033a) (w 0xf84041871b0f21 0x15bc2f4812d11ba 0x21c11c82650bca 0x17a438d89468107)) (q (w 0x23041b887a6865b 0x33d439584aa8a83 0x27942b780830f66 0x99422083c507ee) (w 0x12ae00180050472 0xd0c5cf8c7d1879 0x30f21a1c5930d0e 0x1a1e64387371746)))) (q (q (q (w 0xd0e13383431125 0x9f413d834118f9 0x60c343834302da 0xb0c25582f91aca) (w 0xbc014802d0622 0x27942b785e5078a 0x994189844107ee 0xd0e00180050472)) (q (w 0x110a255c98f1021 0x1411c82650686 0x1a1e63a816c8687 0x594354827f19ae) (w 0x21c041832d008a 0xc2b782650686 0x248c4494083800a 0x19c12a827d02da))) (q (q (w 0x35540b2827f0d62 0xc13283430d0a 0x11435480830c86 0x13da043c5e5000a) (w 0x15bc0438acf16aa 0x17940418643000a 0x35540b586b0810f 0x1c6c39b82f904c6)) (q (w 0x9941a18685010e 0x20c00280030bd2 0x2444c088e0810f 0xe5c1c9827f06aa) (w 0x1146b286a90306 0x9c3928459159e 0x20c321808703da 0x142b7834304ca)))))))) (q (q (q (q (q (q (q (w 0x8e42f286850006 0xf144754083800a 0x2ea20b5c547010f 0x15fc62880070ab2) (w 0xf1422d8b43081a 0x20c2a480030762 0x83c28985e512d6 0x17a4107816b0bd2)) (q (w 0x21e043854482d7 0x223c44a8b091121 0x32f407180310776 0x2ff40b6873d11fa) (w 0x2ffc2a482090422 0xc2f485330bca 0x32b448642398106 0x84401842638472))) (q (q (w 0x38c38d85490412 0xc62f4808704c6 0x1d643cf85b1112d 0x4841a389fb0413) (w 0x25ac55c8b7d0306 0x32b40b685e50bd2 0xb4131c311197a 0x32b40b68031005e)) (q (w 0x5ac2f480870472 0x60c55c8c028063 0xc4c35f8165010f 0x9ec1148c2882d7) (w 0x5ac0b681ed04fa 0x233469a88c482d7 0xa544484239917e 0xd0463e8239111e)))) (q (q (q (w 0x70c38888fd0622 0x33d439e83bb005a 0x8a4590827f0556 0x9f46568d5104f6) (w 0x20c2f2800303da 0x183a11cc16b0bd2 0x11ac1048939168a 0x16fc5be81210b9a)) (q (w 0xd5416f87bf0b76 0x2cdc03684f90406 0x216444488910656 0x5c3ac888f0322) (w 0x1cf438a88fd02da 0x26bc51588931116 0x80e04185e90472 0x2252104c8db0ddd))) (q (q (w 0x2da2101c5e50406 0xc440e7834b042a 0xc0168b2084cb 0xa5467e8310852b) (w 0x20c0018203055a 0x1bbc0c4420382d6 0x60c2ae8ab90ac6 0x2da42238aa5042a)) (q (w 0x73c0f581f506aa 0x17944b5831104ca 0x33d4388869502da 0x7ae11c890c8313) (w 0x158c4478bdb1125 0x7ac5be83470aba 0x33d4388816d12d6 0x80c2f285e90472))))) (q (q (q (q (w 0x6240718cbc83d7 0x8e40b6820303d6 0x1dea0b5c5e902d6 0x24cc55c418981b2) (w 0x1b8c3ac806d0f7e 0x7ae22380830e7e 0xa8c206820504c5 0x169c12e842313fe)) (q (w 0x6240f584410b5a 0xc4041800302da 0xb0c4cd403182d6 0x7ae0b283130622) (w 0xa6c13f827d0452 0x2c8401681ed04f6 0x32b404380830006 0x592018c16b0062))) (q (q (w 0x1304070416b8d2a 0x108c206857b112e 0x225444487370ac6 0x20c001871b0882) (w 0x7d6018845f0bca 0x25412d8af30549 0x3052101c03301b2 0x14d45ed88d7082e)) (q (w 0x2e7c2e285410292 0x11645b48559034e 0xa940fc8c65042a 0x23f467a871102da) (w 0x6745bc888b0e7a 0x2a9416f83550236 0xc13f83970882 0x20c2f280450d52)))) (q (q (q (w 0xcc0fa82030306 0x319208dc77b0062 0xd54220811b04a2 0x2de4041827f154a) (w 0x7d4101819d0306 0x110208dc77b0062 0x9541a742058a7e 0x46c048820504be)) (q (w 0x20c101819d027e 0xc401981f516f2 0xa1c0a4411b8ef6 0x357a09fc88f1126) (w 0x1f2a101c2870292 0x80e1018205831a 0x7d408d8447027d 0x7aa08dc5e902da))) (q (q (w 0x9ec13f86d71202 0xc590802d15b6 0x46c0f689190106 0xc8c188413f8062) (w 0x22340f5ca8b18ba 0x9ec36b813f01b2 0x46c0f6827d15b6 0xc8c67840318062)) (q (w 0x23c36189128237 0x2bcc003413f80c2 0x3554589811b027e 0x60c04380331572) (w 0x2d5a043c0d90012 0x21c480411b8006 0x4fe202880c810f 0x15520fac0031ad5)))))) (q (q (q (q (q (w 0x70c3f542398866 0x956143893a84a3 0xb3a12dc31718cd 0x97618f83210be6) (w 0x1e8c67a87110e56 0x97e2e787990f1e 0x1b7427d8a270299 0x319c29d873b13e6)) (q (w 0x171c67a87210bea 0x1c74663899d0dd6 0x1e8c5d784cb04be 0x173c2fb87990f1e) (w 0x206c16e804e84bf 0x173c2fa8c670a76 0x15c435a825d0ae6 0x384388872b13e6))) (q (q (w 0x1e8c67a873b0e5a 0x173c69b87990f1e 0x13e12f8cf50e42 0x30042c682311505) (w 0x6b462687f684bf 0x179c05742638352 0xa5640b816c84cb 0xa8e0d481ad0aa5)) (q (w 0xa964d28b791ad1 0xafa155c4b91a65 0x35b215fc73d0e2a 0xb3e49882c3972a) (w 0xd3a17cc4db18d5 0x67409681631b16 0x244c01d8158862f 0x306c18b84d509b2)))) (q (q (q (w 0x186a0acc12d033a 0xc643128dc90202 0x33c4fb80828203 0x20e58283f51b4a) (w 0x20c18bc44704a9 0xdc446681011072 0x22d40ac87ad06da 0x18d42c9878910e6)) (q (w 0xb7c1aa83130e7e 0x1e40398dcf166e 0x2b8c438807f110a 0x20e40f88b30ffe) (w 0x40640f8ae3062d 0x2a4c5378c311b61 0x231421c81fd0c4a 0x21441ac8101160a))) (q (q (w 0x373c59b82df0106 0x1fc442807900e6 0x1ffc571828710e2 0x129a041c81f1166) (w 0x28d2080ca6f013e 0x2b8c0878a6f018a 0x21c435b41599146 0xa1c67a8da71166)) (q (w 0x1cc3158ae3103e 0x21c4041815900f2 0x402041c7ff103e 0x40639f86db021e) (w 0xf3418d80cb1071 0x117c22188950796 0x2b8c0b280831192 0x24c02f840c82b3))))) (q (q (q (q (w 0x86c2d5819d0b0a 0x130426188cd0f5a 0x1e2422f84410936 0x17ac4fe8dc2862f) (w 0xeec40f83cb117e 0x110c58288c5112a 0x15641a8432388be 0x10341ba82c70b56)) (q (w 0x18c02f86df171e 0x25404980330072 0x4143d6819d053e 0x2a34252885101fe) (w 0x9fc19188a3062e 0x1e2422083e102b2 0x1cec379873f0db6 0x1d5c04188c908be))) (q (q (w 0xf845304083903e 0x207c0418b6282b3 0x6765718aa48107 0x2b8c2bd89890c25) (w 0x2014377429f888e 0x1cf454789db097a 0x2b8c40f829f1192 0x353c21c429f888e)) (q (w 0x207c18c81fd1072 0x1e2404187cd032e 0x21c43ff88fa83fb 0x1eb40fe82df1166) (w 0xd64536885083fb 0x130c3d6819703fa 0xa7c1958a8f097e 0x207c142819d06aa)))) (q (q (q (w 0x20c3e6878915c6 0x9c20fec8cd088e 0x2de40cd8c771a22 0x9c604187cd0f12) (w 0x1d9c13888f10f59 0x7f62238ae303fa 0x1e240cd8b790585 0x1e2214fc0830f9a)) (q (w 0x228c04187cd059e 0xa7c64e42c383fa 0xb3e40f81fd1146 0x198418bcd110301) (w 0x2a3c4e084bd026e 0xa142238ae3033a 0x7f4451829f0ece 0x1f341618197103e))) (q (q (w 0x67616787890106 0x21443d6819714d9 0x1f343c4835d06e2 0x37543b341fd8106) (w 0x2b8c40f82710587 0xb3c16887ac859f 0x7f40ce844715c6 0x7f4552419d833a)) (q (w 0x1d9c14282cf95c6 0xb0a191c81f04e2 0x2b8c40f82c3853e 0x192c0a2432d83fa) (w 0x133c39f82d119f2 0xa94428810b0687 0xb3c14287670336 0xc8c3d6832d1146))))))) (q (q (w 0x22cc43887ff03fa 0x1f343c48ae3103e 0x279c42841fd8106 0x9c431b82a50f5a) (w 0x1d9c46280450336 0x1e2413f82850436 0x23340ce80830f9a 0x2cdc46488a303fa)) (q (w 0x2b8c552881f15c6 0x7f6571881f0586 0xa14161cb351469 0x207c571829f0ece) (w 0xd3c6428316853f 0x67404187cd0f12 0x167c1fd06aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,409860003831472150),(24,963884132261617799),(26,1753270),(30,72845307808695871046230161),(31,100067303481398),(34,432),(38,52174349017582079009859655311515041832),(39,702630269064978460),(40,1193225992035504769351963476334033625973735442),(41,6494024117452704669832),(50,1035927981598490667),(56,8633923006042299809964),(65,133052584837151),(67,113811735502881),(68,66498631664601462463430801),(82,134700644655253),(85,1049453076279640231),(87,1753274),(92,7859141721854412218504),(93,486447589735653418),(96,463901001410535466),(101,15436537990),(103,131956831871110),(105,6899902034917492736139),(106,10201727009),(111,7158160955549053804682),(112,68727195140188),(115,824246153386319900),(117,963870386017198219),(120,1441184320109928477),(121,1085493967993765997),(128,409868250168680467),(137,122407096840658888262115334),(139,122407096840672632358789126),(140,94904624852840169098043423),(141,1053944579668435079),(158,986395533261389980),(159,1062978718568669323),(160,1892534),(162,3166841946425881851614106844371096164492353562),(164,62129319837744),(165,58830449360938),(166,563013732679901244),(167,68725584298016),(168,72845344589573134576918664),(170,14942159963120948469778),(172,1558357079889764378),(173,121508719665298),(178,3758489632),(179,66496823744058005826723980),(181,1080959577744670752),(182,1425454),(184,136123914096138964260731154650880609959942),(185,1288047087694594070),(186,481918149437308975),(187,716157013416132753),(194,1080950782457413665),(196,117660026331271),(199,842273747042099354),(200,1753121),(206,133054934138994),(209,1085497817961980074),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,1139543212648267893),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(227,5756032712778524876831),(230,1026919682832433320),(237,2089335797133173826439968242941962),(239,10846928735012546469894),(240,1139544310683238557),(241,411078048925822023393198867443441444667426),(244,8892389113699277168815),(245,37886791143605540932545076570524688534),(248,8855279414832968810608),(249,139104060407989),(250,1035930730847658123),(251,76473487395749536770498732),(254,133052584837180),(257,8855473070161667678241),(258,131951999451169),(259,11806970149549589790752),(260,13577735994431354273839),(262,8855419042361449373723),(265,102815008759953),(269,1139543212648169648),(273,10994520702001000833034),(274,517946946456313882),(275,747805852612901954708832616486),(277,1085496717980590253),(278,14631231578),(284,109411771653773557225807914),(285,1053937981860438154),(286,73148682898672905106964619),(287,1053944579064422538),(290,7383589410300383433029353218596896),(292,175925887426592),(296,131953543487632),(297,76473487400253688703828142),(298,62127776063520),(301,8296436493866094006271795234439202),(302,7708226811039760817526281473564706),(303,4624869766891562727773359695814790),(304,307042983687456028022492430370),(305,1630431714076123171),(306,1892538),(312,1089966777872556146),(315,596756014607177867081553363110),(329,18611220377559431438428876180721778719),(330,11811536939),(331,8892357563211104788655),(335,133055605227634),(337,199018853261347),(338,73146911889631994264559730),(339,108202698242202386500796492),(340,114363102093451),(341,71032804635591001771557038),(343,702641815480746017),(346,359),(350,11289668611578937106450),(351,936862529195171882),(352,757653760568581784290281644055),(353,7650803744),(354,37480832969673355421040684),(358,42041460236456695129922967692427534473),(359,8929156479614304075890),(360,68724845707293),(361,1089973376620331187),(362,1089971177462849682),(363,819741997626818590),(368,6715331001493094449206),(375,815239503753166984),(376,139102986379445),(378,1139543762471190740),(380,1139531115805499549),(382,10470228001),(391,30239925518358),(402,581900129672843494267743715462),(404,12416630936),(405,30789479956497),(410,100615582834826),(414,94909975088665088936460314),(417,2535548808413805732673688350990362),(434,14020088509751536082989),(435,371),(441,2515266397298923014271456770277404),(450,623988277582909994478114914452),(455,56826413324833400894414988),(468,14020088509202183315548),(470,76473450457222095818039496),(471,129207784136843),(479,179225630400518),(480,12323893270796965634122),(487,73148646198826344638726174),(488,1035941177416278150),(489,1035945575462789254),(491,132506990485703),(492,7416487435122425118868),(493,132506990485680),(494,132503030833198),(497,7017998479299053705295266750611462),(501,247616118739986772791587323910),(504,2211005499581924213504224828604426),(505,12175328513094859710474),(508,1711436585595928635),(509,131955691233486),(516,995415378242396298),(517,1053955576194228362),(518,1053962173263995018),(519,1630361895557537869),(524,100066229674038),(526,8634067138824709456076),(527,626470506330030860124707995828),(532,8043618172539943247899),(534,517946396431958042),(535,118208171532426),(542,13960339651),(543,8929160991461878939726),(550,16242237554),(560,76473450479738995181224081),(562,596756015787733446905841197195),(563,1630433370859987042),(566,185823505571858),(567,513465338672283666),(570,2028436574840827119644608366379039),(573,792375319070627035314632597536),(574,599233709255209296722970951818),(575,1089990970819895442),(576,1089990970954113170),(577,626470506330030856275813327042),(581,626470506071744914045481230512),(583,9003002017000365203609),(592,1558296054712647754),(593,12765561280206010277919),(594,1558296054712582170),(595,1558295504352788506),(596,129207314800721),(597,1139531664017686696),(604,8670996659618042208395),(614,1837523629790216221),(616,37480390175752494795735068),(617,7416419864085382987911),(619,1139543762806726861),(620,8412710713539151020189),(624,9335115465721481019580),(625,4026982432),(626,68727262109756),(627,1585329197416046624),(628,7416298266895443984529),(629,12765628834750780792858),(630,12765709898993713274909),(633,927827290380279867),(634,193520221159456),(637,194620672491619),(638,6752323570481717518472),(639,194621209395299),(640,1085497268004839597),(641,1859799),(642,1139513521471742109),(653,1612416773058781282),(660,481918149437284378),(661,1139543762806472877),(662,8043618185727237677083),(663,133056142303399),(670,1621357445551800360),(672,1135033560404377661),(676,128108541313192),(678,175924612169745),(679,11878719520),(687,1062978718434410635),(698,14905473674646081077292),(699,7464233777429623068103407508783170),(700,20605305834445075151186452002658992134),(702,8043708259925788049435),(703,1085496717980688557),(704,8929070911221921120426),(705,1139543762806735053),(707,916146359274931756155043266610),(708,73148867591322213893497014),(709,1035945575932190859),(711,76171219020333934464827560),(712,76171182131329593450250374),(736,14698438810),(737,100066027577372),(741,792720405232156705),(745,66194555386654602805952545),(746,2515288693821595256376713460154402),(750,131955220938833),(751,134706416484532),(752,8744698040578771058832),(771,968373987188228230),(772,463044587274596766002116124806),(773,76473450416684750496833712),(778,9335115471769533120691),(780,13893214406),(781,14351864145614343323654),(782,1612416773058781222),(783,14499438098204019736582),(784,8892357580805304344770),(785,14647012050793696149510),(786,14315123789751604543522),(787,1139540460647653546),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,76473487395749536770457772),(792,13355924648406880313355),(793,1135020363647705166),(794,3514655),(795,3547451),(796,990912328639144083),(798,193138595101796551330933850118),(799,3186967),(800,1765440742286835718),(802,1085468127255675049),(803,120410617782426),(804,3416349),(805,3514653),(806,3383583),(807,9335142475223409205418),(808,2547999),(809,102815075917963),(810,11812552750),(811,1441182120482701329),(812,277331515939561726010775109666),(813,2515266397298923009767857142906908),(814,216060746367042),(815,11806997171144266997792),(817,10884029392041627942946),(819,1396146124410241031),(820,3350823),(821,11031603344631304355874),(823,1139531114798792861),(825,3350827),(826,990912328639283339),(827,3481903),(828,3547439),(829,132505044336785),(830,3186995),(833,3350835),(834,986391135013560455),(835,100617126207534),(836,1058466323049865370),(837,11585073225236054728730),(838,3547447),(839,986406529787338887),(844,96218408771723),(845,7859263338288086687922),(846,80273610948709),(850,9335038907827223019674),(851,7933005276385547288711),(852,3547457),(853,113813010128967),(854,960671695881713977011655163933),(855,3187015),(856,62870636585529175610327175),(857,3219787),(858,222657816133698),(859,224307083575362),(860,3285329),(862,224305607139334),(863,131951059410991),(864,3318099),(867,3514703),(869,711649014735487006),(870,14020088508102268911676),(871,8929066404872709161106),(872,1035908187906162790),(874,3383643),(876,846779544954421395),(877,3514715),(878,13652112894998512156762),(879,1089951383434608754),(881,3514721),(882,1080944184179867760),(883,12987070839973460172832),(884,702641815480746012),(888,1058470170803470504),(889,3449191),(890,27808651491857247890653210),(891,8892393607397057691680),(892,9335038905074752634913),(895,170435509936178),(896,842260551895662620),(897,986406529451417754),(898,127008023109834),(900,130305953980587),(903,1053922586415644778),(905,11745444009),(906,3481963),(907,873778601320824878),(909,132505044328583),(910,1837537374155546690),(911,125903880405126),(913,3449209),(915,8634062628076712550547),(916,15637995687),(918,68727195009084),(919,1859767),(920,13208332681418425950255),(921,1711436585595797564),(922,139102986346675),(923,1085497268005109960),(924,68725651243039),(925,420),(926,424),(927,428),(928,16443400371),(930,8634112156672665083962),(933,626466576730762747728709083290),(934,1089985472321437774),(943,810742502202146832),(951,83572682735750),(952,32989308600346),(969,8634112154473641828406),(986,106394770266998495654314016),(1000,129206509478033),(1001,118208171556999),(1003,3416427),(1005,563013732679909480),(1007,1026919683100868776),(1009,1085485721589465289),(1010,1990842),(1011,120407194779795),(1015,1441184320109936669),(1016,91277847448039477437923375),(1018,481935743771099215),(1020,31738103136473059057565730),(1022,1139535512979595432),(1024,8892357580805170053314),(1028,6973711533054328791094),(1031,102266795671609),(1033,1058448728716075162),(1034,131953610063929),(1035,11812593707),(1036,1067482319001608397),(1038,93700606493217123155705906),(1040,1441220604195168288),(1073,563012083009585200),(1075,64987511238522682488291475),(1127,138550948626493),(1128,927841589400092719),(1129,1504246261309063238),(1130,8634058129426229575815),(1132,196819561537571),(1134,8929210537655118545042),(1135,1080966170586767418),(1137,10551947470165694996502),(1138,9298244509318241714383),(1139,207261968826400),(1140,129207046324394),(1142,601709890642776143012215996550),(1143,842260551895662625),(1144,50033148035101),(1145,562999986569347103),(1146,1080977170467880992),(1147,3383611),(1148,76473450479738995382894798),(1149,30225949692731098881392674),(1150,3481959),(1151,517972787932479526),(1153,123615100291544634567647238),(1154,15839617219),(1155,13892149319),(1156,175930249486368),(1157,15906234541),(1159,563012083009781840),(1160,9298001285247925452954),(1161,8412670175645416308881),(1162,102816082665626),(1163,3547423),(1164,129205167055014),(1165,2515288693821595256373964144181282),(1166,11142297321521979711530),(1168,13893156945),(1169,1441214006924009504),(1170,1080983767806247005),(1171,30790016974870),(1172,1080949679992578107),(1174,10738720915),(1176,87971601784967),(1178,120410416398475),(1180,2170465435547780508135207559380998),(1181,62127776071712),(1182,1855545174252716064),(1183,8965991420966902775942),(1184,981898531575742554),(1185,118209782210714),(1186,170427993702438),(1188,117570471175457090184601610),(1189,132503701938349),(1190,968389381894381715),(1191,2629947),(1193,7490080713748104462364),(1194,1139543212648317130),(1195,1139513522008596634),(1197,1441182120080048145),(1198,1085497266528444561),(1199,117657543196806),(1200,1695939),(1201,1585329197415661585),(1203,3449143),(1204,4612203982965828747293),(1205,16242229475),(1207,842260002139848737),(1208,3416379),(1209,707150362641645626),(1210,981864992377716826),(1211,1134987379708313724),(1212,837749804301860922),(1213,6862904954082770862138),(1214,1139531116141191322),(1215,8892393618396671246511),(1217,9335079442423026933899),(1218,76472970792329436844384458),(1219,14765744323),(1220,14831714336),(1221,120407261962379),(1222,3383607),(1223,16980418780),(1224,819735405792378934),(1225,1630361895557636173),(1227,9335079443522806939842),(1228,3416445),(1229,117659825176744),(1230,213311967297602),(1232,1135006073687965820),(1233,87421711753363),(1235,120409073901718),(1236,842260551895662682),(1238,1094477526070542490),(1239,416),(1240,986406526632845459),(1241,127005875372207),(1242,3416411),(1243,118211460325577),(1246,68722698223645),(1247,1035930179346415677),(1248,1089973374874959933),(1249,1612350795918393382),(1250,132505581248713),(1251,927821796849270862),(1252,11807055747636974190624),(1254,8633787858466026315806),(1257,8892357580805304238225),(1258,819734300642893855),(1260,259998540893987304747850629154),(1262,14315123789751940145186),(1263,117661568983071),(1265,13429788193594314203180),(1268,6369256027706776000641441565368346),(1269,118210788769875),(1270,118207566995527),(1271,11745411121),(1272,111834973357709642949214290),(1273,3449203),(1274,76171219020309195453202601),(1275,118211460325511),(1276,968361341596418201),(1277,1139543212648317098),(1281,8486484158686758821927),(1282,50583642456090),(1283,118208171557011),(1284,1612345298024587305),(1285,7674750867052342616200),(1286,68725584314442),(1287,1441220603993653277),(1288,16107061360),(1289,14429339750),(1290,933990),(1293,563012079788089376),(1294,100066161795102),(1296,9335151511563212128460),(1297,7674534665130150518817),(1299,15089999657227509891106),(1300,132505044304017),(1301,3416435),(1302,1058466323385409671),(1303,138552827355251),(1305,1134993975368638494),(1306,933942),(1307,1035945575932575878),(1308,76472970792326687528386754),(1309,87971601817739),(1310,13356005721448725102666),(1311,114363102060679),(1312,1053944579265749130),(1313,20771215838525594552040946039781605407),(1314,96768365748270),(1315,1053944579131490442),(1316,11806974655902626807840),(1319,856725236208822013031818412063),(1321,10671570967),(1323,129205167063215),(1324,8929210537655454359691),(1325,11585037196439035723823),(1326,13651108582383788974135),(1327,113650834099513975518986272),(1329,1825612478804273427332050008104978),(1330,14905419600110645796898),(1331,1139544862318485724),(1332,87421443293329),(1333,1666395091092914258),(1334,102815075917981),(1335,17594266632214),(1337,1657386792527921231),(1338,986403780672577695),(1339,68727262249052),(1340,8080385559347973898273),(1342,7674750854955835531409),(1343,32438948806682),(1344,10671570977),(1347,1612350795918622790),(1348,129206576603275),(1349,1026919682966642856),(1350,12765561280205473407007),(1351,6174670880),(1352,100616052662425),(1353,117570471193471488694116358),(1354,1396172513025007638),(1355,34155844117755873286561826),(1356,118208238706823),(1357,62126098341920),(1358,3959816221),(1359,102816485294234),(1360,109412029908202684592807978),(1362,4026925088),(1365,37783101277528364769828898),(1367,76171182131347190535807123),(1368,9298240006267967471818),(1369,4132561623149540032556),(1370,7707625169460437423101979533123650),(1371,819754099772031030),(1372,100616052662407),(1373,12215058489),(1375,37783101318046466825322530),(1376,76171182131347190535807180),(1377,111230030877649032968880176),(1378,68723436552224),(1379,3506207),(1380,1139543212648267957),(1382,7383693401798483610300883088785451),(1383,1139531114798727325),(1384,599233709292125307270466224332),(1385,9335079443521531822237),(1386,87971601760283),(1388,87421711761553),(1390,132502896590993),(1391,1441220604195176480),(1392,13873608931871713525801),(1393,16241279009),(1395,247605539200129040543652315146),(1396,11878760480),(1397,8892393618398818992328),(1398,63779392733266),(1399,139104060121269),(1400,10671538209),(1401,6752269527285920612497),(1402,797232803033186448),(1403,117269494126185788209430562),(1404,130306826453197),(1405,8412701699742960730266),(1409,623994928667413969166757707983),(1410,129207314809039),(1411,8670987639222433071242),(1413,2271877479334687806636249575604240),(1416,64383048328715367900954771),(1417,15369224225),(1418,450402848791388166),(1419,15089945614031377539106),(1422,132502896558225),(1423,1414190210337841178),(1424,1053962173465280650),(1425,6899902026121131114550),(1426,71032730812578761746538634),(1428,55012028466727877189181494),(1429,100065289355297),(1433,109413622153383),(1434,3691380768),(1435,62126433886240),(1436,103366643761299),(1437,11745443879),(1438,175934544412704),(1439,76472970792326687394119834),(1440,1026919682631098536),(1443,1103514961828012178),(1444,8929066404873044705419),(1445,8080642281020750913695),(1446,873796744135131270),(1447,70730646787499311108415622),(1449,3367548648892260790728930442054176270729756678),(1452,932341339932147846),(1453,118208238706835),(1454,6789122481387425939603),(1455,968361891486474387),(1458,1058470171944542378),(1459,63779392602162),(1460,26391433527334),(1461,11437499272096421175334),(1462,564566551271195428713596698780),(1463,29922832695026112912244742),(1464,1693422187086413880),(1465,11806479189566281744401),(1466,1139531115805253786),(1467,1139531115805270173),(1468,87421443252359),(1470,100615985512583),(1471,626470506071704371203474423965),(1473,13651113095330943262770),(1475,7600896314770914394139),(1476,8855274911783164182555),(1477,916151800327122249307646722098),(1478,163425616307353245215308726278),(1480,8412539555311223431340),(1481,58639802126322834567553158),(1483,851283145722814619),(1485,133055739748507),(1486,810742502202261534),(1487,1139543762470928564),(1488,9298244509318241452204),(1490,102815008759955),(1491,986399381686542483),(1492,102816753819818),(1494,1139543212312354989),(1496,981886983817895994),(1497,1139543212648366256),(1499,8634062630277010899082),(1500,73146948904731627220058258),(1501,138553096110173),(1503,53199082463666751790989448),(1504,9335151511563211866284),(1505,1139513522210095274),(1506,96768768680071),(1508,1058470170803527855),(1509,1058448728514551943),(1511,96768768532615),(1512,8892141388779454971934),(1513,990912328102027403),(1514,1058466873409249419),(1515,128657693171867),(1516,1657386792527913008),(1517,1657386792527913007),(1518,8892141388778314014750),(1520,12064621012759039246370),(1521,100065222270992),(1522,1139544862318485692),(1524,11806735941475158581280),(1525,990912328639144093),(1526,13355929156955920621615),(1527,1135026963468754974),(1529,1080952431926452336),(1530,100615112966278),(1531,96768768655403),(1532,12282216478),(1533,129204428857483),(1534,15637799081),(1535,1053962173465305226),(1536,58639839069350577686372486),(1537,10604380193),(1539,1080977172481056822),(1541,6789217058629136621704),(1542,1080977170870698031),(1543,76473598022154291630325941),(1544,87421711728785),(1545,8707921672962785788108),(1547,1062978719373934731),(1548,13208386729564038815782),(1549,8670996655768946098330),(1550,1135026962529230864),(1551,1135020365459718225),(1552,927827294809628700),(1553,130305752514731),(1555,11812593703),(1557,824246703410618515),(1558,70730646931632093517660294),(1559,1135033558256984169),(1562,50032946708506),(1565,114363102445643),(1568,129207314800841),(1569,1089997561312190569),(1570,1053968764226060393),(1572,1058472370632253579),(1574,13355924648408021327914),(1575,8043492070650799120522),(1577,247606446115881703097323814922),(1578,1139543211641249949),(1579,9298248983227028275317),(1580,1062978719843836079),(1582,8412557571359201657000),(1583,1026919682631073959),(1584,1135040163111411824),(1585,69518621698681124309262435),(1587,1693417239149862968),(1590,68916852234211894783967389),(1591,792721505079361617),(1592,7343088965789655503642497999257626),(1595,87421711687819),(1596,9335142488417951441051),(1597,626470808782806145974608036021),(1600,532372856584136846505564782728),(1601,120410617364555),(1602,114363102224523),(1603,16175112400),(1604,11437499272096421175318),(1605,1139513522210095258),(1608,8486430115490425069607),(1609,7600716163088030679087),(1611,8486484121854260568154),(1612,990912328974688403),(1613,96768767647783),(1614,1089984369185931311),(1615,8633913996085943459883),(1616,8043483057952845250653),(1618,9298140900131283918875),(1619,1035926881885814886),(1620,1085495067438088337),(1621,129205167055017),(1623,1441214007192444960),(1624,846779545893945483),(1625,9298240006267967332527),(1626,777516413555760094553181634604),(1627,7932973744041330139274),(1628,203417369329699),(1633,2028404385679464324183166868971538),(1634,1657386792527921199),(1635,1824026575273435202),(1638,10847144907794660253719),(1639,76472675437228434505547921),(1641,711649014735487009),(1644,1914089222441812010),(1646,37782621630642956943032354),(1648,66196547657538609962229900),(1649,68723436568618),(1650,1067482318263410859),(1652,4026990623),(1653,94016633266226),(1655,1441248099434954784),(1657,7674566196924947456136),(1658,413),(1659,321),(1660,4026990624),(1661,68723436617760),(1662,8634058125025498710151),(1663,70730646931628243549544618),(1664,32989308665882),(1665,716156463458951195),(1666,1630433368712503394),(1668,896344759624742151614636867626),(1670,113261912113209),(1671,819754099772031033),(1672,8928940288138948984946),(1674,1080962878159519856),(1675,8854941600323782148136),(1676,1135035763588415581),(1679,108203104088588605979025455),(1680,1035914782559559727),(1681,113647882516860699668856888),(1682,8855491099955487432747),(1683,10604445729),(1684,12987435652987310800928),(1687,1089984369185931345),(1688,9298212957725321977899),(1691,563013732679901276),(1692,14020088509202183315485),(1693,9298212923639857995875),(1694,11584825526706189361181),(1695,11585118260681968443421),(1696,837748700830187551),(1697,1053944579131260967),(1698,1612398075589746786),(1700,1360149213027319846),(1701,581900130816564151434351984796),(1704,16107626608),(1705,1523895),(1706,10604478497),(1707,113260301500449),(1708,1058470171944280203),(1710,1139531116342124698),(1711,126454441230369),(1712,1396179110094872614),(1713,118208171548817),(1715,8855279415932480438384),(1719,76473450479738995181469900),(1720,856730678146176996341057290266),(1721,128652524994593),(1722,119857371365409),(1723,128653464518689),(1724,13208377720165357969483),(1725,70728027219216661935603818),(1726,7932820613957418115208),(1727,1139543212648112304),(1728,1080977170870444062),(1729,1441251946517626912),(1730,8486322008206566809616),(1731,73450656103665879947215002),(1732,7932937708647240646672),(1734,132502896582791),(1735,968376734893449369),(1736,968376734893449351),(1737,7158178969948368552070),(1738,8855473083357954695207),(1739,131951865233441),(1740,100066161770529),(1741,76473450479741192996667580),(1742,11812519982),(1743,27808651491857247890653213),(1744,113262785183791),(1747,1855545174051389472),(1748,1585317101915709472),(1750,842260552030011537),(1751,68727262249020),(1752,481917599077490714),(1753,968387183005720710),(1757,8929070911222122463402),(1758,8855274888140710928435),(1759,11409866798),(1760,107212048482320),(1762,85214298890262),(1763,76473450479740094089068732),(1765,62129386946608),(1766,8707921672962785788105),(1767,62126165450784),(1768,199018785882147),(1769,1085497266461343889),(1771,1558357077675171866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb422084c31bad 0x1f3416780ff0242 0x1b6c451819d0106 0x1b7a0cec29f0e7e) (w 0x65c49889a31476 0x1e240ce89c1053f 0x6760fe80830f9a 0x66c13882a51381)) (q (w 0x7f404187cd0f12 0x20e0ce881f193a 0x1e220cec4171235 0xc12f41fd9a22) (w 0x4cc04188b510e6 0x2b8c6e241fd83fa 0x2c304808284bf 0xd22138c1fd0006))) (q (q (w 0x9c418682a5967a 0x9fc13e8cf50d3e 0x20c1188ae304f2 0x30c0fe87cd04be) (w 0xac5a682a484bf 0x3fc13c827d04fe 0x21cc67a8a6f0d3e 0x2832015c0c30106)) (q (w 0xafc1f0856b08de 0x111c46288b30882 0x9c657188a311e6 0x22146d4846f0fe9) (w 0x22cc45184c104e2 0x2b8c67a86e1118a 0x1b24035845484e3 0x15ac35b865d0c56)))) (q (q (q (w 0xd5454785550d9a 0x2bec60084bd07c2 0x9c439386390862 0x22d445988710ffe) (w 0x854462808310e6 0x2b405480990056 0x33d4395825f0dbe 0x29bc023873d0e2a)) (q (w 0x2b8c0fe87cd0186 0x2a3c2cb855480d7 0x122c25e83e11192 0x41445186390976) (w 0xdf455287ad04fe 0x1ac4668c0106aa 0x2b439e8a6f0e2a 0x21cc45a86df0152))) (q (q (w 0x85446280c30106 0x7f43e6825f0056 0xa74464406b95c6 0x28fc4428d2f09ce) (w 0x2b8c0418a8f088e 0x2722138ccf50dc2 0x12dc1f085550ac6 0x1c5407f8271097a)) (q (w 0x33d439e8a6f0d3e 0xac10a88c50186 0x2b8c0fe87cd04be 0x20c0358bcf04fe) (w 0x228c08783ea854b 0xafe45988710ffe 0x1554167c5fd1549 0xa9425b88cd07c2))))) (q (q (q (q (w 0x3fc02384bd057e 0x1cf453782710e2a 0x1ac00b8bcf04fe 0x85446280c30106) (w 0x7f43e6825f0056 0x2a4409402b95c6 0xac5e586df169a 0xae041887304be)) (q (w 0x9fc18d89b31071 0xd740418ac519f2 0x2572035c851119a 0x112c16840a98ac6) (w 0x97e2458a6683fb 0x371a138c35d0ee1 0x13842d542a59afe 0xc840b242bf87b6))) (q (q (w 0xc5e0c988f0861b 0xc8e222805b1641 0x2ffa196c9c3117d 0xd261e98a3700b6) (w 0x183435b85cd04b5 0x28d42b185690ace 0x21c43ff8c430b36 0x1c4439d87231166)) (q (w 0x2b8c54784bd19ea 0x146450a425b917e 0x96e462825b0797 0x2334487844d1885) (w 0x214212dc8c504b6 0x91c52b81b906c2 0x1ffc10085950c02 0x167a1b0c0831166)))) (q (q (q (w 0x33d43888ae3059e 0x17bc1b042cf919a 0x96c67a872b059e 0x2b8c5478871198e) (w 0x2142167c8cd1166 0x33e416d8cb514ae 0x26bc4b88ae304ce 0x18b216dc0830a96)) (q (w 0x92c2fc82db15c2 0xb3c2cd85a10bfa 0x1ffc663871d0ce2 0x1cec39188b310e2) (w 0x2b8c5478cf50e22 0x2852167c8cd04b6 0x1c4445988710aee 0x2a3c2fb854b19ea))) (q (q (w 0x96e12d82cf15c6 0x20c5248adf10a1 0x28d4167c31b15c6 0x27ea16dccf50d3e) (w 0x140c107848d1902 0x15241088bfb05ea 0x35fc53387890bce 0xb6c4668bb30af6)) (q (w 0x12f40418873112a 0x96c4648ae3151e 0x14cc18d8a5e841f 0x27644a2421195c6) (w 0x154c2aa851d0822 0x18442e685f5102e 0x2cd41c98355048e 0x20c43887ff0636)))))) (q (q (q (q (q (w 0x1cec4b3872315c6 0x1cf438a8cf50d3e 0x8442d48563097a 0x33d434f873b0e46) (w 0x83c4628a8f097a 0x28d4571825b1192 0x138a107c8951426 0xb041824211944e)) (q (w 0xc6c54a81d515be 0x22cc3ff89090422 0x1a7c39d896715c6 0x22fc2f5883919ea) (w 0xa7c34087cd0796 0x22543c48cc70e3a 0x83c46682d10f5a 0x2b8c54788b310e2))) (q (q (w 0x83c13f82c2841f 0x2b8c161420f95c6 0xa7e2f480ca84b7 0x73c1dd85310659) (w 0x112c442827b0886 0x2212160c4470106 0x9e422182150472 0x149c39488bf0a46)) (q (w 0x158c39e87150106 0x23242d685330b56 0x111c39d86f30582 0x10cc21f4239841e) (w 0xb0e1f084470776 0x2314041823904f5 0x1bcc16088c90436 0x9fc10784470e76)))) (q (q (q (w 0xb8c47d423984b6 0x1c8c1c985f5048e 0xb0667a869f0e76 0x9fc0418c270471) (w 0x112c3a6423984b6 0x114447d42db888e 0x1a7c484854d0512 0x7bc065432d99ea)) (q (w 0x113445f41ef83da 0x91c58582010a46 0x7bc41c831b0726 0x1bcc133827b039e) (w 0x20c2c9827f0e76 0xcb467a869f1212 0x83c12d8239119a 0x1ffc43888b315c6))) (q (q (w 0x15540248b8c86c3 0xc2406380c50bf6 0x8040fd87cd0bea 0x91c0158b0b1b5a) (w 0x2b7c1c987ad10a2 0xb3c18d88c5141e 0x99c45988710ffe 0x1cec4b387230106)) (q (w 0x2b8c484873d0e2a 0xae3b38cf50d3e 0x20e4167c1ef04f5 0xcb41b082c30056) (w 0x22cc43887ff0b26 0x9fc1078ae30106 0xae11c88cd04b6 0x22fc4628cb300d5))))) (q (q (q (q (w 0x14bc10a85230aaa 0x9ec13c83e1039e 0xb6c44283bb0882 0x232422585970b32) (w 0x96c13f82390056 0x1cec3798ae30106 0x83c223873d0e2a 0x16b4055827a8057)) (q (w 0x20e152821a80d7 0x29bc67c8333124d 0xec42c287368157 0x92c2ca82c4841f) (w 0x1cf447e8c1916d2 0x86e27c814b0826 0xaa0a6c5cf0299 0x96e2e782398bc6))) (q (q (w 0xce213ccabb19f1 0x1a3431b8b6b1936 0x4740d842a5856e 0x12fc4ce42c3823e) (w 0xb6e0c18a98858b 0xb6c63b8b5f0edd 0x349c0c180d505fa 0xce2199c77b01ab)) (q (w 0xd8615b8b6b04d2 0x290a0bcc42f02f1 0xe8c5e443cb843a 0xa402043a7874e) (w 0xa624c80f907b2 0x17b2020ca530615 0xacc19d43d38b5e 0x30c24c43db86be)))) (q (q (q (w 0xfd6346804487d7 0x213c49481851549 0x104618e8abe880b 0x196200ac1950029) (w 0x311446144178496 0x10ce2f280348847 0x29da21cc5cf15d9 0x212a21fc4c50ae2)) (q (w 0x132226c84f150e 0x1360ff82b7062a 0x10b415b826f061d 0x11be23b802a88b3) (w 0xaa23bc5e50055 0x176401542c98592 0x12362d785de8917 0xaa262c93f0055))) (q (q (w 0x16bc16a44d58b92 0x11fe2d7847e85ab 0x120227bc5d70055 0x16bc16944818b5e) (w 0x144e2d7896a85a7 0x2b4217ac5af05e9 0x16bc2c145238b5e 0x14be2d78b028a4f)) (q (w 0x2e6a29dc5af1691 0x16bc5dc453f8b5e 0x14ae2d7852a8a8b 0x315a2a3c5af18c1) (w 0x16bc5cf456f8b5e 0x15ce2d7862e8ae3 0x31ea2c1c5af18f1 0x16bc5c5458d8b5e))))))) (q (q (q (q (q (q (w 0x94e2d782528b4f 0x296226bc5af09ad 0x361c01545b18b5e 0x171e4d6802a8b8b) (w 0x36ea23ec5af08f9 0x16bc2c045c98b5e 0x175e2d78b468b03 0x162211ec5af0479)) (q (w 0x16bc36745898b5e 0xf3e2d783ce8bb3 0x23722efc5af0c9d 0x16bc19e45e38b5e) (w 0x17963f2802a867b 0xaa0f0c1e10055 0x16bc0fb45ed91da 0xae219802a83ef))) (q (q (w 0x2352219c929109d 0x153c13d45af8006 0xfc072817f0306 0x131c3fc45f98bd6) (w 0x21fc42a879d1832 0x154a263c1ab18e2 0xa44146899304c2 0x22743ad837109f2)) (q (w 0x91c0d584c70f42 0x154c1f28260898f 0x13e4148828d0aae 0x227443c875b06e2) (w 0x17d21f2c2470f42 0x16d443f83e70ff2 0x281463884a5073a 0x33d439084c707ca)))) (q (q (q (w 0x1c5447e873f0db6 0xf9612381ab0e7a 0x126407c848708fd 0x317a243c3131576) (w 0x126423f83b70d36 0x33e41f28a690652 0x854114834502ca 0x79c2f380ff19de)) (q (w 0xac41568cf50d3e 0x9c2d78487060a 0x36440bf8183005e 0x1cec4b3800501ca) (w 0x17e40e787d3026e 0xca611c85eb007e 0x1ea444084c307c5 0x6ac19488ab113e))) (q (q (w 0x142d78487060a 0x39407f8d91002e 0x17e4013802f039e 0x1cec4b3873f0db6) (w 0x4dc11c85eb007e 0x22c2f043298fa6 0x2c9462c84431216 0xbc0f3832914ae)) (q (w 0x4dc00185030bf2 0x22e072817f0fa6 0x181a0e0c1c113e9 0x52a194c5eb0116) (w 0x8542f3823918c6 0x271c1f48329076f 0x2d64592870f1352 0x4bc09981b5026e))))) (q (q (q (q (w 0xedc2ec43298116 0x271c17d832907d2 0x17621dbc08b16b2 0x22c1db89751696) (w 0xede11c82fb0652 0x8cc1d385d90bd9 0xca404583b70e1e 0xc6c4b443b785f6)) (q (w 0xca450383b687cb 0x281c2f58990876f 0x22e194808b076e 0xca4045894301a5) (w 0x34e1fa83088117 0x249a194cabb02c9 0x161460743b7856e 0xfd60e586130c22))) (q (q (w 0x121e39e84f919b1 0x154a263c87f1102 0x1cf438a80bb192e 0x213447f884a8177) (w 0x296c1718b668b0b 0x16be02286370566 0x36c22dac5351831 0x14fc11c45e1856e)) (q (w 0x1b6c1f1453f8932 0x29240b643e38e7e 0x17e61aa8aa48bdb 0x17ee0c18b291b31) (w 0x17ec2fec1930f29 0x2cac0ca874e8bf7 0xbb617683268c0f 0x1edc49882e102f9)))) (q (q (q (w 0x60c2fd874f0316 0xfc3db418b8bfa 0x2664300403f900e 0x8e401a45fb8d42) (w 0x33e2304c2fb0bfb 0x18be3cb880f0326 0x5b418d83610721 0xd8631b868d0d52)) (q (w 0x14ac1aa82590549 0xd8418d8609008a 0x18242958355008a 0x1e6c0c984f484b3) (w 0x18ba152c4bd132e 0xdec1aa82fb04b2 0x966304852b0702 0x17d21b0c1930f2d))) (q (q (w 0xc121bdc31b11ce 0x334a1c0c307199a 0x6421c8c009001e 0x2c4c569803b1afa) (w 0x349c0c18c030026 0x61c374452b9aaa 0xf1c0ec8d5e830f 0xb434680ed0612)) (q (w 0x30c2d183df008a 0x302c3038a1d15de 0x2f740b684fd05de 0x274c01d8095053a) (w 0x14ac0c18c031a4e 0x137c0c687bb0772 0x2565898d5509ba 0x3b6093812b1321)))))) (q (q (q (q (q (w 0xb521e3cbfd0399 0xd340b082e9014e 0x137617382d287bf 0x45426fc17d0f89) (w 0xf8410a86f509fb 0x14440e586f10aba 0x145c3078355038a 0x21244c784bd0a2a)) (q (w 0x21431e45119136 0x2a3400c809f07de 0x2a9454788e30946 0x10c40be8b13173a) (w 0x7141aa885f0fda 0x26bc4da8045122e 0x55c44d8511115a 0x136c25e884902a6))) (q (q (w 0x183c0e481cb0706 0x99c4c785150a2e 0xfa454684de810b 0x26bc4da808510fa) (w 0x55c44d8511115a 0x136c25e884902a6 0x183c0e481cb0706 0x2164c785150a2e)) (q (w 0x2140b684fd0a51 0x136c44d8511115a 0x21241c1815302ae 0x183c1aa81c90396) (w 0x2164c785150a2e 0x64c1aa8d0f19f1 0x145c307837d0f4a 0x72c0e280850a2a)))) (q (q (q (w 0x17ac4cd40858392 0x7240e581c5010a 0x54e2b28486810b 0x1ccc53b82df0821) (w 0x1c8c4cc84ef18ce 0x1fb42b7873b135e 0x71404289a110be 0x321c45881cb0392)) (q (w 0x8e44cd4157888e 0x714653815705bf 0x266a0abc1cb0392 0x7240e281cb0bce) (w 0x72c0e282de8707 0x14e42fa42df8392 0x20c468784118422 0x1c8c44686b70bd6))) (q (q (w 0x15bc547873b0996 0x141c1c18ca705be 0x2144d0885f0fda 0x2160e481cb038a) (w 0x17ac2f381571061 0x72c4cd4085810a 0x21604281c50392 0xc9c05b80cd01ed)) (q (w 0x31dc5bc80cb0e3e 0x6543d287810ebe 0x7140e58b130326 0xe0c04281830392) (w 0x55e25e8616810b 0x2a3a0e2c11b0195 0x16c424041c9952e 0x373c42741cb88ee))))) (q (q (q (q (w 0xc601880ae85bf 0xcd424a80ad01d2 0xe0e240847681d3 0x15602a805902bd) (w 0x24d405684950705 0x72c05740e981d2 0x257c0748493015a 0x2b40748493005a)) (q (w 0x307427a40ad806a 0x2b624a80ac81d3 0x1560c180551aa9 0x373a077c0ef19e5) (w 0xa7a0afc7cb143a 0x125401a80ad01c6 0x1e542618962815b 0x38e41b874f105a))) (q (q (w 0xee20e5ca2f0be9 0x2144c24383810a 0x120604289828773 0x32008c0850021) (w 0x214003400d810a 0x124e0428aea800f 0x2b4a251c08509b1 0x21457d44d9810a)) (q (w 0x13be04287de89bf 0x2cfa27ec0851471 0x2143104507810a 0x14560428c5c8a23) (w 0xeb228bc0851681 0x2143a543ad810a 0x119604284648a57 0x274a2b7c0850b89)))) (q (q (q (w 0x2140e645a3810a 0x16c60428b6c839b 0x2a2a2e2c08518d9 0x2144894621810a) (w 0x120e04284828c5f 0x2e4225cc0850971 0x21413b4643810a 0x193e0428b7e84ef)) (q (w 0x306a14bc085052d 0x21420f4661810a 0x1a460428800883f 0x7aa34ac08512fd) (w 0x21415541eb810a 0x97e042825e8557 0xb32041c0850105 0x21415242cd810a))) (q (q (w 0x21604283c6854b 0x5d430d835f0d59 0x178415b8109020e 0x163a083c1d103ae) (w 0xc040b241098382 0xf1e2f388588383 0x92413f83550105 0xdea34dc31b072e)) (q (w 0x14cc1aa84d9036e 0x15ec2d480831afe 0xe741cf8a5c836f 0xe762418b0486f7) (w 0x21621b3c36706f5 0x120e1b3837b8472 0xa743a9819502c9 0x31640d185ad04fe)))))))) (q (q (q (q (q (q (q (w 0x144c241883d0466 0x20f20d1c3c706f6 0xdec289836703d2 0x14920d1c1a3078e) (w 0x7a640581d9056a 0x21941cf83990346 0x14920d1c31b078e 0x52c37982151676)) (q (w 0xe7c1cd83990e76 0xf1c43281a310d2 0xe641e3886503d2 0x20642ad41a3873e) (w 0x13f20f4c4011582 0xd9e23784011882 0xe6439d86f3150d 0x21940d1886d073e))) (q (q (w 0x17ac41241a3878e 0x34f20d1c8590346 0x4e40d7437b86b6 0x7b46ac83a7064a) (w 0xc962d185aa835f 0xe6628f89ed0b7d 0xee21cdc44909e9 0xe7e20084450922)) (q (w 0x13f21dccd211921 0x7321e3c38308e2 0x8cc6558915153e 0x120e256861288df) (w 0x27da248c4731621 0x4c1c846ad88be 0x24621280908d87 0x7260d1838d0391)))) (q (q (q (w 0xa2c14783730986 0xa1c1418260871b 0x1a7c32f44258496 0x34346e7465f99ea) (w 0x112c0a446c99106 0x1b2454d82871066 0x1f403b861a8d9b 0x27416e89dd0346)) (q (w 0x20541848305166a 0x22bc3fd88371b2a 0x1cec4b386c90d9a 0x249425246cd8cbe) (w 0x304421989a71142 0x6430d804b008e 0x2744d789b502d6 0x365440a83090186))) (q (q (w 0x259c40e82dd13ba 0x2cd4457865f0e76 0x68c3fd883704ce 0x11c0aa815e808f) (w 0xc2404e82dd14ca 0x197c59a8967103a 0x22bc1338d950e76 0x68c40a88370ff6)) (q (w 0x252416e8624808f 0x9b40398309060a 0x2cd44b382810506 0x1fec457873b0cbe) (w 0x1b3e0d18815106e 0x2b2236bc4690051 0x8dc4fd46df91f2 0xb160d182c4846f))))) (q (q (q (q (w 0x16b220fc6df083d 0x19440b946df8536 0x14545e14651860e 0x18a42ba46eb800e) (w 0x64209804b049e 0x12940a38605013e 0x19244cc817309da 0x1a7c350864d0daa)) (q (w 0x33e20a3c1a30992 0x9ac3b8424f8866 0x1326219884f080a 0x93c20282b31985) (w 0x1fec5378d010ee2 0x10cc42787cb115e 0x26423b81a3030a 0x49c09c813101fe))) (q (q (w 0x75418e8b6a880b 0x31c024861b0c4a 0xd8c1af818514de 0x1cec680842d12ce) (w 0x22bc3fd8099056e 0x213c09887cb01fe 0x22f409387ab0272 0x28440d18405106e)) (q (w 0x93c17f8d00863b 0x20dc219884f14de 0x1f2c09c80ff0bd2 0x4c40938185063a) (w 0x93e6ae88ca830b 0x1e1a18ec6fd0a79 0x179c24c83d107b2 0x17ac16982e5000a)))) (q (q (q (w 0x4c5a680a71126 0x284405980050016 0x137430785a6814f 0xf842a885eb0ac6) (w 0x13e438a8a2b0976 0x179c45e873d135e 0x1a244618a11055a 0x224c0598185014e)) (q (w 0xd7e3898d14814f 0x1e1c44983c31299 0x4c1f287ab0946 0x232c31c84bd1422) (w 0x20dc1af83410c1e 0xb2c3448589058e 0x6041028a110c8e 0x140058b4d030a))) (q (q (w 0x245400980b3014e 0x8121afc185014e 0x11a1b1c18302f6 0x5b41b188930bce) (w 0x2c0098b4d06be 0x61405382cb000a 0x17a400280ca808f 0xd8e2f3889286bf)) (q (w 0x93a1e1c4791125 0x1fec3e58b890796 0x93e0d1884f115e 0xf0c6ae8ce31195) (w 0x41c02043cb830a 0x178412783cb0f56 0x259c1af8837056e 0x1fec0b68d250e76)))))) (q (q (q (q (q (w 0x1a244618a11115e 0x68c42781850786 0x291c0e7830e8083 0x1a2400581810186) (w 0xadc02081850786 0xc2a083ca11109e 0x2c34989671a86 0x1040c283c30d12)) (q (w 0x30c508884f056e 0x1cec4b38666849f 0xc6418a86251526 0x213c3e588af0ff6) (w 0x86415b83b70346 0xce442786891186 0xadc061824f0676 0x232c1ae81071422))) (q (q (w 0x213c0c283c31aba 0x29c17582d2849f 0x2dc3c340a79422 0xbec053824f016a) (w 0x29fa053c1850786 0xadc17d836300ca 0x41c0538b89109e 0x1060208a11000a)) (q (w 0x106020835f106d 0x33e40c1892d0409 0x35441a68355102a 0x1232032c041030a) (w 0x19402382c70912 0xf0c02086391422 0x11e27c88c28083 0x232a032c9ef02d9)))) (q (q (q (w 0xadc32840a786ba 0x313205ac84f041a 0x24e2083c3e9159a 0x68c31141858346) (w 0xb4e0d18628849f 0x15da175c1a30c55 0x68c268430f8346 0xd7e0d186b48677)) (q (w 0x1ada1b1c1a31339 0x68c32e43c38346 0xf660d1861a8797 0x44a1f2c1a30c3d) (w 0x68c48141138346 0x12360d18b8c880b 0x1fe20edc1a303b5 0x68c55944d18346))) (q (q (w 0x13b60d18cc689bb 0x1c7229ec1a316a5 0x68c0aa45758346 0x15de0d1894882ab) (w 0x133230dc1a31525 0x68c55a44cd8346 0x188e0d18a628c3f 0x2aaa08bc1a3022d)) (q (w 0x68c2bc46298346 0x1460d180508af3 0x11d20b8c1a302e1 0x68c31e44758346) (w 0x18e60d18a968c57 0x9720a2c1a30289 0x68c55f425d8346 0x60d180008c7b))))) (q (q (q (q (w 0xb021a1c1a30685 0x68c10d42c18346 0xcb60d1832c8437 0x34a0d1c1a319b9) (w 0x34e41b816d1b2a 0x1f2a323c36f09a1 0x365c3c3818d1b1e 0x10a60b484288c93)) (q (w 0xd2326c8ef12dd 0x4ec26f46518116 0x1976201800f1aa6 0x137a333c1030ee1) (w 0x2f8a344c00f0806 0x1a4e55283930522 0x140c26f84b9169d 0x3c001870503ea))) (q (q (w 0x137a25cc65d0806 0x111400785310d32 0x100c00184b9146e 0x100c4748c488973) (w 0x1f3a02bc68900ae 0x162a281c78d05a2 0x20ea298c6890472 0x4ac07f89e90902)) (q (w 0x1a2409d80450c6e 0x12e40b680570cba 0xbac35e88fe8b17 0x178442587d903b2) (w 0x34fc24088c68d33 0x1a6442687a9056e 0x6401a858b018a 0x14c40228a6f0c6e)))) (q (q (q (w 0x4ac07f80430862 0x4ec02b84b902da 0x17f2240c65d0d12 0x1edc3e487b90bc2) (w 0x1ad615c830a8b17 0x213403c81d90d32 0x11434684591096 0x1204303853102de)) (q (w 0x10c21880570b16 0x3fc25c816d0cba 0x15e34481350276 0x100c02b87050069) (w 0xf641b140578cba 0x100e0c687ce82df 0x306222cca4702d9 0x2c746a042b5856a))) (q (q (w 0xdbc19086248903 0x1a7c4848aa502ca 0x2e2426444b999ea 0xfb61f686308993) (w 0x77e0ef83cb0cc9 0x65c08f89310dc9 0x264057878713f2 0x18942bb83d90f96)) (q (w 0x22bc427843306ae 0xbfc53743cb8ff6 0x11ec0b842ff9a02 0x10b434f868d0442) (w 0x22bc59a8cf5008a 0x33e2219c8c30ff6 0x2d4063843306b2 0x189205ac84f041a))))))) (q (q (q (q (q (q (w 0x6343dc443387b2 0x9c613889768a63 0x8fa2c5c0ff0859 0x179c4af423f960e) (w 0x86e10d84868c63 0x368464982130edd 0xe8c11f816d12c2 0x257a11fc1b50362)) (q (w 0x258442b465d8472 0xf9432046658362 0x29fc344c2bb0c83 0x25e408a8025085a) (w 0x1c54550886b0466 0x6c40d282150e7a 0x18c43688665047e 0x1ec03a865d12ea))) (q (q (w 0x27e43b746998cca 0x3fc08586e912be 0x25e45fa8991085a 0x1c54550886b0466) (w 0x1a643dd865d0e7a 0x18c43688665042a 0x18c60d8823f12ea 0x4844bd842d0cb9)) (q (w 0x8544c88a8101fe 0x18c41578bf50c62 0xabc1c881b0855f 0xd0c55242af8c62) (w 0x158c243434386e2 0x21bc05485548c63 0xa942738447086a 0xd0c43a8987097a)))) (q (q (q (w 0x1cfc39e86e30e2a 0x69437483ab042a 0xe441d3870f0d3a 0x1b2c11f806f0eaa) (w 0x2a60d88665055e 0x126c05489730b81 0x2a60d882af065e 0xabc05480ff0b81)) (q (w 0x136c13840a98362 0x17044c3813d01fe 0x25e410a81b1055e 0xd6c3b840a98152) (w 0x170407f81230dd2 0x2a453a8979042a 0x6c415783a3074a 0x261c26d813c8153))) (q (q (w 0x8d611a8c16827b 0x16ea11fcdbd106d 0x1bc5f142718a3a 0x253c12442a59a1a) (w 0x295c0b642af8d16 0x130456488528723 0x192c0a243ab897a 0x2b1c5478ce9154a)) (q (w 0xfbc17545c1820a 0x129400c846b0786 0x4145378a05186a 0xfd2082c73f0db6) (w 0xb121f7c37f09b2 0x127c469801d07b2 0xd8a087c075021e 0x2c2a1fac0750aee))))) (q (q (q (q (w 0x25141ab835903f6 0xbba235c249166a 0xeda24fc0db0066 0xf9435d465d8186) (w 0x1ebc02787aa87cb 0x1c1e48a0a809f 0x2403180610706 0xb6c5118c028d33)) (q (w 0x349a35bc2db1a4e 0x2fc34c46bb85b6 0xcc24f80fb01ea 0x1adc35d80db1806) (w 0xb6c6aa82db0306 0x1ade16d8c028d33 0xb6c35b80331a4d 0x2f14101816c8067))) (q (q (w 0x111c2f583270416 0x168c2f380fb093e 0x60c06d80f5017e 0x300c6aa8d270066) (w 0xce34c800905b6 0x53206dc5e71abd 0x4ac6bb816306aa 0x35540c1805f17aa)) (q (w 0x49c25941639806 0x2f4c669420388f2 0x80e6aa80330406 0x355402f8ceb00b9) (w 0x334c29882b71806 0x17ac303405d8066 0x334c095823900ba 0x128a02ecd550066)))) (q (q (q (w 0x4c06880b709d2 0x3554693820300ba 0x1be4201405d9806 0x80e6aa8479024e) (w 0x334c0958b750805 0x3554019805d0406 0x82c24a80fa80bb 0xe0c006803b011a)) (q (w 0x19d405e80bf199e 0x17c02a812b07fa 0x80c2018cd309b6 0x355469380330306) (w 0x15602e83a31806 0x168c13f88630409 0xec047808d088e 0xff46708d770706))) (q (q (w 0x349c0c1805f080e 0x2361d18c031aaa 0x23e251803b1af9 0x23c0b082e70709) (w 0x334c05b847910ce 0x349c0198183011a 0x17dc1d18c031aaa 0x355402e805514f2)) (q (w 0x60c0bc40558066 0x60c4c5405d80aa 0x174a02ec05500ba 0x1544d8805d026a) (w 0x110202ac0330306 0x35c199405d8c5e 0x16ac35f408d95e2 0x2b740b6408f84fe)))))) (q (q (q (q (q (w 0x3d401c82ec8257 0xe2c1db413581ee 0x59c23f4161844a 0x59e1da84270856) (w 0x5e66be80b10599 0x80e1ea80331b65 0x59e0b380b108fd 0x764166cb1d02d9)) (q (w 0x179c6af8945039e 0x8e415b80450d1a 0xb6e60185eb0c0e 0x11fc18d865d0931) (w 0x181c02a823907f6 0x14c410182db0bd6 0x9d40b642db811a 0x11cc0b3838284eb))) (q (q (w 0x35f424c803b0472 0x60c10182db01a2 0x300c6aa8d2700aa 0x4d20b3c08d0d86) (w 0x136430b848f015a 0x18a42b185cd0806 0x1c84278859b18ce 0x287429a8cf50e22)) (q (w 0x1b0c6018183019e 0x1f0c6aa8d27017e 0x357c102818d0f62 0x117431785e70066) (w 0x300c29886c308be 0x2b60b38447011a 0x4d639b8c2315b9 0x2cac172858b10cd)))) (q (q (q (w 0x8e407b85eb08e6 0x334c3e880bd0706 0x321465b8a410c42 0x9ec13e8299042a) (w 0x14c46aa80330306 0x73c056808d1806 0xeec09a82051386 0x1cec37984410886)) (q (w 0x2346af80ad1806 0x7645b58238826b 0x17ac07b86070626 0x5b40c180d1016e) (w 0x1fc42f5818a81ef 0x2a240498d7704fe 0x5b407b8cd300be 0x11433c868d026a))) (q (q (w 0x2b460180330306 0x2346af85311aaa 0x33cc6be8cd28127 0x60c6aa80930076) (w 0x2340568c030066 0x23469380ad087a 0x24e2e787da8077 0xffc6698cb716b9)) (q (w 0x158c2ad8c130aba 0x14d463383130126 0x144c06a80330306 0x33d439086c31aaa) (w 0x173c01d8d5f00aa 0x373439b4093811a 0x144c0568093040a 0x1cac20183f90ac6))))) (q (q (q (q (w 0x14c402a803b19ea 0xcc42724093811a 0x35dc27c8aa10b76 0x173c4d78a2b0fae) (w 0x355c6af84030126 0x14c402a8d750076 0x18b41e14093811a 0x28242dd85d101ef)) (q (w 0x15a42f58607056e 0x14d446c84f90ace 0x4d6286873b0de6 0x32dc1e881790931) (w 0x15741ff83b119a6 0xcc0c1855b1826 0x59e3618c031aaa 0x13e41f481350aa1))) (q (q (w 0x59c2b18a72826b 0x144c29a81351aee 0x1f5c67a87111aea 0x355c6af89af1456) (w 0xec06a85310126 0x2341028055011a 0xbd41d9873681ab 0x13e41f485510ac6)) (q (w 0x2542938d6f1aee 0x26bc3eb8d750a26 0x24c06a8d571abe 0xec056808d00aa) (w 0xa740b6403b8472 0x25c10580fa80ab 0x179c01d408d8072 0x2f41ba815c8077)))) (q (q (q (w 0x334c0948cb08127 0x60c0308379071e 0x3554693803b0066 0xd3c01d40619806) (w 0x2b61508150812f 0x35dc2af85631b5d 0x192411c85cf029a 0x346938039015a)) (q (w 0x60c6aa8c0300c2 0x37457940ad8076 0x2b6056840281ab 0x60c07e820b0b95) (w 0x3766018d270072 0xe0c1ea80ef0119 0xdf405680dd017e 0x184006809706aa))) (q (q (w 0x355409480931806 0x1b0c0c1803b1a4e 0x1cb42608d74811b 0xec324823902c6) (w 0x56c1c1808d007a 0x100c05680dd017e 0x300c04b835506fa 0x24c006800b0d86)) (q (w 0xec6938d550252 0x36a005c0610306 0x3543038b6903b2 0x9fc6018d270306) (w 0x854118805302da 0x24c00680390016 0x349c01d81830252 0x2e0308c031aaa))))))))) (q (q (q (q (q (q (q (q (w 0x24c008803901e9 0x334c09280d1016e 0xec01981830016 0x1846018d551a4e) (w 0x4416384908017 0x2dc27480390706 0x334c6be812501a2 0x184005805f00c6)) (q (w 0x349c6aa8c030d86 0x2e01d80330306 0xbf406b864d02f5 0xec00580330306) (w 0x346c78332801b 0x10ba005c03b0016 0x360cc817f18ee 0xce02c84af0819))) (q (q (w 0xee0bb80cd1af5 0xec08f811d0e1d 0x35cc0c987a916f2 0x224201dcd770f0a) (w 0x36a41fa403d8bce 0x14e67a86e1004a 0x231a02fc07b0809 0x12f42e685cf0c22)) (q (w 0x2dac28e84fa80c3 0x133425f83730dba 0x18b4360835f0dda 0xf445d40638372) (w 0x25142dd851d007b 0x8040d180630562 0x22ac3fb80610bea 0x26bc5158cf50e42)))) (q (q (q (w 0x91c1aa80450d1a 0x16642d688c280c3 0x111c13f85f50a66 0x16cc290803c80c7) (w 0x1bcc022868d128a 0x22ea01ec5ef0e76 0x114458581d90bce 0x72401e81fb0582)) (q (w 0x2a3c03185ef0ba2 0x224467c824700c2 0xbec45587f7040e 0xf667a87210d3e) (w 0x6e00d801d11fd 0x5b2030c22902d9 0x11bc0b6406399de 0x32241c4804c811b))) (q (q (w 0x122c1bf8be4809b 0x25e1ae82d68127 0x21614d80851765 0x1f3a056c6630701) (w 0xfd44114097812e 0x1cfc3718da9108e 0x142408388aa816f 0xadc23540bf8e0e)) (q (w 0x346037846a819b 0xf6206ac00b0321 0x20d41b183e90202 0x2fa06dc075105e) (w 0x36a406d80530aee 0x29bc03a82630dc6 0x5c205fc73f00f6 0x31c1ac81fb0442))))) (q (q (q (q (w 0xabc59a842d16d6 0x22044148d0d004a 0x21ec3f088410afa 0x36e022868d02d2) (w 0x21044148821110d 0x3be6868cf881bb 0x40207ac15514c9 0x15dc31240fb87e6)) (q (w 0xa44229893c81fb 0x142c286859c823b 0x4d610e81e2823f 0x54622484cb09e9) (w 0xe0c12f84850a0d 0x56e26b80831afe 0x5765628b351075 0xd641ab828f0159))) (q (q (w 0x1d403d817082c7 0x59e23a828b051e 0xbd20b8c0ff0cc1 0x112c54741778af6) (w 0x3320bcc841109e 0x33641d8803116e 0x2c5a0c5c3211615 0x29ca0c8c4cd06d2)) (q (w 0x9220c9c50b0a1a 0x92c26e416382c6 0x8060a883c283c7 0x40c1ad82ff01e1) (w 0x1fea101ccf50d3e 0x29ba102c1a71a92 0x53441d405f80be 0x293c420420b8492)))) (q (q (q (w 0x13cc2944229908a 0xf64383425f80fe 0x32c0838101002e 0x1d146d483e900ea) (w 0x1f64420884d1046 0x9ee67a86e1108a 0x2fa13ec0bb098d 0x354c41688290a5a)) (q (w 0x107c4d787d704f6 0x164c2fb82650a26 0x208c0f7848084f7 0x71c27942919082) (w 0x1a5413f829d154a 0x99428982530af6 0x49c5e280a8838f 0x121428b8d5d0536))) (q (q (w 0x136c0bb8a671592 0x8d411589fb038e 0x99428982530af6 0x71e1ad8666824f) (w 0xd546ae80ff0ee1 0x5dc5338613090a 0x49c0e3879509b6 0x94c4fd82150522)) (q (w 0x9ec13285130af6 0x8d66a98822824f 0x5a44408b8704bd 0x9940e2425f80fe) (w 0x49c11a825f02da 0x13e44f884868523 0x1fc440887f043a 0x1074234873b13e6)))))) (q (q (q (q (q (w 0xabe1aa8ae88543 0x12141f786110c86 0x31542f585230766 0x5b2160c4db083a) (w 0xa4426d82c10542 0x49c11a8169027a 0xa46132827b09ae 0x71c120806f0315)) (q (w 0x2a7408180f107b6 0x33d434f879504be 0x20bc41480450c6e 0xcdc02840f18faa) (w 0x158c67484870642 0x1734308860d06aa 0x16fc2dc82bb0566 0x3c426d841d08d2))) (q (q (w 0x20bc3ea88350f26 0x27cc11a82911066 0x9ec26b81270e76 0x1a6a028c59304ca) (w 0x40e02880f199ee 0x6a43d087a300a5 0x1a2c216820309e6 0x1cfc36d84290452)) (q (w 0x196a029c0450c6e 0x2a8450489270482 0x1d1405b8b350492 0x2104426880f1096) (w 0xbec42288470fb2 0x1cec3798cf50d3e 0x50c13289af0fae 0x45405f405380a6)))) (q (q (q (w 0x1fa444c80d0816f 0x33d434f82fb016e 0x2de15b873b12ce 0x2da05fc0db10f1) (w 0xbec02980bf00fe 0xe6a05bc9af0fae 0x6e4316835f099a 0xb742dd40db86d2)) (q (w 0x36c093c3730ba2 0x2cd41248a09048e 0x1f64420884b0e8a 0x1b8434f85f7108e) (w 0x1cec4f986f319ea 0xfb406284328317 0xd5c1ac81d503ba 0x9244a284f90156))) (q (q (w 0x1ea43c787a30b86 0x33d434f82fb0f4e 0x80c15b873b12ce 0x18441aa8248838f) (w 0x107423485bd0b9a 0x1cec4f98cf50d3e 0x136c0e3879c8453 0x62c15b82030452)) (q (w 0x26bc3eb80b709ae 0x17dc13280510206 0x2ec425240518b26 0x1282081c8450852) (w 0xeac57780bd0dae 0xa743ba81cd196e 0x1b5408181b70536 0x208c057869b0d3e))))) (q (q (q (q (w 0x8ac4fd88451aa6 0x24141f08253027e 0x144c4aa84010af6 0x367a05ec05104ca) (w 0x2ada081c4c306b6 0x144c1158ac9010a 0x2144e284d8810b 0x1e54057857b120a)) (q (w 0x854129882d0206 0x255420083e113f6 0x1a6a042cd530a26 0x10a419f88f70d3e) (w 0xecc21d8736827f 0x12f423481770932 0x5cc54684a70186 0x2bc34b86350db6))) (q (q (w 0x27ec10a8115067e 0x144c4aa857b07c2 0x186c57b4177856e 0xce416c81d503ba) (w 0x23dc0e68945067e 0x6dc34f829b131a 0x1fa444c889d0d36 0x21415b813f02ee)) (q (w 0x241410a8401017a 0x94c4fd822b12aa 0x14413285130af6 0x1104107840c810b) (w 0x5b4036875108be 0x2f606580030236 0x211c5d881050f2d 0x49a082c8450fb2)))) (q (q (q (w 0x92412381050286 0x2f44118b351412 0x1f6442380510bee 0x1aa43a2884b109a) (w 0x1cec4f986f3008a 0x1cda05ec265010a 0x117c38d844108ce 0x46c0b6806d0ea2)) (q (w 0xf1a082c84d0196 0x15441f081278fc6 0xd5442182bf0ac6 0x208c59a824904fe) (w 0x1f5c05e84d7020a 0x1d1402289af0d52 0x144132883f109a 0x4042bc40bd810a))) (q (q (w 0x9400c814b0aa2 0x11141e680ae820b 0x1c6c1d6840d027f 0x14413280cb0006) (w 0x12745354177810a 0x111c1dd8a8f0a3e 0x4141f08441088a 0x30d437989f30fae)) (q (w 0x20d43c9873b135e 0x5dc419882d0a5a 0x1442c985f704ca 0x5b2082c0bd010a) (w 0x464216817797ee 0x11431b82b7022a 0x13e42f783988317 0xf40c5889d0b0e))))))) (q (q (q (q (q (q (w 0x30c4a280af039e 0x259c37989f304fe 0xadc39d8b350156 0x41404282650636) (w 0x1ab40574105817a 0x46c0b6806d0ec6 0x110a0e3c8350196 0x3fc35285110a56)) (q (w 0x8a6344837a8407 0x1a9455b8d8d01d9 0x1e5426d82f503e6 0x158c0b685010452) (w 0x52c2a8821d0442 0x29bc00c85eb0f26 0x374402286370406 0x71c0b4813d015e))) (q (q (w 0xf8409380ae81db 0x5a409e84d701da 0x15541108b6e81db 0x158c09383e10aa2) (w 0xafc01e80c5015e 0xd64055801f03f6 0x251413f835506ae 0xadc59a82490636)) (q (w 0x1a7c4b387d701da 0x99467a873b135e 0x4140b4813d09ae 0x1460288085017a) (w 0x92469185d10719 0x216411880f166a 0x1a7c39080af0bd6 0x1f64427884519ea)))) (q (q (q (w 0x1442fb8265108e 0x139c225830e817b 0x20a4417883701db 0x17dc05785eb1066) (w 0x33d438886e100a2 0x64c312410584ca 0x5a42be820d0c36 0x49c5fb842c824f)) (q (w 0x73c0d3801f03f6 0x9fc055835706b2 0x2cd418d8249128a 0xbec15b86cd02da) (w 0x1c4434f8051020a 0x99439d896719ea 0x29fc2db82a6820b 0x1b6c0258049094e))) (q (q (w 0x49e39d86f30e7e 0x40431d86b307e5 0x1752040c62b0102 0x373c5ed835706b2) (w 0x6409380810cbe 0x14d40128c35023a 0x1f54416852d106e 0x33d43888833105e)) (q (w 0x2264312408184ca 0x5da08ac1150c36 0x7ec08a842d04da 0xd640e781a7003e) (w 0x251413f80ab06ae 0xadc59a831b0492 0x33d434f8d530102 0x414218873b12ce))))) (q (q (q (q (w 0x2f42a580510bee 0x2f6388830e8103 0x112c4238cf502f2 0x152c2fb884f1082) (w 0x49e132884b00a2 0x1c440bbc4a90b35 0x10042ad856319ea 0x213c4258535024e)) (q (w 0x99402880810a26 0x20dc11f80d0824f 0x22bc05785eb0d9a 0x33d434f88830ff6) (w 0x346132873b12ce 0x229c3f981671065 0x64c076416790fe 0x72431c830e81db))) (q (q (w 0x20a459a824906ae 0x14d446c80ed10f6 0x17dc0688d5302ce 0x1b8434f80510a96) (w 0x1cec3798cf50e22 0x1b92068c265024e 0x100402b8041027e 0x20cc0b8842c8083)) (q (w 0x4fc29a8176827f 0x158c10a80411aa6 0x344200855b0ac2 0x144c0938cf50e22) (w 0x1440408169027a 0x14c411404184ca 0x20da029c0410bee 0x10402885f7016e)))) (q (q (q (w 0x77c2bb805e8103 0x264c1de83630786 0x69c14783ed0a3e 0x16d449d853509f2) (w 0x64c22584e702ce 0x2fc02981050102 0x1c443708d530d9a 0x1f5c39d86f319ea)) (q (w 0x9940288041135e 0x213c042884480a7 0x1c8434f88470fb2 0x2d441b405f99ea) (w 0x4043154081902a 0x2c84222804307c2 0x1a22021c43104ce 0x10c0b6811900e6))) (q (q (w 0x94543801b0776 0x20cc3ea882d0f26 0x18dc39d86f3106a 0x17c040811d008a) (w 0x33d40298d530bee 0x21602882650082 0x45421682210c55 0x69c06380c5007a)) (q (w 0xc1c145828f06ae 0xc6c54d8249128a 0x47404282b7166a 0x10c46a9805f0102) (w 0x33d434f85f700a6 0x144020873b12ce 0x36c19d405384ca 0x2cd41248a090516)))))) (q (q (q (q (q (w 0x21040bc88231326 0x2134427884b0e8a 0x1b8434f88470fb2 0x20639d86f319ea) (w 0xfb406383590795 0x13e40558cf91412 0x22f44618815106e 0x1f5c39d86f31106)) (q (w 0x77a042c265135e 0x2a1c4c9828f0046 0x16d422584e71b96 0x20d4414882f0f26) (w 0x14d43eb8cf50dc2 0xe6205ac73b0de6 0x2bc061803d09f2 0xadc18d8307016f))) (q (q (w 0x2140b38535016a 0x17dc6a986cd0102 0x1cec4f986f312ce 0x14402089af0fae) (w 0x206029849b04ca 0x1cc13783f10295 0x16d459b831f0642 0x212c3a282df17b6)) (q (w 0x1c443ec884d109e 0x99439d86f319ea 0x10941868260810b 0x11a407f85af163e) (w 0xf8420984b1096e 0x13e426d814b0aa6 0x22f446184c91a4a 0x11431b85f70ff6)))) (q (q (q (w 0x4d205ac9af0fae 0x2fe45d88a70fe6 0xf6412282bb14fd 0x18b4312870d0c36) (w 0x14d45ed88d90a1a 0x369c1908073017e 0xa1c6e7835706b2 0x5b404280b5166e)) (q (w 0xbec06780170236 0x1bcc67a87110d3e 0x5a402286790e76 0x216218849b04ca) (w 0xa2c1718be1077d 0x2cd41248d230046 0x203c22685b51412 0x213c42587451046))) (q (q (w 0x1a7c42387d9109a 0x1cec3798cf50e42 0xc6c54d8162816b 0x1fcc41982b7166a) (w 0x33d434f88bd114e 0x2daa05fc73b12ce 0x205441b816d1a86 0x15c39d89670d9e)) (q (w 0x2a3c4c98b1481a3 0x8c2218431088e 0x1e4c2da8a870776 0x26bc3eb8835105e) (w 0x99439d86f3017e 0xc6c05b80aa8047 0x34429a8023056e 0x10c404280b5017e))))) (q (q (q (q (w 0x1cec4f986f30102 0x14c13280510082 0x5b414e82ce8047 0x208c40784108083) (w 0x2bc2e782010bd6 0x1f64429884b1082 0x33d439086e1108e 0x1802028c2650046)) (q (w 0x17ac44b4053882e 0x2b140f186008103 0x2042e7815106ba 0x1cac37085930a96) (w 0x132c20b408599ea 0x242430186010642 0x18cc1ae8adf158a 0x152c04287e1110e))) (q (q (w 0x33d4395869f0b26 0x7ec0ec8292810b 0x9244a2835706b2 0x20ec45b8803056e) (w 0xc8420b40ab9182 0x2b7c48486010faa 0x173c410815106ba 0x21406e815d0156)) (q (w 0x1b8434f859300a2 0x1cec4b38cf50e56 0x146132854b0046 0x1cac260861f029d) (w 0x14e40d1408599ea 0x158c12485f501c2 0x354c2ad8823101e 0x173c04288450802)))) (q (q (q (w 0x211c3ec88531096 0x1c8434f854b0a26 0x11ec07e408599ea 0xcf41ab83590092) (w 0x17ac0ae883b0492 0x22dc4018025015e 0x33d434f88a5194a 0x11431b873b12ce)) (q (w 0x92c3f48658804b 0x180427283210996 0x2b1456f89090e72 0x1a7c01285cf06ba) (w 0x1892055ccf50e56 0xa241ab80c70c36 0x924026833d0a9a 0x22dc401883b019a))) (q (q (w 0x5742b1821507f2 0x354c133855b0ac2 0x21405582ab0802 0x1cac34f854b0a26) (w 0x18dc39d896719ea 0x164c0118265008a 0x9742fa404d80a2 0x33d438887210e56)) (q (w 0x214c42585350b9e 0x14642387d9109e 0x14bc02b8a2d0b21 0x3b44438025155e) (w 0x232c67a86e10e22 0x152c28988c110ea 0x1f5412e402580a2 0x1cac40a831b105e)))))))) (q (q (q (q (q (q (w 0xd7467a8cf90e22 0x1440128d530b9e 0x96026802304ca 0x2a3c2b5832d08a9) (w 0x13b410084b901c2 0x1a04341867d0d72 0x103c547404d8cfe 0x17d41b781a309a2)) (q (w 0xaf418d82491412 0x24242dd80a3009a 0x1c8437989f30fae 0x26bc2c986a90dc6) (w 0x1cfc5768cf50e76 0x1d1402880450b9e 0x1f6442688531096 0x19ec443404d908e))) (q (q (w 0x52c3b483e100fe 0x7140b68d3100da 0x14646088c709f2 0x18b40c586d308d9) (w 0xd5c1ac81cf018a 0x282413f89270b7e 0xadc18d824916d6 0x27cc028883b02ba)) (q (w 0x1cec354868d0de6 0x200c463804509f2 0x9402688c1116e 0x14a028c2650046) (w 0x1cac265831f0642 0x33d4562873919f2 0x10ca029c7f706ba 0x5d4088810d0356)))) (q (q (q (w 0x14c167816d0a52 0xc84300850d0496 0x33e4395827f063e 0x32c00b8cf5158a) (w 0x3da042c35d0b26 0xc841b2882f0faa 0x1cac265831b063e 0x33d439c8cf900a6)) (q (w 0x173c04285cf06ba 0x94026859300a2 0x27aa028c2650046 0x249c2df81cb0186) (w 0x20441d82b70636 0x13e46178a870776 0x1c8446088c71196 0x1cec4f986f319ea))) (q (q (w 0x230c3fb863c80a7 0x2040a68d168103 0x1ce430084cb0496 0x2b7c0ff85cf1212) (w 0x1cac029835d158a 0x1340288cf50d3e 0x8e012802304ca 0x9610c824b0aa5)) (q (w 0x2f642d0824d0339 0x14d418f83210712 0x1462fd8392809b 0x278c040c35f0e15) (w 0x1792042ca8f081e 0x26dc1c140238046 0x299425c40ab8c5e 0x2424039815507b2))))) (q (q (q (q (w 0xe52057ccf50d3e 0x28431140b594ca 0x13dc53340a1924e 0x33614e8dd2816f) (w 0x2f667a80bd151d 0x8a068c415061d 0xa3c1cb4023831a 0x38646f884081bb)) (q (w 0x29ba06ec31901b9 0x2be430640a18142 0x16fc2e684691442 0x41627c80f78b76) (w 0x22f4260825b1a6d 0x2a3a086c89d1182 0x1aa068c44f01a2 0xf941df411188be))) (q (q (w 0x61208ac0c7018a 0xc2c03c82b90562 0x34208cc73b12ce 0x25da068ccf50e22) (w 0x46e51d89a31262 0x23d45478d630bb9 0x36045f78a8e824f 0x14d425f82a6826b)) (q (w 0x21ec43c888309f2 0x4f639d86f310fe 0x4fe43f86331705 0x54616286af0781) (w 0xf4a0aec14f1059 0x320c0a54163873e 0x1cec4f985bf08d2 0x1e2c2678d2882cf)))) (q (q (q (w 0x9c42fa41698ed6 0x5c615b85cf16d6 0xadc64480c30731 0x1bcc022868d139a) (w 0x3da0bbc73b13e6 0x7940b640f7856e 0x62e119816c82f3 0x5b20c6c1ed02d9)) (q (w 0xa6c0b6419d83ce 0x71e133823a838b 0x5b20e4c23102d9 0x9cc0b641cb8532) (w 0x78e389816c83bf 0x5b20f2c53b02d9 0x2f440b641e7975a 0x7ce592816c83db))) (q (q (w 0x5b20ffc91902d9 0x2f3c0b640df81be 0x8365fe816c8407 0xaaa10cc26704a5) (w 0x19140b6421d84ce 0x8a6232816c8443 0x5b2115cb9302d9 0x99c57a42318ade)) (q (w 0x7360e6816c8467 0x5b211acd4b02d9 0x99c038423b9026 0x8fe62c816c80e3) (w 0x5b2122cd8d02d9 0x9dc0b6424b972e 0x94e14b816c849b 0x5b20b5c26702d5)))))) (q (q (q (q (w 0x7d40b6425b99fe 0x976659816c83eb 0x5b212fcbcb02d9 0x1ac0b64271874e) (w 0x7be0f7816c80d7 0x5b2139cd9302d9 0x2d640b642779296 0x22e045816c84f7)) (q (w 0x5b2147c65102d9 0x1b7c0b641af835e 0x34e13380d28523 0x5b2088c11102d9) (w 0x3340b640438086 0x268c51d8978819b 0xb8c0dc416d9262 0x924068835f0516))) (q (q (w 0x3541cb80dd0bea 0x1ec467a869f0e42 0x17dc3e585350f86 0x8c3e382fb143a) (w 0x35405e40d18a96 0xd6408b81b8817b 0xcfc16c81dd03aa 0x23dc0f68b6b0672)) (q (w 0x1e3434f81b7131a 0x1f0460181030d36 0x1f0c3d8839d019a 0x33615b857b0f76) (w 0x1a6c0ad80551805 0x33d4216869f01fe 0xf8410a80cd083e 0x144c10c89550aba)))) (w 0x28743e387bb0f72 0x3442bd82fb0046 0x19b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(3,98967590600839),(5,1761313),(6,118208171581585),(8,98967590600851),(10,657604719695413281),(13,63229100089351),(17,1523743),(18,13355924648405873598509),(20,532377692287401794223515795600),(21,1753202),(24,117661637206151),(25,1053958324973297819),(26,1753270),(29,15704342561),(30,8633594198731092582432),(31,100059182383134),(32,132503433257006),(33,318540521099832580475467699472045355171846),(34,432),(35,8855491060922825105507),(38,7464233777429623068103405361111074),(39,1135039057962623004),(40,4612208495361817772064),(41,76171182126845783555596347),(42,132503030603822),(43,14698537099),(46,954876934013599889),(47,4868347823187792354189813500821536),(48,102815948431406),(49,1441245343005392928),(50,11140472878),(53,8892267506062165671982),(56,8633923006042299793455),(64,24495554636),(65,1139543212648005808),(66,60150082105389812032593164778084859936),(67,113811735502881),(68,66498631664601462463430801),(69,118210050646062),(70,129205166882862),(71,1062963870932803631),(72,7674768884199026991240),(73,9335137998011993661554),(74,1139543211708235809),(75,9297978755147173724190),(80,14955417406556963600005026047397691414),(82,134700644655253),(83,1135039055009390651),(84,94018043199622),(85,7933054828629255012497),(86,421967084667289578646179748031015021772834),(87,309515234700982517364443725830),(90,1000352269497775491762478137376),(91,9335137998014611366002),(92,7859141721854412218504),(93,69521277926230652866912298),(94,4575301495318890971216),(95,72544035498870017821728800),(96,463901001410535466),(101,15436537990),(102,76473229096270118270165047),(103,131956831871110),(104,76473413586253044637745207),(105,72544035498868365467181078),(106,33),(109,7139655792371780703630707162087453),(110,1441214006856851488),(111,7158160946752423804974),(112,1080977172749492282),(113,871582331249684748320582844448),(115,824246153386319900),(116,106394770266964405961097232),(117,963870386017198219),(118,911230258961467465012020371488),(119,927841584031432736),(120,1139543212646916128),(121,1085493967993765997),(122,30225064172451617707384850),(123,61481926848964032129402066929933836343),(125,6693457639999320171120349900070922),(126,2028377149487147582856308617043978),(128,409868250168680467),(130,61481926848964032129402066930538176562),(131,7383693401798483610300884095459404),(132,76171219020333935068840108),(134,76171182108824794083188838),(135,6774572423738397971446308385579035),(136,8892262988718240047150),(137,14942272545964605792262),(138,23576673167860408946712586),(140,19109822904840388723010964683852341270),(141,9297879676511705047164),(142,226506978885649),(143,202317723639856),(147,8855405542560838156320),(149,132502560841774),(154,76171182054774997659156510),(158,594280740135318594018828066894),(159,916151799884247203722090364978),(160,1892534),(162,386577386038315653901113205977339064983578),(163,436943330585811472800078864689718490275866),(164,62129319837744),(165,58830449360938),(166,563013182924087356),(167,68725584298016),(168,826974777540801896216974188618),(169,4612203994514123972650),(170,1823983689890258962),(171,1139544861982556253),(172,1558357079889764378),(173,626470506329990310133056618611),(174,8043600139994391822368),(175,8855256897377339179038),(176,4243016879569996300310),(177,76473229096288263500906611),(178,3758489632),(179,66194370739048437453832234),(180,106394770212927812335173664),(181,1080943079164600352),(182,6862909458782044233786),(183,3689691107006496194566),(184,7627102180298462484930366219419703),(185,1288047087694594070),(186,481918149437308975),(187,38884279985997387260458263161680093214),(188,100616656707630),(194,264949393471234821048244518918),(195,5756041752418271371295),(196,117660026331271),(197,129205167022126),(198,100616522227758),(199,842273747042099354),(200,34155844171796319834488861),(201,202317723639887),(206,92919940833326),(209,4612136429521509613602),(210,80273610948643),(215,71032730817071915744944174),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(224,247724370401951767),(226,132503030800430),(227,1053936882281431087),(228,102815813951534),(229,97318121644078),(230,98967590600750),(237,255045873156951779398740230154),(239,97318256042030),(240,1139527816330846322),(241,11409891374),(242,6899902023371278147630),(243,1139543212312338478),(244,9298240006267967594703),(245,3793263735438554786575352534868118),(247,12282290222),(248,8855279414832968810608),(249,71032730812578761746235438),(250,1035930730847363118),(251,76473413581726355199197299),(254,563012081130143773),(255,129205166981166),(256,15054128499942016802848),(257,96767157788718),(258,1360219032015683619),(259,11806970149549589790752),(260,13577735994431354273839),(261,792357794184411916490458497056),(262,15637749806),(263,1139543212312625357),(264,123617277192004462493057056),(265,102815008759953),(268,76473450479738993033240623),(269,307043890308155386277954666534),(270,8670987648569691291695),(272,1085468126920122414),(273,10994520702001000833034),(274,517946946456313882),(275,747805852612901954708832616486),(276,72845861012834956428271662),(277,58639802126312938828513326),(278,14631231578),(280,6936818037214422122542),(281,797231153564221487),(282,581900130816564151433211117614),(283,9335137998015013806219),(284,1761394),(285,1058448728715903022),(286,71031291804385585078034547),(287,1062978719843835950),(290,132502493650990),(292,175925887426592),(293,851283145722650670),(294,72844680538322124657705006),(295,1787947744971800582),(296,131953543487632),(297,1085466478256726062),(298,62127776063520),(300,139104395567159),(301,70730646931628243549503534),(302,9298240006267967332398),(303,1058448726903808046),(304,307042983687456028022492430370),(305,1630431714076123171),(306,1892538),(312,129205704024110),(313,7158178967747667476526),(314,96768433111086),(315,132503701921838),(316,100065759166496),(317,932325396476641326),(318,579425459663894030720105799722),(327,102816552312878),(328,1085495067505139758),(330,11811536939),(335,1499270),(337,199018853261347),(338,927841588460593183),(340,114363102093451),(343,12685025312),(346,517972787999858726),(351,9335137998562622144688),(353,7158106903557298151558),(354,213311967436891),(356,102816485367922),(358,132502292406318),(360,68724845707293),(361,1823976541990764550),(362,819754100241612915),(363,819741997626818590),(368,6715331001493094449206),(373,1841990940500246534),(375,815239503753166984),(376,139102986379445),(378,1139540462862499955),(380,1139531115805499549),(382,10470228001),(395,6107562013),(398,1837530227665584168),(401,1053962173465280683),(402,8892393609601316421777),(404,100065759068192),(405,30789479956497),(410,100615582834826),(413,4575242941376036962332),(417,4612136397083970347034),(420,579425459663930110100767072390),(432,102265050841121),(435,76473229046746468576673906),(441,2515266397298923014271456770277404),(448,767611684168065468537604784168),(449,116561924391106),(456,129205167063086),(468,14020088509202183315548),(471,129207784136843),(476,69520835506141546326384679),(481,27381235788),(487,70730646661362233630933022),(489,126458199982195),(491,132506990485703),(494,132503030833198),(495,544750443698991235197847158899),(497,284756435575738609517805649926),(501,118211594469399),(502,13355924648407215857675),(513,138549069316129),(516,995415378242396298),(517,1053955576194228362),(518,1053962173263995018),(519,1630361895557537869),(524,100066229674038),(527,9335137998015014060238),(529,1080992568865276009),(530,37480722140563735369343010),(534,517946396431958042),(537,247603725516224686323537100806),(540,68727195058258),(543,563013732679770189),(556,1053944578527281198),(560,76473450479738995181224081),(571,1499250),(574,579422134970316159343226077299),(577,9335115471219240435867),(579,517973337956999210),(582,17531121683048928624328710),(585,1085497266998477000),(593,995415927595483293),(594,1558296054712582170),(597,1139531664017686696),(610,7158178972145177116786),(611,70730646877534465519370282),(614,224307083714589),(616,3874280168025556877346),(617,7416419864085382987911),(618,15235178610),(619,1139543211574403187),(620,1139532215182966941),(623,986402131405193370),(624,9335115465721481019580),(625,4026982432),(626,68727262109756),(627,1585329197416046624),(629,12765628834750780792858),(630,222659494051933),(631,98968060395688),(634,193520221159456),(638,9335038905077705801922),(639,194621209395299),(641,9297870667658014490654),(642,1139513521471742109),(649,15436898419),(650,842273747646120104),(651,98967590625448),(653,1612416773058781282),(660,481918149437284378),(661,76472638732920062094139546),(664,102265185058849),(670,411077715827796721407849408258558233034758),(671,995413728437690518),(672,1135033560404377661),(674,56826413437437135541125235),(675,1135039055345377392),(676,128108541313192),(678,175924612169745),(679,11878719520),(696,1139540460714754163),(697,76473413581726354863652979),(698,224308761493597),(699,14351814606019314769930),(703,1085496717980688557),(704,6936818044912748806259),(705,9335002864184515059827),(706,70730646787462470421659686),(708,72544293987523164351414387),(710,626470505739608931382236455027),(711,76171219020333934464827560),(721,1085484072456175761),(723,916151800253308249208303517746),(728,65893357062023359596052636),(730,13208386732862775025702),(736,247615816508504847537469120541),(737,100066027577372),(738,8080516178031825715357),(739,842273747041992818),(740,6936818046562150465651),(747,1103481976277581939),(748,6899902032168378056819),(750,131955220938833),(751,9334894774494520754291),(752,4243233054552609906714),(753,8080637785666051260531),(754,1523826),(758,11806974655894640771104),(764,12683968544),(766,1491058),(771,12214255649),(772,933943),(773,76473450416684750496833712),(778,9335115471769533120691),(780,13893214406),(782,1612416773058781222),(786,14315123789751604543522),(787,1139540460647653546),(790,15089887040847405711394),(791,954878033860771985),(792,1067416340786896938),(794,3514655),(799,3186967),(800,1992401494993553932294),(803,37782806143125187870490658),(805,3514653),(806,102814740168737),(807,76473450376141908490027165),(809,102815075917963),(810,11812552750),(811,1441182120482701329),(815,1080963970153963552),(816,1058466322848432282),(818,770195809891303502),(820,3350823),(821,11031603344631304355874),(823,1139531114798792861),(825,3350827),(827,3481903),(828,3547439),(834,986391135013560455),(835,100617126207534),(838,3547447),(839,986406529787338887),(840,1085484072321990850),(841,11806735941478715457568),(845,11807055750386759950368),(846,80273610948709),(850,9335038907827223019674),(851,7933005276385547288711),(852,3547457),(853,113813010128967),(854,1085485721588998279),(856,62870636585529175610327175),(858,11437499269896189689875),(863,131951059410991),(867,3514703),(868,8855364996964616101920),(870,8855473096556791848992),(871,8855256872088571740191),(872,1035908187906162790),(874,3383643),(876,846779544954421395),(877,3514715),(881,3514721),(882,1080944184179867760),(883,12987070839973460172832),(885,76471457997162163891142791),(889,3449191),(891,8892393607397057691680),(895,170435509936178),(896,842260551895662620),(897,986406529451417754),(900,130305953980587),(903,1053922586415644778),(906,3481963),(907,873778601320824878),(909,132505044328583),(913,3449209),(915,8634062628076712550547),(918,68727195009084),(919,1859767),(920,13208332681418425950255),(921,1711436585595797564),(922,139102986346675),(924,68725651243039),(925,420),(926,424),(927,428),(928,16443400371),(930,8634112156672665083962),(969,8634112154473641828406),(986,106394770266998495654314016),(1000,129206509478033),(1001,118208171556999),(1003,3416427),(1009,1085485721589465289),(1011,120407194779795),(1015,1441184320109936669),(1016,91277847448039477437923375),(1022,1139535512979595432),(1028,6973711533054328791094),(1031,102266795671609),(1034,131953610063929),(1040,1441220604195168288),(1075,64987511238522682488291475),(1127,138550948626493),(1128,927841589400092719),(1138,9298244509318241714383),(1146,1080977170467880992),(1150,3481959),(1151,517972787932479526),(1155,13892149319),(1156,175930249486368),(1160,9298001285247925452954),(1166,11142297321521979711530),(1168,13893156945),(1169,1441214006924009504),(1170,1080983767806247005),(1171,30790016974870),(1176,87971601784967),(1182,1855545174252716064),(1184,981898531575742554),(1186,170427993702438),(1193,7490080713748104462364),(1194,1139543212648317130),(1195,1139513522008596634),(1197,1441182120080048145),(1199,117657543196806),(1200,1695939),(1203,3449143),(1210,981864992377716826),(1211,1134987379708313724),(1213,6862904954082770862138),(1214,1139531116141191322),(1219,14765744323),(1220,14831714336),(1222,3383607),(1225,1630361895557636173),(1228,3416445),(1236,842260551895662682),(1239,416),(1246,68722698223645),(1247,1035930179346415677),(1251,927821796849270862),(1254,8633787858466026315806),(1258,819734300642893855),(1262,14315123789751940145186),(1263,117661568983071),(1273,3449203),(1275,118211460325511),(1276,968361341596418201),(1277,1139543212648317098),(1281,8486484158686758821927),(1283,118208171557011),(1284,1612345298024587305),(1287,1441220603993653277),(1293,563012079788089376),(1294,100066161795102),(1299,15089999657227509891106),(1300,132505044304017),(1305,1134993975368638494),(1309,87971601817739),(1310,13356005721448725102666),(1314,96768365748270),(1330,14905419600110645796898),(1334,102815075917981),(1335,17594266632214),(1337,1657386792527921231),(1338,986403780672577695),(1342,7674750854955835531409),(1347,1612350795918622790),(1351,6174670880),(1352,100616052662425),(1356,118208238706823),(1357,62126098341920),(1358,3959816221),(1359,102816485294234),(1360,109412029908202684592807978),(1362,4026925088),(1368,9298240006267967471818),(1372,100616052662407),(1373,12215058489),(1377,111230030877649032968880176),(1378,68723436552224),(1383,1139531114798727325),(1386,87971601760283),(1388,87421711761553),(1395,247605539200129040543652315146),(1396,11878760480),(1398,63779392733266),(1400,10671538209),(1410,129207314809039),(1419,15089945614031377539106),(1424,1053962173465280650),(1425,6899902026121131114550),(1433,109413622153383),(1434,3691380768),(1435,62126433886240),(1436,103366643761299),(1446,873796744135131270),(1453,118208238706835),(1458,1058470171944542378),(1459,63779392602162),(1460,26391433527334),(1461,11437499272096421175334),(1463,29922832695026112912244742),(1464,1693422187086413880),(1465,11806479189566281744401),(1467,1139531115805270173),(1468,87421443252359),(1470,100615985512583),(1488,9298244509318241452204),(1490,102815008759955),(1491,986399381686542483),(1492,102816753819818),(1499,8634062630277010899082),(1501,138553096110173),(1503,53199082463666751790989448),(1504,9335151511563211866284),(1515,128657693171867),(1518,8892141388778314014750),(1521,100065222270992),(1522,1139544862318485692),(1524,11806735941475158581280),(1525,990912328639144093),(1526,13355929156955920621615),(1527,1135026963468754974),(1529,1080952431926452336),(1532,12282216478),(1535,1053962173465305226),(1537,10604380193),(1539,1080977172481056822),(1542,1080977170870698031),(1550,1135026962529230864),(1551,1135020365459718225),(1552,927827294809628700),(1557,824246703410618515),(1558,70730646931632093517660294),(1565,114363102445643),(1575,8043492070650799120522),(1577,247606446115881703097323814922),(1591,792721505079361617),(1604,11437499272096421175318),(1605,1139513522210095258),(1609,7600716163088030679087),(1612,990912328974688403),(1615,8633913996085943459883),(1616,8043483057952845250653),(1619,1035926881885814886),(1620,1085495067438088337),(1623,1441214007192444960),(1627,7932973744041330139274),(1628,203417369329699),(1634,1657386792527921199),(1650,1067482318263410859),(1652,4026990623),(1658,413),(1660,4026990624),(1661,68723436617760),(1662,8634058125025498710151),(1665,716156463458951195),(1666,1630433368712503394),(1668,896344759624742151614636867626),(1670,113261912113209),(1675,8854941600323782148136),(1676,1135035763588415581),(1679,108203104088588605979025455),(1683,10604445729),(1684,12987435652987310800928),(1692,14020088509202183315485),(1693,9298212923639857995875),(1698,1612398075589746786),(1700,1360149213027319846),(1704,16107626608),(1705,1523895),(1706,10604478497),(1707,113260301500449),(1710,1139531116342124698),(1711,126454441230369),(1712,1396179110094872614),(1713,118208171548817),(1715,8855279415932480438384),(1720,856730678146176996341057290266),(1722,119857371365409),(1724,13208377720165357969483),(1729,1441251946517626912),(1730,8486322008206566809616),(1732,7932937708647240646672),(1741,76473450479741192996667580),(1742,11812519982),(1744,113262785183791),(1748,1585317101915709472),(1759,11409866798),(1760,107212048482320),(1767,62126165450784),(1769,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300c0498bdd0649 0x2dc2bd87bb1aaa 0x33d434f869b012a 0x24e01180d1019a) (w 0x1f3c1ae80d519f1 0xbec3dc8a1d0126 0x7646ce40938046 0x1a3413f8945039e)) (q (w 0xbec0228b35017e 0x35417d805f056e 0x17e17d81630bee 0x2dac0b281cf00c9) (w 0xc6c032c0450d1a 0x213c07080bc812b 0x19205bc8471096 0x2bc418d82fb0d9a))) (q (q (w 0xadc18d89270186 0x17dc049854b016e 0x2c078405f80be 0x17e02f82fb07a6) (w 0xd408e8d890ee9 0xbec4278cf501aa 0x17e02f8608816f 0x2dc18d80650c11)) (q (w 0x29c32f40658126 0x19417d80b71536 0x19606a805f0126 0x11142a485590b51) (w 0xb0c38d802f033a 0x73c18480c30302 0x1a3446786551b3a 0x2cd40228cf904fe)))) (q (q (q (w 0x258418d806500be 0x13fc39840a78126 0x18b45b583bb0dda 0x1a3437983570886) (w 0x33e422f82810506 0x1da459a80450e76 0x22dc460832b03b2 0x2f618d88531006)) (q (w 0x233c066c00d1085 0x33ec195875119f2 0x24c2a580a7017a 0x19618d806500be) (w 0x84414680cd0ea1 0x33e437088cf0402 0x214c4208b3519ea 0x29e18d87d9108e))) (q (q (w 0x19405380950bf9 0x2f617d809300be 0xd743b4800d0069 0x2f41958cf9119e) (w 0x17c04982fb014e 0x17e06a80650636 0x16ea032c1cf1b7d 0x2b62049c50f0a12)) (q (w 0x654498875112f6 0x29e0c1877506c2 0x198205ec0550221 0x69c05640cd8262) (w 0x2dac1ac835703f6 0x1143468cf902ca 0xadc39d89f30126 0xbec0a040ad8636))))) (q (q (q (q (w 0x25ea02fc05f01a3 0x3860cb89f91262 0x3aa078c1970235 0x29c29841038336) (w 0xd429a8176814f 0x1f1c3dc8a1d0f96 0x44602f82fb0046 0x4144a940b7816e)) (q (w 0x11144df835b095a 0x3fc091802f044a 0x30c3f3818104f6 0x15c22c81cf0616) (w 0x27cc022868d0936 0x10c415b805f0e76 0xb424b8348820b 0xc8c21680ff0302))) (q (q (w 0xbec082825b042a 0x3b445d402d80be 0x1c4437088c31102 0x49c01a410599ea) (w 0x1cec4f980f6822f 0x3dc25e811681ef 0xbec08280bf09f2 0x44405b802d0bee)) (q (w 0xd5c21940f780be 0x69c0ee809f0516 0x2dac644816519f2 0xadc04980450d1a) (w 0x1a7c06e873b13e6 0x4f41f685f119ea 0x1cec4f985bb0b7e 0x13e44d787d7056e)))) (q (q (q (w 0x345a08dc2fb017e 0x2cd450485d1004a 0x1bcc08b89930236 0x13e42dd89af0fae) (w 0x1cec4f982fb017e 0xb407b8105056e 0x2dc088805f0bee 0x14c0b880be804b)) (q (w 0x33d439082fb0636 0x1cec4f980450d1a 0x9605b802500be 0x5f407f80c302c1) (w 0x29c016c18302fe 0x22f2012c111004a 0x2a6c4614047808e 0x2daa029c05f004a))) (q (q (w 0x5d40ec87f10712 0x2dc02980bf056e 0x114346867905f6 0x9606880d5004a) (w 0x812029c5190159 0xa1c10340ad8352 0x9430440b79186 0xf0c2288a8e804b)) (q (w 0x1e5c2a6862d099a 0x358c07082b10ea2 0x73c4218775128a 0x1a3413f82471b3a) (w 0x11459a8cf90d3e 0x203c42387d919ea 0x29c01187b905f6 0x189431f80c8814f)))))) (q (q (q (q (q (w 0x7c01184e306b2 0x249c022868d128a 0x27c06a801f856e 0x174427c81d50b7e) (w 0x1ec43e483cf0f8e 0xbec50e89270f86 0x1a344a2873b13e6 0xadc011805f008a)) (q (w 0xb3460140bf814e 0x1a344a281cf00a6 0x2fc15b8025008a 0x2540534053814e) (w 0x17f402980a7005a 0x26c00f402d85f6 0x1f0c3d885e11912 0x33e41ab80450d1a))) (q (q (w 0x28740b282830f72 0x17c01187c905f6 0x29f43b6401f805a 0x7c0f0864f0b46) (w 0x1d1c3c6835504fe 0x195c3f78cf902ca 0x1ee43dd82fb143a 0x940168cf50d3e)) (q (w 0x358200fc0d50046 0x211c425837303b2 0x66456a40538fb2 0x30c1348d85085a) (w 0xbec0298c8916d6 0x33e4195801f0bee 0xa04022868d0636 0x50c0168b350506)))) (q (q (q (w 0x121a00fc2fb0282 0x842668185010a 0x161404e82b10c5a 0x211c42687450f2e) (w 0x2dac18489450fb2 0x164c02f89bf03b2 0x1a3418d8cf9004a 0xa044d787d7008a)) (q (w 0x7c1328b350506 0x354304802d0bee 0x1dd40cb816c803f 0x33d434f8249119e) (w 0x9601187b9003e 0x7c17d8023012d 0x3c43c5402d804a 0x33d434f8249119e))) (q (q (w 0x1a7c410802d003e 0x7e06a802519ea 0x1eda012ca270639 0xb6011801f1aa6) (w 0x15c06f87e70e2d 0x8c01f405392c2 0x32a011cd53003e 0x13201fc607010e)) (q (w 0x17e6e78cf50e22 0x20cc50d80858cbe 0x1f544178607106e 0x152c011801f1046) (w 0x17e02f8b36810f 0x6d2043cd53010d 0x8c10e8057019a 0x18b42b383c2812b))))) (q (q (q (q (w 0xd5c1ac8711198a 0x2da467a853503a6 0x20cc41a865f050e 0x20bc3038837193e) (w 0x8c00f88230faa 0x1552043cd53010e 0x25e22083e101e6 0x65c3a78abb0655)) (q (w 0x7c170817b0332 0x42c0a283168137 0xd6c54e87ef0986 0x33d434f873f0c96) (w 0x1e5420c809a814f 0x20bc3ea8823014e 0xb404a882d0046 0x1dca04ac01f104e))) (q (q (w 0xd6c2948be91a06 0x7c411809b0f2a 0x10640118cf50d3e 0x7c0168095106a) (w 0xd546cd883a812b 0x209c3a78be916e6 0x117c4fb882a8137 0x1c6c67a869f0136)) (q (w 0x126401984448137 0x106401a87d3079a 0x327c41a809708ae 0x2543eb871b0136) (w 0x8c00f8823135e 0xfc6a9802d010e 0xbf201fc265003e 0x2b6204ac1831522)))) (q (q (q (w 0x28ec00a817f01ce 0x2ae404a81431856 0x358c3b940158306 0x20ac67a811d0e9e) (w 0x354c016801f106e 0x25e0ae883a812b 0x21a04dc44b04a9 0x7c04a86070bd2)) (q (w 0x1ccc2768a64810f 0x256562890906ba 0x2a74053c31f0849 0x20b45bb87950fde) (w 0x155c550841307c2 0x1e4c41a8c9f17da 0x1c5404a883b0432 0x33d439e869f0e56))) (q (q (w 0x1f5441788291066 0x144c043801f1046 0xb40118d53007e 0xfe5be80ca8047) (w 0xb2011c2650045 0x7c0118607002a 0x8e197801f8bca 0x205468685f314e5)) (q (w 0x33d434f87110bda 0x2b3c2008d55003e 0x8fc12e85610ac6 0xb600f818b0a26) (w 0x3432043c3670069 0x17b440a808701da 0x152c2fb8acf1aaa 0x1c44370869f0316))))))) (q (q (q (q (q (q (w 0x2a92043c01f19ea 0x92c096827f1aaa 0x62c1a5835306aa 0xc6c2f64095803e) (w 0x2b3c0438d551066 0x33d434f802d0316 0x135412e4087803e 0x7c0168095010e)) (q (w 0x144c0d781fe805b 0xb423b801f005a 0x21e046801e805b 0x15ca046c5d71781) (w 0xdf433784db0e6a 0x24845474095803e 0x162429582f5097a 0x7c1e9897d0d4a))) (q (q (w 0x162425682f4817f 0x176c1e6868f088a 0x4e45e085730152 0x7c0e48061068a) (w 0x104c1b482608193 0x121c124836d0296 0x1eac46180471412 0x1a7c41b87fb117a)) (q (w 0x33639e88fd19ea 0xb41e980c9017d 0x1d042c48616817f 0x19bc26d8d5d12fa) (w 0x32600f812d06fa 0x12f41aa84e701dd 0x158c15682f5069a 0x1b8427c848702ce)))) (q (q (q (w 0x139a068c01f19ea 0x21fc59a82490322 0x34441988a70f4e 0x2edc35284691972) (w 0x27cc67a86e10d3e 0x32dc26940d18e76 0xbd427e84bd11ea 0x16e42b183e108d2)) (q (w 0x27cc27c84870296 0x3f206fc2150e76 0x37453780750516 0x1fcc453887f166a) (w 0xb6406f88330f8e 0x2a42e685db014a 0x4e40fb8bc10ae6 0x1a7c06880ff068a))) (q (q (w 0x85404a80cd19ea 0x41401a801f0bee 0x1c2430a40958bee 0xbe433784db1aba) (w 0x29600f812d06fa 0x18401680bf0129 0x29204ac01f0392 0xb404a8d550192)) (q (w 0x20d403285b4812b 0x18c40a831b1066 0x1cf447e8cf50d3e 0x1f5458b40bf9aaa) (w 0xc6c18f893d099a 0x2b3c05f40c999ea 0x25600f802d012a 0x13e40a58907150d))))) (q (q (q (q (w 0x34610a873d11fa 0x231c211831b16e1 0x37e67a8721106a 0x37412481a30751) (w 0x20cc3f988a71182 0x33d4395869f01a2 0xdbc2b58d1681a3 0x92424389091412)) (q (w 0x20dc45e88cb008e 0x33d434f80df01a2 0x34610a873d11fa 0x344070c00b07a5) (w 0x34246bc814a81a3 0x1cf438a88fd09f2 0x23040fe887e81cf 0x10d40a540e781ce))) (q (q (w 0x220c465804705a2 0xc0c0b340e781ce 0xc6c27c85b50142 0x20ec3e788871182) (w 0x8c39e88fd0936 0x229c06e81a28143 0x54c1d4814d1066 0x33d4395869f0142)) (q (w 0x11c2a38aec8143 0x2edc2348cb90142 0x27cc073804f025a 0x35400f80df0e76) (w 0x7c10a81c901a2 0x73c2da85408143 0xd541a7812d1b7e 0x23f467a869f0416)))) (q (q (q (w 0xb405080df0e7a 0x7c04a83d30016 0x34440a806281a3 0x33d434f83d30016) (w 0x25604a802d0142 0x7a050c1530f9d 0xb2400f40d1858e 0x3be1bb801e81db)) (q (w 0x7a078c375003d 0x62c00f40f3845e 0x42e262801e81ef 0x7a088c13b003d) (w 0x4b400f41178272 0x48e09b801e8237 0x7a093c133003d 0x4a400f412d868e))) (q (q (w 0x486090801e8253 0x7a097c12f003d 0xd2c00f4125824a 0x4ce1a7801e8263) (w 0x7a09bc351003d 0xdf400f4139869a 0x4f61a9801e8277 0x7a0a1c0230445)) (q (w 0x72400f406180c2 0x536165801e828b 0x7a0aec341003d 0x26a400f4161868a) (w 0x59e591801e82c7 0x7a0b6c809003d 0x79400f41719672 0x5de011848c82eb)))))) (q (q (q (q (q (w 0x7a0bdc653003d 0x151400f417f974a 0x6460f9801e8317 0x7a0cac1ff003d) (w 0x2ea400f419997d6 0x67628a801e8337 0x314a0d1c02315cd 0x2e9c00f41a78046)) (q (w 0x6de01182268353 0xdca0e4cc8b003d 0x1c0400f41d38046 0x776115801e83ab) (w 0x7a0f0c231003d 0x359c00f41e59222 0x7ce536801e83db 0x7a0fdc5c7003d))) (q (q (w 0x172400f41ff8b62 0x81e2c0801e840b 0x7a10cc235003d 0x1c9c00f421d8476) (w 0x8962e2801e8447 0x7a113c627003d 0x1c400f422b8a0a 0x84e109801e80e3)) (q (w 0x7a0f8c1f1003d 0x17b400f422f8722 0x63e0c7801e8463 0x7a11ac23d003d) (w 0x29d400f423b9932 0x8fe3fe801e847b 0x7a12dc685003d 0x93400f424b8496)))) (q (q (q (w 0x98636c801e849b 0x7a132c5d9003d 0x177c00f42678afe 0x7d60fa801e84d3) (w 0x7a000c0230001 0x7ac00f402384ba 0x97612f801e83d7 0x7a12fca9f003d)) (q (w 0x193400f427184e2 0x9ce139801e84f7 0x7a145c3df003d 0x22c00f427784ee) (w 0xa3e147801e8117 0x7a0d7c1af003d 0x1bac00f4237846e 0x7e4ab801e8527))) (q (q (w 0x2a920e6c1e30399 0x16fa0f1c2410486 0x31404e809f0f26 0x78e0f18176813b) (w 0x231c3d481fd1101 0x25604a85fc83fb 0x20bc41d83430f29 0x17ac01842978faa)) (q (w 0x11f214dc0cf0533 0x33c00281450bd6 0x6240fb8310853b 0xa7409681610bd6) (w 0x626067818d00c2 0x13c0fe8d39112d 0x62414e811b0bd6 0x11dc6a88cf50e56))))) (q (q (q (q (w 0xb604a802d0536 0x36fa027c2990195 0x25401680cf031a 0x714305402d81aa) (w 0x3bc1e980110476 0x150c148409584ee 0xd411d84a308b6 0x9cc13b80f10022)) (q (w 0x11e443382788313 0x6240f282f307a6 0x4e4139809506aa 0x111c4c44095805a) (w 0xf342388443096a 0x137c1fb838307a6 0xb404a81898e36 0x71430584b6812b))) (q (q (w 0x3bc26b85170816 0x145a0f2c14501ee 0x173c2dc41f7848a 0x163a0fec7931076) (w 0x91407b835515d2 0xd423c80a903ca 0x9dc09c8095176e 0x25607b8145005a)) (q (w 0x111c28183eb14dd 0xf341c1844308e2 0xb438d83d30d1e 0x91438d80070b1a) (w 0x1ac2003c02d04ee 0x9fc0378be30b46 0xb5c1c98aa51a1a 0x1d0a11dccf50d3e)))) (q (q (q (w 0x91c3b580db12b6 0x1e4c0cf8d83177e 0x32e42dc80f90a12 0xbc423485cd05ee) (w 0x126401384c70c22 0x80c6ce85630a7e 0x1b8434f8215057e 0xf2439d89f319ea)) (q (w 0x16341d983d30476 0x1c13b84d700ce 0x45c05480f702c2 0xb407f811b028a) (w 0x32dc01b82ee804f 0x9fc02a83290342 0x16340138037828a 0x46c0a281170152))) (q (q (w 0x7dc01683d302c2 0x45c054802d04ee 0x153c2c74027828a 0x9dc0138245052e) (w 0x51408b80a9005a 0x25407b80ff0236 0x10ec03540278bfa 0x2edc12983d30932)) (q (w 0x2d3405980d10352 0x4b40a2802d04e6 0x1ae07b802702ba 0xb4013812d0312) (w 0x67c6378d28812b 0x12f401b84d3151e 0x135c2c6849500ce 0x5740c580a50956)))))))) (q (q (q (q (q (q (q (w 0x2edc16a82e90386 0x4b40a2800508fa 0xde07b8cf50dc2 0xdc2e78d3b1181) (w 0x1cec5b389f30b7e 0x1ac04a8bb708d2 0x51407b802d04ee 0xde013812d055a)) (q (w 0x3b40f082531489 0x4b40ae80370216 0x9e0168145004e 0x4f41aa8ae90495) (w 0x8fc4fd40378262 0x3b4129865480cf 0x9dc12f81cc80d7 0x9c1578654812b))) (q (q (w 0x1b843538d28814b 0x16341e984bd19ea 0x2ce17482770956 0x1c059854f052d) (w 0x81409882070366 0x195402a81c5014a 0x3fc08d8111022e 0x1e013802d012a)) (q (w 0x9c003806b006d 0x4ac6014007805a 0x1e06a8006804f 0x7ec1268513035d) (w 0xc4201bc0f7043a 0x66c0df825d031a 0x6740988067070e 0x44408b865507ba)))) (q (q (q (w 0x3dc1108225006e 0x19e0278006806f 0x79420581a908f9 0x9d2035c4d7028a) (w 0x79c2f5806b031e 0x1a1c139406b806e 0x4240bc8310812b 0x11f40a682230b1e)) (q (w 0xdc03081450bd6 0x7bc13a40a580d6 0x17e409c40a5814a 0x9fc1ee81c5033a) (w 0x100a052c477014a 0x2edc03584690872 0x357c114805509f2 0xec6938d551806))) (q (q (w 0xdc0338477014a 0x195201bc007005a 0x1c01b8117012a 0x364537876c80cf) (w 0x59418983110186 0x355407f81df04e6 0x9fc01b81170236 0x19c0e283dd033a)) (q (w 0x32c1498007005a 0x1c03381c507ba 0xcd40f5406b805a 0x25667a86e102d2) (w 0x2ba404a83550261 0x1540e2819d00d6 0x46c6aa806707ba 0x444065818d009e))))) (q (q (q (q (w 0x1e003802d006e 0x174055862f0121 0x2aec65b80390172 0x7fc1c986930626) (w 0x7c0e48355019a 0x1aa40ba85f70272 0x7e0308215008a 0x574016c0d10ae5)) (q (w 0x1c0438061003e 0x21c0ba8c2d04e6 0x33f46ce401f800e 0x7c0058c2c806f) (w 0x1c0438175006e 0x18401682728017 0x7c1e68034803f 0x9fc55283550272))) (q (q (w 0x1c043800b1642 0x1364145400b82ea 0x2c0c18d550276 0x1c043817517fe) (w 0x4cc09d80be8017 0x139a005c0870016 0x34340c9844b0192 0x4ec1c980cd0b86)) (q (w 0x1b8402286a906aa 0xb62fb8cf50e22 0x854016801f0271 0x2c0ba85130322) (w 0x14046401f800e 0xb409c8061003e 0x5d42898191042a 0x35d2002c0070016)))) (q (q (q (w 0xec6ab8d5f1542 0x1cf438a8215000a 0x5d4289800b0322 0x1d40d14005800e) (w 0xe4c1208d0d063e 0x24c01682d7072a 0x4ec15681f91aaa 0x994134801106aa)) (q (w 0x1412f8133027a 0x11439d86a913e6 0x1c0ba800b0322 0x92441b40058a26) (w 0x2514419400b8416 0xea43b440118b6a 0x344139401f983a 0x2c840e583cd09de))) (q (q (w 0x440e7801f1b3a 0x4e415685a7023a 0x37c1e9800b06aa 0x1cac022868d0d52) (w 0x27cc39e88fd19ea 0x51403080070e76 0x7e28980050046 0xac42fa840f0c8d)) (q (w 0x169c02388cb029e 0x228441b8547102a 0x33d439087fb117a 0x1cec4f9873d0e2a) (w 0x11435480df0016 0x20cc0a9883a805b 0x7e06a801e8073 0x159419d8aa11181)))))) (q (q (q (q (q (w 0x4fc27380bb0836 0x33d437085a70126 0x1cec4f9873d0e2a 0x20ec06e81d28077) (w 0xb740d585650ad2 0x39c005802d0076 0x9f428680450d52 0x7c06a803b81be)) (q (w 0x144c0028023042a 0x194008401f800e 0xb41aa8137055a 0x11434686a90016) (w 0x8c06f873d11fa 0x4ca005c0d50a26 0x7c005401186aa 0x1702002c007000a))) (q (q (w 0x20bc416879502da 0x4ec12482d70faa 0x2e02286a906aa 0x1600282390055) (w 0x25a00fc19310f5 0x2ccc6ce402b980e 0x2c424c85730386 0xdc0ee8273189e)) (q (w 0x1840fa8b3504fe 0x10a023c0f702c2 0x29bc54380190776 0x1edc419882d0f26) (w 0x10e39e88fd0faa 0x47402180470069 0x10e07b8cf501fe 0x2cd40f8827f006d)))) (q (q (q (w 0x7d40218837019a 0x1c2fb80f7042a 0x35145904037800a 0x1cf447e810d09f2) (w 0x37c01681f5006a 0x3dc0038037005b 0x22201bc0d50bfa 0xbc2528443097a)) (q (w 0x6fc12882e91586 0x5c4103827f1b7e 0x1b6c11782190262 0x33d439f800b0e22) (w 0xf842ae856303ea 0x3fc28980230ac2 0x36fc67e81be8047 0x7d40058171040e))) (q (q (w 0x140038023005a 0x8e06a85fd006e 0x20cc4168aa11051 0x2a3c2e68156805b) (w 0x1c842ca85970bea 0x220a017c56319ea 0xde45e88a11542 0xdc59a831b005d)) (q (w 0x17dc082827d005a 0x85407b81610076 0x1c39e8715000a 0xebc0c8402f8046) (w 0x10e59a87b6806f 0x2c0b8808d0261 0x144c01b802f04d2 0x2e00380050046))))) (q (q (q (q (w 0x5dc12082430729 0x29bc0638049013a 0x2c09a802b0076 0x1cec35489f3006e) (w 0x3fc0038513008a 0x3542fe8023000a 0xdc0ba8190800b 0x139c131810e8017)) (q (w 0x1b1c67a86e10896 0x7c39e87150e7e 0x21a011ccf50e22 0x89c0e6402b81fe) (w 0x1342017c0f70af6 0x1c8c2ff85f50996 0x1a8c1b7836b1332 0xc6c11880510d42))) (q (q (w 0x1fa444e88a50b9e 0xac2524037905a 0x1694221402b87c2 0x4944bb8655079a) (w 0x1b540158bbb010e 0xc6c118869f006a 0x1b54015403b81ee 0x173c26085ff0e56)) (q (w 0xac01d883a8057 0x15742b08563006e 0x9dc01781f50a26 0x1c00285fd01ee) (w 0x9e07b8005004e 0x9c2fe85130015 0x18c415f400b800e 0x9fc0318355042a)))) (q (q (q (w 0xc6c59a86a919d2 0x9e44e889f008a 0x19a431682b10701 0x1d841f3828d0786) (w 0x121c1518555114e 0x91c01e82bf0ac6 0x1a3438a827f06aa 0x11439e8b3519d2)) (q (w 0x85401380bd0636 0xae07781cc804f 0x4c415686ff1b7d 0x18c34f898d0056) (w 0x9e13b80270636 0x111c270816d151d 0x158c1f087e30926 0x1cf438a85530aae))) (q (q (w 0x69c1448aa48057 0x854031831f0346 0x114354854d0056 0x20b43c9874f00d2) (w 0x2f4013882f106a 0x341415f402787a6 0x1c541aa827f00c6 0x1cf416b8b350d52)) (q (w 0x1f2450e89cd008a 0x1c01387b70f8e 0x9e2fe80050016 0x9fc5d0820d0b1d) (w 0x14015c277166a 0x289a017c00b004e 0x1ce41e186a90a9a 0x13040a78451008a))))))) (q (q (q (q (q (q (w 0x1edc416883b0e9e 0x2f401787d5105e 0x9e0038027000a 0x9a017c2ad0271) (w 0x9e00280bd1806 0xafc2b1827d0079 0x33a40318355042a 0xde18d80450d52)) (q (w 0xdc41a82950059 0x1c39e8715000a 0x59201bc00b004e 0xdc13f8055054a) (w 0x41a01bc027000a 0x1ef44e68da90102 0x1f0c3e387c90f82 0x1cf43708715006e))) (q (q (w 0x142c9800719ea 0x17f42fb800b004e 0x8045048a26806f 0x227c452824909f2) (w 0x21e43f48899113a 0x1b8402286a9105a 0xee39e88fd19ea 0x139412186730285)) (q (w 0x173c01680750402 0x20bc41a88291076 0x33d4370803b0056 0x842015c73d0e2a) (w 0x1ef44e682011412 0x1ec43e187c70f9e 0x1b84002802b0f6e 0xdc39e88fd19ea)))) (q (q (q (w 0x17f40058027000e 0xc065400581aa 0x1c289804f0322 0xe0028477000a) (w 0x78a005c04f0009 0xfa455080750202 0x1cf438a85eb10ee 0x542013c0cf002e)) (q (w 0x21fc1f484e70896 0x1cfc36386e1004e 0x33d43888d51003e 0x4145fc801f845a) (w 0x346427340278bee 0x9c09a801f1102 0x3546a88cf50dc2 0x1d4080816e803f))) (q (q (w 0x21dc1f482631b52 0x1b8444588911112 0x1efc39e871519ea 0x9e06580170bd6) (w 0xae0948125037d 0x7c0208c03004d 0x2c0018005000e 0x110a001c00508ee)) (q (w 0xa002c8e50a36 0x130c2754007851e 0x5f4498827a8017 0x7e0c181f305fa) (w 0x48c02980a5019d 0x9e003800304b6 0x222443b800b0f3d 0xb639f86db1122))))) (q (q (q (q (w 0x484065818d032a 0x13c045803f01fe 0x540038003004e 0x1f22001c003000e) (w 0x20da003c7c70142 0x1f2a00ac8350072 0x283c3c64007800e 0xba013ca1d0f9e)) (q (w 0x64537403786aa 0x45c08886d08033 0x17a40a080028073 0x4440df40038006) (w 0x197c001403b822e 0xf61aa813b1aaa 0x1b3201fc6cd0005 0x15c42b185590412))) (q (q (w 0x1060018cf50e22 0x47c18d80851065 0x1c4414380ad1b9e 0x11e39e867719ea) (w 0x57c367803d0081 0x15ca020c0d50006 0x10401e857104ae 0x352448e83b8807b)) (q (w 0x181c6068041850e 0x7a439e803f0cee 0x3ea01fc0030a26 0x173c3628155087e) (w 0x280c31681b900e6 0x35241b7836b023e 0x197c0568047050e 0x1cf433b8cf50e22)))) (q (q (q (w 0x57c36684310d9e 0x145c0fc803f01aa 0x854001854b01e6 0x12654d86ce807f) (w 0xfc06a8007002a 0x1e01e82150006 0x197a01ec0470d9d 0x35400380030022)) (q (w 0x461568136800f 0x90c01fc66b036d 0x227408981b8808f 0x7a4537836f00a3) (w 0x247402081c11182 0x1a7c06e8b3716d2 0x47c03c8dcf062a 0x2b467a8711050e))) (q (q (w 0x6da020c73d0cee 0x19b45328aa506de 0xf84080824f02aa 0x7a43e888a11562) (w 0x152c606807900e6 0x1fec03687651196 0x1cf433b88af0f96 0x2fa40ad846080a7)) (q (w 0x33d4552869f04fe 0x15c41aa85130006 0x2cd202ac0070af6 0x55202ec00304da) (w 0x2994030c9450572 0x86a031c7f71156 0x247403182b50a16 0x259c6b0873d0cee)))))) (q (q (q (q (q (w 0x9ac59a40638e76 0x3d2031c06300cb 0x229c4a28b350572 0x1746b080630fe6) (w 0xc39d89670bee 0x2a94053839280bb 0x158c209857106aa 0x1a7c2fb84870296)) (q (w 0x28a4414406799ea 0x9bc29283bb00fe 0x20d4036874f00ce 0x1743ea88330f26) (w 0x176001873d11fa 0xc141aa82150021 0xb5c4e681d900ce 0x1f1c3db87c9143a))) (q (q (w 0x1cec4b3805d0f62 0x46001800700aa 0xc24039857713b9 0x22dc18d8b351ac2) (w 0x76439d89671006 0x92401b894480ab 0x1a7c39d896703b2 0xc2201bc00319ea)) (q (w 0x358459a89dd0aee 0x259c686887b0fc2 0x19e039807f0e76 0x7e4012c0250be9) (w 0x329c2e7831b0492 0xdc3f988a71182 0x164c67a869f0e42 0x144c00382670022)))) (q (q (q (w 0x1c840128248806f 0x402012c31b0d3e 0x117c416844107c2 0x1e446880af0cc2) (w 0x1edc41d806d0e9e 0xc01b87d5105e 0x46201bc011000e 0x86c10f821701fa)) (q (w 0x22dc46384f91412 0x358439e88fd1006 0x1a639d896703b2 0xc6c057850b0be9) (w 0x27cc67a8721013a 0x6ac03c85cf0e76 0x1a418d8309060a 0x1a60ec873b12ce))) (q (q (w 0x173c59a82830049 0x1a43f988a71182 0x1ae0018cf50b26 0x6c2b6804b0865) (w 0x612025c4870296 0x358415c804b003a 0x76450487310b76 0x28cc3e487cf139a)) (q (w 0x1ac3d887c30f8e 0x27cc4b3873d11fa 0x1cb200ec0030e76 0x417582dd0aea) (w 0x16ec051807900e6 0x7f441d87930b9e 0x743ea882f0f6e 0xc01b873b13e6))))) (q (q (q (q (w 0x3a2000c011000e 0x1984221844708be 0x60708000800f 0x17dc2a5803d0005) (w 0xde10a825e8023 0x10201eca9b1179 0x76402940418a26 0x97c10a8041117a)) (q (w 0x416c85130022 0x11c6a440118006 0xa1c59b89230632 0x1f1c3e581d90083) (w 0xb6400887b10f86 0x19dc67a869f0002 0x462a580030e7a 0x20bc3ea85f70099))) (q (q (w 0x352408081da808f 0x2ac41b7821507c2 0x20b4023883b04be 0x23444ea86610fa2) (w 0x20dc59b892300e6 0x4441788330f6e 0x416c85130a96 0x19dc67a87110d3e)) (q (w 0x452008c0030e7a 0x47c08c88ff043e 0x2dc6a483890862 0x1b3c49180ad0632) (w 0x1c4434f865f0d9a 0x76439e867719ea 0x22f418d8922808f 0x11e67a869f008e)))) (q (q (q (w 0xae4185809f0b7d 0x14dc6a4801b030a 0x1f244e681d91a3e 0x11c3e187c70f96) (w 0x1cf447e867705b2 0x6e39d89f312ce 0xeec2238c3b0295 0x16d4543814904de)) (q (w 0x2344023c73d11fa 0x20dc3c98835050e 0xc008801b1066 0x198402840118002) (w 0x7041b7887f02e6 0x1fc31a81d703a2 0xc39f8b69154a 0x229c3f9800105b2))) (q (q (w 0x1ad200dc8c10f8e 0x9b403981550aee 0x29944ee873b12ce 0x416c80030036) (w 0xdc3e388a70fe6 0x118c37b401b8002 0x2f946cd82330b9a 0x3bc4fd857b0106)) (q (w 0x144c001831b0036 0x6e00880010386 0xde654861d000d 0x19a025c0c50d69) (w 0x2dbc29283bb000e 0x2cd414182810096 0xb6403c807300da 0x1b8c0ec80110002))))))))) (q (q (q (q (q (q (q (w 0x259c39e88fd0e7e 0x1e001801b0e76 0x12e6e9845f19c9 0x9c4a280f1005d) (w 0x1a7c0ec8001000e 0x6c39d896719ea 0x9fc06040078006 0x3bc4fd8083042a)) (q (w 0x144c001801b000e 0x6da003c0110002 0x44c0ed801b8ce2 0x13041f084a50202) (w 0x198422f882d0882 0x1e403988d106de 0xb640368aa50e9e 0x1edc41787d50a96))) (q (q (w 0x1cf433b873f0db6 0xda013c83b0006 0x1b43a788d104da 0x44000802704fe) (w 0x23f439f86e30f6e 0xc00388330e7a 0xbe1eb8690804f 0x2f942ed8d9b11a2)) (q (w 0x1c01380ef0af6 0x1e00880010006 0x9e532826d00c1 0x76003801d0021) (w 0x229c3e380271669 0x259c00082d90fe6 0x2872013c0030e76 0x4dc156830500c6)))) (q (q (q (w 0x1cec4b380c1042a 0xde07785f703b2 0x86c15c80210309 0x287447f89450612) (w 0xa0c03187c30f92 0x76400e85f7006e 0x259c00082d9004e 0x600180070e76)) (q (w 0xeec2ab826f11fd 0x117c220844307c2 0x1cf438a88d113aa 0x20d43c987b71066) (w 0xc00880070002 0x51c05a400181aa 0x2643d3854102aa 0xd435686d10056))) (q (q (w 0x1d8422f8b05113a 0x164c2a582d900da 0x229c3f98513075e 0xc03f887f1182) (w 0x92003c00101fe 0x329c0fc8cf50b9e 0x1fcc45388c1000e 0x1e28982670b26)) (q (w 0x1b43a4875d015d 0x6b428480ae8023 0x117c22183bb0e62 0x23f400c80550022) (w 0xc53780c50e7a 0x21ec3f080ae8023 0x640628011110e 0xc03f800714de))))) (q (q (q (q (w 0x1292003c00101fe 0x2d941f087c117de 0x144c00080ff0ac2 0xa1402587468023) (w 0x4410a80c104fe 0xb4a008c7c70006 0x287453283050572 0x1ef403b807d0086)) (q (w 0x1b6c4b38d610022 0x1f1c0ec873f0e76 0xc00387b10f86 0x11040ac882c800f) (w 0x1d3c36d845f160a 0x1fc036873f1052 0xc00387b71076 0x6a003c00101fe))) (q (q (w 0x1b3c0aa836f050e 0x152c02a80ad0cbe 0x29bc062873d0cee 0xf400181d901fe) (w 0x4600180070002 0xa1c06e836f007d 0x1f2c0ec8d61195e 0x1ec43e187c70f9e)) (q (w 0x33d434f854b0022 0x1cec4b3873d0cee 0x2ac2008c003000e 0x7a43e8882d02b2) (w 0x1edc41d88d113aa 0x1c39f86db0022 0x407f85130006 0x12240178382800f)))) (q (q (q (w 0x183c25684210812 0x8dc4aa81610c26 0x4628989fb0af6 0x37418a83010a79) (w 0x22f44918caf050e 0x12200dc7f3114e 0x400180070022 0x25540b08482803b)) (q (w 0x8620f89fb0af6 0x3584020869b0f95 0x1cec34f867712ce 0x1ec42a58cf50e7a) (w 0x743e381d90f86 0x17a00ec0070006 0x20bc3ea85f70a96 0x4441b80031066))) (q (q (w 0x1e00e8001000e 0x1fcc45380af1181 0x1a407f80030032 0x27cc07f8a6f013a) (w 0x400180070e76 0x10340cc8502803b 0x111c02c8bd70066 0x9622286190886)) (q (w 0x10dc2ab826b0085 0x273438a80250f7a 0x1f2447f83bb0e7a 0x400e87c703b2) (w 0x1e9a00ec003000e 0x1b4425284c3024a 0xaa401c83e11282 0x117c35684410886)))))) (q (q (q (q (q (w 0xc43f87610036 0x17dc031401b81fe 0xd404e801b03b2 0x29bc036807f0032) (w 0x19e467a869f01fe 0x27cc39f86db008a 0x86a00cc0030e76 0x1f2400dc1d900ca)) (q (w 0x17dc00c87c70f86 0x1c0018001003a 0x7614380468033 0x10342c683c50075) (w 0x83c221844101de 0x20dc22f805d0552 0x20d44198793003a 0x1fc414806d0e9e))) (q (q (w 0x1edc00380030002 0x1aac29240018032 0x9bc135859f07c2 0x20dc00a8565147a) (w 0x1cec3798cf50e22 0x20cc3c989af0fae 0x1200ac83b106a 0x20a4000801508be)) (q (w 0x20cc036807f0e9e 0x1bcc00c87930f6e 0x50400180070e76 0x2002c5e90003) (w 0x277c00140078bd6 0x2fe40004007800e 0x140274007800e 0x606a8001000e)))) (q (q (q (w 0x7b2002c1b104c9 0x7544e383170896 0x2a640be812702c6 0x982003c00116b6) (w 0x40c0be401586aa 0x1b9c37240198302 0x764ba8977138e 0x9633281b3026d)) (q (w 0x1a013c09b0d91 0x20540b286bf17e6 0x1e0018001004e 0xc00380271125) (w 0x179c6e780d2800f 0x60406180d71576 0x197a013c0010006 0xc02b8005002a))) (q (q (w 0x2a6c40a40158002 0x1afc0cb816501c6 0x6040bd801901d6 0x9200cc73f0dc6) (w 0x197c1aa801904c2 0x40018027002a 0xd2003c0070862 0x1e00080070fa6)) (q (w 0x560b38a9b03d9 0x1b8c12a892509e9 0x114c5f140198e7e 0xa1c6e7832916f2) (w 0xd46b18786804b 0x64012881502d6 0x1c0918121002a 0xa7c003c0010006))))) (q (q (q (q (w 0x56003800116fa 0x1dec5bc85dd04a9 0x1c14f80030bd6 0x24941f140198002) (w 0x220c45787fb1142 0x48409180ff0032 0x1c00a829f002e 0x1c14f82990002)) (q (w 0x1c0c2f1400781aa 0x4132800500b6 0x1df45508784802b 0x26bc3eb87790f06) (w 0x661b88c20802f 0x26f43028563011d 0x2a3c2238c2106e2 0x9667a872b1776))) (q (q (w 0x1600082350009 0x343c58a0f0ed5 0x1cfc3718abb0f6a 0x5a006c0450d52) (w 0x99410a818101ae 0x179c00a80050002 0x281c3bd4005806a 0x16000800502fe)) (q (w 0x1401a87d30001 0x107a00ac29f000b 0x2df400a40178e5e 0x307a002c0050002) (w 0x60200aca8f0e5a 0x9e0008a29092e 0x35c55d832b0e85 0x1c0018001004e)))) (q (q (q (w 0xd40008181000a 0x145be829f000b 0x13ac38740058002 0x1cfc4bb86db0042) (w 0x328434e81a50686 0x58c0ea89c7036a 0x4bc090812701fe 0x6460f40218246)) (q (w 0x13d40068b79002a 0x1b8c2f380111776 0x8409181210e7e 0xd40008007000a) (w 0x1e1400d8782802b 0x2c41a40198efe 0x2e4148795105a 0xa200cc5f70031))) (q (q (w 0x8142c181c305d2 0x2fa41aa8071040e 0x114354801916f2 0x96409381c701ca) (w 0x1cfc36d800b0042 0x2e07f81230242 0x35c40128b790019 0x1b6c010800b1776)) (q (w 0x3fc09181210e7e 0xc00a8141006a 0x2e0008005000e 0x1dec44b8b790049) (w 0xc00b829f0bd6 0x140918121000e 0x2a006c00b0002 0x3fc006802d0bd6))))))) (q (q (q (q (w 0x400281230242 0x25dc008870e8017 0x179c65383430036 0x6ec0df81bd034a) (w 0xc0b381d50d3a 0x4bc09380ff000e 0x13d2001c001000a 0x111c37180111776)) (q (w 0x1114221873f081a 0xc2f383cd0c32 0x140918121024e 0x17ac003800b0002) (w 0x257a003c0350007 0x2c00180070062 0x40028127025e 0x11dc000c001003e))) (q (q (w 0xd400082388007 0xe00480018006 0x2002c3a50001 0x3c00040078742) (w 0x2e00980008013 0x2006c3a30001 0x2184000400f8fba 0xc00580a88023)) (q (w 0x368400040138012 0x741158ca0802b 0x61c5474017951e 0x12ec4c3811b097a) (w 0x4004800b0006 0x190200cc005001a 0x5cc08082c50aee 0xfa406a8a8f0046)))) (q (q (q (w 0x1d403d801910ba 0x215c225873f0c6a 0x9c443587bb0dca 0x4008800f002a) (w 0x3e00580030012 0x1b8c225823d002d 0x215c372800f0e7e 0x2c00180090026)) (q (w 0x35400680050002 0x3e045885a800b 0x1bc6d0812b1b81 0x4c00288570f76) (w 0x1dda002c0030002 0x324c00080050426 0x3c00580030012 0x1c2228001000a))) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h7 h31 h32 h44 h48 h55 h59 h60 h61 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),Z1892,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u7 Z323 7),Z4109,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u32 Z1184 32),Z2116,Z3560⟩,⟨Z619,Z1349,Z2537,Z3803⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1546,Z2787,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u98 Z1936 98),Z3320⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,(R Z2297 u61 61),Z3615⟩,⟨Z647,(R u60 (R u32 Z1412 32) 60),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 (R u65 Z1689 65) 98),(R (R Z2884 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4053,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3424⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1260,(R u48 Z2332 48),Z3663⟩,⟨Z669,Z1478,Z2680,Z3886⟩,⟨(R u82 Z906 82),(R (R Z1770 u36 36) u43 43),(R u123 Z2941 123),Z3971⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,(R u82 Z1120 82),Z2053,Z3496⟩,⟨Z551,(R u18 Z1302 18),(R Z2377 u112 112),Z3758⟩,⟨Z720,Z1507,(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z940,Z1852,(R u127 (R u123 Z3055 123) 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1000 82),Z1900,Z3221⟩,⟨⟨Z395,(R Z4114 u43 43),Z395,Z395⟩,(R u32 Z1196 32),(R u98 Z2160 98),Z3575⟩,⟨Z626,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u32 Z785 32),(R u32 Z1617 32),Z2800,(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u98 Z1943 98),Z3325⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),Z2307,Z3619⟩,⟨Z652,(R (R Z1443 u96 96) u124 124),Z2630,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1088 18),(R u48 Z2013 48),Z3452⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4162,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,Z1268,Z2339,Z3690⟩,⟨Z701,(R Z1494 u95 95),(R Z2697 u124 124),Z3898⟩,⟨(R u82 Z912 82),Z1781,(R u123 Z2953 123),Z3976⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4093,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1130,Z2064,Z3506⟩,⟨Z560,(R u82 Z1322 82),(R u63 (R u48 Z2392 48) 63),Z3765⟩,⟨Z724,(R u32 Z1512 32),Z2757,Z3917⟩,⟨Z950,Z1866,(R u127 (R u123 Z3062 123) 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z402 u71 71),(R Z4119 u43 43),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u32 Z1202 32),(R u123 Z2210 123),Z3591⟩,⟨Z632,(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u48 Z792 48),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2805,Z3942⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4043,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1063,Z1958,Z3333⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z657,Z1452,(R u123 Z2640 123),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2920,Z3961⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),(R u48 Z2026 48),Z3463⟩,⟨Z542,Z1280,(R Z2354 u42 42),Z3704⟩,⟨Z706,(R Z1498 u125 125),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z922,Z1795,(R u60 Z2969 60),Z3981⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4097,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1151 u31 31) u55 55),Z2091,Z3524⟩,⟨Z594,(R u82 Z1329 82),(R u48 (R u44 Z2448 44) 48),Z3786⟩,⟨(R u7 Z735 7),(R u32 Z1516 32),Z2767,(R Z3922 u12 12)⟩,⟨Z962,Z1874,(R u60 (R u44 Z3087 44) 60),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u34 Z1918 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1214,(R (R Z2218 u108 108) u111 111),Z3596⟩,⟨Z638,(R u32 Z1399 32),Z2594,Z3835⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),Z2878,Z3947⟩⟩,⟨⟨⟨Z184,Z4047,Z184,Z184⟩,Z1070,(R Z1979 u55 55),Z3341⟩,⟨⟨Z489,Z4152,Z489,Z489⟩,Z1251,(R Z2327 u125 125),Z3642⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),(R u60 Z2656 60),Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2933 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4081 u43 43),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2041,Z3489⟩,⟨Z546,Z1288,Z2364,Z3738⟩,⟨Z715,(R u32 Z1502 32),Z2736,(R Z3907 u43 43)⟩,⟨Z935,(R u98 Z1829 98),Z2998,Z3985⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4104,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2103,Z3543⟩,⟨(R Z615 u108 108),Z1337,Z2499,Z3794⟩,⟨(R (R Z772 u71 71) u111 111),Z1534,Z2779,(R Z3928 u12 12)⟩,⟨Z970,Z1881,Z3194,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),Z1893,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,(R u32 Z1187 32),(R u98 Z2148 98),Z3561⟩,⟨Z621,Z1355,Z2538,Z3805⟩,⟨Z777,(R Z1547 u96 96),Z2788,(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,(R u98 Z1937 98),Z3321⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1229 u96 96),(R Z2299 u61 61),Z3616⟩,⟨Z648,Z1423,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 (R u65 Z1692 65) 98),Z2898,Z3953⟩⟩,⟨⟨⟨Z194,(R Z4054 u43 43),Z194,Z194⟩,(R u18 Z1081 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3428⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1262,(R u48 Z2333 48),Z3665⟩,⟨Z671,Z1479,Z2692,(R Z3895 u12 12)⟩,⟨(R u82 Z907 82),Z1777,(R u123 Z2942 123),Z3973⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,(R u82 Z1121 82),Z2056,Z3498⟩,⟨Z555,(R u18 Z1306 18),(R Z2381 u112 112),Z3762⟩,⟨Z721,Z1508,Z2753,Z3913⟩,⟨Z941,Z1854,(R u127 (R u123 Z3056 123) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z1901,Z3223⟩,⟨⟨Z399,(R Z4116 u43 43),Z399,Z399⟩,(R u32 Z1197 32),(R u98 Z2161 98),Z3577⟩,⟨Z628,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u48 Z786 48),(R u32 Z1618 32),Z2801,(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4039 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R u98 Z1944 98),Z3327⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u96 96),Z2309,Z3620⟩,⟨Z653,(R (R Z1445 u96 96) u124 124),(R u123 Z2634 123),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1089 18),(R u48 Z2019 48),Z3456⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4164,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,Z1273,(R u48 Z2343 48),Z3692⟩,⟨Z702,(R (R Z1495 u95 95) u125 125),Z2700,Z3899⟩,⟨(R u82 Z914 82),Z1789,(R Z2963 u125 125),Z3977⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),Z2083,Z3517⟩,⟨Z562,(R u82 Z1323 82),(R u63 Z2396 63),Z3773⟩,⟨Z725,(R u32 Z1513 32),Z2761,(R Z3918 u12 12)⟩,⟨Z951,Z1867,(R u127 (R u123 Z3063 123) 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z403 u71 71),(R Z4120 u43 43),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1205,Z2211,Z3593⟩,⟨Z633,Z1394,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2859,Z3943⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1064,Z1959,Z3335⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1242,(R Z2324 u111 111),Z3637⟩,⟨Z658,Z1453,Z2647,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2921,Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4064,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),(R u48 Z2031 48),Z3465⟩,⟨Z543,Z1283,Z2361,Z3706⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨Z924,Z1796,(R u60 Z2978 60),Z3982⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4098,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1156,Z2094,Z3525⟩,⟨Z612,(R u82 Z1331 82),(R u48 Z2450 48),Z3787⟩,⟨(R Z747 u31 31),Z1525,Z2768,(R Z3923 u12 12)⟩,⟨Z965,Z1875,(R u60 (R u44 Z3091 44) 60),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u34 Z1922 34),Z3317⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,Z2276,Z3602⟩,⟨Z643,(R u60 (R u32 Z1401 32) 60),Z2597,Z3837⟩,⟨Z808,(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨Z185,Z4049,Z185,Z185⟩,Z1072,Z1985,Z3384⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,Z1254,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),(R u60 Z2665 60),Z3883⟩,⟨(R u82 Z901 82),Z1746,(R (R Z2934 u59 59) u61 61),Z3968⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4082 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),Z2043,Z3491⟩,⟨Z547,(R u18 Z1290 18),Z2365,Z3739⟩,⟨Z716,(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z936,(R u98 Z1837 98),Z3010,Z3986⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4106,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2112,Z3546⟩,⟨(R Z616 u108 108),Z1341,Z2511,Z3799⟩,⟨(R (R Z773 u95 95) u111 111),Z1535,Z2781,(R (R Z3929 u12 12) u43 43)⟩,⟨(R u18 Z971 18),Z1886,Z3195,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z1894,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u7 Z363 7),Z4111,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u32 Z1190 32),(R u98 Z2151 98),Z3572⟩,⟨Z622,(R (R Z1363 u31 31) u59 59),Z2539,Z3806⟩,⟨(R u32 Z780 32),(R Z1548 u96 96),Z2793,(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1046,(R u98 Z1938 98),Z3323⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u96 96),(R Z2300 u61 61),Z3617⟩,⟨Z650,Z1428,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨Z830,(R u98 (R u65 Z1694 65) 98),Z2901,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1083 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3445⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,Z1264,Z2337,Z3670⟩,⟨Z694,Z1481,(R Z2694 u124 124),Z3896⟩,⟨(R u82 Z909 82),Z1779,Z2948,Z3974⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,(R Z2058 u112 112),Z3500⟩,⟨Z556,(R u82 Z1316 82),(R u63 (R u48 Z2385 48) 63),Z3763⟩,⟨Z722,Z1509,Z2755,Z3914⟩,⟨Z948,Z1855,(R u127 (R u123 Z3057 123) 127),(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4021,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),Z1903,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z400 u71 71),(R Z4117 u43 43),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u32 Z1199 32),(R u98 Z2163 98),Z3579⟩,⟨Z630,Z1381,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u48 (R u32 Z787 32) 48),(R u32 Z1620 32),Z2802,Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,(R u98 Z1948 98),Z3328⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2311,Z3632⟩,⟨Z654,(R (R Z1446 u96 96) u124 124),(R u123 Z2635 123),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),(R (R Z2910 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R u48 Z2020 48),Z3460⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,Z1274,(R u48 Z2344 48),Z3697⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),Z2706,Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,Z2965,Z3978⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4095,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1135 7),(R (R Z2086 u42 42) u43 43),Z3521⟩,⟨Z564,(R u82 Z1325 82),(R u63 Z2398 63),Z3774⟩,⟨(R u7 Z726 7),(R u32 Z1514 32),Z2762,(R Z3919 u12 12)⟩,⟨Z960,Z1868,(R (R u123 Z3068 123) u124 124),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4026,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1023,(R u34 Z1916 34),(R Z3228 u125 125)⟩,⟨⟨(R Z404 u71 71),(R Z4121 u43 43),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1211,(R u123 Z2212 123),Z3594⟩,⟨Z634,(R u32 Z1395 32),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2872,Z3944⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,Z1065,(R u7 Z1962 7),Z3337⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1247,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z659,Z1455,(R u60 Z2652 60),Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2922,Z3963⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),(R Z2034 u36 36),Z3467⟩,⟨Z544,Z1285,Z2362,Z3733⟩,⟨Z710,Z1500,(R (R Z2724 u55 55) u61 61),Z3905⟩,⟨Z926,(R u98 Z1826 98),(R Z2990 u42 42),Z3983⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1176 u71 71) u95 95),Z2096,Z3536⟩,⟨(R Z613 u108 108),(R u82 Z1332 82),(R (R u48 Z2459 48) u64 64),Z3789⟩,⟨Z751,Z1532,Z2776,(R Z3924 u12 12)⟩,⟨Z966,Z1877,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,(R u34 Z1924 34),Z3318⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2281,Z3613⟩,⟨Z645,(R u60 Z1403 60),Z2598,Z3849⟩,⟨Z814,(R u34 (R u1 Z1668 1) 34),(R (R Z2881 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,Z1074,(R (R Z2005 u111 111) u119 119),Z3385⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1256,Z2329,Z3651⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),(R Z2670 u36 36),Z3884⟩,⟨(R u82 Z902 82),Z1765,(R (R Z2935 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4084,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1115 82),Z2044,Z3493⟩,⟨Z548,(R u18 Z1293 18),Z2374,Z3745⟩,⟨Z718,(R u32 Z1504 32),(R (R Z2748 u119 119) u125 125),Z3910⟩,⟨Z937,(R u98 Z1838 98),(R Z3013 u124 124),Z3990⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4107,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2114,Z3553⟩,⟨(R Z617 u108 108),Z1343,Z2512,Z3800⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1536,Z2782,(R Z3930 u12 12)⟩,⟨(R u18 Z972 18),Z1887,Z3197,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),Z1898,Z3220⟩,⟨⟨Z391,Z4113,Z391,Z391⟩,(R u32 Z1191 32),(R u98 Z2152 98),Z3574⟩,⟨Z624,(R (R Z1364 u31 31) u59 59),Z2541,Z3810⟩,⟨(R u48 Z781 48),(R Z1552 u96 96),Z2794,(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u98 Z1942 98),Z3324⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1232 u96 96),(R Z2302 u61 61),Z3618⟩,⟨Z651,(R (R Z1442 u96 96) u124 124),(R u123 Z2629 123),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4057,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1087 18),Z2011,Z3451⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,Z1267,Z2338,Z3686⟩,⟨Z695,Z1490,Z2696,Z3897⟩,⟨(R u82 Z910 82),Z1780,(R u123 Z2952 123),Z3975⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,(R Z2063 u112 112),Z3505⟩,⟨Z557,(R u82 Z1319 82),(R u63 (R u48 Z2390 48) 63),Z3764⟩,⟨Z723,Z1510,Z2756,Z3915⟩,⟨Z949,Z1860,(R u127 (R u123 Z3061 123) 127),(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4022,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z401 u71 71),(R Z4118 u43 43),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u32 Z1200 32),(R Z2166 u108 108),Z3589⟩,⟨Z631,(R u123 Z1382 123),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),Z2804,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R u98 Z1950 98),Z3331⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2320,Z3633⟩,⟨Z656,Z1447,Z2636,Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2912,Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),(R u48 Z2025 48),Z3462⟩,⟨Z541,Z1277,(R u48 Z2345 48),Z3703⟩,⟨Z704,(R (R Z1497 u95 95) u125 125),Z2707,Z3901⟩,⟨Z917,Z1791,(R u60 Z2966 60),Z3980⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4096,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u7 Z1141 7),(R (R Z2088 u42 42) u43 43),Z3522⟩,⟨Z593,(R u82 Z1328 82),(R u48 (R u44 Z2446 44) 48),Z3784⟩,⟨(R u7 Z729 7),(R u32 Z1515 32),Z2763,(R Z3921 u12 12)⟩,⟨Z961,Z1872,(R u60 (R u44 Z3085 44) 60),Z4003⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1027,(R u34 Z1917 34),(R Z3229 u128 128)⟩,⟨⟨Z405,(R Z4123 u43 43),Z405,Z405⟩,Z1212,(R u123 Z2216 123),Z3595⟩,⟨Z637,(R u60 Z1398 60),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨Z804,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2875,Z3945⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,Z1069,(R u7 Z1971 7),Z3339⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,Z1248,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z660,Z1464,Z2654,Z3881⟩,⟨(R u18 Z890 18),(R u98 Z1742 98),Z2932,Z3964⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4080,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2040,Z3488⟩,⟨Z545,Z1287,Z2363,Z3735⟩,⟨Z713,(R u32 Z1501 32),(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z934,(R u98 Z1828 98),Z2997,Z3984⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4103 u43 43),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1177 u95 95) u119 119),Z2102,Z3540⟩,⟨(R Z614 u108 108),(R u82 Z1334 82),Z2488,Z3793⟩,⟨(R (R Z771 u71 71) u95 95),Z1533,Z2778,(R Z3927 u12 12)⟩,⟨Z967,Z1880,Z3177,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u98 Z1932 98),Z3319⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,Z2285,Z3614⟩,⟨Z646,(R u60 (R u32 Z1407 32) 60),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),(R Z3950 u43 43)⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,Z1075,(R (R Z2006 u71 71) u111 111),Z3422⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1259,(R u48 Z2331 48),Z3661⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),Z2679,Z3885⟩,⟨(R u82 Z903 82),(R (R Z1768 u36 36) u43 43),(R (R Z2938 u59 59) u61 61),(R Z3970 u43 43)⟩⟩,⟨⟨⟨Z275,Z4088,Z275,Z275⟩,(R u82 Z1119 82),Z2047,Z3495⟩,⟨Z550,(R u18 Z1299 18),Z2375,Z3756⟩,⟨Z719,Z1506,(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨Z938,(R Z1850 u108 108),(R Z3015 u124 124),Z3992⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4108,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1182,Z2115,Z3559⟩,⟨Z618,Z1344,Z2513,Z3801⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1545,Z2783,(R Z3932 u12 12)⟩,⟨(R u18 Z981 18),Z1888,(R (R Z3198 u61 61) u64 64),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
