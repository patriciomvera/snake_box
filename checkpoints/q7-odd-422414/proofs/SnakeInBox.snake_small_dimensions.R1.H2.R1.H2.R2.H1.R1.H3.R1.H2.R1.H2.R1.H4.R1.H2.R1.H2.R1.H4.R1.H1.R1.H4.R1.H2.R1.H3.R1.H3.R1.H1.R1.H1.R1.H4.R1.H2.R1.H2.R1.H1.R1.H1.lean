import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (lf 1417385) (lf 113813212455051) (lf 1941613)) (node (node (lf 5301739535) (lf 133051376877596) (lf 5301739535) (lf 5301739535)) (lf 15906250925) (lf 132505178595473) (lf 136905641320661)) (node (node (lf 47832446984211) (lf 15704997994) (lf 47832446984211) (lf 47832446984211)) (lf 12282290327) (lf 66526426882121) (lf 3244301)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 614467) (lf 1585318752055656528) (lf 3244363))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 6241787981) (lf 139104396091597)) (node (node (lf 711647915559436422) (lf 133051511095326) (lf 711647915559436422) (lf 711647915559436422)) (lf 63225610018867) (lf 133605092925651) (lf 66527500640313)) (node (node (lf 118209782145171) (lf 13825253454) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 121510733439179) (lf 3195173)) (node (lf 8117414157133615890572) (lf 1630279) (lf 57731273482279) (lf 3211609))) (node (node (node (lf 110511187435657) (lf 131951059927056) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 44535523139599) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 15435874339) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 6241820755) (lf 68726792364093)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (lf 103916399583387) (lf 8389369941) (lf 3162419)) (node (lf 2214846493) (lf 118211393151111) (lf 66527500754985) (lf 3309923))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 5436465229) (lf 16376553682)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 3162371)) (node (node (lf 87421711769739) (lf 16242221170) (lf 87421711769739) (lf 87421711769739)) (lf 139100906021037) (lf 1135028616763637916) (lf 3408193)) (node (lf 88521357598865) (lf 13490512009) (lf 8855486620552901755048) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 2080497671) (lf 10940039198) (lf 2080497671) (lf 2080497671)) (lf 2886000655) (lf 1080978823225868432) (lf 134706483601589)) (node (node (lf 47832446984199) (lf 16912957564) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136309) (lf 8120901705) (lf 3522833)) (node (lf 86322065875085) (lf 630851) (lf 63229100089443) (lf 3490127))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 1035927981128999074) (lf 14832738507) (lf 9298240007368016167084)) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 133604958691475) (lf 1693419987324829752)) (node (node (lf 6715326495144419672198) (lf 131955220676686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 120960977617098) (lf 3326245)) (node (lf 17044242358287) (lf 47834057990151) (lf 1612345848116068390) (lf 3490139))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 12322848423588720623630) (lf 132506990739632)) (node (node (lf 3422740499) (lf 16107044899) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 828746454143238280) (lf 128657491050586) (lf 828746454143238280) (lf 828746454143238280)) (lf 846779546229620890) (lf 8389369885) (lf 3359031)) (node (lf 2214846489) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 3457383))) (node (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1053944578863022218) (lf 7583965263) (lf 16309174450)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 118211661586583) (lf 3260675)) (node (node (lf 120407060603027) (lf 16913309820) (lf 120407060603027) (lf 120407060603027)) (lf 851282596235411612) (lf 778319) (lf 3522881)) (node (lf 319523) (lf 1044949476249747592) (lf 59930565173323) (lf 3457393)))) (node (node (node (node (lf 89070240874630) (lf 3391869) (lf 89070240874630) (lf 89070240874630)) (lf 3691323431) (lf 1053962173398221003) (lf 110016824868412175078228012)) (node (node (lf 81605370651179753903570950) (lf 113260301500446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 166029074677774) (lf 63228026200147) (lf 139104664330421)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 1794139) (lf 3391773)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 827491) (lf 3162451))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 15906513101) (lf 1974385)) (node (node (lf 97316511015053) (lf 13825064995) (lf 97316511015053) (lf 97316511015053)) (lf 133603213631667) (lf 133605361344659) (lf 16712106168)) (node (node (lf 7896026205551489900678) (lf 119861129461846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1116994424628740264) (lf 120410617757850) (lf 3244331)) (node (lf 10551960965571011592206) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 114912858267791) (lf 1990771)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 16443482325) (lf 139104127525053)) (node (node (lf 17044376608787) (lf 138553095848026) (lf 17044376608787) (lf 17044376608787)) (lf 4094009373) (lf 139103053766861) (lf 3506487)) (node (lf 2214830105) (lf 5973286983) (lf 132506789404841) (lf 3309929))) (node (node (node (lf 112710479093899) (lf 12483526684) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 5436448785) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 138550679928886) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 118211594469526) (lf 3350935)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 1499295) (lf 6376087583) (lf 3227973)) (node (lf 1368227) (lf 58829979639883) (lf 1630362445917470762) (lf 3359091)))) (node (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (lf 6912663591) (lf 1679437) (lf 132507057873069)) (node (node (lf 113809185431687) (lf 15369224222) (lf 113809185431687) (lf 113809185431687)) (lf 131953275011240) (lf 63228026183699) (lf 9298276040562678857908)) (node (node (lf 100615582834823) (lf 16643981379) (lf 100615582834823) (lf 100615582834823)) (lf 3825541145) (lf 12765570287955625001034) (lf 3473695)) (node (lf 8117288054694580748428) (lf 1745101) (lf 1908965) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 9664503824) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 15906480269) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 14630469667) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8929061901273753084066) (lf 1089990970819895442) (lf 2072701)) (node (node (lf 48932092846103) (lf 128657222615126) (lf 48932092846103) (lf 48932092846103)) (lf 12685107371) (lf 8389369947) (lf 3440943)) (node (lf 10671579287) (lf 127008023060679) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 10994736873683535806474) (lf 114363102478478) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 12483739702) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 1761367) (lf 139104060407996)) (node (node (lf 50029859659787) (lf 15705350250) (lf 50029859659787) (lf 50029859659787)) (lf 11658900734476825231388) (lf 139103053652125) (lf 3277117)) (node (lf 2214797329) (lf 7047159881) (lf 136905372803241) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 15369207836) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 132505178595533) (lf 112434528969722038816768052)) (node (node (lf 47830836387863) (lf 14631256154) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957911) (lf 66526426882133) (lf 3547567)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 175925887434784) (lf 6241853521) (lf 3211591)) (node (lf 10773348927599370633250) (lf 99740291179273090748661770) (lf 15839617226) (lf 3277173))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3424633) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 2080497675) (lf 136349911810076) (lf 2080497675) (lf 2080497675)) (lf 15906349229) (lf 132505178579089) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 16107651184) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 66526426882073) (lf 3326221)) (node (node (lf 51129237069837) (lf 136355683172466) (lf 51129237069837) (lf 51129237069837)) (lf 680003) (lf 1585318752055656480) (lf 3342667))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 7315529805) (lf 139104396091565)) (node (node (lf 927820697673220230) (lf 136350046027806) (lf 927820697673220230) (lf 927820697673220230)) (lf 63225610002451) (lf 118211795902611) (lf 1693419988130267224)) (node (node (lf 118208171532423) (lf 15369617486) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297269) (lf 121510733439131) (lf 3227941)) (node (lf 1302559) (lf 47834058006599) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 133050571571216) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 44535523106831) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 15436374118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 7852433491) (lf 1711436585663037532)) (node (node (lf 6789122479188201341064) (lf 14630559834) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824091) (lf 6241820701) (lf 3277107)) (node (lf 2214846493) (lf 127007486173319) (lf 66528037642313) (lf 3342691))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 837764100167843978) (lf 62127843434573) (lf 16376553650)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 12617996333166656897046) (lf 3187075)) (node (node (lf 102815008792731) (lf 16643981413) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 1135028616360984732) (lf 3440961)) (node (lf 88521223381137) (lf 15638077641) (lf 9150634525732254580904) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (lf 1876149) (lf 120410416439435) (lf 68727060930637)) (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (lf 20267221030) (lf 1728595) (lf 139104933028053)) (node (node (lf 84023517546404981246148614) (lf 13825065027) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655849) (lf 5973286937) (lf 3211543)) (node (lf 103914386186389) (lf 630857) (lf 106993846205060452603936802) (lf 3539279))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 1035920284480454790) (lf 15906480331) (lf 8855504637150434525356)) (node (node (lf 10035389081661512728588) (lf 1523747) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 102816485367955) (lf 133605361377491) (lf 136905641238713)) (node (node (lf 7895918115861830975622) (lf 133054732320846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280857) (lf 990912328639266970) (lf 3162407)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 1812045835) (lf 86871619387416) (lf 1812045835) (lf 1812045835)) (lf 12416524425) (lf 12322848423588720590862) (lf 132506990543024)) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 14832804051) (lf 139104664527069)) (node (node (lf 828750302635278472) (lf 131956025983066) (lf 828750302635278472) (lf 828750302635278472)) (lf 1548349) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 2214846481) (lf 1035945575462789254) (lf 108807751488355205353373736) (lf 3506535))) (node (node (node (lf 9887797121271134789642) (lf 86871887822876) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1417261) (lf 5436465169) (lf 2007157)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 14430126278) (lf 3285391)) (node (node (lf 102814874558603) (lf 128658296356966) (lf 102814874558603) (lf 102814874558603)) (lf 1135011022429913260) (lf 778271) (lf 3547567)) (node (lf 352291) (lf 1663051) (lf 59930564976683) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 6912548903) (lf 981897982156300426) (lf 110016824881924623227781164)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 63228026216531) (lf 9298276040563618513076)) (node (node (lf 87421443301511) (lf 15704342595) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136281) (lf 51133398278171) (lf 3359007)) (node (lf 121506572181645) (lf 1679561) (lf 860261) (lf 3277139))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 2751782921) (lf 14027432077) (lf 62129722695761)) (node (node (lf 114908697059469) (lf 13825761358) (lf 114908697059469) (lf 114908697059469)) (lf 133602945163411) (lf 1089990970954121427) (lf 136905574121656)) (node (node (lf 7896026205551422750854) (lf 14362124374) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1116994424628740248) (lf 1810525) (lf 3309867)) (node (lf 10805829787) (lf 118211393167559) (lf 127558852591782) (lf 3408225))) (node (node (node (lf 2885902347) (lf 12483493912) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 113813078204559) (lf 64329148424243)) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 14832803989) (lf 139104597410012)) (node (node (lf 17044376608779) (lf 15435874405) (lf 17044376608779) (lf 17044376608779)) (lf 8389107757) (lf 121510733389981) (lf 3522871)) (node (lf 2214830105) (lf 7047028807) (lf 136904835915977) (lf 3342697))) (node (node (node (lf 112711552835723) (lf 113260167282716) (lf 112711552835723) (lf 112711552835723)) (lf 7315234829) (lf 7583965257) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 1523779) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 14430027926) (lf 3449251)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 12483739806) (lf 6376054863) (lf 3293509)) (node (lf 1400995) (lf 50033081278475) (lf 1630362445917274154) (lf 3391859)))) (node (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (lf 6912532487) (lf 5436448843) (lf 139104127639757)) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (lf 131953275011216) (lf 102158438002440724053245970) (lf 2039929)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 8120639529) (lf 12765570287955625000986) (lf 3490079)) (node (lf 8117414157133615939732) (lf 1876173) (lf 1941733) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 15369109520) (lf 92919001325703) (lf 92919001325703)) (lf 7046766601) (lf 8707854109071898132620) (lf 202317723697232)) (node (node (lf 7674566190327676371080) (lf 14631067738) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929043885775664726162) (lf 1089990970954113170) (lf 68727329366109)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 12685107355) (lf 6241869853) (lf 3457327)) (node (lf 10671546511) (lf 118210990497927) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 114363102445710) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 48934106587207) (lf 1139544861982818492)) (node (node (lf 10404098780955983101962) (lf 16107044965) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 103916399665309) (lf 1135028616763703500) (lf 3309885)) (node (lf 270361) (lf 5973286921) (lf 132506789159081) (lf 3178861))) (node (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 114912858316945) (lf 112434676543674628493180980)) (node (node (lf 47832447000599) (lf 1523813) (lf 47832447000599) (lf 47832447000599)) (lf 12416639143) (lf 5973401673) (lf 3383707)) (node (node (lf 120409073868939) (lf 138554169589866) (lf 120409073868939) (lf 120409073868939)) (lf 21475328032) (lf 6241853473) (lf 3293511)) (node (lf 1384611) (lf 99740291233316286277107722) (lf 15839617194) (lf 3309941))))) (node (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 120410282221707) (lf 62129722712141)) (node (node (lf 43432789794827) (lf 138548935098396) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 132505178546321) (lf 139104664576213)) (node (node (lf 47830836371463) (lf 16241868914) (lf 47830836371463) (lf 47830836371463)) (lf 1515577) (lf 8120901717) (lf 3211535)) (node (node (lf 51131384569883) (lf 138554706460786) (lf 51131384569883) (lf 51131384569883)) (lf 811075) (lf 1585318752055590944) (lf 3359055))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 7315628109) (lf 132507057627309)) (node (node (lf 927828394321764490) (lf 138549069316126) (lf 927828394321764490) (lf 927828394321764490)) (lf 11289650596080848748562) (lf 133605361361107) (lf 1693419988130267192)) (node (node (lf 118209782210711) (lf 126457662455886) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 121510733373595) (lf 3260709)) (node (lf 18144022454287) (lf 56630687899719) (lf 1612345848116297798) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 136349106503696) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416589993) (lf 43435743043599) (lf 132506789224625)) (node (node (lf 1204243) (lf 15704342563) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 6241853525) (lf 1711436585663037500)) (node (node (lf 720660063086346376) (lf 15369715802) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550758555) (lf 8389369933) (lf 3309875)) (node (lf 18144022437905) (lf 127008023044231) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204834) (lf 5436465225) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 15369420854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 120407194837147) (lf 16644874360) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971869) (lf 778331) (lf 3473729)) (node (lf 88521290514576) (lf 14027399305) (lf 9150666052578913616040) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (lf 1026919682631073954) (lf 129206509461643) (lf 68727060930605)) (node (node (lf 5301723143) (lf 12483543070) (lf 5301723143) (lf 5301723143)) (lf 20267221006) (lf 50033618231379) (lf 139104933028021)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 3825655833) (lf 8120901657) (lf 3244315)) (node (lf 121506572230805) (lf 696393) (lf 106994141352965631956762658) (lf 3178833))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 1035927981061849222) (lf 13758980237) (lf 9298226494919463764140)) (node (node (lf 10035389081661512728584) (lf 1523875) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 133603213615283) (lf 120410953375891) (lf 16712106216)) (node (node (lf 7896026205551489900690) (lf 136353267253326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 136901614182553) (lf 120960977617050) (lf 3309863)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 15571148998) (lf 3244381))) (node (node (node (lf 1812062219) (lf 10200834072) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 12322848423038629232654) (lf 132506722107568)) (node (node (lf 3422773267) (lf 16241279011) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 16443416787) (lf 139104664527037)) (node (node (lf 828750302635262088) (lf 133055537627226) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094074909) (lf 139103053766869) (lf 3424567)) (node (lf 2214846481) (lf 1646665) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 133053121708086) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 118211594469526) (lf 3293443)) (node (node (lf 120407060603019) (lf 131956831289446) (lf 120407060603019) (lf 120407060603019)) (lf 1532087) (lf 6376087639) (lf 3178821)) (node (lf 417827) (lf 50033081294923) (lf 58830516477995) (lf 3506545)))) (node (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 1053955576194228362) (lf 139104396091627)) (node (node (lf 113809185431691) (lf 119857371365406) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 50033618214931) (lf 9150688575524852891828)) (node (node (lf 100615985504407) (lf 16107044931) (lf 100615985504407) (lf 100615985504407)) (lf 3825639449) (lf 51133398212635) (lf 3408159)) (node (lf 121508719730837) (lf 1745097) (lf 893029) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766631) (lf 15906611405) (lf 1657386792527921232)) (node (node (lf 97316511015049) (lf 14362001443) (lf 97316511015049) (lf 97316511015049)) (lf 133603213598867) (lf 981902380739747986) (lf 16712007864)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 6241869909) (lf 3326251)) (node (lf 10805829783) (lf 127007486189767) (lf 15503769766) (lf 3440993))) (node (node (node (lf 5033385995) (lf 113259898847256) (lf 5033385995) (lf 5033385995)) (lf 7181017131) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 16443416725) (lf 139104597409980)) (node (node (lf 50029859676187) (lf 15436914790) (lf 50029859676187) (lf 50029859676187)) (lf 8389107741) (lf 139103053766813) (lf 3211577)) (node (lf 2214830097) (lf 5973352521) (lf 136904835915945) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 7583965201) (lf 68727597867093)) (node (node (lf 1237015) (lf 13825949774) (lf 1237015) (lf 1237015)) (lf 12416639155) (lf 118211594469526) (lf 3482023)) (node (node (lf 102815008776331) (lf 131957099724906) (lf 102815008776331) (lf 102815008776331)) (lf 4094107681) (lf 6376054815) (lf 3342661)) (node (lf 1466531) (lf 58829979607051) (lf 1630361895557480490) (lf 3424627)))) (node (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (lf 88859811120682653817520134) (lf 6241755211) (lf 139104127639725)) (node (node (lf 113810124955787) (lf 128653464518686) (lf 113810124955787) (lf 113810124955787)) (lf 131953274978448) (lf 102158438020455122562727954) (lf 66528306077753)) (node (node (lf 118209782161559) (lf 117661569302606) (lf 118209782161559) (lf 118209782161559)) (lf 8120639513) (lf 12765570287955624935450) (lf 3522847)) (node (lf 8117414157133615939724) (lf 1876181) (lf 2007269) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 1695823) (lf 202317723664464)) (node (node (lf 7674638247921714299016) (lf 1335397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061900174174208146) (lf 1744981) (lf 68727329366077)) (node (node (lf 101715094462613) (lf 133055269191766) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648939) (lf 68725718605901) (lf 3506479)) (node (lf 720663361889681550) (lf 127007083520135) (lf 62129454243881) (lf 3539297))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 113261912113206) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 48934106587159) (lf 1139544861982818492)) (node (node (lf 10404368996933625331722) (lf 16108003440) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 139100906021045) (lf 995415378645057692) (lf 3350935)) (node (lf 270353) (lf 14027399367) (lf 136904835670185) (lf 3244397))) (node (node (node (lf 2080514063) (lf 128653330300956) (lf 2080514063) (lf 2080514063)) (lf 12685025453) (lf 132505178595529) (lf 112434676557187076642734132)) (node (node (lf 30238650327059) (lf 1876154) (lf 30238650327059) (lf 30238650327059)) (lf 12416639127) (lf 8120901719) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 133057014022256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 21475295264) (lf 6241787937) (lf 3342663)) (node (lf 1417379) (lf 120410416455883) (lf 129758144315562) (lf 3342709))))) (node (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 129206375243915) (lf 62129722712109)) (node (node (lf 5301723147) (lf 10603487262) (lf 5301723147) (lf 5301723147)) (lf 8707709976289488486540) (lf 941365585509941392) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 16644522104) (lf 47832447049751) (lf 47832447049751)) (lf 3825655861) (lf 5973385241) (lf 3490065)) (node (node (lf 85837127663781805736280076) (lf 138555109113976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 598083) (lf 1585318751787155488) (lf 3457359))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 819747502366670982) (lf 14027432139) (lf 139104127393965)) (node (node (lf 927828394254614662) (lf 12214255651) (lf 927828394254614662) (lf 927828394254614662)) (lf 11289920812058490978322) (lf 120410819158163) (lf 1693419988130136120)) (node (node (lf 118209782145159) (lf 128656685744206) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 120410684874907) (lf 3309861)) (node (lf 18144022421519) (lf 56630687948871) (lf 1612345848116297766) (lf 3473755))) (node (node (node (lf 900812294652502150) (lf 138548129792016) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653513) (lf 12322848423588720623686) (lf 132506990739664)) (node (node (lf 1812127763) (lf 15704809578) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 7852466261) (lf 1711436585662906428)) (node (node (lf 828750302635278484) (lf 126458467762266) (lf 828750302635278484) (lf 828750302635278484)) (lf 102816351084699) (lf 6241755165) (lf 3326259)) (node (lf 2214846489) (lf 963883583378350214) (lf 108807456308923179341512744) (lf 3424615))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 1053936882281627786) (lf 62127843434569) (lf 134156727763122)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 102814874558611) (lf 16912449637) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 778327) (lf 3506497)) (node (lf 1335331) (lf 15638012041) (lf 1925227) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 129207314768011) (lf 110016382146554406048989228)) (node (node (lf 5301854223) (lf 10603749406) (lf 5301854223) (lf 5301854223)) (lf 20267188238) (lf 63227757764691) (lf 136905641074869)) (node (node (lf 100615582834835) (lf 14630469699) (lf 100615582834835) (lf 100615582834835)) (lf 8120639543) (lf 103972048106303450790821912) (lf 3326235)) (node (lf 121506840682645) (lf 696397) (lf 106994141370980030466244642) (lf 3244369))) (node (node (node (lf 11208417415) (lf 12483428368) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 79724190736521) (lf 1335363) (lf 79724190736521) (lf 79724190736521)) (lf 133602810945683) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 7896026202252887867526) (lf 138552290541646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 833265998702641304) (lf 120960977551514) (lf 3162411)) (node (lf 10551960966121102950414) (lf 98530627489893313900199942) (lf 15571148966) (lf 3318163))) (node (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 114912858300615) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 16241680498) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 14295916693) (lf 139104664395965)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 121510733455517) (lf 3473719)) (node (lf 270367) (lf 5436416071) (lf 132506789404873) (lf 3178857))) (node (node (node (lf 95117487743115) (lf 100066027552796) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 7583965261) (lf 66528306159701)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501828630) (lf 14430126230) (lf 3326211)) (node (node (lf 120409073885339) (lf 133056342933606) (lf 120409073885339) (lf 120409073885339)) (lf 1532063) (lf 6376087631) (lf 3195205)) (node (lf 811043) (lf 58829979623499) (lf 1630362445917470794) (lf 3539313)))) (node (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 3691307015) (lf 1053962173263995018) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 10604027934) (lf 87420906365063) (lf 87420906365063)) (lf 97318323159184) (lf 63227757748243) (lf 9298262528114529304756)) (node (node (lf 118208171548823) (lf 16241279043) (lf 118208171548823) (lf 118208171548823)) (lf 8120639541) (lf 50033349713947) (lf 3440927)) (node (lf 6936696433977169445004) (lf 1876169) (lf 958565) (lf 3359063))) (node (node (node (lf 9740205152083657170950) (lf 119856431841296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825541129) (lf 14832738445) (lf 202317723697256)) (node (node (lf 97317584773263) (lf 14362632278) (lf 97317584773263) (lf 97317584773263)) (lf 6863008549520194945170) (lf 1089988771796639890) (lf 136905574121656)) (node (node (lf 48929945346057) (lf 126458199326806) (lf 48929945346057) (lf 48929945346057)) (lf 12685107379) (lf 6241869901) (lf 3359023)) (node (lf 10805829775) (lf 113812943986823) (lf 1908841) (lf 3473761))) (node (node (node (lf 9597722763) (lf 117657945423896) (lf 9597722763) (lf 9597722763)) (lf 7181000715) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 16912769148) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 1098999269653364884) (lf 139104597278908)) (node (node (lf 50029859659795) (lf 15704342629) (lf 50029859659795) (lf 50029859659795)) (lf 68723570745373) (lf 139103053717661) (lf 3309881)) (node (lf 270365) (lf 7047094345) (lf 136905372803273) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 101553901283135817486237712) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 14362820694) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957927) (lf 5973401685) (lf 3514795)) (node (node (lf 120407194820747) (lf 133056611369066) (lf 120407194820747) (lf 120407194820747)) (lf 21475328056) (lf 6375989279) (lf 3162439)) (node (lf 368681) (lf 99739700883462732043010058) (lf 130307900137643) (lf 3178869)))) (node (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 7315497035) (lf 130307900154029)) (node (node (lf 113810124955783) (lf 131951999451166) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 120410953392339) (lf 66528305946681)) (node (node (lf 118208171532435) (lf 119860592590926) (lf 118208171532435) (lf 118208171532435)) (lf 94300641405253634983526424) (lf 12765570287405265141786) (lf 3178789)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 1892455) (lf 3178841))) (node (node (node (lf 92919001391241) (lf 128652524994576) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 44535523139655) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 1876131) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 5973385299) (lf 68727329235005)) (node (node (lf 101715631349911) (lf 136353804124246) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 68725718605853) (lf 3522863)) (node (lf 1318945) (lf 127008023109831) (lf 66527500755017) (lf 3162467))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 1712209) (lf 134706483585203)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 47834326425623) (lf 3129438)) (node (node (lf 87421711769747) (lf 16241279077) (lf 87421711769747) (lf 87421711769747)) (lf 103916399599773) (lf 1135028616763703452) (lf 3375425)) (node (lf 88521357631633) (lf 15638012103) (lf 9150666052579048063144) (lf 3309933))) (node (node (node (lf 43432789811215) (lf 131951865233436) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 47830836371475) (lf 15436562534) (lf 47830836371475) (lf 47830836371475)) (lf 12282388631) (lf 5973401625) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 136355548954736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 581699) (lf 5973352481) (lf 3162443)) (node (lf 1482915) (lf 129206509478091) (lf 15772237994) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a4c4c4ab09d5 0x2636234898b8ad2 0x263e1bf83850b49 0x26460f481ef0b4d) (w 0x264e22e83dd08b1 0x13aa4cac3a10b49 0x1f414649978742 0x266e40b87c49333)) (q (w 0x1d7c389c8170e25 0x267e40b875e933b 0x1da24d0c47b08b1 0x268e1be87698df2) (w 0x1c6c1be86f70ecd 0x269e4028802934b 0xdf435289a98ec6 0x1cde40b87369357))) (q (q (w 0x200c4d6c8050f69 0x73c2b585869007 0x26c62dc86a2935f 0x6bc4d9c7130f61) (w 0x26de40f86de936b 0x26ee38d89b98dee 0x205436f49bd835e 0x270640089bf8df6)) (q (w 0x20524e1c8171001 0x1b7c4e2c7b1102e 0x20024e4c587138f 0x11d441349cb9336) (w 0x1ebc39349cd913e 0x273e1c881f90ee6 0x1f224e8c9c10d4d 0x27562d589d38dea)))) (q (q (q (w 0x1d224ebc9c11361 0x102429449c39386 0x276e12185e493b3 0x1f8a4eec02908b5) (w 0x18f440a89df902e 0xe7a4f0c5b90dbe 0xe7a4f1c47b08fe 0x10041cf49e58876)) (q (w 0x1c7637c871c93cf 0x184439187ff0fb9 0x1eec383461183f2 0xa2a4f4c7ed0e0f) (w 0x1cdc3f149eb8432 0x1b7c37c882093db 0x1cec3f5871893df 0x27ce1d0845a93e3))) (q (q (w 0x18f24fac11b09e5 0x15ac44a49f78b72 0x13f44e449f98aca 0x18f24fdc8f7120e) (w 0xdf42c389fd8d42 0x27fe3af87b10fc6 0x28060fa82b50021 0xbb23a0c80b0e81)) (q (w 0x171431b4a03861e 0x281e1ee84f2940b 0xe7a3e2c9df0f89 0x28261ee83c908f2) (w 0x6ba505c9f10359 0xada506c1c901ee 0x9ec36a4a0f859a 0x18543234a1184ee))))) (q (q (q (q (w 0x285630a85f89427 0x285e1bd899d035d 0x286640888130f65 0x4250dc5d70d59) (w 0x1eec3dc4a1d916e 0x1e1a510c767143f 0x1eec3c44a238fd6 0x1d32512c73d0f13)) (q (w 0x26cc2c246f38de6 0x204440987608e9b 0x28a62b68894944f 0x28ae0b4816d0021) (w 0x1ec4516c8170f45 0x22b451588f8945f 0x22ee45d80109457 0x28ac0b7816702d6))) (q (q (w 0x28c646b80109457 0x584456c8ad0021 0xefc22a4a3382be 0x206e40d86de946b) (w 0x14ba4f7c9ef0ea5 0xdea51bc55107fa 0x1bd439d4a399442 0x28f63b2828f1477)) (q (w 0x22dc48e809d0021 0xbc251fc5690ace 0x15d448e4a41860a 0x15cc4494a439122) (w 0x42521ca430aee 0x29161cf88bf917e 0x1d7c3a4c8170e91 0x1d42524c2f1148f)))) (q (q (q (w 0x1c6c17887518dee 0x166c2ce86d29497 0x293e4028798949b 0x205c3cb4a518e2e) (w 0x1c5a529c8010f2f 0x1be43f74a558de6 0x1d441794a578c7a 0x22a40084a598e36)) (q (w 0x1cec3f5881c9153 0x296e147873b8dbe 0x24fa37cc6f90e7d 0xe7a52ec8df061e) (w 0x13f44774a5f8aa2 0x1e5c3d84a6191be 0x2996409881094c7 0x1c8237bc6f70e35))) (q (q (w 0x1c6e0fc8755101a 0x1c9415386eb0e85 0x24d445b820c8dd7 0x1d563b683908e43) (w 0x22de2cd859d0da9 0x235e4b488d70419 0x1bc60fc86f10e51 0x198a394c67f0d61)) (q (w 0x13a422e49698b3a 0xa3c39b87b094cf 0x29ae1b788d894d3 0x13ba536c56711ed) (w 0x19fc3314a6f895a 0x29ce51e837a94e3 0x1ec453ac8170f09 0x29e640987a494ef)))))) (q (q (q (q (q (w 0x1c6253dc67f0d59 0x173449b4a7d9446 0x18843254a7f9276 0x134c0ca80f29503) (w 0x1840504a8385b6 0x224a542c45b08aa 0x15c44984a299452 0x14a2514ca290aea)) (q (w 0x124c4a34a878816 0xdec4cf88149513 0x267e1aa88158dbe 0x18f24d2c9a5035d) (w 0x1c6c18f47c58f8a 0x22cc008471b92c6 0x159c2b588929167 0x2a362b5889a9517))) (q (q (w 0x2284547c5891139 0x3ca549c56b1523 0x15ac44c4a9585a2 0x2a662b58888952f) (w 0x6ba54dc59d0cc1 0x191a54ec28f13e2 0x128c2774a9f8c4a 0x8ae0f8822a9543)) (q (w 0x2a8e11e82430c99 0x192c32483e30bc5 0x207e3dd881e954b 0x2a9e2cc859d0d5d) (w 0xfa2554c6f50fd1 0x17f2555c47d0b9e 0x18ba556c2770506 0x1222557c59b0862)))) (q (q (q (w 0x1f52558c3950732 0x2ace40087d5902e 0xcca55ac3c308b5 0xdf2199c3350406) (w 0x27b431b4335947a 0x1fd640287f4947b 0x2e255bc427082d 0x1fc255cc05900be)) (q (w 0x10c431647f1902e 0x814126864d0c92 0x8041038330902f 0x2af612282969577) (w 0xcd2114c23f0451 0x8644a343358432 0x1f544074abf91c2 0x1fc43f14ac18bde))) (q (q (w 0x1fcc409874a9587 0x2b1e12683e8958b 0x116a564c8010d51 0x166c3164acb88be) (w 0x2b3e40586e0959b 0x2b460fc80030e3e 0x1a9a569c25504ae 0x26c417466f8cde)) (q (w 0x228a56ac8f5111a 0x204c3f94ad78cda 0x2b6618789788fe7 0xa56bcad71149) (w 0xf2a370c6e30dc2 0x29943f246e387ba 0x2b76018845a95b7 0x1aa256fc66d0cb5))))) (q (q (q (q (w 0x11624e1c2f11386 0x219a371c45d0dc6 0xe7a570c30d061e 0x19b43634ae388fa) (w 0x2b9e10c85aa95cb 0x17fa574c6f50e9d 0x1172575c06300ca 0x1842ff4aed8812)) (q (w 0xdf2578c05f15df 0x16e45644af3861e 0x2bd623a863c9593 0x1e1257bc6150bf5) (w 0x277e31e878593be 0x224237ac6f50ec9 0x102457cc5690ad6 0x19ac3694afb93f2))) (q (q (w 0x1bd637a87e895fb 0x2bfe335834b0dad 0x212a580c6150da5 0x15ac4454b038ad6) (w 0x297e2a68a5e960b 0x12b42984b078a52 0x2a640084b0982f2 0x13b608884ec9533)) (q (w 0x2bf2585c5b707d1 0x14b257ec6570c02 0x15ac44e4b0d82f2 0x1f663f587d8961f) (w 0x1f5a3e4cae90f91 0x133425b47d79026 0x2c4623e845a95d3 0x191a321c6430c55)))) (q (q (q (w 0x27b41464b138b9e 0x2c5630085ee93db 0x1b6258bc565128d 0x202c3c84b1989a2) (w 0x1dfa58dc76d0f23 0x19b4497477f9016 0x2c7e2048530963b 0x1b22590c68b0dad)) (q (w 0x16dc3564b238c06 0x2c9e1da845a964b 0x14c2594c3b309e5 0x180c31d4b2b8956) (w 0x1f1e40287c6965b 0x1172402ca3d051d 0x17422c4a3d877e 0x2cc61d98454965f))) (q (q (w 0x14b2599c0d909dd 0x9242f14b358852 0x13d259bc6470c96 0x132c1cf4b398782) (w 0x1ad416c86969677 0x80414d4b3d8d5a 0x2cec277429b853a 0xa761d9852f085e)) (q (w 0x17ba59fc44f09d5 0x16dc35a4afd95fa 0x2d0e166832e9683 0x1ab4358824d0bc1) (w 0x2b0656086c8968b 0x18ea5a3c1bb08b5 0x28ec14649ed93da 0x1cfe52b873e9693))))))) (q (q (q (q (q (q (w 0x1b22427c84f0021 0x1db237dc6fb101e 0x1db61c88003159e 0x16e410c87c50b4d) (w 0x1b3c16e86988f8b 0x7ee0fd801094af 0x2b3e356859d1679 0x217a5a5c3e3073d)) (q (w 0x10c1cf4b4d8432 0x28e42c14043840a 0x157c1cc8560969f 0x158623a85868abf) (w 0x1fb25a8c06508b9 0x12ac2774b538f76 0x2d5e268866096ab 0x11525acc4a50a5a))) (q (q (w 0x17743564b5b8812 0x1ab412686b096bb 0xbbc523837c96bf 0x2d8e03e882c96c3) (w 0x160a375c6eb03f1 0x14c25b2c1ab1366 0xac43344b35966a 0x2da6409871496cf)) (q (w 0x160a5b5c66d13a1 0x29e440c4b6d938e 0x2dc636f851916df 0x1db25b9c5650a72) (w 0x16ca5bac3ed07e6 0x10525bbc3e307ba 0x2de6296852900ca 0x2dee1778a55035d)))) (q (q (q (w 0x1a525bec35506f1 0x18b25bfc2d30cbe 0x1bec3d1462d886a 0x19ac35146fb8a32) (w 0x180c2f747a38b6e 0x9c1f080469703 0x2e162e6864c9707 0x2e1e2728a630b0d)) (q (w 0x1db23d2cb690f49 0x1b7a246c495091a 0x1fae3f5881d903a 0x14725b4c31d06f9) (w 0x18b25c4c3f102aa 0x18b632686470502 0x13d24dcc9b90f51 0x14e428e4b8b877e))) (q (q (w 0x2cbe0328b2e971b 0x11240cc8190dbd 0x1d743c14b8f8496 0x2e4600183f90dde) (w 0xffc5c9c61b0bf1 0x1ee65a987b8972b 0x18d25a9c2b10cc5 0xbba5cbc5bb08e6)) (q (w 0x1d443ce49ef93de 0x1e1e3f587868ea3 0x160a4ddc9bb0355 0x18d23ccc799135a) (w 0x17442d749ad88d2 0x161a5cdc2211733 0x14cc5b64b9d88ca 0x1b7c40f879c973f))))) (q (q (q (q (w 0x2db25d0c4e5103f 0x204c40c4ba38a92 0x2e9636188119022 0xe425d3c53916d9) (w 0x88c5cc47758eea 0x1b225ccc20d0c5e 0x18fc3564ba9944e 0x1fa63f587e88c7f)) (q (w 0x1eec3ce47eb8c6a 0x2e860838ba08f3b 0x2df25d5c2611401 0x1dac3a94bad8ed2) (w 0x13ac01884ee8ea7 0x2ec619486b2975f 0x2ece22c802d08a9 0xf045dac02908b9))) (q (q (w 0x1e1431a4bb79672 0x13aa5dcc469131a 0xf2a5ddcbaf0792 0x1ad25dec4551766) (w 0x11a431d4327864e 0x2f0608381aa977f 0x138a5e1c5b90b49 0x1ac25e2c7b5149e)) (q (w 0x8fc35a4bc785ea 0x16ba5e4c5d50b5e 0x198a5e5c5d50442 0xe425e6c6830552) (w 0xcc1e347718ee2 0x16d25e7c5ad0b5e 0x276c2da4bd18786 0x173435649db8b5a)))) (q (q (q (w 0x2f56015845a97a7 0x13c25ebc67f0da5 0xe405d4bd98742 0x2f761ff8bbc97b7) (w 0xe425efc2430bc1 0x15c436f47738ee6 0x19a4169869897c3 0x8d42e54be38cc2)) (q (w 0x161211ac5a50b56 0x1fe03f844914ee 0x1ea258dcb1b0721 0x5ec29847a98f76) (w 0x135e07684d68f77 0x104a5f2c54d0da5 0x2f9e2fd85f900ce 0x14e45f089c50b09))) (q (q (w 0x271e4e38584938b 0x2dbe36f8b6f0a35 0x191a5f0c3bf09d5 0xc341be4be98b9a) (w 0x35606a8a9497d7 0x89a15ec1f50579 0x7c4116422783e2 0x1a562ce8694845b)) (q (w 0xaea34bc59d0d2d 0x7cc13142bb83ea 0x9960f9826484c7 0x1a4a133c1f304cd) (w 0x7d415c46938b3a 0xade0fa82b68573 0x9a234cc59d0d31 0x166c315426983e6)))))) (q (q (q (q (q (w 0x177e2cc85de8c57 0x17922f0c5990bc1 0x166c31745e58b32 0x18a62cd86288c5f) (w 0x283a2f1c5990bc5 0x7c41144a0f83ea 0x2a562ce8b7e8453 0x171a52bc4d114ad)) (q (w 0x165c33d45c78b26 0xfee1c083fa8cf7 0xfda1fcc38107f1 0x7ac12c43f78702) (w 0x17262c985c884b3 0x19f22e5c5930b95 0x165c33c467d8b2e 0xa9e0f682a68cf3))) (q (q (w 0x184a152c1ed0549 0x165430746138b2a 0x12761c1849c8c1f 0x87224dc3830935) (w 0xdfc1d8421d83d2 0xebe1bf83ae8763 0x162a2c6c1ef0b19 0x7bc2c7458b83de)) (q (w 0x28362b58a0c8b1f 0x2a8251fca3f1515 0xed45554b7f8222 0x190e2cd86429557) (w 0x1c6a5c6c5651719 0xe045c8471b91a2 0x2b4e0f58ad29723 0x2dd25c3c567170d)))) (q (q (q (w 0x15945d34b758702 0x12361c1848c974f 0x2e624e2c56b1389 0x1bb40014b998012) (w 0x1bbe37780028ddb 0xa372c6e50005 0x1ba400146e78dce 0x1ba638f81f88007)) (q (w 0x7e238fc72303f1 0x1c9c0fc47238e4a 0xe463b7839083f3 0x1c4236fc8210dbd) (w 0x1dac38447119026 0x1c9640587be8e13 0x1caa393c80b0eed 0x202c397472b9016))) (q (q (w 0x1b9640686e48e5f 0x1bfa1c8c80d0721 0x1ffc37346ff8ffe 0x1c7e3ff871e8dcf) (w 0xa3b5c7ff0ee1 0x1f8439140038fc2 0x1dbe3d7877a8e47 0x1dca376c7af0dd9)) (q (w 0x1d7438147718f5e 0x1c3e3ae870e8e07 0x1d1a39ac75d0e69 0x1d7437747478eba) (w 0x7c60f880108ddf 0x420ffc1ff0021 0x7cc00841e783ce 0x7d60fa801083e7))))) (q (q (q (q (w 0x420fec1fd0021 0x22f4008475d915e 0x1dde44480108ee7 0x423bdc8c30021) (w 0x232c00847af919e 0x1f8643680108f7f 0x423ffc8d30021 0x20ac008480b918e)) (q (w 0x26004820c8023 0x832006c00d0419 0xe142c6400f801e 0x162e1c2858a841b) (w 0x8322c6c3850b1d 0x16442c5420d8b22 0x16362c8858c8b17 0x295a2c7c4cd1529))) (q (q (w 0x10c4321480d8b3a 0x204e2ba8bc08c87 0x2e62410c5751741 0x29b44fd482b8b36) (w 0x22261d0845490db 0x12d2457c225056d 0x22f607181f5078a 0xa0410085e30c99)) (q (w 0x231e59b88c3959a 0x232e006800903e9 0x198a467c42908b1 0x192a469c4b501c6) (w 0x188459b49fb886a 0x16fc2e089ce94af 0x2e664df875e952b 0x1d123f4c7e90c75)))) (q (q (q (w 0x10142974ba18dda 0x2fb61fe8bbc9783 0x2d5a5f7c1551025 0x13343344b578996) (w 0x29f40d64bf18cc6 0x18420b4bf3889a 0x2fde22d845517eb 0x191c32682811599)) (q (w 0x1b5c141862a97f3 0x2ff61a986f097f7 0x2f825ffc68117a5 0x14fc5c44c018942) (w 0x301624586609807 0xdf2603caa90c75 0x2ea41bd4c099732 0x302e4dc8b889753))) (q (q (w 0x1aa2606c7870891 0x16dc4d4c37d1352 0x1bbc3ca4c0f8c8e 0x304e07a81bc9823) (w 0x18b260ac29f0cc5 0x18045d44c178b9a 0x1fa25d4c5cd0c8e 0xf1427a47e98c06)) (q (w 0x180c1f886fa9833 0x2e665cc83789837 0x146432b85e90d85 0x288c2264c1d94ca) (w 0x141e5845a983f 0x2ef420b8c2180c2 0x309614f865a9847 0x2052613c4cd0dad)))))))) (q (q (q (q (q (q (q (w 0xd8c36b4c298696 0x30b613d862e9857 0x13ca617c5f90bfe 0xac0f84c3181ea) (w 0xea41d18b749867 0x30de3b887d0986b 0x1f7a61cc61517cd 0x30ee138860f0ee2)) (q (w 0x2e0261ec4090a5d 0x19b42c489b11566 0x2ace03d89f29363 0x30fe306860b139d) (w 0x3106377877d0761 0x1a2c5fdcbfb0da5 0x31160a7852e9887 0x2f3a623c409185d))) (q (q (w 0x122c2774c498b9a 0xc1433586b09897 0x55429f851a989b 0x314616e86d8989f) (w 0x2dc2629c2dd0d29 0x314c36c4c5587e2 0x122c2754c538da6 0x316628c83a118af)) (q (w 0x184a62dc4290bf1 0x126a309c5ef04de 0x8e42e34b1b9636 0x317e08b84ee98bb) (w 0x31862ab8559073d 0x128426b4c638db2 0x76c1bc4c658d0a 0x31a630186c298cf)))) (q (q (q (w 0x12e262ccc591319 0x31ae27984eb01ba 0x1f743074c6d8772 0xee42e785ac8fbb) (w 0x31c61dc85ac98df 0x31ce1ef83dd0c8d 0x31d632583e30c91 0x7e263bc11709e5)) (q (w 0xf144fa4c7986a6 0x139400c844c98f7 0xb2433d43a98752 0x12843304c7d8d52) (w 0x31f43514c7f8d0a 0x320608e84f298fb 0x198a641c3b90b65 0x18845bc4c858d0e))) (q (q (w 0x10742234c878c2a 0x643774c898842 0x322e225844700a2 0x138427280cb0939) (w 0x12746458794991b 0x322e27084e50196 0x1a9a647c42b0829 0xa9262ec6a318ba)) (q (w 0x1eb42a542e785ce 0x100c2fc454b8ed6 0x1441fd47ad8c2e 0x2ea1fdc44b088e) (w 0x49c60c4c91885a 0x324e37887d29833 0x173c27783010b65 0xf7c2d74c958772))))) (q (q (q (q (w 0xcec36c4c978b6a 0x2f165e285829933 0x1a6264dc06704cd 0x10a45f34c9d85ba) (w 0xf142794c9f8bf2 0x328e63984ea9943 0xbba652c74d0355 0x18546514ca7853e)) (q (w 0x32a607380e49947 0x32ae29780e1096d 0x32b6209800b0969 0x1382657c3a709c1) (w 0x1a7c3634cb18916 0x31b61ca8c6c9967 0x14ba65ac0f51895 0x12dc00580e1082a))) (q (q (w 0x2bfc1bc4cb796f2 0x1da418e8aff93a2 0x153c1cf4cb98dbe 0x10d46164cbb8aa6) (w 0x1aba616c5f90bfe 0x32fe1828cbd8cd6 0x1da453283790d8e 0x117c2c287bd0f66)) (q (w 0x48c6504ba99752 0x2ea62e68ba89983 0x1ad2661c469138d 0x1dfc3aa4cc5848a) (w 0xeec2794cc787f6 0x332e61b85c89993 0x2bf2666c033044d 0x14b4297848b07d6)))) (q (q (q (w 0x16bc66685ac95fb 0x333e1dc84f2999b 0x3332668c3050d61 0x16bc5e486b505f6) (w 0x125c07f84e685f7 0x335630b85f899a7 0x98a66bc5d7073d 0x17e42ff861f00c6)) (q (w 0x336e2e985ac99b3 0x3282638c5d318e1 0x12b42754cdd824e 0x150427b858099bf) (w 0x338e2688b3c99c3 0x2cf2672c5cd17a6 0x14a2673c3950bae 0x186c1cf4cab9956))) (q (q (w 0x2b409b81ae99d3 0x33b60b4852c99d7 0x1aba677c5cd05f5 0x2e4a678c68d0646) (w 0xd7436b4b938806 0x2cf267ac68d19e7 0x195a67bc39507c6 0x317a67cc81b0fea)) (q (w 0x16dc2d44cfb8916 0x1a5a67fc6ad19fb 0xd9c36c4d0185ba 0x1922682c61d1a07) (w 0x1854662c5d9198a 0x342601f814a9a0f 0x80c34b4d0b865a 0x32ba686cb450bc2)))))) (q (q (q (q (q (w 0x207e40f8caf8926 0x19a2687cbc91999 0xa4c3274d118962 0x345614186d69a27) (w 0x316653a8a2d18b1 0x37c17a8343056d 0x10bc1cf4d17859a 0x31162998c449a33)) (q (w 0x346e34182ad0cc9 0x2f5c36a83630ab9 0x188c36a4d1d8cfe 0xe7c3108bd69a3f) (w 0x1982690c4a514be 0xfac44448d391a6 0x348e1df85ac9113 0x32aa692c3eb08a9))) (q (q (w 0xffc1cf4d2787fa 0x1df41c583b09a53 0x15406386ef1722 0x138428c851b0042) (w 0x9ec1314d2b89c6 0x34be34786b09a5b 0x27761e089dd09e5 0x34c61ca868b1689)) (q (w 0xe7a699c09508b9 0x1dfc1fc4d35899a 0x13344ec477f8eaa 0x310c1cf4d3789a2) (w 0x349e1cc8d269887 0x52269cc0550efd 0x34ee1e58031004e 0xec269eccbb0a5d)))) (q (q (q (w 0x34fe27184e10042 0x31aa695c4931a55 0x11626a0c3950766 0x10342ff8d4380be) (w 0x33561ff8cd49a8b 0x3926a3c49f17c1 0x200c2c140e981d2 0x35261ca855c9007)) (q (w 0x352e2e082150b4d 0x11626a6c107035d 0x12a41cf4d4f87d6 0x1dc43fd86789aa3) (w 0x355606f852c9aa7 0x354a625cc4b0a35 0x11626a9c2cb098e 0x4842774d57881a))) (q (q (w 0x1a043304d59895e 0x1b0a6aec4a11ab7 0x2d126a9c6c91aa6 0x5e42984d5f8d02) (w 0xffc4d04d618962 0x358e21586469343 0x2b8a6b2c3ff08a9 0x175c5fc4ae388f2)) (q (w 0x2cc26b3c39f08fa 0x12bc2774b3188fa 0x2f761c98bdc9ad3 0x19324d1c9a30f79) (w 0x2fd422d4d6b848a 0x2fda5fac3bf146a 0x10ac4614d6d8766 0x35be16782b69187))))) (q (q (q (q (w 0x2cda6b1cd6317f1 0xfac22e48c39186 0x2cee2148b3a9ae3 0x14b24e0c9c10d51) (w 0x129436b8667067e 0x28b469546678d0a 0x34ae2c187b10f2e 0x1fea3a1c7430549)) (q (w 0x1ee42c34d738ee2 0x16942db8bf89aeb 0x116c22c83a107fa 0x2f461128bd09aef) (w 0x2e2a676c4b119d9 0xdea6bcc0e101b2 0x18846294d7b8696 0xcb435a4d7d8732))) (q (q (w 0x336a6c0c5d51aff 0x35ec36c4cdb876a 0x3616218839e9b07 0x18aa6c3c42b08a9) (w 0x1ee431e4d898732 0x36361db845a9b17 0x138a6c7c0ed0289 0x57c0de4d918926)) (q (w 0x365624984e09b27 0x2a12564c9bf1591 0x13aa6cbc3b313ba 0x366e2558d998766) (w 0xb1415287470ee9 0x367e36586ac9b3b 0x1ada6d0c68d0d61 0x19d461f4da38d1a)))) (q (q (q (w 0x3740f84da58cee 0xf042794da7805e 0x36ae39782589b53 0xd8c4374dad8dd2) (w 0x36be29c853b11e2 0x27fa6d8c15f1151 0x114c2984db3937e 0x23ba27ac4ad09ea)) (q (w 0x45c4284db5863a 0x36de4778a610a1a 0x36e622e847b082d 0x2ce41e0852708b9) (w 0x36c60b08db09b77 0xde26dec50d16d9 0x1b1a6dfc317069e 0x37061a783790592))) (q (q (w 0x370e0ab81590dd9 0x2a02590c5571641 0x344544a818906 0x371600488e5001e) (w 0x26ba6e3c2cf0dad 0x1445c84dc994c6 0x14bc07085289723 0x35ce6b98c7c9b97)) (q (w 0x2e0a6e2c8e51b89 0x2e0e05d80bf048e 0x16a24d4c5b91351 0x6824e5c6a91396) (w 0x1b62069c19d01a6 0x22a26e6c27d0502 0x34426e7c099012a 0x198a6e8c8a91402))))))) (q (q (q (q (q (q (w 0x192a6e9c2ad0d06 0x15c40d64dd584fa 0xed41cf4dd782aa 0x2cca6edca371bb3) (w 0xac2da4ddd895a 0xefc22e805d1532 0x35e657c8a8b1af2 0x2d6c2fc8a071b09)) (q (w 0x2c161b68b049bbf 0x3786446828f0432 0x2a2a6f1c1d510d5 0x22326f2caf91b52) (w 0x37a654c8de782f6 0x13bc29880d9175e 0x2a2c4fc839f093e 0x127c57c8b3f152e))) (q (q (w 0x27e45458a97073e 0x11ee57c847b08fe 0x11ec57c809508b1 0xf0404c8456967f) (w 0x37b629889f89bd7 0x2a2c4fc84ad1666 0x37bc59f8a989bdf 0x11ec57c8a8b1bd6)) (q (w 0x37ae04c845a967f 0x377454c4def8782 0x102c545847b1bde 0x37c657c89f9167e) (w 0x2eb26f9ca5f0a59 0x35dc35887cd060a 0x21ac0e98bad9186 0x2c0c2968cbb09a2)))) (q (q (q (w 0xe7c5ac8a9316fe 0xefc5468afb07fa 0xecc6f88df3114a 0x37bc54c84ad08b6) (w 0x2be459f840b08f6 0x74e54b89f91516 0x12b40e9845309d5 0x11ec5458def1532)) (q (w 0x2be44fc8b3f0816 0x2a2c6cc8af883a7 0x1f5c3f98afc9be3 0x37de6f78a989beb) (w 0x11ec5458df1095a 0x2cfc57c89f90816 0x37e62758a8a9be3 0x37e41e08b331531))) (q (q (w 0x297c24f8dfb8a5a 0x2a2c54b8df1073e 0x27e459f840b07fa 0xd544354df195f2) (w 0x14b42998cbb1582 0x12b46ee8b591526 0xecc5468a99073e 0x2a2c54b83bf0782)) (q (w 0x27e420583fd07d6 0x37c4452860315f2 0x2bec58781d3113e 0x2d645f141d3967e) (w 0x14344d888a10956 0x37da4d8c8a51146 0x102c23d8a8b19be 0x74c59f8af913f2))))) (q (q (q (q (w 0x13bc06c853083a7 0x37e41e089f91532 0x1ab223dca8b15f2 0x379c6f64a8d99c6) (w 0x26c223dc47b13f2 0x2eb42cf889f168a 0x2d5c268886b1526 0x2c3c45285251976)) (q (w 0x114c22783eb0b3e 0xe7c5bf8b0303b2 0x2a6454b83b307fa 0xf044fc847b0816) (w 0x209c57c8a8b1bf2 0x2ccc296444f83a6 0x102c54c844f08a7 0x37e41e089f908f6))) (q (q (w 0x2cf2227caf91516 0x2b0c31a447b9a1a 0x228c56b85b90cae 0x2b0623e84549363) (w 0x16943e686f91bc1 0x14bc03d862d0b6e 0xe7c2008b2f08b2 0xf041d98a991412)) (q (w 0x12b42cf8a970742 0x113c2558a93093e 0x2b0e57c8a8b13f2 0x115420589dd1531) (w 0x2b8c57c89f91516 0x12b457c8a971586 0x2a2c4fc844f093e 0xdf465f86569587)))) (q (q (q (w 0x1fbc3f187690fe2 0xe7c1f181dd165a 0xa46f247f188ea 0x1fc41c9847a9667) (w 0x22940e98827152e 0x12ac450849f0916 0x1fc644f8a8b13f2 0x27e457c83fd08a9)) (q (w 0x1f546928b80967b 0x11d457c86350fc6 0x1f5630181d3104e 0x8c22a840b1531) (w 0xe7c27987d51616 0x2be454b87f1167a 0x26c424f84ad0b3e 0x180c0e9882708ea))) (q (q (w 0x2b0c44f8b0f114a 0x27e425588a11526 0x1f56227848b1516 0x26c43ea83b308f5) (w 0x2b0c44f84750c06 0x12ac24f88a11526 0x2a5c587844f0916 0x209c4fc8af91516)) (q (w 0x113e452859f03a6 0xe7c23dc4311a89 0x2a5c1e083b31532 0x2bec57c85f91516) (w 0x2abc598839e8fab 0x9ec3ea8b5b0862 0x12b424f85f90bfe 0x27e457c8a8b152e)))))) (q (q (q (q (q (w 0x3646f447f195f6 0x2bec2988bb709de 0x1fc44fc8af91516 0xecc583444f889e) (w 0x17c54c47f189d6 0x1f546ef845d0052 0x1fc4256849f0bfe 0x2be45458a9715f6)) (q (w 0x2c1444647d593f2 0x1b2c35688a30f8a 0xd2c36a47c5889e 0x1fc63f7876906f6) (w 0x1fc44fb86ad1145 0xb4c15d47f188be 0x1fc4367834906da 0x227c0ea87c5111a))) (q (q (w 0x155423e83e310d6 0x17451b852f073e 0x117c5998a9900be 0x2be454b845508ba) (w 0x127c25681d3104e 0x2a2c4fc84ab1526 0xbc23e2c44f0faa 0x19ac1828657158a)) (q (w 0x14ba3f8c6ad0d6a 0x12b41e08a991bce 0x1f141d9844f14be 0x2a5c4fc8a8b15f2) (w 0x18ec3008d828f8b 0x11f44ee49b188ea 0x1d843f289b1113e 0x27d458181d91bea)))) (q (q (q (w 0x14841cf8a990766 0x1f141fe840b0a4e 0x12ac24f88a11526 0x2be45458a97095a) (w 0x2c3c4fc81d3104e 0x37ea0e9c44f0faa 0x27e457c8a8b150e 0x366452f47c583a6)) (q (w 0x2be45458a970f8a 0x74e0e9844f13f2 0x113e1cf83e31a45 0x1f162758da709e5) (w 0x226c3eac3bf0b6a 0x27e42058a8b03a6 0xefc2da49b195f2 0x14bc217844e9527))) (q (q (w 0x27e46bc8a97146a 0x74c44d8a8b1362 0x74c44d8d4715f2 0x74e4fc8af91516) (w 0x16d42db820f1385 0x15ac0e9444f8b5a 0x1f263e485aa83a7 0x121a39fc73f051d)) (q (w 0x29241be49b1884e 0x292606d81f493f3 0x14c429784cb1a31 0x2a5e16982b69517) (w 0x116a54cc6690cc2 0x12ac3344aaf956e 0x19841698668956f 0x9b45684ac38956))))) (q (q (q (q (w 0x2b0c15b8668958b 0xc344fc4af98956 0x16d4121822693f3 0xefc2794afb8b5a) (w 0x74c1b788f89607 0x2c2e0738146960b 0x51a587c0e109dd 0x2c12599cc5f099e)) (q (w 0x27c55a4b058aca 0x2cfe1f186b4967b 0xa3c178807b1825 0x304e01689f4975b) (w 0xdda65fc3b915f5 0x10d43174cdf8ed2 0x17fc69685f899c7 0x34661b788f49a1b))) (q (q (w 0x213a692c56903a6 0x1dea696c857023e 0x28fc0f883351526 0x74c04f809d00f6) (w 0x351e0dd81d2866b 0x13cc0a583b30089 0x440ee8335060a 0x27c51f81fb0136)) (q (w 0x27445481d3013a 0x351c0e98d25013e 0x27c04e884f06e2 0x29b251fc1d31a4a) (w 0x13d60b9836f09ea 0x74c6928b05147e 0xdbc5364a3f9a8e 0x349427a8b049af3)))) (q (q (q (w 0xcd227acd4703a6 0x2741b888a9061a 0x440ec81d3013e 0x26c04f8a3f09ea) (w 0xcd60e98d25013a 0x15a44568dbb11e9 0x2c140de817706de 0xdbc53681d3066a)) (q (w 0x35e40e944f583a6 0x11641ee8a8a947f 0x102c0bb8d4788ba 0x360e1b788ac9af3) (w 0x14c26bcc1231af2 0x102c0bb8a6794ce 0x36ec45f8d789b77 0xee41cf48bf8246))) (q (q (w 0x28fc45f8d189af3 0x15a458281d309ea 0x47c53644f5866a 0x13d40b981bd06de) (w 0x5ce58281d3066a 0x17fa19ac3bf15f5 0x84c56844f58812 0x6cc0e948bf8436)) (q (w 0x10d42ae41b382e6 0x195a536c6d70daa 0x18042fe4d198b12 0x74c0da81729b77) (w 0x116414e845c9bbb 0x377e5538964853b 0x27e2397c72f0dd1 0x102c4544de18432))))))))) (q (q (q (q (q (q (q (q (w 0x13bc6d4829d095a 0x23840da837111ca 0x6cc1b881730aca 0x1fcc32d4de583a6) (w 0x37a60df89f88cb7 0x299e0d9840b14cd 0x37a26f6c6f90515 0x379410c817301ea)) (q (w 0x37a42b288589bd3 0x299e0e9811714ce 0x48c5338de1109d 0x6fc07a811f022e) (w 0x299e6f281d302e6 0x36a427784ad1159 0x102c47e829c9bcb 0x299c582836f1bca))) (q (q (w 0x325a533c1d30366 0x102c1cf877b03e2 0xa7424f84ad07fa 0x255214ecda909de) (w 0xa72582c5991a46 0x6cc0b98b05036a 0x13ca0d9ca6703a6 0x6cc58b83bf1bba)) (q (w 0x164456841b394ce 0xf7c27941b5870a 0x6ce0d98d24853b 0x16d2533c6cf1a01) (w 0x1a92568c02b005a 0xa741cf4b178cda 0xe4c5038d6c9a03 0x74c0db81b29a4b)))) (q (q (q (w 0x1554297417382e6 0x117c31d41b382ca 0x14005812e836f 0x35b622f8d4e83a7) (w 0xdea6eec4cb096d 0xedc5884de58ebe 0x5ce0b98a3e9623 0x28fe1cf84a51be5)) (q (w 0x11f45fc83df08b5 0x15346138df29bd3 0x17342d74c27872a 0x37d61b688e09be3) (w 0x191a6fbc3df0795 0xd8436a4df98bae 0xb342cc88cb0c3a 0x1ac45af86ad141e))) (q (q (w 0x19fc331866101c6 0x17ec21585fe9bf7 0x20404788269bfb 0x224403e88329bff) (w 0xe9c2254e019bfe 0x381639d82909c07 0x138a703c08f1379 0x18642fd4e09820e)) (q (w 0x29fc409889e9c17 0x29541764a7f91d6 0x18d252ac8eb14fe 0x29fe176874f1552) (w 0x23c4437853f16e1 0x28a453fca7f11c2 0x16d422f820f14aa 0x7d456883c308b6))))) (q (q (q (q (w 0xfac2db829f081a 0xf1c57d4a558b3e 0x21fa5b8c413000a 0x29fc4a5889f02aa) (w 0xfac2db829f14aa 0x2b4422d845f1452 0x7d41e185b5041e 0x940a281bf081a)) (q (w 0x7d41e185b51b4e 0xcbc0cf8b71081a 0x1294267836f0686 0x2d141cf8d5d16ae) (w 0x382c182848b1bf6 0xa0c30085ff1bfa 0x283c12e85fb050a 0x2d7c35882cd1196))) (q (q (w 0x198407186ad0b32 0xe9c5dc4a558cc6 0x224c44f889b1122 0xd407a89a494ff) (w 0x290c1828e01014a 0x23ac6a6893a814b 0x1d943898aa90c6e 0x2f403d837d0ebe)) (q (w 0x8a45218305014a 0xdbc0fa8a7f039e 0x283c4698c47081e 0xfac331866101c6) (w 0x73c4d240a58c02 0x2dcc44a476582e6 0x365c7008765114a 0xcbc07a813f0186)))) (q (q (q (w 0xf9c182836f053a 0xf8c05284ab07c6 0xe542e983df07ce 0xfac142828114aa) (w 0x37ec6fe85ff0bf6 0x97470585b70916 0x1ac416688cb141e 0x38c356859916be)) (q (w 0x1eba052c6630cc2 0x1d964b0800d0012 0x23f400680091159 0x132c25c4a55801e) (w 0x343bb4a7f8a46 0x226400788990012 0x19342188acc96e3 0x200c3534bb98c92))) (q (q (w 0xb3417b83309007 0xf0c01a4d97847e 0x383e64b83c69c1b 0x1a52708c4cb0969) (w 0x34543694b199632 0x384e2c785231a2b 0x1a4a70ac61d0bf5 0x11d449446939632)) (q (w 0x14ec4424b1988d6 0x14ec4384e178a72 0x386e53a84489c33 0x83270ec6150c91) (w 0x111a70fc6f10f86 0xe84226444787e2 0xe8460f87a69c43 0x15244a84c1f8a32)))))) (q (q (q (q (q (w 0x24aa70bce1710ee 0x19fc36a4b1d963a 0x1e663cc8d909c47 0x1232712c58911cd) (w 0x18aa713c3f307da 0x180c44e462b886a 0x1b5431586d69c53 0x13bc5d781288c57)) (q (w 0x38b613d8b709c57 0x31842178a5f0ab9 0x5b42974e2f89a2 0x5c01b4e31881e) (w 0xe64243401787b6 0x38d612286489c67 0x38de04a80990eed 0x18da71cc4690b09))) (q (q (w 0xf745514e3b8b72 0x38f62ed85af0b5a 0x38fe149829516e1 0xb9a720c0410289) (w 0x2c02173c2c10192 0x1b62628c61518a2 0x1922717c6d51c5e 0x5cc4e34e438b9a)) (q (w 0x15bc1f88c0c9c8b 0x391e032817c981b 0x3926346835d0da9 0x1ac418281d71811) (w 0x175c630886b02e6 0x33d434688990c9a 0x392c32086ac9c97 0x39263468e490c7e)))) (q (q (q (w 0x35aa725c2450c9d 0x13ac4494d6b8bb2 0xf7427f8cf90916 0x226c1cf89c91522) (w 0x19342d7862108be 0x212c0b981db0c92 0x8fc19682451142 0x1ad4335867f0d16)) (q (w 0x2dc42ec8d0716be 0x1b52548c8991c92 0x2a444464d078c2a 0x39261f8851c9523) (w 0x14b2726c485073d 0x1c1e44e4f82de 0x1faa728c4b918d6 0xd9436b47eb8c06))) (q (q (w 0x2945e386629ca7 0x39560ee8826978f 0x225272bc36d1119 0x2c6864e598a72) (w 0x2dc472dc221056e 0x198433486831756 0x397e5e48b709cbb 0x11ec2fc4e618d06)) (q (w 0x2f2c5b8447b881a 0x11ec6178dfb0552 0x2f4c0718777081a 0x11ee1e18e610cc6) (w 0x17e43bb83ff1aa1 0x226423d827b04be 0x1dda23dc3b50786 0x37f4206839f0952))))) (q (q (q (q (w 0xf0c44c847b0bfe 0x17542d7447b876a 0x17e430f8e5d16e2 0x1a0c1cf8dfd07fe) (w 0x226423d86610d02 0x34e223dc3b50786 0x146428d84f90a02 0x203c3cb8a2d09c2)) (q (w 0x67c435853f0d86 0x12c407088951452 0x122c4498897111e 0x34e66a287768c3f) (w 0x19ac34c82dd0c3d 0x34e425880d711a6 0x10c430d88a517c6 0x17e430084350872))) (q (q (w 0x22641cc841907fe 0xb76451843d0bce 0x187e435834b033d 0x10342ff8bab1119) (w 0x34e65f884a90eee 0x2dc42e88e5b0b5d 0x17fc617827b1756 0x28044464d518bf2)) (q (w 0x1a243428d51081a 0xe7c5f88d390cc2 0xf0c1da847b05ba 0xb761d08899077e) (w 0x98a23dc4ef078d 0x2d641cf4d3980ce 0x2f8a72dc8990806 0x104c1cc88bd0db2)))) (q (q (q (w 0xd1c1de8e5b193e 0x2264446833d1402 0xcf603385f705ba 0xd1e1e380070969) (w 0x22f61e284af0eed 0x396e1cf8403068d 0xef45f384b10eed 0x2fc445e8e5b0726)) (q (w 0x17dc033833d0cd2 0x1dda19ec2dd1132 0x32b665684b1081e 0x113472eca25051d) (w 0x2bc402d80bd1bfe 0x35543bb4dff87d6 0x2dc411e8dff0826 0x2f8c169861d0d96))) (q (q (w 0x83c65686610cd2 0xef41f08c971486 0x22641ca83dd0772 0x17ec16e88910742) (w 0x11ea6aac33d1bfa 0x179223dc00701b6 0x20ac5e782011c16 0x1a1423d8777078a)) (q (w 0x103c25286610d12 0xe7c5f885fb05ba 0x226419e8dfd1aaa 0x1b1429f861e88f7) (w 0x13544df880f0d86 0x31fc33088a50cd6 0x16c03283c70942 0x2254209856f000a))))))) (q (q (q (q (q (q (w 0x35541cf8b5708f6 0xcf42fd8dfd0c02 0xcf616e88911132 0x31fc33086891aa1) (w 0x11ee1cc8bf10942 0xcf42ff82611119 0x11ec6748be28c3f 0x17e444c83c5117a)) (q (w 0x186c5f1447b867a 0x22321a3c39f068e 0x17e413d882b055a 0x35465f883990bfe) (w 0x18d423384631ae5 0x1e6c3cb8aa91002 0x524425850309c2 0x1984126848b099e))) (q (q (w 0x1854342889f0bca 0xd1c25e8d510d72 0xf1c2db80270062 0x187c23d8893179e) (w 0x223c44c88950ade 0x22441d08651112e 0x17e430088a305ba 0x1a14415424d867a)) (q (w 0xe6425286610d12 0x13e4280876a868f 0x1e5c1fd84e10f02 0x11b431a87e314ea) (w 0x92424580bd104e 0x186c44f85e517c6 0x10643d684390862 0x2b440138347073e)))) (q (q (q (w 0x290c5e783c70b6e 0x225c44788991126 0xb7444883a10bce 0x17e413d86011146) (w 0x934288833d0bfe 0x2cac031847a868f 0xcf42ff824d068e 0xd1e39d828a849b)) (q (w 0x290c19e85ff04a6 0x325c10783b905ba 0x9ec72f424d849a 0xef465685f90bfe) (w 0x1a0c34082dd0726 0x1754716433d849a 0x396c5e78dfd0bf2 0x226445e833d073e))) (q (q (w 0x934341868105ba 0xcc5d58262867b 0x9345b885d50b5e 0xcc159877687f7) (w 0x2232231c5af199a 0xe7c6fe83fb04ba 0x93434186811132 0x80423143fb8cd2)) (q (w 0x19a41fd85d31cbe 0xcf61268683067a 0xfee33182a90149 0xcf6126833d178d) (w 0x2dc430e8a110bf5 0x37ec33182a91796 0x2f1c12644638cfe 0x325c17b86b488db))))) (q (q (q (q (w 0x11b4340839f0ba6 0x2f2c5b8825f1bfa 0x93419e88990552 0xe7c2e98d0e85ef) (w 0x1a0c15b8bab1bfa 0x2c00288990d02 0x29417b824d067a 0x32b217bc24d05ee)) (q (w 0x17fc6fe839f0772 0xcf400282dd1132 0xb7617b8bf10cd2 0x1a0c16e825f1cbd) (w 0x93419e82f70cc6 0x185c2e7839e849b 0x17941c98c2e85bb 0x1a0c17bc68705ba))) (q (q (w 0x2dc4154866317e2 0x19c12f85f915f6 0x16d41218899000a 0x98a19ec24d0b5a) (w 0xab4131446d9ba6 0x1a2417b447b8cc6 0x17dc5b8846d08f6 0x16d4121889904f6)) (q (w 0xbde19e824d0b5a 0x2022280c36d04c5 0x140e18786a51bda 0x94c10785ad0b6e) (w 0x140444588a30cd6 0xcf4103846d08f6 0x2bea236c24d0b6a 0x133425a80071cae)))) (q (q (q (w 0x22bc3bb447b849a 0x11ea30fc0e30a03 0x174c1cf84030f8a 0x187c3318bf10d32) (w 0xbdc2fc833d1132 0x11b45b886b904ba 0x9342d685b50486 0x1c1598afa88f7)) (q (w 0x1b62280c5b50a02 0x1ea428c861f8a66 0xbdc2fc83eb136e 0x12bc514848b04ee) (w 0x12c444a847b114a 0x97419e85010cd2 0x16d4121846d16e2 0x222a17bc24d0b5a))) (q (q (w 0xbdc3bb82250a06 0x11ec452867f1146 0x140433186690cd6 0xcf42368b7104ba) (w 0x90c10785b704a6 0xbde12685ad0b6a 0xbb43a78aa90c6d 0xbc0a4884b0626)) (q (w 0x222c2da820f15f6 0xa7c15482cd05a2 0x2dc41f386870cc6 0x1874451889f0bca) (w 0x90c2db84630c2a 0x180412685ad0b6a 0x201219ec2f70bf6 0x2bc420680bd1c02)))))) (q (q (q (q (q (w 0x83c2d685b70a02 0x18042ff824d0b6a 0x1cba231c2f70bf6 0x13c12c83090622) (w 0x1d4c145828f05da 0x222c31b87ef0df2 0x198c14f84630562 0xe541f183e70d32)) (q (w 0x225c44388a30bca 0x90c10785b70bce 0x180412685ad0b6a 0xa041358207113e) (w 0xcf46fe862f050a 0x29219ec2f70bf6 0x16b42e9839f0d02 0x226417b8dfd049a))) (q (q (w 0x118c158888c88c7 0xcf42e9839f17e2 0x37f412685ad1132 0x3ec22742b185ee) (w 0x52442584fd0626 0x16d457d802f004a 0x198425088931116 0x1a2415482cd05a2)) (q (w 0xb744518b7117e2 0x226415885cd1c16 0x9342d685b50486 0x13ca126c2f70bf6) (w 0x102422c42b18602 0xb7635a88a285a3 0xbde63083670db9 0xc4e0ed830d1811)))) (q (q (q (w 0xcf62c489d51039 0x219a227c3e30bc9 0x215a231c4fd09fe 0x38c15e446d8a1a) (w 0x24fa23dc2d30cbe 0x25ea236c46308da 0xf7c5dd450187e2 0x13fc430450389d6)) (q (w 0x1e6e08e88928c6b 0x198406d82ff152d 0x20165f884a109de 0x37a2415c24d1141) (w 0x17645dc48af8726 0x16742cc86ac917b 0xdfc1d18cca93ab 0xdc44464a298b26))) (q (q (w 0x395254bc36d1487 0x186c36c4ad1839e 0x23ac23488dc9757 0x32b6075814c978f) (w 0x1bba665c08f11b9 0xe7a687c7750106 0xcac6564d518d22 0x43408988a89aab)) (q (w 0x178c1f3814c9bd3 0x190e14086429bdb 0x29fa533c4d114cd 0x16645ef4a7f81c2) (w 0x5e119801697bf 0x37a2119c09b1c6d 0x1a145f24115822a 0x232e00788ca97cb))))) (q (q (q (q (w 0x38226f4c47d1bf1 0x15b46c84dff8aea 0x2e262b78b889b23 0x300a627c571189d) (w 0x159c6704c038ade 0x32be2b78cae99c3 0x334a673c39719cd 0x15d46a64cd38aea)) (q (w 0x35362b589b68aeb 0x2f8a0dac1ef0369 0xe0c58d4a9b9536 0x34c61ce8d309637) (w 0x207a3bfc3810efd 0xe74613481f8ade 0x38260eb8ba2984f 0x22f217bc20905ed))) (q (q (w 0xe9c51448bd8402 0xea62b983a89453 0x30fa5f6c39317d9 0x15343334c3f8b2a) (w 0x36962ca8da48ccf 0x2a5245fc1e9117d 0x15946954a958b26 0x4b400381309a57)) (q (w 0x4c62ab8c64825b 0x38e22b6c56d1b29 0x15bc62a4c658ad2 0x295647e8a5498ab) (w 0x36565f886990cc5 0x5f6002800702f9 0x273a716c5330a59 0x16242d34e3784e2)))) (q (q (q (w 0x39562048d469c73 0x396e497846b108d 0x16a2566c3931599 0x166c3244e5f874e) (w 0xe9c4b94e618b32 0xf242794e63925e 0x2b3656685e29ccb 0x399e2d78c970bc9)) (q (w 0x39a64b985b9130d 0x2f0651f8a5f1781 0x34e62fd8d390bf1 0x18ba649cc930b91) (w 0x260a735c5fb1bfa 0x25e2736c96f0b72 0x1b5a737c96b0b72 0x3c3ff436986d2))) (q (q (w 0x39c64b28009001a 0x1b8a707ce0f0b69 0x17d2739c005081a 0x13342774e7587e2) (w 0x39e61f380469cef 0x212a03cc43900f1 0x124c32b44398f36 0x188c3498d1e8f37)) (q (w 0x27a64f480ac9cf7 0x1a5a73ec00f03e1 0x1c8c3ac4e7f899a 0x3a0633688ee8eb3) (w 0x1982741c5b90d49 0x12ac5d74e858956 0x3a260b7852e9d0f 0x3a2e060803f16e1)))))))) (q (q (q (q (q (q (q (w 0x17f2746c40f0f75 0x2b6c5964ce399c6 0x1a4c36a4adb9646 0x163c53f86d69d1f) (w 0x3a3c6c486949d23 0x1a2c3584d898c56 0x2b365668bb89d27 0x38b25dcc3eb0a61)) (q (w 0x20445724e2d8916 0x160c50c8ae49023 0x2b961d388909433 0x2272645c3a71915) (w 0x1ac2126c8a1049a 0x48c6964e95865e 0x3c4274d2d89b2 0x2174004885d001a))) (q (q (w 0x34004880a90bb 0x7ca74bc959001e 0x22ca74cc00f0012 0x248c007800d0012) (w 0x249410c88dc9d37 0x3a7e2e68ccc9d3b 0x172a750c67f0d5d 0x3dc42b4c37986e)) (q (w 0x3d42774ea3820e 0x5cc6de88529d4b 0x1f840ea80109b7b 0x756006800f0012) (w 0x23da753c15510e1 0x3aa6429888d01f2 0x3a8c42880f911bd 0x86407b885e9d47)))) (q (q (q (w 0x3c004877a9d57 0x1d924aac955001a 0x86454e4765801e 0x23fc44680f700fa) (w 0x1122756c853105e 0x25c2512c28d144a 0x1932757c8ef0432 0xf7c4c44eb18902)) (q (w 0x3ad61ee89889d67 0x2cd47598b57073d 0x26d2759c4ab0a5a 0x2fca4dacc65011e) (w 0x23c2264bf38aee 0x41c1784eb7874e 0xa2c0278ac49d73 0x29242774ebb851e))) (q (q (w 0x280c3358c149d7b 0x30564d386f30d4a 0x385275fc2ad1909 0x71c1bc4e1584ba) (w 0xb240fc4ec1861a 0x7ca164c5970462 0x2a72761c1110236 0x1dc2ad4ec5811e)) (q (w 0x171a763c19b032e 0x1f44d24ec987b2 0x3b3612282989d97 0x2fc05d82470531) (w 0x3b3e1878c08848f 0x3b46195832d1d35 0x280a769c07d1125 0x1f7c3074ed58ea6))))) (q (q (q (q (w 0x1f7e2a087708c1f 0x2ff2633c31d18cd 0x13c12c4bfd869e 0x15142a087749daf) (w 0xa2c76b828e9db3 0x2e762848b9c9daf 0x387a3efc5450fbd 0x1a8a70fc66d0cee)) (q (w 0x6c10e4edb87ae 0x1bc276ec28b051a 0x2872184c3110612 0x33c58d4edf82ce) (w 0x30f60b78c3c9dc3 0x1cae374872b1db9 0x2c3276ec07b08b5 0x26455a4ee38962))) (q (q (w 0x353e03d8d4e9dcb 0x372a773c7d90be1 0x117c5d94dcb8812 0x3bae2058da69dd3) (w 0x1162776c4091765 0x126a777c0950816 0x17343574ef1897e 0x1c7e38f87dc9de7)) (q (w 0x2e623eec32b0d61 0x17f277ac56b039e 0x191a77bc6170806 0x12d277ccb3707be) (w 0x1b8277dc66917e2 0x2c6c28d4efd8206 0x38762e88e1c9dff 0x3c061f383e50c99)))) (q (q (q (w 0x2d7a781cc7514bd 0x5cc40a4f058cfe 0x130e261867c9e0f 0x33f233ec67f0dad) (w 0xf4c2e54f098742 0xbb22e5c5a70b56 0xbca785c3110422 0x3bf2786c2910352)) (q (w 0x14242c04efd81fa 0x3c4607a8a409e1f 0x337e0b98cdf0dbd 0x1972789c68b15c5) (w 0x162c261c6590986 0x1ba437887250ffa 0x3c5629385fe8b17 0x3c5e04480830dd9))) (q (q (w 0x1b5a78cc0e3056d 0xf5c2e44f1b8d0a 0x3c76138863b0c6e 0x224a78fc6150c95) (w 0x18c6a34f219d46 0x143a791c5ff15e2 0x17f23d0c3910f42 0x335a792c2750502)) (q (w 0x335e325864d0c4a 0x335c726c4831c99 0xa54149872099af 0x3ca603a80be9e4f) (w 0x3cae16c82d50da9 0x2872796c5890cb9 0xc146044f2f821e 0x5cc6144f3182e6)))))) (q (q (q (q (q (w 0x3cd61548c849e67 0x19ea589c4851625 0x19ee35286a9098e 0x3cde2e784850c99) (w 0x115a79cc1e30339 0xc144d14f3b87d6 0x18045a086369e7b 0x3cfe346862a9683)) (q (w 0x318a7a0c3050d69 0x1f5c2fa4c639626 0x172a7a1c5891032 0x17ca7a2c6f10fa6) (w 0xc846564d4f9a9e 0x3d26187886e9e8f 0x253a5d0cba1054d 0x16ca7a5c9870a72))) (q (q (w 0x17447584f4d8742 0x1b9c386815c9e9f 0x37142ec88ea9ea3 0x57438787949ea7) (w 0x139a3cac0cf093a 0x2e827aac37f0706 0x115a5d0c1ed019a 0xc2c1be4f578742)) (q (w 0x1d663ac83589eb3 0x1b1a0cfc059033d 0x1f450b4f5b8a72 0x3d761aa8872942f) (w 0x2927afc3a715cd 0x177435a4f618cbe 0xa0c13e8e429ec7 0x13ec2328b869ecb)))) (q (q (q (w 0x11a442043a38746 0x2d9258ccb191066 0x13f44bf4b6582aa 0x3d9e2c2858308ea) (w 0x19327b4c0891b85 0x3dae24085d9052a 0x222a7b6c077073d 0x36d44284ccb9996)) (q (w 0x83c7a64db595c2 0x3dc645c8f509edf 0x136475180fb1095 0x3dd604781ae9ee7) (w 0x1f7274cc00d1d31 0x19fc4694f778d1a 0x3de608388ea91a7 0x33a66748d290bf1))) (q (q (w 0x333252dc21914b5 0x2246874d29847a 0x375c24c84bf0836 0xf5438e851b0a3a) (w 0x271c36f8b6d14f2 0x343e0aa853b1032 0x3dee14982951195 0x1bc27bec3a10ad9)) (q (w 0x14ec5b24f7f86a2 0x1e7428984e296cb 0x3e064db8b6d1376 0x3e0e10c83a70679) (w 0x27223b2c9610ec9 0xc3c4164f8588d2 0x301c38c4f87908a 0x3e261878b98980f))))) (q (q (q (q (w 0x17de03385f7191d 0x3192647c2951c39 0x26b270ecbbf0f72 0x31923dccc650f72) (w 0x2e327c5c4691b16 0x14e441b4f8d87e2 0x135406a4f8f908e 0x396672c88a49f23)) (q (w 0x3e4e43f83551301 0x1dd27cac9a318c9 0x244a2a3c5470a86 0x3e5e1c1890f18aa) (w 0x228a7ccc34d0de1 0x375a7c4c88b1f12 0xc6c5fe4f9b8e3a 0x86472e8e029f3b))) (q (q (w 0x165c2c986a29cbb 0x1bfe37f87009f3f 0x2382380c5cd0d69 0x1ba27d0c931020e) (w 0x30ea11bc6e1046e 0x1b1e36186c70846 0x3ca2523ca471d71 0xf441d84c3b8526)) (q (w 0x73c523837c9e53 0x29e420d851c9f47 0x3e9629b8819138e 0x46404c82251c19) (w 0x5ac76f4e0d8072 0x3e9e22f80ba9dbf 0x3b627d4c0750339 0x1c0bf4fab97fa)))) (q (q (q (w 0x2e9c4784fad800a 0x3ea61b38fa89f5f 0x3ec62a780ed0331 0x66a7d9c0eb0285) (w 0x34227dac0eb06ca 0x1c2c0854325864a 0x18741b38e229a13 0x3ee607581469f6f)) (q (w 0x3ac27a7c2951e9d 0x2ea7ddc2950bb6 0x18641434fbd80da 0x56a7dfc07504ba) (w 0x20920adc6e70e1a 0x3c3a386c1d703ba 0x1a0c3584f0f88ca 0x86472f4fc18656))) (q (q (w 0xc3c27e86a89cbf 0xd7c1ad8b709f87 0x249c30189289f8b 0x3f261ad87209f8f) (w 0x24b27a4cf491105 0x39c27e5c8dd061e 0x5327e6cdc5061e 0x17543574fcf81da)) (q (w 0xd9452a46af865a 0x3b40d04fd186ce 0xcac1968b709fa7 0x2400787be9fab) (w 0x75c4394fd7801a 0x3f6e0208fbc9fb3 0x198433180e3141d 0x3f7e14080b89fbb))))))) (q (q (q (q (q (q (w 0x232a7f0c07b08ad 0x123c3b64fe386c2 0x3f9e2df8c7c9fcb 0x2e227f4c3290e01) (w 0xfd428f4feb8a76 0x9d474c4fed82b2 0x38e27f8c2491fdf 0x3e6c3d54ff38432)) (q (w 0x375a3d5cfeb0386 0x20923a6c53b0e9a 0x399a412c1c3039a 0x232c77d4f9b844e) (w 0x20946f188269fd7 0x23d4047888c904b 0x94c30089ec9bc7 0x73c0ed884a93db))) (q (q (w 0x13fc07c8f809feb 0x3fae0078fea9f03 0x3c00680091175 0x25764ae8fd69fef) (w 0x241a4a2c9451fed 0x1c246754fd78a1a 0xc8c6d04ceb8e3a 0x3f5e7eb88529fef)) (q (w 0x24ba7fcc5491105 0x25027fdc8730a92 0x261a7fec86909fe 0x7644254ff99ff2) (w 0x72441141d9839a 0x20da0ecc1d9104e 0x24ba7ffc91f0102 0x1e9472450019f8e)))) (q (q (q (w 0x134c07847a5835a 0x3432801c197033a 0x232c53850058812 0x13262648d72a00f) (w 0x39ca804c6151a71 0x30b4297500b95e2 0x403e2148068a01b 0x20ba808c42f0ab5)) (q (w 0x14aa809c1af00fa 0x1034699452b82da 0x31b47758a349a67 0x348c4ed844f17c2) (w 0x399c2cf83bf160a 0xa4402981ac93b7 0x26dc36f86f70df2 0x2c744e84b058106))) (q (q (w 0x11ac70d4b1d9c0e 0x9842ff4e1b8f62 0x340048e7c9dd7 0x40566f181ae9cfb) (w 0x1a5270cce1911f1 0x10ac5fb46959cee 0x39de1df8a350c96 0x200423784730991)) (q (w 0x26fc4e48b6d13ae 0x55447c44c98b72 0x16e457a501790e2 0x4066019822a95eb) (w 0x2e9257ec58915f9 0x9242d7501b8c06 0x7cc2ff501d8442 0x282e505828ca03f))))) (q (q (q (q (w 0x408643184ff1275 0x408e42984ff11ed 0x241a812c66d13ad 0xf9402350279b7a) (w 0x39e2023c0b9017e 0xa1403c43e5849e 0x34b608b8d2c80f3 0xb2273cc5991d65)) (q (w 0xb8c7b942c983d2 0x3dce1b18fd09d67 0x111a701c5731c05 0x15c47f644478ade) (w 0x3ade2b98eb68ae3 0x2e72762c5771d89 0xa4c7df4b9d8ad2 0x2a967308aa49f7f))) (q (q (w 0x324a67bc39719ed 0x81c73d4c938b26 0x387e0f78e1e9cc3 0x3dc238fc5950e3d) (w 0x72c50b4e7b921e 0x3b2e0e58eca942f 0x26d22b5c56b1949 0x7dc78e49b58ad2)) (q (w 0x32961048cd683ef 0x381a5b2c56516c9 0x159c7b345778aee 0x1e662b287988acf) (w 0x1d3266bc5731f05 0x714675474d8aca 0x33ae1688d76838b 0x343a6b9cf9f1ae5)))) (q (q (q (w 0x15a478745658aca 0x343e1af8fbe8ad3 0x387a2b7c56f1c91 0xa4c6524d778b2e) (w 0x2d960e18b64994b 0x322a3a6c1c30e99 0x70c2b245738ae6 0x322e1ca8e328acb)) (q (w 0xdfc48b856d1219 0x387e71d894a9c0f 0x3542719c27b1d31 0x82c52f86d71afa) (w 0x3c3e13a82669c93 0x307653c87f31839 0x2432572cae51135 0x13f447b4f1d9eaa))) (q (q (w 0x1d0e00187429eab 0x112552cacd1549 0x2e8c43840459e02 0x13f44a04acd9212) (w 0x3c0626489729747 0xeba618c3a11861 0x30fc31b4f678efa 0x2c0c12189da9ee3)) (q (w 0x14a24edcd231526 0x1f46eb4d238956 0x3e0e47c8871105e 0x253a7dfcb571535) (w 0x10ea70fc9471c3e 0x13f4738407380e6 0x13f449d4fd18e42 0x3d544834fed92fe)))))) (q (q (q (q (q (w 0x3e0e7c1888ca053 0x240c47f90251209 0x7cc73550259212 0x40b60908a6ea057) (w 0x214a817c3711fe9 0x246c780503183b6 0x40ce26886649e03 0x273a81ac06d1e71)) (q (w 0x2ff440a49cf9236 0x273a81bcb6d1db2 0x2ff43ba49cf91aa 0x182c40888c11222) (w 0x39b42dc8e690b8a 0x15fc31e863b0b26 0xdb48124e6d8af6 0x40e61828302a04b))) (q (q (w 0x273c47988ab187d 0x18dc237859504e2 0x1a8418d831713fe 0x1f8c3af837d102a) (w 0x273e2848505137e 0x14144df87e31cda 0xdb481289030a12 0x409633689049cdb)) (q (w 0x3c043608e3b11fd 0x2db43f188011f3e 0x3c0632889bf102a 0x38ec31e84731b49) (w 0x16e44c7899113ae 0x206c3e389bf0fc6 0x40ee1b8889a9b4b 0xc6c6d283711149)))) (q (q (q (w 0x3c040e7903b1592 0x34f26d2c36d1cda 0x36944814e6d82da 0x278481d4da586da) (w 0x36944e7857f039e 0x273e1b6890306da 0xd2c71d86010db5 0x20543f1866b0a66)) (q (w 0x1b6e4df89d716da 0x21ec4a3856512dd 0x230448889531136 0xecc51b839e9b4b) (w 0x3cbe08e8f2e9e03 0x58e0b881630fc1 0x14bc24585331789 0x35d431e41718a62))) (q (q (w 0x35d604a8d56978b 0xc6c18b85951c6d 0x38ec237898f1322 0x1f8c4ff87c706fa) (w 0x26fc40d88150ebe 0x1b6c28285090b72 0x1b6e4e7836d11fe 0x50a4c8c4691b65)) (q (w 0x3a4e7c0e703c6 0x31847d4819b06ca 0x36ce073803f0082 0x38de27e84ef11ed) (w 0x40ee06c8f2f109d 0xdb436d81cf1485 0x290e27188f68db7 0x1b6e36d836d1205))))) (q (q (q (q (w 0x10e281ec11d1fad 0x199221cc0f51376 0x78c0cb503f8942 0x75c0e7886aa083) (w 0x41160e78890a087 0x226a823c5550a59 0x73c3bb5049839e 0x413682181672097)) (q (w 0x78c827c0410175 0x414e1b68906a0a3 0xacc68846db8db6 0x26dc3d48c4a9a23) (w 0x3992625c9bb01ea 0x1dd2732c4b9072a 0x7bc32e50558a6e 0x1dd4377905783da))) (q (q (w 0x15b408280ff074a 0x350a1d2c4931b22 0x124c7964d4380ce 0xc6c2df90369e5b) (w 0x269c3368b6b0d46 0xe9444850379036 0x2fdc47f83a5995e 0x35f4482856d0742)) (q (w 0x14dc22f890906e2 0x381c7cf85330a6a 0x13f45d38b6d1392 0x26dc3ce804911ee) (w 0xdb440d87f5134e 0x2e9c4844caf8db6 0x4745b48852a0b3 0x2e6282dc9bf0ebe)))) (q (q (q (w 0x1b5c2d2834b0d3a 0x12e426683a119f2 0x162427784f30916 0x206c3e3800b1202) (w 0x41645b6853320b6 0x242282ec8ff120a 0x417e22f89c70a72 0x30a436b48c7918e)) (q (w 0xe741cc88c71853 0x12e426684cb072a 0x32bc82e903d1c6e 0x32be1b686db0016) (w 0x220482ecd052011 0x41746d25061930a 0x41842b683a51cc6 0x381c7cf83711a8a))) (q (q (w 0x14d429d853708be 0x1e744d387f50a66 0x206c5d38b6d1392 0x23dc27e8049136e) (w 0x369673284ee874b 0x272422f8d4520b6 0x417c6a24e078016 0x12e426684cb1602)) (q (w 0x381c81e8e371b4a 0x32bc1d2800b0db6 0x23fa1d2c6db06da 0xf3c455848d075a) (w 0x32be47b84e509c6 0x381e1f88de30899 0x1b843fb8fe70ea9 0x22ac54b810501fe)))))))))) (q (q (q (q (q (q (w 0x2e9c3fbcf9f11e6 0x14dc29a881b134e 0x32bc47f84fd16da 0x27247cf8537195f) (w 0x13f43ce89a716da 0x12447b89b71036 0x3e741be4e658ca2 0x2dcc1f78775102a)) (q (w 0xe7a7f3c9bf0ebe 0xfc47104a5794ae 0x349447a8de309e6 0x23f4480890914ae) (w 0x272482d845f1c43 0x26dc3c486db174e 0x349470388f4a0b7 0x28247f3890914ae))) (q (q (w 0x23ec47988ab1202 0xe844db878911fa 0x38dc279848b1a4b 0x1414284903d1c0f) (w 0x39941b8880520b6 0x201636d836d074a 0x341459b85db0019 0x117c30a8c511426)) (q (w 0x272448485331c32 0x341647e8ba716da 0x271c363869f06f9 0x26fc407875f0a72) (w 0x3be2732c5090a0a 0x282473289090c2a 0x40f471b84f30942 0x23ec4798d052052)))) (q (q (q (w 0x1b6c2f3863111fa 0xe961b683a5100a 0x117c58087a31425 0x2db44e489a70a66) (w 0xf3c6ce47a39036 0x124c2b6865d19f2 0x206c3fa89b70f3a 0x4845bf8e20900b)) (q (w 0x20145b488f710a6 0x2e9c29a853708be 0x1d7c17185830b0e 0x26dc3c489bf0f62) (w 0x162406288f311f6 0x381a402c8ff1202 0x40a47eb903d16fe 0xdc440285050a12))) (q (q (w 0xe9436d88ad120a 0x15c43fb480586da 0x12bc47b8a9709c6 0x240415986690916) (w 0x14dc32888ff115a 0xe942c18ba70a6a 0x26fc40087b1100a 0xdb44db87a90f3a)) (q (w 0x23dc6ac88ac8ae3 0xdb41d2857109fa 0x13f482c4571900a 0x2bdc13b8e608fef) (w 0x2dcc4844805a012 0x38dc2458d0d07d6 0x20143fb88f7207a 0xdb41d2880520b2))))) (q (q (q (q (w 0x1fda5bfc6db0ae2 0x36523d1c4fd0f46 0x7cc0ff81f515ee 0x1b6c3d188f68fef) (w 0x1fdc6ac857106da 0xe9436d857116fe 0xe6c2158b36874b 0x15c65fb84550726)) (q (w 0x11e61cc847914ad 0xe961b683a511f1 0x1e8e4df875f15fd 0x2bfe57b82772011) (w 0x79c3ae90370f5d 0x3c0a5bfc7730ef6 0xe744614d058da2 0x272422f84b7072a))) (q (q (w 0x2c7435f88a49187 0x2db418e8c6713a2 0x47442989bf0ebe 0x16646804b1d81ea) (w 0x127c1b88b1d17f2 0x2c202840b1186 0x272422f86db074a 0x7b481b48c386da)) (q (w 0x24144848b1d95be 0x23dc270837f11fe 0x206c3fa89b70f3a 0x319e4df88011f3e) (w 0x12b45bfcb7f1461 0x14bc24588c318ce 0xdb45b685330a5a 0x2c7449548c3874a)))) (q (q (q (w 0x398c1bf88ff074e 0x14bc245840909c2 0x1fd42998f9f0a5a 0x206c5b688010f3a) (w 0x2c7647b89bf136e 0x14bc256840f16fd 0x230c58e8b9f0a5a 0x2402461c3a506da)) (q (w 0x409447f89051a32 0x38da58ec81b0fea 0x2c742458b7fa07a 0x2e7e27e88f71212) (w 0x14c408e840f109d 0x23dc816850d1c6e 0x40943614c6789fa 0x414472d4d01901e))) (q (q (w 0x271c22f8d0110d2 0x14cc2b18d47073e 0x2bc402c859b0c02 0x34342ff85f90a5e) (w 0x103c4df87ad0a1a 0x2e7c633849f115a 0x230c27e88f7205a 0x230e36d83a506da)) (q (w 0x217c4328afd10c1 0x3d408e8a4295fb 0x2e7e551822a9487 0xaf4633c2d31b8d) (w 0x290c5cf830301c6 0x122c182831d15fa 0x14cc22f852d0f46 0x1e741d28b6d1392)))))) (q (q (q (q (w 0x1f5c40d87f5136e 0x1b6c46188051032 0x2dfc47b4a4386da 0xb7c34a4b7f89fa) (w 0xd2c18286d70292 0x13cc1f0837b06fa 0x293457e839f023a 0x309418146959afa)) (q (w 0xdf448283050d3e 0x271c81e845f173e 0x122c24f86950a66 0x13f428688f716fe) (w 0x1d7c3fa87d71486 0x20144df881b1032 0xe94461836d0db6 0x23dc1d388fe8d2b))) (q (q (w 0x23d420588ac9187 0x26dc3ce84e11186 0x12ac1b688f709fa 0x14b4297848b0962) (w 0x13ba521c3a50d2a 0x13f447b84ab207a 0xe9434a836d16da 0xfa234aca430a66)) (q (w 0x1152021c5db0086 0x40dc4a84a4395c6 0x3e7c4878947129a 0x2bf64df880120b2) (w 0xe541ce8399118d 0x2dfc07084b911f2 0x1b6c1b688ab15fa 0x152440848c78d2a)))) (q (q (q (w 0x1f843d78a3106aa 0x2bf60b7817902f6 0x2b32612c16d1599 0x3094566c8ad02d2) (w 0x2c744844d0195fa 0x53c21c8e370916 0x22b40bb84fd0a1a 0x340427e88f7205a)) (q (w 0x231e34a88c715fa 0x2bf64638aeb0d29 0x2c761828b9f0605 0x37c4e4845f1812) (w 0x2bf445686db01b2 0x5fa680c69506da 0x40ec71b80e106e2 0x2bf468084fd0a1a))) (q (w 0x2b3257ec36d0d2a 0x7cc78a4acd95d6 0x23dc81d902d1c6e 0x2bac56684fd0a1a) (w 0x1a54463836d15fa 0x118f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(33,596751179678757247349001887889),(34,8892123369431062618246),(35,435805674616520401644369838214),(57,71334740861516989502693515),(60,130302598029450),(63,232760535631337505000222089233),(82,1121530463943221430),(105,8117414157133615882380),(106,116560246309013),(116,64383048328715367900954771),(138,716156463526002742),(150,963870386419859607),(152,9335146994218279608473),(173,163418362162067680691423887366),(177,6899798441129537486876),(184,542278793642907660631004151830),(185,95),(190,837756402579759239),(207,66497856824778177679360139),(217,1139531115805270173),(218,29922832695026112912244742),(219,202324166189164),(226,1072084487061781011982845091854),(233,963870386017198219),(234,68915413320611903751454753),(236,86871620321313),(243,80273610948643),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,111234457600773039487164461),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,194621209362531),(270,10847144912192706764806),(275,100066833784966),(276,126456253825191),(277,126455112851590),(278,126456052375686),(281,932325396946477086),(282,7302553858654636807934968194465862),(283,16616688727486171559200521059907477510),(291,72543223797119520225738892),(294,1040418382992457758),(300,1342130966025822218),(305,102266125508746),(306,128655344107691),(307,128654404575370),(308,128655344099466),(333,16107577488),(334,128107534688406),(338,1378131176279400466),(339,1378164161628233746),(344,118210789040295),(347,837769598330101906),(348,1089973376620331187),(349,1089971177462849682),(350,1089973376486105234),(356,1819518574713471015),(360,1058466322915647630),(366,1044936279223894046),(371,168229104672791),(379,9335151509361906786461),(381,16712007911),(388,123617129618052973334986786),(393,6308683801),(402,6752269527285920612497),(403,136904768413865),(409,136351858475160),(410,1040449725315596422),(414,4243233078744483151910),(419,6308577318),(436,76473561092627450245251228),(456,14499591248083033849922),(465,391856603189739542),(466,614087780763781106072084529184),(468,103375480398456633684475911),(471,12027664488512367419398),(472,12027736546106405347334),(498,128103306305670),(507,12175256455500821782538),(508,12175328513094859710474),(509,1121530463943221429),(540,453133812519664054371885465624),(547,12322906976431257542726),(551,1117024664621293736),(553,990912328974876819),(561,136349643120727),(566,136353804386393),(572,626472622171585122908306514120),(573,134704335896755),(582,2028466291749516060052333485178886),(589,12470512451469814947858),(590,12470512453668838203410),(609,921139219441970303187357696050),(612,20605488388512722794080813832794030112),(619,9003002017000365203609),(630,968389381894381715),(634,129207314800810),(640,9298212923638247186507),(641,1049465171444646094),(661,8117553796212875042955),(675,15052993575241854238749),(677,2515266406971510306941989988876316),(687,138553297944732),(688,12987016786332369551377),(690,34760307072599182939512861),(691,106394622792062421254275089),(692,1585333595462557769),(693,3394561215127013769238),(694,12618090910408166268998),(695,12765628834750780792858),(696,614091105900292572028834799814),(697,3813882065134531181969828853543102339344777250),(698,10551929453568162258958),(699,43432857034774),(709,4125806661722910743014263376384913609589063714),(710,194621209395299),(711,136355885244595),(739,13282160193960348811304),(740,13282196222757367775272),(741,891425031574052344718489354278),(751,1117024664621465768),(752,1080992019110232232),(753,1117020816129196200),(754,1117024664621220008),(763,130305953980587),(775,14905473674646081077292),(776,2515288693821595256373964144181282),(777,7383693401798483610300883088785451),(783,139104060145757),(788,1135039063399415980),(789,9335151511563211866284),(790,76171219020335037466517712),(791,1135039063399170220),(794,1053925882802675799),(799,1121530463809020113),(801,130307833077937),(813,1878064824006098994),(819,1139544311086096571),(823,13872496542212319518776),(828,13724918087124272185396),(829,931043344219167655751412285492),(830,1139547611231649980),(841,9150688575525389566132),(842,614087779472378416523222171680),(843,1135041812513849524),(844,1135043461982617780),(855,1121530463137374361),(867,517249969260297448407461202620828797698114),(877,1117024664419754078),(879,3539038),(880,14351864145614343323654),(881,8486466158039661658246),(882,14499438098204019736582),(883,14647012050793696149510),(884,14315123789751604543522),(885,282280554021248159845097685010),(886,14942159955973048975366),(887,15089733908562725388294),(888,15089887040847405711394),(889,3449143),(890,3023169),(891,3514655),(892,3547439),(893,309517654286876930768894509116),(895,2203913),(896,136905372786872),(897,3350797),(899,3514641),(900,3547409),(902,10470162465),(903,3350811),(904,3416349),(905,3383583),(909,614054529363309102598229131288),(910,3547423),(911,277331515939561726010775109666),(912,963869287847886934),(913,14794739135668052885538),(914,3187043),(915,3187015),(916,139104933011640),(917,6125540270295956658545212006924322),(919,11031603344631304355874),(922,3350827),(923,3383599),(925,2482270),(927,508963937866530830),(928,3186995),(929,163424407602926079720237907974),(931,3350835),(932,3383607),(934,409871548636438542),(936,2810167),(937,3547447),(938,14315123807345938333762),(940,307039355139001662269479469084),(942,80273610948675),(946,1089970077414260850),(948,3547457),(949,14647165200672710262850),(950,2028448957264014187361744988487686),(951,3318087),(952,14942313105852063088706),(953,80273610948709),(954,15052993570294320398402),(955,711649014735487006),(957,1035908187906162790),(959,262473514573395310948597170186),(962,3023183),(963,2744414),(964,3514703),(968,3187027),(970,34457706651298199509360650),(971,3383639),(972,34760011924706101771370518),(973,13651113095330339184727),(974,3514711),(976,2434136767347830231678982132613144),(977,76472675203004965367250976),(978,2170450588126765901213887908495374),(980,3514715),(981,3948013102772724670478),(982,132506923524301),(983,1089951383434608754),(988,4169450606598893985824),(989,986403780672577675),(991,1080944184179867760),(994,118210788909194),(995,3449191),(996,1400676115538296870),(1002,127008023109770),(1003,3416427),(1004,3481963),(1006,136905573703833),(1007,14942425704639981224002),(1008,702641815480746012),(1012,563012083009699920),(1013,4612194984016132948048),(1016,616564261504849560192244039702),(1017,3416435),(1018,3449203),(1019,74962367019223544285446278),(1023,1116972981198831736),(1025,36574286111356581564579872),(1026,9335169527061703123130),(1029,1053922586415644778),(1030,136355885326525),(1032,4612231017210527318076),(1033,10551929453568162258970),(1034,6308724768),(1035,76171219020309195453202601),(1036,3407966),(1037,3440734),(1038,3473502),(1039,4243215057748501389391),(1040,396364600662482975),(1042,86871888756769),(1045,1058472916629209118),(1063,684627416971264024),(1070,810742502202212376),(1078,1117010367814959136),(1092,114363101438023),(1108,819735405792378934),(1110,102264380407942),(1111,9298244509316563935374),(1113,927821796849270862),(1115,16980418748),(1117,981864992377716826),(1118,9298280541963685331113),(1119,255045873673483131460744527882),(1121,1035945574522282055),(1123,5111781311528204908642435961962528),(1125,1026919683100868776),(1127,995409880751382670),(1129,9335174031209542631636),(1131,1135006073687965820),(1186,981883686357368922),(1194,1035926881885814886),(1198,1080962878159519856),(1204,16309330098),(1220,133605361377478),(1221,1504246261309063238),(1222,1504264403250921542),(1223,196819561537603),(1224,544997683627679776),(1225,113813011112078),(1226,1612398074985767010),(1227,14430126151),(1228,166029074620433),(1229,3383655),(1230,2629919),(1231,68725785231389),(1232,1058459725644046478),(1233,23689887776),(1234,3468240105030795051022),(1235,3449209),(1236,4464621029226359226400),(1237,544999333566021664),(1238,1657386792527921231),(1239,193519952723999),(1240,941365585442832528),(1241,2892063),(1242,4169378535256933785622),(1243,3506270),(1244,2842718),(1245,423355959239458838),(1246,423355959239426062),(1247,3383390),(1248,544992735825428536),(1249,36573843362457421347078166),(1250,562999986569347103),(1251,51683221176352),(1252,51682952740896),(1253,36573843430029008950460454),(1254,1080950781651853342),(1255,55616380669045303061651592),(1256,544999332895195192),(1257,3481959),(1258,2040037),(1259,4464634545523806421080),(1260,1058466873409683663),(1261,9150675063626660503759),(1262,118211460325511),(1263,184175781806160),(1264,544997684231782480),(1265,1026937277300465809),(1266,584376615431939793531317059724),(1267,8412670174545636294795),(1268,13614057431961165742088),(1269,166033168457770),(1270,1067447127514939406),(1271,423369154989801494),(1272,2482463),(1273,114363101986887),(1274,118210788794503),(1275,1657391190909968464),(1276,247718872373993494),(1277,1085489020191482032),(1278,13577348635933522133049),(1279,15200662114420298219552),(1280,1094477525801844870),(1281,1396182408629731366),(1282,1657391190910009385),(1283,118211527385238),(1284,72846267160992591470190726),(1285,3468177054636011896846),(1286,1288059732078305294),(1287,837771247731761298),(1288,139104596893867),(1289,1139543212648366288),(1290,139104396075210),(1291,423371352402214929),(1292,309521584070562937158926565408),(1293,136905574195401),(1294,963850593868234838),(1295,3514721),(1296,2892097),(1297,3481935),(1298,3468348217263261040654),(1299,3121473),(1300,297137346941367964621597106216),(1301,86322065752154),(1302,3383643),(1303,2892123),(1304,1134987379708313724),(1305,837756952402681990),(1306,1040449725382910154),(1307,1139531116141191322),(1308,23689920544),(1309,3481903),(1310,1040449725315760270),(1311,76473524235186243397812378),(1312,1396217593001721878),(1313,8892357580805170086086),(1314,7822338331537795268742),(1315,11843201539279130247199),(1316,98416425255046),(1317,1292563883072208918),(1318,16980418780),(1319,3449175),(1320,2810143),(1321,3088727),(1322,102266662387880),(1323,626472622171585122908642083016),(1324,1292563332980850710),(1325,56631157514254),(1326,1117010367546572857),(1327,1139536064883155144),(1328,1117010367546597430),(1329,2892119),(1330,3416445),(1331,134706416558269),(1332,23689740302),(1333,12215115830),(1334,9335151499467107565724),(1335,120410952876179),(1336,139104933011634),(1337,32987899232270),(1338,3383631),(1339,2892111),(1340,3416411),(1341,139104933011688),(1342,2744607),(1343,133055739748507),(1344,1139543210634641553),(1345,121508719665298),(1346,7674777888648294695046),(1347,990912328639307915),(1348,8486484121853924925523),(1349,8412701700842472407194),(1350,9298280542513307353309),(1351,8633787858466026315806),(1352,9335174030106943537182),(1353,127008023109798),(1354,2454431560583041301546289728946210),(1355,1499166),(1356,1094490170655686802),(1357,1135043461848400082),(1358,3468159040237502382094),(1359,1085495067505434797),(1360,118211795402899),(1361,132505111175335),(1362,623996742093032377854448730280),(1363,16711983288),(1364,3481969),(1365,1085494517682479240),(1366,129206173802669),(1367,70730204160228680669446282),(1368,131955691233424),(1369,114363101405199),(1370,1040445877024571527),(1371,133605361377458),(1372,6494024117452704669832),(1373,136351858475181),(1374,101716705247376),(1375,1035947773277192231),(1376,1085481323207401670),(1377,133605361377461),(1378,16616688737389691836617105506075492358),(1379,7674750867052342616200),(1380,4464621029226762141752),(1381,113812742193233),(1383,1135044011537268948),(1384,10604380193),(1385,264949393987766173110248816646),(1386,837748151007035408),(1387,9298275992726473170974),(1388,1117021357562339383),(1389,4612194984015327526972),(1390,936862532081139847),(1391,13651153631026661179442),(1392,136349642858551),(1393,1085492868750647503),(1394,8486430102296889712670),(1395,1612345298024710199),(1396,1103514963975757970),(1397,15771852939),(1398,1058466322848465038),(1399,129204025942155),(1400,15771754635),(1401,175929981067296),(1402,1657391190909968401),(1403,139104396075178),(1404,8966104026351219949714),(1405,127006882054278),(1407,1139543212648014010),(1408,1139544862318485724),(1409,127008023109782),(1410,423359257841491979),(1411,9335079442422691348680),(1412,986406529451647123),(1413,6789122481387425939603),(1414,990912328639144083),(1415,118207903088787),(1416,1085481323139809415),(1417,1085497268072161425),(1418,1630433364417462346),(1419,13872514559911175979064),(1420,131955220938833),(1421,282280555275775397087943393298),(1422,596756619844850924940508053561),(1423,1058466323049865370),(1424,1139547609218121885),(1425,14020088508102268911676),(1426,16712106089),(1427,1040445877025054862),(1428,118211393167510),(1429,1094495120404332698),(1430,1657393389933256784),(1431,114363102093451),(1432,1085485721589465289),(1433,64987621946012021447401622),(1434,120410617782426),(1435,74962293209726508034818248),(1436,968389382498336903),(1437,1026942225236975816),(1438,1040445877024710791),(1439,136903225057464),(1440,1657461567976308849),(1441,833265998635532440),(1442,9187577558973267345608),(1443,936862535235395735),(1444,28521611278),(1445,1049464071731683532),(1446,1035911480870232088),(1447,423388948413775904),(1448,932353984919879819),(1449,134156727574711),(1450,133605361377430),(1451,16309264597),(1452,133605361361050),(1453,1058466322915647686),(1454,136905573867689),(1455,16712106153),(1456,252231819058216982),(1457,819734300642762767),(1458,409875946682949654),(1459,133604757168311),(1460,175929980878873),(1461,4612231017210527285304),(1462,51683221241888),(1463,423388948615282714),(1464,810742502202261534),(1465,68725584314442),(1466,2028466290842674116885172300431366),(1467,127007620407462),(1468,8634067138824709456076),(1469,232749654376493142173167042574),(1470,1441220603993653277),(1471,9150530918748548702297),(1472,13356005721448725102666),(1473,62871485144761566481203340),(1474,1121528813870252208),(1475,3247018814125625311254),(1476,104576031414278396255133725),(1477,1040449725517127830),(1478,1558314196654440474),(1479,900821639964467334),(1480,262466865186225991416331493382),(1481,139103993290957),(1482,139103993192653),(1483,1657386792527913033),(1484,51681073496096),(1485,132506654793897),(1486,1585333594590093344),(1487,1085493967993495686),(1488,34456821063449881121734662),(1489,1135024762164027481),(1490,563013732344250460),(1491,68725584363552),(1492,616566985867709921997995081760),(1493,1139539913106628796),(1494,767614104159990935534109646886),(1495,14430126215),(1496,1121530463204597913),(1497,114363102478471),(1498,932356186828890247),(1499,968389382498762887),(1500,120410617364555),(1501,1035946125889749192),(1502,8486466158589753508040),(1503,202317723697231),(1504,76473524235186243129000075),(1505,13208413754460270772294),(1506,4169432586702557937696),(1507,1080977172481056822),(1508,16711999657),(1509,136904701305001),(1510,136905506611381),(1511,1044962121505947848),(1512,127007486042247),(1513,136905574195431),(1514,936862535235461255),(1515,1139547611231781084),(1516,118211594076231),(1517,62870046267194771252543623),(1518,8671005660219488985293),(1519,1080992019110232231),(1520,127008023134415),(1521,9298276039463167230162),(1522,1139544312226996437),(1523,1062978719307120844),(1524,1121528814205984976),(1525,175925551693849),(1526,8486488679886492393677),(1527,86441553801710807428620317),(1528,16309199026),(1529,23879015370781403396653070),(1530,70730683825120790760251596),(1531,8634058125577939419334),(1532,9298244509318241714380),(1533,9335151511563212128460),(1534,15089999657227509891106),(1535,1121529914053157077),(1536,1094501717474189519),(1537,104576695564619044209549341),(1538,16376553555),(1539,157787502772304),(1540,6308692000),(1541,32342234076958386618097693),(1542,481935193277063182),(1543,72846488431799447536992288),(1544,12507189738243388162054),(1545,118207768813703),(1546,127248408177052276754931750),(1547,623997044324487282064988283088),(1548,1040449725516931207),(1549,2535581007247571375893920432644156),(1550,8458074324795659913752771180585042),(1551,492728548786953075409384194062),(1552,69521130771167260804972683),(1553,579425459663930110651060027592),(1554,623987975351342489281036484640),(1555,1139531116543705242),(1556,1139544860908044320),(1557,1139544860908806301),(1558,1135039063265091786),(1559,1135039063264952522),(1560,14428987415),(1561,91819019985034),(1562,2028466291749552967052931537059858),(1563,2434166482744992868098160277864488),(1564,9335137998014477091020),(1565,72845455256526777952116878),(1566,8670960626971927077021),(1567,2535581007851665260734022372622370),(1568,2068998919981883390543564107759622),(1569,626472924366164552817562976456),(1570,120410079993883),(1571,9298240006267497734348),(1572,9187564043225508987080),(1573,64983231206553371181047834),(1574,16711065657),(1575,12765709898993713274909),(1576,1139543212648267957),(1577,9335169527061367455956),(1578,481935743771099215),(1579,14430027859),(1580,1022603456381915942991790989386),(1581,129758144471245),(1582,931039717331005828323848421448),(1583,118211594150041),(1584,1139536064882999453),(1585,626470506366937860168507170961),(1586,1585329197416046624),(1587,139102986346675),(1588,14020088509751939129436),(1589,1089990971021230278),(1590,1089998118048161993),(1591,132506655056073),(1592,136904701567177),(1593,132506990485703),(1594,132506990485680),(1595,118210788843673),(1596,122106119917489475364913186),(1597,127008022667399),(1598,931043344219167655751412547668),(1599,139104530129109),(1600,118210789040281),(1601,1044962121573015718),(1602,139104529850546),(1603,76473450488742895968469198),(1604,12322848430735546228806),(1605,117112015798416),(1606,6937420966373282454330931436748870),(1607,9335137998015349203089),(1608,62871706699349633019265160),(1609,297137347494716228791800496162),(1610,8892371093253520957623),(1611,15503794342),(1612,1139540462862295195),(1613,128656484958379),(1614,1135043461982617789),(1615,1062978719508545742),(1616,127008022642823),(1617,9335137998014275797193),(1618,1121528812594897041),(1619,1396214294534086678),(1620,63475173277808086433841299),(1621,8929215044004330766538),(1622,6789217058629136621704),(1623,17175560404066358583893653503995776508627544669317282704654346),(1624,12618523257621661278278),(1625,114852565094394337404878905),(1626,14429085719),(1627,599233709292125307270466224332),(1628,76472675203004965367054361),(1629,1026942225773822109),(1630,136904768422005),(1631,1040449724912943238),(1632,127008022716551),(1633,508958441114034208),(1634,136905372827817),(1635,3724368744495445259213762556098501381221564482),(1636,118210990096519),(1637,927841589400092687),(1638,127558852460712),(1639,127008023060630),(1640,16712106041),(1641,12618090908207934595091),(1642,132506923425997),(1643,4243233078744013463607),(1644,1058458625931427995),(1645,136904701501641),(1646,127008022913159),(1647,491576),(1648,1585335794150318160),(1649,76171182131344440615600298),(1650,76171514204273961842016477),(1651,1135044011537342665),(1652,9335110972568019525832),(1653,7261726632732959085979889155498082),(1654,1094495670428213395),(1655,16712081639),(1656,1139547610493149365),(1657,1139544860908806325),(1658,1139547609687875765),(1659,1135044011537080521),(1660,522480785271013458),(1661,118208171548755),(1662,1612416766616059942),(1663,13208990287230585585702),(1665,1139540462862180509),(1666,76473450448211049077776560),(1667,1139544862318485692),(1668,118477903405421912725274630),(1669,9187239745015581425809),(1670,129206173778058),(1671,8892389092256384262289),(1672,133605361115283),(1673,8892393620597372199057),(1674,139104597278893),(1675,12416606363),(1677,1121529911972421813),(1678,626472924476854018960980017339),(1679,1139544862318100653),(1680,626472924476876542457144828104),(1681,1094495670428688586),(1682,6847344640683154997139770220287803007117467358140239974316941692805644320),(1683,8929215044004330725581),(1684,1044962119358226599),(1685,156547503123609431374476603121202731696160),(1686,968361341193633816),(1687,136903493353653),(1688,1139547611030405333),(1689,1058459725174284427),(1690,1103507267192979656),(1691,1103511116020621519),(1692,129758144184492),(1693,69521130735134064464044180),(1694,8412701696994047139994),(1695,6937391252185562137352696987500616),(1696,1089990971021189321),(1697,114363102224523),(1698,129206576603275),(1699,8412701699742960402574),(1700,995415378108162204),(1701,13208413748962376736809),(1702,3506207),(1703,109415461452963107158966287),(1704,9335156008563756302517),(1705,517249969341432039186687935647780430217282),(1706,9187293788211378331784),(1707,1058460275534053515),(1708,133605092679827),(1709,136905506857170),(1710,136905506873557),(1711,75264598469620858676224200),(1712,1094495119531794579),(1713,9298244509318241714379),(1714,1058460275534569670),(1715,623997044324487280414646984908),(1716,133605092409491),(1717,1121528812326559913),(1718,113808983597131),(1719,851282596369686674),(1720,113812742193227),(1721,62476231120297846563851675032787419202),(1722,1058460275534078091),(1723,37783396502000237560561704),(1724,8523422700980582056135),(1725,21476384800),(1726,9335169527061703000269),(1727,136904768299161),(1728,136904701190297),(1729,87420973432966),(1730,1067478470241165512),(1731,1067467474789310662),(1732,626472622208523650349258932396),(1733,194071386456144),(1734,936862535436583047),(1735,7859033637662579933320),(1736,12618090910408166268950),(1737,5903674262249538740366),(1738,1135043461848137906),(1739,136351858450599),(1740,118211594543305),(1741,1094495120404373705),(1743,1139547610829095133),(1744,139104932528309),(1745,1139547610493157557),(1746,599232500292500697545736077446),(1747,116009685147786),(1748,118211392749703),(1749,1751958532116537354),(1750,262473513392650549699564290058),(1751,6973711533054328791094),(1752,6715331001493094449206),(1753,5132014178744612506526785484234889),(1754,136351656902713),(1755,9150404803113427607606),(1756,579421832554398342737652990090),(1757,129206173646957),(1758,837753101695549472),(1759,1441220608355901472),(1760,14020966716625668972576),(1761,122407096840658888262115334),(1762,819754099772031030),(1764,188572150399007),(1765,1058466873409659027),(1766,139102986313901),(1767,7637771781922016583734),(1768,73450324057766202285539382),(1769,136905506644149),(1770,1085497266528559277),(1771,10551947455322220896270),(1772,8523422699330979070151),(1773,626467483757186866425871523994),(1774,1089992620221554834),(1775,15369437304),(1776,463901000336613398),(1777,113262181203983),(1778,27649343520),(1779,986375190215745566),(1780,1121528814205788361),(1781,936862535235281031),(1782,614088687900872197106937569428),(1783,968388282986668167),(1784,136905372786854),(1785,9335079442422691332250),(1786,119859317522486),(1787,1049465171377447046),(1788,1121528814205796553),(1789,1139547611231772854),(1790,15772262570),(1791,12617969311018801094687),(1792,113260302041103),(1793,12322888959833724805134),(1794,51679865389070),(1796,68725785690141),(1797,132506923147434),(1798,8523328107792261324935),(1799,1040449175492542598),(1800,995415378779332754),(1801,76473708662090184122540187),(1802,139103993028781),(1803,138553096110173),(1804,119859250954333),(1805,13023824697839591759886),(1806,508966137695428640),(1807,111230326070596813047300186),(1809,1139547611231781052),(1810,8486321992267675230262),(1811,2028466291749516073564784185065478),(1812,8633787863964255625246),(1813,7933045807683017572498),(1814,120406858768467),(1815,9335115476167445512380),(1816,1058466873409249419),(1817,1067478468093370536),(1818,1085497268139139241),(1819,945858186396508249),(1820,13208386729564038815782),(1821,1657391190910009447),(1822,132506654941353),(1823,8892141388778314014750),(1824,7416311777694326096017),(1825,1121528814205984944),(1826,6174670880),(1827,7490215850328657715346),(1828,626472622208528145703354466485),(1829,8892393620597372297385),(1830,1085492868750647441),(1831,990912328639144093),(1832,599232500292500700848365093064),(1833,1139544860908757149),(1834,8670996655768945770638),(1835,12282216478),(1836,1135026963468754974),(1838,31133308234819711992782862),(1839,13208337187767973437495),(1840,9335169527061702738093),(1842,20771641883031961390160455325454975008),(1843,1117024664486740134),(1844,9298276032309361516649),(1845,1135039063264690346),(1846,8412701696994047139979),(1847,9150639029324163661929),(1848,1116991675178483832),(1849,8671005660219421343883),(1850,13355924648408021327914),(1851,596757829619378413292138127536),(1852,1094502817254269082),(1853,65889777709046191922167814),(1854,1026919682631073959),(1855,1135041812513841332),(1856,9150404784419448447030),(1857,13872496542763753201720),(1858,134156727836887),(1859,133605361377415),(1860,990912328102273181),(1861,34563579159943353538542336342077063198),(1862,1058466323049701515),(1863,9335169527061367193780),(1864,76473708765672976156090523),(1865,139104932765880),(1866,9187577527084074205336),(1867,1053941280395296874),(1868,1026919682631098536),(1869,927840490828922958),(1870,1035941176207327271),(1871,1121528813870039208),(1872,1139547611231748280),(1873,963870386016215063),(1874,14430126103),(1875,837755298705039387),(1876,963872585443115031),(1877,8486186851288941322263),(1878,569508638951742760316945489952),(1879,1117019163639873575),(1880,1085495067438088337),(1881,711652309847171095),(1882,1094495120404390089),(1883,12322888959833657655327),(1884,11437373169657520111647),(1885,50180385245267462592221979176201240582),(1886,968389380619190406),(1887,139104529899701),(1888,1441184869798633497),(1889,968367938397724810),(1890,355805263430934550),(1891,5111707026057354508643886771110033),(1892,13282160193960348950568),(1893,423369153378959377),(1894,131953811923116),(1895,66526762164256),(1896,9187406391946964574286),(1897,963857187447382031),(1898,1950125162796302374),(1899,1360250921812328486),(1900,15053106169082238533698),(1901,13872496542762075299913),(1902,114363102445583),(1903,7896048723000072126550),(1904,282280555275775397087943393307),(1905,1094495670428459155),(1906,1040445877024596103),(1907,1914089222441812010),(1908,113813010571345),(1909,129206173786251),(1910,1058466322915647623),(1911,986402681496150155),(1912,12470512453119216607250),(1913,1121530463808970936),(1914,4026990623),(1915,1085496717511073962),(1917,1094494570581213330),(1918,117570471175457090184601610),(1919,3858184104722370473047683692431122950143557650),(1920,626466576730762747728709083290),(1922,139104933011625),(1923,491552),(1924,1612416773058781222),(1925,1396182408629731369),(1926,767614100285683726121861111835),(1927,128654740119690),(1928,1396217599444312102),(1929,76473745672688417816322255),(1931,14942159955973921456143),(1932,950361788171845811),(1933,1139544311153205436),(1934,1540348726613663766),(1935,1139543212648169648),(1936,7896026205551489368087),(1937,8670996655768946163851),(1938,129206173704365),(1939,8892294512816187121750),(1940,12027736552154121953286),(1941,139104060121269),(1942,111829881547431942942285874),(1943,6752197464743073595478),(1944,1515552),(1945,1548320),(1946,139104529866933),(1947,1085494517279621265),(1948,66497856761726133561598092),(1949,936862535235256395),(1950,23690944544),(1951,76473745650166568704188588),(1952,16712007737),(1953,4243233078744483184682),(1954,487304290122605574901487157182466651111458),(1955,6752323570481717518472),(1956,1116992773615460380),(1957,1135043460169924701),(1958,127558852329543),(1959,1085494517682217105),(1960,222849155601896803509655912454),(1961,75264229273503114548084790),(1962,117660227412057),(1963,936862535503691847),(1964,175925551767584),(1965,1711436585662898236),(1966,927827293534535741),(1967,13208332681419566997559),(1968,9187573052623585460403),(1969,136902688047273),(1970,1121528813870096557),(1971,15052930516600733884422),(1972,122407096840658888262115343),(1973,1121528812259319953),(1974,8412670170694258139277),(1975,127558851551271),(1976,61147023387112470661561340508800090146),(1977,139100905865373),(1978,10551960991959693385750),(1979,139104932503705),(1980,8855256872091256086551),(1981,8892357563211104788625),(1982,12618469225971206258775),(1983,123616354679158742280585245),(1984,3468397761254389964825),(1985,86446239720618525935665184),(1986,508958440845598752),(1987,1116992772810154000),(1988,74960116142570261306408990),(1989,508963938672173088),(1990,12765709907790410670106),(1991,1135026962529230864),(1992,134702188167317),(1993,1135039057962598461),(1994,508957340729802784),(1995,1053962165746786371),(1996,123616354679154344234074141),(1997,9150666051476314718342),(1998,123617277286604795088936994),(1999,206716307021912),(2000,8043744286519219970071),(2001,391843957598109727),(2002,423388397919535130),(2003,5903611203607747166289),(2004,76472675437228434505547921),(2005,309515236398254127625273671714),(2006,981886983952621703),(2007,9297978718315480530976),(2008,66196547657538609962229900),(2009,55617266144289887205113992),(2010,76472675473257231524511897),(2011,9335174031210683146397),(2012,6789217058629136621718),(2013,1085481323140030609),(2014,62870046285209169762017416),(2015,1135043461848473810),(2016,136905506594969),(2017,1693419987324821559),(2018,6973711525362110013470),(2019,8855491110951476633678),(2020,64684505060910222651138134),(2021,1117005969499996217),(2022,9150404814659709632569),(2023,7859141725703172726920),(2024,9150548929847785488473),(2025,66498779238544706291048588),(2026,9187311809207024689182),(2027,136351925338201),(2028,113260167282721),(2029,515043810768819082324989821067),(2030,1099011912224940214),(2031,71635238106271946609098888),(2032,936862535504150543),(2033,76472970657206052846985384),(2034,156546505898354161178027518096747805097990),(2036,1121528813870047385),(2037,73450656238788712510881960),(2038,1117024663345430617),(2039,1026919682966642856),(2040,1049464069583937707),(2041,13208386729564038815799),(2042,10604445729),(2043,139104932520117),(2044,1135043456009175133),(2045,1135020366264770638),(2046,1135024764043100249),(2047,981897978128842767),(2048,9298240005716868702286),(2049,465519862336850895076083253388),(2050,1058466322848366730),(2051,76473745663674068514472104),(2052,1139543212647989420),(2053,1058472370632253579),(2054,9298240006267497693338),(2055,66800715464475091397607563),(2056,1135028616763703505),(2057,86445058939811431480287254),(2058,708163969013848086485068406806),(2059,981886983817388059),(2060,126457193234599),(2061,4612208498113751269468),(2062,127005875380393),(2063,1058456972905496710),(2064,1080981568514555993),(2065,117660227666009),(2067,1116994972370567200),(2068,136353804664921),(2069,76171182131317498822344838),(2070,120410953146515),(2071,12282167329),(2072,12483493921),(2073,1094496219781808306),(2074,66497856761726133561598091),(2076,824256599484973113),(2078,9150553436746685800537),(2079,1099011914171326642),(2080,56825306493165181198278796),(2081,10604478497),(2082,113260301500449),(2083,1139531116342124698),(2084,126454441230369),(2085,711649014735487009),(2086,6899793937529910116385),(2087,62871558931738411075223692),(2089,16644497528),(2090,123314123368391716492607554),(2091,203417369329699),(2092,1135009366786375712),(2093,185597008928057153179289251951005930899873873466687520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1942948ae91851 0x1a545b68533115a 0x2b361b688c7074a 0x36406f8b1d0f45) (w 0x2db44e4853308be 0x231c36d8695159a 0x19402e86e2959b 0x2da421c903895fb)) (q (w 0xdc40fa81f10f46 0x1d7c26c814f165e 0x32e421c4b69937e 0xd2c74883029853) (w 0x1e8c40a8cb9860a 0x13640a78c29173e 0x35f41b88b6916f2 0x2724299845f205a))) (q (q (w 0xe94566869516da 0xdf2566c6db118e 0x28245cf88151972 0x1d7c291849f149a) (w 0x10e44df84ef09e6 0x13f428688f706e2 0x1b6c34a814f159a 0x201446383a506da)) (q (w 0x10e636d88c706da 0x19444568049195d 0x2724527814f1f4a 0x206c4d38f9f11f2) (w 0x19a240ac8f709fa 0x2054463c0df01c2 0x20561b684390d2a 0x416463f837120b5)))) (q (q (q (w 0x205421c836d11f2 0x13cc1b88d24959b 0x2dfc81e848b0942 0x10e447c88150db6) (w 0x2b34284850506da 0x13f461288ac902b 0x163c7098368959b 0x3d43d183050606)) (q (w 0x5b4294848b09c6 0x14cc5cf88ad00ca 0x27245b68a4f08be 0x2b3479a84fd1036) (w 0x10e440a836d11ee 0x2db22c7c6db0d2a 0x14cc277811d1fae 0x2d9c0fa80650a52))) (q (q (w 0x231c2c784ab156e 0x163e34a8439102a 0x27244e8845f1639 0x14a44618cb0902b) (w 0x2db452785331ff6 0x39cc47b84fd1036 0x134417f86649187 0x12ac294856309de)) (q (w 0x17f430a86171186 0x19402e806302da 0x1b6c34a836d0fee 0xbfe1d284390b1e) (w 0x199471b866b1029 0x37c06c80e102f2 0x10e434a86db05fe 0x76c41140df874a))))) (q (q (q (q (w 0x15bc44842ff83ba 0x225472c83a5913a 0x163e0e7888c8873 0x37e06f837106da) (w 0x58e0ba81d702c5 0x5d6821816b2099 0x163a34ac4811ae9 0x75c3f0481582ea)) (q (w 0x208e5ab855a8fc3 0x3f9244cc1cf1131 0x37c82948c3892e 0x2c762408eee959b) (w 0x40121b4cd1506d1 0x49c6d44b67800a 0x2dfe342903e96d3 0x13ba5cfc06108b5))) (q (q (w 0x10142944c258942 0x30a624f8bba880b 0x191a657c4cf0289 0x14ba658c5990b36) (w 0x355a65cc40b165e 0x1843ea4d01813a 0x10145bc4d1988b6 0x1dc412a81f8880b)) (q (w 0x16ca692c90b124e 0x355e2e783b90562 0x16d26cec48b15bd 0x32841e28dc7805e) (w 0x384e7598f209c0f 0xfa45518025044d 0x2fd2551c5cf0b66 0x280a710ca350852)))) (q (q (q (w 0xa845014e5b8432 0x3a4604e81bc9cc7 0x396e4758e5b12d9 0x40aa759c11f1ad1) (w 0xdbc47b4eef83fa 0x7c40fd8e669df3 0x35e66bc89889e07 0x1ac45af8b430cc5)) (q (w 0x8141978aa69687 0x8f445e4f158416 0x22f674f85cd0b5e 0x1172790c4a11775) (w 0xf0c5764f35882e 0x3f9e2658c5e9fcb 0x5140a582d701e5 0x409621885f881e7))) (q (q (w 0x1042815c173137d 0x5cc7c450378852 0xb401484f29f13 0x224462a889c805b) (w 0x122c62a5039912a 0x25ac0478a5aa077 0x40f60b9889d11d2 0x225281fc1dd1065)) (q (w 0x73c44e504d839e 0x26e60b989b8a0a3 0x2122829c1c110ed 0x5cc5b6505b838e) (w 0xe4c1ca855aa0bb 0x41860ee8f86a0bf 0x11ac0408e1b0b09 0x1a0c5e94e1b82e6)))))) (q (q (q (q (q (w 0x3bd45328cb2a0c7 0x32ce0b9881916da 0x38160b982191c09 0x208e64f84351045) (w 0x192c2ec861916e1 0xa4c4a24ef58c9a 0x10bc4fd5065852a 0x305c5ff901093f7)) (q (w 0x10a479289fa97ff 0xc9e2ec8326a023 0xbc260dc1731835 0x2c6a10ac311042a) (w 0xc4625f846108ca 0x26d25a2c9d51689 0x227a833c1c901ee 0xb45ed4e299c52))) (q (q (w 0x31660b98c5897b7 0x17f282dc1c120b5 0x301462a426384c6 0x247c234894aa0d3) (w 0x41b61f88b80a0d7 0x40ee4bd903b1535 0x3acc27781251531 0x16cc1588aa29d67)) (q (w 0x3aca158c5cf0772 0xeec4fa4eb38916 0x8142cc8ccc93eb 0x253c76788e0a0df) (w 0x41ce0eb8876a0e3 0xac61588cb118c1 0x13bc54c80db0cd1 0x5cc52581aaa0eb)))) (q (q (q (w 0x39c0888144a0ef 0xe7c1b88cbea0f3 0x33042cd843518fe 0x185463a507b993e) (w 0x10d463f855ca0fb 0xe4c6a4507f993e 0x2244234889e9a93 0x33260938cc8a103)) (q (w 0x30e24fbc46913ed 0x10465650838ab2 0x16b41218d971196 0x1b2c3318ad11fea) (w 0x41ec1dc85b50c3a 0x365e1cb81bf193e 0x41ee1be86f50c6d 0x325c279802f15f5))) (q (q (w 0x5cc5cc50858772 0x212c0e8886a9733 0x3d7449741d1a0b6 0x31543358c049ebb) (w 0x2162602c1732036 0x289c1bd505b861a 0x42267e386c2a10f 0x422e41e82191059)) (q (w 0x240441783f11c35 0x11ac03f508d91ea 0x2ffe4ea8bfe80ff 0x1cea819c4cb2065) (w 0x5cc03f473b82e6 0x2c6c0ab856e80ff 0x141428487a908c2 0x2e9c6a689c718aa))))) (q (q (q (q (w 0x32c460b508f82e6 0x10e42828ee0982f 0x10e645188972072 0x409c67dccfb18a9) (w 0x1e92770c8f51202 0xa5452a47a582e6 0x423c44650918526 0x14cc26c89071dc2)) (q (w 0x23d448088fb0ca2 0x2372770cbff1212 0x423e0b9892d1d9e 0x2db440c8a790871) (w 0x5cc722846108ca 0x11342458bd88873 0x2f660b983f118aa 0x25e2849c5051635))) (q (q (w 0x3d45ec89571cca 0x20742bb8f971446 0x39960b9808f16da 0x146422483110b05) (w 0x1c4c53c8a230f62 0xc460b987150e32 0x13bc279848b183d 0x399421c4c1f82e6)) (q (w 0x18c432884d9211e 0x42562998ee106de 0x32c28484611635 0x2db44e38577097e) (w 0x25ec452898718aa 0x136484a8967125e 0x3b841b786510a66 0x2ffc770836d02e6)))) (q (q (q (w 0xdb40b990709dc3 0x3b867708bff11f2 0x73c8188cfb1119 0x33ee29988f51202) (w 0x56a838c36f2089 0xbc4024844d0036 0x3d4088904b0742 0x3fd42778baf09d6)) (q (w 0x33c0b98887111e 0x1bcc511848b0ade 0x206c40e8c5514f2 0x222c1f8830f1032) (w 0x5cc0e7889d1146 0x604299836f212b 0x157c7708cfb20e2 0x33ee7708cfb06da))) (q (q (w 0x23e484bc36f2099 0x2ffe7708bff19f6 0x23d467dcc551201 0x42660e790389dc3) (w 0x40e48478e652075 0xdb41b78a9b0916 0x39941b790989ccb 0x14cc54d848b1dc2)) (q (w 0x2dca732cb570c62 0x23d448083f11d66 0x5cc52d4eb39212 0x2f3484889faa077) (w 0x73c846903b11b2 0x156c759888d1bc6 0x2ffc5ab853311fe 0x42361b78eb39cca))))))) (q (q (q (q (q (q (w 0x3814786801d1741 0x2dcc2f485eb0b56 0x354c6e08bbb0916 0x1bcc3e38a3b07aa) (w 0x2db44e38a650ebe 0x26fc40d881d1896 0x237474e8b051032 0x24bc49389251122)) (q (w 0x312e0b989211216 0x122c81ecc552079 0x1944625909b9776 0x106482f85330d36) (w 0x2ffc5ab8e650ab6 0x122c84c4c4ba11a 0x417c2998c4b1776 0x3acc1b6908d17fe))) (q (q (w 0x3f40818f509897 0x23c5828577035a 0x1bdc1b78895209a 0x243c0c08219136e) (w 0x37d40b988f91172 0x312c48f88f9128e 0x35da582c55f17fe 0x203c83686c3140a)) (q (w 0x1e9c5168aa90fb2 0xfc460d851906a6 0x3efa3d3c1730c06 0x240c48387a70916) (w 0x14cc47a89011212 0x411484747a78b3e 0x13642bb8438940b 0x2f644ba4bff8ca2)))) (q (q (q (w 0x3d40478a2308d2 0x2ffc21c881d138e 0x13641b78a05212a 0x1e9c0c086510a66) (w 0xdb40b9855f160a 0x25d221ccb050f4e 0x2ebc50047a788d2 0xfc43d34a058cd2)) (q (w 0x1e9e0b9844d0896 0x11a45968c590fc5 0x2404484890307e2 0x19ac8444bd991ea) (w 0xc143f286b114ca 0xbec2db907b0c6e 0x2c8a5ffc9291f8e 0x41145ff4c1ba10e))) (q (q (w 0x2ffe299892f06de 0x59c0ba8f8b0f7d 0x7cc1a44c4b82d6 0x28165028a01095e) (w 0x1a403d87870f4d 0x312c502800d04b6 0x2bec5e485b70742 0x374c21b836f05f6)) (q (w 0xe6c2998bd917fe 0x2f641b68e0702e6 0x419c42747878a66 0x3c6e286ab028e) (w 0x13a47e2800d12ba 0x2bec5e486690cc6 0x374c1b782fb066e 0x16c217dc36d06be))))) (q (q (q (q (w 0xf1400487c50baa 0xd7c0c882fb000a 0xe6c5ff8787032a 0x156c2998bd91ba6) (w 0x40dc2af843916ae 0x425c70e4191960a 0x23e44a4894b0c06 0x14cc0c8891f12a2)) (q (w 0x73403f4191960a 0x6562998ee080ff 0x3f1c4948e3b1249 0x1f8c81e892f125a) (w 0xdbc299836d137e 0x2d5c54d848b032a 0x6560b98b050322 0xdb40478a5b11c1))) (q (q (w 0x5cc4a3836f112a 0x65417dc91f11f2 0x14cc60241958322 0x242448188f51202) (w 0x354c8388b6c8737 0x26fc53287e3172e 0x3f1c49489251032 0x5cc490890b125e)) (q (w 0x10e41b7909a8873 0xe6c34d86510a66 0x156c20c905f032a 0xdb4582819116ae) (w 0x64417d8b050736 0x40c46de41919046 0xbee1878c14832b 0xe6e4b6821911d5)))) (q (q (q (w 0x10e60ed830d1f29 0x134468d8b5f1d29 0x2f3452a455f8996 0x160c23090928b63) (w 0x317c44681cf0b0a 0x1ea42b4856f019e 0x26dc0ca848b0f62 0x13644838c55137e)) (q (w 0x23d448088fb0a66 0x41a4480419582e6 0x22346f187aa8ad3 0x19fc2b4478791ea) (w 0x6443288533032a 0x3e2a0cac8f511f2 0x41fc0c845698b72 0x1ee24dfc1951047))) (q (q (w 0x365c2d689030b6e 0x327c1dc8c6f0c02 0x23f463088f50a66 0x420c0c847b98322) (w 0x18f417d87e6940b 0x240c23487e78b72 0x241c47a8219140a 0x26fc46c87b911fe)) (q (w 0x4f40cb4a05832a 0x6546fd8a0494b7 0x5cc40d4a058322 0x5cc5258f749037) (w 0x1d4c07a8ca69497 0x122c36f84ef0cd2 0x2a6e0b9853318aa 0x220c4bc8c0b1145)))))) (q (q (q (q (q (w 0x5cc7674b0582e6 0x29e407e8efe97b3 0x26ec7d283d50a0a 0x5cc4e38b6d1032) (w 0x24b4439889102aa 0x13645ffc921123e 0xdbc82185330ca2 0x2f645824c05940a)) (q (w 0xdbc821836f0a66 0x20da605cc05140a 0x161415f846b20ca 0x1fec4d38a1f0cf6) (w 0xdf43b887630ece 0x303c2db85090a0a 0x10bc21a89fb0c8e 0x250c48785330832))) (q (q (w 0x3a94177467b82e6 0x253c187875f0e92 0x132c5bf837d053e 0x253c187867b0aba) (w 0xdbc8218c051816 0x28140c886b90ca2 0x243e1b78a048cf7 0x11a48408b8910fd)) (q (w 0x5cc40c89c714f2 0x30147ca8974980b 0x2c168218b05061e 0x252c602c30f1f29) (w 0x2ffc5829043129e 0x136433d890f2086 0x1eaa33dc6510a66 0x21bc1b7888b011e)))) (q (q (q (w 0x19ec46e88e911c2 0xbec3b1467b940a 0x16e446e8e9d06fa 0x24b47e58929124a) (w 0x239c2b488ea921f 0x19ee411867a8ad3 0x208e0b98ecf1259 0x32444a815b0749)) (q (w 0x7ac027808f011a 0xa2c1478a0305e2 0x1d7c39b8749145a 0x2c167cb830f06fa) (w 0xee42e785b3041e 0x28344fa886697ff 0x3cdc14a8311044e 0x386c3d2884502ae))) (q (q (w 0x25e445183f1011e 0x16cc5ff8963129e 0x194426c836f0b9e 0x89e29988230772) (w 0x252c4ba8c5718a9 0x25fa188c30f1f2a 0x89c18888679986 0xee40c085331046)) (q (w 0x19ec1b188b718c2 0x89e0b98a050322 0x22dc63084850561 0x14cc70d882d06c6) (w 0xac44c888ea8563 0x237447788e907e2 0x19ec502822711c2 0x2c12113c1730322))))) (q (q (q (q (w 0x6044b582b18432 0x2a6c15889468623 0x14cc187836f0622 0x3dec32742b18302) (w 0x198433485030d96 0x386c245845f108a 0x25e41f88c55138e 0x14cc41182b1129e)) (q (w 0x3afc33d8363116e 0x5cc5028191044e 0x252c54d89748563 0x219c299830f180a) (w 0x89c29982b1121e 0x55c445422782e6 0x14146db856f1636 0x2db42778a7908c2))) (q (q (w 0x31542458819138e 0x237447788e311d2 0x14cc26c822711c2 0x22dc63083cd0ca2) (w 0x64433d8a0506c6 0x1f2472d422782e6 0xd243e0829f0b1a 0x124130816b0dda)) (q (w 0x27d427987bf0742 0x3f42778863095e 0x292c07a80f70206 0x24544b6889f0432) (w 0x14cc1878c051192 0x29a2158c5e70ca2 0x3abc4518c65011e 0xac42b4431192fe)))) (q (q (q (w 0x4214487836f0622 0x156429982271872 0x28141b188b718c2 0x228a113c1910cf6) (w 0x73c44542b1839e 0x413454d889c8623 0xc441879045039e 0x89c502836f0562)) (q (w 0x227c10c87e68a07 0x42140e790492102 0xac418885031872 0x22dc630822706de) (w 0x19ec50283630ab2 0x5cc5b742278322 0x18547178b368a07 0x392c7504569916e))) (q (q (w 0x15be53888cb0bb2 0x257474d843910b9 0x3c141b0835d1b8a 0xd741b0842f0ade) (w 0x157c536855d0da2 0x19fc50285331e2a 0x29b221cc191044e 0x19842658a711fc6)) (q (w 0x27543948b5f0656 0x89c33f8a050872 0x176432344398322 0x7d40b581968abf) (w 0xa744fa813d027e 0xa145388b43056a 0x1ab42eb87290c56 0x31846fd867f06c6)))))))) (q (q (q (q (q (q (q (w 0x155c68e8363116e 0x281411384390ab2 0xdc43c342278322 0x240447c822710e2) (w 0x33246ab80de8873 0x40c22b7c90702e6 0x37c2c283b91902 0x241c62c8cc90f62)) (q (w 0x15bc481817308d2 0x10e4630890107e2 0x14cc47e88f911ea 0x89a21cc2270322) (w 0x37a21cc43906da 0x26fc63087b91992 0x23f421c82270322 0x89c1b68173120e))) (q (q (w 0x31845ae85b08873 0x26fc47e867f1f6e 0x64421c8227032a 0x200a0c8c22706da) (w 0x5cc0d5419582e6 0x6be0b981ae8357 0x161a113c17309c1 0x5cc2c1443982e6)) (q (w 0x6b60b981ac89c3 0x14720d8c1730361 0x5cc28d451d82e6 0x14660b985188a37) (w 0x16022b7c1730b09 0x5cc272458182e6 0x139e0b984e689cb 0x147a271c17309c5)))) (q (q (q (w 0x5cc4ff451f82e6 0x11260b984488b07 0x1132225c1730895 0x5cc4de444d82e6) (w 0x161e0b98a9c8b0b 0x267a2d8c1731349 0x5cc5bd467b82e6 0x1bee0b986fa8f0f)) (q (w 0x15823dcc173169d 0x5cc5b5456182e6 0x1f9e0b989ee8f93 0x1b7a401c17313a1) (w 0x5cc40c46df82e6 0x21760b989b69033 0x323240ec1731039 0x5cc4dd486782e6))) (q (q (w 0x26460b98c88921f 0x331a4cfc1731751 0x5cc69f49a582e6 0x26ee0b989c8936f) (w 0x1faa4dec1731c11 0x5cc19e47eb82e6 0x26fe0b98cf8867b 0x275a189c1730625)) (q (w 0x5cc51249c782e6 0x27460b98ba49393 0x20424ebc1731d59 0x5cc3f4481182e6) (w 0x27be0b98f428fd3 0x39721a3c173068d 0x5cc7d249ff82e6 0x28360b98a16940b))))) (q (q (q (q (w 0x71250bc1731d95 0x5cc7c041c582e6 0x13260b984c8944b 0x2b22505c1731415) (w 0x5cc80d4a6d82e6 0x2a760b990129537 0x40524e0c1731381 0x5cc78e4ac982e6)) (q (w 0x2c6e0b98c1c960b 0x28625a7c1731789 0x5cc06f4a1982e6 0x2d760b98c0881bf) (w 0x3e1236dc1730db5 0x5cc4f04b6b82e6 0x2db60b98f7493c3 0x1e8a0b8c17302e1))) (q (q (w 0x5cc56647a382e6 0x26e64dc8c0282e7 0x367a566c2190b0d 0x18fc3694b6f8bae) (w 0x2e963ce84e496f7 0x2ea67518e131115 0x236217ac2f5141d 0x294427349d793ae)) (q (w 0x29464fd839e941f 0x146a5e2c00b1c55 0x105a38ac71514f2 0x116c22c83cb178a) (w 0x2ffe75381aa978b 0x6ba41aced31069 0x28e42b74c0380fa 0x1c0416c8e7e9473)))) (q (q (q (w 0x1b40cc4c0597a6 0x141c28587749813 0x142e16c832e8a0f 0x116a605c3a10895) (w 0x4845504c15812a 0x2ad420587ae9543 0x109431d4ab588b2 0x11bc3d887e30ade)) (q (w 0x1ac42eb8d34983b 0x23c2254c4b8d6a 0x1ce312807298af 0x1ac4181836d08f5) (w 0x118429b856e88f7 0x316614e85e08c4b 0x3206002800b0255 0x322638987b10871))) (q (q (w 0x1db626080cf0ed9 0x8da646c2310515 0x8c45624015802a 0xa340638053003e) (w 0x1be40d781ad051e 0x2e2a11bc2c70e3a 0x188c3b24ac5895a 0x327e3118dd49717)) (q (w 0x15ba653c68b17a5 0xa045c24cc394ee 0x1864721428197d2 0x33261498764998f) (w 0x1caa67cc2391925 0x8dc1bd472b991a 0x11ea11bc76906fa 0x13bc35a83df17be)))))) (q (q (q (q (q (w 0x1ec223dc32909e6 0x32362c08bdfa056 0x241268dce4d0175 0x73c450c8a106de) (w 0x4ec0768d1a9a3b 0x323627e8c8c9a37 0x260a69ac71d0dbd 0x299440c4d3f8d62)) (q (w 0x1b40b081989aaf 0x365e10185e49aef 0x11a421c8a770895 0x367e1aa837a94ef) (w 0x36de38b86f31d71 0x1122557caaf08b9 0x140a3c2cb2d0f0a 0x1e742b64dbd8926))) (q (q (w 0x3826249851e9beb 0x25e2709ca911145 0x10a42094e1b8b12 0x1e2c38e81ac9c87) (w 0x2f402d80788f17 0x2fa45ee407988b2 0x2f766f48ae3073e 0x193431085d71845)) (q (w 0x392e78f864b170a 0x392c32086ab0da9 0x2dbe5b78de89cb7 0x297a72ec07b1e75) (w 0x1ad25b7c9d516de 0x28c0de4e659ad6 0x12ce72884b28147 0x1122728c1551105)))) (q (q (q (w 0x188c6fc478b8f16 0x18fe345863e9d2b 0x37cc1f5814f17e5 0x188c6814bf38a52) (w 0x35fe2ec8d7e9a07 0x1d9c50f861f0add 0x3d9422f903f06fa 0x3a6c3118281194a)) (q (w 0x2f4c3468bc9194e 0x291230fc701060a 0x34004862119b6 0x2b8c1408be9001e) (w 0x2f242ce868d0c3e 0x424230fcbd3194e 0x1d7c1be904b06de 0x241828abd2056))) (q (q (w 0x35ac346800f001a 0x191c35a86ad0c46 0x17ba522ccb10c9a 0x1f1c3eb85a51112) (w 0x1d942c4881b1032 0x232c74b895514e2 0x32c430086230c2a 0x222652285d90b6e)) (q (w 0x8647a9836d14a9 0x16dc40d87c70b4e 0x232c53887650b12 0x3a644aa8af71016) (w 0x18c4007800d0012 0x1d9652285d91962 0x1ac436e8fe7065d 0x10041b8839f0d16))))) (q (q (q (q (w 0x1b7604e84591842 0x202e1828ad116b9 0x21741a486f71f05 0x2b445978c21946e) (w 0xe7c200843b18c2 0xaec40586b10d16 0x9d4711827f0526 0x1d9464f86dd0c96)) (q (w 0x29142eb85d91112 0xaf46104d6b9962 0x31845688b2f06da 0x1a2c1cf84010876) (w 0x1f40d64c219c46 0x308440586b09d2f 0x9d413f82931ad6 0x327c0fe86dd0c96))) (q (q (w 0x175c2ec88890eca 0x116236eccb1148a 0xdc4405c4290142 0x1b5436c868b073e) (w 0x308600585d71962 0x35ae47f903b11b1 0x1b6434588cf073d 0x32c46b5807b0daa)) (q (w 0xa4c36e8c210bae 0x192c3b28c9f148a 0x202c1cf48cf9112 0x1b5436c868b06de) (w 0x32c436e800b119e 0x192c1498a450bae 0x1b764448765193e 0xe7c405c4291765)))) (q (q (q (w 0x32c436a86d90d16 0x327c36e8a450bae 0x146a36ec8890eca 0x1ec2c247658926) (w 0x2a440e88bc51113 0x1d7c17f837c83a3 0x7440dd80792056 0x132c72584ef01ea)) (q (w 0x81c36b8b6f18c2 0x1ac419182d5060a 0x18841cf86410d1a 0xf9430a8cb10bae) (w 0x1e652286dd1eee 0x3caa0e8ca5f0dad 0x74472d89dd00f2 0x1b7434686b105aa))) (q (q (w 0x1e66588a450bae 0x1e20e8c49309cd 0x2b445cc40798c3e 0x117c72243238696) (w 0x1e42408ad10dbb 0x38bc31f8ae2919f 0x23e231fc47d116e 0xb543584a4597fe)) (q (w 0x2f162ce8f1296df 0xc8a5ffc34b1731 0x1b5c3588481060a 0x1e44678533178a) (w 0xd2c0ee8a388647 0x293445b883b0a66 0x176471a86b69077 0x31840ea8e44919f))))))) (q (q (q (q (q (q (w 0x120441d847d16de 0x1b4436788cf08be 0xd9c3868e4483ab 0x18fc22f848103aa) (w 0x18fe30a8e2e83ab 0x75441dcbc516f5 0x754299883a83ab 0x20ee0028f3483ab)) (q (w 0x2f9a03cc1d500f1 0x1b620eac5f9084e 0x188c57b901104ee 0x1e41b688f4919f) (w 0x3f6479886b69473 0x1e44918a5f0bae 0xd846628e9a949b 0x23d46438b6f8db2))) (q (q (w 0x19ac4df848b0d1a 0x34925bdc0791256 0xe7c1f7822f079a 0x18842f785f11d36) (w 0x12445b786010c46 0x22c44908b7b123e 0x179c40c87d71246 0x26fc345868d11ea)) (q (w 0x1fd433586590542 0x28e446e892b1036 0x3c442784b6f80f2 0xcf42db83a10d6a) (w 0x249448e8e9d0b4e 0x122c40d87c70de6 0x237430f866b137e 0x13c603c892b1472)))) (q (q (q (w 0x15546fc8fd90db9 0x124c48f8a5f0dbb 0x19ac4df892309e2 0x1b2c29980791256) (w 0x3a742d344f196de 0x249427886ad0b6e 0x187c51c881b0f8e 0xd8415b44f180f2)) (q (w 0x3ddc76880e31a3e 0x19fc5a186610cc6 0x38e03c8a390e52 0x38c495858909e1) (w 0x38e30f8079124a 0x2c0472185551499 0x2bdc30a85f900ce 0x13c603c80e3124e))) (q (q (w 0x10a472186dd073d 0x3c1a30fc9230a66 0x3a6c2af8e4d207e 0x187c36c834b04ee) (w 0x19c278868d0d16 0x18544918af70bf2 0x38e03c80e3124e 0x27e2278c5330add)) (q (w 0x6aa2afc0f7038e 0x187e0e080831dfa 0x1b7631e902b0fc5 0x248e5e783dd0b59) (w 0x20745ae8aa913f9 0x27f63ce84e693f3 0x217251ccd570d89 0x196c40c4a4d8f3a))))) (q (q (q (q (w 0x7ac0f785f48cb7 0x2dbe04781b09687 0x20723c2c3f10f09 0xdbc4494b7b9446) (w 0x321e240864a9843 0x1f2435287d31d91 0x20d40d64cc597fa 0x308447b4d1f9126)) (q (w 0x14e42704c21839e 0x308407a890e9a4b 0x38d60a78ef91126 0x51268fcc211a3d) (w 0x1ec68f80b90312 0x53c4498c21035a 0x23dc76f803b1df2 0x347e71a8d35048a))) (q (q (w 0x392e49d8f270185 0xec71a8d1f0295 0x1c8201dc8f71dbe 0x347e07581891fbe) (w 0x6ac03d80f5028a 0x38d60a78c21035a 0x347a72dc0290289 0xc140a5814d0052)) (q (w 0x38d4389875f06fa 0xec77c88931842 0xee47b8edf0072 0x3d40148fa70ad5) (w 0x15bc03d8fa68ad7 0x1d9c3898a1f035a 0x52c182837d0ebe 0x1b644a085390ad6)))) (q (q (q (w 0x53c6108189031a 0x3b7c01c816f1262 0x26764ce81aa8ad7 0x51418280f506fa) (w 0x53c610856b029a 0x1ba22b5cedf0072 0x224a68fcefd0616 0x23dc77c833b0ad6)) (q (w 0xfc403f403b8076 0x15ae11b86de80ff 0xea71ac35f1f91 0x3d42d84ea183c6) (w 0x30840a68145060a 0x24fa751c07b1126 0x52c1968ea597b2 0x237c61081331d4f))) (q (q (w 0x78c01f8ea301ce 0x3ab61f48f6c9d47 0x308475180291d4d 0x3a8e01f81e311be) (w 0x30a753c5d10c99 0x662759c0770906 0x1ad452e4ec981ce 0x2ea765cc2106fa)) (q (w 0x287c21c845f1d5a 0x4cc0188ecb0ece 0x5340a580ed01ce 0x308449a82450492) (w 0x3ab6751803f03c6 0x18f418285b71d95 0x1ef43b48c2106fa 0x117c4d787b71552)))))) (q (q (q (q (q (w 0xfc0f18ead0182 0x2db2756cea31126 0x1ef438e814501ea 0x12044d780ed123a) (w 0x3c9c060845f1c9a 0x308449a8ead1276 0x224c01f820303c6 0x1bbc82a49af9d46)) (q (w 0x6c02680cd1ea2 0x6ac17782f10ade 0x1c4c3a48a1f035e 0x117c1be875f0ece) (w 0x24fc06085090a0a 0xc14196824501ea 0x22d4499814d028a 0x60446f8c21121a))) (q (q (w 0x3a8c449803f03c6 0xf7401a493f935e 0x1b403b81fb073e 0x4f4122823f0172) (w 0x39c076803f03c6 0x94403b8b4a827b 0x1c4c5b649af8172 0x278c765891d0ebe)) (q (w 0x4cc01789af0492 0x24d409e814b01ea 0x224c01f81e31842 0x24fc07380ed1d46) (w 0xe7c01883e8827b 0x1b403b814b03f6 0x30405d82450492 0x24fc07680e7027a)))) (q (q (q (w 0xfc0f189351d46 0xc147ca413d9df2 0x24ec48e814b127f 0x2ec4d7ce4d13c6) (w 0x1a4214839f0082 0x14cc50e813304b6 0x65c0ce80ed01ce 0x3be4610893500ea)) (q (w 0xec47b813d1c6a 0x29745ae4b4b83c6 0x78c3908c211aaa 0x392751cb4b027a) (w 0x134426582e10282 0xaac7518041073e 0x65c21b806d143a 0x2d2c39080eb0336))) (q (q (w 0x23dc09e8e35126a 0x15ba0a0c1e30076 0x23c2d842e19346 0xb8422f845b123a) (w 0x3be44498c21060a 0x504299803101ea 0x38d40f1803b0336 0x1c8465688f7027a)) (q (w 0x4f471a819700ea 0xe40f1803b11ee 0x26d448e42e18282 0x346c29989e31276) (w 0x1c8403a819d0176 0x3d417080ed01d6 0x3be44498c21126a 0xec47b813d1c6a))))) (q (q (q (q (w 0xb860a0803903c6 0x67405d8533135d 0x3b4075872100ea 0x5140f18c21126a) (w 0x38d40a0803905c2 0x78c01d88f7027a 0x355452e837c8077 0x65c03a80af0e42)) (q (w 0x4cc38980e70ebe 0x3d401481af1dbe 0x3be444981e31842 0x1ec47b813d1c6a) (w 0x2bc0a241418076 0x4f471a81e3032e 0x5060a0803b11ee 0xb8622f84691c95))) (q (q (w 0x1ef221bcc211c89 0x2474170856f046e 0x22d449980390132 0x268e03d8c21121a) (w 0x24ec05a804114a1 0x247421b846905c2 0x14cc4d18a1d012a 0x3ac3908075033a)) (q (w 0x3a840a080ed01ce 0x38d477c88930076 0x23dc49a81e3027a 0x2d607081fe8077) (w 0xa62070c03b10ad 0x1ad209ec203040e 0x20720a0c6ad0a16 0x180c51c42e18fb2)))) (q (q (q (w 0x142e4e9881c886f 0x2d741a8834d1a3d 0x5541a6cf07121e 0x1c8642b803b10ea) (w 0x243445a89330abe 0x20d446f82191842 0x268e77c88930106 0x34ea4d7cc2116b9)) (q (w 0x264c4f18b07099e 0x24d420482d115da 0xd340a88ad2943b 0x250450e8939068e) (w 0x243445a89330cf6 0x157c42b859f1842 0x26bc18583070432 0x157c42b803b10ea))) (q (q (w 0x20d403d88df0432 0x23c48e80890106 0x268c4988ef91126 0xec81d88de8077) (w 0x21d418680e08077 0x237c610867b16ba 0x116c1fe8dd881c3 0x1c821a6c9e308b2)) (q (w 0x22d44998b5d061a 0x224c46f8c21121a 0x3a4c752455f9df2 0x24742af8931069a) (w 0x308403d808f0106 0xec49b893511be 0x3844a08ef91126 0x38618685b08077))))))))) (q (q (q (q (q (q (q (q (w 0x22d4499803b0ad5 0x3be44498c21121a 0x157e23a856e8077 0x224c01d88350ad5) (w 0x243445a89331df2 0xc144d7403b9842 0xb0c375403b8076 0x1c8623484388ad7)) (q (w 0x172a41ac2071e7d 0x16dc4d5485785ca 0x2af438048758c8e 0x237e1878b98916b) (w 0x173435a82d917a5 0x247665d8c3c85b3 0x14ba498c09b08b5 0x57249ac3491936))) (q (q (w 0x34d40d6415d819a 0x268e2018e889283 0x14c45bb84b11865 0xd0c33249ab9516) (w 0x32ec1cf817d09a2 0x2bec04f802b16ee 0x10bc22e89ab0a46 0xa3a4d5d06f08aa)) (q (w 0x2ddc107873b8e76 0x41bc4d5805d1516 0x26ae22e807b08aa 0x1dd24d7c41b07ed) (w 0xaea50ec4f709f6 0x3912528c4ad0956 0x2e9442e4a5d8a92 0x89a5bbc3a71697)))) (q (q (q (w 0x391c2964ba5891a 0xd844ae4bd38a52 0xb842fa4c3386ba 0x13947d0889485c3) (w 0xc3c4834c3d8ada 0x7f40fd82989937 0x347e10c83469a37 0x2efa5eec61717b9)) (q (w 0x9dc2fd46f58dea 0x34dc5804dd98db2 0x34de23e8ae314be 0x1f423a8c070359) (w 0x38d62048f22980f 0x13ca648c4271921 0x1bd41bd4c0b9816 0x391e01e81488deb))) (q (q (w 0x284a720c1e31c81 0x264a725cf1f0492 0x3dc2d84e938812 0x4647974ea1861a) (w 0x3a960b381969d47 0x1132593c9e3164d 0x1f42c34ead811e 0x368e1958da29d97)) (q (w 0x300a767c30d05e1 0xfac6224c038396 0x41c5078574988b 0x3b7e23487e89da7) (w 0x289e1bd8a271eb5 0x293c82e8e2d09c5 0x1bbc50e4e2d9036 0x7461d381d09dc3))))) (q (q (q (q (w 0x9e605e827904cd 0x1fae3f585791535 0xdea77cc4cd0971 0x3be43584eff9f26) (w 0x3c4e20385fc9e23 0x29f65b68a7d1d59 0x3c564528a271129 0x289e4978a27123d)) (q (w 0x21ac45283551e29 0x2b440b58c089e2b 0x226a78ec1bf2086 0x39647224f23811e) (w 0x1403780469e4f 0x3cd64d981ae9e5f 0x33e203fc53900fd 0x1ec79a4f3f87ae))) (q (q (w 0x3d0e1358a549e6b 0x116a57ec00515f9 0x2f527a9c45d084e 0x391a115c22b2032) (w 0x15446934bd58652 0x3d6e27e84e09a4f 0x37ca7b6c4fd0871 0x1e27bac395093e)) (q (w 0x2645884079887a 0x38ce2cd8e329f03 0x3e0e34284a50cc9 0x382a7c2c67f0cc1) (w 0x15446be4e0b84ba 0x35de0ef8d769afb 0x3a82202ca870809 0x8047974a87838e)))) (q (q (q (w 0x3cbe1ce8f749d43 0x2cda316ccb10c59 0x27545464b379962 0x32c645b8e2e951b) (w 0x357a564c1a31591 0xe545934d5f872a 0x7260e48a24964f 0x1b62021c3950085)) (q (w 0xe0c3b64a258c42 0x30f626c8c3c8edb 0x37a461c3831185 0xe746af40df8d36) (w 0xe5e1cb8b269abf 0x2f52021c4850085 0x47423d4b278232 0x2f568218f1488f7))) (q (q (w 0x263230fc61f0359 0x1342ba4e2f87d6 0x10d47114f159ea2 0xc3c4454f758dae) (w 0x3e4e2c985a69f17 0x14b27cac9e31bdd 0x1f1219dc33b0d9e 0xcd454983bf000a)) (q (w 0x264c6c284588f8b 0x104621384109b0b 0x3e5e02e80611515 0x191a5f3c62f17cd) (w 0x185c0ea864b1fe2 0x3dc47041d59bfa 0xc744834fa190b2 0x405c0d64fa590a6)))))) (q (q (q (q (q (w 0x12bc15a86689f4f 0x27961f489e49f7f 0x169c1e885910f41 0x25424c7c98f0b52) (w 0x11ac72245018a02 0xb045d04fc5839a 0x3f2617982f11f8f 0x410a7ecc1cf113d)) (q (w 0x228a7efc1bf033a 0x326c46c4fe39f16 0x23ac187897e9937 0x226c74188a29fcf) (w 0x3fc60ea8c389d07 0x40464968b6b12fd 0x404e33e828317ad 0x273a644cc890359))) (q (q (w 0x78c83c50158222 0x406e29c892ea033 0x40de44f808f1251 0x2422072c11101c9) (w 0x394a81ec87106aa 0x406c48f4e538d0e 0x41561d38226a037 0x1dc40fc831906f9)) (q (w 0x3774298505f8f42 0x1f1c2d54ddd8a5e 0x1ec70250659036 0x17e42ff8d8504a6) (w 0x17fa833c3ff0732 0x39b2834c5f91c66 0x1d442734e6d8816 0xdc4568475185e6)))) (q (q (q (w 0x41be23684e2a0db 0x41c647381071135 0xfea83fcbc920d1 0x292433443fb8d06) (w 0x12ac5d7840f09de 0x7840a246839a46 0xe044d24d238072 0x41a24d2c98b083a)) (q (w 0x119476c508387f6 0x2cc2842c4e10872 0x2cc61d98ae3173e 0x28966308a25073d) (w 0x2e7e27e8e8711ed 0x3642752c0e71d49 0x277c7015087949a 0x2bcc4bc49df8b72))) (q (q (w 0xdb44764e0391d2 0x52c16b8144a113 0x1c5638a81aa85af 0x8da846cf05200d) (w 0x256c48a88410396 0x70443f41cb9192 0x346451a41c1913e 0x3466595819090ff)) (q (w 0x339a849c1dd1089 0x108c2f74ce78ca2 0x8c42d3441b8836 0x18746ec50958472) (w 0x2f761cc8bdc9bb3 0x12943328d170d61 0x11f45718a8b0d02 0x27a431e4d178812))))) (q (q (q (q (w 0x401a1edc3d907b6 0x1ca478289d505aa 0x3af45f849e98cfa 0x155c78d50978942) (w 0x7563d681d49e37 0x21227eecfdd0d61 0x23fa84dc1db03ae 0x23a284ec9010b12)) (q (w 0x13f44dd4e259c4a 0x17b43e38f5ea13f 0x2dec2268e051036 0x53c4a050a1874e) (w 0x429669a81b0a147 0x30e24f4d01313d1 0x3fca62dc61518b6 0xfac58a50a78b72))) (q (q (w 0x42a60eb87b8962b 0x27b62fc89ed0bfd 0x121c4d8842f0a51 0x3232243ceb50956) (w 0x44c0de50ab8a72 0xb6c0ce50ad812e 0x3c6005806d01e2 0x12940be8cbb13b1)) (q (w 0x26520bec3951caa 0x1f411b49958b6e 0x9e67878278a15f 0x3c3e4b9835510f5) (w 0x250c4af879b1265 0x3a0a3cdc5970b22 0x1f444f493395ae 0x3db44b850b19082)))) (q (q (q (w 0x94c1a34937926e 0x78c7c886b0a167 0x3dd27c8c14b0292 0x1ca415e4f758cfe) (w 0x23e285ac0071eee 0xffc6865059a0b2 0xdac7ef9058a16f 0x416285cc5e10402)) (q (w 0x42e43258f7b15a2 0x42e685786dea0b3 0x223447988ab105e 0x3dec56890bb91f6) (w 0x1fac48050bd8c96 0x416485e89031212 0x10ac213842d1f5a 0x19ac2db839307fa))) (q (q (w 0x2b8c36e8902884f 0x42dc2138bb308be 0x1ad435885b717a2 0x2a9c00283710552) (w 0xca408c8303216a 0x1ac2213c39906da 0x1c21382bd05a6 0xdb419481190606)) (q (w 0x1fae23a882e884f 0x175c7c889030dba 0xaf4340839f07ce 0x1ad435885b705a6) (w 0xc0c5538007084e 0xaf61b683290232 0x52a213c42f1015 0x158c1f38b27031e))))))) (q (q (q (q (q (q (w 0x13441948119073e 0xaf421386b50d62 0xdb41818aa7216a 0xe7a0c7c3290232) (w 0xaf659f86b109aa 0x8ac7a989d50292 0x89401583290232 0x63c0128033043e)) (q (w 0x139407c8a96804b 0x117c3ce845b0742 0x6bc03d89bb1a9a 0x214c8118ea9111a) (w 0x1bdc012836d11ee 0xdc40128ff510ba 0xae21e8322804b 0x920a4c02915b9))) (q (q (w 0xc847d9402596d2 0x2ec6c789e2831f 0xc94004421f80ea 0x410c44c818f043e) (w 0x41b404c803906e2 0x15c20c7c119037e 0x2ab4131421f95c6 0xedc01e83e8844b)) (q (w 0x98e0938b388457 0x17f20c7c18f205d 0x290a181c40d1a86 0x13ac62584cd0802) (w 0x27e44dd4321954e 0xe8403d8ed28653 0xf9c12785e4884f 0x179627e8a6c8ae3)))) (q (q (q (w 0x19d440184c50d85 0x1d7c1bb8bfd0eea 0x18dc2e1902b101e 0x52233ad02b0fc6) (w 0x1a847b8480b8902 0x19924eac3170636 0x6f2406cd6f101a 0x2a624fcc1610126)) (q (w 0x37c2536cafb09d2 0xefc43f4aa79cfa 0x2b8a556c19110ff 0x2ab60c88aad1802) (w 0x3c8256ec5d91cc9 0x29d44c54b27872a 0x77c4fc4c018f62 0x28be51785189a87))) (q (q (w 0x15ba6b7cfbf20e9 0x117c7764d8b9b16 0x29a6534855e9b1f 0x401237ec6e50df9) (w 0x1f646a74e659c6a 0x3a226a7c81d0b0a 0x2e2c6434e898aaa 0x188c36c4b8b9ed6)) (q (w 0xc4c8444f2186c2 0x2d72432c865120a 0x33245c54f71861a 0x11943ba4b8b9ed6) (w 0x141c82e89bb0a6a 0x332642e8a1f0c4a 0xaea18cc31916b9 0x39c075893506da))))) (q (q (q (q (w 0x5bc0ce819b00ea 0x64c0a6493583c6 0x32ec4f180410176 0x78c72a89350a9e) (w 0x544370493582de 0x422418586e90c3e 0x258449a888106a2 0xc1442e86f710ca)) (q (w 0x2d7478382c70696 0x24ac044808300f6 0x245c36f8237011e 0x24144af88cd1a3a) (w 0x7e41188ed68c3f 0x32c28f4f918e66 0x370c3768fad921e 0x179c22c83eb1f22))) (q (q (w 0x207451d885d0f52 0x2c0c23d86da9f23 0x3f407f88ed127a 0x34740ab890f01ea) (w 0x147223dc94d10ca 0x55414586370bd6 0xd6411882390a76 0x1ea47c8897703f2)) (q (w 0x207451d8aa910ba 0x1ec5ae8f07058e 0x23c49580890106 0x347448b86df046e) (w 0x5563ad895f119a 0x8ac1acc0e71a35 0xe7c020814d0182 0x1dd403b806d097a)))) (q (q (q (w 0x78c23985b7048e 0x9c4440863b0c6e 0x257c48b826b06a2 0x3c1c318886512c2) (w 0x40ac60e881d1552 0x8ae68e8b5d060a 0x287482f84c718d1 0x14e44e28ed707aa)) (q (w 0x554118831b1a4a 0x217450f822b03f2 0x2064532881d1476 0xb1c8158c1d0ebe) (w 0x1bbc4a68b5d1e0e 0x3c5c39980890106 0x23c495861f08f6 0x1b7c11b863100f6))) (q (q (w 0x23344af8d1d122e 0x12f41ec875482ab 0x117c4f186dd1376 0x187c23d86e102aa) (w 0x23c04180891256 0x40ac36f8c1d046e 0x257c48b88cd0c62 0x3eb20aacd1d12c2)) (q (w 0x8ae42e87a902ae 0x34ec27e84d51a7d 0x3e046f7839f127a 0x2c741fe8ab50f5e) (w 0x2584062822b129a 0x120422c83eb08b6 0xc14432815512fa 0x2412118cd1d16ba)))))) (q (q (q (q (q (w 0x14dc440894d126a 0x257c48b87550a8e 0x2d74182886512c2 0x11ee68e8f070696) (w 0x25bc1a988bf131d 0x260c1918701130a 0xe2c28483d909f6 0x8c437086ef08f6)) (q (w 0x4d42b789bb098a 0x1f1c42e8a1f0346 0x5544be843d1036 0x3c1c163830510ca) (w 0x8dc044808316ba 0x233468e86df122e 0x37c476447b92be 0x143c1df83c1061e))) (q (q (w 0x4d64328135127a 0x19e419189d11309 0x108c09a8f5b1306 0xf542bc8477071e) (w 0x217450f897d1a3a 0x33d44824135887a 0x261463e89831716 0x5544be88670a72)) (q (w 0x14cc40d89a70f3a 0x347442e8a1f09c2 0x163413885f2871f 0x16a42d28289117e) (w 0xe3c49e83bf12de 0x108423b838d07ae 0x1e7c3c9813509c2 0xc3e087fb0f1a)))) (q (q (q (w 0x2a40d18f170dc2 0x206c3e3885d143e 0xfac21e881d0fb2 0x120422d83a108b2) (w 0x3c1c163815512fa 0x8dc044808316ba 0x233468e86df122e 0x139209ac47b12be)) (q (w 0x1ebc6f7893d01fe 0x8ac118894d163a 0x1e7468e8135018a 0xe8422c83eb10ba) (w 0x5544be848108b6 0x1b7c48b8236826b 0x4d403d895f119a 0x23c11b41359a3a))) (q (q (w 0x233436f81351256 0x4d668e895f122e 0xfac2998cc30891 0x14a20aac5310a5a) (w 0x1c4c1f587b109e2 0x5540a781ad0f16 0x245c46690b88463 0x4d44218d1d12be)) (q (w 0xe361f58b8c826b 0xd4c06381590029 0x6bc0d680ad1b82 0x1c24532837d06f6) (w 0x1ef43d987690e3a 0x5603e85390ade 0x8e41ec86a1186d 0x4d609a88a0871f))))) (q (q (q (q (w 0x1b621e0c4230c21 0x41f431f44238bee 0x13c629987a288f7 0x143e14085cd1245) (w 0x3c7a2f5cbfd11bd 0xed4560447b88f6 0x18465bd84468bef 0x187e1c98621166d)) (q (w 0x10da350cf150355 0xe5459844378cda 0x1e2e6cf88488eb7 0x13ec2bf8e271315) (w 0x1e241d38b7709ce 0x146a3c6c85d0f3a 0x1d523cfc57b09ba 0x40c23d7c5350a6e))) (q (q (w 0x35da421cff506de 0x3dd409a40f181e2 0xe7c1d989309093 0x37ec09a486593c6) (w 0x154c2a78d789103 0x233655b81349143 0x25ca2b3c5671089 0x3cea46fc07d159a)) (q (w 0x19a409a48ed8742 0xe541ef821e8cd3 0x31d465845e38bc6 0x195433449058c96) (w 0x34a42d746558916 0x116c322844e922f 0x30344a7444f8b5a 0x35a409a492b92f2)))) (q (q (q (w 0x24f67f18b5c926b 0x25361409063154d 0x1f8c2e184670c79 0x23c4a04467a056) (w 0x257e0ee80109283 0x240447a8edf1205 0x1af42f749619212 0x25de737897492df)) (q (w 0x14f629e860b13a1 0x19824becc350891 0x14aa344cbe30d12 0x1ad2295c40b1976) (w 0x12ac09a498399fa 0xaa615481348957 0x4d2156c2ad0269 0x1a1c09a42af855e))) (q (q (w 0x198e33181348d0f 0x4d2330c6610269 0x194434b46658cca 0x261650081348d2f) (w 0x12e215dc6510575 0x19fc09a44b98ca2 0x1a1634281348cff 0x4d2250c4a10269)) (q (w 0x12a409a44a5894a 0x12de32884b68953 0x4d225dc6510975 0x12bc09a44b18962) (w 0x197e32f8134895f 0x4d215cc6510571 0xad409a46818d02 0xace1598134856b)))))))) (q (q (q (q (q (q (q (w 0x2ba24c7cb2b0269 0x19445674a018ca2 0x2ade5ac8134956b 0x4d2560cbd70269) (w 0x19446294acd97c6 0x2ba63288c6a959f 0x4d2595cc7f0269 0x2d5c09a41318262)) (q (w 0x2d5e5f881349663 0x4d25accbe50269 0x19446724b8b9aba 0x2f8e3288c6c97af) (w 0x32da4c4c9890269 0x19446554be58ca2 0x30363288cf697e3 0x4d261acd210269))) (q (q (w 0x358409a4bcd979a 0x314e3288d40986f 0x4d2634cd9b0269 0x33b409a46678cce) (w 0x2be657c813498d7 0x4d2561cac30269 0x374c09a40a5814a 0x28fe51f813498db)) (q (w 0x2a3263fcdd10269 0x19445334a8d8ca2 0x1a4e328869294cf 0x4d253fc65114fd) (w 0x365409a4a7194e2 0x32de74381349957 0x4d2661ce850269 0x19447304bc19782)))) (q (q (q (w 0x2d4e5a9813499cb 0x4d2676ce230269 0x19447474c85990a 0x33de3288d8899eb) (w 0x4d254cca990269 0x3ad409a4d1b9cf2 0x2d565aa81349a3b 0x4d2690cebf0269)) (q (w 0x1ca409a467d8cfa 0x34a677d81348e53 0x276a69dcee30269 0x194472449db8ca2) (w 0x35066af81349a7f 0x4d26accd590269 0x2dfc09a4d119a22 0x2016328880496ff))) (q (q (w 0x4d26aec6511af9 0x19446d247f78fee 0x6460c881349abf 0x4d26b0cfb70269) (w 0xbec09a4d699af2 0x35e67b0813485f7 0x4d2602c6511809 0x19442594d7d9fd6)) (q (w 0x234e46981348967 0x4d26c4cf850269 0x194473f4a7b94f6 0x26ae4d581349b2b) (w 0x349a6cdc6511e21 0x3e0c09a4d278ca2 0x25a64b481349b4b 0x4d26e8c6511df1))))) (q (q (q (q (w 0x19446ee4d5b9ab6 0x377680981349ba7 0x4d26fdd0070269 0x1a0c09a4e23a11a) (w 0x346668c81348d07 0x4d2713ce530269 0x3c1409a43fb87f6 0x2e7e5cf81349c93)) (q (w 0x4d268bcd170269 0x420c09a4e539f7e 0x2ab655681349cc3 0x4d2737cf1b0269) (w 0x203409a48c7918e 0x1946328879a901b 0x4d23cdca6d0269 0x425c09a49e993d2))) (q (q (w 0x3096612813494db 0x4d2243c4870269 0x2c9c09a4e799fba 0x5f60be8134964f) (w 0x4d26b7cd6f0269 0x228409a4e7fa066 0x25364a681349143 0x4d2742cfc10269)) (q (w 0x9bc4f541358d12 0x1dc43e881f90b92 0x18ec31e842507b2 0x24644688aa91476) (w 0x80440b468992c6 0x3a1e1868b98902f 0x35420cfc063033d 0x82c36c86d70c42)))) (q (q (q (w 0x20742c48ee69aa3 0x3ad627e894e9d1f 0x23fa75fced50dbd 0x67276ac901067a) (w 0x38e2069c0d302fe 0x3cfc31b417f8b72 0x1ec5654ee38c76 0x23fc7f988d89dcf)) (q (w 0x14cc82e4ef99202 0x3c1670c905c9df7 0x2272788c7f90985 0x41720e1c87d0386) (w 0x144704487d8a76 0x1ebc3708159035a 0x4144dd905d079e 0x1ea437b908701fe))) (q (q (w 0x76c4284f1590ba 0x27e44fa88a883b7 0x3c6e02081172032 0x27e472080e71151) (w 0x2cfc3678a5a93f3 0xf8c64688ef0d5a 0x24c03680bb08be 0x14cc6d889f9022a)) (q (w 0x318478d803b0082 0x63472046cf91ca 0x318436790ad0226 0x1b408a418d91ca) (w 0xc42367c1bd0176 0x21bc0ee882d031a 0x6360df81db03ae 0x25c6d88ec91151)))))) (q (q (q (q (q (w 0x1392059c0b30126 0x2ddc3ce88e71e9a 0x1ad401d8a6110ba 0x3d408b8249047a) (w 0x3ea40de82991d9a 0x278c46e8e4d0166 0x52a11ec8e501da 0x58408a8dcd1d9a)) (q (w 0x23940768e4d047a 0x37141228142847b 0x35dc1b28367022a 0x2cc05c823d0342) (w 0x36c40c48d228287 0x50c0368115037a 0x45469140b38166 0x1b3c0368db10312))) (q (q (w 0x512059c0b30176 0x25c08a88a901ce 0x3712059c0b30126 0xfc6d88fa91f6a) (w 0x6fc18880b30072 0x75c43740b3831a 0x20b2059c1db0166 0x51a059c0b303ba)) (q (w 0xdbc1b5411589a6 0x3934766414384fa 0xc420c6c0b90176 0x53c48741a194d6) (w 0x8f66da8b5c83b7 0x391214cc5391c89 0x1a7c6a943118d76 0x39144e8905d08e6)))) (q (q (q (w 0x3eaa269d02b101e 0x134c31d83d70472 0x3c1c5ae8c1d0c6e 0x3e62269d02b0fc6) (w 0x220c50e837b1eb2 0x13f448c896311a2 0x1c34815905d0ebe 0x33b413e8d048d3f)) (q (w 0x42e445146bb9bba 0x2344422890706de 0x1c345ec891912c6 0x188c63a85550526) (w 0x3232367c20914be 0x1c346bd491988be 0x82464f8e4d1a06 0x188c5ac86cf0db2))) (q (q (w 0x82435d86df0ed2 0x117c6fc46bb8c46 0x20481d46cf9c8a 0x14cc3678a5e93f3) (w 0x344a367c6230412 0x1c343674485890a 0x82452f85d7090a 0x1ad2367c5550c46)) (q (w 0xb9432c4a5b9e62 0x240484e8e391732 0x206c3fa87c711fe 0x19ac6818ca50e1a) (w 0x3d9413b8af70b6e 0x3c8431186d90696 0x1b3c68a868b0d76 0x1b3c36c827d0c92))))) (q (q (q (q (w 0x75c5cc42778c46 0xd2c17188711936 0x9dc672836706c2 0x3d5440142778d76) (w 0xd9c6a44649920e 0xe543118ce5159e 0x1b3e0eb88828d77 0x117c68a85331919)) (q (w 0x1c3436782930c96 0xb8c01d862305ee 0x9dc35d86490cd6 0x81c1b08cf485ef) (w 0xbde31182f70c93 0x206c4d384fd0d4d 0x29ae03d903a8d77 0x1b5433586bb0075))) (q (q (w 0x1aee84982e30c46 0x1aec14986231209 0x36c08a909a8d77 0x1b4c265880d0cca) (w 0x1c346ea8e4d0d0a 0x1aec1b083670662 0x80410382e305ee 0x4560df86230412)) (q (w 0x393408b81bf1665 0x1c348218dd52136 0xcc41b386230412 0xbde1718201040e) (w 0x191c14e8c73168d 0xa4c5718b3715a2 0x24140c88aad0d0a 0x82467286d90daa)))) (q (q (q (w 0x45417b83318c46 0x3394694411584ee 0xcc4103836f056e 0x1b3a17bc2e304ee) (w 0xa1c03a8331861e 0x824149847b04d2 0x4541b7800b0c46 0x9a4585870c84d3)) (q (w 0x6fc08a8ae1060a 0x104658426985ee 0x24c03780b9017e 0x7f483086230526) (w 0x2b841348113021a 0x1be17181bf022a 0xb8c08a81cf1fc5 0xd9c198406f80de))) (q (q (w 0x21c2037c06f022a 0x410c1b780bf83ae 0x9a62eb8484822b 0x8241348c611a05) (w 0x317c01d42698c46 0xdbc0ee882e850f 0x1bc08a826915a2 0x4561008e9e80df)) (q (w 0x340c1048e9518c1 0xcc62998e4485ef 0x340c03782f708be 0xd9e249865a85ef) (w 0x2f62242c07d2075 0xc1c3ac46bb80de 0x1da41bd837d1eb2 0x1aec4b188d10dbe))))))) (q (q (q (q (q (w 0x604037826b0d72 0x3d5478242f785ee 0x41c48746bb920e 0x1f4c42b84c28d9f) (w 0xc2c39186f10ff2 0x215e5ae880d860e 0x1ae431888fb1156 0x1fd43e3806f04d6)) (q (w 0xb947c949059036 0x19640f68b5d101a 0x24141b086d50cd6 0x188c13586b90c62) (w 0x206c3fa87c700de 0x233c03c8c38920b 0x32944fc883e919f 0xd8436a868b01c6))) (q (q (w 0x188c4828589213a 0x241613b88cf0d36 0x33943248c9b17fd 0x226a4fcc6230c93) (w 0x2e242458a89050e 0x217c071894718aa 0x1b642998b5d061a 0x23fc4b5887b06c2)) (q (w 0x29e44fc88cf120a 0x1bc31182e31032 0x1b62143c27705ee 0x45432448cf9a92) (w 0x1bc31182e3050e 0x1be0378f06822b 0xb8c143cc9b16b9 0x1a7e34f803a8c93)))) (q (q (q (w 0xc143944905955a 0x2b3e3d8856e93f3 0x82423c81910d3d 0xb8c20c853304d6) (w 0x1574217864b0526 0x9dc6a486d509a2 0xd2c67682f70db2 0x241408a862300de)) (q (w 0x14cc135820905c6 0x10bc32582930832 0x9dc36a84d10aba 0xd2c67682f70db2) (w 0x1be08a862300de 0x1040df8f2b1959 0x124c1578664822b 0x185436590990916))) (q (q (w 0x15548268533022a 0x318402090791842 0x3fd40df8ad11132 0x178c058864c822b) (w 0x2aac06c81970dc6 0x105c0078d5505ae 0x1c30a86230da2 0x155c72685550016)) (q (w 0x1564020907901ce 0x3a058cc611f76 0x37a41498ded1e56 0x2c45898c870c8e) (w 0x393463081bf1f76 0x39c2ab8ad11132 0x30a058c1151fea 0x193208ac29300ea))))) (q (q (q (q (w 0x45400782950bb6 0x318472680410162 0x6fc56888991fea 0x42058d0430aae) (w 0x86482442af839a 0x1d4c09982f10772 0x19041f486df0062 0x29a17bcf2b01ea)) (q (w 0x64c03682331cb6 0xbda053c0c30182 0xb5c65680b31fc6 0x2a440538e3f1e8e) (w 0x3fd47268041022a 0xe7c05881bf15a2 0x410c2ab8559039e 0x2e0c27540a79132))) (q (q (w 0x2ce25c84ee8163 0x2be446680db16a9 0x20b47bd80bc822b 0x2394234846b11d6) (w 0x64c600856e8327 0x2374030805b0342 0x31a445483a107c2 0xfac68e8cb71312)) (q (w 0x263c59a839f0a66 0x2b0c2558ab70a5a 0x239408a88cd056a 0x5ec65b8c7e8327) (w 0x2d520c9c193022a 0x1bbc28340d981b2 0x11e6260905485ef 0x3172283c67f1435)))) (q (q (q (w 0xe8449845598fa2 0x176e24989b68abb 0x238c3ef8e810ab1 0x1d622acc8ef11b6) (w 0x2d3c1388239058e 0x11a45df837d06f6 0x1edc55487bd0ed2 0xb3c15c45e38e42)) (q (w 0x19061958a548573 0x10e2323c3eb16e5 0xe40a5469f94c6 0x1b4618783788d97) (w 0xbc23dbc9fd10b9 0x21a2482c8e120b6 0x31224dbc8f11d9e 0x355c59149fd99ce))) (q (w 0x298e3018e8e9437 0x962554c5c10d49 0x86475f4aab84de 0x8142cc8ccd12aa) (w 0x2be647282090416 0x226457c8f311bbd 0x2d4c4b4829f06de 0x59d8b3a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,2535548815970330051589262740283409),(11,1188999232510689289),(18,136903090692231),(21,1139547611097325726),(22,14429577351),(29,14362787926),(33,8892249488366194991249),(34,8892123369431062618246),(35,435805674616520401644369838214),(55,139104395567159),(57,72845898136035275971076235),(60,139104932995279),(63,4612167953620597465105),(81,510079659085119510680716787846),(82,1121530463405916274),(83,1139543211708235809),(88,532377693172809480414463901836),(89,8043748806615549231219),(90,950359037580492934),(95,12483526689),(105,4462669911486872350414054800588938),(106,116560246309013),(108,986406526297202802),(111,126456119214201),(112,2029285980340234665998),(113,139104932995150),(114,64987511238522682488291475),(116,64383048328715367900954771),(120,4462655047742924050855373231497355),(121,64078972100324597892792456),(138,986406528377864306),(150,963870386419859607),(152,9335020892325443477618),(154,9298276031215621808242),(158,16107610289),(160,1121523862779265176),(161,1135011022027235487),(164,114363102060679),(170,66196436950010233708871694),(173,163418362162067680691423887366),(174,10404369009578076233738),(177,842260551895662625),(184,66196141802109452939427862),(185,136354878382214),(186,842260002139848737),(190,39050697307853656492086834695792287858),(191,108203325485551235583762470),(198,4624914332128403415690150440697992),(199,113811735502881),(200,995415378846400626),(201,986406528108871734),(202,4464634533977927385120),(207,8117414163180929843339),(208,12214255649),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1288046537603203086),(217,1139531115805270173),(218,29922832695026112912244742),(219,202324166189164),(224,1080950782457413665),(225,1053929184693141537),(226,130869503854033742759862286),(228,50033617788953),(229,15975961310915394265102),(232,103367400792108542871592982),(233,963870386017198219),(234,8892389114798587617460),(236,86871620321313),(237,85214298890262),(243,80273610948643),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,111234457600773039487164461),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,194621209362531),(266,11437526317883373985814),(270,10847144912192706764806),(271,5030634339535196795101708847538374),(274,8707921659766699933834),(275,1540279456911474758),(276,126456253825191),(277,409868250168680467),(278,126456052375686),(280,66196436616743308373516302),(281,932325396946477086),(282,7302553858654636807934968194465862),(283,130869909619354619324129294),(286,136351656902688),(291,72543223797119520225738892),(294,1040418382992457758),(300,1342130966025822218),(305,968389382498607239),(306,128655344107691),(307,128654404575370),(308,9335174030107010637969),(315,1139543211574140983),(316,70729835063185730297741448),(320,1121528813870252205),(323,136351925583904),(332,68725584298016),(333,16107577488),(334,128107534688406),(338,1378131176279400466),(339,1378164161628233746),(340,100617462112370),(342,102816485367922),(343,5387097863744825597983),(344,136350046027809),(345,100617327632498),(346,102816350888050),(347,837769598330101906),(348,851282596369686643),(349,819754100241612915),(350,9187505484335053996181),(356,1819518574713471015),(360,1058466322915647630),(363,815239503753166984),(364,136905372786869),(366,1044936279223894046),(368,58830449360938),(371,168229104672791),(378,102266997989522),(379,2028461336664185536115473586929670),(381,15532703508297496846374),(383,10201727009),(385,1062978718636040331),(388,123617129618052973334986786),(392,563014282167058464),(393,450585),(396,2751725593),(400,616568195162869804197345689739),(401,9335174030109292347470),(402,6752269527285920612497),(403,136905372393641),(404,66528037437472),(408,14831714336),(409,136351858475160),(410,1040449725315596422),(413,9335156003616356540603),(414,517972787932479526),(419,344102),(422,69823878784447326914224270),(428,72542080031429107800686726),(435,522480784801194034),(436,9335151500564874297500),(454,1558357079889764378),(455,277330306792439746886575341625),(456,14499591248083033849922),(459,1040445326866129038),(461,1080990366620844071),(465,391856603189739542),(466,856725236946700783730016108570),(468,103375480398456633684475911),(471,12027664488512367419398),(472,12027736546106405347334),(480,2515288693821595278891962281033762),(493,34155438284886498997313550),(498,128103306305670),(507,12175256455500821782538),(508,12175328513094859710474),(509,136904969724018),(514,1053963273782313099),(520,1053962173599563979),(525,1630361895557537869),(529,9335043406478376927403),(531,60149335686491133622616095),(539,4612231017211802509372),(540,193519952724000),(547,12322906976431257542726),(548,1504246261309063182),(549,1504246261309030414),(550,1504245711217672206),(551,74961924144223049041117326),(553,990912328974876819),(561,136349643120727),(563,66528037429321),(566,136353804386393),(572,103366958025213128301256783),(573,9335137998015148032176),(578,56628540071953),(579,8080642293117458972786),(582,2028466291749516060052333485178886),(589,12470512451469814947858),(590,12470512453668838203410),(592,118211795902578),(594,120410819158130),(596,117112149532786),(597,120410953375858),(599,118211661160562),(600,120410684416114),(601,69521278363136448215449715),(603,963886882650996851),(604,981901281160478835),(605,981902380672106611),(609,921139219441970303187357696050),(612,2515318406800869481699317691990048),(617,309519468376654690054385713184),(619,9003002017000365203609),(624,193520221224992),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(630,968389381894381715),(632,9334597487985141678112),(634,129207314800810),(640,9298212975317508284491),(641,50583642456090),(643,1139547611097276530),(645,359),(647,9187564043225508987053),(652,1558296054712647754),(653,1558296054712647706),(654,1558296054712582170),(655,1558295504352788506),(661,68916852337807882366197899),(670,563013732679770189),(675,15052993575241854238749),(677,2515266406971510306941989988876316),(684,511825889608668849076150633834767496839222),(686,936862532618035271),(687,1585329197415661585),(688,1585329197147226129),(690,34760307072599182939512861),(691,871584749912809560241613758496),(692,76473708761182573486997692),(693,282280554353289553171869614098),(694,12618090910408166268998),(695,193520221159456),(696,136355549880457),(697,3813882065134531181969828853543102339344777250),(698,10551929453568162258958),(699,43432857034774),(704,193520221225040),(705,1855549574514081824),(706,17594266599438),(707,171154380106678286),(709,4125806661722910743014263376384913609589063714),(710,194621209395299),(711,12483543073),(718,15369461874),(728,252219173399347214),(739,13282160193960348811304),(740,13282196222757367775272),(741,891425031574052344718489354278),(749,6937391256114866212516770131591240),(751,1117024664621465768),(752,1080992019110232232),(753,307043285586923596391278444572),(754,544997684231725112),(757,1012672735531866478068896120864),(763,1085494517682487497),(775,14905473674646081077292),(776,481935193277063238),(777,7383693401798483610300883088785451),(783,9335169526511208890573),(786,1585317101915709472),(788,1135039063399415980),(789,9335151511563211866284),(790,9298244509318241820880),(791,1135039063399170220),(794,1053925882802675799),(799,76473450479740094089068732),(800,9187316319954417287321),(801,130307833077937),(803,111608819572818),(804,136351924543520),(808,1666451723256750181),(810,97863179329587),(813,63779392602162),(815,134704335839346),(816,16376283250),(817,16376021106),(818,134154512908402),(819,1139531116543697010),(820,14094319730),(823,13872496542212319518776),(826,20771641885508445931559944650437754914),(828,13724918087124272185396),(829,8388870173),(830,1139547609687883890),(831,139104933027954),(832,136905641074802),(833,1058466873409724530),(834,139104664330354),(835,139104664068210),(836,578521232267633675277685002300273474306088),(841,9150688572223633391731),(842,1085496716705276043),(843,1135041810500321395),(844,1135043461982617780),(847,188572150399008),(848,3189129079498663876464937027514075718432735238),(855,1121530463137374361),(861,9150566962938932068384),(867,517249969260297448407461202620828797698114),(869,6789122479188201316487),(871,391843406298734618),(872,1441218405239021600),(877,136355549855927),(878,7584153680),(879,432),(880,14351864145614343323654),(881,8486466158039661658246),(882,14499438098204019736582),(883,14647012050793696149510),(884,14315123789751604543522),(885,282280554021248159845097685010),(886,14942159955973048975366),(887,15089733908562725388294),(888,15089887040847405711394),(889,3449143),(890,508966136822857760),(891,3514655),(892,3547439),(893,37782916774058281973399612),(894,9777071615334374522886),(895,2203913),(896,136905372786872),(897,3350797),(899,3514641),(900,3547409),(902,10470162465),(903,3350811),(904,3416349),(905,3383583),(906,27808651527870649867649046),(909,614054529363309102598229131288),(910,3547423),(911,277331515939561726010775109666),(912,1585329197147611168),(913,14794739135668052885538),(914,3187043),(915,3187015),(916,139104932528242),(917,6125540270296067348021251699720226),(919,11031603344631304355874),(922,3350827),(923,3383599),(925,311310),(927,508963937866530830),(928,3186995),(929,163424407602926079720237907974),(931,3350835),(932,3383607),(934,409871548636438542),(936,26297162157928486757777430),(937,3547447),(938,14315123807345938333762),(940,307039355139001662269479469084),(941,8892357582454437519499),(942,80273610948675),(946,12765664863547799822362),(948,3547457),(949,14647165200672710262850),(950,2028471242300489109506482273075206),(951,3318087),(952,14942313105852063088706),(953,80273610948709),(954,15052993570294320398402),(955,711649014735487006),(957,1035908187906162790),(959,262473514573395310948597170186),(962,37783101309053013345296398),(963,16926990841650492131688462),(964,3514703),(965,11806618852287255412760),(966,2089335804690251615226250368565254),(968,3187027),(970,34457706651298199509360650),(971,3383639),(972,34760011924706101771370518),(973,571993284775658506896597368946),(974,3514711),(975,104575441104955036557066263),(976,2434136767347830231678982132613144),(977,9335043359741414146080),(978,264946977058585738679398121486),(979,100954161428869262558674958),(980,3514715),(981,3948013102772724670478),(982,132506923524301),(983,14315123812294747291714),(987,47834259308566),(988,50583440949280),(989,986403780672577675),(991,1080944184179867760),(994,127008023109814),(995,3449191),(996,563016481593032760),(1002,127008023109770),(1003,3416427),(1004,3481963),(1006,136905573703833),(1007,14942425704639981224002),(1008,702641815480746017),(1011,30790016974870),(1012,68727060914256),(1013,102264245985361),(1016,616564261504849560192244039702),(1017,3416435),(1018,3449203),(1019,74962293205176722878677106),(1023,1116972981198831736),(1025,66528238829624),(1026,9335169526511544254579),(1029,1085481319784390791),(1030,33801217365467661710479232388333880489371964375074),(1032,563016481593065532),(1033,10551929453568162258970),(1034,86871821565985),(1035,9298244509315087335593),(1036,416),(1037,420),(1038,424),(1039,4243215057748501389391),(1040,396364600662482975),(1041,1117005962520485920),(1042,86871888756769),(1045,1058472916629209118),(1050,9335174029561348718773),(1053,70730204160229230425260167),(1057,1245217),(1060,1139547608681250930),(1063,684627416971264024),(1067,33801217365467661710479232388333880488271714467872),(1070,428),(1074,68916704772862492212977809),(1075,846853145309220565352855535686),(1078,1117010367814959136),(1082,72846488431799449416040480),(1086,50033684906013),(1087,127008023118031),(1088,1139547610694467698),(1092,78617229123606),(1104,69823878793458374996631666),(1108,819735405792378934),(1110,102264380407942),(1111,9298244509316563935374),(1113,927821796849270862),(1114,9187564043223025680528),(1115,16980418748),(1117,981864992377716826),(1118,9298280541963685781686),(1119,255045873673483131460744527882),(1121,2332724718724998253256490438705158),(1123,10403078258),(1125,1026919683100868776),(1126,120410953105522),(1127,9335115470669350404252),(1129,9335174017465378832498),(1131,1135006073687965820),(1135,623991297609499745580444991505),(1142,936862531476611143),(1154,93699794620288599509483542),(1159,17594266632214),(1163,127558852460721),(1164,114907086028887),(1166,71032804604059206840443037),(1169,1044962121505972430),(1173,74962034874184199735730190),(1176,936862535235395729),(1177,7626810007714714941075601494573086),(1178,118207567519858),(1179,106394622747093496196890656),(1182,1116992773749473310),(1183,833228059645173792),(1184,43432857034778),(1186,981883686357368922),(1190,75264524642111066337509490),(1194,1035926881885814886),(1198,1080962878159519856),(1199,657604719695413281),(1200,1135039063197860026),(1207,109412398888122354550521917),(1211,9150666053128802877545),(1214,454633859402235799525011484646539853447182),(1217,13208990254245236752422),(1218,842271545871089778),(1220,120410953269362),(1221,1504246261309063238),(1222,1504264403250921542),(1223,986406529451376754),(1224,1504253408134668358),(1225,113813011112078),(1226,1612416773058781282),(1227,14430126151),(1228,166029074620433),(1229,3383655),(1230,1445673074652561430),(1231,75264524642054433703165984),(1232,1058459725644046478),(1233,8670960626971792859293),(1234,55497419007054343473973257905663180870),(1235,3449209),(1236,4464621029226359226400),(1237,571995099381985655736910659698),(1238,1657386792527921231),(1239,12175256457150223441930),(1240,941365585442832528),(1241,2892063),(1242,4169378535256933785622),(1243,93701048998885614040694806),(1244,4612167953620597465117),(1245,5906235424),(1246,8389328925),(1247,63779392733266),(1248,66527433523256),(1249,36573843362457421347078166),(1250,562999986569347103),(1251,544999334170386520),(1252,360331405865336846),(1253,36573843430029008950460454),(1254,1080950781651853342),(1255,55616380669045303061651592),(1256,68727262249052),(1257,3481959),(1258,61147023406922231557743045054927675426),(1259,69520097636378601300557856),(1260,1058466873409683663),(1261,9150666051478529630323),(1262,118211460325511),(1263,36574175471421786637852686),(1264,66528037625936),(1265,1026937277300465809),(1266,39216931959250222094769221038484062344),(1267,8412670174545636294795),(1268,139104932823154),(1269,166033168457770),(1270,1058456970690428942),(1271,517972787932512298),(1272,2482463),(1273,114363101986887),(1274,118210990121095),(1275,1657391190909968463),(1276,139104931954745),(1277,132505983885488),(1278,76171514199764863515476083),(1279,3800421136337516027918),(1280,1103499570611110003),(1281,1396182408629731366),(1282,50032946708506),(1283,118211527385238),(1284,72846267160992591470190726),(1285,189168778616193038),(1286,32987429388305),(1287,1292580927314640918),(1288,139104596893867),(1289,1139543212648366288),(1290,139104396075210),(1291,30788406132753),(1292,37783396492987540009615392),(1293,563012083009683516),(1294,15052993573043837698114),(1295,3514721),(1296,2892097),(1297,3481935),(1298,76473450448206100000374941),(1299,76170370343943075518709792),(1300,297137346941367964621597106216),(1301,86322065752154),(1302,3383643),(1303,1589821252104241226),(1304,1134987379708313724),(1305,837756952402681990),(1306,1040449725382910154),(1307,1139531116141191322),(1308,68727262249020),(1309,3481903),(1310,1040449725315760270),(1311,76472970792323388858908786),(1312,1396217593001721878),(1313,8892357580805170086086),(1314,86446239720617418101612566),(1315,11843201539279130247199),(1316,98416425255046),(1317,23878351220444054044270614),(1318,343),(1319,3449175),(1320,8080642294215360282803),(1321,3088727),(1322,102266662387880),(1323,626472622171585122908642083016),(1324,1292563332980850710),(1325,16712007712),(1326,68724845707293),(1327,1139536064883155144),(1328,1117010367546597430),(1329,4612203994514123972650),(1330,3416445),(1331,134705007009907),(1332,4169378512716945301518),(1333,9597411383),(1334,968391027135135858),(1335,120410952876179),(1336,139104932479090),(1337,32987899232270),(1338,3383631),(1339,4169360520860974448654),(1340,3416411),(1341,139104932921458),(1342,2914918868503589281814),(1343,121510196109427),(1344,1139543210634641553),(1345,121508719665298),(1346,7674777888648294695046),(1347,30238650343438),(1348,8486484121853924925523),(1349,8412701700842472407194),(1350,1135044010866090099),(1351,8633787858466026315806),(1352,9335174030106943537182),(1353,127008023109798),(1354,2454431560583041301546289728946210),(1355,1499166),(1356,945858188544196722),(1357,563013732679901276),(1358,10552375358859539374102),(1359,1085495067505434797),(1360,118211795673235),(1361,8892371089404626256054),(1362,623996742093032377854448730280),(1363,75264524642111064458494120),(1364,13872496542763081728041),(1365,1342132619454013450),(1366,72846304054485687295729778),(1367,8634058125027579117706),(1368,131955691233424),(1369,114363101405199),(1370,1135044010866016371),(1371,120410818691186),(1372,6494024117452704669832),(1373,136351858475181),(1374,101716705247376),(1375,1035947773277192231),(1376,1139547610761887858),(1377,120410953130098),(1378,8523382168583599734931),(1379,7674750867052342616200),(1380,10552465453941830967318),(1381,113812742193233),(1382,9298276031215756263538),(1383,226505569992736),(1384,10604380193),(1385,264949393987766173110248816646),(1386,837748151007035408),(1387,9298275992726473170974),(1388,1117021357562339383),(1389,4612194984015327526972),(1390,136905372598441),(1391,13651153631026661179442),(1392,136349642858551),(1393,1085492868750647503),(1394,8486430102296889712670),(1395,1612345298024710199),(1396,981902930495455347),(1397,15771852939),(1398,1058466322848465038),(1399,129204025942155),(1400,15771754635),(1401,175929981067296),(1402,1657391190909968401),(1403,139104396075178),(1405,127006882054278),(1406,1035945575932190859),(1407,1139543212648014010),(1408,1139544862318485724),(1409,127008023109782),(1410,188030850195478),(1411,9335079442422691348680),(1412,986406529451647123),(1413,6789122481387425939603),(1414,990912328639144083),(1415,118207903088787),(1416,1085481323139809415),(1417,1085497268072161425),(1418,1630433370859987042),(1419,13872514559911175979064),(1420,131955220938833),(1421,1032479775976032704315389599826),(1422,1085487920612253835),(1423,1058466323049865370),(1424,1139547609218121885),(1426,16712106089),(1427,1035946126091075698),(1428,118211393167510),(1429,139102651064434),(1430,1657393389933256784),(1431,114363102093451),(1432,14832803954),(1434,120410617782426),(1435,9150670557827942711496),(1436,968389382498336903),(1437,1026942225236975816),(1438,1040445877024710791),(1440,1657461567976308849),(1441,199018785882147),(1442,1121530463741853896),(1444,28521611278),(1445,48384350666774),(1446,1035911480870232088),(1447,508963938403745824),(1448,932353984919879819),(1450,120410952876146),(1451,14295646322),(1452,1139540462795399282),(1453,1058466322915647686),(1454,458784),(1455,16712106153),(1456,252231819058216982),(1457,819734300642762767),(1458,409875946682949654),(1459,1058466322848366727),(1460,118211393020039),(1461,62128313196576),(1462,1288072926284996630),(1463,1288072926217846806),(1464,810742502202261534),(1465,68725584314442),(1466,2028466290842674116885172300431366),(1467,463919145969901590),(1468,8634067138824709456076),(1469,335),(1470,1441220603993653277),(1471,1139528917520367730),(1472,13356005721448725102666),(1474,1121528813870252208),(1475,3247018814125625311254),(1477,136903627808882),(1478,1558314196654440474),(1479,900821639964467334),(1480,262466865186225991416331493382),(1481,139103993290957),(1482,139103993192653),(1483,1657386792527913033),(1484,4026990624),(1485,132506654793897),(1486,1585333594590093344),(1487,8080511648040630501465),(1488,34456821063449881121734662),(1489,1135024762164027481),(1490,465522895143708307142464802077541291606022),(1491,68725584363552),(1492,963870386419859479),(1493,1139539913106628796),(1494,767614104159990935534109646886),(1495,14430126215),(1496,1121530463204597913),(1497,114363102478471),(1498,932356186828890247),(1499,968389382498762887),(1500,120410617364555),(1501,1035946125889749192),(1502,8486466158589753508040),(1503,202317723697231),(1504,76472970792321186748522610),(1505,13208413754460270772294),(1506,9335174032310597722319),(1507,1080977172481056822),(1508,16711999657),(1509,136904701305001),(1510,136901480063090),(1511,1044962121505947848),(1512,127007486042247),(1513,66499000698567076326113426),(1514,9298140884740269309982),(1515,76171514199764864455123059),(1516,8120623136),(1517,64987437370481044064665735),(1518,75264524660125465249964237),(1519,353),(1520,127008023134415),(1521,1040451375120064627),(1522,579422437386274564424498511987),(1523,76171182131342791616856236),(1524,1121528814205984976),(1525,175925551693849),(1526,8486488679886492393677),(1527,86441553801710807428620317),(1528,8117553798412569755763),(1529,344403642784541989143871934271339628847118),(1530,70730683825120790760251596),(1531,8634058125577939419334),(1532,9298244509318241714380),(1533,9335151511563212128460),(1534,15089999657227509891106),(1537,157232243326993),(1538,9298280541963484291187),(1539,4169450567012381310993),(1540,66496823744058005491163275),(1541,12323393397626606575630),(1542,1135044009322422387),(1543,72846488431799447536992288),(1544,12507189738243388162054),(1545,118207768813703),(1546,936862535235281035),(1547,76171514199766513923891408),(1548,1040449725516931207),(1549,4612194984015327363104),(1550,226506979254304),(1551,64985297241889629805297678),(1552,14362001441),(1553,579425459663930110651060027592),(1554,118211795402866),(1555,1139531116543705242),(1556,8486488680436583743688),(1557,1139544860908806301),(1558,1135039063265091786),(1559,1135039063264952522),(1560,14428987415),(1561,9335133469124001595504),(1562,626472924403031014418811519090),(1563,986399381619105906),(1565,72845455256526777952116878),(1566,846816880043695580120248672326),(1567,2535581007851665260734022372622370),(1568,2068998919981883390543564107759622),(1569,626472924366164552817562976456),(1570,120402764980251),(1571,9298240006267497734348),(1573,9187564041576040202424),(1574,16711065657),(1575,12765709898993713274909),(1576,1139543212648267957),(1577,981902930159935603),(1578,481935743771099215),(1579,1504246261309030431),(1580,8855486620552029077654),(1581,9335137998014678515918),(1582,931039717331005828323848421448),(1583,118211594150041),(1584,1139536064882999453),(1585,626470506366937860168507170961),(1586,1585329197416046624),(1587,139102986346675),(1588,986406529787306098),(1589,990912325082046578),(1590,136901748498546),(1591,132506655056073),(1592,136904701567177),(1593,132506990485703),(1595,118210788843673),(1596,122106119917489475364913186),(1597,127008022667399),(1598,931043344219167655751412547668),(1599,66195588525915522164736054),(1600,963857191877664907),(1601,1044962121573015718),(1602,139100369076338),(1603,1085497266461343889),(1604,3246987262537337356302),(1605,117112015798416),(1606,66526628208720),(1607,9335137998015349203089),(1608,7564079388915934544008),(1609,297137347494716228791800496162),(1610,8892371093253520957623),(1611,15503794342),(1612,1139540462862295195),(1613,136351925583929),(1614,1135043461982617789),(1616,127008022642823),(1617,9335137998014275797193),(1618,1121528812594897041),(1619,1139547611097522389),(1620,63475173277808086433841299),(1621,1135043457620263026),(1622,6789217058629136621704),(1623,7859263322892843270280),(1624,1139540462124204220),(1625,4612231004563861405727),(1626,14429085719),(1627,120410952753266),(1628,990912328505090187),(1629,1026942225773822109),(1630,136904768422005),(1631,1040449724912943238),(1632,127008022716551),(1633,134155117191282),(1634,4192710258614144100361385616173724897158430754),(1635,9187564045425672847533),(1636,123314123359377918959812633),(1637,927841589400092687),(1638,127558852460712),(1639,127008023060630),(1640,16712106041),(1641,12618090908207934595091),(1642,132506923425997),(1643,4243233078744013463607),(1644,1058458625931427995),(1645,136904701501641),(1646,127008022913159),(1647,491576),(1648,1585335794150318160),(1649,76171182131344440615600298),(1650,9335169526508390031475),(1651,1135044011469906035),(1652,9335110972568019525832),(1653,7261726632732959085979889155498082),(1654,1139547610761625714),(1655,16712081639),(1656,1139547610493149365),(1657,1139544860908806325),(1658,9335169523759611019379),(1659,626472622134709627167352127603),(1660,297137347494716231541116469282),(1661,8633913946610403524687),(1662,1612416766616059942),(1663,13208990287230585585702),(1664,1058460275534192779),(1665,1139543211641249949),(1667,1139544862318485692),(1668,118477903405421912725274630),(1669,9187239745015581425809),(1670,129206173778058),(1671,8892389092256384262289),(1672,120408805367922),(1675,616566986015747814076620333170),(1676,8154429267762761384050),(1677,1049459124130234482),(1678,986406529921523826),(1679,6912663594),(1680,139100771754098),(1681,5866753748655930482823),(1682,1585335794418778144),(1683,9335038907277064642675),(1684,981902378457514098),(1685,156547503123609431374476603121202731696160),(1686,968361341193633816),(1687,136903493353653),(1688,1139547611030405333),(1689,1058459725174284427),(1690,287),(1691,76473450479740094760231119),(1692,129758144184492),(1693,990912327095312498),(1694,8412701696994047139994),(1695,626472622171535567917967384691),(1696,1121528264047370354),(1697,716158662482206859),(1698,129206576603275),(1699,8412701699742960402574),(1701,13208413748962376736809),(1702,3506207),(1703,515045622238861879591110434838),(1704,9335137989766931775669),(1705,517249969341432039186687935647780430217282),(1706,9187293788211378331784),(1708,118209782112370),(1709,136903493566578),(1710,9335169526510470668403),(1711,569518312461471699435135221875),(1712,9335174026808475754610),(1713,9298244509318241714379),(1714,1058460275534569670),(1715,623997044324487280414646984908),(1716,69823878784448976517693554),(1717,126456320933902),(1718,113808983597131),(1719,968389380820590706),(1720,113812742193227),(1721,62476231120297846563851675032787419202),(1722,1058460275534078091),(1723,8117283551094550700171),(1724,9187537010630480781426),(1725,21476384800),(1726,68916815462319288170643570),(1727,136905372278937),(1728,136904701190297),(1729,87420973432966),(1730,8744783628215493673102),(1731,1067467474789310662),(1732,139104932741234),(1733,508963938672181280),(1734,936862535436583047),(1735,1058466322847948881),(1736,12618090910408166268950),(1737,5903674262249538740366),(1738,1135041810433212531),(1739,1117024664621220021),(1740,118211594543305),(1741,9187460449436949430387),(1742,13651540942794041221170),(1743,175930249314333),(1744,139104932528309),(1745,1139547610493132953),(1746,1139531116543623282),(1747,116009685147786),(1748,118211392749703),(1749,1751958532116537354),(1750,262473513392650549699564290058),(1751,6973711533054328791094),(1753,5132014178744612506526785484234889),(1754,136351656902713),(1755,10588822942266880737311),(1756,579421832554398342737652990090),(1757,129206173646957),(1758,517964540790104090),(1759,1441220608355901472),(1760,14020966716625668972576),(1761,122407096840658888262115334),(1762,819754099772031030),(1763,127006881800327),(1764,188572150399007),(1765,1058466873409659027),(1767,7637771781922016583734),(1768,1103501769634365555),(1769,8080637785666051260531),(1771,10551947455322220896270),(1772,139103993299117),(1773,626467483757186866425871523994),(1774,1139547609687761010),(1776,463901000336613398),(1777,113262181203983),(1778,27649343520),(1779,986375190215745566),(1781,936862535235281031),(1783,968388282986668167),(1784,136905372786854),(1785,9335079442422691332250),(1786,15827824379233628250182),(1787,1049465171377447046),(1789,76473745596093685287944306),(1790,15772262570),(1791,12617969311018801094687),(1792,113260302041103),(1793,11807033228536776048672),(1794,56628540162062),(1795,15503908999),(1796,12765664862997775466522),(1797,132506923262125),(1798,8523328107792261324935),(1799,1040449175492542598),(1800,995415378779332754),(1801,9335137963375833579550),(1802,139103993028781),(1803,138553096110173),(1804,119859250954333),(1805,9150638968851158327395),(1806,508966137695428640),(1807,111230326070596813047300186),(1808,70730683838633239379574991),(1809,9335174022960654942322),(1810,8634112154473641828406),(1811,1139531664151781490),(1812,8855491084563197567006),(1813,7933045807683017572498),(1814,8080367507011749019670),(1815,1504313883555913798),(1816,1058466873409249419),(1817,130304208887976),(1818,1058471271456170123),(1819,945858186396508249),(1820,13208386729564038815782),(1821,1657391190910009447),(1822,132506654941353),(1823,8892141388778314014750),(1824,7416298266895443984529),(1825,995415378242396298),(1826,6174670880),(1827,7416419864085382987911),(1828,139104932405362),(1829,1139543212648169641),(1830,1085492868750647441),(1831,990912328639144093),(1832,9150287688078612226075),(1833,118210050547826),(1834,8670996655768945770638),(1835,12282216478),(1836,1135026963468754974),(1838,936862535234707471),(1839,13208337187767973437495),(1840,1121525513388884082),(1841,11437526324480443850790),(1842,1058471271456170170),(1843,1117024664486740134),(1844,9298276032309361516649),(1845,1135039063264690346),(1846,8412701699742826209419),(1847,1139527816330846322),(1848,1116991675178483832),(1849,8671005660219421343883),(1850,13355924648408021327914),(1851,596757829619378413292138127536),(1852,1121530460117581938),(1853,65889777709046191922167814),(1854,1026919682631073959),(1855,121510330515570),(1856,9150404784419448447030),(1857,931005871429635980159749652510),(1858,136901345615986),(1859,32989040082969),(1860,1139531115805499549),(1861,34563579159943353538542336342077063198),(1862,1058466323049701515),(1863,517973337956999210),(1864,7637672709877644050571),(1865,1058466322848489614),(1867,1288047087694594065),(1868,1026919682631098536),(1869,927840490828922958),(1870,1035941176207327271),(1871,1121528813870039208),(1872,53199119357152700186869899),(1873,824242854582894678),(1874,56826413324833400894414988),(1875,1085494517749383337),(1876,963872585443115031),(1877,8486186851288941322263),(1878,1504245711217672223),(1879,1117019163639873575),(1880,1085495067438088337),(1881,72845344589573134576918664),(1882,1117012560395837527),(1883,12322888959833657655327),(1884,11437373169657520111647),(1885,50180385245267462592221979176201240582),(1886,968389380619190406),(1888,1441184869798633497),(1889,968367938397724810),(1890,355805263430934550),(1891,5111707026057354508643886771110033),(1892,66496823744058005826723980),(1893,171154380106678289),(1896,9187406391946964574286),(1897,26297162157928485549760526),(1898,8634112156672664846374),(1899,1360250921812328486),(1900,15053106169082238533698),(1901,13872496542762075299913),(1902,114363102445583),(1903,68727060914255),(1904,2028461339989100619057313886584838),(1905,7464223873909382567510261274869794),(1906,1040445877024596103),(1907,113812741693455),(1908,113813010571345),(1909,129206173786251),(1910,1058466322915647623),(1911,9298240006262598221958),(1912,12470512453119216607250),(1913,1121530463808970936),(1914,616566986015657720641381187614),(1915,1085496717511073962),(1916,108207494967665988297711720),(1917,14831779872),(1918,117570471175457090184601610),(1919,11807051246232075632672),(1920,626466576730762747728709083290),(1921,9150666051473898553478),(1923,491552),(1924,1612416773058781222),(1925,1396182408629731369),(1926,767614100285683726121861111835),(1927,1135033560404377661),(1928,990463861641951598581708652594),(1929,1062978718434410635),(1930,19109680905700217568058613775313666079),(1931,14942159955973921456143),(1932,950361788171845811),(1934,8117409652433872838689),(1936,1139543211641364653),(1937,1035914782559559695),(1938,129206173704365),(1939,9298140884735168348190),(1940,12027736552154121953286),(1941,139104060121269),(1942,111829881547431942942285874),(1943,1139531116678127770),(1944,1515552),(1945,1548320),(1946,1589849285690908694),(1947,1085494517279621265),(1948,66497856761726133561598092),(1949,936862535235256395),(1950,23690944544),(1952,16712007737),(1953,102266662354989),(1954,487304290122605574901487157182466651111458),(1956,1116992773615460380),(1957,1135043460169924701),(1959,1085494517682217105),(1960,222849155601896803509655912454),(1961,113813212414094),(1962,117660227412057),(1963,936862535503691847),(1964,175925551767584),(1965,1585333595462623264),(1966,1135020366264647741),(1967,13208332681419566997559),(1969,136902688047273),(1970,1121528813870096557),(1971,15052930516600733884422),(1972,122407096840658888262115343),(1973,1121528812259319953),(1974,1585333595127021600),(1975,127558851551271),(1976,3691249689),(1977,139100905865373),(1979,139104932503705),(1980,8855256872091256086551),(1982,12618469225971206258775),(1983,123616354679158742280585245),(1984,1085481323139833991),(1987,1116992772810154000),(1988,9150404802557564420126),(1989,819742001720664094),(1990,12765709907790410670106),(1991,1135026962529230864),(1994,8412683688093565460615),(1995,8412701700842337722507),(1997,9150666051476314718342),(1998,123617277286604795088936994),(1999,206716307021912),(2000,8043600154838469697559),(2001,391843957598109727),(2002,136351925338169),(2003,86446239720617418101612558),(2004,76472675437228434505547921),(2005,309515236398254127625273671714),(2007,9297978718315480530976),(2008,66196547657538609962229900),(2009,55617266144289887205113992),(2012,6789217058629136621718),(2013,1085481323140030609),(2014,62870046285209169762017416),(2017,1693419987324821559),(2018,50582836731921),(2019,34456821085967879258587142),(2020,6287829247410280234767445055848454),(2021,1117005969499996217),(2022,9150404814659709632569),(2023,7859141725703172726920),(2024,9150548929847785488473),(2025,66498779238544706291048588),(2026,9187311809207024689182),(2027,136351925338201),(2028,131951999451169),(2029,515043810768819082324989821067),(2031,8117414156033902870561),(2032,936862535504150543),(2033,1116992773749678110),(2034,8671010166567827783815),(2035,1117024661197946937),(2036,1121528813870047385),(2038,1117024663345430617),(2039,1026919682966642856),(2040,76473450479740094693097652),(2041,13208386729564038815799),(2042,10604445729),(2043,139104932520117),(2044,1135043456009175133),(2045,1135020366264770638),(2046,1135024764043100249),(2047,981897978128842767),(2048,9298240005716868702286),(2049,465519862336850895076083253388),(2052,1139543212647989420),(2053,1058472370632253579),(2054,9298240006267497693338),(2055,66800715464475091397607563),(2056,9150666037728257966112),(2058,64986551913254707258335368),(2059,981886983817388059),(2061,1135026966689980494),(2062,127005875380393),(2063,1058456972905496710),(2064,1080981568514555993),(2065,117660227666009),(2066,129206643695818),(2067,1116994972370567200),(2068,136353804664921),(2069,413),(2070,120410953146515),(2072,12483493921),(2074,66497856761726133561598091),(2075,1080977170870697999),(2076,70730204155700334916419614),(2077,6912663566),(2078,138550948626493),(2079,113259361976353),(2080,56825306493165181198278796),(2081,10604478497),(2082,113260301500449),(2083,1139531116342124698),(2084,126454441230369),(2085,711649014735487009),(2086,119857371365409),(2087,62871558931738411075223692),(2088,128653464518689),(2089,981870486713802783),(2090,12618036865563303231567),(2091,203417369329699),(2093,981868287690743863),(2094,6174736416),(2098,56631426072614),(2099,8670996649171741368375),(2100,129206173728936),(2101,1080983771161509969),(2103,103372308125965243355119638),(2104,8486322015906839584791),(2105,119857237147681),(2107,16926990787607296603275286),(2108,7932820613957418115208),(2109,508966138500546592),(2111,1121525515335319732),(2112,1080977170870444062),(2114,1010265462141132818458998226976),(2115,517963990832963606),(2117,1035927979517337616),(2119,1117005969499996192),(2120,1085469776858718353),(2121,136349106503713),(2122,1612345298024603689),(2125,10470228001),(2126,1053968769125081187),(2127,66526292607008),(2128,3948067150369521065998),(2129,85214298890254),(2130,17044175241230),(2131,108203325485551235583762487),(2132,50583440949277),(2133,563016479982411856),(2134,5903674260600472608903),(2135,130869909619354619324129297),(2136,1080950781652107279),(2137,1400870),(2139,1058459725644382346),(2140,3689646071011162185745),(2141,102265185763360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf44ac90b30bf5 0xbc407a84f30742 0x1f2410c86f31fa2 0x3f3466689551036) (w 0x23942cd859912ca 0x81446b859d06da 0x167455a820b0412 0x81647e8599073a)) (q (w 0xd8c43c81d71e65 0x81610288fd116e 0x2072104c53318c9 0xe7603d820b9692) (w 0x166656880952095 0x228c27e8a4d09c5 0x294c354459b9126 0x28bc2b7459d89c6))) (q (q (w 0x22664f18c1490f3 0x8143ad89e71485 0x226610288988eb7 0x22de04a89e308ad) (w 0x22220e3c1c70b09 0x239608e80f51fea 0x395a47ec1cb0dbd 0x1f42c248e591ca)) (q (w 0x2396472845c92b3 0x7644ac836d105d 0x259607a8e57023a 0xc046cd8a9302e5) (w 0x37422d89e30942 0x259404a82fd16d2 0x5ce10288e50816 0x161217ed017121d)))) (q (q (q (w 0xdb445643019dba 0x5ce06e8b6902e6 0x23dc40d8a4f20dd 0x3d4095802506da) (w 0x4ae0b980dd0916 0x3f4426685e11761 0x138c4f1848108fe 0x1ec527801108b6)) (q (w 0x122c2c2881b2172 0x1d740f3877303f6 0x3a8c10281ff03fa 0x37407a812b0232) (w 0x369c2da81731cae 0x117208cce57039e 0x4ae002840b0b32 0x2b440368b510331))) (q (q (w 0x410c0df80050b32 0x16c032819883cf 0x12d426781e680cb 0x2a72095c12b1c22) (w 0x76c0cc41e79a6a 0x76e0f381e300da 0xbf20f3c88908b9 0x12d4267836d03b6)) (q (w 0x320409580f51c22 0x37472b81730232 0xbf610288b683b7 0x4ac3aec0f503cd) (w 0x102c0b980dd1cae 0x1eda08cc11903b6 0xdb447b83a10916 0x46608c84e901ea))))) (q (q (q (q (w 0x20fa095c1e31811 0x5ce416883d1fe6 0x222c44e8ff31135 0x3d459281731806) (w 0x206c3e3885d0dee 0xc40148aed1402 0x76e08c80dd0266 0xe540ed84811689)) (q (w 0x4cc0a484b71402 0x211a0edc11901ba 0x6bc03e90b10fd2 0x229471484d28ee7) (w 0x225c4478887113e 0x22de46f884689a7 0x25aa3b9cd350ee5 0x1dcc474883f090a))) (q (q (w 0x39123b9cad109a6 0x256c7838f591f56 0x1b7c3b487e911d6 0x6160c2854a91bf) (w 0x27a44f18ae30ee5 0x2bb407a81db094a 0x1174290814908be 0x37409980290062)) (q (w 0x261a0edc2050232 0x3d43b948e59746 0x30740c28f068ee7 0x13f44b1856709ee) (w 0x243c2718b051fda 0x40ac49e879d143e 0x1ae4568803b10ba 0xe7c57183cd0ee6)))) (q (q (q (w 0x144424580f5094a 0x2bb40a4845f1ea6 0x37409980290062 0x61610281db0232) (w 0x26fa2b3cf33184d 0x138c2c488e512de 0x1ec43ce87d7126e 0x3c1c815885d1032)) (q (w 0x3d40c284b70ace 0x52422f803b0916 0xc422e852707d6 0x46406e81330052) (w 0x138a0c2cad103b6 0x159e4bc84fd0d3e 0x122c07a8ad1030a 0xa40188aed0076))) (q (q (w 0x374099814908be 0xac20c2c1db0232 0x23923b9c03b09fa 0x24dc2c48b8117f6) (w 0x138c7f687730ace 0x20643d8879d0fae 0x1334252902b10ba 0x76c0c2848113c6)) (q (w 0x2bb401d848b01ea 0xfac0a4845f1ea6 0xa4018845d0a42 0x81408c80dd0266) (w 0x4cc018802f0b6a 0x23c20c2c11901ba 0x12240a441db916e 0xe641ca81190266)))))) (q (q (q (q (q (w 0x122606e8185096a 0x1ec42b3cf8f0add 0x2b442c2902b00fa 0x2c0407a814908be) (w 0x384425a84cd0912 0x46406e8133030a 0xa4018883a8ee7 0x191e323845c9077)) (q (w 0x117422f83eb10f1 0x21e601480310292 0x1dcc44a86471149 0x122c244883b1602) (w 0x46409980290062 0x12d426683991c22 0x166a244c0dd030a 0x22545b988a513d2))) (q (q (w 0x3724271464781ea 0x258c770477389fa 0x14dc0ac815711a2 0x2c1428c851f09fa) (w 0x21743ce87a909c6 0xfac323801301ea 0xec014803108ba 0x27a424581190266)) (q (w 0x3740c28e110976 0x1dce3b9894e9077 0x191c07a89e91076 0xa4018845d07d6) (w 0x384425d814908be 0x374099803b030a 0x53241dc48b0232 0x2d94182888503c6)))) (q (q (q (w 0x39a44c388e50b3a 0xec07a877316e6 0x25fc85589808b3b 0x2d1401d859d1296) (w 0xfac2da86471076 0x122c0a4845d08be 0xa40118031005e 0x133426783950976)) (q (w 0x1224708880b096a 0x374099812d030a 0x37ec2ef412d8232 0x1041f48a3115ee) (w 0x7fc1f5839f16e6 0x22ec0f981fb03fa 0x305422a8d650252 0x122c4f18f9510fe))) (q (q (w 0x1284274811901ba 0x3b2a0c2c205025a 0x225441b8abf039a 0x61457880a087d3) (w 0x301a244c12d0236 0x18044568349029e 0x3bbc2fd86630d9a 0x292400882af0f7e)) (q (w 0x1034571877703e6 0x46c244845d08b6 0x4b425084e901ba 0x275a244c205030a) (w 0x3854004459d83b2 0x348414d833304a2 0x94610288810b3a 0x76c14dc53910f1))))) (q (q (q (q (w 0x76407a8f2707d2 0x8c0c2848b04a2 0x2b8c22f802f0b6a 0xa47a9839f07c6) (w 0x4a44ee84a109d2 0x4b406e81190912 0x396443c4023840a 0x1f42d84185912a)) (q (w 0x76e470883720b6 0x23c4423807d01c1 0x6140ed829b10d2 0x7644ee8ab11602) (w 0x46424580f50252 0x2ba426580dd1ba2 0x38609684e90046 0x312c2b78af31e95))) (q (q (w 0x23c20edc205060a 0x238c45388db002a 0x1d7c3d885b103b6 0x2a140d7845f0e26) (w 0x3cd422e401580fa 0x447c7840d0ade 0xe64542801508be 0x10340f3401595d2)) (q (w 0xc0200ac0151176 0x5657480151562 0x103422a845f0531 0x5444a88a50eee) (w 0x2c045588a84802b 0x38408d8ad1002a 0x3746e8811901ea 0x13a40118ae90996)))) (q (q (q (w 0x2b2c31c4015825a 0x18042dc87e300f6 0x17ec3ff902b0b0a 0x3865808d310f7e) (w 0x18041f5834b0df5 0x22b42fd85ff0692 0x28c429c8715029e 0x1f5445d895501c2)) (q (w 0x7ec52481fd03fe 0x3d408d8ec30eee 0x132c06e8dd10916 0x4b4274802315d2) (w 0x1d4c55f890481c3 0x259c17b41db8dbe 0x14dc434891b11aa 0x8ac28c89bb138a))) (q (q (w 0x243c3d4804d03b6 0x4c07a885d0b0a 0xfac00a8def08be 0x614274802908ba) (w 0x37408c80e10252 0x369c549848b025a 0x2a4c6984185825a 0x37bc2408185047a)) (q (w 0x37408c80e10252 0x4b4274802315d2 0x412a011cda7002a 0x6167fa80e18236) (w 0x37409680e10045 0x5469980231fea 0x38d200ac12d09d2 0xa480f8023840a))))))) (q (q (q (q (q (q (w 0x37400a8aed0812 0x6ba00ac12d09d2 0x1ec01487772096 0x42070c0dd01ea) (w 0x1ddc454877b090a 0x1bdc070845c8023 0x76e09684e910ba 0x86445185b70fe1)) (q (w 0x226c57a86dd0b12 0x2274413889f139a 0x32f442241e79116 0x16240bf85b7137e) (w 0x1f1c242883f02e6 0x6ba0fdc2191036 0x7f642090b1039a 0x1d4c10c8a4103f5))) (q (q (w 0x7344ac41fb8dbe 0x2d8c2c24251907a 0x9440fd81a10537 0x1f8c37b81e703fa) (w 0xbf419a902b10ba 0x3d452181db000a 0x127c27481190916 0x81400a812d0956)) (q (w 0x7ec0ec829a83b7 0x4412881fd0236 0x1bdc06e848b01ea 0x102c6d38a9310ba) (w 0x12ac08c801503b6 0xabc4444011825a 0x44571814908b6 0x127c27480dd01ea)))) (q (q (q (w 0x81409681db0816 0x1bdc070845a8023 0x13a400889e310ba 0x4b40ed840b093e) (w 0x2fec4524011840a 0x26fc2f7866b1c52 0xa454787d71622 0x22743bb889b1032)) (q (w 0xe7c6d38a930022 0xfac29083fd0816 0x122c255849f03b6 0x81400a812d01ba) (w 0x396454d88a48023 0x228c7c58e8281c3 0x384815880114e2 0x3f8a0edc89d113e))) (q (q (w 0xa7c17783050e52 0x3d407081db03cf 0x222c36f8753113a 0x46444f80150022) (w 0x3d40f3866283b7 0x35c428c41e79116 0x76c33581e71cb2 0x1ea444a84e90916)) (q (w 0x46436f875310ba 0x228a0edc12d0022 0x16dc0f3c3050d66 0x8647f982f102fe) (w 0x227c53581db1ba2 0x1d4c44e80dd01ea 0x226c40d87c70dbe 0x5400881191116))))) (q (q (q (q (w 0x16dc34e81e683b7 0x26fc10c8ff305e2 0x22742458dd1151e 0x206c3e386df0ea6) (w 0x2b8c4ee877683cf 0x76c0f384a10eb6 0x13a406e80f51136 0x222c0088015025a)) (q (w 0xcd20edc2050232 0x4640ed8a93005e 0xcd411641db825a 0x79e0968119005e) (w 0x7ee54e812b1489 0x664032805708b9 0x414c70c851a83fb 0x7ec0df81fd202e))) (q (q (w 0x7ec02e8b5083f7 0x4a442e86f70f52 0x76c24580f5000a 0x2ba426584cf01ba) (w 0x464096801109d2 0x105c5da88ac83f7 0x2ba41cc80dd03f6 0x54096801109d2)) (q (w 0x105c3ae81da83f7 0x4b42748ae90732 0x3740c280150022 0x19ec43b4185825a) (w 0x1ea470b851912a2 0x35ec36b422d90ba 0x40ac3af83eb045a 0x8b62c2807b08ba)))) (q (q (q (w 0xbc42db86b31f0d 0x2d8c8458173027e 0x1f4116812b03fa 0x3c744878585029e) (w 0x1b7c40d87530f8e 0x7ec0c280050252 0x133c26581e71526 0x122c07a8ae91ba2)) (q (w 0x44274811901ba 0x4ae0ed8015025a 0x224418908b1f91 0x1d4c0248b6300fa) (w 0x4fe36f890f0b0a 0x226409f80050669 0x4ac25081db01ea 0x4fe08c812d09d2))) (q (q (w 0xc020b9c67f1689 0x413c1cf418581ea 0x25417e840100b6 0x2b4402dc20513c6) (w 0x14094813f037e 0x1284274811901ba 0x76208cc12d0256 0x2aba094c2af0236)) (q (w 0x3d4094858500f6 0x5400884e901ba 0x46096811903b6 0x278c0ed84e90309) (w 0x4b409584a10022 0x13a422d4015840a 0x4ac250801113c6 0x1662008c205025a)))))) (q (q (q (q (q (w 0x5406e80110052 0x561d087b68023 0x3d43db402988b6 0xdc400841198916) (w 0x4ae2908e108253 0x524271845f0d3d 0x3d401d812f08da 0x4b609480dd0916)) (q (w 0x27c0188f531895 0x4a400880dd025e 0xc34427413f840a 0x13a435883211152) (w 0xc146da813f0246 0x4a400880dd16ba 0x22a46f0877a827f 0x37407a87d51a5a))) (q (q (w 0x52600881230252 0x61606e8d9b0e51 0xc146da8b73136e 0x122c07a82f1120a) (w 0x8645f5885e83b3 0x61447841d983b2 0x2d745b983051b6a 0x1bcc24581d911c2)) (q (w 0x4a4815875f1036 0x440918129066a 0x5261f581490816 0x4a409780311b8d) (w 0x21a20c2c14901ba 0x76647889731bc2 0x1fa44748f7110c1 0x232446f897483b7)))) (q (q (q (w 0xf340ec81db122a 0x117c25289e9073e 0xe545a241d9840a 0x4b40ec84b71402) (w 0x27c09580f508b6 0x37409780310022 0x74c20b813f030a 0x12d204fc1290292)) (q (w 0x4b2095c39907fa 0x16d41ca84cd168a 0x4ac04f8409096a 0x524097802f0062) (w 0xbe09480dd027e 0x1e7427184fd120d 0x13341b78e7910ba 0x122c07a84bb096a))) (q (q (w 0xbc08b81290076 0x360a018c0dd0022 0xbc08980310816 0x351a017c01101ba) (w 0x81400881b90376 0xec1d081188063 0x117204fc12909d2 0x44017809f0376)) (q (w 0x4406e8d82805f 0x27c0898842813f 0x19204fc02f0022 0x11fc4328b3b099e) (w 0x116c7a982ff2136 0x4a40e984e908ba 0x27c04e802f037e 0x41ca08cc2050022))))) (q (q (q (q (w 0x217470b87a90a32 0x194386848117f6 0x6fc22e83eb081a 0x133c2668015013a) (w 0x3d425a8e110732 0xec04f80dd0916 0xbc0088119022e 0x102c018402f8252)) (q (w 0xc401780288063 0x27408c81170076 0x4424580f5013e 0x12e40c840118252) (w 0x1c4807819c8053 0xe642a98028805f 0x335410281d48053 0xe642018bf08063))) (q (q (w 0x1c6102839e80cb 0x297a04fc2051411 0x81456640dd840a 0x3e102800e8233) (w 0x22006c2050019 0x8146b34009840a 0x4ae1028bd68253 0x30d2096c2051885)) (q (w 0x81465d412f840a 0x5261028c60827f 0x351a0c2c2051515 0x81446541b9840a) (w 0x74e1028a3e8377 0x37ca0eac205160d 0x8146ed41d9840a 0x79e1028ae283b7)))) (q (q (q (w 0x318a0fdc2051781 0x81474c41fd840a 0x9461028d3c845b 0x290a14dc20514ad) (w 0x81478042af840a 0xc061028d6885ef 0x2fca190c2051c99 0x8146be4333840a)) (q (w 0xfa6102863e873f 0x3fba236c2051239 0x8144f14485840a 0xd36102834c8913) (w 0x33a225dc2051a6d 0x8147ca4537840a 0x177e1028e7c8b3b 0x361231cc2051f2d))) (q (q (w 0x8146fd463f840a 0x1a761028e228c8f 0x279234fc2051449 0x81473646cd840a) (w 0x1c561028bdc8df7 0x39523adc2051a2d 0x814833475d840a 0x1dee1028ff08ee7)) (q (w 0x2a9a3eac2051559 0x81410f47f1840a 0x202e1028e64843f 0xaf20bec20502f9) (w 0x81445042bd840a 0x4d610281349063 0x253223dc20508f5 0x8142954837840a)))))))) (q (q (q (q (q (q (q (w 0x20ee1028db28a57 0x2a920c6c2050319 0x304424e4205902e 0x2ddc3db84bf019e) (w 0x243c026808b074e 0x25f4225449d8b0a 0x157c85787bc902f 0x2314489852f0a66)) (q (w 0x1aa0e6c1cd12ae 0x1bdc05581ad0306 0x1c0c42e806b8e0e 0x165430386050eea) (w 0x60e1ed84c50c76 0x7c06386fd002d 0x6bc0d680ad03d2 0x1c7438481c5051e))) (q (q (w 0x15bc0c187ef0df2 0x2aa00fcbdf0ac2 0x2664025873d0e0e 0xda025c2571416) (w 0x8ec09b806b0dfe 0x15bc31d863d04e6 0x2ac05681af0ac2 0x1c1c37b8a1f0fc6)) (q (w 0x1aa01bc73d0e6e 0x15bc09b80170dfe 0x1bdc50f81af0ac2 0x95442e8707015a) (w 0xe1c01b828f1332 0x12c00f83890002 0xba45ae400180f6 0x7e7988700802f)))) (q (q (q (w 0xde5f080111605 0x41c3db404b921a 0xdfc5bd8eac80d7 0xdfc03540ab8702) (w 0x242a025c04b0706 0x23ca025c04b0156 0x12e025888f06de 0x4192055cb7b0899)) (q (w 0x24441c2837f0432 0x1a04038404b8096 0x4de1368dac815b 0x7520c1c2230b69) (w 0x716255840918d2 0x12c46d836d11e5 0x8ee2a6812c8097 0x1c21bfc4a91ab5))) (q (q (w 0xaa4666438187fe 0x88415b43838406 0x8862d7838320d2 0xe0e04281590359) (w 0xe1632d8c4d0fcd 0x192a1c3c19113d1 0x1a3c03843898642 0x10248128eec87b7)) (q (w 0x100c03844a9988e 0x158629084ee8a9b 0x7ca347cf231d39 0x10244c746fd895e) (w 0x3a625180e88dff 0x13ba381c4811bdd 0x4172383c55b0996 0x1db4271450d8a1a))))) (q (q (q (q (w 0x3ae40268fc68e13 0x1d4c409857505e6 0xea39bc04b0e3a 0x1fbe1d083bf1042) (w 0x1c2090c1211589 0x328437e4821999e 0x186c2fc840709de 0x1bf659588211bfa)) (q (w 0x2c2578a6d0231 0xadc6cb8220909f 0x32ac1018f9a90cb 0x20841c9842b10ca) (w 0x32844278a990942 0x2086612882090cb 0x3bbc2158eeb10c9 0x328442788210c2e))) (q (q (w 0x38044f689028857 0x407412780bd1632 0x2bc4655800d0442 0xa444f88fa68443) (w 0x67c81e8a27011e 0x19ac64e82df1fbe 0xaa47338663041e 0xdc441582210406)) (q (w 0x16468c86170856 0x9842fc84311a8a 0x7cc031806704be 0x94c1cc8ca1109e) (w 0x41fa02cc8211bfa 0x164410840707f6 0x35646b740598dfa 0x1640f98063895e)))) (q (q (q (w 0x2d544108dfd1942 0x5c471823680b3 0x15dc047828f03d2 0x12c40e8a3b0dbe) (w 0x239c23489e0833f 0x1314344422191de 0xc2c808846918ca 0x2d74163822117b2)) (q (w 0x3c1c42e8a1f103a 0x21c3704221a11e 0x227a12fc04b011a 0x2f644bf42a986de) (w 0x884262c8eb0857 0x3d4581803a8443 0x1a260ef8d928bf3 0x12c66483190de1))) (q (q (w 0x6bc7b481aa8dfb 0x7462048218096 0x1edc27d804d02ae 0x124c8438585121e) (w 0xf44351484f8096 0x31422d2c5bf0b4a 0x98457b486598b6 0x14642bc898a90ef)) (q (w 0x4d4343866090f3 0xa7c3358662826b 0xe0c77e87ae90ff 0x26ec82e86f708ca) (w 0x1dea442c04b10ba 0xa74641477b90ca 0x22262448d7490cb 0x1efa447cb7b18ad)))))) (q (q (q (q (q (w 0x3bfa44cc17902f6 0x1bb430748a18ebe 0x6420f805104e6 0x14740c386c90196) (w 0x1c4453281ab189e 0x1d7c3b08713145a 0x240a0c3c04b0a7e 0x12c4334427382f2)) (q (w 0x1c0058903130a 0xaa60e782a88a7f 0x4102307c7d30b8d 0x110c4dd471180ee) (w 0x41c2c247619696 0x231644f9037116f 0x6e403d8fd90ae9 0x232e37b8273113e))) (q (q (w 0x3f642b78ee70ae9 0x14cc44f8a1f0dee 0x70481588a091b7 0x2c3413981d9027e) (w 0x228666d8fec8383 0x41c3ce84e50382 0x70649d88eb113e 0x2c340e083a111b5)) (q (w 0x1c20e0c8eb1276 0x122c2538dff1142 0x227c3ce83fd0382 0x24ec465893b11d6) (w 0x23f20e0c36f11d6 0x22861b7889f2162 0x109e3ae842716b5 0x41c2c28ab30f6d)))) (q (q (q (w 0xdbc44f8fd90916 0x12b449d84a70912 0x240c450836d11d6 0x232e08884ee9143) (w 0xcf41d0836f11b5 0x24ec0e0896d0736 0xdb44758b0d12ea 0x228458f885d1206)) (q (w 0x227a0e0c53f04e6 0x23ac1a5836f1d82 0x13b4431902b0ebe 0x25b41cd833d0742) (w 0x14fc003836d066a 0x9cc4818b1f12ea 0xd22276c1c11142 0xb8412984ed1d7a))) (q (q (w 0x70419a896d0b12 0x240c1b6853107d6 0x1c4508b1f12ea 0x70629f82730016) (w 0x23ac0e08fd91189 0x9ce49d836f06da 0x13bc7ec80f50aed 0xdbc44f8273095a)) (q (w 0x25d20e0c1c11252 0x129c03842738b12 0x19609f852d00ca 0x6f219ac1c11205) (w 0x1620f0c1e10136 0x44449a44ed823e 0x22860878b0a8a7f 0x2324462c04b2171))))) (q (q (q (q (w 0x39d246dc89f12b6 0x392309c3f10c26 0x12c56948df895e 0x1b9e02586e691e7) (w 0x1bb2001c04b0005 0x12c37746ed8096 0x152e025854a8ddf 0x1dc23b5c04b0ed5)) (q (w 0x12c3aa47718096 0x1dd602587748eab 0x1b821c8c04b0721 0x12c37246e18096) (w 0x23f60258d528dcb 0x370a482c04b187d 0x12c695490b8096 0x24460258d72921b))) (q (q (w 0x2a5245fc04b117d 0x12c3ef49138096 0x24560258eba8fbf 0x3b622b9c04b0ae5) (w 0x12c78b491b8096 0x24d60258efc923b 0x3d422a3c04b0a8d 0x12c36349378096)) (q (w 0x159602585648d8f 0x56a49dc04b1741 0x12c264415b8096 0x8de02582368993) (w 0x28723d0c04b0f41 0x12c842494d8096 0x259602589d492b3 0xe3a4b4c04b1991)))) (q (q (q (w 0x12c857438f8096 0x19d6025867492df 0x1a823a1c04b0e85 0x12c7d546a18096) (w 0x1ebe02587ae92fb 0x12724ccc04b1e29 0x2d7c619404b8096 0x3bec33e449d8cfe)) (q (w 0x12765d38981093a 0x3f6427583a114f9 0x102c494836f113e 0x1efc29880f507d6) (w 0x12ac65b889916aa 0x17a447e4899866a 0xf644c0853916e6 0x131434d849d02e6))) (q (q (w 0x16ac2d4877312ea 0x206c53287c70736 0x1c447584191032 0xdc1d9836d12da) (w 0xaa444c894b12b6 0xdbc81b47738742 0x16442e87890f4e 0xe8444c894b0792)) (q (w 0x122c25087731252 0x8821e4c4ef09e6 0x9846dd49b78db6 0xfac1f6897511fa) (w 0x20645b98c5514ca 0x14e434d848b12b6 0x26dc24e89e91302 0x1efc1e483cd0772))))))) (q (q (q (q (q (q (w 0x64449482a91296 0x122c25784a10ee6 0xf2644c84f309de 0x260414c84412075) (w 0x252c24e817310f2 0x1e244b689290552 0x88444c885d0f52 0x381c1b683bb11d6)) (q (w 0x122c25087730792 0xaa427984ef0742 0xbcc14f86688793 0x3d41cd881b0de6) (w 0xdb447583c90022 0x45c44f4441806e 0xaa4189857710c6 0x24a447583c901ea))) (q (q (w 0x40dc0e3449d8882 0x4740928863113e 0xf2407a8441093a 0x71e2c9838e824b) (w 0x1c6a0b1c16302e9 0xd2c81e827119da 0x13f416381390472 0x1b7431d8b5d1e0e)) (q (w 0xe8422f84e7044e 0x102c22e84590c7e 0x17447b848b05c6 0x206c527902b0fc6) (w 0x12940b690431206 0x5d6255836d06e2 0x1740ba81e708b1 0x23120bac4a50816)))) (q (q (q (w 0xe3e41788fb1156 0x42ea1e4d0432175 0x2c740dc859906da 0x102c1b8800b000a) (w 0x16642448fda8883 0x410c37d8ad11fea 0x12760058005037e 0x1a405e827504c9)) (q (w 0x222417e806d07c2 0xbf620580950912 0x72a257c40b0371 0x1b7c2698e450fd6) (w 0x12bc03d900d06da 0x14cc1b6855505fa 0x14c4252849d0882 0x72e1b8840b0a5e))) (q (q (w 0x12bc04a836d0791 0x20fa0e5c3710396 0x242460d888d039a 0x14bc29980951206) (w 0x10d418181b90816 0x61437d8071207a 0x11041b681cb03f6 0x14bc29884a5093a)) (q (w 0x264a0e5c3710816 0x7360e5805d0816 0x2c5e9842f165d 0x5b41b6817506e2) (w 0x2cc403841fb8396 0x2f4c0e681fb05fb 0x72c0ba800b02da 0x3c1a0bac37106da))))) (q (q (q (q (w 0xdc482141cba07a 0x366429541cd8396 0xc0e503845483f7 0x7ec00886fb0766) (w 0x102c0058dd30816 0xdb40e6816d02ea 0x37417b8302839b 0x14c42978f2f0022)) (q (w 0x5d4205800b1ba6 0x366406e41fb839a 0x3ccc65842f794fe 0x410c59789930c7e) (w 0x102c17b8529093e 0x5b40e6837102ea 0x26ea17bc1fb00ba 0x1140f2814b08c6))) (q (q (w 0x2fec3218b1d2086 0x80c7fb82d51016 0x1436986d706d2 0x23dc693816d06e2) (w 0x14a40088bf1099a 0x5d41b682f7039a 0x2cbc22f81fb0816 0x264c06e404583f6)) (q (w 0x102c0fd805d008a 0x283c4094045839a 0x2e3c0a34175820e 0x21aa0a3c4cf195e) (w 0x20b20e6c8a51b3e 0x157a0fdc8eb0abe 0xb5646d885d143e 0x27400580050b31)))) (q (q (q (w 0x281c31c42f7895e 0x12bc205801108aa 0xb54845828e8607 0x25403d86df0df2) (w 0x11417b84af013a 0x9f4528834885ab 0x27ec56e8297040e 0x10d416a8d6b166e)) (q (w 0xc0c22883b300e2 0x1142978533006e 0x12bc02f809500f6 0x102c298849f0816) (w 0x23a423a800085ab 0x5c2000c82d11d6 0x29ec0798ba908c6 0xbdc0ed8df707c2))) (q (q (w 0x11400281330076 0x2c6e984af013a 0x37429884cb05aa 0x4ce205852f0aaa) (w 0x209c44d821914d1 0x22da0edc88b113e 0x76c000c00100f6 0x79409982af1356)) (q (w 0x27404a807b0aaa 0x11401d82f7095e 0x14cc16a800b1ba6 0x102c298852f0996) (w 0x3b4c530905c8267 0xabc5f683a10252 0x25403d800103ce 0xb5401d82f7095e)))))) (q (q (q (q (q (w 0x14bc26585330916 0x11420585310266 0x29845f481fa8003 0x10d4815905d0f62) (w 0x11441da8ed300e2 0x1ec00089ab0742 0xec17b84af012a 0xb540058dd3008a)) (q (w 0x14bc26585330916 0xf2a000c40b0a62 0xabc3008c1718e6 0x273423888fd1146) (w 0x203c27d84fd08be 0x2294815905d1c8a 0x4cc0008897104e 0x12bc04e8095000a))) (q (q (w 0x374c022803b05ee 0x132c29982d50016 0x620585310a5e 0x15d422f8713159d) (w 0x8c0004095884e 0x21ac52e88a48003 0x422c19e883c8267 0x1bdc0998e97107e)) (q (w 0x45424f81d510ba 0x1b8c1d0845f03ce 0x1174412899308b2 0x1142058005163a) (w 0x5ec02e816d029e 0x756011800102ee 0x40bd811515f9 0x41c46c41db808a)))) (q (q (q (w 0x40bd88d883f7 0x3d9c19e42af808a 0x3be410c86ef0b76 0xb5648188ff1156) (w 0x7ec15780fd1202 0x1bdc3e381ad0032 0x76c42e881b121e 0x7540a78049087a)) (q (w 0x114000817b0046 0xabe0b6904283f7 0xbca17bcafd0001 0x86416a83038546) (w 0x429447f89010112 0x206c3e386df0ea6 0xb540d38d6a85ab 0x6840ed82f709b2))) (q (q (w 0x8c0ea888d03f6 0x53c0228049087a 0x8e000817702f6 0x69e0008177055d) (w 0x75600081771bcd 0x23620edd02920b9 0x69c0bd814f0d9e 0x8c51e803b03aa)) (q (w 0x114000805d0816 0x46e5901e8003 0x1160e788a48047 0x1d5202ec4ab0a59) (w 0x394c08a41a78dc2 0x7ee652884683ab 0x1b7a157c50b1c71 0x194c17742d5846e))))) (q (q (q (q (w 0x1612177c30f0d4e 0x168431b42f78ec2 0xda681583470fc6 0x2d741a9831b0dd1) (w 0x40ac3af8dbf1e0e 0x29ec7248c588793 0x109e37086e88817 0x110677684090045)) (q (w 0x1a22228c3b51545 0xcb40a6410d821a 0x11c629c879888c7 0x36f224ec4690461) (w 0x13dc5ba44af8af6 0x42e4b4810a8997 0x1eda055c3a70155 0x16dc16e44d38a2e))) (q (q (w 0x2d7436e8583060a 0xf6467c42dda056 0xdec1be8721058e 0x3542285c75f0f62) (w 0x391228bc3650292 0x1e242308449083a 0xa54753452990ba 0x18ec138850a8a57)) (q (w 0x157e3af837b0c7a 0x16863d3906b0895 0x741e886e10f5d 0x55c28a898b0892) (w 0x1b9468444498706 0x221428287548a2b 0x217437b8383126a 0x46c01c82d68c73)))) (q (q (q (w 0x190e40882b08c7f 0x1de2329c91d03f1 0x32bc27746d38dca 0x186464340f381e6) (w 0x1c6e1dc80708df7 0x12e23b0c1f51955 0x13cc0138baf195e 0x6f43868165000e)) (q (w 0x12e60df81231826 0xbd617a8fb3056d 0x2c644bb84471c3d 0x1b6434f8bab0c02) (w 0x40fc8498cab0d4a 0x140a223c0710e1a 0x1dce7ff80811f1e 0x112c22f8a9f1631))) (q (q (w 0xcb435580090ee6 0x1c433584471092 0x20043f1885d0f12 0xc14245903f2056) (w 0x52c0a2818b0cc6 0x9c17a8baf05ae 0x1c0df83a1078a 0x30940c8870d029e)) (q (w 0x77441e418b93ea 0x12e40c584f285eb 0xdbc1b8870d02ca 0x48c6098da9037a) (w 0x32448a418b837e 0x164448185bd0586 0x16a417682f103de 0x25aa1e2c2190b56))))))))) (q (q (q (q (q (q (q (q (w 0xf1449289470c22 0x1be43a987c719be 0x117c79286df1036 0x2e46488abb194a) (w 0x594038818d0176 0x32bc1d08189060a 0x13cc691814b01e6 0x6f4009800718be)) (q (w 0x36a40c5803913ea 0x304c1b881a106de 0x2e2079c1bf0246 0x3ca0c4c0c10866) (w 0x3ce1b790311982 0x1c400483bb158d 0x2f6a0c5c07700ea 0x3fd40798ad1037e))) (q (q (w 0x3cc7fa43c581e6 0x514076818a888f 0x2b4401c863f0296 0x6fc1e284470236) (w 0x62e079904301e6 0x3fd21e2c0f315a1 0xf1607983c50072 0x1143f485fd20a1)) (q (w 0x10c4648845f0db2 0x914004827d090a 0x1c40c4863f0296 0xc847ec802d13ea) (w 0xf1408d814501da 0x2b440c590431fea 0x1c401480f3037e 0x122400389f5175e)))) (q (q (q (w 0x6fc08d814501da 0x2b448218ff5078a 0x10da016c18b01e6 0x5b4828819d0696) (w 0x410c0df806d1c62 0x47c53740f395a2 0x5b401688ac82db 0x2af410241898b1e)) (q (w 0x52c58c8af11576 0xe841dc83e10896 0x217463b8ab50f12 0x40fc0d98251053a) (w 0x350c03d8061093e 0xdc45aa81bd09de 0x40c40df8001022e 0x1f820c4c58f0312))) (q (q (w 0x1c3408b81bd0126 0x5b401681892136 0x1f820c4c58f037e 0x5b40c4817702ca) (w 0x11620c4c02d0b1e 0x9d4750418b8912 0x1b408b806904ca 0x6ce0b08d430126)) (q (w 0xb427784a31159 0x99608b8842840b 0x9946a14205840a 0x6f2102c0bf040a) (w 0x26c01681bf1466 0x584078427d84ca 0xf160af8ec881e3 0x350c01681bf115a))))) (q (q (q (q (w 0x33ec47c43e180ee 0x394245822511ea 0x57c07390410572 0x390c0c88435115a) (w 0xb442183e10a66 0x9f41328d4306e2 0x39605f80770312 0x6fc45683c52061)) (q (w 0x2ce0c480b28573 0xae434480af20f1 0xb40df88ad2062 0x2be05f82651a86) (w 0x57c1f0c83b20f1 0x6442ad88430166 0x9f413280e5015e 0x81405f8189037e))) (q (q (w 0x2ce0b08e90815f 0x1ec81d803705e9 0x6844af815f037a 0xb40df80b306e2) (w 0x28a072c2ff022e 0x257c01681bf02be 0x28e17f8117005a 0x524383802918bd)) (q (w 0x2c6af84f30772 0xb407281910146 0x1682014c2ff022e 0x13cc1d0885d0f12) (w 0xa0c1b5861b0c42 0x67416d807b207e 0x45c0de80570332 0x5840c4802905fe)))) (q (q (q (w 0x2fc0df80af0146 0x21743c48c0a81cb 0x10ec22f807b207e 0x6f402b806101ca) (w 0xbfc08b81bf02c2 0x62405f80290146 0x40ec17a40e5815e 0x3940388c770772)) (q (w 0x1ec02b819901da 0x5841b881bd0342 0xbfc08b81bf0146 0x62405f80af0052) (w 0xecc0a3807080af 0xb40df8c7709de 0x29ac22c40a3822e 0x10b42198a3505ea))) (q (q (w 0x684051895f078a 0xa402b80b306e2 0x2fc05782ff022e 0x163c0c4802d037e) (w 0x128434086648053 0x28e00884ea80af 0x2ea057c6f10ee9 0x2ce036813b14d6)) (q (w 0xfc06182450295 0x34740308fbc81cb 0x232c09f904b0082 0x5bc255805d131e) (w 0x410c7fa802d037e 0x67209dc02915a2 0x5ac444806d0322 0x237a0a3c029037e)))))) (q (q (q (q (q (w 0x412c4c2816701ce 0x410c7fa8029005a 0x63415e8caa8313 0x2bbc56881bf0176) (w 0x22240c88f1d00da 0xd6c006803f06c6 0x3fd409d814706be 0x624130904315a2)) (q (w 0x101c2ff418d8052 0xa40c48261031a 0x2b4409d8147066e 0x51e01490430312) (w 0xd7c206869519c5 0x4c478e81970322 0x6fc130814701da 0xa40b5813b1fea))) (q (q (w 0x2b44821818900da 0x1b341dc9048828f 0x10ec12480712076 0xdb40d081bf0186) (w 0xfc78e80ed00f6 0x3f7c1af835b001a 0xb403485990322 0x1b40b5813b0016)) (q (w 0x3fd401490430312 0x117c3c2418d95a2 0x41341548629031a 0x411403d814720a2) (w 0x3f7c1b1804506be 0xb403485990322 0x1b40b5813b0016 0x410c0148ad10312)))) (q (q (q (w 0xc8414a80c2831b 0x3b4006803f031a 0x3f7c78e835f06b6 0x6fc03485990322) (w 0x2c09d8ff5005a 0x624036802902d6 0x65a034cad12086 0x112061c0eb06b6)) (q (w 0xd2c1b18e5915b6 0xfc44e48fdf011e 0x3b424490450322 0x91422f82a9029a) (w 0xfc55c80bb052a 0x94c12d805f001a 0x51c828813b209a 0x5ac568806d0186))) (q (q (w 0xa47fa90430312 0x3f3c244418d837e 0x2ec05c8411048a 0xecc0384199807e) (w 0xbc0c880ed00b6 0x341af819d032e 0x63403480610332 0x5ac03681470186)) (q (w 0xa40df813b0312 0xbe56890431fea 0xdb402dc2bb0691 0x412c0b5825b00c3) (w 0x81c03a835f1d4a 0x3fd4014802d037e 0x1a60178ad12086 0x6fc01480c300c1))))) (q (q (q (q (w 0x4ee14a8eb280c3 0x414478986011471 0xac20a3c66d086e 0xaa4017814716be) (w 0x347fa803f0276 0x6fc8218ad100d2 0x474192413b8052 0xe6434b813a828f)) (q (w 0x3c7209dc02f008a 0x3fd4533869701da 0x190a0c4d04306c6 0x6fc78e84630a66) (w 0x6365688ff5007e 0xee407280b32091 0x3b403881a107ba 0x4ec0228147031a))) (q (q (w 0x34030834b06c6 0x2b44017800b00d2 0x3fd4821816b0186 0x4132059c1bf0052) (w 0xbc07988110a72 0x1aca072c0290552 0x394158832d0bba 0x2a0c03880b30086)) (q (w 0x4ec0c4818d01da 0x1841a58363008a 0x34005802f15a2 0x3fd4821816b0186) (w 0x10e03481bf0052 0x1148248e8917c5 0x6841a387e90432 0x3fd401481bf028e)))) (q (q (q (w 0x117c0178ad12086 0xd8c3f48044805f 0xbc038842f1fbe 0x117c0a682a901da) (w 0x414405d8295048a 0x984033805f1572 0x3401f804304a6 0xa40df816b0186)) (q (w 0x1a456890431fea 0x3c01f8144805f 0x59c08880e70186 0xb40df802f2096) (w 0x2b448218ff50052 0xaac074402f80d2 0x390401f8071001e 0x41e40b3811101ce))) (q (q (w 0xbc03680772096 0x3fd48218ad100d2 0xdbc014802d037e 0xfac686400f8052) (w 0x1ea45d7848b0a3e 0x5cc4b0402990ba 0x2ec24180290442 0x3c250807100ee)) (q (w 0x6f40a7816511f2 0x48c04b8da903be 0x2a641dd802706e2 0xdc40918cc109e6) (w 0x343464884128053 0x13cc1d080271daa 0x330447f82190052 0x36a40de816511b2))))))) (q (q (q (q (q (q (w 0x77c6c180970246 0x35aa014c36f06e2 0x47c344807b06e2 0x3b1c4328148805b) (w 0xa3c1a5820f0336 0x3c36f86f91e0e 0x1ec0af81df02da 0x35c251811f0d12)) (q (w 0x13bc1b78029005a 0x502014c029023e 0xb61f286b50496 0x2ec14a86450281) (w 0x409a016c02d0172 0x350c08b800f0a66 0x3c2017c36f0052 0xbc0ef8d77099e))) (q (q (w 0xbe0148d43022e 0xdaa021c00f0661 0x24c0ef81431d42 0x2c0420881b280bf) (w 0x67426a80ef00be 0x12040218d770a5a 0xbc058845f0642 0x584049836f03be)) (q (w 0xa46a1811700da 0x141b881df005a 0x350c08b806d0126 0x3ccc801402d8052) (w 0x2c0b0806d001e 0xbe6a1811703be 0xbc101813d008d 0x350c0368117005a)))) (q (q (q (w 0x77c01480050126 0x3b941e18db88053 0xdbc480402d800a 0x32d4281402fa0a2) (w 0x46c59c4043921e 0x13941e78438808f 0x17e2a2891b129a 0x1863aa87270761)) (q (w 0x13ac18283a11305 0x19e07a801105e2 0x171a034c1590efd 0x243a049c7710fa2) (w 0x7419e40b182ae 0x154170401b8036 0x174c06e405380a6 0x1952059c9e914f6))) (q (q (w 0x8647af82f3053e 0x2ee278905c8173 0x303a061c71d16d9 0x1afc5cc40d788be) (w 0x39618e905d1006 0x1bcc52782ef09c5 0x26646fa40e9934e 0x108438440ed9a9a)) (q (w 0x1e741e7801d009a 0x2d2c487858520ba 0x22e44a189bb10ba 0x12946ad40efa10e) (w 0x250c377805e81e3 0x417448485131172 0x138c067804d143e 0x1e74272801d121e))))) (q (q (q (q (w 0x2422079c58510ba 0x2b2088c8f908e2 0x1c9c3d740ad87fe 0x1e742b683cf0bb6) (w 0x45e42e905d1376 0x226c448881f1129 0x1e443aa411b9126 0x26442a0846510ce)) (q (w 0x41744dd8a4f1446 0x2aa08fc81b103a 0x230c04281ad00aa 0x288c4c8846520aa) (w 0x26ec082871d149e 0x1b7c40d881d20ba 0x6b2042c3a716ee 0x1bdc5028e091722))) (q (q (w 0x3ee2091c85d0f52 0x22ac042413b8656 0x241c47a8f5511f6 0x4f619a87be810b) (w 0x13f469288d501d9 0x50e27e8ba68283 0x21647b80851119 0x253407f81050ddd)) (q (w 0x51e08b884f140a 0x23044a39071109d 0x1dc4164415f9136 0x5b623989ba82c3) (w 0x5ce0f581e90521 0x213a0c4c5b70d45 0x1fcc82b88d9020e 0x63601d84931032)))) (q (q (q (w 0x23ba0cbc4fd0991 0x66647388e30992 0xf1a0d9c9cd1c89 0xd9468341df8726) (w 0x2fbc44142058d0e 0x43c0b48ca8848b 0x15d2087c4b10566 0x1bbc3e141699b6e)) (q (w 0xa7c17642498b1a 0x96e7cf89628497 0x7f43498203052d 0x1854672847b1a0e) (w 0x18e2132cd7b03fb 0x23ec48388d9173a 0x9f642e8a1f0c4a 0x23c0b988fb046d))) (q (q (w 0x68c2c786df0df2 0xaa67c68900852f 0x8da155c22b0dc1 0x2d72159c6df011e) (w 0x16447b42bd9f4a 0x4132164c0f5020e 0x3d3c7b942db8346 0x21c446281fd105e)) (q (w 0x23d447d88ab0aca 0xa5c47a42ef852e 0x1dc05b80d285eb 0x39dc710844f182a) (w 0x1de24083bf17ea 0x1dc47b902901d9 0x2314438882f1ee6 0x68c47d88ab0aca)))))) (q (q (q (q (q (w 0x1de17782f51736 0x2de4968af311b9 0x423c2cf80370319 0x23da03bc29700ee) (w 0x241c0a080d3806e 0xbd442e8a1f11f6 0x1f24484407780ee 0x11520a0c9071936)) (q (w 0x389c52a42979efa 0xdc17a42ef9a06 0x3d6c29982ee863b 0x287c4178f4f0d76) (w 0x22ac47d885d118a 0x1142192c8f7120e 0xcc62ab814903ce 0xbd403b831d0649))) (q (q (w 0xbd60d1837280ef 0x1ec4192d0291a49 0x1dc484831d2056 0x68c822407791f2) (w 0x1de0e78076863b 0x241c48184690651 0xfe4115436591ea 0xeee03b836486d7)) (q (w 0x1ba21dfcbd911b1 0x6a416a43c5926a 0x22ac15988f4879f 0x11d42c143f991f6) (w 0x167c42780d28823 0x23ec1e788ab087a 0x51c47b40d39156 0x6b407a80831606)))) (q (q (q (w 0x217437b80d3121e 0x22ac47d843d0b3e 0x10b601b902881a7 0x23e2217c8c5105d) (w 0x34e0e783bb01a6 0xf4400e84f900c1 0x2dbc3db90870362 0x147c20e86df0e3a)) (q (w 0x36f4249885d0f52 0x11a4285863c803b 0x6c6376874480c3 0x14d43d7877f0555) (w 0x224041846f08e6 0x10b416a832920ba 0x10f447d88ab120e 0x9b42f842ab8bce))) (q (q (w 0x1c943788633041a 0x1d543ba891106f6 0x14d43b488010fae 0xc5c18d846f08e6) (w 0x1b7c8158819174e 0x24045ae89bb20ba 0x23ec4558907085a 0x1dc48182ab0b3e)) (q (w 0x18da03bc3bb01a6 0x23e2069c5930b2a 0x15ba03bc1cf00ee 0xc82155c4610a8a) (w 0x78c03a8c3b1f62 0x40f42a488108777 0x40a220ec90910e2 0x1bb43994431a05a))))) (q (q (q (q (w 0x10de3f180608867 0x110221cc2ab1299 0xfe221dc4bb01ba 0x2a62223c0771016) (w 0x113e55b84a5118e 0x1152223c1cf088d 0x32ba228c3b508fe 0x4fc01144558072)) (q (w 0x374637902888c3 0x14cc483841d20ba 0x11a4722441d80ee 0x1074231c8f51206) (w 0x3d6c483441d8a66 0x118c63781da88e3 0x14cc03b841d027e 0x3ccc36b41db839e))) (q (q (w 0x31bc038441d899a 0x35745bc841d17ca 0x76c0e5844700ee 0x2424f8e0e8397) (w 0x2628b80710bbe 0x10761ca8c6f17c9 0x35746818b790012 0x337481a88ac8013)) (q (w 0x2044218882f0696 0x25040a7905d1f8a 0x57456f4463920e 0x3374456848b0092) (w 0x1f4462e84311c6e 0x118c48d87df0e1e 0x604288859f023a 0x20044a0866d11f6)))) (q (q (q (w 0x241c40d87f52056 0x40a40c48bce8093 0x20045ce82bd0092 0x3534336902b143e) (w 0x18c447a89071212 0x76c0e58b9b0012 0x1072004c077088e 0x111c03b80090726)) (q (w 0x261b2828703b6 0x1262c985951359 0x2562004c1cf0011 0xaac5ce87750a0a) (w 0x8dc1a8865282bb 0x1cb410e41899e0e 0x8dc044891d122a 0x1e8c18d83171e0e))) (q (q (w 0x31417186f90b3e 0xc6c1eb80928397 0x19b43e485410d46 0x14cc21081cb1212) (w 0x10b4456905d1376 0x42cf88fb1156 0x40ac40086df0c62 0x4840f8409397a2)) (q (w 0x4865e880011526 0x1dc0048093120d 0x76e76d85588127 0x24e4838093077d) (w 0x6241a684bd0a95 0x11cc062807b12fa 0x11c445682d5183a 0x23ec455838f10da)))))))) (q (q (q (q (q (q (w 0x40ac3d888f70a22 0x3c1c483831b058e 0x2f4409e8b5d0dbe 0x244ed80770002) (w 0x123c11340098126 0x96c22d854b0742 0x13f460e845f08e6 0x20043d8909f1eb6)) (q (w 0x24e42e879d2056 0x260e78009050d 0x37404789970665 0x23da0c4c4ab192a) (w 0x32ca10ec10716aa 0x21c4484903d0a92 0x11942a181a684b7 0x14a40a88153020a))) (q (q (w 0x25042bb909f20ba 0x62447b9029011e 0x2403b887104b6 0x23d445588fb120e) (w 0x138406187bc82a7 0x3d408e85331fae 0x30645158b5500ba 0x30e47a85110956)) (q (w 0x40a44a083cf05ed 0x240a980c311ee 0x23d445588fb00ee 0x12ac6f182308187) (w 0x11a443688f50346 0x2447a80c31206 0x7d446640c380ee 0x30e0e780c2823b)))) (q (q (q (w 0x54e1dc8d1d1545 0xbd20c4c103035d 0x3b9441740c38186 0x40e588ad118a) (w 0x72e36f88ab11f6 0x214c4568e0d085d 0x242412d80e518d6 0x417422f85330396)) (q (w 0x23dc27e8001213e 0x39645588fb0242 0x486487814f1c59 0x241c06180e500ed) (w 0x7a414540e58012 0x63c087904a8397 0x68c0728ff52086 0x1dc06180010012))) (q (q (w 0x188c3438fcc8013 0xbd203bc6d90dae 0x13f409040098012 0x4c37087da8187) (w 0xe0c06f86130456 0x236484e862507e2 0x22ac47a89071202 0x1bdc81587b111f2)) (q (w 0x1dec40c87d710ba 0x39631886b90012 0x14bc28a85330a19 0x25040a78053018e) (w 0x4c26c84150aee 0x427406f8085000a 0x241c48088d911fe 0x20140d188ab11ea))))) (q (q (q (q (w 0x192400480e51aba 0x405c70c851c81cb 0x187c20b410f91f2 0x12043818f81177a) (w 0x37c00288c5105e 0xefc48388ab11f6 0x2ef458a8b368463 0x20bc24087031f02)) (q (w 0x22ac47d80df118a 0x1f5c1df8901120e 0x24483909d1032 0x37a072c80501ca) (w 0x3fc091425b96d2 0x2407286da8247 0x12443aa40e5850e 0x1b1a15ec22b0dc2))) (q (q (w 0xa645d38b9d0a0a 0x23e447a866d0a72 0x1ec447d89071212 0x394318902b101e) (w 0x14b41528d9c85eb 0x15dc4a0814f018e 0x140938d0d0ac2 0x17aa17bc2e301be)) (q (w 0xbdc46c8c9b1552 0x19b40ae8dbf0e8e 0x242447f88f5010a 0x68c47d88ab120e) (w 0x40ac40087b10ebe 0x24072881b0fea 0x1b1a042c5e705ea 0xa645d385050a12)))) (q (q (q (w 0xbd6815880f0a72 0x19b417a880b11f1 0x241c2f388fb1212 0x216042863101ca) (w 0x141428489650d49 0x40ac4e387e31002 0x242447f85b90cda 0x2445589071206)) (q (w 0xf22042c0e5010a 0x106c72242f58e82 0xd4c4be85051226 0x1b446a581410d4a) (w 0xbd415282e3061e 0x36fc2d2865901a2 0x20043e387f50fae 0x40ac40d88190ed2))) (q (q (w 0x427436f866d137e 0x241c480890911fe 0x39400488fb1156 0x9c41e04085810a) (w 0xc5c18d8e3b0c7a 0x104c11240e58b72 0x4244540847b190e 0x37c00288c5105e)) (q (w 0x1854579820511b2 0x40ac3af88ab11f6 0x16741f088ac800b 0x23d409881e31112) (w 0x27dc8148fd7105e 0x1448184c90822 0x23ec80b8909029e 0x40ac3f188ff120e)))))) (q (q (q (w 0x3adc385810a800b 0x4c37286ef1592 0x1e2437b82e301be 0x23d41f8828710ba) (w 0x23fc48388ab11f6 0x2447c815702b2 0x240400489070462 0x11a42248c648217)) (q (w 0x23d412d83be844b 0x240c2649029044a 0x22ac47d89090216 0x1ec447c88ff120e) (w 0x21743c486f72056 0x160048085000a 0x89c47a83a11bd5 0x122c1f588f71d6e))) (q (w 0x20bc296852f00ba 0x26ec462853308be 0x23ec06f8b9f09c2 0x40ac3d888ff1156) (w 0x42e42e879d0f12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,1805962143481282566),(2,74961444434260848755859483),(4,136354945515551),(6,98967590600843),(7,1761313),(8,14161666199),(10,109407246106646),(11,30239187271703),(13,517972787932028935),(14,2454456319082185917624026996621334),(15,136905372786720),(17,8670960626971927199878),(18,136903090692231),(20,118208171581585),(21,1139547611097325726),(22,70730683825116388485349511),(23,15704342561),(24,132506923409588),(27,15503909071),(29,14362787926),(33,7932514332890752081946),(34,138549069316129),(35,968389382498361479),(36,202317723639887),(37,2312449737668424247267662166745110),(41,58830448975883),(43,1121514519010885746),(44,1058472920454709362),(45,465521978768795551508016021619),(46,990912328974418034),(47,8276094731445308154164325199904790),(48,8357263916845346266558722539274272),(49,14429610098),(50,581898015048859899945064489075),(51,7261870236195220250834057556320294),(52,17614299410440977953203345825040949275),(53,391858252256043039),(55,139104395567159),(56,14228750536),(57,72845898136035275971076235),(59,5132063720829256211825641298739257),(60,139104932995279),(63,4612167953620597465105),(66,1116994969887047711),(73,337594504640371099876408274524410971684892),(74,319901816720906869024092501516591881773070),(79,8892366588004559020166),(81,118211393142935),(82,1121530463405916274),(83,1139543211708235809),(85,463918595677175822),(86,75264672234066509316030578),(87,247613398103517349159771635746),(88,409845160357314579),(89,1139547610426335346),(90,950359037580492934),(91,11807033213143613030432),(92,886458763679773548575596142614),(93,1139477232084254752),(95,12483526689),(97,8080218887670598983702),(105,24696987749),(106,116560246309013),(107,72846488039968137544138784),(108,986406526297202802),(110,139103053766856),(111,126456119214201),(112,76170370127770295754121246),(113,139104932995150),(114,61147003124512628533347503399548428322),(116,127243907144467899847467030),(118,284756435538831614969550995487),(119,65890700316498841330507798),(120,136903896244338),(121,623987673119585815857245446166),(133,4665496482798894008100378651131935),(134,5866771764703640297614),(135,12766128785990827458591),(136,623987673119707413600631259158),(138,986406528377864306),(139,284757040333796326963105349664),(140,1135043459768008818),(141,569518312424578215683681878046),(142,8080642258478279213170),(143,2535583481011882170359681764605984),(144,8080070268882895757334),(145,156547502900490542402913964823707813863430),(146,1080982120619196528),(148,76171514199766512648708300),(149,9298280541963484373107),(150,76473745650166570851860680),(151,76473745654661923538010226),(152,9335020892325443477618),(153,9297870667658014490654),(154,136353536188530),(155,262473513724727971823355183114),(157,9187293788211378331798),(158,1080984316354281584),(159,121510733349021),(160,9298276008123998036056),(161,563016479982411808),(163,156546838469044242619863246397053558013962),(164,139103053611165),(169,72846304013949990973390962),(170,66196436950010233708871694),(173,10276976397484404739489798),(174,123323420671536547930693664),(175,4665494005708967104870681561120800),(176,289708195437664667596891717671),(177,102814740168737),(180,26296202859673312393682958),(182,62128313147424),(184,66196141802109452939427862),(185,20267163662),(186,26297162157928485549760538),(190,4766908538978287230469930816168050),(191,108203325485551235583762470),(193,127006881947783),(194,986403230916870298),(195,3579439764158967585178246059538173872339894287),(196,10551785325735635435527),(197,954876934013198478),(198,4340896223886439635206749901029407),(199,113811735502881),(200,995415378846400626),(201,986406528108871734),(202,4464634533977927385120),(203,307045703955184262902748733472),(204,5030607089134385638533765167235104),(207,100060859990047),(208,12214255649),(211,247613398103517339262421909510),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1382623778508455942),(217,8855148803292720791582),(218,29922832695026112912244742),(219,202324166189164),(220,986402131404865678),(221,98968060395688),(224,1080984319642722416),(225,1053929184693141537),(226,9335110967620418527346),(227,4132543599405718667321),(228,50033617788953),(229,20267221027),(230,11807051201152098238494),(232,103367400792108542871592982),(233,9335038901779036323954),(234,986406528109142130),(236,1139531116342476954),(237,34348054017427171135392283601465469087174198173750),(239,963883583713894534),(240,7637668203529170501777),(243,132505379938511),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,111234457600773039487164461),(252,14905419600110310195234),(253,76171514199754415402876944),(254,626472622171607642554435346547),(255,99515601338502),(258,9335137998011993661554),(260,1585388572453232672),(261,344078),(262,194621209362531),(266,11437526317883373985814),(270,66195551488298987227963415),(271,614091105900292572029103235270),(272,9150666050928169631776),(275,1540279456911474758),(276,126456253825191),(277,409868250168680467),(278,98967590625448),(281,932325396946477086),(282,7302553858654636807934968194465862),(283,15975330746489054158862),(285,626472924366164547869290889416),(286,136351656902688),(290,5801383212056397883288890477117471),(291,72543223797119520225738892),(292,34458297014635613919461382),(293,1396214294534086694),(294,1040418382992457758),(296,986399382491603098),(300,1342130966025822218),(301,1035946125688234105),(303,1751943688038268943),(305,968389382498607239),(306,6490997545790706143305672766152736),(307,128654404575370),(308,9335174030107010637969),(313,8855491060922825105507),(315,1139543211574140983),(316,70729835063185730297741448),(318,5030498150409710882291287788347415),(320,1121528813870252205),(323,136351925583904),(331,846813858651681905616595124311),(332,68725584298016),(333,76473708761179823500034248),(334,128107534688406),(339,1378164161628233746),(340,104580717310630175957442586),(341,1585335793613381664),(342,102816485367922),(343,517972787999858726),(344,136350046027809),(345,450403395728310303),(346,102816350888050),(347,837769598330101906),(348,544749838202951158768449142817),(349,819754100241612915),(350,1282428976983931286263464048971205446595592198),(356,71032915135853724371771415),(360,1058466322915647630),(362,450378656582459406),(363,815239503753166984),(364,136905372786869),(365,119852807495711),(366,711630868900479006),(368,58830449360938),(371,168229104672791),(375,76473450412163007182512242),(381,15532703508297496846374),(382,121509726716018),(383,10201727009),(384,8523382168583935721586),(385,11437499269896189689875),(388,123617129618052973334986786),(392,563014282167058464),(393,450585),(396,2751725593),(398,113254932422687),(400,132505379938449),(401,9335174030109292347470),(402,106394622675020510539767840),(403,136905372393641),(404,66528037437472),(408,76473450461721847154524317),(410,131956093378672),(413,9335156003616356540603),(414,517972787932479526),(419,344102),(422,8523382166934332252302),(428,72542080031429107800686726),(435,522480784801194034),(436,508966138433789994),(437,6693457639999320171120349900070922),(447,136903493050482),(448,1058462474557808840),(449,10551947481160811274251),(450,9186996507748172447766),(451,9335174017465445892210),(452,1085497266796888209),(454,1558357079889764378),(456,1769969634775760968),(459,1040445326866129038),(461,1080990366620844071),(462,1171498),(463,8043744285425212391538),(465,391856603189739542),(466,856725236946700783730016108570),(468,103375480398456633684475911),(471,12027664488512367419398),(472,12027736546106405347334),(477,596753294007457792766359249038),(479,102266796187680),(482,2028377149487147582856308617043978),(484,14315236417679198011424),(493,1121531011081502901),(498,128103306305670),(500,9335137998013873062076),(507,12175256455500821782538),(508,113262180171807),(509,136904969724018),(514,1053963273782313099),(517,76473745650164371492618354),(525,1630361895557537869),(529,9335043406478376927403),(531,247603725516224686323537100806),(533,1117024656499859488),(537,1346594981489491974),(539,1020098864315165356646132367392),(540,1010265462141132819009291018272),(541,9335137998014544208072),(544,1058466873409667279),(547,1117021915707818015),(549,1504246261309030414),(550,1504245711217672206),(551,986405428866236530),(552,1040445326933696657),(553,990912328974876819),(554,64383085141138172070207623),(560,71032472508619935760752774),(563,66528037429321),(566,8670956116774760177821),(572,103366958025213128301256783),(573,1139543212648005808),(578,98967926169768),(579,8080642293117458972786),(580,116562259992721),(582,2028466291749516060052333485178886),(589,12470512451469814947858),(590,66196436765362096076742670),(592,118211795902578),(594,120410819158130),(596,9298240006267497734279),(597,120410953375858),(599,4243161013453393764378),(600,120410684416114),(601,69521278363136448215449715),(603,963886882650996851),(605,9335137998014544224463),(609,921139219441970303187357696050),(610,1117024661197946912),(612,307045703955184262902748741664),(613,16617195866965004757603847772827697158),(617,3357699275819103510550),(619,9003002017000365203609),(624,193520221224992),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(630,8671010164365583343730),(634,129207314800810),(640,9298212975317508284491),(641,50583642456090),(643,1139547611097276530),(647,9187564043225508987053),(650,212942008510136900825406062598),(652,1558296054712647754),(653,1558296054712647706),(654,1558296054712582170),(655,1558295504352788506),(661,1085494517749325969),(667,1139539912569774280),(670,563013732679770189),(671,118207768846450),(675,1837523629790265373),(678,1058466323184050376),(686,936862532618035271),(687,8357263916845346266559274643898400),(691,106394770266964405961097232),(692,76473708761182573486997692),(693,282280554353289553171869614098),(695,193520221159456),(696,136355549880457),(697,465561775529117575924051373723523234783266),(698,10551929453568162258958),(699,43432857034774),(704,193520221225040),(706,17594266599438),(707,171154380106678286),(709,4125806661722910743014263376384913609589063714),(710,194621209395299),(711,12483543073),(716,7637663695530825400353),(717,9150548917747116654614),(722,113652235457531251960594505),(728,252219173399347214),(740,13282196222757367775272),(741,891425031574052344718489354278),(749,6937391256114866212516770131591240),(751,98967590600871),(752,1080992019110232232),(753,307043285586923596391278444572),(754,544997684231725112),(763,1085494517682487497),(764,1040445325590577175),(775,15053047625036465766440),(783,9335169526511208890573),(786,1585317101915709472),(789,9335151511563211866284),(790,9298244509318241820880),(791,1135039063399170220),(794,1053925882802675799),(800,9187316319954417287321),(803,9335173996571838972018),(804,136351924543520),(808,1666451723256750181),(813,63779392602162),(815,134704335839346),(816,16376283250),(818,134154512908402),(819,1139531116543697010),(820,14094319730),(823,13872496542212319518776),(826,2535600816102105216254875384741922),(828,13724918087124272185396),(829,8388870173),(830,1139547609687883890),(831,139104933027954),(832,136905641074802),(833,1058466873409724530),(834,139104664330354),(839,69520835506141546326319119),(842,1085496716705276043),(843,1135041810500321395),(844,1135043461982617780),(846,1139547607003398258),(847,9335137985368885264541),(848,389297983337212001704737635417069237452806),(855,1121530463137374361),(869,6789122479188201316487),(871,391843406298734618),(872,1441218405239021600),(873,1472695771055865862),(878,7584153680),(879,432),(880,1751918947952836614),(881,8486466158039661658246),(882,1769933346462318598),(883,1787947744971800582),(884,14315123789751604543522),(885,282280554021248159845097685010),(886,1823976541990764550),(887,1841990940500246534),(888,15089887040847405711394),(889,3449143),(890,508966136822857760),(891,3514655),(892,3547439),(893,8892389103251701997713),(894,247615513834292062811819606041),(895,8670956121173276180594),(896,136905372786872),(897,1085485721588998279),(902,10470162465),(904,61964384938171274156474513),(905,3383583),(906,9187564045424532250829),(909,1040449725651321031),(910,3547423),(911,277331515939561726010775109666),(912,1585329197147611168),(913,14794739135668052885538),(916,139104932528242),(917,6125540270296067348021251699720226),(919,11031603344631304355874),(922,3350827),(923,8782565635006296249892509514383366),(925,311310),(927,508963937866530830),(929,16322417255883433553510406),(932,3383607),(934,409871548636438542),(936,26297162157928486757777430),(937,3547447),(938,1747451636638908488),(940,307039355139001662269479469084),(941,75264524660120517112094834),(942,1058466322848104590),(944,76171477031510404481728626),(946,12765664863547799822362),(948,3547457),(949,1787984033285242952),(950,2028471242300489109506482273075206),(951,3318087),(952,1824012830304206920),(954,1837523629186318408),(955,711649014735487006),(957,1139543212648251598),(959,262473514573395310948597170186),(963,16926990841650492131688462),(964,3514703),(965,11806618852287255412760),(966,2089335804690251615226250368565254),(970,34457706651298199509360650),(971,3383639),(973,571993284775658506896597368946),(974,3514711),(975,104575441104955036557066263),(976,297135835857889432578000748568),(978,264946977058585738679398121486),(980,3514715),(981,3948013102772724670478),(982,132506923524301),(983,1747451637243011144),(987,47834259308566),(988,50583440949280),(989,986403780672577675),(991,1080944184179867760),(994,127008023109814),(995,3449191),(996,563016481593032760),(1002,8892371096552592826482),(1003,3416427),(1004,3481963),(1006,136905573703833),(1007,1824026575273435208),(1011,30790016974870),(1012,68727060914256),(1015,69823103931107737904537631),(1016,9187564043223227007144),(1017,3416435),(1018,3449203),(1019,74962293205176722878677106),(1023,1116972981198831736),(1025,66528238829624),(1029,129207314800826),(1030,33801217365467661710479232388333880489371964375074),(1032,563016481593065532),(1033,10551929453568162258970),(1034,86871821565985),(1035,55497297290311987246705503494408912910),(1036,416),(1037,420),(1038,424),(1040,122414291183437625738649622),(1041,1117005962520485920),(1045,1058472916629209118),(1048,8523391177982414659698),(1050,9335174029561348718773),(1051,9187564043225106022514),(1053,626446022704158281875865084041),(1057,1245217),(1060,1139547608681250930),(1063,2332729671694228797331117286088726),(1067,33801217365467661710479232388333880488271714467872),(1070,428),(1082,72846488431799449416040480),(1083,1139543212647997579),(1086,50033684906013),(1087,7852671027),(1088,1139547610694467698),(1090,2028466292051599846406918072688663),(1092,1058462474557333643),(1095,43985767284767),(1104,6789226065828391362707),(1108,819735405792378934),(1110,102264380407942),(1111,9298244509316563935374),(1113,927821796849270862),(1114,9187564043223025680528),(1115,391843406298734606),(1117,981864992377716826),(1118,9298280541963685781686),(1119,31133529438102815655477258),(1121,2332724718724998253256490438705158),(1122,450378656582459409),(1125,118211594100883),(1126,120410953105522),(1127,9335115470669350404252),(1129,9335174017465378832498),(1131,1135006073687965820),(1138,1135043459901522009),(1142,936862531476611143),(1145,32342455257716895141478406),(1150,63140865398124028221031242144504447048),(1154,309519165997517732022256468002),(1157,14942272545964605792262),(1158,19109802627393729415829663466943430688),(1159,17594266632214),(1162,6125535306748698934758688518455302),(1163,127558852460721),(1164,114907086028887),(1165,1837537374155546696),(1166,1823976542863245327),(1169,1044962121505972430),(1173,74962034874184199735730190),(1176,936862535235395729),(1177,7626810007714714941075601494573086),(1178,14351814606019314769930),(1179,27202085446041802861789190),(1181,4206091864025759563782),(1182,1116992773749473310),(1183,833228059645173792),(1184,43432857034778),(1186,981883686357368922),(1190,1837523629521952844),(1194,1035926881885814886),(1196,123323420671525002253295648),(1198,1080962878159519856),(1200,1135039063197860026),(1204,15052993574142812094489),(1207,15975330746489054158865),(1211,9150666053128802877545),(1214,37782621630646255477915682),(1217,13208990254245236752422),(1218,842271545871089778),(1220,120410953269362),(1221,1504246261309063238),(1222,1504264403250921542),(1223,986406529451376754),(1225,113813011112078),(1226,1612416773058781282),(1229,3383655),(1230,1445673074652561430),(1231,75264524642054433703165984),(1232,1058459725644046478),(1233,8670960626971792859293),(1234,55497419007054343473973257905663180870),(1235,3449209),(1236,4464621029226359226400),(1239,12175256457150223441930),(1240,941365585442832528),(1241,2892063),(1242,4169378535256933785622),(1244,4612167953620597465117),(1245,5906235424),(1246,8389328925),(1247,63779392733266),(1248,66527433523256),(1249,36573843362457421347078166),(1253,36573843430029008950460454),(1255,55616380669045303061651592),(1256,68727262249052),(1257,3481959),(1260,1058466873409683663),(1262,118211460325511),(1263,36574175471421786637852686),(1264,66528037625936),(1268,139104932823154),(1269,166033168457770),(1271,517972787932512298),(1273,114363101986887),(1276,139104931954745),(1278,76171514199764863515476083),(1279,3800421136337516027918),(1281,1396182408629731366),(1286,32987429388305),(1288,139104596893867),(1289,1139543212648366288),(1290,139104396075210),(1291,30788406132753),(1292,37783396492987540009615392),(1293,563012083009683516),(1295,3514721),(1296,2892097),(1297,3481935),(1300,297137346941367964621597106216),(1301,86322065752154),(1305,837756952402681990),(1307,1139531116141191322),(1309,3481903),(1315,11843201539279130247199),(1317,23878351220444054044270614),(1319,3449175),(1322,102266662387880),(1324,1292563332980850710),(1325,16712007712),(1326,68724845707293),(1328,1117010367546597430),(1329,4612203994514123972650),(1330,3416445),(1336,139104932479090),(1337,32987899232270),(1338,3383631),(1339,4169360520860974448654),(1340,3416411),(1341,139104932921458),(1342,2914918868503589281814),(1347,30238650343438),(1348,8486484121853924925523),(1350,1135044010866090099),(1351,8633787858466026315806),(1352,9335174030106943537182),(1353,127008023109798),(1355,1499166),(1356,945858188544196722),(1357,563013732679901276),(1360,118211795673235),(1365,1342132619454013450),(1371,120410818691186),(1373,136351858475181),(1375,1035947773277192231),(1376,1139547610761887858),(1377,120410953130098),(1384,10604380193),(1386,837748151007035408),(1387,9298275992726473170974),(1388,1117021357562339383),(1390,136905372598441),(1392,136349642858551),(1394,8486430102296889712670),(1395,1612345298024710199),(1397,15771852939),(1398,1058466322848465038),(1401,175929981067296),(1403,139104396075178),(1405,127006882054278),(1407,1139543212648014010),(1408,1139544862318485724),(1409,127008023109782),(1412,986406529451647123),(1414,990912328639144083),(1415,118207903088787),(1417,1085497268072161425),(1419,13872514559911175979064),(1420,131955220938833),(1421,1032479775976032704315389599826),(1423,1058466323049865370),(1424,1139547609218121885),(1427,1035946126091075698),(1428,118211393167510),(1429,139102651064434),(1430,1657393389933256784),(1431,114363102093451),(1432,14832803954),(1434,120410617782426),(1435,9150670557827942711496),(1438,1040445877024710791),(1440,1657461567976308849),(1441,199018785882147),(1442,1121530463741853896),(1446,1035911480870232088),(1447,508963938403745824),(1450,120410952876146),(1451,14295646322),(1452,1139540462795399282),(1453,1058466322915647686),(1454,458784),(1456,252231819058216982),(1457,819734300642762767),(1459,1058466322848366727),(1461,62128313196576),(1462,1288072926284996630),(1464,810742502202261534),(1465,68725584314442),(1470,1441220603993653277),(1471,1139528917520367730),(1472,13356005721448725102666),(1474,1121528813870252208),(1475,3247018814125625311254),(1477,136903627808882),(1478,1558314196654440474),(1481,139103993290957),(1482,139103993192653),(1483,1657386792527913033),(1484,4026990624),(1490,465522895143708307142464802077541291606022),(1491,68725584363552),(1492,963870386419859479),(1494,767614104159990935534109646886),(1495,14430126215),(1497,114363102478471),(1499,968389382498762887),(1500,120410617364555),(1501,1035946125889749192),(1502,8486466158589753508040),(1503,202317723697231),(1505,13208413754460270772294),(1506,9335174032310597722319),(1507,1080977172481056822),(1508,16711999657),(1509,136904701305001),(1510,136901480063090),(1511,1044962121505947848),(1514,9298140884740269309982),(1516,8120623136),(1523,76171182131342791616856236),(1525,175925551693849),(1526,8486488679886492393677),(1531,8634058125577939419334),(1532,9298244509318241714380),(1533,9335151511563212128460),(1534,15089999657227509891106),(1537,157232243326993),(1538,9298280541963484291187),(1542,1135044009322422387),(1543,72846488431799447536992288),(1549,4612194984015327363104),(1550,226506979254304),(1551,64985297241889629805297678),(1552,14362001441),(1553,579425459663930110651060027592),(1554,118211795402866),(1556,8486488680436583743688),(1557,1139544860908806301),(1558,1135039063265091786),(1559,1135039063264952522),(1560,14428987415),(1563,986399381619105906),(1566,846816880043695580120248672326),(1570,120402764980251),(1576,1139543212648267957),(1577,981902930159935603),(1578,481935743771099215),(1580,8855486620552029077654),(1582,931039717331005828323848421448),(1586,1585329197416046624),(1587,139102986346675),(1590,136901748498546),(1591,132506655056073),(1592,136904701567177),(1593,132506990485703),(1596,122106119917489475364913186),(1597,127008022667399),(1598,931043344219167655751412547668),(1599,66195588525915522164736054),(1602,139100369076338),(1603,1085497266461343889),(1604,3246987262537337356302),(1605,117112015798416),(1606,66526628208720),(1607,9335137998015349203089),(1609,297137347494716228791800496162),(1611,15503794342),(1612,1139540462862295195),(1613,136351925583929),(1617,9335137998014275797193),(1618,1121528812594897041),(1619,1139547611097522389),(1622,6789217058629136621704),(1625,4612231004563861405727),(1627,120410952753266),(1628,990912328505090187),(1630,136904768422005),(1631,1040449724912943238),(1633,134155117191282),(1634,4192710258614144100361385616173724897158430754),(1635,9187564045425672847533),(1637,927841589400092687),(1638,127558852460712),(1640,16712106041),(1641,12618090908207934595091),(1642,132506923425997),(1643,4243233078744013463607),(1644,1058458625931427995),(1645,136904701501641),(1647,491576),(1648,1585335794150318160),(1651,1135044011469906035),(1653,7261726632732959085979889155498082),(1654,1139547610761625714),(1655,16712081639),(1656,1139547610493149365),(1657,1139544860908806325),(1658,9335169523759611019379),(1659,626472622134709627167352127603),(1662,1612416766616059942),(1663,13208990287230585585702),(1664,1058460275534192779),(1667,1139544862318485692),(1669,9187239745015581425809),(1670,129206173778058),(1671,8892389092256384262289),(1672,120408805367922),(1677,1049459124130234482),(1679,6912663594),(1680,139100771754098),(1683,9335038907277064642675),(1684,981902378457514098),(1687,136903493353653),(1688,1139547611030405333),(1692,129758144184492),(1693,990912327095312498),(1695,626472622171535567917967384691),(1696,1121528264047370354),(1701,13208413748962376736809),(1703,515045622238861879591110434838),(1706,9187293788211378331784),(1710,9335169526510470668403),(1712,9335174026808475754610),(1713,9298244509318241714379),(1717,126456320933902),(1718,113808983597131),(1722,1058460275534078091),(1724,9187537010630480781426),(1725,21476384800),(1727,136905372278937),(1728,136904701190297),(1731,1067467474789310662),(1732,139104932741234),(1733,508963938672181280),(1734,936862535436583047),(1735,1058466322847948881),(1736,12618090910408166268950),(1738,1135041810433212531),(1743,175930249314333),(1744,139104932528309),(1745,1139547610493132953),(1746,1139531116543623282),(1747,116009685147786),(1748,118211392749703),(1749,1751958532116537354),(1750,262473513392650549699564290058),(1751,6973711533054328791094),(1758,517964540790104090),(1760,14020966716625668972576),(1762,819754099772031030),(1767,7637771781922016583734),(1769,8080637785666051260531),(1771,10551947455322220896270),(1772,139103993299117),(1774,1139547609687761010),(1776,463901000336613398),(1777,113262181203983),(1778,27649343520),(1784,136905372786854),(1787,1049465171377447046),(1790,15772262570),(1791,12617969311018801094687),(1792,113260302041103),(1793,11807033228536776048672),(1794,56628540162062),(1795,15503908999),(1796,12765664862997775466522),(1797,132506923262125),(1800,995415378779332754),(1801,9335137963375833579550),(1802,139103993028781),(1805,9150638968851158327395),(1806,508966137695428640),(1810,8634112154473641828406),(1811,1139531664151781490),(1812,8855491084563197567006),(1813,7933045807683017572498),(1814,8080367507011749019670),(1815,1504313883555913798),(1817,130304208887976),(1821,1657391190910009447),(1822,132506654941353),(1823,8892141388778314014750),(1825,995415378242396298),(1826,6174670880),(1827,7416419864085382987911),(1828,139104932405362),(1829,1139543212648169641),(1831,990912328639144093),(1832,9150287688078612226075),(1836,1135026963468754974),(1838,936862535234707471),(1839,13208337187767973437495),(1840,1121525513388884082),(1841,11437526324480443850790),(1844,9298276032309361516649),(1845,1135039063264690346),(1847,1139527816330846322),(1848,1116991675178483832),(1849,8671005660219421343883),(1853,65889777709046191922167814),(1855,121510330515570),(1856,9150404784419448447030),(1858,136901345615986),(1859,32989040082969),(1860,1139531115805499549),(1861,34563579159943353538542336342077063198),(1862,1058466323049701515),(1863,517973337956999210),(1865,1058466322848489614),(1867,1288047087694594065),(1869,927840490828922958),(1870,1035941176207327271),(1871,1121528813870039208),(1876,963872585443115031),(1877,8486186851288941322263),(1878,1504245711217672223),(1879,1117019163639873575),(1880,1085495067438088337),(1882,1117012560395837527),(1884,11437373169657520111647),(1890,355805263430934550),(1893,171154380106678289),(1896,9187406391946964574286),(1898,8634112156672664846374),(1899,1360250921812328486),(1903,68727060914255),(1905,7464223873909382567510261274869794),(1906,1040445877024596103),(1907,113812741693455),(1908,113813010571345),(1909,129206173786251),(1910,1058466322915647623),(1911,9298240006262598221958),(1912,12470512453119216607250),(1913,1121530463808970936),(1914,616566986015657720641381187614),(1915,1085496717511073962),(1916,108207494967665988297711720),(1919,11807051246232075632672),(1921,9150666051473898553478),(1923,491552),(1924,1612416773058781222),(1925,1396182408629731369),(1926,767614100285683726121861111835),(1927,1135033560404377661),(1928,990463861641951598581708652594),(1932,950361788171845811),(1934,8117409652433872838689),(1936,1139543211641364653),(1938,129206173704365),(1939,9298140884735168348190),(1940,12027736552154121953286),(1941,139104060121269),(1942,111829881547431942942285874),(1944,1515552),(1945,1548320),(1947,1085494517279621265),(1948,66497856761726133561598092),(1949,936862535235256395),(1950,23690944544),(1952,16712007737),(1953,102266662354989),(1954,487304290122605574901487157182466651111458),(1956,1116992773615460380),(1957,1135043460169924701),(1959,1085494517682217105),(1961,113813212414094),(1962,117660227412057),(1963,936862535503691847),(1964,175925551767584),(1965,1585333595462623264),(1966,1135020366264647741),(1967,13208332681419566997559),(1969,136902688047273),(1970,1121528813870096557),(1973,1121528812259319953),(1974,1585333595127021600),(1975,127558851551271),(1976,3691249689),(1977,139100905865373),(1979,139104932503705),(1980,8855256872091256086551),(1983,123616354679158742280585245),(1984,1085481323139833991),(1987,1116992772810154000),(1988,9150404802557564420126),(1989,819742001720664094),(1998,123617277286604795088936994),(2000,8043600154838469697559),(2001,391843957598109727),(2004,76472675437228434505547921),(2007,9297978718315480530976),(2013,1085481323140030609),(2017,1693419987324821559),(2021,1117005969499996217),(2022,9150404814659709632569),(2025,66498779238544706291048588),(2026,9187311809207024689182),(2028,131951999451169),(2032,936862535504150543),(2033,1116992773749678110),(2034,8671010166567827783815),(2035,1117024661197946937),(2036,1121528813870047385),(2041,13208386729564038815799),(2042,10604445729),(2044,1135043456009175133),(2045,1135020366264770638),(2046,1135024764043100249),(2048,9298240005716868702286),(2052,1139543212647989420),(2053,1058472370632253579),(2054,9298240006267497693338),(2058,64986551913254707258335368),(2061,1135026966689980494),(2063,1058456972905496710),(2064,1080981568514555993),(2065,117660227666009),(2068,136353804664921),(2069,413),(2072,12483493921),(2075,1080977170870697999),(2076,70730204155700334916419614),(2077,6912663566),(2078,138550948626493),(2081,10604478497),(2082,113260301500449),(2083,1139531116342124698),(2084,126454441230369),(2085,711649014735487009),(2086,119857371365409),(2088,128653464518689),(2090,12618036865563303231567),(2091,203417369329699),(2094,6174736416),(2100,129206173728936),(2104,8486322015906839584791),(2107,16926990787607296603275286),(2109,508966138500546592),(2112,1080977170870444062),(2117,1035927979517337616),(2119,1117005969499996192),(2120,1085469776858718353),(2122,1612345298024603689),(2126,1053968769125081187),(2127,66526292607008),(2128,3948067150369521065998),(2129,85214298890254),(2131,108203325485551235583762487),(2132,50583440949277),(2133,563016479982411856),(2134,5903674260600472608903),(2136,1080950781652107279),(2139,1058459725644382346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2140858af311b1 0x24815875f120e 0x8960f3845a8217 0x8c605581a90095) (w 0x160a7810b0009 0x2e1a093c12701bd 0x13f42348a770352 0x49e0938b54854b)) (q (w 0x1eba17acbc71ed9 0x126c26e8c7d0b7e 0x1b8426087930ff2 0x8ac28e851f0006) (w 0x20bc240845907d6 0x68c74b8de30106 0x40ac40088ab11f6 0x6b400c807b0f52))) (q (q (w 0x23fc487885d0dee 0x241c12d83f885ef 0xd460cb88f68667 0x240c47f88fb0666) (w 0xefc48388f905ee 0x244838005010a 0x87c1d9829a85ef 0x2cda10fcb2b03ce)) (q (w 0xcce30a8a1307be 0x22b43428d8d0535 0x11642938d110cc2 0x378c41780010902) (w 0x6b403d81a31d2e 0xe3e0d18de286cb 0x12ac06c82631159 0x240c1c783510002)))) (q (q (q (w 0x217437b81ad06ca 0x241c48488ff0216 0xbdc002800911f6 0x328c59b40d9810a) (w 0x98c08e410b8c2a 0x98e68880010956 0xd46334840503e9 0x3d4042821d11b1)) (q (w 0xbdc06c8005121e 0x366243810a800b 0x3db4299845f0881 0x4c377421d9eb6) (w 0x55c3d880df02ba 0x22ac47c902b02b2 0x96c47a415d91f6 0x241c4a0815d04b7))) (q (q (w 0x2412d8009000a 0x23e20aec287120e 0x96e81587b1064a 0x96a143c3531e0d) (w 0x10a0aec00502ba 0x49c483425b8a72 0x38b40d48236824f 0x1b7c45588fb2052)) (q (w 0x24da17bc8f7029e 0x15406381051b3e 0x1d7c28882310096 0x49c17b404ba056) (w 0x416004808502ba 0x49e04186e10791 0x645aa88f701fe 0x41448781ad01ea))))) (q (q (q (q (w 0x214002885d0dee 0x241c45588fb02ba 0x21408a815c820b 0x8542b5415d820a) (w 0x1f9c3798353019a 0x23dc083881b1732 0x23ec042800502ba 0x2447f89071156)) (q (w 0x160828c9b11b2 0x140ae86cf11ed 0xe02002c10511b2 0x12ac06c40098766) (w 0x3665948070810b 0x4160d5814f02e1 0x120aec3f10155 0x11548254005839e))) (q (q (w 0x85645a8b8482e3 0x284c356868b0641 0x14ac16c87f08463 0x143c10a42d98502) (w 0x3a7a10ac5cd1246 0xa0429587f119e2 0x329c19042f78b9a 0x2b7441b42f785ee)) (q (w 0xd963458070864b 0x5ce37c8173046d 0xe06481846911e9 0xe3e484829911f1) (w 0x22c0c443b98702 0x6261d58eac8117 0xc9e1938bcd14a9 0xeae1c3825b125d)))) (q (q (q (w 0x24245d38ef116e5 0x13921dfc4d9070e 0x23dc1d38107129a 0xc3778793077e) (w 0x8ac31283830116 0xfc43d886f70f3a 0x2364480902b10ba 0x23ec45588ff11ea)) (q (w 0x4ac602852c8007 0xe0e0b986de8117 0x2bdc804827508f5 0x27e45ae427595fe) (w 0x40ac3f1855e877f 0xf262e980708783 0x13bc279849f0e35 0x88e11185de879f))) (q (q (w 0x1fbc2c28ee71375 0x4164d9810487bf 0x4121f0c6810d61 0x416204821d09fa) (w 0x173c208ce3d1999 0x4ac60289d8882b 0x321c6c38bf6883b 0x11bc47e44218902)) (q (w 0x10be1f589ee885b 0x9221d5c3ab123d 0x14240b6424983de 0x1c40be83ca82db) (w 0x2520bece9315da 0xeba04ac48b0a66 0x41c08180fd0da6 0xa8c15088f28863)))))) (q (q (q (q (q (w 0x1bcc2c282f30112 0xb0449d44419036 0xfbc24685028893 0x180c5c68539172e) (w 0x21743d4902b0fc6 0xd1c1d688f287df 0x11562de82a30542 0x86477c82f31daa)) (q (w 0x240446c88ff11f6 0x118e40d87c70de6 0x22ac47a800304f9 0x41c47b811511f2) (w 0x1124178400391b2 0x13410c808905e6 0x9f60d4903a822b 0x1c41d980a301b1))) (q (q (w 0x3665ca8b2b0147 0x1d4c0d58115035d 0x74447a43b38e3a 0x1c120e8c8ff11f2) (w 0x64048c0910dca 0x11c602680c70893 0x2dca23dc4d10cc9 0x31cc5ad447f8926)) (q (w 0x10ee25d843b0c2a 0x3914530845f0649 0x1244d24487a0ba 0x13dc2348c65074e) (w 0x404265404989f6 0x11945d38b730212 0x23d41c7890903a2 0x124c82b885d0f3a)))) (q (q (q (w 0x374a246c81b0fea 0x123e0058177081e 0x232a248d0811e4d 0x12b4229449b895a) (w 0x1260248b6a88a7 0x362208fcba7023d 0xb8224fca711e32 0x1fd432e848b1772)) (q (w 0x3c61044a39036 0x12e62eb8070895b 0x9e06080271bed 0xe1204ec09d1ce5) (w 0xd9435843858926 0x1122260c5d30977 0x77c20944cb80a2 0xea0efcd0d15f6))) (q (q (w 0x135627f84cd806e 0x160425684790ae5 0x29d43cb8a1f0e42 0x16e43548801100e) (w 0x13ae002888c88f3 0x12b447f85e51205 0x13c6483830f0c92 0x3db217dc2fb0ec5)) (q (w 0x42a06bc4fd01ae 0x2d6404284ab0642 0x14cc48c40858c2a 0x19ac2db8b011426) (w 0x13e627e88031382 0x13c2199c33308b5 0xd4c66f450384ea 0x280c17880c90dd6))))) (q (q (q (q (w 0x1d4c285c5c10cee 0x1b7c4e087c91006 0x22ac47d88ff0432 0x13f42818909061e) (w 0x140e4838bd9095a 0x28a286c87f05d9 0x3a1434e450f9a62 0x342c5b845139ac2)) (q (w 0x22448a413b8276 0x147e17183728a2f 0x149e6298d3100e1 0x40ec4f5804f026d) (w 0x2d7416388ab11fe 0x196209bcf071eb2 0x10ca294c5970b22 0x7ac13682590192))) (q (q (w 0xbb4178804f0032 0x10ce10c903b13d6 0x53229ac37711fe 0x2d042fd414d86b2) (w 0x23fc1acc9eb04a6 0x1d7c2f38535060a 0x1d4c37c902b0fc6 0x14d648185030dbe)) (q (w 0x23d22a0c43306ed 0x23ec09b45439ebe 0x1b7c37c902b0ebe 0x196c2db8cbc826f) (w 0x13bc1d0848b0b52 0x1d4c17980f509e6 0x151640d87c70dbe 0x118225ec4bd0f41)))) (q (q (q (w 0x30b401144618812 0xea254c4090952 0x179c09b45458a8a 0x1b2a2a5c58f026f) (w 0x44e04e88ad0226 0x2c7c297807b0129 0xea04ac4090eba 0x155e07a810716aa)) (q (w 0x24417680c905e1 0x22b40898013060a 0xa2c147810d009e 0x77410c882f15aa) (w 0x22ac47f9031017e 0x1b7c3a986f9037e 0x152c04e843d0346 0x25204ec137001e))) (q (q (w 0x1dfa089c813029e 0x3ec088454b89f6 0xb8c01d88532046 0xf8425c86b481f7) (w 0x242423f88f88973 0x1566240855c88ff 0x156e6738c2900e1 0x41545ae84f7038d)) (q (w 0x23404384651186 0x2ac72f82ab1316 0x23fc47a8909074e 0x1ec431888ab11f6) (w 0x21743ce87892056 0x34341f5881b0f8e 0x1eb42ad803b091e 0x9d404e850305c6))))))) (q (q (q (q (q (q (w 0x12f20e3c51f0a6a 0x2eec81e84b31d0e 0xec4178ce70052 0x12345d3846b08ca) (w 0x23e4484838f0556 0x1a6c17188fb11ea 0x147c0e3902b0f62 0x14d413a8503013a)) (q (w 0x113403d810c838f 0x343485683eb115a 0x20bc24783a702ca 0x163c47f80bf11ea) (w 0x1e24256800f037e 0x27442181dd10ba 0x56c6de42ab838e 0x14e41f981090202))) (q (q (w 0x23e4484847f03a2 0x73c15588ab11ea 0x12b442e879d03ae 0x14d404e8275038e) (w 0xf8430b8388838f 0x23fa0e8c8330972 0xc8432642758a86 0x2941fd86812122)) (q (w 0x77472f882f0b6e 0x1f1c29a88ff11ea 0x12b417185031036 0x27604e81c7026e) (w 0x1a042528e7f09ad 0x2bcc51080d6826f 0x13e43e488a481af 0x36f447c41c789fa)))) (q (q (q (w 0x23d42be84711016 0x9b45df863b051a 0xb2c2e2875904e2 0x27043f186f901d2) (w 0x1b7c40d8cdf1006 0x1f240ee81d72056 0x22ac47d89032052 0x12b4007809d088e)) (q (w 0xaae483830f0c92 0x326c81484f90281 0xb8c256800f120e 0x1e6a0a0c6490556) (w 0xaae703805909da 0x1b7c40187530a19 0x83c2db85ae8713 0x33321c4c3891382))) (q (q (w 0x9062b885af0482 0xb5c55d823f0bbd 0x13f41c4414b8296 0x504324830f095a) (w 0xfe20a0c907013a 0x1ad211fc09d006e 0x2d7418282d78982 0x1ac21c4c09d0282)) (q (w 0x186c1c4438f9e62 0xd9450843899a72 0x33342fd84290ba6 0x80430e8dd920d2) (w 0xb8c1c48365840e 0x36821c4c141013a 0x18dc48143f39e56 0x18045e48ccd0b6e))))) (q (q (q (q (w 0xb8c81587e31a72 0xb8c1b28141013a 0x8521b2c09d0282 0x284c11886ad178a) (w 0xe2400783650b9a 0x34e210ac09d0282 0xd9610a82318c5e 0x22c2298aeb03e1)) (q (w 0x16b44fe80330256 0xd942e68df1083a 0xce04e82150282 0x1eb42018cd92019) (w 0xf02019c2150066 0x22ac48188f50702 0x223411f818c8117 0x2742cf82e311f2))) (q (q (w 0x434456418d887a 0x340459e882f15aa 0x40f422f847510a6 0x2d747838299061a) (w 0x274481890911f2 0x6340d1843d042a 0x117407a8014831b 0x11fc0a783eb037a)) (q (w 0x14e42498ad51b7a 0x10f448488f903ba 0x6f60d184ad037e 0x63610a818d0b1e) (w 0x8fe0c682150771 0x1f4476b82110b91 0x13ec4a687710e6a 0x160436e83ed0c1a)))) (q (q (q (w 0x11fc29c8bbf19c2 0x242447c88f50702 0x3c25686511206 0x1f8c37c87f5047e) (w 0x40ac36f881b0f62 0x2742cf85e7031a 0xcc10a81410d36 0x1c046c08640847f)) (q (w 0xdc019821501f6 0x3ee04e8141047e 0x1c046c0832b0fe1 0xe2610a890886cb) (w 0x2b74380864110a5 0xd3c1a9845f0dfa 0x23d429c899f1c8a 0xe2445588fb11f2))) (q (q (w 0xcc0a0809d01f6 0xd948184033847e 0x50404e823f0066 0x3ee405818c8067) (w 0x14e42b78f3d0e01 0x85420e890911f2 0x50407d828108be 0x22a07dc033013a)) (q (w 0x50407d859f0d36 0x3cc4779423f813a 0x331c1498c8b0d2e 0x50407d823f0502) (w 0xcc1038215013a 0x118456a8e9281f7 0x2fc0ee81cf16ce 0x2a3211fc0fb087a)))))) (q (q (q (q (q (w 0x1b7403a82b90b6e 0x123c0b2882f215a 0x163c81880bf03ba 0x3c0df89030702) (w 0x3ec01982150282 0x26c479242b9847e 0xa046638c0d0526 0x50411f82b90713)) (q (w 0x8fe0198215013a 0x4ac17f8fd30e19 0x3d940f3848104fe 0x5040c68281198e) (w 0x6fc0198215013a 0x333207dc23f01f6 0x240c1c0863d0b6e 0x274171902b0fc6))) (q (q (w 0xe2407d80330402 0x2740a0803301f6 0x2ff43ba4033842a 0x13dc27d830b08de) (w 0x3cc5ae82991e0e 0x242447c80370076 0xb2445588fb1206 0x50401988810952)) (q (w 0x3982079c2e3013a 0x932056c0a5015a 0x27401985e701e6 0xcc2f3824d07f2) (w 0x241477140f3813a 0xc2c23987e309ee 0x40ac5d3834f06a6 0x23e47838b5d0532)))) (q (q (q (w 0x167c45589031212 0x50401988810d36 0xaac01d82e3013a 0x2740a088810952) (w 0x22c079803305c6 0x2740a0869b0b3e 0xdfc85b807081e7 0xe6411840fb8016)) (q (w 0x34a415b84b5040e 0x12a466d80fb1532 0x5dc806418d9102 0x8041184177881e) (w 0x100c03885d3199a 0x220422781771a1a 0xe641038be682ef 0x2a6469484b5056e))) (q (q (w 0x1c00581de842b 0x5dc1b941df842a 0x3cc007818d03be 0xb8c04e81411102) (w 0xf7419240f38066 0x16b4018868100e2 0x3cc2e683fb014a 0xb8c04e81410066)) (q (w 0xce1ca823a8063 0x3c4204ec27312d9 0x3ce47987230546 0xa3c145826d0036) (w 0x16e42de837b060e 0x24044818b5d0432 0x23ec47f909d1df2 0x40ac3af82e31156))))) (q (q (q (q (w 0x1fd43e386df0df2 0x50635c80311036 0x23cc32e82c5137d 0x424080828b09be) (w 0x118c10c8ae70b7a 0x427477c89011206 0x1be417188fb11fe 0x206c3fa87c70dbe)) (q (w 0x5060a084ad0062 0x117c03d845711e9 0xa3c1d083eb088a 0x8645738b81165a) (w 0x427448089031212 0x1be481587e311fe 0x1f5c40d87c70dbe 0x5060a080311032))) (q (q (w 0x5de69380dd0259 0x1bc20c6c1eb0395 0x25347bb8d811e86 0xec69388f9022e) (w 0x167c045843d0f8a 0xb5c20c88fb1156 0x1d7c1be8c9b060a 0xd4c771408ba056)) (q (w 0x22c48481178c06 0x2f645f5830710a6 0x240c7ac837d1e0e 0x167c17188ab1202) (w 0x40ac3f1875f0282 0x28dc096408b8062 0x39c25b412d81ba 0x1554823819b099e)))) (q (q (q (w 0x17cc5df84ca8397 0x1d644798607051a 0x171433881090202 0x3f0c1bb86a701d2) (w 0xb8c4838c9b2052 0x20043f1875f1036 0x1f5c36f86f92056 0xc448088fb1032)) (q (w 0xb41f888f483bf 0x59404b88f91c12 0x25e480814f1466 0x124c62a8cdb11e9) (w 0x3ea447c85330292 0x36047b98a550396 0x20bc0ef80971eee 0x2fc0d181d703ba))) (q (q (w 0x21743d4858f2062 0x1ae4256800f037e 0x50448180311202 0x1b7c37c818d0116) (w 0x43400081f083bf 0x26c59e81bd0b5e 0x2fc0ee8961105e 0x22c0a0858f2062)) (q (w 0x18dc2db8b2d08be 0x24040ef89090c06 0x240c018902b0fc6 0x127c16788348117) (w 0x22c01882e314e2 0x41742638678821b 0x82456041419536 0x1bd43b38601143e)))))))) (q (q (q (q (q (q (q (w 0x180470e41bd86f6 0xd2c33e8ced0a66 0xefc32441bd837a 0x3f448a41df8116) (w 0xd4c3f18ee283e3 0x2d74783902b060e 0x23f482e420997b2 0x11bc185880f12fa)) (q (w 0x2d74783902b08e6 0x8563018bd90fd2 0x22ac04581df1212 0x240c018890111f6) (w 0xbb4064844883bf 0x15f450d837505e2 0x242412b8b2d1dbe 0x13c481d8347021a))) (q (q (w 0x240c45588ff0432 0x40ac3f181dd0346 0x24042c786df0ea6 0x18aa086c1df0062) (w 0xd2c35c875904d6 0x8ee23786748463 0x8c448486030fd2 0x200c2e2866b0596)) (q (w 0x326c8148fc319be 0x23ec45582e3120e 0x20040eb8903001e 0x12b401889012056) (w 0x174c53d423f83be 0x1abc7b9867d0292 0x3d40f041498cfe 0x2cf41d08a3309ca)))) (q (q (q (w 0x1fa422f857f1262 0x8fc0a4890912c2 0x20bc42e879d021a 0x163c81880bf03ba) (w 0x12b401889010116 0x24c2045c90303be 0x9e7588481004e 0x2ea086c3b500e1)) (q (w 0x26c01340bb89fa 0x9d42ac882e804f 0x23fc84e81dd15ce 0xc4256808b0137) (w 0x77e47983468293 0xbc416280c90212 0x86440185c11406 0x23ec47f90291f86))) (q (q (w 0x1d4c8158801061e 0x12b4007823f8dbe 0x9360188649005e 0x78457d8411078d) (w 0x3a404b80f5215a 0x25e045803105c6 0xb8c7a7833105dd 0x3cdc5e740e98116)) (q (w 0x3332074c0e90116 0x16dc04b80e9052a 0x40a40ee8fc3105e 0x147c1719031017e) (w 0x206c256800f037e 0x40ac400885d0f52 0x25e324824d0116 0xcc47a78e271ce1))))) (q (q (q (q (w 0x25e04b890681d3 0x29c424f82cd0e51 0x93612a89ea83c3 0x22c318909d10ad) (w 0x23ec455869b0d72 0x93440d87f50f8e 0x23fc04b86df0df2 0xb8c0f080311202)) (q (w 0x2f2474f4273812e 0x22c171827304eb 0xb8c13a4273812e 0x163a13fc08b012e) (w 0x9cc40d87c70292 0x9fc04b82e303c2 0x5265798906812f 0xc1c0f0c30b1e89))) (q (q (w 0x23fc10c824d16ba 0x22ac47d8901213a 0x1b7c37c808b0c62 0x1a6c018881b0f8e) (w 0x26c2c742738c92 0x1f1c13984ad0116 0x295204dc0311036 0x214c6128e85194a)) (q (w 0x41c07b8f6b0076 0xecc41780f50006 0x22c171800512de 0x22ac01886df0136) (w 0x358a001c8ff11f6 0x89422c83a119fa 0xa401d400583ce 0x2564040894d105e)))) (q (q (q (w 0x35ac03d800511ea 0x12e420c8f07207a 0xc446814907c2 0x1ec43af808b05c6) (w 0xc1440d87c72056 0x2d74183830b0de2 0x26c47d89090432 0x25c36f86f9049a)) (q (w 0x22ac018890111fe 0x1d7c57989868007 0x2fb40944029a056 0x8fc483408183ce) (w 0xc401784ad001e 0x3a1484841298006 0xc00781bf004e 0x14ba013c09b0116))) (q (q (w 0x594190862d1ac6 0x32c0ad414981e2 0x14e43c682a918aa 0x2342db814911f2) (w 0x23d48508e5f010e 0x7740eb882f004e 0x163c81880bf039e 0x22ac47d88ff1212)) (q (w 0x21743d4809b0116 0x12b404b881b0f8e 0x4a40018031005e 0x9e07880808007) (w 0x183a04dc211068d 0x8445d6412997fa 0x1afc64683d70252 0x1d4c37c816519be)))))) (q (q (q (q (q (w 0xc3c3538fc30dbe 0x33320a4d02b1002 0xf5c66f8129045e 0x16dc0a488f92156) (w 0x163c05f8f551f86 0xb8c45588fb1212 0x2004001859f0c62 0x6fc04b808b2056)) (q (w 0xc3c32484ad001e 0x22f404540bf920e 0x2fc1718003012e 0xc646c80038062) (w 0x10b2045c0110815 0x14e414c8ba7172e 0x23fc48488f90c06 0x1f8c47d89011206))) (q (q (w 0xca04bd02b101e 0x34bc03840338732 0x2a8403840bf99ce 0x63c06f414999ce) (w 0x40ac3f180e481bf 0x13aa0b2cf0716ba 0x23b2018c03106e2 0x38c45e418f88be)) (q (w 0x1b8425f8754847f 0x22b41f580c516e6 0xf5422f8d7508b2 0x23ec4558ba70532) (w 0x43c0f188a084e7 0x22b40e483eb10a6 0x149c80588f70dc6 0x20c4d082731212)))) (q (q (q (w 0x29e4417807b0112 0x206446282d5183a 0x23e45ae902b060a 0x22ac47d8903111a) (w 0x202c0188373004a 0x9fe1df8030821f 0x23e451586ff02f9 0x22404189a104e6)) (q (w 0x3074417903d00f6 0x40ac4628f0705aa 0x22ac0188373004a 0x2424481888d11f6) (w 0x282087c10f04fe 0x8c06e8e9308a2 0x48a011c0010812 0xb5442780890352))) (q (q (w 0x22ac47d888d11f2 0x179c01b88f7087a 0x286405810f0b3e 0x103401b81f51a51) (w 0x336c5e680fb20d2 0x43c050880b1796 0x163c0188373004a 0x1d0c3fd84c28143)) (q (w 0x3ee0448083123a 0x3c1c16a87f3058e 0x2d7445680c51032 0xc45588fb213a) (w 0xc401280a10d36 0x223435c800106e6 0x31404488f2821f 0x22b416a909514c6))))) (q (q (q (q (w 0x240447f909d1212 0xb1c40d87c711f6 0x1be40c68b5d1e0e 0x284087888d0dbe) (w 0xdcc0188025027a 0x32432e410f8002 0xb1c07d80b10932 0x206478382d50fe6)) (q (w 0x223484e8b5d11f2 0x1a6c00188ab11f6 0x48e08780a10062 0x11bc0fc86730ee1) (w 0x14e412a89d1172e 0x2cb478382c7212a 0x2d7447c8a630c06 0x240448188ff213a))) (q (q (w 0x1be43e3818d11f6 0x1b7c40d81230fc6 0x43e08780a12056 0x940008d111159) (w 0xefc04b41238062 0x25e09180310d36 0x2994091c8fd09c1 0x1f94239846f143e)) (q (w 0x4f631b8d8b0fda 0x1ec44078c1d0245 0x28404b83728247 0xb1c08b4097821e) (w 0x51c0d4884e821f 0x43c484817711f2 0x2d74041803711ee 0x2404481837b05aa)))) (q (q (q (w 0x167c34d843d11f6 0x63481587e30ebe 0xc466d86df0df2 0x43c1df8908822f) (w 0x2404481837b16ba 0x1f8c3af859f0d36 0x1b7c37c818d2056 0x28404b81170062)) (q (w 0x28670889e8812f 0x22340e780971119 0x1e466a8148812f 0x2ef41f5847e822f) (w 0x1a54456811711ee 0x231422f882f19ce 0x23ec47c89090532 0x202c1b980251156))) (q (q (w 0x45e018809700f2 0x10f40188323012d 0x52603d8172828f 0x2314417848119d6) (w 0x22ac47d88ff213a 0x1f1c36f8147012e 0x2c6a0bec1171036 0x1e3c3b584bf0ce6)) (q (w 0x14e41ea841b08ee 0x23e44628299174e 0x23ec480909d1212 0x20643eb843d1156) (w 0x45c0be80970c62 0x52422c4117828e 0x231441784811ac6 0x5f645588fb0dbe))))))) (q (q (q (q (q (q (w 0xac20e80310b9a 0x7d60188097022e 0x23dc75490230221 0xdcc01581f51fd2) (w 0xc404b8117006e 0xc9c84886fa8223 0xdcc462882f179a 0x23ec4558031012e)) (q (w 0x98c01341178222 0x128417c84ee804f 0x1a046fb86b100ae 0x29548488ca50842) (w 0x5f446285d9105e 0x23ec4558bcd004a 0xdcc04b8147004e 0x33bc08b81110062))) (q (q (w 0x1162012c031012e 0x9444640279ac6 0x2a5c46c40258b1e 0x94001c1a30006) (w 0xa3c7b7844a804b 0x224423482dc8063 0xa644704057913e 0x23441e0409791e2)) (q (w 0xfe2088c4690652 0x962c7888d004a 0x9208bc2691521 0x29847d740038006) (w 0x2860508d88804b 0x51e4b88a63130d 0x25ec4bb8ad9162d 0x40ac40088e912f2)))) (q (q (q (w 0x51e0a3897e82fb 0x7044b6842f1ba5 0xab400141a38006 0x7d61ae80028383) (w 0xa131c35b0005 0x984001425d84ba 0x9a64c2800284c3 0xa0bdc17b0005)) (q (w 0x5bc001417982f2 0x9ce19f800282df 0xa0b5c16b0005 0xd24001416782ce) (w 0xaa61b1800284ff 0xa155c36d0005 0xd0c00142ad86de 0xae61a28002856f))) (q (q (w 0xa162c3370005 0xad400142c98672 0xb361b08002856b 0xa167c35f0005) (w 0x30dc00142dd8682 0xbbe64c800285c7 0xa17cc6670005 0x2c3400142ff9b5e)) (q (w 0xc9e3dd8002864b 0xa198cc6d0005 0x393c001433798fe 0xcfe74680028673) (w 0xa1a0cd210005 0x343c00143439a76 0xd267758002868b 0xa1adc46d0005))))) (q (q (q (q (w 0x3c74001433b8676 0xd7e70a800286bb 0xa1b0ce0b0005 0x3c8400143639856) (w 0x58e0b1800286db 0xa1b7c9a30005 0x3a2400143719612 0xdfe43b800286e7)) (q (w 0xa092c1250005 0x16c001438199e6 0xdcc2aa84228007 0x389432e405b8552) (w 0xdce07e80c90196 0x7545618baf0ec1 0x13f423c41d58956 0x226c45190811fc6))) (q (q (w 0xe2644f88871122 0x9ce13985230cf9 0x75434c8b310809 0x7565618cc30956) (w 0x38944788e810cad 0xf0670d89708773 0xf1e4738a6311e1 0x8d204bcbc7012d)) (q (w 0x8d649a84310f9e 0x21bc4708a6110f9 0x165c2ca89d087bb 0x3b627e80ec87db) (w 0x5ae0b5816703fd 0x1624013899508b5 0x24b47e580ba87f3 0x23a41e388ea87f7)))) (q (q (q (w 0x22945be886a878f 0x3622202c8a31f16 0x1782139ca7104e6 0x64487424f849e) (w 0x102e42e86f7035a 0x3ad4530849300d5 0x21743ce803b187a 0xde6523837880d7)) (q (w 0x21bc53085491431 0x21ba208c8ef11e2 0x23c446e88e11372 0x7fa20dc88b11d2) (w 0x3fca0bdc17902f6 0x23c44b9897b1cd2 0x1d74069814883ff 0x1b7c49e82210fc6))) (q (q (w 0x5944734149a056 0x2d740698eaf061e 0x40ac3f1828b031a 0x94c211c81d1476) (w 0x10b626285e70d72 0x28ec12989eb2091 0x10b621681a1103a 0x227c1cd8fe71d71)) (q (w 0x33d413d8cf6885f 0x1a3a13dc42d0592 0x10b6145828d13d6 0x20741108a3b0342) (w 0x2c40da44478952 0x247429e836a8897 0x7e4041866d0f06 0xa347578abf0de2)))))) (q (q (q (q (q (w 0xa2c1a9834f01a6 0x1f8c783818d0846 0x131440e8a3b2056 0xdae49e8221087a) (w 0x226c83881a50039 0xa344f58eaf157e 0x12b440e8a3b0516 0x1fcc00786510342)) (q (w 0x111c1b5801d9032 0x179c12e822d045e 0x2f641e3436b84a6 0x41220a3c17d028e) (w 0x5f40d181ff14c6 0x51c007881d13a6 0x94c1b58147003a 0x524262401d84f6))) (q (q (w 0x68e13e81ac8293 0x179c35c84230989 0x68e0d1858484f7 0xb5416382890a2d) (w 0x314117852916ba 0xc1af829f0376 0x7ac783834b04fe 0x24f43f98a3b04f6)) (q (w 0x9ee00e8819103a 0x7e41b5c2390c6d 0x33d4211c26b0c02 0x20c06286ed19ee) (w 0x34c16a80030112 0x2d740c6834b058e 0x28ec81587e31e0e 0x9ec49e84c5103a)))) (q (q (q (w 0x3e2c2a0427b803a 0x1bcc0e7889b1146 0x207440d875f1476 0x228a223c1a12056) (w 0x111c0e7889b214e 0x206c4e986f3085e 0x9ec25681a1103a 0x17ec2118e6a84f7)) (q (w 0xdac479442381a6 0x5f40a381ff0c06 0x224062891d0846 0xb1c06982370006) (w 0x3c1c5ae818d0696 0x24f43f18a3b13a6 0x74815881d0dbe 0x9fa00ec4c504f6))) (q (q (w 0x3f8c49941ff853e 0x12b40d0842f039e 0x206c40086f3003a 0xea00ec27b2056) (w 0x2e543ae850f02be 0x245213dc9eb085a 0xa241b5c003018a 0x3d6413d842384a6)) (q (w 0xb1c1a5875f003a 0x1ec0cf8f0716ba 0x63436f82370112 0x1f8c069881d1476) (w 0x334c07d427ba056 0x1f8c31b83690b46 0x207451d828b2056 0x22fc07f882086d3))))) (q (q (q (q (w 0xa2c1b4827103f2 0x2d74163881d1476 0x1b7c11b80831e0e 0x108c81587e301a6) (w 0x23846e2803b045e 0x2e543ae835f0a4e 0x22413d88e711ba 0x1a6c0cf823700f6)) (q (w 0x1bdc36f86b9003a 0x20643f9885d0f3a 0xd2c40e8a3b031a 0x34c7838b5d058e) (w 0x3b5a13dd02b0fc6 0x113613683698e5e 0x222c10c89eb1eb2 0x1d7c2f3827b1136))) (q (q (w 0xb1c40e8a3b031a 0x1f8c0698f0716ba 0x181c225427ba056 0x19ac31b89470cb2) (w 0x143c35885b7146e 0x2d7416383050d6a 0x8dc04180891e0e 0x207451d818d0dbe)) (q (w 0x112e81587e301a6 0x4b4244804104f1 0xec0af80330002 0x20f400b82e50896) (w 0xa2c216896b10be 0x67c5ae825313d6 0x1b7c11b807b118a 0x34c40e8a3b031a)))) (q (q (q (w 0x1d7c7ac8beb0fc6 0x8640fb4033a056 0x1bb448a87d103f2 0x3d640198003018a) (w 0x20643f9801d0d36 0x2d74163834b0ebe 0x20c044827b1e0e 0x28ec0c686df046e)) (q (w 0x40ac3f180d3103a 0x94c06684a28067 0x2c4001890f11c2 0x23a407d80c506e6) (w 0x1a6c11b80331c4a 0x1fcc36f86b9003a 0x207451d818d1032 0x3c1c5ae82c70696))) (q (q (w 0x9ec81587e301a6 0x94c00d836a8067 0x8644f5903b1eb2 0xcc44d888b113a) (w 0xd2c16380d304f6 0x28ec7838b5d031a 0x40ac40e875f0fc6 0x3ee1af8b708067)) (q (w 0x57e137872f1555 0xc1c137c9151e0d 0x8bc0838eb90162 0x252c293895d0076) (w 0x2245ca875d06be 0x1bcc0d1807b206e 0x207440d86f71476 0x256c464801d10ba))))))))) (q (q (q (q (q (q (q (q (w 0xe6c4b688eb113e 0x93442b42798066 0x20743f98a3b13a6 0x9e404e89751032) (w 0x23244ad88eb12da 0x7434d86b90066 0x251c48581f88067 0x12a4487835304f3)) (q (w 0x27ac216801712e6 0x1d7c7ac8f07068e 0xb540448b5d060e 0x63481587e301a6) (w 0x108c13dc81d1476 0xd2c18382d50112 0x2d740c68f5901a6 0x40ac3f1875f1e0e))) (q (q (w 0x14621b5c81d1476 0x11cc23783eb057a 0x238461782990a72 0x20c66584a91342) (w 0xb54416807b0112 0x229c47188f1118a 0xaf642e87a906d6 0xd3c374804f1b55)) (q (w 0x3d64145828f06a6 0x222c45282191e0e 0xaf444388971136 0x40ac40e875f1476) (w 0x43c4b942bd8bce 0x314001436b92d6 0x27ac211c91504a6 0xc1c044836b0432)))) (q (q (q (w 0x3d6406982370696 0x1b7c7838b5d031a 0x28ec81587e30ebe 0x63c665442d903a) (w 0x2e04144833d00f6 0xf1c47482d5165a 0x238c47388f11c4a 0x20643eb842d114e)) (q (w 0x22420c7d02b0fc6 0x10fc14783eb1fc2 0x2cb45c083a108be 0x229410c8a8f067a) (w 0x63c44d888b113a 0x20743eb87e31476 0x1a6c15e88192056 0xa8418382ec831f))) (q (q (w 0x3c1c1a98ed6857b 0xfac11586e70e62 0x12a44d0894b185e 0x1ec81b80890106) (w 0x21044c085e70346 0x256c44f88c9118a 0x2d72216c81d1476 0x2744ba824d03c2)) (q (w 0x1bcc15e842d03c3 0x206c37b8a3b13a6 0x25b41cd885d103a 0x63c464895b11d6) (w 0xce00e869b0066 0x12b475c830506b1 0x28ec81587e31fb2 0x86440d86f3103a))))) (q (q (q (q (w 0x36c4e7418fa092 0x3ec13f8003007e 0xa2c2a08253060a 0x40ac3af85e7031e) (w 0x206c379881d1476 0x410c1548ff515a2 0x36e0d090490432 0xcf415784551e59)) (q (w 0x194482680db005e 0x412415481cb0432 0x3c0df90431fea 0x1fcc7ec81a1095a) (w 0x15f4364402f9032 0xc2c027815f0c76 0xaf4145828f06ea 0x226c45282190a82))) (q (q (w 0x179c0e78887112e 0x20645328fd90342 0x28ec81587e30ebe 0x36e40d86f3103a) (w 0xe84572845f1cb9 0xcf45968b81051e 0x22744528a8f0432 0xbc06d81cf1136)) (q (w 0x20743eb87e31476 0x68425688192056 0x7600e80331fb2 0x410c7fa82a90395) (w 0x33d2017c00f037e 0x7457b86150592 0x258c1e0880c8067 0x2d747838bd904da)))) (q (q (q (w 0x274c3188d1f03d6 0x3ee40d87f5103a 0x3ec0c7cbd912e1 0x3ccc67a42af8d72) (w 0x5ca164ce8f0c02 0x120422d43598512 0x8dc46e807b087f 0xd642d583a1033e)) (q (w 0x23a44b7882d0592 0x229c47188e71c4a 0x20744e986df055e 0x7fe12981fe846f) (w 0x86416482ed0696 0x228c44e8f8b1f12 0x1bcc11b889b1116 0xce00e80331036))) (q (q (w 0x217a157c19f01c5 0x1bc70942c99afe 0xcc34d82af1116 0x1bdc0d14033803a) (w 0x7bc09341a390ba 0xe842d485ab0b26 0x274c07a80fd09e6 0xbc40448219103a)) (q (w 0x1bcc10c81a3061e 0xc3c75c42af9036 0x206c37982af0076 0xabe01980290432) (w 0x8ac2d582870369 0x116422d83eb0742 0x8bc3ae8481129e 0x39c44968845057a)))))) (q (q (q (q (q (w 0x23c041807d055e 0xa40d1807b0112 0x741b080330432 0x206c379881d13a6) (w 0xabe1ec8128850f 0xc3c368822f1989 0x25c44b989550cda 0x200414388c112a6)) (q (w 0xcc318902b0ebe 0x1a9a143c01d06c2 0x200436886a5055e 0x24f2157c30f0ebe) (w 0x238c0b94287850e 0xfac11543d98dbe 0x1d7424088e108b2 0x1ec0448ccb024e))) (q (q (w 0x23bc462882d07b2 0x229c471888b11e2 0xa1e019801d050e 0x95c12a83c50881) (w 0x25ec2c48d4b068e 0x20744e988d512ce 0x206c37982191cc6 0x49c2c986a48897)) (q (w 0x40ac4008373061e 0x224336881b0fea 0x12044f9444f8346 0xbb40f6844e88a7) (w 0x1bcc225830f05e2 0x24b2225c2191036 0xe8403d808f087e 0x2314573903b108a)))) (q (q (q (w 0x112c4b188d10782 0x63c1e0c81d13a6 0x182402884268897 0x381474782e10036) (w 0x847f182f080a3 0x398c151805111e6 0x8646a58ae70cb2 0x228c44e88a5151e)) (q (w 0x221c44b889b15ae 0x1bcc40e89d30896 0x1db2213c81b0fea 0xb0c40886c5084a) (w 0xcf2212c0d10e86 0x14c212821b0042 0x217437b8585035a 0x206c3fa8659101e))) (q (q (w 0x200440e89d30b4a 0x246c4084021a056 0x20c3a186ef0586 0x169406880210112) (w 0x23bc74088e90cb2 0x222c1dc88f11c4a 0x109c45388e311ce 0x206c40089d30fea)) (q (w 0x74143902b103a 0x41c2a240218066 0x86417682f3060a 0x3ae2029c81b0de6) (w 0x172c1e983af0472 0x34610c8ae70b4e 0x13cc6ca83a119fd 0x3d4083803b09de))))) (q (q (q (q (w 0x12042b3421b8432 0x274c4c1428788be 0xa1c22d42c3903a 0x9ba176c07b0eba) (w 0x1df406885910616 0x18c448e86ef0fa2 0x28ec04180890d36 0xa8415181a3011e)) (q (w 0x274c10d82f100a6 0x86440d86f3103a 0xb22137c05303da 0x20f2164c58501ee) (w 0x23c03e89251ed6 0x9bc4aa82c9075f 0x7401083610066 0xb2681d889a84df))) (q (q (w 0xdec1a3834b0845 0x28ec815875f057a 0x221c40d86f3103a 0x2dc400c822f112e) (w 0x226c164821906c2 0xbc2164c01d04de 0x206c37982c91e82 0x226c5b882190bb2)) (q (w 0x74010836104de 0x20fc22982c284df 0x1f443be80d10b12 0xa8c182891d0dde) (w 0x86c02982f103da 0x20744e9869b0c62 0x1ec10c881b0de6 0x1f4041808f0112)))) (q (q (q (w 0x425447980508593 0xbc417980cd0582 0xcf41e98235121e 0x248445885891fe6) (w 0x20c1648927125e 0x8640d18089011e 0x20744e9869b0c62 0xe3a028c81b0de6)) (q (w 0x3d401d84ef1b2a 0x217437b85850aea 0xf2c24d8416846b 0x2f4003800b07ca) (w 0xa0c71982850006 0x116c013864b0732 0x12041498ca508b2 0x249441e8955115e))) (q (q (w 0x1ec047807d075e 0x26fa005c051046a 0x153c188852d0916 0xfac79381330bde) (w 0x141fc845d08be 0x227440e87d913a6 0x1ec44d8a8f114a 0x120c2ad8f26800b)) (q (w 0xec2f786010c9e 0x2b9471f84450886 0x40ec0028e011122 0x3fcc57385b70742) (w 0x226c44e8a8f0432 0x20744e987d90016 0x74010803304de 0x2e66583d8800b))))))) (q (q (q (q (q (q (w 0x3714462882d1ed6 0x222c47188a706c2 0x14624083f8804f 0xf6403d8ccb16c6) (w 0x20744e9802711d2 0x8400288e71116 0x1aa002c01d0066 0x12043ae845b0742)) (q (w 0x40ec03d808f063a 0x860d0800f15a2 0xe84568843f0639 0x40ec03d808f0586) (w 0x1bcc17883050042 0x68408382191036 0x412400e8005095a 0x42542e54021800a))) (q (q (w 0x18c456c8589061e 0x9c07182c8804f 0x23c48e87d1063a 0xbcc0f682a32076) (w 0x684083821905e2 0x1bcc40e89d3095a 0x7401090491036 0x3e2c0e34021800a)) (q (w 0x3fd2013c4ad1146 0xd845b880271afe 0xbc408081de804f 0x225c7318d4b1f16) (w 0x206c379881d13a6 0xce10c833d075a 0x1ec22d848115a1 0xcf444883a12076)))) (q (q (q (w 0x864013889d19ae 0x12b40d080211136 0x10a002c01d000a 0x253c29981f91216) (w 0x319c13680d31eb2 0x9fc78384c517b2 0xd1c0f582530292 0x40ac3f1875f057e)) (q (w 0x22410c800503ea 0x258c48a401d8346 0x3347838021831a 0x204c5ec8f5905e6) (w 0x22400e803b020e 0x1415f81a30432 0x40ac3af885d0dee 0x206c379881d1476))) (q (q (w 0x3d462c401d831e 0x368418286ad05e2 0x3ae2013c68d0406 0x864013803b19a2) (w 0x9e346881b0de6 0x18dc42f85b71b45 0x1804013896d17d6 0x1d7c002801d07e6)) (q (w 0x39aa00ed02b0fc6 0x8642164027840e 0x9ec4b6885d0dee 0x1400e802704a6) (w 0xc2c226828a803b 0x864021cf0706fa 0x7444388971136 0x40ac3af8005057e))))) (q (q (q (q (w 0x762f3881d1476 0x180435b85b70c6d 0x39447783f30d1a 0xc1447188a70d72) (w 0xa2c11588be817b 0x30bc1a9825307d6 0x238405e88f1004e 0x332c5b1875d1342)) (q (w 0xb541be807b0106 0x239c44588eb1e0e 0x179c00e88a711c6 0x1f8c3af8005057e) (w 0x7640e8a3b2056 0x95c013c3d30861 0x34c2208ff3067a 0xc2c701828b087a))) (q (q (w 0x884262837d031a 0x1f8c3af81f5106a 0x20744e98a3b2056 0x10c422041338432) (w 0x95c0f585bd0566 0x274c7f983d30b26 0x52610c833d103a 0x51e0be81470856)) (q (w 0x9b40a480831b59 0xc2c145903b01a6 0x1d7c783837d031a 0x207451d902b0fc6) (w 0x256c0f041498432 0x51c34d81491192 0x28ec15f82190266 0x25c2099c81d13a6)))) (q (q (q (w 0xc3c1a5836b106a 0x23044b68f0706fa 0x40ac3f1875f0266 0xbcc065865c8267) (w 0x40ec00d88f30546 0x8647f985bd0516 0x226c44f889d151e 0x28ec15f8133112e)) (q (w 0x1fd4379881d13a6 0x3cec17040cb9036 0x278414483a108be 0x20744e9817f1786) (w 0x3d5c19e413380f6 0x2e041ac845f07d6 0x20d447883c7165a 0x1ec665813311de))) (q (q (w 0x23a478382d50696 0x239c44588eb1c4a 0x7406588a711c6 0x207436f87e30fb2) (w 0xf6a00ec0052056 0x1d7413c40cb99ce 0x1ec1a989250356 0x1bdc10b8211002e)) (q (w 0xd1c1058f07033e 0x230400282bf10ba 0x51e4b9889b12a6 0x217a065c0cb0fb9) (w 0x94c6fe80cb1ee2 0x51e00e8005028e 0x140a3861507e5 0x9fa0a3c18f003a)))))) (q (q (q (q (q (w 0x94c029829f1af6 0x51c815875f1a3e 0xd4c4b1836880a7 0x2d747838bd90616) (w 0x28ec10c8d1f03d6 0x5f62f38029103a 0x5f20d5c0fd0605 0x51c00282bf00a6)) (q (w 0x37f4065884a80a7 0x347c5ae8253061a 0x14c0a3801d000a 0x347a029c053127a) (w 0x14c57b817d84a6 0x3b5a029c01d028e 0x8ac48588bf0e66 0x116429c83eb0a3a))) (q (q (w 0xd4c3ae848111c2 0x1ec04480831996 0x23140b98f07105a 0x238c45385e7057e) (w 0x21743d486df1116 0x51e478881d1476 0x120e3cf091d61 0x14c473801d028e)) (q (w 0x332c6398224828f 0x1a44146856900f6 0x1854683825307e6 0x28ec0a381f515ee) (w 0x740028053103a 0x95c10883c480a7 0x82c147858504aa 0x2fa0a3c81d1476)))) (q (q (q (w 0xd2c42f80eb0e22 0x3c1c182830d10f6 0x1f441e8b5d0cf6 0x254c46082bf028e) (w 0x74002842712e6 0x2fe029896b1136 0x51c04780e3031d 0x2fc4a988c1057e)) (q (w 0x74002889b12d6 0x9b41bd40bf80a6 0x3442c480eb84b2 0x1bbc398877d0fa6) (w 0x6ac044808f0dce 0x7ac34d82190c62 0x16dc52d40d1809e 0x40ec068889d1fe6))) (q (q (w 0x274c815875f1a3e 0x2fc40d86f3103a 0x51e00e8053084e 0x3ec10380d11521) (w 0x40ac3af8d1f2076 0x206c379881d13a6 0x1405f81470d72 0x22fa05fc053003a)) (q (w 0x161412b825506e6 0x207451d820b051e 0xcf20a3c81b0fea 0xfac1d085f506b2) (w 0x2d8c240845908b6 0xafc0a3807b1996 0x238c40e87d90dbe 0x23a4712888b11ce))))) (q (q (q (q (w 0x1400e8053017e 0x1ec3ae8cca803b 0x1d7470482da80a7 0x1ea42ff831d07d6) (w 0x94c03d81a5011e 0x412468f903b10ba 0x32c7fa40bf895a 0x3f8c2198cde828f)) (q (w 0x28ec3798dfd028e 0x347c40e881b04a6 0x179c0d080bf1136 0x70a05fc005003a) (w 0x9fc240826307f2 0x1ec047829f063a 0x347c81d82f304a6 0x41c56890490432))) (q (q (w 0x1bcc40e89d3095a 0x3d4c0a3418f9036 0x1ec44883a11146 0x40ec66b833d0066) (w 0x226c44e8a8f0432 0x68405f84ad031e 0x99a019c005003a 0xe0413f82df06ba)) (q (w 0x7d40538c5118ce 0x7400282070066 0xcc06d801c8067 0x210c3ee8446817f) (w 0x7d42f3827f05a6 0x5f400e80bf000a 0x2fe00e90490342 0x7206dd0490039)))) (q (q (q (w 0x35b44484147839e 0x229466b8b81165a 0x3f640a3889d151e 0x20743ec902b0fc6) (w 0x40ec03d84ad0066 0x740d080bf01b6 0x228c0d586ec81b7 0x164c2de81f9075a)) (q (w 0xcf412b817f031a 0x111c1458ff3049a 0x412441a8219085e 0x274c37980db03ea) (w 0x2fc40e881b1476 0x7425681a10066 0x428c002c005057e 0x2fe5448174803b))) (q (q (w 0x21ec787818706f5 0x2fc01d870302d6 0xb4422d89470742 0x1ec03e883d0902) (w 0x230431885e7003a 0x53c4a0892512e6 0x19b4157401d800a 0x428c1d789712056)) (q (w 0x25cc00e8955045e 0xd8431888c112a6 0x2d4277401d800a 0x49c42240b59b52) (w 0x2fe03e88291072 0x243c07a8aeb0169 0xae46fe40b5829e 0x22c4093892d0196)))))))) (q (q (q (q (w 0x2d4497892110aa 0x3dc20581a31282 0x2d60a7890f01fa 0x16440938b8d129d) (w 0xe841f58ae703de 0x1204168845b08b2 0x102c10d8029017e 0x21743d481a300f6)) (q (w 0x243c07e881d13a6 0x49c6bf892c8053 0x248442a88b11d36 0xec05a8029125e) (w 0x102c08380f701fa 0x250400e81a3121e 0x761b08005029e 0xfac44a8e590a39))) (q (q (w 0x140a785ff09ea 0x1012014c89b02fa 0x2ac0b7803b0ab6 0x37f42ff83eb0826) (w 0x145758e0504a6 0xa4448902b0ebe 0x7444d885d0f52 0x2e605c84e6816b)) (q (w 0x404377843912b1 0x2b9405c8897110e 0x104a05fc8911136 0xae46fe85ff0ab6) (w 0x2fc01d893d15d6 0x224405a8087011a 0x287c4e986f30052 0x207440d879d0f52)))) (q (q (q (w 0x1400e88a510ba 0x11641c688e0803b 0x12040d6807b05a2 0x237441686f70f52) (w 0x23c44a088c510ba 0x7445388e31116 0x57a00ec005029e 0x82413d8f59069e)) (q (w 0x254c4b9896d1e0e 0x40ac3af85e71182 0x36a45878eee816b 0xec48780f515d6) (w 0x53c42e86f71026 0xdec7ac8914817f 0x2fc49088b1057a 0x3f404180b50432))) (q (q (w 0x2504487840b035a 0x217437b8005029e 0x207451d902b0ebe 0x2d600e881b0de6) (w 0xdec7ac835306d1 0x226c4528219057a 0x179c05a8887112e 0x207451d902b0ebe)) (q (w 0x30ba05ac81b0de6 0x12a44d088e1071a 0xb5403d8ccb16c6 0x229c471888b11e2) (w 0x7442e87a9016a 0xec005029e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,56826228947471803238989939),(2,1035927980457803891),(4,8670938105125499658439),(5,7600878300365559431199),(6,98967590600843),(7,1761313),(8,14161666199),(10,109407246106646),(11,30239187271703),(13,517972787932028935),(14,76170997641364261953232928),(15,136905372786720),(16,6125901754832315342073461066579974),(17,76473229100791863128080518),(18,76171477184652579866853408),(19,259990984923097718137762799626),(20,57494222566819071060564848961655332894),(21,1139547611097325726),(22,70730683825116388485349511),(23,9335038876487181557793),(24,100956448816204169169461262),(25,8892366571508461682803),(27,15503909071),(29,14362787926),(33,6491118820992486721678143880708128),(34,138549069316129),(35,968389382498361479),(36,61151628041264717849776154984055431200),(37,36390151968093990486555762949703852059),(40,59488064575352934266998095497734742119),(41,71032472396005752732827663),(43,1080977170870042654),(44,1058472920454709362),(45,1139531116073803933),(46,990912328974418034),(47,8276094731445308154164325199904790),(48,8357263916845346266558722539274272),(49,14429610098),(50,581898015048859899945064489075),(51,7261870236195220250834057556320294),(52,17614299410440977953203345825040949275),(53,614084153838743819188993310751),(55,139104395567159),(56,14228750536),(57,72845898136035275971076235),(59,5132063720829256211825641298739257),(60,139104932995279),(63,4612167953620597465105),(64,5111783787106199810167836115632335),(66,5132063720829809803319381054832754),(69,626472924366146531271623958642),(72,193128923104871765245213884422),(73,337594504640371099876408274524410971684892),(74,581898014790398278840720031775),(75,76171182054774999269949472),(77,3691331625),(78,8855491124144945102947),(79,8892366588004559020166),(80,9335174017465378291826),(81,118211728761036),(82,1121530463405916274),(83,1139543211708235809),(85,463918595677175822),(86,75264303173080395858378866),(87,247613398103517349159771635746),(88,409845160357314579),(89,1139547610426335346),(91,11807033213143613030432),(92,7261949482789720653150695157325846),(93,1139477232017145888),(94,61149619706400736388849964308710760502),(97,8080218887670598983702),(104,3992269003479276096946785384403869719786151951),(105,24696987749),(106,116560246309013),(107,72846488039967586110595104),(108,1139539912771100786),(110,139103053766856),(111,1035941726030602273),(112,76170370127770295754121246),(113,139104932995150),(114,61147003124512628533347503399548428322),(116,344406966280491762763824093203456446103666),(117,11807258338140071657482),(118,299616249814134637253399674911),(119,65890700316498841330507798),(120,136903896244338),(121,276878198151856822903196080689049770859957377495744518),(125,5030634339535196326670715436064800),(130,581898014790249660051473293334),(133,626472622171607642006491906256),(134,1040448076048335047),(135,7464236255425580095622086169927714),(136,1116954836840603680),(137,708172734943746073946409402399),(138,767557282543071781576851505167),(139,76473745654628384809033758),(140,1135043459768008818),(141,569518312424578215683681878046),(142,8080642258478279213170),(143,309519467896949264999437090848),(144,8080070268882895757334),(145,68457777381263691897149944317988110368),(146,131955824672880),(147,2535600812170365878114905330147334),(148,2535578530763325079249585648762914),(149,9298280541963484373107),(150,626472924366164547868888203418),(151,76473745654661923538010226),(152,9335020892325443477618),(153,512543750513450878882647130127),(154,136353536188530),(155,75263712904279538611200114),(157,5050745891045642769239154279718942),(158,2535598340524442603882913110655008),(159,121510733349021),(160,7545365893840223697830371217801248),(161,563016479982411808),(164,34760786741982248810315807),(165,74960116183138948078551176),(166,4868233920311729104888694622453894),(169,72846304013949990973390962),(170,66196436950010233708871694),(173,10276976397484404739489798),(174,3948067152569081389070),(175,269902968788015713165857013770),(176,289708195437664667596891717671),(177,10402971681),(178,307045703918259249557937602592),(179,10537361555),(180,26296202859673312393682958),(182,66528037380128),(183,14698127515),(184,35394975372388326405099088443415281697),(185,1950113616380551182),(187,5132066196407619976145780923236467),(188,14698111123),(189,120408671215750),(193,127006881947783),(194,986403230916870298),(196,12322888955435275247623),(197,954876934013198478),(198,2474019),(200,995415378846400626),(201,986406528108871734),(202,4464634533977927385120),(203,307045703955184262902748733472),(204,5030607089134385638533765167235104),(207,100060859990047),(208,12214255649),(209,463901000336662542),(211,247613398103517339262421909510),(213,11437499269896189763603),(214,1288047087694594062),(215,1288047087694561294),(216,1382623778508455942),(217,8855148803292720791582),(218,29922832695026112912244742),(219,202324166189164),(220,986402131404865678),(221,98968060395688),(222,9335173960283995103264),(224,12148170866),(226,9335110967620418527346),(227,886437913546812417843904962598),(228,50033617788953),(229,5131991912145547659635698408038515),(230,11807051201152098238494),(232,5050916749440194278532295407812624),(233,9335038901779036323954),(234,76171477274744921701924978),(236,1139531116342476954),(237,34348054017427171135392283601465469087174198173750),(243,132505379938511),(248,411077715827804150256752676728406389481478),(249,94018043199622),(250,16980091061),(251,111234457600773039487164461),(252,14905419600110310195234),(253,76171514199754415402876944),(254,626472622171607642554435346547),(255,103364428193835),(258,9335137998011993661554),(260,37783101313562658608529440),(261,344078),(262,194621209362531),(266,309519468376650186454020145184),(270,106394143082204136831901728),(271,5132063720829772909830683879923826),(272,9150666050928169631776),(273,1040430481513177223),(274,1085484072321990798),(275,1540279456911474758),(276,126456253825191),(278,98967590625448),(280,42041784868923200195219892078146502684),(281,932325396946477086),(283,42041866001037499677170813510122471455),(285,2535600816102105216257624163811362),(286,136351656902688),(287,9187564044875917082702),(288,1117024664486854793),(290,5801383212056397883288890477117471),(291,72543223797119520225738892),(292,4206335084793312657414),(293,1396214294534086694),(294,1360145918250639405),(295,1080992019110232201),(296,986399382491603098),(301,7932662951678455308314),(302,15772000427),(303,1751943688038268943),(304,15771984011),(306,6490997545790706143305672766152736),(308,98415552807026),(313,1139547609620504690),(314,136905372786870),(315,1139543211574140983),(318,463901000269520919),(319,103366039781530),(320,1121528813870252205),(323,871585958875855978326617489424),(331,846813858651681905616595124311),(332,68725584298016),(333,76473708761179823500034248),(334,128107534688406),(338,299615644871555431480852471835),(339,1378164161628233746),(340,16980091037),(341,183),(342,159),(344,136350046027809),(345,450403395728310303),(346,12013690994),(347,1466523),(349,819754100241612915),(350,1396179110094872614),(354,1548467),(358,16980091053),(359,12684992669),(362,450378656582459406),(363,1139547610426212536),(364,1121528813870252177),(366,12684976283),(368,58830449360938),(369,120410080436338),(371,168229104672791),(374,58491143578514549594013841231567781903),(375,139104060407963),(378,871582330806962871306274914336),(379,1139547611097522321),(380,139102919499890),(381,11843354693555586523174),(382,121509726716018),(383,851280391373021238),(384,8523382168583935721586),(388,123617129618052973334986786),(393,450585),(396,2751725593),(400,132505379938449),(401,9335174030109292347470),(402,120960977617043),(403,120410617757835),(404,66528037437472),(408,16711590002),(409,626472622171607642006022119566),(410,131956093378672),(411,8080493635292260876342),(412,120960977617053),(413,1139545410597699773),(414,517972787932479526),(415,129207314825355),(416,16980025458),(417,120960977100914),(418,1085496714423672977),(419,344102),(420,15772237963),(422,8523382166934332252302),(424,70730278001252015837069426),(429,1058466322848481437),(431,16980467885),(432,16175161517),(433,139104597278877),(434,1121528813869957273),(435,522480784801194034),(437,61149599552751706422435309837928046626),(438,139104395952301),(439,1058466873409642653),(440,120410953302163),(441,916146359717950851494646571027),(444,26296350438138847948963871),(447,139104396075147),(449,54977729126414),(450,75259875432023017860251670),(451,9335174017465445892210),(452,41210936217151952927231320314698457118),(456,1769969634775760968),(459,1040445326866129038),(461,1080990366620844071),(462,1171498),(463,8043744285425212391538),(465,391856603189739542),(466,856725236946700783730016108570),(468,103375480398456633684475911),(469,5050859798153757737660648685559834),(471,75264524637575024002457615),(472,12027736546106405347334),(473,130870426294833414276374550),(477,596753294007457792766359249038),(479,139104931954720),(480,343045836812815443501529513104624907976735),(482,2028377149487147582856308617043978),(483,623994323983120690773282439210),(484,1121524415823773900),(487,1040451924875903126),(494,74961444560393532481126432),(495,571990866776021933899389329430),(496,136903493353586),(500,9335137998013873062076),(502,8389435484),(503,170159960976382567133716783308601202655238),(507,12175256455500821782538),(508,59488064575352934304170806822050816103),(509,76473708603527439873327136),(517,17594266632199),(520,5111781303063953162301316228628512),(522,132506654941366),(525,623992510003987372082644353078),(526,623997044324491785664011559027),(528,72846414689906435355443345),(536,193140409412957761349448032266),(539,1020098864315165356646132367392),(541,1139543212648259791),(548,193128923104894284342929514506),(552,1040445326933696657),(563,66528037429321),(573,995412629731557490),(578,98967926169768),(579,596756922297662218694423920672),(580,116562259992721),(584,76171182054774997659156510),(589,120410952900755),(590,66196436765362096076742670),(596,1135039063265075407),(597,120410953375858),(598,704545),(599,4243161013453393764378),(600,120410684416114),(604,1121528812058116210),(605,1139547608614240440),(609,921139219441970303187357696050),(610,1117024661197946912),(612,307045703955184262902748741664),(614,127007486034006),(617,3357699275819103510550),(618,1040445325590601753),(625,1540279456911474710),(627,1540278906820018198),(634,129207314800810),(640,9298212975317508284491),(643,1139547611097276530),(645,3456785667062653816622314902985152162431287330),(649,9335174026807401980018),(650,212942008510136900825406062598),(652,1558296054712647754),(653,1558296054712647706),(659,5132066196407472397690141375299699),(660,203417369485362),(661,1085494517749325969),(667,1139539912569774280),(671,118207768846450),(675,1837523629790265373),(677,2150183032896743739232967813849098),(678,1058466323184050376),(683,8080493622092819062807),(692,76473708761182573486997692),(695,193520221159456),(698,10551929453568162258958),(699,43432857034774),(704,193520221225040),(706,17594266599438),(707,171154380106678286),(709,4125806661722910743014263376384913609589063714),(710,194621209395299),(716,7637663695530825400353),(717,9150548917747116654614),(728,252219173399347214),(741,891425031574052344718489354278),(749,6937391256114866212516770131591240),(751,98967590600871),(753,307043285586923596391278444572),(763,1085494517682487497),(764,1040445325590577175),(783,9335169526511208890573),(794,1053925882802675799),(803,9335173996571838972018),(813,63779392602162),(815,134704335839346),(816,16376283250),(818,134154512908402),(820,14094319730),(823,13872496542212319518776),(829,8388870173),(830,1139547609687883890),(831,139104933027954),(832,136905641074802),(833,1058466873409724530),(846,1139547607003398258),(847,9335137985368885264541),(848,389297983337212001704737635417069237452806),(855,1121530463137374361),(873,1472695771055865862),(878,7584153680),(879,432),(883,1787947744971800582),(885,282280554021248159845097685010),(886,1823976541990764550),(887,1841990940500246534),(888,15089887040847405711394),(889,3449143),(891,3514655),(892,3547439),(896,136905372786872),(905,3383583),(906,9187564045424532250829),(910,3547423),(911,277331515939561726010775109666),(916,139104932528242),(917,6125540270296067348021251699720226),(922,3350827),(923,8782565635006296249892509514383366),(925,311310),(927,508963937866530830),(932,3383607),(934,409871548636438542),(936,26297162157928486757777430),(937,3547447),(938,1747451636638908488),(940,307039355139001662269479469084),(941,75264524660120517112094834),(942,1058466322848104590),(946,12765664863547799822362),(948,3547457),(951,3318087),(952,1824012830304206920),(954,1837523629186318408),(955,711649014735487006),(957,1139543212648251598),(963,16926990841650492131688462),(964,3514703),(965,11806618852287255412760),(970,34457706651298199509360650),(974,3514711),(975,104575441104955036557066263),(978,264946977058585738679398121486),(980,3514715),(981,3948013102772724670478),(982,132506923524301),(983,1747451637243011144),(987,47834259308566),(988,50583440949280),(991,1080944184179867760),(994,127008023109814),(995,3449191),(996,563016481593032760),(1002,8892371096552592826482),(1003,3416427),(1007,1824026575273435208),(1011,30790016974870),(1012,68727060914256),(1018,3449203),(1019,74962293205176722878677106),(1023,1116972981198831736),(1025,66528238829624),(1033,10551929453568162258970),(1034,86871821565985),(1035,55497297290311987246705503494408912910),(1036,416),(1037,420),(1038,424),(1040,122414291183437625738649622),(1041,1117005962520485920),(1045,1058472916629209118),(1048,8523391177982414659698),(1050,9335174029561348718773),(1053,626446022704158281875865084041),(1060,1139547608681250930),(1063,2332729671694228797331117286088726),(1070,428),(1082,72846488431799449416040480),(1088,1139547610694467698),(1090,2028466292051599846406918072688663),(1092,1058462474557333643),(1095,43985767284767),(1108,819735405792378934),(1113,927821796849270862),(1115,391843406298734606),(1117,981864992377716826),(1118,9298280541963685781686),(1119,31133529438102815655477258),(1122,450378656582459409),(1126,120410953105522),(1127,9335115470669350404252),(1129,9335174017465378832498),(1131,1135006073687965820),(1138,1135043459901522009),(1145,32342455257716895141478406),(1150,63140865398124028221031242144504447048),(1157,14942272545964605792262),(1158,19109802627393729415829663466943430688),(1159,17594266632214),(1162,6125535306748698934758688518455302),(1163,127558852460721),(1166,1823976542863245327),(1169,1044962121505972430),(1173,74962034874184199735730190),(1179,27202085446041802861789190),(1182,1116992773749473310),(1183,833228059645173792),(1184,43432857034778),(1186,981883686357368922),(1190,1837523629521952844),(1194,1035926881885814886),(1204,15052993574142812094489),(1207,15975330746489054158865),(1214,37782621630646255477915682),(1220,120410953269362),(1222,1504264403250921542),(1223,986406529451376754),(1225,113813011112078),(1229,3383655),(1230,1445673074652561430),(1232,1058459725644046478),(1235,3449209),(1236,4464621029226359226400),(1239,12175256457150223441930),(1242,4169378535256933785622),(1245,5906235424),(1246,8389328925),(1248,66527433523256),(1249,36573843362457421347078166),(1253,36573843430029008950460454),(1256,68727262249052),(1257,3481959),(1262,118211460325511),(1263,36574175471421786637852686),(1269,166033168457770),(1273,114363101986887),(1278,76171514199764863515476083),(1279,3800421136337516027918),(1281,1396182408629731366),(1286,32987429388305),(1289,1139543212648366288),(1290,139104396075210),(1291,30788406132753),(1292,37783396492987540009615392),(1293,563012083009683516),(1295,3514721),(1297,3481935),(1300,297137346941367964621597106216),(1301,86322065752154),(1307,1139531116141191322),(1309,3481903),(1317,23878351220444054044270614),(1319,3449175),(1324,1292563332980850710),(1325,16712007712),(1326,68724845707293),(1328,1117010367546597430),(1330,3416445),(1336,139104932479090),(1337,32987899232270),(1340,3416411),(1341,139104932921458),(1342,2914918868503589281814),(1347,30238650343438),(1351,8633787858466026315806),(1352,9335174030106943537182),(1353,127008023109798),(1357,563013732679901276),(1365,1342132619454013450),(1371,120410818691186),(1384,10604380193),(1387,9298275992726473170974),(1390,136905372598441),(1392,136349642858551),(1394,8486430102296889712670),(1395,1612345298024710199),(1397,15771852939),(1401,175929981067296),(1403,139104396075178),(1405,127006882054278),(1409,127008023109782),(1417,1085497268072161425),(1420,131955220938833),(1424,1139547609218121885),(1427,1035946126091075698),(1429,139102651064434),(1430,1657393389933256784),(1431,114363102093451),(1434,120410617782426),(1435,9150670557827942711496),(1441,199018785882147),(1442,1121530463741853896),(1446,1035911480870232088),(1447,508963938403745824),(1450,120410952876146),(1451,14295646322),(1454,458784),(1456,252231819058216982),(1457,819734300642762767),(1462,1288072926284996630),(1464,810742502202261534),(1465,68725584314442),(1470,1441220603993653277),(1471,1139528917520367730),(1472,13356005721448725102666),(1477,136903627808882),(1481,139103993290957),(1482,139103993192653),(1490,465522895143708307142464802077541291606022),(1491,68725584363552),(1492,963870386419859479),(1497,114363102478471),(1499,968389382498762887),(1503,202317723697231),(1507,1080977172481056822),(1508,16711999657),(1511,1044962121505947848),(1514,9298140884740269309982),(1516,8120623136),(1523,76171182131342791616856236),(1532,9298244509318241714380),(1533,9335151511563212128460),(1534,15089999657227509891106),(1537,157232243326993),(1538,9298280541963484291187),(1543,72846488431799447536992288),(1549,4612194984015327363104),(1550,226506979254304),(1551,64985297241889629805297678),(1553,579425459663930110651060027592),(1554,118211795402866),(1560,14428987415),(1566,846816880043695580120248672326),(1570,120402764980251),(1582,931039717331005828323848421448),(1591,132506655056073),(1592,136904701567177),(1593,132506990485703),(1596,122106119917489475364913186),(1597,127008022667399),(1602,139100369076338),(1603,1085497266461343889),(1604,3246987262537337356302),(1606,66526628208720),(1607,9335137998015349203089),(1609,297137347494716228791800496162),(1611,15503794342),(1618,1121528812594897041),(1622,6789217058629136621704),(1625,4612231004563861405727),(1627,120410952753266),(1628,990912328505090187),(1631,1040449724912943238),(1633,134155117191282),(1637,927841589400092687),(1638,127558852460712),(1641,12618090908207934595091),(1642,132506923425997),(1645,136904701501641),(1647,491576),(1648,1585335794150318160),(1654,1139547610761625714),(1655,16712081639),(1667,1139544862318485692),(1677,1049459124130234482),(1679,6912663594),(1684,981902378457514098),(1695,626472622171535567917967384691),(1696,1121528264047370354),(1703,515045622238861879591110434838),(1706,9187293788211378331784),(1710,9335169526510470668403),(1724,9187537010630480781426),(1727,136905372278937),(1728,136904701190297),(1732,139104932741234),(1735,1058466322847948881),(1736,12618090910408166268950),(1743,175930249314333),(1746,1139531116543623282),(1747,116009685147786),(1748,118211392749703),(1758,517964540790104090),(1760,14020966716625668972576),(1762,819754099772031030),(1767,7637771781922016583734),(1769,8080637785666051260531),(1771,10551947455322220896270),(1774,1139547609687761010),(1776,463901000336613398),(1778,27649343520),(1790,15772262570),(1791,12617969311018801094687),(1792,113260302041103),(1793,11807033228536776048672),(1795,15503908999),(1801,9335137963375833579550),(1810,8634112154473641828406),(1811,1139531664151781490),(1812,8855491084563197567006),(1813,7933045807683017572498),(1814,8080367507011749019670),(1815,1504313883555913798),(1821,1657391190910009447),(1823,8892141388778314014750),(1825,995415378242396298),(1826,6174670880),(1827,7416419864085382987911),(1828,139104932405362),(1829,1139543212648169641),(1832,9150287688078612226075),(1836,1135026963468754974),(1839,13208337187767973437495),(1840,1121525513388884082),(1847,1139527816330846322),(1853,65889777709046191922167814),(1856,9150404784419448447030),(1858,136901345615986),(1861,34563579159943353538542336342077063198),(1865,1058466322848489614),(1867,1288047087694594065),(1869,927840490828922958),(1870,1035941176207327271),(1877,8486186851288941322263),(1878,1504245711217672223),(1879,1117019163639873575),(1882,1117012560395837527),(1890,355805263430934550),(1893,171154380106678289),(1896,9187406391946964574286),(1899,1360250921812328486),(1903,68727060914255),(1905,7464223873909382567510261274869794),(1906,1040445877024596103),(1908,113813010571345),(1910,1058466322915647623),(1911,9298240006262598221958),(1914,616566986015657720641381187614),(1915,1085496717511073962),(1919,11807051246232075632672),(1921,9150666051473898553478),(1923,491552),(1925,1396182408629731369),(1926,767614100285683726121861111835),(1927,1135033560404377661),(1939,9298140884735168348190),(1940,12027736552154121953286),(1948,66497856761726133561598092),(1956,1116992773615460380),(1957,1135043460169924701),(1961,113813212414094),(1964,175925551767584),(1965,1585333595462623264),(1966,1135020366264647741),(1967,13208332681419566997559),(1969,136902688047273),(1973,1121528812259319953),(1976,3691249689),(1980,8855256872091256086551),(1983,123616354679158742280585245),(1984,1085481323139833991),(1987,1116992772810154000),(1989,819742001720664094),(1998,123617277286604795088936994),(2000,8043600154838469697559),(2001,391843957598109727),(2007,9297978718315480530976),(2013,1085481323140030609),(2017,1693419987324821559),(2021,1117005969499996217),(2022,9150404814659709632569),(2026,9187311809207024689182),(2028,131951999451169),(2033,1116992773749678110),(2034,8671010166567827783815),(2035,1117024661197946937),(2041,13208386729564038815799),(2042,10604445729),(2044,1135043456009175133),(2045,1135020366264770638),(2046,1135024764043100249),(2048,9298240005716868702286),(2054,9298240006267497693338),(2058,64986551913254707258335368),(2061,1135026966689980494),(2063,1058456972905496710),(2064,1080981568514555993),(2069,413),(2075,1080977170870697999),(2076,70730204155700334916419614),(2077,6912663566),(2081,10604478497),(2082,113260301500449),(2084,126454441230369),(2086,119857371365409),(2088,128653464518689),(2091,203417369329699),(2094,6174736416),(2100,129206173728936),(2104,8486322015906839584791),(2107,16926990787607296603275286),(2109,508966138500546592),(2112,1080977170870444062),(2117,1035927979517337616),(2119,1117005969499996192),(2122,1612345298024603689),(2127,66526292607008),(2128,3948067150369521065998),(2132,50583440949277),(2133,563016479982411856),(2136,1080950781652107279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c639839d08b5 0x10a472184d100e2 0xb7436c86d50a4a 0x18541bf8a1504a6) (w 0xba448a40b595ee 0xdf41bd8f59060e 0x32e4608953017f 0x5e427a8da903e5)) (q (w 0x36e5758b950a4e 0xaf45ec8f590041 0x32c10c80db1e0e 0x28ec815875f0816) (w 0x3d440d86f3103a 0x243c083803b01fa 0x140a7801d016a 0x1ccc075828a8043))) (q (q (w 0x8474e88b1123a 0x28ec07e81ad0106 0x207448786f70ebe 0x53c4a0885d2056) (w 0x10a010c5e7000a 0x28ec37980eb857a 0x40ac40e881b0ebe 0x51e44b88870bce)) (q (w 0x1e2450f87e30091 0x226c10c81468093 0x1d5c18f40218042 0xec07f80f90dda) (w 0x23bc6e280db045e 0x3c1c16380e5017a 0x6b41af808316ba 0x237437b87e301ea)))) (q (q (q (w 0x2174815890f0816 0x1ae42f3814f1282 0x239c44588e3114e 0x1400e80b511d6) (w 0x16ec218401d8042 0x169a010cff3067a 0x232404e8ae7004e 0x9e10c881d13a6)) (q (w 0x28ec815875f0195 0x53c487840b103a 0xf040688d1e813b 0x20744e9902b0ebe) (w 0x1bdc04e81ad0de6 0x53c487837310ba 0x1400e881b0fea 0x9c15e8148816b))) (q (q (w 0x20c04e8219016a 0x250448781ad06e6 0x217437b8005029e 0x7440d87f50de6) (w 0x16dc52d893c816b 0x227440e89d31fe6 0x2d600e80b51136 0x2f635c80e301f5)) (q (w 0x3aa010c2190041 0x9c0c6802112ae 0x20c0658219017a 0x250420581ad06e6) (w 0x40ac3af814f121e 0x1b7c3a9871d0df2 0x8640d87f50f8e 0x2f645ae823901e5))))) (q (q (q (q (w 0x1f1c7f987f50036 0xaf41a382551036 0xa3c36f87530432 0x2a3c10c86df0df2) (w 0x226c4438897113a 0x1405a86b90042 0x4cc261401b803a 0xdf478382e7058e)) (q (w 0x206c3fa902b0ebe 0x34fc1db817a8043 0x116c22c81f5082e 0x120411b8b2f0c3e) (w 0x389401088eb0646 0x3a5c41688e911ce 0x1d1403d894111ba 0x243c1b9891d0ff6))) (q (q (w 0x53c0d6881b0fea 0x7436f871d000a 0x1ae400d888b114e 0x425416389148043) (w 0xf1c1be8f070512 0x1b7c37c902b0ebe 0x229c712881b0f8e 0x1f1c02888e711c6)) (q (w 0x1ec47488e71036 0xdcc41688dd0042 0x3a5c4a0840b035a 0x1fd400d888b121e) (w 0x53c36f881b0e3a 0x2fa00dc005003a 0x3f401d8b031242 0x224487881301ea)))) (q (q (q (w 0x1c74815875f011e 0x7636f86f9031a 0x3c1c7ac80d31229 0x1be481587e30ebe) (w 0xbc416080218dbe 0x1d4c04481ab05e6 0x9e36f86f9031a 0x11741fb83a109a5)) (q (w 0xb842f883eb083e 0x353a028c8190fae 0x2d681587e3036e 0x6d415083070fcd) (w 0x1ec373878100a2 0x6a404780890106 0x582028c2110512 0x138c32d84c707a2))) (q (q (w 0x3340678cd30fce 0x2d4303860500a2 0x1f8c013828901a6 0x63442e879d2056) (w 0x9e0d486df0df2 0x5dc05ac84f1295 0xec01384c519b6 0x634047859f006e)) (q (w 0x740d486df0df2 0x7dc0fc40278036 0x16c43940bd8fa2 0x3140a8891f0006) (w 0x20d405e891d1042 0x3c1c7ac83070696 0x24a4847837d17b2 0x1f8c3af808f1242)))))) (q (q (q (q (q (w 0x1be40c6871d2056 0xe0d4814f0dbe 0x252402dc90b0179 0x3d6466d8177060e) (w 0x380c1be8bd91e0e 0xdc013897512ae 0x167c0c6801d0006 0x1f8c3af80890036)) (q (w 0xe36f86f92056 0xc2c4b188f30515 0x9e17882bd061e 0x14424082711a9d) (w 0x2f64783803b108a 0x9c10782891526 0x1d4c37c807d0112 0x9e0d482750dbe))) (q (q (w 0x78c54981cb129d 0xc3c5708f870552 0x6ac3f38f49041e 0x9c066815702a2) (w 0x1d4c03e814f0352 0x17e2013c2750dbe 0x1b7c38e890f1026 0x7b40f48f0c80a3)) (q (w 0x1be4028802703d6 0x208a013c6df0ea6 0x9c70140bf811e 0x1d7c0018275017e) (w 0x5ca001c01b2056 0x1fd439d82eb0a52 0x9e2c286df1036 0x9a065c017051d)))) (q (q (q (w 0x95421b40038006 0x167c4438bd9051a 0x1b7c37c902b0036 0x9e001889f113a) (w 0x2254066c2e50709 0x336c0bb828f0196 0xdc449893d06fa 0x1d7c00d80271122)) (q (w 0xc36f86f92056 0x34613a893c804f 0x9e001801b004e 0x34600180d10035) (w 0x8206dc00300ae 0x139c00c82e90202 0xb5c2498f530742 0x5dc1828307112a))) (q (q (w 0x224c49e837d19b6 0x34444f80db006e 0x1d7c3ce802700f6 0xc443902b10ba) (w 0xe0c44540038036 0x86001801991c6 0x32e424583251151 0x3d6c61e82270a66)) (q (w 0x3b9422d8a610742 0x1ec13a848111de 0x40ac3d8888b16c6 0xdc01d885d0f3a) (w 0xc00d80211996 0x24c7bf8546804f 0xca47ad847301da 0x229c35c88ef0636))))) (q (q (q (q (w 0x2d7478382c711c6 0x189c21486d88127 0x1a2c6e280710316 0x336c5e486b1106a) (w 0x3c1c182834b0126 0x1ec401388eb16ba 0x2d8c01b803b2056 0x222c010807b1996)) (q (w 0x384a001c01b0006 0x162a010c06f17b2 0x1fd4136804305ca 0xc2c183875f0df2) (w 0x1b7c783881b0416 0x167c5ec8b5d2056 0x225c44385e70d72 0x15a013c01b0006))) (q (q (w 0x3f9401140218042 0x224c00b80cc8047 0x1d7c37c80370086 0x40ac36f893d060e) (w 0x84011889516ba 0x221c44b802700f6 0x8600d80030bce 0x15dc389875f016d)) (q (w 0x35741e74027835e 0x21cc15481fc80af 0x247c3af87131bae 0xec02b819f016e) (w 0x9e01380f5020e 0x15e20782610bf9 0xc01080270035 0xfa43358874804f)))) (q (q (q (w 0x3a6a05bc6151a0e 0x2c4c05b81f5191e 0x23c700892d1f96 0x1bc010801b004e) (w 0x6c13a80030c2a 0x161437c80ca804f 0x32e01080b78dbe 0x32a066c8b70075)) (q (w 0x247a068c021017e 0x2f441082d71726 0x6a4182830b060e 0x2d7478387e30e3a) (w 0x167c81586df003a 0x23c45889210d36 0x9c06880cb206e 0x9e010801b0006))) (q (q (w 0x125c6698f291bfd 0x34c05e876f123a 0x1e7437c87e3031a 0x1b7c815830b060e) (w 0x2245ae8f0710ba 0x10f42cf884e81a3 0x3444a588c9020e 0x1e4066807b0046)) (q (w 0x167c34d80370076 0x10f4010801b0006 0xdc00d40cd804e 0x2f6406840d3804e) (w 0x167c06584c501a3 0x9c21e80210036 0x32e069803b019a 0x2bcc4a782651ca1))))))) (q (q (q (q (q (q (w 0x10ec36f890f0ed2 0x34c01d81070196 0xc0108027019a 0x2c44540218036) (w 0x12ea065c021004f 0x2d8c18289a1072e 0x32c16a8b5d00f6 0x8447188a71116)) (q (w 0x62066c01b0006 0xbfc36c40198042 0x229c530890d0a66 0x287c04940d38076) (w 0x1854069409390ba 0x8c470809311d6 0xdc01d801900f6 0x222c06680cb087a))) (q (q (w 0x167c00185e70042 0x94c2fd40038036 0x6610486010416 0x2dc44388a5113e) (w 0x8600d80030b3e 0xce41828b7d10e5 0x24bc0958c050e02 0x24e00f801a8047)) (q (w 0x24f400d801f0041 0x33c32d4021816e 0x7e4021891d05ca 0x183418583070d7a) (w 0x2d7478387690df2 0x40dc36f801d0412 0x23c45889210b3e 0x8c14c891e8197)))) (q (q (q (w 0x380400d82d908be 0xc49786df0ed2 0xc047892f0196 0x2fc00d85e70042) (w 0xd4c03040238042 0x221c2cf869b06f6 0x24f43f18891114a 0x40ac36f8769206e)) (q (w 0x8c049801b0006 0x86011893d0042 0x22c449790010411 0x167c05b808f206e) (w 0x8e01080030036 0x253c7a583f1183d 0x22f405f80b680c3 0x84001801b0046))) (q (q (w 0x227c71482088047 0x24e443801b0b3e 0x8c00188a50042 0x2fe45e893c816f) (w 0xc010801b016e 0x3442ba40218046 0xec4c0885d0dee 0x8e21e859f006e)) (q (w 0x2de2c281070999 0x32e00d80370041 0x2d4066c43d01a1 0x6343ae80cb0076) (w 0x7437c814f0352 0x1ec21e859f0dbe 0x2d600d8021016e 0x83c52e81ab0d41))))) (q (q (q (q (w 0xf0c77285b508be 0x144400083350f7e 0x1b7c3a9885d0dee 0x2bec2498014819f) (w 0x42c4067802d1296 0x1be40d4818d019a 0xdc36f801d0076 0x2dc03d8089016a)) (q (w 0xc01080230b3e 0x40c48540158036 0x415c369402383f2 0xf4426d80b10762) (w 0x1fd4077806b1d6a 0x82035c03b1036 0x39ea05ac01b016e 0x139c24989510cf6))) (q (q (w 0x32c1d0803b19a6 0x53c0d482ed0eba 0x2174028879d143e 0x6c0018021002a) (w 0x1f4044808300f6 0x120477240b5816a 0x15ba05bc8450ffe 0x4147fc87ff1b1e)) (q (w 0x23941ef40cd8002 0x25e2067c03b020e 0x19ec49b40d18186 0x428880b7018a) (w 0xfac0688b430186 0x1443eb814f0372 0x224041807b1032 0xec083858500fa)))) (q (q (q (w 0x22f43e280cf0f8a 0x41c21e806a80a3 0x14404480830076 0x5445e859f0b0a) (w 0x1f1401d81070006 0x5600d8021016a 0x641ad807b1325 0x1da4443859f039a)) (q (w 0x6c00188a50dbe 0x227c0108409002a 0xb941b34019802a 0x2d741a786bd0086) (w 0x1be43b4820906f6 0x224c00c88950dbe 0x842cf889f006e 0xc4528897110e))) (q (q (w 0x662f380150036 0x1c7c3e9838b18b9 0xb1c1ab82390612 0x28640ca86c30d46) (w 0x1ed42a48a65134e 0x13f410e886b0f66 0x224c56b88a306b6 0x102401b841d0bee)) (q (w 0x225c44380210b3e 0x5400d8003114a 0x8600c86310bce 0x22940a18cef1145) (w 0x224c00c801b0006 0x5401088950196 0x5445280930033 0x5400c80bf0006)))))) (q (q (q (q (q (w 0x237200ac0030036 0x540134019833e 0x14c0b7886e8043 0x229c44582d51b3e) (w 0x14636f876911c6 0x36f427b80690a31 0x2e9c24983d508de 0x14447082990a72)) (q (w 0x1ea421e88e31116 0x8401b803b10ba 0xc00a88f10036 0x25f47ad40518bce) (w 0x18dc239810f0b8a 0x287c596837d1e0e 0x1f8c36f876910ba 0x167c029c6032056))) (q (q (w 0xec47588e3114e 0x14447488f1006e 0x6c010800311d6 0xd542084051802a) (w 0x10742fb835b10de 0x1a601b88f10812 0x23840a18cef11dd 0xdc01d88f100d2)) (q (w 0x427c0ed8f5a80d3 0x3a04477803b14c2 0x8fc81587b11002 0xdc028863100d2) (w 0x544788021087a 0xe00d859f0006 0x11a42bb8c31111d 0x1bbc4b48514802b)))) (q (q (q (w 0x1ef200dc0c702b2 0x1f8c087402182e6 0x1468158b5d1e0e 0x49a034c1f51069) (w 0x18dc4ad406b8112 0x2532049c5930b2a 0x1b04555905d0e6a 0x24e4771872b0c16)) (q (w 0x3c1c163810f06a6 0x1b7c37c869b16ba 0x2d681587e30126 0xa05fc40d0691) (w 0x5bc82140038556 0x73c001402f805e 0xbe0178002818f 0x32e0b7845104a1))) (q (q (w 0xce4253801102e1 0x40df813f00e2 0x3467fa904315a2 0x2bea069c2ab0009) (w 0xaa459084891dca 0x1edc1d0904315a2 0x36e00184ad0926 0x38e12e82cf04fd)) (q (w 0xd92016c0990059 0x1d52072c4810502 0x314032825f079a 0x245c060406582de) (w 0x38c11785de818b 0xaec1d08a290b66 0xe41f58d55131a 0xc403287771ba6))))) (q (q (q (q (w 0x12b400781bf0d36 0x31c44b88870006 0x1f22032c5b702de 0x1944518fe309fa) (w 0x2efc300860b00ae 0x287c37c87e319c2 0x40ac36e889d0f12 0x229476f885d0dbe)) (q (w 0x410c56884ad005e 0x15e06380031fea 0x91c060806d0299 0x3c4914065837e) (w 0xfc03240c18006 0x2b446668201065a 0x30403d8ff52086 0x1e2436f86f90062))) (q (q (w 0x420436e85b710ba 0x31c001889f1122 0xfc01c80c4807f 0x3fd456881bf0182) (w 0x1b7c37c803100f6 0x1b742db885d0f12 0x224444f90810006 0x97c40b4031818e)) (q (w 0x323433781010f5e 0x3f8c2cd846709fa 0x1e2440080311146 0x2254249885d2056) (w 0x12b400781a100ae 0x227c44b88870006 0xaac06390811122 0x2254257811a8063)))) (q (q (q (w 0x12b4007814f02de 0xff466d80d08073 0xc8218ad10196 0x39c41d8144807f) (w 0x222477288150eee 0x36c07a8b210912 0x410c56881bf0552 0xfc44a80031fea)) (q (w 0x182c2a54057818e 0x19631d8ce10b02 0x19422f857f052d 0x2dcc28d83eb00aa) (w 0x179c02b88a51cb2 0x287c3d4879d112e 0x10f481587e310ba 0x31c01f88950926))) (q (q (w 0x146202ac003095a 0x15ec3cf815b07ea 0x139c61e81010212 0x22740168afb0742) (w 0x2b4444381a100aa 0x21743d4879d03ae 0x31c01f88950926 0xfe1558003095a)) (q (w 0x1de431d846f0721 0x41343ac85db04e2 0x170c45282cb005e 0x1f24353866f0b8a) (w 0x6847f18fc306ee 0x1e740eb8897110e 0x1f8c36f876910ba 0x13f421e902b1002)))))))) (q (q (q (q (q (q (q (w 0x31c00184ad1146 0x167c018803f0556 0x34a017c0c7113e 0xc018d0430072) (w 0x364201cc02f018e 0x1d94048857b0202 0x205402788950026 0x40ec68f814f02de)) (q (w 0x410c44381a1000a 0x21743d4879d03ba 0xbc44d8003095a 0xaac01c843d018e) (w 0xbe17b89fc800b 0x19ac01cc0a706c5 0xfe3e486a7114a 0x13f401f82ab1f15))) (q (q (w 0x40ac400802f1146 0xfa017c4ad001e 0x13f47f1902b1002 0x3fd401780e51146) (w 0x12b40028ad12086 0xbe15580c70006 0xc600180c70062 0x59c44e823307f1)) (q (w 0x45c0d080330052 0x21743d490430556 0xbc44d881b0f8e 0x140188481018e) (w 0xfa014c00315a2 0x228c27e80df1fc6 0x40ac40080310052 0x12b48218005005e)))) (q (q (q (w 0x306a001c0c70006 0x21a2002c54906aa 0xa61be830d0f16 0x8842cf8111211d) (w 0xc61d380b8805f 0xdc2001c2ad0005 0x2143bd40338812 0xc3446e403f8006)) (q (w 0x174c2a6405590aa 0x3c45e48ccd1cc2 0x20ac2bb908e80af 0xecc36f40658006) (w 0x222c6f0889a810b 0x21c12440b99096 0x31601781248183 0x3fd40cf805516b9))) (q (q (w 0x31e637869e80ab 0x15442583131115 0x26ea02ac2ad0556 0x17545e740cb89fe) (w 0x9745f3822d0726 0x4a466f40d18662 0x1164004845a81a7 0xc15588808013)) (q (w 0x325c1118afa81b7 0x2d5c1af8537076a 0x37e00182ab190a 0x9a40dd83c30305) (w 0x37c1a080bf06be 0x36c11e40df8006 0x4414e40db8556 0x185459b8a130216))))) (q (q (q (q (w 0x15a41628b7e81cb 0x1e4072847d03ce 0x228a03cc0df0006 0x39630a888b01ae) (w 0xefa075c03700a9 0x392419740ed8006 0xc03482ab0e52 0xac155823d01b6)) (q (w 0xadc6d240db80aa 0x3be001807103a6 0x3bc31082ef146d 0x72447040dd81ba) (w 0x36c11e40f390a2 0x5ca06dcff50556 0x40ac36f87e30126 0x3ff4426805081f3))) (q (q (w 0x167c31a902109aa 0xaac01d81210076 0x222a07dc69b0952 0x3ec085c84b1ee2) (w 0x36c15580eb1752 0x180c10440fb80aa 0x2134434886110c6 0x20c0d341119ee2)) (q (w 0xf5427b860b0112 0x8242c282990162 0x21a44318859174e 0x3cc7b8885b109a) (w 0x2ea401d859f1056 0xaac06d80eb01f6 0x2d447840fb8006 0x1614088808311d6)))) (q (q (q (w 0x1b7c37c818d0216 0xaac0758ba901f6 0x2d600f859f01b6 0x2672075c4ab176d) (w 0xd6c0c28029029e 0x10241718eef1dda 0x2d32014c0010006 0x3a4c03d8587150e)) (q (w 0x32a014c0550052 0x3bb4014885108be 0x3bbc0758ba90076 0xaac204800105c6) (w 0x15405a80db0006 0x3bbc0758ba90172 0x36c155840905c6 0x2d402a80010006))) (q (q (w 0x12ac0318e2a8053 0x44205cc0030556 0x502065c003010a 0x7e43fe85bb0fbe) (w 0xc541a98bfd0c6e 0x2d7418c8f070fc6 0x23a447886032056 0x238c42888eb11ce)) (q (w 0x2ea408580cb114e 0xc15580290172 0xa605a869b01b6 0x1d6c1718eed203d) (w 0x32e00180010812 0x32c07880b90101 0x36c02a80030052 0x21442f4029816a)))))) (q (q (q (q (q (w 0x245205cc0031ee2 0x20c18a8353117e 0x3c1c05886f90112 0x1b7c2c2831916ba) (w 0x214447388e111e2 0x3ee05c88a711c6 0x217c088c27d04b5 0x245207bc0f710d2)) (q (w 0xb1c75580fd0616 0x214409c8fae822f 0x224049818d022e 0x3e47d087e30df2) (w 0x40ac36f8b5d1e0e 0xaac08582ab01f6 0x3ee01480b501b6 0xaac05c80f71f41))) (q (q (w 0x20f4652895481ef 0x16141d98c03075e 0x45e36f871d0006 0xcc45c58ca51b89) (w 0x20b408dcf6b0006 0x3dc45388e3118a 0xaac08d40f78556 0xa406d80f68237)) (q (w 0x42c02a80b501f6 0x3dc442540558556 0x2e61558ba90172 0xec05c80f31115) (w 0xaac05a802900aa 0x432014c2ab047a 0xaac1348afb16ae 0x90c0dd40558006)))) (q (q (q (w 0x34a42d685b50382 0x1e02a80070786 0xa202ac0eb0fed 0x1272014c2ad1fea) (w 0xecc49240b5811e 0x2e600186df0aee 0x1e1a06dc08f0345 0x1ac422b830500f6)) (q (w 0x3ce14f865f0a42 0x102401980eb1ddd 0x3aba019c0030002 0x1ec406640eb820a) (w 0x212066c16f0e26 0xaac02b40858006 0xcfc13440578006 0xc25588cd1c0e))) (q (q (w 0x2adc15b8b5681ef 0x2f1c1528c8881f7 0x29844758ccb11ba 0xe84032810711de) (w 0x325c2ef82430b5a 0xd7c5c9834101de 0xec001882b01be 0x29844de40ef81ee)) (q (w 0x194083886f11e2 0xc41580ef0952 0x1c2085c0f70076 0xc07d87ad082a) (w 0x161c39f8f78821b 0x52c0f18e011632 0x16b41078da70b6e 0x3c0c03883bd192e))))) (q (q (q (q (w 0x12c4806840f0806 0x42c254811902de 0x3ec086824101de 0x20ac02b80f70076) (w 0x15e01480030556 0x22ca077c0031101 0x3d42998777136a 0xcc341833f01ef)) (q (w 0x12ac5aa849b024a 0x3ee0018029196e 0x3e8c2d8808f1d39 0x4361f3824e8217) (w 0x12208cc0570171 0x24fa024c7cb1336 0x16dc3e086b50fbe 0x1247af8e5f0b1a))) (q (q (w 0x229444d88910746 0x14442f38119112e 0x3bc07d803b0006 0x3047af411980ae) (w 0x2244840804913fe 0x41c83881010212 0x14442f380030232 0x3bc07d803b00ae)) (q (w 0xe6c0838ec48093 0xdba060c89f1252 0x12406041198aa6 0x15c07780fb0076) (w 0x12607784a9004e 0x12ac24d833f0239 0x3060018029196e 0xc407dcf0f1bc9)))) (q (q (q (w 0x1c4c3798a4f0f8e 0x4760838b6d0e2e 0x12e414a84851ded 0xde4419830503a2) (w 0x47474e8f5d141a 0xec08380cb0006 0xd144aa411d8182 0xeea090c2192116)) (q (w 0x5a4768883300f6 0xcb450b81211496 0x5bc08c84b9060a 0x41c06580290006) (w 0x30608e80c10076 0x3bd419086810149 0xd545398e011c7e 0x47600180291d0a))) (q (q (w 0x3804413846b02a9 0x2dc407183451af2 0x5bc08c84b9065a 0x224410c811d10d6) (w 0x3a1406088a51136 0x32c07780290006 0x30602b82ab0092 0x32941908add1b89)) (q (w 0x32c0608026823b 0x1a0a024c2ab0092 0xcfc5aa8cb701ee 0x49429f80030956) (w 0x3b12060c0290006 0x42c7e5830f1d5e 0xec1c4803b020e 0x15c28880030182))))))) (q (q (q (q (q (q (w 0x277c01d40c18092 0x23744738ccb178e 0x3040c988ef11d6 0x30602480570006) (w 0xce00181c50065 0x10e3af83070085 0x1c4c83b80cb9476 0x258c468814f0e32)) (q (w 0x179c08280950226 0xec08380eb020e 0x13f44d440eb8066 0x3f8c44d889f1146) (w 0x16e47748b4e81ef 0x298447588e71152 0xec07b80eb11de 0x102400082e30066))) (q (q (w 0x12402b80030182 0xcfc65b87f68067 0xa400184ab0a7e 0x3ae08380b88183) (w 0xcc06080f78076 0x12449e80570092 0x402a4027804e 0x156001840905c6)) (q (w 0xb8c04a80cd0225 0x10ec08380030812 0x9c49e80550076 0x20b202bc0490066) (w 0x2ecc3de848112de 0x238c47788a9043a 0xec02b888b114e 0x102400082e300aa)))) (q (q (q (w 0x1240018033004e 0x45440940278556 0xc38987490067 0x101c7304049820e) (w 0x18c6c080711dde 0xc0148c711c0e 0x37f41e48ccc80ab 0x1a0402a80d11792)) (q (w 0x1560018881014a 0x15466d8d810159 0x15600180270052 0x259c46a82b3125d) (w 0x2e413e83aa80af 0x4940018015124a 0x25624880970006 0x124404a80f7012d))) (q (q (w 0x2560778055004e 0x3e422f807b0011 0x16dc00181250dba 0x3a14834832d0d6a) (w 0xc6a080a307fe 0x25e02a8029012a 0x6cc80a82331341 0x43404b8e5917aa)) (q (w 0x19ac834832d0d6a 0x28c1c983ff168a 0x9c0148e851a82 0x25407780550006) (w 0x242c05e837a812b 0x23044a3896d0112 0x1f8c185830712a6 0x2142c2890f0ebe))))) (q (q (q (q (w 0x25e083902b16ba 0x3b5a052c03b0d36 0x2ff41a98a3b0426 0x2534783881d0e6a) (w 0x239c14c8ba708de 0x238c47088eb11e2 0xec2f380a5114e 0x2d7410c80ca814b)) (q (w 0x222c44d902b103a 0x2540528887112e 0x9c2f3805501de 0x6343b880bc80ab) (w 0x28ec27d84f70126 0xc2c18387e3183a 0x3c1c815881d07be 0x256083859f16ba))) (q (q (w 0xc1c48e8c791bc9 0x2d742c280b10616 0xca052c1072056 0x1ce439e86f30dee) (w 0x37f2019c1070006 0x32fc781807104c2 0xc70380631656 0x1960838064815b)) (q (w 0xec06f80031056 0x1d342f140b1815a 0x23846658a61178e 0x2c445388e311ba) (w 0x1ae4001882b004e 0x2c602a80ad01be 0xec058806511d5 0x20ac02a80df015a)))) (q (q (q (w 0xdc06240658006 0x15401740ad8006 0x2c45ec80948163 0xc41580ad0076) (w 0x9447040b180aa 0x19405680b1004b 0x154262802700aa 0xc06c802e80cb)) (q (w 0xcc021402f80aa 0x3abc2c38fa30092 0x41c4b1897111a2 0x179c017803b17b2) (w 0x23ba017c05500ca 0x229c47188e702ca 0x15403285e7005e 0x16e417d402f8d72))) (q (q (w 0x226c451837d0432 0xc017888b1fc6 0x212017c06500aa 0x25c44a789870222) (w 0x2f6404b403397b2 0x1dd2021c0330076 0x2d74783846f1f3a 0x2e9c14c85090a0a)) (q (w 0x238c47088f111de 0xbc49e8043114e 0x9c02a8065098a 0x37c3bd402f8556) (w 0x185418780d68087 0x1ec24083328093 0x41c7658587108a 0x1d6202ac8ef1d5e)))))) (q (q (q (q (q (w 0xc6c18b8fcd04d6 0x14cc6078e4b0f72 0xaa473786d903ce 0x1ae4001886f040a) (w 0x238c45380ef0c2a 0xd2c467856880cb 0x1940c0853b2152 0x298447080430c2a)) (q (w 0x15402480ef00f2 0x10c3bd80790076 0x12601780ef004e 0x39401d8079007d) (w 0x3bc02180491fc6 0x251a01fc02f004e 0x21ea021c91f01b6 0x375c4aa809d01c6))) (q (q (w 0x12642e86f70346 0x38040478ca51d35 0x13bc6bc80430092 0x3a1408b80f501fa) (w 0xc0148d7f164e 0x3dc013802f19de 0x2e005802f19de 0x20f4021c293190d)) (q (w 0x23044aa88c50c32 0x3094004404992a6 0x19c03d807d050e 0x1f1c02482190346) (w 0x217440d8a1f0de6 0xa47428d7f19de 0x26013802f0006 0x186402180851079)))) (q (q (q (w 0xcb41958a17073e 0x1c5408384b9060a 0x2c01480090076 0xfc001802f19de) (w 0x18640214009804e 0x20b47428add1b8a 0x23c414c88c508be 0x2445388e311c2)) (q (w 0xc017800b0052 0x23f2004c027007e 0x2dc420c826b0e3e 0xc2c7428add0972) (w 0x2d741ea8dc1060a 0x117c82e8a650ebe 0x396445288192056 0x221c44b888b1e4e))) (q (q (w 0xa4001869b0012 0xbc31880270bce 0x406c3614009807e 0x288c5328ead125e) (w 0x83c179874f0e96 0xa7c30085d10b5e 0x17ec1f5866b001a 0xd2433081350cd2)) (q (w 0x1fdc1d084e904c2 0x381c03180f515f6 0x2e001836100b2 0x247c49781431259) (w 0x2c01d81070aee 0x2401f802f004e 0x2fc003400b8032 0xd8400587c519aa))))) (q (q (q (q (w 0x1e01780270006 0x55c005c06b02e5 0x23c412d86df001b 0x229c47188e111de) (w 0x1c01f80270066 0x50c4b940198012 0x41c0428971128e 0x6401d8025005f)) (q (w 0x2401f8027000e 0x1e1558009127a 0x18a004c30f1d5d 0xc28940198006) (w 0x29c36c40258052 0x73c00340278c2a 0x27ac02780908067 0x4041d386f9051e))) (q (q (w 0x270c4e588090212 0x13f410c85b91f86 0x221c415889b1fc6 0xac40138fd90066) (w 0xc82182a9004a 0x12b40d08ad10152 0x2642cc4025800e 0x5bc204875d05c6)) (q (w 0x1c56880032086 0x32b47b18b70804f 0x4dc07180710082 0xc014811902de) (w 0x288c7178530807f 0xbcc3a8874f0916 0x38c7ea803e8083 0x8640148041053e)))) (q (q (q (w 0x20ac572816f1136 0x1be476b403f8006 0x9ac7af87330f9a 0x40409d82490dda) (w 0x21c046803f01ea 0x179c7ec908113fe 0x86444384ad037e 0x410c0d0882b1136)) (q (w 0xfe0148003000e 0xd146bf8e8516e1 0xa40139045007e 0x1c56880032086) (w 0x40412440278066 0xc0188f5f011a 0xdd40af86c8807f 0x1122020c30b060e))) (q (q (w 0xfc02082f10202 0x12b4145903b009e 0x293c3e38a3b0432 0x206c40e8a650de6) (w 0x179c0138e591032 0x1140d08ad10152 0x225c4438007004a 0xc019882b1136)) (q (w 0x200c379850a804f 0x3f8c27e881b1382 0x226c10c80270562 0xcc44388971056) (w 0xc0d08025008a 0x1e1558007095a 0x172012c0030165 0x9e0b780031062))))))))) (q (q (q (q (q (q (q (w 0xce53d83e301e5 0xc19882770d39 0x3fec60d892e807f 0x49405a89271eba) (w 0x9400180370956 0x3bfc04a8f5c8083 0x15dc815875f1e0e 0x1a6c020803b020e)) (q (w 0x2602020c01f004a 0x1dbc7838bfd017a 0x24c0c683b10efa 0x1f8c51d80890f6e) (w 0xc2c183804d0f2a 0x20742c284fb09ee 0x38b45ae890f2056 0x144434d80030aee))) (q (q (w 0x940b781810b3e 0x9c01d80030aae 0xca013c01f0082 0x28dc1348bfb076e) (w 0xc33f8001025a 0x362413985570172 0x158a019c00314e2 0x9a41a883270852)) (q (w 0x32dc255849b119a 0x10600180f10052 0x41c815808501f5 0x9c01980410076) (w 0x40044e8892e8087 0x14cc1f580a314fa 0x263c59a83a10cd6 0x12ac4c48cc300ba)))) (q (q (q (w 0x25b2024c00301e2 0x23044b5897300a6 0x12401d808512a6 0xcc021816f0aae) (w 0x2fe2019c0270006 0x28ac59a809f1a36 0x32dc25589890082 0x10600180f10a22)) (q (w 0x10401d808101d5 0x9c0788033007e 0x23c2013c0070006 0x23ac012803380a2) (w 0x167c47488a70d36 0x373c0f2402584ea 0xf41148145006a 0x4419b8e47076e))) (q (q (w 0x35446e8001025a 0x362413981bd056a 0x21bc00288f114e2 0x1c07888e90052) (w 0x19f2002c8eb0006 0x25f2008c2a90aaa 0x11cc31b81230b7a 0x3c1c81587e90fc6)) (q (w 0x1400888f10c06 0x238c453869b11d6 0xc473800711d2 0x3624283812e800b) (w 0x12c4a040358006 0xd4478808111ba 0x9447380f1000a 0x9c45381930076))))) (q (q (q (q (w 0xbf2002c0070006 0x33b421a8a7b0ba6 0x1abc3238ddd059a 0xc01480690cfe) (w 0x249c458810e804b 0x2d7400a8f070fc6 0xdc09280572056 0x562cf80030d36)) (q (w 0x15dc4c08095125d 0x26bc5c04027820e 0x83472289491296 0x1f0c3c1805f1042) (w 0x9c1a98bfd03f2 0x20c049818d1e0e 0x1f8c5278a3b0dee 0xc2c18387d70f62))) (q (q (w 0x207442e85770b0a 0x2d7440c902b1036 0xc00a803b020e 0x1c012859f0d36) (w 0xe1a00ac01f000a 0x362415a80a10116 0x212012c00314e2 0x6341b5821903e2)) (q (w 0x1f8c51d80890126 0x207407c830b060e 0x9e5ae8f072056 0x1a6c0128003024a) (w 0x9c042896c806b 0x9401a803b020e 0x1c00280150d36 0xcc4037869c804f)))) (q (q (q (w 0x140475640358006 0x17b4148403d925e 0x3a742d58b730352 0x249448f89270756) (w 0xe84245803d033e 0x2e407a84f309de 0x28ec40d87c70006 0x7ea01ec81d1446)) (q (w 0x259c46a88d7118a 0x22ec2008072807f 0x10e2998539128a 0x20c0f588f302bd) (w 0x5cc00b828b0616 0x37041ea88fd16ba 0x10c2b7905d07da 0x106407e8103007e))) (q (q (w 0x28c0f389dd022e 0xd4198869b007a 0x2e2c0148d7f0032 0x1ec43af86df0006) (w 0x299440e8a3b2056 0x5400380271032 0xf8408b4017800a 0xec0838b5d060a)) (q (w 0x541988027002e 0x16dc83d40158006 0x180416b8a7b060a 0x191c1668ced1092) (w 0xa4034867f0d5e 0x23ac01988eb0006 0x1c47488a70d36 0x48a00bc2750b3e)))))) (q (q (q (q (q (w 0x180c09e85bb2056 0x23ac01288f10a72 0x2384471869b0006 0xac1c3401991ce) (w 0xc53882b50142 0x1d41678f38804b 0x37140c8841b029e 0xa46bf811b04b6)) (q (w 0x23c4001833111c2 0x332c0ae88dc804f 0xe541cc8c228057 0x9c01d802b023a) (w 0x231414c882d08be 0x239c47088e3114e 0x23a400c80030662 0x5c00c802511e2))) (q (q (w 0x1c002801511d2 0x3b410a88a4800b 0xc44b8887113e 0x1444e888b002b) (w 0x227200bc01f000e 0x2a4200ac007002a 0x47c448401980de 0xec040894d15ca)) (q (w 0x229400188970082 0x2dca00fc88b0032 0x23f43b885e9097e 0x39647938ba707aa) (w 0x1f4c2e5801f112a 0xf840fc86f10832 0xc2c183824d0972 0x29943e38a3b060a)))) (q (q (q (w 0x206440d881d16ba 0x543188019114a 0x227400b889b0432 0x1444388971116) (w 0x1600380030d36 0x15dc7f38095211d 0xec0838b5d0186 0x16c00e4015815a)) (q (w 0x3d644a783070112 0x167c5ec8b5d05aa 0x1f8c049875f1e0e 0x207451d818d2056) (w 0x560028015098a 0x238c665802105e9 0x3b941a188a8802f 0x417422f8f870a66))) (q (q (w 0x41948b5d118a 0x64c01d8a61002e 0x23bc47188a70006 0x5e00a88eb000a) (w 0x22404189f31749 0x206c16a8a4f00f6 0x11bc01b803b14c2 0xca422f8bc708e6)) (q (w 0x23bc475801711c2 0x1400a88a711c6 0xadc0a981d8802b 0x1b6200bc0030956) (w 0xcec18086210aa2 0x12ac00b8da50cca 0xed411240178006 0x1ec1fd80dd072a))))) (q (q (q (q (w 0xec08385770b0a 0x5e00a8005002e 0x24aa00cc5771045 0xfc44428c1f0af2) (w 0x25e44a7892d011e 0x3d45ec896311a2 0x1c0028019003b 0x91200fc037002e)) (q (w 0xc3c7c3894f01d2 0xc42e8b5d0dee 0x161400c807d00de 0x5c00f803b020e) (w 0x1da00bc015000a 0xdb42958dc503ea 0x2314299845f1f0e 0xec243909f0176))) (q (q (w 0x229c00a80030326 0x5c00288ef11c6 0xaa409880c6803f 0x332c46e87ab10de) (w 0x23a40018029006e 0x1da010c8e1000e 0xbfc22f8f870a56 0x427c05d88c50a66)) (q (w 0x2384010803b090e 0x229c47188ef003e 0x540028003002e 0xc2ab8018802f) (w 0xd0a00fc037000a 0xd3415a84b108f6 0x40018845016e 0x1ec03e801917b2)))) (q (q (q (w 0x7c01d81070b0a 0x2a00fc015000a 0x2e36f80c301fe 0x23bc47881930076) (w 0xc00f88a711c6 0x18200fc017000a 0x2f644bc892d011e 0x7c002801901ea)) (q (w 0x8601b8007002e 0x3ad40f489630149 0x2d741ef8737061e 0x22408380030dbe) (w 0x6406781070b0a 0x14010803b020e 0x22a200cc017003e 0x66c03680e718f6))) (q (q (w 0x20b40a781e3033a 0x332c46e807f0f4a 0x1f5401b85390052 0x21bc24388e10006) (w 0x14e4659834b06aa 0x23a447788f111c2 0x5400b801f0032 0x5600280070006)) (q (w 0x1e1a00bca5916d9 0x2604780170012 0xa7c0048fcb16c1 0xc2ab8003119a) (w 0x9a2004c015000a 0x23340048001008e 0x2601480030956 0x41c061808512e1))))))) (q (q (q (q (q (q (w 0x54004803b002f 0x31144a04009800a 0x332c46e905d0156 0x298401d801511ce) (w 0x1400480030326 0xa6c7c088a88033 0x23ac299834305f2 0x132482e882d08be)) (q (w 0x6400088c5213e 0x64c473803b14c2 0x2445388e311de 0x1400a80030d72) (w 0x6618789708013 0x238c477800b11e1 0x75401d8017114e 0x5400380030012))) (q (q (w 0x7405c4009800a 0x21412683c48017 0x3d644b883070106 0x6345ec8b5d05aa) (w 0x2c10f8e030126 0x40ac3f1875f0006 0x62005c81d1476 0xec0838b5d0766)) (q (w 0x1c00186df0016 0x2e0048005002a 0x16141f881890035 0x229c66588dd035a) (w 0x5e40e8a2311c6 0x38ec2828607015d 0xc6c18b816d0332 0x28c5ae81250832)))) (q (q (q (w 0x13645958017043e 0x238c45386b90006 0x239c47088ef11d2 0x371200bd02b0fc6) (w 0x389c737829b1f76 0x23ac299845f06da 0x3d6c84f802b0552 0x5c01d83dd032e)) (q (w 0x217441687b10dee 0x238447388c52056 0x229c47188e911de 0x1c00186b90016) (w 0x2e0048005002a 0x96c6e0830b0045 0x3d2c5ae8085049a 0x23444bc8987129e))) (q (q (w 0x40ac3af896312e2 0xbc01d881d1476 0x2c40c8a6517b2 0x1400a80070012) (w 0x2984006825a802b 0x23bc47888e1174e 0x1b7c00a88a711c6 0x24f400280090016)) (q (w 0x234a002c2ab000a 0x2600882a91cde 0x22005c1cf0009 0x140019043001e) (w 0x19ac25886648013 0x3b9454d877704d2 0x117c840857d0002 0x2b4413a8fd9165a))))) (q (q (q (q (w 0x11481587e30006 0x1c828800b0012 0x92c13f4001800a 0x94c50d834b06ea) (w 0x1f8c596828b0afa 0xeec745400da056 0x38fc82290a100f6 0x3444f80810642)) (q (w 0x412419880f10432 0x6fc014816f0002 0x41440019043001e 0x206c379804515a2) (w 0x2c004881d1476 0x1c00284ad0342 0x8440b1800c8003 0x11cc1a98c93005a))) (q (q (w 0x286c31b82cb2102 0x3f6471480e1165a 0x1a6c568859f04ea 0x11481587e3110e) (w 0x28ec40d86f320a2 0x472c8007103a 0x2c00281a10012 0x95c00983ee801f)) (q (w 0x34145814f102a 0x28ec40d86f320a2 0x1c00284ad103a 0x21c0ad400d8432) (w 0x428424a84dd0752 0x40e41d283f10062 0x410c0c09051208a 0x1bcc40c8a79110e)))) (q (q (q (w 0x288c40d87c7149e 0x413400384ad103a 0x460048e59000a 0x38fc00881c70841) (w 0xcc410c800d113e 0x4826800f2092 0x24022881b0f8e 0xc0058887112e)) (q (w 0x140d0800715a2 0x171416582308003 0x410c0c08fd906ee 0x40ac3af8897110e) (w 0x3f8c4e088030cd6 0xac400584fd000e 0xe400284ad0002 0x3f8c82188030cd6))) (q (q (w 0x4158800b09fa 0x8ea004c005095a 0x3f647148b2d0b8a 0x13f44e08897110e) (w 0x414481587e3095a 0x3c2c0ff809a801b 0x1afc64683d70252 0x27040b78cdf0696)) (q (w 0x13f4401881b0de6 0x95c08481b0801f 0x26c17880c9054e 0x1bcc00182111e16) (w 0xf5c06940119036 0x410c007904d2156 0x3431889c1112e 0x11440186770022)))))) (q (q (w 0x221c7f184fd0012 0x68400082b10016 0x14256800720a2 0xbc406486ea801b) (w 0x3410c824d1406 0x1bcc51d86770022 0x11440d881d1006 0x225c7f184fd0012)) (q (w 0x4158800b110e 0x414425680030342 0xab41558007000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112 h113
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z906 82),Z1882,Z2753⟩,⟨⟨(R u23 Z310 23),Z3958,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1115 82),Z2047,Z2994⟩,⟨⟨Z528,(R Z4060 u29 29),Z528,Z528⟩,(R u95 Z1384 95),Z2231,Z3375⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2456 48) u64 64),Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,Z952,(R u34 Z1916 34),Z2793⟩,⟨⟨(R Z347 u87 87),Z3978,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1239,Z2093,Z3091⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,Z1423,Z2307,Z3489⟩,⟨Z723,Z1746,Z2598,Z3726⟩⟩,⟨⟨⟨Z185,Z3914,Z185,Z185⟩,(R u82 Z999 82),Z1962,Z2898⟩,⟨⟨Z404,Z4005,Z404,Z404⟩,(R u18 Z1290 18),(R u34 Z2122 34),Z3197⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1481,(R u48 Z2341 48),Z3553⟩,⟨(R u32 Z780 32),Z1790,Z2656,Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,(R u48 Z2013 48),(R (R (R Z2959 u113 113) u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,(R Z2191 u59 59),Z3317⟩,⟨⟨Z646,Z4148,Z646,Z646⟩,Z1535,(R Z2379 u112 112),Z3615⟩,⟨Z808,(R u98 Z1829 98),Z2696,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),Z1892,Z2762⟩,⟨⟨(R u23 Z317 23),Z3962,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1141 23),(R Z2063 u112 112),Z3001⟩,⟨⟨Z532,(R Z4064 u29 29),Z532,Z532⟩,Z1398,(R u48 Z2240 48),Z3399⟩,⟨Z702,(R u34 Z1715 34),Z2499,Z3686⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z965 u87 87),(R u98 Z1936 98),Z2801⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,Z1265,Z2100,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z559,Z4110,Z559,Z559⟩,Z1430,(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z735,Z1764,(R (R Z2619 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,(R u82 Z1009 82),(R Z1982 u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4009,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4128,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1498 u125 125),(R u48 Z2345 48),Z3572⟩,⟨(R u48 Z784 48),(R Z1795 u97 97),Z2671,Z3789⟩⟩,⟨⟨⟨Z244,Z3939,Z244,Z244⟩,(R Z1075 u87 87),(R u48 Z2019 48),(R (R (R Z2964 u113 113) u123 123) u125 125)⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,Z1349,Z2211,Z3323⟩,⟨⟨Z651,Z4152,Z651,Z651⟩,(R Z1547 u96 96),(R u63 (R u48 Z2390 48) 63),Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1850 u108 108),Z2706,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3874,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z922 23),(R Z1899 u97 97),Z2778⟩,⟨⟨Z322,Z3969,Z322,Z322⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2070,Z3010⟩,⟨⟨Z542,Z4091,Z542,Z542⟩,Z1403,Z2276,Z3452⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u98 Z1943 98),Z2859⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,Z1274,Z2109,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,(R Z1442 u96 96),(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨(R Z750 u31 31),Z1769,(R (R Z2644 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,Z1991,Z2912⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3223⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,(R u32 Z1514 32),Z2363,Z3578⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),Z2680,Z3799⟩⟩,⟨⟨⟨Z282,(R Z3945 u29 29),Z282,Z282⟩,(R u18 Z1094 18),(R u48 Z2026 48),Z2969⟩,⟨⟨(R Z509 u66 66),Z4049,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,(R u127 (R u95 Z1598 95) 127),(R u63 Z2398 63),Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,(R (R Z2722 u55 55) u61 61),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z935 23),Z1905,Z2783⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,(R (R Z1230 u87 87) u96 96),Z2083,Z3017⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u32 Z1411 32),(R Z2297 u61 61),Z3464⟩,⟨Z719,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3719⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,(R u18 Z985 18),(R u98 Z1950 98),(R (R Z2882 u24 24) u55 55)⟩,⟨⟨Z400,Z3997,Z400,Z400⟩,Z1283,(R Z2115 u97 97),Z3177⟩,⟨⟨Z575,Z4119,Z575,Z575⟩,(R u95 Z1475 95),(R u48 Z2332 48),Z3539⟩,⟨(R u95 Z762 95),Z1780,Z2652,Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1048 u29 29),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4034 u29 29),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),Z2170,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,(R Z1525 u29 29),Z2375,Z3602⟩,⟨(R u48 Z795 48),(R u34 Z1813 34),Z2691,Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3954,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2040,Z2989⟩,⟨⟨Z519,(R Z4055 u29 29),Z519,Z519⟩,Z1370,Z2226,Z3339⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u48 Z2446 48),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),Z1875,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3860,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),Z1886,Z2755⟩,⟨⟨(R u23 Z314 23),Z3959,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1120 82),Z2053,Z2995⟩,⟨⟨Z529,(R Z4061 u29 29),Z529,Z529⟩,(R Z1391 u123 123),Z2233,Z3380⟩,⟨⟨Z680,Z4165,Z680,Z680⟩,(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2458 48) u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,(R u34 Z1917 34),Z2794⟩,⟨⟨(R Z349 u87 87),Z3979,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1251,Z2094,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,Z1424,Z2309,Z3491⟩,⟨Z724,Z1751,Z2604,Z3733⟩⟩,⟨⟨⟨Z186,Z3915,Z186,Z186⟩,(R u82 Z1000 82),Z1965,Z2901⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z612,Z4125,Z612,Z612⟩,(R u95 Z1485 95),(R u48 Z2342 48),Z3559⟩,⟨(R u48 Z781 48),Z1791,Z2664,Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u87 87),Z2014,(R (R (R Z2960 u113 113) u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R Z2193 u59 59),Z3318⟩,⟨⟨Z647,Z4149,Z647,Z647⟩,Z1536,(R Z2381 u112 112),Z3616⟩,⟨Z814,(R u98 Z1837 98),Z2697,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z914 82),Z1893,Z2767⟩,⟨⟨Z318,Z3964,Z318,Z318⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2064,Z3003⟩,⟨⟨Z536,Z4079,Z536,Z536⟩,(R u32 Z1399 32),(R u48 Z2241 48),Z3424⟩,⟨Z703,(R u34 Z1719 34),Z2511,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u87 87),(R u98 Z1937 98),Z2802⟩,⟨⟨(R Z377 u24 24),(R Z3985 u29 29),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1267,Z2102,Z3112⟩,⟨⟨Z560,Z4111,Z560,Z560⟩,Z1436,(R Z2324 u111 111),Z3498⟩,⟨(R Z747 u31 31),Z1765,(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3919,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1010 82),(R Z1983 u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4010,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3220⟩,⟨⟨(R Z616 u108 108),Z4129,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1500,Z2354,Z3574⟩,⟨(R u32 Z785 32),(R Z1796 u97 97),Z2673,Z3791⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3940,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1076,(R u48 Z2020 48),Z2965⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,Z1355,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3324⟩,⟨⟨Z652,Z4153,Z652,Z652⟩,(R Z1548 u96 96),(R u63 (R u48 Z2392 48) 63),Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2710,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u23 Z924 23),(R Z1900 u97 97),Z2779⟩,⟨⟨Z328,Z3970,Z328,Z328⟩,Z1224,Z2076,Z3013⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,Z1404,Z2283,Z3460⟩,⟨Z715,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z973 18),(R u98 Z1944 98),Z2871⟩,⟨⟨Z383,Z3994,Z383,Z383⟩,Z1277,(R Z2111 u97 97),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z564,Z4116,Z564,Z564⟩,(R Z1443 u96 96),Z2329,Z3524⟩,⟨(R u95 Z753 95),Z1777,(R (R Z2645 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3924 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1997,Z2922⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z620,Z4141,Z620,Z620⟩,(R u32 Z1515 32),Z2364,Z3579⟩,⟨(R u48 Z790 48),(R u34 Z1802 34),Z2681,Z3800⟩⟩,⟨⟨⟨Z283,Z3949,Z283,Z283⟩,(R u18 Z1095 18),(R u48 Z2028 48),Z2971⟩,⟨⟨(R Z510 u66 66),(R Z4051 u29 29),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3333⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2399 63),Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,(R (R Z2724 u55 55) u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z936 23),(R u34 Z1906 34),Z2787⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,(R (R Z1232 u87 87) u96 96),Z2088,Z3071⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R u32 Z1412 32),(R Z2299 u61 61),Z3465⟩,⟨Z720,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3721⟩⟩,⟨⟨⟨Z175,Z3911,Z175,Z175⟩,(R u18 Z986 18),Z1955,(R (R (R Z2883 u24 24) u55 55) u64 64)⟩,⟨⟨Z401,Z3998,Z401,Z401⟩,Z1285,(R Z2116 u97 97),Z3194⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,(R u95 Z1476 95),(R u48 Z2333 48),Z3540⟩,⟨(R u95 Z767 95),Z1781,Z2653,Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),Z2172,(R Z3228 u125 125)⟩,⟨⟨(R Z639 u29 29),Z4145,(R Z639 u29 29),(R Z639 u29 29)⟩,Z1532,(R Z2376 u112 112),Z3603⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1814 34),Z2692,Z3810⟩⟩,⟨⟨⟨Z300,Z3955,Z300,Z300⟩,(R u82 Z1109 82),Z2041,Z2990⟩,⟨⟨Z522,(R Z4057 u29 29),Z522,Z522⟩,(R u95 Z1372 95),(R u48 Z2228 48),Z3341⟩,⟨⟨Z664,Z4161,Z664,Z664⟩,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R u48 Z2448 48),Z3649⟩,⟨(R u82 Z901 82),Z1877,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),Z1887,Z2756⟩,⟨⟨Z315,Z3960,Z315,Z315⟩,(R u82 Z1121 82),Z2056,Z2997⟩,⟨⟨Z530,(R Z4062 u29 29),Z530,Z530⟩,Z1394,(R u48 Z2235 48),Z3384⟩,⟨⟨Z681,Z4166,Z681,Z681⟩,(R u34 (R u1 Z1669 1) 34),(R (R u48 Z2459 48) u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u34 Z1922 34),Z2795⟩,⟨⟨(R Z350 u87 87),Z3980,(R Z350 u87 87),(R Z350 u87 87)⟩,(R Z1256 u29 29),Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1428,Z2311,Z3493⟩,⟨Z726,Z1754,(R (R Z2615 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3916,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1007 82),Z1971,Z2904⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4126,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u95 Z1487 95),(R u48 Z2343 48),Z3560⟩,⟨Z782,Z1792,Z2665,Z3784⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1071 u87 87),(R u48 Z2016 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,Z1343,(R Z2195 u59 59),Z3319⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,Z1545,(R u63 (R u48 Z2385 48) 63),Z3617⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1838 98),Z2699,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R Z916 u66 66) 82),Z1894,Z2768⟩,⟨⟨(R u23 Z319 23),(R Z3965 u29 29),(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2065,Z3004⟩,⟨⟨Z539,Z4081,Z539,Z539⟩,(R u32 Z1400 32),(R u48 Z2242 48),Z3445⟩,⟨Z704,(R u34 Z1720 34),Z2512,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z969 u87 87),(R u98 Z1938 98),Z2804⟩,⟨⟨(R Z378 u24 24),(R Z3986 u29 29),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1268,Z2103,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z561,Z4112,Z561,Z561⟩,Z1440,(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R Z748 u31 31),Z1766,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3745⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3920,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),(R Z1984 u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4011,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u98 Z2151 98),Z3221⟩,⟨⟨(R Z617 u108 108),Z4130,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u32 Z1512 32),Z2361,Z3575⟩,⟨(R u48 Z786 48),Z1799,Z2678,Z3792⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R u18 Z1081 18),Z2021,Z2966⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2218 u108 108) u111 111),Z3325⟩,⟨⟨Z653,Z4154,Z653,Z653⟩,(R u127 (R u95 Z1592 95) 127),(R u63 Z2394 63),Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,Z2719,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,Z926,(R Z1901 u97 97),Z2781⟩,⟨⟨Z330,Z3971,Z330,Z330⟩,Z1227,Z2077,Z3015⟩,⟨⟨Z544,Z4095,Z544,Z544⟩,(R u32 Z1406 32),Z2285,Z3462⟩,⟨Z716,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3706⟩⟩,⟨⟨⟨Z139,Z3907,Z139,Z139⟩,(R u18 Z974 18),(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z385,Z3995,Z385,Z385⟩,Z1280,(R Z2112 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,(R Z1445 u96 96),(R u48 Z2330 48),Z3525⟩,⟨(R u95 Z756 95),Z1778,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3928,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1027 23),(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨(R u65 Z440 65),Z4015,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,(R u32 Z1516 32),Z2365,Z3582⟩,⟨(R u48 Z792 48),(R u34 Z1810 34),Z2682,Z3801⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u82 Z1103 82),(R u48 Z2031 48),Z2977⟩,⟨⟨Z512,(R Z4053 u29 29),Z512,Z512⟩,(R u95 Z1368 95),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨⟨Z658,Z4158,Z658,Z658⟩,(R u32 Z1618 32),(R u63 Z2401 63),Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,(R (R Z2726 u55 55) u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,Z941,(R u34 Z1910 34),Z2788⟩,⟨⟨Z341,Z3976,Z341,Z341⟩,(R (R Z1233 u87 87) u96 96),Z2089,Z3086⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,(R u32 Z1413 32),(R Z2300 u61 61),Z3467⟩,⟨Z721,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3722⟩⟩,⟨⟨⟨Z176,Z3912,Z176,Z176⟩,(R u82 Z997 82),Z1958,(R (R (R Z2884 u24 24) u55 55) u64 64)⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,Z1286,Z2117,Z3195⟩,⟨⟨Z594,Z4121,Z594,Z594⟩,Z1478,Z2337,Z3542⟩,⟨(R Z772 u111 111),Z1782,Z2654,Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),Z2174,(R Z3229 u128 128)⟩,⟨⟨(R Z643 u29 29),Z4146,(R Z643 u29 29),(R Z643 u29 29)⟩,Z1533,(R Z2377 u112 112),Z3613⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1826 98),Z2693,Z3813⟩⟩,⟨⟨⟨(R u23 Z308 23),Z3956,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1113 82),Z2043,Z2991⟩,⟨⟨Z524,(R Z4058 u29 29),Z524,Z524⟩,(R u95 Z1373 95),(R u48 Z2229 48),Z3352⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R u48 Z2450 48),Z3651⟩,⟨(R u82 Z902 82),Z1880,(R (R Z2750 u119 119) u125 125),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),Z1888,Z2757⟩,⟨⟨(R u23 Z316 23),Z3961,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1126,(R Z2059 u112 112),Z2998⟩,⟨⟨Z531,(R Z4063 u29 29),Z531,Z531⟩,(R u32 Z1395 32),(R u48 Z2236 48),Z3397⟩,⟨⟨Z695,Z4167,Z695,Z695⟩,(R u34 Z1714 34),(R (R u48 Z2460 48) u64 64),Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z964 u87 87),(R u98 Z1932 98),Z2799⟩,⟨⟨(R Z352 u87 87),Z3983,(R Z352 u87 87),(R Z352 u87 87)⟩,(R Z1260 u29 29),Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z558,Z4109,Z558,Z558⟩,Z1429,Z2320,Z3495⟩,⟨Z729,Z1763,(R (R Z2616 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3917,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1008 82),(R Z1979 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4127,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1490,(R u48 Z2344 48),Z3561⟩,⟨(R u32 Z783 32),(R Z1794 u97 97),Z2670,Z3787⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1072 u87 87),Z2017,(R (R Z2963 u113 113) u125 125)⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,Z1344,(R Z2196 u59 59),Z3321⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,Z1546,(R u63 (R u48 Z2388 48) 63),Z3618⟩,⟨Z830,(R u98 Z1841 98),Z2700,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1898,Z2776⟩,⟨⟨(R u23 Z320 23),Z3967,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2067,Z3007⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,(R u32 Z1401 32),Z2247,Z3449⟩,⟨Z710,(R u34 Z1723 34),Z2513,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3902 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u98 Z1942 98),Z2805⟩,⟨⟨Z380,Z3991,Z380,Z380⟩,Z1271,Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z562,Z4113,Z562,Z562⟩,(R Z1441 u96 96),(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨(R Z749 u31 31),Z1768,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3921,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),Z1985,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4012,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R u98 Z2152 98),Z3222⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u32 Z1513 32),Z2362,Z3577⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1800 34),Z2679,Z3793⟩⟩,⟨⟨⟨Z276,Z3944,Z276,Z276⟩,(R u18 Z1083 18),(R u48 Z2025 48),Z2968⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3327⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63),Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,(R (R Z2721 u55 55) u61 61),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z934 23),(R Z1903 u97 97),Z2782⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R (R Z1229 u87 87) u96 96),Z2080,Z3016⟩,⟨⟨Z545,Z4097,Z545,Z545⟩,(R u32 Z1407 32),Z2294,Z3463⟩,⟨Z718,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3716⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3908,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z984 18),(R u98 Z1949 98),(R (R (R Z2881 u24 24) u55 55) u64 64)⟩,⟨⟨Z387,Z3996,Z387,Z387⟩,Z1282,(R Z2114 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R u95 Z1474 95),(R u48 Z2331 48),Z3536⟩,⟨(R u95 Z758 95),Z1779,Z2647,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3929,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1039 23),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),(R Z2166 u108 108),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z631,Z4143,Z631,Z631⟩,Z1520,Z2374,Z3586⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1811 34),Z2690,Z3803⟩⟩,⟨⟨⟨Z288,Z3951,Z288,Z288⟩,(R u82 Z1107 82),Z2034,Z2978⟩,⟨⟨Z518,(R Z4054 u29 29),Z518,Z518⟩,Z1369,(R u48 Z2224 48),Z3337⟩,⟨⟨Z659,Z4159,Z659,Z659⟩,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R u63 Z2402 63),Z3642⟩,⟨(R u18 Z890 18),Z1874,Z2736,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u34 Z1911 34),Z2789⟩,⟨⟨Z344,Z3977,Z344,Z344⟩,Z1235,Z2091,Z3087⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,Z1418,(R Z2302 u61 61),Z3488⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3725⟩⟩,⟨⟨⟨Z184,Z3913,Z184,Z184⟩,(R u82 Z998 82),Z1959,Z2897⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,Z1288,(R u34 Z2119 34),Z3196⟩,⟨⟨Z597,Z4122,Z597,Z597⟩,Z1479,Z2339,Z3543⟩,⟨Z777,Z1789,Z2655,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,Z2011,Z2948⟩,⟨⟨(R u65 Z449 65),Z4039,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),Z2185,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,Z1534,(R Z2378 u112 112),Z3614⟩,⟨Z805,(R u98 Z1828 98),Z2695,Z3816⟩⟩,⟨⟨⟨Z309,Z3957,Z309,Z309⟩,(R u82 Z1114 82),Z2044,Z2992⟩,⟨⟨Z525,(R Z4059 u29 29),Z525,Z525⟩,(R u95 Z1379 95),(R u48 Z2230 48),Z3353⟩,⟨⟨Z670,Z4163,Z670,Z670⟩,(R u34 (R u1 Z1663 1) 34),(R u48 Z2453 48),Z3661⟩,⟨(R u82 Z903 82),Z1881,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
