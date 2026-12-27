import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2564823 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 132503030849709) (lf 12765570287405265141786) (lf 3383707)) (node (lf 47830433718291) (lf 3825541145) (lf 127558852591782) (lf 15435874339)) (node (lf 720663361889681550) (lf 56630687948871) (lf 16712016089) (lf 720663361889681550)) (node (lf 15637815465) (lf 1728595) (lf 3211577) (lf 15637815465))) (node (node (lf 2885804043) (lf 92487031301390908245950482) (lf 761933) (lf 126453501706256)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 1630362445917470762) (lf 113262180548666)) (node (lf 270365) (lf 15638143177) (lf 3227907) (lf 270365)) (node (lf 129204361732267) (lf 5973385299) (lf 3342663) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 7852236853) (lf 6375989279) (lf 15369175064)) (node (lf 50029859659787) (lf 4094124077) (lf 1080994218402152620) (lf 16107814990)) (node (lf 1482921) (lf 128656686547147) (lf 3244315) (lf 1482921)) (node (lf 11611234445) (lf 48934106587159) (lf 3375457) (lf 11611234445))) (node (node (lf 792713258540826760) (lf 1396146674501828630) (lf 860261) (lf 100066161770526)) (node (lf 85837127663781805736280076) (lf 175925887369248) (lf 134156727894226) (lf 15704342629)) (node (lf 15503532199) (lf 1062970472097464460) (lf 3326245) (lf 15503532199)) (node (lf 1360113478899384334) (lf 5973286937) (lf 3244397) (lf 1360113478899384334)))) (node (node (node (lf 1237135) (lf 132503030833297) (lf 120960977551514) (lf 3506559)) (node (lf 30238650327059) (lf 101717107875993) (lf 136905372803303) (lf 2031651)) (node (lf 87421510402190) (lf 127008023060679) (lf 1121530463204868280) (lf 87421510402190)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3522875) (lf 8560118009301034123400))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 121510666338508) (lf 16644177936)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 129207851638955) (lf 16107651130)) (node (lf 88521357631641) (lf 50033081294923) (lf 3326211) (lf 88521357631641)) (node (lf 128654538801323) (lf 5973385237) (lf 3490127) (lf 128654538801323))) (node (node (lf 11745239183) (lf 16443154611) (lf 729121) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 499757) (lf 132507057856689) (lf 15369683030)) (node (lf 1368103) (lf 630859) (lf 3490077) (lf 1368103)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3539297) (lf 15906250925))) (node (node (lf 1812111379) (lf 101717107859607) (lf 1908965) (lf 117658348077086)) (node (lf 121508719763613) (lf 680003) (lf 2007157) (lf 16241279077)) (node (lf 15503646887) (lf 12322848423038629232654) (lf 3162411) (lf 15503646887)) (node (lf 96768768688294) (lf 136903762043081) (lf 3424627) (lf 96768768688294)))) (node (node (node (lf 1630359) (lf 1466419) (lf 6241869901) (lf 86871082516496)) (node (lf 10671562903) (lf 136901614182553) (lf 136904835915945) (lf 113261912113206)) (node (lf 18144022437905) (lf 14430101703) (lf 208914994659388) (lf 18144022437905)) (node (lf 58827831877675) (lf 102158438020455122562727954) (lf 3506497) (lf 58827831877675))) (node (node (lf 1171471) (lf 133053390684339) (lf 778327) (lf 95667712540696)) (node (lf 1269787) (lf 103366643761306) (lf 1062978719843958954) (lf 15704342595)) (node (lf 88521290514584) (lf 58829979607051) (lf 3514795) (lf 88521290514584)) (node (lf 4094009387) (lf 14295916693) (lf 3424599) (lf 4094009387))) (node (node (lf 113811198713999) (lf 16443220149) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 120409073901723) (lf 103916332548268) (lf 64329148555315) (lf 14630559834)) (node (lf 56628540203047) (lf 630797) (lf 3473695) (lf 56628540203047)) (node (lf 8707709976289488486540) (lf 118761685926038) (lf 3424615) (lf 8707709976289488486540))) (node (node (lf 3422773267) (lf 101167352135830) (lf 1612345848116297798) (lf 126454441230366)) (node (lf 8117414155484147122316) (lf 1745097) (lf 136905641320661) (lf 128658296356966)) (node (lf 3825606697) (lf 13893157006) (lf 3457327) (lf 3825606697)) (node (lf 1450033) (lf 136903761928345) (lf 3449251) (lf 1450033)))) (node (node (node (lf 11342651529) (lf 32439284424723) (lf 6241869901) (lf 113259361976336)) (node (lf 14429659287) (lf 33539064487963) (lf 1925227) (lf 126456051843126)) (node (lf 270367) (lf 7047028807) (lf 2031856) (lf 270367)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 3195205) (lf 90067113590792198824411146))) (node (node (lf 43433863553039) (lf 4094107701) (lf 6376087631) (lf 113259898847256)) (node (lf 50031738724379) (lf 4094124077) (lf 13429720636300764741676) (lf 117661569302606)) (node (lf 417827) (lf 129206509478091) (lf 3244303) (lf 417827)) (node (lf 7315267629) (lf 14832803989) (lf 3391835) (lf 7315267629))) (node (node (lf 113811198828687) (lf 31339772796951) (lf 128658297356515) (lf 16107405340)) (node (lf 119859250970779) (lf 4094042145) (lf 1666395641519816754) (lf 16107913306)) (node (lf 11745435815) (lf 13758980237) (lf 3195173) (lf 11745435815)) (node (lf 26941189316623) (lf 5973401685) (lf 3342697) (lf 26941189316623))) (node (node (lf 116560313385109) (lf 3825655861) (lf 128108608643239) (lf 16644292638)) (node (lf 10551960966121102983190) (lf 125358554317000) (lf 1117027413064843444) (lf 16644915306)) (node (lf 11879653543) (lf 647185) (lf 3277107) (lf 11879653543)) (node (lf 3288702993) (lf 51133398278171) (lf 3391869) (lf 3288702993))))) (node (node (node (node (lf 1171593) (lf 97318524493969) (lf 120410684874907) (lf 3408255)) (node (lf 30238650343447) (lf 11511025036863824265240) (lf 127008761233574) (lf 15704342563)) (node (lf 87971601793174) (lf 12027736546106405347394) (lf 16712016057) (lf 87971601793174)) (node (lf 12416524425) (lf 50033618231379) (lf 3359035) (lf 12416524425))) (node (node (lf 5033287691) (lf 92487031319405306755432466) (lf 761885) (lf 128652524994576)) (node (lf 14429905047) (lf 1414163272302936090) (lf 1630362445917274154) (lf 119859250413626)) (node (lf 2214797329) (lf 15638012041) (lf 3260675) (lf 2214797329)) (node (lf 129205167038635) (lf 6241820755) (lf 3244363) (lf 129205167038635))) (node (node (lf 9961593097067841052682) (lf 12416622771) (lf 761945) (lf 126454038577176)) (node (lf 50031738740763) (lf 4094124061) (lf 1067481769849749676) (lf 16644685902)) (node (lf 1876137) (lf 128657491853515) (lf 3277083) (lf 1876137)) (node (lf 15906218155) (lf 48934106488855) (lf 3440993) (lf 15906218155))) (node (node (lf 792721505079378060) (lf 1396146674501730326) (lf 893029) (lf 102265185058846)) (node (lf 103914654638235) (lf 175925618933792) (lf 134156727894194) (lf 15705350250)) (node (lf 12282355879) (lf 1695823) (lf 3162407) (lf 12282355879)) (node (lf 1360112928808026126) (lf 12691760790363645214744) (lf 3285391) (lf 1360112928808026126)))) (node (node (node (lf 1368207) (lf 132503030800529) (lf 120410617757850) (lf 3539327)) (node (lf 47830836371475) (lf 136901614297257) (lf 132506789404873) (lf 16107552814)) (node (lf 1318945) (lf 14430052551) (lf 7852499005) (lf 1318945)) (node (lf 1400875) (lf 50033618214931) (lf 3350935) (lf 1400875))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 121510666338460) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 129758144512202) (lf 16644522042)) (node (lf 88521357631633) (lf 58829979639883) (lf 3350935) (lf 88521357631633)) (node (lf 128655344107691) (lf 14564368595) (lf 3244369) (lf 128655344107691))) (node (node (lf 13892722831) (lf 12685090997) (lf 1585318752055656480) (lf 16644243480)) (node (lf 102815008792731) (lf 499741) (lf 16175145137) (lf 126458199326806)) (node (lf 30239724216359) (lf 7315497035) (lf 3359007) (lf 30239724216359)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 3162467) (lf 12684992653))) (node (node (lf 1812127763) (lf 100617327796375) (lf 1941733) (lf 119857371365406)) (node (lf 6936696433977169445004) (lf 811075) (lf 7852679253) (lf 16242221170)) (node (lf 1384489) (lf 13893189830) (lf 3244331) (lf 1384489)) (node (lf 96768768688270) (lf 119311441666201) (lf 3277173) (lf 96768768688270)))) (node (node (node (lf 1630375) (lf 32439284441139) (lf 761947) (lf 100065222246416)) (node (lf 100615985504407) (lf 1116994424628740264) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 2214846489) (lf 15503843527) (lf 208914457788476) (lf 2214846489)) (node (lf 32438747488267) (lf 120410953392339) (lf 3522881) (lf 32438747488267))) (node (node (lf 17043571204107) (lf 1482805) (lf 778319) (lf 100065759117336)) (node (lf 17044376608787) (lf 102816283967642) (lf 129207784521898) (lf 1966147)) (node (lf 88521290481808) (lf 99739700883462732043010058) (lf 3547567) (lf 88521290481808)) (node (lf 7315234859) (lf 14832836821) (lf 3490135) (lf 7315234859))) (node (node (lf 11745353871) (lf 9002857885867424759956) (lf 106994141352965631956762658) (lf 113260167282716)) (node (lf 102265185861787) (lf 103915929829532) (lf 64329148424243) (lf 15369715802)) (node (lf 10847144907794660253730) (lf 7315496973) (lf 3490079) (lf 10847144907794660253730)) (node (lf 1433647) (lf 118761685827734) (lf 3457383) (lf 1433647))) (node (node (lf 5570256915) (lf 101167352037526) (lf 1612345848116297766) (lf 128653464518686)) (node (lf 8117414157133615890572) (lf 1876169) (lf 136905641320629) (lf 16108011622)) (node (lf 3288670217) (lf 113813011087502) (lf 3522863) (lf 3288670217)) (node (lf 3288719405) (lf 1117012018962530504) (lf 3187075) (lf 3288719405)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 6241869853) (lf 117657408552976)) (node (lf 118209782161559) (lf 33539064422427) (lf 59930564976683) (lf 128655075131446)) (node (lf 2214830105) (lf 729161) (lf 3162371) (lf 2214830105)) (node (lf 90068884478223274941366282) (lf 119861130461395) (lf 3227973) (lf 90068884478223274941366282))) (node (node (lf 25840603750411) (lf 3825639445) (lf 6376087583) (lf 117657945423896)) (node (lf 32437673615379) (lf 4094124061) (lf 132507057873101) (lf 119860592590926)) (node (lf 811043) (lf 129207314784459) (lf 3424537) (lf 811043)) (node (lf 7315365933) (lf 16443416725) (lf 3473755) (lf 7315365933))) (node (node (lf 1187857) (lf 31339772698647) (lf 133056343867619) (lf 16644276252)) (node (lf 1286173) (lf 3825606689) (lf 1666395641519685682) (lf 133055537627226)) (node (lf 127005338443943) (lf 15906611405) (lf 3227941) (lf 127005338443943)) (node (lf 25841409253391) (lf 5973401673) (lf 3359083) (lf 25841409253391))) (node (node (lf 116560313417877) (lf 3825655849) (lf 128108608413863) (lf 12214255651)) (node (lf 10551960966121102983182) (lf 1630279) (lf 16712114361) (lf 16242311282)) (node (lf 12416524455) (lf 630801) (lf 3309875) (lf 12416524455)) (node (lf 3288670225) (lf 12765570287955625001034) (lf 3416479) (lf 3288670225))))) (node (node (node (node (lf 1368201) (lf 132503030849705) (lf 120960977617098) (lf 3441023)) (node (lf 47830836387863) (lf 101717107974297) (lf 1908841) (lf 1966115)) (node (lf 87971601793166) (lf 118211393167559) (lf 16711884985) (lf 87971601793166)) (node (lf 15637881001) (lf 63227757764691) (lf 3391803) (lf 15637881001))) (node (node (lf 2885902347) (lf 102816619602099) (lf 121510733455517) (lf 16107307024)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 1630361895557480490) (lf 15369453626)) (node (lf 270361) (lf 1044953874296258696) (lf 3285391) (lf 270361)) (node (lf 129205167055019) (lf 7852433491) (lf 3342667) (lf 129205167055019))) (node (node (lf 9961593105863934074890) (lf 12685058227) (lf 6241853473) (lf 128653061865496)) (node (lf 50031738707979) (lf 499765) (lf 1080994217999302828) (lf 119861129461846)) (node (lf 1482925) (lf 128657491869899) (lf 3326235) (lf 1482925)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3490145) (lf 12685025453))) (node (node (lf 792721505079378056) (lf 1396146124410372118) (lf 958565) (lf 10603749406)) (node (lf 121506840682651) (lf 581699) (lf 134156727763122) (lf 1966181)) (node (lf 127005875364007) (lf 5302214671) (lf 3211559) (lf 127005875364007)) (node (lf 97318524510351) (lf 136903762043093) (lf 3482023) (lf 97318524510351)))) (node (node (node (lf 1630351) (lf 1080961229026328744) (lf 1810525) (lf 83572547584016)) (node (lf 47832446984211) (lf 136901614297241) (lf 132506789404841) (lf 16644423726)) (node (lf 18144022470681) (lf 15503794375) (lf 208914994790492) (lf 18144022470681)) (node (lf 32438747504683) (lf 63227757748243) (lf 3375425) (lf 32438747504683))) (node (node (lf 112161729937549) (lf 102266796671155) (lf 121510666272924) (lf 86871619387416)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 129758144512170) (lf 14362001475)) (node (lf 88521357598865) (lf 50033081278475) (lf 3449251) (lf 88521357598865)) (node (lf 1417261) (lf 14832804051) (lf 3162451) (lf 1417261))) (node (node (lf 96217938927759) (lf 12416622741) (lf 1859683) (lf 86871887822876)) (node (lf 120407194837147) (lf 103916399665309) (lf 132506990739632) (lf 16107880534)) (node (lf 56628003282983) (lf 761933) (lf 3408159) (lf 56628003282983)) (node (lf 15906349229) (lf 118761685926086) (lf 3309923) (lf 15906349229))) (node (node (lf 3422740499) (lf 828762948696850582) (lf 2007269) (lf 10604027934)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 7852679221) (lf 2031717)) (node (lf 3288670247) (lf 113813011087502) (lf 3309867) (lf 3288670247)) (node (lf 96768768655502) (lf 136903762043033) (lf 3309941) (lf 96768768655502)))) (node (node (node (lf 891803995751956616) (lf 63225610018867) (lf 6241869853) (lf 102264245534736)) (node (lf 118208171548823) (lf 1531963) (lf 9150634525732254580904) (lf 119858981978166)) (node (lf 2214846489) (lf 15503909063) (lf 3129438) (lf 2214846489)) (node (lf 58827831894059) (lf 133605092925651) (lf 3547567) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 3825639475) (lf 778271) (lf 102264782405656)) (node (lf 32437673631771) (lf 1548349) (lf 1941613) (lf 16241279043)) (node (lf 319523) (lf 99740291233316286277107722) (lf 3383707) (lf 319523)) (node (lf 4094042157) (lf 16443449557) (lf 3211609) (lf 4094042157))) (node (node (lf 13892837519) (lf 1499191) (lf 106994141370980030466244642) (lf 119857237147676)) (node (lf 119857371906203) (lf 4094107697) (lf 63228563054643) (lf 126458467762266)) (node (lf 10847144912192706764834) (lf 14832738507) (lf 3522847) (lf 10847144912192706764834)) (node (lf 26941189349415) (lf 118211594469526) (lf 3211625) (lf 26941189349415))) (node (node (lf 99516339658901) (lf 100617260679318) (lf 1612345298024710182) (lf 16107421726)) (node (lf 1302559) (lf 1745101) (lf 134706483601589) (lf 16644882534)) (node (lf 7046832169) (lf 647245) (lf 3211569) (lf 7046832169)) (node (lf 3288719401) (lf 1117012018828214424) (lf 3219847) (lf 3288719401)))) (node (node (node (lf 110511187435657) (lf 63225610002451) (lf 761941) (lf 119856431841296)) (node (lf 12282224791) (lf 32439015923739) (lf 58830516477995) (lf 16107618358)) (node (lf 2214830105) (lf 14564270279) (lf 3187075) (lf 2214830105)) (node (lf 90068884532266470469812234) (lf 133055269994707) (lf 3293509) (lf 90068884532266470469812234))) (node (node (lf 43432789794827) (lf 7852204085) (lf 6376054863) (lf 119856968712216)) (node (lf 50029859659795) (lf 499771) (lf 132507057873069) (lf 13825253454)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 3522841) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 1761367) (lf 3490139) (lf 11879686315))) (node (node (lf 6493974569610265067656) (lf 30239992635415) (lf 133056612303075) (lf 10603487262)) (node (lf 51131384569877) (lf 175925887434800) (lf 1666395090623021106) (lf 16644784218)) (node (lf 12282306727) (lf 14832738445) (lf 3260709) (lf 12282306727)) (node (lf 1360113478899417126) (lf 5973401625) (lf 3391851) (lf 1360113478899417126))) (node (node (lf 1237015) (lf 3825655833) (lf 127558852821190) (lf 13825064995)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 136905641238745) (lf 2031856)) (node (lf 15637749927) (lf 598033) (lf 3424567) (lf 15637749927)) (node (lf 11215841098488869093392) (lf 12765570287955625000986) (lf 3539325) (lf 11215841098488869093392))))) (node (node (node (node (lf 1630345) (lf 132503030849681) (lf 120960977617050) (lf 3473791)) (node (lf 47832447000599) (lf 136901614297269) (lf 1621353596925313064) (lf 16241279011)) (node (lf 87971601760398) (lf 13893181639) (lf 136904835801273) (lf 87971601760398)) (node (lf 15637749897) (lf 63228026200147) (lf 3506491) (lf 15637749897))) (node (node (lf 5033385995) (lf 133602945179827) (lf 121510733389981) (lf 133050571571216)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 130307900137643) (lf 126456320278586)) (node (lf 270353) (lf 1663051) (lf 3293443) (lf 270353)) (node (lf 102266259734699) (lf 7852466261) (lf 3457359) (lf 102266259734699))) (node (node (lf 10671497359) (lf 12148170901) (lf 761889) (lf 16107372568)) (node (lf 85232590831888008332066826) (lf 4094009373) (lf 16175177961) (lf 14362124374)) (node (lf 125356406571176) (lf 1679437) (lf 3391773) (lf 125356406571176)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 3514795) (lf 11879686285))) (node (node (lf 792721505079361672) (lf 101717107957911) (lf 1876195) (lf 113260301500446)) (node (lf 103914386186381) (lf 614467) (lf 133605831098546) (lf 1966309)) (node (lf 15503581351) (lf 5302181903) (lf 3309863) (lf 15503581351)) (node (lf 792729753094504590) (lf 119311441764505) (lf 3391859) (lf 792729753094504590)))) (node (node (node (lf 1368215) (lf 1080961228892078224) (lf 6241869909) (lf 85771570872336)) (node (lf 47832447049751) (lf 136901614280857) (lf 136904835915977) (lf 102266795671606)) (node (lf 2214846493) (lf 127008023109831) (lf 208914994790460) (lf 2214846493)) (node (lf 58827026571307) (lf 63228026183699) (lf 3473729) (lf 58827026571307))) (node (node (lf 112161730035853) (lf 133053122248883) (lf 778331) (lf 10200834072)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 129758144315562) (lf 14630469699)) (node (lf 88521223381137) (lf 58829174300683) (lf 3482023) (lf 88521223381137)) (node (lf 3288703019) (lf 16443416787) (lf 3342675) (lf 3288703019))) (node (node (lf 113810124972175) (lf 16443187381) (lf 63229100089443) (lf 100066027552796)) (node (lf 120409073885339) (lf 103916399599773) (lf 1990771) (lf 16644751446)) (node (lf 56628540153895) (lf 893005) (lf 3440927) (lf 56628540153895)) (node (lf 15906218125) (lf 972895731106496662) (lf 3342691) (lf 15906218125))) (node (node (lf 5570224147) (lf 101167352135846) (lf 1892455) (lf 15369224222)) (node (lf 8117414157133615939724) (lf 1679561) (lf 13724904574675183108148) (lf 2031845)) (node (lf 3825541159) (lf 13893189774) (lf 3359023) (lf 3825541159)) (node (lf 96218677297294) (lf 136903762026649) (lf 3252619) (lf 96218677297294)))) (node (node (node (lf 10268844169) (lf 63225878454323) (lf 6241869909) (lf 9664225296)) (node (lf 12282175639) (lf 33539064487979) (lf 9150666052578913616040) (lf 12214640694)) (node (lf 2214846481) (lf 598087) (lf 2040049) (lf 2214846481)) (node (lf 58827026554891) (lf 133605361361107) (lf 3178821) (lf 58827026554891))) (node (node (lf 43432789811215) (lf 4094074931) (lf 6376087639) (lf 10201096216)) (node (lf 50029859676187) (lf 4094124085) (lf 7315742765) (lf 2031683)) (node (lf 352291) (lf 120410416455883) (lf 3211535) (lf 352291)) (node (lf 3288702989) (lf 16443482325) (lf 3359067) (lf 3288702989))) (node (node (lf 13892968591) (lf 31339772796967) (lf 133606435250403) (lf 126454307012636)) (node (lf 119859250954395) (lf 4094107681) (lf 1666395641519816786) (lf 128657491050586)) (node (lf 100617059377319) (lf 15906480331) (lf 3178789) (lf 100617059377319)) (node (lf 26941189349391) (lf 1777753) (lf 3309929) (lf 26941189349391))) (node (node (lf 117108525703317) (lf 1515577) (lf 128108608643271) (lf 133051511095326)) (node (lf 17044242358287) (lf 1876173) (lf 1103514964915290292) (lf 16108044394)) (node (lf 7046897705) (lf 647241) (lf 3162419) (lf 7046897705)) (node (lf 3288719377) (lf 1794139) (lf 3375485) (lf 3288719377)))) (node (node (node (lf 1812062219) (lf 92484965266054652776169490) (lf 6241820701) (lf 15369109520)) (node (lf 14429708439) (lf 1414163272303001642) (lf 1630362445917470794) (lf 16644489270)) (node (lf 2214830097) (lf 15638012103) (lf 3195139) (lf 2214830097)) (node (lf 102816082665643) (lf 133055538430163) (lf 3342661) (lf 102816082665643))) (node (node (lf 43433863536651) (lf 4094074901) (lf 6376054815) (lf 10201374744)) (node (lf 32437673615371) (lf 4094124085) (lf 130307900154029) (lf 126457662455886)) (node (lf 1417385) (lf 119860593524939) (lf 3162395) (lf 1417385)) (node (lf 12684992683) (lf 48934106587207) (lf 3318163) (lf 12684992683))) (node (node (lf 720655664502898824) (lf 1396146674501828646) (lf 827491) (lf 95668115193886)) (node (lf 85837127663781805736280084) (lf 175925887434784) (lf 133605898215603) (lf 15436914790)) (node (lf 127005875314855) (lf 15906480269) (lf 3309861) (lf 127005875314855)) (node (lf 1360113478899417102) (lf 5973385241) (lf 3457387) (lf 1360113478899417102))) (node (node (lf 17044108140563) (lf 3825639449) (lf 127558852821158) (lf 14630469667)) (node (lf 720663361889681550) (lf 56630687899719) (lf 136905641107641) (lf 16644980850)) (node (lf 12416589993) (lf 1513252360850833424) (lf 3522871) (lf 12416589993)) (node (lf 97318524526737) (lf 12765570287955624935450) (lf 3359103) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4a380c3990799 0x18042a547038132 0x3e4383c58d0e0b 0x1c2e300858c8e13) (w 0xdba386c0c301f1 0x14cc2c9405180a2 0xb8c29885908b27 0x2c4157470f8aa6)) (q (w 0x1c4e00483708e23 0x11f238ac31107a6 0x241e9471788ae 0x1c6e1f582f88e33) (w 0x170a38ec6010add 0x182428a45c38be2 0x3f42a985310e3f 0x14d42ff85148e43))) (q (q (w 0x170430085fe8e47 0x18042c147258a2a 0x16742df855e8b07 0x1ca61768727827a) (w 0x11d42e9c52f0ba5 0x1cb600583708e57 0x1c2c2b7472f8906 0x1cc619e84048adf)) (q (w 0xdaa399c2fb06d5 0x5f424b4735861e 0x1ce61cc84048e6f 0x1cee1b5800d06dd) (w 0x155239ec33906dd 0x6940f745558a66 0x7723a0c1630e7f 0x8ac138474382a2)))) (q (q (q (w 0x1d1e0b182728e8b 0xac23a0c0570e81 0x8ac15647498162 0x1b6420a86588e97) (w 0x1d3e15d86588e9b 0x9c23a8c2fb06e1 0x30c07d475380fa 0x77a3abc1190eab)) (q (w 0x59c2404759832a 0x15de2f985768eb7 0x88609e82210aae 0xb723aec0a10211) (w 0x93c27c475f857a 0x1c4615a8710849f 0x1d8608a808301f9 0x4123b1c5830b19))) (q (q (w 0x14d42fb476580b2 0x1d9e14480a88a6b 0x16442e2c5c70b89 0x169e2f285a68ed3) (w 0x15f22d4c5c70b51 0x14d42a5452d8a5a 0x152e30085b68a6b 0x14c42c3457d8b82)) (q (w 0x16de2fd85848b0f 0x161c2de476b8a9a 0x181630285148b0f 0x15c238dc3e70e35) (w 0x163c0f0852f8a5e 0x199c21f86b88b1f 0x110421e86688edb 0x844150443d8eda))))) (q (q (q (q (w 0x117c231849e8edb 0x1dc62f885b08edf 0x14542b885e50c0d 0x15ca3b9c1e10ae3) (w 0x59413a45738a66 0x1dde2fd85f88eeb 0x1562298c5310aa5 0x154e09e85810bea)) (q (w 0x157411185250af1 0x15e62cb82ec8a4b 0x14ae09e852b0ac1 0x8ee176823b0e4d) (w 0xb822b0c46d09c5 0x34408445818ed2 0x1da60d284ae8e4f 0xb823bcc0590211))) (q (q (w 0x17ec2dc458f8b1e 0x1dee18783708b73 0x12022a8c5a70aa1 0x12023bec15b091a) (w 0x1c2c2ff477f82ca 0xb2c2ffc51505c2 0x1c3e38780fc8e17 0xa0e37685530505)) (q (w 0x1382076c42701d9 0x18222a9c46708da 0x122c19246098b8e 0x176e30085da8f03) (w 0xa8a300c31306e1 0xb8a3c1c2c3032a 0xe04205478583ee 0x17a62f885e88f0f)))) (q (q (q (w 0xdc23c4c31106e1 0x1e36188878b80ae 0x1e3e04a81290205 0x1e4609f81450525) (w 0x130a192c1850649 0x441b844c388d6 0x90c12582ae8f27 0x1e5e2f9851a8f2b)) (q (w 0x1e6609e80010aae 0x179a3cdc18f032e 0x6540f145e78bf6 0x77c2b782e08f3b) (w 0x1e7e108826c8adf 0x146e28e851b0001 0x42228ec01306e1 0x6f40d547a18f26))) (q (q (w 0x147628e81ee8357 0xa8a3d1c27d0c95 0x1a323b1c2df0ec6 0x1b0a3d2c6ab032a) (w 0xbec1e747a78866 0x14ce2998588879f 0x116a2c4c15108e9 0x154083445b88ce)) (q (w 0x1eae19e83728f53 0x7b23d6c33d06dd 0x17942ef47af8026 0x6fc0e281ea8bbf) (w 0x1ec60bc81ea8bcb 0x17723d9c21b0541 0x14cc14f45dd8bf6 0x16b62f985ac8f6b)))))) (q (q (q (q (q (w 0x18923dbc33d0815 0x1eee34587b983ee 0x1ef602a800f0211 0xf522e8c5f10ba1) (w 0x1f0600787bf8026 0xdba3e1c3b305f1 0x4c1e947c580b2 0x1f2618e83d08f8f)) (q (w 0xf523e5c145041d 0x177c25147cd8622 0x43cb85968f9f 0x8643cc459785da) (w 0x8ac13a47978426 0x1f4e11582b28fa3 0x112a22cc46708b1 0xbd421645818b02))) (q (q (w 0xe641e8442b8856 0x1f5638d8702885b 0x101c1dbc3b709c1 0xcf41b547d7872e) (w 0x1f263e483d48fb3 0x182292c5250279 0xd5420347db86ba 0x21407c47dd8816)) (q (w 0x1c9422547df887e 0x1f862dc86028e4b 0x104c3f1c51507f6 0xcb42cb47e5885e) (w 0xb2c16f47e78652 0x1fae06882ae8fd3 0x1fb61c583830b2d 0x1fbe17c8393067d)))) (q (q (q (w 0xffa3f8c30f07a9 0x1ec40f747f38826 0x1fd609681068f63 0x4123fbc22b09c5) (w 0x1fe6027812b0196 0x112a3fdc0cd0209 0x11fa2d8c5b10b86 0xddc17645c3891a)) (q (w 0x104c39247fd8b3e 0x145430485b28fff 0x180c28a46098792 0x200e21187249003) (w 0x20160ae828904e5 0x14542fc85fb0c05 0x167e2cf82ec8bf3 0x170a301c0170151))) (q (q (w 0x170e0a384c502c2 0x11f4403c01308fd 0x181e30385149013 0x16ca405c10b0205) (w 0x23c30445b38b8e 0xa94299860a8c13 0x164c3f442a58a2a 0x16542bf480d8b92)) (q (w 0x1454130860b0aff 0xf3400883d0901f 0x204e09287249023 0x42240ac5fb1001) (w 0x3c13848178022 0x23c07c481984de 0x207602381069037 0xbb240fc01104e9))))) (q (q (q (q (w 0xc4c241459b8b36 0x11f439b84829043 0x161640a85848e6f 0x5f424948158546) (w 0x16762ce82ec8927 0x13e2411c33b0809 0x209627084e70492 0x16f2413c09f1039)) (q (w 0x23c13045bd8b8e 0x20ae08c87249053 0x4a43d4c0910f51 0x2036406844a905b) (w 0x41a417c33f0955 0x161415048318016 0x20ce19e873a8b0b 0xff241ac3b31021))) (q (q (w 0x3ea3f0c5150fc2 0x4c13a4837806e 0x13de23684f69073 0x13e2127c46d049d) (w 0x11a424b446d88da 0x131623584c4892f 0x1252260c46b0981 0x4dc0cd449588d2)) (q (w 0xcd617383348337 0x672199c2e70665 0x1184243419d826e 0x121e23284ee88c3) (w 0x87a111c1390445 0x118c25c421f8272 0xe4617483908973 0x5520ccc1370331)))) (q (q (q (w 0x4d40a94155826a 0xc0e172830282a7 0x1142229c13b08a5 0x4ec22a44518276) (w 0x13be21a876088ab 0x201227cc43b0e19 0x10bc3f9470d812e 0x1d5e21a87568ec3)) (q (w 0xa0a110c1390441 0x4dc3cd42838d12 0x1f9e17387e68f37 0x1fb23f9c42f0ffd) (w 0x149c00047ed85d2 0x14a629480008a4f 0x228fc51f0001 0x148c00045218a42))) (q (q (w 0x148e2ab813c8003 0x4f22abc5590279 0x157409e45598ab6 0x4f62af813c8ab7) (w 0x1452176c59905d9 0x17ec2a345158c16 0x14ee2f8853a8a8f 0x14f22a4c5c70a91)) (q (w 0x17cc2e5453d8b2a 0x14fe2f9853e8abb 0x15a22afc5f30ac5 0x17d428f45638be6) (w 0x155e2fa85568a3f 0x1482176c5f505d9 0x17bc2ac45218bde 0x15a62f7859a8ab3))))))) (q (q (q (q (q (q (w 0x156a000c5e30001 0x16fc293455b8bc6 0x16562df859c8a4f 0x14a22a2c58b0a89) (w 0xbac22945298b16 0x1146175845088a7 0x114a22ac2eb08a9 0x117c228445388be)) (q (w 0x115622f845488a3 0x206a22ec46708b9 0x10fc304458b887e 0x166e23585c28b33) (w 0x10041e580f706d1 0x181c2dc87710b4e 0x8b22cec8010c0a 0xc541cd45bf82d2))) (q (q (w 0x171e00582748b87 0xacc15781bf0351 0x178e391858c8b97 0x1e222f7c5270af5) (w 0xcdc39d45f180aa 0xede1d683b68be7 0x17d627183af09cd 0x15461b4855101f5)) (q (w 0x14a22fdc34306d5 0x14aa304c0fd0116 0x154300460b8592 0x201602a877a8fff) (w 0x139a40dc5e305c5 0x14a42d7483b889a 0x20fe1c084e4907b 0x20ee10883811075)))) (q (q (q (w 0x210638f853101f1 0xb7a1c7c38f0fcd 0x178c16f47e78b26 0x21162d383689087) (w 0x1312269c4d30a21 0x212625988478386 0x21c1e3484b8956 0x1d4e1088752909b)) (q (w 0x41a427c09d020d 0xcf442548518f26 0x21561c083d090a7 0xf52238c30108e1) (w 0xcac3f14857801a 0x216609282de8fc7 0x11f225cc5e10971 0x4f223ec3090916))) (q (q (w 0xa1413845e18592 0xc540b4848290b7 0x1c0e18a870290bb 0x12aa42fc4571049) (w 0xc24240486188ae 0xf24037839090c7 0x96410f4865878a 0x12ec19d84aa90cf)) (q (w 0x21ae1ac805e90d3 0x622436c3991021 0xc3424141898036 0x2062438c16910df) (w 0x9442364873849e 0x21841aa882e90eb 0xc541e9487788ae 0xac4122822e90f3))))) (q (q (q (q (w 0x1634171487b8566 0x17e62fc851090fb 0xf4a43fc2bd0bfd 0x1f442a48818616) (w 0x220e1a0840890ab 0x1a2e34585170d19 0x1a36213842505f1 0x12ac259835b108d)) (q (w 0x15642b5819a908f 0x221604f88788337 0x9d413982430461 0x221e04e81690463) (w 0x22261c6808b0795 0xbe2445c4bb0955 0x69a1f4c3e907ca 0x223625584b3097e))) (q (q (w 0xbe2447c0a310f1 0x10121f7c3f107de 0xaf416f43f1873a 0x224e15e82e09123) (w 0x135a44ac22f0559 0x2ba44bc6050bd2 0xe1c1c7401b8036 0xe3e15e8580870f)) (q (w 0x226611581a30559 0x101244dc08301f1 0xaba202c35b06ae 0x8a4272489d8456) (w 0xe6c270489f89e6 0x228e11588189143 0x2296027812b0209 0x1cd2453c3ab0e61)))) (q (q (q (w 0x70c0d348a9866e 0x7f42ab85749157 0x15d61ee884c83fb 0x1022426c04b06dd) (w 0x85426c48ad8d1a 0xecc45348af89da 0x1cd619e8734914f 0x1cba445c3391115)) (q (w 0x23c07e472f861e 0x22ce11a82209163 0x42245ac30706e1 0x17b424348b780aa) (w 0xc41b845ed8b2a 0x22ee02586009173 0x17b2399c33d0e65 0x1382120c241074e))) (q (q (w 0x90428644f189e2 0xbd41f942418a26 0xf5c392450d85de 0xbbc18285fa917b) (w 0x17ee10884dc860b 0x120245fc1691041 0x230e0b488c18626 0x1e22462c3ab073d)) (q (w 0x12c45a48c78096 0x232e1c483c69193 0xa8a466c3890789 0x15fc13145878b0e) (w 0x23460498106919f 0x234e1908181092d 0x1cda016c3590059 0x59c22c473788ae)))))) (q (q (q (q (q (w 0x42246ac1a503da 0xc441e948d7813e 0x236e28b869e91b3 0x104c1c748dd8d3a) (w 0xd441d4823a871f 0x38406f8171036e 0x11c048810681bf 0x49430986610c66)) (q (w 0x6de08581270232 0x160211dc4231019 0x1a721a8c2cb0846 0x3c0f643a98a2e) (w 0x237e22b84b2901b 0x14a2470c2c30a25 0x1442471c0bb017e 0x239616282df047a))) (q (q (w 0x239e0f981f50a45 0x23a605e80c10a4d 0x23ae15b827f05bd 0x23b60f981f50279) (w 0xaca028c33900a1 0x1382122c2b1048a 0x7b219cc3b50756 0x115c19c43b58092)) (q (w 0x23c610081ea91df 0x7ba479c01303dd 0xdc20d5c1ed0356 0x15f41fd48f580b2) (w 0xd5c19f457d8896 0x23e625988f7895a 0x212643084571091 0x23bc404832105f1)))) (q (q (q (w 0x13cc27148ef88ae 0x341e948fb8452 0x2e43c148fd820e 0x9cc28283d28f07) (w 0x23fe0a481ee8a0b 0xdb2480c2c30c99 0x1332481c3110096 0x145c33c4905890a)) (q (w 0x168a484c675120f 0x3c1e9490b8ab2 0x243e2b981de921b 0xf4a484c4351211) (w 0x9241164911918a 0x143a489c4e709c2 0xe642734915896e 0x138412484e6922f))) (q (q (w 0x6c43cc49198732 0x246411684e68363 0x59413949198732 0x1f341d583d29237) (w 0x15442743ab8622 0x247e02a8850923b 0x12aa490c09f0205 0xbe2455c4b31156)) (q (w 0x5343cc49238612 0x158e2b18522829b 0x136a258c4b50961 0x15cc0ee49258bce) (w 0x24a610d825e924f 0x24ae175845f0f31 0x24b6190831f07a5 0x10cc36085170f4d))))) (q (q (q (q (w 0x10223d3c7890867 0x734262492f908e 0x24ce00582309263 0x24d6005800d0905) (w 0x24243d380550865 0x1e9e00884828867 0x9ca484c09d0211 0xeb41ce4937813a)) (q (w 0x10cc21886cc9273 0x145c21886ce9277 0x11fa219c93b0866 0xafc14f44898912) (w 0x1c1b842bf8426 0x7bc15582749277 0x12b41ab84b2927b 0xe4020861086af))) (q (q (w 0x199c01a8618927f 0x104390493f927e 0x19d405a86589283 0x108c22540b58d52) (w 0x251625e84ac9287 0x1b04379830106d1 0x12b449882b0928f 0x1ed428a493186ae)) (q (w 0x15b24a4c2bd0f6b 0x51a0ccc1990a4e 0x14c08346a58d4a 0x7a24a6c0911297) (w 0x18524a7c1eb0016 0x253a4a8c6a106f2 0x19bc0a34953833e 0x138c2fa824e92ab)))) (q (q (q (w 0x255e02985e4849f 0x11fa4acc4570905 0x92c156495b88ae 0x5fc0bd81e892bb) (w 0x2586096881c92bf 0x6aa4b1c2fb0905 0x1b024b2c1ef0342 0x14c084496786f2)) (q (w 0x67c2f282b092d3 0x2576121895c8bcb 0x13824b5c16303dd 0x244227fc3d109fe) (w 0xd024b6c7c10026 0x25a21a0c40b0fba 0x21142dd496f813e 0x9d22ddc3fb05f6))) (q (q (w 0x32c4b7484582c6 0x252e050894a92e3 0x2446006891110ad 0xaba4b9c00d0211) (w 0x27c4b94975845e 0x25d63ca897492e7 0x25de36183790c51 0x25e620984230ca9)) (q (w 0x1a622d8c5b11195 0xca43f64699889e 0x69447c4329865a 0x25ee007810691f3) (w 0x189241fc4e9107d 0x59c0f6497d92ce 0xed24c0c93512ff 0x1240f3498382b2)))))))) (q (q (q (q (q (q (q (w 0x20324c2c20302b2 0x6844a2480d8012 0x8d40368866930f 0x262619583fe90cf) (w 0xe3a4c5c0cf080d 0x654250438f8866 0x263e209866a931b 0xc86190831d0e2d)) (q (w 0x9ca4c8c49108fd 0x170c4124993830a 0xc4c337833f05ea 0x3c448045c388ae) (w 0xa942db80b1053e 0x25540e081bf1002 0x13d41dd822d1326 0xbe41db839709c2))) (q (q (w 0x202421e85c30676 0xc5418680130022 0xc4c22b866f0cc6 0x19d21ddc2110316) (w 0x68c4aa8809091a 0xeee22b83bb0452 0xc3417c833b0735 0xeec27385f5062a)) (q (w 0x125a1ddc4570cde 0x166c404813f128a 0x12b41cb84e109ea 0xeec1ab830d05f2) (w 0xd5c19f84570cde 0x4fe18984570776 0xeee22b839b1049 0x132411481ed034d)))) (q (q (q (w 0x21840e188490b36 0x17d417a89350966 0x202423d83bb08ae 0x4fc22b866f062a) (w 0x138427a859a8777 0x19d221ec2f5072e 0x19bc21e82f910d2 0x4fc25988610386)) (q (w 0x18209fc3bb08ae 0x78c0ee893f03e2 0x4fe186813e8777 0x4fc21ec5170ce9) (w 0x166e2818272827f 0x170e25d848b05f1 0x170c24b82ef1091 0x21260b381a68b87))) (q (q (w 0x8a4424490191f6 0x13d42e1484989c6 0x129c4aa89011092 0x120c0be866f0386) (w 0x129e09f871708ae 0x199c1dd84390ae1 0x122c17c888b06b2 0x100c33586750cde)) (q (w 0x69c49a8005055e 0x62c0a487170cbe 0x209412884a710c2 0x2124124866f09ea) (w 0x4fc24181451202 0x115c241816708ae 0xebc1cd4251827e 0x13f417c833b121a))))) (q (q (q (q (w 0x138c2fa846d091e 0x129c430866f0b7e 0x5f412889550346 0x4fc38b84570906) (w 0xeee2df848286b3 0x68c1dd835909cd 0x120c0be825112aa 0x94609f871708ae)) (q (w 0x4fc38b84c70ce9 0x4fe22b8251095a 0x946092827d1035 0xd66227872b0c0d) (w 0xeee36783dd0c95 0x129e31c83dd0d71 0x2ba263c3790ccd 0x19da271c0190132))) (q (q (w 0x5f40f644fd827e 0x43444d45bf8302 0x4140048102821b 0x46409386108b87) (w 0x124e23484928cbf 0x258235cc4371195 0x28c422472b8122 0x20de22088369037)) (q (w 0x22223aac43b0ea9 0x10fc4584845887e 0x222621a871e9093 0x209244dc13b1255) (w 0x11942f645538aa6 0x66609b81988bdb 0x215a1a8c12106a1 0x4d40a648258012)))) (q (q (q (w 0x10fe21f8608829b 0x15d22cec4410b39 0x10dc46644318862 0x15d621c87e2886f) (w 0x11629085390089 0x101a29cc1630461 0x115c4034609881a 0x113c23947e38e2e)) (q (w 0x183c1bc8652900f 0x232e00482729163 0x233623f886f092d 0x40a480c3790d85) (w 0x69c256492b8126 0x25860b1893692ab 0x13124c9c0570f25 0x51a4cac4ad06ae))) (q (q (w 0xcac25249978dde 0x266e1af802e9333 0x9c2263c4c70c21 0x8ac127499d8136) (w 0x135e1c484d6933f 0x51a233c467028d 0xebc27b49a1844a 0xec41d7825289ef)) (q (w 0x7960f2836e875f 0x14724d1c1a5129d 0x81c0f549a580ae 0xac416789a0934f) (w 0x1240f749a98566 0x26b600882729357 0x3c0ae89a104e1 0x26c602b81ee935f)))))) (q (q (q (q (q (w 0xf441ea831d0f85 0x26ce18a84808f87 0x12b2465c00b1195 0x102a4dac9950392) (w 0x59413749b7864e 0x18261c086089373 0x20fe1fe883f0a21 0x1c7c39185bd0bee)) (q (w 0x136e30484da9377 0x4fe33b813f0ce5 0x119a4dec21b04c1 0x119a4aec95d12be) (w 0x51a4dfc2870516 0x54434849c18c82 0x20c31d49c38d7e 0x21434949c5811e))) (q (q (w 0x190a349c9c50c66 0x14524e2c1510106 0x54437a4927924e 0x1f0c20349c78d3e) (w 0x15423e1c3990fba 0x23c13145518882 0x267c27d87f69393 0x213619e884c89f7)) (q (w 0x12ba4cfc1f10999 0x44c16f49cb8676 0x26bc13949cd84fa 0x274610c8264939f) (w 0x4f21afc35f0989 0x274e232816f047a 0x1d6434d81510de1 0x8ac27246f183c2)))) (q (q (q (w 0x161e2c383fe8eb3 0x19a24eac15903d9 0x10cc39149d7806a 0x8ac127881893b3) (w 0x206620e8594849f 0x9ca305c2c50c15 0x32c2e149db812e 0x20c6418827293bb)) (q (w 0x1ebe02587af06e1 0x6724efc16303d1 0x10742cf40218042 0x27413a49e18842) (w 0x77401081e093c7 0x206621088188043 0x20824f2c16913b5 0x203448d482182ce))) (q (q (w 0x27a60aa81dc93cf 0x27ae23f85bf1199 0x27a24f6c0310f59 0x4124f4c5230abe) (w 0x177c25049ef809a 0x27ce02b81aa93e3 0x27d602b816303d9 0x27de36685170d9d)) (q (w 0x24224efc20513bd 0x2fc28d49f980a6 0x26460ad899093f7 0x210a25cc5590971) (w 0x272a21ac4350232 0x1643d645598976 0x139c2fa839a9087 0x144c24d83fe8beb))))) (q (q (q (q (w 0x1ddc2dc883e8937 0x272e01881ec907f 0x148a0f3c14903cd 0xcf445549fd8abe) (w 0x11d418c846093ff 0x2ec4fd4a0188e6 0x146a501c52313f7 0x6543da4a058112)) (q (w 0x281e2c682dc8f6b 0x772504c03b0a4d 0x1a4c3344a0b831a 0x104c061883e8cd3) (w 0xf8a3b6c0c30eda 0x12ba176c2ed0b6a 0xa7a0e4c1bd0392 0x1c445943e3832a))) (q (q (w 0x13722dac2a3053e 0x1774252483f889e 0x2802506c44f1002 0x28462958a0f8bb2) (w 0x88a509ca0911d9 0x104c36e42238bde 0x14842a080c88bdf 0x16541a785128a83)) (q (w 0x16ba2cac27911da 0x1cc1c880c90a8a 0xb9417483ca8193 0x28560f6868a8a8b) (w 0x7c4018814903b2 0x4e40388222942f 0x286602b897e8447 0x7ee13d81fb05c5)))) (q (q (q (w 0x12ba50dc4130a21 0xb2c32944bf897e 0x287e1808588943b 0x26aa510c2790a45) (w 0x68c25f49ab834a 0x288e21188b0897f 0x17e2512c4910901 0x7fc0f545f98826)) (q (w 0x1e8c34f4a27833e 0x28ae33f85409453 0xef434980870c59 0x28be02080fc945b) (w 0x55e101815703d9 0xf062de83c107f9 0x21ba3b9c1510ee5 0x82c0a3416182c2))) (q (q (w 0xf044204a318412 0xf1a1e0c7250e3e 0x1c9442085b307f2 0x7dc31443f98e3e) (w 0x1d8251ac2e11467 0xb2c32c4a3786ca 0xfec039851a9473 0x28ee01f836507fe)) (q (w 0x167a1e0c0c30781 0x8442c24a3d887e 0x14c40eb8754947f 0xaf438f887f102a) (w 0x9dc13941d78186 0x29060f082e30292 0x290e362808f0d29 0xffa522c0bd0b2d))))))) (q (q (q (q (q (q (w 0x104440085b90692 0x2926014805e948f 0x742525ca3905bd 0x1d40544a4d856a) (w 0x15a42d5837e949f 0x1e963d286f894a3 0x267200dc2890035 0x27824cec285044e)) (q (w 0x3c0574a5386ee 0x68c25e81d094ab 0x86c2c241d18052 0x484093860e94af) (w 0xffc1c383fc94b3 0x296e1808474870f 0x3fe048804701fd 0x297610d838909b9))) (q (q (w 0x1a1437286b30e51 0xe161c285968e53 0xcc606083310801 0x1be252fc1bd028d) (w 0x1b72530c6ab032a 0x1aac37c865b0f06 0x1aa40ca86f68f07 0x29963f9869494c7)) (q (w 0x18b2533c1250c8d 0xfe2534c119024a 0x51a1fcc3dd010a 0xc043794a6b8dce) (w 0x29be369814694db 0x1962538c4230cb5 0xf743214a738846 0x191c08e865894eb)))) (q (q (q (w 0x3bc1dc8078823b 0x243e840eb81d6 0x1efe3df82728773 0x150219cc3390aa5) (w 0x211c1f84a77871a 0x1b321f8c2f50676 0x25f2423c64707ba 0x2744184a7986e2)) (q (w 0x24de0b489369063 0x41a40ec09d1039 0x209253dc0470142 0x73c4cd4a7d8732) (w 0x73e0e7835e9337 0x28b21afc13513a5 0x10ec19849d384aa 0x74610481d08663))) (q (q (w 0x28aa21dc4630971 0x4e43cb44b98d5e 0x110622089408d5f 0x28ea2d8c42f0b61) (w 0x10bc3b647978872 0x138622b84e08edb 0x26220e8c2cf03a1 0x10bc2fc49418872)) (q (w 0x8ee090823a885f 0xe1a1f8c86907e1 0xbd444143878872 0xe761a0839d075a) (w 0x10e605080d112d9 0x6a20e1c1c3028d 0x151435645f9837a 0x7360e689948a8b))))) (q (q (q (q (w 0x51a356c4150db9 0xa40334883833e 0x2626092863492db 0x1932515c04d0fe9) (w 0x199a516c1210232 0x4643384a3b8232 0xce019837e94ff 0x1e121bfc1291255)) (q (w 0x4ec26e47858bc6 0xe2441f492b8272 0x2a060d78220907f 0x2a0e09381250c19) (w 0x10a2542c44f1331 0x12542664a87876e 0x2a2e08c866e9513 0x116a1c2c38d0709))) (q (q (w 0xcf43d588ab0626 0x27ce0b189f2951b 0x7b40f7817f1105 0xeac1cf87cc951f) (w 0xec61d880aa8757 0x19a2548c90d10dd 0x254515466993a6 0x2a4e06685c293a7)) (q (w 0xba3d0c0550f41 0xbe02f8065038e 0x23f20e3c9230e01 0x93403d4701813e) (w 0x1c6203dc0ab015e 0x43c3074719801a 0x30c1fe4923822e 0x49c30c4a958866)))) (q (q (q (w 0x1876093861c8c33 0x19d254bc1270c45 0x4643354a998232 0x2a7608c86729537) (w 0x18aa54fc5170d55 0x4943224aa18226 0x49c39586148c8b 0x28fc4dd4aa39312)) (q (w 0x20c38449bb8866 0x21fa384c433139a 0xbc4214487f8866 0x25447e4a3f85de) (w 0x145c36148fd8252 0x129441d83fa954b 0x160c195819507c6 0xf8e21985db0a96))) (q (q (w 0x10cc51485e31121 0x396072896e8a97 0x3944a6894b0a95 0x28a2072c5170856) (w 0x2c44488103012a 0x6541f185870b1a 0x1be421982bd0656 0x7dc314812b14f6)) (q (w 0x1034072868b10fe 0x1b7428b8aa50856 0x42c2e140e58a2e 0x2c44dd86dc87c7) (w 0x103415e80e507c6 0x137c41c40e58a2e 0x10a41ad83550956 0x2841e883d3075a)))))) (q (q (q (q (q (w 0x10ac47e854a8b07 0x39607285170b06 0x396072810b0e01 0x10cc0a8857103c5) (w 0x115c1ad8a868a97 0x23942f6457190ee 0x1ddc1d3837506ee 0x200421787f30b26)) (q (w 0x26ea2c1c4330a2a 0x161e15e86790186 0x1b740728517081a 0xaf44dd40e58a2e) (w 0x178e19586f68bb7 0x170c360810b0b05 0xff405883fb05ce 0x20042dc88110702))) (q (q (w 0x133c20682bd0866 0x2a5433a458381ca 0x160c408840d0702 0x10cc07288010b72) (w 0x1c062db876c8b07 0x160c36c476d8a9a 0x43c55040e581ca 0x40c05885da8b07)) (q (w 0x10342c38129012a 0x28fc1d983f50856 0x191a1d9c6dd01ca 0x10342c3c4331026) (w 0xecc28b83ed07ae 0x145c36c40e581ca 0x176e18587d48767 0x1bda409c5750df1)))) (q (q (q (w 0x81c0f648398aea 0x21de05188809077 0x1962440c1210ca9 0x8ac43948fd8242) (w 0x46c32647f78fee 0x19d22c1c5830c5a 0x1f42439c659021e 0x1042a547c78f8e)) (q (w 0x18840a886129297 0x220e11488829377 0x204a543c80d10f1 0x2044409c6c30702) (w 0x145c36e8517081a 0x10cc085840d117a 0x2a560728a9e917b 0x220e1588883055d))) (q (q (w 0xed2550c51712ed 0x2a9e10383b582ce 0x3943554aa19542 0xda41c083ce9553) (w 0x1be4219832b0aea 0x11041eb85a700fa 0x10cc02087250c0e 0xf4c1c085ba879f)) (q (w 0x19e22d3c43307a2 0x277434586c3079e 0x10ac5508a95117a 0xf5c2d343cf881a) (w 0x5a405187d08b4f 0xf3e28b83ce8b77 0xf3c54ac5170db9 0x4645518662879f))))) (q (q (q (q (w 0x10ac45e89dc9543 0x2a8e08c8678917b 0xf3c0728aa1117a 0x204c2a943cf8a2e) (w 0x10341e78459076e 0x32c3c743b78a2e 0xede1db8a94879f 0xc543ad478f8a32)) (q (w 0x22f60ad8a249027 0x289618a81670905 0x178e21985e306d1 0x19d43238083145d) (w 0x235a54ac4330d3a 0xf5c2c34aa18196 0xe0441c458787da 0x1e3c36085871022))) (q (q (w 0x1b622c3c40d076e 0x20d21dbc587076e 0xd543b443ad875a 0x18c32f458786b6) (w 0x18e16e82df03e2 0x18c13b84e31451 0xad416680e908ce 0x2c438c82af1542)) (q (w 0x20441c084df07fa 0x163440085b9081a 0x19e2031c4330e46 0xf5c1fa83cf1056) (w 0x10cc1d6840d00c6 0xd741aa84bf0956 0x10ac1d6842906b6 0x18e1db8a3f1552)))) (q (q (q (w 0xd760a889c50ce1 0xfd40ae899d08cd 0x12fc05187c70fa2 0xeb421487f706aa) (w 0x2aa403183b7147e 0x39428b86a880c7 0x3a449040e580c6 0x1a72074c0cb0562)) (q (w 0x78c1fec6f302a2 0x3a40c58aa10062 0x10cc28a85730d16 0x1a744a5867481d3) (w 0x1a2c36080e90de6 0x161c28b84af0316 0xd6c031842b01ca 0x15c41d6842906aa))) (q (q (w 0x28c3a240e9876e 0x12ac07284bf137e 0xeb4214835b06aa 0x18e07483b700c6) (w 0x18c1d940e58dba 0x47c308406381ca 0x2543fa40e58c9a 0x47e21987e081d3)) (q (w 0x3e2072c92301c9 0x10cc07e40f98866 0xd5621983c481fb 0x3ea1adc4330895) (w 0x10cc1ff40fb8866 0xede21983fa8767 0xf2a1e2c4330791 0x10cc1e343c98866))))))))) (q (q (q (q (q (q (q (q (w 0xf2e2198400878f 0x1c821b4c43306d1 0x10cc38743fb8866 0x1006219870a87ff) (w 0x1602214c4330e49 0x10cc407442b8866 0x12fe21985148897 0x200226fc4330c09)) (q (w 0x10cc38f44e38866 0x15c621986068a2b 0x2192152c4330549 0x10cc42045818866) (w 0x181621989468b0f 0xd42303c4331291 0x10cc1ac43518866 0x1936219889686b3))) (q (q (w 0x432128c43304a1 0x10cc2c2410d8866 0x126e219849a8b0b 0x17fa385c4330f69) (w 0x10cc50645ff8866 0x1c7e21989268e1f 0x1dca1e0c4330781 0x10cc11d47218866)) (q (w 0x1c8e2198a468477 0x75a392c4331029 0x10cc1fc41d78866 0x1d162198a5687f3) (w 0x200a3b4c4331285 0x10cc2a247738866 0x1e1621987848a8b 0x15f23c7c433145d)))) (q (q (q (w 0x244b544338866 0x1ed62d983c48afb 0x19a634986690cc1 0xdc4349c0131359) (w 0xf223f0c8cb0f8f 0x275c30d47f58602 0x1fde01b80fc8c37 0x1bea400c0091221)) (q (w 0xf842cf48038a2e 0x28c46c43df87be 0xf4412484f687c3 0x1fc294424984e2) (w 0x203e06789a889ef 0xe8e1d180730b2d 0x6c20eec16f03b9 0x77c035802502de))) (q (q (w 0x15cc07e80fb03c2 0x14a20d8c2390aaa 0x3ec0ef806b004a 0x104382871d0f1e) (w 0x123414481888b2f 0x4ac081418982be 0x7744f4471d8196 0xb8c0d882e083bb)) (q (w 0x1a407c41b18b26 0x2902034c07f014a 0x142203fc5930ae6 0x124c13942498492) (w 0xa341e98249063e 0xadc16e431f87da 0x64c293813d04f2 0x7840ef814b031a))))) (q (q (q (q (w 0x145216ec5930ae6 0x1ddc27144938a62 0x20ae4ec8a06902b 0x1f6241ac1950549) (w 0xaac1ce431d863a 0x21060b284829073 0x27c451843904e5 0x21961c4811e8873)) (q (w 0x1be244bc3890795 0x266c03048d9889e 0xd0c0f281a89223 0xa3c0a341bd837a) (w 0x86c35441e58522 0x192c043869e8523 0x21f64ec887c9243 0x1a3a491c03501f5))) (q (q (w 0x1a3e37886a70e42 0x1e12353c76b0545 0x8044a946f18246 0x1c2608987088ed7) (w 0xf223efc1130fbd 0x249427149278b66 0xf2c1988a44924b 0xbf42dc8419082e)) (q (w 0xcac2ce84e30aea 0x119422f864c8663 0x4dc09d84a4882f 0x105c17283308833) (w 0x177420c83890b3a 0x432172c32b09c6 0x1f9c25f4331816e 0x16763e78570882f)))) (q (q (q (w 0x6600c80970ecd 0x3e23b3c41306b5 0x51410647078e0e 0x177c2b8420d8282) (w 0x1f9e03685248f9f 0x26c2292c2370a49 0xcac2ce494382ce 0xb3c16681468b3b)) (q (w 0xe2419583ca928f 0x252634a86910d36 0xcca40ac8150a25 0xf6c2cf494b8692) (w 0x1ed428a495387b2 0x1e624b5c3010f6b 0x2940b981b5047e 0x1a605382e300d2))) (q (q (w 0xd52053c2bd1029 0x71453541738fda 0x8fe12581e912be 0x16343828749106d) (w 0x7a411f81f105c6 0x45c02b86c104ee 0x12431280530cea 0x1d1c1128163151e)) (q (w 0xa2c535819f0dce 0x9d411287470dfa 0x1a416f474782c6 0xa1c1458a6a80d3) (w 0x1c1c16f47498dfa 0x67c11f82ac8e0f 0x1d1c13482670e92 0x29da134c8a3047f)))))) (q (q (q (q (q (w 0x211c1fc83c70ee6 0xfec00f80970c8e 0x1acc1de81190b0e 0x1d1c03e82950d0a) (w 0x9a437d85150b66 0x19d43a380a30d9a 0x100211fc23f12c2 0x16cc28a4269821e)) (q (w 0x12963e784a48e8f 0x1aa2087c10f0cb5 0xa923a4c6d90186 0xe841c842a58436) (w 0x3ea3ccc3c50792 0x9e413d82b91406 0x12fc43e85ff0aaa 0xa8415b85228f9f))) (q (q (w 0x288240ac0f7140a 0x20542c3844b13f6 0x205625f85330d5e 0x1f3c15c827b007a) (w 0x27642c682e105c6 0x97c14b82de8f9f 0x29e214bc16d02e2 0x20c1ff495f860e)) (q (w 0x5e439f43ff84fa 0xda24cdc1a503d6 0x894138499d8082 0x8040a349a9850a) (w 0x8944ef81e9135b 0xec53b83c6937f 0x137c1fd85870ee2 0x19ac36283dd0ee6)))) (q (q (q (w 0x18241e3466b8c7a 0x1b1626f87710852 0x2c43628371094d 0x29a433a85870882) (w 0x232c03e851713ee 0x44051809704ce 0x264c41c49c5813a 0x2714345873f0afa)) (q (w 0x99c465826b0456 0x19fc33542678146 0x211c3b3426b8db6 0x29a428a85c504d6) (w 0x1a2c26f87710a8a 0x1f414a8517047e 0x8ac13380a3012e 0x7040d44267813a))) (q (q (w 0x28e4170406180c2 0x151618789f684d7 0x1b622bec2cb0c1d 0x124c3aa45b18b62) (w 0xf0620983c08c1f 0x19ae2aa80f90ce9 0x1b6e0bd8795028d 0x1cb23aac0551211)) (q (w 0x1d4c2c2472d8026 0x99c13947538b0e 0x4c00887d084cf 0x9d2389c7131073) (w 0x1c4e11587130e5a 0x2c1dc48cb954a 0x232c38986c08773 0x24262e985709197))))) (q (q (q (q (w 0x6fc36d84670ac1 0x92c0bd822b0fa6 0x8ac1388275113a 0xaa6154894e837f) (w 0x27e2133c26704dd 0xa2c133426f81a2 0x11ac0e1456182ba 0x11ae0d189448387)) (q (w 0x176a0c4c20b0311 0x44c1ff42ef85de 0x66e09b819a87ff 0xe8a08ac11507f1) (w 0xba41c243a385d2 0xe1616a859485d3 0xc7a177c2f305dd 0xfb443642f38136))) (q (q (w 0xfe602b89d4863f 0xf1a2cac09112d1 0xc4c3c545db80fa 0x1e2e04787f48db7) (w 0x272a3faca171391 0xc43c4489d83e2 0x25a6018877a928b 0x10a2160c2c11229)) (q (w 0x1db43ab49159446 0x13144174757857a 0x271611a82228edb 0x272e08580ef1459) (w 0xd820ffc1ff12f9 0x10436049d78056 0xb2c32849e98cea 0x8144d64651857a)))) (q (q (q (w 0xd561808354935b 0x20724fcc02b01dd 0x24e42054a078256 0xc42a5440b8812) (w 0x12ac0e184b29273 0x2836009873e8387 0xd6a50bca6d0d81 0x4a43fd4a2194ce)) (q (w 0x288e3dd85fe8ff7 0x148a517ca5306b5 0x5c428988e50372 0x66a51fc2e105be) (w 0xa8414f8025035e 0x9c405086789483 0xc6c06f4a4584ee 0x42c002806481bf))) (q (q (w 0x291e02481ed0092 0x291e52382070ce9 0x112a529c16703dd 0x11ec1394a5780fa) (w 0x29b604d828d07a6 0x936057824d0155 0x14c434888370c25 0x20de2c38515011e)) (q (w 0x1bca53bc1950e49 0x1bec36c86f7107e 0xa344f2483f8d9a 0x72c0e0874a93cb) (w 0x72e09386288383 0x9ec4738a0b0a45 0xfc2a54a0b84f2 0x2344e84a798326))))))) (q (q (q (q (q (q (w 0x5dc0b7847293a3 0xe541f383d082ef 0xc241908a9087cf 0x1e8c42c432188ae) (w 0x95c3af48598c96 0x2764385871f0b1a 0x18aa548c2bd032a 0x1a6434d462b8242)) (q (w 0x147602c851c8d33 0xbe2550c1950e85 0x118218ec8a7063a 0x16a41b444618bb2) (w 0x2a962b6819c914f 0x9d2554c49301f5 0x45c33a4aab9342 0xa344ed4aad8c4a))) (q (q (w 0x104407b8a3c93b7 0xf2422283db0182 0xe2421b83cb076e 0x42c48e8a68947b) (w 0x33c072887c955f 0x7c413b8a8f0f2a 0x441364ab183da 0x232c20583730556)) (q (w 0x58c4d8805706c6 0x67c4c989ce84db 0x9bc55881631362 0x9b24e7c05702c6) (w 0x45c193887d04ee 0x1b7c371866f0e1e 0x62c137861f0dd6 0x58c0f681f11362)))) (q (q (q (w 0x1d0422e88bf00ae 0x9b64e783631196 0xd2c0dd890b0665 0xb1c32b41bb88c6) (w 0x128422f844f03ba 0x8c09a816f0376 0x12fc2b981df0e3e 0x8e11c85710bbe)) (q (w 0xe3429485a51295 0x65c156821109ba 0x8c09b818b093a 0xad443e84e30bce) (w 0x6c2011c2e70bfe 0x19dc31381bb806a 0x8c374868704df 0x8e07284bf05ce))) (q (q (w 0x17ea137c6b504dd 0x62c3cd82ad071a 0x174c227870f02ee 0xb1e27185e70ae2) (w 0x12fc16381bb0ce1 0x17fc15a887d0472 0xb9e2b885df0832 0xb9e17389230cc9)) (q (w 0xb9c30b82c70c41 0x8e44fb84bf04de 0x10642ff82b510fa 0x8c3b785710bbe) (w 0x33c06889f701ca 0x15c42ef83f70162 0x774163826e8047 0x6b430d846305d6))))) (q (q (q (q (w 0x6a40ef84a3094a 0x8e415a82b10316 0x1a2c12a887d0bfe 0x177c20c84bf0ae6) (w 0x1d54193865f0ae2 0x14c412a80230816 0x1a2c22e88bf0a2a 0x8e1b188cb04da)) (q (w 0x75425a890508e5 0x1cec193870f093e 0x7dc3138621089e 0x174c01181f10f72) (w 0x117445f85710bbe 0xd8c465826d0d16 0x6ee0fb81ba8047 0x6ea0eec0d10ea9))) (q (q (w 0x1a0c3118673022e 0x12fc01186b10dc2 0x20cc136868b03ba 0x89451886748047) (w 0x5c52385cb00ca 0x28b45348119019e 0x12c0ee810b1516 0x24ea032c023109a)) (q (w 0x17e403041bb8096 0x7c415a81ed0562 0x9cc13b887d082e 0xdc400980070022) (w 0x8c42680cf0096 0x2444266406180ca 0x9dc24a887d03e2 0x4409882730e1a)))) (q (q (q (w 0x17cc1b8802f0026 0x12c0ee88c90a2e 0x232c0dd845d117e 0x9dc349402f86c6) (w 0x4c6011804b06e2 0xbc25f85931495 0x2134098806500c2 0x140c13340238046)) (q (w 0x1ba426b86c6805f 0x186232845f0da2 0x19644b84010ca9 0x2a3c1b88225103d) (w 0x18a2098c05702c6 0x247432f41bb8f0a 0x1a2c0dd81dd8216 0x9dc28b86ef0262))) (q (q (w 0x42c48e8aac8377 0x83a11cc7b910fa 0x4c40f6819f0286 0x4c602b81631362) (w 0x6ec09882390d15 0x225a098c7e104ee 0x12cc15883270162 0x189401a86748287)) (q (w 0x8e600487928377 0x9cc13a81851341 0x1eec43e426d88d2 0x19e4503865a84df) (w 0x294208ac115082a 0x10a417f834d081e 0x16cc55783bb086e 0x190c31b86490a2a)))))) (q (q (q (q (q (w 0xd8c31e863b0c7e 0x16e011813100b6 0x1b3c36e81150851 0x4c402d8aaf0776) (w 0x28f202dc7130046 0x16cc2de843707b2 0x1a2433c88890a62 0x1bb435b86ff0dba)) (q (w 0xbec39d83270d9e 0x4c4395804b06e2 0x180402d87130046 0x2aaa02dc1310096) (w 0x26c40de899305ee 0x58c0f681571356 0x99a08ac04b144e 0x16c14681bd8e5a))) (q (q (w 0x6f60de805a858f 0xad40a1c1a30285 0x20fc37d86cd0db2 0x16f422d8211082e) (w 0x8ac27185e70a2a 0xb1c55780230a2e 0x6f4143814704ee 0x19aa173c05b0ac2)) (q (w 0x1c4040814913c6 0x15dc2ec821f1402 0x8dc22788e70a56 0x105c12a883f0dee) (w 0x7d42b885d3097e 0x1bcc27185e700c2 0x21f434286cd0df6 0x1bec36686d90286)))) (q (q (q (w 0x105c2de82b50c8e 0x145c465845b0a2a 0xa1c0a381ad05ce 0x8c14a81bd04ee) (w 0x2abc1b1868b0ac2 0x230a038c05b058e 0x16c0388169005e 0x2abc1ee876680b7)) (q (w 0x171416386410da6 0x8c02d86c90a2a 0x8e0118131022a 0x145c429838f14dd) (w 0x1a9423382f707ba 0x25944fb81471382 0x7b40f880230356 0x16e557805702c6))) (q (q (w 0x211c4bc86510855 0x3ac016836c80e3 0x1eac16880d900e2 0x55c4b086930266) (w 0x259402d817f040a 0x7b40f880230356 0xb6557805702c6 0x15c01682870f8d)) (q (w 0x276a016c16313b6 0x27ec3ef405b8e5a 0x23ac50388e70cea 0x1b9434286a90e9e) (w 0x14c42c986470d66 0x12fc137841710fa 0x1f8413b868b0a2a 0x8c016805b13ee))))) (q (q (q (q (w 0xb7c0f88a4c805b 0x2c282407185c6 0xb405183110f12 0x16c557402d8a2e) (w 0x21ac481402d805a 0x5c02583110faa 0x16e085881d1516 0xfca075c285149d)) (q (w 0x6c00a8077060e 0x29240a3815d0032 0x24745168a8b01d6 0x774025801700b6) (w 0x6604b802d0216 0x2aba00dc0a30f99 0x8ac2fa40198032 0x45628b865880b7))) (q (q (w 0x18aa098c0b10e49 0x4ce0928a590e56 0x12ba0a1c1410f95 0x132c23f4157897a) (w 0x59c49a81ed02bb 0x77619c8810837b 0x27aa10fc00f0f4d 0x2332163c93502ce)) (q (w 0x125a0c2c47f030a 0x21220c3c323030e 0x15542bf82e30fea 0x45432d42d18b26) (w 0x58c49e8108822b 0xbae04e82e780a6 0x12b217bc54506e1 0xe5440841cd839a)))) (q (q (q (w 0xb9c44342ff87ca 0x7aa173c8410022 0x7ae33c818b009a 0x7c44f7810b0bfd) (w 0xa6c058862903d6 0x7ae3d286790d56 0x253c0f881270bfd 0xa6c3d2818b03d6)) (q (w 0x27ec07c41eb8d56 0xc8e4758a02860f 0xcce0d289b51345 0x1ff219cc8030dfd) (w 0xdd41ef8429081e 0x7d4140887c8697 0x161c03783ca86db 0xe3e28a85bd017a))) (q (q (w 0x40a1e5c2b5082d 0x37a1eec1290122 0x14543b984170a92 0x9f420b43e58846) (w 0x1d4147825287e7 0xa3e146827084a7 0xf7a121c2430ee9 0x1404469441589ee)) (q (w 0x6040bc84808833 0x105c14c844a82f3 0x4443fb41818b0e 0xa664ac83388223) (w 0x15e221bc44912d5 0xda2208c40f0822 0x111c2bc87970652 0x14542de837706ea)))))))) (q (q (q (q (q (q (q (w 0x10da194c3010706 0x29a4026810700fa 0xca21c1c10b1506 0xe0c31885150b52) (w 0xca631f86370c5e 0x18ec1c1c10b104d 0xca65418a690652 0x42c541882714d1)) (q (w 0xb7416c8724886f 0x31601f8193018a 0x18bc06289dd1311 0x29a4085863f0c6e) (w 0x3c4ac81aa818b 0x27bc02680cb020e 0xdd43f680c50c62 0x18fc31782fb05fa))) (q (q (w 0xce41c58a690216 0x7c1d940c58712 0xbf61968369088e 0xddc1ba844902e5) (w 0x16cc2de80c505fa 0x18cc25f85150b52 0x2a0c315863f0c5e 0x10dc31d83290c86)) (q (w 0x16cc22483c6818b 0x40c31d807d0a2a 0x5ce534810b104e 0x209c08385db0c75) (w 0x145408f85b3088a 0x2c4023810b14d2 0x20740628a6902e6 0x3160858a8314d2)))) (q (q (q (w 0x31431c804f10a1 0x3160858a8314d2 0x86c49481d5053d 0x314549863c82e7) (w 0x316534862b0216 0x109c21283e9038d 0xbf648b8338838f 0xce2194c8ef10d9)) (q (w 0xdc361438b8e02 0x21c34e40378c52 0xe2436e43b38c8e 0x1d342d844258792) (w 0x139c19c43b38766 0x111e357829e888b 0xe0422684d50889 0x125e0f881e888d3))) (q (q (w 0x2c4cb88f10df9 0xad42ff849702b2 0x265a0acc2450562 0x45c1678629130a) (w 0xac41228159021e 0x1ec44cb410f8cf2 0xac4087805312ae 0x18a2087c1a5048a)) (q (w 0x56602b89010092 0x161408f85f709a5 0x104554449793b2 0x1bdc17286d8893b) (w 0x6e421d44a38cea 0x1844089860c8967 0x48c08b862c89a7 0xaf4150411789a6))))) (q (q (q (q (w 0xb3423341238186 0x217c27a84e089a7 0x86c13c8a4089af 0xe44e144e182e2) (w 0xe6419c40399376 0x89e11383388733 0xce2114c2290671 0x139419c44e789e6)) (q (w 0x115e22b833889cb 0x8ba22ec4cf08b9 0x133c1cf422f899e 0xe561ca8338873f) (w 0xce21cbc3970671 0x133c22d422b8456 0x13ce3eb833888b7 0xce227ac5530671))) (q (q (w 0x1c5c19c45458fa2 0x154e43083388a93 0xce22bbc4cf110d 0x228c19c45a59142) (w 0x176639b83388b63 0x8c22edc9190671 0x23ec19c4231899e 0x17ee26789328bf3)) (q (w 0xce2300c8ef0671 0x133c4ba44ff89fe 0x18463f183388c1b 0xce230bc86d0671) (w 0x1d6419c461b8e96 0x188e44f83388c3f 0xce2313c9130671 0x10b419c462b9132)))) (q (q (q (w 0x18c63e18338885b 0xce227dc4fb0671 0x237c19c45f58bea 0xfc626783f08c6f) (w 0xeaa31dc4cf1001 0x133c54643ab899e 0x93e12783388c7b 0xce2031c0630671)) (q (w 0x1ce419c45bb8b76 0x192644183388c83 0xe7232bc7d30671 0x133c124439d899e) (w 0xbce26782f28493 0xce2332c4cf1129 0x232c19c466b92b6 0x6fe0df83388cdf))) (q (q (w 0x2312338c4cf10f5 0xc7c19c4673899e 0xee61dc8338863f 0xce233bc8390671) (w 0x133c20544f189e2 0x1a0e267883e8817 0xce20e0c1c10671 0xc8419c46878eae)) (q (w 0x18626780608643 0xb9a29cc4cf0a71 0xf9c19c42e7899e 0x7760ee833887cf) (w 0xce217fc2ff0671 0x29f419c405b80b6 0x71e0e38338899f 0xce2194c3290671)))))) (q (q (q (q (q (w 0x4bc076433989ae 0xf441c0811e81db 0x42c21483d70db2 0x145c04f81070162) (w 0x344029897112f2 0x42c21444d792de 0x14c04f810707ae 0x25c44bc8013121a)) (q (w 0x452352c96f01a2 0x250436146ad8d5a 0x16f436e878d0df2 0x234a358c0b10a2a) (w 0x1ab435846b58996 0x25c426b86a50e7e 0x135e029896f01a2 0x25f2352c3990681))) (q (q (w 0x126c15146ad8a2e 0x2e605c841b0586 0x27c2161ca2910f9 0x112a20dc571089e) (w 0x1d1c35c449b8436 0x92e12582928d63 0xcca35cc2bd082d 0x7ac14f46c788ae)) (q (w 0x1b260fa8a1083d7 0x25b2368c15304bd 0x49406242098412 0x1b7e3958a588da7) (w 0x40e08581030196 0x51a371c2771121 0x23fc12f46e98b7e 0x1ecc15282d70316)))) (q (q (q (w 0x138c2db84df0a5a 0x211c1d946eb8436 0x1bee42384288767 0x1ac604386b10db9) (w 0x117237fc1a508b9 0x14c52947018e7e 0x1c5e03e807e8e27 0x1c4a37dc9790df5)) (q (w 0x249c28a472d834a 0x250c37f88208e6f 0x28a404881028dff 0x25fc0f8882b0bfe) (w 0x109239cc2b50207 0x112c10887eb12c6 0x137c3b88a290d3e 0x1cb422e809113ee))) (q (q (w 0x287419586dc884b 0x32c08586f900ca 0x42408380b101a2 0x1092032c4e30b72) (w 0x1cb44fb806500fa 0x40c0b381ed03e2 0x19602986ff0e72 0x42436980d10df5)) (q (w 0x83c0088a2b0e3a 0x26440f684890906 0x194396816708ba 0x1c04173406580a6) (w 0x1a2c029806502ca 0x2194285892480cb 0x40e10d83890e8a 0x1bba173c07d1015))))) (q (q (q (q (w 0x28c29c44258a2e 0xeae05183aa8913 0x26c14683ed0491 0x109621286e68a17) (w 0x18a29cc8b907f5 0xfa4408439f873e 0x109c1cf46e7884a 0xe4487439f85ea)) (q (w 0x299201cc71f097e 0x109e32586b1036e 0x1c6a17cc42505f1 0x10943f746b1884a) (w 0x51e21281468ddf 0x1a321f4c42507d1 0x10941f7468d884a 0x176621285d887df))) (q (q (w 0x2682300c4250c01 0x10944d746fb884a 0x18c621286308dff 0x1922380c4251159) (w 0x10940f24649884a 0x1c6e212880e83cb 0x297a396c425128d 0x10944df4739884a)) (q (w 0x1d0621289ac8e77 0xca218ec4250639 0x10940e34329884a 0xce62128338838f) (w 0xe42212c4250dd1 0x1cdc1d08073107a 0x161c00f830112d6 0x291c32f407387f6)))) (q (q (q (w 0xa1c37f82668723 0x96c43e46e9828a 0x1d2e267877a8dff 0x1c5235bc5170d6d) (w 0x21a4194475587d2 0x104c219432988ae 0x7761cc81dc8867 0xd5a359c6b70d65)) (q (w 0x115c39746b78316 0x1d6610281ec8eaf 0x101a3b7c12b13dd 0x3f2377c33b0dde) (w 0x164c2aa82e3113a 0x1ba42b081468eeb 0xf406080fa8f27 0x13de35984f68f2f))) (q (q (w 0x19220adc15b0eb1 0x16fe2df8425059a 0x105a269c4d30c91 0x5fc0c1805d022e) (w 0x16c40a382770512 0x39c16682cf0772 0x32c30d82b501c6 0xe4c1d6840680bb)) (q (w 0x39e06888d681c7 0x27c0c1c0470211 0x17941228146875b 0x29ea30dc1a51336) (w 0x1a9c07c47598256 0x272400f89c48d4f 0x15fc2c5884904ca 0xf123d3c6b30aaa))))))) (q (q (q (q (q (q (w 0x16644fb47ab86ce 0x14aa3ddc2fb061e 0x105c1b681f3046e 0x9f4128834b0896) (w 0x1b721a5c6b3024a 0x41c32f44338866 0xc9c219810b10d6 0x14042ec84bb0aa6)) (q (w 0xf5400283810732 0xf5c30085490532 0x21e418a89350642 0x1a5c0d8400588ae) (w 0x1040f081350dfe 0x15c429784bf0882 0xfc28d43218d66 0x94502403f8d66))) (q (q (w 0x1e9a219c6b3093a 0xfec25f887d03b2 0x23a407c44bb811e 0x110c1db45538d66) (w 0x4ec52d86808887 0x29d436545d9826a 0xc4058861a8d03 0x218a365c8490b16)) (q (w 0xc5414c47c3925a 0x2a523e3c005001e 0x1b0433a86470226 0x2c408980f88f97) (w 0x1f2c3458a270b7e 0xcc431286590902 0x16ec34e83150222 0x124c36086750c8e)))) (q (q (q (w 0x26404f800f06e2 0xc5436c807d0012 0x44619587e4801f 0xe043e386f70db2) (w 0xcc618a800f07aa 0xfb432387b907fd 0x15434586750dfa 0x1dec463803100ae)) (q (w 0x3c43c83310d82 0x1412007c5bb0d3a 0xcc618a81690146 0x28e407d85350a25) (w 0x10ea1ffc67510e6 0xffc07088e506a6 0x1ddc2a38a390d0a 0x19643f481710a9a))) (q (q (w 0x3ec382858d04d6 0x9ac1ff81b90cea 0x19d407d87050b1a 0xd4e1f6842c81c3) (w 0xb8416f81710b69 0x1ed21ffc5930a66 0x2141fd884706ce 0x141608c86cd0c8e)) (q (w 0xd7a29ac8471441 0x23c41482650a4e 0x284c38f435f8d66 0x1acc2b8852f0f3a) (w 0x16ee05a80e08b6b 0x1b022dfc44f0ded 0x402282c6750a0a 0xd6a3dac12d009e))))) (q (q (q (q (w 0x476423874d023a 0xca3a6c3d70b31 0x15a450285ab0f2e 0xce359840f0822) (w 0x1482207c6b30f35 0x1acc00044118d66 0x148635985268003 0x10fa293c6b30a51)) (q (w 0x1acc2bc443f8d66 0x15a6359859e8a53 0x147a28dc6b30a35 0x1acc120451f8d66) (w 0x15e635985ec8483 0x238a2cfc6b311d1 0x1acc0cc45ab8d66 0x536359814c8333))) (q (q (w 0x27822f6c6b31031 0x1acc504479b8d66 0x1f363598a048f97 0xe12357c6b30d5d) (w 0x1acc2a043858d66 0x88e35982228a83 0xf7a0d8c6b30361 0x1acc16e43df8d66)) (q (w 0x165e359859685bb 0x1a23e8c6b31029 0x1acc3e740698d66 0xbb635982ec8f9f) (w 0x1123e9c6b312a5 0x1acc06f40458d66 0x1f563598a2e81bf 0xf92191c6b30645)))) (q (q (q (w 0x1acc18343e58d66 0x111e3598446860f 0x1ca20ac6b30829 0x5c40fe40738d66) (w 0x233c25f46b3896e 0x1f5e34e868b07fa 0x21f411b81b503f9 0x19d408987f7139a)) (q (w 0x1f5c0a8814f09ae 0x1a14372826304c2 0x145429886c10de6 0x12fc2bf89d90b1a) (w 0x292a0a7c69d04fa 0x189438e86590236 0x19d426b868b0de2 0x9f40a7807d0106))) (q (q (w 0x46e4ec858d0d3a 0x3e202ec05d0cad 0x14f403484ef003e 0x1e8c2e485930aaa) (w 0x1b9c34e864706b6 0x1f40518099081a 0x1b9431884070fba 0x185c1eb83990d0a)) (q (w 0x3741ad40698232 0x1c1429d85c1014a 0x20c384810d0a9e 0x9d2052c11904fa) (w 0x1bf206ec22b0146 0x19640528647063e 0xf5c03480b1019e 0x1f0406e869d0c2e)))))) (q (q (q (q (q (w 0x39c33a40698732 0x46a034c4cf00d2 0x19d2052c6770622 0x23f45338119079e) (w 0x239c3e6844081bb 0x3a434586750e42 0x23944be83650e7e 0xcb419584130dee)) (q (w 0x1a1437287f30886 0x1bcc36080dd0db2 0x138c3bb85150b7a 0x191c03484bf0b26) (w 0x19dc00980a50d3a 0xe04188800f0e32 0x3e03483d307a2 0x1a2a052c36501f5))) (q (q (w 0xf5c3f940e78f1a 0x1a436c80dd001e 0x105a074c239001f 0x84406e80f90e22) (w 0x19d4007807d0896 0x43628a853109ae 0x191a08dc099001d 0x43408d814f84fa)) (q (w 0x25433a410d8d3a 0x3741a584410c8e 0x1a436c86850dca 0x1a2c34e800f00fa) (w 0x1a607486c1021a 0x19d44f4811307f5 0x26c050868b0c8e 0x1f40748069047e)))) (q (q (q (w 0xa6c0ef400f801e 0x164c2b980fb05c2 0x1a628a84bf0a62 0x99206ec3810e6d) (w 0xe6420340e9843a 0x44e00b886a821b 0x266424f81b30331 0x6ac345411b8656)) (q (w 0x6ce48488068333 0x6d618b834d0745 0x5c411bc1af1165 0xc46024883a8537) (w 0xb7c15082770f3d 0xa7c01282a0865b 0x161412c85868697 0xe8e28d852286b7))) (q (q (w 0x198a1e7c4570c4d 0x2c415244078232 0xb2c1f285fe8887 0x127e1ba87d287cb) (w 0x13be18088a70a29 0x246a148c2910d39 0xde40fe42438486 0x14f605e851a8a77)) (q (w 0x1b622a7c77f0d15 0xcc1c345e38bc6 0xdd41bb858701f6 0xce28a85bd0a62) (w 0xe1e04c80170499 0x148a313c6db0d15 0x64c26c851b08ca 0x1b6e09b821b031a))))) (q (q (q (q (w 0x1c940c681930d5d 0x1abe25f85330542 0xf42301c0990c05 0x99203dc07b0762) (w 0xc2417c43b18292 0x17b62f6813c8613 0x1ac2373c6b10859 0x1bc62168399080a)) (q (w 0x72a384c3ed0e31 0xf52384c709008e 0x1882339c3d30ce6 0x1c240834621824e) (w 0x2a0a384c09f0216 0x1ac21c1c7090706 0x1904534865f0226 0x133c30b83830216))) (q (q (w 0x1a341f58a688227 0xe0c51686170226 0x28b4177868c8227 0x22321f5c38314d2) (w 0x1204201868f08b6 0x2c01888250462 0x15cc04c868b001a 0x1240678113097e)) (q (w 0xac033805f03e2 0x5c0858a2d0d62 0x44e1c1865f14d2 0xd8408984c911a5) (w 0xfb41f588250806 0x1ac4015805f00ce 0x29a400b810b145a 0x2a62089c3830cbe)))) (q (q (q (w 0x1d40e281470416 0x19c08980ed01de 0xfac08586b10056 0x29a432f8017145a) (w 0x7140a340ed8706 0x3be03380ef02fe 0xbe40a3830b0649 0x17a089c02b0052)) (q (w 0x1dc089830b8e32 0x3b41c380ab015e 0x28b432f8099002e 0x3b61c1810b14d2) (w 0x197c08580170615 0xc2e1c18a690706 0x2bc05580770225 0x26432f8017070e))) (q (q (w 0xe0c085830b086e 0x26400b807a80ef 0x42c03b858301ca 0x1c8453f40778706) (w 0x12434581f10062 0x3ca03dc3830cbe 0x1d407586030496 0x264104820b028e)) (q (w 0x42c00b806707da 0x197c51686b10056 0x3ba055c38300ee 0x6dc1dc827301b2) (w 0x26435a848100f6 0x18ec006800b07da 0xe7c055820d01da 0x124033804b104a)))))))))) (q (q (q (q (q (q (w 0xac085801700be 0x1dc32f8a2d0d62 0xae1c18a690706 0x7b40f7817f0e71) (w 0x17e32887448097 0x126a033c7c905f1 0x92203bc74505ae 0x1a2a03dc28d14da)) (q (w 0x4ac41340ab840e 0xddc1d3857881b3 0x1fcc50d849711ca 0x1ddc39182bd0826) (w 0x3964ec858d09c6 0xa7a075c02313e5 0x148c505818d04ae 0x9e416b82dd007e))) (q (q (w 0x3b62b982db04f6 0x2a74322872b152d 0x161c42a811e81df 0x10442d1833481e7) (w 0x1f4c18b83c48227 0x161a0bfc4210f36 0x9c2524209817a 0x86c132420b804a)) (q (w 0x806100868a841b 0x1a020cfc19f0d15 0x179434542498602 0xc2e45e868a8497) (w 0xc5e33f80730da9 0x11a2192c2bd07e5 0xb1c34543358422 0xd86365868a858f)))) (q (q (q (w 0x14541fd85b30f55 0xe1e30d868a8707 0xb3e26982cf0c91 0x1be433c82e50d85) (w 0x1b1c345439f8dba 0x1af433e81b48773 0xfec00f83830852 0x14542d983c70b0e)) (q (w 0xf1e1cb84f0836b 0x14542d981b50789 0xf160a48262836b 0xddc2c085ad0a51) (w 0x10a43b8834d083a 0x9c27743eb89be 0xd54174803d01f6 0x15543b8834d06ee))) (q (q (w 0xba625f84df0852 0x54e0a985210acd 0xd3610d83890d45 0x8321f9c2d509c1) (w 0xa44341420d811e 0x23b220ec4e30bce 0xfcc44844378a42 0x16dc4ec858d10fe)) (q (w 0xb9434a43f389c6 0x4d40f142e58d36 0x162c4a44469826e 0x13260f882e08937) (w 0x1862267c04b1235 0x1be2238c62108e2 0x23c2c344d3894a 0x13c604788dc89c3))))) (q (q (q (q (w 0x1a2437a80730d85 0x16064fe86d08acf 0x173a2c1c1f307fd 0x133a2d1c4550a4e) (w 0xc4121c1650486 0x14c42c380fb00fa 0x30c35544cf8a2a 0x14c451b80fa8b5b)) (q (w 0x138c2dc85ad0a2a 0x16b607a8aa30dba 0x17d22f2c4570379 0x1eca301c1230422) (w 0x27da30bc69f057a 0x1603e808f000a 0x183e35589690c1d 0x183e30785ad0d85))) (q (q (w 0x183c4fb83c10d55 0x3d451d43c18dba 0x186e45d865e8c1f 0xf042d6860f01ea) (w 0x16b610387ae8783 0x1a2a121c0a30485 0x18da267c49d099e 0x11342fa463b91ee)) (q (w 0x1a060b282308c8b 0x7b426586930eb5 0xfec3ba803104ee 0x12fc0b2868100fa) (w 0x24fc519806883db 0x3d44a881ed0d16 0x1a061ef87d483db 0x1a0e1ba827f0a56)))) (q (q (q (w 0x9fc0aa88ed0b1d 0x10543ea427f8502 0x22442c885c506ea 0x147c290856504fe) (w 0xa0a13fc2bd09ee 0x159610b84158d06 0x81e10386e313cd 0x13b410b84db11c9)) (q (w 0x7cc448827f0506 0x1104020806903ea 0x2fc05d82070d16 0x1a2436184cf0162) (w 0x164c12a846f0dda 0x179c4ec85f7097e 0xf040f686ab09c6 0x81e3e6830683db))) (q (q (w 0xfca13fc5210ad9 0xc1e34f86ed0932 0x96c2b984331415 0x110425f84170c0e) (w 0x1a7c10d82bd060e 0xc1e37686890d86 0x1aaa26dc6ef0e01 0xc1e28c81ed060e)) (q (w 0x21a4279887105f1 0x2c4267456d88ae 0x15b618383c10ada 0xe0c2c385ab093d) (w 0x13c437686890707 0xca44fb856d093f 0x146435583070782 0xca62f2868a860f)))))) (q (q (q (q (q (w 0xf02183c3070d85 0xf3a183c3071066 0x46418344f1872e 0xbe41868780860f) (w 0x15b6420868a861b 0x14ea2c7c7d30fa9 0x181c0b882790322 0x1f3c15e88910e16)) (q (w 0x1a24355869f0436 0x163437c86c30dda 0x1bf40f6830713b2 0x117445f41ed8232) (w 0xa7a2f2c3070a77 0x9ec3e882b90322 0x162c4248829017e 0x14b4299872f13ee))) (q (q (w 0x137c25f821b0a62 0x1be42f2869f0a2a 0x117437686890d56 0x7b22f2c1ed060e) (w 0x7b62f280f50c36 0x12fa2f2c8a90d61 0x1042b781f307fe 0x25dc553868b0f4a)) (q (w 0x95435586ed057a 0x275c17c43ff8d86 0x3d455183fe8adf 0xffe37e830703da) (w 0x12d423b899f00d1 0xdbc4c6836b0062 0x129427183270bba 0x11344f9868b0f4a)))) (q (q (q (w 0x1bf418386f90d56 0x3d455183ff117e 0xd6c05886a487ff 0x27642c682bd1122) (w 0x179c24f89f68bcf 0x3d455181ed0782 0x1b0c1ff869f0d56 0xd3c2bc449f860e)) (q (w 0x17dc15e80a70a22 0xb0429545e793b2 0x10840bf85798af2 0x1b141ed83d90bce) (w 0x16cc058827b04f2 0x14542c381810bee 0x1e620bfc08f13b2 0x16842d783db0606))) (q (q (w 0x2c405d85ab0d8a 0x16cc4fb808f0b16 0xd8c28a874b0a62 0x1aac1ff869f093e) (w 0x11bc07a86891546 0x6061e081ed07ee 0x27da0f6caa70d15 0x16ac2c343c18c62)) (q (w 0x21fc15e858287ff 0x12fc35486e514c6 0xb4425f449f8d16 0x186e0f885fe8b5f) (w 0x3920f3c1e70d15 0x1b7436180e58186 0x13b4520468f8d56 0x17a4138821109b2))))) (q (q (q (w 0x1a4e25f853309be 0x290426884b30a1d 0x181c0c589de8967 0x12cc1198217132e) (w 0x74c4c3880d0d26 0x14cc2fb849908b6 0xdd434486ed097e 0x5c413b82bd0d86)) (q (w 0x7c44ec858d1122 0x182449244b390fe 0xa0c276821711ca 0x12740f980b10d06) (w 0x21fc0b884b30d16 0x1bb434486c31122 0x27642fb85c10b1a 0x10cc47344b384aa))) (q (q (w 0xfcc13c86070882 0x1a7c448887f0436 0x27642c686ed0d12 0x1a3c35584b30d86) (w 0x125a219c1810932 0x125e36e85ef0186 0x74c1f989f50d3d 0x21fc0f8849713fe)) (w 0x126437686ab057a 0x1bf4219818108b6 0x867 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220454363217930),(2,8671010108833265868823),(7,131955825270898),(12,13893034017),(13,118211594543287),(16,747805852612901954708832616486),(17,117661637238967),(21,1761313),(22,16711803063),(23,1121524412870746278),(25,2332724719933776404322046907244570),(27,1117005966949474319),(28,69520835506133846121111594),(31,14351922699557398528015),(34,23575750736072334194630666),(37,833264898855452814),(40,1058459725644292241),(45,8338910223695779127410),(46,842273747042017394),(47,6862891420187701469210),(48,1666451723256750181),(49,995415378846400626),(50,69823362131476081516896302),(51,968390482211733654),(52,2176931999320511864846),(56,96722773211589328304013344),(57,2312449737668424247267662166745110),(59,4243016879569996300310),(61,616563963000163936112596926579),(63,130872972157180921396854798),(82,10551893435766259572762),(83,7248511035),(85,132503030603822),(90,1080966175754780699),(92,114860719424477891580616733),(98,10200817688),(100,282277532887434866873424109578),(108,118208171581585),(110,116004315774998),(111,386577386038335460941741772061737450971162),(112,594258977182718892941544472590),(113,120410953392282),(114,409871000759697439),(115,14430101550),(116,11437499269896189689875),(117,1053959974441902255),(118,589421233734336549391709442841101262397458),(119,15704342561),(121,65289926773522866186215450),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,720663361889706129),(129,4243161012352003268634),(134,990912328974418034),(135,1117021912754938010),(136,58829979664463),(137,32039854976035746497052682),(138,1277980),(139,86871620321313),(141,7342497225312352008643822783447050),(142,12987588811663223259288),(143,50583642456090),(145,1414180314733232159),(152,85216178167850),(153,10671587361),(158,14905419600110310195234),(159,1040418382992457758),(161,131953543487632),(163,12081004712),(166,255045873156951779398740230154),(167,131951596347447),(169,30829305680793253087166474),(170,1324114369164148775),(171,1085496716369961130),(172,16644432015),(173,1085494515534733454),(174,1085494518957351078),(176,127008761258153),(185,6369444173129812637842476311650351),(187,1612345298024603689),(188,127006882013353),(191,36389928844256283073731004261929844767),(192,136354945515551),(193,87421510402193),(194,9150666051479267647654),(195,136355549880457),(196,8892371075658583056529),(204,1053944578527313966),(205,262473513392659557448776220682),(206,10994736881380184383498),(207,102815948431406),(213,1053944579131490446),(216,1072086298937728802744458010638),(217,517972787999858726),(218,7600454922966447415318),(219,12214255649),(221,1080950781651574799),(222,132506655146159),(223,842273745968218226),(224,842273747243212914),(225,1058470170803470504),(227,75264155662188648540119154),(228,129206173704365),(229,16644177953),(230,1080993118353334442),(231,16108069005),(232,8892389092256384262289),(235,409860004838113311),(238,1117016967100424306),(242,136901614207129),(243,792727002435403815),(245,6369290704535132968235430133874715),(246,132506654482478),(253,1441182120080048145),(254,247603725700719154157431570448),(255,1080977172146282669),(256,132503030833198),(259,963203790937091817228588015626),(260,409845160357314579),(261,58830448975883),(262,93695994163116321102151711),(271,15503999127),(272,282280554095039643588122443794),(273,4206118886174890352650),(275,100617462112370),(276,102816485367922),(277,102816619585650),(279,100067639189619),(280,837770147146154099),(283,2312442300053332911963914759372818),(284,1695895),(285,5906038813),(287,131953946189999),(288,940868888227695156322321924168),(289,1040449723704926350),(290,102816485294234),(292,69521130518900802700566599),(293,842268248410013742),(294,7969808679346279465096),(295,1117016964952678514),(296,3691380761),(297,75264635128894884081279129),(307,1121499123901980838),(308,3221479453),(309,1441283832623267872),(310,8597025012095827361942),(311,1080959577744670752),(319,164379270201354),(321,74955503988154381854113816),(327,1121496924475826326),(328,1080966177365057587),(331,792375319070627035314632597536),(332,1058472919313989746),(333,282280554205729115229970063378),(338,517946396431958042),(340,851283145722814619),(351,1414162722278776874),(352,1711431637256331309),(353,1116992773346951200),(355,1117024664487215150),(359,68613440133636077340803186),(360,15975272211790069760031),(366,8782530964222715566986650928168974),(370,579421831557859770564293869599),(371,87421509443607),(372,2332732150294427396269865938714655),(373,102816619552927),(374,30226429398166602210934808),(375,14430052505),(377,75264487744112170787610739),(379,127007485706326),(380,14228750536),(382,1017933926738837618),(383,136903627808882),(385,1468229558850879559),(386,1053962174002225353),(387,1117021915707818015),(388,1040449725651321031),(389,1121523314097201198),(390,8892371093803411013768),(392,132502896558225),(395,4665493985154719288114523450630166),(398,1058466323519627468),(399,1121516718168154226),(400,6714970653592272502815),(401,53171148218447224378777976373722177561),(402,32439284269081),(404,1085496718315634734),(406,6491148554827686996450446789574682),(408,136904701567159),(409,1080993118353318063),(410,6644457523),(412,9150643533480057020530),(416,1053962723422486682),(421,1414163272303001611),(422,65893319875754501448589363),(424,5905973277),(425,9187464955233519714418),(426,12618036865563303231567),(427,129207784546474),(428,517972787932479526),(429,18136064266755552825303066),(430,69519064483545852848431127),(431,51509958094007308731010578846201298954),(432,708172733762614003680923615263),(436,1504245711217672206),(438,25841274978329),(447,824246153520562329),(449,247614304908503967882344128534),(450,63140358268550226457282989915346690082),(451,1058448727105191982),(453,15385098017863092363295),(455,409868250168680467),(456,96217870901278),(458,118211795902578),(459,120410819158130),(460,120410953375858),(462,8634062632476034154611),(463,74962034874231483970510935),(465,30225064149929771279728650),(468,16711598134),(469,981902930159788147),(470,118208171557009),(471,7859263338288086687922),(472,1396207697397170198),(473,4868318111417775994417799922114592),(474,127005405601937),(475,1558296054712647754),(476,8855495628299160141870),(477,136353804386393),(480,986372990856740950),(482,1396207697464320022),(483,1121520566727778418),(484,1540278906820018198),(485,12684034080),(487,8671010161618616500338),(494,87421711761561),(495,1837523629521862681),(496,118761685901495),(497,10671570977),(498,450378656582443034),(499,968391028141899890),(500,136903762043084),(501,282280555423367366275353853984),(503,136903761952921),(504,8670987648570161209459),(505,34760528474056617219178528),(508,113811266068649),(509,17594266599438),(510,1080990366620311591),(511,15089702383366273490966),(512,3221487645),(514,130306826453197),(515,102265185058849),(517,986405979695562867),(519,32342455257719094366240786),(520,218255339962378),(522,479158780720987261069051009840756457488416),(523,4026990624),(524,131957033476273),(525,517973337956999210),(526,594281949503914164043688362099),(530,1049437680969285774),(531,74961444416261848979669079),(532,6174736416),(533,414379548256632864),(534,986407080079573106),(535,7785373756),(536,1540278906819895321),(537,9150643508734668832799),(538,4026990623),(539,30225064172451617707278346),(540,7932942225992777457819),(541,32947139636544433371283490),(542,16711401502),(543,1012721393541430119660534218762),(544,355810211233259542),(545,698121168120897578),(546,124258908258418),(547,6368924221690545846916723656425482),(549,30790016974870),(552,194620672491619),(553,194621209362531),(554,194621209395299),(555,129208120270962),(556,15705358563),(557,15436898419),(558,15705333875),(560,224307419086888),(563,124806650757288),(564,166029410197518),(565,1085496717980688557),(566,136355885252788),(568,886434588963667251901177192481),(574,1085494518957662409),(579,1675403390463148084),(580,968376186748395635),(585,287),(586,1117020816129196200),(589,470998320466051795553780915749505871372314),(590,355810211233259546),(591,72544183090869442405908512),(593,72544183234975834456121423),(594,58830449360938),(595,963883580156223566),(600,1058470170803388525),(604,65889777844154731103141898),(605,282276625233717865230715060255),(607,432),(608,131957302050988),(609,130307833036972),(610,131957301805228),(611,113260302041118),(612,175933739204640),(615,8523219964218478682138),(617,1117021357025607722),(619,118210050777247),(621,581898317464849825274986209434),(623,420),(624,391843406298734618),(625,416),(626,134154512908402),(627,136905640812658),(631,463918595677175822),(632,71032915284526946693070962),(633,1017933926604423282),(634,1117016966630621298),(635,15089589791725851959306),(636,10551947470165694996502),(637,1017916332539568242),(638,1058472916629209118),(639,75263971167721363864731762),(642,1080981572138811544),(645,9187523502030688821363),(646,136354006221005),(650,428),(653,213857293451274),(654,113811198918815),(655,216056316706826),(656,222653386473482),(657,14315123789751604543522),(658,2312442301262406305528384630046738),(659,224852409729034),(660,1747451636638908488),(661,15089887040847405711394),(662,3449143),(663,3481903),(664,3514655),(665,3547451),(666,1585399024592289884),(668,932353976664580118),(669,1053969320290738291),(670,14351976735605900140554),(671,3186971),(672,27202970916779489044348938),(674,842273746773524594),(675,3416349),(676,1058473471284658290),(677,463901001343385614),(679,1044962120432017454),(680,23879015370781403396653070),(681,122414291183437625738649622),(682,3547423),(683,14499591230488700059682),(684,1085496717511073962),(685,14794739135668052885538),(686,3187043),(687,3186983),(688,136901748514985),(689,11031603344631304355874),(690,32155801470230987733786074232690697776594394824736),(691,5030607096387571513239377558102038),(692,1837523629186318408),(694,1040455772025577518),(695,71334740879529738610385041),(696,424),(697,3547439),(698,481935743771099215),(699,1040433780786192499),(700,4561019641240901664284558737291852189136125986),(702,85771571142672),(703,3547447),(704,421967084667289578646179748031015021772834),(705,71946777714159531832676183560560132128),(706,32989308665882),(707,17594266632214),(708,13208332681418425950255),(709,10551929453568162258970),(711,123323420558927864139448352),(713,3547457),(714,96217939001497),(715,1022662088029581465168818470943),(716,396364600662482975),(717,1121524412602171542),(718,486447589735653418),(719,1824007879146070043),(721,4206335084794386464778),(722,9003029041347177382002),(723,532359555005559852862892752910),(724,3514703),(725,1842004685469507611),(726,132505044115601),(727,391843957598060575),(728,102816686727282),(729,3514711),(730,17780452830676257372643791779796344850),(731,3416379),(732,3416411),(733,594267439737468359322582122510),(734,3514715),(735,1080992561147732067),(737,10738720922),(738,3514721),(739,100617260548239),(741,1053945129088696474),(744,3449191),(745,3481959),(748,1612415116274950179),(749,8338914727845095194738),(750,3416427),(751,3481963),(752,14905419605058649391138),(753,100954161428939081547038734),(754,8523382169683648700569),(755,4206272026155816542260),(756,3449203),(758,30226576909051202770370594),(759,16644784221),(760,14430101663),(761,14698537165),(762,1017933376915914866),(764,1121520564580032626),(765,837770146072354931),(767,4026925088),(768,1058472920589369458),(769,777494657023771288320912875551),(770,100954161410918086504693774),(771,3959832618),(773,1842027227269890082),(774,6936818046562150334579),(775,113254932422687),(776,129208187412594),(779,11585672271060462428186),(780,113259361976353),(781,11878760480),(782,119856431841313),(783,1098993770350174322),(784,126453501706273),(785,1121511768487010418),(787,15503843374),(789,8670816494190054449266),(792,986406526230118514),(795,1058472919582457970),(797,71032915316054894205812850),(798,71032472508611137922777203),(800,990912328974811250),(802,981902378457251939),(804,6936818041063652671602),(806,63779392733266),(808,12483526717),(811,842273747041992818),(815,10604380193),(818,6936818044912748806259),(820,963870386419859479),(821,1058473471284396146),(823,102816619053134),(824,842273197286178931),(825,981902929555538035),(827,109413957820530),(832,123323420558923465891250201),(833,7139655792371633129678117485674521),(835,513460389258977294),(837,1425454),(838,121510733349021),(844,8634112154473641828406),(850,8634062633025789968498),(851,18136064199188913963876374),(854,16711794832),(855,30225359365397192252915738),(856,119311441690777),(857,2211047596191687800993332804730896),(859,129207784546347),(860,3959881760),(866,8080367507011749019670),(868,59485042147181789892837731798043901986),(873,1245217),(877,61479127524810860449049741262502297618),(879,87421644644385),(883,8080642290365123182706),(884,136901748514997),(885,52895744001403356337938458),(888,8744743097464490475634),(893,842273747646120104),(895,247724370401951767),(896,986399382491603098),(897,127008090284185),(898,3383583),(899,2213861508018545573910),(901,481918149437308975),(902,12282306713),(903,517972787932512298),(905,127005338452127),(906,14497276111),(907,130872971697813208642543630),(908,14497276047),(909,8080516178031825715357),(911,26391433527334),(912,463901001410535438),(914,32989308600346),(915,986391133402873998),(916,72538648572195291275821096),(917,10671562897),(918,103916399558813),(919,127008761372879),(920,1058466873409683663),(921,129207314800711),(922,1058472920723677391),(923,47834259308566),(925,72844680538322124993282214),(926,129206509478030),(927,1058448728514674830),(928,132503232192687),(929,11142297321521979711530),(930,517946946456313882),(931,343),(932,1080983769818849307),(933,1040451924875927666),(934,977328952593276959),(935,131951864815675),(936,13892698183),(937,55617339480852335115362330),(938,136903627759820),(939,1058472920455176306),(940,968374535870193809),(941,127558852591791),(942,968374535870169230),(943,175925820325936),(944,190221619118106),(945,2213875032012305465370),(946,932341340871843994),(947,193520154116128),(948,193519952330781),(949,132503701938349),(950,72544220164525770350887084),(951,788217356501598353),(953,5905842205),(955,3416445),(956,932341340804694166),(957,127008023109774),(958,1085494517078286505),(959,1044962120432017583),(961,94909827478771122207686703),(962,30789479956497),(963,120410080493651),(964,14430101646),(965,103366957998188231465033759),(967,10551893420373096783894),(968,136351858475181),(969,136901748514988),(970,102816753819802),(971,10551947481160811274251),(974,11142315338119445266446),(975,828762947891413043),(976,13892837530),(977,136349642858551),(978,1117021362932006955),(979,8782565635006407006921444039057430),(980,113810192195737),(982,129207314800782),(984,96218677321870),(986,7637668203529170501777),(987,1058466323049865370),(988,131951059410991),(989,8523328116583991533599),(990,113810661957786),(991,968389380955103382),(993,1040449724912812182),(994,113813010899103),(995,129208120172658),(996,118211594494102),(997,14942074387581001416719),(998,14351814606019314769930),(999,247611886318976968973818789919),(1000,16616546745664767841152858179516882954),(1001,1837523629521952844),(1002,15054128486197316149280),(1004,129207314800838),(1005,8154384215269987958920),(1006,120410617782426),(1010,6107578442),(1011,2312442300355490579888528234397719),(1012,175925618802717),(1013,986391685037965471),(1014,247615514129579597174357114890),(1016,1040449725517127830),(1017,6107627552),(1020,932347937874485393),(1021,986375740105891982),(1023,15503843487),(1026,127008023109791),(1028,15571149026),(1029,87421510402081),(1030,11812593815),(1032,14497276114),(1033,127558852731055),(1035,109412078534798),(1037,118209782366383),(1038,100616052662417),(1040,127008761307311),(1041,1058466873409683661),(1045,4026990640),(1046,113810125070489),(1047,8707921672962785788108),(1048,101167351988383),(1049,15772377295),(1050,481917599077490714),(1051,62266394973562410019053594),(1057,1058466322848276639),(1058,12618090908207934595091),(1059,131955757875289),(1060,10551929453568162258958),(1061,1080993118353457354),(1063,100616052662414),(1067,118211594076303),(1068,1441288230401441847),(1069,824258249557745814),(1070,127008761372855),(1074,517964540790104090),(1075,1378133375638200343),(1076,1085496717980950733),(1079,127008761258150),(1082,136355885252797),(1083,118761685852343),(1086,3758489632),(1087,3959816224),(1088,119857237147681),(1090,127008090284191),(1093,1085496717980852429),(1094,8670987640872774353070),(1095,127008090284215),(1096,175925820325920),(1097,175925820260384),(1101,3652689537967054798858),(1106,932332544577454225),(1109,1058470170803519662),(1111,1666395090622799925),(1112,113260167823388),(1114,13893181582),(1115,113810125045910),(1116,13893156879),(1117,15503843473),(1120,127558852665510),(1128,824246703410585742),(1130,8375664079363223412878),(1132,1117021358166696035),(1133,16174727222),(1134,1490998),(1136,1711427238203187229),(1138,1711543786435682336),(1139,14315123789751940145186),(1141,1441184319908610073),(1142,14905419600110645796898),(1145,109413152407694),(1146,113812742463647),(1148,8670987648019868377263),(1155,16174530590),(1158,118761685827751),(1162,927827294809686048),(1167,13892845727),(1168,1116992773347270679),(1172,11437499272096421175334),(1173,203417369329699),(1175,8855495625552529277082),(1176,8855495625550381531290),(1178,15503999119),(1179,127005942538399),(1180,644071375254183978),(1184,12765628834750780792858),(1186,14430101519),(1190,96218006151321),(1191,11812593834),(1194,8707921672960638042284),(1198,8375664084311025746090),(1199,1080977723512455310),(1200,101167352111263),(1203,16107814929),(1205,463919145969901590),(1207,118209245339802),(1209,118210855952538),(1211,16644685968),(1212,14631010397),(1213,91819959640206),(1214,16107815056),(1216,127008761053359),(1217,96768768680081),(1220,102264782405665),(1221,990912328639144093),(1223,119857371389982),(1224,1121523315976298665),(1225,13892968599),(1226,1080993118353195178),(1227,136351522848936),(1228,13355924648408021327914),(1230,12322780866295170981919),(1234,13892968618),(1235,1085463728873414798),(1236,842273747780182166),(1241,127558852731046),(1243,120410617364555),(1244,1040432681274720431),(1245,8486322008206566809616),(1246,11437499272096421175318),(1251,1117019163639275559),(1253,8117414156033902870561),(1256,11437373171306787553299),(1257,968370137823649937),(1258,96768768680078),(1260,413),(1262,102815075917981),(1266,136904701304985),(1267,1040432681274704047),(1268,1080977170870165519),(1270,129207314800655),(1271,788217906391629969),(1274,113811735838895),(1275,1753174),(1276,66498484090639526938230929),(1279,8670987648569691291822),(1280,13283268078368901627942),(1283,100615985537169),(1285,7870322672225898957079418149060642),(1286,1058455326389821582),(1287,15054155509445018583078),(1288,7261357683982152086525294183497762),(1290,96768164479022),(1291,1080990368231252039),(1292,127007485984943),(1293,208914994651196),(1295,108202661326189092844003375),(1297,1080959577744703520),(1298,127008761372847),(1300,136351656902713),(1302,10604478497),(1305,136349105922095),(1306,11807033179050565034016),(1308,16107405373),(1309,113260301500449),(1311,960756330244685100811729256480),(1312,52174349017582079009859655311515041832),(1313,8043744286519219970071),(1314,9150553435097082044446),(1315,788216805939486750),(1317,1441283832623333408),(1322,7969822193993922060424),(1323,83016886444082),(1324,10470162465),(1326,111829881506892948957519927),(1328,1117021362930966571),(1329,1080992565912002603),(1332,10604445729),(1333,131953476337832),(1336,16644276317),(1337,16107405405),(1339,481918149437284378),(1340,3800385095994014294027),(1343,126454441230369),(1344,2312442299146564760276648040136722),(1345,10201727009),(1346,109412029908202684592807978),(1347,1040450275608232111),(1348,74962293209726506155507880),(1352,481917599413043247),(1353,120407261962397),(1356,16107421729),(1357,119857371365409),(1358,128653464518689),(1359,16174759994),(1360,91277847448039477437923375),(1361,16644292641),(1362,14905446625006609326090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564823,get4 s2564823 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564823 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb4160856509b1 0x12dc25042c18d12 0x13b414144978322 0x1a2437682c10d06) (w 0xb060f889f48507 0x2ec10b814d0b69 0x1e9453b870b017e 0x1be434486ed0d16)) (q (w 0xa0c16086c2842f 0x5c426f85e904aa 0xa0e43f82bd082e 0x9e405f82070a45) (w 0x85c141869f0c2e 0x14cc2ee8171092e 0x105c29885c50bee 0x113c25f84e310fe))) (q (q (w 0x1bd437c851513b2 0x1aac15e86ed0d12 0x1282103c1810866 0x1b0a0c8c1910372) (w 0x28c31841b986e2 0x1f404783c0842f 0x9cc113804a8507 0x9ce05181631036)) (q (w 0x3ea160c2770ea5 0x89c42d43c1928a 0x12861cc801a8867 0xc402082730d15) (w 0x81c35586dd0d0e 0x1a7c1ad84168967 0x13e41c5854c89a3 0x1b414d438b857a)))) (q (q (q (w 0x48c15188911126 0x153438285b70b1a 0xe2c1e080c3057a 0x1aac36e80c30dda) (w 0x81c25986c304aa 0xaf436e80c309a2 0x22c11b41238d56 0x1c942c2841702e2)) (q (w 0x48c4fb887f0b0e 0xaf406184d104aa 0x81c37686ab0dba 0x126024868a8247) (w 0xaf411bc2c1082d 0xa8e2cf813c8537 0x3ca160c2c90bfd 0x3ce20987f307ae))) (q (q (w 0xda41a480270225 0xd2605882168227 0x159c18080f70225 0x1a2428a85a90d86) (w 0xd3c3e943698dea 0x103421f80a70852 0xcf43d684090062 0x2c41fb849906d2)) (q (w 0x145429880bb017e 0x1f4a1a7c6890dda 0xdd41aa80f7087e 0x16cc29886c30ace) (w 0x1bd434486ed0a2a 0x1a2c3d2858286d3 0x13d41c0836901d6 0xfdc1a7845909e6))))) (q (q (q (q (w 0x27dc05f80b104aa 0xaf41a484bf10fe 0x118c28740eb8dda 0x604075434988ca) (w 0x3ae3558123040e 0x8d40b881af0829 0x16342e082a11126 0x1a9c2a687050b6e)) (q (w 0x1bb415e80f90e0e 0x1042a8434f8d12 0x190413983270d16 0xf54069868d05f6) (w 0x1f431887c910ae 0xe6407a8255069e 0x34c25086c281a7 0x6bc1a4822081a7))) (q (q (w 0x5c42fb808b046a 0x105c2c385850e4a 0x34c4fb887f13b2 0x95435582bd01d6) (w 0x18c2045c123040e 0x23741ad80b10132 0x1be2069c2bd082e 0xc436187ad02fe)) (q (w 0x1a7c047884900e6 0x14c41fb86890dea 0x27642fb83490a2a 0x105c51480d313ee) (w 0x60404586ab057a 0x2122045c2070246 0x46404540d393da 0x6c2075c5170117)))) (q (q (q (w 0xa82091c57308d2 0xaf43a242078f3e 0x8863a486a90d3a 0x1b6435480e50d81) (w 0x5a44d940e581d6 0xa8607586a884e7 0xd3e206868d0b75 0x2d605a8a7301c1)) (q (w 0x15342db8507040d 0x28c058888f01f6 0x3d41a780b509b6 0x2d615e848f0932) (w 0xc402082430d15 0x22c42e8479016a 0x39407582a104e6 0x38622e885c816b))) (q (q (w 0x16ac2c740b5816a 0x81e34286e506ea 0x27dc26789d90b82 0x1b0407582a1016a) (w 0x442cd40b581d6 0x90e0b4866b0532 0x26e411381ff028d 0x7fe248850313ce)) (q (w 0x7fc3bf800d0355 0x127c28b824302ca 0x22c28b824304aa 0x1f4c17440b5816a) (w 0x1b94191864683ff 0x11a403481f503e6 0x1a2c1798041093a 0x12fc2c685730912)))))) (q (q (q (q (q (w 0x3ac354808b13b2 0x1b940ff4069816a 0x14c41ba80fb0b56 0xdd40ff42278a2a) (w 0x89c01e85270dca 0x14542d98301108a 0x137c2e885d90de6 0x3ac354806913ee)) (q (w 0x3ac360403d816a 0x8da01ec03d00d3 0x1aa415e82170162 0x22c072803d0a2e) (w 0x170410380fa842f 0x89e28a853113b2 0x1bcc03980f70535 0x89c26f85d10bb2))) (q (q (w 0xfdc10b89f70d52 0x39401e8517016a 0xfca01ec0690116 0xd241c140698dc2) (w 0x27642fb808f057a 0x2d637287ce80e7 0xf410bc0eb0d39 0x6bc05d83a2844f)) (q (w 0x1d141a5827b04f2 0x2d415e88910c0e 0x27642c686850dca 0xa8410d84bf0a66) (w 0x1b040758227016b 0x4d4039422781d6 0x137c29686a9041a 0x1b0405a869c80e7)))) (q (q (q (w 0xc9418f8646816b 0x39446e85170d52 0x3960458227007a 0x23c2c382070d51) (w 0x1a7436089d90b82 0xf407289f701d6 0x5bc09a815281cb 0xf4c1c9830881d7)) (q (w 0x3ac132415387a2 0x2ee10d89bd0176 0x54a075c7bb0a71 0x1434300416f8d62) (w 0x1edc36d8442840f 0x52c1c0838d047a 0x17a410684dd09b2 0x86c26f844b0a5a))) (q (q (w 0x9dc52a414b811e 0x21bc00e814904c6 0x115c19d860105f2 0x13c443482f8803b) (w 0x23cc1b9423788ae 0x9ce193870e847b 0x110401887ad0d81 0xa6e058828307f6)) (q (w 0x1cc441186b10c71 0xe641eb8429081a 0x1f404189f7085a 0xa6c24e85870b16) (w 0x168a14dc5150a62 0x10fc0ff413b8276 0x98c11a822283ff 0x88e00f815104ca))))) (q (q (q (q (w 0x940d785211549 0x22407b854b0e42 0x3e411180fc846b 0x1b9a07cc5550afe) (w 0x147c29b42238ab2 0x25ec0d540438086 0xe243f241ab80b2 0xba63d483ba8543)) (q (w 0x4ea184c94d0c8d 0x54450f8a7913a2 0x174425f857f0932 0x24d4083432389be) (w 0x1cac4be434f843e 0x1b6405c865886d3 0x14cc28a85bd0d52 0x2e64ec85f7097e))) (q (q (w 0x23821c1c7f307d5 0x1f14345438b8846 0xf0622884dc8747 0x12921e8c5db13ed) (w 0x17a426e8381136e 0x68434543eb89be 0x6960d2868a8343 0x1a2a0b1c1630d15)) (q (w 0x59c345405780ae 0x10263ad868a82cf 0x1a2a029c0530d15 0x81434541e983d2) (w 0x69e0e981a6840b 0x1a2a0d4c1d30351 0x59434541ef83de 0x136026868a82cb)))) (q (q (q (w 0x1a2a02cc0590d15 0x1ec434542038406 0x108e0e9888c882b 0x1a2a21fc77d0d15) (w 0x2354345405180a2 0x118e0e988aa8887 0x1a2a23cc8f50d15 0x253c3454489929a)) (q (w 0x128647c868a893f 0x1a2a259c73f0d15 0x1de434544cf9036 0x136e4b0868a89a3) (w 0x1a2a27ac9a70d15 0x264c34544f9901a 0x141e4ea868a8a07 0x2552286c95d0d15))) (q (q (w 0x74c4ff450f83a6 0x14de0e9863c8a3f 0x1a2a29cc6490d15 0x74c2e545519322) (w 0x159e512868a8acb 0x1a2a1dac3b50d15 0x204c3454583950e 0x168e4f7868a8b37)) (q (w 0x1a2a2d5c7650d15 0x274c345423f847e 0x16ee50c868a8b6f 0x1a2a154c2a90d15) (w 0x1cec34545cb9372 0x16562ca868a8bb3 0x1a2a1fcc3f90d15 0x74c5114601948e))))))) (q (q (q (q (q (q (w 0x18f63a0868a8c13 0x1a2a320c9830d15 0x74c1374649941a 0x9be4c0868a83a7) (w 0x1a2a28ec51d0d15 0xbac34543338666 0x6f60de868a85d7 0x1a2a335c96f0d15)) (q (w 0x564345410f821e 0x1a1e4d2868a82b3 0x1a2a347c6eb0d15 0x20843454425884a) (w 0x1a563b5868a8d27 0x1a2a34dc7130d15 0xe4434544d789ae 0x56e0ad868a8723))) (q (q (w 0x1a2a167c2cf0d15 0x12c34546a78ede 0xc46188868a8097 0x1a2a35ac8430d15) (w 0x8f434541ab8356 0xc26184868a847b 0x27da2d6c5ad0d15 0x1ccc2c4468b8056)) (q (w 0x113452e84568d8f 0x1b4636d829e8d97 0x25f2370c08b0cf1 0x12244c446e3809a) (w 0x122436946e78216 0xad42ff46eb8216 0xa7449c81008ddf 0x1222080c6af0162)))) (q (q (q (w 0x35c335429d8216 0x27c21684890252 0x12641eb83f313ee 0x1bac35c87a30dda) (w 0x17b2335c6e10d56 0x21fc21481f906fa 0x16dc314866b06fb 0x1ae43d1827b04f2)) (q (w 0x1aac376868913ee 0x12222f6c6e10dd6 0x179c538866b8252 0xf6c376849907e6) (w 0x1343fd45e787b2 0xdf432d86dd0c52 0x1bb434487730fe6 0x9ec13c85e706fb))) (q (q (w 0x1bac2f686b90f46 0x226a2f3c6ab0dc2 0x1d14132834b00d6 0x175450084550436) (w 0x282c0f9855d0aae 0x105c43f827b04f2 0x15cc15e86ed0d12 0x174425f85330afe)) (q (w 0x7d4080445589be 0x98c415825f00fa 0x10a080c4bf0afe 0x1c8438f80438326) (w 0x274408082db01da 0x1154085868b024e 0x271c25f857f0a66 0x1bb437a82bd0bce))))) (q (q (q (q (w 0x95437086ab0d12 0x1362076c08b0932 0xfcc0c9c46508be 0x115626f85e907e7) (w 0x1aa422fc21b0932 0x886110867488cb 0x155e22d82550a3e 0x11942ab82270ce9)) (q (w 0x1f405887b48aaf 0x99430487450c8e 0x9541fe82bd064a 0x12fc2bf86a90436) (w 0xe2c20980c68bab 0x14fc21d806b014e 0x1d140f981f504f2 0x282c132837514f2))) (q (q (w 0x1b0415e887f1122 0x175434286f307fa 0x17a40c9855701ea 0x16342fb85730afe) (w 0x276425f84df0436 0x126412a84650d52 0x12c619384b08717 0x181c3f280a70316)) (q (w 0xe2408180c3131e 0x30e10d868b1536 0x73c053840d1395 0x2c425681cd096a) (w 0xaf430387450316 0xe2c22d84070436 0x736058868e8207 0x73e08580590b56)))) (q (q (q (w 0x40a256c0530209 0xf0229fc38b0dd6 0x148c28d85cf071a 0x9e40a883c18a56) (w 0xb9c225826504f6 0xd2c09b818d0162 0x64c15e86070e8a 0x17a408186a90436)) (q (w 0x12fc26f857f0a66 0x12641c5868b0a7e 0xb9e10d84548207 0x1bcc1ff813b141d) (w 0x137c2e8835b017e 0x86412c82570272 0x12fc29982791482 0x1634448887f02e2))) (q (q (w 0xaf44ec85f70692 0x1aa408184990cea 0xa6c0eb86d88277 0x40c09d86a90cea) (w 0x5c60098a148277 0x165408a80b107c9 0x4e418486470252 0xd2413d82791482)) (q (w 0xaf4192887f1122 0x163409d84990d52 0x12fc29989d90bee 0x113436386f283af) (w 0x75c26f85d10a3e 0x27dc04a83528537 0x1bcc36086470646 0x4ec081829b064a)))))) (q (q (q (q (q (w 0x25607681d70d52 0x104c1d3831b0709 0x1b9436c842f0fe6 0xaf443f88910d0a) (w 0x4ee4ec85f70b1a 0x4ea14dc43b014d 0x2560eb86a9012a 0x254375813b9532)) (q (w 0x1c8409b804283af 0x274408082db0e86 0x15cc345810b02a2 0xc8c07a84bf0afe) (w 0xd2409386f30d16 0x1aa44ec85f7057a 0x25408181d70276 0x25610d83f28087))) (q (q (w 0x10e07685170085 0x150a076c12d0911 0xd2c04680c70002 0x12fc299844b0b0a) (w 0x31e06c897c8003 0x1602081c6a712f9 0xae415b816d026a 0x15fc20b887d1252)) (q (w 0x137c2f48193097e 0xc1c33a413b8436 0x7342d1416d8086 0x1b9c08581cb009a) (w 0x19e20b6c46502da 0x1aaa0e6c043060e 0x2a0a0ebc49905ce 0x10c0eb829d03da)))) (q (q (q (w 0xb720b6c1cd02da 0x161415282d903b6 0x64c09a880b0162 0x17a403e808d1252) (w 0x12fc26f844b0afe 0x1d7a046c21b0d16 0x164c2bf853302e6 0x6341e04173857a)) (q (w 0x1b6a0ebc34b039b 0x9942e7806b08a2 0x7d413c81d50a56 0x224c448860703e6) (w 0x17a40c986890c2e 0x137c2c6857f0a66 0x1aac10d89d9097e 0x10c237849904aa))) (q (q (w 0x33438041d582da 0x7b602a853683b7 0x181c13d827903ad 0x19e4344808d057a) (w 0x137c29985e90326 0x86c3458499097e 0x10c183846f0d56 0x12fa0b6c1d502da)) (q (w 0xca416341d582e6 0x122c40441d788ae 0xe1211bc457046e 0x105c2fb83db07b2) (w 0xaf44ec87f310fe 0x17dc1c282e0853b 0x1bb414e42b78b1a 0x1b742f786ab0d12))))) (q (q (q (q (w 0x1f1c4fb86fd046e 0x954021816d03ae 0x115c0c3880883af 0x1e440bd81468573) (w 0x95404880af049a 0x61404880ae82f7 0x115c09280c502f6 0xac10382b90216)) (q (w 0x5b418384fd03ae 0xbd42d2417b8086 0x12d427488bb105e 0x17bc15e80a7085e) (w 0x8dc35581cb0dba 0x5b422b825502f6 0x29e0eb802b0086 0x17a426c834d0c99))) (q (q (w 0x1cc350416d89be 0x17a424c80950cc6 0x40c328407389be 0x86c152829f0162) (w 0x62c41980730d52 0x14cc4fb8517132a 0x181a04ac0a7097e 0x25437584070436)) (q (w 0x131428785670316 0x10c0538517132a 0xfc42118566812b 0x25602180950676) (w 0xa9426e80b10f0d 0x40e26f85e90436 0xf320bdc2270cc5 0x13a41c0850908ee)))) (q (q (q (w 0x26f426c84dd04ee 0x12fc2bf844d0436 0x25435484df0bd2 0x29c1f4815300fa) (w 0x101c06941538086 0x62c08186b50cc6 0x12fc2aa833d095e 0x62c254810281a7)) (q (w 0x2a640394103889a 0x1a6a039c44d01a6 0x10c03986a90206 0xcf40d384ae80e7) (w 0x2a64072867481a7 0x181c0fa86da830b 0x27642c684ed1126 0x86c26e838d09b2))) (q (q (w 0x1b420d3c4df0bd2 0x23416b827904f6 0x137c2f484bf0a66 0x13741c681a70436) (w 0x34c0c286a90436 0x113426f85e900e6 0x13140a989f7012a 0x34e203817a80e7)) (q (w 0x1ce053851700e5 0x25425781030d51 0x1372081c0730676 0xe0426f85e90522) (w 0x113412a8103080a 0x29c28b8073012a 0x25615086a280e7 0x1a4c36581cf1535)))))))) (q (q (q (q (q (q (q (w 0x137c2f4804308be 0x142423b836a8207 0xfbc0f2816d09d2 0x10c42558635089a) (w 0x1a8c04a8389064e 0x1cc28a85b30206 0x10c3aa89f7098a 0x1b9c2034095814e)) (q (w 0x34e37380d28207 0x1a2c06186cb1535 0x137c2f486eb0187 0x119406980730086) (w 0x20b452c4095812a 0x144232865f1506 0x17a40614051812a 0x1612061c04309be))) (q (q (w 0xaf430e86a70162 0x1adc30341539102 0x137c2f481530d96 0x34c061821b0d16) (w 0x10c04a805108ca 0x954110405180e6 0x2543ff8042812b 0xd2c09b81cc812b)) (q (w 0xb5c13c827b053e 0x14cc2f4819303aa 0x86c34584bf09be 0x7d413c829a82db) (w 0x5cc2098685031a 0x1b641ba860710fe 0x1264354821b0d82 0x1aa20b9c095097e)))) (q (q (q (w 0x1440b9816d82da 0x1cc021846f0932 0x27da028c0a70a2e 0x113435487350296) (w 0x10c23280950a3e 0x1cc0f6867480e7 0x29c28b8465012a 0x19d4395864680e7)) (q (w 0x117c07283250c12 0x145c03986a9057a 0x9ec0cd4073814e 0x1614000802504f2) (w 0x197433682bd0c0e 0xfdc34584990dd6 0xf02000c1190242 0xd2c0c9829f026e))) (q (q (w 0x17a416b827904f6 0x12fc26f81d50a66 0x86c34584990002 0x1440d6846f0d52) (w 0x29c28b804300e6 0x29c28b80948003 0x1b2c25840958002 0x104c1c48513076e)) (q (w 0x17dc2de85e9057a 0x276428a84df02a6 0x34c061821b0d16 0x1cc02880430342) (w 0x12640b680950002 0x145c039804308de 0x115c3494001814e 0x1b64209829c80a3))))) (q (q (q (q (w 0x17dc15e83490d0a 0x1f1c4fb86a913b2 0x4021883300a2 0x21fc0f8826e80e7) (w 0x10c3548457012b 0x14ac2c740c38002 0x1a140f981f504f2 0xaf443f88910692)) (q (w 0x17dc35486c106ea 0x27dc4ec858d0b82 0x403980c30f8e 0x131428740738086) (w 0x8b41cd814505ea 0x20cc02883cf0bea 0x62c098405188ae 0x13c400e8637125e))) (q (q (w 0x10c000810b08ae 0x1cc25f857f04aa 0x743018a9a803b 0x1415e84bf0a66) (w 0x126409f865f14d2 0x10c000802b08ae 0x115c1a780730206 0x1cc08580010086)) (q (w 0xbe42478610800b 0x115c27884630676 0xbd40a2876c803b 0xf3c2fa839b045a) (w 0x144002801d08ae 0x10c05380730056 0x29c28b800104aa 0x1f4422784968003)))) (q (q (q (w 0x21242c580bf0176 0x12fc2bf8555011e 0x86c0c984e30bba 0x181c14b84df0bd2) (w 0x1a4342867510fe 0x12fc2bf89d90b1a 0x39c4fb86a90436 0x95405a40058002)) (q (w 0x1da002c0050cea 0x83409a835f017e 0x1a2c25f857f011e 0x177424b86750436) (w 0x13741c684d909c6 0x86c26f85e9089e 0x2a7453f81030d16 0x1342002c001000a))) (q (q (w 0xdc415280b10022 0x7602c851d0316 0x10e05880cd00bd 0x13440cc807d0761) (w 0x1f52028c00100b2 0x14ac1d287290636 0x137426c827904f6 0x113c448819106ea)) (q (w 0x1a14379887f0d82 0x17744ec85c10b1a 0x137c2f4819309c6 0x12fc2bf805100d2) (w 0x410d80050086 0x7400240438d52 0x31c05c401d8d52 0x1a40028255083a)))))) (q (q (q (q (q (w 0x1aa40008043003a 0x2c403e8076803b 0x10e0858107020a 0x42c08181ab0dc6) (w 0x160008005003a 0x190a00ec5bf0de5 0x7ac3a2405184fa 0x86c00084bf0a66)) (q (w 0x1a600086f680bf 0x54455082d51251 0x1a4379821b0e16 0x12fc2bf85730d52) (w 0x6543034005800a 0xaec335865a80d3 0x60402f87a30cf2 0x10a039c46f0276))) (q (q (w 0x117404a404380a6 0x163548001000a 0x1aa400280431532 0x86c03486f6800b) (w 0x1600080050d52 0x662021c3a7090d 0x14c083807d078a 0xf42034c10b0002)) (q (w 0x1a1437b874902fe 0xaf4448834906b6 0x1164354800504aa 0x44ec85f70b1a) (w 0xdec1d3872880ef 0x1dcc28881f90636 0x4b432c8a730c4a 0xaf42fb81ab105a)))) (q (q (q (w 0x224413d827910fe 0xc9432389d90b1a 0x1dc00086a90cea 0x29e2db897c812b) (w 0x1f4c1ed83d90af1 0x27dc1808383016b 0x2543608375014e 0x1bcc37b86750c8e)) (q (w 0xd2413c827b0d0a 0x1dc15e83251122 0x144ec858d0bee 0x16ea002c0010d52) (w 0x1aa4002887f03e2 0x3941b48674800b 0x1aa41928647000a 0x19d40968104800b))) (q (q (w 0x2c40f185b50062 0x191c109821904ae 0x181c53b84170ae6 0x1b9434284bf064a) (w 0x298c54887b9057a 0x400286a90dee 0x3142448a98800b 0x3fa03bc10b024a)) (q (w 0x29dc3dc8a990162 0x49406282bd1522 0x1aa403b80ef0216 0x1e72002c0050002) (w 0x239c10c8257007e 0x12fc2b985ff0e16 0xb5c385403f84f2 0x1d0a03bc08d0436))))) (q (q (q (q (w 0x17a046c18f03e6 0x17e04586ab057a 0x1b2204ac0050a2e 0x163416f887d058a) (w 0x29e26f85d113b2 0x1205cc27b1421 0x7d43f340bb953e 0x21f412f8263058a)) (q (w 0x15fc4ec858d05be 0x145c37040bf897e 0x27da062c0050187 0x1b7421085db016a) (w 0x17ac021842f0a22 0xdf431481f90ab6 0x216413c827b01da 0xd2443f88910d12))) (q (q (w 0x116412a86f9057a 0x27642fb858d012a 0x145c06280bb0002 0xba436140b5800a) (w 0x2c401f812d0d8a 0x29dc344864b04b2 0xc944488607146a 0x176c4fb82bd0692)) (q (w 0x3142fb809508b2 0x27642c686f9032a 0x2d405d82550002 0x36414e89f6812b) (w 0x1a243c185ef0dba 0x25415e8349146a 0x14cc4ec85f70b1a 0x2d405d8001097e)))) (q (q (q (w 0x2560028517018a 0x1a43d180ed0395 0x12fc2bf8aa300d3 0x7c28d40b5812a) (w 0x152c53b821911ce 0xaf45488607057e 0x14cc53f865d0cda 0x40205dc195097e)) (q (w 0xb6c37a810b02a2 0x2ec15e83491522 0x17dc04586ab016a 0x25400080ef13b2) (w 0xf7204ac0050a2e 0x144436e8a71019a 0x2d64ec85f7085e 0x18a42f581f90ab5))) (q (q (w 0xdf405a80ed0086 0x1a2442c827904f6 0xaf41a4887f1122 0x1b844ec85f70b1a) (w 0x10e04a86ab00e6 0x1ce1b783270949 0x1b0c2ae804f08a6 0xafc51a803f11ce)) (q (w 0x1a2415e887f1122 0x1aac0ca805f0dda 0x12fc299809508de 0x44ec858d0df2) (w 0x1a201fc6e10086 0x1b8425f803f0afe 0x114c10584468087 0x7cc0fa8a770aba))))))) (q (q (q (q (q (q (w 0xaf415f807711ce 0x19e43448a611522 0x11bc07786ab0dda 0x12fc299808b012a) (w 0x145c021803f0002 0x59c4604001800a 0xfe000869c800b 0x213a021c00111b9)) (q (w 0x640db404f80a6 0x60c50380d68033 0xaf4196405f813a 0x22dc05883710026) (w 0x16343708055013a 0x10c25f853313b2 0x6600080190d56 0x64016803f0a2e))) (q (q (w 0xf601e86748033 0x1a600082170cc1 0xf603480190079 0x1a6448827709b5) (w 0x1f4049884712d5 0x27642c6806880ef 0x1a601e803f0d52 0x1ca203fc7b900fd)) (q (w 0xddc2ff841f03e6 0x10a41a3874f0cb2 0x19cc1eb83e9019a 0x16341b688eb07a6) (w 0x276432380130eba 0x1aa403482f30bf6 0x28411880190d82 0x15dc01e803f0dfa)))) (q (q (q (w 0x1612009c03f007a 0x1d3c0588355066a 0x281c0c18475108e 0x1dc11881490e56) (w 0x1bcc50b89670c4a 0x14542d986c10d52 0x644fb84df0ba2 0xf401f80130aee)) (q (w 0x1944206842a8027 0xf5c06684591046 0x18c43df84ff00ce 0xbfc0508399085a) (w 0x1c3ed8822807f 0x215c03381f10f72 0x1a41cc803f07aa 0x434e803d0142))) (q (q (w 0xfe37e801305fe 0x1d72033c01912f9 0x19c3ac804701ae 0x256000869d007a) (w 0xfc3df845909fd 0x4c05080950732 0x1bf401e80010d3a 0x17fc0408a80807f)) (q (w 0x23ac4b587250b0a 0x211c058874f06da 0x1cac0c18a070c8e 0x1dc35486e50026) (w 0x434e86c10de6 0x189425f8593007a 0xfc4fb806912ce 0x1d3c3b1403f8032))))) (q (q (q (q (w 0x60c50382770162 0x4c1218a63126e 0xf4000869d0d52 0x19c01f86fd00d2) (w 0xf4000869d013a 0xf60298a148027 0x19d401fc10b1039 0x400981b70116)) (q (w 0x19c093862480cf 0x2a6400940678026 0x2a0c146883080d3 0x40db810b007e) (w 0x4e009806700d2 0x21fc44881f30d05 0x19e1ba8680807f 0x10a034c0c30025))) (q (q (w 0x1340558a1502c6 0x25da021c01300d2 0x14c084404d8032 0x13203bc6c500fa) (w 0xdb401f40438086 0x1bb434486c30c96 0x14542e2872b0d56 0x13400c89d90b1a)) (q (w 0x234201fc0690086 0x13c0db40438bf6 0x13608580690002 0x10a027c10b1525) (w 0x40db810b0126 0x42c40e8a828087 0x6dc03480430103 0x194a021c001007e)))) (q (q (q (w 0x145c021408b8ee6 0x17c03440438026 0x2d61dd86c4812b 0x4cc01f804f00d1) (w 0x11c2027c03f00d2 0x72422684cd090a 0x1884277832708c6 0x1a2c0098299097a)) (q (w 0x6430c85710ba6 0x20d409386148033 0x9d4108801901de 0x1c340058147001a) (w 0x10cc46880b10062 0x254541809306fe 0x10c034804f0216 0xfc0268001036e))) (q (q (w 0x6402f8a588033 0xfc0db8069009e 0x600985170002 0x15c11e4013852a) (w 0x6600081a5067a 0xe1c01fc04912f9 0x45200cc0010032 0x127c06781f10802)) (q (w 0x6600081a50032 0x197c0678049070d 0x660008019145a 0x102a021c6710001) (w 0x33c07386f304e6 0x146a026c0010316 0xf941058a3f0166 0x7432c8a731472)))))) (q (q (q (q (q (w 0x17dc2c686850dca 0x1bdc33a804d13b2 0x2026ca990032 0x8a4000404f844a) (w 0x1a6166800080bf 0x2049c1a30001 0x33c0004095834a 0x2ee06880008167)) (q (w 0x2061c2ab0001 0xab400040c58196 0x32e1588000818f 0x2066c2af0001) (w 0x4c0ce40cf8566 0x34e115800081a3 0x206bc19f0001 0x151400040e5854e))) (q (q (w 0x3fe2d8800081db 0x2080c4430001 0x17e400041039262 0x4863068000820f) (w 0x219a092c4a10001 0x12cc00041278026 0x4c61258000825b 0x209dc98b0001)) (q (w 0x1bec000413f8f2a 0x8600980208297 0x20a9c61f0001 0x18ac000416d8c46) (w 0x5ee27d800082e7 0x12e20bfc50d0001 0x4c2a041818026 0x32600980c8830b)))) (q (q (q (w 0x20c6c1d10001 0x14e4000418f849e 0x6564ee80008323 0x20ccc5650001) (w 0x1994000419b8cae 0x67e38d8000833b 0x20d0c4390001 0x8fc00041a38e5a)) (q (w 0x69e3378000834b 0x20d5c5610001 0x99c00041ad8552 0x72e2ec80008393) (w 0x20dfc1bf0001 0x26a400041cd88d6 0x7463f58000839f 0x20eac6770001))) (q (q (w 0x192400041c18382 0x7ae136800083af 0x20f6c3330001 0xbac000402f805e) (w 0x16e02d800083f3 0x2011c0230001 0x914000410f821e 0x84e34a8000841b)) (q (w 0x210bc7f90001 0x194000421989ae 0x86e374800080cb 0x2110c3b90001) (w 0xb3c00042258f26 0x17602e8000844f 0x2114c7270001 0x4c3d3422b870e))))) (q (q (q (q (w 0x8c600984ba845b 0x211bc3610001 0x4c08d4001801e 0x46e0098234801f) (w 0x3e211ac0130a49 0x4c05f40f98026 0x2fe00c86f68027 0xfac10e81850149)) (q (w 0x15541fb80db0166 0x296252832f097e 0x23941bc827b03f9 0x1964539826b0fd2) (w 0x7420d84b7014a 0x1a1437286c10de6 0x27642fb858d0d3a 0x62c00c80bf0cea))) (q (q (w 0x51a026ca99009a 0x1a6426e40a5882a 0x1b6044806d00de 0x1be10681310149) (w 0x1a1437283e50cb1 0x10c05880b3014b 0xbe2026ca99009a 0xf1c1b7833712be)) (q (w 0x51c02b83f90406 0x6422c8519020e 0x1a9205fc0d7009a 0x1902098c2fd0186) (w 0x80e4be81fd8406 0xd041c08a170e6d 0x1554047858b0162 0x27dc34e8675097e)))) (q (q (q (w 0x6405f84590262 0x15c0374019809a 0x2fe01881e680df 0x19d2026c04d0001) (w 0x2fc13241e78b16 0x15fc2aa808f1092 0x8fe15a84c8817f 0x8fc33a80bf0d39)) (q (w 0x2fe06580cf0422 0x19ec34b83e50c9d 0x2c405981e70197 0x27642c689f7017e) (w 0x6402684bf0aaa 0x39c01140199532 0x660d28018809b 0xfe201fc03f03dd))) (q (q (w 0x1c3c37a40bf840a 0x15c1b783270df2 0x1b0a0f3c0950316 0x1a7c33c86f50f16) (w 0x564283423f93ee 0x3340348147040a 0x1acc21a42438426 0x1b0c134841b06f2)) (q (w 0x1bb433c86f50df2 0x62c0a38233022a 0xb4a122c095056a 0x24ac12182450282) (w 0xd041c084df0bd2 0x6410980cd03ce 0x19b41f241e7812a 0x162c08a82438cba))))))))) (q (q (q (q (q (q (q (q (w 0x39c4fb869f048b 0x3ea125c4bf0aaa 0xde0558679006e 0xf5c38c817107a5) (w 0x90a0b8c4f90ee6 0x4540b889f70b16 0x155400c80cb006e 0x2c4059824b097e)) (q (w 0x17cc17c417183ce 0x8fa0f3c057116a 0xe5c0f3823f8e8e 0x5c417e84450702) (w 0x1a620b8c09508b2 0x134c05686790e9a 0x7c417d80070586 0x62c28184cd06e2))) (q (q (w 0x1e244fb8057012a 0x50424a82470242 0x39445a84c3064e 0xdbc19b8095045e) (w 0x84c0b880c300ae 0x236437a40078032 0x17a4056c4dd00af 0x1c1a0838109be)) (q (w 0x5c40618211012a 0x4c41c0823e800f 0x1c0c880bf0682 0x11640b880c301ca) (w 0xda003c019012a 0x127c12585150a62 0x6402180b10166 0x186c0d64037800e)))) (q (q (q (w 0x2fe06380cf056a 0x2fc02f863d093d 0x1e00c8007006e 0xde32f804909e9) (w 0x37205fc019012a 0x16b451d83410602 0x29fc0598601011e 0x6dc05f8a2d0cbe)) (q (w 0x1e00c80070d16 0x1e00385170031 0x12fc2aa82450195 0x58c0ac8a14817f) (w 0x1bbc06640c78a2e 0x7c410082050296 0x6428b8aa3018e 0x13e413a40c7800e))) (q (q (w 0x31c24f80c302c6 0x2ac4bb40c7800e 0x6428b804d018e 0x2a143604007800e) (w 0x6637b86f30db2 0x2ae39b83890db1 0x2124018837105f6 0x1a7425f8555011e)) (q (w 0x1c33a80e713ee 0x290c1938760818f 0x3ec0188789047a 0x12fc2c385b90aaa) (w 0x2c433a809509c6 0x1be003809500de 0xd1c09a86e50fd9 0xbec1a1822d0e6e))))) (q (q (q (q (w 0x2124018837106de 0x30425f8555011e 0x1fcc1ed869d0b16 0x27dc25f85550db2) (w 0x31c037867501ce 0x3c37b406f800e 0x2f4060801d0d82 0x177c22d81ed01e6)) (q (w 0xd94022400f8ae2 0x212405e80c1076e 0x3c4fb849b0712 0x104c4b38019026e) (w 0x15542de85df0db2 0x12fc28a85710d3a 0x3e22d867503da 0x66003806f0002))) (q (q (w 0x1164fb8493046d 0x1aea00cc69d0032 0x1fb42ba40bd862e 0x1b0437b83750826) (w 0xf6c05e86850dca 0x23c42481b5003e 0x155400089f70b16 0x19d400c869d097e)) (q (w 0x3e003806f001e 0x3e00781190721 0x49200cc0950085 0x2c4079406f88b6) (w 0x1a7c02286dd021e 0x3c28b80070cf2 0xde0078095006e 0x15c37c818b00e5)))) (q (q (q (w 0x11601b81590d0e 0x14ac3f283a10ad1 0x9041b784b7064e 0x23941bd81fb0636) (w 0x17bc31486f90fe6 0x1bb434481590dba 0x12fc4ec85930bee 0x1c01b800f0b5a)) (q (w 0x3c28b869f008a 0x11600785ad0cbe 0xe841bb853d0a51 0x1e5c1ba89410aea) (w 0x17bc36186f90fe6 0x155436e86ed0d12 0x19e428a85bd097e 0x145c01b8045000e))) (q (q (w 0x11242cc400f801e 0x197c51d86010602 0x3c34581b714fe 0xde026800f808a) (w 0x116003845b024a 0x1140cd805d01a9 0x1160078007012a 0x2a140c5816303dd)) (q (w 0x1bd436e86c30df2 0x1c2b885df02b2 0xde01b8045001e 0xdc06984cf00b5) (w 0x3c003804508b2 0x145c0d2800e800f 0x2ec00c4007800e 0x2ec11c84d0801f)))))) (q (q (q (q (q (w 0x2ec1ce8019800e 0x3e0038219001e 0xde02c81d708f1 0x219436e404580de) (w 0x31405889f712f2 0x3c23c801109a2 0x1be2026c0070432 0x1b0c36e83890222)) (q (w 0x13410c804513ee 0x8aa007c007001e 0x16541dd404580a6 0x27dc03b80bb0432) (w 0x13600380bb0432 0x2ec026810b0959 0xdc003404d800e 0x174c23a86f480b3))) (q (q (w 0x1fcc08f8571077e 0x4b40a489790dba 0x164092844d00a6 0x27dc02280b1018a) (w 0x16602680070432 0x134422c80c30be9 0x147423c82190022 0x1c007804d00b2)) (q (w 0x8441e580cc801f 0x16540848a2914ae 0x10a202cc00700a6 0x25dc4bc872b0776) (w 0x13446e8059018a 0x1bac0038219001e 0x7e4003400f800e 0x2ec022400f801e)))) (q (q (q (w 0x9242534045800e 0x1f44fb87370d8a 0x16541a082290702 0x86400c804500a6) (w 0x1b6200cc0070176 0x145c022c8470fe6 0x1c10c800f0b2a 0x9cc1d1404d8032)) (q (w 0x27dc43286d50dae 0x17d428e818b0432 0x116428e80c312f2 0x2c400c8219006e) (w 0xde003804d018a 0x10a44be872b108d 0x864007851712f2 0x1c02680c50032))) (q (q (w 0x1e00386eb006e 0x51a007c0b31459 0x1cda00cc0d703fa 0x1b7434f8389011e) (w 0x1a01bc75113ee 0x59c0f4404d8c4e 0x1c2b3839c80b3 0x1cda02dc09508ba)) (q (w 0x1b0c04783fb06ce 0x2dc1f2405d8cf2 0x1be37686890dba 0x6f2039c2e50d21) (w 0x25400386fd08ba 0x10fa05bc04300ef 0x1a7a05ec15b001a 0x1a941c089f700ba))))) (q (q (q (q (w 0x2dc04a804d0682 0x30605e814680bb 0x1be33c806f0229 0x17403780690181) (w 0x35c37e8007019a 0x39405e819080bb 0x1a400c406f800e 0x33402e8a2d0cbe)) (q (w 0x17637e80b700de 0x174106863d00b1 0x5202cc0070dfa 0x14c403e80fb0062) (w 0x61c33a85150b0e 0x2c40b3859b062a 0x19d200ac00700b2 0x544fb869d09c2))) (q (q (w 0x27da00ac0590162 0x564080405d817e 0x540de859b0996 0x20dc263406f800e) (w 0x16405881670622 0x27dc0038015009a 0x19144cc406f80de 0xac0778a9b1476)) (q (w 0x62c02685710bbe 0x1bc02c800f0186 0x1022007c09500ee 0x7bc006804d8996) (w 0x2ba02cc49f02ce 0x5e424082930832 0x3400181170286 0x59c0f780490012)))) (q (q (q (w 0x1c00a810b093e 0x1640034003801e 0x694001c00f0006 0x15b400881ea8013) (w 0x25406b845d08fe 0x3e003800302ca 0x8042e5817f02b9 0x59400781e90396)) (q (w 0x3e00380030012 0x3b40ea804d09f1 0xc0b28009001e 0x9ec1304003800e) (w 0x15d426a813d01ee 0x178c01984130b3e 0xcac252859d096e 0x1b9437b86c10db2))) (q (q (w 0x16a42bf869d0d0a 0x62c28a84bf0cea 0x23c0554009812a 0x27dc17d867500e6) (w 0x1a4c2b3848300b6 0x25422e800702ce 0x2cc2b3805c801f 0x3c058809508ba)) (q (w 0xbec004400f800e 0x8cc0b386930906 0x25422e8551028e 0xc003800f01ae) (w 0x1d410f80a88013 0x29a432f81e5002e 0x51c004810b145a 0x25406b845d0aa2))))))) (q (q (q (q (q (q (w 0x672004c003000e 0xc2c1078143038a 0x7bc0f48049001a 0x1c001800902ce) (w 0xc2c18982028013 0x1c00180d7028e 0xfa008c687001f 0x1c007801102ce)) (q (w 0x463778190801f 0x440f883b50d59 0x3c00381410c4e 0x15ba008c0090006) (w 0x166c1ca8063091e 0x5600383450006 0x12fc34e827705a1 0x27dc1cd83af0cea))) (q (q (w 0x14040a185828067 0x2cc019859b002a 0x514260805f00d2 0x5b411080110c4e) (w 0x240038003001e 0x3541cc805c802b 0x5b400880b1002a 0x460048003001e)) (q (w 0x28b4534806904a5 0x3c02f84e70022 0xc28b80030012 0x34017854e8013) (w 0xc0e482870096 0xe003800902ca 0xc00380d70d35 0xc10c80650013)))) (q (q (q (w 0x14c40b400d800e 0x1c37e81470616 0xf2007c0d70006 0xc00381f102ce) (w 0x42c2d18a588023 0x89c15a80110bfe 0x3c0a081070322 0x1a6c001800d0dfa)) (q (w 0x25f2007c003000e 0x2400c8425000a 0x160018053000e 0x5b41c0811f0db1) (w 0x2ec4bc80b1000a 0xc00780c5001a 0xc003869b0dfa 0x189c18889768007))) (q (q (w 0x1c001851702ce 0x97c1ae844a8007 0x3ea002c4df0a5a 0x82003c3fb0236) (w 0x9e412f40098ac6 0xb24010400d842a 0x1f2c2b588ed0bfe 0x212c193838f0822)) (q (w 0xec419873d0db2 0x1264003803113d2 0x14bc37286750d0a 0x2e4053400f8ae2) (w 0x3c00e86f7011a 0x14bc2e9852d001a 0x14542b884df0a62 0x1b9434e86f307fa))))) (q (q (q (q (w 0x3e001845b0d0a 0x11a400340119532 0x15c429785150a62 0x226c47682c0800f) (w 0xbec1c784750f96 0x1b741b78371064e 0x1b0c006816b0f5a 0xec3768689132e)) (q (w 0x54400380310082 0x116c0e684990006 0x14b42b885d30022 0x1a7c33c86f509be) (w 0x65c2938a0e801b 0x1c842a5806d02ea 0x11cc26f85e907f6 0x562b885d302a2))) (q (q (w 0xbec01880410371 0x15c37c8589002a 0x1bd42b885d30d12 0x1a7c00ac6790006) (w 0x149c230400d801a 0x6cc0f0831902ea 0x145c006401986b2 0xb6c390400d8022)) (q (w 0x183c3d680368043 0xac01080310082 0x23c26f852d04c6 0x6dc00181510d16) (w 0x29fc008800d0a2e 0x5dc500402f801a 0x175c28b86f9089e 0x4e410e80210f96)))) (q (q (q (w 0x23c0a8826304ca 0x15c42e9868b036e 0x29fc00184df0a5a 0x241c0068011005e) (w 0x54438f400d8022 0x15c429781de8023 0xbe28b800e8043 0x96012827f01a1)) (q (w 0x22019c02f0de9 0x17fc13d82c90dda 0x544008813710fa 0xc24c85710a5e) (w 0xde04480e88013 0x11d417d88b90d85 0x7d40f980371136 0x10401d802f0012))) (q (q (w 0x12640068233000e 0x14b42b885d302a2 0x1e001803309be 0x1e003802f0cf1) (w 0x1e003802f0d3d 0x1c00785170029 0xbda003c00f11b6 0x2625f85550b16)) (q (w 0x98a006c0410d85 0x1bfc0f0400f83b2 0xbe04783fa802b 0x15fc007403393ee) (w 0x191c1f68702801f 0x22ba01bc3fb0106 0x167c2e688ed08a2 0xbc01b89f6807b)))))) (q (q (q (q (q (w 0xbe33a80070dfa 0x7840f181af0049 0x78c12e84dc804b 0x1f74226818b0702) (w 0x12fc2b988690ab2 0x192a01bc4df0bd2 0x1f4001803702de 0x1bb401e86dc806f)) (q (w 0x5423480b1006e 0x14c42b985e901f6 0x145425f84df0106 0x1264237800307f6) (w 0xbc00385170066 0x19e428b802e806f 0x145c4f4402f806e 0x3401ec02f0006))) (q (q (w 0x19e2017c02f0006 0x1fa2017c02f007a 0x61401ec8e704f2 0x2674197832b0f9a) (w 0x191c1f683d305f6 0x11a400a86e50dee 0x16a4041808900fa 0x21244fb80fb0b26)) (q (w 0x15cc1fd85150a62 0x1b04001802f097e 0xfe37e800313d2 0x196c097868d13f1) (w 0x164c20b87e9056a 0x103c0f14049897e 0x5ba025c27904b6 0x23b42cf86dd0092)))) (q (q (q (w 0x18a40258417058a 0x11a437c86ed0c96 0x2c4041808900fa 0x7dc28a853101f6) (w 0x15cc1fd801503ea 0x10a200ac003097e 0x1b742f7832b0b4e 0x11f428b80148093)) (q (w 0x1454298884913ee 0xfc28b800d08ba 0x360178003000e 0x3600689070cea) (w 0xe0426e825d0049 0x27dc39787f1089a 0x22404780fb0d0a 0x14c42b985e900fa))) (q (q (w 0x145425f84df07f6 0xca00ac4990006 0x5600a845d0e5e 0xc4003877b0019) (w 0x5445d81ba804b 0x56003800d0006 0x60428d803d0801 0x21141e483890cfe)) (q (w 0x9417d806113ee 0x17a407b88b90f5a 0x137c00485b30b26 0x1c0068515097e) (w 0xc01b803b0062 0x9645d86288013 0x27dc04783fb006a 0x145c001845d0e5e))))) (q (q (q (q (w 0x1c0068009002a 0x1c4838675000f 0x5a40e4400791ba 0x2794282400984ee) (w 0x3600385190662 0x56145815f0391 0x10425f87170881 0x57c0498146805f)) (q (w 0x9c413a80cf027e 0xcfc20188108067 0x24c081835707d2 0x6ac10d82250386) (w 0xee3058680806f 0x1c006845b006d 0x21dc17c40378dfa 0x3ec01381fe807b))) (q (q (w 0x1b34379860506ea 0x1a1437289e90d82 0xc28a85310b52 0x3633a8037001a) (w 0xf7c1eb807b0c8d 0x1e2013c6e50faa 0xa41c980f113ca 0x1034539813b0346)) (q (w 0x8cc2768a6b0a22 0x1f405880270a56 0x163438280fd01f6 0x5434286e505be) (w 0xc0fa81f30f72 0xa62e483750bfa 0xf7c013809b0c8d 0x9e1ba86e50faa)))) (q (q (q (w 0xa42768a1b0db1 0x17f4013860b0a56 0x7cc34286e50b92 0x78a014c00303ea) (w 0x9540cf818b02aa 0xdc2cf86d8806f 0xb1447688e70abe 0x155416f8a4b01f6)) (q (w 0x1b9401485930ae6 0x5423786c10d0a 0xf4a00ac00303ea 0xfb4285809b08f6) (w 0x2600480148053 0xa040e480290c8d 0xb84171860b04ee 0x172401385970b1a))) (q (q (w 0x1b9400180090246 0xe72004c6c10d0a 0x1b34251849d0162 0x13dc34040158d82) (w 0x127432385c50416 0xbcc28a837507f6 0x1b940018009003a 0x1bf437b86c10d0a)) (q (w 0xc00389e9002a 0x105a004c675001a 0x17141ba86830076 0x182c16f400d8a2a) (w 0x19c0f981f50d06 0x762c685c1002b 0xbb2013c5170011 0x136421484eb06ee)))))))) (q (q (q (q (q (q (w 0x7340c6844d14e2 0x743258189132e 0x7dc4ec862906ea 0x11a426f85e90326) (w 0x84402784bf0ae6 0xbc03e80b10066 0x1041de8441093a 0x10a41e1899c8053)) (q (w 0x6340ab8a71064e 0x6240e789970126 0x14542d486290c96 0x27dc220808500fa) (w 0xc01781f70052 0xe7a017c0e10053 0xbc05886cf073a 0x240138029093a))) (q (q (w 0x1b0a014c003000e 0xf2014c029004e 0x44a017c0e30d62 0x192a019c06b0602) (w 0xcc367802f003a 0x10424c83f710d2 0xbe37680b10006 0x1bb42f788e5086d)) (q (w 0x6c401786dd0f2e 0x14542d485310dda 0x11a44ec85f70b26 0x127437a806b0ae6) (w 0xc25f80410882 0x105a017c6c308b6 0xb142bd84d9024e 0x640a6852109da)))) (q (q (q (w 0x15c0d8820b03e6 0x17a437686f90dea 0x15cc020846909be 0x110424e806b097e) (w 0x9c014802f0d86 0x2600480070006 0x2600480270cf1 0x1bf400cc007005a)) (q (w 0xa63b386dc804f 0xc4c01187d90755 0xb600480070a76 0x8c1f0831d0755) (w 0x24016845b1116 0x2b2013c027000e 0x1e241c085c70422 0x137c2f4801b0146))) (q (q (w 0x1c0048019005a 0x240038023004e 0x1a004ca99000f 0x1e00489070232) (w 0xeca004c9f7075a 0x4ac10f84a90816 0x170c0c1872b0086 0x2600483bd000e)) (q (w 0x10c11781450351 0x87c0c140198332 0x25f4003800908ba 0x171453985348013) (w 0xeb4082812b0a2a 0x6e00380470e56 0x1ee4021818b0071 0x2600180090036))))) (q (q (q (q (w 0x6e05880c50149 0x1fa004c0070012 0x27408481830062 0x240038003097e) (w 0x9e0c1897c8013 0x26003801b0011 0x120c22e84a90085 0xc4c3de805506e6)) (q (w 0x292a016c009000e 0x44028402f829e 0xbc09587b903a6 0x164c021818b11ba) (w 0x1540488105097e 0x1c001802d116e 0x46003801b0012 0x4ca00dc3e3000d))) (q (q (w 0x22dc013402d818a 0x9e0088007013a 0x2ec00483ab0045 0x260038011004e) (w 0x24008c02d0035 0x6e28b8009800e 0x196a011c2cb1161 0x28a44bb80d90fd2)) (q (w 0x2452013c4bf0b26 0x24d41eb84a903b6 0x2c04f88850f86 0x2c0fb89ba8017) (w 0x12fc010857303c6 0x27c1d681090062 0x1c021818b0006 0x1cac03e80b48017)))) (q (q (q (w 0x864bb89f70306 0x82016c72b12ed 0x2e00d80070016 0x8604f89730ce5) (w 0xb44fb83bb084d 0x1c00d800b0042 0x25da005c0030032 0x1c28b809d0306)) (q (w 0x17fa005c00b0012 0x1e8400340199466 0x8c00c400b8016 0xc28b80270e56) (w 0x1c004800b018a 0x19fc1f286548033 0x17a4030897910ca 0x6400dc9f709be))) (q (q (w 0x2c05d80c50162 0x1fa408a4019800e 0x164c06281a104ee 0xb41dd4021897e) (w 0x145c4bc84290042 0x2c05d80c50012 0x1a004c019000e 0x6a004c0090be2)) (q (w 0x2c05d80c50162 0x1a004c009000e 0x105a003c0090022 0x6fa004c7850afa) (w 0x1e3c07d807d0162 0x10400381a70006 0x2e00381a70006 0x4631c827d0d21)))))) (q (q (q (q (w 0xce40a3848d0c21 0x200cc457039a 0x54319401b800e 0x3e425f40158d2e) (w 0x21f40f980128043 0x115c0bd80fe8047 0x1c07f4027800e 0xc61908002805b)) (q (w 0xc431c82510d21 0x54041864a8063 0x17142c9857308d2 0x10428a84bf0882) (w 0x1c00180010a2e 0x4c0ec83fa802b 0x19f431c86910106 0x145c51480150d7a))) (q (q (w 0x1c01881f30002 0x8c2000ca690006 0x1c22086910022 0x44fb86690006) (w 0x74128400194d2 0x19b432e801193b2 0x431686670cc2 0x32000c00314d2)) (q (w 0x18b41b6801d0582 0x14c4005865d0cda 0x69c001851513b2 0x65348001000e) (w 0x1f1a006c4930015 0x2740df4013800e 0x51a00ac0070176 0xcec04982f902c2)))) (w 0x24bc081810709e6 0xec00708ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13825720472),(1,46),(2,69519064483546403141206063),(3,115),(4,702640710465478688),(5,157242443956255),(6,12281184287),(7,130868286256344784326279183),(8,30226060323653195787403289),(9,15772475607),(10,14698340511),(12,9150670557278254022770),(13,1966295),(14,9187559541826045829274),(16,34458186136019935823126550),(17,282280554168840128482416803872),(18,136354945687568),(19,15772475575),(20,1585403422906712096),(21,1761313),(22,1507511),(23,11806997156856789917728),(34,1080983771698888736),(36,614084153875493164108373819406),(47,12148170866),(56,96722773211589328304013344),(64,100615985496097),(69,927827291051507744),(70,11142315362309238022189),(73,15772000427),(89,14698127515),(93,14698143899),(97,12013887643),(98,10671595675),(100,34457706651298199509360650),(102,12617924762),(105,12282388594),(108,118208171581585),(111,386577386038335460941741772061737450971162),(117,69823103431138356519755798),(118,100616455241842),(121,968323949811458074),(124,1072090532207275337998464704534),(127,12349530226),(131,136904365744242),(134,990912328974418034),(138,1277980),(141,262474420197709230964178378775),(142,12987588811663223259288),(158,14905419600110310195234),(163,12081004712),(167,131951596347447),(169,134154512949362),(185,1058449278807416946),(189,124257230577778),(199,136354609946738),(202,10738720925),(211,12281856078),(223,100615649935474),(224,100616924930162),(227,75264155662188648540119154),(230,132506923581613),(232,120409141166239),(233,1080943079164600352),(234,13356163186),(238,1117016967100424306),(259,9150643533480527052914),(260,409845160357314579),(267,113810125070481),(273,596758131408097923638817374322),(278,1072090531616979522691956727830),(280,34457595844717575797997599),(282,282280554353289553171869614098),(285,5906038813),(309,1441283832623267872),(321,8080367521303252688919),(327,1121496924475826326),(332,1058472919313989746),(337,247615512838131851835461591067),(347,560801957901843578461484892612726463152160),(375,14430052505),(385,1468229558850879559),(386,1053962174002225353),(390,8892371093803411013768),(399,1121516718168154226),(424,5905973277),(458,118211795902578),(459,120410819158130),(460,120410953375858),(468,16711598134),(477,136353804386393),(499,968391028141899890),(509,17594266599438),(523,4026990624),(534,986407080079573106),(542,16711401502),(544,355810211233259542),(549,30790016974870),(555,129208120270962),(556,15705358563),(563,124806650757288),(566,136355885252788),(586,1117020816129196200),(590,355810211233259546),(607,432),(625,416),(626,134154512908402),(638,1058472916629209118),(650,428),(663,3481903),(664,3514655),(675,3416349),(676,1058473471284658290),(681,122414291183437625738649622),(696,424),(707,17594266632214),(709,10551929453568162258970),(727,391843957598060575),(738,3514721),(752,14905419605058649391138),(754,8523382169683648700569),(759,16644784221),(762,1017933376915914866),(767,4026925088),(773,1842027227269890082),(776,129208187412594),(792,986406526230118514),(797,71032915316054894205812850),(866,8080367507011749019670),(873,1245217),(879,87421644644385),(888,8744743097464490475634),(898,3383583),(902,12282306713),(906,14497276111),(917,10671562897),(919,127008761372879),(923,47834259308566),(933,1040451924875927666),(939,1058472920455176306),(948,193519952330781),(955,3416445),(962,30789479956497),(988,131951059410991),(997,14942074387581001416719),(1016,1040449725517127830),(1026,127008023109791),(1032,14497276114),(1049,15772377295),(1059,131955757875289),(1076,1085496717980950733),(1082,136355885252797),(1086,3758489632),(1106,932332544577454225),(1116,13893156879),(1117,15503843473),(1134,1490998),(1138,1711543786435682336),(1158,118761685827751),(1167,13892845727),(1168,1116992773347270679),(1211,16644685968),(1251,1117019163639275559),(1260,413),(1275,1753174),(1300,136351656902713),(1306,11807033179050565034016),(1308,16107405373),(1314,9150553435097082044446),(1317,1441283832623333408),(1332,10604445729),(1337,16107405405),(1348,74962293209726506155507880),(1356,16107421729),(1361,16644292641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564823 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x24c0a384910c21 0x115c31d8457020e 0x1b9434280108063 0x1b4c360869d0c8e) (w 0x2ec36240118006 0x4628b80108067 0x36401bc2cb0229 0x28a4015841712ee)) (q (w 0xa2015c0010022 0x112a014c9d90b82 0x74401cc2111242 0x28a44fb8417056a) (w 0x401586d30022 0xeec369802911ba 0x2008c0110056 0x47200ac011002a))) (q (q (w 0x9dc52585910b8a 0x34c0df8271018a 0x4400a801b000e 0x44000809d0002) (w 0x5600880010102 0x45448683d70475 0x3b40df80c503aa 0x34c07a80a1148a)) (q (w 0x8ec08a402b800e 0x6fc13880c504ee 0x145c01583bb013a 0x54000800701a6) (w 0x1c3a540018022 0x1c13e82308023 0x19d434e86470006 0xd8c0d3801b13ee)))) (q (q (q (w 0x5628b80070002 0x2015c11b01e5 0x16bc34f40118022 0x54514801113ee) (w 0x1c0008363034e 0xc141ca83f48023 0x22e41fd807d0fe2 0x1c3ab8715061e)) (q (w 0x17c0be81468077 0xc4c2fa85490532 0x27dc118869e807b 0x28a400180110076) (w 0x41b181a7002a 0x4600a8679000e 0x12fc43e800f07f5 0xd8c0d3869f0006))) (q (q (w 0x18bc11a400f800e 0x20c04480050c7e 0x3c34f80070006 0x21f420b81f303ea) (w 0x540088a290006 0x1c0008363034e 0x1653480150cf2 0x191c04380330089)) (q (w 0x20144fb8517108e 0xd8c0d3800511ba 0x22007c0070002 0xc06680c51176) (w 0x27dc01c8417056a 0x69c46e8a29100a 0x14007800706c6 0x53c0e940098002))))) (q (q (q (q (w 0x163401780c5114a 0xd8c0d388dd13b2 0x40028003000e 0x271c011400f8a2e) (w 0x1c00186ed0d12 0x69c0078a290023 0x24003800106c6 0xb2c10b864e8013)) (q (w 0x243c284170c26 0x69c001800f1452 0x14003800106c6 0x3e435f40018da6) (w 0xc00384bf0882 0x1c0108002800b 0x1c18f80008013 0x28e406f8768801f))) (q (q (w 0x292c372826b14e6 0x151c2c685c10d0a 0x4542c5854d0e0a 0x7405880b30d3a) (w 0x3c4fb800709fa 0x27dc0478004802b 0x54007869d000b 0x5641985190cea)) (q (w 0x23c00ec4410d85 0x13f428b80030043 0x5400989f7000e 0x5c1cb830c8047) (w 0x1a441bc86130032 0x4c10388690046 0x145c000800708ae 0x7c41a84017802a)))) (q (q (q (w 0x11b40a08495099a 0x2cc061811509ca 0xf9c378822307ae 0x26440882ef0c62) (w 0x145c00080070732 0x64002869e8033 0x19e400a8517002e 0x1641980150a2e)) (q (w 0x34c0008097051d 0x5e28c8015800e 0x54c43a82f11511 0x5cc25781c50806) (w 0x6fc2338093097a 0x25c386818f050a 0x5c28b802701fe 0x160008007000a))) (q (q (w 0xf643e585e1056d 0x82413d827907b6 0x276411880eb07f6 0x104c04780070006) (w 0x1b6434286e50033 0x4c01889f709fa 0x8e002869d000e 0x9e04780090de5)) (q (w 0x8c00d89f70d3a 0xac00440238cea 0xc37a86890dba 0x5c01186fc8057) (w 0x27da011c517002f 0x8c00180130042 0xf2009c0230d3e 0x115c0e680130e5e)))))) (q (q (q (q (q (w 0x4e00b8005000e 0x1434f84990055 0x1bd2002c0230026 0x1a7c004c08f0012) (w 0x4c002802193ee 0x1601186790046 0x70404984bd00e1 0xa24142817b08ce)) (q (w 0x1c142c6802d04ee 0x5c00380010016 0x5c28b8679000a 0x2e28b8a98800b) (w 0x2a8c21e81190009 0x71c0864005800a 0x9aa009c0b3000e 0xfec2c6822d03b2))) (q (q (w 0x27dc04789d9097e 0x145c00180070036 0x168430585fe802f 0x1a14116830303b2) (w 0x7c06487370dca 0xfec1ed83d904f6 0x1b141188587097e 0x11bc1fb80070882)) (q (w 0xa0c00180b301b6 0x4c4fb80070166 0x27da009c517002e 0x145c009800f004e) (w 0x154c36c400f8752 0x7642ff82c9027a 0x14c43728685045a 0x12fc1fd827b04f2)))) (q (q (q (w 0x27dc04782310a2a 0x3c00180070036 0x145c33a83a90a2e 0xf5c24e808a801f) (w 0xa0c21680b10166 0x3c003801d00fa 0x179438a40138006 0xa009c0010026)) (q (w 0xfec01a8025003a 0xc00989f7011e 0x4e007869f001e 0x1be436180410091) (w 0x3c001801d00fa 0xa200bc0050026 0x3c00b871507ae 0x1bb400c40178026))) (q (q (w 0x12fc11686dd026a 0x23c00e808f000e 0x3c001801713ee 0x4e007869f0026) (w 0x116400381dd0041 0x1e0078013000a 0x3cc472827b0545 0x1b742f78011011a)) (q (w 0x1bb437a86890df2 0x15c429789d90b1a 0x1ddc00489f70006 0x4c002800709c6) (w 0x19e4007869f001e 0x1e0068005801e 0x1400380150cf1 0x14551800b000b))))) (q (q (w 0x1e3958000800b 0x1ee413581290329 0xc4ec858d0e56 0x25da004c0050002) (w 0x4a401b400b800e 0x27642c68a35123e 0x2c00380010006 0xe00280090a2e)) (w 0xc08581950dbd 0x50002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h40 h48 h55 h56 h59 h60 h61 h62 h67 h95 h96 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564823 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1212,(R Z2302 u61 61),Z3881⟩,⟨Z516,(R u32 Z1411 32),(R (R Z2645 u119 119) u123 123),Z4005⟩,⟨(R Z772 u111 111),Z1763,(R u128 Z3114 128),(R Z772 u111 111)⟩,⟨(R u82 Z1009 82),Z2064,Z3582,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1259,(R u62 (R u48 Z2343 48) 62),Z3912⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4053⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1839 98),Z3321,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1053,(R u34 Z2119 34),Z3651,Z1053⟩⟩,⟨⟨Z320,(R u18 Z1306 18),(R u63 Z2402 63),Z3933⟩,⟨Z633,(R u62 Z1509 62),(R Z2801 u126 126),(R Z4110 u56 56)⟩,⟨(R u82 Z907 82),(R (R Z1901 u69 69) u97 97),Z3445,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),Z2174,Z3758,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨Z695,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),Z4143⟩,⟨(R u67 Z953 67),(R Z1955 u104 104),Z3496,(R u67 Z953 67)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2241 48),Z3813,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1224,(R (R Z2326 u111 111) u125 125),Z3885⟩,⟨Z524,Z1428,Z2678,(R Z4013 u60 60)⟩,⟨(R (R Z776 u95 95) u111 111),Z1780,(R Z3121 u123 123),(R (R Z776 u95 95) u111 111)⟩,⟨Z1021,Z2076,Z3596,Z1021⟩⟩,⟨⟨Z287,Z1268,(R (R Z2376 u112 112) u126 126),(R Z3916 u60 60)⟩,⟨Z612,Z1481,Z2745,(R Z4061 u56 56)⟩,⟨Z804,Z1854,Z3327,Z804⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2132 34),Z3686,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1323 82),(R u48 (R u40 Z2453 40) 48),Z3937⟩,⟨Z643,(R u62 (R u32 Z1515 32) 62),Z2898,Z4117⟩,⟨Z917,(R u40 (R u34 Z1906 34) 40),Z3456,Z917⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3764,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1375,(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),Z2965,Z4147⟩,⟨(R u67 Z963 67),(R Z1984 u55 55),Z3517,(R u67 Z963 67)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2257,Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1235,(R u48 Z2331 48),Z3897⟩,⟨(R u67 Z543 67),Z1440,Z2682,Z4038⟩,⟨Z782,(R u67 Z1790 67),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z782⟩,⟨Z1032,Z2089,Z3618,Z1032⟩⟩,⟨⟨Z300,(R (R Z1286 u73 73) u81 81),(R u63 (R u48 Z2388 48) 63),Z3922⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R Z2751 u125 125),Z4093⟩,⟨(R (R Z826 u96 96) u112 112),Z1872,Z3337,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3719,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,(R u82 Z1332 82),Z2511,Z3945⟩,⟨Z660,(R (R Z1548 u96 96) u126 126),Z2921,Z4125⟩,⟨Z935,(R u40 (R u34 Z1918 34) 40),Z3464,Z935⟩,⟨Z1126,(R (R Z2219 u111 111) u123 123),Z3787,Z1126⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3975⟩,⟨Z722,(R u98 Z1736 98),Z2994,Z4153⟩,⟨(R u18 Z981 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3540,(R u18 Z981 18)⟩,⟨Z1182,Z2269,Z3861,Z1182⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1247,(R u62 Z2337 62),Z3906⟩,⟨(R u67 Z547 67),Z1453,Z2700,Z4044⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1802 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1044,Z2102,Z3633,Z1044⟩⟩,⟨⟨Z310,(R u18 Z1299 18),(R u63 Z2396 63),Z3928⟩,⟨Z628,(R u32 Z1502 32),(R Z2776 u56 56),Z4103⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,Z3385,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3735,(R u18 Z1089 18)⟩⟩,⟨⟨Z346,Z1344,(R (R Z2537 u81 81) u97 97),(R Z3957 u56 56)⟩,⟨(R (R Z670 u69 69) u73 73),(R u32 Z1620 32),(R (R Z2934 u59 59) u61 61),(R Z4129 u56 56)⟩,⟨(R u67 Z949 67),(R u98 Z1938 98),Z3489,(R u67 Z949 67)⟩,⟨Z1135,(R u48 Z2224 48),Z3800,Z1135⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1395 32),Z2624,(R Z3979 u60 60)⟩,⟨(R Z747 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3017 u126 126),(R Z4160 u60 60)⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2020 40) 48),Z3559,(R u82 Z997 82)⟩,⟨(R u32 Z1196 32),Z2283,Z3874,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1214,Z2320,Z3882⟩,⟨Z518,(R Z1418 u60 60),(R (R Z2646 u119 119) u123 123),Z4007⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1769 u3 3),(R u128 Z3115 128),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),Z2065,Z3589,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1260,(R u62 (R u48 Z2345 48) 62),Z3913⟩,⟨(R u67 Z558 67),(R (R Z1471 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z4055⟩,⟨(R u32 Z794 32),(R u98 Z1841 98),Z3323,(R u32 Z794 32)⟩,⟨Z1058,(R u34 Z2122 34),Z3665,Z1058⟩⟩,⟨⟨(R Z322 u3 3),(R u82 Z1316 82),(R u48 (R u40 Z2446 40) 48),Z3934⟩,⟨Z634,(R u62 Z1510 62),(R Z2804 u126 126),(R Z4112 u60 60)⟩,⟨(R u82 Z909 82),(R (R Z1903 u69 69) u97 97),Z3446,(R u82 Z909 82)⟩,⟨(R u82 Z1109 82),Z2179,Z3760,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3965⟩,⟨Z700,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2960 u123 123) u125 125),Z4144⟩,⟨(R u67 Z960 67),Z1958,Z3498,(R u67 Z960 67)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2247 u60 60),Z3823,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1227,(R (R Z2328 u111 111) u125 125),Z3886⟩,⟨Z525,Z1429,Z2679,(R Z4030 u56 56)⟩,⟨Z777,(R u67 Z1781 67),(R u62 Z3196 62),Z777⟩,⟨Z1023,Z2077,Z3613,Z1023⟩⟩,⟨⟨Z288,Z1274,(R (R Z2378 u112 112) u126 126),Z3918⟩,⟨Z613,Z1490,(R (R Z2747 u119 119) u125 125),(R Z4063 u60 60)⟩,⟨Z805,Z1866,Z3328,Z805⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2145 98),Z3691,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1325 82),(R (R u48 Z2458 48) u64 64),(R Z3938 u60 60)⟩,⟨Z647,(R u62 (R u32 Z1516 32) 62),(R u128 Z2903 128),Z4118⟩,⟨Z922,(R u34 Z1911 34),Z3460,Z922⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),Z3765,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1381,(R u98 (R u82 Z2586 82) 98),Z3971⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R u62 Z2971 62),Z4148⟩,⟨Z970,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3521,Z970⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3847,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1236,(R u62 (R u48 Z2332 48) 62),Z3901⟩,⟨Z544,(R Z1442 u96 96),Z2696,Z4039⟩,⟨(R u32 Z783 32),(R u67 Z1791 67),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u32 Z783 32)⟩,⟨Z1037,Z2091,Z3619,Z1037⟩⟩,⟨⟨Z302,Z1288,(R u63 (R u48 Z2390 48) 63),Z3923⟩,⟨Z619,(R (R Z1499 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R Z4095 u56 56)⟩,⟨(R (R Z828 u96 96) u112 112),Z1874,Z3339,(R (R Z828 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3722,(R u18 Z1083 18)⟩⟩,⟨⟨(R u67 Z343 67),Z1337,Z2512,Z3949⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1552 u96 96) u126 126),Z2922,Z4126⟩,⟨(R Z940 u3 3),(R u34 Z1924 34),Z3465,(R Z940 u3 3)⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3789,Z1129⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3976⟩,⟨Z723,(R u98 Z1737 98),Z2995,(R Z4154 u56 56)⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),Z3543,(R u18 Z982 18)⟩,⟨(R u32 Z1184 32),(R Z2270 u112 112),Z3866,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨Z184,Z1248,(R u62 Z2339 62),Z3907⟩,⟨Z548,Z1455,Z2710,Z4045⟩,⟨(R u32 Z789 32),(R u40 (R u34 Z1810 34) 40),Z3317,(R u32 Z789 32)⟩,⟨Z1046,(R (R Z2112 u73 73) u97 97),Z3635,Z1046⟩⟩,⟨⟨Z314,(R u18 Z1302 18),(R u63 Z2398 63),Z3929⟩,⟨Z630,(R u32 Z1503 32),Z2782,Z4104⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z3434,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3738,(R u18 Z1094 18)⟩⟩,⟨⟨Z353,Z1349,(R (R Z2538 u81 81) u97 97),(R Z3959 u60 60)⟩,⟨Z671,(R u32 Z1623 32),(R (R Z2935 u59 59) u61 61),Z4130⟩,⟨Z950,(R u98 Z1948 98),Z3491,Z950⟩,⟨Z1141,(R u48 Z2228 48),Z3801,Z1141⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u32 Z1399 32),Z2630,Z3983⟩,⟨(R Z748 u31 31),Z1746,(R u128 Z3110 128),(R Z4162 u56 56)⟩,⟨(R u82 Z998 82),(R u48 (R u40 Z2026 40) 48),Z3560,(R u82 Z998 82)⟩,⟨(R u32 Z1199 32),(R Z2297 u61 61),Z3875,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1215,(R (R Z2323 u111 111) u125 125),Z3883⟩,⟨Z519,Z1423,Z2647,(R Z4009 u56 56)⟩,⟨(R (R Z774 u95 95) u111 111),Z1777,(R u128 Z3116 128),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2067,Z3591,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1262,Z2362,(R Z3914 u56 56)⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4058⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1850 u104 104),Z3324,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1064,(R u34 Z2125 34),Z3670,Z1064⟩⟩,⟨⟨(R Z323 u3 3),(R u82 Z1319 82),(R u48 Z2448 48),Z3935⟩,⟨Z638,(R u62 (R u32 Z1513 32) 62),(R Z2805 u126 126),Z4114⟩,⟨(R u82 Z910 82),(R (R Z1904 u69 69) u97 97),Z3449,(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3967⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4145 u56 56)⟩,⟨Z961,(R u40 Z1962 40),Z3500,Z961⟩,⟨Z1158,Z2252,Z3830,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1230 u96 96),Z2329,Z3895⟩,⟨Z528,Z1430,Z2680,(R Z4032 u60 60)⟩,⟨Z778,(R u67 Z1782 67),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z778⟩,⟨Z1025,Z2080,Z3614,Z1025⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1282 u73 73) u81 81),(R (R Z2379 u112 112) u126 126),Z3919⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4081⟩,⟨Z808,Z1867,Z3333,Z808⟩,⟨Z1076,(R u98 Z2148 98),Z3697,Z1076⟩⟩,⟨⟨Z334,(R u82 Z1328 82),Z2488,Z3940⟩,⟨Z648,Z1532,(R (R Z2908 u104 104) u119 119),(R Z4120 u56 56)⟩,⟨Z924,(R u40 (R u34 Z1916 34) 40),Z3462,Z924⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3773,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),Z3973⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R u62 Z2972 62),(R Z4149 u60 60)⟩,⟨(R u18 Z971 18),(R (R Z2006 u104 104) u111 111),Z3524,(R u18 Z971 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2259,Z3848,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1239,(R u48 Z2333 48),Z3902⟩,⟨Z545,Z1447,Z2697,Z4040⟩,⟨(R u48 Z784 48),(R u67 Z1792 67),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u48 Z784 48)⟩,⟨Z1038,Z2093,Z3620,Z1038⟩⟩,⟨⟨Z308,(R u18 Z1290 18),(R u63 (R u48 Z2392 48) 63),Z3924⟩,⟨Z621,Z1500,Z2753,Z4097⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,Z3341,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3726,(R u18 Z1087 18)⟩⟩,⟨⟨(R u67 Z344 67),Z1341,Z2513,Z3951⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1617 32),Z2932,Z4127⟩,⟨(R Z941 u3 3),(R u98 Z1936 98),Z3467,(R Z941 u3 3)⟩,⟨Z1130,(R (R Z2222 u111 111) u123 123),Z3794,Z1130⟩⟩,⟨⟨Z497,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3977 u56 56)⟩,⟨Z724,(R u98 Z1739 98),Z3001,(R Z4156 u60 60)⟩,⟨(R u18 Z983 18),(R u48 (R u40 Z2013 40) 48),Z3546,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),(R Z2275 u112 112),Z3868,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z185,Z1251,(R u62 (R u48 Z2341 48) 62),Z3908⟩,⟨(R u67 Z555 67),Z1464,Z2719,(R Z4046 u56 56)⟩,⟨(R u48 Z790 48),(R u98 Z1827 98),Z3318,(R u48 Z790 48)⟩,⟨Z1048,(R (R Z2114 u73 73) u97 97),Z3639,Z1048⟩⟩,⟨⟨Z315,(R u18 Z1303 18),(R u63 Z2399 63),Z3930⟩,⟨Z631,(R u62 (R u32 Z1504 32) 62),Z2783,Z4106⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z3439,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2170,Z3739,(R u82 Z1103 82)⟩⟩,⟨⟨Z400,Z1355,(R (R Z2539 u81 81) u97 97),Z3961⟩,⟨Z690,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),(R Z4131 u60 60)⟩,⟨(R u67 Z951 67),(R u98 Z1949 98),Z3493,(R u67 Z951 67)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2230 48),Z3803,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z512,(R u32 Z1400 32),(R (R Z2641 u119 119) u123 123),Z3993⟩,⟨(R Z749 u31 31),Z1751,Z3111,(R (R Z4163 u56 56) u60 60)⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2029 40) 48),Z3575,(R u82 Z1000 82)⟩,⟨(R Z1205 u56 56),(R Z2299 u61 61),Z3879,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1218,(R (R Z2325 u111 111) u125 125),Z3884⟩,⟨Z522,Z1424,(R (R Z2673 u56 56) u60 60),Z4011⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1779 67),Z3117,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2070,Z3595,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1265,Z2364,Z3915⟩,⟨Z590,Z1478,Z2736,Z4059⟩,⟨(R u48 (R u32 Z797 32) 48),Z1852,Z3325,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2131 34),Z3684,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1322 82),(R u48 (R u40 Z2450 40) 48),(R Z3936 u56 56)⟩,⟨Z640,(R u32 Z1514 32),(R u128 Z2896 128),Z4116⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,Z3452,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),Z3763,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z405 u104 104),Z1370,(R u98 (R u82 Z2577 82) 98),Z3969⟩,⟨Z705,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),(R Z4146 u56 56)⟩,⟨(R u67 Z962 67),(R u40 Z1965 40),Z3505,(R u67 Z962 67)⟩,⟨(R Z1176 u95 95),Z2253,Z3835,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1234 u96 96),(R u48 Z2330 48),Z3896⟩,⟨Z531,Z1436,Z2681,Z4034⟩,⟨(R u32 Z780 32),Z1789,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u32 Z780 32)⟩,⟨Z1027,Z2083,Z3617,Z1027⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1285 u73 73) u81 81),(R u63 (R u48 Z2385 48) 63),Z3920⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4083⟩,⟨Z814,Z1868,Z3335,Z814⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3706,(R u18 Z1077 18)⟩⟩,⟨⟨Z335,(R u82 Z1329 82),Z2499,Z3944⟩,⟨Z654,Z1534,Z2912,(R Z4122 u60 60)⟩,⟨Z926,(R u40 (R u34 Z1917 34) 40),Z3463,Z926⟩,⟨(R u82 Z1121 82),(R Z2218 u111 111),Z3774,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2594,Z3974⟩,⟨Z721,(R u98 Z1735 98),(R Z2989 u60 60),(R Z4150 u60 60)⟩,⟨(R u18 Z972 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3536,(R u18 Z972 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2265,Z3854,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1242,(R u62 Z2335 62),Z3904⟩,⟨(R u67 Z546 67),Z1452,Z2699,Z4042⟩,⟨(R u32 Z785 32),(R u40 (R u34 Z1800 34) 40),(R u128 (R u127 Z3295 127) 128),(R u32 Z785 32)⟩,⟨Z1039,Z2096,Z3632,Z1039⟩⟩,⟨⟨Z309,(R u18 Z1293 18),(R u63 Z2394 63),Z3926⟩,⟨Z622,(R u32 Z1501 32),(R u62 Z2762 62),(R Z4099 u60 60)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,Z3384,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3733,(R u18 Z1088 18)⟩⟩,⟨⟨(R u67 Z345 67),Z1343,Z2525,Z3955⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1618 32),(R (R Z2933 u59 59) u61 61),Z4128⟩,⟨Z948,(R u98 Z1937 98),Z3488,Z948⟩,⟨Z1132,Z2223,Z3799,Z1132⟩⟩,⟨⟨Z498,Z1394,Z2623,Z3978⟩,⟨Z735,(R u98 Z1740 98),(R Z3016 u126 126),(R Z4158 u56 56)⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2016 40) 48),Z3553,(R u18 Z985 18)⟩,⟨(R u32 Z1190 32),Z2276,Z3873,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1256,(R u48 Z2342 48),Z3911⟩,⟨(R u67 Z556 67),(R (R Z1469 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R Z4048 u60 60)⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z3319,(R u32 Z791 32)⟩,⟨Z1051,(R (R Z2115 u73 73) u97 97),Z3641,Z1051⟩⟩,⟨⟨Z316,(R u18 Z1305 18),(R u63 Z2401 63),Z3932⟩,⟨Z632,(R u62 Z1507 62),Z2789,Z4108⟩,⟨(R u82 Z906 82),(R (R Z1900 u69 69) u97 97),Z3441,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),Z2172,Z3756,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨Z694,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2958,Z4142⟩,⟨Z952,(R u98 Z1950 98),Z3495,Z952⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2236 48),Z3806,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z513,(R u32 Z1406 32),(R (R Z2642 u119 119) u123 123),Z3997⟩,⟨(R Z771 u95 95),Z1754,Z3113,(R Z4165 u60 60)⟩,⟨(R u82 Z1007 82),(R (R u40 Z2034 40) u56 56),Z3579,(R u82 Z1007 82)⟩,⟨Z1211,(R Z2300 u61 61),Z3880,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
