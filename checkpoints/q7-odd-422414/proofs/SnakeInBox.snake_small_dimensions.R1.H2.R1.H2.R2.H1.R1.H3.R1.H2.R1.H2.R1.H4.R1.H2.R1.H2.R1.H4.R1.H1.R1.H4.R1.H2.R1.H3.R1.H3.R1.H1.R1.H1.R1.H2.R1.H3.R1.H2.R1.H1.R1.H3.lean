import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86871082516496) (lf 90119) (lf 90119)) (lf 1876149) (lf 1663051) (lf 68726792478765)) (node (node (lf 43433863553039) (lf 12214255651) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 5436416017) (lf 2040051)) (node (node (lf 117108257235091) (lf 16107044931) (lf 117108257235091) (lf 117108257235091)) (lf 102816619602099) (lf 136903762043033) (lf 3359007)) (node (lf 102815008776331) (lf 33539064504349) (lf 63229100089443) (lf 3277139))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 981897982156300426) (lf 8855504637150434525356)) (node (node (lf 96217938927759) (lf 15704342563) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417126) (lf 12470404363979179180050) (lf 1693419988130267224)) (node (node (lf 100615582834835) (lf 15436791910) (lf 100615582834835) (lf 100615582834835)) (lf 12685058227) (lf 121510733439131) (lf 3326251)) (node (lf 121506572230805) (lf 139100905906333) (lf 1612345848116297798) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957384) (lf 14832771277) (lf 132506990543024)) (node (node (lf 114908697059469) (lf 126455514972206) (lf 114908697059469) (lf 114908697059469)) (lf 3288719377) (lf 7852466261) (lf 139104597410012)) (node (node (lf 84122774184073) (lf 15704342629) (lf 84122774184073) (lf 84122774184073)) (lf 450585) (lf 8389369941) (lf 3211577)) (node (lf 88521357615247) (lf 1876181) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 114912858267791) (lf 66528306159701)) (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 797232803100295312) (lf 14564384967) (lf 3482023)) (node (node (lf 32437673615371) (lf 133056611369066) (lf 32437673615371) (lf 32437673615371)) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3195205)) (node (lf 352291) (lf 5436416071) (lf 59930564976683) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 58829174300683) (lf 110016824868412175078228012)) (node (node (lf 25840603750407) (lf 1335363) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 114912858316945) (lf 1990887)) (node (node (lf 117110136316053) (lf 119860592590926) (lf 117110136316053) (lf 117110136316053)) (lf 102816619585683) (lf 977398781112287384) (lf 3522847)) (node (lf 120409073868939) (lf 4094074909) (lf 1089999767986790562) (lf 3359067))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 5436448843) (lf 62129722695761)) (node (node (lf 113810124955787) (lf 16241279011) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510375) (lf 120410819158163) (lf 136905641238745)) (node (node (lf 118208171548823) (lf 16644751480) (lf 118208171548823) (lf 118208171548823)) (lf 16443220149) (lf 990912328639266970) (lf 3457327)) (node (lf 121508719730829) (lf 21475328048) (lf 15638257891) (lf 3408231))) (node (node (node (lf 1006739467) (lf 113260167282716) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 15906480269) (lf 64329148555315)) (node (node (lf 114910844690577) (lf 102266795671606) (lf 114910844690577) (lf 114910844690577)) (lf 7583703085) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 7969714099905612644488) (lf 16241279077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 991285) (lf 8389369885) (lf 3473723)) (node (lf 87971601793166) (lf 56630151012359) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 113260301500446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6862972516324592599178) (lf 114363102478478) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 12483076154) (lf 12013707411) (lf 12013707411)) (lf 1080961228892078224) (lf 972895731106496662) (lf 3326217)) (node (node (lf 50031738707979) (lf 136355548954736) (lf 50031738707979) (lf 50031738707979)) (lf 102816351084699) (lf 6376087631) (lf 3342661)) (node (lf 1400995) (lf 7047094345) (lf 1630362445917274154) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 119856431841296) (lf 89070240874630) (lf 89070240874630)) (lf 56628003266567) (lf 99740291233316286277107722) (lf 132507057873069)) (node (node (lf 81605370651179753903570950) (lf 1753251) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 132505178579089) (lf 1892535)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 8929043885775664726162) (lf 1794139) (lf 3260709)) (node (lf 8043618172539877081226) (lf 8389107741) (lf 893029) (lf 3244381))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 113811198697607) (lf 16912449571) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688294) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 100615985488019) (lf 126458467762266) (lf 100615985488019) (lf 100615985488019)) (lf 3691405335) (lf 120410617757850) (lf 3162419)) (node (lf 8117414157133615939724) (lf 811075) (lf 15504007335) (lf 3309929))) (node (node (node (lf 5033385995) (lf 15369207836) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 44535523139599) (lf 1666395641519816754)) (node (node (lf 7674638256168252850316) (lf 119858981978166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494582086001678942224) (lf 14832836821) (lf 3195139)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 139103053766861) (lf 3350935)) (node (lf 88521357631633) (lf 113812943986823) (lf 136905372803273) (lf 3424627))) (node (node (node (lf 918828891648401546) (lf 15369224222) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 5436465229) (lf 139104664576181)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 8120901705) (lf 3293455)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 6376104017) (lf 3195211)) (node (lf 1384611) (lf 14564270279) (lf 129758144512170) (lf 3383707)))) (node (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 1335397) (lf 113809185431691) (lf 113809185431691)) (lf 26941189349415) (lf 1728595) (lf 66528306077785)) (node (node (lf 30238650327047) (lf 138552290541646) (lf 30238650327047) (lf 30238650327047)) (lf 499765) (lf 12765570287955625001034) (lf 3211559)) (node (lf 103914654638235) (lf 103916399599773) (lf 1941733) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 14027432139) (lf 132507057856689)) (node (node (lf 1187857) (lf 113261375242286) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 5973385299) (lf 1711436585126035516)) (node (node (lf 118209782210711) (lf 136354072559706) (lf 118209782210711) (lf 118209782210711)) (lf 12282388647) (lf 8389369947) (lf 3408183)) (node (lf 17044242358287) (lf 1679561) (lf 66528037642343) (lf 3441003))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 12322848423588720590862) (lf 134706483585203)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 16443416725) (lf 3326211)) (node (node (lf 50029859676187) (lf 133056342933606) (lf 50029859676187) (lf 50029859676187)) (lf 11584825526706189451290) (lf 139103053652125) (lf 3506497)) (node (lf 88521290514576) (lf 127007486173319) (lf 9150666052579048063144) (lf 3252619))) (node (node (node (lf 17043571204103) (lf 133051511095326) (lf 17043571204103) (lf 17043571204103)) (lf 3288702989) (lf 62127843434513) (lf 139104664330421)) (node (node (lf 7748434236364146507923) (lf 13825065027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610002451) (lf 136903762043093) (lf 3293463)) (node (lf 120407060603019) (lf 4094124085) (lf 193520355475536) (lf 3457359)) (node (lf 1482921) (lf 15638077641) (lf 68727060930667) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9663963152) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 50033081294923) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 12215148598) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 7583965201) (lf 2040039)) (node (node (lf 99516339626131) (lf 16241279043) (lf 99516339626131) (lf 99516339626131)) (lf 100617462112403) (lf 136903762026649) (lf 3408159)) (node (lf 120407194820747) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3293523))) (node (node (node (lf 9597689991) (lf 86871619387416) (lf 9597689991) (lf 9597689991)) (lf 8486322024707362447522) (lf 1053955576194228362) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 15704809578) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899417102) (lf 120410953392339) (lf 16712114409)) (node (node (lf 118207768879251) (lf 15705227370) (lf 118207768879251) (lf 118207768879251)) (lf 12148170901) (lf 121510733373595) (lf 3359023)) (node (lf 103914386186381) (lf 851282596235411612) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 100066027552796) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 15906513101) (lf 132506722107568)) (node (node (lf 114909770817679) (lf 131953073193006) (lf 114909770817679) (lf 114909770817679)) (lf 7583703087) (lf 5973385237) (lf 139104597409980)) (node (node (lf 119307817394327) (lf 15705350250) (lf 119307817394327) (lf 119307817394327)) (lf 991287) (lf 6241820701) (lf 3359035)) (node (lf 720663361889681550) (lf 125358554317000) (lf 66528037642313) (lf 3342701))) (node (node (node (lf 11476885643) (lf 95668115193886) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 113813078204559) (lf 66528306159669)) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (lf 1080961229026328744) (lf 14430134471) (lf 3514795)) (node (node (lf 50029859659787) (lf 136355146301546) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648939) (lf 778331) (lf 3227973)) (node (lf 417827) (lf 5973286983) (lf 58830516477995) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (lf 56628540153895) (lf 58829979607051) (lf 110016824881924623227781164)) (node (node (lf 43432789794823) (lf 13825064995) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 132505178595529) (lf 1990871)) (node (node (lf 954862087250813074) (lf 13825253454) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 1117012018962530456) (lf 3178789)) (node (lf 6862900449933387776138) (lf 8389107765) (lf 1876069) (lf 3391835))) (node (node (node (lf 11208351879) (lf 113259898847256) (lf 11208351879) (lf 11208351879)) (lf 335911) (lf 6241755211) (lf 62129722695729)) (node (node (lf 113811198697611) (lf 16241680498) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510351) (lf 133605361377491) (lf 136905574121688)) (node (node (lf 100615582834823) (lf 16913186940) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 120960977617050) (lf 3506479)) (node (lf 6936696433977169445004) (lf 581699) (lf 15638257863) (lf 3424615))) (node (node (node (lf 2885804043) (lf 14362574876) (lf 2885804043) (lf 2885804043)) (lf 32438747488267) (lf 8707854109071898132620) (lf 64329148424243)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 14832804051) (lf 3129438)) (node (node (lf 972861642219094152) (lf 16242221170) (lf 972861642219094152) (lf 972861642219094152)) (lf 991273) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 87971601760398) (lf 12027628456416746422278) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 14362591262) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 114363102445710) (lf 112434676543674628493180980)) (node (node (lf 14161191059) (lf 15369453626) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 1777753) (lf 3162383)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 6376087583) (lf 3162439)) (node (lf 1466531) (lf 7047159881) (lf 1630361895557480490) (lf 3441021)))) (node (node (node (node (lf 1105927) (lf 9664503824) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 120410416455883) (lf 139104127639757)) (node (node (lf 81605370723237347941498886) (lf 14630469667) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218125) (lf 132505178546321) (lf 1761463)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 51133398278219) (lf 3309861)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 958565) (lf 3342685))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 860201) (lf 5436448781) (lf 1657386792527724592)) (node (node (lf 113811198828687) (lf 16912769148) (lf 113811198828687) (lf 113811198828687)) (lf 792729753094504590) (lf 1089990970819895442) (lf 1711436585663037532)) (node (node (lf 118208171532435) (lf 128657491050586) (lf 118208171532435) (lf 118208171532435)) (lf 3691307031) (lf 1810525) (lf 3277107)) (node (lf 8117414155484147122316) (lf 630857) (lf 15503777959) (lf 3342697))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 1666395641519685682)) (node (node (lf 7674638256168252850312) (lf 12214640694) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524526737) (lf 16443449557) (lf 3227907)) (node (node (lf 17044376608787) (lf 16913309820) (lf 17044376608787) (lf 17044376608787)) (lf 33539064487979) (lf 121510733389981) (lf 3375425)) (node (lf 88521357598865) (lf 118210990497927) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 918828892453707914) (lf 126454441230366) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 5436465225) (lf 139104933028053)) (node (node (lf 12013756563) (lf 133053390143546) (lf 12013756563) (lf 12013756563)) (lf 63225475784723) (lf 5973286937) (lf 3375377)) (node (lf 102814874558611) (lf 846779546229620890) (lf 6241853521) (lf 3244363)) (node (lf 1417379) (lf 15638012103) (lf 129758144315562) (lf 3408255)))) (node (node (node (node (lf 4764852231) (lf 133050571571216) (lf 4764852231) (lf 4764852231)) (lf 96218610196615) (lf 120410416439435) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 1876131) (lf 87420906365063) (lf 87420906365063)) (lf 26941189349391) (lf 63228026200147) (lf 8121131113)) (node (node (lf 10256524826167014998022) (lf 14631485530) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 434197) (lf 12765570287955625000986) (lf 3162411)) (node (lf 121506840682651) (lf 139100906021037) (lf 2007269) (lf 3440993))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 14832738507) (lf 132507057660081)) (node (node (lf 10035389090457605750792) (lf 14362722350) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450033) (lf 6241820755) (lf 139104664527069)) (node (node (lf 7896026202252887867526) (lf 138553095848026) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617260679318) (lf 6241869853) (lf 3424567)) (node (lf 1288081172555055126) (lf 1745097) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 12322848423038629232654) (lf 16309313747)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 995415378645057692) (lf 3522881)) (node (lf 88521156264080) (lf 1035945575865450695) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 43431850270727) (lf 136350046027806) (lf 43431850270727) (lf 43431850270727)) (lf 7315267629) (lf 7583965261) (lf 9298276040563618513076)) (node (node (lf 1220629) (lf 1753155) (lf 1220629) (lf 1220629)) (lf 63225878437907) (lf 119311441764505) (lf 3375389)) (node (lf 120409073885339) (lf 4094124077) (lf 193520355442768) (lf 3490127)) (node (lf 1876137) (lf 15638143177) (lf 62129722712141) (lf 3539327))))) (node (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 101553901283135817486237712) (lf 2040023)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 136903761928345) (lf 3473695)) (node (lf 120409073901723) (lf 68723570860077) (lf 106994141370980030466244642) (lf 3211609))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1053962173263995018) (lf 9298240007367613317292)) (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899384334) (lf 118211795902611) (lf 16712114393)) (node (node (lf 87421443301511) (lf 16107880560) (lf 87421443301511) (lf 87421443301511)) (lf 16443154611) (lf 120410684874907) (lf 3408175)) (node (lf 121506572230797) (lf 1135011022027194524) (lf 1612345848116068390) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 114910844559503) (lf 133052584837166) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 7852499029) (lf 139104597278908)) (node (node (lf 119307280490633) (lf 16107044965) (lf 119307280490633) (lf 119307280490633)) (lf 8120623129) (lf 8389369933) (lf 3391803)) (node (lf 720663361889681550) (lf 1630279) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 13624369291) (lf 100066161770526) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 114363102478534) (lf 68727329415253)) (node (node (lf 10134659219) (lf 14362820666) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328720) (lf 14430134423) (lf 3547567)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 778319) (lf 3260741)) (node (lf 811043) (lf 7047028807) (lf 1630362445917470794) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 113259361976336) (lf 1335435) (lf 1335435)) (lf 30239724199943) (lf 99739700883462732043010058) (lf 139104396091627)) (node (node (lf 43433863536647) (lf 13825761358) (lf 43433863536647) (lf 43433863536647)) (lf 15906250925) (lf 114912858284177) (lf 1990839)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945163411) (lf 1117012018962432152) (lf 3195173)) (node (lf 8043492070650799079562) (lf 4094009373) (lf 827491) (lf 3473755))) (node (node (node (lf 13355835527) (lf 14362542104) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 7315497035) (lf 62129722499121)) (node (node (lf 96217938911367) (lf 16643981347) (lf 96217938911367) (lf 96217938911367)) (lf 97318524477583) (lf 120410953375891) (lf 2072701)) (node (node (lf 118207768879239) (lf 14630559834) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 120960977551514) (lf 3522863)) (node (lf 8117288054694580748428) (lf 614467) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 5033287691) (lf 119857237147676) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 1695823) (lf 63228563054643)) (node (node (lf 7674566190327676371080) (lf 113261912113206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703081) (lf 16443416787) (lf 3162371)) (node (node (lf 972865490711134344) (lf 16643981413) (lf 972865490711134344) (lf 972865490711134344)) (lf 991257) (lf 139103053766869) (lf 3522875)) (node (lf 87421510402190) (lf 12027736542807803314182) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 119857371365406) (lf 95118293082253) (lf 95118293082253)) (lf 8633913990596238000266) (lf 113813011087502) (lf 112434676557187076642734132)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 8120901717) (lf 3211535)) (node (node (lf 87421711769739) (lf 136355683172466) (lf 87421711769739) (lf 87421711769739)) (lf 103366643826858) (lf 6375989279) (lf 3211591)) (node (lf 1859747) (lf 5973286921) (lf 130307900137643) (lf 3539325)))) (node (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 88858040197222780681601030) (lf 129206509478091) (lf 139104127639725)) (node (node (lf 87420906365067) (lf 14631067738) (lf 87420906365067) (lf 87420906365067)) (lf 8707709976289488486540) (lf 941365585509941392) (lf 1117025763931635894)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 434227) (lf 51133398212635) (lf 3326245)) (node (lf 10478164998020038606868) (lf 103916399665309) (lf 1876195) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 7315628109) (lf 1657386792259289136)) (node (node (lf 7600770206283894702214) (lf 100067235512366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96768768688270) (lf 1089990970954113170) (lf 1711436585663037500)) (node (node (lf 100615985488007) (lf 131956025983066) (lf 100615985488007) (lf 100615985488007)) (lf 30239992635415) (lf 6241869909) (lf 3309875)) (node (lf 8117414157133615890572) (lf 696397) (lf 1044962122311188646) (lf 3359083))) (node (node (node (lf 9597722763) (lf 128653330300956) (lf 9597722763) (lf 9597722763)) (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 7674638256168252833928) (lf 15369420854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 14564368533) (lf 3260675)) (node (node (lf 17044376608779) (lf 128658296356966) (lf 17044376608779) (lf 17044376608779)) (lf 33539064422427) (lf 139103053766813) (lf 3408193)) (node (lf 88521223381137) (lf 127008023109831) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 1171471) (lf 128653464518686) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 7583965263) (lf 139104933028021)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 8120901657) (lf 3162391)) (node (lf 120407060603027) (lf 102816283967642) (lf 1585318752055656528) (lf 3342667)) (node (lf 1482915) (lf 13490512009) (lf 129207784521898) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 129206509461643) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 63227623530515) (lf 8121131097)) (node (node (lf 10256632912558071889926) (lf 1753189) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 958517) (lf 12765570287955624935450) (lf 3244331)) (node (lf 86322065875085) (lf 139100906021021) (lf 1892455) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 15906480331) (lf 132506990739664)) (node (node (lf 79724190736521) (lf 119858445107246) (lf 79724190736521) (lf 79724190736521)) (lf 3288719405) (lf 7852433491) (lf 139104664527037)) (node (node (lf 7896026205551422750854) (lf 15435874405) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 450613) (lf 68725718605901) (lf 3506487)) (node (lf 1288081172555055118) (lf 1745101) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 10403045515) (lf 138548935098396) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 114912858300615) (lf 2007157)) (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 119311441748167) (lf 3416479)) (node (node (lf 32437673615379) (lf 138553901154406) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 1135028616763703452) (lf 3547567)) (node (lf 1335331) (lf 1035945575462789254) (lf 1925227) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 138549069316126) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 5436448785) (lf 9150688575524852891828)) (node (node (lf 86321931657363) (lf 1876035) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 136903762043081) (lf 3391773)) (node (lf 102815008776339) (lf 4094124061) (lf 193520221225040) (lf 3260753)) (node (lf 1482925) (lf 15638012041) (lf 62129722712109) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 50033081278475) (lf 110016382146554406048989228)) (node (node (lf 43433863536651) (lf 12483584058) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 132505178595533) (lf 2039991)) (node (node (lf 117108525703317) (lf 14362984526) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 1117012018962530504) (lf 3490079)) (node (lf 120409073868947) (lf 68723570860061) (lf 1089997568963535010) (lf 3293529))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 1679437) (lf 1974385)) (node (node (lf 96217938911371) (lf 16107462768) (lf 96217938911371) (lf 96217938911371)) (lf 1360112928808026126) (lf 133605361361107) (lf 16712016089)) (node (node (lf 100615985504407) (lf 16242098290) (lf 100615985504407) (lf 100615985504407)) (lf 12685058197) (lf 120960977617098) (lf 3440943)) (node (lf 121508719763613) (lf 499761) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 14832738445) (lf 1990771)) (node (node (lf 114910844559501) (lf 136351119769646) (lf 114910844559501) (lf 114910844559501)) (lf 3288702993) (lf 7852433429) (lf 139104060407996)) (node (node (lf 720660063086346376) (lf 16108003440) (lf 720660063086346376) (lf 720660063086346376)) (lf 434201) (lf 6241755165) (lf 3440955)) (node (lf 87971601793174) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3375473))) (node (node (node (lf 13624500363) (lf 102265185058846) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 936862535504150670) (lf 68727329415221)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 1080961229026295952) (lf 14430036119) (lf 3383707)) (node (node (lf 50031738707987) (lf 133057014022256) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 778271) (lf 3293509)) (node (lf 1368227) (lf 5973352521) (lf 1630362445917470762) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 14362476560) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 99740291179273090748661770) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 1753123) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 132505178595473) (lf 1892567)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 1117012018828214424) (lf 3227941)) (node (lf 8043618171440365453450) (lf 8389107757) (lf 860261) (lf 3490139))) (node (node (node (lf 11208417415) (lf 119856968712216) (lf 11208417415) (lf 11208417415)) (lf 401449) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 113810124955783) (lf 16644333688) (lf 113810124955783) (lf 113810124955783)) (lf 792729753094504590) (lf 133605361344659) (lf 68727329366109)) (node (node (lf 118209782161559) (lf 15369715802) (lf 118209782161559) (lf 118209782161559)) (lf 3691405351) (lf 990912328639266970) (lf 3211569)) (node (lf 8117414157133615939732) (lf 680003) (lf 15504007367) (lf 3211625))) (node (node (node (lf 2885902347) (lf 10469810204) (lf 2885902347) (lf 2885902347)) (lf 58827026554891) (lf 44535523139655) (lf 1666395641519816786)) (node (node (lf 7674638247921714299016) (lf 14362787894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703057) (lf 14295916693) (lf 3187075)) (node (node (lf 972865490711117960) (lf 16644874360) (lf 972865490711117960) (lf 972865490711117960)) (lf 11511308763640348606488) (lf 121510733455517) (lf 3277117)) (node (lf 88521357631641) (lf 118211393167559) (lf 128108608430249) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 1712209) (lf 139104933028083)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 5973385241) (lf 3244303)) (node (node (lf 102815008792731) (lf 138554706460786) (lf 102815008792731) (lf 102815008792731)) (lf 103366643826842) (lf 6376104025) (lf 3342663)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 129758144512202) (lf 3359103)))) (node (node (node (node (lf 1543626759) (lf 128652524994576) (lf 1543626759) (lf 1543626759)) (lf 88859811120682653817520134) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 1876003) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 1080978823225868432) (lf 2039929)) (node (node (lf 30238650327059) (lf 136353267253326) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 50033349713947) (lf 3162407)) (node (lf 10478164998020038606860) (lf 139100906021045) (lf 1908965) (lf 3375457))) (node (node (node (lf 9740205152083657170950) (lf 133051108442136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11342766217) (lf 7315496973) (lf 132507057856721)) (node (node (lf 7600842263877932630150) (lf 102266258800686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96768768655502) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 118208171532423) (lf 133055537627226) (lf 118208171532423) (lf 118208171532423)) (lf 1396146124410372118) (lf 6241869901) (lf 3326259)) (node (lf 1302559) (lf 11953940565911115726914) (lf 1908841) (lf 3391851))) (node (node (node (lf 10403029131) (lf 131951865233436) (lf 10403029131) (lf 10403029131)) (lf 90068884532266470469812234) (lf 12322848423588720623630) (lf 16443662547)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 16443482325) (lf 3293443)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 139103053717661) (lf 3473729)) (node (lf 88521290514584) (lf 118211393151111) (lf 9150666052579048063176) (lf 3342709))) (node (node (node (lf 17043571204107) (lf 131951999451166) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 5436465169) (lf 136905641074869)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 12691900403601361141784) (lf 3211543)) (node (lf 102814874558603) (lf 1548349) (lf 193520355475544) (lf 3359055)) (node (lf 1417385) (lf 14564335817) (lf 1941613) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 129207314768011) (lf 9298240007368016167116)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 25841409253391) (lf 63228026183699) (lf 8121032793)) (node (node (lf 87421443301523) (lf 1876182) (lf 87421443301523) (lf 87421443301523)) (lf 7852236853) (lf 12765570287405265141786) (lf 3309867)) (node (lf 103914386186389) (lf 139100905971869) (lf 56631493189671) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 13758980237) (lf 132506990739632)) (node (node (lf 97316511015053) (lf 15369355310) (lf 97316511015053) (lf 97316511015053)) (lf 3288719401) (lf 6241853525) (lf 139104127525053)) (node (node (lf 1253401) (lf 15436914790) (lf 1253401) (lf 1253401)) (lf 450601) (lf 68725718605853) (lf 3522871)) (node (lf 1288081172555022350) (lf 1876173) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 11476787339) (lf 10603487262) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 114912858300559) (lf 68727597867123)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 14564384979) (lf 3449251)) (node (node (lf 50029859659795) (lf 131957099724906) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272302936090) (lf 1135028616763637916) (lf 3178821)) (node (lf 319523) (lf 1646665) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 11678277678) (lf 43432789811215) (lf 43432789811215)) (lf 7315234829) (lf 7583965257) (lf 9298262528114529304756)) (node (node (lf 99516071190675) (lf 15435874371) (lf 99516071190675) (lf 99516071190675)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3490077)) (node (lf 120407194820755) (lf 8389107771) (lf 1859683) (lf 3162451)) (node (lf 1876141) (lf 8560262142083443769480) (lf 68726792478797) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201a4b9c5910c11 0x1152403c2cf0586 0x16824bac4750aca 0x168a4bbc3ab0762) (w 0xf0a4bcc1df03ca 0x11bc234497b87ee 0x11b41f7846892fb 0x26061e285a092ff)) (q (w 0x1d4a380c7f10e01 0x13d441a49838fe2 0x5940dd498592d2 0x23d44c4c563130f) (w 0x11a24c5c93910f6 0x263e052898d8912 0x1f723adc6e50eb5 0x13fc1e149918fbe))) (q (q (w 0x26563f887229327 0x1e6e3ee87df0f35 0x1a823eec5670af5 0x1c043cb49978b72) (w 0x1b2a4cdc1bf1333 0x267637187f98ff2 0x26860df899f8e0e 0x268e37387ef0d95)) (q (w 0x1fc43f749a58fb6 0x26a636589a78f2e 0x1fc43a149ab8af6 0x255c2418814935b) (w 0x1d9c3ca8712935f 0x26ce1db89b183de 0x169c3d6c6e10f59 0x26964d28996936b)))) (q (q (q (w 0x149a4dbc9830e45 0x10e44bd49b98832 0x1fbc3f887c69377 0x16e43658635137b) (w 0x122424683c2937f 0x1c2637287089383 0x1c3c4e1c7d90f7d 0x1d8a4e2c1ef0c12)) (q (w 0x18261db86091386 0xa824e1c2630571 0x90c1b849c7841e 0x24d429d88569393) (w 0x1ca43e587049397 0x273e1be8856939b 0x2746431826310cd 0x246a4e9c1250395))) (q (q (w 0x5940de49d58ac6 0x158c2b3886c93af 0x276e12682a293b3 0x20b429d81cf1095) (w 0x15ec2bc84f51236 0x277e34f863493bb 0x27863cb87c70af6 0x278e0f5830f0021)) (q (w 0x279648d83d51261 0x1c2c398c7e10e61 0x73217fc1ef05fe 0x9402249e78272) (w 0xa0c14386c293d3 0x27b64d6875293d7 0x21524f7c60d0c79 0x27c642688490832))))) (q (q (q (q (w 0x1e624f9c60d0bdd 0xdba4fac7e70fd2 0x4a446749f7873a 0x241a4fcc1c7024e) (w 0x72409489fb8166 0x2cc0e449fd838e 0x2806448801093ff 0x2cc4664a03814e)) (q (w 0x29c0084a05916a 0x1f92503c8b51106 0x1e7c3ce4a098dce 0x15e4505c7590f3b) (w 0x283e3e58778941b 0x1cac3bdc79f0ef5 0x1cee36f873a8e57 0x42508c9990af1))) (q (q (w 0x1e22509c17502f2 0x28563cb87898fe2 0x1d1250bc6e30e95 0x285c3c74a198fd2) (w 0x286e44a8010942f 0x42506ca0d0751 0xf542324a1d9166 0x28862568010943f)) (q (w 0x14b23fac7f50d95 0x264a511c5510826 0x282c1d444fb89f6 0x22f405989089327) (w 0x282e2b4891a917b 0x289650d80a91211 0x42513c6e10e51 0x159444889070152)))) (q (q (q (w 0x288651085309453 0x28ae48380b31175 0x4244dc89b0021 0x28be0bf8a2d8306) (w 0x24ea497c563125d 0x166c3604a318ac6 0x220c0084a338b32 0x1ca43e587f6946b)) (q (w 0x28de15287298d96 0x24a2396c6e50e59 0x28ee4678a398686 0x1f9a51ec5510785) (w 0x1b8c3834a3f8fd2 0x1d043f1870c8dc7 0x2cc0e6470783de 0x290e05481c89483))) (q (q (w 0x42522c0b30569 0x22441014a478302 0x1d7c1db4a49923e 0x16642cd86c29497) (w 0x254c4598202949b 0x7bc36d87149167 0xedc18d89b08db7 0x1c56078852a8637)) (q (w 0x71a4d8c0a70391 0x29460be8a4f823e 0x732523c891148d 0x29c45c4a53830a) (w 0x5f450d4a558152 0x73252bc1850302 0x4252cc181014e 0x17ca52dc18102fa)))))) (q (q (q (q (q (w 0x1fc43bb4a5d84c6 0x297e3f4878a8eef 0x2482530c3cf08d5 0x246a531c9250b9a) (w 0x2172532c86b0ad6 0x1fba533c37f06fa 0x1fbe36583a91306 0xdf442949838722)) (q (w 0x16e42d24a6991da 0x2534383834e94d7 0x29b643f80108e0f 0x21aa537c88d0021) (w 0x159c4394a718ace 0x29d62c0887494e7 0x15f253bc56710f2 0x29e641e887d0a92))) (q (q (w 0x2182438c56710e1 0x98415a48618ace 0x27340df4a7b8156 0x79c11249cd854a) (w 0x18fc1fc85da844b 0x55c4294a7d8c82 0x190a53fc8ed10e6 0x1f22540c3f707f6)) (q (w 0xef424b4a838dc2 0x1fc43da4a858776 0x49408f8a2c8f6b 0x11aa3f8c1cb0392) (w 0x9341af4a8787b2 0x2a2e3ef87d09513 0x2a3623684390849 0x10ec2114a8f88d6)))) (q (q (q (w 0x2cc548c52b0a62 0x2a5614b88bd1527 0x21a429884e308d9 0x2a5e2b3856513b2) (w 0x24c254cc0af0021 0x13a254dc8d1041e 0x14c4209846309f6 0x1f9254ec4ad0246)) (q (w 0x28243e647b58f6a 0xbdc1c386510d6e 0x2a7e1eb846c9413 0x15245044aa18022) (w 0x4dc09980109413 0x14c40e6841b1547 0x188e2cc8622954b 0x2a9e347868b12b1))) (q (q (w 0x2a9c4908689124d 0x3b409b8a2c954f 0x2a92516c1cb0392 0xd72552c1cd09ca) (w 0xa0c1354aa993da 0x2ab61b783751557 0x2abe05480af14b6 0xdbc1ba805f1555)) (q (w 0x2ac63f086cc9557 0x2ace0f780030e16 0x202a55ac247049e 0x2ade47188670146) (w 0x1f3a55cc65f10f5 0x12b454a4abb8fd2 0x22e40568a6f02fe 0x2aba45cca55117a))))) (q (q (q (q (w 0x224448388e50166 0x24a254ac56514e2 0x24ac490865f0d06 0x9341534abd954e) (w 0x2abe1848aae957f 0x24a245cc8b910d1 0x2b0e4ad8ac18d1e 0x2b1634186851241)) (q (w 0x5fc54e4ac79586 0x20e405780a90022 0x24a44a78917115e 0x258a564c93910f6) (w 0xd045644acb8686 0x2ae443e4acd8686 0x212c1c883a89573 0x71c37381cf0ea6))) (q (q (w 0x20b4152811f0e46 0x203c0bf83410582 0x28c054820f1402 0x24ac4838a2b015e) (w 0x1a1456389d514e2 0x159c03a8acd0d2e 0x249a567c5630aca 0x24a2568c6810d0a)) (q (w 0x2b444b68ad38d16 0x249a56bc34315ab 0x237256cc8cf0d1a 0x2b6656c86930d16) (w 0x5fc1a68a9d104d 0x237c05780a90022 0x220c43288d1119a 0x2b6e349868511aa)))) (q (q (q (w 0x26de15189b70751 0x239412682c106fe 0x2a4500880f155e 0x233c05980af0146) (w 0x224449589071456 0x2b3c56d8a711246 0x1d42b185650ace 0x1b3c3668002959f)) (q (w 0x1b3e1f783dc8d9b 0x4ec23684690d22 0x4ee002800b0836 0x2b6e09a81310021) (w 0x1ea256ec345158d 0x168c1ad8adf9432 0x13d456a858105ee 0x19042db846f0afa))) (q (q (w 0x17dc2fc89250c7e 0x2b863cb87e50d72 0xcdc1a282f715a9 0x1c9415d82a095c7) (w 0x1d1437386dd15c2 0x934107835f0e86 0x4ee09d81cc95c3 0x1c560bf87150399)) (q (w 0x194a09dc1830275 0x1b3c2344ae58cbe 0xa0413646cf88da 0x2ba63f4872495cf) (w 0x4ee093813b15b5 0x90c15d82b51175 0x203c1af83a90582 0x1b740e987430eaa))))))) (q (q (q (q (q (q (w 0x1f943f3882d0dce 0x72c32f86b7069a 0x1a1c09d8ad91252 0x15241bf8891065a) (w 0x2bae5688a3a95b7 0x1d0c1ae8aed85ee 0x9415b4aef919e 0x1a9c160814b1176)) (q (w 0x24940e9863f101e 0xaec2fb85f9105a 0x1ae407d8a3b0682 0x1d4c3f281950752) (w 0x72c57786e70df6 0xada07dc8cf06fe 0x22ec353c2b915ce 0xbc4168add15c2))) (q (q (w 0x2b6c46780fb024a 0x2394425837f0a92 0x6140bf81710022 0x224449181510306) (w 0x2b3c2b289071256 0x158207dc9d514e2 0x14c429684410996 0x47c500841b08d2)) (q (w 0x7240e681cf024a 0x2b861a0882c95bb 0x73409d88cf15ba 0x29c4448890701f6) (w 0x3ee567856513aa 0x2b760f381e90571 0xd0c41c46a78d4e 0x27b41af4ae78682)))) (q (q (q (w 0x2bbe3428ae693db 0xd344134af181f6 0x2bc457ac8df15e7 0x2bc607d86850d26) (w 0x2822111c1e70445 0x210444385810cbe 0x228c441889f1156 0x282650e8011115e)) (q (w 0x2bde47a824d118d 0x253a57cc3431169 0x13ec57dc8d50686 0x11b4209852509d2) (w 0x5fc0b88a0907ae 0x4a40e68183030a 0x1a143498acf15e2 0x282607d868b0d1e))) (q (q (w 0x2332578c5651229 0x159448b4afd8aca 0x2c062b2891895ff 0x2bf2581c1850a55) (w 0x1a1457f86930686 0x2c1e0338530960b 0x282607d8a091609 0x2c262b185651211)) (q (w 0x2344585c3431271 0x1a143498563161b 0x282607d8a09161f 0x90c35b87b50bd5) (w 0x1ed61b7837506ee 0x1adc2f583771391 0x1b9c36f87e50f72 0xbac32887cd0fa2))))) (q (q (q (q (w 0x14c429984010f6a 0x104c23647b58a56 0x2c461a288229393 0x1384236841309f6) (w 0x1594434887113b2 0x1a1443d869310ca 0x152435b4b138ace 0x5ec1b6883d06ee)) (q (w 0xbac17b88670f6a 0xae44314b158ace 0x13a2431c205041e 0xcdc2d3810f078a) (w 0x1b7443187390f52 0x219458a86510f9e 0x1a1443d865f0d26 0x1f3e345856710f2))) (q (q (w 0x20f40c3838710cd 0x14cc50980110d6e 0x2a5c29383d700c6 0x90c2f5840108da) (w 0x27643dc87eb0f9e 0x21a43478a7310c2 0x1a1443d865f0aca 0x2c4c345856710f2)) (q (w 0x13a40968b108f9f 0x61c0c4801107ae 0x194417b88670f6a 0x27643e786df0fa2) (w 0x21942b2886910c2 0x1a1443d865f0d26 0x2c4c345856710f2 0x17942fc88768f6b)))) (q (q (q (w 0x1b7c1e187b90916 0x11ac3e884010826 0x138c251864f08da 0x21e432f87b50932) (w 0x21a443e887510f6 0x29cc53b85650ace 0x1a2c50489d910e2 0x2b3c07d86850d1e)) (q (w 0x284c058826881f7 0x15bc2968a7902f6 0x1f9435985330ae2 0x1a1443d865f0f2e) (w 0xa1c2fb887910fa 0x10642fa805f0bde 0x161c2b2886913b2 0x1a2c43888610ace))) (q (q (w 0x15be07d8a710d1e 0x18942b8c48b0785 0x138c251844508ca 0xd823dac5310a5a) (w 0x83c15347b985ee 0x1d0c3dc89d10f9f 0x1d42b786e70e46 0x21e4539869310ca)) (q (w 0xa1c3da81510486 0x21842c385ef0bea 0x3ec20c868f0d16 0x21c42b3856510d2) (w 0x1d322b7ca7113b2 0x1fb43dc86e58dca 0x14cc0c386b310ce 0x138c1eb85270022)))))) (q (q (q (q (q (w 0x5442b7806308da 0x17dc14382430f6a 0x21e42f785f50cbe 0x10642c3886510f6) (w 0x1a4c342868f0d16 0x21c4430886910fa 0x159407d8a7113b2 0x17dc35c456f8ace)) (q (w 0x161c2a483870bde 0xf6448f892b1096 0x1ada3a6c46d07ae 0xe1c57f87eb8cbe) (w 0x2c0442486850a92 0x443a68861920e 0x159407d817f02e2 0x21323a6c6470ade))) (q (q (w 0x286c35a816b070e 0x17bc1eb865f0bee 0x1a3c2c3846d1272 0x24bc5188b090d0a) (w 0x158c07d874d13aa 0x1ada3a6c6470ade 0x20ba431c549070e 0x72c0e78871868a)) (q (w 0x21340b58a1b026e 0x1a1449c865f10c6 0x15bc2b189d51462 0x21e63a186e70fca) (w 0x21e420c817110c1 0x159407d80630e9a 0x1b9c3f281e90ade 0x1a1448b474d8e86)))) (q (q (q (w 0x17ba43cc90710c3 0x2a9420c891f0b0e 0x17dc563859d10f2 0xe1c43186b90cbe) (w 0x274632385650a92 0x27664248aa51095 0x7240e78aef15c1 0x2464552892a9413)) (q (w 0x3ec50489d913a2 0x24e24e8c56f0aca 0x2754342812910e2 0x158c3a681cd13a2) (w 0x1b9c3f281e90ade 0xd0c48b474d8e86 0x15942b18acc90e3 0x28824e8c6850ace))) (q (q (w 0x1d324ecc419015e 0x15fc2f749d193a2 0x2af414386511413 0xa9c107841904d2) (w 0x27545158907052e 0x7a42b7856501f6 0x1c9417b83510486 0x1b7c3e887450dba)) (q (w 0x1d3402f80750e8e 0x28861a2882a8e9b 0x2c023a6c9d10e99 0x3ec02f89d906fe) (w 0x424e8c56f03d2 0x4cc539c4e5160e 0x15bc4e881cd026e 0xdfc51849d183d2))))) (q (q (q (q (w 0xdfc49549d193a2 0x1ee41ad815113a2 0x1d3612182f70e9a 0x17bc23285af0b0d) (w 0x69c2b084450882 0x3c407b81c706de 0x14c429684cb0962 0x241c4728419030a)) (q (w 0x159407d89d5123e 0x276443845618ade 0x2c09981cd13a3 0x1584342856501f6) (w 0x15bc0f486470e9a 0x73402f89d09463 0x1584342856501f6 0x15bc0f486470e9a))) (q (q (w 0x274409b8a7293a3 0x191c3a685611462 0x2a7a4e8c56f03d2 0x238c0088419015e) (w 0x27440c2806302fe 0x15842b7856501f6 0x27460f486470e9a 0x28c634285631615)) (q (w 0x7a43a6856113a2 0x1a4c468474d8c8e 0x2cc54f49d193aa 0x18c0bf82690022) (w 0x17bc14387b5030a 0x23343dac5870832 0x7a4349868f11aa 0x212c0598ada94e7)))) (q (q (q (w 0x544031817104d2 0xa1c2b083511256 0x233c34885870bde 0x241c20c891f03d2) (w 0x15942b7864714e6 0x3ec2b1874d13a2 0x4c4520826894ef 0x14b426584b10016)) (q (w 0x17bc1438a770a62 0x10641a886910b0e 0x247c4838561119e 0x191c3a689d114e6) (w 0x15bc2b2856301f6 0x2bc514474d83d2 0xf0c245846914e7 0x17bc14384450c4a))) (q (q (w 0x14b425784a70cb6 0x29de07d84190a62 0x1a642fb8a090b41 0x1ea42be88630d72) (w 0x1b9c36e87970fca 0xf1423787430e8a 0xe1c236846906be 0x280442580af0a92)) (q (w 0x18c0bf817111ca 0x106453b8151030a 0x247c4958907124e 0x90c2b7856501f6) (w 0x15f63a68ad5154e 0x1a2c48a894b0f69 0x15bc2b280fb0afa 0x1d34553859d03d2)))))))) (q (q (q (q (q (q (q (w 0x275434589368afb 0x158c3a6857d0e87 0x10642c385f48afb 0x1d3648a894b1156) (w 0x22ec3dac20f0b4d 0xcc37382b90f4e 0x1ae423687e5078a 0x212c5008387015e)) (q (w 0x5c40c1853311ca 0x14c4293818502fe 0x17cc2bf865b0bee 0x24ac48384190bea) (w 0x16743a1874d0d16 0x158c07d8aa715b2 0x196e2be856f0aca 0x14b43f285330d65))) (q (q (w 0x28a43e6817f0dce 0x11b417b80af0ca2 0x1a442d78abd119e 0x15fc2c385f70b3a) (w 0x158420c85f50be6 0x247c448892b120e 0x191c2be856501f6 0x161a2b0c56f0cb6)) (q (w 0x2c122b7c1ed0b2a 0x1a3c2b785f50832 0x3ec2be86470ac2 0x2bc0e540fb8cb6) (w 0x15f61bf86b48ac3 0x3ec4ea8a3113a1 0x1942fa40fb8ac6 0x106423645af80c6)))) (q (q (q (w 0x19041fc84948cb7 0x1842fa474d8c7e 0x106448347a780be 0x17c23e6c56513aa) (w 0x197436048638c1a 0x282601982b6926f 0x28a636384d70ab5 0x1b0a518c2630569)) (q (w 0x18343604a299452 0x29e658589d094ef 0x2bf454bc34315fd 0x1a142b18a790832) (w 0x27623e6c7cd0d26 0x2a824eccaa50152 0x125a54fc17f0382 0x17bc1e884430c1a))) (q (q (w 0x280423684690b0e 0x704483891f1122 0x1f3407d818302fe 0x70634086830aca) (w 0x159c550c34310f5 0x2a7a55eca710d0a 0x4254fc9d90306 0x11b40c1817f07ae)) (q (w 0x1a144578ac913b2 0x276643c81b70a22 0x14140a583fd0d55 0x12c41e180f101d6) (w 0x14b4511854d0d76 0x15bc0e085ef0a62 0x28ec570891f03a6 0x21e42ce864713b2))))) (q (q (q (q (w 0x3ec2b28ac715aa 0xd0455e832d0f9a 0x1a1446741c18686 0x1a4c46f49d98d0e) (w 0x2b3e4ec8acd9252 0x73445d80750545 0xdf4472818504c6 0x1b8439187570752)) (q (w 0x18bc3e387c90dce 0x24942dc8483059e 0x17dc306880f1096 0x49c0e981cf0486) (w 0x161c41685f50bde 0x248448f8891069a 0x1f3407d86910d26 0x70456c8647159e))) (q (q (w 0x220c54f88cc8eaf 0x1f342b28757119e 0x159c43247578382 0x7043ab8a710d26) (w 0x159c55e88648383 0x9a405680108eaf 0x2a8c0e3818502fe 0x7a430a8a2d00be)) (q (w 0x1a3c2b785f50bde 0x294413447c98d16 0x17d42f78a010c2a 0x161c05480af0166) (w 0x2b8434186810fe2 0x233c448891f1476 0x3ec3e681c10f92 0x3ec3ab87c9120e)))) (q (q (q (w 0x1f262b281c10f9a 0x27e43f8817f14e5 0x2244483834d105a 0xcb43498acf14e2) (w 0x7060e085650f92 0x1f2634186810b0d 0x1f3634686910b0d 0x27523f8c56314f1)) (q (w 0x193a0e0c1c1161e 0x153451e46998d32 0x14c251ec527145b 0x28be27183d3145e) (w 0x14c2539c565120d 0x2a7e0c38a79895a 0x2af60fe867d13d5 0x1d5a567c4d30cf9))) (q (q (w 0x14aa3abca710d26 0x13a2509c5551426 0x24da538c4fb0246 0x219249bc64f0bee) (w 0xe5c1884adb9542 0x14aa577caab06e2 0xf3c5164b01830e 0x1eea582c46d0a4e)) (q (w 0x2c463a48b078f96 0x2c4e12687b90bd6 0x2c5636383290d81 0x2c5e143828d0569) (w 0x2c6614182890569 0xad258dcb170d8e 0xbc1134b1d846a 0x2c7e15a82b9046a)))))) (q (q (q (q (q (w 0x60c0bf889b1609 0xf5c27381cd09c6 0x22562b188949137 0x1a9c590c0630571) (w 0x3ec44d8b0e9647 0x28bc1e1489b8eae 0x15442b2888d121a 0x226c58485270a9a)) (q (w 0x2236271875701f6 0x1b1c36083290cf9 0x148c1de889b887a 0x3ec5848423121a) (w 0x19434586850382 0xef421d889a945f 0x70407d892f084a 0x1ee244dc68b0d0a))) (q (q (w 0x83c12685a715be 0x2b7443f88870b02 0x228c441889f1156 0x28bc1eb8a570022) (w 0x1a4c0e085630aca 0x5441e2868b0d1e 0x2234032889b02fe 0x22363ab84e7039a)) (q (w 0x1d24497c2f706b9 0x1eec15a86e1116e 0x18842f2826d0c76 0x1b041bb85f70522) (w 0x13a44dd84d30d8a 0x5440e08009026e 0x3ec5198757030a 0x1594517846b0826)))) (q (q (q (w 0x19444d85230a4a 0x29b245bc88d0802 0x22dc56fc01115ba 0x1d5c032889b02fe) (w 0x13ec1a28828916f 0x221c47a8aa309d2 0x54434288b71626 0x3ec5198757030a)) (q (w 0x14942b28a2f0826 0x1004032889b0a46 0xd1441948b7911a 0x2a8c27484fb1627) (w 0x22dc592c8a312c6 0x28cc3ab86850382 0x1594517841301f6 0x19444d85230a4a))) (q (q (w 0x9342f448b7911a 0xad437088c10f76 0xd74136863b0e92 0xddc2fb82910c42) (w 0x26ec26986c50d82 0x23b455182f709d2 0x1a3c0e08581113e 0x28cc3ab818502a2)) (q (w 0x28bc235841301f6 0x226c29185250aca 0x22dc446840100ca 0x1d5c34281c1164a) (w 0x28bc20980fb1466 0x226c29185250aca 0xd7a45bc88d00ca 0x231412685e91622))))) (q (q (q (q (w 0x1884136863b056a 0x1b041bb85f70522 0x13a44dd84d30d8a 0x258445588f31546) (w 0x6140a8868b0382 0x104c07d8a330eae 0x14942b28a2f08d6 0x1004032889b0a46)) (q (w 0x1d2454448c1911a 0x1eec15a86e1116a 0x18842f2826d0c76 0x1b041bb85f70522) (w 0x13a44dd84d30d8a 0x235c4648aa30b02 0x230445b88d91106 0x1594517841308d6))) (q (q (w 0x61429185251466 0x3ec0a880651136 0x1a3c34987570382 0x274244dc401111a) (w 0x2bf455288b78ac6 0x230634987571106 0x2c3c5528a2115fd 0x230409486850aca)) (q (w 0x23163ab889b039a 0x1ce44ddc7e90f6d 0x83c1268ae30bd6 0xdd42c08a6d110e) (w 0x227c4558add104a 0x340f481eb1146 0x4a409b88c1118a 0x226c0e6810f0266)))) (q (q (q (w 0x1a3c3ab81c10802 0x139429847398d16 0x15945374825839a 0x154427d8a209137) (w 0x1594486852709d2 0xdf41ae48c188da 0x19543e886df0e8e 0x160417b88c10932)) (q (w 0x244448788e31092 0x1a3c0e080fb0aca 0x1a1457f869315fa 0x6140a8868b15e2) (w 0x5fc44d813702e2 0x2c243ab88250306 0x1ce6446873908da 0x1ea42d3858115d5))) (q (q (w 0xcb41b087450dba 0x153425385268e8f 0x149c32b86c0894f 0x129c1e185510886) (w 0x83c1268746894f 0xbdc59189211176 0x2804472803307b2 0x14b40a88183030a)) (q (w 0x248c1e287570e2a 0x247c25389270382 0x29cc234846d07de 0x195e39c80fb13aa) (w 0x9341af8b110bcd 0x17dc59185811176 0x1b04019892106ee 0x280447286910d8a))))))) (q (q (q (q (q (q (w 0x60c0c288cf099a 0x14b432b84b102a2 0x249c51685270e2a 0x3ec491891f094e) (w 0xfbc4ea87570382 0x1ce4539846d08d2 0x195e1be835e894f 0x17a43dd86e10e92)) (q (w 0x1ea6245846a8e8f 0x423e8c63b0c41 0x233c5708125023e 0x6140e6813b8276) (w 0x29cc253841b0eae 0x223639c889113aa 0x29cc20d88910275 0x1d5c39c84a713aa))) (q (q (w 0x2b1c2c08ad48277 0xddc2fb86c69137 0x1edc3a2835f0bd2 0x80c3e88b149183) (w 0xad4019821b08d6 0x93445d8b231636 0x224448f89230486 0x2c6c10d8a48918b)) (q (w 0x74c4074a219646 0xea41a682c1105a 0xca451088bb1136 0x17ac2f485f70d82) (w 0xd7c3a486e10f76 0x1b743aa81cb06ee 0x5fc00888c51182 0x29cc209841b1122)))) (q (q (q (w 0x7340a889d50a46 0x223447287570276 0x10040e087391246 0x1d1a370c0fb094e) (w 0x231437086c70bee 0x5c429180111096 0x4ec0e6815102fe 0x248c448888d11ca)) (q (w 0x129c20084130836 0x3ec39c89d514e6 0xd6a09dc7570382 0xd1446744a78dca) (w 0x71a370c9210d22 0x1b84563473983b6 0x155407887388dc3 0x4fc05180fb0a5a))) (q (q (w 0x444ea817f0a62 0x29cc0548891015e 0x1eda3a3c7570276 0x1d262f582a315d2) (w 0x3bc1b8839d0e71 0x90c1268a9511ca 0x248c2b28a2b01f6 0x440bf80a30382)) (q (w 0x29cc0548891015e 0x1ce63ab89d50276 0x226c2c0834515b1 0xd1637081c11246) (w 0x1ce41a282c10e91 0x1d409f87470802 0x159451581c11246 0x4ec53980a3101e))))) (q (q (q (q (w 0x226c3a443458eae 0x14c446784010686 0x2a5447280f7155e 0x1b9c3a983a906fa) (w 0x248c03a82a30e46 0x28ac16082970382 0x212c051880f0aca 0x5fc08f81c7039e)) (q (w 0x2a444880af0022 0x1d5c4ea813b14e6 0x16d21a2c345105a 0x81410789210b9e) (w 0x1d4c3738723054a 0x16242318a2d0752 0x14ac46783771492 0xdc41cd89e30a62))) (q (q (w 0x239418280f7155e 0xd14121824d152a 0x44407817f0582 0xa5c05480af0146) (w 0x29cc491891f1122 0x3ec2b289d51456 0x4ec03a87570382 0x71c05181da868b)) (q (w 0xe74498890f153a 0x158c2b28a5706e2 0x4ec07d893f11da 0x1d5c09980070d1e) (w 0x4fc1a18ac88b13 0x4ec0db80a303b6 0x71c2b285630d0a 0x16d63ab83450266)))) (q (q (q (w 0x3dc2da8a911611 0x3ec5568371073a 0x3c00582970382 0x23c454084e88b6b) (w 0x14ac1628463145a 0x23ac55b84ad0a62 0x3ec2da88e711c6 0x1d5c099813b036e)) (q (w 0x15942b182bb068a 0x5fc52b88e6858b 0x1c3ab8563058a 0x4ec03a820f054a) (w 0x76a162c3450b12 0xe744e881c7153a 0x28c2b18a5b06e2 0xb1446a8afd1192))) (q (q (w 0x3ec003800f0266 0xd14349813b0eae 0x2bf40548a98858b 0x1a4c57745b59106) (w 0x159447145cf8d16 0x4402e80a90b9e 0x4ec3ab81c101f6 0x1b9e0c283748dc3)) (q (w 0x1d5c0f58895110e 0x2bc2b18a248e47 0x238a39ccb09089a 0x1d5c3708565015e) (w 0x173a370c7230276 0x3ec39c86e1030a 0x1c8c09d87570382 0x2b241a188d48b9f)))))) (q (q (q (q (q (w 0x28c0ed813f153a 0x14ac21d8423089a 0x6dc0e085110a62 0x2c34286930276) (w 0x1d5c1a28133038e 0x3dc1ce87f10dc3 0x70407d8aab06e2 0x173c39186850276)) (q (w 0x1792391c345052e 0x100431e87398bee 0x12b4298845f11e2 0x239c47185b70b72) (w 0x158c2b285810b46 0x232447988f5041e 0x1a14349813b0e46 0x1b743db85890d16))) (q (q (w 0x1c9c36f87ab0e4a 0xd1414b85cf058a 0x5f42b188e6858b 0x173c162858982fe) (w 0xa5c1a28757049a 0x2a7458945cf8486 0x2a4057801102fe 0x158c2b289331222)) (q (w 0x228c4a188d912c6 0x4ec3ab81c10b9e 0x173e1a286850d26 0x1b8236fc2bb0c85) (w 0x3ec003800f1426 0x24c2370c345095a 0x1b8458747278ac6 0x158c3a146e1868a)))) (q (q (q (w 0x1c9436e87450f72 0x5fc39388b70f9e 0x1d43ab86e102a2 0x173c1a2868f0276) (w 0xb1439188ee8b9f 0x1d5c2e785890382 0x162626b86c6858b 0xa0c4f58287157a)) (q (w 0x3c162826b03fe 0x1a140e080fb0016 0xb1614b83450d16 0x1a1400880af152d) (w 0x1d5c09d86930b6a 0x1d5c0548a968b9f 0x22ba36ec6850276 0x16d436e85cf0686))) (q (q (w 0x1a4c09d8757058a 0x1dfa162c3450d0a 0x173e3af85b58fc2 0x71c54e8a1303b5) (w 0x22fc551817f095a 0x2cc051887f14da 0x22e445e8a55015e 0xd1416285630aca)) (q (w 0x1d5c0db81c101f6 0x197c48c40fb8276 0x70620c85308277 0x2ab2162c0af13a5) (w 0x20621a2c37503d2 0xb0c36ec8c30582 0x201c36e46e1852e 0x1c8e2fc86b88dbb))))) (q (q (q (q (w 0x732392c24306e9 0x12ac29847278a4a 0x1d0e2fc86328957 0x11b23a3c7df0f55) (w 0x174234474987aa 0x1dfe05984688eaf 0x7323d5c3cf08c9 0x7f417447b782fe)) (q (w 0x190411e85da8f73 0x7dc17247bb8c7a 0x24dc2f242e585ce 0x1f3e58385e885cf) (w 0x18ca3efc0b308d9 0x2ac43af47f18f8e 0x2aca3afc3b70006 0x42403c2ed05ea))) (q (q (w 0xfe41e141f183e2 0x220e04a81c890ff 0xdd2443ca0b120d 0x134c360430b8616) (w 0x246c0ad884a911b 0x22564c985769123 0x15762ae83bd0abd 0x11922afc4830af5)) (q (w 0x1f440448b78832 0x10dc13f89b29173 0x1ae41a4834b098e 0x1f940ca81970d6e) (w 0x10ec29544378df6 0x1fa438144c78a62 0x22f64d485768df7 0x146445fca5f0fe5)))) (q (q (q (w 0x1a3c2c348c18d96 0x101c3af45878d16 0x56421b44038806 0xa4436044078722) (w 0x149c0328422886f 0x196433e48c38a56 0xd5c32a48c5864a 0x197435048f38bd6)) (q (w 0x17e42f249378b6e 0x27462e686429327 0x14744c386fb0f15 0x56428e46fb82ca) (w 0xca41b6478b880a 0x26642bd49d3864a 0x278e0ab81ba9333 0xae24f5c5390a39))) (q (q (w 0x1943ab4a0b963a 0x1fce3f986ca8eaf 0x284e28d8a150aed 0x17ba4cec99d0f1d) (w 0x74c0e54a218c26 0x16ec23f862e944b 0x2540e981c29457 0x1fde3fb86ca945f)) (q (w 0x6ea3bcc7790f96 0xddc1b847cb933e 0x296e03f89a094ab 0x18ba4ccc9990375) (w 0x11cc2bd4a6d88ea 0x2a2629988bc94e7 0x261a54ac2350449 0x152445e4987933e))))))))) (q (q (q (q (q (q (q (q (w 0x2a5e3f487f2933f 0x2a6635987e78fce 0xeda54ec5391179 0x2a40e647698ed2) (w 0x2a964fa86b29547 0x1b2c1b086e50ff5 0x1cfe3ae873e9557 0x1d76234802d08c9)) (q (w 0x18ca556c46507ba 0x26f43654aaf88ea 0x2ac62dc85a0937b 0x1d123b1c763076d) (w 0x2a5e1af8745952e 0x147255bc16506c1 0x1d9c1db4abd82ca 0x2b262b586ca8ecf))) (q (q (w 0x1a82571c27b0c11 0x8b42e5479b8f36 0xeda116c5a10b4e 0x1e7c3c745cf8b9e) (w 0x2ba60c485308f1f 0x10823a2c74506b9 0x2bae2f885ef00ce 0x14e456489a70af1)) (q (w 0x2b264d48578934f 0x22fe36588bf0a35 0x27a2577c07f0379 0x166c33e49e9846e) (w 0x19fe2cd867e8cfb 0x9a2188c1eb0621 0x7a4136426983d2 0x9ae0f4826a84db)))) (q (q (q (w 0x19ea113c1e7044d 0x1664310467b8b36 0x17662cb85d88c43 0x18922ebc5970bad) (w 0x166430f46258b32 0x176e2cb85da8c3f 0x1f22567c59b159d 0x7b43e647c983da)) (q (w 0x23162cd88c48f9b 0x9522c3c1ed0b0d 0x163c2e3425583c2 0x19ae2c9866a8b8f) (w 0x10421e6c3ab0799 0xeb42074411875a 0x10361d6840c881f 0x172212bc1e104ad))) (q (q (w 0x163c2e545c98b1e 0x19b62c9866c8b97 0xbf2334c5930cd1 0x77c10a42fd83c6) (w 0x182e2c8860a842b 0x1282303c5910c0d 0x78412944a1875e 0x85e0ef821684a7)) (q (w 0x160a1e5c3ab0795 0x7942c2458383ca 0x1f462cc87d08b0b 0x2c7a4f5c56313d5) (w 0x159c4eb4add95ba 0xbfe0f182fe93af 0x2772383c8ad0e0d 0x78455a49d593aa))))) (q (q (q (q (w 0xeb61d6840293bb 0x2662201c5631539 0x158c50949998ace 0x269e2b389a69427) (w 0xa36bc6d70005 0x1b4400146d98db2 0x1b4e36980028da3 0x7ba001c6d50005)) (q (w 0x1c340f746d58e16 0x1c3638781ee8e17 0x7ba387c71103dd 0x1d841db41ef8e26) (w 0xede3b283b68e23 0x1bf2365c7fb0d95 0x1e7c37f46fd8fd2 0x1c4e3f087a28dff))) (q (q (w 0x1baa3b0c7e10ed5 0x1f8437a46eb8fc2 0x1c5e3f087168deb 0x1dc238dc7e10e35) (w 0x1f8c36847658fc6 0x1c2e3f1870a8da3 0x1b4a388c7e30e21 0x1f6438646d38fb2)) (q (w 0x1d8e3ec87628e1b 0xa3b5c7c50ef9 0x1f1438740038f8a 0xede3e283b68e1f) (w 0x1be2378c7950de1 0x1e543c146f98f2a 0x1df63ca87868ee3 0x1d9a36bc7950dad)))) (q (q (q (w 0x1d4437447678f2a 0x1c863a887208dd3 0x1b6239bc7510e6d 0x79c00846d98ea2) (w 0x7d60fa801083cf 0x420f6c1ed0021 0x7a400841dd83ba 0x7ae0f5801083d3)) (q (w 0x420f9c1f30021 0x226400847519112 0x1e1e44f80108f07 0x423cac8ab0021) (w 0x2104008479f914e 0x1f1645780108f47 0x423ecc8a30021 0x241014011900a))) (q (q (w 0x3600682028013 0x160a007c00f0405 0xec42c242038762 0x80e2c682028b07) (w 0x23122c1c58d0b05 0x110c3e84585899a 0x1bee2b586fa8fa3 0xa340fb85db0c85)) (q (w 0x1f8e3dd87e18c46 0x28fc31883a70d69 0x1fa63fb87f31506 0x1fee006800903d5) (w 0x26ca402c4450c81 0x18c135484187ce 0x226614183a49113 0x227e00580f50689)))))) (q (q (q (q (q (w 0x2ab2451c9bd0c65 0x185c3dd48a78826 0x119403084249157 0xa3431148af88d6) (w 0x1882462c63d0c86 0x1b6a54ec6c50522 0x26f43174ab5871e 0x1de63bc8456937b)) (q (w 0x63a578c05f04d5 0x9244d94afd800e 0x2c262fc88a295ff 0x544587c4990a55) (w 0x1ec1e484589623 0xeb624f83ac80f7 0x1902589c7e70d6d 0x177c3594b1d8bee))) (q (q (w 0x177e51f85190c9e 0x18400283dd08d5 0x2ab4591c425163f 0x2c9e32586b6964b) (w 0x1fba594c4cd0d89 0xa1c3124b2b86ee 0x2cbe2f785f5165b 0x2baa598c02b03cd)) (q (w 0x1d9c3e04b338c1a 0x72a59ac27d0c0e 0x6142964b378136 0x2cee09a81ca9673) (w 0x2cf630286031365 0x1b0259fc5f90c5d 0x2d063398a9d953a 0x2d0e20081510a59)))) (q (q (q (w 0x2cba5a2c6730d81 0xdfc3f74b478832 0x56429f851a9693 0x2d3619486c69697) (w 0x42a5a7c3290cf9 0x2d460da81b101ce 0x1b1a460c4051181 0x17ba5a7c6c1169e)) (q (w 0x9d43054b538876 0x6c1e64b558bca 0x1a8411985c6879b 0x155c2ac83c28b8f) (w 0x2d5e23a85788aaf 0x22325acc6db0f85 0x1a4c57c488d89a2 0x2d6e2fc86b295f3))) (q (q (w 0x1eea5aec7bf0c0d 0x2be44634b5f8d1e 0xfbc31e48c79176 0xfe431f4af987e6) (w 0xf3422a4b618c82 0xc7433543cd88ae 0x10f4211466b8d42 0x2d9619882fc96c7)) (q (w 0x2d9e38887af0b8d 0x1e463b187910a95 0x194432780e30941 0x183c20b85ee96d3) (w 0x18d421a8ae296d7 0x1792571c5b90c5e 0x1eca5b6c4350856 0x27d42bb4b6f8db6))))) (q (q (q (q (w 0x173c5b449f58d6e 0x2d6e32f8b5a8b9f 0x2dc61ba839b04d5 0x1966362865906dd) (w 0xc425b9c17b06dd 0x2dde1b88b758642 0x28440dd4b7986ea 0xfdc1fd89ee9423)) (q (w 0x2df60bb837096f7 0x3d42584b7f84ce 0x17dc3224b818a5a 0x2e1634e86b69707) (w 0x227a203c53f080d 0x16dc5c1489f81ee 0x2e1e211852c9707 0x230c258800b01ea))) (q (q (w 0x53c072810c9713 0x153c1e140e5829a 0x11145964b8b8aa6 0x952596c5ef0bea) (w 0x22ea5c6c70d0e3a 0x1792463c8c70d0a 0x13742944b8f8d5e 0x126420082e689bb)) (q (w 0x17ba173c52b0a5a 0x17441e145298c1e 0x13f427c83c29723 0x141428183c289fb) (w 0x1344220897a8a07 0x2e065c085269727 0x2da25cac37f0751 0x8b6116844f171e)))) (q (q (q (w 0x1b12510c4171441 0xc425c7c675072e 0x2e5e1b6837101e6 0x94a5ccc4011701) (w 0x193a5cdc6d50e36 0x1b1a5cec7f51516 0xfc0a64b9f8742 0xeb624d83ac9743)) (q (w 0x1b0a5d1c37f1129 0x10f42934ba58bee 0x11041e14ba7888a 0x2cfe23a8b3e9753) (w 0x2e025d5c6190d85 0x2eb65a38b2d077a 0x2ebe23283f11559 0x2e025d8c4c91371))) (q (q (w 0xa1c1344bb38826 0x2ede2c085a0976b 0xb46168870b0e5d 0x1cbe26b84cd1371) (w 0x2eca4dccb410785 0x2d141e14b41877a 0x11bc5644b45945a 0x2eb620c8bac9767)) (q (w 0xf7401880270295 0x2eee5c5852c9773 0x2ec25dec05f08d1 0x16143644bb189a2) (w 0x14a620a8528977f 0x156a5e0c7110ed9 0xb3436d4bc38776 0x82c2d14bc58592))))))) (q (q (q (q (q (q (w 0xc5417f4bc78b82 0x2f26200846885ff 0x2f2e3b387d50cd1 0x12be25781870a61) (w 0x18f24c6c4151319 0x121c2b84bcd887a 0x1eae24587aa8ae3 0x18345bd888d0785)) (q (w 0xee41de8506911b 0x1f8621e87e096f7 0x1eea5e6cbcd1189 0x1ccc17e47e18fc2) (w 0x2f463b387d4979f 0x2d9e35083e916cd 0x17aa5e9c4a90a55 0x1f6c3504bd584a2))) (q (q (w 0x1e6e3cd857a97af 0x2f661de8617169d 0x1b6a5edc4430785 0xef43104bdd8692) (w 0x2f860b581c497bf 0xd7a5f1c131038d 0x1cdc3b44be5942e 0x19c43624be785fa)) (q (w 0x18de31b86c097d3 0x2fae1e184450c79 0x185c31e86a90d81 0x2fbe07b84b097db) (w 0x146a5f8c43f00e1 0xe744214bf382b6 0x2fd629c853b11c2 0xdc25d1c5391745)))) (q (q (q (w 0x130c18d4bf784c2 0x65411782790866 0x5ac51a4195832e 0x10ce1be87ee8637) (w 0xdd2261c129104d 0x13d42614bf984c6 0xad2261c8df119e 0x171459e4bfb8486)) (q (w 0x5b418d45c58b86 0x2ff613383748637 0x1ae25ffc133119d 0x58436c4c0184f6) (w 0xc7435b4c0382ba 0xafc36a4c058716 0x58c36b4c07857a 0x10c43054c0982be))) (q (q (w 0xaf415f81ee9817 0xdc41908374981b 0x3c0068a34981f 0x11dc4044c1191aa) (w 0x30561a586da9827 0x304260bc17b06e1 0x27415b4c118012 0x306e13183709833)) (q (w 0x11b260ec2d50569 0x89c15c4c1f8156 0xc843624c219416 0x309601982b89847) (w 0x309e29680f50a4d 0x2a34614c0b308d5 0x6040be8a34951b 0x17c421e84209857))))) (q (q (q (q (w 0xeec2864c2d8bea 0x2f44335450b8a16 0xe7432c852a8a1b 0x304232cc55502f6) (w 0x5cc0d7466b91aa 0x304634788ce97a3 0x13d4617c9d911bd 0x40e0818bd09863)) (q (w 0xfcc55686850bb5 0x16cc1134bd18b56 0x6c407381b49867 0x30de11c8226986b) (w 0x30e604f80991469 0xdb210ec21d0561 0x1902079c37101e6 0x2846094c3b8512))) (q (q (w 0x6f2502c8b5140a 0x11aa609c1590ad6 0x14aa61ec3d7013e 0x17dc2f34c3f945a) (w 0x310e19283109883 0x29f23b9c70d0ee5 0xa8a622c1f705aa 0x10e424a4c478e5a)) (q (w 0x1ede09987b6892b 0x7aa624c3210749 0x132c5d44c4b81de 0x9b25d4c5310a5a) (w 0x1a9c610822703ee 0x1ad2626cc2100c6 0x9cc5594c4f8c02 0x314e1308b7898a3)))) (q (q (q (w 0x31560f481e70571 0x11a41ea80671841 0x4dc0e54c5788d6 0x316e1be83a898b3) (w 0x17ba59dc0af1675 0x71a5dac5f5176a 0x15544254c5d8266 0xfbc5d44c5f86fa)) (q (w 0x7221f7c46d08d2 0x8245594c618306 0x16043274c638422 0x319e38d86d498cb) (w 0xeae1d58bc10795 0x125a5e0c5b70b45 0x2aec3294c698882 0x31b639682a098d7))) (q (q (w 0x2aca637c3250d85 0x17aa638c3b10b1a 0xbdc1ad4c738802 0x31de148862498eb) (w 0x14b263cc2c11729 0x280263dc1710aaa 0xdba63ec1350262 0x132c2964b7196e2)) (q (w 0x2f22574cae90962 0x132c2584bc988de 0x3206160880e98ff 0x30fa3d4c3d10f51) (w 0x15361dd854d1652 0xf72594c2050541 0xe0c1ad4c838916 0xb0440842ed85da)))))) (q (q (q (q (q (w 0x32162c089328707 0xae2643c16d0391 0x16043284c898b66 0x32362e8863c9917) (w 0x323e2f8843d0be9 0x2006040808f1001 0x2004434807d1019 0x1ca639482a69003)) (q (w 0x215a648c08f1341 0x2122649c96b133e 0x3256471886902ae 0x23c443b815710ad) (w 0x32662a48576992f 0x115a64dc6110be1 0x31dc1b84c9d88ea 0x1b2a63bcc8f0be2))) (q (q (w 0x327e1bf84a7894e 0x328612986d70e3d 0x252c00680090f29 0x49405681ca9947) (w 0x329e0bf8a4e994b 0xac2654c64111b5 0x3400481e903ce 0xac402e8b309957)) (q (w 0x1b1c4704b31856a 0x2cc2656c5330a7e 0x3c6554caf81e6 0x32be65783709957) (w 0x148629084cb0965 0x1b1c36184d70cf9 0x190c22186229963 0x5f40e64cb38c7e)))) (q (q (q (w 0x3dc2984cb5823e 0x32e60e98b36996f 0x19f265dc39b172d 0x186462245898b12) (w 0x96c30a85f0997b 0x32fe05681cc8c2b 0x330612c8b1906e1 0x244a2c4c5890cf5)) (q (w 0x217233dc4770906 0x2082661c5390a76 0x18fa410c85b09ea 0x101422a4cc58c1a) (w 0x33262028456998f 0x1fea62ec16b18b9 0x332e4a1881705a6 0x1eda65fc137197d))) (q (q (w 0x32fc0f484ad1526 0x1ede1318261030a 0xdba549c18506e1 0x2dc0e64ccd8622) (w 0x21342a4893a999f 0x4ec48a484d9986 0x207c32f881a922b 0x334602f83709987)) (q (w 0x235a337c66f0d85 0x1842554cd38b02 0x335e222862099ab 0x30b266cc39706d9) (w 0x98c2fa4cdb84c6 0x1b0c66b86c499bb 0x306610d8c1899af 0xb5c10d809d055d))))) (q (q (q (q (w 0xa401782b699bf 0x1104516855a99c3 0x326a671c4d70aae 0x3c2b78ce584b6) (w 0x2102181c30d0606 0x9dc1178319085e 0x18c435a86b30c5e 0x21062dc8630861b)) (q (w 0xe7460b4ce78586 0xc5406d8b64982f 0xfb400a803696cb 0x11dc05d857b08b2) (w 0x18345a68a76802b 0x1b0c67186c6806f 0xfb62e6863e8177 0x1de62b484050ef1))) (q (q (w 0x1b0a5a6c0750569 0x21aa671c675072e 0x3ec45e4ce98d0a 0x33b630686c299d7) (w 0xf0a677c4050a39 0x5ec29544938926 0x26f62fc89bc99e3 0x179a5d1c0fb1745)) (q (w 0x14e44364cf3849a 0x33de29986c699eb 0x1fda67cc41908d1 0x20b24dac581136a) (w 0x20b267dc8270d26 0x13d44114cfd89ea 0x33f667e89289047 0xac267fc6931401)))) (q (q (q (w 0x1a4c4354d0180be 0x315e0558c569a07 0xada680cd01056d 0x25fa682c23d0472) (w 0x32ca683c3b9084a 0xb3c4514d098ba6 0x236c23a88cc9147 0x343602d80729a17)) (q (w 0x2332687c105029d 0x20c36c4d11811e 0x19e41e14d138ed2 0x28361be8a0c9a2b) (w 0x28d268bc5031a1d 0x1f2268cc11f024a 0x16543e647c98b2a 0x161e2ca85868f9b))) (q (q (w 0x14823e8c28d0fa1 0x16c5f840f581ea 0x4e609c8c7c8a43 0x34625f8c0331865) (w 0x15ac55e4c33824e 0x2ffe0988bfe957b 0x1fea081c3950205 0x122c64647fb801e)) (q (w 0x32e60928cb898fb 0x307265ec1ff1979 0x15a43c5425b84b6 0x15ae2b58b4a8f17) (w 0x1fe2577c56d15dd 0x7946384b4b8ace 0x2d7e3428b5e98e3 0x315a5e5c5931795)))))))) (q (q (q (q (q (q (q (w 0x7846504c57800a 0x15361e0854c9943 0x345a684c1f71a11 0xee44534d178402) (w 0x2cf62c88b3c914f 0x318a2e2c58f0b89 0x159400a4c6383be 0x32762b28c9c802b)) (q (w 0x31125abc56516ad 0x2c6294c4583fe 0x23062b488c098a7 0x1882546c0b31519) (w 0x1bbc0494d19850e 0x148c21246ef8da6 0x1c0c54d1b80ca 0x14cc295418b800a))) (q (q (w 0x347e13e89b29a3b 0x168a690c5b911b5 0x1457e4d238b02 0x349620c83ee95fb) (w 0x30da693c5fb1365 0x8522d6c0330b5a 0x11dc40f4d298042 0x11dc4244d2b9232)) (q (w 0xa1c1364d2d8ffe 0x34c62f680671a5f 0x34be1588d011a5d 0x1f7a699c3b90c45) (w 0x18fa641c77f1906 0x89269ac5970b32 0x176a69bc1f90d22 0x19c3674d339a66)))) (q (q (q (w 0x34ee03082b49a73 0x9a269ec127038d 0x17c469fc5ef00ce 0x350e5b785c89a83) (w 0x31526a2c0af0f51 0x72c6a3c131026a 0x352e20c86a69a93 0x352615582651a91)) (q (w 0x18962f88c8f0c49 0x1f126a6c00f18a9 0x253c004800d001e 0x1420e86ce9a9f) (w 0x249c32f892a9aa3 0x355620285ea9aa7 0x40407c84c90295 0x355e1318cae8203))) (q (q (w 0x1ca022c3fd0089 0x86419d43fd8892 0x356e076836e9ab3 0x162630c85891755) (w 0x253c4a5865f12a5 0x287432f8ca29757 0x24006800f0f8a 0x3c0f64bab9756)) (q (w 0x35762ca8009001a 0x259a6afc3010ff5 0x2e6a6b0c96b0cbe 0x7840298d6384e6) (w 0x1d3e387874e80a7 0x28260588a0908d9 0x6326b2c65f11bd 0x359e079837100ca))))) (q (q (q (q (w 0x32de0c38cb706dd 0x5560aa81530db1 0x1c8a6b4c17b0a59 0xb6c15a4d6b8722) (w 0xdc41cc8d5e9adb 0x27415c4d6f86ea 0x35ce5e287689ae3 0x16162c280f50d89)) (q (w 0x335c6588bdf0cf9 0x35d62918d6697bf 0x270a6bbc30906d9 0xa346584d798f4e) (w 0xa342f84d7b97be 0x34cc6594d7d8c4a 0x1f9e3f387ea9a67 0xdba6bfc1871661))) (q (q (w 0x19c2554d81872e 0x10dc36244ab80c6 0x3c00481e8886f 0x340048a6e9b07) (w 0x2332486c90d001e 0x24c26c2c90f041e 0x4544164d878b02 0x232412688d89b13)) (q (w 0x1e8c29d8a1a9b17 0x6bc02b80709437 0x9b415a4057836a 0x233a6c6c0050056) (w 0x33244664d899b12 0x243c34cc991b2 0x363e49f800d001e 0x2732651c00f1945)))) (q (q (q (w 0x219c08a807d041e 0x20a6414880b11da 0x1cae151872b08ad 0x36462fb84010bd1) (w 0x256a636cc6d0d95 0x190a6c9c8df041e 0x23c4cd4d95891e 0x12c628499b96ae)) (q (w 0xea26cbc2a50542 0xbd419b4d998586 0x13c12a4d9b81b2 0x7a212ac35b06ba) (w 0x1b126cec123025a 0x24ac48d884b0aaa 0x236410789549b3f 0x14726d0c2a513b6))) (q (q (w 0x86c15b4be597ca 0x369603e886a9b47 0x181a6d3c0fb1345 0x15043b346078f82) (w 0x2ad61c58ab49b53 0x36ae0e4816d1401 0x18d4318847b1a3d 0x36b61318c169a3f)) (q (w 0x1da423d8ae30af1 0x1d9a6d7c4ed09e2 0x32ba6d8c4ed09e2 0x17ec6d84db38522) (w 0x1fdc541862f1356 0x36d602582569b63 0x36de2a285410ed1 0xa926dcc41f0be9)))))) (q (q (q (q (q (w 0x29ca6dac2a11b6a 0x15146d44a7389e2 0x36ee16188ba9b53 0x85a6dec3e90d41) (w 0x36fe15082a30032 0x1a826e0c30506dd 0x370e68f84ed0cc2 0xea41bd83791829)) (q (w 0x5cc5004dc58586 0x293e0b58a4e9b8f 0x372636a87171b7d 0x22f46df84c5132d) (w 0x1b5439684ed0e2e 0x37141bd86cb0ed2 0xd2c1a483a9049a 0x371624c864e9b7f))) (q (q (w 0x203c6e5c0a519f1 0x11bc23a8483120e 0x373e1a58b3c9b9b 0x31ca6e8c07508d5) (w 0x2840e44c738486 0x2ac469485a29ba7 0x10d43044d298b72 0x375658385e68c13)) (q (w 0x309a6ebc0ab0569 0x13c459e4dd98832 0x90c5944ddb89da 0x377e05886a69bbb) (w 0x3786058821f056d 0x268c3f28b851179 0x29cc36d8db7170b 0x378e4d187970692)))) (q (q (q (w 0x1d72441c16d1105 0x31cc2964de58832 0x106c2344c7386ea 0x28ea6f4c0991bcf) (w 0x5843664deb8d02 0x37be07d8c9e9bdb 0x373648d8dcd1355 0x1fda5aec70d16b9)) (q (w 0x29226f8c5f91baa 0x17ca6f9c2d905aa 0x1c7412a4df5882a 0x1b945a482710e1a) (w 0x247407d86cb193e 0xcfc19e837f111e 0x233c49382f7052e 0x37de3418a3a8e1b))) (q (q (w 0x1282386cdeb0e19 0x195438786650f02 0x9240ae81650ca2 0x1fcc64f87451576) (w 0xcfc19e80fb06fe 0x223c48e89210b02 0x233c49382f710d6 0x23943868deb1bee)) (q (w 0x1d1419887ca8ccb 0x29940b287448e1b 0x27f2532c86b1236 0x27f60a88891039e) (w 0x320c2f7863b1411 0x2826059841919f2 0x2f826fcc0631401 0x3ec3a24be1823e))))) (q (q (q (q (w 0x27f622689fd1bf7 0xaec2fa8d3b1859 0x221c64f8b490486 0x2eb24fec37f13fa) (w 0x2b22504c56f1412 0x73c425854908ee 0x203c5008ca701f6 0x241c05080ad014e)) (q (w 0x90c15d82b4985b 0x3ec69dcc9f1692 0x2824616cc2d1bfb 0x27f62b786ad13fa) (w 0x1b32504c0b31bf9 0x1d422d86d50792 0x283c0b381690492 0x1fdc3a28c9f1a76))) (q (q (w 0x28244838887080a 0x223c48e88fb1236 0x248c49088e506fe 0x221c5048c2c910f) (w 0xcfc49382f713fa 0x23941a0882d067a 0x11dc4074887919e 0x28261a18ac693fb)) (q (w 0x37ac4438c2d8b3a 0x37e2332c665119e 0x221e07682b519c2 0x178635c85e10a39) (w 0x6f41af807517f5 0x26aa69dc7090dca 0x1b326fcc0fb19fa 0xe845244dfd8232)))) (q (q (q (w 0x120c3194dff873e 0x53c07e813c9c03 0x2ecc3214e03829a 0x11ec6b94bb3986e) (w 0x381e07d84329c0b 0x28b269dcd3b0d95 0xac61b4e0996c2 0x37fc5f48a48986f)) (q (w 0x2fce29d8bf297d3 0xaec705c0fb0fdd 0x383e25e866c9c1b 0x45c08c804b0d99) (w 0x5944c489d71556 0x203c24188a29c23 0x292416c82d7124a 0x19d436385f7051a))) (q (q (w 0xcfc36a8e111b3e 0x2d2c1a186e31252 0x223c48e88fb01f6 0x233c49382f71256) (w 0xde41bd83770326 0xcda451ce0d10d6 0x248436682130232 0x90c138821d0daa)) (q (w 0xcf40ae816106b6 0x1fbc3a28a190e7e 0x247447d87f30d96 0x8a449382f7111e) (w 0x84c6ff86c48427 0x54458786528427 0x29943f987451576 0x1974467892705ee))))))) (q (q (q (q (q (q (w 0x228c07d886b0426 0x239446786651256 0x90c5a689d68427 0x5943fc8aab0dc6) (w 0x17b40ba8b30843b 0x87448d85270a56 0x28ec34b889b1246 0x2aec32886530932)) (q (w 0x1b1432e86c70fe6 0xddc467892705ee 0x84c47286651256 0x199447280fb1146) (w 0x1fca109cdeb10d6 0x55c6fd421d81f6 0x233c49382f710d6 0x37ac109884b06fa))) (q (q (w 0x2bb4472421391ca 0x10a43af48a3919e 0x45c08c804d0972 0x2af428d85770af2) (w 0x1e3c3ce898913ae 0x5941ae874b0dc6 0x15542ab891b07be 0x247c48e88fb01f6)) (q (w 0x2626299886b111e 0x1b32532c1571551 0x6f408b81190092 0x9e436a815713c6) (w 0x1d2c37f86e3032e 0xea419f833d06ba 0x233c447891d11f6 0x212c53281570a66)))) (q (q (q (w 0x3ec43588cf1312 0xd8450b8abc8093 0x464366804b009a 0x5940dd81bd022e) (w 0x15dc24d84f684f3 0x1c0452f87970a36 0x1a0449382790e06 0xcfc36a81ef0efa)) (q (w 0x247447d8a3b0686 0xf7c09f88cf111e 0x15542ab891b02ca 0xdec1be83791096) (w 0x14cc435891f0092 0x228c1098ae101f6 0x199449588cf11ca 0xb4c16b8be88093))) (q (q (w 0x9e607d86ca8427 0x71c0e4811f1405 0x2f846528daa823f 0x1df644381c88e07) (w 0x47c053816b1401 0x1c0e0e78ca50e06 0x1df40e548878092 0x233c4438ae08efb)) (q (w 0x228e26986c4910f 0x195438d889b04a9 0xd0c19e84990daa 0x2aec0a888910a56) (w 0x1d1416582c70dca 0xbdc3f786cb0fe6 0x3ec4078deb124e 0x233c447891d03a6))))) (q (q (q (q (w 0x212c1be8049052e 0x233c57088e5110e 0x47c0a88dfa84ab 0x249c17b8ae1194a) (w 0x12446782551bd6 0x2394443884b06fa 0x95617b8744823f 0x30a457c85ab0f75)) (q (w 0x11bc23b863d120e 0x16ae48f80fb141a 0x1e84372892f15ad 0x28b407d88910af2) (w 0x247c3208b6108de 0x28415a48918a66 0xd6c40789898486 0x1b2c3f786e5059e))) (q (q (w 0x1a9a4f1cad105ee 0x2fc430682b900ce 0x2cc332892b0b56 0x3ec5068477120e) (w 0x12408f853311ca 0x2b441218c748b57 0x11a45f885ab0572 0x11dc48380b31852)) (q (w 0x233c16d82d9101e 0x3ec506846f0092 0x1d4c4d6811f0a66 0x221c425837d0752) (w 0x63a2d5c2bb11ca 0x72407685230eae 0x2b824d6c4690396 0x241c05089ad03a6)))) (q (q (q (w 0x24942418475101e 0x3ec506846f0b56 0x47c2998049119e 0xaec47288871096) (w 0x34bc6c68bb28b57 0x1a0c448860d0c32 0x24ac46789e3124a 0x47c29980490cca)) (q (w 0x28ec2d588e506fa 0x126443884b01f6 0x47e4bf8c6908d1 0x6fa2d5c53b1591) (w 0x58436680890232 0x1c3460386e302ba 0x199619e87ef1696 0x1992386c2c31691))) (q (q (w 0x223c48e88fb01f6 0x24ac1bf88bb119e 0x199602488e510d6 0x17442358cb907b9) (w 0x365424780a3105a 0x31e415d880f0682 0x221e365875b1692 0x2d2444382c31249)) (q (w 0x224623985ca910f 0x46c00f85a508b2 0x327c19b8d9b0536 0x1a0449382f7125e) (w 0x301c36d86f50f66 0xafc15e833d0682 0xdfc447891d1692 0x1dec1078697036e)))))) (q (q (q (q (q (w 0x1b2c372873f0ff2 0x2d2416187f50e8e 0x46e4908887120e 0x168c2d383e50b95) (w 0xbd46cd8744910f 0x2b1217ac6cb0e7e 0x28ec495811b0b3a 0x22ec46788e501f6)) (q (w 0xf0a08dc6650092 0x19963208a81088a 0x37b24d6c457120d 0x280e36a89e382ba) (w 0x129a506c1171bf9 0x331449244a7849a 0x169415d82c30b6e 0x1b5c00b801f054a))) (q (q (w 0x248c125824503de 0xbdc253835b066e 0xcfc19e8681124e 0x2864396873f0e8e) (w 0x1fcc36587f505ea 0x3ec447891d11f6 0x239451d88cf041e 0xbd608d80491176)) (q (w 0x195250bc6730ae1 0x80c532c6511c1e 0x1b5436d87130fae 0xd6c122833f067a) (w 0x129c3f98a191576 0x2474340892705ee 0x22ec46788e5111e 0x3ec08d86ad0092)))) (q (q (q (w 0xbd617a8a3b0d2e 0x367c26084c51425 0x374329865d0cda 0x92c1aa80170dae) (w 0x1b6c15082a50fae 0xcdc19f83a703de 0x1cfc340892705ee 0x1fcc3658abb0e5a)) (q (w 0x223c48e88fb041e 0xdec1bb80fb0d5a 0x2b1434b837d06f2 0x233c47282f51476) (w 0x12608d80491176 0x7bc10186630ca1 0x20c36b411b8f4a 0x91415042f58112))) (q (q (w 0x19b63068640848b 0x1992509cd8910d5 0x1a34024466589a2 0x28bc04d8a009553) (w 0x18c1f741c38386 0x3032517c5f50f4e 0x36f44d54aed9b52 0x9ec36d8db709e2)) (q (w 0x2d243ed87e50d6a 0x23ec1bf87e71346 0x239407d888f123a 0x2aa46a989271252) (w 0x24ac494834b0692 0x2f862e98a489767 0x13de388878509ed 0x1c46140828d0be5))))) (q (q (q (w 0x1904321861b1721 0x124e24884928c37 0x9341ad461b8c36 0xb7c16e8a488f0b) (w 0xd6c06f82fe9723 0x11cc22a42ff86be 0x1dd43b48411078e 0x115605984948823)) (q (w 0x125602486871765 0x43c1bb8c6f0675 0xdc29986fb17ca 0x12416c82a91492) (w 0x23940b282430c1a 0x2ece1a6882c8df7 0x1e408e4be99252 0x19543e581bd01ba))) (q (q (w 0x31a62f3835306aa 0x6fc0de801f13c5 0xad42e080750daa 0x90c12489b50b46) (w 0x17dc69785e7040a 0x1c240fc831314fa 0x1d1c3f989bb0d96 0x246a637c5810fea)) (w 0x1bec3f7803718be 0x1bee47282bb1be6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,58492806812863091455832302524985122830),(27,1139543212648267957),(34,1049431082355728518),(36,14362820790),(41,247610677466957843638193053736),(43,544755279439118145865691332752),(61,100949106390483070995275783),(93,9335115476167445512380),(114,65289816489413132611166344),(121,103366643761299),(122,133055739748507),(125,95),(128,64381867629007709475594376),(129,8117409665079062012051),(141,549957784193497929607120731413282958934050),(143,8855432564711244300430),(156,100615985488010),(157,9298086821201158496334),(170,123615100178952994481725446),(197,837756402579759239),(202,3166841946426044148032764345845681046144917530),(224,1058466323049865370),(225,529886699713685596728772935825),(238,80273610948643),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194620672491619),(265,626471110239475267892304650385),(266,10846928735012546469894),(267,10847144912192706764806),(270,416),(273,1035927981531660455),(274,1035923583082487942),(275,1035927981128999046),(278,10215804678950112822160356924273177021203743819307332139276236253135757384),(290,11142099159290017587238),(297,10994520702001000833034),(298,4243174508307478405146),(299,10994736881380184383498),(301,1085496714558021774),(308,837765199746654346),(309,1053937981860438154),(310,1053944578930204810),(316,432),(354,932333094467477639),(360,2271877479334687806636249575604240),(370,131953275027600),(371,7505387898412236316570225952514146),(374,11585118260682304167978),(378,122406174417886809864421391),(382,11289668611578937106450),(383,6368958896100940945218756199923752),(385,4888642615820163868296429094371475),(389,1094477526070542490),(390,4237642504136466491770432380115204790121152546),(392,1089971177462849682),(397,6715331001493094449206),(418,8633918497494601515146),(449,981863889644167215),(469,30226244894692669781499910),(470,2332724719933924086383570313297926),(475,14794739153262386675778),(485,1468216364308684806),(486,827042477460491789297842208840),(502,1121528814205984944),(503,8412701699742960402574),(510,1067447680156934282),(513,8389353560),(515,68457777383735339923533166140278956061),(518,12175256455500821782538),(519,12175328513094859710474),(520,4549806655356813774616205968754182542806499338),(537,51681006321693),(539,139104597278893),(554,63173864353774443869372559),(585,1085492868750647441),(586,16913187002),(592,1522266157712302098),(595,3948026603128125538351),(597,1094495120404078731),(599,1094495119531794579),(609,9150404803113427607606),(611,120410617782426),(622,66499000730108219589451930),(635,297135835857880420980431011864),(637,1026940026482163865),(638,1121521666105204940),(641,1121521666105114777),(645,136354006220952),(646,511805285337479959051515661745160391819330),(656,111611974123661),(660,1085496717980852429),(678,1139531116543705242),(683,1139536064882999453),(686,138553297944732),(687,1585329197550338065),(688,932333094467453063),(693,12765709898993713274909),(695,16242229475),(696,1085492868750647503),(702,1711436585663037499),(705,194621209395299),(706,76473708765672976156090523),(707,1859799),(708,76473708765689468830515373),(725,51683154067485),(726,128106460790951),(727,129207784136843),(730,3187027),(738,2535600816102142132265419658395682),(739,931039717331005828323848421448),(740,13282196222757367775272),(741,13282196226605859799080),(743,61479147849322818512665291973406031938),(747,1117024664621465800),(748,1117024664621465768),(749,1117020816129196200),(751,567652471836953652352421959925243681923154),(752,63145347823023719496319548222385512474),(771,14905473674646081077292),(772,2515288693821595332952751874785324),(773,13429788193594314162220),(778,1139539913509036205),(781,75264524628591469214933137),(783,1135039063399416012),(784,1080994218401956012),(785,1135037413930401964),(786,9298240006267967209642),(795,9335151512112900833489),(811,1414162721406165018),(812,1139544311085883549),(813,1058466322848465038),(818,8892357585753643548848),(820,13724918087124272185396),(821,819754099772031030),(822,1139543212648169648),(823,1139547611231781052),(829,131955220422673),(830,1117027414004367540),(831,1135041812513849524),(844,111830102944390724457275474),(851,8633913992245169733770),(869,3539038),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,131953073455153),(879,132506722107441),(880,131951059410991),(881,3514655),(882,3547451),(883,986391134678106271),(884,3350793),(885,3186959),(887,1582191371073917348503010435743750),(888,3318031),(890,3186967),(892,3318039),(893,2821372338866248884487328317446187614831460383),(894,3416349),(895,3514653),(896,3383583),(897,963866538196312217),(899,74957828277907669257617432),(900,3547423),(901,14499591230488700059682),(902,563012082136997935),(903,14794739135668052885538),(904,129206173704365),(905,3187043),(906,990912325216264334),(907,3186983),(909,3186987),(912,3350827),(913,14020088508102268911676),(914,102816283836459),(915,8080624275417260540046),(916,423364206314962958),(917,232756908816962640674497576974),(918,3547439),(919,1103511116020621519),(920,3186995),(923,3350835),(924,1630433364417462346),(925,3449143),(927,3547447),(929,13577366650333239574576),(930,423371354281492506),(931,3449191),(932,1040449725315760270),(934,8892393606303452627088),(935,11695686131284848214050),(936,80273610948675),(939,114363102093451),(941,3547457),(942,114363102478471),(943,2028448957264014187361744988487686),(944,3187015),(945,14647165200672710262850),(946,3219787),(947,14942313105852063088706),(948,15052993570294320398402),(949,3285329),(952,3318099),(953,12212194965348715659298),(955,3383631),(956,481935193277063182),(957,3514703),(958,7895999193300111450254),(959,936862535503962271),(961,80273610948709),(962,11585037196439035723823),(963,1035908187906162790),(964,3383643),(965,104576031414278396255133725),(967,3514715),(968,2515266406971510306941989988876316),(970,1089951383434608754),(973,4464634540575400067152),(974,3514721),(975,1080944184179867760),(977,702641815480746012),(979,129207784038539),(980,1085481323139809415),(981,1085485721589465289),(982,3481959),(986,13208332681418425950255),(987,8080642281020750913695),(988,1080963428250878096),(989,74962293209726508034818248),(994,1116972981198831736),(996,2040035),(997,51679127093270),(998,1859767),(999,1914089222441615402),(1000,130307833077937),(1004,1053922586415644778),(1006,193519952723999),(1007,932356186829086879),(1008,5111781311226121239412233716981960),(1009,5111781311226121239412233716990152),(1011,4612231017210527318076),(1012,4612208498113818460254),(1013,14020088512500852293692),(1015,6308724784),(1016,1855545176132026416),(1017,3407966),(1018,3440734),(1019,3473502),(1020,3506270),(1021,1026919683100868776),(1024,927828394320977935),(1026,1085489020191482032),(1027,16616688732438838669006218255830958086),(1040,1116978479696125980),(1041,711652312129151006),(1042,8080642289266014240910),(1044,38219077798237607465094493431413473327),(1056,13577348635934797389872),(1062,138553096110173),(1072,118211325395022),(1073,1139543212648317098),(1080,136353266909239),(1084,13825409102),(1087,1049464071731683532),(1089,720663362090967179),(1091,891425031574052344718489354278),(1092,1053937981860438171),(1094,9335137998015148269772),(1096,108807751488355204078362664),(1098,423388948413775920),(1100,1135011022027186332),(1101,8053940323),(1103,1053958323832209555),(1105,1139531666568159420),(1107,8486488679886492393677),(1109,626472622171585122908373622984),(1111,8634058125577939419334),(1113,1135006073687965820),(1115,1058466322915647686),(1116,6715263390866586460175),(1118,6308986968),(1119,423388948615282714),(1120,481935743771099215),(1121,8634067138824709456076),(1122,9298244509318241714380),(1123,1425454),(1145,7505387856700126030729720984199195),(1158,927840490828922958),(1162,9298248997517256466510),(1175,11585073225236054728730),(1179,1693488165703065688),(1209,13429788191944845393964),(1210,1504264403250921542),(1211,196819561537603),(1212,196819561537571),(1213,1026940026280878284),(1214,113813010628689),(1215,113813011112078),(1216,1612398074985767010),(1217,68725785362461),(1218,1117024659184681049),(1219,423388396711567382),(1220,792729752356134955),(1221,86447346669393529881427990),(1222,1058459725644046478),(1223,932357836364963985),(1224,3449209),(1225,13356005721448725102666),(1226,3383599),(1227,13872496542763753201752),(1228,396360749754302486),(1229,34155622806373731162906646),(1230,2842718),(1231,68725785690141),(1232,51679127060494),(1233,3383390),(1234,4464634545523806421080),(1235,68725584298015),(1236,2891870),(1237,6308954192),(1238,100953202072078289430200334),(1239,1080990364070625361),(1240,788217906391629963),(1241,2028448957264014187371642338213922),(1242,4243233078744483151910),(1243,270242369075757070),(1244,626472924366164552817562976456),(1245,3416427),(1246,4612194984016132948048),(1247,4464621029226762076208),(1248,1026937277300465809),(1249,1058448728514674830),(1250,2515288693821595256373964144181282),(1251,11142297321521979711530),(1252,986402131606552718),(1253,1080983767806247005),(1254,28411527860064937010446350),(1255,1080949679992578107),(1256,1121528813870252208),(1257,134702725243050),(1258,106393515870362346353270864),(1259,1288079525166702606),(1260,2039862),(1261,11142315338119512449038),(1262,2170465435547780508135207559380998),(1263,13577348635933522133040),(1264,15200662114420298219568),(1265,117570471193471488694116358),(1266,981898531575742554),(1267,968374535870169230),(1268,109962371203209),(1269,1558314196654440474),(1270,1445688469694529562),(1271,1139543212648366288),(1272,7490080713748104462364),(1273,1139543212648317130),(1274,4612208487667384123452),(1275,1139513522008596634),(1276,720663361889706038),(1277,963866538196197454),(1278,117657408512079),(1279,932341340871843994),(1280,117657543196806),(1281,16616688732437931716369072554770653190),(1282,6715330993791546343470),(1283,55011991514685236757053486),(1284,835639),(1285,96218677321870),(1286,117570471175457090184601610),(1287,3481935),(1288,3468402261005659488278),(1289,963870386419859479),(1290,2892123),(1291,76473745672688417816322255),(1292,3416379),(1293,8043483057952845250653),(1294,1134987379708313724),(1295,1040449725382910154),(1296,1139539913509396685),(1297,1139531116141191322),(1298,716156463458951310),(1299,3481903),(1300,9335115470669551730844),(1301,1657386792527913033),(1302,1139536064883155144),(1303,71032804635591001771688075),(1304,1058448728581857422),(1305,16980418780),(1306,819735405792378934),(1307,423364756406321166),(1308,16644751415),(1309,16644751542),(1310,9335079442422691348680),(1311,3416445),(1312,932341340804694166),(1313,932333094467485835),(1314,932341891634380959),(1315,7896048724099583852678),(1316,117659825176744),(1317,14315123807345938333762),(1318,16980418748),(1319,720663362091032723),(1320,842261101920067731),(1321,986391133402873998),(1322,102815746965565),(1323,842260551895662682),(1324,842269348257251467),(1325,423381797762678801),(1326,1062978718233223343),(1327,3416411),(1328,968388282987126926),(1329,1121524414682103910),(1330,921139219441970303187357696050),(1331,138548934582331),(1332,1035930179346415677),(1333,13208413754460270542886),(1334,1657386792527921231),(1335,927821796849270862),(1336,68916704763853643288092819),(1337,1585333595596775497),(1338,8633787858466026315806),(1339,1139544862318485724),(1340,986406529451376787),(1341,932347939015483531),(1342,74962293209726508034556072),(1343,8486340030308973068315),(1344,132505715417264),(1345,3481969),(1346,131955691233424),(1347,1040445877024571527),(1348,14831829080),(1349,3449203),(1350,70730204160225930347012234),(1351,8634058125027579117706),(1352,8634062630277010899082),(1353,986391685037899935),(1354,1035925232752582790),(1355,423371354281426970),(1356,563013732344250460),(1357,8486484158686758821927),(1358,9335151511563212128460),(1359,986406529451647123),(1360,136350045495326),(1361,932332544376094859),(1362,1589839395724034140),(1363,933990),(1364,16309207226),(1365,423370803921633306),(1366,8486466158589753508040),(1367,1657386792527716400),(1368,13208413754460270772294),(1369,2028404384168011861222355525255174),(1370,15089999657227509891106),(1371,11584965138294637936671),(1372,9298275992726473170974),(1373,3416435),(1374,12765561280205473407007),(1375,11142315338119445266446),(1376,16644890744),(1377,16643981414),(1378,2039910),(1379,983142),(1380,6308986960),(1381,136355146186807),(1382,16643981366),(1383,1117027414004408500),(1384,2039922),(1385,16644989048),(1386,983154),(1387,933943),(1388,933942),(1389,136351656951838),(1390,8486322025257252348046),(1391,657603620183785518),(1392,14362542135),(1393,4103505916690493054526937070523963172245274690),(1394,13651153631026661179442),(1395,16644243511),(1396,599229175598864247485581377675),(1397,8707921672962785788108),(1398,2535548816574497813501294720442402),(1399,1288072926217846801),(1400,1053937981860438159),(1401,100065759666230),(1402,136351656902710),(1403,9150422825756194070571),(1404,132506990485703),(1405,16644874422),(1406,981886983818403975),(1407,145657470096019569166547312004427082432546),(1408,990912328639144083),(1409,990912328639144095),(1410,626466576730762746629197480078),(1411,3481963),(1412,4612194984015461744688),(1413,136354072313911),(1414,136354073067610),(1415,120960977158227),(1416,120960976576539),(1417,563013731404709948),(1418,139104060407989),(1419,130303873360014),(1420,103915594293390),(1421,1139531663749259406),(1422,132505111232621),(1423,69521130771167260804972683),(1424,788221204657979531),(1425,4746653365566915466453483746058440),(1426,579425459663930110651060027592),(1427,114852565067372739238002739),(1428,1360178899908419626),(1429,12684345392),(1430,9298240006267967611082),(1431,9298240006267967471818),(1432,792729753094414482),(1433,76473450479738995181469900),(1434,2271899778577775247328590166507581),(1435,720663361621205127),(1436,990912328102273183),(1437,932345738918355079),(1438,2535581007851665260734022372622370),(1439,13577366650333239771215),(1440,8929215044004330725581),(1441,120960976511003),(1442,76473745632148873740386504),(1443,76171182131347190535807180),(1444,68725785452592),(1445,3506207),(1446,96768768688143),(1447,9335169527061367455956),(1448,544757697290793403921059741836),(1449,1062978719844114637),(1450,7383693401798483610300883088785451),(1451,193521630543951),(1452,13466573562360965169186),(1453,114852565094406983399596124),(1454,2271899778577775211286597128749090),(1455,8892393618398818992328),(1456,132506990485680),(1457,1067481768373346442),(1458,168229171781655),(1459,511804786775564539325184919369362681987138),(1460,111838108835827811588194388),(1461,1085496717980950733),(1462,1630361895557636173),(1463,13318999609771288756258),(1464,76473192009122789901680778),(1465,986391685037965469),(1466,1089975025887764626),(1467,73146911988722182323912850),(1468,8929066404872709161106),(1469,136354006221005),(1470,846779545692643467),(1471,1058449279075721355),(1472,8929215044004330766538),(1473,1085481871217631337),(1474,563016480183779388),(1475,70730278001249820706291850),(1476,599233709292125307270466224332),(1477,1026942225773822109),(1478,2150183021712667094620374800023562),(1479,1139547609687875765),(1480,1085485170021507217),(1481,125359158403281),(1482,175930249535536),(1483,8929070911221921120426),(1484,8929215044004330766411),(1485,2028384577127457100133599765872650),(1486,522480785271013458),(1487,1139540462862180509),(1488,7969754636150751019153),(1489,562999987106439216),(1490,139104597016685),(1491,130306826453197),(1492,8412701700842472407194),(1493,76171477310752275358351477),(1494,623994928667413969166757707983),(1495,8486479672687237652682),(1496,1058466323519676623),(1497,14362542201),(1498,8670987639222433071242),(1499,13208386729564038815814),(1500,69521204585161304847884436),(1501,8412701696994047139994),(1502,936862535503929483),(1503,76473708738656327737770163),(1504,1612416766616289318),(1505,995415378108162204),(1506,15089945614031377539106),(1507,13208413748962376736809),(1508,113808983597131),(1509,297140974714950986839901093940),(1510,9298244509318241714379),(1511,14757656497436332810258),(1512,8597119600884155211944),(1513,990912328840200339),(1514,13355924648406880313355),(1515,1855549574715605080),(1516,9335169527061703000269),(1517,1067478470241165512),(1518,15089981642827859558434),(1519,626472622208523650349258932396),(1520,9187564044325020401836),(1521,824246703410593939),(1522,232760536037143348928926007322),(1523,16617053857906804222975521130776256530),(1524,16644751512),(1525,72846340947973834312122568),(1526,76473745654662473696542925),(1527,1089988771796639923),(1528,109413622153383),(1529,12765570287405265018909),(1530,6973711533054328791094),(1531,846779546028163211),(1532,1058448728716075162),(1533,96768768458795),(1534,1058448728715903115),(1535,87421309050934),(1536,14020088496554242351149),(1537,123615100291544634567647238),(1538,208915598639157),(1539,14315123789751940145186),(1540,122407096840658888262115334),(1541,13429788193594314203180),(1542,14905419600110645796898),(1543,102816485294234),(1544,15503638582),(1545,1288079523287638030),(1546,15089981642828396462114),(1547,1139531114798727325),(1548,792729753027223687),(1549,1058449279075868826),(1550,1085463729074946190),(1551,932356186829086859),(1552,8486322025257252274310),(1553,1139544860908757171),(1554,896312544523829383),(1555,120960977551507),(1556,936862535235526815),(1557,6899902026121131114550),(1558,1892407),(1559,12214796342),(1560,100061531258905),(1561,716156463526002742),(1562,8117414157133615882380),(1563,1049465169229701263),(1564,7637771781922016583734),(1565,1085497266528559277),(1566,968388282986668167),(1567,9335079442422691332250),(1568,1630433364417462314),(1569,1103514961828012178),(1570,9150670557827942441133),(1571,1950085030084952078),(1572,1135011021960085660),(1573,98416425255046),(1574,579425458483194356600140841094),(1575,14020088509751536091181),(1576,16616688737389691836617105506075492358),(1577,8929066404873044705419),(1578,788210208669253766),(1579,7933036814229268979851),(1580,968361891486351495),(1581,175925820260381),(1582,968361891486474387),(1584,986376289995833483),(1585,2089335797133173826439968242941962),(1586,13651113095330943262802),(1587,11031603344631304355874),(1588,2268364307168426696661146095486914216031906281600460193809),(1589,1878064824006098994),(1590,423364756406353958),(1591,6847344640683155058417888646696372217941819993001453625504804858080018463),(1592,29922832695026112912244742),(1593,896335087443210298913547182178),(1595,76171182131347188388020378),(1596,1441220604195102737),(1597,1139531115805270173),(1598,1121528814205788361),(1599,1089992620221554834),(1600,117657408249903),(1601,596756620066319953411897024646),(1602,8634058074443668545626),(1603,720663362090942603),(1604,1040440927074992270),(1605,13651113095330943262770),(1606,1121528814205796553),(1607,129207784546474),(1608,423381798836494358),(1609,9298239962829606862936),(1610,7600896314770914394139),(1611,8855274911783164182555),(1612,1585335794620104733),(1613,1085496717980573866),(1614,1504264403250921486),(1616,163425616307353245215308726278),(1617,8929251051358054056050),(1618,788217906391621767),(1619,986376289995923603),(1620,8707800051580771631158),(1621,8412526042313250930856),(1622,71333560152741101678542877),(1623,846779546095444138),(1624,9335169527061367193780),(1625,9298244509318241452204),(1626,842260551761551502),(1627,986399381686542483),(1628,87421443252359),(1629,76473487157030168680571050),(1630,9335169526511208620205),(1631,968370137823658119),(1632,842269349196808334),(1633,9298248963432396005392),(1634,1139543212648366256),(1635,100949253964441708053258310),(1636,6774904225824438227951665614864398),(1637,4746529559774594979481672800354320),(1638,73146948904729977818398866),(1639,510083890325488161882828259462),(1640,846779544618786955),(1641,8486321992267675230262),(1642,8966104026349072146571),(1643,9335151511563211866284),(1644,1139513522210095274),(1645,71032730812578761746538634),(1646,1058470170803527855),(1647,788223404620783751),(1648,96768768532615),(1649,1139547610761617589),(1650,1085496717980590253),(1651,13577348635934797389871),(1652,16711401502),(1653,753752),(1654,1139544862318485692),(1655,104576031423286146071388186),(1656,990912328639144093),(1657,13355929156955920621615),(1658,981871588574732318),(1659,139104060145757),(1660,1058466322915647630),(1661,10200989720),(1662,136353804386393),(1663,100615112966278),(1664,96768768655499),(1665,12282216478),(1666,128104850071694),(1667,8634058125027780444298),(1668,9298280541963685331113),(1669,1080977172481056822),(1670,918845935957803149),(1671,7969808679346547925128),(1672,7600878243190485016591),(1673,136126905203972540194209550650157849239558),(1674,9335156008563756302517),(1675,75263159357832243644145800),(1676,1080994218401956011),(1677,1053963822531436699),(1678,120410617364573),(1679,4103490941441475316388018822223659590756925474),(1680,8855256877040266960950),(1681,13208386729564038815782),(1682,8670996655768945770638),(1683,153825742750172195952898288667683769876514),(1684,7261830583424573286802588852142120),(1685,1135020365459718225),(1686,927827294809628700),(1687,8744810635517526139046),(1688,130305752514731),(1689,5111781311226231937892171847663784),(1690,16175112368),(1691,824258249289425030),(1692,69521130766643865874161798),(1693,53199192846840836311474202),(1694,824246703410593945),(1695,71335294344893546842390699),(1696,8707921672960638042284),(1697,2434149150677748454006948261855266),(1698,1085481323139948679),(1699,6752296548333794738314),(1700,71031144207923794498814111),(1701,542280306608377477140784988298),(1702,564555066033151200969620537478),(1703,1116991675178483832),(1704,8671005660219421343883),(1705,1135040161366614133),(1706,13355924648408021327914),(1707,1058449279075877039),(1708,824256600089108630),(1709,846779546229465235),(1710,124806650757288),(1711,8412557571359201657000),(1712,9298249016208954138736),(1713,2028392006581302911773276692037642),(1714,9150404784419448447030),(1715,65893947393870761792094364),(1716,990912328102273181),(1717,14020088508102268911645),(1718,1085463728873414798),(1719,68915671624569631903293594),(1720,788223404419457159),(1721,2292159898610742275262896285294626),(1722,547230857286301562250231775387),(1723,846779546565165203),(1724,8670987630975357599883),(1725,626472622208523650349258932401),(1726,9298240006267967250602),(1727,8080516174183870578843),(1728,1139513522210095258),(1729,8412526040113959207050),(1730,8486430115490425069607),(1731,8486484121854260568154),(1733,8633913996085943459883),(1734,70729023428980979902242951),(1735,1035926881885814886),(1736,1630433370859986986),(1737,9150620988537844391975),(1739,3367548648892260790728930442054176270729756678),(1740,175929444237359),(1742,968367938397724810),(1744,747786514375139103323181146126),(1745,792729753027199111),(1746,963857184830136335),(1747,413),(1748,14942425704639981224002),(1750,9335110967618539217053),(1751,4549852974632901875234301402582294591229861954),(1752,8214675505124536059499553525203010),(1753,8744598960837414461610),(1754,747805852612901954708832616486),(1755,15053106169082238533698),(1756,1058470171944239243),(1757,117659422040113),(1759,2305112756944423408181213018523585766535835281324499132450),(1760,846779546430816403),(1761,281390219092857026533687849693621094568548899668426786),(1762,1666447868389384290),(1763,7896048723000072159366),(1764,411078048925814595148352666896638757109794),(1765,8670956117324985655441),(1766,71032287897015075207856216),(1767,2535600816102142037683230413848610),(1768,114363102445583),(1769,788217906391629969),(1770,1914089222441812010),(1771,932341891634380939),(1772,1058466873409659027),(1773,2535600816102142060197929076195362),(1774,1360181106917638191),(1775,70729798237268071574225031),(1776,932345739992227975),(1777,20771641853317772894963115909533990946),(1778,1058466322915647623),(1779,986402681496125579),(1780,986402681496150155),(1781,16309207222),(1783,68723436568618),(1784,4612194984015730294826),(1785,1085485170021507247),(1786,1062978718568915114),(1787,15503900854),(1788,136353804386384),(1789,32989308665882),(1792,1657386792527462417),(1793,4381530367737603416554540664684678),(1794,2292159898610926742703633380810786),(1795,3959816221),(1796,76473450484243694521901232),(1797,491568),(1798,1450044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x341403a845f1359 0x19b46628a7d08de 0x218c2f784010df6 0x1dec65e891f0c1a) (w 0x302c2f346fb8ff2 0x14cc3288ac906a6 0x1ab436186c70cba 0x17dc634435386ee)) (q (w 0x7bc3e186f906a6 0xc4c1bd834b0db6 0xb6c6f987ef101e 0xcb4447891d0576) (w 0x1b2c38489250092 0x23943f98abb1376 0x340413682b086a7 0x31bc52482190df3))) (q (q (w 0x1bec491858106a6 0x248465e8be9027e 0x21ac34887cd15b2 0x223c48f891d11f6) (w 0x12407d832d11ca 0x63a1a9c929124a 0x734181819b0a46 0xaa415580370676)) (q (w 0x247c6a482d91be6 0x12413281390d22 0x341405084548273 0x19b46628a7d16c2) (w 0x183443185ef0272 0x1243e68691123e 0x241c22789aa8273 0x26d42d18c830d3e)))) (q (q (q (w 0x1794102821f0802 0x160402485f71a5e 0x1fd43a387f31376 0x2ea181c9211246) (w 0x19045b081f90746 0x10cc15d830314fa 0x4e45f487031096 0xd4c3488ad9197a)) (q (w 0xcb4472891f1252 0x249424a80fb0092 0x280209cc0490d0e 0xd2c4e243038242) (w 0xde4420847b06a7 0x1fbc3e389e106f6 0x223c48e844f9346 0x373222ac5dd11ca))) (q (q (w 0x2f1469d8daf02ca 0x247447d8349074e 0x1e5c15d85dd111e 0x2eca37dc9a30f8e) (w 0x203c050877d03a6 0x1bec15d82cf10d6 0x2394348892108aa 0x12445d86ad01f6)) (q (w 0x2a2410944559252 0x347c407892709da 0x212c23f84831b86 0xaec21987ef13c2) (w 0x1f1c447891d11f6 0x2692109c9a30fb6 0x347c36184ed0cba 0x21041bb847f0bee))))) (q (q (q (q (w 0x1f1c2dc87ef13c2 0x2fec17f46fb9346 0x34a44838581014a 0x203c6d8871908ea) (w 0xb3c1d381ef0e16 0x223c48e88fb0592 0x16e402488bb065a 0x1b2c37283490696)) (q (w 0x239407d87f50e8e 0xd2c1a482130df6 0x247447d89210b72 0x24a445d80fb111e) (w 0x1154491869111ca 0x22ec09c84950092 0x248209cc0490d0e 0x84e447891d089e))) (q (q (w 0xbfe3388b2b0d85 0xbfc2b78d3f10c5 0x7e40fe8a7d0576 0x183414b80fb123e) (w 0x162217fc139092a 0x17bc03382690506 0xbfc554856f10c6 0x12543068139052e)) (q (w 0x2392134c0490d22 0x24a435680fb0426 0x249416184950bba 0x122109c13904d2) (w 0x84e10982698d22 0xd2c17fcb590c15 0x113e3f7837b06f2 0x241c25b83c70ec5)))) (q (q (q (w 0x12441e187bf0b42 0x203c30585b7091e 0xaf431f864116c2 0x10b422782bb0582) (w 0x160467985eb0bee 0x23ec3138aa9124e 0x1ab4447891f123a 0x26ec490824d1252)) (q (w 0x3ec3fa87470fe6 0x11fc6df444f91ca 0x249416189e108f6 0x268c3a987db089e) (w 0xcb4447891d11f6 0x239449480fb0092 0x119a134c2691246 0x84c134444f8802))) (q (q (w 0x1243438139092a 0x1fcc4dd85ea8273 0x1ecc44342138b02 0x303222ac6db04d3) (w 0xd0c421449585ea 0x25c429c89388ce3 0x1df612c8cb28df7 0xdd24d6c26116f9)) (q (w 0x25a244cc36f1132 0x2c415b4aa9963a 0x2cae15b88c6963b 0xaec03a8205053a) (w 0x119e1e2846696b3 0x282a1c9c74f0725 0xcf436a474f8156 0x2fee1318d7096fb)))))) (q (q (q (q (q (w 0x317e148828907d9 0x2062634c0b10571 0x19ee33d880d08ea 0x2422406c2bb0fdd) (w 0x14e45894c6f88ee 0x174c16f86429627 0xb4c15a4c75891e 0x1bc1e142d384b2)) (q (w 0x327e68888649907 0x6fa57acae715e9 0x86415b4d11811e 0xb0c3f74d1f85ae) (w 0x34ee0068d829a53 0x63269fc6131be9 0x28da6a4c00f001a 0x2246894a37841e))) (q (q (w 0x304c24f84b90852 0xf9c384851b0a3a 0x2b2436588bd14be 0x344e0ac853b0fe6) (w 0x35c616e82df0ff5 0x26aa651c94b1945 0xd0c4044d8388ea 0xea41608d89903a)) (q (w 0x19c2f68b629b2b 0x2abe1618aae96c7 0x4322f9c41f0be5 0x2042073c0e709b2) (w 0x21f2086c81f0a72 0xe444b5481f99ea 0x1b343de4cf590ae 0x1fec69d83749b37)))) (q (q (q (w 0x36ae02782569b3f 0x36be2a385430ed1 0x24421a7c741069d 0x21523a0c9130cda) (w 0x1a826d8c8570cda 0x304a6dec5930b1e 0x10c459a4dbf8dc6 0x33259ac6b30d6e)) (q (w 0x370e281848900de 0x2b2452f84290a39 0x212a6e6c5370fe6 0x2474447891b1a26) (w 0x371a689c92711f6 0x11bc0664dc782ee 0x37d603681b09bdb 0x63600280070319))) (q (q (w 0x37f60068d5f1b01 0x23826ffcab51b6d 0x5944644e0f8806 0x37d61d08df49c23) (w 0x384e082839f035d 0x258a70ac533006d 0x1bdc08e4af795ee 0x2f2e1f48bca8def)) (q (w 0x146a70bc06b0199 0x244a1d6c51d075a 0x6b270cc9110bf2 0xe545244e1b9726) (w 0x19c6338885a9c3b 0x353a438c8711199 0x1b1a70fc66b0686 0x3c3cf4e218aaa))))) (q (q (q (q (w 0x26ca711c00d0012 0x389645289451202 0x389e4b285391265 0x1b5a714c28d0195) (w 0x14ba0b3c16702d2 0x14ba0b4c4010a66 0x93455b452f8932 0x38ae29d878a956f)) (q (w 0x8f4716c2811a75 0x38c61078d229c5f 0x38ce478824d12bd 0x388a71ac081101d) (w 0x13d448b4e23928e 0x13d43fe4e379056 0x15e471b8477103a 0x13d44b847fd8aee))) (q (q (w 0x152448c4e399076 0x14e46954e3b9092 0x261271ec57b0aee 0x15dc2bc8e3708ea) (w 0x24a46a986b6930b 0x10645da4e379256 0x1436262850c976b 0x2fba6a0c60d1a81)) (q (w 0x1554678836f0a9a 0x174c120454d82f6 0x143e1de850e97df 0x15dc2bd84751c75) (w 0x1a4c34389289c77 0x2eac4cb893e9c7f 0xc047118d4f1abe 0x206466189969757)))) (q (q (q (w 0x1432661c81d135e 0x26943ed847b08fe 0x16e44d189ab117a 0x257c6b08c8a8a1b) (w 0x120c3a14e2392ce 0x21542c082e69c83 0x54453f815710b2 0x1e5c71d8c9285cf)) (q (w 0x17e454c48599346 0x38ee0f485f49927 0x390e69585491a59 0x39163ff848310ad) (w 0x3182521c16d1485 0x197c4d24c61812a 0x346e21d8d1a9c8f 0xff2022c23f0089))) (q (q (w 0xcac07342938526 0xff62b48cc681cf 0x220a5f9c56317e5 0x3bc6ad488383a2) (w 0x29ce2b28a7281df 0x350a53ecd3514f9 0x7f42c44cc78b1e 0x2e6e0f08b9a8b13)) (q (w 0x2d726a1c1e11ac5 0x16443044b5d8b22 0xbfe2c882fe8c13 0x266a2b3c5671421) (w 0x78c403499b8aca 0x70e0e981c2900f 0x324230dc1ff0c35 0xe742a6456d8ada))))))) (q (q (q (q (q (q (w 0x28466ba83708a9b 0x1992648c56919dd 0xb7430d46659a6a 0x158e2b18b128c37) (w 0x10421d6c5690759 0x11dc22b44118aca 0x243c48a89968acb 0x388c4ab45699226)) (q (w 0x120c6614b1392d2 0x132c1de8b869987 0xdd2265ca910962 0x210449a4b8783d6) (w 0x26ce33089b299df 0x28b43628bd91a29 0xa041354d158402 0x297c55d85de9ab7))) (q (q (w 0x358e2db86448bbf 0xc861908d370675 0x210269bc49919e1 0x56c4984d758bf2) (w 0xc240f54e2390a6 0x2f3e0018bce9c93 0xeaa699cd3314f9 0xf2a725c5a30042)) (q (w 0x16044b2476f8ede 0x393e15584689c9b 0xd72186cb3d0619 0x33bc49c4b3d82ae) (w 0x2e944204cef9262 0x394629d8938974b 0x26aa729c3c51561 0x330e3fa89911986)))) (q (q (q (w 0x335272ac2191a01 0x12ae25582b51662 0x34a266ac1e90c49 0x1d5c42c4e5786ee) (w 0xb0c150485982ee 0x20dc32f89969cb3 0x1f6c41a883b1062 0x265e14880f2906b)) (q (w 0x33f44d1834d1069 0x7445f148358d1a 0x20d634988349cb7 0x1e543c38e471439) (w 0x26403384689c8f 0xddc2b4885906e2 0x330c6c187db08de 0x21664d189ab1a52))) (q (q (w 0x35da72ec1d314a1 0x1cb41bb833b1bba 0x231c16186cb1a52 0x216472381210612) (w 0x1fba365c8c7106a 0x36dc6d48ab5181a 0x35de2df8859917a 0xd2c1a487db0d42)) (q (w 0x25ac4ab8d611346 0x1b2c4528901128a 0xddc1b546cb918e 0xb4c15d8bab0fde) (w 0x15a453d87570e9e 0x360c3ed846f012e 0x9844d189ab1986 0x2eae2d78c7686d7))))) (q (q (q (q (w 0xfd46c780ff0295 0xf141ee8a6b07e2 0x81410c82d308d6 0x11bc2b4833b014a) (w 0x330c6c187db0e8e 0xc244d187f51356 0xdac72386930242 0x2e7207fc8350d96)) (q (w 0x14cc42b89351a6e 0x22f44cf84030b02 0x2eaa090c95712be 0x265c3cf436b84c2) (w 0xdac13185f10c4a 0x25ac6b089670242 0x3fe2b786cb01fe 0x1fa2090c6931249))) (q (q (w 0x354c1a485b91b9e 0x24ac44788fb1242 0x48427884ed0d26 0x4e207fc68d01fe) (w 0x3fe07f836b8d26 0x2eea2b4c0a11449 0xe6c6fe46cb82f2 0x9746fe479f86e2)) (q (w 0x17dc364479f8f3e 0x1974299837719ce 0x269445e87ef0f8e 0x20c23f4c2c31346) (w 0x3fc46387e9069a 0xf3c51183c28fd3 0x1fa427a8cfa906b 0xddc4db47e9865a)))) (q (q (q (w 0x9741808bde92cf 0x1a341b8836f04ce 0x265e4638e5701fe 0xc0a512ce4906dd) (w 0x2654594412f825e 0x90c1d487530676 0xc24512837506ee 0xb0c4cb812f19fe)) (q (w 0x21aa181c7e9118e 0x1a3434987e99a26 0x231c0c081770312 0x5cc0be87e8932b) (w 0x1a3467f8693030e 0xc0e4638303132a 0x1e8e0be816f0f45 0xc0e1b583030241))) (q (q (w 0x246c425853b16ad 0x2f146d74995920e 0x23e4424847f132f 0x26ac45e8dbd1116) (w 0x23e64d187db1b06 0x23ec48e899716ad 0x1a4c483884b111e 0x29ec1a488f909e2)) (q (w 0x1fbc4d182bb0f2e 0x9841b88377073a 0x1fbc13e884091f3 0x13143b48bc50db6) (w 0x25e44d2834b0692 0x1d1c3e385b912ee 0x268c3ed8dbd0fea 0x23e647c836a932f)))))) (q (q (q (q (q (w 0x3fa535c2651b71 0x265a47cc30311f2 0x26ac45e847b08fe 0x1a4c3678994932f) (w 0x5dc0c489a30f2e 0x23e41b5805d00ca 0xe6c6ac800e91f3 0xc24512812f1b02)) (q (w 0x2656500882d123e 0x29ee4cb84f50d26 0x29ec594c6931241 0x23e418180ff06d6) (w 0x98c184837481ff 0x7ac0f483748607 0x5c37a811c94f7 0x373460987cb1496))) (q (q (w 0x246c48e884b10d6 0x1a4c08ec7f90dc6 0x265c27a84ed09e2 0x16e43fa874712ee) (w 0x5cc0be8b29065a 0x33fc06b8151030e 0x3fe1b580ff11f2 0x289237ac5550a55)) (q (w 0x3fc09048f9873a 0x1fbc15d8d0081ff 0xdc43cf83770432 0x12b4494499784c2) (w 0x2eae34989289653 0xc546b940ff81fe 0x37343a2847f0972 0x56c2d58bf3117a)))) (q (q (q (w 0x1e3c1be853b0866 0x16f438344338ff2 0x1d161bd86da8e0f 0x216a4f3c0a713cd) (w 0x6043e24bf38aaa 0x49c5d94c1382fa 0x27f263bc0a9039a 0x33f448381270386)) (q (w 0x2c63b8ac9117a 0x70e29d884a824f 0x49e0938c779236 0x2a464381cf1765) (w 0x16426c81b29767 0xdc41b783250cfa 0x38f4299839d0d8a 0x19f64d18797117a))) (q (q (w 0x49a643c1cf1a79 0x33f4441867d1766 0x19f63468127190e 0x321c33e834d105d) (w 0x49e349886b024e 0x265a33ecd13118d 0x214629d884d10a2 0x212c20389971255)) (q (w 0x223c47d891f123a 0x268c42888bd09e2 0x1952203c68d0cfa 0x310233ec1e303ca) (w 0xdc436388518486 0x248c4958581073a 0x100c2998921124e 0x26ec3fc879d0aee))))) (q (q (q (q (w 0x10c45f349978fe6 0x177c54c8651093e 0x38dc4958d530716 0x1f943fa8a8b0fe6) (w 0x249c48e88fb1346 0x7e44288cb08bbf 0x21463cf839d06e2 0x24ac29c85df134d)) (q (w 0x249c491858110a2 0x13b42788921123e 0xcb43f989bb132e 0x24aa428c68d06a2) (w 0x14e471b49978806 0xddc4d187e51256 0x21441338b7f10c6 0x15bc09380ff080e))) (q (q (w 0x49e349891b0d1a 0x35b2203c0671779 0xfc0674851812e 0x248c2c085de934f) (w 0x2b2427684f11242 0x2dc4493884d117a 0xd441968a010612 0x16042ef8ac896ff)) (q (w 0x248449389230a72 0x265c27684f11256 0x2dfc47c832d0bbf 0x2dfe093869306a2) (w 0x354c29c8b351591 0x13c449588fb123a 0x268c3f2899709da 0x1fbc15d8db0932f)))) (q (q (q (w 0x22f44d5853b08de 0x1fbc72e8c809767 0xddc5d98cfd0fd2 0x218c0f488f9144a) (w 0x189c5bf85dd132e 0x1a4c463856f01fe 0x98c5c347e9824e 0x70c45e49978606)) (q (w 0x49c4cb85df11f2 0x70e3f4832d06a2 0x177c0e184f51329 0x1fa44cb8351065a) (w 0x49e3468693024e 0xd24350834b1aed 0x70e3fa89910cbe 0x49c2efc6931235))) (q (q (w 0x1fa645583c2824f 0x11bc53b893713dd 0x22f44d589910a66 0xb6472a48ab8fea) (w 0x218c141858891f3 0x49c09c49379a82 0xef424387e8824f 0x49e34981268fd3)) (q (w 0x2dfe16c82190561 0x2e1e033800b15d1 0x2ba25d9cbf71449 0xc0c4cb8bbd883e) (w 0xefc21c87e08607 0x240c4548de2877f 0x21625f3c65f122a 0x194c1f489031152)))))))) (q (q (q (q (q (q (q (w 0x2a2c4d58be70d42 0xaf43ed8dbd0fea 0x268c1a487ef057e 0xdd41bb82eb1256) (w 0x216620d806706e2 0x1d443ca81c31439 0x227c42c878703ba 0x14ac2968dbd0932)) (q (w 0x22f44d185330fb6 0x203415a4859918e 0x2c574806100ce 0x1a845c186b4901b) (w 0x17a418487249153 0x197c35789610f2a 0x1f944dd82bb1152 0x1fcc3f7846f0fb6))) (q (q (w 0x100445e89ab1346 0x2ecc1bb80ff0a5a 0x31ca392ca89024e 0xc242c085331376) (w 0x25bc4b288bd0fe6 0x20343928a1d12ba 0x49c42c8bb306ee 0x28945c383708e4b)) (q (w 0x21660058bbc8fe7 0x7743a881c30f29 0x18fa0e1c7830f0e 0xcec1128239152a) (w 0x14ac29680f10bda 0xdd432f89f50a66 0x10645f342258612 0xaf415f852d1152)))) (q (q (q (w 0x11bc3ed87e50576 0x26ac4d187ef0a66 0x70c1128949117a 0xddc42c892b118e) (w 0x3fc39283030fe6 0x1fba0e1c693024e 0xd241bb86b715da 0x223c47d891d1aa6)) (q (w 0x1f94278892b0fe6 0x49c46386931346 0x2c3c5ce41c38386 0x248c3f385810a66) (w 0x24ac49089271aa6 0x70c5d983770d26 0x98c6dc4225824e 0x15bc11281c3132e))) (q (q (w 0x10443a041c3824e 0x7941d885810db6 0xbac49089270caa 0x11c20d806706ea) (w 0x2dc2112c77b0a22 0x12dc112430383d6 0x20da112c4990962 0x26ca208c81b134e)) (q (w 0x195432981e50762 0x128c1e183df0822 0xaec15e82c1044a 0xdd41bb82eb0fde) (w 0x184033805b06e2 0xd2c1a683030f3e 0x36f424c889f0692 0x14ac2968bd91466))))) (q (q (q (q (w 0x10bc23787db1516 0x268c3fc87f50a66 0x231c31388bd1356 0x22ac07f81270386) (w 0x248a112c1c301fe 0x2b242c0846f0cda 0x1b6c2da8daf16d2 0x2a2c34e8349180e)) (q (w 0x1fd415d82bd057e 0x212c48e83770fde 0x248444788fb124e 0x13b428887f30a9a) (w 0x894463869309e2 0x89607f81c3024e 0x34d4181c6bf1c11 0x20341a689948763))) (q (q (w 0x8945d9869306ee 0x49e1b581270386 0x52a0e1c3251845 0x49a112c3f107ea) (w 0x15c423241278d1a 0x1a4c63b88bc864b 0x49c67f817707eb 0x10440b983f48823)) (q (w 0x37428d43f5824e 0x47429d87cb0f1e 0x23ec425886b0ff2 0x5dc08ec6931236) (w 0x5441968cff0302 0x13c427684f5024e 0x5cc08e441187ea 0x544196841102fa)))) (q (q (q (w 0x13c427684f5024e 0x62467f411d87ea 0x476093811d030e 0x4e2093cc6f1021) (w 0x1b3a08ec693023a 0x10821fac06500ba 0x16046aa441188be 0x146e247846a8963)) (q (w 0x37a22dac11d1755 0x27b462d46b7891e 0x1d0610f8dde8e4b 0x2dc23a8c0b318a9) (w 0x62457447ef8612 0x126463247f38016 0x20460bf8bd2901b 0x1f863f085971799))) (q (q (w 0x1f8e46285970fc5 0x206e2cb85990c79 0x20de20d87570a59 0x1fca42cc4ad1601) (w 0x138423247f38836 0x22a609b8b3689c3 0x15a23dbc7b706e9 0x7cc66a48ab8252)) (q (w 0x7dc5f848bd83da 0x24aa481c6a704da 0x212c49189251ad6 0x26561308c209293) (w 0x7324d1c0eb0215 0x26ce09b89a7815e 0x24ea4f6c4430bdd 0x24ee4b289191922)))))) (q (q (q (q (q (w 0x2d224facd2f0c81 0x3ec4ce4a8981f6 0xe1c5f2499d9922 0x2e1254ac0fb02b6) (w 0x83c3944ae981f6 0x1104402472981f6 0x24d2388c43b0e22 0x264a402c90908ea)) (q (w 0x18345b04aed880a 0x2cde1dc8bc2961f 0x2d26434847510ed 0x2e0e40a820f1011) (w 0xdbc18382590ff5 0xb646d14b8586e2 0x244470c85e6970f 0x5bc65f4bab9232))) (q (q (w 0x2f0e13081e8977b 0x26123fac0fb0fe9 0x22fa4c2c0fb1352 0x2ec3dd48bf81f6) (w 0x245a4d4ca4d0c1a 0x3ec0dd4915922a 0x6fe07d81be8377 0x15da2bdc0fb0af5)) (q (w 0x3ec0de457781f6 0x147607d851c837b 0x15e228cc0fb0a31 0x3ec2ba457981f6) (w 0x147e07d851e8aeb 0x115a4f0c0fb13c1 0x3ec22c445781f6 0x116e07d845a88b3)))) (q (q (q (w 0x27324d0c0fb1341 0x3ec4c149cd81f6 0x225607d88949307 0x1fe22afc0fb0abd) (w 0x3ec3fb47f981f6 0xf3607d83cc8fef 0x1f2a555c0fb1555 0x3ec03d47cb81f6)) (q (w 0x26ae07d89aa80f7 0x26d24dec0fb1379 0x3ec5ce49b581f6 0x1e6e07d879a973b) (w 0x2692564c0fb1591 0x3ec66449a581f6 0x1cae07d872a97a7 0x20a254cc0fb1531))) (q (q (w 0x3ec3f3482981f6 0x2f9607d8be48fcf 0x17825f3c0fb1be1 0x3ec25345e181f6) (w 0x2c2607d8b08894f 0x16aa386c0fb0e19 0x3ec10945ab81f6 0x2fc607d8c6c8427)) (q (w 0x373251bc0fb146d 0x3ec54b4bf781f6 0x296e07d8a5a952f 0x34a23fec0fb0ff9) (w 0x3ec12a4c2381f6 0x143607d850c84ab 0x1592636c0fb1925 0x3ec64c456581f6))))) (q (q (q (q (w 0x267e07d899e98df 0x3fa08ec0fb0239 0x3ec6c140ff81f6 0x26fe07d89be98e7) (w 0x34424c3c0fb130d 0x3ec2194c7781f6 0x3ee07d85b48867 0x27322dacdbf0ff1)) (q (w 0xad446349cd841e 0x2322643c0750102 0x14fc54a48299052 0x324e0ad8be4952b) (w 0x8e016802307fd 0x326615a802b044d 0x30de1588c370569 0x2482661c4051245))) (q (q (w 0x273643588cf139a 0x367a664cda5101d 0x9645244cd59a92 0x98c6b385f499f7) (w 0x287e2098a1e99ff 0x1da214ac2590529 0x18ca277c4ef09e6 0x1e5c3e38579086a)) (q (w 0x14dc2bc44f388f6 0x3240e44d1188e2 0x3ac0d94d1385d2 0x34be0ab81bc9a53) (w 0x35ba69bc1110db1 0x11140da4d3d82f6 0x14241e181430892 0x12ec070875e8287)))) (q (q (q (w 0x352611582a09a83 0x13c00e822b18a1 0x6f415282a301b2 0xc64384872d037e) (w 0x30ee30c8c3a98a3 0x354e1268b9512e5 0x37226acc233198d 0x31441d44d499a92)) (q (w 0x124c0664c518eb6 0x6d20a0c141020e 0x1c2413c40c7818e 0x2ff60c08bfc9ad7) (w 0x87204cc0991c2d 0x51406a4d6d947e 0x1fc26b7c06f035a 0x93455547f19b4e))) (q (q (w 0x35de1bb8e0a9ae7 0x22da208c4390821 0x14726c1c3f707e2 0x9dc36d4a15942a) (w 0x367e10f89c284ef 0x369663480ab03d5 0x3c60c380f11521 0x9845058cc10019)) (q (w 0x36e6674887a9b63 0x231a6dec58112c5 0x2e3c5244dbf85b2 0x366c3054dc98272) (w 0x108621d84209b37 0x3600680091a99 0x16c149425b84b6 0x9aa149c469019e))))))) (q (q (q (q (q (q (w 0xa0420384251c9e 0x2bc40028d38880f 0x32641584af184d6 0x185c2e88b249933) (w 0x19b432089d10c86 0x34e62e986aa964b 0x14aa011c0230f51 0x231a694c1751a52)) (q (w 0xae44634d4d9662 0x373e3418bae9b9b 0x366a6eec7bd0c15 0xd7a6cdc2510492) (w 0x32326efc27d04ea 0x18645cf4de38c32 0x37a63428138973f 0x6f231bc6370d55))) (q (q (w 0x28dc4644df180fa 0x1b126d0cda111da 0x338c09c4dfd945a 0x30ec21288631a76) (w 0x1b043618b1f0876 0x174c3518639155a 0x2c943e4881b0ba2 0x19d435586a38d0a)) (q (w 0x3cc5138da0963f 0x1aac0f887f70d7a 0x2bc05188c705c2 0xaec03a80b30152) (w 0x231c5cb8da09c13 0x292469c82d90d7a 0x1a1c03a87f7144e 0x101c30c86810576)))) (q (q (q (w 0x368630b8685164a 0x1d5c18883750271 0x368423484250016 0x185c20386810d0e) (w 0x18f458f8685164a 0x1a8e34186a313de 0x3c38a86bb1a71 0x83c4da47159036)) (q (w 0x1e543c387d9146a 0xf0c3398d388f2b 0x2c7e40d87a90012 0x2c7c62a8795118d) (w 0x11a41e2841b0e2a 0x229c343868108d6 0x28da38ac60d0d0a 0x1e1c51a80110582))) (q (q (w 0x174c70486428023 0x231c5788011001e 0x2cc05480af0146 0x1a1c40d871500ea) (w 0x183435186830d0a 0xf0c51688108023 0x1c542e886aa8e2b 0x1a8c453881b03ea)) (q (w 0x4433a86830d0a 0x1e560548de68e2b 0xc9c018872709b5 0xf0c5168dfd08d6) (w 0x1c546a2875d015e 0x229c40d80110cea 0x1a0c35187950d0a 0x1c5663e8b448023))))) (q (q (q (q (w 0xc9c0fa84a909b5 0x19cc69c8dc88953 0x1c5430c83c3145a 0x1c9e40d8685114e) (w 0x1f2a3cac6bd0d55 0x20a454589bb05ce 0x3943fa821d1426 0x231c6948b9703b2)) (q (w 0xb6411d807115e2 0x1e54500800f18ea 0x229c340881b106e 0x33a4343860d0d0a) (w 0x1c632182bb0c32 0x1c603886bb0d55 0x8c03886750d55 0x4439383bb0ba2))) (q (q (w 0x1a8c45387150c32 0x4640d86830d0a 0x44011c46f1591 0x155c33986c480e3) (w 0x285a072c48b0ae2 0x1c429986370b36 0x183405d40718022 0x17bc21c8aea8477)) (q (w 0x1c4414186c685cf 0x21e2351c61910c6 0x1f1a35dc0710d2e 0xea2388c6351b4e) (w 0x8f42ec4715859e 0x1e5616786328e4f 0x20463fb8a8313bd 0x115a414cd6d0d69)))) (q (q (q (w 0x31ac10e48379986 0x7840f285ea90f3 0x277e50787f6914f 0x123c3204a1388ae) (w 0x2bc61608e0a942f 0x37da58fc68d1bd5 0x33240de4b258d22 0xe40694c5590d6)) (q (w 0x371c6e04c6b813a 0x39745004cc39402 0x1fda674ccb91106 0x5bc09c47cf8f9e) (w 0x1d6c52a83a89a53 0x14e44954da18582 0x6c459c839d1236 0x36843d04dc18a66))) (q (q (w 0x241c23b8dc10af2 0x2a402a805f00c2 0x72440781251402 0x4e45288ce9038e) (w 0x34a438188bb039e 0xec095814680ab 0xabc2e986dc8e07 0x28ec15d82410196)) (q (w 0x6ec38087530752 0x51c087802f0052 0x68c524803b0e06 0xe641ca819f06ce) (w 0x371c0a8886b06ee 0x68e29c8576833f 0x154435810f0f95 0x13ac0d142af82a2)))))) (q (q (q (q (q (w 0x1c040a68a518f2e 0x371c01d817b1236 0xea2674c2af0272 0x30140f7838f1802) (w 0x1343ad8a3f0dae 0x14e44f587a10f32 0x13ac52887890346 0x6f40dd8117029a)) (q (w 0x23ec447891d19d2 0x4c0a8805510d6 0x371c01d8229119e 0x4e40bd891b055e) (w 0x155c45185068f33 0x368c46343f187e2 0x6f403a8c551147 0x2e4406a4c0190d6))) (q (q (w 0x2abc2378ce9924a 0x27c45d89070fba 0x2abe02a886b013a 0x140c30b855f1249) (w 0x34a651d84eb123e 0x2a0c3cb8aaf101e 0x1d40de87050e02 0x6740fc815110d6)) (q (w 0x1b1c2fb814d09d6 0xec15781470342 0x67c3cc892b1b8e 0x34a2382c13900aa) (w 0x1a941f84aaf8f2e 0x1c046008235006a 0x54448f880f155e 0x68436286c7029a)))) (q (q (q (w 0x371c01d82af028e 0x1e644958055033e 0x2f6a1f8c7050272 0x1c141f880cd07ee) (w 0x41c0ce81a10d8e 0x1e644958147029a 0x371c48f803b055e 0xee02a8139033e)) (q (w 0x4140ce8e291491 0x18744bd80d4855f 0x4140ce8a49051a 0x141451d43f1923e) (w 0x134c1f881470286 0x140c51d4143923e 0x50c362855907e3 0x50e6e38039123e))) (q (q (w 0x1d408782af028d 0x294438081bd0376 0x54443581431256 0x1540cf817b1236) (w 0x4e46e380390076 0x67401481488287 0xfde01c80d501a6 0xaba282cdbb1249)) (q (w 0x50c0a6814f0052 0x4e46e380390076 0xa46f685668287 0x24ac29c814d021e) (w 0x5440ce81a10d8e 0x371c01c817b1236 0xabe6e38039029e 0x33449581a50d8d))))) (q (q (q (q (w 0x2664380846f14a2 0x21ac08780290376 0x67c0bd891b02a2 0x4e46e3803900aa) (w 0x1b5230ec4eb0286 0x134352ca0d067e 0xe2c0de81bb13d6 0x294444a87010f12)) (q (w 0x1b1c137892b0a72 0x51c08281a11492 0x247415784eb0c3a 0x54443588fb111e) (w 0x1540cf817b1236 0x371c01c803b119e 0x14120d0c1430272 0x292406a82950926))) (q (q (w 0x247c0838105033a 0xa5615d8dc70072 0x371c01c861d028d 0xec0a181a1052a) (w 0xabe09c8055033e 0x69429c86c71255 0xa423780cb0ace 0xabc0a483f7021e)) (q (w 0x50c0d082bb052a 0x5ec48d815110d6 0xe401d8055033e 0x9e201dc1391b8e) (w 0x38720a1c2c118a2 0x75401d419f8732 0x6960608e1a8343 0xa560ea803f1c05)))) (q (q (q (w 0x532157c3ff1905 0xfc0ea82950052 0x2e446b783f0852b 0x11bc23a8533124a) (w 0x31443d0857b0aee 0x247c47d888f123a 0x13ac0d081f903aa 0x51c08385068733)) (q (w 0xfc0ea824107f6 0xaec161892517de 0xac45d89070732 0xfc04e809f0052) (w 0x124406a43f780ea 0x247c1f883fb80de 0x141614a803f03aa 0x247c283c06f07e1))) (q (q (w 0x366445d4567852a 0xddc0f8875b012e 0x1f740d880fd0f42 0x3542378b93034a) (w 0x247c28289250ace 0x13ac0d0803f03aa 0x696435829507ee 0x7c4282c0fd0359)) (q (w 0x241c2bb80990a66 0x22ec62883990f42 0xaec16b80bf018a 0xa5427583f7034a) (w 0x23ec447891d00ea 0x21ac0d0803f03aa 0x11bc28380cc8133 0xfc0ea891f0af6))))))))) (q (q (q (q (q (q (q (q (w 0x370c48340bf8132 0x1e84628808f1476 0x23ec447891d017e 0x21ac01f81d5123e) (w 0xb5c45d82bb0132 0x28ec3408ccc817f 0x3160248d9906ee 0x15ec23782af0199)) (q (w 0xc406287590f3a 0x53408380fd027a 0x8f445d80bf029e 0x7e40ea891f05ae) (w 0x2fe04c81a1007e 0x6960a780fd0189 0x7c41fc821b0481 0x53c08380fd0786))) (q (q (w 0x7e448f81a5118e 0x11bc3ee87a10eb6 0x32c035806f07e2 0x75448f80bf01a6) (w 0x26443581a1007e 0x53c48f83f0817f 0xfec0698493020e 0x247c05f89251722)) (q (w 0x26401f81f903aa 0xfc0ea814e817f 0x21fa0a7c0bf09d6 0x32e065824100de) (w 0x241c3a9870118ed 0xb5c45d89c1018a 0x43c09e802f0196 0x247c2498925029a)))) (q (q (q (w 0x68401f81f903aa 0x2fc275809910d6 0x3160a780fd020e 0x7c41e1803107fd) (w 0x8f4035806f029a 0x3f406280d3019a 0x2fc275814f020e 0xfc0ea891f0132)) (q (w 0x13ac675409980aa 0x343c062c533017f 0x414024819f035e 0x247c1b78b850622) (w 0x12404c819f03aa 0x75401d8039000e 0xdc46618cfa8197 0x75401d80cb135a))) (q (q (w 0x32e0248099033e 0x53e0668b930299 0x1a421d83c30082 0x3f4500813d04ba) (w 0x1b40d581b1020e 0x2640cf8055123e 0x1060ea803b0092 0x4140d5806b1985)) (q (w 0x67c0ea803b1492 0x10602080490132 0x1a65248d171475 0x6bc0d5844700da) (w 0xec0248099033e 0x696020803903aa 0x2704492899b120d 0x6c406681410a66))))) (q (q (q (q (w 0x41c0828a4900da 0x21ac48f810f034a 0x12404c819f00aa 0x754065803b1176) (w 0x6c2065c0410072 0x414524806d029e 0x32c0a381d5123e 0x2640cf80410072)) (q (w 0xee0ea803b0092 0x111c03680bd00d1 0x4f407e81af0356 0x1540ea80291b8e) (w 0xec0248099033e 0x2f405f81488083 0x7540d781ab0a66 0xec0248099033e))) (q (q (w 0x11d467440418082 0x124c492406988de 0x314415d82c301aa 0x241c03485790f42) (w 0xe404e809f1176 0x247c47d888f123a 0x3344500406980ea 0x1b40d8853300d2)) (q (w 0x41c07e81051492 0x21ac01d81a10082 0x75404c819f00aa 0x106416803b8092) (w 0x1a60fc81fd05c5 0x20a2036cb070fed 0xa346ab40998bf2 0x1eb43fb40bd8522)))) (q (q (q (w 0x32e452381c88197 0x1fca082ccb503a6 0x7340928a011bd6 0x241c2d5891b030a) (w 0x41440784830102 0x2b8402a8cb51096 0x12403a88bb119e 0xe341c486a4820b)) (q (w 0x564083cc230f96 0xd04416803b1096 0x233c47d888f123a 0x41443580831992) (w 0x133c5dc41259176 0x140c4bf89c1147a 0x263420c8cf90cb6 0x54c4ee413d923e))) (q (q (w 0x4f44918bf1020e 0x223c48e89831256 0x20b4161859d11f6 0xcfc19e820f0682) (w 0x20b401d884b1476 0x332403a88cf0682 0x23c48380890106 0x246c45d810510d6)) (q (w 0xb0c51b4105824a 0x41608288bb119e 0x4160828a09119d 0x212c020c3410081) (w 0x4964678983020f 0x15e209ec0f70621 0x11d42bd41418906 0x249a0a7c4eb0293)))))) (q (q (q (q (q (w 0xe5c5084153963e 0x8d45298a491b92 0x36b44e182b515ba 0x98c3e485f50d06) (w 0x1f24312419f8092 0xa245928c988343 0x6840fe81f7172e 0x124082862704c6)) (q (w 0x226c5e041a19476 0x36a20d2c6ab158e 0x18cc31881ef07d2 0x31b435a83a7071e) (w 0x1fd43a381a50cba 0x24740d089230bf2 0xd0c51d88fb111e 0x1f1c467833d067e))) (q (q (w 0x191c4958da70fca 0x104c6b441a182a6 0x15dc48d884b0a66 0x53c48381a318de) (w 0x24ac0d084eb0a06 0x20b451d891f0092 0x369c3cb88cf0682 0x10dc058819e829f)) (q (w 0xeec3398a011372 0x189c48f8b81184e 0x1245a087f3020a 0x197454585ce833f) (w 0x2a7444d87f507be 0x67c20c89231372 0x247c47d891d1682 0x67e48d86470c4e)))) (q (q (q (w 0x25cc4da86831241 0x18d413d8bc50f86 0x13dc1f583e314da 0x67c48384750af6) (w 0x14cc2a1853b0a8e 0xd0c47d888f123a 0x53c35687c7067a 0xd040a98da70f2e)) (q (w 0x26d20cfca3b119e 0x11ac4918ac7078a 0x226c5ce41a199f2 0x282c2ad8dc8834b) (w 0x69449182631a7e 0x130425c82d30342 0x203c27b80a5096e 0x241c237847f08f6))) (q (q (w 0x2d5c2bc81410aee 0x41447d891d033e 0x233c1a183411476 0x53c0a98da70f2e) (w 0x38020cfc84b0092 0xb3c1d4839304fa 0x67c0c9803b101e 0x1d4c3e3814f0d5a)) (q (w 0xcfc19e882d1b4e 0x233c447891d0682 0x21aa0a7c04906a2 0x15244a44193837a) (w 0x29920cfc84b1256 0x1a0c49389210b02 0xec0cf86ad0d02 0x2f14416880f0fae))))) (q (q (q (q (w 0xd0c19e832f059e 0xddc1d48a3b0682 0x189c467888f123a 0x1f943a985dd029e) (w 0x322a0d0c7f51516 0x1a0c66b89210cba 0x292419785dd03ee 0x189c4678b9704b2)) (q (w 0x1fd4545814f020a 0x335a0d2c9270092 0x6940d5c1fd0cea 0x28ec34086270bba) (w 0xb3c72041a18342 0x694020880e834b 0x233c0d0892b033e 0x1f943e385dd0c4e))) (q (q (w 0x35dc5cb40419b4e 0xac415d8b8f0d02 0x53c102804904c6 0x68608280411246) (w 0xac431387c91af9 0x104491820504c6 0x9060248105029e 0x148c50080b119b5)) (q (w 0x35e435f8c1b01e6 0x270c13185f10bea 0x41412081a10f92 0x248c0a782050092) (w 0xd0c46740418082 0x1060208a3a820b 0x53e1cb89d30d85 0x18fa0d0c26310c5)))) (q (q (q (w 0x179c2fb8ce317c2 0x1aaa120c24304b2 0xa46416825d8a06 0x18fc1a086170d7a) (w 0x233c1208caf186e 0x1fdc5838049123e 0xa42120c041124a 0x338c1a086170c72)) (q (w 0x16041208df30cea 0x247c46780491242 0x1a0c02089251246 0x249c0d081051252) (w 0x90602089250092 0xa4631f8db31965 0x18e4355850315c1 0x247c64785f113a6))) (q (q (w 0xcbc44342959be6 0x2ad432887b3055f 0x382c3d68a8b067e 0x248c2c087f70fea) (w 0xe26490888f123a 0xaec1c482630529 0x241a1ccc929124a 0x11bc22f84011426)) (q (w 0x342432180750bea 0x249464c8c37056a 0x10244fd43df8082 0x7bc0df86d710d6) (w 0x180419a82f9056e 0x84102820b16b2 0xc4c2d185e70ca2 0x1eb45838a8b0b42))))))) (q (q (q (q (q (q (w 0x1fd42db8a490e12 0x160410982790fee 0x248c65983891a12 0xf7c121826304b2) (w 0x23ec447891d0732 0x24940248927119e 0x2484120892b0082 0x82e08289291bee)) (q (w 0x17dc35780230c81 0x16043fb8b070bce 0xf7c12182631246 0x248402089250092) (w 0xe26495865f1252 0x382c58386b10bcd 0x98c49185810fee 0x179a1ccc9210486))) (q (q (w 0xcfc35885e500a6 0x16043fb8e0b160e 0xaec1cc82951246 0x197c33389290712) (w 0x24ac6fb89210416 0xd44467891d0482 0x249c02089250092 0x37dc2b74053852e)) (q (w 0x28ea029c0530417 0x18343618a490cea 0x29241cb8041124a 0x54462a42418092) (w 0xe265cb8048852b 0x41a1ccc46f1355 0x18da083c8cf0a92 0x41c4958a3b0ce6)))) (q (q (q (w 0x104492891f0926 0x26ac56484eb0a66 0xd0400a410788de 0x1da437482c1067e) (w 0x26ac25f842b07c6 0x20422b84591592 0x1e5c3bd8107101e 0x241c6d387f90de6)) (q (w 0x22ec46788fb123a 0x2ea200ac46f00a6 0x41e48f8b39052a 0x212c1ce80e51471) (w 0x247c29c853b1256 0x5440c28c5481cb 0x24940388a3a87bf 0xddc57843f18082))) (q (q (w 0x7f4142838887ef 0x212c1fb81b30a42 0x14ac49584cf0a92 0x246c08383df07e2) (w 0x1c2429984eb01ca 0x12413c8ac91356 0x11bc02988bb119e 0x203c245891f0ae2)) (q (w 0x1044928015091e 0x97c11e8240802b 0x124431866d13de 0x3961058041124a) (w 0xd2083ce350545 0xd04087882d0072 0x35c17c8a01066e 0xafc15e880f18e2))))) (q (q (q (q (w 0x1d4043808d0102 0x88c18982a10b46 0x2924107872907b6 0x174c53185cd0ba2) (w 0x233c2db81051252 0x1cb44938041124a 0x1fdc3d682790e7e 0x21e02988bb120e)) (q (w 0xaec046c125020d 0x99c12f80870c86 0x10449280490486 0x9e439680e51256) (w 0x5448380531176 0x14c04688ba820f 0x19dc2ae84da811b 0xf0c01d85030212))) (q (q (w 0x174c2e880451492 0x16c49484b5019e 0x1400587a7083e 0x190c4078087020a) (w 0x247c04682bb0582 0x9e439680e51256 0x5448380531176 0x17d402089251936)) (q (w 0xee1058107191e 0x1d9c21783a70d71 0x1f9414d8c0d08ae 0x1163fc877b1b4e) (w 0x1140928e35146d 0xc4c2d284b7078e 0x1744524820f0786 0x41449485d314c6)))) (q (q (q (w 0x23ec447891d0b6e 0x104492891f119e 0x14c45d87f70f5a 0x15443540459256) (w 0xd04040882d18a2 0x4944c1880f1096 0x11402dc6430576 0x23ec447891d0076)) (q (w 0x9e4072892b119e 0x5448380531176 0x323c02089251936 0x17c42fb85f50802) (w 0x97201dc20b020e 0x19d467184450c72 0x28dc5634045971e 0x1145c8880f0102))) (q (q (w 0xd0c4948341105a 0x116492891f0576 0x16dc7188a631475 0x1240228643010f) (w 0x249c0208925119e 0x1fdc3d68923002a 0x14c45d89070076 0x10404388ce808b)) (q (w 0x1fdc3d688bb124e 0x114495805b00a6 0x241c01d892304f2 0x233c47d888f123a) (w 0x14c45d8041124a 0x373c69c403b802a 0x24a417081f90cfe 0x14c4678343024a)))))) (q (q (q (q (q (w 0xaec31e828d0076 0x5402089250c86 0x23145e683bd1256 0x177400a8041124a) (w 0x44281882c808b 0x185c1a189290682 0xec48f88cf008a 0x5402089250c7a)) (q (w 0x332419989cc8023 0x1c6c02a8db50d06 0xcfc42586d5105a 0x260c1c7838b0682) (w 0x223c48e8e0b024a 0xaec45d8351119e 0x27bc49580490c86 0x9e43968041124a))) (q (q (w 0x14c00a80111246 0x28ea008c8cf1472 0x10449280110b9a 0x248c0658e30808b) (w 0x374451b4055924e 0x11aa02dc8bb119e 0x36ac0de40878146 0x45c0dd408d8e52)) (q (w 0x23404482f51812 0x301c38d808710d6 0x18445248313181a 0xb0415e8641101e) (w 0x24a42e9805b0576 0x23ec447891d020a 0x1c242ee804906a2 0x16941e288b71236)))) (q (q (q (w 0x9e401d87f70f5a 0x83c00885b700aa 0x540228921119e 0x10449280531176) (w 0x5620287ce8023 0x552008cdeb0021 0xee0de81bf0232 0x1061b7888906d9)) (q (w 0xa42022cd6b0379 0x35b435c40498efa 0x2ab421d8b2280a7 0x5c1248ab280ab) (w 0x1f2c0de835f0096 0x87450c87f90dc6 0xd9c54b88c880b7 0x2360a883770486))) (q (q (w 0x11aa072c53319d5 0xf3c587848b0556 0x4cc6298a34820b 0x2b72083c68b026e) (w 0x4261308c530d12 0x30ac52081070021 0x290409b8010824b 0x238467b851c82ab)) (q (w 0x2343fc837f0f1e 0x23241218151152e 0x234454682630bda 0xbc6348155000a) (w 0x2cc018846d0802 0x2cc0c28d4a811b 0xbc018846d011a 0x2360aa80050166))))) (q (q (q (q (w 0x18344bf84970efd 0x238436386130bda 0x73c4138c311746 0x63c0cd81d10332) (w 0x554003800511a2 0xaec634808d0396 0x2cc4e188c9056e 0x210c1be87248417)) (q (w 0xaec464820b02e2 0x31a415b89c30486 0x82e059815502a2 0x54429d8a150af1) (w 0x11b4468846f0802 0x5540b788430cb6 0x2cc10580331852 0x209c61889aa8447))) (q (q (w 0x11bc111818f039e 0x82c0198c290cb6 0x72c0aa8007000a 0x2b22046c0b3011a) (w 0x1f4458a418f8a92 0x86c58d866b1b1a 0x2382105c0050d4e 0x210c1058223831e)) (q (w 0x2a3c291846f02e2 0x1a9c019846d1852 0x2340598155000a 0x1f4405d82228417) (w 0x210c68388d508de 0xd9c05982b702de 0x614546803318d2 0x554105808d000a)))) (q (q (q (w 0x236c34087e08447 0x17a42c085f911ba 0x23843c68b070bd6 0x10043638cad0a3a) (w 0x101c2348055087a 0xadc12183670446 0xf6401988d718d2 0x2a34683884307ae)) (q (w 0x82c0c2816f11a2 0x5540a8808d11b2 0x308202ac0b3000a 0x42046c0b31912) (w 0x240c0318aa309ce 0x15409280b3011a 0x7dc608822682ab 0x11b4033826d0d4e))) (q (q (w 0x15409280b302aa 0x82e347801082ab 0x15405981551842 0x88e06482e882ab) (w 0x18ec58b8a0b1a25 0xae461085b10be2 0x2cc0468a451852 0x72a120c05502aa)) (q (w 0x28d412080ed0446 0x17c420e8b170c76 0x2342d8846d1852 0x291461082b91416) (w 0x2360aa80550166 0x88e0bf85ab11a1 0x99451a831b1086 0x11bc02a8155011a)))))))) (q (q (q (q (q (q (w 0x9045ff8a408483 0x5540468265146a 0x4cc008424180aa 0xddc514425d946a) (w 0x14ec54a8c9311c2 0x2902148c8d11086 0x2324148816b04ba 0x99451a8243024a)) (q (w 0x10542008cf900aa 0x2cc12084690bda 0x236a02ac155011a 0x30c416d808d98e6) (w 0x30cc51a882719c2 0x374c63081cb01da 0x49602a88cd0142 0x71a0aac4771355))) (q (q (w 0x88c50342418636 0xc6c0e58843140a 0xa5c4fc8129194a 0x49440442238022) (w 0x15ec29d847711a2 0x30c402a88cd19d6 0x281a092c223104e 0x71e0e481c70266)) (q (w 0x210c6d387970249 0x4414b81c70636 0x4940568c58824b 0x74c57941258022) (w 0xb1c1658bdc838f 0x11dc2bc8daf18b6 0x1e5c53981c71012 0x232c4698da70ea6)))) (q (q (q (w 0x267446c41c79102 0x6144688cdb0a76 0x237c2c381c71192 0x49402a88cd13b2) (w 0x4dc0e68151000a 0x552111c0ad0022 0x74441388091862 0x88c421825d839e)) (q (w 0x88e0928055119a 0x49402a825d1199 0x23442568b0284bb 0x2f4a148c5330a76) (w 0x100453c88d119b6 0x15e43cb87770aca 0x281405088090522 0x41c51a81cd00ea))) (q (q (w 0x71c4648c2b18a6 0x494111825d1086 0x444ec858711be 0x15446682970c8e) (w 0x1a2c467405595b2 0xdfc029410791ba 0x49632f8a9880a7 0x292a0e3c60d14b9)) (q (w 0xdd2111c47d0902 0xdfc5f2425d8672 0x1b603685ea8523 0x2dda150c34311e9) (w 0x1532165cbfd04ce 0xb5446343398cb2 0x7dc30c8a7c8713 0xf6617b8aaa879f))))) (q (q (q (q (w 0x19a21edc88d0d75 0xdfc02986b5098a 0x275a1f8cda70fca 0x280c0de43f79ad6) (w 0x46419e833f06f6 0x9e44d08e0b0e12 0xd741bc86d487f7 0x2df21ffc1b9141a)) (q (w 0x201c1ff87cb13c6 0x22c1ffc2790dca 0xfec1bd833f010a 0xfee6d387530752) (w 0x15c4516872f14ed 0x106451744078916 0x61c44f8a90882b 0xf40a5441d8016))) (q (q (w 0x19b411e89ee888b 0x111e20c897e847b 0x98c15a82351385 0x4be095812e856b) (w 0x104223dc4eb0d55 0x324063406180c2 0x1046047845a818f 0x19b42488a1715d5)) (q (w 0x2e4c33244918c1a 0x12d616a87fa892f 0x13061808b7f0562 0x1d0a26dcc4704f1) (w 0x10fc68645038586 0x33c142826a8a0f 0x153613084c08a43 0x21522aecc8b1265)))) (q (q (q (w 0xb044c145679916 0x173636e8e0a8b63 0x21ca2e7ccf50751 0x207c5644611811e) (w 0x187613185f08c27 0x72a31bc3e91ab1 0x3b605989ff01da 0x1f8231cc033151d)) (q (w 0x1a4c1ee46598d0e 0xfd600283f48ccb 0x11aa334c63b05d1 0x11aa33bc46d0872) (w 0xd9c6bf467f814a 0x1a260c287b68d03 0x1884352c1fd1975 0xf5c4e446219a32))) (q (q (w 0x128c61f46bd8162 0x174c32146e98776 0x2b409a81cc8ba7 0x4b422246f3830a) (w 0x1c1604f87a8825b 0x38ca077c0ef0399 0xe745b947258586 0x1d660c087a28e87)) (q (w 0x2f623bbc25f1935 0x5ac72d477d8aa2 0x3c600580f08eff 0x18723c6c00b0fdd) (w 0x34d424b40bd817a 0x1ba61e086e8892f 0x2ea3ccc81b0f75 0x7845c640bb949a)))))) (q (q (q (q (q (w 0x187e310861e8f43 0x3502194c3290951 0x6046d843af875e 0x18860ea8d6e8953) (w 0x366a165c00b0595 0x9d46a947a383c2 0x47634b811c8f6f 0x12a2255c00b0955)) (q (w 0xf441e144a9814e 0x1f260588da28f77 0x1f3e1cd83971ab9 0x11a23e8c58f0b45) (w 0x313a3f0c97f17b6 0x20dc48d4385870a 0x24ac0c7884a8fdf 0x26ac7218cea900f))) (q (q (w 0x20b63d382b49053 0x336a41bc1c30ff5 0x38bc31e482d905a 0x323c30782e70c82) (w 0x1c00580b485cf 0x21fe23b8ac8816b 0x25a2444c2a11191 0x226e46d88958686)) (q (w 0x25a2173c2e71665 0x244a44fc91718e6 0x3e245dc877011e 0xe4447b41238246) (w 0x12d2422ca67108a 0x369415c44b585b2 0x14b463f8530918b 0x1b2e20d86ca91bb)))) (q (q (q (w 0x13462688b9317d5 0x174a481c47511e1 0x11cc6db45d385b2 0x1e82499c5770af6) (w 0xd741ad804f04e2 0x6561f381948f43 0x23624a4c005151d 0x349c4b149739596)) (q (w 0x16f42dd88ad120a 0x18d4319858f0b72 0x1a14343801092f7 0x266e20284569333) (w 0x21224cec5811561 0x93454b49ad86fa 0x20be1a0882e9393 0x31424e6ce1111a1))) (q (q (w 0x22944a289010dc2 0x274e6cc889a9203 0xb924ecc2c30c65 0x2fc2145c28b019a) (w 0x392c2d042e58486 0x34b429d812693f3 0x1b52093cceb1356 0xcf419f8c07048a)) (q (w 0x10a421885e4848b 0x8cc11585a28853 0xfb422189d08457 0x23bc2c088ec87db) (w 0x274666988d88887 0xae461080331291 0x9344e349498166 0x27fe3be888c93f7))))) (q (q (q (q (w 0x280e5d88d830785 0x172a502c5870be9 0x1c7c12b4a078f66 0x28462998ac89413) (w 0x284e3068b531665 0x355402783c90ebd 0x10a41f0849f0936 0x23042c08c9108b6)) (q (w 0x2c1c50784051336 0xf863fc878f0fee 0x260239cc4010e71 0x4d44d3475f8b6e) (w 0x266e0588d9e9303 0x11b41b480310675 0x31a4058868d11ba 0x17e44ae49a7843e))) (q (q (w 0x269a2f4c5e90426 0x248c49382130802 0x266c12186911242 0x269e346821f18d2) (w 0x10b413e87730819 0x1f4628440d8b22 0x90c66482a28ee7 0x382c1bb8371142b)) (q (w 0x260413c872d118e 0x231c3fc86e307be 0x269c4638c81134e 0x1dce160877287bf) (w 0xd9c516872f0d89 0x17d45d685990fc2 0x23742b7848f0bde 0x10643488cf9088e)))) (q (q (q (w 0x2a72397c09f0d1a 0x52a4d3c48f0912 0x26ac67e812b0072 0x11bc4d384d309b2) (w 0x122451689b91382 0x1226246872f091e 0x122456485331465 0x14cc5cc448988de)) (q (w 0x254c2c08ac91326 0x252c49f8943128e 0xf063fb8b070782 0x25ea246cd69100d) (w 0x308c4ec831904ea 0x87c4638e590586 0x4ac01c8035040a 0x1cb4343892519fa))) (q (q (w 0x12dc6d387c704f2 0x24843fc879d0af6 0x270404f848d08ba 0x1a44237848f0782) (w 0x11bc2448a110d1a 0x356c29043c18e5e 0x122452a8c228913 0x17a4651448d918e)) (q (w 0xb4c16b82431996 0x2c4c2468c69056e 0x27c05c82eb0602 0x87455d87f7160e) (w 0x9c018833b0d22 0x27c343846b0066 0xb98d1a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1753270),(10,486447589735653418),(17,1712220),(27,1139543212648267957),(29,1012721392766761445256419581966),(32,8633923006042299809964),(34,2080587790),(36,76171219020335034714685615),(41,68726725247035),(42,100067303481398),(43,544755279439118145865691332752),(45,145657469730896578290034604044681771958290),(48,119860794843279),(52,131953543487662),(54,58830449360938),(56,1139547611097399503),(61,12322888955985366491143),(67,936862535235395729),(70,1080963972033273910),(76,563013732679901244),(90,927828394523099279),(92,23021327195924404201295662860515319031814014689354),(93,1139540462124204220),(94,1058470169796796589),(95,1777756),(98,1810649),(99,66498631664601462463430801),(101,359),(114,1810520),(115,134700644655253),(118,932341340871843987),(119,6936818032266620067982),(120,8634062628076712550547),(121,103366643761299),(122,133055739748507),(125,136354878382214),(127,1117024664419754118),(128,64381867629007709475594376),(129,8117409665079062012051),(130,626470506329972302883050610859),(131,12214747190),(132,56523997470041351514079371),(134,1135026962529230864),(141,549957784193497929607120731413282958934050),(142,126456119214201),(143,8855432564711244300430),(144,16107626608),(145,64987511238522682488291475),(146,563016481593196636),(147,981897978934591576),(150,7969961824273598414983),(151,100615582834826),(156,1753274),(157,9298086821201158496334),(158,1089987120515678387),(160,193521630543889),(161,30225580672271335293067278),(164,193521630511183),(167,1139540460647653546),(169,1753202),(170,5906227217),(179,122407096840672632358789126),(180,986403777450582091),(197,837756402579759239),(198,981871590655615111),(199,8389263389),(201,1288147151775547406),(202,386577386038335467288934415979709762609178),(207,14020660535082457153692),(208,9335137998015013806255),(209,193522435842136),(210,1657393389933256721),(213,9335174029561348718773),(221,157232243359766),(222,157232243359758),(223,157232243326990),(224,1058466323049865370),(225,139102986346675),(227,9335137998013403193519),(238,80273610948643),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194620672491619),(261,1892534),(265,517972787932512298),(266,10846928735012546469894),(267,10847144912192706764806),(270,416),(273,14315123807346273828881),(274,905332936777318548),(275,1035927981128999046),(277,196819494387753),(278,10215804678950112822160356924273177021203743819307332139276236253135757384),(285,76473450479740094089068732),(286,1139543212648169641),(288,55012028466727876987764790),(290,960732748074450555184060088354),(297,10994520702001000833034),(298,517946946456313882),(299,10994736881380184383498),(301,72846451628415734097707150),(302,842273747042099354),(308,1010267275345448851108805279782),(309,1053937981860438154),(310,1053944578930204810),(315,123616354679158742884614178),(316,432),(325,594274089530533616215502471304),(328,37782326473734976247775258),(329,586846450401634976841080094856),(330,10552501467353942458415),(336,136351924568119),(343,7302553858654636807933865796984872),(346,1058448728514699406),(354,932333094467477639),(357,73148682898672905106964619),(360,2271877479334687806636249575604240),(361,842269349196734606),(370,94011465785382),(371,626470506330030860124707995828),(374,11585118260682304167978),(378,122406174417886809864421391),(382,11289668611578937106450),(383,307042983687456028022492430370),(385,76473450448211049077776560),(389,1094477526070542490),(390,284383374490713567236697926273087931102226819888513058),(392,1089971177462849682),(397,6715331001493094449206),(400,6973693518111499796614),(402,8892357580805170086086),(404,544759813944144032382082695302),(412,1139531116610805917),(418,8633918497494601515146),(423,14462787815433876865048),(425,2515318405289453939240003852140578),(437,1523895),(449,981863889644167215),(450,14020088509751536082989),(452,132503030833198),(457,2515266397298923014271456770277404),(460,1712216),(469,30226244894692669781499910),(470,57491443542417847953778846112267059206),(471,2028471242300489109506482273075206),(472,9335137990317962666160),(475,14794739153262386675778),(479,623996742093032377856395141320),(480,4442377604710541834786740420878471),(485,1468216364308684806),(486,100957333674368742474727496),(487,9335169526511208628397),(492,517946396431958042),(493,76473745654670720771915854),(495,542282422376140263327848857735),(496,19109822912281631034617071769791774734),(502,1121528813870227632),(503,8412701699742960402574),(504,112434713450673575331061812),(506,1035945575932190859),(507,50031738740750),(509,247611886577249404253492232223),(510,12322906976431257542726),(511,136123914096138964260731154650329780404230),(513,8389353560),(515,76473450479740094760231119),(518,2211005499581924213504224828604426),(519,12175328513094859710474),(520,12322780866295170981919),(522,8670996659618042208395),(526,8634062628076712738963),(528,995415378242396298),(532,1630361895557537869),(537,34155844162791870029905949),(539,139104597278893),(545,8634112156672665083962),(546,7969898747490334834823),(547,1058466322848489614),(551,936862535235256395),(554,487304290122605574901487157182466651111458),(555,1504246261309063182),(556,1504246261309030414),(557,1504245711217672206),(563,936862535503691847),(573,136905574121561),(580,579418808948415062281202778248),(582,38884138080948517478020271445938077809),(584,76473450479738995181224081),(585,1085492868750647441),(586,2028404384168196360188290884845583),(587,132505983983792),(592,1522266157712302098),(595,481918149437308975),(596,8412557569709665673355),(597,8966104026350548803723),(599,1094495119531794579),(600,109412029908202684592807978),(602,8892357563211104788655),(608,596756014607177867081553363110),(609,9150404803113427607606),(611,120410617782426),(613,599233709255209296722970951818),(616,8892375604000712237256),(621,26391433527310),(622,66499000730108219589451930),(624,977399330599723210),(631,15052993573043099418649),(633,226506979254320),(635,297135835857880420980431011864),(637,1026940026482163865),(638,1121521666105204940),(641,13577366650333239574575),(642,66496823744058005826723980),(643,111611974221965),(645,136354006220952),(646,307045703955184262902748741698),(647,1117012018358452376),(652,1558296054712647754),(653,1085481322938507406),(654,1558296054712582170),(655,1558295504352788506),(660,1085496717980852429),(663,990912328102002771),(678,596756014607177867081553330315),(683,1139536064882999453),(686,916146359274931756155043266610),(687,193521630511121),(688,932333094467453063),(689,68727262109756),(690,1504245711217238030),(691,916146356987535491015058538524),(692,788217356233130129),(693,12765709898993713274909),(694,43433863667734),(695,16242229475),(696,1085492868750647503),(698,193520221225040),(699,23623073880),(700,23623073872),(702,1711436585663037499),(705,194621209395299),(706,76473708765672976156090523),(707,1859799),(708,9335169527061702738093),(725,6107562013),(726,128106460790951),(727,129207784136843),(728,68722631090193),(730,50029859676174),(738,2535600816102142132265419658395682),(739,931039717331005828323848421448),(740,13282196222757367775272),(741,13282196226605859799080),(742,131953073455164),(743,11807051246232075632688),(745,1121528812326477993),(747,1117024664621465800),(748,1117024664621465768),(749,1117020816129196200),(751,14631231578),(752,7708172341677700124820318760296474),(761,1062978719373934731),(771,14905473674646081077292),(772,307042076882487431396084695084),(773,13429788193594314162220),(776,8486213898727913283599),(777,1135026963468648478),(778,1139539913509036205),(781,1121528812594897041),(782,1062978719843836079),(783,73148867591322213893497014),(784,4462667441652123926058495919726737),(785,1135037413930401964),(786,9298240006267967209642),(795,36271648864106049949761570),(796,70730204160208885702017159),(811,1414162721406165018),(812,623994626214575608730134053047),(813,1058466322848465038),(818,1035937878814154886),(820,8744698040578771058832),(821,819754099772031030),(822,1139543212648169648),(823,1139547611231781052),(824,136351656935452),(827,113813212414094),(829,131955220938833),(830,203417369329699),(831,936862535235526801),(832,8080525187430506422427),(836,8080642281020952273055),(844,111830102944390724457275474),(849,9335137998015013953709),(850,9335142475223409205418),(851,8633913992245169733770),(859,1085487920612253835),(861,1139547611097399374),(862,8080642292017880490119),(869,8412701699742826209419),(870,14351864145614343323654),(871,8486466158039661658246),(872,14499438098204019736582),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,131953073455153),(879,132506722107441),(880,131951059410991),(881,3514655),(882,3547451),(883,986391134678106271),(884,1139531116678127770),(885,3186959),(887,1582191371073917348503010435743750),(888,3318031),(889,8080516178032161185927),(890,1139531116342124698),(891,14462490561363849658374),(892,8633913992795529773222),(893,1135043460169924701),(894,3416349),(895,3514653),(896,3383583),(897,6752269527285920596103),(898,1085481323139833991),(899,5030334721471071440674099223167000),(900,3547423),(901,14499591230488700059682),(902,68727060521007),(903,14794739135668052885538),(904,62129386946608),(905,3187043),(906,175929444237329),(907,3186983),(909,3186987),(912,3350827),(913,14020088508102268911676),(914,8855491099951259574315),(915,1117024664621465777),(916,463901001343385614),(917,24181431311148993462222862),(918,3547439),(919,4766908539280518689890931901079687),(920,3186995),(923,3350835),(924,1630433370859987042),(925,3449143),(927,3547447),(928,70729798237272470224715911),(929,1139531114798792861),(930,123616354679162591376637986),(931,3449191),(932,1040449725315760270),(934,8892393606303452627088),(935,932341341543014539),(936,7637740263871517638790),(939,114363102093451),(940,842260551895662620),(941,3547457),(942,114363102478471),(943,1612416773058781282),(944,3187015),(945,14647165200672710262850),(946,3219787),(947,14942313105852063088706),(948,15052993570294320398402),(949,3285329),(951,1837511533753065478),(952,3318099),(953,130869909619361766283927569),(955,1085496717980688557),(956,481935193277063182),(957,3514703),(958,9335169527061702992077),(959,824246153520504977),(961,80273610948709),(962,11585037196439035723823),(963,1035908187906162790),(964,3383643),(965,104576031414278396255133725),(966,76473192009125538680750227),(967,3514715),(968,2515266406971510306941989988876316),(970,1657386792527724561),(972,9150670557827942711496),(973,544999333566283856),(974,3514721),(975,76472970648196653763477643),(976,52174349017582079009859655311515041832),(977,20605305834445075151186452002658992134),(979,129207784038539),(980,1085481323139809415),(981,1085485721589465289),(982,3481959),(986,13208332681418425950255),(987,901317066687058524539715969067),(988,1080963428250878096),(989,8412670174545703395463),(994,1116972981198831736),(996,932341891634372743),(997,2080587798),(998,1859767),(999,1139535512979595432),(1000,1612345298226266150),(1004,1053922586415644778),(1006,193519952723999),(1007,932356186829086879),(1008,8744783628215493673102),(1009,623996742093032377856596476104),(1011,563016481593065532),(1012,626472622171585122908306514120),(1013,14020088512500852293692),(1015,100953939995950404038418446),(1016,62129655382064),(1017,8929210537655454359691),(1018,420),(1019,424),(1020,428),(1021,1026919683100868776),(1022,12987624833859011608668),(1024,927828394320977935),(1026,1080983771161509969),(1030,13651540937845836177511),(1032,544997683292143664),(1037,16175112400),(1039,1135026963468754974),(1040,1116978479696125980),(1041,711652312129151006),(1042,8080642289266014240910),(1044,1135020366265188440),(1046,71032730812578761746538665),(1047,119856968712247),(1050,626466576730762747728709083290),(1051,9335079442970366541992),(1056,13577348635934797389872),(1058,138550948626493),(1062,138553096110173),(1064,1085463728873414795),(1068,990912328974688403),(1072,118211325395022),(1073,1139543212648317098),(1080,136353267761230),(1084,63779392602162),(1087,6174662673),(1089,87421711687819),(1091,891425031574052344718489354278),(1092,136351925583930),(1094,9335137998015148269772),(1096,108807751488355204078362664),(1098,136355548889143),(1100,9298001285247925452954),(1101,136355549462640),(1103,1117024662808625240),(1105,792726452680319022),(1107,199018785882147),(1108,968361891486376071),(1109,968370137823649937),(1111,8634058125577939419334),(1113,1135006073687965820),(1115,1058466322915647686),(1116,6715263390866586460175),(1117,8855364983772758269967),(1118,9298240006262598221958),(1119,50583642456090),(1120,481935743771099215),(1121,8634067138824709456076),(1122,7637758287067730985106),(1123,1425454),(1134,8929210537655118545042),(1145,7505387856700126030729720984199195),(1148,1085468127255666827),(1152,130875075059018910893596686),(1153,1080966170586767418),(1158,927840490828922958),(1162,9298276038911934242894),(1175,11585073225236054728730),(1177,123323420671525002253295682),(1179,626472622208528154501192302766),(1181,856730678146176996341057290266),(1188,579425459663898571157869510815),(1203,851206721006551054),(1209,136355146809450),(1210,1504264403250921542),(1211,196819561537603),(1212,196819561537571),(1214,113813010628689),(1215,113813011112078),(1216,932345738851205255),(1217,8389001245),(1218,1117024662808887388),(1219,50031738740758),(1220,792729752356134955),(1221,86447346669393529881427990),(1222,1058459725644046478),(1223,932357836364963985),(1224,3449209),(1225,13356005721448725102666),(1226,69520134529876093897367686),(1227,71031291808897980798419078),(1228,249),(1229,8670902062582974505095),(1230,108203325485551235583762502),(1231,8389328925),(1232,2080555022),(1233,954879131560116373),(1234,544999334170386520),(1236,76473708761182573486997692),(1237,720976),(1238,927827290380279867),(1239,1080990364070625361),(1240,788217906391629963),(1241,968387730009702535),(1242,517972787932479526),(1243,270242369075757070),(1245,3416427),(1246,563012083009781840),(1247,544997684231667760),(1248,1026937277300465809),(1249,1058448728514674830),(1250,2515288693821595256373964144181282),(1251,11142297321521979711530),(1252,481918149437284378),(1253,1080983767806247005),(1254,8043618185727237677083),(1255,1080949679992578107),(1256,8634112154473641828406),(1257,11807033231835310555183),(1258,106393515870362346353270864),(1259,1288079525166702606),(1260,1657386792527724591),(1261,11142315338119512449038),(1262,2170465435547780508135207559380998),(1263,335),(1264,1855549574514081840),(1265,117570471193471488694116358),(1266,981898531575742554),(1267,7932924206644854997131),(1268,109962371203209),(1269,1558314196654440474),(1270,1058470171273437386),(1271,1139543212648366288),(1272,7490080713748104462364),(1273,1139543212648317130),(1274,72846414644858892733243558),(1275,1139513522008596634),(1276,7261360160768999016160686343028808),(1277,91277847448039477437923375),(1278,117657408512079),(1279,626472622208528154501326790873),(1280,117657543196806),(1281,8670996655769617293516),(1282,129207046324394),(1283,15053083657681976754216),(1284,14905446625006609326090),(1285,96218677321870),(1286,117570471175457090184601610),(1287,3481935),(1288,1810512),(1289,76473450479738995382894798),(1290,91281795357570457741426735),(1292,3416379),(1293,8043483057952845250653),(1294,1134987379708313724),(1295,8523382168583667310797),(1296,1139539913509396685),(1297,1139531116141191322),(1298,6936818045460759527558),(1299,3481903),(1301,1657386792527913033),(1302,1139536064883155144),(1304,1058448728581857422),(1305,16980418780),(1306,819735405792378934),(1307,463901001410535438),(1310,9335079442422691348680),(1311,3416445),(1312,932341340804694166),(1313,932333094467510411),(1314,932341891634380959),(1316,117659825176744),(1317,14315123807345938333762),(1319,720663362091032723),(1323,842260551895662682),(1324,842269348257251467),(1325,43432789852177),(1327,3416411),(1328,968388282987126926),(1330,921139219441970303187357696050),(1332,1035930179346415677),(1333,1058470171944280203),(1334,1657386792527921231),(1335,927821796849270862),(1336,68916704763853643288092819),(1337,193522167308361),(1338,8633787858466026315806),(1339,1139544862318485724),(1341,842257802512646278),(1342,9150670557827942449320),(1343,8486340030308973068315),(1344,132505715417264),(1345,3481969),(1346,131955691233424),(1347,1040445877024571527),(1348,8389091376),(1349,3449203),(1350,70730204160225930347012234),(1351,8634058125027579117706),(1352,8634062630277010899082),(1353,986391685037899935),(1355,32989308600346),(1356,68727262249052),(1357,8486484158686758821927),(1358,9335151511563212128460),(1359,986406529451647123),(1360,136350045495326),(1361,932332544376094859),(1362,1589839395724034140),(1363,933990),(1364,9150521906047507890285),(1365,32438948806682),(1366,8486466158589753508040),(1368,13208413754460270772294),(1369,2028404384168011861222355525255174),(1370,15089999657227509891106),(1371,94904624852840169098043423),(1372,9298275992726473170974),(1373,3416435),(1374,12765561280205473407007),(1375,11142315338119445266446),(1376,16644890744),(1377,16643981414),(1378,2039910),(1379,983142),(1380,753744),(1381,136355146186807),(1382,16643981366),(1383,1117027414004408500),(1384,2039922),(1385,16644989048),(1386,983154),(1387,933943),(1388,933942),(1389,136351656951838),(1391,657603620183785518),(1393,4103505916690493054526937070523963172245274690),(1394,13651153631026661179442),(1395,16644243511),(1396,68727597662268),(1398,109412398870107956041179215),(1399,1288072926217846801),(1401,100065759666230),(1402,16644489368),(1403,9150639005139001606187),(1404,132506990485703),(1405,16644874422),(1406,981886983818403975),(1407,145657470096019569166547312004427082432546),(1408,990912328639144083),(1410,626466576730762746629197480078),(1411,3481963),(1412,563012083009585200),(1413,136354072313911),(1414,136354073067610),(1415,1139543212648112304),(1416,120960976576539),(1417,7505115550093248009750285254524978),(1418,139104060407989),(1419,130303873360014),(1420,103915594293390),(1422,932341891634348167),(1424,788221204657979531),(1427,114852565067372739238002739),(1428,1117013118272299128),(1429,96768164479022),(1430,9298240006267967611082),(1431,9298240006267967471818),(1432,792729753094414482),(1433,76473450479738995181469900),(1434,517249969260297448407461202620828797698114),(1435,121510666248348),(1437,932345738918355079),(1438,11584825526706189361181),(1439,13577366650333239771215),(1441,120960976511003),(1442,76473745632148873740386504),(1443,76171182131347190535807180),(1444,1080977170870444062),(1445,3506207),(1446,96768768688143),(1447,9335169527061367455956),(1448,544757697290793403921059741836),(1450,7383693401798483610300883088785451),(1451,193521630543951),(1453,114852565094406983399596124),(1454,277331515939561726010775109666),(1455,8892393618398818992328),(1456,132506990485680),(1457,130305953980587),(1458,168229171781655),(1459,511804786775564539325184919369362681987138),(1460,111838108835827811588194388),(1461,1085496717980950733),(1462,1630361895557636173),(1463,13318999609771288756258),(1464,76473192009122789901680778),(1466,1089975025887764626),(1468,8929066404872709161106),(1469,136354006221005),(1471,1085468127255675049),(1473,8486322008206566809616),(1475,1085463728806281351),(1476,599233709292125307270466224332),(1477,1026942225773822109),(1479,1139547609687875765),(1482,175930249535536),(1483,8929070911221921120426),(1485,247605539200129040543652315146),(1486,63779392733266),(1487,1139543211641249949),(1488,7969754636150751019153),(1490,911200342474988358849300062256),(1491,130306826453197),(1493,896344759624742151614636867626),(1495,8486479672687237652682),(1497,6936818045462168944774),(1498,71032730817082911062605962),(1499,13208386729564038815814),(1501,8412701696994047139994),(1502,7932942221043364503687),(1503,76473708738656327737770163),(1505,842269349062525062),(1506,15089945614031377539106),(1507,13208413748962376736809),(1508,113808983597131),(1509,2434178864865653283477311055216692),(1510,9298244509318241714379),(1511,1338782651207984607975840436797446),(1512,8597119600884155211944),(1514,13355924648406880313355),(1515,1855549574715605080),(1516,9335169527061703000269),(1519,626472622208523650349258932396),(1521,824246703410593939),(1523,563012083009732650),(1524,16644751512),(1526,76473745654662473696542925),(1528,26391433527334),(1529,9335169515515353694236),(1530,6973711533054328791094),(1531,6107537434),(1532,1058448728716075162),(1533,8670811983992216232071),(1537,123615100291544634567647238),(1538,208915598639157),(1539,14315123789751940145186),(1540,122407096840658888262115334),(1541,13429788193594314203180),(1542,14905419600110645796898),(1543,102816485294234),(1545,9150427321111833264248),(1546,15089981642828396462114),(1547,1139531114798727325),(1548,792729753027223687),(1549,1058449279075868826),(1550,1085463729074946190),(1551,932356186829086859),(1552,8486322025257252274310),(1553,7583793199),(1554,896312544523829383),(1555,120960977551507),(1556,936862535235526815),(1557,6899902026121131114550),(1558,1892407),(1559,12214796342),(1561,716156463526002742),(1562,8117414157133615882380),(1563,8597218666330316988586),(1564,7637771781922016583734),(1565,1139543210836074669),(1566,968388282986668167),(1567,9335079442422691332250),(1568,1630433364417462314),(1569,1103514961828012178),(1570,9150670557827942441133),(1572,1135011021960085660),(1573,98416425255046),(1574,579425458483194356600140841094),(1576,1072086299601816100144589037582),(1577,8929066404873044705419),(1579,7933036814229268979851),(1582,968361891486474387),(1583,1121528813870096557),(1584,986376289995858059),(1585,2089335797133173826439968242941962),(1586,13651113095330943262802),(1587,11031603344631304355874),(1588,932341341542989959),(1589,62870636662092568835793031),(1590,563013732679901276),(1592,29922832695026112912244742),(1593,7584022607),(1594,1121528812259319953),(1596,1441220604195102737),(1597,1139531115805270173),(1598,1121528814205788361),(1602,8634058074443668545626),(1603,792726998207307791),(1605,13651113095330943262770),(1606,1121528814205796553),(1607,129207784546474),(1608,12765628834750780792858),(1609,27808651491857247890653213),(1610,7600896314770914394139),(1611,8855274911783164182555),(1612,8486322025807343861928),(1614,1504264403250921486),(1615,7600878300365559554063),(1616,163425616307353245215308726278),(1618,788217906391621767),(1619,986376289995923603),(1620,8707800051580771631158),(1621,8412526042313250930856),(1623,846779546095444138),(1624,9335169527061367193780),(1625,9298244509318241452204),(1626,842260551761551502),(1627,986399381686542483),(1628,87421443252359),(1630,9335169526511208620205),(1631,968370137823658119),(1632,842269349196808334),(1634,1139543212648366256),(1635,297137347494716228791800496162),(1636,963857191339941903),(1639,510083890325488161882828259462),(1642,564566551271195428713596698780),(1643,9335151511563211866284),(1644,1139513522210095274),(1645,71032730812578761746538634),(1646,1058470170803527855),(1647,788223404620783751),(1648,96768768532615),(1649,1139547610761617589),(1650,1085496717980590253),(1651,13577348635934797389871),(1653,753752),(1654,1139544862318485692),(1655,911198831170329092483483123760),(1656,990912328639144093),(1657,13355929156955920621615),(1660,1058466322915647630),(1662,136353804386393),(1663,581900130816564151434351984796),(1664,96768768655499),(1665,12282216478),(1666,128104850071694),(1667,8634058125027780444298),(1669,1080977172481056822),(1672,193520154042445),(1674,626472622208528145703354466485),(1677,128657693171867),(1678,120410617364573),(1679,824254950418817166),(1680,8855256877040266960950),(1681,13208386729564038815782),(1682,8670996655768945770638),(1685,1135020365459718225),(1686,927827294809628700),(1687,1288061931101593614),(1688,130305752514731),(1689,623996742093032377854448730280),(1690,16175112368),(1691,1012654900665982928595003195398),(1693,1026919682631098536),(1694,68916852234211894783967389),(1697,247606446115881703097323814922),(1698,1085481323139948679),(1699,6752296548333794738314),(1700,50180425894264476946820393908281098274),(1702,792727003308638254),(1703,1116991675178483832),(1704,8671005660219421343883),(1706,13355924648408021327914),(1707,1058449279075877039),(1708,36271648864101102147436578),(1710,124806650757288),(1711,8412557571359201657000),(1712,9298249016208954138736),(1713,1085497266528452713),(1714,9150404784419448447030),(1715,65893947393870761792094364),(1716,990912328102273181),(1720,8892357563211104788625),(1721,481917599077490714),(1722,111225787635561995961163824),(1723,1548336),(1724,8670987630975357599883),(1725,626472622208523650349258932401),(1727,8080516174183870578843),(1728,1139513522210095258),(1730,8486430115490425069607),(1731,8486484121854260568154),(1732,136351656837136),(1733,8633913996085943459883),(1735,1035926881885814886),(1736,1630433370859986986),(1737,9150620988537844391975),(1738,11807033199946923212847),(1739,3367548648892260790728930442054176270729756678),(1740,175929444237359),(1742,968367938397724810),(1747,413),(1748,14942425704639981224002),(1751,15052993575241854238749),(1754,747805852612901954708832616486),(1755,15053106169082238533698),(1756,10604183582),(1758,9150638968851158327395),(1759,132503030800430),(1762,1666447868389384290),(1765,8670956117324985655441),(1766,93469629595694),(1769,788217906391629969),(1770,1914089222441812010),(1771,932341891634380939),(1772,1058466873409659027),(1773,2535600816102142060197929076195362),(1774,14315231909132372639788),(1775,1414190210337841178),(1776,932345739992227975),(1777,9335174030109359808685),(1778,1058466322915647623),(1780,2039994),(1783,68723436568618),(1784,1288055334031802385),(1786,76472675437228434505547921),(1788,136353804386384),(1789,32989308665882),(1791,309515236398254127625273671714),(1794,2292159898610926742703633380810786),(1795,3959816221),(1797,491568),(1798,1450044),(1799,1135007167763120182),(1801,76472675473257231524511897),(1802,1139543212647948381),(1807,1116992775227015336),(1808,1139540462795194525),(1809,8486484144393913065499),(1810,594245071879327059109264850984),(1811,1135035763588415581),(1813,12765628834200219279389),(1814,1026919682966642856),(1816,108203104088588605979025455),(1817,8855491099955487432747),(1820,1135043455740772441),(1821,8670987639219748421766),(1823,1499256),(1826,1080949682140225564),(1828,842273747645841542),(1830,9298212923639857995875),(1832,1117012562409136157),(1833,13208765039629923311714),(1836,1360149213027319846),(1838,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100405c87050cb1 0x1cbc348817b11ba 0x2e61ef83c10d1a 0x134e4ae839110a5) (w 0x1f8c6d387e5033d 0x104c543872f0172 0x27c1e0875d07a2 0x1a1c002800707be)) (q (w 0x32c46bd82928173 0x67e313848d06ca 0x206c3cc8d710525 0xa5c0cf89248527) (w 0xadc1b18d7a833f 0xa4c0cf88c718d2 0xcec18080b90672 0xcc01380310d0e))) (q (q (w 0x2a1c397868d07a2 0x1c1ef809f0782 0x28cc41b40b9800a 0xf0405c846a833f) (w 0x2e600383df013e 0x17dc318890110ed 0x1f1c15182430be2 0x369c03a80af0e5a)) (q (w 0x1b7423588af04f2 0xee41e883f9118e 0x17642eb87270f92 0x16dc346856f0d0e) (w 0x227449e87728527 0x203a19cc81511fe 0xce44bb89790ee6 0x1eb413c886b123a)))) (q (q (q (w 0x2edc49143398fee 0xd41e28921124e 0x1fdc3d68339026a 0x8e411f8d05118e) (w 0x16dc3468d070bb6 0x2e400286910d0e 0x2c419c88c686cb 0x1a442db8365015e)) (q (w 0x223c0a1886a8673 0x3324407891d11f6 0xce44cd88c70287 0x8e411f803486cb) (w 0x2bc09a8d450bb6 0x1a44149868706ca 0x16c449542398172 0x218c11fc80f1096))) (q (q (w 0x15bc4c0816f06d2 0x266c463868d0d22 0xc419d814306cb 0x266c46382390066) (w 0x1a4405c82930672 0x25bc6ba89608287 0x248a11cc95912da 0x8e44908929133a)) (q (w 0x1eb419d83631af6 0xf1401881f90f8e 0xaec1748da70fee 0xadc3438259151e) (w 0x87c634899b0242 0x2e434680050162 0x310436142398d22 0x197424f823f13ba))))) (q (q (q (q (w 0x194432a898102de 0x8ac1bb831910d6 0x248c61187730b02 0x248447d888f1236) (w 0x9e44638013101e 0x24743fb8b070f5a 0x8e410e8abb124a 0x1a3449380b90d22)) (q (w 0x814172836c847f 0xc454742938676 0x18e2172c0050052 0xbac172833b0056) (w 0xae05c8005047e 0x1b744638d770525 0xa4e36e8d76847f 0xb9613c872d1429))) (q (q (w 0xb9414ac29506e1 0x1fe437186dd118e 0x24a2172c2390526 0x17dc490892519ce) (w 0xb944c083690be2 0x369c3e388c70ade 0x1a1c34686910472 0xa4c1b642e58056)) (q (w 0x28542f842938bda 0x4d4018846d0526 0xac172823f0052 0x231c36e82790e5a) (w 0x1a34348856f0472 0x11bc3438df88057 0xa4095803108d6 0x21ac4ea8b3a8473)))) (q (q (q (w 0x23ec44789290ee6 0x9e43ce891d101e 0x1a1c23780b90ff2 0x1b8c1bb8294847f) (w 0xcec1b287f91c16 0xb8421282350bda 0x18f415d828d087a 0x8e411f875d0c86)) (q (w 0x50c05c8005118e 0xc0452441438056 0x31a412c82398676 0xc410f82b705b2) (w 0x2c405c8005151e 0xae01581431336 0x24ac0a1c5390249 0x17dc21e84250c1a))) (q (q (w 0x24a4493891b0f32 0x2e400287a90eba 0xac247868d013e 0x2dec26a87ba847f) (w 0x8d43818ba1006a 0x34c14582e303f6 0x34e04f80390256 0x9f40f7847f0ecd)) (q (w 0x16e467389770862 0x12dc2e784d3137e 0x17b40ef83c31962 0x90c2448bf1131a) (w 0xd41e88d671252 0x231c1718229046a 0x1eb46d387c70256 0x75465c891d0fee)))))) (q (q (q (q (q (w 0x382c18c837700d2 0x1d6c00282bb0eba 0x34c05c868d04f2 0xac04f8039047e) (w 0xa046b3403597d2 0xb8c0fd803480d3 0x382c1bb875d00d2 0x75465c80b90576)) (q (w 0x2fa4015823f01a6 0x1a6283875c806b 0x1a4147828506e1 0x7540c68035019e) (w 0x8fc65c80b901a6 0x2fa4015809f0072 0x1c4418c8706806b 0x24941618c23137e))) (q (q (w 0x2762034c32d1242 0x24940348c2304fa 0x369c3e3803508de 0x231c5f4813f047e) (w 0xb4c11c40358d22 0x1454780311a3e 0xd410f8bfb0172 0xcea015c02b013e)) (q (w 0x1a1c01540359abe 0x1a63b982788057 0x265205cc0050e81 0x14a069c0050156) (w 0x6365448ac90c5a 0x8d65fc8c491835 0x26aa11cc1f90f71 0xc3211fc2c31022)))) (q (q (q (w 0xa061a4834b0d3e 0x1e5c2ba86290249 0x2ad435a42859b4e 0x8cc41f884f0c52) (w 0x18cc18c82768517 0xc5408d42778d6a 0x9dc2fc86050b8a 0x170c6db8da90516)) (q (w 0x213c4d286a10466 0x150432f8847107e 0x369c3f287db0f8e 0xa0208dc7f51516) (w 0x1f1c3f2811b09e2 0x211c41f884f1b4e 0x46e42d85410cbe 0x369c3e387e50501))) (q (q (w 0x197c423883f109e 0x9de42d84ed09e2 0x9dc6d3828517ad 0x46e42d865f0236) (w 0x1f1205ec0bd0c49 0x28c213bc1370266 0x1a14008428580ea 0x7946aa88a08517)) (q (w 0x1f5c1f8428f83c2 0x37bc5e286490527 0x2c1c2fc82ed0bce 0x26413c86e50fee) (w 0x2f14149429586fe 0x2f1423f87688527 0xb4e19e8053085e 0xa543248bcb0c61))))) (q (q (q (q (w 0x2a0c17685e71bde 0x9e437287f7160e 0x10bc1bf8099098a 0x2bfa14ac5f900a6) (w 0xcfc217829507d2 0x1fdc5418b090c62 0x14c1bf8099098a 0x1a3c09c42958bf2)) (q (w 0x1da42dd895b05c3 0x264262894d120a 0x23d42fc805306fe 0x2db42c08cc685c7) (w 0x1fdc58382e30766 0x17e41498bc500a6 0xb3445682c911ea 0xb4c4de4293929a))) (q (q (w 0x241445682950526 0xdfc04c84c5129a 0x23d44b185f900a6 0x11dc22c4293867a) (w 0xcf40f786d7003e 0x237c4a68905115a 0x81419b822f01b2 0x291448b82b1190e)) (q (w 0x9e439f88df0576 0x21ea14ac7f7141e 0xd5440e8e0d1312 0xa52169caf711ea) (w 0x21ec1698e0b06d6 0x92457b82510486 0x23d41aa835712c6 0x6ec03c89e2852b)))) (q (q (q (w 0x376c3cd4079837e 0x2f2169c62b0c5a 0x10545da40bd84c6 0xb962aa8d6885c7) (w 0xba61cd86190d8d 0x26ac29a84730ed1 0x1e7468884ef19d6 0x37428f42ed8ff2)) (q (w 0x1fe43c7815f0f96 0xc3620089ea82bf 0x267c0c786ff0329 0x2b6218ac5490ff2) (w 0x2a9a19cc96d0686 0x10c44e243658b3a 0x5b60b689b08767 0xa601780291385))) (q (q (w 0x6f21e0c475031d 0x382c38482bb050a 0xc0c53b428584f2 0x6640cd86c68607) (w 0x8ee587823a87bf 0xfc65b080bb0c81 0xfe62368067151d 0xf7436780671a0d)) (q (w 0x10c669b84ee87bb 0x2f1455a831d0131 0xce65688338863b 0x33aa244c32d15b1) (w 0x7bc6d4876709da 0xd2c163848108fa 0x88408e448d8692 0x16b42354221843e))))))) (q (q (q (q (q (q (w 0x8ec33642b7856e 0xade15b86428477 0x1e621fec9df07f9 0x1952262c3b90c2e) (w 0x1b343b182f3093a 0x182c17f87bd0f7e 0x6c13d82310c56 0xa9c5f883e5009a)) (q (w 0x1eb413c872d1a46 0x10b410e8abb0fee 0x262179c58100da 0x1a2c19c40998cbe) (w 0xddc1d38ba4893b 0x141e2c08aec89b3 0x292a148c5390521 0x21e2290c5350a6e))) (q (q (w 0x15d617b83d91622 0x15ee404807f1199 0x16b640e807f122d 0x52c11280270085) (w 0x160419c402789d2 0xe04178835c8087 0xa540ab885a844b 0x1a2c021806c8703)) (q (w 0x256c121826312c6 0xf5c058846d0802 0x16c627d8af48087 0x14547852509d2) (w 0x253c1eb846d0cee 0x1fc44b445c38162 0x170c30e85f70c76 0x2cc401782bb0b0e)))) (q (q (q (w 0x11bc003804318d2 0xbe1eb80b108d6 0x3242f8828d0cd1 0x9dc2b08a0b0b0e) (w 0x1432d8191148a 0xf5c058846b000e 0x197436489708087 0x179432885f70d62)) (q (w 0x1fd43fb8a8b160e 0xbdc2c0825506ee 0x2e434588df0672 0x5444ad89631a36) (w 0xf5c058846d0802 0xa444b8428d91ea 0x15840cc819b0d8e 0x6441218d3104ee))) (q (q (w 0x196c021893915fa 0x140a888f5051a 0x2c42368401000e 0x1a4c017404387ae) (w 0xccc3e5402f8086 0x10e54783c5136a 0x1a2c19c85b500ea 0x256c0a8826312c6)) (q (w 0x216c46f8c1310f6 0x1f140c3893902e6 0xa120c8c68f01a6 0x66643d80f306ee) (w 0x66e5478d070cc9 0x1b8c0de80751842 0x1c0a881990ff2 0x5f443d81870016))))) (q (q (q (q (w 0x258a0cccac30b3a 0xce42b789b519ba 0x307c3468205078a 0x2ac03280d30572) (w 0xbc494428592b6 0xa1656082850f8a 0x1d405981bf10f5 0xaec6bb80f2851b)) (q (w 0x1d3c05887c50562 0xe7442d42919416 0x24e467585b50df6 0x52c27584fb098e) (w 0x253c08a89291072 0xa32074c0e901ee 0x3a419b873d0dc6 0x3cc1ba82eb1896))) (q (q (w 0x814059887b00ea 0x2c43e28199046e 0x86446f874f1416 0x2b0464c40e98522) (w 0x303c1848d4f0512 0x3a40cc80f306ea 0x375c05881f28333 0xdc46a782891632)) (q (w 0x3a60cc80e9181e 0x3a607481990509 0x6664b187791271 0x2b52142c2bb0561) (w 0xa14705428d8c8e 0xa341bb8b75043e 0x1f12142c371000e 0x2d32148c28501e6)))) (q (q (q (w 0x1abc4b483e1096a 0x22b44a689050a0e 0x1fd45458651129e 0x160420285e505d6) (w 0x2bd215cc7f7160e 0xf8443d8075196a 0x1b0442d85330f16 0x17dc15c8971073a)) (q (w 0x253448284050bca 0xc141848917115a 0x1e3c14882850f8a 0x19743fb8b070ff2) (w 0xce44ad85810ca2 0x3a43fa8a8b051a 0x2a4449c43e185d6 0x1f1407b896307c2))) (q (q (w 0x25c21f0c0e9050a 0x216429986bf0d72 0x336c30e85f71252 0x3a46d387e507c2) (w 0xa143e2828d0ade 0x2f2142c29106ee 0x258c3d3882d04b6 0x245c4a789710572)) (q (w 0x16d212dc93901d2 0x279c650887b0116 0x17944948275093e 0x16042028d550caa) (w 0x216c10c8d7912c6 0x2c1c12d839d0f3e 0x24e43fa87f71516 0xa5c1a8894f120a)))))) (q (q (q (q (q (w 0x303c023856f122e 0xce41758c5306e2 0xa14146895b01d2 0x8647068d0084b7) (w 0xdc41bb894f0f3e 0x1c8c0b489928523 0x3741188ab282d3 0x348c1378e0b003e)) (q (w 0x32ac43d8a5b136a 0x23e4254881d040a 0x25a4428854d096a 0xa444b8866702d2) (w 0x2c1c32a86510932 0x1fdc3a38a8b0fca 0x258c2c087f51b4e 0x314c1bb825b14d6))) (q (q (w 0xa140238c0f06e2 0x22b44a6890505d6 0x3a44ad8917129e 0xdd4146856f0672) (w 0x96e1318ac102d3 0x304a142c1510089 0x1d4022428d815a 0x96c146887b02a2)) (q (w 0x11bc23c8aa884b7 0x258c49c8199002a 0xdbc07b8a910523 0x24a215cc243122e) (w 0xae41b182910d12 0xa3403a82430556 0x1f1412d80b3122e 0x28440e80a7015a)))) (q (q (q (w 0x2a4407b86e68523 0xf8623b81988573 0xa3403a82910572 0x1f1412d80b3122e) (w 0x28440e80a7015a 0x61c5948a908143 0x1f12146c25b0016 0x2bba04bc09d012e)) (q (w 0x283c37185651686 0x1fdc3fc887f0a66 0x207448b887b00ea 0xa36050828d012e) (w 0x96c48b807507c1 0x12e46754291851a 0x1b342908a4b1182 0x116c0de801f02c6))) (q (q (w 0x11cc2388a0f0dc6 0x6643fb87f91342 0x22b44a6890500ea 0x24e420280a110f6) (w 0x245c12d8963051a 0xa4440e809701ae 0x1da401d885a812f 0x25a407c85bb01fa)) (q (w 0x19443228499097a 0x168419a85b70caa 0x1d41e284610b4e 0x1f14456894d120a) (w 0x20e408780ab0162 0xddc38a40f9822a 0x129453840fd86de 0x3f44b48325090e))))) (q (q (q (q (w 0xaac4a780f908ca 0x20e40c880a5103a 0x1d1c34988df022a 0x369c3a987f51516) (w 0x17dc20087f90dc6 0x1fdc58385e7085a 0x256c19c858100da 0x2c43e289290d1e)) (q (w 0x2b4c050887b0156 0x3a4121825b12c6 0x145c0de40f9812e 0x3dc32a85311272) (w 0x1b8c20080f905d6 0x1fd43fc806d1516 0x644347895b0b02 0x258c03a89290d26))) (q (q (w 0x3a412180a110f6 0x25c05580b10f8a 0x268412d8ad30672 0x25e03a80a110f6) (w 0x3e647889cf1c15 0x37ec45f87e5164d 0x23c02240fd9b4e 0x45613d8b5c808b)) (q (w 0x64629e86031531 0x8bc17b833d0f41 0x96e411887a8333 0xc42146c3070671) (w 0x191c25942918c8e 0xc1e32386948573 0x15ba187c30f0671 0x191c56743118c8e)))) (q (q (q (w 0xf863238b4e864b 0xce222dc6471711 0x191c5ec4461895e 0x12963238c5288f3) (w 0x162207ac64701e9 0x191c6b044a98c8e 0x12ce3378338895f 0x2f7a25cc6471961)) (q (w 0x191c2c244c78c8e 0x145e3238d148a0f 0x24da29ec6471625 0x191c3be454d8c8e) (w 0x12ae25583388ac3 0x24522b7c6470fe5 0xc2c19c45858c8e 0xce632384ca8617))) (q (q (w 0x310a265c647172d 0x191c16545898c8e 0x16d6323861e8597 0x1a922e1c64716f1) (w 0x191c46e45c58c8e 0x4f6323813c8b9f 0x271a2ebc64713fd 0x1ec40f785c904ea)) (q (w 0x18d421a83eb0ece 0x22b45418a2713b2 0x1726161894d120a 0xdec1ac82710751) (w 0xcfc19e83310daa 0x23c21acc6e50eb6 0x324448b45d9939e 0x1e3c49c802f12c6)))))))) (q (q (q (q (q (q (q (w 0xbe0a887f90686 0x176e00283d71519 0xbc1a18e5110b5 0x1a140568bbd1386) (w 0x61434980550d1e 0x133c15c402f997e 0x49c27584e90296 0xeb215ccaf50ad2)) (q (w 0x176c15c43ad94e6 0x1a1409b8bbd000e 0x1a4c01780250066 0xae665f8185093a) (w 0x30a458b80c90cd1 0xae45188cdb0c3a 0x161c01780330436 0x72c65f8185000a))) (q (q (w 0x304a017c0ad026e 0x1a4c3428c2b0686 0xbc53d80c9805e 0x1a141a180a0805f) (w 0x3240178133039a 0xbc3498054805f 0x29640538108805f 0xbe064802f13ce)) (q (w 0x14fc1c385e106bd 0x99461040a182b6 0x3752053c005014e 0x2444064c7f70b02) (w 0x361c2f34109921e 0x563fb8b07002a 0xbc43c2831f10f1 0x348a15cc2790dca)))) (q (q (q (w 0x18dc318431f8b72 0x38c4464435f8c66 0x38121c3c8ef11da 0x1f4c532456988fe) (w 0x178663988cc8bb7 0x9022f4c2f71ae5 0x3d424e42419866 0x1e741d640f589d2)) (q (w 0x267a1d6c7f90f1e 0x28d2301c84309d6 0x234462b86bd10b2 0x26ac29d88cd08de) (w 0x236c2758ceb18e6 0x31446a84fb08f2 0x2bd4421860311c2 0x30e423546058d0a))) (q (q (w 0x120c466880907aa 0x2bca1eac46f18e6 0xf5446d856109f6 0x238446888591356) (w 0x235405f85490a76 0x237c062884309d6 0x23542d840bf8d0a 0x1f1c32e84d887ab)) (q (w 0x236c6d389a51846 0x180c47083d508f2 0x1a1446f80bf11ae 0x13ac0628605118e) (w 0x15a42b088da817f 0xd2429d854311a2 0x237c7038ceb1356 0x13ac465888111a6))))) (q (q (q (q (w 0x236a1eac8431192 0xd1c2b4846f17da 0x22044698e071356 0x150c29984eb1196) (w 0x140441388431192 0x13ac67580bf07aa 0x13f42d840bf91c2 0x180c05f43d591aa)) (q (w 0xee428740bf87aa 0x2fe05f801089b3 0x42c287c32306dd 0x2fc0bd81af01d6) (w 0x10fc27e40eb8992 0xe544d181ad15ea 0x35a467884c901d6 0x39405f817b11aa))) (q (q (w 0x358a072c4eb0022 0x382c35088db0576 0xe744708d650132 0x23640d887db06ee) (w 0x105c21e843f1b4e 0x154c5dd88df0872 0x235427d84ff0a02 0x39405f817b09d6)) (q (w 0x51406640e58022 0x1bc61a81b51872 0x5242af88cd1012 0x14cc5fa847911b6) (w 0x26ac67588e108de 0x14043fc879d0806 0x13ac46a801109f6 0x2d42075c8d1017e)))) (q (q (q (w 0xef426c806f171e 0xcac3624145873a 0x30d40da84d50216 0x143a0d6c0bf073a) (w 0x23320d8c39d033a 0x4443668085187a 0x6bc0a887cb037a 0x40c51a80130362)) (q (w 0x1ac1ce88cb1102 0x9e4384850b035a 0x209c27589ab08de 0xfa42904103817e) (w 0x197419286a10206 0x26ac6d387db0d8a 0x13ac46588d311be 0x2fc1ce80e511a2))) (q (q (w 0x51427e41038a66 0x2fc46a85330206 0x40e2758ceb0022 0x1b1c5c7844916a1) (w 0xe7427e84f90ab2 0xcac0fe8056828b 0x136406286c5064a 0x23541ce8103028a)) (q (w 0x3ac7078011017e 0x219427580e511a2 0x269417088d680af 0x237c34d84eb11b6) (w 0x1da43a283a8818b 0x13ea072c47f0ad2 0x236c09c868f098a 0x198432f88e101ca)))))) (q (q (q (q (q (w 0x1a8457a83490696 0x2354465888111a6 0x1f6c3a988df1192 0x1f74675842f08de) (w 0x21946d3879709d6 0x2e744f789d081cb 0x171c25d88e10b3a 0x1b6c3d787691b6e)) (q (w 0x232c44088d30e16 0x189c6d387db09d6 0xdec36f83a881d7 0xd241a580c501d6) (w 0x3942db83e90d36 0x1f74675846f085e 0x237c6d387530f2e 0x15c464886509d6))) (q (q (w 0x11bc6398ca8818b 0x30ca072c4eb1356 0x3ae0e280cd00d6 0x26c18d85051469) (w 0x3060e480c1012a 0x3060608cb90635 0x1ac0ce8c33028d 0x1ae06080cd01d6)) (q (w 0x1ac04a809b0481 0x37d4709866a80d7 0x1ac01c803f0636 0x1ae29c8ac88073) (w 0x21ea04ac29506b5 0x381c47a8a9300d2 0x2534456885b103a 0xa244638343120a)))) (q (q (q (w 0xaec16e82d51c5a 0x15540ff81f703fa 0x7fc516861916c2 0x3361b283ce8183) (w 0x186406086c70512 0x11bc64640c195a2 0x20451b40eb9592 0x20615d82d5118e)) (q (w 0x7fc29980eb1459 0xcbc32840eb8c32 0x23b447784431a46 0x40e3fa8a8b0e8e) (w 0x95432981510a5d 0x30ec21c810305ee 0x16dc3fa8a8b0cba 0xc4443185d1168a))) (q (q (w 0x1b1c1bb8c5f0506 0x7fc06082e90c32 0xa2431f80eb086e 0x3ae30c80eb0d8e) (w 0xbdc1ad834315ed 0x153413c86e51112 0xddc1968311197a 0x30407584a90736)) (q (w 0x19c40ab82948207 0x954372835b0686 0xe6c1bb832d04f2 0xbdc07584a90742) (w 0xe6c19688890182 0x51606080eb0952 0x18fc0a285a90be1 0x12a414482830206))))) (q (q (q (q (w 0x30630c80c101d6 0x12a2075c32d0021 0xe6c25c41038742 0xcb4145414583fa) (w 0x7fc6f18556828f 0x11bc508419d973e 0x40c5cf819d035b 0x67624e80108207)) (q (w 0x952081c10315ad 0xabc53241af86fa 0x1c3c36d87d30f66 0x22140d8c33d067e) (w 0x9bc356862711d2 0x6d63fa8a8b0e8e 0x7260fb82591931 0x78c0d8832f0fa1))) (q (q (w 0xe6c361865d0ca2 0x9bc3568627036a 0x1fd454587470c32 0x2ccc22683da836b) (w 0x1342120c1ff0d46 0x1aec48886a918fa 0x205a14ac61903fe 0x18641f8861b0102)) (q (w 0x1b1c3618673052a 0x6d42c084430736 0xc4412086970c32 0x51444440818182) (w 0x20456241b58c32 0x214a040c32d036a 0x6c20dace23035e 0x90c4968863190a)))) (q (q (q (w 0xd6c1a1815b03c2 0x1ab4313837d125e 0x1b9417b831104de 0x1fd4545874704f2) (w 0x3040818081036a 0xabe2c08854852b 0x12a432e82410acd 0x6c2120c6190d86)) (q (w 0xa0c4318343055e 0xa5441f884f0482 0x1fd43a38a8b036a 0x189c188808105ee) (w 0x304081826f0d5a 0x6d634184a88103 0x194432e8a110d81 0x11bc3fa8a8b0afe))) (q (q (w 0x218c1a183808483 0x30ec497835b0482 0x6d41bb8c5f0506 0x40c30c835105ee) (w 0x222413c86e50102 0xcb40408683028a 0x2b4406680818c32 0xd943cc40cd8102)) (q (w 0x20459b84b30882 0x30436184d70ab6 0x186406682890d8e 0xfdc43240818206) (w 0x28d2060c8c911a2 0x33646a86cb184e 0x2324470870d1169 0x104c05f85531ad2))))))) (q (q (q (q (q (q (w 0x121c3ae80cc8207 0x2fc1dc85530826 0x1abc6e28cf0819b 0x100410985e51b16) (w 0x2a2c4dd83d5175e 0x33ac3fa821d0a66 0x2fc27588d713a2 0x23540668a0311b2)) (q (w 0x15044c88b66819b 0x33ac3fa89ab085e 0x167434188df1aca 0x51627588cb11a6) (w 0x236c0a283990199 0x13f400840cd89d6 0x37fc04c41b591aa 0x8cc3b387b10b8e))) (q (q (w 0x15046b286a107d2 0x13ac465888111a6 0x42120c8df085e 0x6d646a81b50b62) (w 0x15640ea80390189 0xe60da84d9017e 0x2024241847911b5 0x156427589ab0072)) (q (w 0x392062c1b5017e 0x1b1c1cf866b05be 0x11d446d8b9f0c2e 0x3960da80bf0ab2) (w 0x238400886850189 0x2da42c08240818b 0x1a841f483b70f02 0x234c4d588df1322)))) (q (q (q (w 0x1fd454588cb084e 0x100c6b28ceb0a82 0x3482120c1b509d6 0x90446c820316d6) (w 0x1e943c08b690afe 0x1a841f48da9076e 0x23442a089911516 0x100c67587f51356)) (q (w 0x234c27588df1aca 0x3140da84271196 0x6d408185e08483 0x31420188d10d5a) (w 0x5144e8410389d6 0x23440da857f16d6 0x236c27580c50806 0x8b446b426f8206))) (q (q (w 0x90434b88d9028a 0x26ec3fa8a8b0e8e 0x36a43d8826f043a 0x233423983b70f02) (w 0x234445a8103019a 0x150446989ab0806 0x109c06284eb19d6 0x112a0a2c8cb036a)) (q (w 0x1bc0a284170c1e 0x33446684771012 0x14cc237810311b6 0x100c67589ab11a2) (w 0x22d40da80bf09d6 0xb6c1f640c5818a 0x13643428508819b 0x40e0da83bd0772))))) (q (q (q (q (w 0x23846ff848d0751 0x140446f87e90696 0x120446688db0022 0x26ac3a984770906) (w 0x234c2758ceb1b4e 0xee446a88cb1102 0x40c0ea8809036a 0x1a3c5bd4145817e)) (q (w 0x1404008422d836a 0x40e0818145045a 0x11dc46d80cd1011 0x15a066c8cd08ea) (w 0x5e451a40578206 0x1884635810382ea 0x236c40482db03aa 0x33ac2998c7308ee))) (q (q (w 0x51627589ab08de 0x2634326806d11b1 0x202446683610a3e 0x1dc042804b009a) (w 0x87452f8a1902ca 0x1bba0bac3f700ea 0x1b6436682ed0446 0x14d4089811102ea)) (q (w 0x33ac4d583f7130e 0x13ac465888111a6 0x21940628297036a 0x140441380571192) (w 0x287c06641138022 0x24cc47040cd88de 0x15ec04280e50db2 0x4c35e8111119a)))) (q (q (q (w 0x54408181bd0376 0x2fc465888111a6 0x209c43280c5036a 0x44c46880110a02) (w 0x369c3cb84eb1356 0x33a072c7f90dc6 0x186c13682b313d2 0x1bc04e8b6b05b6)) (q (w 0x554639880911b6 0xee400286bd119a 0x1be4d5846f077a 0x2dac16d822713e9) (w 0x104c4c741118ba6 0x44446d8c73119a 0x104c26e84648223 0x4444048477119a))) (q (q (w 0x33418880e500de 0x23442a989ab08de 0x13ac00885010226 0x15c06281b5017e) (w 0x233420984e080df 0x2dec06280bf028a 0x26ac23781b509b2 0x15ea05fc4eb00de)) (q (w 0x26ac237803908d2 0x232443283f700ea 0x234420188e100ae 0x336275806f017e) (w 0x1004111815f0d99 0x238401c80cd1012 0x100c0ba8535002e 0x2fc46883f7130e)))))) (q (q (q (q (q (w 0x23240378ceb1356 0x234c275886500ae 0x1540da88cb1102 0x34140064039818a) (w 0x1be04688cc80af 0x14cc2cb847b19d5 0x23657d859b1466 0x7ec04686931491)) (q (w 0x15a2046c1ff0402 0x251c2bb89ab0a82 0xaec3558d3509d6 0x369c7058797067a) (w 0x225c2cb858b0b36 0x80404688b311fa 0x1a1c46a81ff03f6 0x11bc23d89aa817f))) (q (q (w 0x16642cb859b0c7a 0x3362fc80c8818b 0x187446382c3138d 0x3144a380cd1286) (w 0xdfc47584cb0486 0x9e405f872d06ee 0x2b4445985990b2a 0x7fc3418d8f011a)) (q (w 0x1a1c46a820103f6 0x247c3498e1e811b 0x7fc10081fb011a 0x2fe13a8256811b) (w 0x4e2062c4830f29 0x4342bc402b8056 0x207c636887c81cb 0x44e09480108223)))) (q (q (q (w 0xf0a0a2c1cf02d9 0x23427d416d811a 0x6d60468a2c82eb 0x29c20eac08d1609) (w 0x23400741fb811a 0x260468008801f 0x22320ffc08d16bd 0x2345c54201811a)) (q (w 0x8b604685568447 0x1fea120c08d07dd 0x23451e426f811a 0xa560468c3e8513) (w 0x357a157c08d0ae1 0x23469d42b3811a 0xba60468bba85bb 0x20d2192c08d0fd1))) (q (q (w 0x234249432f811a 0x36046800c86cb 0x34f21c0c08d19a9 0x2347164399811a) (w 0xe7e04689c08737 0x10521d0c08d080d 0x23426043b7811a 0xef604687e08773)) (q (w 0x34921e1c08d0969 0x23417343cf811a 0xd6046803485cf 0xc0a171c08d05c5) (w 0x2342eb4303811a 0x8ee046823a87ab 0x2e5202bc08d00ad 0x23ea046c37f0332))))) (q (q (q (q (w 0xf6e1a189050d0a 0x23ec1ed86931195 0xfa60e88dd287b7 0x79a1f6c37d1679) (w 0x87c5358997030e 0x2140b181bc83cf 0x10644f68de487df 0x26c0e643f1968e)) (q (w 0x752203c1370137 0x75620c846d09c6 0xa2220ac6111b09 0xa4220bc16d0946) (w 0x303c00644278386 0xad613182b51982 0x30f2217c5230d8d 0x96c6754437891e))) (q (q (w 0x2a940d1425b8a66 0xafc17f41a38a72 0x333a21cc27b0586 0x5ac00580070efe) (w 0x14ec402416b8262 0x274a220cceb1356 0x3142224cda70ea6 0xa940ef833311a6)) (q (w 0x289c13c856d011e 0x26fa225c3db0fee 0xb0c46f88d708ea 0x2d5c25f85c888ef) (w 0xd0c19f889f08ea 0x1e743fb831908ee 0x11de43884490ff2 0xf6c022804f1419)))) (q (q (q (w 0x11de23b889a88f3 0x16fc2d083e30d41 0x1206509803688f7 0x1482133c26710c5) (w 0x1b8c23983ef141a 0xf6c3fc89ab19d6 0x14841f183fc88e7 0x15921f1c3db0ae6)) (q (w 0x1fe43bd887f0a2a 0xb9e24082e68927 0x3362240c2d90c85 0x181a259c0090566) (w 0x10b4026827f0dae 0x65c35c80dd002e 0x28fc0dd856b0a3a 0x1d5438087890dfa))) (q (q (w 0x65e1ed853f0ea6 0x2a5c371829b1a5d 0x23c443b87f901f2 0x37ea07cc5d910ae) (w 0x226a13fc7cb0662 0xcc649286930d0a 0x3fa25ac34311b5 0x2fc2260c6870d22)) (q (w 0x1fdc5138abf092a 0x16044af449587b6 0x74c05181c48993 0x10145aa8d5489a3) (w 0x13661ed89dc89ab 0xa26ec3db0da5 0xf6c36b400387b6 0x13e61ed86d889c3))))))))) (q (q (q (q (q (q (q (q (w 0x1e4227dc3db15c5 0xf6c3b144fd87b6 0x14161ed87668a03 0x1da2284c3db1495) (w 0xf6c366450b87b6 0x14561ed86d08a1f 0x300a297c3db1811 0xf6c650453f87b6)) (q (w 0x155e1ed8c628aa7 0x365a2acc3db1b51 0xf6c6db455b87b6 0xbd61ed82f48abf) (w 0x278a2b3c3db1419 0xf6c304456987b6 0x15c61ed8dae8ad7 0x59a2b9c3db1669))) (q (q (w 0xf6c286416787b6 0x10ce1ed84328a1b 0x13ba2bdc3db18a1 0xf6c3d144ef87b6) (w 0x16e1ed805a8aff 0xea1ffc3db07fd 0xf6c1fd403b87b6 0x13de1ed84f687f7)) (q (w 0x6522c5c3db0ddd 0xf6c499419587b6 0x1a61ed80688b2b 0xbb2140c3db0501) (w 0xf6c3b942ed87b6 0xb4e1ed82d28b2f 0xc522ccc3db179d 0xf6c03c431587b6)))) (q (q (q (w 0xbce1ed82f280f3 0x37fa246c3db0919 0xf6c290459b87b6 0xf6e1ed84308a43) (w 0xa8a218c02f0021 0x1cb40de83a906aa 0x1fe413c86e30eb6 0xdac349856e86ab)) (q (w 0x55c54b456f8912 0x7de0fb82268b53 0x89e70582cf1b11 0x161c12083b71899) (w 0x106c002874901a6 0x9021dbc0ab0ade 0x1b3c60f85b31642 0x106c00280ab076e))) (q (q (w 0x14cc01184648157 0x14c4271841b0a5a 0x15bc00840238836 0x28146a840238046) (w 0x8c02e80630836 0x20f40c7887c80c7 0x2e0c4da8814876f 0x1b8c1db8df1102e)) (q (w 0x127425182890ff2 0x1b3c1e2846f055e 0x1adc236897f08d2 0x5442b7841b000a) (w 0x8c0c1805d02f2 0x138e05588c700c6 0xfd6011849d07e9 0x362c42186571191))))) (q (q (q (q (w 0x9e4372817902a2 0x18c2b780230312 0x26d22c3c0ab118e 0x83c27c85bb0ede) (w 0x23c44768885070e 0x6bc42a45b18bd2 0x161c08b85b111de 0x1b8c3a381bd002e)) (q (w 0xfd43fc87f50f96 0x5e40a88047089a 0x18c27180ab118e 0x5e62b780230312) (w 0x21d443385e90339 0xbe419b41af90ca 0x18c0bc81ae87eb 0x54405588c70ade))) (q (q (w 0x18e01181830312 0x106c03187490021 0x8e2b7802300ba 0x7b40118dd91c75) (w 0x154a02ecc270046 0x10146aa85e504ea 0x2ae2498aee80c7 0x9e2065c0cb1a45)) (q (w 0x10ac56441798af6 0xe3c1a586d4835f 0x3e220dc3491c16 0x10245ea40f9992e) (w 0x1c641a4870a8813 0xd242ab4215842a 0x10ae25389c901be 0xd761ad804f06b9)))) (q (q (q (w 0xdec3d68a8b0361 0x382c3fb87f50b02 0x25144af83431512 0x143c36a4493914a) (w 0x379420c805c89c7 0xb1407687508adf 0x43c27440ed9486 0xbce17980c8858b)) (q (w 0x7de13681f70d4d 0x9b61c883151c15 0x3562132c2650be5 0x52418c831587d6) (w 0x161e3a987970752 0x2b2470586ff0329 0x5660ac8b4b19d6 0x1dec23881af08ad))) (q (q (w 0x9f42c341af8ff2 0xbf222bc6350c66 0x145437b4347868e 0x11cc27685088b63) (w 0x1fe437183ef0ace 0x145628a876c8b67 0x46e42e811b10ad 0x7ba2dfc205066d)) (q (w 0x1a9c46345c78ab2 0x174642282548b93 0x1b822ebc39f08d1 0x25c22ecc2bb0c82) (w 0x29446342938526 0x15f632f857c8bc3 0x231a2f9c6db0a15 0x1a143e2460385b6)))))) (q (q (q (q (q (w 0x220c51a8c5d0686 0x1a4c0e888a918ba 0x5e6161817883a3 0x19603285250849) (w 0x1e5c4c38d110b65 0x22c29f45b39b4e 0x6400d89b48a7f 0x13c028806c8033)) (q (w 0x96612c88c68037 0x231a302c37b0751 0x6c0de42b5856a 0x182660e88c68c0f) (w 0x231a2e9c5d3118d 0xe9c0cc460b99ba 0x9840c481688333 0xb540e4460f8f8a))) (q (q (w 0x243c63989568393 0x11fe23f89aa85ab 0x28646d387530119 0x1846386808d843a) (w 0x185e0f081df054d 0x235c469850d11bd 0xa9c39282a48a1b 0x2b24228851c8c33)) (q (w 0x187e24e81388c37 0x258c239856707c5 0x1b8c1f7894d11be 0x13544a044738ff2) (w 0x143a310c7bd0b1a 0x2364284840502be 0x1fe437183ef11a6 0x16cc2b386208c4b)))) (q (q (q (w 0x11cc29a8a730c4a 0xa3c3ce8d110c36 0x6f404587cb07de 0x24ba239c7f90dc6) (w 0x16ce46f897106fe 0x1b5230dc40f02bd 0xde402582cd0ace 0xfec1fb898706f6)) (q (w 0x25a417b8dfb1556 0x5944a688ad11be 0xb3c24189e08c43 0x11d42c38634859f) (w 0x163c2c886308b0f 0x18a61268d488c4b 0x11c623885450af1 0x5b418184cd0529))) (q (q (w 0xa562b0823b161e 0x362470f8e1510fd 0xd0c470430390e2 0x1e2316ca890c57) (w 0x1f1c2c340798ace 0x85c02782a68b0f 0x1d4c30285868c6f 0x181604781788b0f)) (q (w 0x15ba31dc07512f9 0xf820dac3a1036a 0x11d4564463d8c1a 0xfb231fc8e311e2) (w 0x23d446f885b05ee 0x19161a582d08c87 0x191e2c7859114d9 0x29cc28584ed0b29))))) (q (q (q (q (w 0xdf413f464988e2 0x4640df427f82ae 0x77c72c88a48ca7 0x268429f87ca8caf) (w 0x46408b84f88a7f 0x18144b446598a7e 0x196e4a688ad122e 0x19961a1809911c1)) (q (w 0xa4e44d83430525 0x19a602289ad1391 0x57c009850f0f79 0x10141f7811d09aa) (w 0x23bc46484431a22 0x239c44288e311ea 0x1fe43718da70f2e 0x42600a81088cdf))) (q (q (w 0x234446689cd08e5 0x1e3c4dd866f06d6 0xc4417387f9043a 0x19be31386ad05c2) (w 0x19ce464869311c9 0x2a5a2d4c37d0b51 0x13341bb86f502a2 0x155431e8a770d8e)) (q (w 0x19cc1b585a91086 0xc4430688630486 0x10aa266c66f05c2 0x213c15e8abf074e) (w 0x5841aa885510b6 0x1140478a7f02ae 0x9e439682e1036e 0x244464a86688857)))) (q (q (q (w 0x3832215c42b036e 0x2bbc322466986ee 0x55c11285a904e2 0x1b8c421842b1c0e) (w 0x233413c86e50ff2 0x89644088df11a6 0x3241a5835700b5 0x1b1436083770bee)) (q (w 0x193c17d82f10cba 0x155446184990caa 0x220446c89d1044a 0xdac46b88d311be) (w 0x13343fa8a8b0ce6 0x189c170866f0ac2 0x62c19483a280b7 0x8ec3a683650a46))) (q (q (w 0xf54306866d052a 0x896150805a8317 0x62c16c82db0605 0x204510832d036e) (w 0xb9c2a6826500b6 0xb84188860d0bde 0x29dc32e85748317 0x90c112818b0aaa)) (q (w 0xb84188886305ce 0x594239418b80b6 0xcb458587f90f1e 0x26ec19682a110e2) (w 0xcb43384225843a 0x16044ad426584fe 0x126432a83431596 0xb6e3fa8a8b1186))))))) (q (q (q (q (q (q (w 0xbdc16d855504c9 0x62c11285610542 0x189c35682e100b6 0x62e1b5888880b7) (w 0x99629d837d1925 0xb6403080571989 0xdc1dd866b0f32 0x27cc672860d0c7a)) (q (w 0x41411640378622 0x27cc20c8863006e 0x99442181390622 0x218c121854d11a2) (w 0xc444f984190802 0x11743cc403786d6 0x126431e84e90776 0x2af428f810f0a66))) (q (q (w 0x1d2c371878f0376 0x90c0b283610272 0x1834100840110c6 0xbdc18889f30a52) (w 0x10640c580371616 0x16c170831113e6 0x2ab439c8798806f 0x202c24784370e0a)) (q (w 0x47405c88c700d2 0x23bc47a888511d2 0x4163d5841680af 0x26ec02b83431191) (w 0xb8447a8443043a 0x15fa02bc03700b6 0x5c03685e502be 0x13da100c98707ee)))) (q (q (q (w 0x12dc2d083db07d6 0x11bc15783c51356 0x1004205846908da 0x5c3a389bb0402) (w 0x1fd410e8bf700ea 0x5941fb89870b02 0x22b449c895b12c6 0x8b631382e1129a)) (q (w 0x109423683d70271 0xb6600287a9064a 0x27c4eb838306a9 0x1fe437182d900ea) (w 0x8b408e80b9118e 0xdc02d86ad05c2 0x144c34c409f80ae 0xf1456489ab0b42))) (q (q (w 0x1004234846d08de 0x1d1c54589bb0402 0x1d43fa821d17ee 0x273446c89d10182) (w 0x8b404f88d711a2 0x189c35682e1036e 0x27e02b803700b6 0x16c35683430459)) (q (w 0x27e02b809f006e 0xaec2aa8e0710b5 0x32f46a78a7d162a 0x90c57b85f716fe) (w 0x8064b1806d0bca 0x5440ab8bf30a59 0x1004082813882af 0x9240d888de820b))))) (q (q (q (q (w 0x26ec082806d0402 0x1fd410e87471516 0x22b44ad89630b02 0x189c35682e1129a) (w 0x10dc09c42018ac2 0x2e44638069102e 0x23644a088a1023a 0x13a424c88f2845b)) (q (w 0x43c349803913a2 0xcbc2358075037e 0x1b8c0a886e9055e 0xb663fa8a8b0ff2) (w 0xb6e1a682fb0b61 0x2e1c081430387da 0xf8458a86e90cd6 0x311418188430aaa))) (q (q (w 0x93412885f7118e 0x1a4c4e8806d0bca 0x1f2c0de801700ea 0x1b943fc86e305b2) (w 0x8b409c88a704f2 0x26ec1a18561020a 0x27c10082e1043a 0xde02d803700ae)) (q (w 0x29cc276847509f5 0x234c03788db16ae 0x4e434988d7119a 0x1e5c01b86ad159a) (w 0x15e1708da70f8e 0x16e49c8621122d 0xdc02b832d0686 0x12c287835880af)))) (q (q (q (w 0x38fc46f83d9022e 0x262c0b283f7002e 0x6dc4a688ad1272 0x27e3fc86e304f2) (w 0x1934325847b13f1 0x2af428f8aab0a6a 0x369c3ed804d0096 0x1fd43a387f90f1e)) (q (w 0x1bb43b2840e8207 0x24e2c5809302be 0x339c1bc837b06a5 0x5c08180930892) (w 0xfdc4c38bf7059e 0x23444e688db0b72 0x1f1c46b88d31102 0xdac1a182e11b4e))) (q (q (w 0x1ab402b844d013e 0x24e0c585dd006e 0x1a4c46f819907f5 0x253448b865b0272) (w 0x9e437288f5115a 0x133c0638de0813f 0xef42aa80ff0512 0x237c1bb844719f2)) (q (w 0x2a5c03a881d10b6 0x6f406285a907b2 0x17d40ab85f70486 0x27c17184190bde) (w 0x369c3fc87c70dc6 0x177418888f512d2 0x13b427884fa8207 0x369c31f8c730f8e)))))) (q (q (q (q (q (w 0x23c4471847511d2 0x24c08185dd0d5a 0x41617088ed006e 0x18bc405846f1b95) (w 0x17dc6d387c7059e 0x41417184190bde 0xc4447888ed0b72 0xb8401b80930206)) (q (w 0x4e4349889a820b 0x8061a188d682af 0x2d5c53984ed09f5 0x8b6323847518e6) (w 0x55c1b5820110e2 0x24c08185dd0d5a 0x369c3e38797006e 0x5441e7415785c2))) (q (q (w 0x235c40a83d9014a 0x2942aa8e4485b3 0x18bc2378cf90ade 0xb3c1b582d90b72) (w 0x17dc12185a90662 0xb8c20c85ef0bea 0x4146d387c702ae 0xdc04981030622)) (q (w 0x16c47a409385c2 0x1ab411288da80b7 0x14fa081c093006e 0x142428582150ace) (w 0x10242d08b6d0792 0x16040ef82c9059a 0xc7c40884ed0b72 0x11d46398b570402)))) (q (q (q (w 0x222402b81030c8e 0x11dc438805b14e6 0x369c3e3879706d6 0x8744dd87f50e8e) (w 0xffa02bc2e1006e 0xf641248251067e 0x237c0b283f70232 0x22b449c89631316)) (q (w 0x1fe437181b7129a 0x10040af858a80b7 0xa5c547846d008e 0xb6a023c075089a) (w 0x11c4638ab70106 0x261c5588019078a 0x220446889d10182 0x1d1c0db88d911ae))) (q (q (w 0xb3c13c86e50fea 0xdac444805b1136 0xb840498da700ae 0x222402d8343006e) (w 0x1e4a02bc09306d6 0x10245b6854b0cb2 0x16045ab84bf04fe 0x25a448b889f11be)) (q (w 0x1e5c456895b12c6 0x8410a405b9b4e 0x1c4455882c9059a 0x234c4e8831f08ea) (w 0x16e44bc88d9119a 0x8041a187f50e8e 0x11dc444805b1136 0x8744dd86ad06d6))))) (q (q (q (q (w 0x144417080370126 0x1034036405b80ae 0xd241a58083053e 0x5e4673831f1846) (w 0x23bc47888ed0886 0x1f1c474888511ea 0xb843fa87471b4e 0xde4115840c8183)) (q (w 0x308c03685e70106 0x25a457b81790b02 0x2534456895b12c6 0x40e46387f50e8e) (w 0xae46ef834b05fd 0x149c296849902a2 0x1b42f38401085a 0x3e471985810aaa))) (q (q (w 0x1ab4452895712be 0x8744dd82790dca 0x24f444e862881f3 0xbec555410592aa) (w 0x1f0c2b4850f0f6e 0x25e42c886db0daa 0x20c08285b919ce 0xdec1aa84f30696)) (q (w 0x3e461182c306f2 0x2e446380c10206 0x1d4c19680ff0026 0x1fd43a38da70f8e) (w 0x8744dd82790e5a 0x113428882e1036e 0x149c2098a9c8173 0x194432a865d0932)))) (q (q (q (w 0x190c2c082f70aaa 0x2a2c4ad896311be 0x30613c86e50fea 0x12dc2788b6d0755) (w 0x11bc1cf89ab1592 0x20c20640f9889a 0x339c104806d06f2 0x231c6c5844902f2)) (q (w 0xf1401080f90cfe 0x20244e8831f1562 0x26ec3e388d911a6 0x369c167844d043a) (w 0x1d1c10085b912f2 0x226c1a182e10fea 0x16c05c88890182 0x144417080370126))) (q (q (w 0x45435a403780ae 0x16e349892a80af 0x37bc2b68479180d 0x2a2417b808d067a) (w 0x2534456897111be 0x22041a581148127 0x11c41bf83490d6a 0x18b4315865f0686)) (q (w 0x62c1b588710126 0x369c3f287970c4e 0x3f2049c5dd006e 0x25c449c86fb02ca) (w 0x3784299805c8173 0x2342fb88df00a6 0xb8c20c82970bde 0xdfc54482bb0172)))))))) (q (q (q (q (q (q (w 0x17744a688f512e2 0x13b4278857280a7 0x1f9429c806b0806 0x1a4c31540b99b4e) (w 0x224c5ae40c18272 0x158c1a5854504f6 0x2a241a48ae90d6a 0x1f94060865f06fe)) (q (w 0x15f431540f99b4e 0x10641b585ef0bee 0xc44029818b01f2 0xb846d387e50bba) (w 0x14e0498627006e 0x13b4049c4f10501 0x369c4d287c70fca 0x23c447b88ed0cbe))) (q (q (w 0x3e6474888511ea 0x3fa060c0c112e1 0x237c15d809f1bc2 0x1c343088a89118e) (w 0x24a04fc94d12d2 0xd0c4d288d31102 0x1f1c3f285411136 0xdfc6d38ae90402)) (q (w 0x30404f836b0cbe 0x177401b82e101f2 0x1234242405380a6 0x106c0928ac90bfe) (w 0x1cc43b585590c92 0x24e39987350e6e 0x38c049834305f9 0x2a2c1a4847b0ca2)))) (q (q (q (w 0x189c3ce87db0e8e 0x1fe45ce8da70fea 0x23b422180f90cbe 0x221447a88ef11ee) (w 0x16c315409391d2 0x30601b809f92e2 0x3e612486010bcd 0x57417885570929)) (q (w 0x2bdc4e484a702c2 0x258c456894d118e 0x1b5403c82d081fb 0x237c2d9833d02c2) (w 0x3e407e829706d6 0x1b8c37289bb045e 0x160413c821d1512 0x22b44ad89630ff2))) (q (q (w 0x3041bf8627129a 0xb8401b80530126 0xd241a5805680f3 0x2a2457487e50a8a) (w 0x15e450837f1b4e 0x3f61108c450df1 0x5840ae81e309c5 0x3f446389c9094e)) (q (w 0x17dc2c8827b00ae 0xaec1a4834b0d6a 0x4c6d38a890fca 0x3f61bf8627023a) (w 0x234c440847b0be5 0xd2c1c289d111ae 0x15142a083430692 0x15c3ed87e50e8e))))) (q (q (q (q (w 0xdfc6d387f515d2 0x1e432f80fd0cbe 0x14c04986270182 0x157a02bc2e1006e) (w 0x1c8c18e85f91456 0x22b44ad896312d2 0x369c3f287c7129a 0x257c45082d280f3)) (q (w 0x38942c0847a8183 0x9ec060809912ae 0x2ba435a85450a82 0x8bc03c865f0692) (w 0x1d1c04f837f1512 0x369c3fa87db0fca 0xdc170809300ae 0x9ec2f3403780a6))) (q (q (w 0x9f41d940538492 0xd2c1d388410c6a 0x1f0202bc5b90692 0xf9c60584ed0a0a) (w 0x1e65648ceb0852 0x11aa049c5350a01 0xdc30f409f855e 0xe7c530816c806f)) (q (w 0x27bc1f987988183 0x27446340fd8c1a 0x40e1c78e0a813b 0xbd42878c0d0835) (w 0xea2082c3490106 0x185c2bd4115981a 0x240c47141578e5a 0x22e045865282bb)))) (q (q (q (w 0x4e40b0c685006d 0x2504046896482cb 0x6de6f7895c8317 0x369c3e384571c15) (w 0x1c2c277834e83bf 0x2a745d386c0844b 0x194432a865d0932 0x22c2124c581045f)) (q (w 0x7840f288a117ce 0x11b46128c2084a3 0x194425e84a084f7 0x197c563427d8caa) (w 0x255c29c8c6d093a 0x11fa13fc93112ba 0x29415b428189e2 0xc3423440a5891e))) (q (q (w 0x14541e542b991a2 0x1362169c119022e 0xcdc04482f905de 0xb663fa873b1342) (w 0x13c13884e11411 0x4640dc8729146e 0x14464e41b9822e 0x2e2042c085037a)) (q (w 0x2be445b40b98cbe 0x6d61d081b50c1a 0x261456488ab0cf5 0x60c20f85ce85b7) (w 0x2d2430941838016 0x14d414089f885df 0x245c2c085b90a6e 0x243c48589091226)))))) (q (q (w 0x322a178c7f50e8e 0x4ee48789170276 0xbee1f187610799 0x20144b580a110ad) (w 0x21345648b5702ba 0x1b943fc879d0f1e 0x2866d387e504f2 0xc1c17180b303a9)) (w 0x2d244d5415d8622 0x20840aa884883ab 0x1558ffe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,810744151738220686),(7,98967590600851),(8,1753270),(10,69521277926230652866912298),(12,517972787932028935),(13,58830448975883),(17,14698537099),(19,534855084482477764892679110800),(20,1058448728514551943),(21,117661637206151),(23,118210050777247),(26,6899906536868456743062),(27,16644522015),(28,119309226369078),(29,123623216840922668260892686),(32,8633923006042299809964),(33,318540521099693945398492096837128445747226),(34,43433863667738),(35,318540521099832605864570118345341121191942),(36,76171219020335034714685615),(41,13355924648405873598509),(42,100067303481398),(43,7464233779847732975262146411077666),(45,16912932988),(46,8670960626971927199878),(48,119860794843279),(49,60149737269758787654810196241998233606),(50,1053958324973297819),(52,450385803542257681),(53,8389353552),(54,58830449360938),(55,1080977172481114166),(56,1139547611097399503),(60,60150082127673639507913223290294599724),(61,12322888955985366491143),(64,139104395567159),(66,12323713132859117264907),(67,936862535235395729),(69,1288072927828500487),(70,37783175091530654948974638),(73,14647165205621519253576),(74,52177229451551811489398441050619756571),(75,1116995523670302840),(76,4612231017211802509372),(77,716157013214765191),(78,79724190687278),(79,1085484072321990798),(80,623994323392716796225295048783),(82,8892262988718240293009),(83,8671005642625087955083),(85,10551947481160744050702),(90,927828394523099279),(92,37783396492998536334180443),(93,1139540462124204220),(94,9298240006267967332527),(95,10994750418568285085706),(96,7933054828629254611086),(98,202317723697169),(99,66498631664601462463430801),(100,517973337956999210),(101,517972787999858726),(102,4612203994514123972650),(105,8486434621845811880075),(114,12987642854854053462032),(115,134700644655253),(116,9150517408498885935224),(117,1753143),(118,7637740264422146023577),(119,6936818032266620067982),(120,8634062628076712550547),(121,103366643761299),(122,8154433776309922652310),(124,13356005718149585920045),(125,136354878382214),(126,76473708761182573487063239),(127,1117024664419754118),(128,64381867629007709475594376),(129,8389001261),(130,2535600812170845502468021033230342),(131,12214747190),(132,579425459663894030720105799722),(134,1135026962529230864),(136,76170370127770295754121246),(137,100066229690519),(138,122113314147677672334286882),(141,9298276037809067155484),(142,126456119214201),(143,8855432564711244300430),(144,16107626608),(145,64987511238522682488291475),(146,563016481593196636),(147,981897978934591576),(150,7969961824273598414983),(151,100615582834826),(156,1753274),(157,7505115550092805134704699698167858),(158,950359589014364275),(160,193521630543889),(161,563016481593196635),(162,788217356501590155),(163,2039863),(164,193521630511183),(167,1139540460647653546),(169,1753202),(170,9150512887855284617244),(171,15975330754186642186254),(172,30226540101135845646655517),(174,42041865986181009874210859254264619123),(175,50032745373715),(176,14429929503),(178,1523743),(179,14942272559708702466054),(180,74961887160650264221007992),(181,7600882812768327278739),(182,14228750536),(186,119311441690777),(188,4169414546461900922894),(193,8670956120620299018355),(197,76170960229920369300398126),(198,68727060791355),(199,8389263389),(200,563013732679770189),(201,1288147151775547406),(202,47189622319132747471766724304563314714),(203,436943330585811472800078864689168600219663),(204,777461105199692869253869215790),(205,579425459663898571705410470022),(206,1491058),(207,1139531664017686696),(208,9335137998015013806255),(209,563013732344225880),(210,1657393389933256721),(213,9335174029561348718773),(214,1810641),(215,5302231054),(216,4126125166683064173642484422404038145540980770),(218,1139543212648259791),(219,9298194897142962077738),(220,2150190451166623591223145204506647),(221,157232243359766),(222,157232243359758),(223,157232243326990),(224,1058466323049865370),(225,139102986346675),(227,9335137998013403193519),(228,8892366574258851537069),(232,118208171581585),(234,1080977170870501406),(238,80273610948643),(239,36271944012010681358745634),(243,71032730817071915745009831),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(251,4746653355894328169277149863297158),(253,7933045819780329840787),(255,1085497266998477000),(256,126456051998822),(257,194620672491619),(261,1892534),(265,517972787932512298),(266,2454419166371905060785248822116358),(267,10847144912192706764806),(270,416),(272,100617059360889),(273,121510733349021),(274,67793061921798056979255836397399244834),(275,1116992772810612796),(277,196819494387753),(278,911230258961503497657531555919),(279,7505118023555179703296150748282930),(282,76170997447705630625464474),(284,131953543487632),(285,1139543212648005808),(286,1139543212648169641),(287,66528037437487),(288,986402131404865678),(290,960732748074450555184060088354),(292,61481926848964032129402066930538176562),(296,138554169499683),(297,10994520702001000833034),(298,517946946456313882),(299,10994736881380184383498),(300,102815948431406),(301,1117014214227197982),(302,842273747042099354),(306,409868251980709917),(307,9335137998015013806219),(308,1010267275345448851108805279782),(309,1053937981860438154),(310,563004931284639770),(311,98968060395688),(315,9150553421901131235448),(316,432),(317,69520872489714885332385934),(318,111838108831314865574789138),(319,76171182108824794083188838),(320,8121098313),(322,10402127886),(324,1139531116342493384),(325,2039990),(326,102816485367922),(327,1630431714076123171),(328,819754100241612915),(329,76171477301774763857199159),(330,626472622171607635956560248947),(336,136351924568119),(343,132505379938511),(345,842273747646120104),(346,1058448727105191982),(347,72845455409661261185933454),(348,7018253527592386784226043698266138),(354,972895731106496535),(357,71031291804385585078034547),(359,226507516420113),(360,2271877479334687806636249575604240),(361,193140409412957761349448032266),(362,1080990368231374936),(364,19109822904840388723010964683852341270),(365,74962256221649570744229980),(366,98967590625448),(368,1892538),(369,8670987648569691291822),(370,1139531115805499549),(371,9335137998015014060238),(372,986399382491603098),(374,1837523629656104985),(375,9298239996920776081438),(376,5030631862445749583732937146998862),(377,20605366676720917908702815054700265506),(378,14942074387581001416719),(381,454635022699870806128079037571769089736776),(382,11289668611578937106450),(387,1117019165787865203),(389,842273747041992818),(390,1558357079889764378),(391,102816350888050),(392,15436898419),(394,36271648864110447996272674),(397,6715331001493094449206),(399,108203325485551235583762470),(400,6973693518111499796614),(407,76472638732920062094139546),(408,1966192),(412,579422134970316159343226077299),(418,8633918497494601515146),(419,11289668611578869784594),(430,1414163272303001611),(431,7464223873909382567507512227364898),(434,132505379938449),(437,1523895),(448,65893357062023359596052636),(451,7261682063565781206096727329161263),(452,132503030833198),(457,2515266397298923014271456770277404),(460,8080516178031825715357),(461,98967926169768),(463,116562259992721),(470,2454456318477427859907135211257862),(471,2028471242300489109506482273075206),(472,9335137990317962666160),(475,1134993977985597470),(476,72844680538322124993282214),(479,623996742093032377856395141320),(480,68727060684829),(481,1085466478256726191),(487,1058466322848104590),(492,517946396431958042),(494,4746653365566915461945483857084550),(495,1139540458902626459),(496,9335169523761758765171),(500,788217356501598353),(503,1288079526508879883),(504,76171182131347190535807111),(506,11437499269896189689875),(508,8634058125027579355278),(510,481935193277063238),(513,8389353560),(515,968361341395017863),(516,13355924648407215857675),(520,12322780866295170981919),(522,569514684466311547505743290383),(526,8634062628076712738963),(528,995415378242396298),(531,9335043393282626437235),(535,9335115471219240435867),(536,102816552444063),(537,4169414570652834480157),(539,1085485721588998279),(540,37480722140563735369343010),(544,1080983771161493533),(545,8634112156672665083962),(546,7969898747490334834823),(548,1117024661197520943),(549,819698566112337951),(551,936862535235256395),(554,487304290122605574901487157182466651111458),(556,1504246261309030414),(557,579422437386274564424498511987),(560,986399381619105906),(563,936862535503691847),(568,193522435743821),(571,9150666050928169631791),(573,113652235457531251960594505),(576,1085495067505189033),(580,1499250),(584,76473450479738995181224081),(585,594281945260685584498571010096),(587,132505983983792),(590,1761394),(592,1522266157712302098),(594,6899902034917157068915),(595,481918149437308975),(596,9335169526508390031475),(597,8080642274973436698738),(599,9298239943588489093232),(600,109412029908202684592807978),(601,76471457997162163891142791),(602,131953610137712),(604,9335169523759611019379),(608,16107626630),(609,9150404803113427607606),(610,9335169526511208890573),(611,626472622134709627167352127603),(612,8855491060922825105507),(613,6936818044912748806259),(616,7637668203529170501777),(617,1135033560404377661),(618,7383693401798483610300884095459404),(620,264949393471234821048244518918),(621,26391433527310),(622,1787947744971800582),(624,1823976541990764550),(635,36271464338120168576712728),(636,1841990940500246534),(638,307039356319764441765379637276),(641,13577366650333239574575),(642,1824012830304206920),(643,76473708626048742719709299),(645,1837523629186318408),(646,614087779435349809391328755766),(647,1751918947952836614),(651,626472622171535567917967384691),(652,1558296054712647754),(653,1085481322938507406),(654,1558296054712582170),(656,1747451637243011144),(663,14942272545964605792262),(670,7505115550093174195750185911320626),(678,626472622171607639805522198643),(681,17531121683048928624328710),(683,255045873156951779398740230154),(684,1824026575273435208),(685,411077715827796721407849408258558233034758),(686,916146359274931756155043266610),(687,1837537374155546696),(688,9335169526510470668403),(689,68727262109756),(690,1504245711217238030),(691,14351814606019314769930),(693,37480722275694266527842348),(694,43433863667734),(696,1837523629790265373),(699,23623073880),(700,23623073872),(701,130869909538296972991258638),(705,194621209395299),(706,9298276019114752237646),(707,1020098864315165356647139115042),(708,1103481976277581939),(714,15054128499942016876623),(715,15975330753636013957137),(716,143617366974359995321851920390),(717,37782621630646255477915682),(725,6107562013),(726,9150512881256066441231),(727,129207784136843),(728,16321753051493542756696070),(730,72544293987523164351414387),(735,1396207697397170198),(737,6899902032168378056819),(738,9334894774494520754291),(739,309515236398254119927551426594),(740,8633913987295756763182),(741,13282196226605859799080),(742,131953073455164),(743,8080637785666051260531),(744,76169189527141825707958298),(745,1121528812326428718),(747,954876934013198478),(748,1062963870932803631),(749,990463861641951598581708652594),(751,14631231578),(752,113809185431598),(756,4243233054552609906714),(769,132503030603822),(770,4169414564054959407135),(771,10552019549200142417931),(772,1085462629361762350),(773,1058470170803527726),(775,614087780800692631159679533176),(778,1139539913509036205),(779,166029410197518),(780,91282754872004453815599118),(781,817072465820229513076147380234),(782,1062978719843836079),(785,1135037413930401964),(786,202317723639856),(789,138550679928953),(795,50184320121860138040179832348880232454),(796,70730204160208885702017159),(797,113813010128911),(803,202317723639887),(804,15054128499943426261071),(811,1360219032015683619),(818,76169041795563252697882684),(820,1548465),(824,136351656935452),(827,113813212414094),(829,131955220938833),(830,203417369329699),(831,936862535235526801),(832,8080525187430506422427),(862,8080642292017880490119),(874,14315123789751604543522),(877,15089887040847405711394),(880,131951059410991),(881,3514655),(882,3547451),(883,986391134678106271),(884,1139531116678127770),(885,3186959),(888,3318031),(889,8080516178032161185927),(890,1139531116342124698),(893,1135043460169924701),(895,3514653),(900,3547423),(901,14499591230488700059682),(902,68727060521007),(903,14794739135668052885538),(904,62129386946608),(905,3187043),(907,3186983),(909,3186987),(912,3350827),(916,463901001343385614),(917,24181431311148993462222862),(918,3547439),(920,3186995),(925,3449143),(927,3547447),(929,1139531114798792861),(931,3449191),(936,7637740263871517638790),(939,114363102093451),(940,842260551895662620),(941,3547457),(942,114363102478471),(943,1612416773058781282),(952,3318099),(955,1085496717980688557),(957,3514703),(961,80273610948709),(963,1035908187906162790),(964,3383643),(966,76473192009125538680750227),(967,3514715),(972,9150670557827942711496),(974,3514721),(980,1085481323139809415),(981,1085485721589465289),(982,3481959),(986,13208332681418425950255),(994,1116972981198831736),(996,932341891634372743),(997,2080587798),(998,1859767),(999,1139535512979595432),(1004,1053922586415644778),(1007,932356186829086879),(1011,563016481593065532),(1013,14020088512500852293692),(1015,100953939995950404038418446),(1018,420),(1019,424),(1020,428),(1022,12987624833859011608668),(1024,927828394320977935),(1030,13651540937845836177511),(1042,8080642289266014240910),(1044,1135020366265188440),(1047,119856968712247),(1058,138550948626493),(1062,138553096110173),(1068,990912328974688403),(1072,118211325395022),(1073,1139543212648317098),(1080,136353267761230),(1084,63779392602162),(1091,891425031574052344718489354278),(1096,108807751488355204078362664),(1098,136355548889143),(1100,9298001285247925452954),(1101,136355549462640),(1103,1117024662808625240),(1105,792726452680319022),(1109,968370137823649937),(1116,6715263390866586460175),(1117,8855364983772758269967),(1118,9298240006262598221958),(1120,481935743771099215),(1122,7637758287067730985106),(1123,1425454),(1158,927840490828922958),(1181,856730678146176996341057290266),(1188,579425459663898571157869510815),(1203,851206721006551054),(1209,136355146809450),(1210,1504264403250921542),(1212,196819561537571),(1216,932345738851205255),(1217,8389001245),(1218,1117024662808887388),(1222,1058459725644046478),(1225,13356005721448725102666),(1228,249),(1232,2080555022),(1236,76473708761182573486997692),(1237,720976),(1239,1080990364070625361),(1241,968387730009702535),(1242,517972787932479526),(1243,270242369075757070),(1245,3416427),(1247,544997684231667760),(1249,1058448728514674830),(1251,11142297321521979711530),(1252,481918149437284378),(1253,1080983767806247005),(1256,8634112154473641828406),(1260,1657386792527724591),(1261,11142315338119512449038),(1264,1855549574514081840),(1266,981898531575742554),(1269,1558314196654440474),(1272,7490080713748104462364),(1273,1139543212648317130),(1275,1139513522008596634),(1277,91277847448039477437923375),(1278,117657408512079),(1280,117657543196806),(1283,15053083657681976754216),(1285,96218677321870),(1287,3481935),(1293,8043483057952845250653),(1294,1134987379708313724),(1297,1139531116141191322),(1298,6936818045460759527558),(1299,3481903),(1301,1657386792527913033),(1306,819735405792378934),(1307,463901001410535438),(1312,932341340804694166),(1319,720663362091032723),(1323,842260551895662682),(1330,921139219441970303187357696050),(1332,1035930179346415677),(1333,1058470171944280203),(1334,1657386792527921231),(1335,927821796849270862),(1337,193522167308361),(1338,8633787858466026315806),(1344,132505715417264),(1346,131955691233424),(1348,8389091376),(1349,3449203),(1351,8634058125027579117706),(1352,8634062630277010899082),(1357,8486484158686758821927),(1359,986406529451647123),(1360,136350045495326),(1361,932332544376094859),(1368,13208413754460270772294),(1370,15089999657227509891106),(1372,9298275992726473170974),(1373,3416435),(1379,983142),(1380,753744),(1381,136355146186807),(1384,2039922),(1386,983154),(1387,933943),(1389,136351656951838),(1391,657603620183785518),(1394,13651153631026661179442),(1395,16644243511),(1399,1288072926217846801),(1402,16644489368),(1404,132506990485703),(1408,990912328639144083),(1411,3481963),(1413,136354072313911),(1414,136354073067610),(1422,932341891634348167),(1429,96768164479022),(1430,9298240006267967611082),(1431,9298240006267967471818),(1439,13577366650333239771215),(1451,193521630543951),(1453,114852565094406983399596124),(1454,277331515939561726010775109666),(1457,130305953980587),(1458,168229171781655),(1462,1630361895557636173),(1463,13318999609771288756258),(1464,76473192009122789901680778),(1471,1085468127255675049),(1473,8486322008206566809616),(1475,1085463728806281351),(1485,247605539200129040543652315146),(1486,63779392733266),(1493,896344759624742151614636867626),(1497,6936818045462168944774),(1503,76473708738656327737770163),(1505,842269349062525062),(1506,15089945614031377539106),(1507,13208413748962376736809),(1508,113808983597131),(1510,9298244509318241714379),(1512,8597119600884155211944),(1521,824246703410593939),(1528,26391433527334),(1530,6973711533054328791094),(1532,1058448728716075162),(1538,208915598639157),(1539,14315123789751940145186),(1542,14905419600110645796898),(1543,102816485294234),(1545,9150427321111833264248),(1546,15089981642828396462114),(1547,1139531114798727325),(1548,792729753027223687),(1549,1058449279075868826),(1553,7583793199),(1557,6899902026121131114550),(1558,1892407),(1559,12214796342),(1563,8597218666330316988586),(1566,968388282986668167),(1573,98416425255046),(1579,7933036814229268979851),(1584,986376289995858059),(1586,13651113095330943262802),(1587,11031603344631304355874),(1592,29922832695026112912244742),(1593,7584022607),(1594,1121528812259319953),(1596,1441220604195102737),(1597,1139531115805270173),(1607,129207784546474),(1608,12765628834750780792858),(1615,7600878300365559554063),(1618,788217906391621767),(1619,986376289995923603),(1623,846779546095444138),(1625,9298244509318241452204),(1626,842260551761551502),(1627,986399381686542483),(1628,87421443252359),(1630,9335169526511208620205),(1643,9335151511563211866284),(1644,1139513522210095274),(1645,71032730812578761746538634),(1647,788223404620783751),(1648,96768768532615),(1649,1139547610761617589),(1653,753752),(1654,1139544862318485692),(1655,911198831170329092483483123760),(1657,13355929156955920621615),(1660,1058466322915647630),(1662,136353804386393),(1663,581900130816564151434351984796),(1665,12282216478),(1667,8634058125027780444298),(1669,1080977172481056822),(1672,193520154042445),(1678,120410617364573),(1681,13208386729564038815782),(1685,1135020365459718225),(1686,927827294809628700),(1689,623996742093032377854448730280),(1697,247606446115881703097323814922),(1698,1085481323139948679),(1699,6752296548333794738314),(1702,792727003308638254),(1703,1116991675178483832),(1707,1058449279075877039),(1710,124806650757288),(1714,9150404784419448447030),(1723,1548336),(1727,8080516174183870578843),(1728,1139513522210095258),(1732,136351656837136),(1733,8633913996085943459883),(1735,1035926881885814886),(1736,1630433370859986986),(1737,9150620988537844391975),(1738,11807033199946923212847),(1740,175929444237359),(1742,968367938397724810),(1747,413),(1754,747805852612901954708832616486),(1756,10604183582),(1758,9150638968851158327395),(1759,132503030800430),(1766,93469629595694),(1774,14315231909132372639788),(1780,2039994),(1783,68723436568618),(1784,1288055334031802385),(1795,3959816221),(1797,491568),(1798,1450044),(1808,1139540462795194525),(1810,594245071879327059109264850984),(1811,1135035763588415581),(1813,12765628834200219279389),(1816,108203104088588605979025455),(1820,1135043455740772441),(1823,1499256),(1828,842273747645841542),(1830,9298212923639857995875),(1832,1117012562409136157),(1833,13208765039629923311714),(1836,1360149213027319846),(1838,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55471c85490ff9 0x86446341559052 0x98e13188c68433 0x231a10fc21f118d) (w 0x86c46340b18162 0x2b605688c68437 0x231a05bc297016d 0xa5c13542b18562)) (q (w 0x98613088c684d7 0x231a156c2ad118d 0xaac46340b38166 0xb5e16b88c68557) (w 0x231a154c2a9118d 0x282c46342ff8fbe 0xc7662b88c68607 0x2dc2192c4a5118d))) (q (q (w 0x32944634329852e 0xd4e65e88c6869f 0x231a1aaccaf118d 0x336c463435799be) (w 0xd864e188c686b3 0x231a1c1ca41118d 0x338446343859a8e 0xe8e6bf88c68743)) (q (w 0xb8a1d5c2970a99 0x2dfc46342e3852e 0xef625588c68767 0xc821e5cbb3118d) (w 0x29ac4634321852e 0xd1614b8344879b 0x231a1eacc37118d 0x33fc463400d801a)))) (q (q (q (w 0xf8e60d88c687b7 0x1e321f5cbf9118d 0xa5c02043ed852e 0x15602a88c68083) (w 0x231a1f9c61d118d 0x68446343f78c2a 0xfee6ab88c68343 0x231a024c049118d)) (q (w 0xa5c20e41c7838e 0x102e45588c687ff 0x231a206cb87118d 0x1a04463440f8de6) (w 0xee61dc88c6882f 0x231a20dc6bd118d 0x2314463441d8f92 0x10a614b85cc883f))) (q (q (w 0x231a1e1c3c3118d 0x2524463442b9832 0x34e06988c6888f 0x231a05ec0bd118d) (w 0x2c744634235846a 0xa601488c688af 0x231a0b4c169118d 0x3a44634097812e)) (q (w 0xade15b88c681d3 0x231a110c221118d 0x51446344739786 0x7260e488c6828b) (w 0x231a053c0a7118d 0xbc46344798ea2 0x10c621888c6805f 0x5aa0f3c1e7118d))))) (q (q (q (q (w 0x1204463416b852e 0xfa61f488c6852f 0x231a0fbc1f7118d 0x3b4463447f8c1e) (w 0x29605288c681db 0x231a16dc2db118d 0x19fc4634047808e 0x9ee13d88c68903)) (q (w 0x329c6308cb91179 0x123601b8aa0890b 0x2b9c076c1cf01d9 0x2442fb80c4892b) (w 0x12c12186eb0be2 0x271c19b8245002e 0x1254161820f146e 0x369c3e382f7089a))) (q (q (w 0x216c13c873f0e5a 0x24e44b4895b0866 0xd0c47a88ad129a 0x123401b832d02ba) (w 0x16ec2b540c58622 0x382c388863306f6 0x227c56484bf0332 0x25342ee832d08ee)) (q (w 0x25a448b847512b6 0x9e43728da70f8e 0x1ab4062834311ea 0x9941ef885a818b) (w 0x9dc49c81cb0706 0x6d4059834311ea 0x27cc20080a70c1a 0xeac18388630486)))) (q (q (q (w 0xcb424680c50622 0xa5415581cc82bb 0xd0c13b83d902a2 0xc1c0ae82e70542) (w 0xeac43180a70486 0x12341968311018a 0x11aa053c32d033a 0x74c24240c581fa)) (q (w 0xcb40c682270df6 0x2b9c4b8837f12d2 0x29c246834311ea 0x17740468ad481fb) (w 0x29c47a8971129a 0x224422c408d8686 0x134400f89170b4a 0x36414d810f18e2))) (q (q (w 0x37bc19b835d02a2 0x221c2c182f704aa 0xaf4389870b0f5e 0x365419f833d048a) (w 0x2534456832d1512 0x1cb46d3875306fe 0x1dec13c86e50e7e 0x2b9c3fa87470ff2)) (q (w 0x25c44ad808d1b26 0x3f4313834311ea 0x1774196848d014e 0x29e1028dcc811b) (w 0x1942046c1470119 0x17207ec5930b1a 0x17620c83f1165a 0x2920aec15109a1)))))) (q (q (q (q (q (w 0x5fc1e740a58c06 0x3ac347808c8333 0xd3c5278a1c811b 0x21a075c1cf028a) (w 0xb0c3184087891e 0x5fe0bf8382828b 0x171a0dacde90919 0x51c15041cb9456)) (q (w 0x148c12489f083a7 0x95417f8a6906fa 0x11e40a881710066 0xcdc087817f0706) (w 0x144401185c9040a 0x1fd454582790e7e 0x2cc22682f7011a 0xc427383dc848b))) (q (q (w 0xfe41ec81510706 0x2cc12284470486 0x2552122c08d065a 0x257c4b18911045a) (w 0x8b66d387c70f2e 0x42117c2f7045d 0x2a2c117424985b6 0x8044ad422f8fea)) (q (w 0x8bc299824884cb 0xcb411682650b02 0x6d40e982450d5a 0x8be196828b011a) (w 0x24e427b83c707f9 0x52423a869d0682 0x3f46d3879705e2 0x2a2c3288655097a)))) (q (q (q (w 0x26ec5b682f70fea 0xcb41328581043a 0x29cc0298e248293 0x124c4898bc70cc6) (w 0x9245b6814912d2 0x26ec3a38da70f2e 0x194432a84bd043a 0x2a2c19682650b02)) (q (w 0x52611682f70fea 0x5220e8c1d10cf5 0x1ab4122822f028e 0x5260e981b5011a) (w 0x5c60a881710ba1 0xe0c2e4810f0b7d 0x8be04680b30046 0x916046832d0525))) (q (q (w 0x369c3cb8d1d16ad 0x2a2c2c086550932 0x72a124c2f70fea 0x3e42fc818d0cce) (w 0x160432882491232 0x3f410e89bb0f8e 0xcfc3fa8a8b05ee 0xb2418a40f99b4e)) (q (w 0x25742c3833d167e 0x94407c82d5121e 0x1a5c0c58da70f8e 0x16541f3807a81f3) (w 0x38471282d10a1e 0xcfc36a86db097a 0x19442048255067a 0xdfc02984710caa))))) (q (q (q (q (w 0x25ac24989130b02 0x91407c88a512ae 0x1fe43bd8da70f2e 0x2a2c07e821d1376) (w 0x1cfc117818b0fea 0xbdc0da817104f2 0x14e0e9808d0292 0x47c0d982390215)) (q (w 0x19c02c8b2b150a 0x7dc1028133063a 0x43c018833707ba 0x21141c180ed07d2) (w 0xf641ad815106ee 0x2cc223824307f2 0x9e4372873f065a 0x74c17b81b5011a))) (q (q (w 0x20ea018c0530292 0x2464050834101d6 0xfa202cc08d0316 0x43412a884d02a2) (w 0x1640d2837f031a 0x62c0da8da70f8e 0x2340a480530062 0x744035405983a6)) (q (w 0x25ac48989350142 0x62c0da8059124a 0x2340a480530062 0x13244ab403183a6) (w 0xd0c04a825480a7 0xbdc04682790dca 0x1c3c17c85da80b3 0x9cc00c807b89b2)))) (q (q (q (w 0x366419e86191cb2 0x23c410785b90b7a 0x23b4221838711de 0x1d4c196888511d2) (w 0x1d1c13c872d1b4e 0xc404687f51516 0xd0c0a38962812b 0xe9c4fd40a1811a)) (q (w 0x2a6a075c2f7094e 0x8342fb81671c42 0xcfc72c835f03de 0x255c1008a690586) (w 0xddc1bc837b01d6 0x9342f484a70cae 0x25417b80fd0142 0x1cb46d387c7065a))) (q (q (w 0xc43fa8a8b04f2 0x3ac0db40958d5a 0x74c05082f7049a 0x9e43968031012a) (w 0x78432b4031985a 0x17e41c7835e812b 0xe3c3e3835e8143 0xb0c6118da7067a)) (q (w 0xc456b40eb8686 0x256c2c081b08063 0xdec1a18963115a 0xdc356862700b2) (w 0x1fd454580fd0e8e 0xc404682a105ee 0x172a018cad705c2 0xaf44e3408d96de))))))) (q (q (q (q (q (q (w 0x5946dc40ed848e 0x51c01840f98d2e 0x42e1a189708063 0xdc150805906fe) (w 0x1dc30340318062 0x115202cc2790e12 0x51c0184077867e 0xdac432403195ae)) (q (w 0x2b7a086c0370062 0x2cc011838502fe 0xc40b088648167 0x15601880550272) (w 0x1f1c02b411f86d6 0x1c340a4c4491b4e 0x234c46d88df11ae 0x47c01888c91102))) (q (q (w 0x7b20b0c36b0bba 0x47c17180230332 0x134109850c82cb 0xb3c285809109da) (w 0x276c2fd86f10502 0x1cb40a286db03de 0x8241bc837b0f8e 0x369c13c85b90422)) (q (w 0x112438682c317e2 0x362c46f88d711b2 0x232444088d311b6 0x47c01b844d0062) (w 0x2bd201bc36b02c2 0xc418d81c5039e 0x16ac0ca8576809b 0xdf4703853b02b6)))) (q (q (q (w 0x2463fc879d0dfe 0x100c23780c511c1 0x210c02684c31356 0x220446480370122) (w 0x4340b288d111a6 0x57441340918062 0xdf41a689c91b2a 0x237c464804d1086)) (q (w 0x47c6d387530062 0xd340898826809b 0x236402680c591be 0x136018810d0122) (w 0xa8c152824b0aad 0xb041bc837b01ae 0x2a44048d95146a 0x1cb402680750146))) (q (q (w 0x4346d382790ea6 0xc446b88d31192 0x26a4470404d823e 0x20246ca8c7906ee) (w 0x123c61e88ce8123 0x35146d387530122 0x1d746c887988123 0x13a4032846c8153)) (q (w 0x4427589b307ae 0x121c05780c51356 0x362c46c80a908de 0x1344dd8d450122) (w 0x47c01888c9043a 0xb841b5810d006e 0xc6405040379bd2 0x1965e68468809b))))) (q (q (q (q (w 0x209a048c0f90219 0xb3c27a88090816 0x237c4678da700de 0x24401b803111b6) (w 0x1ac468406f86d6 0x1a1c02a40a191c2 0x1a1446f405580de 0xdc02a8d0b047e)) (q (w 0x1a4c09c803111b6 0x22b40ef40558272 0x1be23a82c3047e 0xdfc3f585591819) (w 0x1f12054ca890692 0xd2421c40c5823a 0x31ec4218e0701f3 0x12c4216840111a2))) (q (q (w 0x23646c58cf30bd6 0x2a447083ab13a2 0x1e5c3f28b0714e6 0x235c46f8da70fee) (w 0x232444088d3119a 0xdc18880550062 0xde048811f06d6 0x303202ac6930671)) (q (w 0xb8401b40918a0a 0xc408340379bd2 0xd44018c36b006e 0xf9434f84f6806f) (w 0x4fc32385470a86 0x29b44ba8c7316ae 0x226c4388af50ce2 0x1fdc3cb87c7141e)))) (q (q (q (w 0x305c20084191b4e 0xfcc05e85f50bee 0x2a601882630622 0xdd41bb8e0d082d) (w 0x41e018826306da 0x7b2054c0a90339 0x9ec230860b0162 0xc413180d30832)) (q (w 0x18cc16b867a821b 0x369c08387c70566 0x106401882bb0242 0x17d41fb85f70562) (w 0xc441f981e7017a 0x122401880a904c6 0x122408640a98152 0xc420c860b0622))) (q (q (w 0x1a1c14580a8820f 0x70c26340a98152 0xc41ce87430aaa 0x26bc1098816821b) (w 0x11bc23284810802 0xf842998ac90282 0x288c37485b5065e 0xc41838da70f2e)) (q (w 0x16d429183e08227 0xf5c058841b08da 0x335c26381e90cf2 0x98412c8367030e) (w 0x44c44d411f8062 0x2a41218307023e 0x114c01d85708227 0x2d5c438411f96ae)))))) (q (q (q (q (q (w 0x3242fb83e10a66 0x256a09ccda70f2e 0x4e4132413f8686 0x5d422241398dd2) (w 0x14cc2a889851b3a 0x100424c83e10512 0x324036864f0bee 0x90c3fa8a8b0b02)) (q (w 0x197433c80e704ca 0x61c66b84c703d2 0x43444d813906ce 0x8b400880310486) (w 0x2d8c5df40e78d5a 0xb943a185550dea 0x436018817b073a 0x964054811301cd))) (q (q (w 0x29a073c03104c2 0x2364404831f0bc2 0x226c1a182cf11ae 0x3a43fb87ad1b4e) (w 0xb3410a40a78062 0x132c1bb8e0b0686 0x17dc2c885fd029e 0x29b443841138062)) (q (w 0x2ac44bc80210226 0x369c3e385b9063e 0x862c087f70f5a 0xd5c2138cd91a9d) (w 0x2d5c23f881d0a66 0x21ec0a8818715de 0xc42e28169122e 0x44c01082008227)))) (q (q (q (w 0x9e43848da70f2e 0x86356822d1136 0x27842b888811789 0x369c14083430692) (w 0x39c05380208227 0x2c40f440218152 0x10041e2846d153e 0x1eb42c0806d1562)) (q (w 0xc413082430fee 0x256c066897081cf 0x4e407382008273 0xc1c4b9889b0486) (w 0x21f4458811e81cf 0x1b4558859111c2 0x160406480cd1756 0x9e43848da70f2e))) (q (q (w 0xa043fb8b070f5a 0x25741e0890e823f 0x114401d4141823e 0x14c324818f00da) (w 0x2514489887712d6 0x1e5c0a088db114a 0xee13c87091b4e 0x166a09cc13912d1)) (q (w 0x26446b893d067e 0xa0431580cd16b6 0x2e7204ccda70fca 0x19f404c8053095e) (w 0x46c0bd8a910932 0x4e43fa8a8b0076 0x984073803112e6 0x134a04cc0310486))))) (q (q (q (q (w 0x5ec20f8205063e 0xddc1b8836d01e6 0x25cc3fb87ad0cca 0x84054809901d2) (w 0x2e6a073c89b0062 0x21f408f833f010a 0xe341c884d311c2 0xc4c08d80fd0276)) (q (w 0xdb4265817b05d6 0x1c24332837706e2 0x2a2c3fb8a0f04f2 0xdc4b980990fea) (w 0xf0408d411f8062 0x5a448b897102f6 0x226c0188099023e 0x86054802101ce))) (q (q (w 0xdd4192813d1521 0x8204cc031181e 0xc0401840218516 0x46e182803081cf) (w 0xc208fc28d0061 0xe540184141872e 0x56e12f8030828b 0xc20aec2630061)) (q (w 0x61c01841618312 0x59e0bd803082cb 0xc20b8c1850061 0xda401841758302) (w 0x5de0bb803082f7 0xc20b7c16f0061 0x5cc018417d82fa 0x5fe1b6803082e7)))) (q (q (q (w 0xc20c0c3710061 0xdbc018418586e6 0x6261ce8030830f 0x95a0c5c3750061) (w 0xdc17e418d806e 0x65601b8252831f 0xc20ccc2590061 0xc3c01841a584c2)) (q (w 0x6d618480308367 0xc20dbc3630061 0x295c01841c386ce 0x72e6158030838b) (w 0xc20e7cbf50061 0x3cc01841d19602 0x74e192803081e7 0x154a0efc3290061))) (q (q (w 0xd5401841f7806e 0x81665a80308403 0x2d92104c3590061 0xd840184213806e) (w 0x8be6718030842b 0x2e6a122c2b30061 0xdc6a14249806e 0x93665b80308497)) (q (w 0xc2128c0371b69 0xe8c01842539b02 0x95e01b839284ab 0xc212cc3cb0061) (w 0x2894018425f9cba 0x98e609803084c3 0xc2132c7590061 0xd1401842779132)))))))) (q (q (q (q (q (q (q (w 0xa26185803084f7 0xc2146c3810061 0xf6c01842938996 0xace1f180308543) (w 0xc2164c3eb0061 0xe6401840f181e2 0xb461f68030859b 0xc20a7c14f0061)) (q (w 0x68401840418082 0xb6e1fd80308343 0xc2024c0490061 0xffc01841c7838e) (w 0x97612e803085c3 0xc2165c2cb0061 0x1f3c01842e390b2 0xbc6207803085cb))) (q (q (w 0xc217bc4170061 0x3bc01842fd8772 0xbfe2e1803081df 0xc2180c7770061) (w 0x34c01843058b8a 0xc2601b859881a7 0xc205ec0bd0061 0x8d40184035806a)) (q (w 0xa60148030846b 0xc20b4c1690061 0x25c018430b981e 0x3a60748030812f) (w 0xc2187c6e70061 0xdc05f431588e6 0x7260e48030817f 0xc2017c02f0061)))) (q (q (q (w 0x79c018431b8862 0xc76724803083cf 0xc215ac2b50061 0x12cc018426784ce) (w 0x18e01b8062864b 0xd1a018c9f70061 0xdc0dc4329806e 0x36181800c806f)) (q (w 0x6e613882731c15 0x36c06e89d10ca9 0x6e40fb4303822e 0x86010819c8373) (w 0x210a16bc2d70855 0x220446988e104da 0xd16349802a865f 0x69402a434781fe))) (q (q (w 0x7521a6c0ff000e 0x43c09587cb19fa 0x5440bd86930676 0x122407f821f069a) (w 0x75601080a9068e 0xd1e07483450239 0x1c2403a81bd1a05 0x1540a88dcd04f2)) (q (w 0x3fc0028007043e 0x840ea83470912 0x8601086870152 0x3c1718dbf0761) (w 0x2a60e48141060e 0x88c24585d5052d 0x514007801105c6 0x2bd20eac3150392))))) (q (q (q (q (w 0xc9c18384ad0246 0xc5405481d504ee 0x14aa054c021030e 0xf5c251846b035a) (w 0x6b66df841c8247 0x104c0b68123060d 0x2a405887a90482 0xec429640a98042)) (q (w 0x158416e84231b7e 0x7560d2815d0282 0x175417483bf02d9 0x51416e8dbf0092) (w 0x6940ae8a910946 0x1260e4818703aa 0x27444708d650c9d 0xddc7068d32828b))) (q (q (w 0x7e41d2422382ba 0x440ea80490446 0x840e481870152 0x13ac16287ca8093) (w 0x128c23789ab076e 0x106c1eb816d08d6 0x2c43d483070162 0x1ea400485170042)) (q (w 0x840e480b1035a 0xcac0a58af48013 0x2cac07a80250d8a 0xc1c1e983a11502) (w 0x5940f481c30a2e 0x532012c021034a 0x7646ce803d09fe 0xf60d2860315ea)))) (q (q (q (w 0x19744398c6510e9 0x1d43628499037a 0x2a0401280f509d2 0x145c1e9803d0742) (w 0x1fd454582790e12 0x59c0d2816503d2 0xc1c0ae81510386 0x32443a40258042)) (q (w 0x17dc03a81bd10e6 0x9416e84b9081a 0x1c2412180210392 0x6940b281e904f2) (w 0x960ae81510386 0x21cc55c880d10e9 0x4427581bd09d2 0xe844148075005a))) (q (q (w 0x1c246df82d71146 0xb63fa8a8b04f2 0xd0c56d85ad0379 0xcbc69980a98c06) (w 0x840e48025005a 0x7a400482790e12 0x70c0b381a502ca 0x674024815d02a2)) (q (w 0x118c22e82b6804b 0xf0c008849709d2 0x46c12681d11522 0x8418a8c4b01ee) (w 0x940db817b034a 0x48c0b6402d82ba 0x1ea400882410826 0x940bd802d0162)))))) (q (q (q (q (q (w 0x27406840498042 0x2b240eb87fd08de 0x1cc299803d088a 0x158428b84df09ca) (w 0x7e40db810d033e 0xce454882910646 0x1e5c0bd81a5000e 0x256a01ec15d1b4e)) (q (w 0x39344ae40739b7a 0x195401e80730cbe 0x12643fa88791516 0x72401680491522) (w 0xbac0d2815d0042 0x960ce802502f6 0x62c1bb8e0d05ed 0x69c06a402d82fe))) (q (q (w 0x8d201ec3a50352 0x8dc01e83650a9e 0xf0c00781d10562 0xbfc18580b501ee) (w 0x55201ec2b50566 0x369c2758797004e 0xa419183071052 0x7ac14886031b7e)) (q (w 0x59c0b282550a4a 0xf342fa802d007a 0x840e483110342 0x218a01ec107004a) (w 0xf40ce404985ca 0xf5422f8296807b 0xf0c007800d0a62 0x264185818b01ee)))) (q (q (q (w 0x95204cc1c905fe 0x9401e80990cd2 0x13ac096409d8042 0x369c3cb8ceb0ffa) (w 0x67c28b83070a66 0xcba05ac3230392 0x1fe437180b50152 0x5fc14981eb0012)) (q (w 0x9543018dbf013a 0x5440b3816102ca 0xf401280210132 0x7c41de80108013) (w 0xf0c13782b10436 0x24016811f0366 0xa2c01081c9004a 0xbf418881e68013))) (q (q (w 0x960ae82c90512 0x7d4014821f0675 0x9140bf8049074a 0x5840b282550712) (w 0x5741d982cd004a 0x2cac08e8096804b 0x3c10c8dbf0053 0x7a40cc831d04a6)) (q (w 0x8c1a28687068e 0x1a1c1a28028801f 0x8c10c8d328047 0x941a38199001e) (w 0x383400480210d0e 0x241a2825906ee 0x108c1268338801f 0x8e2b081a503aa))))) (q (q (q (q (w 0x1a4c011825d0561 0x8e012868706a6 0x3c469982190675 0x6943498339036a) (w 0x8c34380250332 0x5a411082b08047 0x61a011c6870046 0xe246df82451aee)) (q (w 0x8e24480230576 0x3e0048021001e 0xa61a281e9068d 0x1a4c59580750325) (w 0x5446a68315043e 0x3c0b282790e12 0x1f2c12d402d8012 0x116c19d810f0256))) (q (q (w 0xe6c18a85170776 0xa40a881c30552 0x94007816102ca 0xb46df8389048a) (w 0x8434986870ac2 0x59406283250012 0x36fc1c4800f02c2 0x840048687005a)) (q (w 0x5540978034804b 0x36fc0128da70f2e 0x59c01683890c06 0x594062821f0052) (w 0x84343800f02c2 0x2600484890012 0x4f418381fb15e9 0x17d418582ff08c6)))) (q (q (q (w 0x57464782b50592 0x10fc067400f8622 0x4042eb80c1073e 0x2bd42f08d9d007e) (w 0xddc44d828d044e 0x74c0c3803104a6 0x46c26340218332 0x66401081b7004b)) (q (w 0xc1c18a8009001e 0x2c431c84568043 0x2400781d30042 0x66401283148043) (w 0x941eb8010804b 0xaec7058377030e 0x3c01082ab151e 0x3c05381d30012))) (q (q (w 0x2d5c0898938801f 0x21c4715864708ea 0x62456d889b0ce2 0x1e3c6d387c70f2e) (w 0x86356822d0ff2 0x8240108025030d 0x2400781d30622 0xa62c48cd6804b)) (q (w 0x61c0cc8025000e 0x74c18882090042 0x602012c009001e 0x3c10480250042) (w 0x3e188800903a6 0x2382010c6650969 0xd0c012c8d7019a 0xb64b981391136))))))) (q (q (q (q (q (q (w 0xc4400780bd0486 0x13f4258895c8063 0x5427684350bf2 0x4ec6398b570502) (w 0x369c3cb853d01fa 0x1fd454587f7160e 0xcfc12b40158272 0x78c2fc85fd11c2)) (q (w 0x8444d8015062e 0x4242c881390076 0xddc0c0401592e6 0x25cc0b48021006b) (w 0x3c0188311017a 0x210c0e78158801f 0x2b6c44088d311a2 0x861bb81890686))) (q (q (w 0x562018c49d02a5 0xddc0c4885b0a76 0xc201dc8ad129a 0x191c485400f801e) (w 0xfe68580a0807b 0x2ac400b83c5008d 0x23444e881bd0f96 0x1c24440886511ae)) (q (w 0xd0c3fb87ad04f2 0x5746d38151059e 0x10c4b140479136 0x21ec04b895b11be) (w 0x34c0a88009008e 0x2a3a021c15d001e 0x9fc03a85811ca6 0x1eb413c8709037a)))) (q (q (q (w 0x2ae408840478fee 0x34c02380108093 0x672023c89b0092 0x14cc06340438086) (w 0x33bc019851d0902 0x107c0fa82390646 0x5fc07982930576 0x1f1c3c782db0542)) (q (w 0x34c6d387f90042 0x10042f885f701d2 0x54418880bd0bea 0x7d415686388067) (w 0x3cc1498201083e 0x3a4069802102fe 0x12402389728093 0x3c0a880090066))) (q (q (w 0xce0ce804301d2 0x235c46884b11199 0x245c25889388087 0x8b4021834312b6) (w 0x90c0ae80150d5a 0xcc00487f7160e 0x1262d78208808f 0x84079802902fd)) (q (w 0xc0c0314021860a 0x24e43e58119010a 0x21ec46f891700e6 0x1ab4116802112d2) (w 0x1dec13c870902a2 0x2a2c3fb8b070ff2 0xc4402480470fea 0x86004800f0066))))) (q (q (q (q (w 0x7dc13882730751 0x6f408c804b0606 0xbbc01f80150f96 0x1c2454580490042) (w 0xc4413c87f50eb6 0xcc00781510012 0x74c104400f833a 0x31cc42440158092)) (q (w 0xa2c00740218882 0xa60af8062801f 0x6fc0a880750569 0x18411e40338376) (w 0x71c0a78d5d001a 0x360ae88630c1a 0xad201fc34311a1 0x12640a884e908c6))) (q (q (w 0x43c20085190a3a 0x4438487890066 0x1acc27587ed0fca 0x18ac32f85390346) (w 0x17c42fa85f7007e 0x3a40e4800d0622 0x24007819d02ba 0x52006c28b15b6)) (q (w 0x24006819d0622 0x17dc05d8468801b 0xec03680c90802 0x256c03989631a0e) (w 0x34c1218343012e 0xd0c07440159616 0x73c5644015802a 0x1eac0ff846f0176)))) (q (q (q (w 0x179c2f585f70802 0x382a019c7f7160e 0xd24124824b058e 0x202402c834b0066) (w 0x236446f88d113a2 0xc1c052801511a6 0x3c006800915b6 0x1b200ac28b033a)) (q (w 0x258c121806b1792 0x25c074897100e6 0x3400a8b0b0686 0xd2460a40338012) (w 0x180427884ed0a16 0x50c201806b08fa 0x237c46888e11012 0xcc44088d311b2))) (q (q (w 0x3400a800f014a 0x1192019c19d0012 0x1904311843d17a2 0xee2e981c91966) (w 0x89201fc1470065 0xaec705838f156a 0x8ac602846f0076 0x100c29c806b08fa)) (q (w 0x23444e888e11012 0xfc44088d311ae 0x369c3fb87e50f5a 0xcc34b8009014a) (w 0x2b44007800d002a 0x1cc01440158066 0x2b2c20283ef0116 0x9e438488710686)))))) (q (q (q (q (q (w 0xce58687f7160e 0x90c42181890401 0x236446680431c56 0x1fe43c78b0d0066) (w 0x5400487f7160e 0x1fc0554033801a 0x180c58688711b12 0x9e4384800f0066)) (q (w 0x1e2019c0150012 0x135413a87bf0126 0x29cc2028d110bca 0x21b44348a750962) (w 0x21bc439887b10ea 0x1fdc3cb8b070066 0x3c31380091b4e 0x674356800d002a))) (q (q (w 0xfbc24f8062801f 0x258c03988c10116 0x1c241a186fb122e 0x2c343fb8b0704f2) (w 0x9cc39081948067 0x10c1f786490ac6 0x237c46688e11aca 0x2c3401988d311b2)) (q (w 0x369c3cb82790e12 0x3c56d87f7160e 0x67400680150012 0x1407d400d8516) (w 0x3e0ae83470412 0x122400680090622 0x25c0cd4015801a 0xd141a3811d034a)))) (q (q (q (w 0x3400480150067 0x2140af81b88077 0x1a4c48384050962 0x1fe43bd82790e12) (w 0x4c09087f7160e 0x11d417d403f81fe 0x243c16a840516ae 0x1dec3cb8281007e)) (q (w 0x1f1c090803d0ff2 0x214014403d9b4e 0xf448b8073080a 0x1fe43bd82790e12) (w 0x4c09087f7160e 0x340c014c5df01fe 0x2d5a01ec6ad045a 0xbbc01489111c4e))) (q (q (w 0x4846d38797007a 0x148424d88c08053 0x57c27c850f0a16 0xa3c68883ef14e6) (w 0x248c48d8907080a 0x1e5c13c8709123a 0x21ac3fb8b071b4e 0xf608e80130d26)) (q (w 0xfe0bb817303e9 0x5a43048d4f043e 0x90c42d83b31b9a 0x245c4b184b11c56) (w 0x21ec04b895b1272 0x1fdc58387f90f1e 0x340048029007a 0x34244803b002a))))) (q (q (q (q (w 0x1943af846a8013 0x1a1c00440158b02 0x3618d8009801a 0x3fa014c53b1921) (w 0xbc40b880b30046 0xca011c00d0012 0x3e2448311001e 0x3ec09a80ad0399)) (q (w 0x241c014884a8067 0x1fe43c789231236 0x2b410f82150077 0x5bc0ba817d018a) (w 0x3c017803302a2 0x2600680090046 0x2600486870019 0x3646c802511b5))) (q (q (w 0x602007c04311b1 0x1f2a011c3770486 0x1fe437181bd002e 0x5940b08786802f) (w 0x1a441058008804b 0x5840fa40098012 0x1124004402f82ca 0x11dc004403386ee)) (q (w 0x276431d8156807b 0x17dc2f682c308ee 0x369c3e382790972 0x2aec0c382eb01fa) (w 0x10e0048adb043a 0x364c1a1814911ad 0xb0c72c80950c4a 0x1fdc5138da70f8e)))) (q (q (q (w 0x226c0198042808f 0x12e414384c68087 0x1052019c0430066 0xb0c72c82a3138e) (w 0xc4402e803c8087 0xbd40c8861a807b 0x7bc041865f0eea 0xa8c6c98a9b0db6)) (q (w 0x39641c7838b0c4a 0x112404a80470586 0x1fdc5138da70f8e 0x2b6c23b844d1136) (w 0x56c16e8229007a 0xb412180090bba 0x6f2019c0330486 0x11c44d4037806e))) (q (q (w 0xde01b89a0807b 0xcc00480350891 0x319c12840338516 0x2fa023c273006b) (w 0x7ba024c27518ce 0xe3c025c9310a5e 0xccc4ae805d0f96 0x308c5f889c70086)) (q (w 0x5e4044833d067e 0x369c3e382c30c4a 0x10e3fb8a27012a 0x257202cc71b0319) (w 0x942026c955009a 0x1c746068e0b071e 0x10040af84dd05ea 0x1744c68935165e))))))))) (q (q (q (q (q (q (q (q (w 0x1d445d80890106 0x20644b585dd006e 0x251443b88a500d2 0x1da030c7f7144e) (w 0x18e029895f01da 0xaec6ca82950921 0x246d38e0b0ea6 0x183425c83770622)) (q (w 0xd0c6c940658066 0x11b4445406b8012 0xf142c7840105e6 0x16044da80cb00da) (w 0x1ca403a808f1596 0x32c2c784d880ef 0xdc1818119057e 0x1fe437189a1146e))) (q (q (w 0x7843fa833d1516 0x253403981b080f3 0xa6c705834304e6 0x189c03b81e100f2) (w 0x1fd454587f70f5a 0x1ab4035813f00ef 0x3e4705406b8012 0x17dc21684b906ee)) (q (w 0x1fe35680c900da 0x21614f829902ad 0x198c39983290ca1 0xe26c80030b62) (w 0xa6c4d08303003e 0x93c44087f51516 0x168c2e085a711b2 0x274413c88d3010a)))) (q (q (q (w 0x22e46b87f70f5a 0x15ec46680750a35 0x169c1e2808b0896 0x165c404807f010a) (w 0x235c4e888df11b2 0x9e4035888111a6 0x1ae00487f70f5a 0x196019806515b6)) (q (w 0x844216850f1bb9 0x289c15380c900da 0xa2c032408b8fee 0x1b8c30b803680cb) (w 0xde3fb8a270ff2 0x40a049c08f10e1 0x169c17a8c71181a 0x11ac20083c502be))) (q (q (w 0xf3c247893908d2 0x245c40e833d0452 0xd0c4a688ad1a9e 0x224047808300fa) (w 0x83c085803700ea 0xc042ee80650012 0x1fdc3d680330622 0x21c204bcadb027e)) (q (w 0x14446884110382 0x8442ab859f0a5e 0x632028c8d31102 0x126402882a7009e) (w 0x1cc40c788790ca2 0xaf46068c070e36 0x26840de815701b2 0x9e446988810bba))))) (q (q (q (q (w 0x289c3fc877b0dc6 0x13e3fa8a8b0fee 0x2344234840102bd 0x327c08283cf091e) (w 0xd2402780750112 0x237c6b280691012 0x234c46b886511c2 0xcc00480971102)) (q (w 0x13e4134405180ca 0xc0c08c8231049e 0x2a2c4d08a370e52 0x1eb410785a30fea) (w 0x146c48b40978fee 0x20741e28075011e 0x258c03487b5012e 0xd0c4a688ad00e6))) (q (q (w 0x25e3fb87ad0c4e 0x26656d8009027e 0x1f9c35a8435075d 0x2760718309062e) (w 0x274108801f1369 0x1b8c4d081bd0036 0x2a2c32887e50ff2 0x1fdc3d6847b0fea)) (q (w 0x1f9a04ecda70fb6 0xc2427c83170abe 0x38c04e80890106 0x359446c865108f6) (w 0x51447089d111be 0x220446988d710ca 0x1f6c3d68a8b0132 0x1446d387f70fea)))) (q (q (q (w 0xce03280330012 0x11ac237848f01c9 0x2052028c075079e 0x23c03e890f18ea) (w 0xce145803280cb 0x1ca411882470119 0x13e4503408d946e 0xa9400f83e50462)) (q (w 0x52050c9b50196 0x327c45c8015891e 0xa6c01e40a580ea 0xf635685dd0012) (w 0x2fc4053c2430615 0xdc1078033007a 0x156a01ec0090bba 0x4fa054c095129a))) (q (q (w 0x10a01ec28b007a 0x83c03040ab8622 0x2ac4ab87f90dc6 0xc4401e830b0486) (w 0xf600480330626 0x396202cc0590da9 0xb0c611833f008e 0x21cc43b820f008f)) (q (w 0xc4c01e885f10de 0x243fb8a270066 0x16dc318403d8bba 0x8bc33a85f70d56) (w 0x2204356805711be 0x57c2ab406191a6 0xe3c12184011cb2 0x184470830b165e)))))) (q (q (q (q (q (w 0x22e41e7898d11a2 0x5e403a8083193e 0xe446d82c31846 0x220446988d710ca) (w 0xc4c18885dd007a 0x289c6d387c70066 0xb4a01ec0090fee 0x26d4127806187ca)) (q (w 0x113431282d91c62 0xcfc4b98e59074e 0x112423b889b012a 0x369c3e381410356) (w 0x83c3fb87ad144e 0x181416982d88157 0x163c12781e10b7a 0x1fdc3d68e3107ca))) (q (q (w 0x2254056c20f136a 0x162016c973005a 0x189413980ad0106 0x25419f8e5900f2) (w 0x369c3e382c31846 0x16610787f7144e 0x164452894500c5 0x83c055802d0d2e)) (q (w 0x1fdc3d68a270626 0x1340d5895a805b 0xb0c611834306ee 0x1f1c016889d12ae) (w 0x37432a402d9b4e 0x6426c82f9066e 0x16f41618e59146e 0x21d453a820f1c62)))) (q (q (q (w 0xb4437887310ee 0x1fdc3d68a270626 0xb63fa8a8b0e76 0xf14237844f00d9) (w 0xc7c55889bf053e 0x13603a87f70f5a 0x11bc20084671369 0x342818993010a)) (q (w 0x13446f81ab11c2 0xb0c1bb8075193e 0x274446c8c2302f2 0x234c46b886511b6) (w 0x2c1c01e802d1102 0x369c3fb82790f8e 0x2fc2016c0330012 0xf3c025403d841e))) (q (q (w 0x1d41c7890f0376 0x1b8c10682070666 0x2fc426d8e0b0896 0xcc18980090ff2) (w 0x2574439893d113a 0xcd4297827c8097 0xa744d081bd022e 0x1fe43718771041a)) (q (w 0xfd2031c7f51516 0xa9c04182f50ace 0x1fd4513873b00c6 0x301c38982030fee) (w 0xc4c004804b181a 0x24f444e85dd0066 0x12e01980a710e6 0xcc025860d045d))))) (q (q (q (q (w 0xd2025c13f005a 0xd0c19f838f129a 0x83c01e81e11c16 0x177408587f7144e) (w 0x45c1fa40638012 0xf14028809280db 0xaf40368c710b4e 0x1f41458063057e)) (q (w 0xc4c01b80890106 0x83c2ee802d0066 0x1fdc3d687f90f3a 0x2402587f50e76) (w 0x18e1458ada80a3 0xaec01e405180a2 0x504431823b0486 0xc44004804b00a2))) (q (q (w 0x94201ec02d0066 0xf3c468404b8e3e 0x13c03a8c9f0172 0x234c2ee86270626) (w 0x359446f800910ca 0xb4019828b11c2 0x27a027c03d11ae 0x26a403a8c9f15f2)) (q (w 0x8bc15d86790546 0x183411d8ced0486 0x289c027814110c6 0xc44004803d0fee) (w 0x26201ec02d0066 0x13e016803d0516 0x93c12383030aad 0x289c26d82a51342)))) (q (q (q (w 0x1463fa8a8b0fee 0x21943fb87ad0149 0xaf42ab406d91b2 0x189c18986970142) (w 0x27203cc8d31102 0x1e446f81451aca 0x6f402883030036 0xc4c470806d1342)) (q (w 0x1fdc51387f90dc6 0x234c44087f51516 0x23644e8886511ae 0x17ac04289b480db) (w 0x11a42358401078a 0x1d464f88b9091e 0x2c1c13c831300a2 0x219446b88d30fee))) (q (q (w 0x169a028c8d913a2 0x6c2708557003e 0x1b8c4d081bd0606 0x2a2c3fb87ad0ff2) (w 0xbcc2d340798fea 0x303403c829d0536 0x1b43568051057a 0x235c43289d111b2)) (q (w 0x1eb4027888111a6 0x24016803d0fee 0xa14016c0330626 0xbd40cb81148067) (w 0xfc06b885309a6 0x24c400884370f0e 0x1f440a848f19f2 0x1774189803300ea))))))) (q (q (q (q (q (q (w 0x227418885af0c4e 0x114487895d127a 0xce01681510012 0x363c1428065027d) (w 0x2418883010066 0x41440e4033805a 0xf603e88031026 0x163408289eb1271)) (q (w 0xf1420087b503ca 0x123c67c846b08d2 0x5c145810b007a 0x1e3c2ee803700ea) (w 0x45c3fb87ad0ff2 0x218201ec0090f96 0x2464485888b020a 0x5c08b8011007a))) (q (q (w 0x11401980370f96 0x177401681510012 0x33e415c403380c6 0x1e3c24781bd00ea) (w 0x1fe446688090dc6 0x2194470804500d2 0x24019888111a6 0x122019c02d02a2)) (q (w 0x3ac021833f0716 0x24f44ae89571846 0x12a01bc5dd113a 0x226c17a838f0586) (w 0x1a1408580950892 0x45c3fb8a270bba 0x1b8c00881bd0f96 0x2410781510ff2)))) (q (q (q (w 0xc440de8083006e 0x1fe4371802d02a2 0xd201bc0090066 0x3664161833f071e) (w 0x21f443b820f067a 0xdc42f886f10e6 0x289c6d387530bba 0xd600480330fee)) (q (w 0x2634468830d165d 0x1d464f88b900ba 0x219447088db02f2 0x1e3c01a888111a6) (w 0xc4400480330ff2 0x136a019c02d02a2 0x2be4235803580ea 0x135c15d816d055e))) (q (q (w 0x8ec291843b0842 0x90c0e186c70d86 0x218c306826713e6 0x156a01bc3110012) (w 0xb0c19f833d0666 0x227449e89571b32 0xb0c19f80a8807b 0x226c224833d0686)) (q (w 0x5c01e820f0d0a 0x1fdc5138da70ea6 0xdc3e58011022e 0xb40a880090066) (w 0x27cc0e1842e807f 0x10e17388630c1a 0xfe01f83431b71 0x1f1c6118057185d))))) (q (q (q (q (w 0x220435685dd1b4e 0x236c00488d711a6 0xfc0168033006e 0x26d42dd82d28067) (w 0x1842d1403f9c62 0x1eb445280530f6a 0x2b1a024c20f0fee 0x227449e895d020a)) (q (w 0x1b8c0de8009002e 0x25a025c1510ff2 0x1f2c181804b0516 0xcc3fa8a8b02a2) (w 0x162027c02d0012 0x12c0278049067a 0x1f2c0de83030106 0x1b8c0168151008a))) (q (q (w 0xcc3fa8a8b0ff2 0x214a025c0630012 0x1e1c28e853b02e6 0x1d5c012840113ca) (w 0x123c21b846908d6 0x244878815007a 0xbcc4da402582a2 0x1ab41458076807b)) (q (w 0x83c01f404f841e 0x250419e8046807f 0x13c0248095007e 0x1d40418025041e) (w 0x5c0de80110606 0x5443e58df1008a 0x1c243968da70ea6 0x1d1c3fc878f04f2)))) (q (q (q (w 0x9600487f51516 0x641a1823300f5 0x1fd43a38e311516 0x83c19e803d048e) (w 0xb0c1a1808c8033 0x1cb419e8019054a 0x1d1c71883e504f2 0x6610789b50fea)) (q (w 0x217c437887514ea 0x12c356802510e6 0x960198009005a 0x84c18c804d14c9) (w 0x1fd45458c230586 0x145c1e8802e807f 0x11ac2348141084a 0x123c0358757098a))) (q (q (w 0x274401f88db00e2 0x202446c88d70072 0x1d402288cd1be2 0xc0c17a87d50e6a) (w 0x6f43fa8a8b0f96 0x9e4384802d02a2 0x219444080330012 0x156a017c6ad004a)) (q (w 0xb0c14f822b0632 0x1cb446d800d1846 0x27443fa874704f2 0x5446b88d31102) (w 0x236446b87f50e8e 0x2024466802f00ea 0x11400b81bd0606 0x9443287cb1be2)))))) (q (q (q (q (q (w 0x9e43fa87091516 0x24016803302a2 0x1364153400d8416 0x5e348800c802b) (w 0x58c27c82ed0b61 0x1a4c006402581b2 0xbe343800c805b 0x1f1c16186250c09)) (q (w 0x25448389251b4e 0x2401682790e5a 0xb4681800c805b 0xce04e8b9c805b) (w 0x6c04582990141 0x1cb430b80d90b02 0x85c00a403984f2 0x5615f8c070e2e))) (q (q (w 0x301c27087170c6d 0xfe30b82bf181a 0x104415385e30ca1 0x1cc400f801d031e) (w 0xa9a00acc07002a 0x400e8047831a 0x364603803f0e36 0x1dec00a4001857a)) (q (w 0x185c3fa8a8b0ff2 0x5604782790e5a 0x41407080df15c9 0x2a2c3e589a10112) (w 0x37443c401d8fea 0x224082403f81b6 0x8f412281868093 0x1cac4db846f06ee)))) (q (q (q (w 0xa5420082430576 0x244f988630086 0x242025c2e70602 0x16a026c6630cc2) (w 0x24188808f0096 0x243412282528097 0x12e44008966809f 0xaec02781f905be)) (q (w 0x183417382950486 0x12c48c88630086 0xbc016800d0602 0x12e00480170622) (w 0x256c2bd82bd0071 0x1142b6894d12c6 0x9e4396808f0c2e 0x13e00280548073))) (q (q (w 0x1140a882d1023a 0x157449840518072 0x3f42bd804d004a 0x1400981df05d6) (w 0xcb408e81af14e6 0x1fd454587f90f3a 0x1cb404786170ada 0x144022815104f2)) (q (w 0x1600486270072 0xa644da83c90005 0xaf415f801b0116 0x25444b2857b0b02) (w 0x36401c800512ba 0x23c2b680450c2e 0x9e43968627065a 0xe00487f51516))))) (q (q (q (q (w 0x7c328866309b1 0xa640c589b505d6 0xaf415f808b0486 0x15ec0a880d90036) (w 0x1b8c13c89a1037a 0x16043fa8a8b0ff2 0xa6c14e803c800b 0x1a6c0428d22803f)) (q (w 0xbac073865100fe 0x382c1bb84a90082 0x24442c08005003e 0x242c44589171232) (w 0x1d1c5458003121e 0x3402582790fea 0x5c004802d0c4e 0xd240004003805e))) (q (q (w 0x185c49e895b0af6 0x2d7409240018e5a 0x2b9425083b50976 0x301c3b88731031e) (w 0x15ec15e82bf181a 0x161a4872d0c2e 0xcb400286931239 0x9e404787f51516)) (q (w 0x7e2b6804501b2 0x301c2ab871b008d 0x1cb430b857b057a 0x16841e48308804b) (w 0x942c7858d01fa 0x38fc1a4801f07de 0x11430b80d90002 0x189c196808f0ada)))) (q (q (q (w 0x9e439687f90dc6 0x243fa8a8b0e8e 0x58c00240018bba 0x1fe437181bd004a) (w 0x9e41a487f51516 0x124002c01d007e 0x245c2c2801d007e 0x4487890b1116)) (q (w 0x24313832d0bba 0x84c32840018d5a 0x155c27086670e6a 0x6c15e80a10422) (w 0x258c4ad80730af6 0x185c3fa8a8b129a 0x36413c872d011e 0x15ea00fc56d008a))) (q (q (w 0x185c49e8955002a 0x36413c872d011e 0xca00ac56d008a 0x1cb430b80050b02) (w 0xc22002c65f04f2 0x3f4691801b0422 0x142c7858d1282 0x7c32f8349002a)) (q (w 0x15b4022861701b2 0x1d1c13c872d011e 0x12200ac7f51516 0x1614002801d007e) (w 0x243c485888b122e 0xc3568001002a 0xcb4004802f002e 0x340c0168627001a)))))))) (q (q (q (q (q (w 0x4744944001801a 0xbc00b86930056 0xbfa000c00d0002 0x90c01a400383d2) (w 0x9aa002c18101de 0x9ec17f829103fa 0x7a40f58184801b 0x5e4d98010802b)) (q (w 0x11dc2ce806f10e1 0x6e00489991136 0x2c12f80b70409 0x2a8c0948af48017) (w 0xcc41618004803b 0x11241bb801d002a 0x6c4cc80010012 0x400d80170022))) (q (q (w 0x98c1a181ca802b 0x15e411f8e508037 0x763fc879d0ce2 0x1e7400e89cb0af1) (w 0x120c6c4401d8ff2 0x7444d8af51972 0x540b8816f0036 0x564cc80010012)) (q (w 0x8c26d401b8982 0x26c37080750852 0x2400d8135039a 0x31200dc0150002) (w 0x8fc494401d8d22 0x8467e8cb90cf6 0x5f400e80090d26 0x5c40b7801502ea)))) (q (q (q (w 0x7e4cc80010036 0x25a449a89cb0759 0x7c4898945114a 0x4c0b7817102a2) (w 0x6c0ba817d003a 0xd140008999002a 0x6c0ba817d003a 0x4e4cc8001002a)) (q (w 0x19c02f88250b9d 0x5600082ff0006 0x20aa00dc3411061 0x12c4419401f8682) (w 0x7c00d882f0682 0x3e10e89bb001e 0x176200dc3911a59 0xe444c186b90bee))) (q (q (w 0x2134564846f1a5a 0xa00fcda70fca 0x3a010c0010596 0x90c02f81cd0252) (w 0x8400082ff0006 0xe008868f002a 0xc145800b15e9 0x2e0a001c0090002)) (q (w 0x1cb4153868f0582 0x73403a827909b6 0x90c0048137080e 0x44000800705fe) (w 0x3e34980038006 0xb7413b80c30479 0xc8414181cd03b6 0x4c40b5800b061e))))) (q (q (q (q (w 0x7418e826117c6 0x241a005c6870012 0x1fe43bd880f0aca 0x173c0e6840100ea) (w 0x2c00381350136 0x4c000800f0306 0x1a4407d40078006 0x1f34173400b8d0e)) (q (w 0x24a405c892a801f 0x1a4c48e800f1236 0x1a1c2ee8627000e 0x2a003c0030026) (w 0xc00482e1009e 0x27f44834015800e 0x1fe43bd89070fde 0x26c0e680750d26))) (q (q (w 0x8e000800b026a 0x34ac16087e71039 0x8a012cac91c16 0xe0018007002a) (w 0x36541bb83a70009 0x1a1413c875b000b 0x2409981cd0146 0x4400080030042)) (q (w 0x1e0018001002e 0x28c04384e70399 0x1a1457a40158002 0x3200bc0010252) (w 0x5c5518685000a 0x2413c875b002a 0x1c00980030002 0x260400580058022)))) (w 0xe0008003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(1,1261683),(4,46),(7,9335137998014477090999),(8,1753270),(9,1966195),(12,2515303549404408924417043047243810),(13,7600761199083431534653),(14,1116993322700849286),(15,76170370343965070180982831),(18,623996740801354905500760113199),(19,534855084482477764892679110800),(20,12765628834200219263002),(21,117661637206151),(24,114),(27,9335137998015281979507),(29,8634058128876406800410),(32,1053945678844493871),(33,9335137998015013961883),(64,139104395567159),(147,981897978934591576),(183,10671595675),(184,14698143899),(186,10671579275),(190,10671579283),(226,87421577379930),(229,819742553758810166),(238,80273610948643),(246,124804368777350),(248,92918531571846),(249,95117554827398),(250,99515601338502),(306,87421577379868),(309,1053936882281431087),(310,563004931284639770),(316,432),(329,846776797584769139),(643,76473708626048742719709299),(700,23623073872),(827,113813212414094),(941,3547457),(961,80273610948709),(967,3514715),(974,3514721),(1004,1053922586415644778),(1020,428),(1062,138553096110173),(1181,856730678146176996341057290266),(1280,117657543196806),(1293,8043483057952845250653),(1294,1134987379708313724),(1335,927821796849270862),(1402,16644489368),(1608,12765628834750780792858),(1628,87421443252359),(1653,753752),(1662,136353804386393),(1685,1135020365459718225),(1735,1035926881885814886),(1738,11807033199946923212847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1e3c0218c910fb1 0x77413687f9143a 0x29bc0f68a1b0f06 0x5d40a881c504ca) (w 0x160b8817d02de 0x32e4012801b1a55 0xdc426857915ea 0x1a143fc879d0d1e)) (q (w 0x140b8816f0012 0x4400080130006 0x2e2c08018800f 0x210c468802911b1) (w 0xc8c013400d919a 0x104149850703f2 0x3654093837709d6 0x1d6c0b78af51972))) (q (q (w 0x9ac09b817104f2 0x14342808102ea 0x5bc3fc878f001a 0x2bd2006c15102e2) (w 0x24ec342801f1972 0x1e3c002800d109a 0x5440b8816f0ff2 0x4c00480070022)) (q (w 0x7a002c0010006 0x1a4c67e892b1972 0x1a1c426801d19d6 0x5d40098009001e) (w 0xc0b8817d02de 0x12003c0050002 0x544003803b0d26 0x4001817102de)))) (q (q (w 0x287401b87d8800b 0x1a3c6c7826d0016 0x7c40fa81f303ba 0x240e582650f06) (w 0x5f40ba81510026 0x15e2003c0010006 0x11bc3ce8037109a 0x11b423587f9084a)) (q (w 0x2bc34783d70cee 0x5c40b78175000e 0x4c00280010006 0x2600880078d26) (w 0x1c004802b1401 0xc0ba817d000a 0x310002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h16 h28 h31 h32 h43 h48 h55 h59 h61 h95 h96 h97 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3897,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z914 82),Z1852,Z2762⟩,⟨⟨Z310,Z3983,Z310,Z310⟩,(R u82 Z1103 82),(R u48 Z2029 48),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z489,Z4095,Z489,Z489⟩,Z1262,Z2259,Z3460⟩,⟨Z658,Z1506,Z2499,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,(R Z1900 u97 97),Z2802⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,(R (R Z1151 u31 31) u55 55),(R Z2086 u43 43),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z541,(R Z4118 u43 43),Z541,Z541⟩,(R u82 Z1319 82),Z2309,Z3525⟩,⟨Z704,Z1546,(R (R Z2615 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R Z1021 u92 92),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z383,Z4028,Z383,Z383⟩,(R u32 Z1190 32),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z593,Z4143,Z593,Z593⟩,(R u32 (R u28 Z1400 28) 32),(R u48 Z2341 48),Z3582⟩,⟨Z752,(R u98 Z1742 98),Z2656,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3962,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,Z1991,Z2968⟩,⟨⟨(R u1 Z424 1),Z4049,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1229 u96 96),(R u123 Z2204 123),Z3335⟩,⟨⟨Z632,Z4159,Z632,Z632⟩,(R (R Z1473 u31 31) u61 61),(R Z2381 u112 112),Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2710,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1868,Z2778⟩,⟨⟨Z317,Z3991,Z317,Z317⟩,(R u82 Z1113 82),Z2041,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,Z1273,(R Z2271 u112 112),Z3467⟩,⟨Z664,(R u32 Z1512 32),(R Z2539 u97 97),Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u34 Z1906 34),Z2871⟩,⟨⟨Z341,Z4011,Z341,Z341⟩,Z1156,Z2097,Z3111⟩,⟨⟨Z545,(R Z4122 u43 43),Z545,Z545⟩,(R u82 Z1332 82),(R Z2324 u111 111),Z3540⟩,⟨Z717,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u123 Z2622 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3949,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R u98 Z1950 98),Z2921⟩,⟨⟨Z399,Z4034,Z399,Z399⟩,(R u32 Z1197 32),(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨⟨Z613,Z4147,Z613,Z613⟩,(R u32 (R u28 Z1407 28) 32),(R u48 Z2345 48),Z3594⟩,⟨(R (R Z774 u95 95) u111 111),Z1765,Z2671,Z3829⟩⟩,⟨⟨⟨Z244,Z3969,Z244,Z244⟩,Z1070,(R (R Z2008 u111 111) u119 119),Z2989⟩,⟨⟨(R u65 Z440 65),Z4057,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1234 u96 96),(R Z2218 u111 111),Z3359⟩,⟨⟨Z638,Z4163,Z638,Z638⟩,Z1490,(R u63 Z2396 63),Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3908,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z936,Z1877,Z2783⟩,⟨⟨Z322,(R Z3996 u43 43),Z322,Z322⟩,(R u82 Z1120 82),Z2053,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,Z1285,Z2276,Z3493⟩,⟨Z670,(R u32 Z1516 32),(R u34 (R u18 Z2560 18) 34),Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z345,Z4015,Z345,Z345⟩,(R (R Z1177 u95 95) u119 119),(R Z2114 u97 97),Z3195⟩,⟨⟨Z550,Z4127,Z550,Z550⟩,(R u28 Z1344 28),(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R u123 Z2635 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3954,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,Z1962,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z403,Z4040,Z403,Z403⟩,Z1205,(R u98 Z2154 98),Z3319⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1447,Z2363,Z3613⟩,⟨Z805,Z1779,Z2690,Z3837⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3974,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),(R u48 Z2013 48),Z2998⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,(R u48 Z2240 48),Z3388⟩,⟨⟨Z648,Z4167,Z648,Z648⟩,(R (R Z1497 u95 95) u125 125),(R u48 Z2437 48),Z3663⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,Z948,Z1892,Z2794⟩,⟨⟨Z330,Z4003,Z330,Z330⟩,Z1130,Z2064,Z3085⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R u28 (R u18 Z1299 18) 28),(R Z2297 u61 61),Z3500⟩,⟨Z700,Z1534,(R u98 (R u82 Z2586 82) 98),Z3759⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2898⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,(R u123 Z1382 123),(R u48 Z2332 48),Z3574⟩,⟨Z735,(R u98 Z1735 98),Z2652,Z3805⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R Z1983 u55 55),Z2948⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,(R u98 Z2163 98),Z3327⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R Z1468 u31 31),Z2375,Z3618⟩,⟨(R (R Z827 u96 96) u112 112),Z1791,Z2695,Z3854⟩⟩,⟨⟨⟨Z305,Z3978,Z305,Z305⟩,(R u18 Z1088 18),Z2021,Z3010⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1251,Z2252,Z3428⟩,⟨Z653,(R u32 Z1501 32),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3684⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2755,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3898,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1854,Z2767⟩,⟨⟨Z314,Z3984,Z314,Z314⟩,(R u82 Z1107 82),(R u48 Z2031 48),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z491,Z4097,Z491,Z491⟩,Z1264,Z2265,Z3462⟩,⟨Z659,Z1507,Z2511,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3919,(R u65 Z115 65),(R u65 Z115 65)⟩,Z965,(R Z1901 u97 97),Z2804⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,(R (R Z1153 u31 31) u55 55),Z2091,(R u123 Z3099 123)⟩,⟨⟨Z542,(R Z4119 u43 43),Z542,Z542⟩,(R u82 Z1322 82),Z2311,Z3536⟩,⟨Z705,(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z388,Z4030,Z388,Z388⟩,(R u32 Z1191 32),(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z598,Z4144,Z598,Z598⟩,(R u32 (R u28 Z1401 28) 32),(R u48 Z2342 48),Z3589⟩,⟨(R Z771 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3963,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z1997,Z2969⟩,⟨⟨(R u1 Z426 1),Z4053,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1230 u96 96),(R u123 Z2210 123),Z3337⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1478,(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2719,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3902,(R u65 Z28 65),(R u65 Z28 65)⟩,Z926,Z1872,Z2779⟩,⟨⟨Z318,Z3993,Z318,Z318⟩,(R u82 Z1114 82),Z2043,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z509 u66 66),Z4106,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,(R Z2272 u112 112),Z3488⟩,⟨Z665,(R u32 Z1513 32),Z2541,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3928,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 (R u18 Z972 18) 28),(R u34 Z1910 34),Z2872⟩,⟨⟨Z342,Z4012,Z342,Z342⟩,Z1158,Z2102,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z546,(R Z4123 u43 43),Z546,Z546⟩,(R u82 Z1334 82),(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R u123 Z2628 123),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3950 u43 43),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1037,Z1955,Z2922⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u32 Z1199 32),(R u98 Z2148 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z615 u92 92),Z4148,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u32 (R u28 Z1412 28) 32),Z2354,Z3595⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1768 u43 43),Z2673,Z3830⟩⟩,⟨⟨⟨Z275,(R Z3970 u43 43),Z275,Z275⟩,Z1072,(R (R Z2009 u111 111) u119 119),Z2990⟩,⟨⟨(R u65 Z441 65),Z4058,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2223,Z3382⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,(R Z1494 u95 95),(R u63 Z2398 63),Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨Z88,Z3910,Z88,Z88⟩,Z937,Z1880,Z2787⟩,⟨⟨Z323,Z3997,Z323,Z323⟩,(R u82 Z1121 82),Z2056,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1288,Z2281,Z3495⟩,⟨Z671,Z1525,(R u34 (R u18 Z2561 18) 34),Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R u18 Z985 18) 28),(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z346,Z4016,Z346,Z346⟩,(R Z1178 u119 119),(R Z2115 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u28 Z1349 28),Z2329,Z3559⟩,⟨Z722,(R u34 Z1719 34),(R u123 Z2640 123),Z3800⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,Z1971,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,Z1211,(R u98 Z2157 98),Z3321⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,Z1452,Z2364,Z3614⟩,⟨Z808,Z1781,Z2691,Z3847⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3975,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R u48 Z2016 48),Z3003⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1245,(R u48 Z2241 48),Z3392⟩,⟨Z650,(R Z1498 u125 125),(R u48 Z2446 48),Z3665⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3915,(R u1 Z101 1),(R u1 Z101 1)⟩,Z949,Z1893,Z2795⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,Z1132,Z2070,(R u28 Z3086 28)⟩,⟨⟨(R Z534 u43 43),(R Z4114 u43 43),(R Z534 u43 43),(R Z534 u43 43)⟩,(R u28 (R u18 Z1302 18) 28),(R Z2299 u61 61),Z3517⟩,⟨Z701,Z1535,(R u98 (R u82 Z2587 82) 98),Z3760⟩⟩,⟨⟨⟨Z175,Z3939,Z175,Z175⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2901⟩,⟨⟨(R Z378 u16 16),(R Z4023 u43 43),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1182,(R u34 Z2122 34),Z3220⟩,⟨⟨Z562,Z4132,Z562,Z562⟩,(R (R Z1388 u92 92) u95 95),(R u48 Z2333 48),Z3575⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1736 98),Z2653,Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R Z1984 u55 55),(R u123 Z2952 123)⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2166,Z3328⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3619⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1793 u97 97),Z2697,Z3858⟩⟩,⟨⟨⟨Z307,Z3979,Z307,Z307⟩,(R u18 Z1089 18),(R u48 Z2025 48),Z3013⟩,⟨⟨Z459,(R Z4081 u43 43),Z459,Z459⟩,Z1254,Z2253,Z3451⟩,⟨Z654,(R u32 Z1502 32),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3686⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2756,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,Z1866,Z2768⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,(R u82 Z1108 82),Z2034,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,Z1267,Z2269,Z3464⟩,⟨Z660,Z1509,Z2513,Z3726⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,(R Z1903 u97 97),Z2805⟩,⟨⟨Z336,Z4009,Z336,Z336⟩,(R (R Z1154 u31 31) u55 55),Z2094,(R u123 Z3100 123)⟩,⟨⟨Z543,(R Z4120 u43 43),Z543,Z543⟩,(R u82 Z1323 82),Z2320,Z3538⟩,⟨Z706,(R Z1552 u96 96),(R (R Z2619 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨Z389,Z4031,Z389,Z389⟩,Z1192,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z606,Z4145,Z606,Z606⟩,(R u28 Z1404 28),(R u48 Z2343 48),Z3591⟩,⟨(R Z772 u111 111),Z1746,Z2665,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3964,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R (R Z2005 u111 111) u119 119),Z2971⟩,⟨⟨(R u65 Z434 65),(R Z4054 u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1232 u96 96),(R u123 Z2212 123),Z3339⟩,⟨⟨Z634,Z4161,Z634,Z634⟩,Z1479,(R u63 (R u48 Z2390 48) 63),Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3906,(R u65 Z29 65),(R u65 Z29 65)⟩,Z934,Z1874,Z2781⟩,⟨⟨Z319,Z3994,Z319,Z319⟩,(R u82 Z1115 82),Z2044,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1277,(R Z2274 u112 112),Z3489⟩,⟨Z666,(R u32 Z1514 32),(R u34 (R u18 Z2551 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3929 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R u34 Z1911 34),Z2875⟩,⟨⟨Z343,Z4013,Z343,Z343⟩,Z1161,Z2103,Z3177⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1341,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2630,Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3951,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,Z1958,Z2932⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R u32 Z1200 32),(R u98 Z2151 98),Z3317⟩,⟨⟨(R Z616 u92 92),Z4149,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u32 (R u28 Z1413 28) 32),Z2361,Z3596⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1770 u43 43),Z2678,Z3833⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,Z1074,(R (R Z2010 u111 111) u119 119),Z2991⟩,⟨⟨(R u65 Z443 65),Z4059,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R u48 Z2235 48),Z3384⟩,⟨⟨Z646,Z4165,Z646,Z646⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2402 63),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),Z2736,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3912,(R u1 Z92 1),(R u1 Z92 1)⟩,Z938,Z1881,Z2788⟩,⟨⟨Z328,Z3998,Z328,Z328⟩,Z1126,(R Z2059 u112 112),(R u123 Z3068 123)⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,(R u28 (R u18 Z1290 18) 28),Z2285,Z3496⟩,⟨(R Z694 u16 16),Z1532,(R u98 (R u82 Z2577 82) 98),Z3756⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z348,Z4017,Z348,Z348⟩,(R (R Z1179 u95 95) u119 119),(R Z2116 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z555,Z4129,Z555,Z555⟩,Z1355,(R u48 Z2330 48),Z3560⟩,⟨Z723,(R u34 Z1723 34),(R Z2643 u119 119),Z3801⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3956,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1046,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,Z1212,(R u98 Z2158 98),Z3323⟩,⟨⟨Z620,Z4153,Z620,Z620⟩,Z1455,Z2365,Z3615⟩,⟨Z814,Z1789,Z2692,Z3848⟩⟩,⟨⟨⟨Z300,Z3976,Z300,Z300⟩,(R u18 Z1083 18),(R u48 Z2019 48),Z3004⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u48 Z2242 48),Z3422⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3670⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,Z1894,Z2799⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,Z1135,Z2074,(R u28 Z3087 28)⟩,⟨⟨(R Z536 u43 43),(R Z4116 u43 43),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u28 (R u18 Z1303 18) 28),(R Z2300 u61 61),Z3521⟩,⟨Z702,Z1536,Z2594,Z3762⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z380,Z4024,Z380,Z380⟩,(R u32 Z1184 32),(R u34 Z2125 34),Z3221⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,(R u32 (R u28 Z1395 28) 32),Z2337,Z3578⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1739 98),Z2654,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3960,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z1985,Z2965⟩,⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,Z2198,Z3331⟩,⟨⟨Z630,Z4157,Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),(R Z2378 u112 112),Z3620⟩,⟨Z830,(R Z1796 u97 97),Z2700,Z3860⟩⟩,⟨⟨⟨Z308,Z3980,Z308,Z308⟩,(R u18 Z1094 18),(R u48 Z2026 48),Z3015⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,Z1256,Z2257,Z3452⟩,⟨Z656,(R u32 Z1503 32),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3692⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2757,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1867,Z2776⟩,⟨⟨Z316,Z3986,Z316,Z316⟩,(R u82 Z1109 82),Z2040,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z498,(R Z4103 u43 43),Z498,Z498⟩,Z1268,(R Z2270 u112 112),Z3465⟩,⟨Z663,Z1510,(R Z2538 u97 97),Z3730⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,Z1905,Z2859⟩,⟨⟨Z340,Z4010,Z340,Z340⟩,(R (R Z1155 u31 31) u55 55),Z2096,(R u123 Z3105 123)⟩,⟨⟨Z544,(R Z4121 u43 43),Z544,Z544⟩,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨Z713,(R u32 (R u28 Z1617 28) 32),(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z194,Z3947,Z194,Z194⟩,Z1027,(R u98 Z1949 98),Z2912⟩,⟨⟨Z395,Z4032,Z395,Z395⟩,(R u32 Z1196 32),(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4146,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u32 (R u28 Z1406 28) 32),(R u48 Z2344 48),Z3593⟩,⟨(R (R Z773 u95 95) u111 111),Z1752,Z2670,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3965,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R Z2006 u111 111),Z2972⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1233 u96 96),(R u123 Z2216 123),Z3341⟩,⟨⟨Z637,Z4162,Z637,Z637⟩,Z1481,(R u63 (R u48 Z2392 48) 63),Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3907 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,Z1875,Z2782⟩,⟨⟨Z320,(R Z3995 u43 43),Z320,Z320⟩,(R u82 Z1119 82),Z2047,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1280,(R Z2275 u112 112),Z3491⟩,⟨Z669,(R u32 Z1515 32),(R u34 (R u18 Z2557 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u18 Z981 18) 28),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z344,Z4014,Z344,Z344⟩,(R Z1176 u95 95),Z2109,Z3194⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,(R u28 Z1343 28),(R Z2327 u125 125),Z3546⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R u123 Z2634 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3953,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1039,Z1959,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z402,(R Z4039 u43 43),Z402,Z402⟩,(R u32 Z1202 32),(R u98 Z2152 98),Z3318⟩,⟨⟨(R Z617 u92 92),Z4150,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u28 Z1418 28),Z2362,Z3602⟩,⟨Z804,Z1777,Z2683,Z3835⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,Z1076,Z2011,Z2992⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,(R u48 Z2236 48),Z3385⟩,⟨⟨Z647,Z4166,Z647,Z647⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2436 48),Z3651⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3913,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,Z1886,Z2793⟩,⟨⟨Z329,Z4002,Z329,Z329⟩,Z1129,(R Z2063 u112 112),Z3071⟩,⟨⟨Z524,Z4112,Z524,Z524⟩,(R u18 Z1293 18),Z2294,Z3498⟩,⟨(R Z695 u16 16),Z1533,(R u98 (R u82 Z2583 82) 98),Z3758⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3937,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z999 82),(R u34 Z1924 34),Z2897⟩,⟨⟨Z349,Z4018,Z349,Z349⟩,(R (R Z1180 u95 95) u119 119),Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2331 48),Z3561⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2647,Z3803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3957,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1048,(R Z1982 u55 55),(R u123 Z2941 123)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,Z1214,(R u98 Z2160 98),Z3325⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,Z1464,Z2374,Z3617⟩,⟨(R (R Z826 u96 96) u112 112),Z1790,Z2694,Z3849⟩⟩,⟨⟨⟨Z302,Z3977,Z302,Z302⟩,(R u18 Z1087 18),(R u48 Z2020 48),Z3007⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R Z2247 u43 43),Z3424⟩,⟨Z652,Z1500,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3680⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2753,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3917,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,Z1898,Z2800⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,Z1141,Z2083,(R u28 Z3091 28)⟩,⟨⟨Z539,(R Z4117 u43 43),Z539,Z539⟩,(R u18 Z1306 18),(R Z2302 u61 61),Z3524⟩,⟨Z703,Z1545,Z2610,Z3763⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z382,Z4027,Z382,Z382⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3223⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,(R u32 (R u28 Z1399 28) 32),Z2339,Z3579⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1740 98),Z2655,Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3961,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z1988,Z2966⟩,⟨⟨(R u1 Z423 1),Z4048,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,(R u123 Z2199 123),Z3333⟩,⟨⟨Z631,Z4158,Z631,Z631⟩,(R (R Z1471 u31 31) u61 61),(R Z2379 u112 112),Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2706,Z3861⟩⟩,⟨⟨⟨Z309,Z3982,Z309,Z309⟩,(R u18 Z1095 18),(R u48 Z2028 48),Z3016⟩,⟨⟨Z488,Z4091,Z488,Z488⟩,Z1259,Z2258,Z3456⟩,⟨Z657,(R u32 Z1504 32),Z2488,Z3697⟩,⟨(R u82 Z912 82),Z1850,Z2761,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
