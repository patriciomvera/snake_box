import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369683030) (lf 90119) (lf 90119)) (lf 8486322021408760414342) (lf 1504246261309063182) (lf 3490065)) (node (lf 43433863667727) (lf 35737416572945) (lf 14564384979) (lf 3359063)) (node (lf 47830836371463) (lf 35737953558581) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 18144022470673) (lf 1630279) (lf 16443662563) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 133057014022256) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 7583965261) (lf 3309861)) (node (lf 113811198828687) (lf 132504104607913) (lf 8120901657) (lf 3260771)) (node (lf 7896026202252887867526) (lf 136902151184567) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 4362346513) (lf 1035941177416278150) (lf 16712114357) (lf 126455514972206))) (node (node (lf 92919001391241) (lf 3288702989) (lf 63227757764691) (lf 3473719)) (node (lf 7674638256168252850312) (lf 133603213631667) (lf 14765670602) (lf 3457393)) (node (lf 12550660253) (lf 1414163272303001642) (lf 15839346858) (lf 126454307012636)) (node (lf 352291) (lf 15638077641) (lf 66527500640313) (lf 12482797626))) (node (node (lf 95118293082253) (lf 96768768688294) (lf 7852499029) (lf 3227973)) (node (lf 10182981059645284720658) (lf 16443154611) (lf 1585317652275527712) (lf 3219847)) (node (lf 10478164998020239958036) (lf 106115221553312) (lf 1657386792259289136) (lf 131951999451166)) (node (lf 1876141) (lf 7315497035) (lf 1933532) (lf 133053792796736)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 114912858300559) (lf 3522841)) (node (lf 87420906365063) (lf 97318524526737) (lf 14430036119) (lf 3539287)) (node (lf 118207768879251) (lf 66524816023607) (lf 15638257863) (lf 131951059927056)) (node (lf 35736342749209) (lf 56630151012359) (lf 16309313747) (lf 16241279011))) (node (node (lf 10134610055) (lf 102816082665643) (lf 114912858316945) (lf 3359023)) (node (lf 82209907429036952849072140) (lf 8855234388183685070992) (lf 136903762043081) (lf 3424615)) (node (lf 48929945346057) (lf 136902151184565) (lf 136904835915977) (lf 133051108442136)) (node (lf 88521357598865) (lf 5973286983) (lf 2040039) (lf 102266795671606))) (node (node (lf 1006739467) (lf 11879686315) (lf 12470512450370236071954) (lf 3391803)) (node (lf 5570207763) (lf 8929061900174174208146) (lf 1567303803253391388) (lf 3277173)) (node (lf 12550643851) (lf 35738222026797) (lf 1974509) (lf 10603487262)) (node (lf 1400995) (lf 8560262142083443769480) (lf 1693419987324829752) (lf 15369453626))) (node (node (lf 1171471) (lf 1450033) (lf 14295916693) (lf 3211591)) (node (lf 117108525703317) (lf 1098979476296319124) (lf 1089997568963535010) (lf 3416479)) (node (lf 990879889489035404) (lf 106115221553312) (lf 132506990739664) (lf 11678277678)) (node (lf 30239724216359) (lf 7315628109) (lf 3187075) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 113813011087502) (lf 3440927)) (node (lf 113810124972175) (lf 132503030849705) (lf 5973401673) (lf 3375457)) (node (lf 100615582834823) (lf 66524816023605) (lf 15503777959) (lf 86871619387416)) (node (lf 4362346527) (lf 127007486189767) (lf 2007157) (lf 100067235512366))) (node (node (lf 13355901063) (lf 12550791339) (lf 132505178579089) (lf 3506479)) (node (lf 114909770817679) (lf 63225610018867) (lf 136903761928345) (lf 3211625)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 9150666052579048063144) (lf 95667980976156)) (node (lf 106113677893785) (lf 7047159881) (lf 1990871) (lf 117659958689846))) (node (node (lf 9597722763) (lf 15906218125) (lf 14430134419) (lf 3408193)) (node (lf 10109185075051545919507) (lf 7852171315) (lf 14832803997) (lf 3375481)) (node (lf 1302675) (lf 35738221912093) (lf 1941677) (lf 102265185058846)) (node (lf 10773348927599370633250) (lf 13893214411) (lf 136905641238745) (lf 136351925076026))) (node (node (lf 43432789811215) (lf 35737416622121) (lf 16443482325) (lf 3342667)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 958565) (lf 86871082516496)) (node (lf 1288047087694561294) (lf 811075) (lf 1990771) (lf 12483584058)) (node (lf 100617059377319) (lf 14832771277) (lf 3326211) (lf 117661569302606)))) (node (node (node (node (lf 2617319431) (lf 16644874360) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 5436465225) (lf 3178789)) (node (lf 113811198697611) (lf 106114751766673) (lf 66526426882073) (lf 3514795)) (node (lf 100615985488007) (lf 106115288719541) (lf 62129454243881) (lf 102264782405656)) (node (lf 2214830097) (lf 127008023109831) (lf 16712114419) (lf 113261375242286))) (node (node (lf 84122371432583) (lf 3288703019) (lf 1080978823360118928) (lf 3309875)) (node (lf 114910844690577) (lf 92487031319405306755432466) (lf 14832787659) (lf 3342701)) (node (lf 7969822190145161576584) (lf 1531963) (lf 15906463915) (lf 10469531676)) (node (lf 864779649745649816) (lf 14564270279) (lf 1761463) (lf 131953610063926))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 6241820755) (lf 3522881)) (node (lf 1237139) (lf 7852236853) (lf 193520221225040) (lf 3506553)) (node (lf 1532051) (lf 1441187618913452064) (lf 62129454063665) (lf 117658348077086)) (node (lf 1417385) (lf 13893197963) (lf 16443613405) (lf 12885729344))) (node (node (lf 43433863536651) (lf 62125695688721) (lf 1540279456911474758) (lf 3490127)) (node (lf 30238650327059) (lf 12416639155) (lf 2007269) (lf 102264245534736)) (node (lf 10671546511) (lf 1745097) (lf 64329148424243) (lf 13825064995)) (node (lf 100617059360903) (lf 15906480269) (lf 3514795) (lf 131955220676686))))) (node (node (node (node (node (lf 155659) (lf 126458199326806) (lf 155659) (lf 155659)) (lf 1384489) (lf 1504246261309030414) (lf 3391763)) (node (lf 87420906365067) (lf 62126769446953) (lf 14564384967) (lf 3424599)) (node (lf 47832447049751) (lf 66524279136309) (lf 1612345298024710182) (lf 9664503824)) (node (lf 35736342749213) (lf 47834058006599) (lf 16443662547) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 136355548954736) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 7583965257) (lf 3326245)) (node (lf 6420178585566483398790) (lf 132503030800529) (lf 103972048106303450790821912) (lf 3309923)) (node (lf 7896026205551489900678) (lf 101717107875993) (lf 108807751488355205353373736) (lf 15369175064)) (node (lf 88521357631641) (lf 1035945575462789254) (lf 16443416757) (lf 131953073193006))) (node (node (lf 110511187435657) (lf 7315267629) (lf 47834460741651) (lf 3506487)) (node (lf 7674638256168252833928) (lf 133603213598867) (lf 1810525) (lf 3482023)) (node (lf 1302685) (lf 12550824107) (lf 15168258218) (lf 131951865233436)) (node (lf 417827) (lf 15638143177) (lf 1693419988130267224) (lf 113262180548666))) (node (node (lf 112711552966797) (lf 96768768688270) (lf 14564368595) (lf 3293509)) (node (lf 86321931657363) (lf 12416622741) (lf 1859683) (lf 3244411)) (node (lf 10478164998020239958028) (lf 12953518256) (lf 132507057856689) (lf 133051511095326)) (node (lf 1876149) (lf 6241787981) (lf 16376496348) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 114363102478534) (lf 3391773)) (node (lf 96216999387271) (lf 132503030849709) (lf 972895731106496662) (lf 3211609)) (node (lf 87421443301511) (lf 66524279136297) (lf 15638257831) (lf 133050571571216)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 16309313715) (lf 16241680498))) (node (node (lf 11208351879) (lf 11745468587) (lf 132505178595529) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 8855301943827363070096) (lf 119311441666201) (lf 3457383)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 136905372803273) (lf 136349643374616)) (node (lf 106113677910169) (lf 4899528713) (lf 2040023) (lf 105565330604086))) (node (node (lf 2885804043) (lf 15906218155) (lf 14430150867) (lf 3522875)) (node (lf 3422740499) (lf 1482805) (lf 1810645) (lf 3309941)) (node (lf 1286283) (lf 35738222026781) (lf 16175177933) (lf 10940039198)) (node (lf 1466531) (lf 1663051) (lf 16712114409) (lf 126456320278586))) (node (node (lf 17043571204107) (lf 35737416622125) (lf 14832836821) (lf 3162443)) (node (lf 954848893111279762) (lf 1499191) (lf 827491) (lf 3383707)) (node (lf 1302559) (lf 581699) (lf 132506990739632) (lf 12214255651)) (node (lf 56628003282983) (lf 14027432139) (lf 3227907) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 16241279077) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 1712209) (lf 3473695)) (node (lf 113811198713999) (lf 106114751783057) (lf 8120901719) (lf 3440993)) (node (lf 118207768879239) (lf 35737953443865) (lf 1044962122311188646) (lf 10939990040)) (node (lf 35736342732825) (lf 113812943986823) (lf 66528306159701) (lf 102266258800686))) (node (node (lf 13356032135) (lf 11745452171) (lf 132505178546321) (lf 3522863)) (node (lf 114910844559503) (lf 32439284424723) (lf 1117012018962530504) (lf 3309929)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 9150634525732254580904) (lf 100066027552796)) (node (lf 106113677893777) (lf 5973286921) (lf 1990839) (lf 12214640694))) (node (node (lf 1155211) (lf 1433647) (lf 16309182611) (lf 3440961)) (node (lf 10134659219) (lf 4094107701) (lf 14832738461) (lf 3424633)) (node (lf 12550660235) (lf 1581121) (lf 16175177933) (lf 105563719991326)) (node (lf 1384611) (lf 13893214411) (lf 1121530463204868280) (lf 12885450816))) (node (node (lf 43433863553039) (lf 62125695688745) (lf 14832803989) (lf 3359055)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 1876195) (lf 10939924496)) (node (lf 157232243326990) (lf 696397) (lf 7852679267) (lf 12885426211)) (node (lf 96218610196615) (lf 15906513101) (lf 3350935) (lf 13825253454)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 7583965263) (lf 3195173)) (node (lf 96217938911367) (lf 132504104607917) (lf 8120901717) (lf 3539297)) (node (lf 118208171532423) (lf 101717107974297) (lf 66528037642313) (lf 105563317338136)) (node (lf 4362346525) (lf 118211393151111) (lf 16443662549) (lf 117659421818926))) (node (node (lf 110510650499207) (lf 4094009387) (lf 1080978823360086160) (lf 3359031)) (node (lf 6493974569610265067656) (lf 102816619602099) (lf 1810643) (lf 3285391)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 15235375275) (lf 113260167282716)) (node (lf 864779649745649808) (lf 15638012103) (lf 1117025763931635894) (lf 133053121708086))) (node (node (lf 1400971) (lf 1360112928808026126) (lf 7852433491) (lf 3547567)) (node (lf 14161207443) (lf 7852171285) (lf 193520221224992) (lf 3539321)) (node (lf 1532043) (lf 1441187618913386528) (lf 1657386792527921232) (lf 10604027934)) (node (lf 1482921) (lf 13893197963) (lf 16376496348) (lf 15369502784))) (node (node (lf 25840603750407) (lf 35737416605713) (lf 1540279456911474710) (lf 3539279)) (node (lf 47830836371475) (lf 100617327796375) (lf 1892455) (lf 105562780467216)) (node (lf 87971601760398) (lf 1745101) (lf 7718330451) (lf 13825761358)) (node (lf 127005875364007) (lf 1695823) (lf 3547567) (lf 133054732320846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955757547606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2751782921) (lf 1504245711217672206) (lf 3326229)) (node (lf 96216999387275) (lf 62126769446929) (lf 14430134471) (lf 3473751)) (node (lf 84023517438318590189256710) (lf 35737953558569) (lf 15638257891) (lf 15369109520)) (node (lf 2214846493) (lf 56630151028807) (lf 16443662515) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 7583965201) (lf 3162411)) (node (lf 7600842263877932630150) (lf 132504104607889) (lf 136903762043093) (lf 3342691)) (node (lf 7896026205551422750854) (lf 136901614297257) (lf 132506789404873) (lf 126454038577176)) (node (lf 88521357631633) (lf 1646665) (lf 9150688575524852891828) (lf 133052584837166))) (node (node (lf 110512261243017) (lf 7315365933) (lf 63227757748243) (lf 3522871)) (node (lf 1204243) (lf 6863008549520194945170) (lf 6241820701) (lf 3506545)) (node (lf 12550643859) (lf 12550815914) (lf 1941613) (lf 133051376877596)) (node (lf 811043) (lf 14564270217) (lf 1693419988130267192) (lf 117660227125306))) (node (node (lf 918828891648401546) (lf 96768768655502) (lf 14832804051) (lf 3342661)) (node (lf 99516071190675) (lf 16443187381) (lf 13060808269526108487714) (lf 3309947)) (node (lf 10805813397) (lf 12953518240) (lf 132507057660081) (lf 136350046027806)) (node (lf 1026919682631073954) (lf 7315529805) (lf 16376496348) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 7046766601) (lf 114363102478478) (lf 3359007)) (node (lf 113809185431687) (lf 106114751783081) (lf 1777753) (lf 3244381)) (node (lf 100615985504407) (lf 66524279136281) (lf 15504007367) (lf 136349106503696)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 16309182643) (lf 16643981347))) (node (node (lf 13355835527) (lf 12550774955) (lf 114912858284177) (lf 3440943)) (node (lf 97316511015053) (lf 1466419) (lf 136903762043033) (lf 3506535)) (node (lf 84122774184073) (lf 106115288604825) (lf 136905372803241) (lf 86871887822876)) (node (lf 106113677910161) (lf 5973352521) (lf 2039991) (lf 12214362166))) (node (node (lf 5033287691) (lf 11879686285) (lf 16309199059) (lf 3350935)) (node (lf 5570224147) (lf 3825639475) (lf 1810637) (lf 3342709)) (node (lf 1532061) (lf 33539064438813) (lf 16175177901) (lf 95668115193886)) (node (lf 1859747) (lf 43435877294091) (lf 16712114361) (lf 131953878499386))) (node (node (lf 25839664226315) (lf 26941189365777) (lf 16443449557) (lf 3244363)) (node (lf 954862087519248530) (lf 31339772796951) (lf 860261) (lf 83572547584016)) (node (lf 157232310509590) (lf 614467) (lf 132506990543024) (lf 12215148598)) (node (lf 56628540203047) (lf 14832738507) (lf 3285391) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 16242221170) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 5436465229) (lf 3490079)) (node (lf 96217938911371) (lf 132504104607919) (lf 5973401625) (lf 3473761)) (node (lf 118209782161559) (lf 66524816023593) (lf 1908841) (lf 95667712540696)) (node (lf 2214830105) (lf 118210990497927) (lf 66528306159669) (lf 105564793733166))) (node (node (lf 7305658333200028598407) (lf 12550758539) (lf 1080978823360118984) (lf 3162419)) (node (lf 114910844559501) (lf 63225878470707) (lf 1117012018962530456) (lf 3342697)) (node (lf 7969822190145161576596) (lf 9150449853405433594008) (lf 9150666052578913616040) (lf 102265050841116)) (node (lf 106113677861009) (lf 7047028745) (lf 1892567) (lf 15369420854))) (node (node (lf 1171595) (lf 1360113478899417126) (lf 1089988771796639890) (lf 3473729)) (node (lf 1220755) (lf 3825639445) (lf 6241853521) (lf 3449251)) (node (lf 1302667) (lf 35738222010417) (lf 16175177901) (lf 10603749406)) (node (lf 1417379) (lf 1679563) (lf 942139) (lf 113262583201856))) (node (node (lf 25840603750411) (lf 35737416622097) (lf 16443416725) (lf 3440975)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 1908965) (lf 95667175669776)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 7852679251) (lf 12886237248)) (node (lf 127005338443943) (lf 14027432077) (lf 3449251) (lf 15369617486)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 5436465169) (lf 3227941)) (node (lf 113810124955783) (lf 132503030833297) (lf 8120901705) (lf 3162467)) (node (lf 118209782145159) (lf 106115288719529) (lf 66528037642281) (lf 10201096216)) (node (lf 2214797329) (lf 127007486173319) (lf 16443662517) (lf 11677769774))) (node (node (lf 92919001325703) (lf 7315234859) (lf 1080978823225868432) (lf 3408183)) (node (lf 7674566190327676371080) (lf 133603213615283) (lf 1810635) (lf 3375473)) (node (lf 10671595667) (lf 4094124075) (lf 15839543498) (lf 117658213859356)) (node (lf 1335331) (lf 13490512009) (lf 2039929) (lf 136351656640566))) (node (node (lf 1663115) (lf 97318524510351) (lf 6241853525) (lf 3178821)) (node (lf 1466515) (lf 12416622771) (lf 193520221159456) (lf 3162491)) (node (lf 837756402579685514) (lf 1441187618644951072) (lf 1657386792527921200) (lf 15369224222)) (node (lf 1876137) (lf 1663115) (lf 1999084) (lf 126456722931776))) (node (node (lf 43432789794823) (lf 62126769446957) (lf 1540279456911376406) (lf 3293523)) (node (lf 47832446984211) (lf 828762948696850582) (lf 1612345848116297798) (lf 9664225296)) (node (lf 1318945) (lf 1876181) (lf 7718330419) (lf 14362001443)) (node (lf 127005338427527) (lf 44535523139655) (lf 3326217) (lf 136353267253326))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 114912858300615) (lf 3162391)) (node (lf 113809185431691) (lf 106114751783085) (lf 14430134423) (lf 3490135)) (node (lf 87421443301523) (lf 35737953558553) (lf 128108608643239) (lf 126453501706256)) (node (lf 18144022437905) (lf 56630687948871) (lf 134706483716307) (lf 16107462768))) (node (node (lf 13355786375) (lf 10994520700901422022666) (lf 132505178595533) (lf 3309867)) (node (lf 7600842271574514024582) (lf 7084346957107568115856) (lf 119311441764505) (lf 3359079)) (node (lf 1253401) (lf 106115288703129) (lf 132506789404841) (lf 131951596797976)) (node (lf 106113677910173) (lf 5436416071) (lf 2040051) (lf 136351119769646))) (node (node (lf 1138699) (lf 7315234829) (lf 12470512451469814947906) (lf 3359035)) (node (lf 3422724115) (lf 8929043885775664726162) (lf 6241755165) (lf 3539313)) (node (lf 1286291) (lf 35738222026805) (lf 1639370194458083372) (lf 136349911810076)) (node (lf 1368227) (lf 15638012041) (lf 1693419988130136120) (lf 12483076154))) (node (node (lf 918828892453707914) (lf 96218677297294) (lf 16443416787) (lf 3162439)) (node (lf 99516339658901) (lf 16443154581) (lf 16309346531) (lf 3342715)) (node (lf 14832378013) (lf 12953452704) (lf 132506789224625) (lf 11677319203)) (node (lf 1368103) (lf 5436448781) (lf 3162371) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 16107044965) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 114363102445710) (lf 3408159)) (node (lf 96217938927759) (lf 97318524493969) (lf 5973401685) (lf 3318163)) (node (lf 118208171548823) (lf 35737953542169) (lf 15504007335) (lf 85772107743256)) (node (lf 2214846481) (lf 118211393167559) (lf 1099011914909499570) (lf 16644333688))) (node (node (lf 11208417415) (lf 102816082649227) (lf 132505178595473) (lf 3457327)) (node (lf 97317584773263) (lf 32439284441139) (lf 136903762026649) (lf 3539303)) (node (lf 101715094462613) (lf 136902151184553) (lf 136904835670185) (lf 10940022812)) (node (lf 88521223381137) (lf 7047094345) (lf 1990887) (lf 113261912113206))) (node (node (lf 5033517067) (lf 15906250925) (lf 16309215443) (lf 3375425)) (node (lf 5570453523) (lf 4094074931) (lf 1810589) (lf 3252619)) (node (lf 12550660243) (lf 35738221977629) (lf 1941709) (lf 100066161770526)) (node (lf 434221) (lf 1486229663507824650) (lf 16711884985) (lf 133053390143546))) (node (node (lf 25840603766799) (lf 62125695688749) (lf 14564368533) (lf 3293515)) (node (lf 1237015) (lf 31339772698647) (lf 893029) (lf 85771570872336)) (node (lf 157232310509582) (lf 680003) (lf 132506722107568) (lf 12482723875)) (node (lf 56628003266567) (lf 15906480331) (lf 3293443) (lf 16643981379)))) (node (node (node (node (lf 1543577607) (lf 16643981413) (lf 1543577607) (lf 1543577607)) (lf 12416589993) (lf 62127843434573) (lf 3522847)) (node (lf 113810124955787) (lf 132503030849681) (lf 66526426882121) (lf 3490145)) (node (lf 118208171532435) (lf 66524816023577) (lf 66528037642343) (lf 100065759117336)) (node (lf 35736342732817) (lf 127007083520135) (lf 13724904574675183108148) (lf 11677491246))) (node (node (lf 9740205152083657170950) (lf 6862972516324592599178) (lf 941365585509941392) (lf 3277107)) (node (lf 97317584773257) (lf 63225610002451) (lf 1117012018962432152) (lf 3244397)) (node (lf 7969822186296669536392) (lf 9150418326558640242840) (lf 15906660523) (lf 105563585773596)) (node (lf 725166411895472272) (lf 14027399367) (lf 1892535) (lf 126456051843126))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 5973385299) (lf 3506497)) (node (lf 14161191059) (lf 7852204085) (lf 6241853473) (lf 3473785)) (node (lf 1532063) (lf 1441187618913452080) (lf 1974385) (lf 113260301500446)) (node (lf 1482915) (lf 1695947) (lf 25368084538) (lf 117660629778496))) (node (node (lf 43432789794827) (lf 62126769446959) (lf 1761367) (lf 3457359)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1941733) (lf 100065222246416)) (node (lf 10805829775) (lf 1679561) (lf 7852679219) (lf 1335363)) (node (lf 100616656707719) (lf 15906611405) (lf 3482023) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 62127843434513) (lf 3260709)) (node (lf 113811198697607) (lf 106114751733905) (lf 5973286937) (lf 3228003)) (node (lf 7896026205551489900690) (lf 106115288719513) (lf 108807456308923179341512744) (lf 113259898847256)) (node (lf 4362346521) (lf 963883583378350214) (lf 16712114389) (lf 15369355310))) (node (node (lf 110511187370119) (lf 4094042157) (lf 1728595) (lf 3424567)) (node (lf 7674638247921714299016) (lf 102816619585683) (lf 1728715) (lf 3441009)) (node (lf 10671595659) (lf 3959840811) (lf 15839543466) (lf 15369207836)) (node (lf 319523) (lf 14564335817) (lf 66528306077753) (lf 105565599039546))) (node (node (lf 13624500363) (lf 97318524477583) (lf 5973385237) (lf 3195205)) (node (lf 1728659) (lf 12148170901) (lf 193519952724000) (lf 3187075)) (node (lf 10478020867438799912972) (lf 106115288670369) (lf 1657386792527724592) (lf 126454441230366)) (node (lf 1482925) (lf 6241755211) (lf 1999068) (lf 131954281152576))) (node (node (lf 43433863536647) (lf 62125695672337) (lf 1540278906820018198) (lf 3342675)) (node (lf 30238650327047) (lf 1515577) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 18144022470681) (lf 125358554317000) (lf 7718199347) (lf 14362632278)) (node (lf 8486322024707362447522) (lf 1504246261309063238) (lf 3457297) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e52413c4ef0a8d 0x1bea414c279050a 0x20a641486f504ee 0xdfa415c41b07fd) (w 0xedc206482d877e 0x1bc12b482f8822 0x20ce37586a69063 0x193c41ac6eb0c19)) (q (w 0x18b241cc16d106f 0x1284392483b8daa 0x208c2508726907b 0x210602b80a2907f) (w 0x1962421c4290819 0x21161ae86598bf6 0x211e35486d50c21 0x195a41ec83d103d))) (q (q (w 0x212630a835d0bf2 0x194c425c6d50da5 0x213e1ae85c5109b 0x214636986d50d7d) (w 0x185c2e385fb0db5 0x2156255837e90a7 0x1a4a314c6eb0c51 0x137c42bc6d30daa)) (q (w 0x137a42dc5c710b3 0x145c2e1485d8322 0x218641a869090bf 0x1bac368486382e2) (w 0x219e41986d090cb 0x1c1a323c6eb0c8d 0x1bc2434c81b084a 0x1882435c761084a)))) (q (q (q (w 0x21b60e886630d1e 0x17dc355486f86ea 0x21ce432863a90e3 0x130243ac3d70981) (w 0x1bac35e4877889e 0x10a4216837e90f3 0x21ee42b85c68853 0x1ada30bc5fb0c2d)) (q (w 0x151c30e887d8d9e 0x21f4330487f83a2 0x18022a3c3750a8e 0x21f636286018d32) (w 0x952440c23104cd 0x161c29e488383da 0x1af2443c4c1110b 0xb041a248898c52))) (q (q (w 0x222e13b835c8583 0x223631786c30c25 0x5ea447c3810821 0x67426f48918216) (w 0x17042b04893884a 0x1a4435e835d09be 0x1b7c31a48958c9e 0x225e18482f08c6b)) (q (w 0x156c353c8790d4d 0x226e446816e9133 0x22760c580f302e1 0x15a244fc24b0bb9) (w 0x152429e48a18a92 0x229619381e49147 0x4a453c10f02f5 0x2843d748a98efe))))) (q (q (q (q (w 0xc8c09848ab8f22 0x22be34c8696915b 0x22ce26e88b18cae 0x19e233bc6c30ced) (w 0x22d631886798d32 0x137245bc5f50c7d 0x52c00948b990c2 0x1ba432448bb828e)) (q (w 0x5343b888ba8c93 0x22fe459835a917b 0x4a3bac7750025 0x4f409f87718ee2) (w 0x230e1cc840a9183 0x23162f0824f06cd 0x2152452c32d1149 0x22c41ad44a7894e))) (q (q (w 0x18be2fb862e90ab 0x18ea463c65504b2 0x2326327863b8dd6 0x17e432148cb85ea) (w 0x233e30a82f5119b 0x234627b84f90bb5 0x1844341c6d50d05 0x1a0246ac47d11a7)) (q (w 0x235e36886818dd6 0x1842306c8790c19 0x17ec36348d9916e 0x233417b48db8ac2) (w 0x36409248dd8c2a 0x1db63b6801291bf 0x964470c5fb0c65 0x2396143836691c7)))) (q (q (q (w 0x1f5c3d883091011 0x23a6266837e91cf 0x23ae3d884930f79 0x1852476c6810d21) (w 0x28413145f98bf2 0x23be0a980128c2b 0x187c15c85ed0c6d 0x20043bf81e48bdb)) (q (w 0x18de32e83748c3f 0x23c60e481cb0689 0x23ce27b84f90bb9 0x188a452c8f1114a) (w 0x21b22f9c1d10be6 0x23ba16ac37505aa 0x9241a246238efe 0x25c3ba477f86c6))) (q (q (w 0x23be118826090db 0x1502436c86d0fa9 0x231c1ad48f18462 0x23de0a8801291eb) (w 0x1a44375c6eb0ce5 0x140247dc40311f3 0x19dc30948fd8d52 0x23f2480c40311ff)) (q (w 0x21c434245f58bea 0x18fe41d863e91fb 0x5c241dc29b06cd 0x1b5433a490391aa) (w 0x1f2c1a58740920b 0x1d141a587ce920f 0x242e28b85009213 0x4a486c84902e1)))))) (q (q (q (q (q (w 0x1dec009490f8ed2 0x96444681708ef7 0x15ac1e085329223 0xa3413249138ada) (w 0xaec1a2491583e2 0x24662fb86c0922f 0x246e3cd84930f4d 0x24761bc837b0879)) (q (w 0xcd419b821706cd 0x103a19ac2e50b9a 0x77c19b491f873a 0x9d41ae492183b2) (w 0x2496444855c9247 0x122a493c14d036d 0x8440ff49298896 0x24b6225837e9257))) (q (q (w 0x884497c2ad0689 0x24ce1cd84109263 0x4a49ac85709c1 0x103a49bc11b022e) (w 0x16c440e49398826 0x16bc403493b8b6a 0x24fe49d893d9006 0x179a31fc63f04b5)) (q (w 0x1430c89418dbe 0x164c2e3494383a2 0x1d4404886f8928b 0x12842e349478f86) (w 0x11be23780ec9293 0x252e40f85b51011 0x252c2d485ab1005 0x169c2d588069297)))) (q (q (q (w 0x20942d88808929b 0x16cc403494f929a 0x16c43dd49518f62 0x124a8c9510b72) (w 0xe8a2f3c5e90bce 0xc420745e9876e 0xbd443985c892a7 0x10442f4840c92ab)) (q (w 0xc1c184872a8bd3 0x7fe0e381fe92af 0x25663c883090f29 0x53445d809f046d) (w 0x10ac1bf48bb80ae 0x17ee2fd864a92b7 0x1ff2325c30d0b8d 0x14f24aec7f10b56))) (q (q (w 0xc344a4495f87ae 0x24d625089351293 0x13a24b0c1ed0a05 0x5ea4b1c1cd09e6) (w 0x17dc3204965813a 0x25a602e854292cf 0x151429f496b80b6 0x10424b7c22112db)) (q (w 0xf0421b497187ae 0x150a4b9c56b0ada 0x225a02cc05700b2 0xd724bac35d1192) (w 0x215c2e449778612 0x9e42b044e189c2 0x145c2e44979884a 0x25f62a4853e92f7))))) (q (q (q (q (w 0x195243cc8790ce5 0x16442ed45f78bee 0x2606019826492ff 0x177a2fbc5f70d81) (w 0x10942b046c18b22 0x15242ed49838a2e 0x261e1848752930b 0x26262d685ab0f61)) (q (w 0x262e2d485a709d1 0x26362d985b709d1 0x1044206838f0879 0x23a626588e8931f) (w 0x249412b49918982 0x8dc0ac8012924b 0x264e02b8093011a 0x122a4cac46d0b49))) (q (q (w 0x177a4cbc4a70212 0x15144bf499985c2 0x13041c788e89337 0x83c131499d8822) (w 0x2686242899c933f 0x266a355c9670d55 0x16442ee49678986 0xc340d587209347)) (q (w 0x13024d2c2eb11ce 0x11524d3c4cb089a 0xc741b149a988ce 0x26b621688e89357) (w 0x15a24d7c5450bc1 0x222412b49b18a4a 0x26d623885e09367 0x1386212851709c1)))) (q (q (q (w 0x243a335c6df0cd5 0x1dea4dbc09d0142 0x5444db87990136 0x22424dcc17b00aa) (w 0x9a42af4891813a 0x1e8c13a87089377 0x1f8a4dec25304ee 0x1b5435449bf861a)) (q (w 0x270e1cc84109383 0x21b24e2c0a10819 0x19ca436c7d5013a 0x77c155467390ca) (w 0x15b410d853290cb 0xf141bf45338ad2 0x11941bf43c588da 0x271e31d86bc88cb))) (q (q (w 0x1aae28086ab05e9 0x157a4e4c23304cd 0x28420849b39366 0x18ce46d86329397) (w 0xbca389c7130025 0x250432e48db916e 0x250a32ec375000a 0x4a4a0c2af0566)) (q (w 0x85c19b41d383a6 0x176a4e6c36706ca 0x215426d49cf88da 0x274621284de90ab) (w 0x102a4e9c6990d89 0x125426d49d587ae 0x276603786f693af 0x17b40e849db8f22))))))) (q (q (q (q (q (q (w 0x277616885770bdb 0x277e0b688d308f5 0x136a437c24710dd 0x3d40b649e190c2) (w 0x16c42da84e893c7 0xbcc46c817089d3 0x279e150856a93cb 0x27a623e88ed09bd)) (q (w 0x15ba4f5c1b106c9 0xd742e482690a2a 0xb841a249ed862e 0x27c643084de93df) (w 0x1c420e89f382de 0x128442c85c893eb 0x267c13348598a2e 0x17402a840c933f))) (q (q (w 0x27e617f85c693ef 0xf4c4fdc54f0a79 0x27fe0d4817a93fb 0xdfa34bc9d30d2d) (w 0x23e41ff49d38b36 0x23343434a0189be 0x236646c82f2919b 0x280e23d88d302e1)) (q (w 0x156a502c9f102d9 0x23540b64a078836 0x137a504c10311ab 0x6143984a0b8832) (w 0x283e18f8364941b 0x5b2332c66506e9 0x1c52506c14d141a 0x226427e4115822a)))) (q (q (q (w 0x3dc0cf89e89133 0x145c20d88989423 0x1a1e34c86869133 0x145c42f88510ab5) (w 0x191234cc7a10f46 0xb420546458cb6 0x106c34c4a13881a 0x1a5c26c46998f46)) (q (w 0x21e42ad4a158ab6 0x286620d8a179056 0x15143d18a1b8a2e 0x1e641c385a70f4e) (w 0xd8a50ec5b10f36 0x152450e4a1f8542 0x1e844d383cb07ae 0x284c1d149a78b5e))) (q (q (w 0x106c2af4a1d8816 0x288e2a7837e9443 0x5b24d3c79f134e 0x1a3c3654a258206) (w 0x289e1ba85970cc6 0xdd2514c51709f9 0xf544c846618cc2 0x11f447684d89457)) (q (w 0x198e3318374945b 0x151a4bfc4c312fd 0x215c2e14a2f8486 0x130c2c884d91463) (w 0x4a519c5e10bba 0x24dc0bd813d0112 0x1d3439886f5027e 0x5f40c8819b0342))))) (q (q (q (q (w 0x23e426e47698ed2 0x28d60388401126f 0xbca47dc8fb09bd 0x19cc42f4a378206) (w 0x132c2ed46739056 0x1e8451487a29473 0x256418b81149477 0x21341ac41158f2a)) (q (w 0x24143544a3d8b92 0x241608187908d53 0x28e251fc3cb0a79 0x1e7c5154a41934e) (w 0x28ae3cf8a4106fe 0x274a520c3871055 0x19d4520879907a6 0x1e7c42f86d30daa))) (q (q (w 0x274a369c3cb0b22 0x1b4c3d1853307d6 0x28ac2c0853d1236 0x1e6c3d089a70f3e) (w 0x1b4e2d885a70f4e 0x1b4a36ac41309bd 0x235c23c46d38b5e 0x28ae038816e93a7)) (q (w 0x5ba521c30706b9 0xb22480c0711202 0x13e42d242c98396 0xb1e0e582c68b4b) (w 0x80211bc1c9046d 0x72c1624201838e 0x14c627a8530858b 0x26da29ac4f50a69)))) (q (q (q (w 0x71c49549b7812e 0xf1627c83c49257 0x262a4cac4f91329 0x7344c6498b839a) (w 0x13a60e684e8931b 0x165a28fc4ed0a3d 0xdac1c6459789e2 0xf3e1b683ce871b)) (q (w 0x1482113c1c1044d 0x13b4291452189da 0xae60e182b88a47 0x111a224c36f0891) (w 0xdac1c5444786de 0x13960e284e48717 0x20224e4c0951391 0x1e3c47b49a5934a))) (q (q (w 0x22ee0e488ba91ef 0x264a4eec4f113b9 0x125450849938392 0x17be2f780049423) (w 0x122f8c5f10009 0x180c06840058bd6 0x17ae30c81d081a3 0x742301c61b03a1)) (q (w 0x18840e846198c3a 0xdd632f837483a3 0x175a30dc6e30bad 0x1b9c2eb461d8dca) (w 0x175e36e85d68c43 0x342305c6e90c15 0x1b0c2ff40d18dd2 0x182632d86088bff)))))) (q (q (q (q (q (w 0x199a32dc6df0d39 0x1b7c303465f8dbe 0x189636f86248c0f 0x180a2ebc6df0bad) (w 0x1b841ba46038dc2 0x199e367869e86eb 0x1862002c6cf0009 0x1b3c33046198d9e)) (q (w 0x1a7635d86a08cc3 0x19f2337c68f0cdd 0x1a3c2f7467d8d1e 0x198e34786628bdf) (w 0x18122fec64d0bf9 0x19342f846058c9a 0x71e0e380128be3 0x4a0ebc1d70025))) (q (q (w 0x6f400941cd839a 0x7260e48012837b 0x4a0e5c1cb0025 0x1ddc00941d583aa) (w 0x1a3e3a580128c9b 0x4a34fc7830025 0x1e1c00946a18f16 0x1b0e39780128d77)) (q (w 0x4a367c78f0025 0x2c0f240138de6 0x3e00781e48017 0x1392008c01103c9) (w 0x27720f2c4eb06e2 0x63c4fa44e58386 0x1b764e9885e89d7 0x1b7e007800b0395)))) (q (q (q (w 0x157a370c34b06b1 0x1b961ad86e38bee 0x1b9e2e388d708f5 0x5ba374c3d11439) (w 0x1cbe20286f391fe 0x157a3a5c16f0e99 0x17c435247779232 0xd7442685c88f07)) (q (w 0x15a413485150f0f 0x2c487478b8ada 0xa6c3c7c00f0022 0xd941b3832d064e) (w 0x1bcc200484d8f3e 0x235e038841f0de7 0x1b9a4e9c0f513bd 0xcbc3c746e781ee))) (q (q (w 0xd924eec79f0652 0x15144dd49f5914a 0x29162a2853c9377 0x156a523c0f708f5) (w 0x1a1448c85db0a8a 0x292628b838708f2 0x1b9a525c02b038d 0x198c35946e7861a)) (q (w 0x3d40c38a028d67 0x16dc3d04a038932 0x1b042e34a4d8f22 0x180c358851e949f) (w 0x1ac6044817a8a3f 0x12fc4fb8a13121d 0x265c089890e94a3 0x2956077817a94a7))))) (q (q (q (q (w 0xda452bc2690ac1 0x1b442e482ff0b7e 0x16fe36885c30d7a 0x29660aa8151121d) (w 0x176a52dc59f0bbd 0xf2c2604a5d8b3e 0x15342b54a5f887e 0xd742fb856094c3)) (q (w 0x298e18f89ea8bef 0x62c3ca8a0f0e29 0x1e7c3c74a0f8322 0x29960cd88548f1f) (w 0xdfa533c01d0719 0x273a269c4d109a6 0x67c1ac49cf88d6 0x1bd4152836694d3))) (q (q (w 0x5f40cf819d0f2a 0x283e0be8a0e94d7 0x29b619683270f1d 0x29be1dd83b70ad1) (w 0x29c62b683c10ad5 0xffa539c2e7026d 0x165a533c40114ce 0xb5e2e185c905ae)) (q (w 0x29d61f183df07fd 0xffc026801b0be1 0x21343ca4a778806 0x29ac38a817d0336) (w 0x112453b867e909b 0x33623c847d019a 0x5f40cd83650f29 0x198434684c894d7)))) (q (q (q (w 0x152c1ea853c8993 0xffc02683ce8a97 0x29b438a468d8806 0x66c0ca8a6b0f2a) (w 0x15841f48a2e94d7 0x1782517c5170ab6 0x28bc3d18a798a92 0x130c3d387970f3a)) (q (w 0x1ad62f986b494f7 0x29f61ac88b109b5 0x29bc529ca530915 0x29fe3cf85e111d2) (w 0x29fc540c4b90bc1 0x258c29e83d507ba 0x17c253fc5490b6a 0x185c332816f00ee))) (q (q (w 0x280434d80fb0706 0x61400a84df140a 0x1d3448784c5098e 0x5340ab81590e62) (w 0x130c26083cb07ba 0x2a0e3b387970f3a 0x2a162ea815b0f25 0x212c23c857510bd)) (q (w 0x2a1e34886930d02 0x2a2629288e90bc1 0x1cc446288a513d5 0x21740be81850f2a) (w 0x29dc338485d89be 0x2a244504a8b8d1a 0x104c20d87a30a92 0x28943a64a898f3e)))))))) (q (q (q (q (q (q (q (w 0x10cc37a819902ae 0x1cc434d88a10c2e 0x23a426784d90a4a 0x1e7c2a485e10986) (w 0x55c3a645258f22 0x2a3242ec85d151b 0x28343a64a8f8206 0x1a6c30b8a8f02ae)) (q (w 0x10fc36086e6951f 0x136442e8a830e2a 0x614512485d951e 0x17540ab8792951f) (w 0x2a3c548c74d0f4a 0x1364398869b0c2e 0x2a2442e84c3099e 0x1e6c3d385b70f22))) (q (q (w 0x1e942ea87931236 0x2a2625e85e090bb 0x2a4e2a48a8f8a7a 0x2a564b1841b0f46) (w 0x10fc52485910db9 0x1e8c54384d91506 0xe1c48d87a714f2 0x217454a879b0f42)) (q (w 0x1b763d285d50f26 0x1e8c1ff8549147d 0x13643488a870dd6 0xe1c54a86dd0986) (w 0x1e9442e87a112c6 0x1b7648d879b0f4e 0x178242ec61702d9 0x21ec26c4a3f87de)))) (q (q (q (w 0x27864f08a2490f7 0x29260ab874d030a 0x176a541c5af0db9 0x266c50b4a878a8a) (w 0x1e8c20d85170ce6 0x1e8426083cb14f2 0x266e28b85be8ce7 0x2a0c3d083870ce5)) (q (w 0x19ce3d3879b1236 0x33423c845b10bd 0x1a4c37586811096 0xe1c20d84d90d22) (w 0x2a561a58a64942f 0x1e3c54bc59d0bb9 0x2a543ca829b0542 0x2a662a48a7104d2))) (q (q (w 0x1cc454c8a490f25 0x16cc3c888e9099e 0x130c50b87a30f3e 0x15c454187a10ce6) (w 0x1e9c3cd891b0dba 0x2612339c7970ece 0x1a32442c549110a 0x79453a86a30cde)) (q (w 0x1e8c51d841b142e 0x1d9c3cb84bf110a 0x1a1443886770ae2 0x1e841c3843f08f2) (w 0x28ee522855a8cdf 0x19cc36e866f0f4d 0x19be3cd8a831236 0x1e8c267884d0e61))))) (q (q (q (q (w 0x19bc2618a1709b6 0x10fc23c86830d26 0x2a0c3d083870ce6 0x1d9c3cb86dd0ae2) (w 0x19be48d879b0f4e 0x17842a286c10d31 0x19bc53c85b50f4e 0x1af453d84dc8ce7)) (q (w 0xffc33b86eb0d2a 0x614089848b0702 0x1e84398874d121e 0x5340ab81590796) (w 0x1e8c20d84c10b6a 0x197234cc15b14f2 0x135c0b78077098e 0x135c0c284dc89af))) (q (q (w 0x534506873101f2 0x16e43c881570e9a 0x1b1c3628617115e 0x1e5c3ce85450ab6) (w 0x243c00a841b0ece 0x1e942ea879302b6 0x16d43d085170bc2 0x128438a869908a2)) (q (w 0x19cc246849d0936 0x17543c98a790f46 0x16c433787a70f4a 0x22e40b644d78cde) (w 0x17542d887a48ce7 0x454426878a8d33 0xf0c152848b0f2a 0x104c20e88a10dea)))) (q (q (q (w 0x4562a48a6f14e2 0x1b761df83c31141 0x24d4186857705e5 0x16e43c8848b01de) (w 0x136434d8645109a 0x1b742a48a6f022a 0x16d44b141158f4a 0x130c08a84b90a7a)) (q (w 0x152426787310f4e 0x23a436e8a7f0e2a 0x1284337879f09ae 0x1e9c36e8a7f0e2a) (w 0x1e7c26b88e90cde 0x21362a28a32822b 0x16d43d085170ab6 0x1a5448c87a30836))) (q (q (w 0x24d63d1841b09b2 0x243a50bc79f14a5 0x1c5450b839502b2 0x2a1449a848d0942) (w 0x23a426681150976 0x1e4c261879f0f4a 0x1e9c33784d70d32 0x115208ac66f0b62)) (q (w 0xe1c23c44d781be 0x1a6621f84788cdf 0x4e409d80d301d9 0x24d6152836881a7) (w 0x285e346866b0c6d 0x106c3d1852b1141 0x23143ca4a338826 0x2612524ca6b0336)))))) (q (q (q (q (q (w 0x12941bf4a5388ce 0x12bc1bf44a58952 0x20b2535c4b1095f 0x1302416c46b07e2) (w 0x15442f044d789ae 0x2a161ea89fa9507 0x45254cc5a10bbd 0x28443c84a9b8b52)) (q (w 0xccc19287950e2a 0x172c2ef432593ba 0x19ec30b8a0c953b 0x167c26b83cb1482) (w 0x1e440818a9d0ba6 0x1e8c20d83250b5a 0x2a6c3d0838714f2 0x2a0c54c878f0f36))) (q (q (w 0xb1a192c793022a 0xc9254ec34501ba 0x1e942ea81150b56 0x1e440818a0c864b) (w 0x137434d86170b5a 0x28cc2678731030a 0x130c08a879f11d2 0x28342d5879a941b)) (q (w 0x17543c98a91064a 0x27a2192c1150f4a 0x12ba506c18b01ea 0x283438a84b1150a) (w 0xe1c53c87a30836 0x1e6c54d87a112c6 0x16ac24681150f3e 0x16a43d044af822a)))) (q (q (q (w 0x1c543cd8a0d070e 0x23a451984b10952 0x2a44192848d095e 0x2912192c1150f3e) (w 0x10409c44a98796 0x12c628a88a0895f 0x5b2519c8b109bd 0x151450a4a9181e6)) (q (w 0x2a7e45784de9537 0x2ea550c3f106fd 0x5343984aa380c2 0x15542ee4aa58336) (w 0x4542d38324954f 0xc9632d85ea822b 0x50c3984aa983ca 0x2aae0c581950e9a))) (q (q (w 0x2ab620583b91439 0x1d2a557c46310e9 0x135a4dbc069136e 0xf4c1bf43d187a2) (w 0x1a452c874a9563 0x8da3a5c40d1426 0x21c4874a598496 0x258c29e4ab3811a)) (q (w 0x15442ee4ab58a92 0x11c42338874956f 0x291e24a8a469573 0xf4255dca5b06fd) (w 0x29741bf43d186f6 0x9c09b4a5d91d2 0x8da55ec3a30062 0x284c02b890f02b2))))) (q (q (q (q (w 0x150c29e824b081a 0x1a5c2af405787ae 0x9a4560c4dd157f 0x27741b2836302fa) (w 0x2b0e4748aba93bb 0x1bd441481a11581 0x27743ca8ac3085a 0x150c12585450f46)) (q (w 0xf5c29e83f30826 0x1e7c4c581150f32 0xf5c29e80570a92 0x1e7c4c581150f32) (w 0xdfc2a785e093bb 0x1b744e784b29583 0x11ac5574ac58a92 0x2b1e1c8840a955f))) (q (q (w 0x247423c8ab3111d 0x21d4560843f01be 0x2b061eb879f11d2 0x2b2655c88e91309) (w 0x2b2e43a8451136d 0x294643a80df14a1 0x37c23c89b7111d 0x223e1eb8875087e)) (q (w 0x2a6a42bc85709b5 0xf5c02b853d0826 0x4543cc87a30a2e 0x15244af4acd8f42) (w 0x4543cc8acd12bf 0x1e7c27489dd0f4e 0x6d41b24acd8b6a 0xc9c55b878e959f)))) (q (q (q (w 0x2b46567878f865a 0x2b4e13e82830be5 0x5f43b489f50f29 0x156c36288af09ba) (w 0x14f420985450aa2 0x17543c983d700ae 0x4543cc87a30a2e 0x16d43d0879f09d2)) (q (w 0x1c5453f84a10e2a 0x1e94566848d0942 0xd9202bc9dd0f4e 0x15e4179476982fa) (w 0x27d608181708af3 0xd9403481ab0e9a 0x1d2c56083910822 0x25643b48a7f87ae))) (q (q (w 0x16dc3c887a705fe 0x1e543c78a7e959b 0x1e3e08a879906ba 0x1cc456ac4cf0bbd) (w 0x2b4656886f50332 0x2562258c4130961 0x2b3a56bc2ff159e 0x217c5264a6d94da)) (q (w 0x280c5464a4d9292 0x17543c98a4d0aea 0x280e03486931096 0x16dc3c88a7f12b1) (w 0x171c42f82ff0f42 0x1e9c349884b0f46 0x1a6c30b86910d02 0x180a4acc1150f32))))))) (q (q (q (q (q (q (w 0x1e3c334851d04fe 0x2b341c587910b92 0x1d9c3ce84fb0b6e 0x1a4c42586590f46) (w 0x2b0421686f5074a 0x1a4434083d70e96 0x4543cc869b0c2e 0x1e944ac85950b22)) (q (w 0x2a6c29e427f8f4e 0x9fc3d089630a2e 0x15d423c847b003e 0x1044501871512b2) (w 0x2b0421683b70dea 0x1e6c3d3874b0826 0xf5c4ee80571236 0x1e8c08a87990f4a))) (q (q (w 0x1a44340869b0c2e 0x16444fc836484ff 0x2a943ca8ad10717 0x9fc0be8aab0e2a) (w 0x246c3d386931096 0x17543c989dd00ae 0xb942d2427f8f4a 0x1bd456884cb159e)) (q (w 0x109438a879514a2 0x13645558aa50826 0x1e643d1827f09b6 0x277402b891b022a) (w 0x9fe3d285d50f26 0x149428ec4131141 0x14f44b1898d0a0a 0x1e4c1eb827f0a92)))) (q (q (q (w 0x15c3cd891b0baa 0x1e643cf87a513ba 0x6cc1b24057822a 0x14960ac89b684ff) (w 0x1d340c281470e61 0x2292301cab30122 0x19a61b283670532 0x5ec3a68a0f1209)) (q (w 0x10323a5c17d01de 0x2acc487876787b6 0x2acc216840f0726 0xf4e1e988428f1f) (w 0x1e7c3c78ab306fe 0x109e213895a8f1f 0xdfa374c3770dd1 0x1b762a486dd139e))) (q (q (w 0x12ca3c9c8450d35 0x279a3cec37706f6 0xfb423248438a4e 0x160c2c485db0a7a) (w 0xfb63cf86d3134e 0x1e441868ad70e29 0x1d2c1c0847c88cb 0x22bc26d8603081e)) (q (w 0x172436886d90d02 0x104c21286f508ca 0x1e6c2d981150f32 0x1e8c28b85b11236) (w 0x169c3d385af0f42 0x11944268a1488cb 0x16bc3d087a30a2e 0x169c3d385b11236))))) (q (q (q (q (w 0x29bc21589d488cb 0x177a1f6c54907da 0xfb423245898b36 0x15e02b81150f32) (w 0x137a1f6c6630d95 0x180e2ad84658d2e 0x24e2369c49309bd 0x1a04447474b8702)) (q (w 0x137c34d86910c2e 0x15c2618a510826 0x137a3d1c1150f32 0x154c2f047a79462) (w 0x1e8c2d4891a908b 0x21d2426c5b50f36 0x4543cc80570986 0x104430b8524911f))) (q (q (w 0x25ac242869b046e 0x104c2a1879b09be 0x29441eb87a31506 0x4543cc80570986) (w 0x1496447884d12c6 0x263c53d860d1595 0xdfc3c785ab074a 0x15242ef8ab91352)) (q (w 0xf5c542853d01be 0x1e64261879f10ea 0x21344b187a1022a 0x15c292845d09aa) (w 0xe961f9837e822b 0x45226ac2d90b89 0x1e8c3cd45258b62 0x1a5c2b0460d8a4a)))) (q (q (q (w 0x1e7e21289d10f1f 0x149430685a71235 0x50c3a64115822a 0x23145364525831e) (w 0x50c3a681910f2a 0x5f4524460d82fa 0x2aac30687148f43 0x130c08a87a10e62)) (q (w 0x149437a460d80ae 0x130c3d087310c1a 0x279202bc11500ae 0x16742ef411581e6) (w 0x176c2e885688a4b 0xb942ee45d18aa6 0x1bd613483628c1b 0x1c562128abf13a1))) (q (q (w 0xb52398c10d02f5 0x81c12083e708be 0x1db2120c16302c2 0xc5c3de42d5827a) (w 0x1e86273854287cf 0xb523d1c29304c9 0x66439942d5827e 0x128418b8a7c909b)) (q (w 0x9ac13885ea911f 0x1eec2d388ea84e3 0x44007876c920b 0x107437b490f8f6a) (w 0x243e005890e9237 0x150a49cc08b04c9 0x804133495992c6 0xcc133495b933e)))))) (q (q (q (q (q (w 0x26de06f84c0934f 0x992481c0f51205 0x28420749cf852e 0x279e26184da93bb) (w 0x12da4fcc8f90801 0xb5a25ac4b506f2 0x1ed448742d787da 0x12de0c5874e87db)) (q (w 0xa7c487c32d06d1 0x283e19383649407 0x1ef2518c29906cd 0x262625084951312) (w 0x1e1e13b85170f0d 0x1402524c5110401 0x482433c5c910ce 0x802090c0310912))) (q (q (w 0x212c42f4489842a 0x234043876c949b 0x29b60d6836894a3 0xd120fac1f504c1) (w 0x23c48d4a7b81ba 0xfb2455c7911156 0x169248dc327065a 0x165a53ec58308ce)) (q (w 0x156a168c2d10d96 0x19e420b83ff07c2 0xf8641986bd0d5a 0x103220bc1990e59) (w 0x10ac20546cb8146 0xb8617082c694ff 0x244a353c6a709fd 0x95a546c1d90516)))) (q (q (q (w 0x18cc12c4a9b91c2 0xfae1f584368c67 0x250a21bc8cb06b9 0x71c13348cb8476) (w 0xc1c21b4aa58392 0xd2c0cb835a886f 0x150c52c853c9557 0x2afe267873c94b3)) (q (w 0x250a560c3d70a85 0x1be20f5c1ef03d6 0x15142a041ef84f2 0x2b2e31285ea9287) (w 0xbc2566c3f10879 0x9dc5214ad1856a 0x2b5e14d83629487 0x2b66327863b05e1))) (q (q (w 0xe8a56dc2211285 0x14ac2b44add8776 0x249613b892495bf 0x2b8603980810de1) (w 0x2b843ab806f0dfd 0x2b8e1c3840295c3 0x180a572c41f0ac1 0x27e426f46038836)) (q (w 0x11ea573c41b13f3 0x63c37d4ae98206 0x153429f4aeb8ea6 0x2bb608189e48a9b) (w 0x1f52577c41b0801 0x17d433a4af184ee 0x2bce1c38a410beb 0x2bd63ea80810ea5))))) (q (q (q (q (w 0x20cc23c857b09f9 0x1f822bdc3870d02 0x1a8257bc70b0526 0x2be640a800f0016) (w 0x151457dc4c30bc1 0xa34143800a95fb 0xa3414386de95ff 0x3c00587709603)) (q (w 0x26c0bd4b038f92 0x982583c10b160b 0x3c00581c9038e 0x98402a8a4a9613) (w 0x445814a4b84c6 0x2c2e53d8a4a9607 0x1a3a584c0111611 0x443ae800b001e))) (q (q (w 0x11c42d24b0d8eba 0x2c462f08b0f8bba 0x2c00780110ee9 0x26c3ba4b138fb6) (w 0x2c5e228848a962b 0x2c6604a809b03ad 0x171a58ac0951629 0x124c3eb485790ae)) (q (w 0x53c0a987749637 0x1f741c387d6963b 0x2c862d785b1163f 0x2c3e2a88b0f1505) (w 0x137a591c1a90d61 0x26d42d248f991f2 0x2c9644f824b136b 0x2a32593c03f0265)))) (q (q (q (w 0x154429f4a8d8aaa 0xd12595c22b1653 0x10943fc4b2d85ba 0x65439a4b2f883a) (w 0x2cce21288589663 0x15242b54b35833a 0x23c04a8012966f 0xcbc0054b398136)) (q (w 0x16642ee4b3b8652 0x2cfe1c387ae967b 0x19a5a0c3870f6d 0xfd605d80c107ea) (w 0xf409c846f0261 0x8c4596446f8216 0x86610c81309687 0x22025a2c2310a85))) (q (q (w 0x28b25a3c17b005e 0xcbc1b44b49892a 0x2d0e5a183649697 0x1c525a6c4bb0b1d) (w 0x9925a7c4a1033a 0x7cc49c4b5183fa 0x22c042868e96a7 0xa40178264810b)) (q (w 0xa441458b0c96ab 0x2a862388aa096af 0x661d98019006d 0x10e621c83770875) (w 0x10ee043808d0d1d 0x15725acc41b09b9 0x2d7613b8b5b8a2e 0x2d7e14e82a31619))))))))) (q (q (q (q (q (q (q (q (w 0x17824d7c9af0abd 0x1772550c5dd1542 0x2d8e2a48b618b42 0x15bc2ec82170ba5) (w 0x22825b2c52d0ad2 0x2d9e296875d105a 0x109c34d8ae111c5 0x6840f6859f09ba)) (q (w 0x1bc43a687530ba6 0x2d7c5ab82a1042e 0x1d3c296875d04d2 0x2d9c5b28b370826) (w 0x130c2d685a90ebe 0x14b459b474d8a5a 0x2d5e197836291c7 0x238c45085650bc1))) (q (q (w 0x2d8c586874d0a5a 0x1d362ea87628a5b 0x1772471c8e90bbd 0x10cc1bf4b638a92) (w 0xf0e1e1853496cb 0x1b9a5b3c8b504b1 0xf5c20646e78932 0x1ef424c871696d3)) (q (w 0x2db61e0853496d7 0x2dbe24984950e55 0x1c425b8c4a10e41 0xc741b44b738942) (w 0x5540e34b75851a 0x2dc44044b7782a2 0x16e44544b6f96de 0x2dee24a872896f3)))) (q (q (q (w 0x1f8a5bec28706c5 0x2c6e2d685b91636 0x16e43b284930eb1 0xfe40324b7f8b5a) (w 0x2e060b485e100a6 0x2e0e150829b1619 0x2e1619783291619 0x9925c3c5af0ec5)) (q (w 0x2a4210ac21b042a 0xe1c4f44a9182fe 0x2e2e19883649713 0x2e360c881a10de1) (w 0x1eba5c7c4c3135d 0xfb25c8c7b90836 0x1eba5c9c299053e 0x133c3994b958102))) (q (q (w 0x1b2e50986ca972f 0x22fe1a5819b117d 0x26324c5c4f31315 0x13cc274498d89e6) (w 0x2ace0498ab289d3 0x2baa48dc31f1235 0x6c45074aeb971a 0x280e0da8a02971b)) (q (w 0x2dc2524c0331491 0x81400c4b718926 0x816048843a8033 0x28e221dc1b11715) (w 0x4436f4a398b36 0xb462bb82d08dbf 0x2c8a5c5c42b15bd 0x7845464b238216))))) (q (q (q (q (w 0x2c3e0ef8b0e951b 0x11ba506c4951419 0x6fc0f5446f83b6 0x47c004812283d7) (w 0x48e004846e823f 0x47a237c19f111d 0x100a08fc1ad036a 0x223e1c3841d00e6)) (q (w 0x2c0a5ccc92106c5 0x240ae4b038f92 0x18341b24b9b800e 0x2e7e18c8362973b) (w 0x14025d0c8330a01 0x14545d04ba3870e 0x13d427b856a9743 0x2e960ca87368ad7))) (q (q (w 0x2e9e1c3841b0805 0x14fc29e805f046d 0x2ea60d3836480bf 0x2092290c6b50a41) (w 0x2a9235ac81d0a2e 0x443674bab8022 0x2eb640c800b001e 0x2ebe00383db0bd1)) (q (w 0x19a5d8c2311615 0x102429e4bb387f2 0xa844d544098ada 0x2ed62aa85e09357) (w 0x2ede2aa89b5154d 0x73243ec87d0155 0x13cc005800f0022 0x2eee15d86de9773)))) (q (q (q (w 0x2ef6385841f0ff5 0x260604f89810821 0x99a5dfc5170b89 0xa7c5dd4bc18116) (w 0x2b4c3324bc38532 0x8b41608b0e978b 0x2f26212885a978f 0x1bc25e5c3df0cc5)) (q (w 0xe1c3ab4bcd84f2 0x3361c380cc979f 0xc3424c80f712a9 0xad615a82f292ab) (w 0x1c8c00780110e25 0x722391c7230016 0x1dea5e8c0110016 0x1fd4008800f0016))) (q (q (w 0x1fdc0f687ae97a7 0x2f5e550856c97ab 0x3c00581c912f9 0x13e42d08bb90022) (w 0xd8c14d8a1f16c6 0x287e2ea8b0289f3 0x148a5ecca6b0ba5 0x10c41bf45238d66)) (q (w 0x13e42e68b628d67 0x2f6e03987fa89f3 0x2f763e585d51039 0x2f7e3d485d50f75) (w 0x2f8608180f30e41 0x1aaa5f1c4cf036d 0x65437646ab83da 0x14c0324be58332)))))) (q (q (q (q (q (w 0x3d43d8405382d2 0x4a032cbe10e2e 0x2c34f4be1801e 0x2036406800f0022) (w 0x244257cc01115f1 0x22d42004be783da 0x7b440f48b584ae 0x10bc2b74be98f7a)) (q (w 0x1f1408187a897d7 0x218a5f6c5b10b66 0x2a425f7cb590102 0x204202485390a6) (w 0xbd25f9c38717e3 0x12c4654bf58206 0xd9a465c25904aa 0x15cc27f4bf7835a))) (q (q (w 0x2ca25fcc5c50ae7 0xe1c3974b29845a 0x2ff6110825497f7 0xd625ffc27706b5) (w 0xbda600c3070312 0x44c0e44c038566 0x20448841098212 0x301e56a873c980b)) (q (w 0x26f64de88290fbd 0x15b2604c29306cd 0x992605c549054a 0x1bc0b741f383e6) (w 0x303e0378758981b 0x89a608c31714d1 0x12e12a82590096 0x17ca505c49d1415)))) (q (q (q (w 0x22a2609c30b0606 0x24c5b44c15936e 0x10943f88701182f 0x200a60cc4130836) (w 0x23448f4c1b8a2e 0x151e1f48546983b 0x26da60fc1fd1151 0x7e41324c2187ae)) (q (w 0xf5c5094c23813e 0x309e32282f0984b 0x30a6148828b0c3d 0x22a24b6c4e312d9) (w 0x3641318b5500b6 0x20144c187009857 0x260e13482950526 0x187a616c1b106cd))) (q (q (w 0x30b45c6828d050e 0x62c39e8721185b 0x2e3439e4c2f830a 0x187c0c381810e42) (w 0xa3414982870e02 0x30ce5b78bc89863 0x179a61ac5a711cd 0xb7430f4c3781fe)) (q (w 0xd9c1b2828d050e 0x157c57e84dc9873 0x195432b8919115e 0x30f62678a789877) (w 0x157a61fc517127d 0x1c0448c8c41884a 0x187c1ae828f0caa 0x16742a2824f11ce))))) (q (q (q (q (w 0x9a42ef85e10b32 0x30fc2ad4c438fae 0xd6432a89191832 0x1f5c2b8880911ce) (w 0x31162b8893e987f 0x1b5c48c8c190ab5 0x151462285170b8a 0x16442cc8809188b)) (q (w 0x239c2ef88050bc2 0x2f12623c5df0b32 0x133c6234bc58842 0x117c32e4c47987a) (w 0x3e407f80490846 0x5bc61d842110aa 0x1df43ff87e702da 0x5840b1864f106a))) (q (q (w 0xd2c1ad86510c16 0x16745b140498986 0xa440b0c61f01ff 0x12462141638516) (w 0x1ec41348163100a 0x1d64623873d0fae 0x169c61f40498f8a 0x29c447441638a8a)) (q (w 0x200422fca790a92 0x20244738c44987f 0x177c2f085910b32 0xd2c0b185dc9887) (w 0x13720b1c7d70e7a 0x195c4578c199832 0x58c2cc88e706b2 0x1cf41a58c430986)))) (q (q (q (w 0xac24441638fae 0x30fc0b188048913 0x1263e28c470092 0x5b4308833b11b5) (w 0x236e53c880482c7 0x1f1461fc5d5100d 0x30fa024c0491887 0x6440244c458b4e)) (q (w 0x50c024c7d70eb2 0x30ae615817a988f 0x212c2e2851711b5 0x202447383590ca6) (w 0x177c40185910b32 0x311c39e834b0b5e 0x1f1461f87d70f8a 0x31262cc85de91b7))) (q (q (w 0x1cf43eb819b11b5 0x142429948db988e 0x15a43f889dd14de 0x200445f8413083a) (w 0x1754184894e93bb 0x137434d865906b2 0x130c2b684130336 0x6a46154c4b8e7a)) (q (w 0x10943f887010142 0x195c45784dd16b2 0x239c23783590e42 0x2532615c7d71012) (w 0x15244ee4c4d8baa 0x236c26187c50fae 0xa5c3808c4d0092 0x9a43e28c470e7a))))))) (q (q (q (q (q (q (w 0x23c25e840c93bb 0x109420d87010fe2 0x22fc20989dd100a 0x1cf446d84c30092) (w 0x9a43eb87c5188e 0x20142a48c4a93bb 0x1243d8819b1856 0x1cf41a588db0986)) (q (w 0x27743eb87c5188e 0x12462687c48093 0x177c2ce8c3e8093 0x236e143828d0c3e) (w 0x27764178acd0819 0x1a43f88acd87ae 0x1a6c30b816f1456 0x109446d84c309ba))) (q (q (w 0xa5440282930e02 0x5a246dc7591862 0xb8c2f2805307f2 0x14e5d481a705ca) (w 0xd940d589a51865 0x6642ef859105ca 0x1c0440480530e7a 0x69e2ea893c80a7)) (q (w 0x137434a89191306 0x130c267873d0332 0xa3430f842500a6 0x20141498701050e) (w 0x1f1446d8809052a 0x177a029c0490f62 0x87459b43f985ca 0x20143608c328bcb)))) (q (q (q (w 0xfe430f86c18bca 0x6cc17f89210e02 0x2024616836706c6 0xd8a46dc049185e) (w 0x154430f492187f2 0x1c845b78852927b 0x17842c8893d065a 0x248440487b10bbe)) (q (w 0xd8c17f88db0e7a 0x24fa429c0530092 0x6ac48748db8baa 0x260e20d8858921f) (w 0x269438086c1066d 0xd8c5fb817d0356 0x214c3ac892106ce 0x14c40480490f62))) (q (q (w 0x185c5488abe8d83 0x1c845b784db0d36 0x2f5a429c4c30f62 0x2486400855514e2) (w 0x26d42e285af1835 0x1a4c2ee884b0b22 0x201449e842509ba 0x6d430f87011242)) (q (w 0xbfc4298327065a 0x124617836706c6 0x202436084c300a6 0x201428b81a690a7) (w 0x212c2e48515166e 0x26945b784db0d26 0x1d641b3817d0356 0x1243d887c510a6))))) (q (q (q (q (w 0x1b0426180531012 0x14e2c88b628093 0x1263e28c4d0091 0x69e1eb815514b1) (w 0x41400f81e50a05 0xacc138865b0c0e 0xbc417a8ad1055e 0xa945f5410583da)) (q (w 0x79410484fe84e3 0x17c42f386a50bd6 0x95412d807500f6 0x3e461b460783da) (w 0x1b060f284fe8cb7 0x22a4186810b0e41 0x3bc06c815505ea 0xca41b2485382f6))) (q (q (w 0x9a403482589243 0x181c1358254927b 0x225c15782b3067e 0x193c314863b1066) (w 0x7b40c883590baa 0x25242a4897e8c0f 0x9dc082880508de 0x18ec419884b04aa)) (q (w 0x7b432786530c52 0x1ffc3be87e70c0e 0x66c0a1873c820b 0xcfc44b446f86b2) (w 0x11bc32781050c76 0x202447386070eb2 0x1f5c3be87ff0fce 0x1e6c62287b103da)))) (q (q (q (w 0x1f12082c7c50092 0x225a082c10511b6 0x24fc0f68b5d138e 0x17842a28549100a) (w 0x20242ea833b099e 0x1cf4024879b0f62 0x1f5c3e281050696 0x301c2cc880688df)) (q (w 0x4141a5846f0baa 0x2012082c7c50fae 0x28e4359446f8aba 0x1c042a4856d14e2) (w 0x2004137826d100a 0x6b4429426d84d2 0x1d403687590e02 0x1524489406d80d2))) (q (q (w 0x25041018273100a 0x6c134826d00da 0x1ffc3f3825b04aa 0x13ec404877d1002) (w 0xa8459b460783da 0x1ace28a8517100a 0x14040f2801f0f05 0x584402401f89fe)) (q (w 0x165a0b0c5170d66 0x79424d869d0d92 0x1a7627f85c50b92 0x584402829b166d) (w 0x1a720b0c5150a2e 0xbd2359c84b1382 0x1a72303c1ed0c0e 0x190431d88710da2)))))) (q (q (q (q (q (w 0x2024359862d0c0e 0x181e15781ed100e 0x1ec3ac89a510a5 0x1a4036826d1282) (w 0x1ffc3f3825b04aa 0x1ace404830b0efa 0x5cc3f881a70eb1 0xd9200ec01d0712)) (q (w 0x1b40b98759134a 0x794351801d0bde 0x17e427f850109c6 0x1acc31686311382) (w 0xacc0f6877d0fce 0xcfc30382ed05fe 0x4142ea880702c2 0x20243e280490f36))) (q (q (w 0x9b455441a78f62 0x18bc438825509fe 0x181c18581a70c82 0x1df43ff82af067e) (w 0x1243cd87b103da 0x1f142ea880702c2 0x150a0d3c1051012 0x314162858f097e)) (q (w 0x201c3be87e7003e 0x1ec40f684ff09c6 0x17ba00fc0490f36 0x89400f801d01a2) (w 0x19f422383410442 0x126c16582db0d46 0x1a7427181e50b22 0x13fc28085c50b92)))) (q (q (q (w 0x21c42fc86490da2 0x1904321863d0c76 0x7b43be87e705e2 0x584024879b0f62) (w 0x20243e285d5100e 0xd0200ec1a7020a 0x79427f86af0bf6 0x9541368c130d4a)) (q (w 0x7b4403877d0ffe 0x18ac3248340803f 0x24f41b4401f803e 0x196c3ac89a510a6) (w 0x1abc470864505ee 0x17ac35281e509fe 0x7c11282231826 0x7417f83030616))) (q (q (w 0x1f9c0f68161034e 0x1e6c3d8877d0ffe 0x201c40481050092 0x175449f87c50baa) (w 0x1d42f7401d8f8a 0x311400e401f80f6 0x88c12a401d8f8a 0x58436040d1847e)) (q (w 0x6ac0bd41a78ae2 0x88e07780f90eb2 0x133c35e8a7908dd 0xd34068873d0c52) (w 0x1a72068c23f048a 0x18ec43886d109aa 0x17ba112c2f10c82 0x1a403682230036))))) (q (q (q (q (w 0x2384322825b05ee 0x74435281a70d5e 0xc0c1858c130e42 0x5840688225061a) (w 0x1df43ff87e703da 0x1e6c49f88070f62 0xcf419d81050092 0x6e3e285d5003a)) (q (w 0x201c00d85a71011 0x15b200dc7c50baa 0x1943ac401d8a92 0x1b644682568093) (w 0x128a068c05b0a85 0x2d92082c3750d16 0x17544a841618862 0x6c17581a78f8a))) (q (q (w 0x8962a58a5c8447 0x297211fc4331361 0xc241ac426d8862 0xace13a8976855f) (w 0x96a162c86309bd 0xd360b882db911a 0xdd61348413017d 0x11fa1c4c06f1221)) (q (w 0x15a218c36b06de 0x27c5a8444784ca 0x128e140835c88df 0x40c26ac8d91449) (w 0x181e1c389608b1f 0x2f02020c041026d 0x79c440462b8462 0x124420c89e88c7b)))) (q (q (q (w 0x27c13346418706 0x1bfc20d87088c93 0x124c411468b965e 0x1a7626e84db084a) (w 0x1d3a351c28904c5 0xf9c38b46a5972a 0x26fc38d43e792ae 0x3dc38846b392ae)) (q (w 0x1532360c47700ca 0x2040b8454d845a 0x9923c1c0f50d93 0x2f42429c28f03e2) (w 0x2ac429e4863801e 0x1524384488d9446 0x24f640a8af891b7 0x28823bbc7770c25))) (q (q (w 0x1a5c5ac497784ee 0x1a5c503497f92ee 0x9dc57a49a596b2 0x35423a80ec9363) (w 0x106c3c78b5888eb 0x2d64458888a8f1f 0x131c26286649163 0x26fe26184dc936b)) (q (w 0x271e0f68b6715c5 0x170a510c5491041 0x2fd2278c4f109da 0x8b454e48c99192) (w 0x644464835c9447 0x2aa6217801c9193 0x2ac60ad81590ef5 0x2afe005801117c1)))))))) (q (q (q (q (q (q (q (w 0x1fea568c5490a81 0x39c0984af98baa 0x2d762d787f696a3 0xbda257c323095d) (w 0x684377463f8c7e 0x24c444b4b658336 0x1bac34080cc9263 0x2e560f68ba296cf)) (q (w 0x2e8e18484930b91 0x2f0623584730265 0x1ff25e8c3870a05 0x1b0a5ebc7af0612) (w 0x2f86007800b0022 0x1aea5f5c4cf0bc1 0x301e007800b0022 0x197260dc19b0e75))) (q (q (w 0x61439b44418882 0x30ae2ea87be8cbb 0xd92616c1490ee9 0x9244314c2f8356) (w 0x30ce0c287349863 0x30de3ab8ae30ebd 0x1f2c3e68bbf0fa1 0x311e28b8b94988b)) (q (w 0x312e0c2818f0ddd 0x1bac0b78c370eb1 0x30de34d86910c2e 0xaa25e6cbcd0ec1) (w 0x1782626c1db03be 0x31464578c4f937e 0x1bc249ac1b51269 0x1d4220bcc4b082e)))) (q (q (q (w 0x1f32629c7c30102 0x6140b641ef83de 0x315e1e588d698ab 0x26ce11085451365) (w 0x1e7a62cc3dd03a5 0x1bc43ac87650926 0x1c6a62dcbcd0ec2 0x1c4262ec1910316)) (q (w 0x1c8a62fc191033e 0x63c0c586ed0532 0x62c0c2870e98c3 0x1c440ca872c98c7) (w 0x15244214c6598c6 0xd8c15281b69087 0x1a444f34c6786ca 0x20464088c0693cf))) (q (q (w 0x301e3c1841b13e1 0x131416b851716b9 0x212c34887fb13ae 0x20d421184210baa) (w 0x1ff462a8a050c22 0x1f0c3f987e50e76 0x27ca5aec0f5180e 0x1c9c38f80810836)) (q (w 0x1f342ea882098d3 0x2d766348b5d18d7 0x240c634c3871035 0x137a636c081180e) (w 0x30de040841b186e 0x31be38f84a10ff9 0xd12638c74d0ea1 0x1f42639c6df10c6))))) (q (q (q (q (w 0x145c3cf4c758942 0x31e614c8bf698ef 0x31ee390819d0e01 0x1bba63ec705157d) (w 0x2f965f2870f033a 0x31fe391819517c1 0x1c4263acc750e31 0x1bb2640c18f033a)) (q (w 0x320664086f10316 0x320e38f81950e75 0x321639381950e85 0x31fc39181950e7d) (w 0x1fe459a87f698ff 0x321e38f87fd0dfe 0xd82644c3191605 0xb12645c1b30532))) (q (q (w 0x2082646cae10d16 0x12540c587fb180e 0x1f0c60387cc991f 0x31b2603cc8f0baa) (w 0x2eda636c4950316 0x152402f4bb783be 0x16dc5db896300bf 0x9fc4628c889923)) (q (w 0x2d740d985d5099e 0x94c6488c8d191e 0x3d424a818b024e 0x2eba07ac5b30b5a) (w 0x26341eb8a5900b2 0x2d7623b82530b6e 0xc6463340f581ea 0x2eec1a28863029a)))) (q (q (q (w 0x319e47984f9176e 0x274c30885751499 0x1fe42d687fd13c6 0x62c2db8c6d0fee) (w 0x319c2d98c8f092a 0x274e09380f50b66 0x2bc636c0b916d1 0xc645cf83650552)) (q (w 0x2634587854310c6 0x322647983d70b5a 0x49c1298c6713a6 0x301a07ac0f50b66) (w 0x12540c5825300be 0x7642d9898d16ba 0xa7c49349d381ea 0xc744e9836306ca))) (q (q (w 0x28c207ac12701ea 0x104c46149d38366 0x1fec20e870a9187 0x301e0408ae696bb) (w 0x32362dc85ad1011 0xb16040841b0589 0x319a647c2350a85 0x2edc02f89ab9356)) (q (w 0x49c12985b3131a 0x12846464c6789f2 0x325650f893c9927 0x69a64bc5d51049) (w 0x180a0d3c2eb0b72 0x1fc428b8c070952 0x16e46468803100a 0x62c64985b712c6)))))) (q (q (q (q (q (w 0x32662d98c6701ea 0x1e7c380829f1911 0x2014129836304d2 0xc6418e861e9937) (w 0x201428b8b0f1936 0x16e42d68c8d1006 0x16cc64c8c930b6e 0x3d60c580f518ce)) (q (w 0x1d363a885b30e99 0x15ec3484c6781ea 0x1d5c2bdc41b09be 0xa7c2dc87591912) (w 0x1d9428b879f0de2 0x1d8c1b182690b5a 0x26ac3b0836502fa 0x94c0938c670b66))) (q (q (w 0x2dfc07a85b70ebe 0x2f1c58649ab81ea 0x26ac18c8321063a 0x2afa07ac0f518ce) (w 0x63c6258705171a 0x2afe12782a89357 0x15824bcc51712f1 0x17543944b7f8d7a)) (q (w 0x312e07a87190b66 0xf5c2dc8baf14b1 0x124c47c4c678b6e 0x324e13c879e991b) (w 0x20743fd8081174d 0x314c5d34c999042 0x17543e687cb0f86 0x325c3e84c999932)))) (q (q (q (w 0x326e2d985ad192f 0x201c3fd8493186d 0x326261bc5d51042 0x1f1420d849311f2) (w 0x23e661b87cd0f86 0x319c1eb805914b1 0x94c64885b911f2 0x16dc4b18c9b0b7a)) (q (w 0x312c18f87690b66 0x7242a140598e9a 0x226e44d82568e9b 0x2c4247cc73f17c1) (w 0x2a4c6268abf0b5a 0x94c2d985b712c6 0x31044114be186c6 0x2b840b74c378e1a))) (q (q (w 0x884620c54307ae 0x1b1c470861704ae 0x9a43868c3700de 0x30de1b2817d06c6) (w 0x157c625c4931009 0x24643488c6789be 0xf5c30988350d16 0xd8c13485431882)) (q (w 0x319a620c36502fa 0x18c431488af0d7a 0x319e3458ae104ae 0x284c3188413153d) (w 0x1bc24986bb04ae 0x2a7e384880502b2 0x137c03784930e01 0x1b1447088af04ae))))) (q (q (q (q (w 0x1b2a64cc55f0d8e 0x319c54f8c990826 0x31041108539046a 0x16b45888545186e) (w 0x16cc2db89630b72 0x94c5f081db0542 0xd940be836304d2 0x322438f423580b2)) (q (w 0xd14110889b0102 0xa9414f8bc30b66 0x9a40be8235036a 0x3d4129836306ca) (w 0x2f1a11ac05911e6 0xc7418c87230642 0x3d411a831f00b2 0x8d618f8ace80b3))) (q (q (w 0x16dc190c9631525 0x145c2dc8c5a8d97 0x16dc3af85ad0eca 0x27ac20b86cb0ec2) (w 0x1c4418f85b3046a 0x1a2a02cc0f500b2 0x1f1207ac413081e 0x8da11ac719092a)) (q (w 0x46435846cb80b6 0x1c3403987fc953f 0x2f0e5ed870a959f 0x11d2128c2511765) (w 0x94c4de447585ce 0x1b0617586c0937b 0x31725d9c4f9176d 0x15ac4894bc798c2)))) (q (q (q (w 0x148627685209227 0x25022a3c4ef0a8d 0x13c416b49418386 0x13c60d588a685af) (w 0x1b7a5edc41d0801 0x245c29f834509ee 0x1b0c0ca8712922f 0x30de0ab805897c3)) (q (w 0x177a620c24b10c5 0x31642a14c5b8b4a 0xb2417e81f718b3 0xd8a164c1db131a) (w 0x54411b82c90552 0x6b461b825302aa 0x166587805902ea 0xc7418c8b0f1929))) (q (q (w 0x94c6488c3700b2 0x325202cc365186e 0x16411bc31d0632 0x1662d68c37161e) (w 0x162164c31906c9 0x21e457140598b66 0x2f3c3af498d8ac2 0x30de1c08970979f)) (q (w 0x1c2c630c5d50df1 0x322643a87fa98cf 0x1ca4648c5d50e31 0xbe617c83449933) (w 0x1f9a08cc11912c9 0x214442f44318862 0x7c4477485196b6 0x327608882fc9937))))))) (q (q (q (q (q (q (w 0x1f1248bc231122d 0x26dc35047c58926 0x29362498a4c993f 0x15c650c29506cd) (w 0x206c13c87069947 0x329e02c8056994b 0x2c3c48b828d1935 0x245e2d98ca712c6)) (q (w 0x1f443e68c770f95 0x208435a879e9937 0x1f0a64dcc9b0baa 0x1bd464d4af995f2) (w 0x6ac5b78c9b98ce 0x32a648b817d035a 0xb241b4828d1929 0x329c5be89171952))) (q (q (w 0x2ccc3824b7d8b66 0x20445d68b09101a 0xbfc6538b0f0e46 0x5f418e831f0632) (w 0x16cc5be835f035a 0x17542d9893c8e0b 0x1c1447287239606 0x245c5be8319063a)) (q (w 0x124c5d64319994e 0x17543e5431d8c3e 0x6dc14983628e0b 0x326a18ccca70632) (w 0x2dbc0be831904fe 0x1a44b84319922e 0x245c11b83189667 0x31dc3784237961e)))) (q (q (q (w 0x17543e643198eca 0x6d418f8c9a96fb 0x8de48b817d046e 0x1f4218fcc4b1045) (w 0x30fc3e24c4b8baa 0x8dc61fcc970926 0x1f143e84237922e 0x8de2d9823698ef)) (q (w 0x325264dc28d06d1 0x329c4728b75122e 0x16e42d982370592 0xb2642582d6846f) (w 0x14f453880b107d5 0x24542a4801d0812 0x16cc5848ca312c6 0xa54546856b173e))) (q (q (w 0x16dc11b8ca704a6 0x8de18b87868163 0xfae62e8c5f0ea5 0x96a204c19d0df5) (w 0x2ce22b5c2551362 0x1c4a48acb150342 0x67c38c4917833e 0x24540bd49b18f7e)) (q (w 0x27fa546c17d021a 0x56c3ba4b15811e 0xc8c0204b7582b2 0x1cdc0a28c2c8083) (w 0xc8e58e8753030a 0x280258ec0b116e9 0x8844924b75870e 0x17a42a1854500d2))))) (q (q (q (q (w 0x15ec3bd83d70a7a 0x16cc5bc85b90d42 0x5640e6869f0a2e 0x15ee02b8b1d02b6) (w 0x124c0ad815916f1 0x524396457b8af6 0x504361492582a6 0x5143474b79829e)) (q (w 0x6444928b790e5a 0x15ee58e857b0336 0x56c492c1590d75 0x15822bdc57b163b) (w 0x21c3b3446588ca 0x2e7e2ea87e0810f 0x21520d3c493034d 0x215626184cf120e))) (q (q (w 0x1c6a616cc070fed 0x16cc3f044098812 0x4c2651c7bf0baa 0x75c39141af835e) (w 0x29620eac1d303aa 0x16cc4b181d787ae 0x17542d987fa8e47 0x65438d4ca78f86)) (q (w 0x4fc0bd8737021a 0x1d4a654c05502fa 0x1034653465d8cba 0x145c23284130836) (w 0x328c02a805d04ee 0x329e05880570af6 0x2ebc0b780810fed 0x2074327844f106a)))) (q (q (q (w 0x21542ea835b0982 0x329c3e5875f120e 0x52c0aa805d04ee 0x15c2bd8ca300aa) (w 0x329e2bd81a70162 0xd6c26282c90ca5 0x1cec2ea834b152a 0x145c39187c30fca)) (q (w 0xb240a381d48593 0x119420d84210846 0x30b2164c2770a2e 0x26dc43a875f0796) (w 0x1a7c42a80df02a2 0x69c02b82770592 0x2c42bd8ca3194e 0x4fc086870e8593))) (q (q (w 0x1c8e0a5872c821b 0x1c8c02a810d02f5 0x1c8e0a886c2821b 0x51c39648558286) (w 0x67c08688550d1e 0xb240be819b0322 0x4362bd80b11946 0x1f342ea85b31041)) (q (w 0x4362bd810d0593 0x1f2c2ea85b31039 0x215611989688af7 0x104c20d89f70fed) (w 0x138c353855c92d3 0x79c2a085430a8a 0x145c525826704d2 0x16c02a805d001a)))))) (q (q (q (q (q (w 0x9a437246a7821a 0x52c5258545120e 0x1a9c3ee89690a82 0x3402e805b02b6) (w 0x2852353c10d0162 0x24c2a28c67084a 0x26dc2f4853d0986 0x2802483c96307ae)) (q (w 0x106c1c386030952 0x28562ea87c292d3 0x258c483896915f1 0x150c1eb8ab0920f) (w 0x22a4249823112d2 0x16e40ea8517039a 0x241c11141d58d3e 0x69c28b85b30b72))) (q (q (w 0x1a9c0ea81590af6 0x64439641a7821a 0x15ee32e81d58336 0x4fc0cd819f0e1d) (w 0x19760068a8d1952 0x514353c1910d1d 0x1dd20a2c57b0646 0x2a3448b46a78d4e)) (q (w 0x197632e81510eea 0x15ec0a581470d4d 0x43405881a70cba 0x43458e82c8821b) (w 0x69e0ad86ce821b 0x325a32ec10d02b2 0x436086865d0b66 0x17a251c3150945)))) (q (q (q (w 0x7c4130465d976e 0xef409b46a78522 0x2c7c3ea43bd8772 0x245e213840a920f) (w 0xc862d983210219 0x25a60d0819f0dd9 0xc8c0a9819b16f1 0x15ec0a481448647)) (q (w 0x21e2178086828b 0x1efa0a4c19b0d85 0x66437d4a8d973e 0x1f6a54acb650e6e) (w 0x110258ec75d0322 0xf2c3974441888a 0x29641ce8962888b 0x2c7e00383d712e2))) (q (q (w 0x2d963b082370e21 0x135a5bcc0a11549 0x15a25cfc37b07de 0x231a27ac4f509ee) (w 0x1d9a463c88b04ee 0xf742604767812e 0x1263608048985b 0x1ac21e4c5310791)) (q (w 0x43c58a45318236 0x1b0624c871e8d63 0x19a653c6590dc1 0x93605e80c1049a) (w 0x2a72654c22f12b5 0xe744b84cab8b4e 0x13cc27b853c995b 0x4e417180ec89e7))))) (q (q (q (q (w 0x64c39a4caf8266 0x1acc3d541938e32 0x6340c186ee8d67 0x1f540d086fe9963) (w 0x32d614b86fa9967 0x20e265bc3291751 0x28aa600cc0101e6 0x4a45cc41d1172)) (q (w 0xcb464d4cb980e6 0x32ee467816c9937 0x1d8265ec54914e1 0x17aa65fc7570836) (w 0x9dc1ab4cc18622 0x10264b4840886af 0x1f524b4c1b31811 0xa7c5a54c1b9836))) (q (q (w 0x330e1f383589697 0x331638381ed0ded 0x24e251ac41d1469 0x63c51a493983fa) (w 0x29662718a58946b 0x2ff2663c2691615 0x7b43dc4bfd84d2 0x233c3644cc99036)) (q (w 0x1bc2665c0f3119f 0x27fa0cbc72d032e 0x331c1ae49ff821e 0x33360cd8742998f) (w 0x1b7a667c1910e9d 0xd1458582bd051a 0x2ffa668c8f30462 0x32c40cb4cd3906e)))) (q (q (q (w 0x72c0148266832f 0x15a658c2bf05f6 0x1243a74cd584c6 0x234c23f404980ca) (w 0x335e1c3847e80cb 0x2c22015c02b0401 0x98a66cc32f0652 0x200a244c2610912)) (q (w 0x2f9e3ac87b117ce 0x5c2607cc0f0e01 0x2c5402b4cdb80e2 0x337e41b816e99bb) (w 0xfa42af4ce19556 0x108434886bd09ba 0x33960dc80ba99c7 0x2aa673c0810805))) (q (q (w 0x23fc5774ce9884a 0x33b661d835c99d7 0x5c2677c0930e15 0x185c0b7406d80da) (w 0x28ce519892299e3 0x5b2679c20b0a41 0x4f435040f181e2 0x1a8267ac13f1646)) (q (w 0x1c2a041c0890106 0x66c3a281a119ea 0x6443b1819f0e52 0x42c08386a099eb) (w 0x654394815519ef 0x24f267cc1430e8a 0x39c05d8c8b053e 0x24f2073c12d025e)))))))))) (q (q (q (q (q (w 0xa7c09d812d864e 0x2ec0b4882d0532 0x2ee40a80e7017a 0xa7c49e832704fd) (w 0x4b2073c74500c2 0x322e1b0812f865a 0x8c05d806101ce 0x3640a586a10052)) (q (w 0x1d1438587290fc2 0x1d8c0c5818f030a 0x2ee67a817d19f2 0x1d144e9812f04fd) (w 0x1f840c781850e16 0x54404140e799ea 0x50c3a281990e16 0x5f4073876302f6))) (q (q (w 0x20c0bd40e78176 0x1d8c3858745027a 0x1ca40c5819d032a 0x20e0be80bb01ce) (w 0x254205dc0b502d1 0x20c4f180e781e6 0x29040fe881c93c7 0x129c01c8807006a)) (q (w 0x185c37589e30e52 0x1a6c34880ef0702 0x15c26f8a051402 0x2b9c603841b00d2) (w 0x20843fd88d70e16 0x1a843b1898507ae 0x26440a383cb0286 0xde42468083102a)))) (q (q (q (w 0x11b6231846d06f6 0x20742db8a250f75 0x280434d83870c2e 0x1b74410841b09be) (w 0x20541eb83d50ff6 0x1d8c1e5848d0106 0x5b24f1c8070286 0x212c5274c078106)) (q (w 0x39c6034a4f8c22 0x1d8c2468317149e 0x1ca441284770286 0x20542f083ef094e) (w 0x217436d4a4f93c6 0x164418680f30b8e 0x1f8405885df0f76 0xfbc2538729149e))) (q (q (w 0x20c40a88250bc2 0x278c0a18763091a 0xfbc51f84a487df 0x135a1f7c9e3102a) (w 0x11b41f784c10902 0x16dc3dd43ef8296 0xffc254855e88db 0x193c32a86eb1232)) (q (w 0x1c2c5de82851556 0x27ec1bf44a98ff6 0x205447484c10896 0x15242cf853293c7) (w 0x104c4158821130a 0xdfc1e588e907fe 0x20544b189e307aa 0x19645918cc2930b))))) (q (q (w 0x2e6c33d85b90b56 0x258c1d089850952 0x242453c88210b6a 0x20c3e783810e8a) (w 0x112c47488750ff6 0x176a254c81506fe 0xa3c29c893d0b46 0x1c2c3d2826504ce)) (q (w 0xb401980710102 0x51c3b186a10e5e 0x20c1c08a830286 0x21d461687fb0982) (w 0x20541bf844b11d2 0x130b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(13,117660227911766),(14,16174940336),(15,122406174417886809864421391),(21,1035927981128999055),(32,65288746528713412862705809),(36,963870386419859479),(37,91284893901607603404111910),(41,1974389),(43,1425454),(44,12953509935),(47,1085491767493902508),(50,1292580927314640918),(54,14508844018487257410486286),(65,16241279009),(66,6457072074813548388382),(67,132505043869835),(88,16644579511),(93,66498631615052520713519249),(102,465561775529117575319551556915063255744546),(104,15168258187),(105,534854176828936409132123234440),(115,513457638600810519),(120,1288047087694585875),(122,1080972771884908625),(127,16309428405),(130,2434136767347830231678982132613144),(132,968367938397724810),(134,1117024664419754118),(138,16926990841650492131713038),(140,932345738918355079),(143,7896075758342134489233),(144,896316391606640786),(145,55616823422433217888854151),(150,73147133363158017295720562),(151,8929093428119875035250),(162,864793943396630561),(164,5756041752418271633441),(176,1085492868750647441),(177,18438295717155610491609110),(201,6862891440529069260833),(203,711654512695713825),(211,1116995521724072056),(215,55616380669045303128760456),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,86871888109601),(235,1017927327722881162),(242,23757471843),(245,2089335797133173826439968242941962),(247,8855274904080005603375),(249,792729753027199111),(250,1040428282691272873),(255,1035927981531660455),(256,1035927981128999046),(258,932325396946477086),(266,128104850071694),(268,55617118610871343442477204),(273,14362820694),(274,9187564045975227744456),(275,1342104577746755594),(282,963872585039945786),(283,299615645461891771488432029721),(287,1085497268072161425),(288,25942769225122153660684405521167855167062856171549),(294,515044717463179285298995609736),(296,130302598029450),(310,75264524664629064541733009),(312,1085495067438227601),(319,106115221397649),(343,11806461178467179749408),(345,96718529974000387191210001),(346,11437499272096421175318),(348,11289920815357093109778),(352,133603213631658),(354,34155401386880458299793430),(355,1089971177462849682),(356,131953879081072),(360,222109201236019),(362,819742553893027894),(363,7626485626920758319577906935300162),(365,1292558934397468686),(368,1103514961828012178),(380,102816753836202),(396,5030428814283527379512238442545182),(398,9150548929847785488473),(399,1117024663345430617),(400,136354878382214),(401,864793943463739425),(402,13097638680886774136866),(410,1103483625746464920),(422,14206428078128464511811598),(427,11806425149670160793647),(442,5350195369497797992497),(452,14508844000472858901004305),(453,13873055031451899076696),(454,12027736550504451858438),(466,1067478470241165512),(478,7416487435122425118868),(481,1117024664621359272),(482,134704738697353),(484,5030631862445675805811126671048840),(487,181424519471114),(488,1089992070465708237),(489,113813211979918),(496,13245271208861257801798),(499,1116992773347090489),(501,105563720712225),(502,819754099772031030),(503,1089992070666625138),(506,435806883542358030672054009992),(508,14765465781),(516,105563317993505),(523,86871888756769),(531,1085492868750647503),(532,1026937277300465809),(536,188030850195478),(539,19647073926779507122053142),(540,131955422773392),(541,136902150955161),(544,19109680895795185690677187267669344262),(546,7489733916781694935054),(547,96768164479022),(548,1522279351851835410),(559,16175104176),(562,4169432583403485921312),(566,133056410042422),(567,1040445325188653191),(570,16442949781),(580,8597218666330316988586),(593,11806461178465904492561),(594,1121521666105204940),(595,1026940026482163865),(596,4908875499963193350407604063322177),(599,65288746528717261354746001),(600,16174096465),(602,136354006220952),(603,819741997224173593),(612,30226576963107594317611036),(617,125359158263965),(618,26296202859679909463449622),(619,1089992070465749194),(624,299615645461909798531929210897),(626,4316799350066922192914),(628,1859799),(629,48383813476369),(632,968380033428299918),(633,1876170),(634,16175112400),(636,16712081601),(654,16175136849),(655,2271889873848535090615370251567138),(656,297137347494716228791800496162),(657,2434166482744992868098160277864488),(658,16309256373),(662,1121528809910419486),(664,968361891486376071),(665,74962293209726508034818248),(666,1117024664621220008),(675,4021809089018348453932),(677,16175087821),(678,132506319282349),(693,747778050492341194612722188326),(697,13208395741161340067878),(700,93696068076206599713513494),(701,105563720744993),(708,16309256405),(711,3209985700644520198175),(715,1675403390463148084),(722,1117027414004367540),(735,1020120928945452853645913292880),(744,9187564037178396377293),(747,26106282042),(754,132503567728809),(755,14351864145614343323654),(756,8486466158039661658246),(757,14315123789751604543522),(758,2312442300355490579888528234397714),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,1508763056686546982),(763,34155991687204313848217632),(764,3514655),(765,3547451),(766,3350793),(767,3481873),(768,3514641),(769,4169450606598625550368),(770,3350805),(771,108202661326189092844003375),(772,3547417),(773,3416349),(774,15839207605),(778,932341891634380959),(779,3547423),(780,14647165183078376472610),(781,26576044090),(782,27112915002),(783,963869287847886934),(784,27381350458),(785,7896048724098979774550),(786,3186987),(788,3383599),(789,842269348726972551),(791,3481903),(793,34155991687194967395319822),(794,3186995),(795,14315123807345938333762),(797,3383607),(798,102816082411559),(799,16624574905800796888285198),(800,391856603189739542),(802,3547447),(803,3383611),(804,932341341542989959),(805,13872496542762075086873),(806,80273610948675),(812,3547457),(813,117570471175457090184601610),(814,9150675064176080535726),(815,3187015),(816,14647165200672710262850),(817,14942313105852063088706),(818,15052993570294320398402),(819,3252579),(820,869297543158374545),(821,3187019),(823,12618036865563303231567),(825,414375148330934294),(827,3481935),(828,3514703),(830,3318099),(832,3383639),(833,3449175),(835,3514711),(837,131955220938833),(838,12323911273100780077126),(839,711649014735487006),(843,3023201),(844,1540347076943732806),(846,106394622792062421254275089),(847,1035908187906162790),(848,1089951383434608754),(849,788225053955334286),(850,7600878300365559554063),(851,1085468127255675049),(852,2941263),(853,31435871654542306642878486),(856,968370137823649937),(857,9150449851754151936057),(858,9150675058121249792105),(861,1080944184179867760),(864,7600743172038122463310),(865,702641815480746012),(868,10551893420373096783894),(869,102266259734699),(871,1116972981198831736),(873,1585333595127021600),(874,193528072962080),(878,132506453745868),(879,1026919683100868776),(880,11806208973589243494429),(881,1445717610041311280),(882,34156139261156903793066016),(883,4464634531228745654297),(884,1035945575999725773),(885,3383631),(889,2951834876848168493070),(890,12953518129),(898,126456320385126),(905,684627416971264024),(906,4169450597799847788561),(913,716158111920996380),(919,2914918868503589281806),(920,824246703410585742),(933,113808983597127),(934,1017924576259162246),(947,114363102126219),(948,12953518113),(950,819735405792378934),(952,837749804301860922),(954,864771402066083904),(955,1292595222710714416),(957,927821796849270862),(959,869297544769192109),(961,86441406191725022686732313),(963,299615645461891771489036132384),(965,596758433233301074223644999712),(967,4169432585602442068000),(969,1589806406348177440),(974,136354006221005),(975,4169432583401338306577),(976,133606166577322),(977,869290946491195534),(979,4464634540574997348384),(994,963872582959571002),(1030,1035926881885814886),(1032,1080962878159519856),(1043,200118431744044),(1044,864786795631353905),(1045,1504264403250921542),(1046,125359158403281),(1047,113813011112078),(1048,11142049619144025038865),(1049,3383655),(1050,3383583),(1051,2629919),(1052,176473763995670),(1053,132504104575136),(1054,1117019161626460249),(1055,1117024659184681049),(1056,6420237140058287759494),(1057,132506654875817),(1058,16175038669),(1059,2941215),(1060,1292568830941724704),(1061,3449209),(1062,819740897712545809),(1063,36574286156377732283760672),(1064,36574286196933771584536624),(1065,824254950418817166),(1066,15168037003),(1067,4464634533977927385120),(1068,36574175471417936736157721),(1069,4464634531778367258656),(1070,238046415151126),(1071,13872496542763753201752),(1072,2892063),(1073,1026919682631098536),(1074,8855301946026721869968),(1075,36573843430029008950460454),(1076,1080990364070625361),(1077,1080950781651853342),(1078,7084265876919165763648),(1079,18112759891526742782501742838389424141),(1080,3481959),(1081,3088695),(1082,14765670607),(1083,133605428486346),(1084,3023183),(1085,4464634533977927581752),(1086,111526358554691710335696904),(1087,32946918275615548856664098),(1088,102816082608270),(1089,11142297321521979711530),(1090,1094507215367856330),(1091,1103515515208040650),(1092,3023151),(1093,11806425149669892284448),(1094,1026944974083186888),(1095,12322888959833657434129),(1096,932333094467477639),(1097,1585329197147168785),(1098,124523824041323385426673696),(1099,11437526296992653131814),(1100,36574175493948582075686982),(1101,1771099123350495289358),(1102,1288059732078305294),(1103,16375980203),(1104,16175136976),(1105,16175087818),(1106,869297544836251801),(1107,968361891486441614),(1108,963850593868234838),(1109,6715330993791546343470),(1110,55314591967526261657600136),(1111,3514721),(1112,34155548960842945191600160),(1113,176477790928928),(1114,24181431311148993462222862),(1115,3449143),(1116,414374598575120401),(1117,932339692342583439),(1118,10537189434),(1119,3394561233270834855965),(1120,837756952402509882),(1121,1040449725315760209),(1122,120959232483488),(1123,34154552733070276633559054),(1124,26296534905579585715617823),(1125,3367548648892260790728930442054176270729756678),(1126,2810167),(1127,195611453197918226425913270294),(1128,1876188),(1129,2810143),(1130,3247018808625517027350),(1131,4169319985712998899729),(1132,1292563883072307222),(1133,130301792485392),(1134,1292563332980850710),(1135,963870386419851398),(1136,3547439),(1137,16376430792),(1138,106114617548960),(1139,9150548936445525671993),(1140,15302631624),(1141,1117010367546597430),(1142,2892119),(1143,102816149790886),(1144,129755929600175),(1145,229),(1146,19647258394225192422604814),(1147,1116980128024412280),(1148,810742502202245148),(1149,3246987288378477903886),(1150,2941271),(1151,2744607),(1152,2951834874649145237521),(1153,26599578080260235488075790),(1154,963870383466553398),(1155,8486466157489234174016),(1156,8929061886975671803965),(1157,13208413754460270542886),(1158,19647110820264355939139598),(1159,869291496448450713),(1160,14508844000472858901004302),(1161,9150670557827942449320),(1162,7084337941660231131169),(1163,8892357580805170086086),(1164,3481969),(1165,869296444452053046),(1166,131955691233424),(1167,1040445877024571527),(1168,136902151151776),(1169,11806208971939372072977),(1170,1080966724168237168),(1171,842261651608764560),(1172,972895731307823254),(1173,1035929631336022183),(1174,1026938926702100680),(1175,12550750259),(1176,93698650647388621143105574),(1177,968387732895285383),(1178,1085473625417654417),(1179,184174372323360),(1180,1040428282691068039),(1181,14429339750),(1182,1089970077414260850),(1183,7651246166),(1184,2028404386284037923462673126735878),(1185,13557383277),(1186,13872496542212319518776),(1187,6862832853051513225232),(1188,1693419988129865753),(1189,8053899350),(1190,16711041110),(1191,8053997654),(1192,7651115062),(1193,936862532081139847),(1194,4464580488031405129753),(1195,1116976274834137143),(1196,133056343654570),(1197,8486322025257252274310),(1198,113257751429198),(1199,16175087823),(1200,13208332681418425950255),(1201,16242229475),(1202,932333094467453063),(1203,7852630109),(1204,106114617417873),(1205,1851531),(1206,11409399907),(1207,15167496235),(1208,13893157006),(1209,8892393606303452627088),(1210,299601136617913825975664427040),(1211,13577312604387052888111),(1212,13577348635934461386769),(1213,13872496541113814548536),(1214,16175087786),(1215,34156139315207796238442528),(1216,932356185352691847),(1217,36574175471417386980343833),(1218,599227966304100750780231729226),(1219,7084261359569871495198),(1220,100061531258905),(1221,2040035),(1222,279805884750227058823260405774),(1223,72543482209186732198461582),(1224,125358420082888),(1225,932339692342485135),(1226,1117027414004408500),(1227,68916704763853643288092819),(1228,14765433011),(1229,1020120928945452853645846184016),(1230,8412683686994054299790),(1231,96218677321870),(1232,8412683685344451289230),(1233,1933429),(1234,4169450606598893985824),(1235,896312544523829383),(1236,1103514963975757970),(1237,58337017233056073467043871),(1238,1026942225102790801),(1239,1657445616735354928),(1240,864793393237540897),(1241,71635164107590728847581198),(1242,15052993575241854238749),(1243,14765605011),(1244,720663361620656174),(1245,1657454966879428688),(1246,1080969473349263407),(1247,193528878202912),(1248,3449191),(1249,1040449725315760270),(1250,936862535503962271),(1251,255041945181199821217651351566),(1252,96218408804491),(1253,932356186829086879),(1254,9150454355355659141272),(1255,1085463728604979342),(1256,1585329197147226129),(1257,106114483200145),(1258,13960339654),(1259,1585317652208025625),(1260,6715263390866586460175),(1261,6715398548333900587023),(1262,8855432564711244300430),(1263,3247018815222586794006),(1264,3394597274162213158943),(1265,8929242063402266329202),(1266,16926990841650492131688462),(1267,226514227101728),(1268,3247018814125625311254),(1269,106115221397657),(1270,7626978365443625745080110658355225),(1271,134702725243050),(1272,157785824821280),(1273,396360749821452302),(1274,10551929453568162258958),(1275,13960339595),(1276,3246987288378746339342),(1278,15168299213),(1279,968361341327909006),(1280,3246987288378746650656),(1281,106114214731921),(1282,396360749821452310),(1283,1657386792527921231),(1284,3247018808627060539423),(1285,1585333594590093344),(1286,391857152744218649),(1287,106115020095641),(1288,3210093795282921119769),(1289,114363102478471),(1290,113262180851790),(1291,6774572421017909044438524787998786),(1292,4169450606598021529670),(1293,36574175493948580800577606),(1294,8486466158589753508040),(1295,837768498281513075),(1296,133056812695664),(1297,1089973926376145069),(1298,1288077325875019807),(1299,289712427268365160154757873716),(1300,13208413754460270772294),(1301,1288072926284996625),(1302,3394597274163891191830),(1303,61146942257473754413815136910865662018),(1304,106114483224721),(1305,26599319803338400630833169),(1306,414374601393692689),(1307,11437373169657520209951),(1308,16309387477),(1309,13577821562824274280528),(1310,36573843362462369485094944),(1312,12322934004626561294410),(1313,96718234826095207838384153),(1314,15168258157),(1315,1540278906819895321),(1316,109413622153383),(1317,96768768688274),(1318,15532703509397612847191),(1320,7637771781922016583734),(1321,132505916842195),(1322,87971601694743),(1323,1657421977235554384),(1324,909829390988296291),(1325,16711909589),(1326,1121526064889823432),(1327,14764630091),(1328,132506721845421),(1329,106115154288793),(1330,3394597262067920928797),(1331,827042477460455760500823244872),(1332,1441187618913452057),(1333,1121521666105114777),(1334,869295894964723857),(1335,132506990485703),(1336,132506990485680),(1337,74054676273597726984421512),(1338,1504253408134668358),(1339,8296332496021207130562548075782162),(1340,1974492),(1341,12550750355),(1342,136355885244596),(1343,1085481323207401670),(1344,15839420619),(1345,1802413),(1346,1851597),(1347,16376365165),(1348,1933515),(1349,6774522901905032740218755923238930),(1350,133053793386560),(1351,1933538),(1352,1288059732078338073),(1353,1974498),(1354,105563586428961),(1355,16309387445),(1356,16711909557),(1357,1950085030084952078),(1358,1089973926376145066),(1359,824246703410520199),(1360,129757674610888),(1361,53199119357155448965939336),(1362,788210208669253766),(1363,16376537261),(1364,132505044123793),(1365,11806208973588706598929),(1366,8486479672687237652682),(1367,14564368591),(1368,113262248116302),(1369,932325396946477102),(1370,133057082081482),(1371,1999021),(1372,16443416783),(1373,1121521666306441416),(1374,569517707961641409315949715604),(1375,8855504605810728960144),(1376,15168299178),(1377,136904500150472),(1378,136355616858326),(1379,1040445877025063113),(1380,1085492868817739976),(1381,11031603344631304355874),(1382,1080985420496502926),(1383,9150512881256066572303),(1384,16174891178),(1385,123616834470152191827386402),(1386,1999005),(1387,132504104665261),(1388,1445686270402904102),(1389,13556883499),(1390,1049465171377447046),(1391,1121528814205796553),(1392,927828394320977935),(1393,12322888959833724805134),(1394,13577312602188029493265),(1395,4169360520861242884110),(1396,12617969311018801094687),(1397,105563720646689),(1398,26296202859679909463449614),(1399,1504264403250921486),(1400,7600923311624432263215),(1401,34155991790799201449361446),(1402,7600923336362504347663),(1403,8929021365024385925136),(1404,133054732910670),(1405,1933405),(1406,893021),(1407,8412584591307564245127),(1408,68915892971992665942253714),(1409,837768498281513018),(1410,788217906391597191),(1411,788217906391621767),(1412,8412526042313250930856),(1413,102816149790890),(1414,810742502202261534),(1415,16644980909),(1416,136355684122804),(1417,864790096045736000),(1418,788217356233130129),(1419,972895730300797075),(1420,815247750492995727),(1421,105565397917760),(1422,125906967576609),(1423,8929156479064548163719),(1424,1094480267869478976),(1425,87421443252359),(1426,1117025760575856811),(1427,65289410570967669760229511),(1428,15168135341),(1429,15168037037),(1430,102816753819818),(1431,131955220422673),(1432,837755296490463257),(1433,13893156879),(1434,4464621029224211488785),(1435,16175136944),(1436,788217355763310608),(1437,9187505475537685807239),(1438,16712098028),(1439,7600878270131204579382),(1440,8486321976872633163830),(1441,869297544567840928),(1442,124258371461295),(1443,6899870501473763836039),(1444,3394592766715301666838),(1445,1121502421430042769),(1446,1099011914909589682),(1447,4464621031972453687313),(1448,55617266144289887205113992),(1449,792729753027223687),(1450,96768768532615),(1451,136902151110825),(1452,1585329197416046624),(1453,13577348635934797389872),(1454,1089984369185931345),(1455,8892141388778314014750),(1456,16712040629),(1457,1999089),(1458,39880044870635198900265773264640671774),(1459,68623707732133345900019043124610875426),(1460,13960339598),(1461,9150404799260976144438),(1462,1117024664621293736),(1463,136353804386393),(1464,117657945710681),(1465,711652312129151006),(1466,31133086873890827478319136),(1467,11208482950),(1468,7637740263871517638790),(1469,1089954680358510679),(1470,131953878524016),(1471,1855545175863590960),(1472,8117342099539577962640),(1473,8892199937224012447774),(1474,9187347845151808798750),(1475,127004197142558),(1476,31133086873890827477975062),(1477,1121528814205788361),(1478,106115020071065),(1479,1657386791521091632),(1480,1080977172481056822),(1481,7121262966551994310710),(1482,108202698242195238399959087),(1483,121508249124892),(1484,9150454355355390812312),(1485,102265185861767),(1486,129755325571232),(1487,1090001416717254861),(1488,1860114746121437222),(1489,13872496536164938293303),(1490,864776894657339417),(1491,12322934004626561294350),(1492,106115221414045),(1493,564555066033151200969620537478),(1494,1116991675178483832),(1495,1035945575932084363),(1496,12550799535),(1497,133057081778349),(1498,16175038637),(1499,136355684163757),(1500,124806650757288),(1501,8412557571359201657000),(1503,13872496542763753201720),(1504,8154420235271450837128),(1505,8929151952371149299727),(1506,18777373889420711876228171802628988962),(1507,6641625096038660710431),(1508,36574286196922773313683473),(1509,122407429003676895716900930),(1510,8855148803289835233310),(1511,8486430102296889712670),(1512,13208332681419566997542),(1513,927840490828922958),(1514,8486430115490425069607),(1515,9150512902143969075257),(1516,75264635327079107953885337),(1517,1504245711217238030),(1518,133056343523430),(1519,133053390700598),(1520,5756068778414351368225),(1521,995384038939361424),(1522,85772108693537),(1523,38219645765129442846264554911344803854),(1524,9150620988537844391975),(1525,1933469),(1526,1094476967924981783),(1527,34155548960833047976206358),(1528,12322780866295170981919),(1529,100949106358957323512569887),(1530,11437373169657520111647),(1531,106114684543121),(1532,931039112868091513011654033446),(1533,31133049944370581350899726),(1534,1360184405720948774),(1535,11806425149670160719904),(1536,2398346975798601441305),(1537,11437247068317056942099),(1538,23878056036510077672480790),(1539,1288162541985587222),(1540,106114617442449),(1541,132505111371921),(1542,1288055334098952209),(1543,7895918111459421577231),(1544,1441218405574606873),(1545,123617129618052973334986786),(1546,8117531273812396523606),(1547,114363102257297),(1548,106393368120742978433761312),(1549,927847086824210465),(1550,1040445877024596103),(1551,69823362077430136337154134),(1552,14765645971),(1553,932345739992227975),(1554,13960339591),(1555,1950089428668399654),(1556,8892294512816187367510),(1557,105565599457344),(1559,106115221414041),(1560,1026919682966642856),(1561,837755296490463263),(1562,8966081495708430155833),(1563,13892698183),(1564,7896075756693806645334),(1565,1445717608162000928),(1566,1974429),(1567,1117025762857664601),(1568,1067478468093370536),(1569,133055269781590),(1570,931005871798895159290219675704),(1571,886401642303803698614343491631),(1572,16712098012),(1573,136351925076083),(1574,1080963428250927248),(1575,193529884835872),(1576,235861082505248),(1577,7600896314764337471503),(1578,157232243384342),(1579,7489887044116827856913),(1580,1017906985616687238),(1581,1117025763260530868),(1582,105563317084191),(1583,86871619674145),(1584,102264246001680),(1585,85772107784223),(1586,86871888822305),(1587,133053390389264),(1588,8855473044873370263623),(1589,133057014612080),(1590,932342440450465934),(1591,1117005967486820430),(1592,133053390503966),(1593,1026923531458674856),(1594,1116994972370542650),(1595,1117010367815032890),(1596,106114483216529),(1597,963853892805378081),(1598,810742502202146832),(1599,6641602578040793268257),(1600,86871620321313),(1601,927827295346475041),(1602,1080949682677350433),(1603,614090803521155593102628077624),(1604,1089992070196510798),(1605,73147133322625620112515186),(1606,1508772401461723168),(1607,124258371461259),(1608,102264782872600),(1609,4169432583401271197713),(1610,1089973376486047912),(1611,136355683713144),(1612,133053390454808),(1613,869290946692645017),(1614,6789226075724599992455),(1615,8929215034653381017714),(1616,132504104591520),(1617,105565600014400),(1618,8855473062466562695215),(1619,15975173134247602159645),(1620,69520134529876093897367686),(1621,1121499123767738538),(1622,127007485706375),(1623,534854175943384603354314457224),(1624,56524034381555443589898378),(1625,927847086018904097),(1626,8892195431974982647824),(1627,1121502422235340957),(1628,44131105699797614385815567),(1629,2066283055127843823638),(1630,16174882992),(1631,1080977170870444062),(1632,960678044181140015910979174434),(1634,8486322008206566809616),(1635,96720965439677298989531168),(1636,8855473083357954695207),(1637,195611453197918226425913270297),(1638,1080949679992610849),(1639,819741997962543137),(1640,1094480824873902252),(1641,10588940040805330313248),(1642,96768432914478),(1643,12618036865013211848726),(1644,75264044855604722401665196),(1645,10551893412126692392977),(1646,716156463458951214),(1647,176473763995662),(1648,160950038533970314825782403086),(1649,1855545174051389472),(1650,3894658446553275118810354003574920),(1651,12322785372643577421855),(1652,82211124914145817679478792),(1653,1292595220764508174),(1654,4169324484366434697248),(1655,8929156473015153606672),(1656,238046415151118),(1657,297137347494716231541116469282),(1659,8928940288138948984946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b45ae84a11401 0x2e6c278817b0e52 0xe0426083cb130a 0xb401883fb0106) (w 0x1c422284c093f7 0x20c38581570ec6 0x2fc53c8434888b 0xfec0338445053e)) (q (w 0x2a74620824b000e 0xdfc2ef85a30b72 0x27ec0a685e1102a 0x9c23b8381129e) (w 0x92e1fd83a1005a 0x220439780810f49 0x55c26087630796 0x261425444358106))) (q (q (w 0x1f8421a84c10796 0xcc01683810496 0x226a125c3fb0742 0x20c2a083a18442) (w 0x1b1a21ac5450796 0x10d42af844599e2 0x23ea21ac4010106 0x16d440e44a98836)) (q (w 0x26162eb863691f7 0x1d8a4fdc4a109b5 0xee44ea4a3f8316 0x9e441843b9877e) (w 0x293e0fc88809063 0x2ef632480990395 0x5ca43cc8790801 0x10cc1364c2d80ca)))) (q (q (q (w 0x1e5665a879484db 0x187a65ac52d0ec9 0x54422a4cc39532 0xffc47f8a2499eb) (w 0x2eaa67cc4c10796 0x2a725d5c00f0016 0x99c02b4cfb965a 0xf9e1f386b299fb)) (q (w 0x1bca359c88100ad 0x101267fc4c10796 0x1a0c33b847f14be 0x27d408186110c26) (w 0x8962a482249a03 0x296a5c5cb8b14b9 0x15245c54a5b91d2 0x13d42d485ab0dd2))) (q (q (w 0x7842aa8aa09717 0x23cc6394d038856 0x31cc2d38c9498e7 0x238a681cb8b1a06) (w 0x774213859f0856 0x238a681cb8b1a06 0x10ac68181e30b42 0x15245504b8b9716)) (q (w 0x8963fa82249a07 0x18c2682c2210689 0x1e645ea825518a2 0x5843e18cb30462) (w 0x2b7c2ea82690826 0x1fec1108379197a 0x1fd42d3897d044a 0x2e2c2d6898b0a92))))) (q (q (q (q (w 0x12f42a142258b52 0x3cc0c484368f33 0x1fd62d584d6886f 0x1f5256fc1891801) (w 0xa142af4b8b97ae 0x1a8e11586a29803 0x23c2628c08102e5 0x10bc2b64d078a8a)) (q (w 0x30d62d98c349a13 0x342e2db85a911cd 0x7d42838a610c3d 0x141e1188c2904c2) (w 0x2c8c09f814f1151 0x34360cd87d694c3 0x62c39e81410eb1 0xd941938721032a))) (q (q (w 0xd9a687c22302fa 0x28c4687861f053e 0x34366868d0f82fa 0x6443908a610eb1) (w 0x1f5c686873d033e 0x6a530cd0f0446 0x1cf43ac814114c6 0x66463d818f0fae)) (q (w 0x298653087010342 0x22b601e81111159 0x5ba531c14d0445 0x149c2b748499092) (w 0xd742ac84de8a4f 0x212c32786910b92 0x2c2a2acc611106a 0x72263dc229050e)))) (q (q (q (w 0x20d45154d0d82b2 0x98c01582609a1f 0x344613b84368057 0x188e0a78b230c45) (w 0xae2689c1570035 0x18ec02582f1039e 0x9dc445864f0c52 0xf5c2b88958839f)) (q (w 0x7c3138639039e 0x95417a822101f2 0x222c32786290c76 0x13ec53087e70efa) (w 0x9dc04087f103da 0x26442348abc839f 0x25c4535882f0852 0x20041e983d716d2))) (q (q (w 0x7b4688872109f6 0xce43eb81cf11ce 0x1fc460780690f62 0x1e6c68987590102) (w 0x31b41b146278036 0xd9404087f100d2 0x344c3ac8c0f0c4e 0x5bc3ac46278f36)) (q (w 0x1c842fc862314c2 0x231c12c83070c62 0x298400d87d704ee 0x17e63cd87b103da) (w 0x6d402486f517cd 0x29842fc8365035a 0x188e313879b09f6 0x18cc10683b5006d)))))) (q (q (q (q (q (w 0x18c4300842519d2 0x199201bc27904b2 0x4a422e80370bfa 0x18cc26e8017076a) (w 0x10946718ce913a2 0x180453087e70ffe 0x9643148631115e 0x1e6c0f6870104f2)) (q (w 0xed422e886e802f 0x157c26e80a9041a 0x338c67489d10c66 0x18c44578601084a) (w 0x9e412c86290d7a 0x5c17a82f7059a 0x9e412c862d116e 0x7b431386230e02))) (q (q (w 0x29843f3877d0ffe 0x2a7200bc79b0f62 0x9e41b18c4d0742 0x155c5308701181e) (w 0x16bc68987590f36 0xde00b88030036 0x2dc424f823d0a41 0x1b42af856103d2)) (q (w 0x20420d8c05058a 0x184c5b489190fe2 0x2bc30f82cb02da 0x9a414f82990172) (w 0x1c84530877d06c6 0x6d40248365036a 0x1e6c3d8803706ca 0xde6898759002e)))) (q (q (q (w 0x2a653084c316b1 0x239c094ccdf1115 0x344c3ac8a610b52 0x200c3cd80370fae) (w 0xe7460a420d802e 0x56c1dac97107ae 0x83403480810fe2 0x6c68987590f36)) (q (w 0x2b1a106c0171006 0x2a43f883d70852 0x200434d84cb11d2 0x1964685888a893f) (w 0x200c530820d093e 0x1e6c01b87d7002e 0x83621284dc802f 0x1a6c38085218986))) (q (q (w 0x1d6400b8c0f19e2 0x18063cd8a611a26 0x1b1c3008425135d 0x5c3808c0f19e2) (w 0x1d6401b87d704ee 0x5e3cd8a611a26 0x9dc380842519d9 0x29843cd801705fe)) (q (w 0xf5c4bb87f0806f 0x127c2f084d70a8a 0x195448c86590b5e 0x1e6c00b82ff1116) (w 0x127e01b837914c2 0xce43d881cf0bf1 0x5c17f83530036 0x298409441cf8f36))))) (q (q (q (q (w 0x17e61ce88a88253 0x1a404083b50fe1 0x127c474815b0252 0x5c17f879b1002) (w 0x344c3ac81cf1006 0x28c201bc01b006e 0x33ea094c8a5036a 0x109431941cf964a)) (q (w 0x1c04607851704f2 0x4a619881291012 0x7b409480491975 0x1ec453085af1006) (w 0x1f5c00b82ff0f36 0x4a60b5801b006e 0x25c42dd81590bf1 0x1a404087f102b6))) (q (q (w 0x25221dac79b0036 0x5c42bb86111096 0x298440483b5022a 0x4a440382ff0f62) (w 0x5ac0248721002e 0xca41168862876b 0x33ec40083b5065e 0xdc3eb80170252)) (q (w 0x73c45243b58036 0x4a41da8331064e 0x6c01b87d7002e 0x5c6898758802f) (w 0x93c59e8cfa802f 0xb3c2f640378492 0x171436d865906b2 0x4a6141827d09ca)))) (q (q (q (w 0x4a427f896d16b5 0x195428b88331232 0x8c4663894f0c9e 0x200c17882f50196) (w 0x1ffc3be8a610672 0x4a61188cc68197 0x32c31d81cf8c9e 0x106c26f40cb94c2)) (q (w 0x16bc61a80ca876b 0x6c00b87b1100e 0xf5447840cb8fae 0x262c29f449f8a9e) (w 0x83c25e8cc289cb 0x262c2a1888104c6 0x2bba2fcc01b0462 0x150c1e585f900d2))) (q (q (w 0x8c427285511316 0x6c37588e7002e 0x8c44c58ac08bf3 0x17e43f8801b002e) (w 0xde455d45f991ce 0xf5c1e8880109ae 0x1ae441346018ae2 0x281c2b0824315a6)) (q (w 0x106c26f81050762 0x131426386010fe2 0x1f9c3be87ff0986 0x1af4180830914c2) (w 0xc1c06585f90d22 0x306447387d70f62 0x17e4348801714c2 0x24ba065ca630e7a))))))) (q (q (q (q (q (q (w 0x41631d82f10462 0x1f5c0658a61039d 0x1ec4082801b002e 0x32e065801b002e) (w 0x3342082c1fd0c91 0x32c00b81cf98f6 0x307c13345f98036 0x22a2300c15302ee)) (q (w 0x29ec44081fd02b6 0x1a4410646238462 0x2984034816f106a 0x180431187590986) (w 0x2c2c149870114f6 0x180611883451872 0x266430089630f31 0x8c42fc8345153a))) (q (q (w 0x32e00d80170196 0x107c2af85450bb9 0x192430987f11232 0x1543ac88a902de) (w 0x29ec38089ef1632 0x9a414682930c3e 0x220463d826100d2 0x6c00b8a610462)) (q (w 0x32aa2fcc0cb03ce 0x5c00d82311532 0x262c11887988c03 0x180600d80170c02) (w 0x2984049820d0e01 0x188c05487f08c47 0x32c0f388810986 0x239c0948657115e)))) (q (q (q (w 0x5c2fc87d70c02 0xaaa054c01b14c2 0x22a40ed81df0c56 0x155c53d8a9d00aa) (w 0x8c413088810bf2 0x5c06581e70036 0x16045438b5a8c47 0x2a431185af1006)) (q (w 0x79c118826104d2 0x195448c88090196 0x1f5c30088e70252 0x6c53080170bf2) (w 0x200c2d786228153 0x2a429f854516b6 0x239c09486551232 0x98413486011012))) (q (q (w 0x79c2fc87d70462 0x298400d80170196 0x2a64f785dc802f 0x2c42065c23112f9) (w 0x144420845f98c1a 0x826104851e8c03 0x5c40280cb0035 0x8c42a480a88a3f)) (q (w 0x147c4b185070c47 0x141e00b88050036 0x152400d80a91539 0x32f228fc017100a) (w 0x189e5508161054e 0x15a41348515109d 0x239c31386398ada 0x298430f85a11012))))) (q (q (q (q (w 0x11c42c887d71002 0x20142a485dd0bc2 0x16a45884627802e 0x189c4b181db0a92) (w 0x8b400b88050a0e 0x1d62283c01b0a3e 0x109c3f881571172 0x147e261880114c2)) (q (w 0x1c0428f85050ad1 0x17e42388363054a 0x141c27c85e10bba 0x5c402801b0a92) (w 0x2a4c402450792c6 0x2f62283c507002e 0x16845b083f70ac6 0x2ff44be451f9532))) (q (q (w 0x15243064563803a 0xa842f283628ad3 0x179630f8017100a 0x155414d85af1225) (w 0x201427c850703b2 0x3fc2f2461f802e 0x141c00b88050c3e 0x16746148bb081ff)) (q (w 0x201400d850716c6 0x17f44da401b802e 0x1c0445982b28bcb 0x18e4261841302c2) (w 0x15244008a610bc2 0x16642cd880911ce 0x5c40287b10b22 0x1e6c07f87d70a0e)))) (q (q (q (w 0x2d8c402401b8036 0x1d3a00bc01b002e 0x1eda00dc6f7031e 0x27b207fc7bd12f6) (w 0x165a283c64f0da2 0x1b3423c845b0aea 0xd9410b8c308b2f 0xc44b8459986ce)) (q (w 0x159c10a8b6c8b37 0x166a2b3c5a90a26 0x175448245fd8142 0x2644340843f08f2) (w 0x1ed43d58aab0c9e 0x1634174461f802e 0x130467a80eb0b06 0x2bfc1af89dd123a))) (q (q (w 0x1bdc30f82950356 0x1ccc1c0839b0172 0x50c4b88b69105e 0x220413487a907ae) (w 0x5ec00487b504ca 0x25c22c6c0a10bfa 0x1636050858d0066 0x2844ad851104cd)) (q (w 0x14462c680a112e2 0x144411981510ed9 0x142456e45118b1a 0x7ce14881f28a13) (w 0x1ea22c6c5d50f51 0x27222fec5d502ae 0x544583876d16ee 0x1ccc0ca87168c3f)))))) (q (q (q (q (q (w 0x5f40a1861f0c4f 0x16c42d388eb13d2 0x1eec2d787b7070e 0x17f44a885110f5e) (w 0x1ee414b801c8c3f 0x104c20e841b0dee 0x187e28887af0c3e 0x15bc28381e71741)) (q (w 0xa5c38b87ab04ca 0x1ee40be81a9035a 0x107420d817b0dee 0x1ef412984131156) (w 0xe1c2d885a711d6 0x1ebc3dd85af0f6e 0x3bc2fe89510a22 0x329c34d45078c3e))) (q (q (w 0x137c3d583e70e66 0x5ec0be81ad034a 0x169c475808f162a 0x1ea42fe87bb0b62) (w 0x141c30f80ef02ae 0xdcc2218a8a8d9b 0x1bac3408b6708f2 0x110e1c384df0d22)) (q (w 0x5ec399809b05a9 0x1bdc221817d0332 0x187c07785070d9a 0x16bc2d387b711d6) (w 0x17f43dd89510b62 0x1dac3d685110f5e 0x9ec1408cc08a0f 0x1aea13dc35b06b2)))) (q (q (q (w 0xa060fc8a7b02b6 0x7e4140822f1249 0xa0402a82668503 0xbe417e422f845e) (w 0xbf62d680b085f3 0x1d843fc818d17f5 0x1a404d809f0796 0x206c44082310a86)) (q (w 0x23bc147870912c6 0x984127853e8a23 0x201428888110452 0x16cc2db89630b72) (w 0xafc35d82bb0502 0xbe417e87df045e 0xd62117c2310502 0x15465842819072))) (q (q (w 0x8bc1a282fb04ce 0xc243df422f8462 0x20c4fa42bf8fa2 0x177217cc7bb0ec6) (w 0x15c45db42fb8b0a 0x17f613b82548a23 0x1c321cbc3970a25 0x7d230fc6ed061a)) (q (w 0x14dc1a246cd8522 0x162e2c0858b0bba 0x11f423f84570891 0xd6c19e88828e43) (w 0x201a39ec65911c2 0xd1c0e8477d8b6a 0xd1e081877c83a3 0xf6e1ed82330a85))))) (q (q (q (q (w 0x10ae2158ac9084d 0x226c19e8cdf06b5 0x14403347998102 0x19ac02383ce80a3) (w 0x3461eb80d0808f 0x226c0b7833d19a5 0x25a4385479b84ee 0x1ec604080710f4a)) (q (w 0x316a3ffc8790abd 0x16ac09c813305c6 0x39a171c113007e 0x12844a740e788ee) (w 0x1fea400c083140a 0x2004209841b13aa 0xe54171872901ce 0x205423b844b06fe))) (q (q (w 0xfbc2a488210a9e 0x26a42da895881cf 0x177c26784c1136e 0x26a42ef42e3899e) (w 0x133c4db84c11003 0x20e645d84109023 0x2172427c03f026d 0x156c39486c701e6)) (q (w 0x20e43fd841b109e 0x177c2d286b505ca 0x59424385ab12a2 0x15142a4882101ce) (w 0x258c4f1853d072a 0x50c3b183ef0106 0x2a0c23b89b70d42 0x133c26088110896)))) (q (q (q (w 0x39e40885b505c6 0x1ec44b48bdb0e15 0xbcc19d8adf0fc2 0x7b445b86770f4a) (w 0x5b465d86110c26 0x92a0b2c0f3061a 0x1ca4089848b072a 0x24ec4a7895102ca)) (q (w 0x50c25f87630b6a 0xf2c26783ef0106 0x1fec1ea87cf08ee 0x1a820b2c0e707ae) (w 0x20820b2c165028e 0x33e2125c41b187a 0x16b440e87bb070e 0x1eea171c0830b52))) (q (q (w 0x40c133881d03f6 0x28045028539070e 0x1e941718c3f0bc2 0x92c37980690102) (w 0x1fec1e584cf0106 0x2082125c80707ae 0x92c3b142e394f2 0x39c0b28143097e)) (q (w 0x106c53c87cc81cf 0x13a426b4165899e 0x92e1bd83d5150a 0x1f0c1f7cab90bbd) (w 0x1f24125837f02ca 0xfbc1bf4165899e 0x1ec626787c90496 0x204600e821b1141)))))))) (q (q (q (q (q (q (q (w 0x326463a831710b5 0x6441b387be9073 0x15c6298cff02fa 0x33f2437c7c31496) (w 0x83c3ff80690102 0xf2c29c886f04d2 0x264464a87cd18e2 0x15142a48143028e)) (q (w 0x177c2f084670b46 0xdfc0b287b10f86 0x1f242678a830496 0x4da0b2c0e70baa) (w 0x16ac22a80db01ae 0xddc0228a6b0666 0x20e464b40d786f2 0x319c07781ae88cf))) (q (q (w 0x4da0d7c4eb140a 0x168e2468c3f0226 0x213c1eb83bf1425 0x28140d780ef0f86) (w 0x30943e141af807e 0x168c0d784130836 0x31c40c888bd007e 0x2e343df41af8286)) (q (w 0x17542a487cd035e 0xb9c1728beb01ce 0x6be0b283790b4a 0x3cc5b482c50f85) (w 0x1ea402b80b5015a 0x62c058896906c2 0x2d61eb882e815b 0x5bc3e183bf80d2)))) (q (q (q (w 0xc5c23385590836 0x5a405687bf08cf 0x325c2678a831702 0x2b664c818b18ea) (w 0x62c63a8467192d 0x119e0a18c711932 0x1ea4633830d1791 0x119c3df80b10366)) (q (w 0x1f3463a818b015a 0x164407385d50a92 0x50c63882e5192e 0xde45f585a505ce) (w 0x2b60d78c9902ca 0x28341c385a90f95 0x1fd2058c5ab1886 0x2c20d7c37907ae))) (q (q (w 0x17542a487cd0836 0x133c0d787c31932 0x17545f58165015a 0x50c63840b181ce) (w 0x6443df40b18162 0x31c41c389eb19f2 0x50c3e587a91886 0xccc2d485ad0b56)) (q (w 0x1f0c20d80b101ae 0x2b42d08c95035e 0x133c0b28a830f92 0x17545f585490f9a) (w 0xb82056cad501ce 0x1a6a058c5dd00b2 0x35e0408b5919e2 0x341a073c0a105f1))))) (q (q (q (q (w 0x19ec21a41658796 0x6be041808119e2 0x8c4131820f1101 0xbe6184897485cf) (w 0xb1a21ac6b50ac1 0x2c402c8549189a 0x9dc1d0834480b3 0xeac2f280188163)) (q (w 0x100c05584dd09be 0x1bac2ff88af04b2 0x193c32a86570c52 0x15fc3734019883a) (w 0x2e405d40ab8aee 0x1abc36d8bf88177 0x30e0da80c28757 0x119e081806513e9))) (q (q (w 0x984145c28b0dbd 0x1c922d1c2bb0d4e 0x1d822f2c75f0316 0x2bc43fc45ff8c06) (w 0x1b2447f8bf08c07 0x1b9e040875e8d4f 0xda23d8c2310a7d 0xebc67943698356)) (q (w 0x1f2607b847c875f 0x3640bd47f5892a 0x12f44cc48398142 0x11444cb486f868a) (w 0x22a6249895090f3 0x136a455c1df1539 0x22ee26188b38926 0x217a473c15b0d41)))) (q (q (q (w 0x29cc2ee485f8926 0x2c2477c5f91622 0x56447348ff8102 0x249656c888a91cf) (w 0x15ba497c37914b5 0x204678493b852e 0x25a61c38d0092b3 0x1dde14287771455)) (q (w 0x88a4b6c4f71881 0x60437d49758b62 0x1cde0cb87370ea6 0x24ba4cbc12718b9) (w 0xfdc5cf437d86fa 0x24be2d68caa87ef 0x22e227ac4f50a65 0x60c6704533831e))) (q (q (w 0x82627682089173 0x1102112c4f90449 0x107c3bb444186de 0x35e0c880d68eef) (w 0x33fa00cc0730031 0x8c413149a991d2 0xc862de832093db 0x147a3bbc18d0eed)) (q (w 0x66400c451f8656 0xcb4193800a8033 0x298e040805694b7 0xb42539c5af17d1) (w 0x118451346638cc6 0x136c26f83a707c6 0x212c45784790b8e 0x193c32986570d02)))))) (q (q (q (q (q (w 0x145c4aa43a78926 0x2d32513c1ed07c7 0x215a543c5df0b16 0x14e42604a8b8926) (w 0x2ae667581709543 0x8224c3c9870e9d 0x40c66b4abb84d6 0x4e60dd8138958f)) (q (w 0x2b2613a806f1135 0x2b565c681b10b31 0x103256cc30d10ad 0x2b8a1d2c82f074a) (w 0x1d922fac3870bea 0x266436f49fb93f6 0x1c6418b87d08dbf 0x2b7e0d888e495bb))) (q (q (w 0x1d92578c22b0055 0xafc3d44aff930e 0x1f7c1848822857f 0x26ec1b14b198f72) (w 0xc5c42c49bb8bc2 0x1bc41868b34964b 0x1d3c3b287110ec2 0x2d943b24b4d8ebe)) (q (w 0x26f444d4b658ebe 0x1ff4637823696ef 0x2e063fb87f90e3e 0x2e7e3b080810ff1) (w 0xa2a5d0c30d1305 0x2ef4133428b8522 0x14f44b68542977b 0x100c354890a92db)))) (q (q (q (w 0x5540a887748d53 0x28425f840c9793 0xf5c417899097b3 0x178a5f3c0a10fb6) (w 0xf441f9853d0b0e 0x11344b143f3887a 0xfcc2b284270a7a 0xe7401982650172)) (q (w 0x2f6441784110736 0x2f245f384bf0976 0x2f221f9c0a10fb6 0x2841f9817b0b36) (w 0x159663487f887e7 0x161e3db81030ebd 0x29ac23e80f71931 0x20ac6354bd9891a))) (q (q (w 0x2f6436e86850cee 0xf2c5ef898b150a 0x5c1eb8af9070e 0x16a45ee85ad0b56) (w 0x7740f08c9497cf 0x1a441da41dd83c6 0x20840418bd90d02 0x20b426b41e38baa)) (q (w 0x16ac2d48aaf155a 0x1efa556c1dd17ce 0x3dc50889e90ed2 0x1f345358c990836) (w 0x2f7c54285cf091a 0x5c1c3853d0a92 0x16a45ee85ad0b56 0x2f9c4c58aad15f2))))) (q (q (q (q (w 0x2be41c381e303ba 0x5c29e8549155a 0x2f9c5428bdd17be 0x16a42d6898b0b56) (w 0x2b20f1c48d03ba 0x133412545cf8296 0x2ab60818a049423 0x66c64c8a0f0f7d)) (q (w 0x20c2ea8735032a 0x2be25ecc5cf02fa 0xf041dd89a513aa 0x15fc23d43c18a2a) (w 0x2f9e62187cf046a 0xad419d8a690fc1 0x191434082f317ce 0x275c34d86910cb2))) (q (q (w 0xca41958c9901ee 0x31ac1e085d305fe 0x17745b184c30a8a 0x16840ee85df11c6) (w 0x310c0f185ad17be 0x2b0a195cbd90b56 0x14fa1e0ca1103ba 0x32542a885cb113e)) (q (w 0xf04294852f12c6 0x3dc5a443c18656 0x262c25e896c8a53 0xcac64a85510bc2) (w 0x2be41e58a408a5f 0x17540c945cb87ae 0x177a0c9c5cf0106 0x15fc48445cd8b9a)))) (q (q (q (w 0x1a0453482f308f6 0x1a6c34886590c8a 0x310c07b849513ae 0x64c2e684c30b56) (w 0xccc1978c99151a 0x16b45ef85cf05fe 0x11406941938a5e 0x14a45ac8c9902fa)) (q (w 0x1bac20d83870d22 0x14f41eb85cb15f2 0xcbe2e784c30bb2 0x289409b817518e1) (w 0x114069847502fa 0x172c33d86170b9e 0x28441bf832f09ae 0x16b45ef898b03ba))) (q (q (w 0x174c2cf832b0a5e 0x16ac62185a917ba 0x78c63583c10326 0x1143fa8c98808b) (w 0x2be433a83870d06 0xcbc26b83d70b96 0x167c5ee8c4306fe 0x174c2d4898b0b56)) (q (w 0x14bc2d68bdf0326 0x78c0ee8c6b0782 0x17a022c32b1422 0x139461882490522) (w 0x152452e8a711316 0x774508832b008a 0x1edc07b8724808b 0x1f52069c66f08f6))))))) (q (q (q (q (q (q (w 0x1f320bac7df0836 0x840bd41938836 0x2baa0eec17d0216 0x285a0f1c17d1936) (w 0xa461ff83df06da 0xd62022c5a70089 0x2cfc2c3432b874e 0x2f3c23d847915d2)) (q (w 0x2d6c3fe432f88f2 0xcce2af841b0fee 0xe9e1da88ed0cdd 0x25d2120c3ad0481) (w 0x78c64043ad8926 0xf0628b898c83c7 0x11d60398279138d 0x13962d885a50bb9))) (q (q (w 0x302294c18306b9 0xa84293405180a2 0x149e17e89cc8183 0x157a297c41f1801) (w 0x90426d458784ee 0x1a441ad835909ba 0x183c41a860b0c9e 0x68438642418696)) (q (w 0x3f607e8c028b3f 0x1a0431d857908f5 0x172e1d885468b4b 0xec41d9887d0ac1) (w 0x162626885888767 0x1736387819b0e35 0x1b142ef88af0a41 0x145c5df855b0b22)))) (q (q (q (w 0xee41bf4521884a 0x18f43df460f955e 0x22843ef463b80d2 0x128428e84de8c7b) (w 0xad431d451d932e 0x185c322889d05ea 0x26dc55942b581e6 0x224c1eb8b690df6)) (q (w 0x145428e87df02ea 0x136c2e484130986 0xad434d86db09be 0x1eac3f184a104a6) (w 0xad638d899707ce 0x15dc5b480690229 0x172428a88a102ea 0x265c25086db1292))) (q (q (w 0x128426f885d0826 0xb4228ec0f3132e 0xbcc4a48945003e 0x1914425889d01e2) (w 0x147434d86930c2e 0x265c07982b500ae 0x1c6c25087730fa6 0x7e1f387ab0fc6)) (q (w 0xa9a078c4e90a85 0x1f8a153c01d1022 0x147645982b58b4e 0x2a5231dc15110d9) (w 0x1a4426e870f8286 0x1a459084030dd6 0x21b637d841d0986 0x21b643680891791))))) (q (q (q (q (w 0x1f7243ec5b30f55 0x32345ed489f8b5e 0x1f5c1e58a95083a 0x227a471c7e30df6) (w 0x1f7c4de841f0782 0x21b447184c1110a 0x11402b86fb0fc6 0x55c0a1809b0112)) (q (w 0x18ec2d887d71792 0xc113463b80d2 0x17b62f585ed0c4a 0x104c436c48d13e5) (w 0x1134657488593aa 0x130c0a688750376 0x1f8c38d84dd008a 0x20d424984950d22))) (q (q (w 0x16c43eb816f13e6 0x2344ea8413110a 0x84014800900d2 0x6ee016863b0ea6) (w 0x2b8c442c5b10fad 0x238e0b786130cee 0x147626084c30a39 0x147421f846710f9)) (q (w 0x22c02b8bf30796 0x1a44471841d0df6 0x5bc30988350cee 0x1f5c31d875300d2) (w 0x16c448387d50fba 0x5ca0ddc1bb0b5e 0x147623e86890c2e 0x124c28e810310f9)))) (q (q (q (w 0x23448387d7056a 0x16bc2d8875315d6 0x6ee0dd863b00d2 0x1dd215ac31b1625) (w 0x14760dd8055028e 0x11426188b30fc5 0xf2c34889b710fb 0x15ec0b7872f106a)) (q (w 0x1d4c03487d5120e 0x1cbe3ba84fb08ee 0x5bc41a869110f9 0x56439788750af6) (w 0x147402a877508a6 0x18ec3a981bb00d2 0x18f20ddc885113e 0x2baa229c5150a2e))) (q (q (w 0x170a28eca950286 0x1524316884b1346 0x15cc2e145638ac6 0x281a2b9c84b1382) (w 0x18b435f856b12de 0x158c3ef81570ae6 0x1f8c2748a8d08a6 0x7b42d887e10b56)) (q (w 0x16e43d585b50fba 0x55c2b544538faa 0x156c2a2853f0442 0x16d43ee81ed09d2) (w 0x16c454685b90f56 0x170e0ab8af48ac7 0x1f7c4be822104b6 0x15cc31686bf0ac6)))))) (q (q (q (q (q (w 0x7b42d587e309d2 0x16e43d585b50fba 0x1f8454684530826 0x170c45a45638b62) (w 0x88429e82690796 0x1f7c4be8549166e 0x2a342b185150a2e 0x1f742d587e309d2)) (q (w 0x104c3ea85b10b6a 0x22242ad445388a6 0x88428b841b0ad6 0x17842a187df0a8a) (w 0x122c25d84bf14f2 0x114c0168029091a 0x1f8c27487d5014e 0x1f740f682530b56))) (q (q (w 0x1542dc87ab0b6a 0x23439b8b76814f 0x14f43ba82210a92 0xf5c0ac814d0a86) (w 0x1d4c0348a8d09d2 0x29e05380550b62 0x1f6c1eb89a112e1 0x1bac57740a7814e)) (q (w 0x1f7c28b8a070d7a 0x13a429f897d0a8a 0x16d43ee85ab0fc6 0x424540848a8ac7) (w 0x19e42028381003e 0x88429c825b0c62 0x7b41e583dd0ac6 0x1f84229848d0faa)))) (q (q (q (w 0x1f7457a85ab0ea6 0x29c2dc87ab0b6a 0x1af4503401f8b62 0x96c3ef86290a2e) (w 0x14f411085450a92 0x1f5457a801f0a86 0x16ac3f184e9014e 0x1eac2da87dd03da)) (q (w 0x55c546401f8b72 0x7e00f85b1014f 0x42629e89b30a85 0xbf43ba808d12e1) (w 0x158e0468b6888a7 0x154409b80410569 0x183c4c8853d08d2 0x1c6c17e87db06fe))) (q (q (w 0x158c2098407141a 0x2344b187d707a6 0xe4c013803105fa 0x1dd42298381073a) (w 0x29c3a9404185fa 0xfaa020c2fd0082 0x29e17e817d0232 0x10215ac4d310e9)) (q (w 0xad45cd40418b66 0x328a15ac379089a 0x27c527437985fa 0x95c2a489bc880f) (w 0x258c29e85430442 0x5bc309862f0b6e 0x55c39b875300de 0x15c1eb85b3029a))))) (q (q (q (q (w 0xde437d8775080e 0x33c2020c2fd0082 0x3ec0f5437980de 0x238430b85fd02da) (w 0x1b1c03a834f06a2 0x20a42af80b10dca 0x1c04377870711b6 0x151402b87030dfa)) (q (w 0x150c11083431592 0x104c02b89630a7a 0xf5c0a681971426 0x7ae05a843c832f) (w 0x10ac3b0810900d2 0x13dc0cb86f104ea 0x16dc4b18a850a7a 0x15c1eb8a130826))) (q (q (w 0x16cc02082fd080e 0x23a41f7419782ae 0x258c29e84f7074a 0x16cc1eb85b7016a) (w 0x118c09943ef811a 0x114e0dc824c880f 0x65a231c8d10dbd 0x65e004800707de)) (q (w 0xbf40be811915d5 0x13de249847887df 0x154640186d3103d 0x254a2b1ca050ec5) (w 0xc6c5a8456b8052 0x4cc23580ba8637 0x18405e842901d2 0xe4c25940619546)))) (q (q (q (w 0x22b4257803501d2 0xc6c030800b03ee 0x16e408c857b163a 0x5f41f7808d0072) (w 0x18608885ad05fa 0x10aa05dc469080d 0x2f61eb8a1309e6 0x15a074c27708c9)) (q (w 0x158407482691846 0x46626f86951232 0x2f72030c061014d 0x30fc08c85170b6e) (w 0x16b464b80bd18d6 0x16e403082fd151a 0x18661284130b66 0x18603085b9032d))) (q (q (w 0x34342a181590399 0x1841eb815b014f 0x4662db8320817b 0x2f40228061192e) (w 0x73456040618b66 0x7de3408478817b 0x32a205ec1c90179 0x1b0a1c9c0070132)) (q (w 0x76c43243ef82aa 0xf1c10f8534880f 0x12be5238222843f 0x1122259c4c31375) (w 0x33c168c2d10cfa 0x191407b8a4705e6 0x33e34886810d36 0xbf409783271445))))))))) (q (q (q (q (q (q (q (q (w 0x15ce2748a9289e7 0x14f42a284450ab5 0x1af45174445884a 0x28d4375849d0936) (w 0xf5c3fd8aef15ce 0x1fb421284450796 0xd92222c0831026 0x227439485c3825e)) (q (w 0x126c12185468c5b 0x156c2b084dd093a 0x1a4430989190b7e 0x264c5b445bf906a) (w 0x104c20d87fb1582 0x16fc316463b89d2 0x18ec4a880830fda 0x16d435a84450e16))) (q (q (w 0x11dc49f84e9129e 0x16ac58785731042 0x1ca418688588b7f 0x1c2c31d85bf036a) (w 0x2c3c41086b5088a 0x25442d580830ae6 0x11dc4a785b5127e 0x220c3d245bf89d2)) (q (w 0x8f432787b10c52 0xd44372835b0a8a 0xc0418285eb15a6 0x157a316c8130f12) (w 0x1fec48c83d7148a 0x1fd426f83870d2a 0x262c4a78083092a 0x16a440e85ad0f76)))) (q (q (q (w 0x28943b14495904a 0x1a0424a87290356 0x1eec4a78083106a 0x137224ac8250b5a) (w 0x125434886bd0966 0x1f841b1836504d2 0x262c04182ff0c5a 0x16a440e85ad0f76)) (q (w 0x1d1419c85d70c42 0x12564128045029a 0x1a82259c1530d41 0x1d12316c09b012a) (w 0x31341b1463b832a 0x19f62b988068c7b 0x226a35ac8b3127d 0x207236fc06f04f2))) (q (q (w 0x7b441286ef8b52 0x22dc17982f7061a 0x1eec0798a910c22 0x6d402c470185fa) (w 0x1e941b287010e52 0xb740ab8763055a 0x1d1417e80dd058e 0xc3446c4059829a)) (q (w 0xd8a380c0f31522 0x37416382dd00b2 0x6d4385405985fa 0xd1411083650dbe) (w 0x1e9402c84f30106 0x130c44186b48e07 0xd8c53c817d04d2 0x2ecc452822106ca))))) (q (q (q (q (w 0xbf43dd87a5068a 0x1a44309862f00b2 0x20943818821106a 0x6d451885c28d6b) (w 0x1cbe0c08c0c8e07 0x1e9439787030e15 0x2b5454e46b58d6a 0x205435a8745171a)) (q (w 0x2c8c25946b585fa 0x13cc1b244b3829e 0x13ce35a87630356 0x1ad62798331185d) (w 0x1b7a397c4f909e5 0x60439788211a0a 0x1d1438586b50ec6 0x1e94279843b0e06))) (q (q (w 0xb342f6405980b2 0xbdc17a826f04e6 0x204c3c48911069a 0x6060b88611116e) (w 0x118421184210cc5 0x12844a484db09be 0x16a4412830d022a 0x1a440c081ed103a)) (q (w 0x5c430888351096 0x1eec40987ed01e6 0x456394833905fa 0x4540c0c1570ec5) (w 0x45641087a500b2 0x1ca2166c9210b31 0x50431d443b8316 0x45421d876308c3)))) (q (q (q (w 0x16ea08ac0590e52 0xdfc1ce839b06fa 0x239c1e98971016a 0x1c2c3fd82fd102a) (w 0x55c3b1806f0102 0x4563d2811500d2 0x10ee3948461147d 0x602230cb7b0cf9)) (q (w 0x1a6c40386170f06 0x29e2279c4db0ae6 0x118427985ed8986 0x16421d81150e52) (w 0x2dec26f443b8f4a 0x1fec612867d0826 0x5b441a86910876 0x239c3b180f302fe))) (q (q (w 0x1eec0a6874502ae 0x45402c872905fa 0x4561528aa880b3 0x95a0bfc1510d41) (w 0x9e45a7843b95b6 0x2d8c4104461904a 0x1bac5ed83cb08c2 0x1a6c348859111c2)) (q (w 0x128418684df10b6 0x1c2c5ae8bc30e52 0xbf43dd81ad0356 0x209404187a507f6) (w 0x1502279c059008a 0x2f6c1e584611442 0x1a6c34888e10dd6 0x1c2c41284a109be)))))) (q (q (q (q (q (w 0x11861fd8bc316ba 0x170e0228b0f0b85 0x291c067c45b019d 0x1a442da8681100e) (w 0x2e841da885b103a 0xc3425080830836 0x2cdc28285ba8c77 0x208415285730cba)) (q (w 0x170c39484610c76 0x209458784f30d96 0x1eec3d28083008a 0x2d72230c05905fa) (w 0x137c41084131816 0x1a4441284a1058a 0x62c44e8835008a 0xfec17e87bb01e6))) (q (q (w 0x2d7426f44f38102 0x4bc2b98935187e 0x23ea2e1c045161e 0x2d6461f849b145e) (w 0x170c410841b076a 0x20d448c86911416 0x114412816f0c26 0x20c1fd88130fda)) (q (w 0x1d8c04084f30e52 0x11863d2805908c2 0x20945b886d513a9 0x258c4c584e90a1a) (w 0x3440eb44f38106 0x20d434884f303af 0x25c404e817e89e7 0x75c4b1850d02aa)))) (q (q (q (w 0x5fe23087fb00b2 0x1d8c07984f3180d 0xbf43dd812702fe 0x5fe23087fb00b2) (w 0x25c44ea80b306cd 0x6d40eb89630a1a 0x11843fd817f0e52 0x55435040b380b2)) (q (w 0x13ce448817f82a2 0x9e438a88e10875 0x10ac26f88210d36 0x25c44ea80690826) (w 0x258c274850d187e 0x205402283d703ae 0x1fec04180590f4a 0x166059870b08c2))) (q (q (w 0x2094059c4930ef9 0x27dc1eb8c9e88c3 0x104c2e1c7fb184a 0x198e26f83b50986) (w 0x222c32b88af09b6 0x1f8418b819f0f4a 0x327a33ec4a100b2 0x215a35ac3d7184a)) (q (w 0x208436ac5ed00a6 0x67c18b84a10cfa 0x19f602c87e10e52 0x9a42a4826d0039) (w 0x1f840cf881506ba 0x16b43dd470380b2 0x1f8438183070e5f 0x17cc310470380b2))))) (q (q (q (q (w 0x1843fd897f048a 0x2ffc189830f0f76 0x1c0c410888b1486 0x1e2426d869b0cb2) (w 0x1f840cf87a51026 0xc3e022833900b2 0x1ca41878b7b1299 0x1ad2187c67d104a)) (q (w 0x602189c7fb085e 0x7b437741819996 0xc1c0cf87a50302 0x60641280590fc2) (w 0x114261815b0626 0x209418785ad0f76 0x1d12187c7290cfa 0x55c0a687631522))) (q (q (w 0x290c32788350627 0x16b43dd830f1042 0x1e9433e8825008a 0x1643f08729033e) (w 0xc5c2508a32861f 0xc4c0224317833e 0x193c41a8317104a 0x1f840cf83071246)) (q (w 0x2072189c7a500b2 0x96440381ed0732 0x2da41c080690fea 0x1a04189841313aa) (w 0xc1c491864f0c52 0x67c3fd80610f76 0xc3c38582750e52 0xc4e3d280590fc2)))) (q (q (q (w 0xc5c41281810089 0x1e9402c87e1083a 0x107418b88250e5e 0x1e9402c87e10e16) (w 0x606394830f0626 0x1f8413b841b035d 0x26b20d7c7a500b2 0xd1c62a430f902a)) (q (w 0x258c18484610ab2 0x20c02281d7104a 0x1843dd80590fc2 0x2322189c1af0ff6) (w 0x2af440381ed05fe 0xe741cd8469103a 0xdfc18788e710ea 0xf4c4b8840d0c1e))) (q (q (w 0x9dc0c08815016a 0xf5c3d280590fc2 0x6bc3fd80610f76 0x234473430f8626) (w 0x6bc3fd8313061e 0x1d140a685ce835f 0x2dc09a41af835e 0x24f417f80e5026e)) (q (w 0x2b142a4829d0f16 0x1f84041801d1022 0x201c412849300b2 0x10bc60e86a10b6a) (w 0x3642de8181010e 0x20840438c250d42 0x20841eb8ab5035e 0xf1c4774087835e))))))) (q (q (q (q (q (q (w 0x1b742a488a109ea 0x152c2de8181102a 0x3960d7882112c6 0x25f4134822100d9) (w 0x124c23e4135803a 0x3bc09a430f870e 0x2084041896301ca 0x21c3fd8081035e)) (q (w 0x8242e240e58f4a 0xd7402982cf04d6 0x1e2418489e506b2 0x13ec04081af1042) (w 0x193c308884b01ca 0x1b2441a86911416 0x20c04387fb0f4a 0x39423680590fc2))) (q (q (w 0x1eec081893e810f 0x39427d80870b6e 0x26a42658a52810f 0x58421987fb0102) (w 0x20540438413085e 0x6bc41080830f4a 0x1a444df84c0810f 0x5bc37988350796)) (q (w 0x1fb4262898481cb 0x147c49e41359026 0x205400e8811053a 0x21c412854904da) (w 0x60440a81af1042 0xea422e8bca810f 0x100c26f84dd0c3a 0xde433d869b17b6)))) (q (q (q (w 0x204c3f6842b0ff6 0x1c2c0378083102a 0xce420987a5010e 0x22e42e78744835f) (w 0x1f8413a81af0f9e 0x21c385806f00b2 0x16d426b41af8f4a 0x258c106826d8986)) (q (w 0xf5c1bc81090d36 0x6bc4108439123a 0x1f8413a80830826 0x21c385806f00b2) (w 0x8f436f41af8f4a 0x161c1d9845d0a8e 0x9d421289d1041a 0x17b426e429d80de))) (q (q (w 0x1b1c14e8821059f 0x21c38583790d36 0x1e9402c87e10106 0x210456843138fda) (w 0x2d745b483d7184a 0x1b1c14e88210626 0x1e943f683790d36 0x5ac02c87e10106)) (q (w 0x21e0d780870e16 0x5fa0d7cbb7054d 0x21c3b181811646 0xa7600c8aaa82ff) (w 0x55c0a187cf0e8a 0x204c3f684f30ff6 0x21c3b18181024e 0x1f840bf870b04ea))))) (q (q (q (q (w 0xa72153c7a500b2 0x55c3e7429d84ea 0x204c3f687fb053a 0x1f840bf870b024e) (w 0x68c3a287a500b2 0x6040438763054e 0x1f840ab8908853b 0xc4e043876300b2)) (q (w 0x14f426e826d12c5 0x1b9432b8545115e 0x208448e831317fe 0x205414e842b07ae) (w 0x1c2c13a84130106 0x1e9402c87e102fe 0x21c3b182a70346 0x14ac0d7426d8302))) (q (q (w 0x6be53c88a111d2 0xec426480190b85 0x27441f484c308ba 0x1094372820d0ac2) (w 0x246445781af1042 0x9d41ad86550cae 0x204c3f6817f0e16 0x60409387a5102a)) (q (w 0x9b402c87e10106 0x117412285ca8033 0x8344e885870ac2 0x109413a869b0d8e) (w 0xf5c23a87fa8303 0x16b426b881d0f76 0x16ac2d4837d129a 0x248c21285c1104a)))) (q (q (q (w 0x6bc41081810cb2 0x1fb400c881504da 0x1e9402c87e10106 0x21fa14ec17f0e16) (w 0xa7438a824507d2 0x9d440987890986 0x1964491820b05a6 0x9b40d788210302)) (q (w 0x20c3f68019102a 0x1c2c3d280590fc2 0x173c484429d82fe 0x17cc3108339054f) (w 0x24642c38313848a 0x82c14e84dd0d2a 0xb4c21288130f12 0x20840c086591246))) (q (q (w 0x1fb440a826d035e 0x1e9402c87e10106 0xa7600c817f0e16 0x20c41282b31151) (w 0x1e9402c87e10e16 0x55c02242b38cb2 0x60414e8c930566 0x20543f681af1042)) (q (w 0x9b404387630106 0x1f840bf870b0032 0x148a00cc7a500b2 0x16610583b10b82) (w 0x201a043c6bd171d 0xc2424987bb0b72 0x1b1c32c835d092a 0x5fe0418afd0abe)))))) (q (q (q (q (q (w 0x1adc169820b0c31 0xfa432c882706ba 0x1c543cf869b048a 0x204c3c4817f13a2) (w 0x5fe0418285084a 0x1584169820b0625 0x196448c835d0abe 0x5fc26e869b0d2a)) (q (w 0x109404188130f12 0x2394096417f850a 0x640d58c9b06ca 0x4b40bf87e0825b) (w 0x24220c0c8210e16 0x2c5467b84b3027e 0x6409687e10302 0x4fc0a989088303))) (q (q (w 0x2b6056890882a7 0x54c350802f0c56 0x23c3f0817b01b2 0x1a820a9c0191812) (w 0x640a7862d168e 0x14543c787fa835f 0x14e42b38513138a 0xbc2dd82670a6e)) (q (w 0x18b435081210236 0xbf404188210032 0x126438a420b84d2 0x20c1058117100e) (w 0x130c134870b0e52 0x45e41088250a8a 0x45c0bd81510c59 0x24f42ef85dd0652)))) (q (q (q (w 0xd9c4728217066a 0x2b43f082fd06ca 0x6040a98019035e 0x25ac2878962815b) (w 0x2b600c80ad1392 0x24240d2817f0e15 0x45e0ab80ad1042 0x1fec0a9c63b1049)) (q (w 0x267c5248971008a 0x640c0872904ce 0x20840ab82fd0f76 0x2b40bb81170fc2) (w 0xd8c66c815282ff 0x2054050825d0ff6 0x6be17e87bb0032 0x1ca40a9c04502a5))) (q (q (w 0x2774125843c8417 0x1fec1eb8b69016a 0x6bc17e87bb0416 0x6b40bf822b0462) (w 0x1ca408b87e1015a 0x2b600c88210302 0x247c208853b0acd 0x11bc1ce81fd020a)) (q (w 0x20c5024117813e 0x109460b870a82ff 0x2094059817f0826 0x5fe08180190b52) (w 0x1fec249841b1409 0x2094041810302fe 0x1d8c410846d0b52 0x13ec49f417f815a))))) (q (q (q (q (w 0xc14613417f82fe 0x18ac3dd86c703ce 0x14643858bbb0aba 0x1fec2f587770406) (w 0x15141eb834f06a2 0x9a44738745055a 0xd143d88b450bae 0xce41188bb1029a)) (q (w 0x20544098789054e 0x2a720c0c0191656 0x8c40d7cb4510de 0xf5c4c7420385fa) (w 0xa4c03480710ff6 0x4bc1b185bf15ee 0x20942dd87010e52 0x173c022833b0e8a))) (q (q (w 0xbf43dd82030f9e 0x208454281810fc2 0x2cac40e80ad0ec6 0x2b600c817f12c6) (w 0x239a0bfc3e510fd 0xd6c3f04181800e 0x85e14b88208417 0x8ae01780291101)) (q (w 0x60411580d90d41 0xc3417a41818032 0x9a414a820a8497 0x97624c87c88417) (w 0x1d8a133c23113dd 0x6403480a102de 0xa761a3816c84db 0x117a105c20b0031)))) (q (q (q (w 0x27545ae42b3902a 0x1d1453788bf0826 0x29e426184cf11d2 0x9a414a82970fc2) (w 0x6440a85490566 0x1fec1368b688627 0x90445f84130836 0x1e2426184cf0e8a)) (q (w 0xc4c41088130fda 0x31c07043178fc2 0x1284123860502be 0x282c1da8547136a) (w 0x194432b860b115e 0xd6c3728341098a 0x173c3a28909117e 0x204c3f688950c8e))) (q (q (w 0xb2c3f083131042 0x31e19c8045104a 0x6460b87fb0836 0x201a070c3131042) (w 0x10fc22583090656 0x10a443a87bb015a 0x104c06387fb00c2 0x114412831701c2)) (q (w 0xce440a88130fda 0x24f416587e10626 0x31e13483130556 0x31c12783170bc1) (w 0x2b41ad40c784d2 0x9a441084251876 0x64147870b0fc2 0x1482063c0c70626)))))))) (q (q (q (q (q (w 0x20740b6834105da 0x4b42da8763015a 0x201c30b85fb1096 0x124c36386bf0e52) (w 0x9a438a855f169e 0x208421282fd0f76 0x15141a98af70626 0x177c2d088250bc2)) (q (w 0x31c1468287127a 0x9b456640ad8032 0x83434d86170526 0xc4c41080ad0986) (w 0x64063835315ee 0x291c18680ce81c3 0x16d439488071292 0x1fec5158763025a))) (q (q (w 0x9a42de843501c2 0x185c21282fd0f76 0x246434886810d36 0x834349884b0d2a) (w 0xc4c41080ad0986 0x64063835315ee 0x2b40228824815b 0x33bc05a40ad8672)) (q (w 0x16ec4f1830d166a 0x6402283d7104a 0x31e3dd8963103a 0x1372067c3390089) (w 0x11b2043c691010e 0xa3c49e40e18206 0x158a0afc0190512 0xda2070c16b01c2)))) (q (q (q (w 0x4bc1b44247852a 0x7e40fd8320825f 0x2754284856e83f7 0x20542b989810856) (w 0x62136c3d70032 0x1a407342ab9762 0x180413240e78032 0x1a6c30b80e70b76)) (q (w 0x20c4038c3f09be 0x39e02283d70032 0x1ca435083b710f1 0x13a4063885513c6) (w 0x205420980e70b6a 0x284400c83d71302 0x10942df80e6818f 0x271438580690ec6))) (q (q (w 0xaac0638c1716d2 0x641eb826d1042 0x4bc3b140e785fa 0x30fc0a98aad0e52) (w 0xaac20d8045161e 0xbf43dd80831042 0x4be40380e70ff6 0x1c2c3b180710889)) (q (w 0x1ca464581b50356 0x24fc0a984e90a2e 0x11423b8b0f104a 0xacc41082ab025e) (w 0xbf43dd80e70ff6 0x299c00083ce81cf 0x285c32f866b071a 0x126c2638a2f0c6e))))) (q (q (q (q (w 0x22bc26f84dd1416 0x195432b86eb1232 0x2542000c41b0c9e 0x11dc04186e10612) (w 0x27541c789e2825f 0x1841eb80c709d2 0x209409780010ff6 0x1f3c2e780450e8a)) (q (w 0x1f8404188130fda 0x645d8847701ce 0x31c1598820818f 0x1fec1d3881c818f) (w 0xc243dd80610b6e 0x20c40987ed0656 0x7ec64e8118825f 0x304418487290f76))) (q (q (w 0x46604180190dc2 0x22cc1da84c31911 0x884525426d8106 0x46415680dd0682) (w 0x9b434d86590bf6 0xacc410812f087e 0x1d143e782a70032 0x46602288250b9e)) (q (w 0x195c21f88af04d9 0x46417f83590656 0xa9c04188130fda 0x22ca08cc045104a) (w 0xd6432b88af0cc6 0x117c41081190622 0xa9c0228825187e 0x39c3f08083102a)))) (q (q (q (w 0x645d880c7100e 0x2d7420d8216818f 0x21a073c3fb0032 0x208459787fb1a1e) (w 0xa2c54e870b032e 0x9a4041881502be 0x1d8c4738345018e 0x21e00c823102ae)) (q (w 0x14cc32083df0269 0x1c2c3fd8b5d0802 0x22043158bbd00d2 0x22dc33b82f703ce) (w 0x40c51286110c26 0x11dc04382bb0f76 0x239c53d83390106 0x55c3b18345055a))) (q (w 0x640a687450462 0x131c1d48134810f 0x20c299890109d6 0x1d140ab87630672) (w 0x46606380e7029a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510953098417537408394612439253021),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(12,16241770610),(13,819742003264143393),(14,16174940336),(15,118210385412143),(21,8486322025807343861928),(27,9187320823554715820205),(32,7896138809285666750528),(34,2039994),(35,213864340357195),(36,963870386419859479),(37,91284893901607603404111910),(40,4219246330294658346999938901188744),(41,1974389),(43,1425454),(44,277330306792439746886575341625),(47,1085491767493902508),(48,1695927),(50,1292580927314640918),(54,14508844018487257410486286),(65,16241279009),(66,6457072074813548388382),(67,133053457252439),(83,111063224893574),(84,129754922918058),(85,4464630027627306311705),(86,8929021331485590110240),(88,463043376060961994285355622414),(89,1089998111537774681),(90,13893181582),(93,7859263322892843270280),(94,113809252499590),(96,1085494517749522601),(97,62871263855890825760309384),(99,16241786994),(101,132506319282351),(102,465561775529117575319551556915063255744546),(103,2039867),(104,15168299147),(105,846820506821127387566534443087),(107,4169378535259148509215),(112,599232798686460811293126557727),(114,7747992842361058353166),(115,1089968424253792335),(116,34155991723241357808361504),(120,14430060714),(122,1080972771884908625),(126,11437373171306787553299),(127,931005871429744064899861381174),(130,1040445325121503367),(132,68311761801783068609339406),(134,1117024664419754118),(138,132505044263057),(139,127007485976711),(140,1089973921811914769),(143,7896075758342134489233),(144,896316391606640786),(145,55616823422433217888854151),(148,11806758476516061282336),(150,1089977223367303282),(156,4381475898980263973644066373107848),(162,864793943396630561),(164,5756041752418271633441),(169,73146874788952970252181529),(175,1089970077749616754),(176,1085492868750647441),(177,18438295717155610491609110),(178,102816082141259),(186,1080977173152145472),(191,32946918298133546993516578),(192,133053457555570),(201,1080966170586767418),(211,1116995521724072056),(215,8929242048007761158314),(221,133603548848192),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,133603616317615),(232,1000285777286429109445917474850),(233,92918531571846),(234,86871888109601),(235,124258706997422),(238,716156462586454049),(241,788222854126764065),(242,23757471843),(245,8855378521515850072206),(247,8855274904080005603375),(249,1085463728806281351),(250,1040428282691272873),(251,1860035030454779974),(253,100617059360889),(255,1035927981531660455),(256,1035927981128999046),(257,1089995367591141551),(258,932325396946477086),(260,277330306866150144393750085666),(261,96722994878766834025725984),(262,1585329197415661585),(266,128104850071694),(268,55617118610871343442477204),(271,136355549880457),(273,14362820694),(274,16712081486),(275,1342104577746755594),(277,102816082485383),(279,1080966727188471920),(282,963872585039945786),(283,299615645461891771488432029721),(287,1085497268072161425),(288,5821299172063615601848455277051933),(291,8892199939422901493913),(293,11437526291493953937430),(294,515044717463179285298995609736),(296,130302598029450),(302,12618117929805699014681),(307,134702725243055),(312,1085495067438227601),(317,7870367244415686452791706793541649),(319,106115221397649),(320,2398346976348357255190),(325,8892357563211104788655),(328,826974172819597133426425659462),(334,86447125366971851191091231),(343,11806461178467179749408),(346,73450656216266866485870727),(348,11289920815357093109778),(351,9150449853955188408377),(352,133603213631658),(354,34155401386880458299793430),(355,1089971177462849682),(356,131953879081072),(358,1121521664494231712),(359,193530220380192),(360,4317051569790614134802),(362,819742553893027894),(363,7626485626920758319577906935300162),(365,1292558934397468686),(368,1103514961828012178),(369,133055671844976),(371,102816082632846),(380,36572404367797585294180384),(381,16309387443),(382,1581239),(391,12618117938602933084182),(396,5030428814283527379512238442545182),(397,55315034689386229911437448),(398,9150548929847785488473),(399,1117024663345430617),(400,126456119214201),(401,864793943463739425),(402,13097638680886774136866),(407,846820507706706249576388157522),(409,111230326025547615587631152),(422,14206428078128464511811598),(427,11806425149670160793647),(442,5350195369497797992497),(444,1950084479322415121),(446,2040021),(452,14508844000472858901004305),(453,13873055031451899076696),(457,8486434621845811880075),(459,8560329705973458714759),(464,6309002671831451426830),(466,8744783628215493673102),(467,34155954829757059821068320),(469,130568453148416927244681254),(470,133603146014809),(471,297137347494756763937762803746),(474,1585329197147611168),(476,14564319433),(478,7416487435122425118868),(479,13893181455),(480,299615645461887276137289482254),(481,1117024664621359272),(482,134704738697353),(484,5030631862445675805811126671048840),(487,181424519471114),(488,1089992070465708237),(489,113813211979918),(493,124258706907275),(496,13245271208861257801798),(497,36574175471421784959795225),(499,1116998272919207993),(501,105563720712225),(502,819754099772031030),(503,716158112457867292),(505,932350687727312960),(506,435806883542358030672054009992),(507,133056813514957),(508,14765465781),(515,1080969475833340048),(516,105563317993505),(523,86871888756769),(531,1085492868750647503),(532,1026937277300465809),(533,132506453680335),(536,188030850195478),(539,2398324453952576544793),(540,131955422773392),(541,11142743207571903340558),(544,2332724718724998253256490438705158),(545,18943588246027971313571336192929300503),(547,96768164479022),(548,1522279351851835410),(553,34564065977383691047795050085079924872),(559,16175104176),(561,120958292951208),(562,4169432583403485921312),(563,26297162157928485549760526),(570,279805581928444819058503049233),(580,8597218666330316988586),(591,13758849199),(593,11806461178465904492561),(594,1121521666105204940),(595,1026940026482163865),(596,4169360520860974448654),(599,12618536818997675352089),(600,16174096465),(602,136354006220952),(603,819741997224173593),(617,125359158263965),(618,26296202859679909463449622),(619,1089992070465749194),(624,299615645461909798531929210897),(626,1117022464390103220),(628,1859799),(632,968380033428299918),(634,9150670557827942711496),(635,1540297598853333062),(636,16712081601),(643,100067303481398),(648,136355616497779),(654,12886081569),(658,16309256373),(659,1116998822540869784),(660,11806208971939439173661),(662,1121528809910419486),(663,13577312604387052888081),(664,968361891486376071),(665,50582836731921),(666,1117024664621220008),(675,4021809089018348453932),(678,132506319282349),(680,106394622747093496196890656),(690,8855473096552094556231),(692,16174751925),(693,114363102060679),(697,1974487),(700,93696068076206599713513494),(701,105563720744993),(707,13577312604387119996975),(708,16309199005),(709,16309313723),(710,102266796138550),(711,3209985700644520198175),(715,123323051700608133906350132),(716,1026926829993549984),(717,113809588076679),(719,1116971880478679073),(721,596756014607177867081553363110),(722,1022573837773095336522956595222),(735,8929192511705830383630),(742,864776900562919448),(743,16241868957),(744,9187564037178396377293),(754,1035914785915191329),(755,14351864145614343323654),(756,8486466158039661658246),(757,14315123789751604543522),(758,1974365),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,31435871731116696058249230),(763,34155991687204313848217632),(764,136355684122809),(766,11142342363015744405542),(767,594258975411822452470303686686),(769,8855365002462174257199),(771,108202661326189092844003375),(772,3547417),(774,15839207605),(775,125358889885900),(778,932341891634380959),(779,3547423),(781,26576044090),(783,9150269686871960772624),(784,27381350458),(785,132503701987503),(786,3186987),(787,819740904289386529),(788,3383599),(789,842269348726972551),(791,3481903),(793,34155991687194967395319822),(794,3186995),(795,14315123807345938333762),(796,596758433233301089616807788576),(798,8855306451275885166736),(799,16624574905800796888285198),(800,391856603189739542),(802,3547447),(804,932341341542989959),(805,13872496542762075086873),(806,80273610948675),(812,3547457),(813,117570471175457090184601610),(814,9150675064176080535726),(816,14647165200672710262850),(818,15052993570294320398402),(819,3252579),(820,869297543158374545),(823,12618036865563303231567),(825,414375148330934294),(827,3481935),(828,3514703),(832,3383639),(833,3449175),(835,3514711),(837,131955220938833),(838,12323911273100780077126),(839,711649014735487006),(843,3023201),(844,1540347076943732806),(846,106394622792062421254275089),(847,1035908187906162790),(848,1089951383434608754),(849,96218878451854),(850,7600878300365559554063),(851,23879015370789649801011222),(852,299615645461855750389538013198),(853,31435871654542306642878486),(856,968370137823649937),(857,102815478431790),(861,1080944184179867760),(864,7600743172038122463310),(865,702641815480746012),(868,10551893420373096783894),(869,102266259734699),(870,1085494515534741673),(871,1116972981198831736),(873,1585333595127021600),(874,1085434036555808800),(878,132506453745868),(880,11806208973589243494429),(881,1445717610041311280),(883,8486213898727913283599),(884,1035945575999725773),(885,3383631),(889,2951834876848168493070),(890,12953518129),(896,4464359791307088175129),(898,126456320385126),(903,105563787755553),(905,684627416971264024),(906,4169450597799847788561),(912,103375628089502813068115986),(913,716158111920996380),(920,824246703410585742),(926,1072087206259336866963938205728),(933,113808983597127),(934,1017924576259162246),(947,114363102126219),(948,12953518113),(950,819735405792378934),(952,837749804301860922),(954,864771402066083904),(955,4169450592853186306065),(957,927821796849270862),(959,869297544769192109),(963,299615645461891771489036132384),(965,596758433233301074223644999712),(967,4169432585602442068000),(969,1589806406348177440),(970,8892195431967533416464),(972,23878683279857277890461727),(973,34154552746581075113009166),(974,136354006221005),(975,4169432583401338306577),(976,133606166577322),(977,869290946491195534),(979,4464634540574997348384),(984,129757540212911),(994,963872582959571002),(1018,1540278906014588953),(1023,34156139261164601313984526),(1024,1089992070465740946),(1030,1035926881885814886),(1032,16174940329),(1043,200118431744044),(1044,864786795631353905),(1045,1504264403250921542),(1046,125359158403281),(1047,113813011112078),(1048,11142342353119804121105),(1049,3383655),(1050,3383583),(1051,2629919),(1052,932341340871843987),(1053,132504104575136),(1054,1117019161626460249),(1055,1117024659184681049),(1056,6420237140058287759494),(1057,132506654875817),(1058,16175038669),(1059,2941215),(1060,2398328957551801262094),(1061,3449209),(1062,819740897712545809),(1063,65289410679054060817121415),(1064,36574286196933771584536624),(1065,824254950418817166),(1066,15168037003),(1067,4464634533977927385120),(1069,4464634531778367258656),(1070,238046415151126),(1071,13872496542763753201751),(1072,2892063),(1073,1026919682631098536),(1075,36573843430029008950460454),(1076,1080990364070625361),(1077,1080950781651853342),(1078,977325101752246286),(1079,111612981059754),(1080,3481959),(1081,3088695),(1082,14765670607),(1083,133605428486346),(1085,4464634533977927581752),(1088,102816082608270),(1089,11142297321521979711530),(1091,1103515515208040650),(1092,3023151),(1093,11806425149669892284448),(1094,1026944974083186888),(1095,12322888959833657434129),(1096,932333094467477639),(1097,1585329197147168785),(1099,11437526296992653131814),(1100,36574175493948582075686982),(1101,1771099123350495289358),(1104,16175136976),(1105,16175087818),(1106,869297544836251801),(1107,968361891486441614),(1109,1089973926376087722),(1111,3514721),(1112,34155548960842945191600160),(1113,1585333595462623264),(1115,3449143),(1117,1585388572990169120),(1118,10537189434),(1120,837756952402509882),(1121,1040449725315760209),(1122,120959232483488),(1123,34154552733070276633559054),(1124,26296534905579585715617823),(1125,3367548648892260790728930442054176270729756678),(1126,2810167),(1127,195611453197918226425913270294),(1129,2810143),(1130,3247018808625517027350),(1131,4169319985712998899729),(1134,1292563332980850710),(1135,963870386419851398),(1136,3547439),(1138,106114617548960),(1139,133053457416306),(1140,15302631624),(1141,1117010367546597430),(1144,129755929600175),(1145,229),(1146,19647258394225192422604814),(1147,1116980128024412280),(1148,810742502202245148),(1150,2941271),(1151,463043376061025054576750100511),(1153,26599578080260235488075790),(1154,963870383466553398),(1155,8486466157489234174016),(1157,13208413754460270542886),(1158,19647110820264355939139598),(1159,869291496448450713),(1161,9150670557827942449320),(1162,7084337941660231131169),(1163,8892357580805170086086),(1164,3481969),(1165,869296444452053046),(1168,136902151151776),(1169,11806208971939372072977),(1170,279794095989347741577211330592),(1171,842261651608764560),(1172,972895731307823254),(1173,1035929631336022183),(1174,1026938926702100680),(1175,136901748490410),(1176,93698650647388621143105574),(1177,968387732895285383),(1178,1085473625417654417),(1179,184174372323360),(1180,1040428282691068039),(1181,1085495067505189009),(1184,2028404386284037923462673126735878),(1185,13557383277),(1187,6862832853051513225232),(1189,8053899350),(1194,4464580488031405129753),(1195,1116976274834137143),(1196,1950102072515100703),(1197,8486322025257252274310),(1198,113257751429198),(1199,16175087823),(1200,13208332681418425950255),(1201,16242229475),(1202,932333094467453063),(1203,7852630109),(1204,544724750335511681091605094414),(1205,1851531),(1206,124258371403944),(1208,13893157006),(1209,8892393606303452627088),(1211,13577312604387052888111),(1212,13577348635934461386769),(1213,13872496541113814548536),(1214,16175087786),(1215,34156139315207796238442528),(1217,36574175471417386980343833),(1219,7084369466306188484638),(1220,100061531258905),(1221,2040035),(1224,125358420082888),(1226,1117027414004408500),(1228,14765433011),(1229,1020120928945452853645846184016),(1230,8412683686994054299790),(1234,4169450606598893985824),(1235,896312544523829383),(1237,58337017233056073467043871),(1239,1657445616735354928),(1240,864793393237540897),(1242,15052993575241854238749),(1243,14765605011),(1244,720663361620656174),(1246,1080969473349263407),(1248,3449191),(1249,1040449725315760270),(1250,936862535503962271),(1251,255041945181199821217651351566),(1253,932356186829086879),(1254,9150454355355659141272),(1255,1085463728604979342),(1256,1585329197147226129),(1257,106114483200145),(1258,13960339654),(1260,6715263390866586460175),(1261,6715398548333900587023),(1262,8855432564711244300430),(1263,3247018815222586794006),(1264,3394597274162213158943),(1266,16926990841650492131688462),(1267,226514227101728),(1268,3247018814125625311254),(1269,106115221397657),(1270,102816149790862),(1271,134702725243050),(1272,157785824821280),(1273,396360749821452302),(1274,10551929453568162258958),(1276,3246987288378746339342),(1277,106394622422767248118890521),(1278,15168299213),(1279,968361341327909006),(1280,3246987288378746650656),(1281,106114214731921),(1282,396360749821452310),(1283,1657386792527921231),(1284,3247018808627060539423),(1285,1585333594590093344),(1287,106115020095641),(1288,1982669),(1289,114363102478471),(1290,113262180851790),(1291,6774572421017909044438524787998786),(1292,4169450606598021529670),(1293,36574175493948580800577606),(1294,8486466158589753508040),(1295,837768498281513075),(1298,1288077325875019807),(1299,36574175471421784959868953),(1300,13208413754460270772294),(1302,3394597274163891191830),(1304,106114483224721),(1307,11437373169657520209951),(1308,16309387477),(1309,13577821562824274280528),(1310,36573843362462369485094944),(1316,109413622153383),(1317,96768768688274),(1318,15532703509397612847191),(1320,7637771781922016583734),(1322,87971601694743),(1323,1657421977235554384),(1324,909829390988296291),(1325,8412584594056007590023),(1327,14764630091),(1328,14362001441),(1329,95662813470735),(1330,3394597262067920928797),(1333,1121521666105114777),(1334,869295894964723857),(1335,132506990485703),(1336,132506990485680),(1337,9150679535333000208423),(1338,1504253408134668358),(1339,8296332496021207130562548075782162),(1340,1974492),(1341,12550750355),(1342,136355885244596),(1343,1085481323207401670),(1345,1802413),(1346,1851597),(1347,134156727574706),(1348,1933515),(1349,4464634533977860276256),(1351,1933538),(1353,1974498),(1354,105563586428961),(1355,16309387445),(1356,16711909557),(1357,1950085030084952078),(1358,1089973926376145066),(1359,824246703410520199),(1360,130306893562027),(1362,788210208669253766),(1363,16376537261),(1365,11806208973588706598929),(1368,113262248116302),(1371,1999021),(1372,34155069322960886986620942),(1373,2271889873847502041422045460684834),(1375,8855504605810728960144),(1376,15168299178),(1378,136355616858326),(1379,103366957998188231465033759),(1381,11031603344631304355874),(1383,9150512881256066572303),(1385,123616834470152191827386402),(1387,132504104665261),(1388,36574286102347181071794201),(1389,13556883499),(1390,9150422813657874776121),(1391,869290946961055897),(1392,927828394320977935),(1393,12322888959833724805134),(1394,13577312602188029493265),(1397,105563720646689),(1398,26296202859679909463449614),(1399,1504264403250921486),(1400,8486322025807343886504),(1401,34155991790799201449361446),(1402,7600923336362504347663),(1403,8929021365024385925136),(1404,133054732910670),(1405,1933405),(1407,9150449851754554531870),(1408,68915892971992665942253714),(1409,837768498281513018),(1410,788217906391597191),(1411,788217906391621767),(1412,8412526042313250930856),(1413,102816149790890),(1414,810742502202261534),(1415,16644980909),(1416,136355684122804),(1417,864790096045736000),(1419,972895730300797075),(1420,9150666030035837517881),(1421,105565397917760),(1423,8929156479064548163719),(1425,87421443252359),(1426,36574175471417937340137497),(1427,65289410570967669760229511),(1428,15168135341),(1429,15168037037),(1430,102816753819818),(1432,837755296490463257),(1433,13893156879),(1434,4464621029224211488785),(1435,16175136944),(1436,788217355763310608),(1437,9187505475537685807239),(1438,16712098028),(1440,8486321976872633163830),(1441,869297544567840928),(1442,124258371461295),(1445,1121502421430042769),(1446,614090803521047510010643480606),(1449,792729753027223687),(1450,96768768532615),(1451,136902151110825),(1452,1585329197416046624),(1453,13577348635934797389872),(1455,8892141388778314014750),(1456,16712040629),(1457,1999089),(1458,41210936217137444710276021427191939102),(1459,68623707732133345900019043124610875426),(1460,13960339598),(1461,9150404799260976144438),(1462,1117024664621293736),(1463,136353804386393),(1465,711652312129151006),(1466,31133086873890827478319136),(1468,7637740263871517638790),(1470,131953878524016),(1471,1855545175863590960),(1472,5030631862445306618660444455690272),(1473,8892199937224012447774),(1474,9187347845151808798750),(1475,127004197142558),(1476,31133086873890827477975062),(1477,9150512907648506642489),(1478,106115020071065),(1480,1080977172481056822),(1481,7121262966551994310710),(1482,108202698242195238399959087),(1483,121508249124892),(1484,9150454355355390812312),(1485,102265185861767),(1486,129755325571232),(1487,8855364983772758269967),(1488,36574175471417386913234969),(1489,13872496536164938293303),(1490,864776894657339417),(1491,12322934004626561294350),(1492,106115221414045),(1493,8412526041763293757582),(1494,1116991675178483832),(1495,1035945575932084363),(1496,12550799535),(1498,16175038637),(1500,124806650757288),(1503,13872496542763753201720),(1504,8154420235271450837128),(1506,18777373889420711876228171802628988962),(1507,6641625096038660710431),(1508,105563787673664),(1510,8855148803289835233310),(1511,8486430102296889712670),(1512,13208332681419566997542),(1513,927840490828922958),(1514,8486430115490425069607),(1515,9150512902143969075257),(1517,1504245711217238030),(1520,5756068778414351368225),(1521,995384038939361424),(1522,85772108693537),(1524,9150620988537844391975),(1525,1933469),(1526,1094476967924981783),(1527,34155548960833047976206358),(1528,12322780866295170981919),(1529,100949106358957323512569887),(1530,11437373169657520111647),(1531,106114684543121),(1535,11806425149670160719904),(1538,23878056036510077672480790),(1540,106114617442449),(1541,132505111371921),(1545,123617129618052973334986786),(1549,927847086824210465),(1552,14765645971),(1554,13960339591),(1557,105565599457344),(1558,3210102802479893889038),(1560,1026919682966642856),(1561,837755296490463263),(1563,13892698183),(1566,1974429),(1567,1117025762857664601),(1570,931005871798895159290219675704),(1571,886401642303803698614343491631),(1572,16712098012),(1573,136351925076083),(1574,1080963428250927248),(1575,193529884835872),(1576,1288072927291629590),(1577,7600896314764337471503),(1579,7489887044116827856913),(1580,1017906985616687238),(1583,86871619674145),(1584,102264246001680),(1585,85772107784223),(1586,86871888822305),(1591,1117005967486820430),(1592,133053390503966),(1593,102816418201768),(1594,1116994972370542650),(1595,1117010367815032890),(1596,106114483216529),(1598,810742502202146832),(1599,6641602578040793268257),(1600,86871620321313),(1601,927827295346475041),(1602,1080949682677350433),(1603,614090803521155593102628077624),(1607,124258371461259),(1608,102264782872600),(1609,4169432583401271197713),(1613,869290946692645017),(1616,132504104591520),(1618,8855473062466562695215),(1619,15975173134247602159645),(1622,127007485706375),(1623,534854175943384603354314457224),(1625,927847086018904097),(1626,1085462078800461854),(1627,1121502422235340957),(1628,44131105699797614385815567),(1629,2066283055127843823638),(1631,1080977170870444062),(1634,8486322008206566809616),(1636,8855473083357954695207),(1638,1080949679992610849),(1639,819741997962543137),(1642,96768432914478),(1645,10551893412126692392977),(1646,716156463458951214),(1650,3894658446553275118810354003574920),(1651,12322785372643577421855),(1656,238046415151118),(1657,297137347494716231541116469282),(1661,1089973926577488042),(1662,93469629595694),(1665,132506453680328),(1668,1085497266461343889),(1670,102815813943430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca441284ad026d 0x79c012843705f2 0x643858af70c56 0x4be0c082690106) (w 0xf5c1cd809f0821 0xb7c09787ba826b 0x1c2c0af82bb165a 0x201c09a87fb0232)) (q (w 0x239c1568763010e 0x64118834502ae 0x1c42df4087818e 0x31c00c87e115ee) (w 0x384221881c8233 0x20c3f68789140a 0x209424980c701ce 0x1ca2070c087008a))) (q (q (w 0xbf43dd8153025a 0xd6c10587e11042 0x21c06382690106 0x130c00082e2825b) (w 0x22bc26f84dd0926 0x20c40987ed0cae 0x11441285cf0e8a 0x39e06380e7010e)) (q (w 0x20c096833d0159 0x39c04387cf018e 0xcf41ad8118825b 0x1d8c07080ad100e) (w 0x9a404180e7025a 0x38604387cf018e 0x1c54327835b15ed 0xa740598821106a)))) (q (q (q (w 0x15044b185450a92 0x2b4110833d0a86 0x31c13480190106 0x21c02288250f9e) (w 0x1fec03087bb07ae 0xcc32440b381c2 0x54405686a10442 0x2cc3b189cb02aa)) (q (w 0x1f3c07087fb07ae 0x20c00c80c7010e 0x11f43a584de8033 0x184441a86830d22) (w 0x21e0fe862a8107 0x336a056c67f0e41 0x16bc00c40b3830e 0x14c409e8712818f))) (q (q (w 0x169c00c40e1827e 0x17340a18c5e81cf 0x16c400c411986a6 0xb9414f8bc6825b) (w 0x133c13f83670bbe 0x5f4070871102fa 0x3202070c1190e36 0x1c4a070c0e10286)) (q (w 0x2f940aa853102a2 0x3860be80e118ca 0x4be0b38157036d 0x2d0c14982670bbe) (w 0x2ec4143828d18e6 0x1c3403887fc82a7 0x4140ad81ca82bf 0x1d820c0c9630462))))) (q (q (q (q (w 0x21b40c3c6f10e2a 0x6dc3458137091a 0x220403481770042 0x56c0e5822b03fa) (w 0xb7c10189630302 0x8c40b3834514f6 0x73c2ee85df0a8a 0xd7c0be829304d2)) (q (w 0xa541468c731686 0x6061468c7304ce 0x6041b188a502a5 0x54c11488aa82a7) (w 0x22aa0a9c2fd039e 0x27320c0c2fd045a 0xbf41b28367006e 0x2afc5cc403783be))) (q (q (w 0x76417e85e11892 0x1ef42c78764832f 0x63c38641cf9516 0x21cc51b42038eca) (w 0x63c24986f70b8e 0x21ac249887a8417 0x16440e782030416 0x130c1a285dd055a)) (q (w 0x166417f8331049e 0xd9c41d8a31118a 0x77c479801706ca 0x5ba101c15705fa) (w 0x163c30b820b93b6 0x171c5da886b0db6 0x73c24984c310b6 0xab41168344839f)))) (q (q (q (w 0x55c0a98017039e 0xbfc10181b502fa 0x82a0e7c2fd0662 0x2f340c3420b8b1e) (w 0x124c34d86170416 0x151426182ad1166 0x17742ef8aa7150e 0x60400b81cf0b22)) (q (w 0x55c0a982fd00ae 0xbfc10181b502fa 0x22dc5398bf4830f 0x40c03781710c22) (w 0x61c3de87650e1a 0x60400b82ff0662 0x55c0a982fd00ae 0x61e10181b502fa))) (q (q (w 0xbea0e7c69d0e19 0x61c3bf8363049e 0x4bc0cb41878302 0x54c1b18ad70532) (w 0xde0c08187006e 0x7640ef85a7066d 0xbf40c08187006e 0x2d5c14f8be2806f)) (q (w 0x2a742cc803718e6 0x168447985a705fa 0x169c0ac82c6825f 0x21bc2a1418185fa) (w 0x6064c581810686 0x3ae23980d501d5 0x6da0c3c32905d1 0x61c6398b57053e)))))) (q (q (q (q (q (w 0xd14166816701d6 0xdc479812f0302 0x55c49340eb82ae 0xbf454e88f30b32) (w 0x31cc5ab829f0b4e 0x3ae01b80eb1532 0xbf454e8cfb0c79 0xd9c62689cc825f)) (q (w 0x289c3af416785fa 0x1c443a787610eca 0xb7454385ba8303 0xbf41b289cd05ca) (w 0x2f541f1418781d6 0x1ebc3fb87fd0e3e 0x20403641978ff2 0x167415e8a86836f))) (q (q (w 0x20e041816c8407 0x21d40cb82c50ac9 0x10fc34884db0986 0x5b446a89df106a) (w 0x5f45b780490302 0x3ac0a98057030e 0x6060ab82fd002e 0x1cac37689790e49)) (q (w 0x31cc150845e830f 0x23cc17e85bb0406 0x6060758181006e 0x65e1c3841d13d1) (w 0x274426d85ed0f71 0x276c0b888350d22 0x1bdc0ce81570e9e 0x1c5c00b8b6b02a6)))) (q (q (q (w 0x20a105c0eb05fa 0x55c3a7815914a2 0x82c075801716d6 0x1cca041c2fd0f5e) (w 0x62c0ca874f0282 0x20e17e87170106 0xbf404181570091 0x2f6c1fe84de8107)) (q (w 0x184c41a86770d22 0x1243a78cdb1206 0x5c5b5817d02ae 0x1e44039871701d6) (w 0x82e041815305fa 0xd944e6856902cd 0x54c17e86f70416 0x318c0db416781d6))) (q (q (w 0x55c0a680490e9e 0x27341348b2d0442 0x20c075836506ce 0x6de0a982fd0f22) (w 0x104c2b480c118e5 0x1a4415284df06c6 0x1b2416288350f72 0x5f40d680490e9e)) (q (w 0x1e440418167036e 0x54c17e801716d6 0x20e0c080eb006e 0x289438880ab0ec9) (w 0x1a2430b864505e6 0x14dc289838108fa 0x16bc00c8cfb0bf2 0xd8c17f8211043a))))) (q (q (q (q (w 0x27ea060c2fd053e 0x282434087110d22 0x22bc4fd416788fa 0xbd465d86430e22) (w 0x82e2ff8756836f 0x82c4f2857f13bd 0x87c20580bf00d2 0x79c289851516da)) (q (w 0x130c0b38381036e 0x14dc2a2854f00ce 0x183402d85df0a72 0xbfc1af82e5165a) (w 0x31cc0d681b302fa 0x150c6478d0c82cf 0x6de29c886e8367 0x142c28280350366))) (q (q (w 0xd8c05b80af023e 0x31cc101801902ce 0x12406085350776 0x20c0be81ad16de) (w 0x5c01b80eb0302 0x141429e41b385fa 0x6040d985e1097a 0xd40e685128367)) (q (w 0x22dc2bf82f703ce 0x2354308838113be 0x5c0ad815902da 0x645b7808305fa) (w 0xdc0758c730406 0x6dc544420b8302 0x47c0d9820a836f 0x59c1b180b7015e)))) (q (q (q (w 0x30463982030032 0x20c0be8b6f0092 0xbf400b80eb0302 0x1a4205bc1ad006e) (w 0x32fc42d84df0b4a 0x1c443b2830d16d2 0xd8c05780b9016e 0x31cc101801902ce)) (q (w 0x6b45b780490182 0x3ac0c0808302fa 0x2be01b82fd002e 0x2bc152856906c5) (w 0x2dbc02480c118e6 0x3ac01b8017035a 0x5f4041818105fa 0x279c2ef40af924e))) (q (q (w 0x2ba05bc5910b4a 0x31944f040af82ae 0x65405b88568173 0x2e438887650e5a) (w 0x5c0a681570092 0x80c00c82ff0106 0x2dbc17285df0986 0xd9407582fd139a)) (q (w 0x6dc29e4083815e 0xaa428780af8a92 0xbf41078c7303fe 0x22941b281b506c6) (w 0x2de0418153006e 0xd8c15080af18e5 0x2be0418037114a 0x21041cf843d0819))))))) (q (q (q (q (q (q (w 0x2a74289854f0a72 0x4243b040b98b76 0x30611085391136 0x2b840608a7b18b1) (w 0x28c21e840f0d16 0xe8c02b896b0a9e 0x30205cc0b90b5e 0x1044060c68b15c2)) (q (w 0x29ec06a8539077a 0x2e44b580a303a6 0x30205cc8df00ae 0x24bc42085390bd2) (w 0x9a402b80b90b52 0x2e6154821b189a 0x14e426085d90ba5 0xdf41fb845514d6))) (q (q (w 0x313447985a7125e 0xd940da82a90436 0x20c452836302a6 0x20044c840c1806e) (w 0xbf42dd839711d2 0x1302075c00911e6 0x3ac5438a7d0bb2 0x86c62683430a72)) (q (w 0x2e400480c10552 0x5f40da81ab016e 0xd9405782fd06c6 0x20c0a98037114a) (w 0x161425e85de816f 0x2dc1a28a9d0a86 0x54c0578c4d05fa 0x22941b281b506c6)))) (q (q (q (w 0x2be5478083006e 0x2a6c209869b09b9 0x245c11088a115c2 0x11c44f78c4d036e) (w 0x17842ee8b110986 0xd8c134805711e6 0xd940d581b502fa 0x20c0a98037114a)) (q (w 0x152429b812e816f 0x258c282850d016e 0x6d4057858b1316 0x54c01b88a506ca) (w 0x81c12c40378106 0x184445b81e917ea 0x62041c6130c5e 0xa9453640af8b3a))) (q (q (w 0x2e62c08018816f 0x25c2060c41f08e9 0x4140d340eb813e 0x16cc4b18b44823f) (w 0x3aa02ec05d0726 0x17436786490066 0x2ca02eca7b023e 0x1b1c395861701e6)) (q (w 0x208c1e18ae5026e 0x13a401b40b38a2a 0x2d8c20380b30a26 0x2ec4134805d0ffa) (w 0x1ef467d870d0456 0x16bc54e82df03b6 0x16bc2db82e10462 0x188c14540b38eca))))) (q (q (q (q (w 0x6ba075cbb11032 0x1dda08fc23112c6 0x1f8c0c688d702ca 0x208c08f82bd1602) (w 0x3743fe881901d6 0x17438687651762 0x315c5a240eb8462 0x1f8c4b18823031a)) (q (w 0x3ac17e82c10b46 0x843b2870d0166 0x97c04d808b005a 0x206406e8bb10d9e) (w 0x8c402e87fd00aa 0x140a016c231068a 0x46438d405d908e 0x70c0df863e8167))) (q (q (w 0x6b437c40eb8382 0x47e3e18c5300e6 0xda097ccb90ef5 0x24842ea811f0b56) (w 0x15a41b241658032 0x1bb425086d482cf 0xbf403986f70c3e 0x1c7c18686d48303)) (q (w 0x6ac0c087af18de 0x3134567816702fa 0x59417e825315c2 0x145c32283aa8303) (w 0x16d45ea87f705ea 0x3cc1868af9006e 0x1fe43ab87fd0e3e 0xda0c6c2fd0032)))) (q (q (q (w 0x1d7c63881a78b6a 0x1d843b287111742 0xbf4352818d0102 0x6be5b98764831b) (w 0x5f40d681b50319 0x5960c082a502ca 0x620c0c44f0031 0xaf400c418d8b66)) (q (w 0x6de27380188367 0x620e1c571058d 0x15c42dd41e9889a 0x81e2c180188407) (w 0x258a105c2c30031 0x15c44ca42118ae2 0x86e51c8018842f 0x2c3a10ec57109ad))) (q (q (w 0x2cf400c421f8ae2 0x93e5f680188453 0x6212fcc490031 0x15c454e426d8f42) (w 0xa362b8865c84ff 0x2c7a14cc57118e1 0x15c461f429d8ae2 0xaa643b8018854f)) (q (w 0x22aa155c57107a1 0x15c450842b38ae2 0xb062928018857b 0x173a161c8870031) (w 0xeb400c42c78ae2 0xb7e2c48018859b 0x620ddc1bb0031 0x2a5c00c42b5856a)))))) (q (q (q (q (q (w 0x5962b881648033 0x256a170c8510f71 0x1e00380950466 0x157204ac8dd02e5) (w 0x2f12171c55f075e 0x106c50042e98846 0xbe625d848a85db 0xbee3da84cd0949)) (q (w 0x22c4189c12900ad 0x1e3a18bc7ab07ce 0x3fc28b82ff0dea 0x1ebc18b85b50f6e) (w 0x1b7425583b90f72 0x196442588e9099a 0x130c26d869b0d26 0x3fe3da87bd091a))) (q (q (w 0x1c5c3d586690ded 0x5f40ca819b0332 0x3fe39982fb01fe 0x3fc2ef8267042d) (w 0x99c24f84a484cf 0x1b7417042678f6a 0xb942a7836304d2 0x17842c882170a8a)) (q (w 0x1ef424687b50bbe 0x8dc36e87b8842f 0x12343da84a70e2e 0x1eba11bc7ab0f7a) (w 0x145c232841b111a 0xdec42287b904ee 0x1eac0cd823706ee 0x16d43db8211042e)))) (q (q (q (w 0x99c02b85ab0f7a 0x1ccc24687b501fe 0xdc2c640ff8b1a 0x3fc562421781fe) (w 0x8dc2e886dc846f 0x104c26187b50f72 0x183a11bc48d09be 0xed43d782678556)) (q (w 0x3fc24687b5046e 0x146c2a342378986 0xd6c2b0855f06a2 0x12a41c189b48557) (w 0x98c18880690be6 0x9f402b81290462 0xaac13482770506 0x183c3dc87af0836))) (q (q (w 0x1ecc3de879d158a 0x12343da87ad0ed6 0xdc3d584c5002e 0x1a457187b684fb) (w 0x15c118826303ea 0x106c4d7826904ee 0xdec1ea821c83eb 0x1ebc0fa87b90dba)) (q (w 0x2a6454183ed04ce 0x1ea401b87ab04fa 0x196437585d51232 0x8dc34d86910d2a) (w 0x130c07f80170f6a 0x5543b641f58e66 0x1c5c37b8b2302a2 0x6140ca81990e9e))))) (q (q (q (q (w 0x1eba0fac73303ea 0x15c24f860f0a66 0x1a6c3da86f706f2 0x8de246819b09b6) (w 0x1edc0ad80870395 0x158428b834514f6 0x123426d86951232 0x9a45d842678462)) (q (w 0x106c06b805704ce 0x1b7453587b90f7a 0x66c2c682370f6a 0x1ccc0fa82170f56) (w 0xf54266821c81af 0x16a45a0421d86f6 0x35c02484b508fa 0x136c348868102d6))) (q (q (w 0x66c10e860f0f5e 0x7d439982170f56 0x1ed424680ff002e 0x1240ab874e8093) (w 0x6545cb40498b1a 0x246c1b240d78e2e 0x66437b40ff98f2 0x1d3c06b817d01fe)) (q (w 0x2e5c0cd87ab030a 0xd94541891a81af 0x35c0be8ccf0f56 0x7d459182d483eb) (w 0x1eac07f874e83eb 0x7d4399819b030a 0x7d631380ff82fa 0x2ea45fb83f91725)))) (q (q (q (w 0x85c0cf87aa842f 0x7d407f871701ae 0x3fe07f8717096e 0x231448d401b8036) (w 0x5f45d4819d0e2e 0x6c07f86f701ae 0x6c0d087aa8037 0x1bdc42680ff0dee)) (q (w 0x2e42ee401b81fe 0x30c44be40d78aaa 0x29c40f081d903be 0x35c0f088e90aaa) (w 0x11206bc5550bc2 0x16a406b82110a9a 0x1d1a07fc0d70a22 0x1f8a0cec7e30336))) (q (q (w 0x66c39a41e18b3e 0xa5422f41f58f7e 0x1d740c2873e842f 0xdfc02180c2846f) (w 0x132c061c2a502c2 0x15b2006c00d00ce 0x99e152855307e2 0x99c11b800d18c9)) (q (w 0x133c2bd80ff082e 0x296c01c813a801b 0xc9c196800e8277 0x4ec347827d86c2) (w 0x14209dc46b08e6 0x5841bf80c30086 0x8dc0068c650276 0x5f420b8267054a)))))))) (q (q (q (q (q (q (q (w 0x1b0a028c57b01fe 0xa41fa413b830a 0x4ec01c80c31782 0x144632827d00ce) (w 0x8dc152826701fe 0x340be857b082e 0x4e0c78012801b 0x2c32006c4cf0019)) (q (w 0x67c5d240519936 0x30e26780b38166 0xdc09dc5d50e69 0x14c43914237832a) (w 0x31940be8155046e 0x8de0ca80c3099e 0x8dc07080371921 0x30e2678be50186))) (q (q (w 0x8de63e819911f1 0x1be2133c7691529 0x8da13ec7350332 0xcb41988327043e) (w 0x8de0618a9504ce 0x19a409dc1850275 0x15ec334829902fa 0x99e11b80c302fa)) (q (w 0xaae3ee819b0e81 0x9dc4148b230ee9 0x116c33742d584a6 0xb86340841b16ce) (w 0x7da17dc04511d5 0x2d64073869111d6 0xf3c1b983df0892 0x29dc02686710cfe)))) (q (q (q (w 0x1eb43b5882b0806 0x106c09680170036 0x1a4417d83b483ef 0x4b400d81f70dd6) (w 0xbee22c866e83ef 0xa5c3d587990f21 0x7437b8269054a 0x23ac2218413083a)) (q (w 0x1ee406387b701ce 0x6c3d6876b03ee 0x4b400b80fb0f52 0xa9606387b683ef) (w 0x4b400b81f7070e 0x1240a6858c83ef 0x5260a487748093 0x1dc201ec03d0261))) (q (q (w 0x89a098c15102aa 0xa42cd4317847a 0x121c03080db024a 0x4e009868e824b) (w 0xca63a8818b0e31 0xcae0e481cd0a85 0x5e6092817912e1 0x5540bc80310179)) (q (w 0x1d7a06dc12501b6 0xdfa092c83d140a 0x23cc253417991e6 0xcd647988e88663) (w 0x24b219bc8f31339 0x23cc008433d91e6 0x3e479800e8023 0x20b2005c8f30015))))) (q (q (q (q (w 0x23cc269434191e6 0xd1e47989908687 0x2cea1acc8f3084d 0x23cc584435f91e6) (w 0xdce479886286d3 0x5821bbc8f3122d 0x23cc5d5416191e6 0xdee4798d0286f3)) (q (w 0x10a21bfc8f30b31 0x23cc215438391e6 0xe5e47983a4871b 0xa2a1ccc8f314b5) (w 0x23cc15a428b91e6 0xe7e479860e856b 0x85a1d2c8f308bd 0x3dc125421791e6))) (q (q (w 0x136c2f6886a8497 0x1421d4c49309be 0x1460d88adf171a 0xeb63f381030861) (w 0xd741d7c2690749 0x175406343b38612 0xecc0cd87388773 0x11e43448659029a)) (q (w 0x16a43f7836f06d6 0x16d401b87d30fce 0x1fbc24983b90f82 0xee62da87e70b52) (w 0x2d5421782950811 0x5ec32688910ad6 0xeee050817d1072 0x9a414a835d0fa5)))) (q (q (q (w 0x172420985150ade 0x196434886d109be 0x124c23c86890d02 0x1fbc1dd836f06d6) (w 0xee4175800701ce 0x17a415a83588777 0xef644083d716d2 0xef4049818f0df9)) (q (w 0x19145fa81e7144a 0x40c21886890c2e 0x1f9c1dc83bb0eaa 0x145449d86fc8777) (w 0xffc27e80710826 0x1a1433b8871080a 0xdb41b581030862 0xee43f487e706e2))) (q (q (w 0xffc25884fc877b 0xdac342867710e2 0x1fba1e1c37106da 0xf0c23c849301ce) (w 0xeec3f2836b06de 0xeee1dc87e90fce 0xeea1e8c0450fdd 0xf8e2ea83bb825a)) (q (w 0x8441f180cb0f81 0x32a1ddc3b90776 0x17543e043e38422 0x9561d7825487cb) (w 0x23841a287c1067e 0x1abc32282f1055a 0x7b41b583710a06 0xee43f483bb0f2e)))))) (q (q (q (q (q (w 0xab41108254855b 0x7b428186af11c2 0xdc41b583bb0f2e 0x1bf212ac3b90fd2) (w 0xd8c68487d304ea 0x1f9a13ac2690a92 0x78c23383e3025a 0x185403480930eaa)) (q (w 0xdbc1b589ed0056 0xae11883b905d6 0x1f4c18482250fdd 0xffa015c02b052a) (w 0x1ab437e8679083a 0x145424484fd052e 0xbac1b8836d06d6 0x78e11883b90fd2))) (q (q (w 0xbbc21883e30259 0xffc33a89c10a06 0xf0c0f188a10826 0x9541b8836d06d6) (w 0x1c720f1c3b90fd2 0xc2418687d3126a 0x295421842ad85fe 0x1f4a0d4c9ff0352)) (q (w 0x6a438e8307016e 0x1a403987550dfa 0xbfc1b6840517e2 0x140c35686870cf2) (w 0xdac1b8879703da 0x193205bc3b90fd2 0x1c740d5814f1122 0x1fbc184830d0fa6)))) (q (q (q (w 0x53e3f28767044a 0x1bf4037827504b1 0xbfc11287ef055a 0x53c3aa86af11c2) (w 0x7b428180b70fca 0x1fa43cb836b06e2 0xb3a0a7c2550772 0x1c744f587390332)) (q (w 0x1fbc184830d0fa6 0x104c21782250dfa 0x1ab445782ff029e 0x7b428180b70fca) (w 0x1fa43cb836b06e2 0x1f9205bc2550772 0x95405b81e30056 0x1f4c14a801c8057))) (q (q (w 0x95411287ef0612 0xf4205bc7e5071a 0x91c3aa414f8612 0xc34096871d077a) (w 0x1f4c02285d50fde 0x95417f80b7029e 0x1bf205bc02b0f82 0x101420980731816)) (q (w 0x6a61b6836b07fe 0xddc0f1ca6f09e9 0x6a43f2838d07ae 0x1143e985490436) (w 0x1ab433c814f0baa 0x2dc3cb81ed0a06 0xdac12a802b0f82 0xae1dc87e906e2))))) (q (q (q (q (w 0x39c3f48a290fdd 0x2de1b8836b018e 0x53e1b8836b12c1 0x21c40a785b50fd1) (w 0x193c34083ad0caa 0x55c3aa819106ba 0xc2401587eb04ee 0x2d43f241a98fde)) (q (w 0x119c0bc86a700d2 0x16ac3f3821d0206 0xdb41b5819106fa 0x1f4c3aa879706de) (w 0x1e5c3e981a902ae 0x220a112c0e70353 0x1abc47086451262 0xdc41b581ed1452))) (q (q (w 0x91e01587eb04ee 0x1fbc12380c70fd1 0x6a43cb87d3044a 0x89633c882a8353) (w 0x19dc41542478d5a 0xdb41b5882a84ab 0x1a41cd897084eb 0x8840ac825b0c9a)) (q (w 0x1abc47080d11582 0x8443f48a2903da 0x16ac09681a70fde 0x1fac1b8836b006e) (w 0xab60d487970056 0x1fa433a89c1029d 0xac3f581a704ea 0x1e5c0d482ad0fca)))) (q (q (q (w 0x9d62ea812c8353 0xf92156c1a90f82 0xdac27b42cf8352 0xdde3f382ef86de) (w 0xddc12ac2550d09 0xdac15680450fde 0x6a401587eb06da 0x6de0db81d6855b)) (q (w 0x1e5c167814f0fd2 0x21c415687e50352 0x6a402243b98d0a 0xeee05a83468353) (w 0x1bf4048818107ae 0x53c41986bd12f2 0xbbc3f380c70fd2 0xb3c1dc81a90fde))) (q (q (w 0x1f9401587eb0f2e 0x4b41d6414f855a 0x53c3aa82cf0772 0x28a447e8376829f) (w 0xdc41b580450fde 0x1fa40ab802b0fd6 0x21c405b4181825a 0x6043aa83ad0d0a)) (q (w 0x2de01587eb025a 0xf940a783d71689 0x28a20c0c0b70422 0xdac02287ef048e) (w 0x1fac3f4837106da 0x6a60c087e50056 0x20ac20d819b126d 0xdac26184cf0e72))))))) (q (q (q (q (q (q (w 0xdac112424786da 0x1f9401587eb06da 0x4432642258302 0x14bc37e862b051e) (w 0x91c2a282611532 0x1ec442a82311652 0x54c3e980b70422 0x28a428187ef03ce)) (q (w 0x6a411286ad0d8a 0xdac3f481810fca 0x53c01587eb06e2 0x1d5412a83ac816f) (w 0x1fac1b6836b02ae 0x1f0405b85b50056 0x29ec326402b8baa 0xac3f2810502b6))) (q (q (w 0x53c2ea87c10462 0xae05b80c7016e 0x2de015818d0f59 0x1f941768a790fd5) (w 0x1a4426d80610986 0xdb41b584790d02 0xbf43e9819b06de 0x1fba082c02b0f5a)) (q (w 0x414249814f8b5a 0x1f9a082c02b0f5a 0x50c39c81050b72 0x1fba082c02b0f5a) (w 0x16e42d687e705de 0x53a0a9c02b0f5a 0x32c2a287eb1132 0x1f941b8836b0f62)))) (q (q (q (w 0x1f0401587ad00c2 0x54a0a7c0b70baa 0x1e5c5f886750d06 0xdac03087e5029e) (w 0x1eb4082875506da 0x2dc3f482110056 0xae01587ad0b6e 0x7e442a8159038d)) (q (w 0xc3c53b8596816f 0x1b44153841b10be 0x1ab441986790d0e 0x287c1c385010596) (w 0x312c59582230a2e 0x11450a80c50b72 0x7c405b876f0ee2 0x21542ea81e703f2))) (q (q (w 0x41601584fb0422 0x145c1d385750f4d 0x50c14c414f8836 0xa9c0a7819103ea) (w 0x11462585d50f7e 0x16e417e8a150446 0x1c54249802c82a7 0x2ac431586ff0b5a)) (q (w 0x16e417e8c1b0fe2 0x1ec42a2814d1102 0x606118826104d2 0x6040cdc41b0ffd) (w 0x15141e5806904d2 0x1ec45a2888104c2 0x84408281530462 0x17c4056410589f6))))) (q (q (q (q (w 0x54e0b0856c815b 0x1754082822f0f99 0x233a0c0c70500c2 0x1ae20c4c189060e) (w 0x8420d4c8271826 0x7c6022828d0b6a 0x312c0fa80011115 0x175439a87c7008a)) (q (w 0x2c8c56e802b1856 0x2df40398c2b0df2 0xa740f88a15023e 0xb1c022847700ae) (w 0x5ec2ea81570262 0x2e84648411f80d2 0x7f435881f18e0a 0x9a414282650df2))) (q (q (w 0x163461582bf06ba 0xb1c39a80010b72 0x312c23b85d50f8e 0xac09a8a15008a) (w 0x16d427881f083f3 0x16340228c4b03f2 0x55c09a8a150b72 0x1f320f8c17b02fa)) (q (w 0x4c408f81f10ae6 0x47e03485d502ae 0xa5c59b82151225 0xf5c50a80710df2) (w 0x15242da84e91146 0x7c602280690baa 0xcd41a083b70915 0x84c22880bf0bc2)))) (q (q (q (w 0xa3c5a982650ee2 0xb1c59580670baa 0x122a0fcc4e9057a 0x9a419882651492) (w 0x99c5d0878f0e32 0x7e42f084c30972 0xf5c50a80710df2 0xaf416380690a7a)) (q (w 0x145c27485b90b1a 0x11462585b50e0a 0x47c3a881f116fa 0x99c4d241f98baa) (w 0x2e6c10042138986 0x14a210ac2c704ca 0x30ac15f86c70cb2 0x854134829316b6))) (q (q (w 0x1cd40228c4b0ea2 0x151438285d5058e 0x10442428336842b 0x84c4db422587ae) (w 0x2d4c13187710a72 0x1c437c8215051e 0x7e42a28225142a 0x16e42da87050a2e)) (q (w 0xb1c0228c4b00d2 0x47c3a881f116fa 0x26dc0ae41f18baa 0x75c4e1821082bb) (w 0x175402b8c5307ae 0x47c0f881f980d2 0x1a3c5528a6283e3 0x122a109c0690ef6)))))) (q (q (q (q (q (w 0x156a10ac395097e 0x20cc35e855d06ea 0x1fe45ea85171216 0x1d92123c95d0fee) (w 0x2043af87611436 0x1a42a28549048e 0x220402b85e115c2 0x19c1c08033004e)) (q (w 0x85419e814d0916 0xf541e5806908ee 0x84459485ab0b72 0x7c40ac82130b6a) (w 0x339210ac11f07ae 0x24ac0ff820f06c6 0xf142ef4247806a 0x1a402b8ae1048e))) (q (q (w 0xb9c231834484ab 0x53429c806704aa 0x85419884830bc2 0x47c03481590426) (w 0x2ca42dc83d707aa 0x84e0f885b50422 0x6e414f816518e5 0x1a4570824d017e)) (q (w 0xb9c100406780ce 0x2f520b2c0571102 0x12f410941b98dce 0x2e040408b648403) (w 0x2d140fe82108427 0x9520fec881154a 0x8562dc83310682 0x112c0768137048d)))) (q (q (q (w 0x94405f82150916 0x7fc0ed820f029a 0x2a1429e85b91256 0x47c4998ae10422) (w 0x8040ac81fd00ae 0x94019806903e2 0xe541a340258b6a 0x112c1a340bf890a)) (q (w 0x2fc01a803b02f2 0x942da8211150a 0x15c08f893315c2 0x7c4100815903fa) (w 0x8040ac832b00d2 0x2204531402583e2 0x1a434781c70ef6 0x9405383d701b2))) (q (q (w 0x3643b8403b82ae 0x9401d80a78baa 0x84c65d81ae8077 0x2fe3528af507ce) (w 0x2fa06cc9990385 0x16d42d5812503da 0x319408e80ef0d4a 0x15c034803112e2)) (q (w 0x44c0a6811b0456 0x2fe20980250076 0x47400480d90689 0x3c208fc03b004a) (w 0x2fa08fc11f097a 0x44c01184530866 0x46c115805715c2 0x1a4012803112e2))))) (q (q (q (q (w 0xec19a84cd029a 0x1c445d08764817f 0x19cc09287570ec2 0x69c03384130866) (w 0xcd413385ab017e 0x8c07784c3099a 0x2b8408e86a50226 0x25c408d822b00ae)) (q (w 0x1a4012803b0062 0x19e08f822d029a 0x19c2f084871541 0x2e6a033c025023e) (w 0xec08d8067058e 0x8cc0784025804a 0x55401283dd03f2 0x96012815b004a))) (q (q (w 0x83201dc1d915e1 0x179a033c1a10f26 0x2fe015807f00f2 0x1e0208ecb070261) (w 0x47e0df81c517a2 0x822092c0f30311 0x1d8209bc26b05b2 0x2df20c4c743030a)) (q (w 0x56416441af82b2 0x1dc03e80ac838b 0x22ec43a87f90aca 0x11434186911046) (w 0x40c5128611106a 0x1e14062812d100a 0x5443b0815901be 0xac0d781c50f72)))) (q (q (q (w 0x2b618787f880fb 0x31608188bb10ea 0x208c062812d1009 0x20d43418691008a) (w 0x37c03e816f0c22 0x206c0a8876102b2 0x6240d781c50f72 0x2df4063814702a2)) (q (w 0x7b4125407d82b2 0xabc41b89f4818b 0x16015800481bf 0x17c20c4c02b0bdd) (w 0xac33041af8056 0x71e0158636838b 0x179a0f8c02b0cc9 0xac50b41f98056))) (q (q (w 0x80601582d683fb 0x332104c02b1195 0xac32d40cd8056 0x83e0158940841b) (w 0x110a109c02b1369 0xac17442158056 0x8ce01582408457 0x202cc02b00b1)) (q (w 0xac17040018056 0x26604c86ba8057 0x162120c2fd1635 0xc8c0a2405989da) (w 0x91e2d584e4828b 0x19608180651449 0x8441cb84cb0551 0xf640688541175e))))))))) (q (q (q (q (q (q (q (q (w 0xbda068c05500b6 0x56c09d424b856e 0x31c068413b8296 0x93409d8298849b) (w 0xd1a09dc15502b6 0x55414c4251887e 0x34402d826d02b6 0x7a41a3405b87b2)) (q (w 0x946128806484ab 0x4ec2088381105e 0x1844e1801700b6 0x1634068805507b2) (w 0x16e030815b049a 0x73402d8c210e99 0x171a068c9b700b6 0x287209dc3090af2))) (q (q (w 0x22c4e7424d94fe 0x98e07984d48117 0x9963fe830d0e3d 0x99e61283d701a1) (w 0x2e344728c9b18f9 0x9b65dc896c84d7 0x27c2147c41b01c9 0x159412e429d8926)) (q (w 0xec4679425d8e4e 0xd6c1ae83b505a6 0x1c62156c64f0d22 0xade3e88c7515b2) (w 0xa26144828715d5 0xa2420b89ab00a1 0x5f464d83670526 0xa26619875080a3)))) (q (q (q (w 0x3194164c14d058d 0x133c16085268597 0xb2e1658c6502fa 0x2f94298815107dd) (w 0x2ea41fc8526859f 0xb2c0be80c305a7 0x5f416582cf025a 0x274c5c240c3832a)) (q (w 0xb2e63283651902 0x2d2c63c892118fd 0x50458142cf82fa 0x2d2c1678cb713a6) (w 0x30c067817d0186 0x33c0a18be4819f 0x5f40c580c30596 0x5f41b340c381c2))) (q (q (w 0xdcc13f82c6819f 0x4b45c689d31406 0x2c32070c0c305fa 0x280c51888f9030a) (w 0x386061817d01c2 0x50602f88430421 0x30c07083270ed1 0x105c5c680c281c3)) (q (w 0xf400542cb81c2 0x4a01ec1130732 0xb3e20b814b028e 0xfc013892902f1) (w 0xf403183310266 0x5f40b482cf0226 0xb2c07084170186 0x12ac0898b26804f))))) (q (q (q (q (w 0x30c0be8343059e 0x9e01380e1082e 0xa6c5c1818f18f9 0x3c009403d8542) (w 0xd84196800f8016 0xb2c01e817d01fe 0x105c061802701c6 0x2afc5f5401381c2)) (q (w 0x5f41b28367065a 0x38420b80510026 0xcb410c40138186 0x9e06a8011121e) (w 0x229c02a88910179 0x2c5d48122807b 0x9c01e80a50732 0xf64538055021e))) (q (q (w 0x2afc1234051918a 0x76441d84d106ce 0x283c028803d046e 0x4b40be80c30026) (w 0x239464d8a1e80a3 0x283c096805102ae 0x1460be80c30026 0x31e401382750ee1)) (q (w 0x283c02885310cd2 0x5f44538055021e 0x1c3c009c0c30026 0x68438340278112) (w 0x9c0bd40518fba 0x4b2013c11b02fa 0x9c009857b0592 0x1561c1840c804f)))) (q (q (q (w 0x18e39a81830ea1 0x4b416385d503e9 0x18c61540a58026 0x512031c2c70baa) (w 0x4e05280270026 0x9e05080db02f5 0x98a052c12d006d 0x163414c80ab061a)) (q (w 0x2f6209878a8157 0x2892061c21513d1 0x35602b8129106e 0x22dc341813b08f5) (w 0x41402b40db9096 0xbf4143803a81c3 0x38e5a280568077 0x4160e081bf04b5))) (q (q (w 0x2d8a007c011001d 0xa5c0a94011815e 0x40c0fb87ae815f 0x2d6445987fc821f) (w 0x107414e8cda8227 0x4a624d81f08237 0x40c099c12d0445 0x1ff41d987ae8277)) (q (w 0xd240e841458faa 0x7e40c4827b0946 0x60e2da8c7682d3 0x62620d82ad0ac1) (w 0x313a04cc09f0131 0x152450a8c61083a 0x76619a8a7883a3 0xecc32b88af03a1)))))) (q (q (q (q (q (w 0x17542db87d10f52 0x152411f81d883a3 0x1b4a0e8c1d103b3 0x106c32b8001115e) (w 0x281424e82128003 0x127409441f78ce6 0x1dc37989f3079a 0x2b4c2f581f7041a)) (q (w 0xd741a8834f0506 0x1cd40008077855e 0x16dc3d482bf058e 0x106c3e8876f0f8e) (w 0x4a60e887cd0f86 0x4a20c4c6bd0311 0x19ec57741298baa 0x9dc0848cf10796))) (q (q (w 0x74620d816b18a6 0x99a094c129018d 0xcd20fbc38d066a 0x7e630b816f077e) (w 0x16d411188b30d36 0xb1c0ae420d8986 0x16c1eb816b041a 0x30ac06381291896)) (q (w 0x5ac0314129818e 0x10b420541298252 0x4a4063420d8722 0x22cc08988228253) (w 0x13b42778a068227 0x6fc2fe87848427 0x1c420e89f8837f 0x22c2dc86f918ee)))) (q (q (q (w 0x1f443d4832103f6 0x14f41e585d50f86 0x4a41088549051a 0x1be40388bda8117) (w 0x193c37583a5052e 0x22c3e187d10766 0x152429e83cb051a 0x1c62ea81290422)) (q (w 0x1c4094821112bd 0x6040e8805680e3 0x22e3e687c30422 0x22c3d482bf00ed) (w 0x106c16387350002 0x1dbc3e38c4b0f86 0x1de09480710f9a 0x1be4033c28500cd))) (q (q (w 0x130c26583970126 0xb1c030815d057e 0x75c02d83d70a7a 0x5ac10887cd00ee) (w 0x1a62038c12900e2 0xd1c1c08223063e 0x1aec05a89711266 0xf5c02d807d0132)) (q (w 0x1c62ea807080ef 0x2d6c2b0824502fd 0x145c188831506aa 0x1c60388c2a8117) (w 0x2e443694099831a 0x109414285f682ff 0x1ae03581688303 0xe920b4c54903c5))))) (q (q (q (q (w 0x58c14041d1852e 0x133c119874682c7 0x88c4b481e38986 0x205c038816f025a) (w 0x1f44094881f0f1a 0x15a10cc0990f7a 0x2040af80af815e 0x1c42a4821b0432)) (q (w 0xc3c3db415f87f6 0x1a0c1fd83b3021e 0x193c09682230c22 0x8660948071106a) (w 0xfec038810f0265 0x2640af821902da 0xe340b489d482bf 0x2da20a2c129028a))) (q (q (w 0x4b4111810f071a 0x5b40b780690433 0x57c0a2864f106a 0xa420a2c09900e2) (w 0x115c08986410836 0x1ef41c380651412 0x4a440b881f1046 0x19dc1fd81450132)) (q (w 0x5b441a86910c26 0xc3c1da881a82bf 0x1a440af82338926 0x5b430888350d06) (w 0xfec0968223021e 0x51403880990252 0x1e3440b81e282bf 0x27c61b8c2c83c7)))) (q (q (q (w 0xf5c068879b00ae 0x30da11bc875087e 0x8dc23f824580d2 0x78c11bc875087e) (w 0x40c51286110d06 0x1ef43fe812d0446 0x58a0f1c7d11046 0x1ebc3e18b8b021e)) (q (w 0xb64569424780e2 0x188462282af06ba 0x1dbc3d482bf0f9a 0x193c308884b0f8e) (w 0x22ec11b4263906a 0x1a4430886830f72 0x58a11bc16d106a 0x5b413182370612))) (q (q (w 0x99a0b1c0710252 0x22cc36984c30826 0x1bdc15a8382846f 0x1a40358b690bd2) (w 0x1a6c32c861702de 0x1ea43d9876b046e 0x58c080810301f6 0x4b4111824707ae)) (q (w 0x264094815f03c6 0x1ae0a2816b00e2 0x7dc1c68a6f0499 0x4061eb812d0a92) (w 0x1844341830f0265 0x1f8c04c821902da 0x1c40dd81290fba 0x4b204cc06b0faa))))))) (q (q (q (q (q (q (w 0x854502414580e2 0x514111415f8926 0x1f5404c817502be 0x1f743f1877300e2) (w 0x17a204cc06b0252 0x6ec1eb82b5025a 0x10fc03287aa828b 0x308443a82230082)) (q (w 0xd641c189dd0552 0x25c45b48381028a 0x6ec0b5805b07ae 0x4a403580710132) (w 0x28a40498a588083 0x196205840d0702 0x1524408821b02c1 0x1c60c8804080d7))) (q (q (w 0x2ed4160806b1625 0xac5264099899e 0x58e24986bd0d7e 0x58c2ad854517d5) (w 0x2643ef81750a2e 0x15ec3b987d500c6 0x5ac57581290fba 0x4c53080710fc6)) (q (w 0xe0c5b440998082 0x26403181bb028a 0x104094816b15d6 0xa0c1ae404180e2) (w 0x2660c987c280e3 0x712038c30500e1 0x19dc3368403070a 0x5c455c8613079e)))) (q (q (q (w 0x1a8c4298378828b 0x64e02280408323 0x25f402f82490749 0x15245428972838b) (w 0x8560da8c0883c7 0x86608185b50445 0x2ac648821518c1 0xbf42da82230236)) (q (w 0x3182055c7d102d6 0x46e04c841d03b2 0xf2c0e3804702b9 0x100426184c7098a) (w 0x1a44505811b09ba 0x314c30988350cee 0x1cd405580570d92 0x17543e387d1058e))) (q (q (w 0x31c50a816b0432 0x1bb40d8826a808f 0x163402280468157 0x5b2023c0c705fa) (w 0x312c0ecc23710c2 0x11c10c85b50446 0x31c17e858d008a 0x85636087fc808f)) (q (w 0xa2210cc08d1179 0x11c2ea816b058e 0x3c1498368808f 0x5f44728b8d1936) (w 0x5cc19f82da801f 0x11c0634173812a 0x9cc137820e808f 0x10444d3895a841f))))) (q (q (q (q (w 0x92664d880c848f 0x177a126cc9b17a5 0x11740fe4207840e 0xe1c32083b514ea) (w 0x205c3fe81130836 0x133c103887484c7 0x130c04981ce840f 0x81c5cd815d0bd2)) (q (w 0x207c131805b07ae 0x24e111804702d6 0x1fdc22c85170401 0x22cc4ef84210846) (w 0x124c0ec86d30466 0x11c11180450126 0x208c03b80ac8127 0x19dc34880931036))) (q (q (w 0x184c41a884b0d06 0x88c0818a250c22 0x1de0228047025a 0x81c34d81f902b9) (w 0x5ac02d83d7046e 0x1ebc5c8815e8127 0x4b43de82230126 0x11403b87b70ed6)) (q (w 0x1de02382fd0baa 0x4ea049c20f1105 0x1fcc04940ad8baa 0x1d45cf833f0fee) (w 0x5cc17b808100f6 0x2fa41198bd48127 0x1a0c45b816b0126 0x1a44309862f0c22)))) (q (q (q (w 0x5ca049c16d106a 0x207c5f48503048a 0x24c0eb81d909c6 0x11402b82750446) (w 0x2b40b686111382 0x24e023807705fa 0x1941c1842d04a9 0xf5c11b86911066)) (q (w 0x43c162406580b6 0x324c37b80650f5e 0x4b428b822311d6 0x24c3db87b90f7a) (w 0x1dc02b85d5008a 0x105a03bc04705fa 0x5f460440938156 0x62c0c7816b0126))) (q (q (w 0x2ae501880c8127 0x1a457080b502f1 0x2fac0b982df0a9e 0x11c0b58417198a) (w 0x6c0098a610206 0x1754049805705fa 0x2aa056c077031e 0x1d0426782c11506)) (q (w 0x2ae023816b0bca 0x2a0c501800b0ef5 0x133c0a3814b0582 0xe8a087c71f0e76) (w 0x2d44b88179056a 0x204087814b87a6 0x2ac0f6817300d2 0x5ac0c2818b015a)))))) (q (q (q (q (q (w 0x4c5308103008e 0x24c02b82fd0036 0x80a03bc0770baa 0x1da055c2fd09f2) (w 0x645dc40ad842e 0x7141d282a10536 0x1dc05685d50a92 0xca4007828880ef)) (q (w 0xe7c1c78b16815b 0x4d44fe83350ee2 0xb1c1ed83d702ba 0x88c096810f8422) (w 0x11c0b580ef0206 0x57e03b82fd0f52 0x88c0878135014d 0x5ac10883db03b2))) (q (q (w 0x4ca053c0450fa2 0x1f440af80a703b2 0x29e0238077008a 0x6d40ed84390791) (w 0xe644278caf01da 0x12140bc8771007e 0x2a1424084510896 0xb1c0128855051e)) (q (w 0x2e8438c803b0422 0x1f443e680a70f86 0x3bc02387cb008a 0x1dc3d481030446) (w 0xfe03b824f05fa 0x184c1e589191475 0x80c01281711572 0x29c3e182fd0422)))) (q (q (q (w 0x1f4402387cb0a2e 0x2e22076c077008a 0x3b4096822318ee 0x29c3e18099007e) (w 0x11402387cb0f9a 0x10c657403f80ee 0x112c0f78179036a 0xa3c319833108a2)) (q (w 0x75c3e18099057a 0x145c10882c7004a 0x7b402287d10f9a 0x11c3e5803f00ae) (w 0x1c64081822301de 0x1dc17e87a901e6 0x75a021c077049e 0x217435740ed8422))) (q (q (w 0x7b40eb84e309fe 0x512087c7cb00ae 0x2ae422e83df009e 0x314c5f782c5069a) (w 0x10c08787c30132 0x1f3428b87c702d6 0x15c0f680450fa2 0x1f2c17e87a9007e)) (q (w 0x2b201fc04700ee 0x25c2021c07702d6 0x1a1c23e83810432 0x75c27184ff0d5a) (w 0x145c021805703da 0x1f4402387cb0f9a 0x2984081804518ee 0x1be417e87a90026))))) (q (q (q (q (w 0x5ac01f8289031e 0x24c02b404380ee 0xe1c342867719ce 0x10c3e18099061e) (w 0x1143e880470f96 0x1ea40098a610206 0xfe03b803f05fa 0x1dc17e813b0f51)) (q (w 0x10e02380a701da 0x104c17a85c109bd 0x9a4308856f116e 0x1be4037838902e2) (w 0x217428a869b04e2 0x15c0f68043021e 0x1ea402387cb014e 0x1dc02287d105fa))) (q (q (w 0x280c4894043807e 0x1524146829503c6 0x93c027c0450422 0x1ea402380f30e32) (w 0x1dc021803f05fa 0x7420989f880df 0x31d414a80250796 0x13c14680ab1146)) (q (w 0x13e3e180450422 0xae2049c217007d 0x18d417b82270006 0x18442f588b70c4a) (w 0xd3411c83030616 0x314c60288cf0d92 0x13c049805703da 0x5ac02187c300de)))) (q (q (q (w 0x11c3e5876f0f8e 0x1143e882fd0f52 0x3142001c03f00ee 0x1f0c18786890c2e) (w 0x40c37c8057022a 0x63c1448329001e 0x5ac001801314c2 0xbf43d480470f96)) (q (w 0xfc03b80450fa2 0x99410a897a8007 0x3e3fc87f70ffa 0x1f2c3e180c10df1) (w 0x9c05083ba807f 0x42c5bc402787ae 0x26e441c89cb0242 0x25c2021c3fb00ae))) (q (q (w 0x22444b2809d0242 0x94c0eb8151039a 0x16c17e83d70086 0x20e40038b788087) (w 0xc641348366808f 0x88c3b080650926 0x2e1c096875f0202 0x11400187650532)) (q (w 0x29bc4ea404f8086 0x1be1c681f70a92 0x1de27c8ca10519 0xa42049c0030531) (w 0x106c5ac83870426 0x1c9a053c491091e 0x2ae03e86bb160e 0x15c01f803d0445)))))))) (q (q (q (q (q (w 0x283c50f8c9b1406 0x312c10f8ba11922 0x28542ea870516fa 0x1dc0278093008a) (w 0x77c365403d8422 0x23c3d1403f86fe 0x3b658386ce815b 0x3242079cb050261)) (q (w 0x11ec2ba864b023a 0x3ce2ea80f301de 0x7bc1e589430abd 0x4c403480890802) (w 0x42c098410f82f6 0x11ec2ba864b1922 0x15c01f810f01de 0x1a0448c884b01e6))) (q (q (w 0x1a4434a86930dd6 0x312c153811b076a 0x24c50a85d516fa 0xf42da82230b52) (w 0x59c5dc403f809e 0xfc07f884300ee 0x124c061403d807a 0x1d240968223179e)) (q (w 0x32fc5c3875f0eae 0x1143b2403f8006 0xc01e804f007e 0x2e605c8b6280ef) (w 0x17e06b821700be 0x93203bc03d00ee 0x79c05640d7941e 0x1c7c1328955190e)))) (q (q (q (w 0x1fdc28b803b01ae 0x2f4a06bc7f90ffa 0x1c7c63c8a03141e 0x2f5464989550dfe) (w 0x88c24980d700ae 0x1fe43fe8517025a 0x217a079c2fd0fee 0x922015c4930056)) (q (w 0x324168410f941e 0xc3422d812b05e6 0x34c064c0f70c96 0xac08781158e4a) (w 0x1a04419884b023e 0x1a4434986090c8a 0x124c17e83b50d36 0x65c05687088237))) (q (q (w 0x1aec07b8b05005e 0x46c03e881b0156 0x124c17e80070076 0x48c0aa81d2805f) (w 0x2b60a8832d1752 0x2b4406838b156d 0xac08a8493141e 0x1a04419884b023e)) (q (w 0x1a4434986090c8a 0x124c17e83b50d36 0x1a2432280c48057 0x1aec591825d0e4e) (w 0x1594061868b02aa 0xac03e87851036 0x88c249802f00ae 0xf403b80f3025a))))) (q (q (q (q (w 0x1c076402b809e 0x31e4501831c805f 0xbc02b80c10e1a 0x30c5b78a0f02a2) (w 0x106c0968223070e 0xac40f878d1046 0xf403b80f305fa 0x31c01e80e7009e)) (q (w 0xae01e805f007a 0x106c59181550d75 0xbf4283403d8d16 0xbf4015858c80ef) (w 0xe1c48280c2815b 0x1edc3b5812d0446 0x2e4405680c705fa 0xbf4015804f0f5e))) (q (q (w 0x5045ce83ec809f 0x20ec2a4805f00ee 0x13c17e80030e9e 0x16ac63a402b8056) (w 0x16d4257404f846a 0x2cd42e387050aea 0x1a4c18686811096 0x224c0228c4b0d22)) (q (w 0x1f3438c86f9009e 0x75c0508224809f 0x2712056c2110406 0x13a060c0a103d6) (w 0x24c0d681ab0baa 0xf5c060404f8056 0xc6417f86f48183 0x88c261849309c2)))) (q (q (q (w 0x16c1eb812d02ba 0x1d845c387650ebe 0x6d40d581b10de2 0x3b6027802b0006) (w 0x2d3409680650445 0x1d845c387650ebe 0x176a079c00305fa 0x1644050854513ba)) (q (w 0x145c3d380570ab6 0x1a5448c872b030e 0x5dc4b8411589be 0x1c9208dc7f50702) (w 0x1a041eb811b022a 0x1c9a08ac4df0d22 0x1a4434081150236 0x31c01581ad09be))) (q (q (w 0x3cc0968b6f0446 0x15a08ac0ed009e 0x145c07b83810d56 0x187c37689d50182) (w 0x30620984250e1a 0x30403e8c250d75 0x104c43487670dd2 0x31c0968223022a)) (w 0xac07680f3035a 0x30602780e7009e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97020761645101567757778973),(1,12953534495),(2,1787947744971800582),(3,1035927981598695563),(5,98967590600839),(6,132505983500321),(7,7626800101776549234997265286414391),(8,16174719090),(9,1761313),(11,14362787926),(12,15839174770),(13,12214255649),(14,16174940336),(15,118210385412143),(18,14429347855),(19,113811198836895),(21,106115355639840),(22,1116995523670302840),(23,5030607089136267413620159530811512),(27,14362878139),(29,126456790638765),(30,72543149951592582007627855),(31,594273485657973654206194532384),(32,136352328269855),(33,932351238221332639),(34,2039994),(35,69520872399639043487555718),(36,119309226369078),(37,91284893901607603404111910),(39,8855306452370966634528),(40,1035933477075992609),(41,1974389),(42,954876934013198478),(43,1425454),(44,4132543599405718667321),(45,1695883),(46,1292589724481404966),(47,132504104681586),(48,1695927),(49,864793393640661025),(50,4198919345478535525787975625138208),(51,508957339790278673),(53,132502493732978),(54,14508844018487257410486286),(55,1974479),(56,11806425149669825126432),(59,106114617434166),(62,16107331696),(65,86743637538542289527496718),(66,6457072074813548388382),(67,1040434330005020807),(69,7464226349789276661827273373458466),(73,106115355623539),(74,2029367048982220685326),(76,1080977172749492282),(82,12953542770),(83,7464798344880946989628007629053984),(84,129754922918058),(85,72542006257966909641064472),(86,74961887250728304887718003),(87,1085497266796634158),(88,463043376060961994285355622414),(89,105563586494497),(90,13893181582),(91,1017916332405285031),(92,16175095922),(93,7859263322892843270280),(94,596758430023418982762189094944),(95,14351922699557398528015),(96,8855369506618805248032),(97,2312449737063961341988688768548896),(98,93696215596118192817561625),(99,1892466),(100,511836193113302419508598090665426566774809),(101,132506319282351),(102,56831271426894235268499945912483307554),(103,12953452577),(104,120960172245126),(105,846820506821127387566534443087),(106,463015871227637802397853810719),(107,337599989490908801705052376460262126501943),(108,990891985593319539),(109,1042382087327481035551121268758),(111,299607786041985620508739362830),(112,7600882780329646809134),(113,124258371461166),(114,7747992842361058353166),(115,2039922),(116,34155991723241357808361504),(117,247723820377620494),(120,14430060714),(122,1080972771884908625),(126,11437373171306787553299),(127,1974445),(128,132506587881586),(130,166029410197518),(132,68311761801783068609339406),(134,1117024664419754118),(135,69520355859278132961026150),(137,106394622792125093753053216),(139,127007485976711),(140,83567246057496),(143,1612415116274950179),(146,23878683261842329021177881),(148,1117019714067316767),(150,1761394),(151,62265066808017147323080719),(152,102265252790330),(155,19442231328228242143259605249863049250),(156,4381475898980263973644066373107848),(164,7084252366119948566561),(165,569517103240414112032039747698),(167,299616250293804026918689431584),(169,1085497266796888209),(176,132505379938449),(177,913636323205020597602447122466),(178,8486344547101800710190),(180,1117025214175772871),(186,1080977173152145472),(191,871582330806962871306274914336),(192,4169432570757491458065),(193,1117019713663868986),(196,68457675951880885056771376458869522464),(198,1499250),(200,824257699600539790),(201,12886425631),(205,4169450592853790425102),(206,1116998271174115361),(211,15503728827),(212,299614436425337644823962026018),(215,1841990940500246534),(217,102816485367922),(219,1040445325859733618),(220,569514684466311547505743290383),(221,105562713768000),(222,80273610948643),(223,11142914320168420458531),(225,819754100241612915),(226,132506319274158),(227,1747451636638908488),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,16174669969),(234,86871888109601),(235,124258706997422),(236,7637497029901569744918),(238,716156462586454049),(240,1116998270368808993),(242,23757471843),(244,14295916658),(248,1837523629186318408),(249,1085463728806281351),(250,864793393505976353),(253,100617059360889),(254,826974172487537725151187107910),(255,1035927981531660455),(257,1117019165787865203),(258,932325396946477086),(259,13892821106),(260,411077715827796721407849408258558233034758),(261,102816350888050),(262,1040445326933696657),(264,15436898419),(267,16174817455),(269,15839436914),(270,14362976371),(273,14362820694),(276,16712040562),(277,279804675123404139547209375778),(279,1080966727188471920),(283,1585380876408774688),(287,1085497268072161425),(288,12281651264),(291,69520872489714885332385934),(293,11437499269896189689875),(296,61058132980019911322763295),(302,6937178365188563638535128731017271),(303,16711909490),(310,111062755410088),(318,837755302262030369),(319,842273197957398643),(325,1085466478256726191),(326,9150670552327431503987),(327,7748141461148761579534),(332,102265185525790),(338,100063209373750),(339,1117010367815245913),(341,1035933477881298977),(345,842273197487636595),(347,614074480144493363152495763488),(351,9150449853955188408377),(352,14765432946),(353,1103511665843454066),(355,12483534963),(358,102262702489689),(361,74961518252782140718817432),(362,475417035532276995045563179055),(369,61146921975065661993044060364001869858),(380,995414279334707350),(381,103366958025213128301256783),(382,1581239),(391,12618117938602933084182),(393,11806758416042317692960),(395,1342132616232787978),(397,55315034689386229911437448),(398,9150548929847785488473),(399,1117024663345430617),(402,13097638680886774136866),(407,846820507706706249576388157522),(408,119311441690777),(409,111230326025547615587631152),(410,1810632),(419,14094516424),(422,14206428078128464511811598),(427,11806425149670160793647),(431,1121502422503882887),(436,810744701695393960),(444,810744151738220686),(445,16174948552),(446,2040021),(449,116562259992721),(457,8486434621845811880075),(459,1067469673812541582),(463,14564319436),(464,6309002671831451426830),(466,1974448),(468,106391301945799532226019358),(469,130568453148416927244681254),(471,1974321),(473,11807001641209125330976),(474,1585329197147611168),(480,299615645461887276137289482254),(496,13245271208861257801798),(501,105563720712225),(505,932350687727312960),(506,435806883542358030672054009992),(515,1080969475833340048),(516,105563317993505),(523,86871888756769),(541,11142743207571903340558),(544,2332724718724998253256490438705158),(547,96768164479022),(563,26297162157928485549760526),(634,9150670557827942711496),(636,16712081601),(643,100067303481398),(654,12886081569),(662,1121528809910419486),(680,106394622747093496196890656),(690,8855473096552094556231),(701,105563720744993),(707,13577312604387119996975),(710,102266796138550),(756,8486466158039661658246),(758,1974365),(762,31435871731116696058249230),(766,11142342363015744405542),(769,8855365002462174257199),(771,108202661326189092844003375),(772,3547417),(779,3547423),(781,26576044090),(788,3383599),(789,842269348726972551),(791,3481903),(796,596758433233301089616807788576),(800,391856603189739542),(802,3547447),(805,13872496542762075086873),(812,3547457),(819,3252579),(820,869297543158374545),(823,12618036865563303231567),(827,3481935),(828,3514703),(832,3383639),(833,3449175),(835,3514711),(837,131955220938833),(838,12323911273100780077126),(839,711649014735487006),(843,3023201),(844,1540347076943732806),(847,1035908187906162790),(850,7600878300365559554063),(852,299615645461855750389538013198),(857,102815478431790),(861,1080944184179867760),(868,10551893420373096783894),(870,1085494515534741673),(871,1116972981198831736),(873,1585333595127021600),(880,11806208973589243494429),(881,1445717610041311280),(885,3383631),(896,4464359791307088175129),(906,4169450597799847788561),(920,824246703410585742),(926,1072087206259336866963938205728),(950,819735405792378934),(952,837749804301860922),(963,299615645461891771489036132384),(970,8892195431967533416464),(975,4169432583401338306577),(984,129757540212911),(994,963872582959571002),(1023,34156139261164601313984526),(1047,113813011112078),(1048,11142342353119804121105),(1049,3383655),(1050,3383583),(1054,1117019161626460249),(1055,1117024659184681049),(1059,2941215),(1060,2398328957551801262094),(1061,3449209),(1071,13872496542763753201751),(1075,36573843430029008950460454),(1089,11142297321521979711530),(1092,3023151),(1093,11806425149669892284448),(1095,12322888959833657434129),(1096,932333094467477639),(1099,11437526296992653131814),(1100,36574175493948582075686982),(1101,1771099123350495289358),(1104,16175136976),(1105,16175087818),(1111,3514721),(1113,1585333595462623264),(1115,3449143),(1117,1585388572990169120),(1120,837756952402509882),(1121,1040449725315760209),(1123,34154552733070276633559054),(1124,26296534905579585715617823),(1126,2810167),(1127,195611453197918226425913270294),(1129,2810143),(1131,4169319985712998899729),(1136,3547439),(1141,1117010367546597430),(1144,129755929600175),(1146,19647258394225192422604814),(1147,1116980128024412280),(1151,463043376061025054576750100511),(1155,8486466157489234174016),(1157,13208413754460270542886),(1158,19647110820264355939139598),(1162,7084337941660231131169),(1164,3481969),(1169,11806208971939372072977),(1170,279794095989347741577211330592),(1177,968387732895285383),(1180,1040428282691068039),(1187,6862832853051513225232),(1189,8053899350),(1194,4464580488031405129753),(1195,1116976274834137143),(1196,1950102072515100703),(1200,13208332681418425950255),(1203,7852630109),(1205,1851531),(1208,13893157006),(1211,13577312604387052888111),(1214,16175087786),(1215,34156139315207796238442528),(1217,36574175471417386980343833),(1219,7084369466306188484638),(1220,100061531258905),(1221,2040035),(1229,1020120928945452853645846184016),(1240,864793393237540897),(1246,1080969473349263407),(1248,3449191),(1251,255041945181199821217651351566),(1260,6715263390866586460175),(1263,3247018815222586794006),(1274,10551929453568162258958),(1276,3246987288378746339342),(1278,15168299213),(1281,106114214731921),(1283,1657386792527921231),(1287,106115020095641),(1289,114363102478471),(1290,113262180851790),(1292,4169450606598021529670),(1298,1288077325875019807),(1302,3394597274163891191830),(1304,106114483224721),(1310,36573843362462369485094944),(1317,96768768688274),(1323,1657421977235554384),(1327,14764630091),(1328,14362001441),(1330,3394597262067920928797),(1340,1974492),(1342,136355885244596),(1346,1851597),(1353,1974498),(1354,105563586428961),(1359,824246703410520199),(1362,788210208669253766),(1365,11806208973588706598929),(1373,2271889873847502041422045460684834),(1376,15168299178),(1379,103366957998188231465033759),(1381,11031603344631304355874),(1389,13556883499),(1392,927828394320977935),(1397,105563720646689),(1398,26296202859679909463449614),(1399,1504264403250921486),(1401,34155991790799201449361446),(1402,7600923336362504347663),(1405,1933405),(1407,9150449851754554531870),(1411,788217906391621767),(1413,102816149790890),(1420,9150666030035837517881),(1425,87421443252359),(1426,36574175471417937340137497),(1432,837755296490463257),(1433,13893156879),(1436,788217355763310608),(1450,96768768532615),(1455,8892141388778314014750),(1456,16712040629),(1457,1999089),(1460,13960339598),(1463,136353804386393),(1466,31133086873890827478319136),(1470,131953878524016),(1471,1855545175863590960),(1475,127004197142558),(1477,9150512907648506642489),(1480,1080977172481056822),(1482,108202698242195238399959087),(1487,8855364983772758269967),(1488,36574175471417386913234969),(1489,13872496536164938293303),(1491,12322934004626561294350),(1494,1116991675178483832),(1495,1035945575932084363),(1500,124806650757288),(1503,13872496542763753201720),(1508,105563787673664),(1510,8855148803289835233310),(1511,8486430102296889712670),(1513,927840490828922958),(1514,8486430115490425069607),(1515,9150512902143969075257),(1517,1504245711217238030),(1520,5756068778414351368225),(1522,85772108693537),(1524,9150620988537844391975),(1525,1933469),(1528,12322780866295170981919),(1529,100949106358957323512569887),(1535,11806425149670160719904),(1538,23878056036510077672480790),(1540,106114617442449),(1554,13960339591),(1557,105565599457344),(1563,13892698183),(1566,1974429),(1571,886401642303803698614343491631),(1573,136351925076083),(1584,102264246001680),(1586,86871888822305),(1595,1117010367815032890),(1596,106114483216529),(1601,927827295346475041),(1602,1080949682677350433),(1608,102264782872600),(1609,4169432583401271197713),(1613,869290946692645017),(1618,8855473062466562695215),(1619,15975173134247602159645),(1622,127007485706375),(1625,927847086018904097),(1626,1085462078800461854),(1629,2066283055127843823638),(1631,1080977170870444062),(1636,8855473083357954695207),(1638,1080949679992610849),(1642,96768432914478),(1646,716156463458951214),(1656,238046415151118),(1662,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x304001803f0ec9 0xe1c061403f809e 0x1c94064881e81db 0x3c08f80ed01a6) (w 0x191434088331096 0x1a6c34886930c12 0x3e1118b6f09be 0x1a2c0d582fd025a)) (q (w 0x304015803f035a 0x13c0638045009e 0x13e2ea805e807f 0x30601f80030ea2) (w 0x712064c299170d 0x84405c40d3842e 0xada05cc03f01a6 0x2d8c26185910baa))) (q (q (w 0xac0d584f914f2 0x30401f80b9018e 0x31428b8726807f 0x30628b825c8173) (w 0x15a062c25303fd 0x27c02b40d38462 0x26e04d8056813f 0x15a051c2530145)) (q (w 0x23c02b40f384c2 0x2860508056811f 0x15a07bc8f100ad 0x2c1c02b4115954a) (w 0x47652580568237 0x15a08fc36900ad 0x2d5402b41219672 0x4ae58580568247)))) (q (q (q (w 0xa32099c62b00ad 0x94c0eb413584a6 0x50612981c48277 0x15a0a2cc0900ad) (w 0xde402b415d9272 0x59e64d805682bf 0x15a0b5c50700ad 0x1ec402b416d845e)) (q (w 0x32e065805682e3 0x15a0b9c1f300ad 0xfcc02b41778d9a 0x216042805682f3) (w 0x15a0c2c28b00ad 0xe4c02b4117822e 0x21e0438056830f 0x15a016c02d00ad))) (q (q (w 0x1c02b418b83f6 0x63e48a8056800f 0x15a05bc0b700ad 0x9c02b403b8076) (w 0x1de03b8056804f 0x15a0cbc253036d 0x64402b40d781ae 0x6c60e880568323)) (q (w 0x15a017c02f00ad 0x91c02b4047808e 0x2ae0558056836f 0x298202bc10f00ad) (w 0x28c4136410f8026 0x319420b8a0f1406 0x24c1eb817d040e 0xf840d441c5807e))))) (q (q (q (q (w 0x5140f68b9510ce 0x15141218beb082e 0x32fc0b18a070ac2 0x5f40e28757179e) (w 0x43c249875b0e92 0x1d7c3b287610a2e 0x24e01f80030126 0x362a4800d0bc1)) (q (w 0x24e0228093007e 0x10a04bc097175d 0x10e049803f02fa 0x145c08f816314ad) (w 0x46c50780ab037a 0x49c0a8802f02ce 0x51434582fd000e 0x133c169402f8076))) (q (q (w 0x47e0be8be50157 0x51408f802f00ad 0x80c01d810f02fa 0x5f406b801305fa) (w 0x10c049803f021e 0x1b3c62386ba805f 0x283c5918a0317a6 0xee63c815502a2)) (q (w 0xc74419803d1335 0xec5e986cf0d76 0x5445078b231406 0x2a01dcc7902aa) (w 0xfd4261829f0582 0x5ec0778023145a 0x106c0a88be10112 0x2ac6418c85070e)))) (q (q (q (w 0x31e40be8155021e 0xb1c5988c908017 0xec5b7800b0baa 0xfc087801302fa) (w 0x50c39d400b8126 0x1b3a011c6ff0332 0xee09786bb0d52 0x33c0348269138d)) (q (w 0xe1c01d810b02f6 0x5440f6810f0046 0x1a2c08f815502fa 0x10c049803f0016) (w 0x2c8c34f400b805e 0x1d02011c15502a2 0x5f439281950156 0x6640a18740805f))) (q (q (w 0x2c01780230e0e 0x17a005c093007e 0xfc00982fd0406 0x324005c0450016) (w 0x2c8c3b840238006 0x1cd40ca8c9102a2 0x5542ea82c704fa 0x8c00580c7007e)) (q (w 0x145c2c682a48017 0x26244c58c930f7a 0x1bdc037813b0f72 0xac0d58717035a) (w 0xc3a780770036 0x1c52011c00b05fa 0x27e41e582790876 0x137c34d88e100e6)))))) (q (q (q (q (q (w 0xbe00d841d0942 0x1ea4017804f0f71 0x1ebc03b81ab0e2e 0xac0d686f70046) (w 0x2c001874f0036 0x1143de400385fa 0xe00582fd0006 0x2bac0a382050295)) (q (w 0x1b64457823703aa 0xbac09680171746 0x1d7c28b80030ea6 0x1043b287610532) (w 0xbec066400b8006 0x22bc1da84d9021e 0x1b4436c86eb0d02 0x1d62011c5170b92))) (q (q (w 0x32fc0118493025a 0x1d8414c800b0eae 0x2bfc3af87650e92 0x2e17580030082) (w 0xae00180410531 0x2bac0088b5f02a5 0xea400b402f8a92 0x195c45781b1025a)) (q (w 0x152410d802f0766 0x1d4c175800b0056 0xee00180410eca 0x4b42718607002d) (w 0x193c419803b0282 0xbac10d802f0766 0x1bc3ab85490ea6 0x1d943af800b0056)))) (q (q (q (w 0x137a005c0030082 0x68c0d280f5107e 0x48c223817b0066 0x193c348835d04d2) (w 0x79c1348446805f 0x2c17580ac8077 0xfe0018c2a807b 0x32446308b230261)) (q (w 0xb1c0fa8ba10302 0x1f2c3e687c30a2e 0x175401f83090006 0x10e625803d0016) (w 0x1be4375802517b5 0x1f0c1d981b10c9e 0x4c45183cb0fa2 0xbac10881350406))) (q (q (w 0x1754021803d007e 0x4b40328016807b 0xf40c086f90087 0xc17582bf0f7e) (w 0x13e3e587d10a2e 0x5f44d8811b008d 0x2c1758003009e 0x1e1c0968c76808f)) (q (w 0xc17582bf0f7e 0x104c2b0404f8fa2 0x1b5c1c08919081e 0x1f145d1894710ce) (w 0x13c009810f0342 0x145c02381ed04ee 0x1f343e887bf057e 0xc02082eb0f96))))) (q (q (q (q (w 0x5e2023c3fb007a 0x124c64940578006 0x4b402187d70df6 0x15202fc5170006) (w 0x7741a380310176 0x20bc20885e9152a 0x1c6c1eb81bb0286 0x5f4009810f12aa)) (q (w 0x145c02b81ed00be 0xc3ee87e30fbe 0xc6005803d05d6 0xd1c1c086810d31) (w 0x8dc05a89710d22 0x5c02bc49307ae 0x284175803d025a 0x5f4013405f8016))) (q (q (w 0x5a013c00b00be 0x195c457812d046e 0x17e18482eb1116 0x5c35d809d00ad) (w 0x17c03e812d00b6 0xc4005803d05d6 0x30dc433405f804e 0x2a5428b81ed0122)) (q (w 0xc2400181430556 0x1ce0a18ccc80cb 0x17c087849300ca 0x9e018800b004e) (w 0x7a41cb82c30bc5 0xf5c05a8335068e 0x17e005803d0142 0xd2c1c08b3311e9)))) (q (q (q (w 0x50c27187470a06 0x9dc39e813b0d5e 0x224436740659046 0x67c04b8119027a) (w 0x1940be8013033a 0x9c40f805f17d2 0xbac00180470062 0x4b43eb40278016)) (q (w 0x5d43ea82cd01da 0xc600187730fba 0x337459181070229 0x60438c86f9011e) (w 0x1f2c04c8517164a 0x225c01d835c808f 0x1b6c19d86590c8a 0x5c2498ba3147a))) (q (q (w 0xee18482eb025a 0x60401d81510241 0x1d0202fc3090a2e 0x15440a1869b194e) (w 0x106c005803d025a 0x11c02f80270fee 0x1c01e80310612 0x11e005802705d6)) (q (w 0x196401786e10e85 0x2c8c06086890d02 0x4b400b80ed0d16 0x1aec04d803b059a) (w 0x1e1403e881b0ff2 0xc418480470f9a 0xbac0038027007a 0x42c0a4402f8016))))))) (q (q (q (q (q (q (w 0x50c0a8817b0166 0xee0be80030376 0x46c0a8818f0229 0x5f4001819f0232) (w 0x1c01e802f0076 0x23da017c00b05d6 0xbc175800b000e 0x131c37581fc8077)) (q (w 0x1c3437080670c9e 0x12440a18b230e8e 0x3c1c380ed091e 0x1f8c01d812d002e) (w 0x106c40b878d0006 0x9c40f88230ffa 0x1f44175800b007a 0x29c00b400f805e))) (q (q (w 0x22bc26f803b825a 0x195432b86eb1232 0x1d1c1428aab0c9e 0x23dc59181430e1a) (w 0x1c01e800f12ae 0x1f8c3e8800b05d6 0x1ff420d881f0006 0x3e0178823004e)) (q (w 0x3c023c1430339 0x3e0058003005e 0x13c441833f1249 0x193c314827703da) (w 0x4b42a8402f9116 0x22bc01787f70836 0x9c01e888b0cae 0x233412e402f801e)))) (q (q (q (w 0x1a2c591881b0172 0x5c1c380ed10ce 0xc2435d82cd025a 0x332440d807d0f0a) (w 0xbc0aa87f905d6 0xf401883090016 0x19b2017c00f004e 0x19e434680fd000a)) (q (w 0x1abc35683e10c8a 0x17d4485804d00fe 0x241c28b81ed15e6 0x1f743ef81750faa) (w 0x1600187bf0ee6 0x1f0c1ab833b112d 0x1b6c1c386590c8a 0x145c0f68ba310ce))) (q (q (w 0xaaa018c4930612 0x1ca026c0030286 0x14005804d0062 0x3c0178013021e) (w 0xec1da4005804e 0x1cf433d869b0d8e 0x207c3fe87d105d6 0xc3f1882304ee)) (q (w 0x9c0078005008e 0x1601e800b0006 0x72007c03d0202 0x30c209841d0f2a) (w 0x1f743ea89070926 0x1b4a00ec0030ee6 0x22bc013c493017a 0xc61d9802f8cae))))) (q (q (q (q (w 0x1524007801d0612 0xf4002812d002e 0x2bc28e401d85d6 0x152400e803d0436) (w 0x63a00ec003000a 0x640af403b82a2 0x7447b809b02e6 0xf400582eb000e)) (q (w 0x1e002854901fe 0x22cc05f8459038d 0x106412c80fd0cde 0x191434388af082a) (w 0x1abc35680ed11c2 0x7c00b86070926 0x4043ea83a504d2 0x1f643ee87e303da))) (q (q (w 0xbac00187bf0ee6 0x1c0a084e3007a 0xf40964019800a 0x740138016803b) (w 0xecc1848657115e 0x64002854905d6 0x1cf43578606803b 0xe940968269002e)) (q (w 0x1f4440f81010ffa 0xf41758019003a 0x14003814109c6 0x2f241e380348033) (w 0x22840b484f5018a 0x86c1d281610546 0xc3c37d80ef0376 0x1ab433c8687111e)))) (q (q (q (w 0x1f8c08087d50c0e 0x2c17580030fba 0x5042718549007a 0x640878005000e) (w 0x441518bd2803b 0x14c2e340359966 0xd430388330da2 0xe94184810f01fe)) (q (w 0x43c0018493009a 0x2c007814109c6 0x640028007007a 0x1ac5d64007803a) (w 0x6400381e10022 0xc01e800501fe 0x46c4604005808a 0x5f400189b103ea))) (q (q (w 0x2e2478058800f 0x4a43a881170261 0x3e00285d50006 0xa14630815d0261) (w 0x1cd4000835d04d2 0x1f343e18751058e 0x1f1c3e887bf057e 0xbac2ea80030252)) (q (w 0xa62007c005001e 0x4600180050252 0x44003c5d5000d 0xbc00b400f801e) (w 0x662a480308023 0x6600c85b5002d 0x1d4c1758765130e 0xc0028129001a)))))) (q (q (q (q (q (w 0xbac00c400d801e 0xbac3e887bf057e 0x17540078003000a 0x5a003c00d000e) (w 0x8dc1eb84df1186 0x1f1c00087c30306 0x1cd432b88af0fa2 0xafc3e6888b058e)) (q (w 0x1400382eb0f7e 0x7d2003c5d50006 0x1c006c003058e 0x16d400240078baa) (w 0xafc2a483b30022 0x175400182eb0fa2 0x32003c03f000e 0x12003c0070baa))) (q (q (w 0x142d48007018e 0x1e2a282e2800b 0x8a4261854512fd 0x1840b5400d84be) (w 0x1d3a007c02b000a 0xc020800500c2 0x440c6816a8023 0x5aa007c00f000a)) (q (w 0x1140074011800a 0x66002858c801f 0x10c4758c930ded 0x1ef428b801b001e) (w 0x1edc00c8005025a 0x7603080050f72 0x74002858d0201 0x640cb401d80c2)))) (q (q (q (w 0x114030801d001e 0x2d410680a2801f 0x16c1eb80d1066a 0x16b40c9874e803b) (w 0x14001802b005f 0x1040c6874e8057 0xbc01580050006 0x1f2a015c0050006)) (q (w 0xa9c50a814f0b6e 0x88c0078c4b0baa 0x1145be80190b72 0xaa01ac12d005f) (w 0x46017818d0022 0x1edc076800d11d5 0x1eac3b587af1722 0xbc00780050006))) (q (q (w 0x3601a82230022 0x34008c02f0319 0x1ee2006c02f018e 0x36002800d0022) (w 0xc6c00480850321 0x1400d81110072 0x18c0b1400982fa 0x43400482770ac2)) (q (w 0xfac2bd8aeb197e 0x34002801b021e 0x3c3ab87530e92 0x1043b2875f0a2e) (w 0x18c5c340098006 0xc020800d0006 0x2a7c08640098012 0x6c004801182fa))))) (q (q (q (q (w 0xf02015c005001a 0x4fc034803b05aa 0x144345813d0e62 0x32cc54a840903c2) (w 0x43c0be800f0006 0xac002800d0036 0x3400d85b70012 0x443b04009800a)) (q (w 0x3400d80030082 0x684384400f800a 0x3400187df001e 0x3400d80090b6e) (w 0x2a4c004c045000a 0x16dc00c400d8422 0x30f4004400d801a 0x9a457d8a64801f))) (q (q (w 0x4b447583a50a92 0x3c399834b0012 0x143d480030f56 0x340c64003801a) (w 0xce4001c0450006 0x37425e80d8800b 0x150c004c003068a 0x3600180d30422)) (q (w 0x2dfa007c0a50005 0x13fc4b8883302ea 0x7940f3803304d2 0x145c67e8cd502ca) (w 0x1f8c3ee81bb0cce 0x34c007861b0fbe 0x4600680050006 0x1bec13482410f3d)))) (q (q (q (w 0x62c09980f315d6 0x1f8c3ee8517021a 0x34c00882fd02da 0x164c11540118006) (w 0x2efc199855b0b2a 0x194c32a884b1232 0x1de43f983130a2e 0x15145eb87f90ffa)) (q (w 0x66001821102e2 0x1bac00b802515dd 0x281c50c86bd070e 0x94424401b8a2e) (w 0x354095801704d2 0x34c3dc87611632 0x2892015c00306a6 0x9436388090c2e))) (q (q (w 0x106c134828f0abe 0x1ef43b2812b097e 0xf5c01580190036 0x5c42a285430796) (w 0x34c108814d0af6 0x66001801106a6 0x1d0418480010625 0x207c40587f70003)) (q (w 0x15ec01580190f6e 0x8442a1814d07ae 0xc008835301a6 0x38c04f81cc8033) (w 0x61c1eb81b702b2 0x1fc200dc00301a6 0x1ebc3ab80d5025a 0xc00d83531716)))))))) (q (q (q (q (q (q (q (w 0xe1c09680168037 0x354402402b9132 0x1ee409687611632 0x2dd2017c00306a6) (w 0xf2c09680170926 0xac20d854501ee 0x174512402b8006 0x4b40f38017070e)) (q (w 0x1ef43b2802d19fa 0xc01780d30056 0x207c40580008057 0x6c017802b0f6e) (w 0x186c2bd866703ca 0x640088353029a 0x5b2000c0050006 0x1fda008c00301c2))) (q (q (w 0x1a413480110336 0x1acc07983cb07ae 0x5c405b85430a8a 0x40b680d30422) (w 0x6000818d0006 0x42d6800d01ce 0x360a680028003 0xa008c2bb0005)) (q (w 0x8b400140198366 0xae06980028037 0xa016c15b0005 0x55c001402f82b2) (w 0xd61a280028067 0x12a01cc20b0005 0x4ac001403b800a 0xfe13f8002807b)))) (q (q (q (w 0xa020c0a90005 0x2c400140438196 0x11e47f8002808b 0xa025c2b30005) (w 0x21c0014037806e 0x160028316809b 0xa027c6690005 0x124c0114003834e)) (q (w 0x1d7c3b28cbf15fe 0x8e3b087490eae 0x1d9440f8ac70ff9 0x5c19788eb0926) (w 0x4108804280a3 0xe40c2811c8087 0x402180350032 0x29c1da40018056))) (q (q (w 0x601980008033 0xe60e182dd06c5 0xd2021c00d0af5 0xb4017802b0396) (w 0xc203803e80a7 0x4015804d007a 0x1045dc403d80a6 0x5dc025897d0a92)) (q (w 0x31c000802b007a 0x600085b70002 0x241c3a984670f55 0x6e2015c01715ea) (w 0x9dc2fe82571106 0x9dc1848848807b 0x2e442b0404b8002 0x8ec565803a809b))))) (q (q (q (q (w 0x14e2d580168077 0x193c2be883312c1 0x1660f6888b124a 0x1611e8acb0009) (w 0x176158830105e1 0x2b0202fc0f90495 0x15144bb40638742 0x145c026406596c2)) (q (w 0x1ee43d780650f7a 0x13667886c700c6 0xf5c56089330391 0x13a031c96b005e) (w 0xb9453e404f836a 0x122c13485df06c6 0xe6c44d802905f2 0xdc2d5802500c6))) (q (q (w 0xbc56081c90442 0x7b42a84065805a 0x15412d806306fa 0x26f43178691011a) (w 0x5bc44d8613106a 0x104c11083d71146 0xbc56081c9184a 0x94202ac001005a)) (q (w 0x25c405a80170702 0x19402a8069004a 0x44fe83d7073e 0x20f432540558422) (w 0x13c39287010aee 0x235c1e5810880cf 0x19c6528707083e 0x206c3fb87411296)))) (q (q (q (w 0x212c23b82110002 0x16ac012816f0c22 0xe401a4067806e 0x96412d82690442) (w 0xd40f68066806b 0x5bc309862f1526 0x8440008037004a 0xe602a802f001a)) (q (w 0xc041a880070a7d 0x2ffc13b82210096 0x1f743a0803d1116 0x18bc48c80011036) (w 0x1e41a864f0c26 0xac23f82770ac9 0x7b404a82590afe 0x3400080eb000e))) (q (q (w 0x844549803900aa 0x18bc30886830206 0xf600b8a250c26 0x1c402e805f0411) (w 0x1fcc3bc8bff04ee 0x1ec5cf8af517aa 0x18bc327803d0102 0x18443098835116e)) (q (w 0x1540008017144a 0xf61088a930072 0x1c9c07783310915 0x1f7c58c81251976) (w 0x9dc00f404b8002 0x180c5f883810096 0x150c1e584bf0b56 0x7b412c825b0442)))))) (q (q (q (q (q (w 0x18bc33b8105000e 0xf4012816f0c26 0x1540068001150a 0x1e1088a930072) (w 0x8142098bcd0211 0x1a3c1eb8063184a 0x7e3b0802d005e 0xd8c134841b0ac1)) (q (w 0xe628b83ab05fe 0x1d5c01c85ab0ec9 0x18a447086bd003e 0xbc54980350ec2) (w 0x7b41088037004a 0x7e00080070ebe 0x1c42fe803b17fd 0x22242af403584ee))) (q (q (w 0x88420985451106 0xf5c5608c250a7a 0x19e45d380528073 0x964463863115fe) (w 0x9dc01c875703da 0x1b8a01dc0010ea6 0x9dc2fe8035000a 0x22bc35e8018800b)) (q (w 0x1431886290cf2 0x1641828301197e 0x9403c8017179e 0x9dc01c87570076) (w 0xb4549868f0ec2 0x7b400f8753005e 0x1c3a4875b0ebe 0x2a4a002c2110002)))) (q (q (q (w 0x2407840078422 0x260c3de4009806e 0x13c17f835f0e2e 0x20c413486f706c6) (w 0x24110801b04ae 0x1ebc0b786130c5e 0x12401b8065004a 0xb4017876d0002)) (q (w 0x1340e180448013 0x1ee413b87b70422 0x15c3de40198002 0x2da400b838306fa) (w 0x1a401286a513b2 0xbc00487ab0032 0x1edc3a780070f72 0x161088001000a))) (q (q (w 0x1e0e081bf0ee5 0x15242da80270eb1 0x32d41d98657115e 0x2bfc001875301fe) (w 0x1400180ff0a5a 0x1d6465f86d28013 0x222c32b88af0b6a 0x243b08aff0eca)) (q (w 0x400280030ea6 0x161a00cc0050b52 0x18a448c825715b6 0x6e13b864f0caa) (w 0x6c49185a915fd 0x25c4209808d0de2 0xf5c00e839d184a 0xc3a980010032))))) (q (q (q (q (w 0x260048761000a 0x6400dccad0039 0x14000800900d2 0x884020803e8013) (w 0x18bc1d2826904ae 0x16d400b89f50c26 0x2400285490002 0xdec2c886388033)) (q (w 0x2e2c11f854916c6 0x20457a8ae10ffa 0x1400180010032 0x142d485490012) (w 0x7e2da80048033 0x171c2e284971575 0x222c2bb82b11046 0x212c0818aed121a))) (q (q (w 0x27d441a864f0c22 0x1b411d8188804f 0x2c64184827717fe 0x20d4327802717ae) (w 0x5c08189f501d6 0x1400184fb003e 0xb600080190012 0x20d434881750da5)) (q (w 0x1f8c00f801713ea 0x240028003005a 0x124c06d402d8032 0xd7400b86530206) (w 0x180c3fe8b8b004a 0xc016808115ea 0x400c8009000a 0x962d480048033)))) (q (q (q (w 0x40c0ec40198032 0xe6034801a805b 0x14001802d0fc5 0x7c00b80250032) (w 0xe7c09c402d8012 0x34014808d0042 0x6c10e82ff12ae 0x6427d8027003a)) (q (w 0x18bc003802d004a 0x5c00489f50c26 0x40028003003e 0x6400280010072) (w 0x5a001c01900de 0x33c434d85b502fe 0x17b445940078f7a 0x1a6c3de80170013))) (q (q (w 0x1a9400385b519e2 0x94002874f0002 0x1a6c11b40078006 0x943de874f19e2) (w 0x1400385b5002e 0x400380390006 0x3ec4ef4003800a 0x108c0f88441035e)) (q (w 0x44c36984c7098a 0x16dc00140058926 0x662dc8002800f 0x53a00dc5ad0005) (w 0x1f8c3eb801d8926 0x7e3ee87df0faa 0x12e42ed85450ffd 0xa3c0848a7d0796))))))) (q (q (q (q (q (w 0x11c00880810836 0x4600082770422 0x136c199896710bd 0x124c34d86c70db6) (w 0x22c34b80048043 0x19646788bff00ea 0x124c00a87870042 0x1ff43f8873b021a)) (q (w 0x443fb87f30ef2 0x7c006800104ee 0x22ec52f400585fa 0x1a2434d8bf30cde) (w 0xc7c40d8cf10cf6 0x2e7c3fc8823100a 0x1c0018001000a 0x1d92002c01b0032))) (q (q (w 0x16e43ac85ad003a 0x1d5c003875f0006 0xc3a002c0050ec2 0x12006c6c911a6) (w 0x18400382111526 0xdc02180038006 0xe01980030026 0xc096400581ce)) (q (w 0x4600180c6800f 0x15243a780310ec9 0x3e001800e8027 0x2f5200ac1d917d1) (w 0x66464890d0102 0x206c4fa884712c1 0x6e3b08b9f0aca 0x1f54015843f051d)))) (q (q (q (w 0xc9200ec00115ea 0x233c0f282390602 0x27d4041834d180a 0x3324407801b0206) (w 0x1f7c5cf87850ff2 0x6e00080030ec2 0x2e2c1848be91809 0x40c00e82770032)) (q (w 0x6c01180170002 0x440018007002e 0xf0400b401b800a 0x1edc35282771722) (w 0x4b43de87b90f5e 0xc000801b0f56 0xd200dc0050022 0x32ec317864f0602))) (q (q (w 0x1e344118613106a 0x76451287e3102e 0x40c00a81030002 0x5600380170002) (w 0x1d843b284930f0d 0x763a98aff0ebe 0x145c07484131425 0x23ac3dc87b70eda)) (q (w 0x7400a87ab0f7a 0x16c0178007002e 0x44000801b07ae 0x343ee4015800a) (w 0x171a006c7d50fc6 0x37c5d18019026e 0x190440f83090926 0x1844425808101d6))))) (q (q (q (w 0x11f200dc1030d92 0xe1c5ca88cf0016 0x39420a801b03da 0x1a0c4e08051087e) (w 0x404086c90c22 0x62005c0170206 0x340058b8b075e 0x5c08185570002)) (q (w 0x440028015000e 0x1d4c57f80128017 0x5400380170016 0x1a6c004400b800a) (w 0x1ef43d7800112b2 0x1c00b800b0e9e 0x540378015000a 0xcc0218003031a))) (w 0x1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h77 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4117,(R u1 Z8 1),(R u1 Z8 1)⟩,Z967,(R (R Z1982 u47 47) u55 55),Z3397⟩,⟨Z320,Z1199,(R u123 Z2199 123),Z3716⟩,⟨Z530,Z1395,(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z779,Z1746,(R u123 Z2940 123),Z4005⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u48 Z2025 48),Z3495⟩,⟨Z346,Z1226,(R u48 Z2242 48),Z3771⟩,⟨Z562,Z1427,Z2671,Z3929⟩,⟨(R u48 Z797 48),(R Z1795 u97 97),(R u126 Z3004 126),Z4028⟩⟩,⟨⟨Z184,(R u18 Z1088 18),Z2067,Z3577⟩,⟨Z404,Z1274,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3829⟩,⟨(R u77 Z647 77),(R (R Z1468 u13 13) u31 31),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3091,Z4051⟩⟩,⟨⟨Z287,(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3635⟩,⟨(R Z483 u2 2),(R u82 Z1323 82),(R (R u48 Z2461 48) u64 64),Z3868⟩,⟨(R Z694 u13 13),(R (R Z1653 u94 94) u95 95),(R (R Z2884 u55 55) u64 64),Z3977⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z1988,Z3439⟩,⟨Z331,Z1211,(R u123 Z2216 123),Z3724⟩,⟨Z542,Z1401,(R u123 Z2628 123),Z3914⟩,⟨Z783,Z1765,(R u123 Z2952 123),Z4011⟩⟩,⟨⟨(R u65 Z125 65),Z1051,Z2041,Z3536⟩,⟨Z377,Z1231,Z2257,Z3787⟩,⟨Z574,Z1433,Z2681,Z3937⟩,⟨Z808,(R u34 Z1801 34),(R u127 (R u123 Z3049 123) 127),Z4034⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1103 82),(R Z2089 u45 45),Z3591⟩,⟨(R u1 Z415 1),Z1286,(R (R Z2354 u45 45) u62 62),Z3847⟩,⟨(R u77 Z652 77),Z1502,(R u126 (R u117 Z2781 117) 126),Z3961⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,(R (R Z3096 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z300,Z1182,(R u98 Z2152 98),Z3644⟩,⟨Z498,(R Z1337 u94 94),(R Z2538 u97 97),Z3875⟩,⟨(R Z723 u94 94),(R (R Z1657 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨Z922,(R u34 Z1922 34),Z3318,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3463⟩,⟨Z335,Z1215,(R u48 Z2228 48),Z3758⟩,⟨Z546,Z1407,(R u123 Z2640 123),Z3919⟩,⟨(R u48 Z787 48),Z1778,Z2965,Z4017⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1064 117),Z2053,Z3542⟩,⟨Z388,Z1239,Z2269,Z3794⟩,⟨Z612,Z1439,Z2695,Z3943⟩,⟨Z815,(R u34 Z1813 34),(R u127 (R u123 Z3056 123) 127),Z4039⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1121 82),(R u109 Z2103 109),Z3615⟩,⟨(R Z429 u13 13),(R u18 Z1297 18),(R u126 Z2374 126),Z3858⟩,⟨(R u109 (R u77 Z657 77) 109),Z1514,(R u126 (R u117 Z2788 117) 126),Z3965⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1880 109),Z3111,Z4063⟩⟩,⟨⟨Z309,Z1187,(R u98 Z2160 98),Z3670⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2912,Z3986⟩,⟨Z948,(R u98 Z1942 98),Z3327,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),(R u48 Z2016 48),Z3488⟩,⟨Z342,Z1222,Z2233,Z3763⟩,⟨Z555,Z1421,Z2654,Z3924⟩,⟨(R u48 Z792 48),Z1789,(R u126 Z2992 126),Z4022⟩⟩,⟨⟨Z172,(R u18 Z1077 18),(R Z2061 u112 112),Z3560⟩,⟨Z399,Z1260,(R u109 Z2307 109),Z3817⟩,⟨Z616,Z1447,(R u117 Z2736 117),Z3947⟩,⟨(R Z826 u112 112),(R u98 Z1827 98),(R u127 (R u123 Z3063 123) 127),Z4046⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3619⟩,⟨(R u77 (R u65 Z443 65) 77),(R u18 Z1306 18),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3863⟩,⟨(R u109 (R u77 Z663 77) 109),(R (R Z1629 u31 31) u64 64),Z2878,Z3970⟩,⟨(R u82 Z906 82),(R u109 Z1893 109),(R u126 Z3220 126),Z4071⟩⟩,⟨⟨Z316,Z1192,(R (R Z2191 u47 47) u59 59),Z3686⟩,⟨Z524,(R u123 Z1371 123),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u77 Z761 77),(R u98 Z1736 98),Z2922,Z3993⟩,⟨Z960,(R u98 Z1950 98),Z3337,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,(R (R Z1983 u47 47) u55 55),Z3403⟩,⟨Z328,Z1200,(R u123 Z2204 123),Z3719⟩,⟨Z531,Z1398,(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨Z780,Z1751,(R u123 Z2941 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,(R u48 Z2028 48),Z3496⟩,⟨Z347,Z1227,Z2247,Z3773⟩,⟨Z563,Z1428,Z2673,Z3933⟩,⟨Z804,(R Z1796 u97 97),(R u126 Z3010 126),Z4030⟩⟩,⟨⟨Z185,(R u18 Z1089 18),Z2068,Z3578⟩,⟨Z405,Z1280,Z2329,Z3830⟩,⟨(R u109 (R u77 Z648 77) 109),(R u77 Z1490 77),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z3092 u59 59) u64 64),Z4053⟩⟩,⟨⟨Z293,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3639⟩,⟨Z486,(R u82 Z1328 82),Z2488,Z3869⟩,⟨(R Z695 u13 13),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2898,Z3978⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3452⟩,⟨Z332,Z1212,(R Z2218 u111 111),Z3726⟩,⟨Z543,Z1403,(R u123 Z2629 123),Z3915⟩,⟨(R u48 Z784 48),Z1769,(R u123 Z2953 123),Z4012⟩⟩,⟨⟨(R u65 Z126 65),(R u117 Z1053 117),Z2043,Z3538⟩,⟨Z378,Z1234,Z2258,Z3789⟩,⟨Z588,Z1436,Z2690,Z3938⟩,⟨Z809,(R u34 Z1803 34),(R u127 (R u123 Z3050 123) 127),Z4035⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1109 82),(R u109 Z2091 109),Z3596⟩,⟨(R u1 Z420 1),Z1288,(R u126 (R u109 Z2361 109) 126),Z3848⟩,⟨(R u109 (R u77 Z653 77) 109),Z1503,(R u117 Z2782 117),Z3962⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R u123 Z3099 123),Z4059⟩⟩,⟨⟨Z302,Z1184,(R u98 Z2154 98),Z3661⟩,⟨(R Z507 u66 66),Z1341,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z3983⟩,⟨Z924,(R u98 Z1932 98),Z3321,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4147,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),Z2011,Z3464⟩,⟨Z336,Z1216,(R u48 Z2229 48),Z3760⟩,⟨Z547,Z1411,(R Z2643 u119 119),Z3921⟩,⟨Z789,Z1779,Z2968,Z4018⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1065 117),Z2056,Z3543⟩,⟨Z389,Z1247,(R Z2270 u112 112),Z3799⟩,⟨Z613,Z1440,Z2697,Z3944⟩,⟨Z817,(R u34 Z1814 34),(R u127 (R u123 Z3057 123) 127),Z4042⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1129,(R u109 Z2109 109),Z3616⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),(R u126 Z2375 126),Z3860⟩,⟨(R u77 Z658 77),Z1606,(R u126 Z2793 126),Z3966⟩,⟨(R u82 Z901 82),(R u117 Z1881 117),(R Z3123 u128 128),Z4065⟩⟩,⟨⟨Z310,Z1189,(R u98 Z2161 98),Z3680⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),(R u34 Z1723 34),(R u61 Z2917 61),Z3987⟩,⟨Z949,(R u98 Z1943 98),Z3328,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u48 Z2019 48),Z3489⟩,⟨Z343,Z1223,(R u48 Z2235 48),Z3764⟩,⟨Z556,Z1423,Z2664,Z3925⟩,⟨(R u48 Z793 48),Z1790,(R u126 Z2997 126),Z4023⟩⟩,⟨⟨Z174,(R u18 Z1081 18),(R Z2062 u112 112),Z3572⟩,⟨Z400,Z1262,(R u109 (R u77 Z2309 77) 109),Z3823⟩,⟨Z617,(R u61 Z1454 61),(R u117 Z2745 117),Z3949⟩,⟨(R Z827 u112 112),(R u98 Z1828 98),(R u123 Z3068 123),Z4047⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3620⟩,⟨(R u65 Z447 65),(R u18 Z1308 18),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3864⟩,⟨(R u109 (R u77 Z664 77) 109),(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨(R u82 Z907 82),(R u117 Z1894 117),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4072⟩⟩,⟨⟨Z317,Z1196,(R (R Z2193 u47 47) u59 59),Z3688⟩,⟨Z525,Z1381,Z2594,Z3903⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),(R u61 Z2929 61),Z3994⟩,⟨Z961,Z1958,Z3339,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4120,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),Z3420⟩,⟨Z329,Z1202,(R u123 Z2210 123),Z3721⟩,⟨Z534,Z1399,(R u123 Z2622 123),Z3911⟩,⟨(R u48 Z781 48),Z1752,(R u123 Z2942 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u48 Z2031 48),Z3517⟩,⟨Z349,Z1228,Z2252,Z3774⟩,⟨Z564,Z1429,Z2679,Z3934⟩,⟨Z805,Z1799,Z3015,Z4031⟩⟩,⟨⟨Z187,(R u18 Z1094 18),Z2080,Z3579⟩,⟨Z406,Z1282,(R u48 Z2342 48),Z3831⟩,⟨(R u77 Z650 77),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2753,Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R (R Z3093 u59 59) u64 64),Z4054⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3641⟩,⟨Z488,(R u82 Z1329 82),(R Z2513 u53 53),Z3871⟩,⟨(R u77 Z698 77),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2901,Z3979⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z986 18),(R (R Z2008 u111 111) u119 119),Z3460⟩,⟨Z333,Z1213,Z2223,Z3745⟩,⟨Z544,Z1404,(R u123 Z2634 123),Z3916⟩,⟨Z785,Z1770,(R u123 Z2954 123),Z4013⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1058 117),Z2044,Z3539⟩,⟨Z382,Z1235,Z2259,Z3791⟩,⟨Z593,Z1437,Z2691,Z3940⟩,⟨Z811,(R u34 Z1810 34),(R u127 (R u123 Z3051 123) 127),Z4036⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1114 82),(R u109 Z2096 109),Z3613⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R u126 (R u109 Z2363 109) 126),Z3849⟩,⟨(R u109 (R u77 Z654 77) 109),Z1508,(R u117 Z2783 117),Z3963⟩,⟨(R u82 (R u65 Z866 65) 82),Z1856,(R u123 Z3101 123),Z4061⟩⟩,⟨⟨Z303,Z1185,(R u98 Z2157 98),Z3665⟩,⟨(R Z510 u66 66),Z1344,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z3984⟩,⟨Z935,(R u98 Z1936 98),Z3324,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u82 Z1000 82),(R u48 Z2013 48),Z3465⟩,⟨Z340,Z1217,(R u48 Z2230 48),Z3761⟩,⟨Z548,Z1412,Z2647,Z3922⟩,⟨(R u48 Z790 48),Z1781,Z2969,Z4019⟩⟩,⟨⟨Z139,(R u117 Z1069 117),(R Z2058 u112 112),Z3553⟩,⟨Z395,Z1248,(R Z2272 u112 112),Z3800⟩,⟨Z614,Z1443,Z2699,Z3945⟩,⟨Z820,(R u34 Z1815 34),(R u127 (R u123 Z3061 123) 127),Z4043⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3617⟩,⟨(R u77 (R u65 Z437 65) 77),(R u18 Z1302 18),(R u48 Z2446 48),Z3861⟩,⟨(R u109 (R u77 Z659 77) 109),Z1617,(R u126 Z2794 126),Z3967⟩,⟨(R u82 Z902 82),(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3137 61) 63),Z4067⟩⟩,⟨⟨Z314,Z1190,(R u98 Z2163 98),Z3683⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨(R u77 Z751 77),(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),Z3988⟩,⟨Z950,(R u98 Z1944 98),Z3333,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R u48 Z2020 48),Z3491⟩,⟨Z344,Z1224,(R u48 Z2240 48),Z3765⟩,⟨Z558,Z1425,Z2665,Z3926⟩,⟨(R u48 Z795 48),Z1791,(R u126 Z2998 126),Z4026⟩⟩,⟨⟨Z175,(R u18 Z1083 18),(R Z2063 u112 112),Z3574⟩,⟨Z401,Z1268,(R u109 (R u77 Z2311 77) 109),Z3826⟩,⟨(R u77 Z645 77),(R u61 Z1456 61),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3950⟩,⟨Z830,(R u98 Z1829 98),Z3071,Z4048⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1158,(R u34 Z2128 34),Z3632⟩,⟨(R u77 (R u65 Z449 65) 77),(R u82 Z1316 82),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3865⟩,⟨(R u77 Z665 77),(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3974⟩,⟨(R u82 Z909 82),(R u117 (R u109 Z1898 109) 117),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4073⟩⟩,⟨⟨Z318,Z1197,(R (R Z2195 u47 47) u59 59),Z3704⟩,⟨Z528,(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z777,(R u98 Z1742 98),(R u61 Z2930 61),Z3995⟩,⟨Z962,Z1959,Z3359,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1985,Z3422⟩,⟨Z330,Z1210,(R u123 Z2212 123),Z3722⟩,⟨Z539,Z1400,Z2624,Z3912⟩,⟨Z782,Z1763,Z2946,Z4010⟩⟩,⟨⟨(R u65 Z118 65),(R Z1048 u53 53),Z2040,Z3524⟩,⟨Z352,Z1229,Z2253,Z3784⟩,⟨Z565,Z1432,Z2680,Z3936⟩,⟨Z806,(R u34 Z1800 34),(R u127 (R u123 Z3045 123) 127),Z4032⟩⟩,⟨⟨Z194,(R u18 Z1095 18),(R Z2085 u45 45),Z3589⟩,⟨(R u1 Z414 1),Z1285,(R u48 Z2344 48),Z3832⟩,⟨(R u109 (R u77 Z651 77) 109),Z1501,(R (R Z2778 u53 53) u62 62),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3642⟩,⟨Z497,(R u82 Z1334 82),(R u117 Z2525 117),Z3872⟩,⟨(R u77 Z701 77),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2904,Z3981⟩,⟨Z917,(R u34 Z1918 34),Z3317,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4145,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3462⟩,⟨Z334,Z1214,(R u48 Z2224 48),Z3756⟩,⟨Z545,Z1406,(R u123 Z2635 123),Z3918⟩,⟨(R u48 Z786 48),Z1777,(R Z2963 u125 125),Z4014⟩⟩,⟨⟨(R u65 Z128 65),Z1063,Z2047,Z3540⟩,⟨Z387,Z1236,Z2265,Z3792⟩,⟨Z594,Z1438,Z2693,Z3942⟩,⟨Z814,(R u34 Z1811 34),(R u127 (R u123 Z3055 123) 127),Z4038⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1115 82),(R u109 Z2102 109),Z3614⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),(R u126 (R u109 Z2365 109) 126),Z3854⟩,⟨(R u77 Z656 77),Z1512,(R u126 (R u117 Z2787 117) 126),Z3964⟩,⟨(R u18 Z894 18),(R (R Z1877 u45 45) u53 53),(R u123 Z3107 123),Z4062⟩⟩,⟨⟨Z308,Z1186,(R u98 Z2158 98),Z3668⟩,⟨Z512,Z1349,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z3985⟩,⟨Z936,(R u98 Z1937 98),Z3325,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1007 82),Z2014,Z3467⟩,⟨Z341,Z1218,Z2231,Z3762⟩,⟨Z551,Z1413,Z2652,Z3923⟩,⟨Z791,Z1782,(R Z2990 u62 62),Z4020⟩⟩,⟨⟨(R Z165 u2 2),Z1070,(R Z2059 u112 112),Z3559⟩,⟨Z396,Z1251,(R Z2274 u112 112),Z3813⟩,⟨Z615,Z1444,(R u117 Z2733 117),Z3946⟩,⟨(R Z825 u112 112),(R u98 Z1826 98),(R u127 (R u123 Z3062 123) 127),Z4044⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3618⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),(R u48 Z2448 48),Z3862⟩,⟨(R u109 (R u77 Z660 77) 109),(R (R Z1628 u31 31) u64 64),Z2859,Z3969⟩,⟨(R u82 Z903 82),(R u117 (R u109 Z1892 109) 117),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4068⟩⟩,⟨⟨Z315,Z1191,Z2170,Z3684⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u77 Z752 77),(R u98 Z1735 98),(R u61 Z2919 61),Z3991⟩,⟨Z951,(R u98 Z1948 98),Z3335,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),Z2021,Z3493⟩,⟨Z345,Z1225,(R u48 Z2241 48),Z3769⟩,⟨Z561,Z1426,Z2670,Z3928⟩,⟨(R u48 Z796 48),(R Z1794 u97 97),(R u126 Z3003 126),Z4027⟩⟩,⟨⟨Z176,(R u18 Z1087 18),Z2064,Z3575⟩,⟨Z402,Z1273,(R u109 (R u77 Z2320 77) 109),Z3828⟩,⟨(R u77 Z646 77),(R u61 Z1465 61),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z3086,Z4050⟩⟩,⟨⟨(R u65 Z239 65),Z1161,(R u34 Z2132 34),Z3633⟩,⟨(R u77 (R u65 Z450 65) 77),(R u82 Z1322 82),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3866⟩,⟨(R Z692 u13 13),Z1649,(R (R Z2883 u55 55) u64 64),Z3975⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4075⟩⟩,⟨⟨Z319,Z1198,(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z529,Z1394,(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2931 61),Z3996⟩,⟨Z965,(R (R Z1979 u47 47) u55 55),Z3395,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
