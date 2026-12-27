import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96768768655502) (lf 5973401625) (lf 141838208024582)) (node (lf 927820697673220230) (lf 101167352135830) (lf 1621353597059530792) (lf 927820697673220230)) (node (lf 32437539397651) (lf 118211393167559) (lf 3350935) (lf 32437539397651)) (node (lf 1035927981531652230) (lf 43435675926542) (lf 100067235512366) (lf 1035927981531652230))) (node (node (lf 11208417415) (lf 32439284441139) (lf 50033282596890) (lf 11208417415)) (node (lf 3422740499) (lf 101717107875993) (lf 1941613) (lf 3422740499)) (node (lf 981870491076804746) (lf 14564270279) (lf 3350935) (lf 981870491076804746)) (node (lf 15637881001) (lf 114912656949392) (lf 1785946) (lf 15637881001))) (node (node (lf 11476770955) (lf 133603213598867) (lf 14832853205) (lf 11476770955)) (node (lf 1237015) (lf 846779546229620890) (lf 134156727894226) (lf 1237015)) (node (lf 213006) (lf 120410416455883) (lf 3342697) (lf 213006)) (node (lf 129205167022219) (lf 1089988771796639890) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 5301739535) (lf 12685090997) (lf 16242229475) (lf 5301739535)) (node (lf 118209782145171) (lf 12685107373) (lf 2007277) (lf 118209782145171)) (node (lf 56628540203047) (lf 5167996941) (lf 133050571571216) (lf 56628540203047)) (node (lf 12685025453) (lf 48934106587159) (lf 12685025453) (lf 12685025453)))) (node (node (node (lf 9799024774) (lf 3288719401) (lf 5973286937) (lf 9799024774)) (node (lf 114910844559501) (lf 1515577) (lf 1925227) (lf 114910844559501)) (node (lf 6107127827) (lf 118210990497927) (lf 3178789) (lf 6107127827)) (node (lf 3825606697) (lf 114363102478478) (lf 117659958689846) (lf 3825606697))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 120960977617098) (lf 84122371432583)) (node (lf 12013707411) (lf 1531963) (lf 130307833036972) (lf 12013707411)) (node (lf 1286173) (lf 15638077641) (lf 3342661) (lf 1286173)) (node (lf 58827026571307) (lf 63227757748243) (lf 58827026571307) (lf 58827026571307))) (node (node (lf 13624270987) (lf 3825639475) (lf 14832853149) (lf 13624270987)) (node (lf 5838675991) (lf 102816283967642) (lf 2007157) (lf 5838675991)) (node (lf 10805805200) (lf 129206375243915) (lf 3252619) (lf 10805805200)) (node (lf 1417261) (lf 5973385299) (lf 1417261) (lf 1417261))) (node (node (lf 3154239495) (lf 1499191) (lf 57181517660230) (lf 3154239495)) (node (lf 963870385950048390) (lf 491576) (lf 1941693) (lf 963870385950048390)) (node (lf 100617059377319) (lf 14832738507) (lf 117657945423896) (lf 100617059377319)) (node (lf 1433647) (lf 47834259308566) (lf 1433647) (lf 1433647)))) (node (node (node (lf 2617368583) (lf 11215841098488869093392) (lf 119311374647496) (lf 2617368583)) (node (lf 7674566190327676371080) (lf 466999) (lf 58830449360938) (lf 7674566190327676371080)) (node (lf 102814874558611) (lf 127008023044231) (lf 3326245) (lf 102814874558611)) (node (lf 7046897705) (lf 5436465229) (lf 1490998) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 120410617757850) (lf 900812294115631238)) (node (lf 12013756563) (lf 32439015923739) (lf 63779392733266) (lf 12013756563)) (node (lf 121508719730837) (lf 1663051) (lf 3244363) (lf 121508719730837)) (node (lf 10994736881380184383498) (lf 118211795902611) (lf 10994736881380184383498) (lf 10994736881380184383498))) (node (node (lf 86321394720907) (lf 3825639445) (lf 753752) (lf 86321394720907)) (node (lf 5838659591) (lf 4094124061) (lf 16443662549) (lf 5838659591)) (node (lf 1482921) (lf 129207314768011) (lf 85771570872336) (lf 1482921)) (node (lf 4094042157) (lf 14832804051) (lf 4094042157) (lf 4094042157))) (node (node (lf 81605370723237347941498886) (lf 30790016974870) (lf 127558852821190) (lf 81605370723237347941498886)) (node (lf 6789122479188201341064) (lf 178126521466952) (lf 134156258083004) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 15906513101) (lf 1245208) (lf 127005875314855)) (node (lf 26391433527310) (lf 118761685926086) (lf 26391433527310) (lf 26391433527310)))) (node (node (node (lf 10134560903) (lf 97318457409680) (lf 51133398212635) (lf 10134560903)) (node (lf 7674638256168252833928) (lf 3825541145) (lf 129758144512202) (lf 7674638256168252833928)) (node (lf 120409073885339) (lf 5436416071) (lf 3309867) (lf 120409073885339)) (node (lf 15637749927) (lf 12396576851988690042896) (lf 1523770) (lf 15637749927))) (node (node (lf 5033287691) (lf 133602810945683) (lf 6241869853) (lf 5033287691)) (node (lf 86321931657363) (lf 32438948806682) (lf 134706483716307) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 3244381) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 120410953375891) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 1171471) (lf 12416622771) (lf 63229100089443) (lf 1171471)) (node (lf 118207768879251) (lf 4094009373) (lf 7785480280) (lf 118207768879251)) (node (lf 30239724216359) (lf 1679437) (lf 119856431841296) (lf 30239724216359)) (node (lf 11879686315) (lf 16443449557) (lf 11879686315) (lf 11879686315))) (node (node (lf 113811198713999) (lf 101717107859607) (lf 127008761233574) (lf 113811198713999)) (node (lf 1269787) (lf 14228750536) (lf 3227907) (lf 1269787)) (node (lf 127005875298439) (lf 44535523106831) (lf 119857237147676) (lf 127005875298439)) (node (lf 792729753094504590) (lf 1777753) (lf 792729753094504590) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 729173) (lf 1138823)) (node (lf 927837190347636870) (lf 828762948696850582) (lf 15638249672) (lf 927837190347636870)) (node (lf 32437539397643) (lf 127007486189767) (lf 3244303) (lf 32437539397643)) (node (lf 1384489) (lf 113813078204559) (lf 1425454) (lf 1384489))) (node (node (lf 13355901063) (lf 63225610018867) (lf 121510733439179) (lf 13355901063)) (node (lf 5570224147) (lf 101717040857256) (lf 200118431744044) (lf 5570224147)) (node (lf 981886983818403986) (lf 15638012103) (lf 3178821) (lf 981886983818403986)) (node (lf 15637749897) (lf 1728595) (lf 1884262) (lf 15637749897))) (node (node (lf 13624254603) (lf 837769598330101906) (lf 121510733455517) (lf 13624254603)) (node (lf 1677910035) (lf 103366643826858) (lf 134156727894194) (lf 1677910035)) (node (lf 180238) (lf 129206509478091) (lf 3342701) (lf 180238)) (node (lf 837765199746654346) (lf 1089990970819895442) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 3154239499) (lf 16443187381) (lf 16242262243) (lf 3154239499)) (node (lf 118209782145159) (lf 12685107357) (lf 2007261) (lf 118209782145159)) (node (lf 56628003266567) (lf 6241787981) (lf 85772107743256) (lf 56628003266567)) (node (lf 11879686285) (lf 48384350765126) (lf 11879686285) (lf 11879686285)))) (node (node (node (lf 1105927) (lf 3288719377) (lf 729113) (lf 1105927)) (node (lf 114910844559497) (lf 3825655861) (lf 58830516477995) (lf 114910844559497)) (node (lf 3959644171) (lf 127008023109831) (lf 3195173) (lf 3959644171)) (node (lf 3288670217) (lf 114363102445710) (lf 119858981978166) (lf 3288670217))) (node (node (lf 92919001325703) (lf 11289668611578937106450) (lf 990912328639266970) (lf 92919001325703)) (node (lf 10403111059) (lf 33539064487979) (lf 1990771) (lf 10403111059)) (node (lf 414364153013288980) (lf 15638143177) (lf 3162439) (lf 414364153013288980)) (node (lf 58827831894059) (lf 63228026183699) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 11476885643) (lf 4094074931) (lf 14832803997) (lf 11476885643)) (node (lf 3691175955) (lf 1548349) (lf 7852679253) (lf 3691175955)) (node (lf 10805772432) (lf 129207314800843) (lf 3187075) (lf 10805772432)) (node (lf 3288703019) (lf 5973385237) (lf 3288703019) (lf 3288703019))) (node (node (lf 5301723143) (lf 31339772796951) (lf 57181517660198) (lf 5301723143)) (node (lf 396347555212083220) (lf 491568) (lf 1810621) (lf 396347555212083220)) (node (lf 96218610196615) (lf 15906480331) (lf 119856968712216) (lf 96218610196615)) (node (lf 26941189349391) (lf 119311441748119) (lf 26941189349391) (lf 26941189349391)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 119311240331416) (lf 4764852231)) (node (lf 7674638247921714299016) (lf 3825655849) (lf 130307900334283) (lf 7674638247921714299016)) (node (lf 120407060603027) (lf 963883583378350214) (lf 3162407) (lf 120407060603027)) (node (lf 11879653543) (lf 5436465225) (lf 119859250413626) (lf 11879653543))) (node (node (lf 1138699) (lf 133602945179827) (lf 1810525) (lf 1138699)) (node (lf 14161240211) (lf 32989308665898) (lf 63779392733234) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 3342667) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 133605361361107) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 7852204085) (lf 753744) (lf 95118293082253)) (node (lf 5838921751) (lf 33539064504349) (lf 16443662517) (lf 5838921751)) (node (lf 1482925) (lf 981897982156300426) (lf 100065222246416) (lf 1482925)) (node (lf 3288702989) (lf 16443416787) (lf 3288702989) (lf 3288702989))) (node (node (lf 113809185431691) (lf 30790016876566) (lf 127558852821158) (lf 113809185431691)) (node (lf 7969714099905612644488) (lf 1679561) (lf 3162371) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 15906480269) (lf 133051108442136) (lf 100617059360903)) (node (lf 26391433494542) (lf 118761685926038) (lf 26391433494542) (lf 26391433494542)))) (node (node (node (lf 10134610055) (lf 97318457376912) (lf 50583642456138) (lf 10134610055)) (node (lf 1204243) (lf 466985) (lf 129758144512170) (lf 1204243)) (node (lf 120409073868947) (lf 5973352521) (lf 3211569) (lf 120409073868947)) (node (lf 12416589993) (lf 114912858316945) (lf 1687630) (lf 12416589993))) (node (node (lf 2885902347) (lf 102816619585683) (lf 6241820701) (lf 2885902347)) (node (lf 99516339658901) (lf 103916399648939) (lf 134706483716275) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 3318163) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 133605092909203) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 1140973579) (lf 12685058227) (lf 194620672491619) (lf 1140973579)) (node (lf 100615582834823) (lf 103916399665309) (lf 7785480248) (lf 100615582834823)) (node (lf 56628003282983) (lf 5436448843) (lf 126453501706256) (lf 56628003282983)) (node (lf 12684992683) (lf 14564368533) (lf 12684992683) (lf 12684992683))) (node (node (lf 113811198697611) (lf 100617327796375) (lf 1908841) (lf 113811198697611)) (node (lf 1946378251) (lf 1630279) (lf 3260675) (lf 1946378251)) (node (lf 819750800968704134) (lf 43985767317574) (lf 126454307012636) (lf 819750800968704134)) (node (lf 96768768688294) (lf 5973401685) (lf 96768768688294) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 5973385241) (lf 1204359)) (node (lf 44533509398543) (lf 101167352037526) (lf 15638249640) (lf 44533509398543)) (node (lf 50031738724379) (lf 113812943986823) (lf 3211543) (lf 50031738724379)) (node (lf 3288670247) (lf 114363102478534) (lf 102266795671606) (lf 3288670247))) (node (node (lf 13356032135) (lf 63225878454323) (lf 121510733439131) (lf 13356032135)) (node (lf 3422773267) (lf 101717040857240) (lf 15906726093) (lf 3422773267)) (node (lf 981886983818403978) (lf 13490512009) (lf 3227973) (lf 981886983818403978)) (node (lf 8560118009301034123400) (lf 63227757764691) (lf 1917034) (lf 8560118009301034123400))) (node (node (lf 10403045515) (lf 1089971177462849682) (lf 14832853197) (lf 10403045515)) (node (lf 1677910023) (lf 103366643826842) (lf 134156727763122) (lf 1677910023)) (node (lf 88521223381137) (lf 129207314784459) (lf 3285391) (lf 88521223381137)) (node (lf 1053937981860438154) (lf 1089990970954113170) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 5301723147) (lf 12685058197) (lf 1892455) (lf 5301723147)) (node (lf 819738705199775878) (lf 12685058205) (lf 2007229) (lf 819738705199775878)) (node (lf 10847144907794660253702) (lf 5436448781) (lf 100065759117336) (lf 10847144907794660253702)) (node (lf 12684992653) (lf 48384350765078) (lf 12684992653) (lf 12684992653)))) (node (node (node (lf 1006706695) (lf 3288702993) (lf 119311441764505) (lf 1006706695)) (node (lf 114910844690577) (lf 3825655849) (lf 59380809351210) (lf 114910844690577)) (node (lf 6107127819) (lf 118211393151111) (lf 3227941) (lf 6107127819)) (node (lf 7046832169) (lf 113813011087502) (lf 126456051843126) (lf 7046832169))) (node (node (lf 92919001391241) (lf 11289920813158069854226) (lf 120960977617050) (lf 92919001391241)) (node (lf 12013723795) (lf 33539064487963) (lf 64329148555347) (lf 12013723795)) (node (lf 414364153013288972) (lf 14564270217) (lf 3342663) (lf 414364153013288972)) (node (lf 58827026554891) (lf 120410953392339) (lf 58827026554891) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852171315) (lf 14832738461) (lf 13624369291)) (node (lf 5838659603) (lf 4094124085) (lf 7852679221) (lf 5838659603)) (node (lf 160532187676712) (lf 120410416439435) (lf 3219847) (lf 160532187676712)) (node (lf 4094009387) (lf 7852499029) (lf 4094009387) (lf 4094009387))) (node (node (lf 43433863536647) (lf 31339772698647) (lf 56631426072614) (lf 43433863536647)) (node (lf 396347555212083208) (lf 458800) (lf 16443482301) (lf 396347555212083208)) (node (lf 127005338443943) (lf 13758980237) (lf 126454038577176) (lf 127005338443943)) (node (lf 26941189316623) (lf 119311441649815) (lf 26941189316623) (lf 26941189316623)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 1794139) (lf 2617434119)) (node (lf 7674638256168252850316) (lf 3825639449) (lf 130307900137643) (lf 7674638256168252850316)) (node (lf 102814874558603) (lf 1035941177416278150) (lf 3211559) (lf 102814874558603)) (node (lf 12416524455) (lf 5436465169) (lf 126456320278586) (lf 12416524455))) (node (node (lf 1812062219) (lf 102816485367955) (lf 6241869909) (lf 1812062219)) (node (lf 14161436819) (lf 32989308665882) (lf 63779392602162) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 58829174317131) (lf 3178833) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 120410819158163) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 112710479126669) (lf 4094074901) (lf 720976) (lf 112710479126669)) (node (lf 84023517546404981246148614) (lf 33539064438813) (lf 134706416484532) (lf 84023517546404981246148614)) (node (lf 12081004712) (lf 1053955576194228362) (lf 102264245534736) (lf 12081004712)) (node (lf 7315267629) (lf 14295916693) (lf 7315267629) (lf 7315267629))) (node (node (lf 96216999387271) (lf 30239925518358) (lf 1044962122311188646) (lf 96216999387271)) (node (lf 7969822186296669536392) (lf 1745097) (lf 3187075) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 1695823) (lf 100066027552796) (lf 127005875364007)) (node (lf 25841342136334) (lf 118761685827734) (lf 25841342136334) (lf 25841342136334)))) (node (node (node (lf 11208351879) (lf 97318323159184) (lf 50583642456090) (lf 11208351879)) (node (lf 1812111379) (lf 466969) (lf 129758144315562) (lf 1812111379)) (node (lf 120409073868939) (lf 7047094345) (lf 3277107) (lf 120409073868939)) (node (lf 11879653513) (lf 114912858284177) (lf 119861129461846) (lf 11879653513))) (node (node (lf 5033385995) (lf 133603213631667) (lf 6241755165) (lf 5033385995)) (node (lf 117108525703317) (lf 103916399583387) (lf 134706483585203) (lf 117108525703317)) (node (lf 1812127759) (lf 12175256455500821782538) (lf 3342691) (lf 1812127759)) (node (lf 129205167055019) (lf 133605361344659) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 1140973575) (lf 12148170901) (lf 133606435250403) (lf 1140973575)) (node (lf 118207768879239) (lf 12685107381) (lf 7785349176) (lf 118207768879239)) (node (lf 56628540153895) (lf 6241755211) (lf 128652524994576) (lf 56628540153895)) (node (lf 11611234445) (lf 14832803989) (lf 11611234445) (lf 11611234445))) (node (node (lf 113811198697607) (lf 828762948696850582) (lf 7047274569) (lf 113811198697607)) (node (lf 3959660571) (lf 56630687948871) (lf 3293443) (lf 3959660571)) (node (lf 1035923583082487942) (lf 43985767317518) (lf 128653330300956) (lf 1035923583082487942)) (node (lf 792729753094504590) (lf 5973401673) (lf 792729753094504590) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 3288719405) (lf 729161) (lf 1204363)) (node (lf 360314359609655304) (lf 100617260679318) (lf 15638003880) (lf 360314359609655304)) (node (lf 3959644179) (lf 127008023060679) (lf 3277079) (lf 3959644179)) (node (lf 3825541159) (lf 936862535504150670) (lf 113261912113206) (lf 3825541159))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 120410684874907) (lf 7305658333200028598407)) (node (lf 10403094675) (lf 101717040758936) (lf 15906726061) (lf 10403094675)) (node (lf 981886983751221386) (lf 14564335817) (lf 3293509) (lf 981886983751221386)) (node (lf 1400875) (lf 63228026216531) (lf 1982578) (lf 1400875))) (node (node (lf 11476787339) (lf 1089973376486105234) (lf 121510733389981) (lf 11476787339)) (node (lf 3691192343) (lf 103366643761306) (lf 133605831098546) (lf 3691192343)) (node (lf 10805805208) (lf 120410282221707) (lf 3309941) (lf 10805805208)) (node (lf 1053944578930204810) (lf 1744981) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 43433863536651) (lf 16443220149) (lf 56631493189671) (lf 43433863536651)) (node (lf 963853893275631750) (lf 12684992669) (lf 1941725) (lf 963853893275631750)) (node (lf 10847144912192706764806) (lf 14027432139) (lf 102264782405656) (lf 10847144912192706764806)) (node (lf 8707709976289488486540) (lf 48384350666774) (lf 8707709976289488486540) (lf 8707709976289488486540)))) (node (node (node (lf 1543626759) (lf 3288670225) (lf 119311441666201) (lf 1543626759)) (node (lf 6493974569610265067656) (lf 3825655833) (lf 59380809154602) (lf 6493974569610265067656)) (node (lf 6107389979) (lf 127007486173319) (lf 3309861) (lf 6107389979)) (node (lf 3825541129) (lf 1712209) (lf 128655075131446) (lf 3825541129))) (node (node (lf 110511187435657) (lf 11289920815357093109778) (lf 120960977551514) (lf 110511187435657)) (node (lf 14161207443) (lf 33539064422427) (lf 64329148424243) (lf 14161207443)) (node (lf 121506572230797) (lf 15638012041) (lf 3162443) (lf 121506572230797)) (node (lf 10994736874783114616842) (lf 133605092925651) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 13624500363) (lf 4094107701) (lf 6174736464) (lf 13624500363)) (node (lf 3691175943) (lf 4094124077) (lf 1675403390463148084) (lf 3691175943)) (node (lf 1417385) (lf 129206509461643) (lf 83572547584016) (lf 1417385)) (node (lf 7315234859) (lf 14564368595) (lf 7315234859) (lf 7315234859))) (node (node (lf 5301985295) (lf 30790016974886) (lf 127008828350631) (lf 5301985295)) (node (lf 119309428007049) (lf 696393) (lf 15906611389) (lf 119309428007049)) (node (lf 100616656707719) (lf 14832771277) (lf 128653061865496) (lf 100616656707719)) (node (lf 26391433527334) (lf 118211661586583) (lf 26391433527334) (lf 26391433527334)))) (node (node (node (lf 4764917767) (lf 97318457409704) (lf 51133398278171) (lf 4764917767)) (node (lf 7674638256168252850312) (lf 466997) (lf 129207851638955) (lf 7674638256168252850312)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 3309863) (lf 120407060603019)) (node (lf 11342766217) (lf 5436416017) (lf 128655343566906) (lf 11342766217))) (node (node (lf 2885804043) (lf 133603213615283) (lf 6241869901) (lf 2885804043)) (node (lf 7748434236364146507923) (lf 32989308600346) (lf 63228495937586) (lf 7748434236364146507923)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 3244369) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 133605361377491) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 1859683) (lf 918828892453707914)) (node (lf 100615582834835) (lf 4094074909) (lf 7047159865) (lf 100615582834835)) (node (lf 1368103) (lf 1053962173263995018) (lf 117657408552976) (lf 1368103)) (node (lf 7315365933) (lf 14832836821) (lf 7315365933) (lf 7315365933))) (node (node (lf 113809185431687) (lf 101717107957911) (lf 127558852591782) (lf 113809185431687)) (node (lf 7969822190145161576584) (lf 1745101) (lf 3195139) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 44535523139599) (lf 102265050841116) (lf 127005338427527)) (node (lf 97318524477583) (lf 118211594469526) (lf 97318524477583) (lf 97318524477583)))) (node (node (node (lf 13355835527) (lf 1466419) (lf 50583642390554) (lf 13355835527)) (node (lf 1812127763) (lf 101717107974297) (lf 129207784521898) (lf 1812127763)) (node (lf 837755303000948874) (lf 14027399367) (lf 3309875) (lf 837755303000948874)) (node (lf 15637815465) (lf 114912791199944) (lf 1753174) (lf 15637815465))) (node (node (lf 10403029131) (lf 133602945163411) (lf 12839352759550854397980) (lf 10403029131)) (node (lf 954862087519248530) (lf 102816351084699) (lf 133605898215603) (lf 954862087519248530)) (node (lf 213014) (lf 12175328513094859710474) (lf 3211625) (lf 213014)) (node (lf 129204361715851) (lf 981902380739747986) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 3154255887) (lf 16443154611) (lf 15705358563) (lf 3154255887)) (node (lf 118209782161559) (lf 103916399599773) (lf 6980042808) (lf 118209782161559)) (node (lf 30239724199943) (lf 7315497035) (lf 1179664) (lf 30239724199943)) (node (lf 15906218155) (lf 1761367) (lf 15906218155) (lf 15906218155))) (node (node (lf 783705509597364358) (lf 101167352135846) (lf 7047274537) (lf 783705509597364358)) (node (lf 6107144219) (lf 12027736546106405347334) (lf 3326211) (lf 6107144219)) (node (lf 1035927981128999046) (lf 43985767284750) (lf 1277980) (lf 1035927981128999046)) (node (lf 96768768688270) (lf 729175) (lf 96768768688270) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe22d4c3b707e1 0xe2c1a185ab864e 0xc7c1c445ad871a 0x37400445af871a) (w 0xfc41fa83bb0b63 0xd3c1a182f90602 0x16d623485a28b67 0x157c26b820b05d9)) (q (w 0xe241cd85b50b06 0x3640048047037e 0x1274186830b05f6 0x126425c83f308ae) (w 0x134418082f90686 0x39226bc3f909c2 0x102c2b845b5800e 0x16e6087813e8b6f))) (q (q (w 0xe222ddc0ab0589 0x135c2db45bd8736 0x12642d985b689af 0xfe426b83f10972) (w 0x104a26bc4d109c2 0xe1425c83f1064e 0x16fe26884e10932 0x12722e0c45d08e1)) (q (w 0xbe40048343008e 0x103c2d680d901ba 0xbe22e1c3f107ee 0xd0c2d985c5881e) (w 0x13842e184b90932 0xa4426e45b389a2 0x7414385c38b22 0x171e26485ad07d6)))) (q (q (q (w 0x171c1fa80e30b85 0x13241dd84bd0012 0x16fc1a784d109ae 0x6c00445c78b66) (w 0xfdc26385ad015a 0xd3c26885c707e2 0x50a2d9c5b30b7e 0x16b42dfc0c100b2)) (q (w 0x16cc25c83f107ee 0x14ec28745ad89a2 0xbc42d9c14d0a4e 0x172626485c28b8f) (w 0xa1c2e5c1950501 0x7040aa800901c2 0x6d40be45cd8372 0xa1c140819502aa))) (q (q (w 0x16842dc85988b9f 0x17342e780c10ba3 0x1274186830b0b92 0xd0c271842909c2) (w 0x12e425d830105f2 0xc0417c83430932 0x134427084d70b5a 0x8fc00444d789a6)) (q (w 0xe2c0da801d02f6 0x11c40cc832902aa 0x10a22d6c30308f2 0x135c2cf45c98696) (w 0x17360cc848689af 0xe2a2e9c3b70851 0x12400445d58036 0x16aa2ecc01b0baf))))) (q (q (q (q (w 0x17761c585db86ce 0x115226bc4d70b49 0xe7417c45df871e 0x8fc14045e18736) (w 0x11bc14345e381ae 0xc5a2f2c23f098e 0x11742f3c38d0b5e 0xd3c24e8499008e)) (q (w 0xffc2e145e98006 0xd0c24c84bb050e 0xc14012802305f2 0x17a400484d10992) (w 0x80a2e1c4e107be 0xa142c845eb837a 0x7426e82890522 0x177c1c583850bb2))) (q (q (w 0x12622ecc3ff0992 0x13841a584290972 0x170c2ec44b989c6 0x13841ef85e90012) (w 0x170e11e82c289c7 0x138e2d284e309ad 0x17662d084390afd 0x5ec140828909b5)) (q (w 0x6640578155036a 0x11c423c84c708f6 0xd0c17c83030b5a 0x1344264845d0932) (w 0x13841ef85e909a6 0x8fc2e745ad800a 0xa442c8857101ae 0x16b400284d3053a)))) (q (q (q (w 0x173e06985b88b5b 0x13722efc2d10afd 0x16b626485ad07fe 0x304140828909b9) (w 0xffc2e7813f0b22 0xb0c2cc85a1021e 0x138c2d6849b0976 0x138426b84e50992)) (q (w 0xfd225cc5a50972 0x43c0a044bb81ba 0x13862ee838c89af 0x138e2d181710b21) (w 0x5c423b81a104fd 0x173e1ff84548b5b 0x222eec17708ed 0xa4413745e98482))) (q (q (w 0x176e1e785da8bdb 0xb122f7c17508e5 0xa8407845f185c6 0x17d618583848be7) (w 0x17de2228341085d 0x48a2e2c40d0b89 0xa1a091c125000e 0x111417c412582ea)) (q (w 0x17ee1ff85888bf3 0x14422fec52305e1 0x16ca280c14d0a02 0x2fa128c2f104a2) (w 0x4c613283dd0262 0x80a132c34d0851 0x97405f43dd82ea 0x16ce22381328a23)))))) (q (q (q (q (q (w 0xec620683b107e5 0x17fe06b823b0501 0xe3419383670741 0xbdc1d046018716) (w 0xc3c1c5460385ea 0xa9c0a882a48c0b 0xa9e1b38356854b 0xd52303c38b071a)) (q (w 0x1826216843106d2 0xb12305c30d0719 0x13ca306c25904c2 0x4284860f8a96) (w 0x6a40d68611829a 0x184e26584dc8353 0x2fa30ac1ab03e9 0x13cc00040bf87b6))) (q (q (w 0x7640e344f389ea 0x12c026849e838f 0x185e1a5838c89eb 0x18660238049093d) (w 0x80a30dc29105d9 0x13bc24c461d834e 0x17e622085f889df 0xf6426a461f8852)) (q (w 0x188e08d842c8c43 0x18960ed81e103fd 0xad2313c19303fd 0xf4c1e046298452) (w 0x18b610a82008c57 0x14ba317c4590921 0xd2c218452f8a96 0x18ce105855e8c63)))) (q (q (q (w 0xc8418a46358b06 0x10c231bc3f707e6 0x172c0be4639876e 0x18ee185838c8b97) (w 0xfda31ec0450711 0xe1a31fc021004a 0xfca320c01d004a 0xda421646438642)) (q (w 0x8760a9821c86d3 0xfda2edc5db07e9 0x87c1434645861a 0x86c0a782188c8f) (w 0x86e0ca817c8433 0x148a324c5cb050d 0x148e17880010c1e 0x88611082270c21))) (q (q (w 0xb22113c23d050d 0x1341c6460f847a 0x19361db83f28c97 0x193e2228345085d) (w 0xe1225dc5c50975 0x190c1fb46518696 0x160402f85528c87 0x194e07c813e8b03)) (q (w 0x4fa1b4c3690861 0x8f426346558192 0xccc19c85228caf 0xca418f84768667) (w 0x196622e84c08673 0x10b4214804d06a9 0x97c25e84d48cb7 0x124415884b6897b))))) (q (q (q (q (w 0x197603081408563 0xfda32fc0fd027d 0x12e426246618616 0x189e31382028cc7) (w 0x14ca31ec04d0c79 0x419f84ff0a42 0x199e25284988ccb 0x50a334c23d0985)) (q (w 0x704307466b80c2 0x19be1c984548cdb 0xa12338c43308a1 0xbc2339c16f0542) (w 0x8c1f945298a52 0x7c1c2467587e2 0x6c1c646778712 0xe1433b83168cf3))) (q (q (w 0xa04010817c8cf7 0x129417c467d84fe 0x1a06069813e8cff 0xa02341c19b0509) (w 0x8c1434685815e 0x1a260b884728d0f 0x11e2292c52505e1 0x173423c468b861e)) (q (w 0x99c16245cd88e2 0x1a3600e838a84cf 0x19ea347c10f0571 0x43c20f467b8686) (w 0xbc629382f08d23 0x10c2030c06106f9 0x34c1384527823a 0x1a5623d84d88d27)))) (q (q (q (w 0x144234bc30b07e1 0x3641d845118152 0x19ce06d86728763 0x227ec4fd0001) (w 0x13dc00044ff89fe 0x13e627c800089ef 0x532000c4fb0001 0x142c0a644fb8a12)) (q (w 0x142e286814c8a13 0x14aa0a6c50f0299 0x152c289450d8a96 0x13de2a684f68a1f) (w 0x13e2284c54d0a11 0x152428544f98a92 0x144e2a485248a17 0x13f2000c5450001))) (q (q (w 0x14ec17844fd8a76 0x13fe29084fe85e3 0xba225ec3d30979 0x11fc2e3452185a2) (w 0x2bc324452588fa 0x76c0e2452b800a 0x2cc29dc2c9058a 0x13f428f4545800e)) (q (w 0x130c1e984c68a93 0xe1402483568a97 0x33427f454d8716 0x1a660a185c781a2) (w 0xbaa34dc1a1090d 0x38c004469d840a 0xc441fb469f81c2 0x1a8e00e80088d43))))))) (q (q (q (q (q (q (w 0x14fe284853f0901 0x14b627f852d05fd 0xfda295c0b50a55 0xcdc20d46a5803e) (w 0x112c22682f88d4f 0x150e2808542889b 0xfd41f880af0785 0x1aae22e84988d53)) (q (w 0x94e26f8253099d 0x133e26883af0981 0x130a129c25309b1 0xd741bd44d389a6) (w 0xdac1aa437b86c6 0x144c29c843e8d5b 0x14e61b68090887f 0x4fa350c0e30d41))) (q (q (w 0x5e414346af8182 0x4741a8842e8d63 0x1ad612f84d48d67 0xc8e23c832308e5) (w 0x1ade26284ed0589 0xfd235cc1190589 0x96c12246bb8622 0xb1a35ec2c9058e)) (q (w 0x1b060e086bf822a 0x1b0e21780b30781 0x1aa22a2c0b50a89 0x10ba362c2f5060e) (w 0xd5421746c78662 0x1b2611e827e86ab 0x110e223844305f1 0x5ea223c30907e9)))) (q (q (q (w 0x1b2e2398471004a 0xa1c1428259048d 0xea406683e88d9b 0x1b4607186ba8d9f) (w 0x16ae1eb836f0b55 0x10b2361c6c30851 0xd1433346d38226 0xb1c05882448ccf)) (q (w 0x8ec14346d58586 0x1b6601680f68daf 0x1b6e11e81b90585 0xbe236ec0c7027d) (w 0x8f416246df86de 0x1b8e029808e8dc3 0x1722372c30b08e1 0x1640a046e7879e))) (q (q (w 0x1b0e1a086c28dd3 0x70a375c34305f1 0x142428d46ed83be 0x17541fa42118422) (w 0x1cc1c64509861a 0x17f4297833e8a37 0x14be17b86c2867f 0x1a622eac38f08a5)) (q (w 0x1ba207dc14101f6 0x110c217469981f2 0xf8c00b82fe8d87 0xc04354401787ca) (w 0x11c1c442ff85ea 0x1b9e1eb86e68dd3 0x1732377c4bd09e1 0x57423546f18656))))) (q (q (q (q (w 0x34c0a1447f88fe 0x1bd61a783888de7 0x1bde1dd80e107e5 0xe122dec3430b79) (w 0xbcc33d43438686 0xbcc17b84108cf7 0x8ae28e822a8823 0xe3228ec21f096d)) (q (w 0xef436946f9861e 0x5e418784768da7 0x1bf61e783c28df7 0xc2c1fa80af0d2d) (w 0x1bc637884708dff 0xada380c0f90d5d 0xdc417c470385a2 0x140614b850086e3))) (q (q (w 0xf8a382c3a707c9 0x17a41624707874e 0x416082841c8e13 0x22385c45d0b99) (w 0xfd2386c021015e 0xb8c2ba470f861a 0xf2c12847118872 0x4ac0c481d306ca)) (q (w 0xb44175412b825a 0x74e0de82c8825b 0xd5a128c45d093d 0x13821b2c38d0736) (w 0x191418683f5079e 0x1c4e14e82e88797 0x1c56083810b09fd 0x1c5e103820909f5)))) (q (q (q (w 0x1c66084810d09f9 0x1c6e166829505d1 0x1c7610382090299 0x1c7e163825b0591) (w 0x1302390c119058d 0x802391c3d9079e 0x6f4163472580ea 0x1c8e22e87228e4f)) (q (w 0x80a394c07b0719 0x80a0bfc62702fe 0x10a20e3c201038e 0x11ca395c42f0166) (w 0xdac1a9472d82da 0x4ea1a9c49f0936 0x7ea053c137014e 0x2c4161472f82da))) (q (q (w 0x3fc0a04731858e 0x1cd618182f88e67 0x1dc1c347378bee 0x1dc1c54739861a) (w 0x17e4216473b861a 0xbe41eb842c8e7b 0x142e285853087af 0x14c61f8870d07e9)) (q (w 0x2239fc6fd07e9 0xf4436f4741815a 0xc7c36fc431085e 0x130412f82428e87) (w 0xa9c1c54745898e 0x176e2ed838a854f 0x131a3a3c3b90c6d 0x97c2634749876e)))))) (q (q (q (q (q (w 0x184212fc3b70982 0x90c26341cd839a 0x1af23a5c3b704be 0xc841eb474d8376) (w 0x1d3e1fb83f306d2 0xa121b4c36907ad 0x6640bd43d782ea 0xfd20bdc47108f2)) (q (w 0x11c61868645079e 0x1bb624f86ed0931 0x11e23a8c32b08ed 0x1d0c1c447538616) (w 0xc1c17c4743871a 0x1d5e185817a8eab 0xa023acc3a3096d 0x5f40a88195048e))) (q (q (w 0x56c308475b8d9a 0x8a4137415b82c6 0x18ec2ed86608ebb 0x7c23c45db8616) (w 0xc1c1b4475f803a 0xfd21b4c3f707e6 0xeec2314761860e 0x1d96224842e8ec7)) (q (w 0x149c1e083d1085d 0x1d9e1e883c08a4f 0x191a3b4c0af0989 0xafc143464782ae) (w 0x126c1b5849e857f 0xdfe17e837e86d7 0xf923b5c06f0285 0x3f42bf476d81a6)))) (q (q (q (w 0x114351476f8b32 0x1cc4351c1ff03f6 0xf441e14771858e 0xc3c0134425884a) (w 0xc4e19183128ee7 0xb0a3bac45d08e5 0xb8436a477784c2 0x1dee1e883be8ef3)) (q (w 0xb1a3bec4a70935 0x1dda3bfc1b30c4a 0x6540fc477784b2 0xe542cd47818336) (w 0x158e20585628f07 0xa1a3c2c3bb0c6d 0x11642c6478782e6 0x1e2602486388b1b))) (q (q (w 0x2fe07b80bf01e1 0x80207bc1bd06a5 0x5ac392435382ee 0x6c010820082d7) (w 0xd4408b842e8e4b 0x1c8617187208f17 0x10b208fc04d023d 0xcac243478d8232)) (q (w 0x17023c8c1a10f1f 0x1b2a2e0c32b0642 0x6d60a781b5090e 0xe22365c23309a5) (w 0xa3c17647938696 0x1e5e22c846c8f2b 0x15a23ccc329090d 0x7ea3cdc3ff0816))))) (q (q (q (q (w 0x2b4123479d808e 0x8023cfc28504fe 0x664100479d8f3a 0xd5c2d747a1833e) (w 0x6ec3a047a385e6 0x15a3d2c2c5058e 0x18c27f47a78086 0x2cc21247a98a52)) (q (w 0x1e1e0718786884b 0x12a23a6c0070e99 0x140c03847ab83be 0x6c35247ad89f2) (w 0x1ebe0b986cc8d4b 0x8023d8c4330859 0xa023d9c05902ae 0xc541fa425b84b6))) (q (q (w 0x1ede05984c68f6b 0x1a8a3d1c7a3062d 0xc8c24347b98096 0x12b423447bb88e6) (w 0x126402781c28f7b 0x2ec09d41c38936 0xc4e18984788f7f 0x1f06001834f0bcd)) (q (w 0x1dc23e1c3370921 0xf4c1f947c5837a 0x1f2605581208f8f 0x4823e5c0df0501) (w 0xb141618545036e 0x5523e6c23d098a 0x13409047cf8462 0x1be23e8c731058e)))) (q (q (q (w 0xedc33a46f980fa 0x1f4e08c842e8ceb 0xa023eac0230509 0x1f5e11e86c90042) (w 0x840b787cf0501 0x1f6e18884768fb3 0x1f7600e801b0509 0xb0c16480450c49)) (q (w 0x1f7e07082808c4b 0x1f3a3d8c3a30f61 0x1f86140828502e2 0xb123f1c22904e1) (w 0x99c33447e585ba 0x12c027863884cf 0x1f9e0d987308c73 0x1fa608780fd0af1))) (q (q (w 0x15a606980c70ad1 0x1fae2c281ab0b1d 0x16223f6c0ff0aed 0x15962b485650192) (w 0x16a22b4c3b70e9d 0xe0218fc31f064e 0x1d3e17e858980de 0x7323f7c0d304e5)) (q (w 0x1fc60f981ef006e 0x1df2269c23709a5 0xa3c174477d8372 0x1f663ec82848fe7) (w 0x1fd611f87690501 0x85a3b4c7410ed1 0x67604a8091033a 0xfca3fbc23d0989)))))))) (q (q (q (q (q (q (q (w 0x4da3fcc0b5015a 0x17c0a047fb8866 0x155a3ffc10f0ffb 0xdc0d8455780be) (w 0x20061a8849e8363 0x6c60f781b103e5 0x1a2a401c4070cdd 0x440b3480582ee)) (q (w 0x592403c1ef03e2 0x1e843dd4809802a 0x6ec312480b88e6 0x9fc00f87408c4b) (w 0x6843d0879d07ae 0x5d423c87bb033e 0x143c40345ef8bde 0x1641c5480789f6))) (q (q (w 0x203e03b8604901b 0x1caa37ac0730de9 0x1f40e348118696 0x20561a6870c9027) (w 0xefa40bc10b09e5 0x8022a5c4c70a96 0x55c0fc481980b2 0x33c279481b80b2)) (q (w 0x7f60d381fc903b 0x7f240fc28905d1 0x10e4082482180b2 0x208e16a84fa820b) (w 0x13ec40bc107102d 0x2076065881c904b 0x13f2159c1ab0565 0x1d0a413c06900c6)))) (q (q (q (w 0x20a624f86190096 0x1a22415c0d70011 0x117436546898342 0x128e2a184a28d97) (w 0x1c722a1c06f09ad 0x1524117482d904e 0x15260dd86be845f 0x80235fc4fd0e39)) (q (w 0x8042c1482f80fa 0x1640ab81ed1063 0x2941174833840a 0xd4e03e8352845f) (w 0x13ea41ac20f05d9 0x1f410148378516 0x20ee02f85509073 0x4fa3c1c7830abd))) (q (q (w 0x84c0ff483d81fe 0x3243b5483f8366 0x8540b482009083 0xf861f0841c9087) (w 0x126633f86eb0931 0xf241ad80690f51 0x107420f87330756 0x10e422984510636)) (q (w 0xf8409f43ab81fe 0x105c1f243c988a2 0x1ab21f0c451027e 0x48220bc04f092a) (w 0x3fc2d0441d808a 0xeac2d344958afe 0x14a21d5c57f0b42 0xf2221ec43d0876))))) (q (q (q (q (w 0x5c43cf43c9821e 0xa6c167814c8cff 0xba2356c2f1052e 0x11441c9843d0a02) (w 0xabc0f8450188aa 0x1674069858a855f 0x114c1ad841e8b3b 0x5e43b946eb886e)) (q (w 0x1dce01480db00ee 0x4823cfc053026d 0x1f92090c003000a 0x1e7a3d4c1550f9e) (w 0x2f409942e785ce 0x1e7e0f582b6817b 0x35236cc2a10db1 0x143c0b345058a0a))) (q (q (w 0x55c0f748458e2e 0x13f2423c1a7050a 0xa442c34849806e 0x19be1fe866e9097) (w 0x58c1d2c3a50a45 0xf8c19d83350726 0x1d3c1bf86cf0f2e 0x14a20b1c2fd07fe)) (q (w 0x1a409e84ff0dd6 0x6ac347433580c6 0xdfe0ec81548677 0x148e2cc81ab0b49) (w 0xf862cf83e10b41 0x1682347c2fd0b45 0x1aaa367c5990a86 0x15520efc25103be)))) (q (q (q (w 0x102c2b3425180be 0x21361a586ec8acf 0x158e2b3865f0ac5 0x1552427c6f107e9) (w 0x4fc02f8559021e 0xbdc20948518286 0x215608b842a90a7 0x146a42bc30b109d)) (q (w 0x1e641c5451b869e 0x1b1440a85f490b3 0x1bc42e687990d2e 0x17363dd830b0dca) (w 0xfd233fc1510cfd 0xc8420946c58616 0x166a209c3f307ee 0x1f1c26a48158ed6))) (q (q (w 0x3fc2c944d58c42 0x940be45778aee 0x1f1e0ad81ee8c43 0x15e632f85b90af1) (w 0x16ea42dc3d501e9 0x8c413345bb815a 0x1da6002876884cf 0x1f3212dc26104b5)) (q (w 0xbdc1aa47cd8db6 0xd5630483c107a2 0xf06352801f0e7d 0x1eea39fc23b0011) (w 0x4115485d82ea 0x215c0cc85cc8457 0x167a0ccc6e50ea6 0x133429245cd87fe)))))) (q (q (q (q (q (w 0x12dc323846c90bf 0xfcc1fa83a305f6 0x191e11d87de88db 0x11b23efc1b302a9) (w 0x1a8c3c4486188b2 0x5f2351c63903fe 0x172c1134197832e 0x19c421745cb847a)) (q (w 0x1e43d1838a8f13 0x17fc10d86d690c7 0xb2c160486581ae 0x37c1f3859e90cf) (w 0x2d436648698182 0x13b4217486b850e 0x117c02786690a96 0x13b633682c50592))) (q (q (w 0x19a616382e10f51 0x5540b487810d91 0xb2416e82e1008a 0x1e0611e81bb0b86) (w 0x1e22276c23d09d9 0x4c407a4789809e 0xd342fb842f0b8a 0x19a40db87a88263)) (q (w 0x13b600384ec836f 0xbe2250c4a109e1 0xb1a334c3010bee 0x1cfc16247a9908e) (w 0x169c20c862e908f 0x69c11e8451027e 0x1b0416382c50b4a 0x168441e857f05c6)))) (q (q (q (w 0x10d423e85288833 0x114426f84ff086e 0x168420c80c3018a 0xba2062c29d0066) (w 0x3143c482c70596 0x168c2db8571053a 0x149c1a68814818b 0x37c2e684ed07c2)) (q (w 0xf8600385830182 0x18cc0168145011d 0x1ea40208047040a 0xa841d582e3058e) (w 0x1bc0b14041836e 0xd441a685a50b36 0x169c003859f0a4e 0xbac1038500811f))) (q (q (w 0xb2c2bf81310b36 0x1c3c482c70e42 0x23c14281970306 0xa842c185a30b96) (w 0x1b042d24131836e 0xbec288879705c6 0xfcc1fa80f5075a 0x65c098864907f2)) (q (w 0x104047828502ae 0xa841f085cb0b4e 0x168c2c181b7018a 0x1c4c43285708083) (w 0x10400488470596 0x172c060883c8083 0x4742bf85a10756 0xeaa047c583022a))))) (q (q (q (q (w 0x2ac08d81110b96 0x160c020808f0012 0x23e255875a8083 0x674017844d05cd) (w 0x2f417c40c58122 0x3141ce839b089a 0x3c205ec05100e6 0x167a062c0b9028a)) (q (w 0x3c61fc83ff07e6 0x28416786bf0f8d 0x148c19d82b70496 0x3d62cc810f0b4a) (w 0x16dc2ec81450179 0x1bd41c7845508a6 0x166c034855f01ea 0x1b3c2dc84d70ffe))) (q (q (w 0xcc2cc85830b42 0x7d42338380817b 0x148c2cd849100de 0xcc41a8834d0b4a) (w 0xb443cf812c8263 0x1dbc0b1c57f0282 0x2f4098842f0892 0x168c02085990b06)) (q (w 0xbe41d780f0817b 0xe3c1ce846108aa 0x1bd43e085bd093e 0x1a42cd855f01ea) (w 0x50436787ff0182 0x16642c185a1027e 0x11402680f90066 0x58a098c5a30096)))) (q (q (q (w 0x16642c18131022e 0x2f602080bd01f2 0x41422883a301e1 0x1ef2082c57f0bb2) (w 0x115426c82530632 0xe8c19a80f108fa 0x19943488421086a 0x1bac07a85470912)) (q (w 0x3040348063104e 0x1b3c2dc84d7021e 0x3d604d85990b42 0x19442d285230c5d) (w 0xf8c3a782fb0b36 0xee41de859f0b4e 0x10bc21683310746 0x1154228838f0866))) (q (q (w 0x20ac1dc80f08263 0x3d409885b70b9a 0xf8c06a40f58012 0x94c234829d095a) (w 0x11f418c84df09b2 0x14d4283839905de 0x209c27980010a8e 0x17c037806900c6)) (q (w 0x11441b1813f0282 0x3c407c809b08aa 0x2407a80ab0166 0x1042c18269017a) (w 0x37c2b140018b46 0x116415840418182 0xe8c1db856f0ae6 0x10bc216833106a2))))))) (q (q (q (q (q (q (w 0x1042b38449027e 0x2002020c0c101be 0xebc26240bd837e 0x3d614e84dc81ab) (w 0x198a098c23b0591 0x112421641638912 0x6762e68450832f 0x8140fc85bf0509)) (q (w 0x5a417482eb0512 0x6ec16381b70596 0xf3407a8570837f 0xd8c1bc843f10d2) (w 0x3d6401845108aa 0x3d420580410b99 0x1124217834d0b36 0x50c2dc876f0b42))) (q (q (w 0x1664060813f0cbe 0x168408285988083 0x19bc1cb807081eb 0x13fc27c85290a06) (w 0x1492038c00f019a 0x1c4c38d84df059e 0x1ab41764105853a 0x216042839705d6)) (q (w 0x25405d821502a9 0x1440a2813305ce 0x4142b880850abe 0x11542198435071e) (w 0x11a205dc05908a2 0xb340d785250916 0xbec15a82b9059e 0x13fc1fa84210142)))) (q (q (q (w 0xbc429483a30a32 0x100c20385cd01e2 0x3d405d81af87f2 0x43c26b86eb001e) (w 0xcc0f485a10b72 0x13ca05dc1bf0b32 0xad42fe800f0142 0xb4432f843b0282)) (q (w 0x3d62cc857f0ede 0x15c40a2802f0121 0xf3417c84dd053a 0x3d4094843f078e) (w 0xd1c2cd87831006 0x10bc024834d0086 0x1154219838f06c6 0x3d620a803308a2))) (q (q (w 0x11b422c80bd0b49 0x17342b484610b4e 0x10405d80f507f2 0x9f2020c5a3037e) (w 0xa740b485711056 0xb8417481550512 0x211c11d82cb05ba 0x31205dc0090002)) (q (w 0xba40aa8289005a 0xb9c09a82cb05ca 0x15c42af80b9028a 0x10d40608105010a) (w 0x16842ec85b909ae 0x114422a83630866 0x11641588140817b 0xd2c1c585a500b2))))) (q (q (q (q (w 0xf8c17d82fd0b36 0xee41de859f0b4e 0x1cac21683310746 0x1154219838f017a) (w 0xe419f40bd88a2 0x1bac210800f0666 0x16842dc810f09ae 0x11b41d183b908b2)) (q (w 0x1bdc41585a701e2 0x100c20385b70b9a 0x2404d80bd07f2 0x1bdc17f40bd8b32) (w 0x3d61d885c505f2 0x402080bb0179 0xfe443040418b46 0x4fc22885a50182))) (q (q (w 0x11842d3819d093e 0x45408e87810bb2 0x13407c85a30002 0x1efa05dc0410096) (w 0x84c17581550596 0x24404a802d040a 0x2142b8855f028a 0x10cc21a838f020a)) (q (w 0x3c0d7845108aa 0x4fc37580c109ae 0x48c2cc803303d2 0x11401f80f90b42) (w 0x2840e58610805b 0xad415b82970536 0x15fc168812d05d2 0x504007802d022e)))) (q (q (q (w 0xcc05d8599027e 0x10407c85a30002 0x46c2ec8450805b 0x58c2d340bb8222) (w 0x166c21083a710c6 0x167c03880650072 0x1684375813f03d2 0x14e2038c141071e)) (q (w 0xfcc1c480f501de 0x51403887cb0c6e 0x16404285710abe 0x10d41c78141020a) (w 0x48c375845108aa 0x166405880f90b42 0x2ac05980f10176 0x168c020802d0012))) (q (q (w 0x3c42440018002 0x72c0a08071829a 0xba415b82970536 0x15fc168813f025a) (w 0x2ec2cc80010226 0x26c05580b301e2 0x10407c802d0012 0xb6166822c8003)) (q (w 0xf0c17a83cf0f69 0x21602786e88083 0x20d2020c0410c6d 0x2d434240bb8536) (w 0x3be295875a817b 0x3d602680450bcd 0x1f0a082c0b10f6d 0xea41d2412388b2)))))) (q (q (q (q (q (w 0x4d607085688253 0x58e1a586df0ca1 0x11820b4c34b0e85 0xd2c30b86ed061e) (w 0x5e434541af8006 0x94e0b98812837f 0x804101819b0fbd 0xa0c3f0824684fb)) (q (w 0x121c3c88151029e 0x11c41e18644848f 0x141e04283800a 0x35626880d485cb) (w 0xb9e11f83bb098d 0x149a177c23b0a75 0x10a2178c007023a 0x3843a342ff868e))) (q (q (w 0xcd637f80088667 0x19fa17fc2ff0cb5 0xd34178433b8d12 0x168c0b085ec85e3) (w 0x16a219fc5830b22 0x6ec0bf43478eaa 0x7c00d83f4872f 0xe6e0b081f4803f)) (q (w 0x13ea184c3090975 0x38c22343a5852e 0xe6e037839a8757 0xec62ad81610aa5) (w 0x1821e0c2370fbd 0x15243844061872a 0xb1c1e082c4872b 0x5e407182268783)))) (q (q (q (w 0xf1e08880088787 0xf862e186e10096 0x11e2205c3110bb9 0xe5220cc31102ee) (w 0x16921cac549078e 0x1daa1e3c381066e 0x10ee2c88571018e 0x1dc2223c1bb0011)) (q (w 0x113617482050596 0x5862d181610b21 0xe6e2d1839b0b21 0x170a226c44d05d9) (w 0x552233c6e10096 0x81440d42a18542 0x11a6176814304e6 0xa1c3c380e10011))) (q (q (w 0x2400d820288db 0x1f5223ec23b04f6 0x16e43f644ad804a 0x1f4424f44bb827e) (w 0x17c0a144d9837a 0xb9600d82e489db 0x14a227cc0510265 0xe2a202c4050812)) (q (w 0x38c387440980e6 0xe4421b84528a03 0x141e07e81408a07 0x39e001800701cd) (w 0x732288c18703dd 0x27c01d8015030e 0x50c0a081f303e2 0xee433041cd849e))))) (q (q (q (q (w 0x1429586368a4b 0x144628888068a4f 0x73617681cd05d5 0x30c075809d027d) (w 0x30e1ff844e813b 0x1ee2044c0890275 0x1ad4278413b800e 0x14ae0d582b8889f)) (q (w 0x14d619383210ca1 0x2229cc1730bd5 0x154e41c854780f6 0x10822b1c17508f1) (w 0xb0c2cc4567874e 0x16a617082c68ae7 0x160a2dec2290b31 0x73c15b46498406))) (q (q (w 0xcc41c041cf83ae 0x12ec2c9465b8852 0x6f422644bb8af2 0x197e17182c28af3) (w 0x12d2331c459096d 0x3fc36e4665874e 0x15e62bc85828cdf 0xae01580db0be5)) (q (w 0x1cd22f9c06f0281 0x17841c4838b0682 0x6360c6853e8cff 0x163c1d383370841) (w 0xcf229fc58b0b0e 0xff4294435b86b6 0xbf41f343fb87f6 0x74412a86108b0f)))) (q (q (q (w 0x274075818b001a 0x360a180ed05da 0xba4106820f0749 0x47c216409d85d6) (w 0x5cc00040eb8852 0xb840aa40ed82ea 0x454004411f85ba 0x3b4142418b8222)) (q (w 0x956165881e841f 0xa240fd820505d9 0x3b40dd820f05bb 0x83c07682dc8c23) (w 0x95c1af84a285bb 0xba424684910966 0xbb42d1820d08b2 0x118c3e7875f0306))) (q (q (w 0x69c0de81b30b4a 0x9f403a855f05ba 0x24118821f0b4e 0x83c14486110476) (w 0xa8203ac0ed044e 0x1d41434183853e 0x34174407581da 0x360a1813f006a)) (q (w 0x167c0fc81bb08d9 0x340a1840100b2 0x9dc13c82890182 0x5542b8819b00ea) (w 0x6ec3bb41f98306 0x167c200800c841b 0x3040fc820d08da 0x1d413b82790512))))))))) (q (q (q (q (q (q (q (q (w 0xb0a0fcc1830ae2 0x9dc0fc81b304aa 0x194c16441f980ea 0x7ea106c0750182) (w 0xb2c106827b0d3a 0x11423e420d80ea 0xb0c163827b0406 0x32106c075041a)) (q (w 0x15c42cf8401053a 0x1d0406d80e3001b 0x7e40dd80c104fe 0x3212ac20d00ea) (w 0x5cc00480d70c8e 0x7e40dd80c104aa 0xf9a006c20d00ea 0x166203ac7070b3a))) (q (q (w 0x160a0fcc5a1021e 0x8a415c420d83a6 0x9de166814c84ab 0xa3416788250281) (w 0xbb417580cf0516 0xb3427d42798286 0xa8609e881d056a 0x4fc1388817106d)) (q (w 0x19403582210542 0xbb413c82cf051a 0xd2c414422185d6 0xa361a585ae84f3) (w 0x1e3422783d309e1 0x20aa150c2e30892 0x2c420e42b981b6 0x226046808885bb)))) (q (q (q (w 0xa7e14f82310501 0xf4e22887b107c9 0x118a200c36d0f4d 0x10763a9863b069e) (w 0x552236c1bd0935 0xa1223ec1950c1a 0x5c436b449b8c82 0x12c1ee80f48967)) (q (w 0x4ec046863c81eb 0xe341b3838a811b 0x5f4310868c8b3b 0x184603c838a82fb) (w 0xfda310c3a307c5 0x190618583bb01c2 0x216042863d0591 0x1da43fa847d050d))) (q (q (w 0x1b8430781db047a 0x89a31ec7f70166 0x121a113c0250046 0x16b62d684770672) (w 0x130c21384e50dc1 0x8f41ab845f0cae 0xb8c3e446478006 0x152c24b85c30592)) (q (w 0xe342d686470c2e 0x38c00d838b0b3a 0x14001823d0042 0xb7c09045ad844e) (w 0x170c164877702aa 0x185c0b787d7092e 0x89c11e8287003a 0xb7c25c84c285bf))))) (q (q (q (q (w 0x16741c686470912 0x16b4143801d02f2 0x762cd8227047a 0x119c165881f0d91) (w 0xe3c2ec845285bf 0x8f4042811d022a 0x117c1f78656810b 0x55208ac38d0bce)) (q (w 0x4540b8846f04ce 0x76c023804f071a 0xb7c042860f0cda 0x76c23e408588ce) (w 0x139426141158c1e 0x189410d4267847a 0xe34133846f02aa 0x98408a804d008a))) (q (q (w 0x2141438281032a 0x18f2042c23d08ce 0x21410dc00909ca 0x181c02c81f484c3) (w 0x69c2c185cb08de 0x170c3f386db0236 0x98c0aa82610dc2 0x55c04280090c7a)) (q (w 0x8f41438281032a 0x1b840828008832b 0x656042819504ce 0x65410d85bb0011) (w 0x7600e859b010a 0xa0414381150dc1 0x11142974085847a 0x54e0a98778822b)))) (q (q (q (w 0x12a204cc1470131 0x11420cac7ab02a6 0xeb439e421b87fe 0xa40a3426185ea) (w 0x1ae204ac0950126 0x14199414785c6 0x99613282fe84c7 0xbba133c2f30611)) (q (w 0x11407a42df800e 0x1d61ef807481eb 0x1a8a07ac00301e9 0x38429342ef800e) (w 0x91e195824685ff 0x692184c30505f1 0x1f442c432b8032 0xc3c2ee8353033e))) (q (q (w 0xd4008822e8667 0x1a043f7869305ae 0x1fba008c2e90de6 0x81440c43539066) (w 0x11be2f0873a88cf 0xdc62d783710711 0x1fea23ec4c909b9 0x106e210841b01f2)) (q (w 0x131a254c2e30729 0x1a0a293c3bb0482 0x1c040452f8326 0x9241174081800a) (w 0x92613a8273045f 0x16422d6c2910b09 0x52405f45c38522 0x526037859a817f)))))) (q (q (q (q (q (w 0xf8a2e5c0d9016d 0x154c10145dd85fa 0x10bc3b384308aa7 0x183e347859a8bcf) (w 0x4aa312c63505d5 0xb74161412b8636 0x1fa42bb42dd858e 0x15de0d582b68637)) (q (w 0x160a31ec7a10b05 0x18cc0e646478f8a 0x19b62e182e88caf 0x2460f180910431) (w 0x17d41c580490669 0x143c241e38a12 0x6440c3846a8d07 0x11ae22e81048323))) (q (q (w 0xc1c2e085310645 0x16342c7468588ba 0x1b9c29a82f88b1b 0x1a361db86a48d17) (w 0x160a347c5e903a5 0x170417c45538aa6 0x5bc0be45c18e46 0x1f429c417d82e6)) (q (w 0x1a461ba801c8a73 0xd7c0eb850b0679 0x144416c857a83af 0x61c0eb848d08b2) (w 0x93c0f881ef0072 0x156c1b0808683af 0x6440c7835b067a 0xea427f81a90a66)))) (q (q (q (w 0x6b4161821f096e 0x93c0eb81a70916 0x21e17582cb05da 0x15840c7c05f0399) (w 0x1472043c08703af 0x69c0d482c30752 0x64622c862f0322 0x167c0eb818f0ab6)) (q (w 0xbac16582ed049e 0x105408c859f010e 0x14440c881d6810f 0x7140f881c90aae) (w 0x93c16582c7034e 0x160c13482ed05d6 0x9a404385e70662 0x160c23181bf0016))) (q (q (w 0x18cc1ba801d001a 0x63a043c00d0b06 0x21c2ae818f8416 0x6c2043c00d0b06) (w 0x14642ad82d702b6 0xc3c312863305b2 0x18c30b855109fa 0x504066805900be)) (q (w 0x2c154813f0b3e 0x46407c84890b06 0x1f720adc34b0bce 0x1bec19c86170d36) (w 0xd2c33b8179061e 0x340ad80868323 0x127a043c375003a 0x11840128023057e))))) (q (q (q (q (w 0xd2c0c886170bce 0x56e03b8375003a 0xe8c2cf85cd07c5 0x11520c8c61f05f6) (w 0x7161c781b18b9a 0x126a079c3cf01e5 0x12b20e4c3870046 0x1dc0e2838b0512)) (q (w 0x75e0018005010e 0x3340a082d71059 0x3e409f859f0afe 0x77441c82c70b06) (w 0x814165809500ae 0x75c03b82ed05d2 0x7408a8003038a 0x1eac15041d786ea))) (q (q (w 0x56c0eb81470e42 0xdd400e8115000a 0x118c0df81c502fa 0xdd400e800502b6) (w 0x21e0028003010e 0xb1c0f3812f089d 0x121c08f82f505ba 0x125c14381a10f9e)) (q (w 0x181433b801b0fba 0x6fc23186fb02f2 0x167208ac375003a 0x1e641d081a10fba) (w 0x1bec18781790672 0x19dc2498114825f 0x118c29c8219025e 0x21c1ba801d037e)))) (q (q (q (w 0x4540d08484822b 0xe2c1948482825f 0x45409787dd095a 0x19f43be87ce825f) (w 0xdd400e811508c2 0x21c2ce83570a72 0xc3ee84ad071a 0x5bc19587d8822b)) (q (w 0x4bc10c8115029e 0x21c2ce83570a72 0xc3ee84ad071a 0x181c1188686822b) (w 0x1f40b9853904fa 0x18cc176412f8006 0x454144812f0b06 0x6c24d4115810e))) (q (q (w 0x17c2af412f8392 0x7441e6885e829f 0x1c4c17684dd0b4e 0x11441b1829d09be) (w 0x168c3cd857108aa 0xf6c184415b8d22 0xac36c80270822 0x25c04882170326)) (q (w 0xae03b802901b6 0x56c06d852f042d 0x2440ec87d08123 0xbac14482cb025e) (w 0x514043820505da 0x2460ad81150056 0x25e2008183025d 0x25c0f281dd058d))))))) (q (q (q (q (q (q (w 0x51409080910126 0x1dc01480870056 0xa60e2815b022a 0x1dcc1c7879b08a9) (w 0xa430281150052 0x9fa014c11500ee 0x20fc17682890f9e 0x5cc4218201040a)) (q (w 0xa608a80770052 0x3ca015c0050f5d 0xc129408787aa 0x25e07186448123) (w 0x3ce004811b0261 0x18c208ac4b308c1 0xe5a090c0af0156 0x160a097c00300f6))) (q (q (w 0x54410e41318e4a 0x5be02c86f282b7 0x5f63af81771015 0x68623981a10f75) (w 0x68e19781a3090d 0x71617683530de5 0x7261dd85e507ed 0xbe20ebc0db0055)) (q (w 0x1a5c1d7830b0b3a 0x77638d882483b3 0x1f4a0f2c2791099 0xe4c29441e78892) (w 0x10142288455086a 0xa6417641f18a06 0x28c210420b8412 0x17aa051c109027e)))) (q (q (q (w 0xbb210bc0210036 0x964092421d8536 0xe3402786068463 0x137c18e818c849f) (w 0x67c0c9847684a7 0xba415682708327 0xb2c278419f827e 0x10bc19882b084b3)) (q (w 0x3e40cb84490746 0x7ee0fd858284fb 0x9fe21a84370bf9 0x94214ec7490b4d) (w 0x20ec09f814301fa 0x131c2d342518286 0xab634185a68543 0x166415fc5df05d5))) (q (q (w 0xd34221885485bb 0xc261db85a685eb 0x169a119c2330b4d 0x8e42d34237846e) (w 0xcae26185a68473 0x169a197c4c10b4d 0x11742d3433d898a 0xd6e2f485a686a7)) (q (w 0x169a1b0c4ab08c5 0x12ac1224397897e 0xe8626885a6848b 0x169a1d4c4b90b4d) (w 0xecc2d343af875e 0xede25583c48767 0x169a1dec3bd0b4d 0x8f42d343bb8776))))) (q (q (q (q (w 0x90612085a6847b 0x18aa11fc23f0b4d 0x12ac23043c58956 0x100625586a887b7) (w 0x169a202c4cf0b4d 0x1adc2d344118d56 0x110e38585a6886f 0x169a227c7230b4d)) (q (w 0x1d2c2d3445d8da6 0x97e12f85a688c3 0x1d32231c4ab0d99 0x12ac21244738956) (w 0x120e33a85a6884b 0x169a242c7cd0b4d 0x18e42d344878e8a 0x126e32685a68917))) (q (q (w 0x169a18fc31f0b4d 0x134c2d344ad8ad2 0x12e636585a68967 0x169a25fc54b0b4d) (w 0x12ac36a44c18bc6 0x77e0ef85a68987 0x13520ccc4ab0331 0x19642d344c58956)) (q (w 0xb9e17385a6898f 0x3ba06ac0d50b4d 0x12ac17240ef8956 0x133e255886a85cb) (w 0x102141c4ab0505 0x12ac12340418956 0x6be25581ae848f 0x169a177c2ef0b4d)))) (q (q (q (w 0x12ac19d4135826a 0xbc625582f08677 0x169a082c1050b4d 0xe542d343c38786) (w 0x13462e985a6872b 0x169a1f0c3e10b4d 0xd1c2d343c18782 0xd562558354868f)) (q (w 0x652269c7750b4d 0x742d341958956 0x21604285a6803b 0x1bf226ac4ab0d79) (w 0x12ac20e450b8956 0x144632085a6883b 0x54a113c2270b4d 0x12ac2f341538956))) (q (q (w 0x12a625485a68a33 0x169a28ec5270b4d 0x11ac2d345278d0a 0x7260e485a688d7) (w 0xaa297c5c10b4d 0x12ac0eb402b8956 0x456255811483af 0x169a0ecc1d90b4d)) (q (w 0x1a342d344ab8d1e 0x14e62ef85988a67 0x5522a5c1450b65 0x12322abc2150426) (w 0x1e5c2ca456188b2 0x95c25a45698b2e 0x4da2bdc2250566 0x1f8a053c0a7024e)))))) (q (q (q (q (q (w 0x49e2b88591051e 0x214a09bc2290a55 0xe42b3459585e6 0x9fc279810d0282) (w 0x34422a84510632 0xe7a01cc705019a 0xc7e268831f06ce 0x17ca1b3c29109b5)) (q (w 0x2024137439f81fe 0xc843a844db84e2 0x41405684ac8643 0x5a056c461053a) (w 0x1e840aa4017874e 0x118614882e8820b 0x2236c46d0b05 0x38c01545678122))) (q (q (w 0x38c14145a78002 0x7417883b68507 0x178420445b386ea 0x1cc2f083868b83) (w 0x174e2df838c870f 0x6a40f5829505d9 0x82c051849100d2 0x157400e84590286)) (q (w 0xd341a7855910a2 0xdd42a780090ab6 0x7620d4c4ed0662 0x2142105c41d0672) (w 0x134105827b0592 0x6a419a834d009e 0x140406f85d30716 0x6a606080af07d6)))) (q (q (q (w 0xb2c16085b90aa9 0x106a105c55905d6 0xe8c210831b0296 0xa6402e81dc8297) (w 0xb3c1768143027e 0xb040a5856b0b26 0x82c02182eb0596 0x7fc102820304f6)) (q (w 0x241a6804f009a 0x160c05783eb0a02 0x174c19880df0352 0x140405785d70182) (w 0x202ec5d307d6 0xd841f585010332 0x1cc1c585e1075e 0x1762e9834f00ba))) (q (q (w 0x2206fc80d0285 0x2bc1f5850100ba 0x167c3cd83e480bb 0xae402e83a30182) (w 0x10c02681328297 0x9ec22f84be8087 0x1741db83dd0406 0x124027834f015e)) (q (w 0x51442840498296 0x1242c184bb0086 0xf543bd80e70182 0x1740a585b3077e) (w 0x21442c14043815e 0x194c09940498e52 0x12ec024814500a2 0xefc1ea85b30086))))) (q (q (q (q (w 0x52c07380c10ef6 0x174a021c0af00ba 0x10e0a58043069a 0x167c17d83a307d1) (w 0x10e02183ef0182 0x160a024c14509f1 0x17341f24051905e 0x1761d180c10b3e)) (q (w 0x22073c76f027d 0x2bc2f0846f0812 0x4ce02e83af07de 0x220a5c3a90655) (w 0x3742df838d069e 0x6a602e83ef015e 0xa940d2877d02a9 0x7762e884b30432))) (q (q (w 0xa940d2811f0585 0x174424b83970432 0x6409980c103ba 0xbe4194838d0042) (w 0xebc1f7801b0b3a 0x10c0d480e50a12 0x6602e83eb015e 0x52a0d2c4971071)) (q (w 0x20bc244815b0486 0xe340108133034a 0x85c02e83ef0036 0x10c0d480e50032) (w 0x180c06f4019815e 0xfbc00c84010182 0x16c200cc05d07d6 0x115206fc05d015e)))) (q (q (q (w 0x39439d838f0b6e 0x174057804301be 0xfbc00c851b0032 0x10cc229401980ba) (w 0x185c1a58045085e 0x6c0048651071e 0xfbc05780190c2e 0xfbc2e9401980ba)) (q (w 0x53c0a140df80ba 0x8aa099c0c10b06 0xac401a824d014a 0x50c09f84b1096e) (w 0x242c7858d0016 0x169430e8490814b 0x20bc10287948297 0x15b20d4c56f034b))) (q (q (w 0x52c0d48459034a 0x241b0875301ba 0x3042df8133014a 0x1d4c19880af0746) (w 0xd8406f834d0e1a 0x17418480430032 0x37e2df838a814b 0xeb41f780a50bc2)) (q (w 0x6c30340a580ba 0x162c2dc85848267 0x696148819e8297 0x52c0d285ad08d1) (w 0x11cc3ab81808297 0x13402484bb0042 0x15343018073071a 0x304298802101ca)))))))) (q (q (q (q (q (q (q (w 0x641b080af0086 0x10041e883d505ee 0x29402e83eb07de 0x1ec12782028303) (w 0x214402484ba8353 0x776022864a8093 0x3940d485830092 0xf5405780c10006)) (q (w 0xfac1f7840107a2 0x6402e8181014a 0x19e400440498086 0xbdc057804906ae) (w 0x2941f583ef0802 0x22024c01900ba 0x4ce1f780af0266 0x60600c80a500ba))) (q (q (w 0x4fc07c804f09a9 0x6040a18059071a 0x10c05780c10092 0x922024c05d07de) (w 0x160402f80690762 0xaa4019812f0b06 0xb2202fc13f0286 0x13c19486e5072e)) (q (w 0x13e0f1838d03b2 0x18d4175839710cd 0x13c03d80470eae 0x170402f81dd0006) (w 0x1241d783eb0182 0x11e021805d07de 0x21442c1824f0295 0xebc2f0814300b2)))) (q (q (q (w 0x294060804701be 0x1741f780490032 0x29409940438086 0x6602e80430032) (w 0x10e1f6840d09c1 0xacc27982d31045 0x4dc11481030202 0x1b12023c15902be)) (q (w 0x1382024c6970032 0x17d2027c07d061a 0x50a02ec0490b56 0x50202fc2ed08ce) (w 0xf02052c065021a 0x37e3d0810505b6 0x4061ec844b09e1 0xda2081c00d0b31))) (q (q (w 0x41617f83b901c2 0xeb4361834505f1 0x1b4435081790642 0x52e1dd80088267) (w 0x9d43f78035045d 0x16420acc6810de6 0x384292415f8c36 0x128a0c0c0050eae)) (q (w 0x1d820d4c1d50412 0x52a0eac2f90a5e 0x110a0a5c3f30d76 0x76600183110a4e) (w 0x6d40e1816d02a9 0x114421c85a0836b 0x6d434a84d28387 0xa8426382390992))))) (q (q (q (q (w 0xfe41dd851d05ce 0x10441a4814b0012 0x754179836b094a 0x52e0ec8353080a) (w 0xc44378839707ed 0x19c27941b58d76 0xaac2b9406780da 0x1c5c03381f5034e)) (q (w 0x186c10f80a10496 0x5842e1827304de 0x19b4165859b0b22 0x7d401d814080cf) (w 0x1c5c38e881d104e 0xcfc13980a10496 0x7a40b0866d0c36 0x1d8a036c5c30b22))) (q (q (w 0x1dc2f080090686 0xc2c1e785c500e6 0x215c2b886c50bb6 0x304063859f0cc2) (w 0x7562c881430de6 0x9bc40e824b09f5 0x7540f6806304e6 0x186c10386330412)) (q (w 0x1b42e185910cda 0x167c06085da83ab 0x1a40f6815883bb 0x566069814305da) (w 0x78e12582570cc9 0xd408480130a59 0x50c09f83e907fa 0x9fa009c3a70e0a)))) (q (q (q (w 0x11441c980a5103a 0x10cc10d403588aa 0xb8425384f08417 0x36c1e2829f02aa) (w 0x60a06dc0050ce6 0x46c05e82c90372 0x1acc06d80090e7e 0x36e16587f2817b)) (q (w 0x166a10cc2a70c75 0x194c06f422b8876 0x11dc1158583107e 0x19ac337855f0afe) (w 0x15c41e185910622 0x37401082190b36 0xc2d080c10036 0x197a010c1d90622))) (q (q (w 0x1a9c24885d9034e 0x1bc422b85a1066e 0x1aec0ec85a5036a 0xc4401083f70746) (w 0x7660ea858281bf 0x37c2cd85db00fa 0x50a010c3c30042 0x16441fc8149006a)) (q (w 0x37e2c185a106ea 0x8ae08d811d0011 0x141a117c53905d1 0x166416e82b703d6) (w 0x3e40f5c5390afe 0x160c089811b0473 0xa0414485208487 0x46c2cc80b10156)))))) (q (q (q (q (q (w 0x141a124c1130afe 0x8940e5818900e2 0xad415b822f05ba 0x14e42bf8599027e) (w 0x574149875c80e3 0x33c01b84f309f6 0xb54169813f0a0e 0x26c11482b504aa)) (q (w 0x15fc08d859901f2 0x9242c885a30226 0x17241b78792806f 0x126c156845f0d16) (w 0x2cc05880ab053a 0x72e340859e8313 0x164407c80590312 0x3e40a080370492))) (q (q (w 0x8bc13582b4806f 0x89629c8599027e 0x3e412181250b22 0xdc08d80b10156) (w 0x3429d40378226 0x11840cb85388227 0x46e2c883bd006e 0x10b40cec4330339)) (q (w 0xef408d8037026a 0x4d61ca85828237 0x1c08d835b086d 0xef401b842d000a) (w 0xf9c1bc84548237 0x3240a1879b045f 0xad2064c59f0ae2 0x65c2cc85390ede)))) (q (q (q (w 0x90e05a821f006e 0x682124c36904c5 0x1c20d0c3d702ea 0x190c0ce40718ede) (w 0x1d0401b86230e7a 0x2d41218005000e 0x90e0338578833b 0x1db2126c1490de5)) (q (w 0x93e2cf83a30b9a 0x17e418185d50ca1 0x11242bf42638866 0x98c2d28615008e) (w 0xdc211874300b2 0x11e2c1811b0b32 0x18c41b0800502f5 0xdc21883830236))) (q (q (w 0x9ae11d811282f7 0x11e40ab86150b32 0x1c02c838302f6 0xd842d284310b06) (w 0x5ee08d80370c62 0x71a135c00704d5 0x71e2b181750706 0xc0c1c5838f0185)) (q (w 0x10b4219817b0e7a 0x30e0c0859f006e 0x132419884a1091d 0xe8c02384b5085e) (w 0x148c15982cb0186 0x8a401b85a506c2 0x11e2c1811b0b32 0x11e02382631021))))) (q (q (q (q (w 0x1d0a061c4750b45 0xca4061417b8846 0x9d41c5845902ae 0x34c1f482fb096e) (w 0x16941dc859f0746 0x46c01b816906c2 0x60633185a28187 0xe8c06185910342)) (q (w 0x5a41b085a5015e 0xd0417c811b006e 0x1a740ff40c3876a 0x168c31781a70556) (w 0x169405781a10206 0x46c01b816906c2 0x30e02c80c30662 0xee4061824f0b21))) (q (q (w 0xdc02c817b085e 0x1c413e81408187 0x15fa0bdc5a308b2 0x204422481a18a0e) (w 0x34081817b0b4a 0x2d408d809b024a 0x50a081c0c3015e 0x40c2c880d30186)) (q (w 0x195a061c3b90b3e 0x40e0618583029e 0x5a62a2816f02d1 0x76c0aa811509dd) (w 0x96c1a580f31022 0x1c0028113108e 0x2d4057811b006e 0x167c01b816881e7)))) (q (q (q (w 0x3cc2c880c30772 0x19fc02c861481e7 0x1414380ef02ae 0x160c05a83b5015e) (w 0x185441681ee815f 0x1694057810281df 0x46c07980c30b32 0x8a40238180815f)) (q (w 0xe8c2d280af0b22 0x46c07985990186 0x194439b83da808f 0x40c2f08047109a) (w 0x1c1da80c301e6 0x65c023c11b006e 0x46c04d8071006e 0x30e165866c815f))) (q (q (w 0x11c318826b058a 0x11e0ce80af006e 0x2be01b819d0589 0x41416481a70735) (w 0x11c2cd803706d2 0x82c31140f383d2 0x1dac06080f30b3e 0x1822079c0470b36)) (q (w 0x1c079858303a6 0x15c2079c037008e 0x9344208591017a 0x74c2c1859b0b3e) (w 0xee4057811b09d6 0x2f601b804701e6 0x18b2057c11f015d 0x160c02c855f02da))))))) (q (q (q (q (q (q (w 0x166c12681430cd6 0xfa430780af01a6 0x2f4135859101a6 0x3cc1dc859f0746) (w 0x2be0ce8037008e 0x166a05ec4590b49 0xdec22940f38192 0xfec0b2839105fa)) (q (w 0x8bc27e84ff0a2e 0x4fc0a1810b00d6 0x9c413a81870ed6 0x8a4023859b0136) (w 0x34c08d80af0b32 0x1b8c0c1406b8b3e 0x51401780c5040a 0x20c0a48657039a))) (q (q (w 0x35c00380050b06 0x20e0928000805f 0x52432b80550a95 0xed42c1802f05f2) (w 0x1c405c80b70106 0x3cc035859101ae 0x11c01b809b000a 0xbe0ce811b015e)) (q (w 0xdc003869f0491 0x15601783b9008e 0x16442b880c7024d 0x172c05c807080d7) (w 0xdc04d805500d6 0x67408d80af0b32 0x502017c02f0772 0x166202ac583029e)))) (q (q (q (w 0x207c140406b8fc6 0x166a04dc0d7047e 0xbc2d085110a86 0x29c21983c8815f) (w 0x1c02a814500a6 0xf842cc802f0b42 0x60c04d82cb000a 0x16426b40538982)) (q (w 0x167c041805280ab 0x14e00280d7047e 0x20c00080af0b05 0x141f0859900a6) (w 0x26c16580d7047e 0x1214078847c80a7 0x3414481830166 0x14c29c85ff010a))) (q (q (w 0xbc06b809b0596 0x38406a841280a7 0x20e029823f0776 0x15c404186550b3d) (w 0x72c2c8405380a6 0xe6204dc0530107 0x207429b80a500b6 0x29e21a827f0a26)) (q (w 0x1154053831d09bd 0x17140a083590b42 0x15c41dd80c107e6 0x1644017813f018e) (w 0x11442e1809b00a6 0x3641f9405380a6 0xeec02983f90b6e 0x58413940538136))))) (q (q (q (q (w 0x12b204dc5910b06 0x19c421640a78456 0x120c1fc80af8612 0x8f40718286816f) (w 0x85412f81548173 0x25422f85830426 0x196c1b683450292 0x111418f861f0abe)) (q (w 0x166c17d83110cba 0x3742e2864507ee 0x46436e857104ce 0x120c29980b701f2) (w 0xc2431f80b90b22 0x1c7c2ab82ee812b 0x1842af876b0b06 0x122c198834d0b36))) (q (q (w 0x29c00484310182 0xbc18480950456 0x160c102820080c3 0x160a04ac0670c36) (w 0x74004812f00da 0x29e1ba8049061a 0x12a405bc1490b05 0x169435385d9078e)) (q (w 0x1842d083150296 0xe8c053859b05f6 0x2e61f983bb07ea 0x16942a485d90d4d) (w 0x118412185830596 0x42c885c300ce 0x2e4183859b0b42 0xe8c1dd80a70012)))) (q (q (q (w 0x2e603083f507e6 0x89c01280950b21 0x29c05c8021003e 0x1841fa83f30776) (w 0x28c1bb8140803f 0x9fc05284f30212 0x2c22a84510726 0x1842d0801f07f2)) (q (w 0x21406f40958b36 0x70c2bf818b0952 0x166c00f83f900c2 0x1ec0ec4095812a) (w 0x176c33083bb0012 0x14c25484948147 0x1b42c1812f0012 0x2541ba801d0146))) (q (q (w 0x13c2c140a780c2 0x29c010847100da 0x7c04a8375003a 0x85c303401f80c2) (w 0x842b8828f0136 0xc06e80230036 0x164400f80c100c2 0x117a00dc375003a)) (q (w 0x24055851d0956 0xdd400e801f025e 0x170c04d40218036 0x7400f80c10042) (w 0x740ea402186ea 0x16ea011c58306ea 0x16442b880e501b6 0x3642a38042809f)))))) (q (q (q (q (q (w 0x840248023009e 0x7c1ba801d0036 0x7c060805e8037 0x3042e1827302ae) (w 0x1daa010c591003e 0x842c1801f0182 0x160a010c01b0b36 0x6c010800d102a)) (q (w 0x72200dc01f0182 0xbc4004401f81c2 0x1462010c0470052 0x167c0668071022e) (w 0x16403986568047 0xbec394838d0b06 0x11c1a6802307ce 0x195a011c0210b3e))) (q (q (w 0x160c013805900ee 0xc3c37d802b0346 0x11c011800902f2 0x39a011c5cd0042) (w 0x157c03985af05ea 0x304010834d09da 0x160a010c0230032 0x7408b80f50472)) (q (w 0x1542011c30906ea 0x63c2aa402b831e 0xae2c1802b0a0e 0x504027c2af05d5) (w 0x1861a6874280bf 0xaa038c34d0ec9 0xdd400e805900f6 0xae038806100e6)))) (q (q (q (w 0xac022834d0b5d 0xd3401580230c3e 0xae00c808e8047 0xd3400380030862) (w 0x17400040718046 0xc178811d085e 0x1c2039c023069a 0x1c28c842f00ba)) (q (w 0x1760398023069a 0xc041c5832707e1 0x10a2038c4250bf2 0xc31d80710056) (w 0x1cc011834d000e 0x23a015c05d008a 0x160a038c0070006 0x10a400c80710042))) (q (q (w 0xd3401180730056 0x642d785f88033 0x661a6805d008a 0x55c13c82bf0ad1) (w 0xf74101820507b6 0xbec02581170276 0x6403d87290e86 0x661a6802300e6)) (q (w 0x18ec001804b02fd 0x1d0c00c807b069a 0x4fa010c07b069a 0x56c15180bf0aca) (w 0xe242d785e10062 0x1c074811701f2 0x12c09d86270032 0xd34001807b0042))))) (q (q (q (w 0x15941ff83e68047 0x22c2cf861f010e 0x16bc0118603011a 0x1c074838905f6) (w 0x84394813b0032 0x1d0c1a6800300f6 0xf8a010c34d00f6 0x17541c240238bf6)) (q (w 0x19a41a6842f0866 0xae1a68431075a 0x184018c16f0b21 0xae00c802b0b3e) (w 0xf6c1b8844109a1 0xd3413c849d0f82 0x12e01580450096 0x16042ae81370aa9))) (q (w 0x1762c181410ffa 0x94406985810281 0x6402e80ad0b3e 0xac08e811701f2) (w 0x842c1804b08be 0xbb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15436537990),(6,12550856879),(8,4206249493862954754077),(9,4243210554148806836246),(11,807171665994927526810191773768),(12,120410416275595),(13,14429937778),(14,102816619053134),(15,1040449723704696946),(16,120410416210059),(17,7896026166514128830518),(20,963884132261617799),(21,120410416038027),(22,92487031332919954129707026),(23,1794195),(24,12214984791),(26,409875949904388119),(27,14698111123),(28,517963990832963655),(32,569518312461471699435135221875),(33,8006855315719552426126),(35,14698537107),(36,127008090284239),(37,1058472370967797899),(39,265738769448263694),(40,932341891030114350),(41,9865936922),(42,9597313083),(46,1035948324711170187),(47,32438814629902),(51,126457663111215),(53,837732756368056342),(54,15436529711),(58,8043600134497370824774),(64,113259563843727),(65,14362787866),(66,842273745968218226),(68,66498631664601462463430801),(72,8634008573885799587975),(75,968389382498607239),(76,62870636576519777332330632),(78,26038730769),(81,69823399115041718437724274),(82,6107553803),(86,8338914727845095194738),(87,986406526229823576),(91,13825851407),(93,335889),(94,128650578813027),(97,1548470),(100,14362542159),(117,8117553796211801292946),(118,12282355879),(119,32340942624705050115883026),(123,71032730812578761746538634),(125,224855966588942),(128,1062968823366779037),(143,12685107368),(144,1058466322848080019),(145,4243233078744281899050),(146,1040432131183337622),(148,34759827421229969580310534),(149,227807868816639183338535624730),(150,3959816221),(151,8486434621845811880075),(152,96767157788718),(153,581901642010853752857947226247),(154,6936818031165765992494),(155,4243233054552609906714),(163,120409074057373),(164,13824811023),(165,1058472920454709362),(166,222104838832168),(169,842273197487636595),(172,4206249493862954754095),(173,12148154512),(175,1490992),(177,8670956116774760267930),(181,792729753027223687),(190,127008761045127),(196,69521315270104604231188594),(197,102814874558598),(198,3874275662226906292268),(199,385041),(200,986405979695939783),(201,127006882013353),(202,8744810645413869043827),(203,120410617389210),(204,1040455773166624883),(207,32439351566358),(208,10469466126),(209,1908873),(210,3959873558),(212,490934144315301935),(215,581898014790542441863391010931),(216,1753168),(218,8523364134390055624818),(219,842273746907775115),(223,1040455772629557383),(225,14630453277),(226,5838929975),(227,4746655843864587399496715541536906),(229,14361747482),(230,3221610510),(231,59927343505434),(234,13893025839),(235,6863013050369298194547),(236,13893025966),(238,1040445322906222615),(239,1058472919582482546),(241,517963990765641781),(242,8670987648569691291822),(243,120410080764061),(245,102265050751002),(248,224306479620121),(252,14631256091),(253,96768433111086),(254,792729752825872427),(262,1058448728715903022),(263,101167352111254),(264,1918682085339255078928),(268,579425761895389517357620773002),(269,753751),(270,393257),(272,43434669170736),(274,102265050816538),(279,396364601266192399),(280,8523229028602338467990),(281,100617462112370),(283,102816485367922),(288,102816350888050),(290,819754100241612915),(291,576949881779781130929118003315),(297,30830855391952376468742188),(298,517946396431958042),(300,134156258082877),(304,120410953392282),(305,1058472920857927887),(306,1053963273782313099),(307,118210990121095),(315,1819487788522111016),(319,213311497658440),(321,8043748803868984664179),(326,1058466322848489614),(367,8633918500243380584595),(370,981902925864427635),(388,120410953375858),(393,8523413693231168536710),(400,127008157278374),(401,127008761258150),(407,134155586912370),(409,127007485976711),(413,8523413677836462268531),(414,134154512908402),(419,69823546729544850863652978),(425,129208120270962),(426,579422134970316159343226077299),(429,842271545871089778),(432,15705333875),(434,579421832554398342737652990090),(435,7785480247),(440,1067469673812541582),(445,51132592922694),(447,98967926169768),(451,7822351843439678726283),(459,124808731189362),(463,50033081049117),(464,16443416690),(466,213309081354280),(469,972895730502393991),(473,120410819158130),(477,118211661160562),(478,120410684416114),(480,6936818041063652671602),(483,1053892345885933582),(485,968387729405624455),(489,986372986695770134),(491,1040432681274695830),(493,15436898419),(494,1040432130981970062),(509,224306345467980),(514,124259244089458),(517,1044962121572802695),(520,1062978720179503218),(523,130305953980587),(524,1040455773166362759),(542,224306613780509),(543,3431499767861029175324),(547,842269349062525062),(550,102816082640952),(551,1058472920589443186),(558,990912325082046578),(560,491575),(561,6863013045421294633075),(565,1058472916428152946),(566,1062978719843835950),(569,6899902034917157068915),(575,56631425949737),(577,986407080079450226),(579,8338874179505261527154),(588,1058470171474780360),(589,986407080079573106),(593,490934144315260968),(598,986406526230118514),(604,1058472918307479666),(606,16443400371),(607,8338910223695174844530),(609,6936818044912748806259),(610,1103500118286581875),(611,1099007517198532722),(615,7785363769252576936051),(617,1058473471284396146),(618,6899902032168378056819),(619,6107389966),(620,71032730812568866141888668),(621,88859811129698100147765288),(625,92919940562998),(633,213856219643910),(634,129207784136843),(635,216055242899462),(637,213308745809960),(638,222652312666118),(639,224851335921670),(640,972895730905047175),(641,6107553869),(642,118477903405421912725274630),(645,981904029939548275),(646,3187015),(647,3186983),(652,8080637785666051260531),(657,128655343083563),(660,224306009833544),(661,481917599077490714),(663,1058472920589369458),(664,972895730300936330),(665,986406525491798130),(666,1058466323519627465),(669,8633918497494601515146),(671,579421832443605242671085830170),(675,932341339932188806),(681,932338592495321134),(688,517973337956999210),(689,1040455772025577647),(691,8634112168222302593199),(699,481918149437284378),(700,129205166080046),(701,4243233067197262110767),(707,463919145969901590),(708,43435675926575),(714,14564303000),(723,8486470650093142138995),(724,102815948423322),(727,113813011112078),(730,819738705199718534),(732,6107389974),(734,102262299353139),(737,1491001),(738,119311441690777),(739,224855966539786),(742,1753177),(743,712784),(749,1040449725315334286),(750,463919145969926223),(751,10469482555),(752,116562259992721),(758,3691397158),(759,127008761110703),(760,102816283861146),(761,5301985306),(763,120410416455834),(764,14832853192),(765,117659958714422),(766,213310893555784),(768,977394931881607310),(771,8634058125027579117706),(772,8634062630277010899082),(773,968387732895285383),(774,102816753819802),(776,936862535235526801),(777,63227824873528),(778,481917598876090382),(779,1058466322848465038),(780,129207784038539),(781,450608),(783,120410617757896),(784,116004383023174),(787,96218677321870),(788,517946946456313882),(792,1058466323049865370),(795,8486470663288824971398),(797,1040449725315760270),(798,128104447197230),(799,118211594215559),(801,118211594494102),(803,1058449279075876910),(804,93469629595694),(807,129207314784410),(810,5838684185),(811,9664061454),(814,5301813265),(816,1040449725517127830),(819,129207784661197),(827,114363102478471),(829,8671005660219488985293),(832,5838921754),(836,1040455771153162409),(837,1058466323519627468),(841,47832514355250),(844,1269903),(846,1450044),(847,118209782145162),(848,1040449725516931207),(855,1237018),(856,1040432131183132807),(857,1058466873409495179),(861,1040450275608019079),(864,1058449279075721355),(867,120960977158219),(872,1040450275608289415),(885,6107537434),(887,1062970472500002995),(892,1040445326933483655),(896,1269911),(897,32438411829274),(899,517963990832963654),(904,6973711533054328791094),(906,224854087524358),(907,213308745850927),(908,222657211752454),(909,3959857177),(910,222104838873135),(911,102816485294234),(912,120409073991837),(914,96768768532615),(915,1058449279075868826),(918,1044962122311000233),(919,1040428282691272873),(920,103366643761299),(921,6107144206),(924,7933036814230610911367),(926,120410617741466),(927,842273747645841542),(928,98416425255046),(938,1040449725651321031),(940,116006195052594),(942,517946396499173414),(949,5301985302),(951,12483526683),(952,846779546095444138),(959,842269349196808334),(961,13825605713),(963,968374537145409671),(965,1058466873409249419),(967,15638143144),(974,96768768655499),(977,4746653365566915461945481910894726),(978,6936818041062713122950),(982,23575750664013640577925126),(985,96768767614991),(1005,1044962121572728967),(1010,102816485359770),(1011,846779546028318867),(1013,8633913996085943459883),(1016,151044402599570505968350543878),(1020,118761685672083),(1025,647241),(1026,1040455772629491847),(1029,1040455770481934478),(1031,1040445877024596103),(1032,1058466873409659027),(1035,213858971246598),(1038,213858702778378),(1040,792729752825061391),(1042,2176950012070290743302),(1043,222654258888719),(1048,96768164479022),(1058,252556090431464459462022324230),(1061,113261912113209),(1063,1040455773166551190),(1067,1040455773166624918),(1069,65289853522526062416937096),(1070,1040455771018879144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15d42c282050259 0xc5c19280d30126 0xecc2f08387027e 0xc056859f090e) (w 0x45c07c834d000e 0x117c02e803f008a 0x64015811d0096 0xfe0698590800f)) (q (w 0x1fac2ba87030b09 0xac08e811701f2 0x842c1804b0032 0x18609b859880bb) (w 0x165c2be82d10c51 0x3e4003805d00c2 0x12c0108583022e 0x8a003c02b023a))) (q (q (w 0x3e430f83a30d02 0x167c1c682fb0b5e 0x1141a680070c76 0x22003c02b0032) (w 0x63200cc0071022 0xbb41c9825703a2 0x173c26e84df05d2 0x137425782708043)) (q (w 0x8bc0a140238522 0x11607183ca8057 0x13ea025c76f03d5 0x1762cc82cd103a) (w 0x7e4035868103b9 0x1c617e838080c3 0x1ce02485950d15 0xf5a03bc5bd0b21)))) (q (q (q (w 0x4ac17540878462 0x3fc228845305d2 0xdf41ae84528117 0xf1c2d0408d8722) (w 0x24e27b8504811f 0x207401a84030bf9 0x6141084095814a 0x186c2f682cd059e)) (q (w 0x17cc2c1409b88c2 0x29e1998582814b 0x10e2ed80430091 0x804101819b06fd) (w 0x2fe32182f88173 0xc407830f06c9 0x16e42818094818b 0xec01e849081ab))) (q (q (w 0x35e0d985828077 0x160a06cc11d036d 0x5f42c140db8efe 0x37e226858281bb) (w 0x1c1a011c02307c9 0x143413f40398072 0x11543838319002e 0xf4038401788a2)) (q (w 0x177409480650282 0x1154068837b0726 0xf617e858708a2 0x22032c33b10b9) (w 0xf42d14071805e 0x171c1fd403d87fe 0x38600b80130dd6 0x14fa072c0390b41))))) (q (q (q (q (w 0x2e41eb40e78d02 0x3c61ff802a81d3 0x21e0ba808701d1 0x4fc0a080c100b2) (w 0x132c1b3816681d3 0x150429485150902 0x82400a84ff09ee 0x34c0a5859e81e7)) (q (w 0xb3c13b40f58182 0x13cc27e809d0176 0x8b4413851e813b 0x2862dc824b0142) (w 0x43c052810f01d1 0x2ee0608124814b 0x160a052c0a50b35 0x168207fc5f301d2))) (q (q (w 0xd2052c599014a 0x1ac01ac0d5080e 0x16642cd85910b86 0x167a035c5a1014a) (w 0x16403185db01c2 0xf72052c5830182 0xd3c34f40d5892e 0x292081c5db0c76)) (q (w 0x119426b85b901d2 0x1664035810f06ea 0x15403040a58b42 0x1ac2c885990b86) (w 0x16e202ac5a1014a 0x166c07f8591006a 0x1860fc85a10b32 0x21a035c3530bdd)))) (q (q (q (w 0x216c2b840878182 0x195426381a30182 0x113c1d084d3027e 0xdc40b886890b3e) (w 0x77c20881550c76 0x6fc004834f0c32 0x29602983530972 0x2403d8087027d)) (q (w 0x1ee0fc80530122 0x14ac2bb80a109ad 0x2942d2807b0b06 0x154134859903f2) (w 0x86203dc5a100c2 0x3142ed80430b6a 0x3d42dc404380f2 0x166402a807b0b22))) (q (q (w 0x30403e80a280f3 0xc2c02185b90c02 0x20c0ea85830092 0x1e403d806100aa) (w 0x151a021c599021e 0x10c2d0405580fa 0x160c06a80648087 0x160a030c05900de)) (q (w 0x4cc06481d700be 0x1e2c217800900c2 0x166407c876f0892 0x118a030c043005e) (w 0x17cc2c181750d5e 0x186021802f00c2 0x160c38e84cd0961 0x32429e81d708b6)))))) (q (q (q (q (q (w 0x2c099871509fa 0x11243c583a30012 0x42c083876f032e 0xbc244846501f2) (w 0x1e74392800880f3 0x17cc2c1817508c6 0xbc030820500f2 0x12da030c5990086)) (q (w 0x2c38a853d08b6 0x11243c583a30012 0x122407c876f032e 0x5ac2af4079805e) (w 0x1aec23b878f0cba 0x1e2c00481770622 0x177c2cf80c10892 0x18a434082710b06))) (q (q (w 0x88410280790be6 0xbc03b85910b86 0x166403084650086 0x205c1d240618b36) (w 0x34410482070042 0x1bc01585f300be 0x10141a3402b87fe 0x1e4015859e80f3)) (q (w 0xd4c23286670a5e 0x18403585830086 0xfc078406b8b32 0x10c03580ad0b3e) (w 0xfe2cd806106a6 0x133c23180b10c61 0x58a030c175024a 0xc2c081840f0d32)))) (q (q (q (w 0x22035c0730092 0x1c03083330242 0x146434c81ae80c3 0x1c1a5802f00e2) (w 0x10c01f806100d6 0x8e0698022805f 0x98c00c86f903b1 0x10c01f802f0696)) (q (w 0xef42358630805f 0xd4c0f288050012 0x10c01f8007005e 0xfe06981a4805f) (w 0x186181839d0709 0x41c2d280f30c29 0x200c02f808d0216 0x119403780ff0ed6))) (q (q (w 0x1942c185990b36 0x136a032c02f06c2 0x13ec28788170be6 0xb3c16680cf030a) (w 0x186c230819f0eba 0x166c2c885c300ee 0x19623280650b32 0x209c3f8851702cd)) (q (w 0x17e02f82eb00d2 0xbec07c86210855 0x1c2b180e9038e 0x17c42280ee80d3) (w 0x17e0d5829b052e 0x10c00381bf00e1 0x1ae017836100ca 0x1ac1ff80230b21))))) (q (q (q (q (w 0xbc1b081990b3e 0x1a7c330402380ca 0xd1a032c0070612 0x11142fc84410642) (w 0x7c350800904ca 0xe5c05d401f8612 0x10cc07c842d07a6 0xffc035c45101d2)) (q (w 0x5d42f7801f0b3e 0x166c03781a0803f 0x1174132800880e7 0x1cc03cc3090892) (w 0x166a039c3090d42 0x160c039859f0056 0xbc0218465003e 0x89200fc5990046))) (q (q (w 0xfdc07c831100f2 0xc240cf80c1095a 0x1642015c5910522 0x1664015859f007e) (w 0xbc00f80230086 0x4fc07c83d2803f 0x10cc03580688057 0x94c176403f88a2)) (q (w 0xba416682cf00be 0xfc2c185a500be 0xac06680d10b32 0x1942cf83ff0b9e) (w 0x9a4021802f08ca 0x2ba017c023003e 0xc241fc86610e02 0xbc2c8403f8092)))) (q (q (q (w 0x34c1ff802a805f 0xfc2cf802f0057 0x7e0218023003e 0x50402788170e2d) (w 0xbe0fe85828047 0x166a01fc0450001 0x392021c1f90be6 0x1262cf804587fe)) (q (w 0x160c02485a70b21 0x952021c01f0086 0x55c0fc81411042 0x160c30d85ed040a) (w 0x10c134822900ce 0xa0c0244043803e 0x7b4017404f8002 0x20940a0825500b2))) (q (q (w 0xb3c0ab8015030a 0x17b4102819f059a 0x8a430d829108c2 0x10c00f804f0b22) (w 0xf42cf40158b32 0x41c38d8092805f 0x5242f980230216 0x2c2d385830ed6)) (q (w 0xf7c2cd82690002 0x1974085805c807b 0x1d7404d82cf02ba 0x170c03b8461033e) (w 0xbc01e80670b22 0x166400f859b0b46 0x10e2e68620807b 0xa3430b860b0321))))))) (q (q (q (q (q (q (w 0x1c02380550012 0xf6c01e81e50696 0x128a027c01f002a 0x15ec0e781a9043a) (w 0x10a421783a301f2 0x1244246833106be 0x12c29184590892 0x160c2cc85a30b4a)) (q (w 0x12e00f80010122 0x1f406083cb0b3d 0x242c1819f0d26 0x7542e180770b22) (w 0x12c2cc8007008e 0x5600a804f007a 0xf618481970afd 0x8c2c1820f0b85))) (q (q (w 0xf3426e8289052e 0xe8c1f18319087e 0x30409e80d1085a 0x86c1e9843306c6) (w 0xf42cf83ff0b9e 0x3e42cc80fd082a 0x2e2011c01503f2 0x5cc3c382850466)) (q (w 0x16c04e403d81c6 0x83c07680b8808f 0x12c11982868097 0x3040a4858301da) (w 0x12e0a08059027e 0x1642027c023002a 0x4fc2cd85a1006a 0xd60118599009e)))) (q (q (q (w 0x87c24982590569 0xe8c1d0833d065e 0xbec18283e305f2 0xe3c33d86770716) (w 0xffc10d85cf0866 0xfe000803f0b3e 0x16409f80c10795 0x1692027c0010282)) (q (w 0x13c25f821f0a56 0xfc22f85670b06 0x50402c8001000a 0x7c00a8599006a) (w 0x11c3d6403f8046 0x75400480cb0066 0x3c1ba859100a6 0x5406080590796))) (q (q (w 0x50409f80350b32 0x8c0418023007e 0x25c004400f807e 0x15dc28f802c8067) (w 0x2da016c8270a56 0x18dc0a08059007a 0xcc09f80c10612 0x190c0c4861f009a)) (q (w 0x4fc0608309095a 0x10a019c14100b2 0xa3430b861f05f6 0xd62cf80590696) (w 0x2442c1802d0b49 0x33402580350002 0x4fc0a080330b3e 0x5400f859904d2))))) (q (q (q (q (w 0x2fa016c00f0046 0x3ac1a284930202 0x117c2fc861f0596 0x126c321818908c2) (w 0xc242c880ad095a 0x30400a800f0106 0xb409f814100b2 0x1f6a007c023003e)) (q (w 0x17e4363401582f2 0x7e17d83070b12 0xfcc1fa83ad0ea9 0x1ecc13a40238b8a) (w 0x6f42c1402d8286 0xd603e85828067 0x1fa01ec1770b05 0x6ec2c1403f83d2))) (q (q (w 0x11e0fb85828087 0x160a025c16d0b05 0x189c2c1404d842a 0x14e2398582809f) (w 0x160a02ac1e90a75 0x1dc42c1405b8e5e 0x17e07b858280bb 0x160a032c7a50b05)) (q (w 0xf042c140678fce 0x1ae20c858280d3 0x160a039c40b0b05 0x1c9c2c1407789b2) (w 0x1ee0f482de80f3 0x160a006c00d0b05 0x5ac2c1407d8e5a 0x21e097858280ff)))) (q (q (q (w 0x160a048c4470b05 0x20142c1409b9016 0xb60168582813b 0x168a050c6110b05) (w 0x1e8c30340a3817a 0xa34030803e814b 0x1c1a580190bf2 0x38409e80128033)) (q (w 0xfe154800e8027 0x18600785c30af1 0x184006c00d001d 0xd7c16b84a280c3) (w 0x158423082d90922 0x15fc2d280a308fe 0x13c2056c5910b46 0x65c2fb84bd032a))) (q (q (w 0x46417181470892 0x69c03080ad001e 0x65c20b86ee815f 0xb8c0f381470892) (w 0x2b4058c00f0232 0x1860d38061015e 0x3c057c5c301bd 0x3c03080ae816f)) (q (w 0x2be11a800e80c3 0x3a05cc237001d 0x70400740bb8372 0xce019800e817b) (w 0x3a05fc35b001d 0x44400740c58232 0x336161800e8193 0x3a06ac2c7001d)))))) (q (q (q (q (q (w 0xb8c00740df858a 0x396164800e81c3 0x3a06bc0d7001d 0x90400740438086) (w 0x3ae11d800e81d3 0x3a076c2bb001d 0xaf400740ef85c2 0x3ce359800e81e3)) (q (w 0x3a07ac6c1001d 0x1cc400740f78e22 0x14e029800e81fb 0x3a02ac055001d) (w 0x17c007405d80ba 0x36e06d800e80bf 0x3a080c721001d 0x19400741058c1a))) (q (q (w 0x41e3f2800e80cb 0x3a033c067001d 0x1a40074109826a 0x42e261800e80d3) (w 0x3a03bc077001d 0x834007407980f2 0x1ee03d800e821f 0x3a088c18b001d)) (q (w 0x191c007411388da 0x45e0ca800e822b 0x3a00ec01d001d 0xfc0084119823e) (w 0x216042800e8023 0x3a08dc4d5001d 0x21c007411d82a6 0xa6014800e810f)))) (q (q (q (w 0x3a08fc71f001d 0x1cfc00740918122 0xfe01f81588243 0x3a092c5a9001d) (w 0x17c4007401b8036 0x3e06c800e824f 0x47c06d804f02a9 0x167c0158590809f)) (q (w 0x1fe026807e8057 0x34030801b0055 0xb6069802c8057 0xf6c03c84e90225) (w 0x69c09380ac80c3 0xdcc09c80ac81b3 0x114421984f1022e 0x2a43fc84c507f2))) (q (q (w 0x36407680af0e82 0x24403081a700a6 0x167c01880a48153 0xac03080530152) (w 0x2a60128606814b 0x294028c03500a2 0x186015806100a6 0x184052c20502bd)) (q (w 0x3840564061816e 0x167c016859081b3 0x19405a8637005b 0x36406f821f0122) (w 0x14c1ed805f034e 0x18fa032c02b00c2 0x36e01285310a16 0xb400282e51062))))) (q (q (q (q (w 0x36406f821f00ca 0x14c1ed805f034e 0xb6052802b00c2 0xb601680c301a9) (w 0x162c2ba80f70115 0x14e16580e108c2 0x170c00d81c50b3d 0x142016c02d0b22)) (q (w 0x2b430d8111040a 0xcc0d380870b22 0x72a028c02d0056 0x3e4030c5910036) (w 0x222028c051005a 0x9420f80a10866 0x240ad825d0b42 0x33407e810b0aa6))) (q (q (w 0x21c029811500ee 0x3e41ed849f0662 0x2402380a8804b 0x14c07e805d0aa6) (w 0xb40158025010e 0x29408a402580a2 0x2a2023c02b00a6 0x3f405f8553006a)) (q (w 0x940238053019a 0x9602880870056 0x168c2d081230b35 0xac0d380330b4a) (w 0x13d402f4035804a 0x192400180da808f 0x167c06080590082 0x3f4073813f0282)))) (q (q (q (w 0x11c01a80f900a6 0xac016802507b6 0x9601680f900c2 0x92015c3ff0071) (w 0x3bc0334025801a 0xee4304402d82aa 0x162a01ac0330122 0x1fc0aa403988c2)) (q (w 0x7ea020c0d70122 0x1a7441840478d3a 0x552029c04b00a3 0x35c0188053020e) (w 0xd8401281990b3e 0x14e06f82cb021e 0x1762cf83ff00e9 0x14202fc09d0121))) (q (q (w 0xeec028c59f0062 0x464272804b067a 0x24401280df0596 0x14e0128053014e) (w 0x94030c0dd0121 0x19e087806586c2 0x26c02c87330071 0x12c02880350afe)) (q (w 0x94083812702aa 0x141b0804301ae 0x43c02982cb00ce 0x6c028403581be) (w 0x55402580df0596 0x9406b8035020e 0x17c012403581ca 0x17201cc03306c2)))))))) (q (q (q (q (q (q (w 0x11e419182fb0e7a 0x2d401983610332 0xe405781550096 0xe601280d7006a) (w 0x212a028c03300c9 0xbec1fc84df011e 0x11e43fc847b00b2 0x12c189807d0136)) (q (w 0x2d4057860902aa 0x35c0128051000a 0xe401983610086 0x64c0984005806a) (w 0x6c201cc1b50622 0x29c02080390f06 0x2fc05c80e900d2 0x9402180ed000a))) (q (q (w 0x1a7402d4005806a 0x1e41658025005a 0xb6002811b023e 0x6642cf8031009d) (w 0xb41b08005004a 0x47408f8154805b 0x1340404031800a 0x12c02d82450c92)) (q (w 0x94016803102a2 0x1642016c005006a 0x55c01a821f0bda 0x1406a81e103f6) (w 0x35416580468063 0x2e401881550096 0x14012802d006a 0x162c2fd8016800b)))) (q (q (q (w 0xdd4232859f0d02 0xdc07c83610332 0xcc1b0809d0122 0x18200bc025000a) (w 0x141b08025006e 0xfe40e1402d8066 0xc6059857f07e6 0x1ac04880ab0192)) (q (w 0xcc1b08005004a 0x39c2cf4035805a 0x3e400b802d006a 0x1e3a00bc033000a) (w 0x120c29980730c7a 0x16441488010805b 0x15fc048802d0b3e 0x9400280c5006e))) (q (q (w 0x1640134011802e 0x68c09f80c10282 0x9e01e80730622 0x24408480ab0061) (w 0x1407880f9004e 0x20c0088017004a 0x22002c00501f2 0x1405b4009806e)) (q (w 0x360368005801a 0x46111828b04dd 0x186c38b881d04e5 0x18c037884b0022) (w 0x960ea8004802f 0x186a013c0050292 0x1c7200bc01703da 0x7cc0d684fd0022))))) (q (q (q (q (w 0x50c06780cb03ea 0x7c0474011800a 0x137a00fc00505f6 0x11dc1fa847b07f2) (w 0x55c136859b003e 0x50407c80c10022 0x50c069859f0332 0x3401385a506c2)) (q (w 0x2f424e40118b22 0x193c011402786a2 0x23440180950b42 0x17cc2cf80f90ae2) (w 0x166c06080c701a6 0x3400880050286 0x16440128005002e 0x3cc2738026801b))) (q (q (w 0x1b4412380148023 0x3ac090817901c6 0x5e0588100802b 0x5434f86b100e1) (w 0x10f2008c0110b3e 0x166c07d821b1006 0x15fc00280110292 0x52008c00d002e)) (q (w 0x3e4070812701ea 0x16841cf80ff0afe 0x4400680050b36 0x552008c0110092) (w 0x39408281710176 0x26200ac281050e 0xeac193832d04ce 0x98432782f900ae)))) (q (q (q (w 0x24a00bc003002e 0x27c08684ff03e2 0x5c05d81248047 0x3e400580230b42) (w 0x17cc32b8001040a 0x5242cd8143039a 0xf7c002800d04d2 0xbc2cd40178022)) (q (w 0x213a008c011002e 0x50c0608361003e 0x166c00285f301f2 0xa14271800e802f) (w 0x842d0828906aa 0x5c2cf85cd0056 0x50c060826908ca 0x166c2f980f900f6))) (q (q (w 0x100c309400f800a 0x13cc27d85fd052e 0x28c000803b0016 0x82404f8803001e) (w 0x2340a185f3040e 0x5242cd85a5039a 0x2e0088005001a 0x1d62007c0130b41)) (q (w 0x543308457043e 0x64002401190ae 0xa42cf80450027 0x3040a080f90022) (w 0x46005800d0286 0xa42cf8013001d 0x4402c80630206 0x342328375000a)))))) (q (q (q (w 0x48402a40118016 0xba2009c005000e 0x1c640a6829703c6 0x1684103820901a2) (w 0x3e400981cd0b3e 0x5600281430282 0x1e00380090025 0x18c1ba800f0b3d)) (q (w 0x6fc00a8005000e 0x4423283610332 0x1262003c00d0016 0x140414183ad0a6a) (w 0xf6c0008029012e 0x3400380008013 0x87c21380548003 0x28c2f084b70e72))) (q (q (w 0xe8c1e7818f0abe 0xa404b85010506 0x1c00480010006 0x6006800b000a) (w 0x50406080f90109 0x400e80050ed6 0x400e800500de 0x170c01f859e8007)) (w 0x14000801b0b22 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1180 u95 95) u119 119),(R u60 Z2233 60),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z348 u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z2670 u50 50) u56 56),(R Z348 u79 79)⟩,⟨Z624,Z1777,Z3328,Z624⟩,⟨(R Z969 u81 81),(R (R (R Z1984 u47 47) u55 55) u167 167),Z4017,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1236,(R (R (R Z2302 u47 47) u61 61) u173 173),(R u65 Z128 65)⟩,⟨(R u1 Z420 1),Z1428,Z2753,(R u1 Z420 1)⟩,⟨(R Z666 u79 79),(R u98 Z1827 98),Z3613,(R Z666 u79 79)⟩,⟨(R u82 Z1011 82),(R (R Z2063 u112 112) u120 120),(R (R Z4129 u56 56) u120 120),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1280,(R u126 Z2361 126),(R u65 Z226 65)⟩,⟨Z512,(R Z1494 u95 95),(R (R Z2959 u123 123) u125 125),Z512⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1880,Z3800,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R Z2114 u97 97),Z1069,Z1069⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1325 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u15 Z309 15)⟩,⟨Z554,(R u126 Z1535 126),(R u128 (R u126 Z3214 126) 128),Z554⟩,⟨Z935,(R u34 Z1912 34),Z3915,Z935⟩,⟨(R u82 Z1113 82),Z2174,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1187 32),(R u48 Z2241 48),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z395,Z1394,Z2700,Z395⟩,⟨(R u15 Z631 15),Z1781,Z3488,(R u15 Z631 15)⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z4039,(R u18 Z981 18)⟩⟩,⟨⟨Z172,Z1248,(R (R Z2323 u111 111) u125 125),Z172⟩,⟨(R u65 Z440 65),Z1447,(R (R Z2802 u114 114) u120 120),(R u65 Z440 65)⟩,⟨Z671,(R u98 Z1837 98),Z3641,Z671⟩,⟨Z1027,Z2080,Z1027,Z1027⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1290 18),(R u126 Z2365 126),(R u65 Z233 65)⟩,⟨(R u15 Z519 15),(R (R Z1499 u95 95) u125 125),Z2965,(R u15 Z519 15)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1888,Z3854,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨Z1076,(R u34 Z2119 34),Z1076,Z1076⟩⟩,⟨⟨(R u15 Z317 15),Z1341,(R (R (R Z2615 u55 55) u59 59) u179 179),(R u15 Z317 15)⟩,⟨(R Z564 u79 79),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R u128 (R u126 Z3218 126) 128),(R Z564 u79 79)⟩,⟨Z948,(R u98 Z1936 98),Z3929,Z948⟩,⟨Z1129,(R (R (R Z2196 u47 47) u59 59) u171 171),Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1205 u56 56),(R (R Z2270 u112 112) u124 124),(R u1 Z100 1)⟩,⟨Z401,(R u60 (R u32 Z1401 32) 60),(R (R (R Z2726 u55 55) u61 61) u181 181),Z401⟩,⟨Z650,Z1792,Z3496,Z650⟩,⟨(R u18 Z985 18),(R u48 Z2013 48),(R (R Z4046 u56 56) u120 120),(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1262,(R (R Z2328 u111 111) u125 125),(R Z190 u66 66)⟩,⟨(R u65 Z449 65),Z1464,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z449 65)⟩,⟨Z716,Z1852,Z3665,Z716⟩,⟨(R Z1048 u17 17),Z2094,(R Z1048 u17 17),(R Z1048 u17 17)⟩⟩,⟨⟨Z275,(R u18 Z1302 18),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z275⟩,⟨(R u15 Z530 15),(R u32 Z1503 32),(R u126 Z2997 126),(R u15 Z530 15)⟩,⟨(R u82 Z907 82),Z1898,Z3896,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z323,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2641 u119 119) u123 123),Z323⟩,⟨Z612,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 (R Z3228 u125 125) 126),Z612⟩,⟨Z952,(R u98 Z1943 98),(R (R Z3936 u56 56) u120 120),Z952⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2217 u111 111) u123 123),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1232 u96 96) u120 120),Z2285,(R u65 Z116 65)⟩,⟨Z405,(R u32 Z1411 32),(R (R Z2747 u119 119) u125 125),Z405⟩,⟨Z654,(R u34 Z1800 34),Z3524,Z654⟩,⟨(R u82 Z1000 82),(R Z2034 u56 56),(R (R Z4061 u56 56) u120 120),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1271,(R u48 Z2333 48),(R u1 Z207 1)⟩,⟨Z486,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2946,Z486⟩,⟨Z722,Z1867,Z3745,Z722⟩,⟨Z1058,Z2103,Z1058,Z1058⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2499,Z300⟩,⟨Z542,(R u32 Z1514 32),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),Z542⟩,⟨Z922,Z1905,Z3908,Z922⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z336,Z1375,(R (R Z2646 u119 119) u123 123),Z336⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3321,Z618⟩,⟨Z963,Z1965,Z3951,Z963⟩,⟨(R Z1176 u95 95),Z2223,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u60 (R u48 Z2235 48) 60),(R u65 Z24 65)⟩,⟨(R Z352 u79 79),(R Z1391 u123 123),(R (R (R Z2694 u114 114) u120 120) u124 124),(R Z352 u79 79)⟩,⟨Z626,Z1778,Z3385,Z626⟩,⟨Z970,Z1997,(R (R Z4030 u56 56) u120 120),Z970⟩⟩,⟨⟨(R u65 Z129 65),Z1239,Z2307,(R u65 Z129 65)⟩,⟨(R u1 Z421 1),(R (R Z1442 u96 96) u124 124),(R (R (R Z2779 u50 50) u56 56) u62 62),(R u1 Z421 1)⟩,⟨(R Z667 u79 79),(R u98 Z1828 98),Z3632,(R Z667 u79 79)⟩,⟨(R u82 Z1012 82),Z2064,(R (R Z4154 u56 56) u120 120),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1282 u81 81),Z2362,(R u65 Z227 65)⟩,⟨(R u15 Z513 15),(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R u15 Z513 15)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1881,Z3817,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),(R Z2115 u97 97),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1329 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u15 Z314 15)⟩,⟨Z558,(R u126 Z1536 126),(R u128 (R u126 Z3215 126) 128),Z558⟩,⟨Z936,(R u34 Z1916 34),Z3918,Z936⟩,⟨(R u82 Z1114 82),(R (R (R Z2191 u47 47) u59 59) u171 171),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1190 32),(R u60 (R u48 Z2242 48) 60),Z88⟩,⟨Z398,(R u32 Z1395 32),Z2719,Z398⟩,⟨(R u15 Z632 15),Z1789,Z3489,(R u15 Z632 15)⟩,⟨(R u18 Z982 18),(R (R Z2009 u111 111) u119 119),Z4040,(R u18 Z982 18)⟩⟩,⟨⟨Z175,(R Z1256 u17 17),(R Z2324 u111 111),Z175⟩,⟨(R u65 Z443 65),Z1452,Z2912,(R u65 Z443 65)⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1839 98),Z3642,(R (R Z694 u16 16) u142 142)⟩,⟨Z1038,Z2083,Z1038,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),(R u126 Z2374 126),(R u65 Z237 65)⟩,⟨(R u15 Z524 15),Z1500,(R u60 Z2968 60),(R u15 Z524 15)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1892,Z3866,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1077 18),(R u34 Z2132 34),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1344,(R (R (R Z2616 u55 55) u59 59) u179 179),(R u15 Z318 15)⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R u128 (R u126 Z3219 126) 128),(R (R Z588 u16 16) u140 140)⟩,⟨Z949,(R u98 Z1937 98),Z3930,Z949⟩,⟨Z1132,Z2200,Z1132,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R (R Z2275 u112 112) u124 124),(R u1 Z101 1)⟩,⟨Z402,(R u60 Z1403 60),Z2732,Z402⟩,⟨Z651,(R Z1794 u97 97),Z3498,Z651⟩,⟨(R u82 Z997 82),(R u48 Z2016 48),Z4055,(R u82 Z997 82)⟩⟩,⟨⟨Z194,Z1265,Z2329,Z194⟩,⟨(R u65 Z450 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z450 65)⟩,⟨Z719,Z1854,Z3670,Z719⟩,⟨Z1051,Z2096,Z1051,Z1051⟩⟩,⟨⟨Z287,(R u18 Z1303 18),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z287⟩,⟨(R u15 Z531 15),Z1506,(R u126 Z2998 126),(R u15 Z531 15)⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z3901,(R u82 Z910 82)⟩,⟨(R u18 Z1088 18),(R u98 Z2151 98),(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨Z330,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),Z330⟩,⟨Z613,(R u98 Z1735 98),Z3317,Z613⟩,⟨Z960,(R u98 Z1950 98),Z3937,Z960⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2219 u111 111) u123 123),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1233 u96 96) u120 120),(R (R (R Z2297 u47 47) u61 61) u173 173),(R u65 Z125 65)⟩,⟨Z406,(R u60 (R u32 Z1412 32) 60),(R (R Z2748 u119 119) u125 125),Z406⟩,⟨Z663,(R u34 Z1810 34),Z3546,Z663⟩,⟨(R u82 Z1007 82),Z2041,(R (R Z4110 u56 56) u120 120),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u48 Z2342 48),(R u1 Z211 1)⟩,⟨Z497,Z1478,Z2947,Z497⟩,⟨Z723,Z1868,Z3756,Z723⟩,⟨Z1063,Z2106,Z1063,Z1063⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1319 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u15 Z302 15)⟩,⟨Z546,Z1532,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),Z546⟩,⟨Z924,(R u34 Z1906 34),Z3912,Z924⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z342,Z1381,Z2647,Z342⟩,⟨(R u15 Z620 15),Z1746,Z3323,(R u15 Z620 15)⟩,⟨(R Z964 u81 81),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3955,(R Z964 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2224 48),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u48 Z2236 48),(R u65 Z25 65)⟩,⟨Z363,(R (R Z1392 u95 95) u123 123),(R (R (R Z2695 u114 114) u120 120) u124 124),Z363⟩,⟨Z628,Z1779,Z3424,Z628⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z4034,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1242,Z2309,(R u65 Z130 65)⟩,⟨(R u1 Z423 1),(R (R Z1443 u96 96) u124 124),(R u126 Z2787 126),(R u1 Z423 1)⟩,⟨(R Z668 u79 79),(R u98 Z1829 98),Z3635,(R Z668 u79 79)⟩,⟨Z1021,Z2067,(R (R Z4158 u56 56) u120 120),Z1021⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u81 81),(R u126 Z2363 126),(R u65 Z231 65)⟩,⟨(R u15 Z517 15),(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R u15 Z517 15)⟩,⟨Z814,Z1886,Z3823,Z814⟩,⟨(R Z1072 u81 81),(R Z2116 u97 97),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1331 82),Z2594,(R u15 Z315 15)⟩,⟨(R Z559 u79 79),(R u126 Z1545 126),(R u128 (R u126 Z3216 126) 128),(R Z559 u79 79)⟩,⟨(R Z940 u17 17),(R u34 Z1918 34),Z3923,(R Z940 u17 17)⟩,⟨(R u82 Z1119 82),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1196 32),Z2253,(R u1 Z89 1)⟩,⟨Z399,(R u32 Z1399 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z399⟩,⟨(R u15 Z633 15),Z1790,Z3491,(R u15 Z633 15)⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z4044,(R u18 Z983 18)⟩⟩,⟨⟨Z184,(R Z1259 u17 17),(R (R Z2325 u111 111) u125 125),Z184⟩,⟨(R u65 Z446 65),Z1453,Z2920,(R u65 Z446 65)⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1840 98),Z3651,(R (R Z695 u16 16) u142 142)⟩,⟨Z1039,Z2091,Z1039,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),(R u126 Z2375 126),(R u65 Z238 65)⟩,⟨(R u15 Z525 15),(R u32 Z1501 32),(R u60 Z2969 60),(R u15 Z525 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,Z3868,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z319,Z1349,(R (R (R Z2620 u55 55) u59 59) u179 179),Z319⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u126 Z3222 126),(R (R Z590 u16 16) u140 140)⟩,⟨Z950,(R u98 Z1938 98),Z3934,Z950⟩,⟨Z1135,Z2205,Z1135,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,Z2276,(R u1 Z102 1)⟩,⟨Z403,(R u32 Z1406 32),Z2736,Z403⟩,⟨Z652,(R Z1795 u97 97),Z3500,Z652⟩,⟨(R u82 Z998 82),(R u48 Z2020 48),Z4059,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1267,(R u48 Z2330 48),(R u1 Z205 1)⟩,⟨(R u65 Z452 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z452 65)⟩,⟨Z720,Z1855,Z3689,Z720⟩,⟨Z1053,Z2097,Z1053,Z1053⟩⟩,⟨⟨Z288,(R u18 Z1305 18),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z288⟩,⟨Z536,Z1508,(R (R Z3015 u114 114) u124 124),Z536⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),Z3902,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨Z332,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2643 u119 119),Z332⟩,⟨Z615,(R u98 Z1736 98),Z3318,Z615⟩,⟨Z961,Z1958,Z3944,Z961⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2221 u111 111) u123 123),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1234 u96 96) u120 120),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u65 Z126 65)⟩,⟨(R u1 Z411 1),(R u60 (R u32 Z1413 32) 60),(R (R Z2750 u119 119) u125 125),(R u1 Z411 1)⟩,⟨Z664,(R u34 Z1811 34),Z3559,Z664⟩,⟨(R u82 Z1008 82),Z2044,Z4114,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1274,(R u48 Z2344 48),(R u1 Z212 1)⟩,⟨Z498,Z1481,Z2948,Z498⟩,⟨(R u15 Z735 15),(R Z1874 u33 33),Z3774,(R u15 Z735 15)⟩,⟨Z1064,Z2109,Z1064,Z1064⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1322 82),Z2525,(R u15 Z305 15)⟩,⟨Z547,(R u126 Z1533 126),(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),Z547⟩,⟨Z926,(R u34 Z1910 34),Z3913,Z926⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z345,(R Z1388 u95 95),(R u60 Z2655 60),Z345⟩,⟨(R u15 Z621 15),Z1763,Z3325,(R u15 Z621 15)⟩,⟨(R Z966 u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3956,(R Z966 u81 81)⟩,⟨(R Z1178 u119 119),(R u48 Z2228 48),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1184 32),(R u60 (R u48 Z2240 48) 60),(R u65 Z28 65)⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1393 u95 95) u123 123),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z379 u16 16) u136 136)⟩,⟨(R u15 Z630 15),Z1780,Z3427,(R u15 Z630 15)⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),Z4038,(R u18 Z972 18)⟩⟩,⟨⟨Z139,Z1247,Z2320,Z139⟩,⟨(R u65 Z437 65),(R (R Z1445 u96 96) u124 124),(R u126 Z2788 126),(R u65 Z437 65)⟩,⟨(R Z670 u79 79),(R u98 Z1836 98),Z3639,(R Z670 u79 79)⟩,⟨Z1023,Z2076,(R (R Z4162 u56 56) u120 120),Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R Z1286 u81 81),Z2364,(R u65 Z232 65)⟩,⟨(R u15 Z518 15),(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u15 Z518 15)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1887,Z3848,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R Z1074 u81 81),Z2117,(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z316,(R u82 Z1332 82),Z2610,Z316⟩,⟨(R Z560 u79 79),(R u126 Z1546 126),(R u128 (R u126 Z3217 126) 128),(R Z560 u79 79)⟩,⟨(R Z941 u17 17),(R u98 Z1932 98),Z3924,(R Z941 u17 17)⟩,⟨Z1126,(R (R (R Z2195 u47 47) u59 59) u171 171),Z1126,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1199 32),Z2258,(R u1 Z99 1)⟩,⟨Z400,(R u32 Z1400 32),(R (R (R Z2724 u55 55) u61 61) u181 181),Z400⟩,⟨(R u15 Z634 15),Z1791,Z3495,(R u15 Z634 15)⟩,⟨(R u18 Z984 18),Z2011,Z4045,(R u18 Z984 18)⟩⟩,⟨⟨Z185,(R Z1260 u17 17),(R (R Z2326 u111 111) u125 125),Z185⟩,⟨(R u65 Z447 65),Z1455,Z2922,(R u65 Z447 65)⟩,⟨Z706,(R u98 Z1841 98),Z3661,Z706⟩,⟨(R Z1046 u17 17),Z2093,(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u65 Z239 65)⟩,⟨(R u15 Z529 15),(R u32 Z1502 32),(R (R Z2990 u50 50) u62 62),(R u15 Z529 15)⟩,⟨(R u82 Z906 82),Z1894,Z3895,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2636,(R u15 Z320 15)⟩,⟨Z611,(R u34 Z1720 34),(R u126 Z3223 126),Z611⟩,⟨Z951,(R u98 Z1942 98),Z3935,Z951⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2211,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1230 u96 96) u120 120),Z2283,(R u1 Z103 1)⟩,⟨Z404,(R u60 (R u32 Z1407 32) 60),Z2745,Z404⟩,⟨Z653,(R Z1796 u97 97),Z3505,Z653⟩,⟨(R u82 Z999 82),(R u48 Z2029 48),Z4060,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1268,(R u48 Z2331 48),(R u1 Z206 1)⟩,⟨Z455,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2938 u59 59) u61 61) u185 185),Z455⟩,⟨Z721,Z1866,Z3691,Z721⟩,⟨Z1057,Z2102,Z1057,Z1057⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2488,(R Z298 u66 66)⟩,⟨Z541,(R u32 Z1512 32),(R u60 Z3091 60),Z541⟩,⟨Z917,(R Z1903 u97 97),Z3907,Z917⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z333,Z1370,(R (R Z2645 u119 119) u123 123),Z333⟩,⟨Z616,(R u98 Z1739 98),Z3319,Z616⟩,⟨Z962,Z1962,Z3945,Z962⟩,⟨Z1161,(R (R Z2222 u111 111) u123 123),Z1161,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1235,(R (R (R Z2300 u47 47) u61 61) u173 173),(R u65 Z127 65)⟩,⟨(R u1 Z417 1),Z1423,(R (R Z2752 u119 119) u125 125),(R u1 Z417 1)⟩,⟨(R Z665 u79 79),(R u98 Z1826 98),Z3560,(R Z665 u79 79)⟩,⟨(R u82 Z1009 82),(R (R Z2058 u112 112) u120 120),(R (R Z4120 u56 56) u120 120),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R Z2354 u62 62),(R u65 Z225 65)⟩,⟨(R Z510 u66 66),Z1490,Z2958,(R Z510 u66 66)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R Z1875 u33 33),Z3794,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R Z2112 u97 97),Z1065,Z1065⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u15 Z308 15)⟩,⟨Z548,Z1534,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),Z548⟩,⟨Z934,(R u34 Z1911 34),(R (R Z3914 u56 56) u120 120),Z934⟩,⟨(R u82 Z1109 82),Z2170,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1389 u95 95) u123 123),(R u60 Z2656 60),(R Z347 u79 79)⟩,⟨(R u15 Z622 15),(R Z1769 u33 33),Z3327,(R u15 Z622 15)⟩,⟨(R Z967 u81 81),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z3957 u56 56) u120 120),(R Z967 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 (R u48 Z2229 48) 60),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
