import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1865022 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1876169) (lf 10940022812) (lf 9518817198302440800262)) (node (lf 12013707411) (lf 990912328639266970) (lf 128655075131446) (lf 12013707411)) (node (lf 1400995) (lf 1892559) (lf 1400995) (lf 1400995)) (node (lf 8929043885775664726162) (lf 3309861) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 13355901063) (lf 15638077641) (lf 123155906297886) (lf 13355901063)) (node (lf 100615985488019) (lf 1585320401323098144) (lf 13826023502) (lf 100615985488019)) (node (lf 8486322021408760414342) (lf 134156727894194) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100617260679318) (lf 3375457) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 42333143965709) (lf 62128917192777) (lf 15033720928) (lf 42333143965709)) (node (lf 1269787) (lf 2007269) (lf 15436914790) (lf 1269787)) (node (lf 1450157) (lf 1693419988130267192) (lf 1450157) (lf 1450157)) (node (lf 9150418326558640242840) (lf 3506545) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 96217938911367) (lf 16443416787) (lf 15369355310) (lf 96217938911367)) (node (lf 10478164982626875817996) (lf 136905372803303) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11879702673) (lf 3187075) (lf 11879702673) (lf 11879702673)) (node (lf 483383) (lf 3539325) (lf 483383) (lf 483383)))) (node (node (node (lf 1597575) (lf 1026937276964864194) (lf 13087506460) (lf 1597575)) (node (lf 12013756563) (lf 1810525) (lf 138550679928886) (lf 12013756563)) (node (lf 1417379) (lf 62129722695729) (lf 1417379) (lf 1417379)) (node (lf 1482931) (lf 3547567) (lf 1482931) (lf 1482931))) (node (node (lf 900812294115631238) (lf 120410282221707) (lf 131951999451166) (lf 900812294115631238)) (node (lf 10671546503) (lf 15101296848) (lf 15436636262) (lf 10671546503)) (node (lf 11879653543) (lf 68727597867123) (lf 11879653543) (lf 11879653543)) (node (lf 66524279021593) (lf 3490145) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 43431850270727) (lf 132506252353741) (lf 16107462768) (lf 43431850270727)) (node (lf 87421711769747) (lf 1612345848116068390) (lf 16644874360) (lf 87421711769747)) (node (lf 3288719375) (lf 16712106216) (lf 3288719375) (lf 3288719375)) (node (lf 12550758555) (lf 3408249) (lf 12550758555) (lf 12550758555))) (node (node (lf 7600842271574581174410) (lf 1720518) (lf 133052584837166) (lf 7600842271574581174410)) (node (lf 10671571094) (lf 1062978719843958954) (lf 10671571094) (lf 10671571094)) (node (lf 11879653521) (lf 3383707) (lf 11879653521) (lf 11879653521)) (node (lf 450591) (lf 95667175669776) (lf 450591) (lf 450591)))) (node (node (node (lf 1335443) (lf 15503794375) (lf 138548935098396) (lf 1335443)) (node (lf 10182981059645284720658) (lf 68725987057693) (lf 123157785346106) (lf 10182981059645284720658)) (node (lf 1876149) (lf 1657386792259289136) (lf 1876149) (lf 1876149)) (node (lf 16443187381) (lf 3162443) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403045515) (lf 1504246261309063238) (lf 11677319203) (lf 10403045515)) (node (lf 48932092846089) (lf 1859683) (lf 16644595832) (lf 48932092846089)) (node (lf 11879653513) (lf 139104933028083) (lf 11879653513) (lf 11879653513)) (node (lf 12416639145) (lf 3408231) (lf 12416639145) (lf 12416639145))) (node (node (lf 96216999387275) (lf 14698586323) (lf 100067235512366) (lf 96216999387275)) (node (lf 102815008776339) (lf 15504007335) (lf 102815008776339) (lf 102815008776339)) (node (lf 11879702695) (lf 16712007864) (lf 11879702695) (lf 11879702695)) (node (lf 1532061) (lf 3539321) (lf 1532061) (lf 1532061))) (node (node (lf 82209907429036952849072140) (lf 14094483606) (lf 12214362166) (lf 82209907429036952849072140)) (node (lf 18144022470681) (lf 68727060930605) (lf 18144022470681) (lf 18144022470681)) (node (lf 102816619602099) (lf 3408153) (lf 102816619602099) (lf 102816619602099)) (node (lf 614467) (lf 86871619387416) (lf 614467) (lf 614467)))) (node (node (node (lf 10134610055) (lf 8486430125394151096454) (lf 102265185058846) (lf 10134610055)) (node (lf 87421443301511) (lf 139103322218709) (lf 131953878499386) (lf 87421443301511)) (node (lf 100617059360903) (lf 1666395641519685682) (lf 100617059360903) (lf 100617059360903)) (node (lf 101717107859607) (lf 3359067) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13624369291) (lf 1712209) (lf 12483584058) (lf 13624369291)) (node (lf 84122707067016) (lf 8929278099347788546210) (lf 15369715802) (lf 84122707067016)) (node (lf 102816082649227) (lf 9298276040562678857908) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416622745) (lf 3408241) (lf 12416622745) (lf 12416622745))) (node (node (lf 113810124972175) (lf 16309182611) (lf 113261375242286) (lf 113810124972175)) (node (lf 120409073901723) (lf 66528037642343) (lf 120409073901723) (lf 120409073901723)) (node (lf 792729753094504590) (lf 208915598835804) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373))) (node (node (lf 936845489248256140) (lf 1558296054712582170) (lf 123157516910646) (lf 936845489248256140)) (node (lf 53328528777241) (lf 1974447) (lf 53328528777241) (lf 53328528777241)) (node (lf 133603213631667) (lf 3522845) (lf 133603213631667) (lf 133603213631667)) (node (lf 11953940565911115726914) (lf 102264782405656) (lf 11953940565911115726914) (lf 11953940565911115726914))))) (node (node (node (node (lf 1138823) (lf 1745101) (lf 95667980976156) (lf 1138823)) (node (lf 10403111059) (lf 120960977617050) (lf 131953610063926) (lf 10403111059)) (node (lf 1466531) (lf 1892527) (lf 1466531) (lf 1466531)) (node (lf 8929061900174174208146) (lf 3326245) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 13745036271623) (lf 14027399305) (lf 15369224222) (lf 13745036271623)) (node (lf 10671546515) (lf 1585320401323032608) (lf 14631329882) (lf 10671546515)) (node (lf 1384489) (lf 1099011914909499570) (lf 1384489) (lf 1384489)) (node (lf 1515577) (lf 3408225) (lf 1515577) (lf 1515577))) (node (node (lf 918828892453732493) (lf 62128917192721) (lf 1876131) (lf 918828892453732493)) (node (lf 50029859676187) (lf 1892455) (lf 15705350250) (lf 50029859676187)) (node (lf 1417357) (lf 1693419988130136120) (lf 1417357) (lf 1417357)) (node (lf 1531963) (lf 3539313) (lf 1531963) (lf 1531963))) (node (node (lf 113810124955783) (lf 14295916693) (lf 126455514972206) (lf 113810124955783)) (node (lf 14832345237) (lf 136904835915945) (lf 14832345237) (lf 14832345237)) (node (lf 16174686383) (lf 3326211) (lf 16174686383) (lf 16174686383)) (node (lf 483375) (lf 3383707) (lf 483375) (lf 483375)))) (node (node (node (lf 1204363) (lf 1630279) (lf 119857237147676) (lf 1204363)) (node (lf 14161240211) (lf 68725987057755) (lf 13087752250) (lf 14161240211)) (node (lf 1417385) (lf 1657386792527921232) (lf 1417385) (lf 1417385)) (node (lf 12148170901) (lf 3260741) (lf 12148170901) (lf 12148170901))) (node (node (lf 1138699) (lf 8634004080183119200394) (lf 133051511095326) (lf 1138699)) (node (lf 12282224791) (lf 1843420) (lf 15705071722) (lf 12282224791)) (node (lf 12416524455) (lf 68727597867093) (lf 12416524455) (lf 12416524455)) (node (lf 11511308765289750364200) (lf 3514795) (lf 11511308765289750364200) (lf 11511308765289750364200))) (node (node (lf 43432789811215) (lf 132506252353737) (lf 16241680498) (lf 43432789811215)) (node (lf 87421711769739) (lf 15638257891) (lf 16913309820) (lf 87421711769739)) (node (lf 3154436111) (lf 136905574121656) (lf 3154436111) (lf 3154436111)) (node (lf 102816283967642) (lf 3424633) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7600842271574581174406) (lf 14094483606) (lf 136351119769646) (lf 7600842271574581174406)) (node (lf 10671571086) (lf 1941613) (lf 10671571086) (lf 10671571086)) (node (lf 16174686377) (lf 3457297) (lf 16174686377) (lf 16174686377)) (node (lf 385055) (lf 100065222246416) (lf 385055) (lf 385055)))) (node (node (node (lf 1597587) (lf 15503843527) (lf 10940039198) (lf 1597587)) (node (lf 954862087519248530) (lf 68725718556701) (lf 15369453626) (lf 954862087519248530)) (node (lf 1026919682631073954) (lf 16175145169) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1482901) (lf 3359055) (lf 1482901) (lf 1482901))) (node (node (lf 11476787339) (lf 1504246261309063182) (lf 11678277678) (lf 11476787339)) (node (lf 84628054144109948558278664) (lf 63229100089443) (lf 16913031292) (lf 84628054144109948558278664)) (node (lf 15637815465) (lf 136905641320629) (lf 15637815465) (lf 15637815465)) (node (lf 12416639129) (lf 3359083) (lf 12416639129) (lf 12416639129))) (node (node (lf 87420906365063) (lf 16309199059) (lf 102266258800686) (lf 87420906365063)) (node (lf 120407194820755) (lf 15503777959) (lf 120407194820755) (lf 120407194820755)) (node (lf 11879702671) (lf 136905574121656) (lf 11879702671) (lf 11879702671)) (node (lf 2072763) (lf 3187075) (lf 2072763) (lf 2072763))) (node (node (lf 82209907429036952849072136) (lf 66526963769369) (lf 13087719478) (lf 82209907429036952849072136)) (node (lf 53328528793629) (lf 1974507) (lf 53328528793629) (lf 53328528793629)) (node (lf 100617462112403) (lf 3473689) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630403) (lf 10939990040) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11208351879) (lf 7047028807) (lf 13087522846) (lf 11208351879)) (node (lf 100615985504407) (lf 9298154428528259072156) (lf 133053390143546) (lf 100615985504407)) (node (lf 127005875364007) (lf 134706483716275) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352135846) (lf 3391835) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7453250302387237781643) (lf 62128917192783) (lf 1597603) (lf 7453250302387237781643)) (node (lf 101165338640532) (lf 893029) (lf 138553095848026) (lf 101165338640532)) (node (lf 8633913990596238000266) (lf 2039929) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16711622837) (lf 3441009) (lf 16711622837) (lf 16711622837))) (node (node (lf 96217938911371) (lf 8929206032956583854226) (lf 119858445107246) (lf 96217938911371)) (node (lf 8043618171440365453450) (lf 66528037642313) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1450033) (lf 208915598770268) (lf 1450033) (lf 1450033)) (node (lf 2072749) (lf 3416479) (lf 2072749) (lf 2072749))) (node (node (lf 1204243) (lf 121510733439179) (lf 12214640694) (lf 1204243)) (node (lf 53328528777233) (lf 1925351) (lf 53328528777233) (lf 53328528777233)) (node (lf 133602945163411) (lf 3178789) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745091) (lf 13087473688) (lf 1745091) (lf 1745091))))) (node (node (node (node (lf 1204359) (lf 1876173) (lf 100066027552796) (lf 1204359)) (node (lf 12013723795) (lf 120960977551514) (lf 133053121708086) (lf 12013723795)) (node (lf 1859747) (lf 1695919) (lf 1859747) (lf 1859747)) (node (lf 1482805) (lf 3211577) (lf 1482805) (lf 1482805))) (node (node (lf 22541666230281) (lf 58829979639883) (lf 126454441230366) (lf 22541666230281)) (node (lf 12282159251) (lf 1585320401054597152) (lf 15033983072) (lf 12282159251)) (node (lf 3825606697) (lf 133605831098546) (lf 3825606697) (lf 3825606697)) (node (lf 66524279136297) (lf 3440993) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1171471) (lf 123709085573325) (lf 15436374118) (lf 1171471)) (node (lf 50029725442067) (lf 1612345848116297798) (lf 16108003440) (lf 50029725442067)) (node (lf 1941677) (lf 1693419987324829752) (lf 1941677) (lf 1941677)) (node (lf 12550824107) (lf 3359091) (lf 12550824107) (lf 12550824107))) (node (node (lf 113811198828687) (lf 16443482325) (lf 128654538260526) (lf 113811198828687)) (node (lf 1302559) (lf 8855486620552901755048) (lf 1302559) (lf 1302559)) (node (lf 11879686289) (lf 3350935) (lf 11879686289) (lf 11879686289)) (node (lf 483359) (lf 86871082516496) (lf 483359) (lf 483359)))) (node (node (node (lf 1335435) (lf 56630151028807) (lf 123155772080156) (lf 1335435)) (node (lf 14161436819) (lf 53332555816989) (lf 113262180548666) (lf 14161436819)) (node (lf 1482921) (lf 1657386792527921200) (lf 1482921) (lf 1482921)) (node (lf 16443154611) (lf 3293509) (lf 16443154611) (lf 16443154611))) (node (node (lf 5033271307) (lf 14832771277) (lf 136350046027806) (lf 5033271307)) (node (lf 12282159239) (lf 15101296848) (lf 16107724912) (lf 12282159239)) (node (lf 15637749927) (lf 68727597867061) (lf 15637749927) (lf 15637749927)) (node (lf 12416639157) (lf 3539297) (lf 12416639157) (lf 12416639157))) (node (node (lf 43433863553039) (lf 8855378520966094717072) (lf 16644333688) (lf 43433863553039)) (node (lf 102815008792731) (lf 15638257863) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318524510351) (lf 16712106168) (lf 97318524510351) (lf 97318524510351)) (node (lf 1532085) (lf 3449251) (lf 1532085) (lf 1532085))) (node (node (lf 1187857) (lf 1720470) (lf 138550143057966) (lf 1187857)) (node (lf 10671538318) (lf 68727060930667) (lf 10671538318) (lf 10671538318)) (node (lf 8855234388183685070992) (lf 3522833) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1515697) (lf 102264245534736) (lf 1515697) (lf 1515697)))) (node (node (node (lf 873787397950750854) (lf 13893165191) (lf 95668115193886) (lf 873787397950750854)) (node (lf 1237015) (lf 123709890978005) (lf 126456320278586) (lf 1237015)) (node (lf 1368103) (lf 1990771) (lf 1368103) (lf 1368103)) (node (lf 2007221) (lf 3408207) (lf 2007221) (lf 2007221))) (node (node (lf 13624270987) (lf 1504246261309030414) (lf 12214255651) (lf 13624270987)) (node (lf 84628054252200188107210772) (lf 8634112179769926238370) (lf 15369617486) (lf 84628054252200188107210772)) (node (lf 15637881001) (lf 136905641074869) (lf 15637881001) (lf 15637881001)) (node (lf 16711622839) (lf 3285391) (lf 16711622839) (lf 16711622839))) (node (node (lf 96216999387271) (lf 16309248211) (lf 11677491246) (lf 96216999387271)) (node (lf 102815008776331) (lf 1044962122311188646) (lf 102815008776331) (lf 102815008776331)) (node (lf 11745452175) (lf 1711436585663037532) (lf 11745452175) (lf 11745452175)) (node (lf 1482909) (lf 3219847) (lf 1482909) (lf 1482909))) (node (node (lf 82209907429036952849055752) (lf 1794139) (lf 113261912113206) (lf 82209907429036952849055752)) (node (lf 53328528793625) (lf 1974503) (lf 53328528793625) (lf 53328528793625)) (node (lf 133602945179827) (lf 3522841) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 95667712540696) (lf 1728707) (lf 1728707)))) (node (node (node (lf 13355835527) (lf 14027399367) (lf 113260301500446) (lf 13355835527)) (node (lf 10671562903) (lf 1843297) (lf 136351925076026) (lf 10671562903)) (node (lf 127005875298439) (lf 134706483585203) (lf 127005875298439) (lf 127005875298439)) (node (lf 101167352135830) (lf 3473755) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 15944059559947) (lf 53331750412305) (lf 13825761358) (lf 15944059559947)) (node (lf 101165338640520) (lf 1876195) (lf 15369764960) (lf 101165338640520)) (node (lf 7315234829) (lf 66528306077785) (lf 7315234829) (lf 7315234829)) (node (lf 12416524441) (lf 3457393) (lf 12416524441) (lf 12416524441))) (node (node (lf 113810124955787) (lf 7852433491) (lf 123156980039726) (lf 113810124955787)) (node (lf 10477894764999764770828) (lf 66528037642281) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11879702701) (lf 16980549853) (lf 11879702701) (lf 11879702701)) (node (lf 2072733) (lf 3441021) (lf 2072733) (lf 2072733))) (node (node (lf 5570207763) (lf 121510733439131) (lf 15369420854) (lf 5570207763)) (node (lf 53328528744465) (lf 1925327) (lf 53328528744465) (lf 53328528744465)) (node (lf 133603213598867) (lf 3195173) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679561) (lf 15369175064) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1335431) (lf 1876181) (lf 102265050841116) (lf 1335431)) (node (lf 14161207443) (lf 120410617757850) (lf 136351656640566) (lf 14161207443)) (node (lf 10773348927599370633250) (lf 1974385) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12416622771) (lf 3350935) (lf 12416622771) (lf 12416622771))) (node (node (lf 40133852274697) (lf 99740291233316286277107722) (lf 128653464518686) (lf 40133852274697)) (node (lf 100615985488007) (lf 12986944727638820388896) (lf 1876163) (lf 100615985488007)) (node (lf 7046766601) (lf 2007157) (lf 7046766601) (lf 7046766601)) (node (lf 66524279136281) (lf 3473761) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 43431850270731) (lf 123709085573321) (lf 15704809578) (lf 43431850270731)) (node (lf 50031738724379) (lf 1612345848116297766) (lf 16242221170) (lf 50031738724379)) (node (lf 1433647) (lf 136905641238713) (lf 1433647) (lf 1433647)) (node (lf 12550824091) (lf 3375481) (lf 12550824091) (lf 12550824091))) (node (node (lf 7600842263877932630150) (lf 14832803989) (lf 131953073193006) (lf 7600842263877932630150)) (node (lf 87421510402190) (lf 1630362445917470794) (lf 87421510402190) (lf 87421510402190)) (node (lf 16174686381) (lf 3482023) (lf 16174686381) (lf 16174686381)) (node (lf 450607) (lf 10939924496) (lf 450607) (lf 450607)))) (node (node (node (lf 1597579) (lf 56630151012359) (lf 15369207836) (lf 1597579)) (node (lf 15944596496403) (lf 68725718605853) (lf 119859250413626) (lf 15944596496403)) (node (lf 1876137) (lf 1657386792527724592) (lf 1876137) (lf 1876137)) (node (lf 1515701) (lf 3342661) (lf 1515701) (lf 1515701))) (node (node (lf 5033287691) (lf 44535523139655) (lf 138549069316126) (lf 5033287691)) (node (lf 1253401) (lf 1843408) (lf 16241942642) (lf 1253401)) (node (lf 12416589993) (lf 68727329169461) (lf 12416589993) (lf 12416589993)) (node (lf 136901614297269) (lf 3359079) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 87420906365067) (lf 1728595) (lf 16912769148) (lf 87420906365067)) (node (lf 120407194837147) (lf 15504007367) (lf 120407194837147) (lf 120407194837147)) (node (lf 97318524477583) (lf 136905574121656) (lf 97318524477583) (lf 97318524477583)) (node (lf 1532077) (lf 3473785) (lf 1532077) (lf 1532077))) (node (node (lf 9346855575561) (lf 1622166) (lf 102266795671606) (lf 9346855575561)) (node (lf 87421510402190) (lf 68727060930637) (lf 87421510402190) (lf 87421510402190)) (node (lf 1466419) (lf 3277077) (lf 1466419) (lf 1466419)) (node (lf 1507504) (lf 13087408144) (lf 1507504) (lf 1507504)))) (node (node (node (lf 9597689991) (lf 15503777927) (lf 100066161770526) (lf 9597689991)) (node (lf 87421443301523) (lf 123709890977997) (lf 128655343566906) (lf 87421443301523)) (node (lf 127005875314855) (lf 1666395641519816754) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 3490127) (lf 1499191) (lf 1499191))) (node (node (lf 11476885643) (lf 114912858300615) (lf 12215148598) (lf 11476885643)) (node (lf 84628054252200188107210760) (lf 8929260084949279064226) (lf 123159932829786) (lf 84628054252200188107210760)) (node (lf 96218878664843) (lf 9298262528114529304756) (lf 96218878664843) (lf 96218878664843)) (node (lf 136901614297257) (lf 3375473) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 96217938927759) (lf 14698569875) (lf 13087653934) (lf 96217938927759)) (node (lf 120407194820747) (lf 1908841) (lf 120407194820747) (lf 120407194820747)) (node (lf 11745419407) (lf 208915598835820) (lf 11745419407) (lf 11745419407)) (node (lf 2072757) (lf 3375485) (lf 2072757) (lf 2072757))) (node (node (lf 97316511015049) (lf 1558296054712647706) (lf 119858981978166) (lf 97316511015049)) (node (lf 18143888220177) (lf 1974479) (lf 18143888220177) (lf 18143888220177)) (node (lf 102816619585683) (lf 3391773) (lf 102816619585683) (lf 102816619585683)) (node (lf 1859779) (lf 100065759117336) (lf 1859779) (lf 1859779)))) (node (node (node (lf 11208417415) (lf 15638012103) (lf 119857371365406) (lf 11208417415)) (node (lf 12282175639) (lf 1585320401323098192) (lf 138550948364346) (lf 12282175639)) (node (lf 8486285992611741450374) (lf 134156727894226) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101167352037526) (lf 3318163) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 24740957921293) (lf 62127843434513) (lf 14631067738) (lf 24740957921293)) (node (lf 101165338624136) (lf 1908965) (lf 138553498501216) (lf 101165338624136)) (node (lf 1417387) (lf 1693419988130267224) (lf 1417387) (lf 1417387)) (node (lf 16711622825) (lf 3482023) (lf 16711622825) (lf 16711622825))) (node (node (lf 113811198697611) (lf 14832804051) (lf 11677769774) (lf 113811198697611)) (node (lf 10478164982626875818004) (lf 62129453998121) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11879702697) (lf 3162371) (lf 11879702697) (lf 11879702697)) (node (lf 1135009372759752860) (lf 3473789) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 10134659219) (lf 120960977617098) (lf 126456051843126) (lf 10134659219)) (node (lf 1368227) (lf 1925295) (lf 1368227) (lf 1368227)) (node (lf 6863008549520194945170) (lf 3260709) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745097) (lf 86871887822876) (lf 1745097) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def p1865022 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a2266c25504d1 0xf8c1d744cf8416 0x134e1e683ca89a3 0x13561e583cd0775) (w 0xf2e1e583cd0749 0xb6419f43cd854a 0xe341cf838089af 0xeda1c0c1f9020e)) (q (w 0x3f4152438d87c6 0x5f400a439f8486 0x2ac077417d8206 0x136e0c8833889b3) (w 0xeba26ec21d04dd 0x135418643af871a 0x135617682d9068a 0x44a26fc18702fd))) (q (q (w 0xf6c1d144e18372 0x27407444e387b2 0x11d2273c41509cb 0x52274c45100ca) (w 0x11cc21b84eb80b6 0x13ac23644ed88a2 0xf5a275c44f0966 0xeac1d4436986d2)) (q (w 0x13c60b581ee89df 0x10621cbc3ab072d 0xf8c1cc44f383c2 0x5227ac3a10733) (w 0xf5a21fc4a3087e 0x12cc00a44a38732 0x129400a44b3889e 0x10e400a44418882)))) (q (q (q (w 0x6f427044a58916 0x916122820889c3 0x52221c4430029 0xf6227bc473086e) (w 0x57c08943d987b6 0x11f421b8451039a 0x3aa27cc14108de 0x138227dc0d500ba)) (q (w 0x73c0e984cb089e 0x13fe0ae811289fb 0x1406265844f08da 0x11f421b81cf09c1) (w 0x13ec00a44e188de 0x13ee239843708ea 0x1406280815f08d9 0x113e265844f0225))) (q (q (w 0x124c24f81db0225 0x10e60dc81bd0872 0x140e24481e70a01 0xd9608383650705) (w 0x3441c1c09701d1 0x13fe0af84fe8a0b 0x11cc21b85050029 0x40c0d0443788de)) (q (w 0x34421f450781fe 0x9c2284c0d901aa 0x52285c1f303ea 0x3a40ce80310112) (w 0xa9a286c0ab01da 0xda41c942a789c6 0x14461f183928a1f 0xf6c1cd45138742))))) (q (q (q (q (w 0x3fc081819a8737 0x99c07180928a2b 0x6240cd40e38326 0x145427f815104cf) (w 0x1fe03f80e28a2f 0x38e05f80bd0556 0x146620a81e508a5 0x14640f581e30831)) (q (w 0x46c13384fe8a33 0x6cc07144ff8a2a 0x145616c82c881c7 0xc4228dc4250852) (w 0x10a416c851b075e 0x115c00a43af884a 0x141c00a44338866 0x10f400a451b8a16))) (q (q (w 0xacc213443d8942 0x62c04944a18856 0xebe1d7842c8a3b 0xd2a08fc0ff023d) (w 0xef228fc2bf0582 0xa3c25b436786ce 0xeca1dec40d097e 0xf8c1e243b387c6)) (q (w 0xda61b483c487c7 0xd7a1e2c3d90791 0x41c000837b07a6 0x10bc194842c881b) (w 0xd841af8000896f 0xd861ec83b886bf 0x12fe085810d03bd 0xade08282bd056d)))) (q (q (q (w 0xe4a290c06301d9 0x58c214438d871a 0xe461e983908727 0x18e03180650865) (w 0xa1a1e9c2ed06b5 0xbb4187428784aa 0x9b404580e88a47 0xd3409a82e48a4b)) (q (w 0x4cc1a841358692 0x91612382448a4f 0x91e1fd83f30029 0x5fa1f9c18f03dd) (w 0xbfc15a43fb8312 0x74414d45298606 0x8b4155452b83a6 0xb4c0ab811e8a5b))) (q (q (w 0x2240d882710342 0x146c283850d0116 0x3b407480310a16 0xb4e0a081ee82af) (w 0xc82283c24b0411 0x7413742b18562 0x2a4297c0ed0a1b 0x14b629682ae8a63)) (q (w 0x14ce075808301d9 0xd2c169813302d9 0xaf415a42d383de 0x14d612182a4856b) (w 0x9b21d5c3ab0781 0x99418f453784aa 0x5ce0b9819c8a73 0x2de01281a9016d)))))) (q (q (q (q (q (w 0xa0c13f80390455 0x8ae17682e68073 0x9e2124c2490a0d 0xd1213fc2250186) (w 0xb9e16c8273079a 0xa821e6c21304e1 0xea2283c27709ea 0xe3c0fc43a98756)) (q (w 0xeae0f48450871f 0xbf429dc21904d1 0x84136453d88ae 0x14f629e802184d2) (w 0x14fe18583a9053d 0x14f22a0c1a303dd 0x8429d453d85f6 0x6de0db83508a77))) (q (q (w 0x66c0ce801f023d 0x7a40bc84508a87 0x13d415145458a32 0x151e0e9851889eb) (w 0x66a2a4c2d90589 0xd841aa454b8362 0xb841a4454d8616 0x153e09682e485c3)) (q (w 0xce22a8c2390559 0x154e18f8325031a 0x144e11985130545 0x114a2a2c5450829) (w 0x1524233455583c2 0xeac20a454988c6 0x84e10982688757 0xaba29ec2530a79)))) (q (q (q (w 0x115c29e8209045a 0xc4076422d88c2 0x8b4155453d81d2 0x155e0da8450845b) (w 0xd322acc0c10395 0x7dc15b455b836a 0x206040851c856f 0x60a15ac1050569)) (q (w 0xb0419b41838206 0xae608282b8866f 0x96a0c0c1030301 0x40409d425b83ea) (w 0x48607f81208277 0x5fa0f9c1f30431 0xb0426d417f8206 0xb0616083388433))) (q (q (w 0x137a172c2bf05c9 0x17403143398206 0x136e082852880c7 0x13820f8c1f1044d) (w 0x40c1fd42278366 0x137e0f684fe87f7 0x41a000c3630001 0xdf4083436386f6)) (q (w 0x41e1bf810686f7 0xdda0fcc38b03f1 0xefc1b5437787b6 0xdb61c4836c86d7) (w 0xde21bac38906e9 0xf541bd43798712 0x41e1da810686f7 0x20fcc3b503f1))))) (q (q (q (q (w 0x3fc00a4001870e 0x416082801481ff 0x52080c1010029 0x42400a41038206) (w 0xdf620980148213 0x521bfc4450029 0x112400a43878896 0xe2e20080148713)) (q (w 0x521dac44d0029 0xf9c00a43bf888e 0x1e0038112802b 0x44a006c00d0225) (w 0x10ec08940118022 0xf5625384428227 0xae21edc1f70569 0xaf426d42b9857a))) (q (q (w 0x4160fb810487cf 0xdf2089c4a70225 0x12a41bf437d8836 0xe1e257838686ff) (w 0xe2a1c4c4ad0711 0x12c41da438b8812 0xefe25583be876b 0x145a00ac3ef0029)) (q (w 0xe6c1ca43ef83da 0x10060f085568737 0x10260f080ab08a1 0x8b422b82b5063d) (w 0x8b413282aa845b 0x94c22b84610412 0x14b422b84610412 0x340038102845b)))) (q (q (q (w 0xad617b853a84a7 0xc92209c25f0a71 0x3aa21dc32104c2 0xb3c13444438182) (w 0x8b4155825f0826 0x8b622b84610412 0x9e2222c239055d 0x31c1ad84478946)) (q (w 0xa3c13f4449851e 0x8b6296822c84ff 0x1162225c36106ad 0x1c219444d8602) (w 0x672251c00d0022 0x11220bdc17b0142 0x2b4219444985da 0x85c13844a7814a))) (q (q (w 0x12a60d983f4842f 0xd541d8c3d90761 0x119415982ed0a92 0x14ec134820b05fa) (w 0x11a4194825f0512 0x82414c846d045a 0x119c231845708c2 0xad612f82b48957)) (q (w 0x1184104846b0956 0x143c11844ab88ae 0x12b6176822506aa 0x82c25682fb08c9) (w 0xa24109826908b2 0xca4233823908da 0xa6412f846b08da 0x82414a845b0956))))))) (q (q (q (q (q (q (w 0x8b4234845708c2 0x84e25582f5055e 0x118410482650269 0x9a2116c21308ae) (w 0x97c1168349059a 0x115c230820904ca 0xb8415a422d8426 0x11841048265045a)) (q (w 0x128a109c21308ae 0x8b623081bb037e 0x146214cc15b0a81 0x114a15ac4530812) (w 0x28421942cd8802 0x84c15542e1814e 0xbc417783808427 0x7bc0a0816c8703))) (q (q (w 0x1026176830a8803 0xd42255c24f04d9 0xa3c13b44ad836a 0x7340c040c38186) (w 0x9c600e8270895f 0x75c251c4610945 0x136e04e826c8963 0x96a270c2ed06a9)) (q (w 0x13fe1378269010e 0x128a287c32906b1 0x7c228bc1d702d2 0xbe11a8231005e) (w 0x9ba0f8c0ad042d 0x138c15042178416 0xca4270451d86b2 0x14a600c843289c3)))) (q (q (q (w 0x672257c4af0395 0x92415645398112 0x2f403f80be8493 0x2fe0bc819a80ff) (w 0x3a2156c3270695 0x138c1ad4549819e 0x155e14882a309c7 0x3ac04380350a51)) (q (w 0x33c2a48283050a 0x67c0c38182810f 0x29c08e80cf8342 0x6be0d7834c830f) (w 0x6da142c195066d 0x80c10941b785c6 0xccc0d742e383fe 0xcce11d8408835f))) (q (q (w 0xaaa204c1790a85 0x3ec15145298512 0xea418745498486 0xf2e1e582a08abb) (w 0x12c20b2c1650a2d 0x29413644b183b6 0x964136451784b2 0x157e17b845884b3)) (q (w 0xf3604580830799 0x3a21d4c3a90621 0x9ec13445618142 0x15960b7819a8ac7) (w 0x11422b3c2b50339 0x10542a281e90336 0x90c2ae85348a8b 0x15760ca834a8a6b))))) (q (q (q (q (w 0x14722b4c2910a39 0x8b228ec29101f6 0x3b22b5c2cd039e 0x14622b6c4510136) (w 0x116c20181d1010e 0x21e144828b0522 0xd9c187823b0899 0x135423182ed074e)) (q (w 0x7840d88450889b 0x7440ec84530946 0xc241a244d5831e 0xcac1c0430986b6) (w 0x15b41fa456f865a 0x6a40d280590adb 0x90c1c0845907d2 0xc341a2823b0482))) (q (q (w 0x10c422a845f0622 0x49616e8345024a 0x69616e81a90689 0x7a407a84a908a1) (w 0xca42a2846881eb 0x4cc094835308d6 0x50428c81cd0946 0xc420d4c32703de)) (q (w 0x15ba120c24105b6 0xcb41958241024a 0xc9c0d4834d08d6 0xf64269835906b6) (w 0xe9c1d183a506ce 0x56c218845508be 0x3e42b6412583de 0x146420181e100b2)))) (q (q (q (w 0x128c0e681d508a6 0x90c22c83e902d2 0x494150829f0476 0x11aa092c1ef0282) (w 0xd6419e8327069a 0xe8c1b383d90622 0xfa412182a3074e 0x128c201816901e6)) (q (w 0x105428c81cd03a2 0x4940f7814102b6 0x149c25141a9810e 0x7bc0a0834d032a) (w 0x4c403b84008483 0xfd404e80bd01da 0x6a4120846b04e6 0x119c0f78087024a))) (q (q (w 0x119203bc45d08da 0xb6423182fb089a 0x4961d284d3068a 0x4941ec84d30611) (w 0x1e2092c3a3074a 0x6f402c84a30286 0x10541f483f508b2 0x3ec07c82390476)) (q (w 0x494150829f01ea 0x1354201856b08d6 0x21c0d181ed031e 0x98c049405988ce) (w 0x7400b826b0172 0x3b406680d50866 0x105404e84e70a0a 0x11440f081e908a6)))))) (q (q (q (q (q (w 0x9cc1fa81b90366 0x1dc02c856b08d6 0x13da00bc45d08da 0x2741fb401d8192) (w 0xe0202cc48704e6 0x3b203bc2db05ba 0x32c00e40798152 0x4400684f6803b)) (q (w 0xa34283408788fa 0x11f400380868127 0x7640ea80868173 0x7640ea80b8810f) (w 0x105c26d83f681eb 0x49615180f301f2 0x50e187814908a1 0x14441b38303046a))) (q (q (w 0xb641d083a708fe 0x52611d853f053e 0xf5c185833d06a9 0xd9c0a141a9876e) (w 0xd5423f83df0606 0x4920a1c33d05b2 0xca4277848504aa 0x50c199854d0782)) (q (w 0x8c411a822508ee 0x121c0a481a90a22 0x1212092c2ed0476 0xe8c26683d909c2) (w 0x3cc13f82a308ee 0x9bc1cc8059082e 0xbb411d84870352 0xa7a079c1250416)))) (q (q (q (w 0x8ec17680f309c6 0x14f4297843681e7 0x7ac0f18417013a 0xbfc13983f708a2) (w 0x27624380f30902 0x134c18882990689 0xa7c1d383a506ce 0xbec23f82d9013a)) (q (w 0x121c11d80f30902 0x73c0e680b8813b 0x120c11f83ea81e7 0x6e40de80b8824b) (w 0x52610a826e8287 0x6a612182a707a5 0x40a10ac1d30831 0x9541924231810a))) (q (q (w 0xc7c0c683248483 0x5fc192426b84aa 0xf4a0bfc25504d6 0x46c0cf426f86c2) (w 0xa6605180e884ff 0x43409581830339 0xc3214fc0cf023e 0x147c26442a78896)) (q (w 0xc961ae82848613 0xa7e14f801b019d 0x67c0cd80a70461 0xd4e1e28356867b) (w 0x47a1aac10b03bd 0x6740cd80a7097e 0xe86176835686bb 0xf1612282650699))))) (q (q (q (q (w 0xf601e803f0819 0x316062808f01bd 0x105a218c23f0621 0xc7a21bc1eb03ce) (w 0x8841a7431f84aa 0xa3427a8278869f 0x340038386889b 0x5740034387898e)) (q (w 0x574129445582be 0x794113445f82be 0x141421144a983d2 0x136e008849309ab) (w 0x814103852b0555 0x9e2103c275040b 0x4041c5828f0ab2 0x44c0068253000e))) (q (q (w 0x6e427e81d1040e 0x1c2524207837a 0xe22270c493001a 0xbe41ad83bf05da) (w 0x1c1c5828f05fe 0xe641eb8205001a 0x79c2518275040e 0x136c27081d109fa)) (q (w 0x6cc05c81e103d2 0xf52102c1b9037a 0x3a4075809900b6 0x81e25c842301b2) (w 0x40421f80d90395 0x34129800706fa 0x136c2708205040e 0x79c0f481e10946)))) (q (q (q (w 0x6e40d980b90226 0x7842524205837a 0x26402d84ed040f 0x12e60a380e901d6) (w 0x264271c06101d9 0x81e10384f68133 0x139e24781e108ed 0x12e404c80d7040d)) (q (w 0x13ce279841689eb 0x13f627a80d30705 0x14160d984a909e6 0x1142283c1e70aa9) (w 0x6cc283822703c6 0x56418181208a57 0x9e41cd82328243 0x120c11284488737))) (q (q (w 0x13a417f82f90902 0x76411384050912 0x264090814703b6 0x14ac0d981bd027e) (w 0x8fc1cd4227839e 0xbe424b8499044a 0xa3c060844985fe 0x101c24683ed01d2)) (q (w 0x81c0f080970872 0x19402d8057044e 0x139c04c8121008a 0x14ac254850509e6) (w 0x6cc0e781d9027e 0x341df44a9837a 0x141621384c30132 0x34090805b0845)))))))) (q (q (q (q (q (q (q (w 0x89428441398272 0x404081843d0396 0x14fe089813906fa 0x151600380990845) (w 0xbfc18285050a7e 0x78425184db09c2 0x2e410281e703d2 0x6f40dc81b30952)) (q (w 0x14fc07d844c840b 0xe2c11d80c10a12 0x540e583bf0712 0xbfc17c81d1087a) (w 0x1104090806500ae 0x44c1be81010206 0x2e40f485450272 0x40426a80108203))) (q (q (w 0xe2080c0b903d2 0x73c0804039860a 0x8140de81b90366 0x73c0f384a28203) (w 0x6cc080813981e6 0x14ac080c1bd0372 0x7a40f2846e8477 0x11341c184f2889b)) (q (w 0x113427983838972 0x89c27a84e68953 0x8ec22684f30286 0x139a25cc1b30202) (w 0x12a425c80d3044e 0x1134279823b0286 0xfb20a1c1b30202 0x19402b848d0892)))) (q (q (q (w 0x34c09084e7008a 0xa4422684f3000a 0xc409040d38182 0x13cc0698099040e) (w 0x4fc2038383089a 0x34e22684f303b2 0x34c113c01109c1 0x78424984910872)) (q (w 0x814080823b0286 0x34e0de81b90366 0x34a080c4370755 0x113427940d383da) (w 0x9f412f825a8287 0x1c006837c8373 0xe3411941bd8846 0x81611f82250a46))) (q (q (w 0x6f621180110379 0x8ee112844707a5 0xbb416c83530681 0xc8421d821886a7) (w 0xd0e1e583428707 0x8f611e82250a25 0x2260d080890ac1 0x5620d0c32906a5)) (q (w 0x1042095c12f0256 0x146a097c28b051a 0x95406d428b80c2 0xe3605580ec851b) (w 0xc821d5c08b04d9 0x90c17343cb87ce 0x55e055815685cf 0x55a208c0fd05cd))))) (q (q (q (q (w 0x81a0abc0ab0a5e 0x10de0ab84e30a7a 0x10e6030805b040d 0x111e27081e10171) (w 0x4dc10380a9086d 0x10e4223815d02b2 0x10de0ab81bb037e 0x11d423c823d07d5)) (q (w 0x78424944498902 0x1492226c0110172 0x10de21b84a98146 0x12e6090801f01d9) (w 0x48226ac4a90871 0x111c103815d026e 0x135407680a3003e 0x55c0dd81bf086e))) (q (q (w 0xb340f1846e803f 0x7e0ab801f0a0e 0x4ac21bc1ed0241 0x28c0548207006e) (w 0x78c22880ed01d6 0x13b226ac1e102ae 0x114426a80610952 0x12a60f0815703c6)) (q (w 0x4ac1e581910381 0x129407580370372 0x28c05483390872 0x93410e84dd04d2) (w 0x34c155852d055e 0xbe4036848b003e 0x12a42378507060a 0xdc09d406d82ae)))) (q (q (q (w 0x124209dc0eb0256 0x125424c806d0822 0xfe40d1830305f2 0x141c00f849d01a6) (w 0x7e0ab84a908de 0xdc036c12b0241 0x3ac05180a9094a 0xfb40b0805701da)) (q (w 0x12a42378507003e 0x724036401f82ae 0x35400a8161006f 0x3b407580a30152) (w 0x34414c406d803e 0x15c02d80148243 0x2ac036401580c2 0x7c090801501da))) (q (q (w 0x11e4148844880db 0x64620284770912 0x3b20e0c0ab0a35 0x3aa145c0ab0516) (w 0x55600f81550392 0x4ac05480ab086d 0x12ca0e4c15501da 0x8fc0e9839b051e)) (q (w 0x89402282f90712 0xe2c17f83bf0533 0x1b406080cd0a12 0x16c0308065087a) (w 0x1b600f81210392 0x7ec08981bf0aa5 0x73c118818103ea 0x3a40e9818f0396)))))) (q (q (q (q (q (w 0x4141ea828b00da 0x5540e4806100b6 0x146a036c01f0242 0x14e055804f00a6) (w 0x55606a850d0a35 0x6d405c81e70459 0x6420e4c1bf0376 0x79c1f58475009a)) (q (w 0x1b40e781c8809b 0x79c23b4191803e 0x8f42af41c988b6 0x7d61f48465002e) (w 0x7ee21981e709ed 0x8b622e81e708f1 0x4bc20582910975 0x8c60e081fa825f))) (q (q (w 0xa6a11ec1d3003d 0x7d2145c2ab0a5a 0x7d6116801705e6 0x7d419cc2e30515) (w 0x100c236828f01ee 0x7d60e483f507d2 0x13404e82f30905 0x724202828f045a)) (q (w 0x14ea026c1e70912 0x97c2098269059e 0x134155828b03fe 0x13ec1fb840501ee) (w 0x3c0fa81e707d6 0x744027805d008a 0x2ac0758035050e 0x48411880d501d2)))) (q (q (q (w 0x34c0c781cb0302 0x3ac019823d0322 0x8c406a80e90156 0x7c090806d0a62) (w 0x120c0f38466809b 0xb2c0ff8134809f 0x40204ec3490516 0xcc25741f5809a)) (q (w 0xd4143422d83f6 0x6409081fb045a 0x8b608080e901d6 0x7ea09cc1cd0271) (w 0x402118c1010242 0x8f608080a901d2 0xc9c143c34b090d 0xf64188835905b2))) (q (q (w 0xb2e1d383a306ce 0xba4243831b0139 0xc3c18882eb05b2 0xe3a04ec2fb08fe) (w 0x83401e8001065e 0xe5c11a8041041e 0xf6403880c506b2 0xf041dc836d06f2)) (q (w 0xa8c23c809d0786 0x11c427283f701ee 0x1014147847b086a 0x120417d847f047e) (w 0x3ac02281c9040a 0x11fc165804f0202 0x12040e5818105f6 0x11d41478205047e))))) (q (q (q (q (w 0xac005840507d6 0x4cc091810f03a2 0xd40198045009e 0x5ac0b480eb00ba) (w 0x7340e985030272 0x7240fa81ef02b6 0x40411e8231045a 0x79c19c80168003)) (q (w 0x7bc0b580010057 0x74c0e8822d03ea 0xb4c24340018272 0xd64193856f0067) (w 0xe641b383d7061e 0x11c42558277073a 0x7bc0ad847b086a 0x11d402783eb047e))) (q (q (w 0x83417d847e806b 0xc9c16d803280bb 0xf641db83590622 0x17411a83950a22) (w 0x81411f8481006a 0x10141f58475051e 0x11402781ef02b6 0x1484015810101da)) (q (w 0x7bc28181c90202 0x7bc0b581690152 0x7ec06680c103ea 0x40406c80d501a2) (w 0x48c00081cd03a6 0x18403c40018272 0x7ba019c0010057 0xfdc069803589f2)))) (q (q (q (w 0x40a381c3009f 0x108c0e6845480bb 0x7a41f880d303de 0x176000803300ba) (w 0x6f203cc0d303dd 0x1e40af815d039a 0x13a03cc00107e2 0x51c0e1807903d2)) (q (w 0x354075404f8002 0xefc11d843c80f3 0x140414782ff060a 0xe240a381d3039a) (w 0x3ac28480c102c6 0x276000807903de 0x25e068809701cd 0x25c03c809d0715))) (q (q (w 0x40c0e5409781a6 0x57c0a681cd0226 0x13aa062c05b02ba 0xbfc1df820503a6) (w 0x7bc0ad81630712 0x5421e84e50a12 0x16c02280d3028e 0x25c090800100ca)) (q (w 0x16c0908246812f 0x17402780970002 0x39e06880ea819b 0x13c04b8079048d) (w 0x33407380cd00ba 0x2e2027c1d1009e 0x7ba02ec1bd03d2 0x4030806d018a))))))) (q (q (q (q (q (q (w 0xac1df406d81d6 0x1b406a800105fe 0x54c026809c8057 0x744019838b0002) (w 0x10f203cc06d01aa 0x30403280150532 0x5606a80d9087e 0x1e400a80370139)) (q (w 0x35401580330716 0x48400081d100da 0x7f40ff829a802b 0xce09783bc8057) (w 0xde24181e90851 0xe0a032c1bf03dd 0x2c009800502fa 0x12140d084808017))) (q (q (w 0xdc23f800b05fe 0x68c17c830307ce 0x7a4244848703de 0x1940e980130002) (w 0x540e781cd00ba 0x1e61a9842680db 0xc0c17f8037084a 0x10bc21584b705f2)) (q (w 0x25e20b842d034e 0x404b83e70015 0x1940e98013009e 0x540e781cd00ba) (w 0xea2005c1ef00da 0x14d41cf832b00ee 0x4e07b82430a3a 0x5740af81cd00b9)))) (q (q (q (w 0x54000800b00db 0x1dc17c84828017 0xf64269835b068a 0xcac19683a3074a) (w 0x9cc14883430542 0x1de23d843508e2 0xf7c1b384450615 0xb64176852907a6)) (q (w 0xc0c17f847f0902 0xbe401b8065090e 0x11e400a800101e6 0x194078848700ee) (w 0x68c0e880f3080a 0xd40f4804f0002 0x7a400081470386 0xd40e98488806b))) (q (q (w 0x57c02e403583d2 0x40e6803502ba 0x1b40004035802a 0xbec213405d802a) (w 0xa4417381a9084a 0xc2a036c0f704e6 0xbb411f852904de 0x1094213841d05b2)) (q (w 0x108418182ff060a 0x10b421781a300da 0x154028837c80db 0xf9c1c181c50256) (w 0xbe401b806d07ca 0x6f41ff8065012e 0x73c0e881d3039a 0xd420d805d03de))))) (q (q (q (q (w 0x402780150016 0x2e16c830c8003 0xaaa00ac1b503dd 0xd1c211841b078a) (w 0x13fc00281f2806b 0x106c29d826104b6 0xd601a822104ea 0x2ea01bc1b50335)) (q (w 0x6441a8404f81a6 0x4d202ac2af0442 0x9941a483130606 0xabc15580550412) (w 0x156239847d0a5a 0x65409981410171 0x7c1a6835103de 0x1760f081c30286))) (q (q (w 0x28c13e843901d5 0x87426e802b04d2 0xc14126406d8286 0x3d405c81d700da) (w 0x57c0b1814102c2 0x14b415782ab03de 0x121c1398479003e 0x11441fb814300ba)) (q (w 0x7e0f081e30386 0x1760f7819902b1 0x99a036c157003d 0x137c1d781bd022a) (w 0x7bc0ad81630282 0x4dc02e40778846 0x1760ae80a506fa 0x14417c805f0499)))) (q (q (q (w 0x9b4052810900ba 0x82c03b81ad037a 0x97c2ad82690042 0x106c211820904ca) (w 0x14b400f81e500da 0x14615782390556 0x10ac174832900f1 0x9a4266827b056e)) (q (w 0x4fc0a2842f0056 0x10b40de81d903b6 0x7bc0d181b5035a 0x80421483ef084a) (w 0x92c10e81570606 0x79415782ab00a2 0x3fc19e402b803e 0x6f4089800d0022))) (q (q (w 0x7bc0ca814108aa 0x1460da851f069a 0xfc202ec1570859 0x1740ab842104e6) (w 0x7c0f2802b00a2 0x1460d881ee8057 0x7c015805d82be 0x17e055819e8057)) (q (w 0x60a036c0a10111 0x1de0c6831d011a 0xaa412482210a9d 0x67403b826c80f3) (w 0x84052837c8113 0x2b4067402184da 0x95412b837d0232 0xda41ab40218042)))))) (q (q (q (q (q (w 0xa5c1148280811b 0x8dc181853a812f 0x82414a82a90502 0x12b41348097043e) (w 0x46c1928078812f 0x95412880770336 0x108c20d8021012e 0x86256855b036a)) (q (w 0x60a03bc3b1058d 0x1e60cf819b010a 0xabc10480ab09b9 0x118422b82e30a5a) (w 0x156c0558088812f 0x1174139846b059a 0xac28c83f5012e 0x7e0f181c3003e))) (q (q (w 0x5040c981310945 0x26c02780bd03de 0x162015c0d308a2 0x64c0ca804f069a) (w 0x57c0ab84790172 0xac06981ef02ba 0xae00f81e103c6 0x57c0b082230051)) (q (w 0xabc15581ef00fe 0xaba014c0d30132 0x14b407182090446 0x115c230845105c6) (w 0x7840f1802b0052 0x27c027402b803e 0x57c0ae81bd0326 0x13cc00f80d303de)))) (q (q (q (w 0x70c015851903ca 0x5ac0b381bc803f 0x354068851a8057 0xd4202cc0ab09b2) (w 0xca03fc269043e 0xae2019c2890506 0x7dc1f3408983ee 0x2661328324812f)) (q (w 0x153a045c08b0371 0x44129409b857e 0x28e21c8142813b 0x61a056c44d088d) (w 0xbfc01c40b9800a 0x2f615d83808073 0x1aa062c2bb0add 0x272034c0690006))) (q (q (w 0x124c113406b8226 0x10ec1608320813b 0x36600c8270819b 0x122428782930179) (w 0x21a071c1d7080a 0x101406981ef02be 0xa9407e80fb07ee 0x15c1f58061003e)) (q (w 0x70c0a181e308a2 0x1340f7406183c2 0x78c2288153010f 0x34e0e1814303c2) (w 0x121c19883a10911 0x1204190832709ae 0xbfc04b83fb08fe 0x7c17c84830606))))) (q (q (q (q (w 0xf1c0f081e308a2 0x3b4075808307ae 0x20e06981c30286 0x10d423881d501c5) (w 0x58c04340d3830a 0x39e043814281c7 0x121c16d82dd01a5 0x13416b81950696)) (q (w 0x57c188830f015a 0x120c073815b02ba 0x1144041848501c6 0xf5c1db81e103c6) (w 0x41a041c1c30286 0x2441b781f905be 0x24c06f807d04ba 0x10d4238801f018e))) (q (q (w 0x6140b1848308f6 0x3ec0ae815f015a 0x11440e1816107d6 0x139a03ec1e103c6) (w 0xd9c188807d09fa 0xa941d683a706f2 0x155c14882f105de 0x1014244851d01f6)) (q (w 0x7c05780f503ae 0x5841f5815b0286 0x57c05681630906 0x7840f1845102ba) (w 0x4c143407d8386 0x6540eb84050912 0x10d423881ed01ea 0x57c056818508f6)))) (q (q (q (w 0x7c0ad83f702ba 0x58c241816107d6 0x7840e181e308a2 0xe9c1b3831105ae) (w 0x120c03e83f7073e 0x56c0b0816307d6 0x7840f18451003e 0x4fc25c81588027)) (q (w 0x4ea048c143015a 0x63c048810b05fe 0x78c228801303de 0x4e0f081c30286) (w 0x1032048c1c301cd 0x8c093802d027a 0x61407e807300e2 0x2b41fb830f0622))) (q (q (w 0x5740af807d0906 0xd9c048815b02c6 0xfac1d683a706da 0x15c030823300f6) (w 0x4c02284e90146 0x11440e1814308f2 0x11ec21a847103c6 0x4e041851103c2)) (q (w 0x7840f1815308a1 0x8e0e181430a66 0x3dc1bc852901c1 0xbc40eb8488805b) (w 0xf401683c3061e 0x11ec21a847106c6 0x120c0b083eb02b6 0x57c056818502c6))))))))) (q (q (q (q (q (q (q (q (w 0x28c07580c102ba 0x7840f184510046 0xb60e181430026 0xb5c24381bb0ab9) (w 0xf0c1e88311034a 0x58c241815b003e 0x11440ae815f015a 0xf60e181e103c6)) (q (w 0xdd405b8055090d 0x7c1af802d007a 0x3b404a843508e2 0x4c0a180230146) (w 0xfac07b80470092 0x78c22881c302c2 0xdd4059402d83c2 0xfac00f8025007a))) (q (q (w 0x7840f1845102c2 0x2cc03780dc804b 0xf607b837506f2 0xe141ac80c50355) (w 0xbc405e837b0526 0x10d423881d70912 0x6140b1848308f6 0x11440ae815f015a)) (q (w 0x11e0e181e103c6 0x2d41b8837701b9 0x3dc013806f008e 0x5841f5803d07c2) (w 0x7c0f081e308a2 0xbc10d838e804f 0x1224291828f0526 0xd941c881d701be)))) (q (q (q (w 0x1d4020803f06c6 0xdcc1b8836b06ee 0xc3c18880270166 0x23c012803d0786) (w 0x11c400f80f7005a 0x20c288847b086a 0x120c0b083eb02b6 0x57c056818502c6)) (q (w 0x304076809502ba 0x114401180a301d6 0x70c0a181e103c6 0x784054801c804b) (w 0x70c0a180ed01d6 0x89417f8480803b 0x2a410380d708ee 0x8cc0a180eb01da))) (q (q (w 0x28c00e8405004a 0x20c1fb80230a22 0x7840e181e308a2 0x741828474803b) (w 0xa40f081e308a2 0x4c0f081e308a2 0x70c07381c30286 0x5840b181248027)) (q (w 0x1144182847501ce 0x4c0f081c303c6 0x76026819c8027 0x128a011c0a102e5) (w 0x159a012c1b1035a 0x1408f40278312 0xbe428c40298306 0x67a016c1c3010e))))) (q (q (q (q (w 0x46c04d40198032 0x6241a5834f0336 0x54009402f832a 0xf60648560802b) (w 0x67a01fc0ab0025 0xfe009803f009a 0xc2c21082890aa1 0x10bc176833307a6)) (q (w 0xf3c0ed83d906ce 0x6c41a281bd0792 0xb640f783f30346 0x10b42128427083a) (w 0xbfc182803f0852 0x4c00f81e50606 0xb2201fc015005a 0x4541e384d1042e))) (q (q (w 0x10a400a842d05b2 0x66408d8425005a 0x1060f28013007e 0xd12023c3050839) (w 0x10b416c801f0082 0x10940168429002a 0x794009803f0236 0x158200ac54103de)) (q (w 0x52016c0a10a72 0x21c28c4015810e 0x67a00ac0150386 0x59400b403f856a) (w 0x4a401f4041853a 0xc1c012816d007f 0x78c00980150386 0x78c00a80410282)))) (q (q (q (w 0x50400a4041860e 0x5401f84b08093 0x1560f181c30026 0xc3a02bc2d10641) (w 0xf4c1ef8367088a 0x540ad846505da 0x4c012805508da 0x12429482fb03c6)) (q (w 0x1060f1804108ba 0x4c01281c3004d 0x119c0b3816b0946 0x9e0f180150082) (w 0x754258818906b9 0x52020c10d035a 0x78c0e18013007e 0xfc0a084a2807f))) (q (q (w 0x5428c80270082 0x1340e181e30026 0x3fa013c1c30a32 0x4a01fc33d0232) (w 0x8fc023404182ae 0x794020816107ca 0x66a023c027002a 0xd2c0c6804982a2)) (q (w 0xc0c21282d9085a 0xe9c1b3831105ae 0x7c04f83f1073e 0x5841f2804702b6) (w 0x57c0ae81bd035a 0x4c0f28015004e 0xb641a5842c80ab 0x13c1f8406185ae)))))) (q (q (q (q (q (w 0xc441e084ef073e 0x10940c6818b00c2 0x56c00f827f033a 0x6b40b083e5008e) (w 0x9c0af815d037a 0x13e00981e5002a 0x13a030c3030849 0x108c26f404f80aa)) (q (w 0x4c0f28015004e 0xb64256842c80ab 0x7940098055084a 0x5d4024406f85ae) (w 0x4c0ae81bd035a 0x79400a802702be 0x10ac0eb84b68093 0x7c21684d70092))) (q (q (w 0x134c0af815d037a 0x56c03783110776 0x11c0f28027002a 0x13fc04580208093) (w 0xb9419a807f043e 0xaa4256855b035e 0x70c1618049035a 0x5740de83070026)) (q (w 0x13c210802702be 0x9c030801503ca 0xac4163402183ca 0x10ac0ba819b022a) (w 0xcfc19381d7096e 0xedc1dd84d109a6 0x15421282d90622 0x6b4023815b003e)))) (q (q (q (w 0x9c0af815d037a 0x7942168013002a 0x11e04f83f0803f 0x6b4183802f003d) (w 0x9c0af815d037a 0x8400981e5002a 0x34008837e803f 0x860af815d08aa)) (q (w 0x1c00680110769 0x13400f402f8992 0x13e05085388093 0xfc02ac0ab0a15) (w 0x9c02d80ec80c3 0x13c077406f803e 0x1240cf803f029e 0x57400f80130226))) (q (q (w 0x12600a802702be 0x1240d6802300c1 0x9c00f801300de 0x4e00f80130156) (w 0x9c00980410725 0x128a009c1e5002a 0x146200ac02b03d6 0x67200fc2f9039a)) (q (w 0x5ac00a4023813e 0x5600f82f902ce 0x11a013c4a7033d 0x10ac25b856904e6) (w 0x10bc21683ff0842 0x940f581bc8057 0x14640f781cf0362 0x5400f82f90202))))) (q (q (q (q (w 0x7e0bc8382802b 0x106066811707b5 0x11e13982910685 0x40428c81cf0049) (w 0x8742b1803a804b 0x9c0e381c500d2 0x66c12280430426 0xabc29682ab0516)) (q (w 0xb8c22b84610a32 0x128c09481690202 0x7bc0a081cd03a2 0xd5a012c0250a32) (w 0x9e17682b300ee 0xee2048129017d 0x10e0da8097003d 0x132426383290995))) (q (q (w 0x12cc19483868093 0x1c0068011076a 0x6b40e780498092 0x9402181b1036a) (w 0xe241a983be809f 0x4425983b506fe 0x412030c007001a 0xaf4003800d0022)) (q (w 0x8ac117830a80d3 0x13441d98367058a 0xb641a083c7079e 0x132c26082ed0566) (w 0x12d426284c9098e 0xbfc18280610986 0x10c02781cf0606 0x68c0d681b50362)))) (q (q (q (w 0x1aa012c025002a 0x4407f404382e2 0x1860008142809f 0x73c0e681690379) (w 0x3ec1f2806f83de 0xf4c1b0852280e3 0x4c0e8841880eb 0xd64156842c80ef)) (q (w 0x10ac1d183d90a1e 0x4cc1f280bf0a92 0x7b40de806f0252 0x1dc1ff81cd039e) (w 0x1084009841900c2 0x6f203bc0150852 0x10640e781cd00a2 0x1dc03dc0610026))) (q (q (w 0x6c4052819c80ef 0x5dc0e681cf037a 0x1f6009841900c2 0x6f403dc12900f5) (w 0x1840cd81cd039e 0x20e0e781bc80ff 0x6c40098419035a 0x21e00984190002)) (q (w 0x22e00980010831 0x26004800f06f9 0x852007c01b0031 0xd415440198026) (w 0xa0c20f828f00ee 0xffc04584ad0ab6 0x71c0e8809904c2 0x4b405f819b066e))))))) (q (q (q (q (q (q (w 0x4c20c810d036e 0x156c00c842f010e 0x20a00cc08b095a 0x4c20c8019039a) (w 0x1064043807e8033 0x117c0f7401b8026 0x1f400480870846 0x4c20c808b02e2)) (q (w 0x111411a40098036 0x93c26785150296 0x144426883e30632 0xd600a842907ae) (w 0x10b401a85290a1d 0x107420a842b0032 0x1084038802a806b 0x109417e819f006a))) (q (q (w 0x22c04380130832 0x6421584b7085e 0x1d2015c2fb07fe 0x14a40ad83e5047e) (w 0x4c20c81ef00de 0xd600a8429010e 0x107401a803300ed 0x128412784250602)) (q (w 0xf5c1f183170632 0xac21382ed06ae 0x12dc214804300f6 0x540e881cf085e) (w 0x71c21580090a8e 0x108c00d816f02f2 0x6404580130832 0xca416c80268013)))) (q (q (q (w 0x6e04683168033 0xff40068011048d 0xefa013c3fd000e 0x130c008800d000e) (w 0x6c403480cc8057 0x4c2294033836a 0x10e009809c806b 0x1be00981e708dd)) (q (w 0x3400880070881 0x7ac0044071897a 0x4c000848c80eb 0x6240c7819a80ef) (w 0x1c008838a80f7 0x441c4407d801a 0xd203fc00d000e 0x20e000806f80de))) (q (q (w 0x12b203fc4c500fd 0x6c427840878266 0x1ae184806a8117 0x23610c81ff0a75) (w 0x10608680410a95 0x1a2019c1ad0065 0x1272034c0cd039e 0x47428d408f8026)) (q (w 0x1c0274091819e 0xda027c00d0226 0x202008c01101fe 0x8c13680bb04c6) (w 0x6242a14023813e 0x150c0148078806f 0x332040c1890053 0x5e405f81cd05a2))))) (q (q (q (q (w 0x1f6207807c8127 0x7bc0ec816b0085 0x36c26c409583aa 0x95408f8003001e) (w 0x5ec055826d033e 0x1d417a8095028e 0x2541ae817506aa 0xe03a814705ea)) (q (w 0xa204ac0ab01d1 0x25e0ea81ef02d6 0x25c1ae84bf0101 0xbd40018075028e) (w 0x1004094805e8007 0x51c001807503de 0x14e029838c8007 0xe0018075005a))) (q (q (w 0x702007c00f0a35 0x25201ec075007a 0x29c297405f8196 0xf603a805f007a) (w 0xc7c12a82f70119 0x146a02fc2f307b6 0x19e0188067079a 0x19c002828d03e1)) (q (w 0x2ac07480ed0062 0x20601e8075028e 0x16002811f00d9 0x362036c03101b5) (w 0xc406d851b04aa 0x1405580e901da 0x1d40a3803d0102 0x14a01ec0030362)))) (q (q (q (w 0xf603a803d0a2e 0x2ac074806701d9 0xf403a81470172 0x1414f80ec80cf) (w 0x51c03380818156 0xf400181b100ea 0x2ac29280528007 0x72001c0750006)) (q (w 0x1304010401d8156 0x9603a80248043 0x3b201ec0f9008d 0x11e09080e902aa) (w 0xe03a80ab0006 0xb2028c16900a1 0x3b4040829f0362 0xeac04840538156))) (q (q (w 0x3b401881d300a6 0x3a033c0ab01d2 0x3a40768031005a 0x77406d400f8156) (w 0xc428d80d904aa 0x96405580e901da 0xc055806703a6 0x101a001c14700ea)) (q (w 0xba016c48f051e 0x42017c1cf039a 0x44c0358007001a 0x147c19d81cd010e) (w 0xea003c141036a 0x159400d400d8126 0xca417682b3022a 0x119423684630032)))))) (q (q (q (q (q (w 0x46234846708d6 0x113c013803d00f9 0x73c25140198092 0x1c200dc035039a) (w 0x112c00540198032 0x8417f802b05da 0x7340af807f02b6 0x1042a1400b8282)) (q (w 0xf6c0bc801f05f2 0x3c03a401f85e6 0xca4153402183da 0x11a423282d905da) (w 0x119c235846d08c6 0x1d2010c15b0042 0x840f78027809a 0xae02680248043))) (q (q (w 0x4601080170022 0x1cc1a080b1067d 0xf0c1dd836d09a6 0xfa4025823f0862) (w 0x6c201805101e2 0x10540f7815b03a2 0xca423382d9001e 0x1164015846d08d2)) (q (w 0x5c23583f508c6 0x4600882fd0006 0x7ba010c1cd0199 0x5e40e78033001a) (w 0x16c02c400d8022 0x5dc0cf803f0232 0x154055801d009a 0x2a018c00d0023)))) (q (q (q (w 0x57c280802f0092 0x51c0e781ef039a 0x74400c400b801a 0x6c40d681a3039e) (w 0x2c0d8802f004a 0x5e4010400b8062 0x3417f83db0016 0x6cc0e880228017)) (q (w 0x4a4014400b8016 0x43401b400d80f2 0x10a006c1ef001a 0xfba00cc15d02be) (w 0x2c00680190222 0x13428c400d83de 0x125c0d084948043 0x4c24f849b0932))) (q (q (w 0x23c00681a30016 0x3c28c400d8016 0xc9c18f802c8047 0x7ba012c35706b6) (w 0x6600580230032 0xf5c12783990185 0x65420380250646 0x74247800903aa)) (q (w 0xf6c00c817504d6 0x127c24b82ed001a 0x125200cc00b0026 0x4c24c40298026) (w 0x660058019005f 0x341ed81d90049 0x6c40d6809d05da 0x1242006c00b0032))))) (q (q (q (q (w 0xd1411c8273055e 0xf741b384d30616 0x2c1fc800d07be 0xb6400c81b30346) (w 0x125a006c01305da 0x36005800d0026 0x2c0068013093d 0x2c017800b0052)) (q (w 0xaba006c00b011e 0x840114019849a 0x2c00682ff004b 0x3601580168017) (w 0x5e402081cd00d1 0x14b400c402985f6 0x45c09982d50422 0x6c0b481ef0802))) (q (q (w 0xc0403a81ef002e 0x3c00582fb0112 0x5c013800c802f 0x340108016801b) (w 0x1ec0ca8056801b 0x7bc0a081df02ea 0x2c00680290042 0x360e8800b0606)) (q (w 0x5e0ec81d50085 0x2c181800d0049 0x5405580468017 0x54005400d8016) (w 0x2c17a800d00a6 0x1402f806c801b 0x15400780e901da 0x7c04580150156)))) (q (q (q (w 0x22c00b800d0016 0xbd4005800d003e 0x1600582f90016 0x84011800b83a6) (w 0x174021400d8016 0x3400581d703b6 0x149c0324005800a 0x4237400b837e)) (q (w 0x1c0f7400d8026 0x65c03b4007836a 0x4229400f860a 0x3c0f381970026) (w 0x5dc03184d8801f 0x5e00e801308a6 0x35417081490865 0x4c229845101a2))) (q (q (w 0x5c22840198012 0x3c00484590032 0x5c001800c802f 0x3c0064003801e) (w 0x3e1828002801b 0x3400780110919 0xe00980090006 0x32004c3050919)) (q (w 0x1e0068007000a 0x39400380090a31 0x156a001c0130006 0x58c0f74007832a) (w 0x3610280028013 0xc24035804f0335 0x1c00281b50676 0x140da81ef0282)))))))) (q (q (q (q (w 0x184002c0050016 0x2e0028142800f 0x20a007c0050001 0x5e17f8011800a) (w 0x754016844304f1 0x148c02283b70732 0x2741f6823f001a 0x56c0af815d02c2)) (q (w 0x44003827503de 0x4c00b8497044a 0x2424c400d8006 0x1340098011001a) (w 0x3c24d4007800e 0x3612080098026 0x4c2738007093d 0x5e0bf8008800f))) (q (q (w 0x26200cc3150509 0x14dc004401b862a 0x2e026800a8013 0x5c00680850011) (w 0x4407180148013 0x75c0af80ac801b 0x560ed800503de 0x5e007800b0022)) (q (w 0x6410182510071 0x76005834c8033 0x7e00284fd0285 0x56c0b0843107d9) (w 0x3400984990006 0xd041e7836703de 0x127419482d9034e 0x14237800d0932)))) (q (q (w 0xe009849507f2 0xc00e801b0031 0x127c005848b0606 0x3c00f8013002e) (w 0x5400340038022 0xc002806f0016 0x1ba000c0050002 0xe002800f0606)) (q (w 0xc00083db0011 0xbfc0078005000e 0x6007800500de 0x4037800b0029) (w 0xf000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865022 : (runProg 5 (evenMask 217) (s1865022,get4 s1865022 0) p1865022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1865022 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1737 98),Z3942,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z440 65),(R Z2324 u111 111),Z4045,(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 (R u119 Z2849 119) 127),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1285,Z3495,Z1285,Z1285⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1837 98),Z3972,(R u65 Z129 65)⟩,⟨Z550,(R (R Z2458 u47 47) u64 64),Z4080,Z550⟩,⟨Z967,(R (R Z2960 u123 123) u125 125),Z967,Z967⟩,⟨(R (R Z1393 u95 95) u123 123),Z3758,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z262,Z2028,Z4000,Z262⟩,⟨Z618,(R u98 (R u82 Z2587 82) 98),Z4142,Z618⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z3093 u59 59) u64 64),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1444,Z3831,Z1444,Z1444⟩⟩,⟨⟨Z343,(R u98 Z2151 98),Z4027,Z343⟩,⟨(R Z695 u30 30),Z2678,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u96 Z1216 96),Z3318,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3879,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R Z1745 u66 66) 98),Z3948,(R u65 Z27 65)⟩,⟨(R u65 Z449 65),Z2329,Z4049,(R u65 Z449 65)⟩,⟨(R u82 Z902 82),Z2872,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3620,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R Z190 u66 66),Z1887,Z3977,(R Z190 u66 66)⟩,⟨(R u107 Z556 107),(R (R (R Z2482 u108 108) u111 111) u128 128),Z4092,(R u107 Z556 107)⟩,⟨(R u82 Z997 82),Z2966,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1414,Z3762,Z1414,Z1414⟩⟩,⟨⟨Z307,Z2051,Z4010,Z307⟩,⟨Z645,(R (R Z2619 u55 55) u59 59),Z4150,Z645⟩,⟨(R u31 Z1137 31),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R u94 Z1481 94),Z3859,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨Z350,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z4031,Z350⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2751 u125 125),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1225 96),Z3341,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3900,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z1780 107),Z3960,(R u65 Z31 65)⟩,⟨(R Z483 u2 2),Z2345,Z4056,(R Z483 u2 2)⟩,⟨(R u82 Z914 82),(R (R Z2884 u55 55) u64 64),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u82 Z1329 82),Z3661,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1979 u47 47) u55 55),Z3981,(R u65 Z231 65)⟩,⟨Z585,Z2488,Z4100,Z585⟩,⟨(R u82 Z1008 82),Z2992,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u96 Z1425 96),Z3786,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z329,(R u107 Z2091 107),Z4017,Z329⟩,⟨Z656,(R u119 Z2633 119),Z656,Z656⟩,⟨(R u119 Z1162 119),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3864,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨Z377,(R (R (R u107 Z2222 107) u111 111) u123 123),Z4036,Z377⟩,⟨Z778,Z2768,Z778,Z778⟩,⟨Z1262,Z3433,Z1262,Z1262⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3919,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1795,Z3965,(R u65 Z125 65)⟩,⟨Z543,Z2367,Z4061,Z543⟩,⟨Z960,(R (R Z2935 u59 59) u61 61),Z960,Z960⟩,⟨Z1375,Z3733,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z238 65),Z2011,Z3986,(R u65 Z238 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z2539,Z4126,(R (R Z613 u80 80) u108 108)⟩,⟨Z1063,Z3017,Z1063,Z1063⟩,⟨(R u96 Z1432 96),Z3827,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z335,(R u107 Z2106 107),Z4022,Z335⟩,⟨Z660,Z2652,Z660,Z660⟩,⟨(R Z1176 u95 95),(R (R (R Z3200 u30 30) u61 61) u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3874,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z2300 u47 47) u61 61),Z4041,(R Z403 u80 80)⟩,⟨Z790,(R u127 (R u119 Z2841 119) 127),Z790,Z790⟩,⟨Z1274,Z3458,Z1274,Z1274⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3924,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1739 98),Z3943,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R (R Z2325 u111 111) u125 125),Z4046,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 (R u119 Z2850 119) 127),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1286,Z3496,Z1286,Z1286⟩⟩,⟨⟨Z146,(R u98 Z1838 98),Z3974,Z146⟩,⟨(R u107 Z551 107),(R (R Z2459 u47 47) u64 64),Z4084,(R u107 Z551 107)⟩,⟨Z970,(R Z2962 u123 123),Z970,Z970⟩,⟨Z1394,Z3759,Z1394,Z1394⟩⟩,⟨⟨(R Z299 u66 66),Z2031,Z4004,(R Z299 u66 66)⟩,⟨Z622,Z2594,Z4144,Z622⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z3094 u59 59) u64 64),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1447,Z3832,Z1447,Z1447⟩⟩,⟨⟨Z344,(R u98 Z2152 98),Z4028,Z344⟩,⟨(R u94 Z716 94),Z2682,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u96 Z1217 96),Z3327,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3881,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1746,Z3951,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z2332,Z4052,(R u65 Z450 65)⟩,⟨(R u82 Z906 82),(R (R Z2880 u55 55) u64 64),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1322 82),Z3637,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z194,Z1901,Z3978,Z194⟩,⟨(R u107 Z557 107),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z4094,(R u107 Z557 107)⟩,⟨(R u82 Z998 82),Z2977,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1416 u32 32),Z3763,(R Z1416 u32 32),(R Z1416 u32 32)⟩⟩,⟨⟨Z309,Z2054,Z4012,Z309⟩,⟨Z646,(R u119 Z2621 119),Z4152,Z646⟩,⟨(R u31 Z1146 31),(R (R Z3119 u123 123) u128 128),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3860,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z351,(R (R (R u107 Z2218 107) u108 108) u111 111),Z4032,Z351⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2753,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1226 96),Z3395,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3901,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z1789 107),Z3962,(R u65 Z32 65)⟩,⟨(R Z510 u66 66),Z2348,Z4058,(R Z510 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u119 Z2891 119),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z3680,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1982 u47 47) u55 55),Z3982,(R u65 Z232 65)⟩,⟨Z587,Z2499,Z4102,Z587⟩,⟨(R u82 Z1009 82),Z2995,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u96 Z1426 96),Z3801,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z331,(R u107 Z2093 107),Z4018,Z331⟩,⟨Z657,(R u119 Z2639 119),Z657,Z657⟩,⟨(R u119 Z1165 119),(R (R Z3123 u108 108) u128 128),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3866,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨Z378,Z2242,Z4037,Z378⟩,⟨Z781,(R u127 (R u119 Z2834 119) 127),Z781,Z781⟩,⟨Z1264,Z3436,Z1264,Z1264⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3921,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1802 34),Z3968,(R u65 Z126 65)⟩,⟨Z544,Z2380,Z4062,Z544⟩,⟨Z961,Z2947,Z961,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z3735,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z244,Z2019,Z3992,Z244⟩,⟨(R (R Z614 u80 80) u108 108),(R u34 (R u18 Z2560 18) 34),Z4132,(R (R Z614 u80 80) u108 108)⟩,⟨Z1074,Z3071,Z1074,Z1074⟩,⟨(R u96 Z1433 96),Z3828,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z340,Z2115,Z4024,Z340⟩,⟨Z669,Z2664,Z669,Z669⟩,⟨Z1182,(R (R (R Z3201 u30 30) u61 61) u64 64),Z1182,Z1182⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3875,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨Z406,Z2307,Z4042,Z406⟩,⟨Z792,(R u127 (R u119 Z2843 119) 127),Z792,Z792⟩,⟨Z1277,Z3488,Z1277,Z1277⟩,⟨(R u98 Z1732 98),Z3927,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1740 98),Z3944,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R (R Z2326 u111 111) u125 125),Z4047,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 (R u119 Z2852 119) 127),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1288,Z3582,Z1288,Z1288⟩⟩,⟨⟨Z158,Z1866,Z3975,Z158⟩,⟨(R u107 Z554 107),(R (R Z2460 u47 47) u64 64),Z4086,(R u107 Z554 107)⟩,⟨(R u18 Z981 18),(R (R Z2964 u123 123) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1403,Z3760,Z1403,Z1403⟩⟩,⟨⟨Z300,Z2039,Z4006,Z300⟩,⟨Z625,(R (R Z2615 u55 55) u59 59),Z4146,Z625⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z3096 u59 59) u64 64),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1478 94),Z3833,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩,⟨⟨Z346,(R u98 Z2160 98),Z4029,Z346⟩,⟨Z724,Z2696,Z724,Z724⟩,⟨(R u96 Z1222 96),Z3328,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3897,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1752,Z3952,(R u65 Z29 65)⟩,⟨(R u65 Z452 65),Z2333,Z4053,(R u65 Z452 65)⟩,⟨(R u82 Z907 82),(R (R Z2881 u55 55) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),Z3639,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1942 98),Z3979,(R u1 Z201 1)⟩,⟨(R u107 Z558 107),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4096,(R u107 Z558 107)⟩,⟨(R u82 Z1000 82),Z2978,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u96 Z1421 96),Z3764,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z310,Z2060,Z4014,Z310⟩,⟨Z647,(R u119 Z2626 119),Z647,Z647⟩,⟨Z1158,(R (R (R Z3120 u108 108) u123 123) u128 128),Z1158,Z1158⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3861,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨Z353,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z4033,Z353⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2755,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1231,Z3399,Z1231,Z1231⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3902,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u107 Z1790 107),Z3963,(R (R u65 Z34 65) u66 66)⟩,⟨Z512,Z2356,Z4059,Z512⟩,⟨Z917,Z2912,Z917,Z917⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3682,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1983 u47 47) u55 55),Z3983,(R u65 Z233 65)⟩,⟨Z588,Z2537,Z4107,Z588⟩,⟨(R u82 Z1011 82),Z3007,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u96 Z1427 96),Z3823,(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z332,(R u107 Z2102 107),Z4020,Z332⟩,⟨Z658,(R Z2644 u123 123),Z658,Z658⟩,⟨(R u119 Z1171 119),(R (R Z3198 u61 61) u64 64),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3868,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨Z379,Z2276,Z4038,Z379⟩,⟨Z784,(R u127 (R u119 Z2837 119) 127),Z784,Z784⟩,⟨Z1265,Z3439,Z1265,Z1265⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3922,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1826 98),Z3969,(R u65 Z127 65)⟩,⟨(R u107 Z545 107),Z2435,Z4063,(R u107 Z545 107)⟩,⟨Z963,Z2948,Z963,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),Z3738,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z249,Z2020,Z3994,Z249⟩,⟨(R (R Z616 u80 80) u108 108),(R u98 (R u82 Z2577 82) 98),Z4134,(R (R Z616 u80 80) u108 108)⟩,⟨(R u18 Z1095 18),Z3085,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u96 Z1437 96),Z3829,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z341,(R u34 Z2125 34),Z4025,Z341⟩,⟨(R Z692 u30 30),Z2665,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u96 Z1210 96),(R u94 Z3222 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3876,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R u1 Z415 1),Z2309,Z4043,(R u1 Z415 1)⟩,⟨Z795,(R u127 (R u119 Z2846 119) 127),Z795,Z795⟩,⟨Z1280,Z3489,Z1280,Z1280⟩,⟨(R u98 Z1735 98),Z3933,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1742 98),Z3945,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),(R (R Z2328 u111 111) u125 125),Z4048,(R u65 Z447 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2859,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1316 82),Z3613,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z159,Z1877,Z3976,Z159⟩,⟨Z555,(R Z2461 u64 64),Z4090,Z555⟩,⟨(R u18 Z986 18),Z2965,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1404,Z3761,Z1404,Z1404⟩⟩,⟨⟨Z304,Z2042,Z4008,Z304⟩,⟨Z628,(R (R Z2616 u55 55) u59 59),Z4148,Z628⟩,⟨Z1129,Z3112,Z1129,Z1129⟩,⟨(R u94 Z1479 94),Z3858,(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩,⟨⟨Z349,(R u98 Z2161 98),Z4030,Z349⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2721 u55 55) u61 61),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 Z1223 96),Z3335,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3899,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1765,Z3954,(R u65 Z30 65)⟩,⟨Z460,Z2339,Z4055,Z460⟩,⟨(R u82 Z909 82),(R (R Z2883 u55 55) u64 64),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3641,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R u1 Z207 1),Z1959,Z3980,(R u1 Z207 1)⟩,⟨Z565,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z4098,Z565⟩,⟨(R u82 Z1007 82),Z2984,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1424,Z3784,Z1424,Z1424⟩⟩,⟨⟨Z328,Z2064,Z4016,Z328⟩,⟨Z648,(R u119 Z2632 119),Z648,Z648⟩,⟨Z1161,(R (R Z3121 u108 108) u123 123),Z1161,Z1161⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3862,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨Z354,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z4034,Z354⟩,⟨(R (R Z776 u95 95) u111 111),Z2767,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1235,Z3417,Z1235,Z1235⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3905,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z1792 107),Z3964,(R u65 Z115 65)⟩,⟨Z539,Z2357,Z4060,Z539⟩,⟨Z952,(R (R Z2934 u59 59) u61 61),Z952,Z952⟩,⟨Z1341,Z3686,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z237 65),Z1985,Z3984,(R u65 Z237 65)⟩,⟨Z590,Z2538,Z4124,Z590⟩,⟨Z1052,Z3016,Z1052,Z1052⟩,⟨Z1429,Z3826,Z1429,Z1429⟩⟩,⟨⟨Z334,(R u107 Z2103 107),Z4021,Z334⟩,⟨Z659,Z2647,Z659,Z659⟩,⟨(R u119 Z1174 119),(R (R (R Z3199 u30 30) u61 61) u64 64),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3873,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨Z385,(R (R Z2299 u47 47) u61 61),Z4040,Z385⟩,⟨Z788,(R u127 (R u119 Z2840 119) 127),Z788,Z788⟩,⟨Z1273,Z3452,Z1273,Z1273⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3923,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1828 98),Z3971,(R u65 Z128 65)⟩,⟨(R u107 Z548 107),(R (R Z2456 u47 47) u64 64),Z4064,(R u107 Z548 107)⟩,⟨Z966,(R (R Z2959 u123 123) u125 125),Z966,Z966⟩,⟨(R (R Z1392 u95 95) u123 123),Z3756,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z261,Z2021,Z3998,Z261⟩,⟨(R (R Z617 u80 80) u108 108),(R u98 (R u82 Z2583 82) 98),Z4140,(R (R Z617 u80 80) u108 108)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z3092 u59 59) u64 64),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u96 Z1438 96),Z3830,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z342,(R u98 Z2148 98),Z4026,Z342⟩,⟨(R Z694 u30 30),Z2666,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u96 Z1213 96),Z3317,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u94 Z1551 94),Z3877,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2323 u111 111) u125 125),Z4044,(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u119 Z2847 119) 127),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1282,Z3493,Z1282,Z1282⟩,⟨(R u98 Z1736 98),Z3940,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865022 ok1865022)
