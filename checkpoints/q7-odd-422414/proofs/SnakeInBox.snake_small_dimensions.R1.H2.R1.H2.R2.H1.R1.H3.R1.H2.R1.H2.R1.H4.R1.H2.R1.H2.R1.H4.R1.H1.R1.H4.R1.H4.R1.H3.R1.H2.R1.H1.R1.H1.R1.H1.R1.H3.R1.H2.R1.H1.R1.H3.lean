import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2576914 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524816023577) (lf 68727597867061) (lf 9518817198302440800262)) (node (lf 99516339658901) (lf 1745097) (lf 70376932425790) (lf 99516339658901)) (node (lf 4362346521) (lf 7852499029) (lf 10469359644) (lf 4362346521)) (node (lf 279249568330498062) (lf 65427989127207) (lf 133053390143546) (lf 279249568330498062))) (node (node (lf 13355835527) (lf 103916399648923) (lf 7986896999) (lf 13355835527)) (node (lf 1237139) (lf 15638012103) (lf 3260709) (lf 1237139)) (node (lf 1384611) (lf 14497136790) (lf 12483584058) (lf 1384611)) (node (lf 63225610018867) (lf 15906726115) (lf 1876163) (lf 63225610018867))) (node (node (lf 112711552868493) (lf 139100906021045) (lf 136905574121688) (lf 112711552868493)) (node (lf 1269787) (lf 14832738507) (lf 10939924496) (lf 1269787)) (node (lf 7046897705) (lf 67076383981594) (lf 548910) (lf 7046897705)) (node (lf 7852236853) (lf 139104396091565) (lf 131955220676686) (lf 7852236853))) (node (node (lf 6493974569610265067656) (lf 4722659250934311682080) (lf 4722929499901061201980) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 1712209) (lf 10200924184) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 6241853473) (lf 12214640694) (lf 129205167038635)) (node (lf 101717107957911) (lf 1990771) (lf 16912449638) (lf 101717107957911)))) (node (node (node (lf 1597575) (lf 136901614297257) (lf 136905641320629) (lf 1597575)) (node (lf 954862087519273109) (lf 1876181) (lf 8658067521) (lf 954862087519273109)) (node (lf 10805780625) (lf 14295916693) (lf 13087506460) (lf 10805780625)) (node (lf 35737416622125) (lf 1908841) (lf 1597504) (lf 35737416622125))) (node (node (lf 7305658333200028598407) (lf 103366643826842) (lf 66528440393817) (lf 7305658333200028598407)) (node (lf 1499287) (lf 15638143177) (lf 3227973) (lf 1499287)) (node (lf 1482921) (lf 5973385241) (lf 1335398) (lf 1482921)) (node (lf 133602945179827) (lf 1941613) (lf 15705071722) (lf 133602945179827))) (node (node (lf 25839664226311) (lf 139100905971869) (lf 8389615731) (lf 25839664226311)) (node (lf 12550643867) (lf 15906611405) (lf 9664200720) (lf 12550643867)) (node (lf 15637749927) (lf 761933) (lf 1876014) (lf 15637749927)) (node (lf 16443154611) (lf 1974507) (lf 1876070) (lf 16443154611))) (node (node (lf 7674638256168252833928) (lf 614467) (lf 139104597410012) (lf 7674638256168252833928)) (node (lf 87971266216078) (lf 7583965261) (lf 10201096216) (lf 87971266216078)) (node (lf 1053944578863022218) (lf 70374650413088) (lf 131953610063926) (lf 1053944578863022218)) (node (lf 828762948696850582) (lf 4501537042520552914994) (lf 138554169589866) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 1116994424628740264) (lf 139104933028021) (lf 1335443)) (node (lf 10268893331) (lf 13490512007) (lf 1056881) (lf 10268893331)) (node (lf 352291) (lf 16443482325) (lf 131951865233436) (lf 352291)) (node (lf 62125695688721) (lf 136905372803241) (lf 835648) (lf 62125695688721))) (node (node (lf 900812294652502150) (lf 35738222026805) (lf 4722911483303528562776) (lf 900812294652502150)) (node (lf 101715631349911) (lf 7181295691) (lf 3309923) (lf 101715631349911)) (node (lf 1876149) (lf 16711885013) (lf 16241279011) (lf 1876149)) (node (lf 133602945163411) (lf 68727060930605) (lf 16241942642) (lf 133602945163411))) (node (node (lf 9731956871) (lf 4362592315) (lf 1007731) (lf 9731956871)) (node (lf 837755303000948874) (lf 1695823) (lf 128652524994576) (lf 837755303000948874)) (node (lf 12416524425) (lf 8389369885) (lf 16241279022) (lf 12416524425)) (node (lf 12685058197) (lf 1974385) (lf 16241279077) (lf 12685058197))) (node (node (lf 10403111059) (lf 1663171) (lf 1139544861982818492) (lf 10403111059)) (node (lf 10335993998) (lf 114912858284177) (lf 15369175064) (lf 10335993998)) (node (lf 11611234445) (lf 827491) (lf 12482773050) (lf 11611234445)) (node (lf 35737953558581) (lf 133605898215603) (lf 136355683172466) (lf 35737953558581)))) (node (node (node (lf 11208302727) (lf 4501284810151336230938) (lf 9298276040562678857908) (lf 11208302727)) (node (lf 100615582834823) (lf 5973352521) (lf 3187075) (lf 100615582834823)) (node (lf 1400995) (lf 14564253847) (lf 376867) (lf 1400995)) (node (lf 132503030833297) (lf 1925227) (lf 16643981376) (lf 132503030833297))) (node (node (lf 11476787339) (lf 68723570860061) (lf 136905641238745) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 1679437) (lf 3309941) (lf 6789122479188201341064)) (node (lf 100616656707719) (lf 16711884953) (lf 16912769148) (lf 100616656707719)) (node (lf 8929061900174174208146) (lf 132507057873101) (lf 16913031292) (lf 8929061900174174208146))) (node (node (lf 13892706439) (lf 4228341807) (lf 1007675) (lf 13892706439)) (node (lf 103914654638229) (lf 14027448463) (lf 138548129792016) (lf 103914654638229)) (node (lf 32438747504683) (lf 121510263619740) (lf 12214337590) (lf 32438747504683)) (node (lf 4353710855362368127014) (lf 576522881690370096) (lf 15704342630) (lf 4353710855362368127014))) (node (node (lf 14161240211) (lf 1646787) (lf 1056831) (lf 14161240211)) (node (lf 2214830097) (lf 16309199059) (lf 133051108442136) (lf 2214830097)) (node (lf 15906349229) (lf 1876195) (lf 15369453626) (lf 15906349229)) (node (lf 66524279136281) (lf 133605831098546) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 101717107974297) (lf 112434528969722038816768052) (lf 1138823)) (node (lf 117108525703317) (lf 1876169) (lf 8658067577) (lf 117108525703317)) (node (lf 4362346513) (lf 14564368595) (lf 100066027552796) (lf 4362346513)) (node (lf 279249568330465294) (lf 531481937547378758) (lf 136351925076026) (lf 279249568330465294))) (node (node (lf 11208417415) (lf 103916399583387) (lf 7986896951) (lf 11208417415)) (node (lf 12282159251) (lf 13490512009) (lf 3309861) (lf 12282159251)) (node (lf 1417379) (lf 14094483606) (lf 1335360) (lf 1417379)) (node (lf 63225878470707) (lf 130307900334251) (lf 835651) (lf 63225878470707))) (node (node (lf 918828892453707914) (lf 103916399599773) (lf 136905574121656) (lf 918828892453707914)) (node (lf 3959660571) (lf 15906480331) (lf 9664053264) (lf 3959660571)) (node (lf 11879653543) (lf 67076383916058) (lf 1597486) (lf 11879653543)) (node (lf 12416622771) (lf 132507057627309) (lf 133054732320846) (lf 12416622771))) (node (node (lf 7674566190327676371080) (lf 4722659250934043246624) (lf 4722929499900524331068) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 7583965263) (lf 100065759117336) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 70374918914128) (lf 15369420854) (lf 129205167022219)) (node (lf 828762948696850582) (lf 67627817787443) (lf 131957099724906) (lf 828762948696850582)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 139104664576213) (lf 1204363)) (node (lf 1237015) (lf 1026937276964864194) (lf 8658034801) (lf 1237015)) (node (lf 88521223381137) (lf 14832836821) (lf 113260167282716) (lf 88521223381137)) (node (lf 35737416622121) (lf 66528037642343) (lf 13825065024) (lf 35737416622121))) (node (node (lf 84122371432583) (lf 103366643761306) (lf 66528440393785) (lf 84122371432583)) (node (lf 12282159239) (lf 14564270217) (lf 3293509) (lf 12282159239)) (node (lf 1876137) (lf 8120901705) (lf 15704809578) (lf 1876137)) (node (lf 133603213615283) (lf 68727060930667) (lf 16107044931) (lf 133603213615283))) (node (node (lf 43433863553039) (lf 139100905906333) (lf 8389615723) (lf 43433863553039)) (node (lf 102814874558603) (lf 14832738445) (lf 13087408144) (lf 102814874558603)) (node (lf 12416589993) (lf 1024093) (lf 835630) (lf 12416589993)) (node (lf 12685090997) (lf 1974479) (lf 15705350250) (lf 12685090997))) (node (node (lf 1204243) (lf 680003) (lf 139104597409980) (lf 1204243)) (node (lf 10738679958) (lf 7583965257) (lf 13087473688) (lf 10738679958)) (node (lf 7315267629) (lf 63229100089443) (lf 133053121708086) (lf 7315267629)) (node (lf 101167352037526) (lf 4501537041969656250418) (lf 133057014022256) (lf 101167352037526)))) (node (node (node (lf 1597587) (lf 1116994424494424216) (lf 9298276040563618513076) (lf 1597587)) (node (lf 10268893319) (lf 13893165191) (lf 8657969217) (lf 10268893319)) (node (lf 417827) (lf 9003002018649834406036) (lf 133051376877596) (lf 417827)) (node (lf 62126769446957) (lf 136904835670185) (lf 15704342592) (lf 62126769446957))) (node (node (lf 9597722763) (lf 35738222026797) (lf 4722911483303528562744) (lf 9597722763)) (node (lf 119307817394325) (lf 113813212455051) (lf 3342697) (lf 119307817394325)) (node (lf 1026919682631073954) (lf 14564368537) (lf 16241680498) (lf 1026919682631073954)) (node (lf 133603213598867) (lf 110016824868412175078228012) (lf 16643981379) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 4362592311) (lf 8255332411) (lf 113809185431687)) (node (lf 1286173) (lf 43985767317574) (lf 131951059927056) (lf 1286173)) (node (lf 15637881001) (lf 139103053717661) (lf 16643981358) (lf 15637881001)) (node (lf 16443220149) (lf 576522881959002192) (lf 16242221170) (lf 16443220149))) (node (node (lf 12013723795) (lf 1728707) (lf 1139544861982818492) (lf 12013723795)) (node (lf 1318945) (lf 132505178579089) (lf 10201382936) (lf 1318945)) (node (lf 15906218155) (lf 860261) (lf 12482797626) (lf 15906218155)) (node (lf 35737953558569) (lf 134156727894226) (lf 138554706460786) (lf 35737953558569)))) (node (node (node (lf 13355786375) (lf 4501284810151336165402) (lf 8121147507) (lf 13355786375)) (node (lf 10268893319) (lf 7047159881) (lf 3285391) (lf 10268893319)) (node (lf 1466531) (lf 14161600663) (lf 1335342) (lf 1466531)) (node (lf 132503030800529) (lf 549498535348551754) (lf 16912449600) (lf 132503030800529))) (node (node (lf 11476885643) (lf 68723839311925) (lf 136905641238713) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 5436448843) (lf 3252619) (lf 7969714099905612644488)) (node (lf 100066833784994) (lf 1117012018828214424) (lf 12214255662) (lf 100066833784994)) (node (lf 7852171315) (lf 139104127639757) (lf 15369617486) (lf 7852171315))) (node (node (lf 927820697673220230) (lf 4228309039) (lf 2072701) (lf 927820697673220230)) (node (lf 121508719763613) (lf 13893197967) (lf 85772107743256) (lf 121508719763613)) (node (lf 58827026571307) (lf 138553297895580) (lf 12214362166) (lf 58827026571307)) (node (lf 4353710855362368028694) (lf 16175177905) (lf 16107044966) (lf 4353710855362368028694))) (node (node (lf 14161436819) (lf 1679555) (lf 1007735) (lf 14161436819)) (node (lf 4362346525) (lf 16309182611) (lf 136349643374616) (lf 4362346525)) (node (lf 15906218125) (lf 1908965) (lf 12483084346) (lf 15906218125)) (node (lf 35737953542169) (lf 2007157) (lf 35737953542169) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 112434676543674628493180980) (lf 1204359)) (node (lf 954862087250813074) (lf 1745101) (lf 8658067569) (lf 954862087250813074)) (node (lf 10805813401) (lf 14832804051) (lf 102265050841116) (lf 10805813401)) (node (lf 279249018239107086) (lf 531481937547378726) (lf 138550948364346) (lf 279249018239107086))) (node (node (lf 13355901063) (lf 102816351084699) (lf 7986798647) (lf 13355901063)) (node (lf 12282159239) (lf 14564335817) (lf 3326245) (lf 12282159239)) (node (lf 1482915) (lf 1777753) (lf 1597603) (lf 1482915)) (node (lf 92487031319405306755432466) (lf 15772442795) (lf 1597542) (lf 92487031319405306755432466))) (node (node (lf 1171471) (lf 139100906021037) (lf 136905573990584) (lf 1171471)) (node (lf 10537361555) (lf 13758980237) (lf 100065222246416) (lf 10537361555)) (node (lf 12416524455) (lf 1810525) (lf 13825065006) (lf 12416524455)) (node (lf 12685058227) (lf 139104127393965) (lf 136353267253326) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 1597507) (lf 139104664395965) (lf 7674638247921714299016)) (node (lf 10805797007) (lf 5436465169) (lf 102264782405656) (lf 10805797007)) (node (lf 837764100167843978) (lf 70374918914080) (lf 12214648886) (lf 837764100167843978)) (node (lf 101167352135846) (lf 4501537042520553046098) (lf 133056611369066) (lf 101167352135846)))) (node (node (node (lf 1335435) (lf 136901614280857) (lf 139104664576181) (lf 1335435)) (node (lf 10268893331) (lf 1630279) (lf 1056889) (lf 10268893331)) (node (lf 88521156264080) (lf 16443449557) (lf 10469818396) (lf 88521156264080)) (node (lf 35737416622097) (lf 108807751456828358694338600) (lf 827456) (lf 35737416622097))) (node (node (lf 92919001391241) (lf 102816283967642) (lf 66528305946681) (lf 92919001391241)) (node (lf 1253401) (lf 15638012041) (lf 3342661) (lf 1253401)) (node (lf 1482925) (lf 5973286937) (lf 16107044899) (lf 1482925)) (node (lf 102816619585683) (lf 62129722712109) (lf 16107724912) (lf 102816619585683))) (node (node (lf 9731956875) (lf 851282596235411612) (lf 1024123) (lf 9731956875)) (node (lf 12550627475) (lf 15906480269) (lf 113259361976336) (lf 12550627475)) (node (lf 11879653513) (lf 761885) (lf 15704342574) (lf 11879653513)) (node (lf 12416622741) (lf 1925327) (lf 16107044965) (lf 12416622741))) (node (node (lf 3422740499) (lf 811075) (lf 139104597278908) (lf 3422740499)) (node (lf 10738679950) (lf 7583965201) (lf 113259898847256) (lf 10738679950)) (node (lf 11879686315) (lf 106994141370980030466244642) (lf 136351656640566) (lf 11879686315)) (node (lf 100617260679318) (lf 134706483716307) (lf 136355548954736) (lf 100617260679318)))) (node (node (node (lf 873787397950750854) (lf 1531963) (lf 9150688575524852891828) (lf 873787397950750854)) (node (lf 12282175639) (lf 927851487757353094) (lf 1056833) (lf 12282175639)) (node (lf 811043) (lf 14564352199) (lf 136349911810076) (lf 811043)) (node (lf 62126769446953) (lf 1080992018976014504) (lf 16107044928) (lf 62126769446953))) (node (node (lf 10403029131) (lf 35738222026781) (lf 4722911483303528431672) (lf 10403029131)) (node (lf 119309428007061) (lf 129206509461643) (lf 3244397) (lf 119309428007061)) (node (lf 1368103) (lf 16711885001) (lf 16643981347) (lf 1368103)) (node (lf 6863008549520194945170) (lf 110016824881924623227781164) (lf 16644595832) (lf 6863008549520194945170))) (node (node (lf 13892722831) (lf 4362592303) (lf 1007723) (lf 13892722831)) (node (lf 121506840682651) (lf 43985767317518) (lf 133050571571216) (lf 121506840682651)) (node (lf 15637749897) (lf 139103053652125) (lf 16912449582) (lf 15637749897)) (node (lf 1499191) (lf 576522881959002160) (lf 16644874360) (lf 1499191))) (node (node (lf 14161207443) (lf 1859779) (lf 1056891) (lf 14161207443)) (node (lf 35736342732825) (lf 132505178546321) (lf 128653061865496) (lf 35736342732825)) (node (lf 12685025453) (lf 893029) (lf 13087752250) (lf 12685025453)) (node (lf 35737953558553) (lf 134156727894194) (lf 138555109113976) (lf 35737953558553)))) (node (node (node (lf 10134610055) (lf 4501284809600976371738) (lf 8121147495) (lf 10134610055)) (node (lf 12282175639) (lf 14027399367) (lf 3350935) (lf 12282175639)) (node (lf 1859747) (lf 14497235142) (lf 12214255651) (lf 1859747)) (node (lf 131953275011240) (lf 549498535348551722) (lf 13825065027) (lf 131953275011240))) (node (node (lf 13624369291) (lf 68723839311901) (lf 136905641107641) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 83572547584016) (lf 7969822186296669536392)) (node (lf 92370185240710) (lf 6241804363) (lf 12482723886) (lf 92370185240710)) (node (lf 4094107701) (lf 139104127639725) (lf 13825261646) (lf 4094107701))) (node (node (lf 97316510998665) (lf 4722659250934311747632) (lf 68726792364093) (lf 97316510998665)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 10200834072) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 138553297830044) (lf 13087719478) (lf 58827831894059)) (node (lf 4353710854812276670486) (lf 16175145137) (lf 16241279078) (lf 4353710854812276670486))) (node (node (lf 7748434236364146507923) (lf 1745091) (lf 1007679) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 1089987672217763986) (lf 138548666662936) (lf 35736342700049)) (node (lf 8707709976289488486540) (lf 1941733) (lf 128655343566906) (lf 8707709976289488486540)) (node (lf 66524816023605) (lf 68727597867123) (lf 66524816023605) (lf 66524816023605))))) (node (node (node (node (lf 1335431) (lf 101717107875993) (lf 139104933028083) (lf 1335431)) (node (lf 954862087519248530) (lf 1876173) (lf 1056893) (lf 954862087519248530)) (node (lf 10805813393) (lf 16443416787) (lf 10469507100) (lf 10805813393)) (node (lf 1450033) (lf 531481387455791142) (lf 548928) (lf 1450033))) (node (node (lf 13356032135) (lf 103366643826858) (lf 2039929) (lf 13356032135)) (node (lf 1237127) (lf 14027399305) (lf 3277107) (lf 1237127)) (node (lf 1417385) (lf 8120901717) (lf 13825761358) (lf 1417385)) (node (lf 102816619602099) (lf 1062978719843958954) (lf 15704342595) (lf 102816619602099))) (node (node (lf 25839664226315) (lf 139100906021021) (lf 136904768684216) (lf 25839664226315)) (node (lf 10537361547) (lf 14832771277) (lf 102264245534736) (lf 10537361547)) (node (lf 11342766217) (lf 761941) (lf 827438) (lf 11342766217)) (node (lf 12148170901) (lf 8855504637150434525356) (lf 138552290541646) (lf 12148170901))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 139104127525053) (lf 7674638256168252850316)) (node (lf 87971266216078) (lf 62127843434513) (lf 10201071640) (lf 87971266216078)) (node (lf 1053936882281627786) (lf 70374918848544) (lf 128655075131446) (lf 1053936882281627786)) (node (lf 101167352135830) (lf 4501537042520553046066) (lf 136355146301546) (lf 101167352135830)))) (node (node (node (lf 1597579) (lf 833265998702641304) (lf 139104933028053) (lf 1597579)) (node (lf 100615582834835) (lf 13893181639) (lf 8658034753) (lf 100615582834835)) (node (lf 319523) (lf 14564368533) (lf 128653330300956) (lf 319523)) (node (lf 62126769446959) (lf 136905372803273) (lf 1876032) (lf 62126769446959))) (node (node (lf 110512261177481) (lf 1548349) (lf 66527500640313) (lf 110512261177481)) (node (lf 101715094462613) (lf 1663051) (lf 3318163) (lf 101715094462613)) (node (lf 1876141) (lf 8120901657) (lf 16107462768) (lf 1876141)) (node (lf 133603213631667) (lf 68727060930637) (lf 16241279043) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 1135011022027194524) (lf 8389615675) (lf 113809185431691)) (node (lf 12550627467) (lf 8707854109071898132620) (lf 9664512016) (lf 12550627467)) (node (lf 15637815465) (lf 8389369885) (lf 16107044910) (lf 15637815465)) (node (lf 16443187381) (lf 16108044494) (lf 16108003440) (lf 16443187381))) (node (node (lf 12013707411) (lf 1630403) (lf 139104060407996) (lf 12013707411)) (node (lf 10738647182) (lf 114912858316945) (lf 10201374744) (lf 10738647182)) (node (lf 12684992683) (lf 1053967672365564066) (lf 138550679928886) (lf 12684992683)) (node (lf 1515577) (lf 134706483585203) (lf 138554572243056) (lf 1515577)))) (node (node (node (lf 9597689991) (lf 4501284810151336230954) (lf 9298262528114529304756) (lf 9597689991)) (node (lf 1253527) (lf 1646665) (lf 3162371) (lf 1253527)) (node (lf 1368227) (lf 14564352151) (lf 138548935098396) (lf 1368227)) (node (lf 62126769446929) (lf 1117020815994978472) (lf 16241279040) (lf 62126769446929))) (node (node (lf 10403045515) (lf 68723839311931) (lf 4722911483302723125304) (lf 10403045515)) (node (lf 119309428072601) (lf 1053954476615417994) (lf 3342701) (lf 119309428072601)) (node (lf 56628540203047) (lf 14564270233) (lf 16644333688) (lf 56628540203047)) (node (lf 8929043885775664726162) (lf 139104396091627) (lf 16912449603) (lf 8929043885775664726162))) (node (node (lf 13892706443) (lf 4228341815) (lf 8255266875) (lf 13892706443)) (node (lf 121508719730843) (lf 43985767284750) (lf 136349106503696) (lf 121508719730843)) (node (lf 1400875) (lf 138553297895628) (lf 102266795671606) (lf 1400875)) (node (lf 65424767508519) (lf 576522881958805552) (lf 16913309820) (lf 65424767508519))) (node (node (lf 12013756563) (lf 11953940565911115726914) (lf 1056887) (lf 12013756563)) (node (lf 2214830105) (lf 1728595) (lf 131951596797976) (lf 2214830105)) (node (lf 15906250925) (lf 958565) (lf 113262180548666) (lf 15906250925)) (node (lf 66524816023607) (lf 134156727763122) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 8121147447) (lf 11208351879)) (node (lf 12282159251) (lf 14564270279) (lf 3178789) (lf 12282159251)) (node (lf 10773348927599370633250) (lf 14497235094) (lf 12215148598) (lf 10773348927599370633250)) (node (lf 1466419) (lf 549497984988561450) (lf 13826023502) (lf 1466419))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 136904835801273) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 85771570872336) (lf 7969822190145161576584)) (node (lf 1384489) (lf 67076383981642) (lf 524334) (lf 1384489)) (node (lf 7852204085) (lf 139104396091597) (lf 128656685744206) (lf 7852204085))) (node (node (lf 114910844559497) (lf 4722659250934311747616) (lf 4722929499901061333084) (lf 114910844559497)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 10939990040) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 6241853521) (lf 113261912113206) (lf 102815948431499)) (node (lf 101717107957927) (lf 1085497268139327664) (lf 16643981414) (lf 101717107957927))) (node (node (lf 86321931657363) (lf 1679561) (lf 974911) (lf 86321931657363)) (node (lf 2214797329) (lf 7852466261) (lf 10940022812) (lf 2214797329)) (node (lf 279249568330498086) (lf 2007269) (lf 131953878499386) (lf 279249568330498086)) (node (lf 66524816023593) (lf 68727597867093) (lf 66524816023593) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x65e0c881970a7d 0x65c261818f0991 0xb4e17182d2832f 0x17de133826d0705) (w 0x43e08781150709 0x98a1c1c41d0705 0x4dc1c34385831a 0x17ee19784f28bf3)) (q (w 0xcbc27b45fd8716 0x17ec2ef45ff8bda 0x1806152833a8bf7 0x10c2301c3370515) (w 0x14ea302c38b083a 0x1202303c25504a6 0xbb4267460988b2 0x5140f3460b8bb6))) (q (q (w 0x94c0fb81d88c1b 0x18460f781e68c1f 0xbbe17782f10515 0xecc25484bb0969) (w 0x4dc0bf43b384ee 0x12d60d782268953 0x144225dc18f04c5 0x8d42884613869a)) (q (w 0x185e12c853e8c2b 0x155a30cc09b0641 0x159230dc25104a6 0x177a30ec41d083e) (w 0x187630e856d084a 0x14f230fc15d0301 0xf62310c25504a2 0x188e1318369085e)))) (q (q (q (w 0x189608d81b30029 0x972313c0a901e1 0x73c20c4629846e 0xa7415283208c57) (w 0x18b61c58436853b 0x11aa317c1c30369 0x111a318c16f02e6 0x91c2b846338672)) (q (w 0x25c07546358b36 0x18e612882608c6f 0x15c231dc44d0b09 0x16e400a463d892a) (w 0x148c00a463f8a72 0x148400a45238b12 0x127425645218aea 0x180a320c4a504ee))) (q (q (w 0xdfc23446038666 0x107c2af464386fa 0x147c00a46458b8a 0x82c0f3451f8aba) (w 0x192602b80ec8c8f 0x1124230464b819e 0x69424d84a68c9b 0xdfc23541a58942)) (q (w 0x14e4099449b86fa 0x127425244a18bae 0x234075449d823e 0x1112253c0cd094b) (w 0xdfc1fa4539880e 0x8b2328c3790c9f 0x15c29146538072 0x195e02b85448cab))))) (q (q (q (q (w 0x196608b811b03d9 0xc8a32ac6550b15 0x14fa32dc26f04e6 0x1976303855904b6) (w 0x197e2cc841b0b2d 0x19862ac841f0b31 0x1662331c40707e9 0x1102332c4890906)) (q (w 0x124c2cc4667880e 0x12342cc46698916 0x11642be466b892a 0x8d428b466d88aa) (w 0x8d4286466f846e 0x8f42aa46718af6 0x150c00a46738a02 0x196400a46758a36))) (q (q (w 0x149c00a46598cb6 0x71c04345278b3e 0xde41bf83f2838f 0x4f608b813c8cef) (w 0x19e61bd837f0885 0x19ee04781ad03cd 0x86a33ec23d04bd 0x3aa10dc23902ba)) (q (w 0x84233fc097020a 0x10d2340c127025a 0x68c1f34683865e 0x1a1e0cf83e68d0b) (w 0x1a2605380a10029 0x1a2e0e181cb0451 0x8a4116816f02cd 0x126424b80008d1b)))) (q (q (q (w 0x125e0fc86828003 0x76a24cc3ab08c5 0x8bc12f468383ea 0x7d40fb84fa8d1f) (w 0x1a461b5839e89f7 0x154a09dc1170275 0x612349c58302ba 0x1640774695826e)) (q (w 0x1a660fb82628d2f 0x11a234dc13703b1 0x68c0ec469d87f6 0xe2c0c783d88347) (w 0x1a8602281808d3f 0x60a351c30d0829 0xdac2fc46a5826e 0x1aa611782608d4f))) (q (q (w 0x19d2355c31108dd 0x46434646ad80b2 0x134a357c22d0d1b 0x63c358c54f031a) (w 0x1ac60cb86b08d67 0xf5a0fcc1f90b31 0x49c12746b58756 0x1836306813c8d6f)) (q (w 0x10ca35cc2390a0d 0x9c19146bb8716 0x16432a46bd8046 0x9c19046558b16) (w 0x1b060ba824c8d7f 0x1642361c2930645 0x49c10946918d22 0x1b1e1d4845e8d8b)))))) (q (q (q (q (q (w 0x110422381cf082d 0x1b261fe8432882f 0x1b2e0f78389088d 0x83a366c38b07a9) (w 0x54c1ca46cf8386 0xf4a368c441088a 0x51409e46d38756 0x1b5e30681ec8dab)) (q (w 0x1b6604f80eb00ee 0x137e27584df0029 0x106236dc03100c5 0x52232c46503a6) (w 0xdfc20b41218242 0x13407646dd8882 0x1b860d781ec8dbf 0x47a371c1af0459))) (q (q (w 0xfec23046418c82 0x1b9e18684688dcb 0x1512374c40708d1 0x1ac41e584cd031a) (w 0xdbe1bc836e8dd7 0xbe095802f0515 0x1bb624384950b35 0xd6e1ad828506b9)) (q (w 0x18621aec2ed06d1 0xc441f946198c06 0xe4c19a84408ddf 0x11040a984448727) (w 0x1bc6236855482a7 0x6ec1f181a5023d 0xb1c1658064834b 0xf8e20f84968377)))) (q (q (q (w 0x120224bc1af07f1 0x121c24046f38836 0x19f6244867c8deb 0x1bde0e483ef0829) (w 0x120237cc48f04bd 0xb8c16a46fb8926 0x6c15180308dfb 0xac41cf46ff82a2)) (q (w 0xe2c19784368e03 0x19c00b80308e07 0x80421b470580d2 0x1c2620e84808e0f) (w 0xfd2385c10901dd 0xb8c1e9470d835e 0xd2c226845e8e1f 0x13408480e68e23))) (q (q (w 0x1c4e17282d481cf 0x121c2a783b70aa9 0xe2c38747158922 0x1c661a683648e2f) (w 0x3ec29f471b8a02 0x31c280471d8a02 0x58c371471f81ee 0x1c8e1a583648e43)) (q (w 0x4f2392c6210a7d 0xd2c22f47278286 0x1cae1a883648e53 0xfec20587110aa9) (w 0x1cb603886d68e23 0xd342aa82470a01 0xd2c378872f8696 0x4e410381ea8de3))))) (q (q (q (q (w 0x1bc61a286f08e63 0x1202256c4ad04ed 0x18142a74733889e 0x153c1c583828e6b) (w 0x15c07843838a96 0x1ce622684808e6f 0xfca39dc34b06c5 0x1c461d487110742)) (q (w 0x152a39ec1630c49 0x3cc1b247358e6a 0x1d0607980ec8e7f 0x8e611c80c30431) (w 0x1d0e18e8025063d 0x1c423a2c10106c9 0xa5418e47118e2a 0xfec22f47158e86))) (q (q (w 0x155424283f30e87 0xee42a783a90742 0xeec2aa834b089a 0x15242a187110516) (w 0xf5e17183d68773 0x1b44388c32506c5 0xc941b247478a92 0x1d2e011813c8e93)) (q (w 0x1d2a3a6c1e503ce 0x1d2e0f281e70252 0x1d1a3a7c4850e1d 0x1d1e2a7849107de) (w 0xfd23a1c4910e85 0xb8c3a183a10e8e 0xee41d483cd0a8a 0x1554226834b0a9e)))) (q (q (q (w 0xc1c36847438776 0x15243a1828b0606 0x15123a1c3b90a86 0xeec2aa83cd0e9e) (w 0x1d0c2a9838b0752 0x1c3a3a1c54b0a9e 0xbe4145470f8922 0xee42a185490e86)) (q (w 0xd2c19f43b98792 0x1d1e17183628e87 0x1d3e20481a907e9 0xd8a3a8c0c10681) (w 0x15542038469068a 0x1c5419283b90e76 0x153c2a282e30a86 0xd2c1b34753879a))) (q (q (w 0x150c28d86888eab 0x140407b83648eaf 0x1d66374834506aa 0x79a3adc4250901) (w 0x5241ca475d887a 0x153c24887528ebf 0x1d863af81ea8ea7 0xc74191809d0675)) (q (w 0x9de25582768ec7 0xd2c171848b06c5 0xf342a28715064a 0x1d4c2a9854f0a86) (w 0xfe40e484188957 0xd1434e476587e6 0x181624583630c0a 0x151438a82e3064a))))))) (q (q (q (q (q (q (w 0x154c2a183b9079a 0x15542a5854f0ea6 0x3d412f44ab8956 0x107424584308d3b) (w 0x5ac1d947538716 0xf64195832702d7 0x151c2a0860507a6 0xece2aa838b0916)) (q (w 0xcbc18f809109c1 0x14400a4605864a 0x31c34480ef018a 0x40c31b85010986) (w 0x150c28d80f301f6 0x12ae1e484aa8a37 0x1a2622c80c30685 0xf4a3b3c4950a7d))) (q (q (w 0x20c1894769875e 0xc4e14683828107 0xd141a584690aa9 0x3ac01b80ee8ed7) (w 0x1dbe02d80f08edb 0x154a3b8c2010df1 0xa3416b47358e6a 0x1dd60fa82628ee7)) (q (w 0xdba037c06f038d 0x46c0dc41c7823a 0xdbe1bf84148373 0xbf20dbc11b036d) (w 0x4640b242fd84e6 0x59e08c816682cb 0x104a14ac26f0529 0x46c0da441386fe)))) (q (q (q (w 0x10561bf862a836b 0x5a220cc37f0831 0x9c415b41698232 0xf1e1be83c6856f) (w 0xe5a1cac37b0729 0x46c317439786f6 0x18be02b86ac8c57 0x1bda351c37f0d45)) (q (w 0xc4423246ad86fe 0x10161bb840488cb 0x100a1c6c3730719 0xdd41da440386ee) (w 0x45608a836c876b 0x1cc21b6c48d07c5 0x94431440998132 0xd76248835c87c7))) (q (q (w 0x1bd210dc44f0435 0xddc0d24629889a 0x1bd6226833e834b 0x1c5a37bc49506c9) (w 0x123438147178922 0x1cc624786228e07 0x47a24fc49f023d 0x12bc13b411f8946)) (q (w 0x45e08b801484ef 0x52092c1250029 0x46400a411d823a 0x46e08d80148233) (w 0x52091c1230029 0x14cc00a44a38a52 0x14a62978014895f 0x5227fc4ff0029))))) (q (q (q (q (w 0x14ac00a452f8a6e 0x5626080148a57 0x4ca003c0070265 0x44099400d801a) (w 0x4ce29281328023 0x4561b8826d0229 0x1ab21b8c275038d 0xdfc23244c1860e)) (q (w 0x47613a811c88cb 0x128a099c5a10265 0x16c425744a38b4a 0x14962d68528895f) (w 0x14ba27fc50909fd 0x16a429545098b6a 0x5626580148a53 0x183a1f1c48907c5))) (q (q (w 0x96410d452b883e 0x44e08981a48437 0x1c0a0d2c4870e45 0x1c242a9452f883a) (w 0x14de0f0862a8a67 0x7b200cc0190279 0x1c08d45a1803e 0x1154240460f801a)) (q (w 0x1c0e06185008d5b 0x1c9a391c2b1067d 0x1c9e0f381e5014a 0x1b5a3bbc03b02cd) (w 0x1aba3bcc00500ea 0x18e23bdc00b00f2 0xc14377477d846e 0xfd418383f88ddf)))) (q (q (q (w 0x11b40bc83c68eff 0x1e0e06482288f03 0x19d23c2c03902cd 0x1e1e0068011000e) (w 0x3423c4c2f707ed 0x27c0f3478b800a 0x18423c7c1b10f1b 0x112c2404611833e)) (q (w 0x6bc34686e28f23 0x1e4e1d483d28d1b 0x1e56052809f0ce9 0x1bca3cbc24708d9) (w 0x144077479988a2 0x1e761fe87528f37 0x98a3cfc36b0735 0xebc32047a183de))) (q (q (w 0x114424043af8762 0x19063c084688763 0xbf43bcc07b0ef1 0x1e8e01083228f03) (w 0x1bda3c3c5490f0d 0x10742a547a581f6 0x1ea617b87228f4f 0x1eae1a2872f08dd)) (q (w 0xc7a3d6c7470a9d 0xd5414547af812e 0xbdc19f47b186a6 0x102c17c80828f67) (w 0x12de24e84b68107 0x1382373c30b0dcd 0x146c27047b58202 0xc7403a82fc8a37)))))) (q (q (q (q (q (w 0x40428d47b78642 0x1ee604b83208a37 0x1e9e2a987a70901 0x6fe21b81bf0809) (w 0x101620582f907e5 0xc820dfc1bf0861 0x10341fa47bb813a 0x5aa0d4c1a90f7b)) (q (w 0xe2c1e983d9057e 0xafe24e84b282d7 0xda2037c06f0179 0x9140b344b385c6) (w 0x10543a547bf845a 0x1894116474b8832 0xd8c1a3816a8c4b 0xcbc3d784e08f83))) (q (q (w 0x153c17187c1064a 0x12ac14b83c90a96 0x15442a685410a8e 0x14f43d583628f87) (w 0xb8c226855508b2 0x25c18983208f57 0x9dc27084b1022a 0xc941958327065e)) (q (w 0xee414582b90f56 0x15042a385490a86 0x1f0c1e4854f05f2 0x113422a854d0aa6) (w 0xc4e3d384510aa2 0xcbc27083250f71 0xe9c01e822c8f57 0x11a40b183ed07de)))) (q (q (q (w 0xa4438b86750752 0xa5c2a587c10f56 0xf242a782e30626 0x15042a387c305f6) (w 0x154422c853d0aa6 0x1534226855508a2 0xeca14bc7a708aa 0xbe42a5828b0572)) (q (w 0x15242a184ab0772 0x153c2a8854d0aa6 0x58c065822a8627 0xbec30c86750767) (w 0xc94197831d09c2 0xa041ac824706c6 0x15242a1831304fe 0x15341e483450aa6))) (q (q (w 0xe0a189c5510aaa 0xae413b84b1022a 0x1eb4145832b064e 0x15242a184ab05f2) (w 0x15342a985410a8e 0x456228855108aa 0x18121c1c2470765 0x1eb41c1867505f6)) (q (w 0x9fc140829106b2 0xb8c189828d022a 0x14f42a983c90a9e 0x1534226855508b2) (w 0x1e9c228855108aa 0x1f208ac297068a 0x1dc0f3429780fe 0xe0e03d877a8627))))) (q (q (q (q (w 0xebc0ff819504b9 0x118c230840107fe 0x67c17b83e88773 0x18160d781e48963) (w 0xd9a16ac2b105a9 0x3fc261471785c6 0x3b43ab84e1009a 0x18de07980eb0c6e)) (q (w 0x12023bdc2910641 0x11a23d3c54b0842 0x70c0dc47ab877e 0x1dca3e0c1ed03d6) (w 0x1dce0788321008a 0x1f0e19a83310515 0x105e140838f082d 0x110a3e2c1cb0f0d))) (q (q (w 0x11ba3e3c411040a 0x11b23e4c3bd048a 0x6da3e5c4110482 0x1f36113822b00ee) (w 0x11123e7c1ad03d9 0x82422347d1840a 0x1ed63da853e8fa7 0x1e1a369c2e30da5)) (q (w 0x1bda3eac2490496 0x11443d347d7864a 0xf243b047a78aa2 0x152c212853b062e) (w 0xaa4255843f0a92 0x1d763ae83f48fb3 0xd2c19283c90f59 0x12ac150831c8f5b)))) (q (q (q (w 0x1f4620487d08fb7 0xd9a3eec47b067d 0xbdc1a080c10c6e 0xf242a782e30fb6) (w 0x15541a587ad08f6 0x58411347df8f4e 0x8dc29e87e1835e 0x14fc3c38461045e)) (q (w 0x10942a547e38412 0xfec20487e30a76 0x1f7c23d8441088e 0x1eb43d381150696) (w 0x1c0c1a047ad8aaa 0xbdc12283550a7a 0x1e1c374846b0ed6 0x1f1c10483bb0956))) (q (q (w 0x109429d87c3066a 0x150c3ec84430a96 0x12ae203847b0a92 0x1b4417c827f06b1) (w 0x11ac1e4824b0fb6 0x1f443c383bd0dd2 0x12ac0a984410a92 0x152c212853b080e)) (q (w 0x12ae08a87a70f5a 0x71c381c7b307e5 0x11ec3d387ad8a86 0x15341a584390562) (w 0x40437b47c7822a 0xd2c38187a68fb3 0xf0c0cc83de8fb7 0x66c36383de8787)))))))) (q (q (q (q (q (q (q (w 0xb9426183c30f0e 0x153c23d873b05c2 0xfec204834b0e8e 0x1f0c23d87a70fb6) (w 0xc9408a85430a92 0x15342a181c70562 0xf0e25585550f8e 0xd3423687d50a01)) (q (w 0xbdc3ee46c7868a 0x1dac1df83ce8f8f 0x150c0e383f30f8e 0x1f0c2a682b105a2) (w 0x45420385490a86 0xf0e25583c30f4e 0x1c523b5c17908d9 0xd2c3e382d10a86))) (q (q (w 0x454369854f071e 0x1b4e1c4854d0562 0x8dc29e87b3092d 0x71c29d853f08c2) (w 0x11041fd854b084a 0x11ec08a87a70a86 0x1b4c1a5854d0562 0x1f5438e46d38aaa)) (q (w 0x1c743c9846a8e3b 0x1eb23c9c2e306ce 0x101c2a682b108f6 0x1b1c08a87a70da6) (w 0xf0c369840702a6 0xf0e25581150f4e 0x1ce2255c1af0451 0x1382369c5550786)))) (q (q (q (w 0x1f0c19c83bb0eb2 0x45419285490a86 0x1ab23acc7a70da6 0x1d641e1c54d0786) (w 0x1e1c10687b48eb3 0x11ac12383588f5b 0x1e4a3dac4070dd2 0x101c220838902a6)) (q (w 0x45436987a70eb2 0x1f1e1e0846a8f27 0x1e4c2a783c90785 0x11b40bc87c48787) (w 0x11141e183450dd2 0x1d64369840702a6 0x3b208ac1150f4e 0x15121e1c055020e))) (q (q (w 0xe52369c115079a 0x1d5c077414f829e 0x18dc261871f00aa 0x1b4231bc0f301fe) (w 0xa2a38fc281081e 0x13c33a4757860e 0xef4235475980a6 0xbb407c83668f27)) (q (w 0x19361fe864c8f8b 0x12723edc28106b1 0x100a0c9c193032a 0x4f20cac2770972) (w 0x7ac05f8293005a 0x3cc105809d0642 0xb631b84e10672 0x152c016875b0a75))))) (q (q (q (q (w 0x153422581150a8a 0xd941b182ed0986 0x154c2a785550da6 0x1d640bd8062805b) (w 0x1c7415682fb08d6 0x54c36883f30f5a 0xce40e384450882 0xb8417684e10986)) (q (w 0xd941b180f30c6e 0x4542a285490a86 0xb436984070a9e 0x1532016c7a70aa6) (w 0x1e442a644038d5a 0x15141e684028c6f 0x100e2a5841d022a 0xbfc0ca402d805a))) (q (q (w 0x118c22f82e90382 0xbec051831e832b 0xbfe28d853e8383 0xbfc1b382990329) (w 0x11ec1e6854d0756 0x153c1f085410a8e 0x6543698636832b 0x1e9c08a85450aaa)) (q (w 0x7841904195805a 0x109415083f50a76 0x150c2a586d1038e 0x101c22084450a92) (w 0xb419287a7032a 0x153435686d30aa6 0x1512016c4030da6 0xb601681150796)))) (q (q (q (w 0x6d20cac2fb063d 0x6cc11641e1838a 0xb41a585548533 0x100e18182fc85ff) (w 0x5ae1af832b02d5 0x6fe13b84b9037d 0x118e1fd84070e69 0x14fc21981fd0939)) (q (w 0x11a43ea83fb027e 0xf4c1d483ad08de 0x14642a7838b02d6 0x140417f845b068a) (w 0x152c256835f069a 0xd1c2a385410656 0x110a0b5c02d0692 0x54c10483170ec2))) (q (q (w 0x6d41e3827f0a66 0xfd4124824b05f6 0x11b436386f107e6 0x1e9c1a2854908d2) (w 0xb41a6850105fe 0x11542a58543038e 0x10740b5402d8a9a 0xbfc20384630aa6)) (q (w 0xf2c016854b0f4e 0xb608a8545079a 0x1ee208ac35d0985 0x27c075416b8c06) (w 0xb63b3802c838f 0x6e217fc1d30885 0xd1e0f281eb013e 0x19321afc09501dd)))))) (q (q (q (q (q (w 0x15407743ad88f2 0x10041ff83ae87a7 0x8c03a8116875f 0x100605380f087ff) (w 0x159a219c2930641 0x31428f446388aa 0x12e61a886f6893b 0x15b228cc23d0a05)) (q (w 0x63c398451b8402 0x151e07b83688a67 0x12722a6c32f06b9 0x58c116449d818e) (w 0x126622584988c6f 0x97a363c18f04c1 0x127a0fec1fd0476 0x1e9211dc1890316))) (q (q (w 0x7ec12f46d3869a 0x62c08f42318462 0xd341a0411f8312 0xc3418183f28de3) (w 0x1cd6123822a8e3b 0x1d66081818d0ef9 0x147a3b0c24908d9 0x12023b3c0cf019a)) (q (w 0x6cc114479184b2 0x55415687048f4f 0x10241fa42ad80d2 0x8419044098356) (w 0x30c10d470581de 0x1ee615883428f5b 0xb7a1cec15d0739 0x6da029c29300a6)))) (q (q (q (w 0xffc19047d58392 0x7408d43ff863a 0x5741cf47dd80e6 0x1f7e2018320873f) (w 0x6d23f1c0730235 0x1f961fc83f30392 0xc7c3f3c29f0529 0xbec14b47e98646)) (q (w 0x1b0c1818320852f 0x28407542938526 0x1fb605084de8fd7 0x4a40a281b903cd) (w 0xd623f7c7c1027a 0x1fc6236846b0592 0x17523f9c3f50442 0x63c3ba47f58cf2))) (q (q (w 0xaa415083208fef 0x85e0ae82168ff3 0xc8c18f80210fcd 0x1ff621f83de8ff7) (w 0x1ffe3f7801f0f81 0x1f8a3dfc7bf0451 0x7960f581e5014a 0xf9a400c0c701d9)) (q (w 0x101c386480386d6 0xe9c10f81b4900b 0x11a423582c1038a 0x9cc3e1421f8776) (w 0xfcc03d821f100f 0x6d2404c40707ea 0x2024098837d0f6a 0xfcc03d821f0e3a))))) (q (q (q (q (w 0x11aa10fc40707ea 0xdec30783bd048a 0x54c220862b0386 0x9cc03d821f088a) (w 0x87e20383f507e6 0x141c37682e30a8d 0x6942e3454789ce 0xbb417184cc9013)) (q (w 0xf62405c6ed07b2 0x65c0c0480d85ce 0x6140228400901f 0x203c2b485db026e) (w 0x29c0788051008a 0x89439e865d005a 0x4a40da827302ae 0xfcc03d82a9072a))) (q (q (w 0x6942f7480f87ea 0x204e404870f1023 0x204a06fc0df049d 0xb2416680df01e6) (w 0x1244259424f8752 0x202640488111027 0xb1406f80f3064a 0x21412783a70582)) (q (w 0xc9410f822b0672 0x4a40da81270712 0xf341fa807b072a 0x9cc38e82a90516) (w 0x2022042c37b07e6 0x37e1e68325043e 0x93e2ca85470ca9 0x1ac4405810309a5)))) (q (q (q (w 0xc940648051049e 0xc5c07780370236 0x6d4139821f0672 0xfd41f9807b0252) (w 0xf341c480df01e6 0xaa44078395010a 0x197434d802c810b 0x32407540df884a)) (q (w 0x3cc1a5834d0a2e 0x1244171836306d2 0x18ac2af8569049f 0x16f412785da8a8f) (w 0xc5c1e6854701be 0x21422181ef0c56 0xfcc03d819f043e 0x110a042c32507ea))) (q (q (w 0xf2404240df8296 0x1fe404b820e810b 0x11140e183c90da2 0x11041bd83f502a6) (w 0x1c2904085810a 0x93e0088579001a 0xbf22a3c0cf0455 0xc441b7469b860a)) (q (w 0x44291480988d6 0x202e2c78007001a 0x10561fa877f0829 0x185c2b8480f8b2e) (w 0x20461a883ac8c2f 0x3c240ac20b0cb9 0x1b2240bc08d019a 0xdac38046c98716))))))) (q (q (q (q (q (q (w 0x165c1fe88029033 0x206e04a81ec9007 0x200a40ec2e506cd 0x14fc12c85710dc2) (w 0x1b841f485969007 0x200a1f4c47f08fa 0x3ba401c47f08fa 0x20863d7881f816e)) (q (w 0x208e04a83e905ee 0x25410588030b31 0x164432e881b033e 0x116c0ef84149007) (w 0x206e1fe8597084e 0x206c10881c30829 0xdc422d83fd0b2e 0x109c40181450732))) (q (q (w 0x11fc23e83e49037 0x1af43f387ae904b 0xdac41282f70646 0x109c40782d10b22) (w 0x200c32e81df012a 0x116c1cc83711036 0x203e05b87ae8fcf 0x4f240dc6970279)) (q (w 0x1d440784825803e 0x141c17b834f104a 0x162c40d8105101e 0x51404a847d0fce) (w 0x16623f3c8030cba 0x148a3f3c7e7102a 0x8a2401c0cd019e 0x1972407c22d02de)))) (q (q (q (w 0x67c411481b812a 0x1b842cb83fd03da 0x166429f82590ae2 0xc82411c65d0416) (w 0x9c413c0ef016e 0x208c0ef822d1006 0x81c101880b02c2 0x197429f82590ae2)) (q (w 0x8b2411c7e70b26 0x20a60ef801f1006 0xfa401082f70645 0xfa60f6819f1006) (w 0x90c283822f1021 0x165c1fe83e90456 0x20a410585990dc2 0x1f9c2c981611046))) (q (q (w 0x197410382031016 0x206c29f82590ae2 0x1f9e0e5822687d3 0x9141de88090f91) (w 0x5841228227035e 0x82c10385711016 0x14fc32e82590406 0x1e6a3e4c3e90b36)) (q (w 0x9143e648098212 0x206e0d6865c8f9b 0x5cc355c6ab06dd 0x82c103880b0c62) (w 0x8ac114881b036e 0x1eba40dc3e90b36 0x1eba411c4c10d46 0x1a6c1e283590616))))) (q (q (q (q (w 0x202c411846d08d6 0x166c0db820b040e 0x18c40b341b787d2 0x11bc0b98166878b) (w 0xdba318c3c50622 0x89c1e28631102a 0x33c06680c9036e 0x1f241f4859b1036)) (q (w 0x89c06783c4836f 0x6dc0e181cf0452 0x6de3e483e90b36 0x91440582070cb9) (w 0xfa42cd81b70396 0x1a3401c80f0836f 0x19721e2c65d012a 0x6dc3e483c50dc6))) (q (q (w 0x9c00f8826878b 0x200c049865d0dc2 0x11a20dbc1b7078a 0x6dc30b43c58ed6) (w 0x6dc0d68620836f 0x5841c143e983da 0x203c3c34631845a 0x80c0db82550c42)) (q (w 0xfa61f481df040e 0x18bc2a282e50ee5 0x2dc07581090986 0x6dc12a83e901d6) (w 0xfa60db860701e2 0x6dc1f480950c0d 0x181e0e187e687d3 0x104a3b5c2f70681)))) (q (q (q (w 0xbb42e044138d56 0xd3428b46ab85ca 0x1dac3fd47c98696 0x30423e8059069a) (w 0x33c33a865d012a 0x18840648501019a 0x1dae0db825507d2 0xbdc3f3c0951041)) (q (w 0x1dac1a683410cba 0x11f431080c90a02 0xfa406081b704aa 0xfa612a8786836f) (w 0x9c00f881f07fd 0x334112811903da 0x1dae04a865b0076 0x14123c3c52f0b29))) (q (q (w 0x2a436b480f8e32 0x141c23e86f0902b 0x185e31086169037 0x13842a5852f0a9d) (w 0x95c2ac46218aa6 0x1faa12bc61b0ae2 0xbec3f4461b818a 0x1fae06687ea9043)) (q (w 0x208e35e80270fbd 0x202a413c0a90cb1 0x1cbc1a043e987d2 0x1bc4283482988fa) (w 0x1af417b882904aa 0x33c06680c90cb2 0x77c11682270182 0x1974054861708fa)))))) (q (q (q (q (q (w 0xfa4121810c83bf 0x20a632e81b70412 0x15542a8872f0759 0x19321d6c22f0aa6) (w 0x18d42cb85990696 0x43412383ad04aa 0x8bc10a81b708f2 0x8432c804d1052)) (q (w 0x1b8417e83030642 0x3c407581c30f9e 0x2a40f686170442 0x14432c43ad8cba) (w 0xa5231ac0a9009a 0xa7c010865900ae 0x3c41d6831f0646 0x7b430b87cf0442))) (q (q (w 0x1fea1d6c65d0152 0x193602c80210fbe 0x1c6a38cc7190a0d 0x95438c471b88f2) (w 0x11e418f83250e36 0x95437885008e33 0x32438c82f71036 0x3bc31380f30182)) (q (w 0x1974054861708fa 0x3ac070810c8e33 0x8432c80cf0066 0xc0c18483050642) (w 0xce17e86350152 0xc8c01085470cb1 0x1f3c1d687190066 0x6dc30b81df0dc2)))) (q (q (q (w 0x1962019c65d0152 0x7b2070c0390042 0x33c11286590d7a 0x2a419180e10c4e) (w 0x3c40a2882483bf 0x2a40ef80cd0f9e 0x18c434583e883bf 0x1f3c0a2865d035a)) (q (w 0xcc0ef80a9019a 0xbf21d6c6170cba 0xc8400f83030dc2 0x3c401c80e10cb2) (w 0x197401981df0152 0xfd2070c3ad0c2e 0x4b40e78167074a 0xdc2318c1b70426))) (q (q (w 0x8143ae83e902c2 0xc8418182fd0c62 0x19640f68145004e 0xeb407080cf044a) (w 0x1974054803303be 0x8407840338c2e 0x77e3f1876e81c3 0x8aa070c0a701c1)) (q (w 0xeb606780ed0072 0x8a2318c3c906e1 0x11aa38cc0ed0fba 0xdac2b2471b880e) (w 0xeb61d687188e5f 0x89a1e3c2c9078d 0xbb43aa47198482 0x1e261fd87888eab))))) (q (q (q (q (w 0xf1e23583c708d9 0xc443d882c706b1 0x1114154875e8fbb 0x63c36647df8886) (w 0x209624a82629037 0x1f7623587dd08dd 0x11aa1cbc39707bd 0x1dd2414c4110482)) (q (w 0xbd41454775892a 0x1edc002829485eb 0x4043ba47b785fa 0x20ae08b81e48eeb) (w 0x7241f7807b0371 0x20be15885e8905b 0x20c618e82a10e29 0x1d62419c37107f1))) (q (q (w 0x33432c4759890e 0x20d60548627019e 0x20de2b482e30abd 0x98241cc49107b1) (w 0x147a41dc23501f6 0x1a6a41ec08d0126 0xdec3af469b80f2 0x20f604a883c8ebf)) (q (w 0x1ad23bec4890ef9 0x4430746b5890a 0x126624284988c1f 0x20a404c0931011) (w 0x113411c40838666 0x105e14184168473 0x8c20fec48303f9 0x124438b423184a2)))) (q (q (q (w 0xe7622b839c8e2f 0x186240dc48b1035 0x19dc3b246198012 0x1c7e144871e8ecb) (w 0x1f7a3fbc2530fed 0x3ec25c47df8cf2 0x20fe00e87fa8973 0x1202379c4830de5)) (q (w 0x122423048418922 0xebe1ba83ae9087 0xda2422c2550301 0x94c3ba4847891a) (w 0x212612a84ba8eeb 0x183a3c8c4590f21 0xd4c041460f8266 0x1fde24987f68107))) (q (q (w 0x1dc2379c4490de5 0x124c42447718202 0x93e2bc824e9093 0x10663bf841907e9) (w 0x1e2a3d1c01d0f45 0x7140f3478b8006 0x213603b81b89097 0x213e0dc80050279)) (q (w 0x7aa428c2950641 0x3140e34853803a 0x79c0e4884c90ab 0x3dc283484d81e2) (w 0x216604f811890af 0x216e2f0838b0be9 0x217604f8313038d 0xe3242fc09501d5))))))))) (q (q (q (q (q (q (q (q (w 0x94429f42bf857e 0x7240f3425184b2 0xe2c2f842598886 0x934236438d8bba) (w 0xc4e04f831290c3 0x79a32dc0a90cb5 0xc1c18f48638066 0x219e038822890cb)) (q (w 0x79a3bbc7770451 0x20442aa4869813a 0x6bc20a48118a02 0x21b617b875090d7) (w 0x472437c3c108dd 0xde4003800d0022 0x21ce0d3860e90e3 0x21d62f783fd0bd5))) (q (q (w 0x79a3e2c4790f89 0x18160d786050046 0x8c09c887303cd 0x130434d846c8047) (w 0x214e00f885290ef 0x203243cc0710459 0x1e24230480d8322 0x82443847898682)) (q (w 0x904114487b840a 0x1fb605387ec90fb 0x21fe04f80a509bd 0xfda1dcc4830771) (w 0x1c29448818706 0x220e2e58011001a 0x221600880070231 0x4400680070a4d)))) (q (q (q (w 0x1c9401648878b76 0x187e128861e8e4b 0x110a1cec36b0739 0x4dc0d14889880e) (w 0x1f1a445c25b084a 0x10942ee47c78876 0x223e2468480911b 0x12f2448c34d09fd)) (q (w 0x68a449c0f901ee 0x128a0d1c2510846 0x17240068011000e 0x8661288218912b) (w 0x46244bc15702fd 0x110204dc0910136 0x165244cc37f06f6 0x67244dc6b3032e))) (q (q (w 0x123c2f6489d8296 0x5340ce489f8926 0xfda0a6c06700c6 0x4b4362419d835e) (w 0xd0e22c83428d8b 0x3aa450c36108c1 0x228e06483ad875a 0x5fa174c2e90ed1)) (q (w 0xf841a3415982b2 0x229606483c28ed3 0x97a453c0c70dbd 0x11ec230442b8856) (w 0x94412f442b8856 0x22ae12884809153 0x210a456c2b10735 0x12143aa48af8696))))) (q (q (q (q (w 0x94424284808eab 0x1b961a286e49163 0x1822459c49504c1 0x124c13148b584a2) (w 0x20ee24a883a916f 0x1df245cc40708d9 0x75c0bf48bb831e 0x6d20bfc25107c6)) (q (w 0xbcc17a41d780f6 0xbd624a863885e7 0xf8e0e781cb08d5 0x14e444482a9029d) (w 0x22e415487b0829f 0xf1a31cc5391112 0x22f60968411038a 0xf621dac4b70769))) (q (q (w 0xe040c144b78716 0x23060258844917f 0x14aa461c1a50b35 0x11343c448c5833e) (w 0x231e19281a48f13 0x178a464c7170ad1 0xfc404248cb8e2e 0x11442f9408587de)) (q (w 0x133417184d2919b 0x113446646ab8d56 0x1f161a887c4919b 0x146e27d851b09c5) (w 0x7e627d81f909cd 0x1386273825509c1 0x221227dc4b90a25 0x1792099c133001a)))) (q (q (q (w 0x1204442c45108aa 0x22141d984ae919f 0x66c30743b388a2 0xec42f8419b8332) (w 0x234e0fb84ba91a3 0x61246ac6770ba5 0x1ddc11348d7808a 0xf5e0c783d68eef)) (q (w 0x17aa46cc6ab06d1 0x11542df48db8762 0x237e1a2874891bb 0x1312460c18d1181) (w 0x97c0c684d703ee 0x12c26448e184c2 0xd6432148e38b16 0x19d412a852291cb))) (q (q (w 0x23a61a584d891cf 0x47a475c7170b29 0x1d642b748ed84ee 0x92c43748ef898a) (w 0xddc1b9843090df 0x140c20f851486ef 0x23c61a685128863 0x36006887310f9)) (q (w 0x5f2422c1571089 0x1ccc2bf417d845e 0x2e2479c5ef10fb 0x51c0f548f58102) (w 0x1a4e34985e691ef 0xa5247cc3910c65 0x106c2e148fb8006 0x23fe12287e091fb)))))) (q (q (q (q (q (w 0x24061de824b0e35 0x1202469c48f11a5 0x4dc29549038cd6 0x3ec08184be920b) (w 0x113422a85e8920f 0x242e22a85e29213 0x243600780130945 0x1712487c44d0bdd)) (q (w 0x1f5a488c55f03ee 0x954459491381f6 0x245e0678116922b 0x142a48cc0c701cd) (w 0x51c00c491b81f6 0xfd403d862a8033 0x23dc05f491d87e6 0x247e122860e91ef))) (q (q (w 0x141a490c6170901 0x114c2b84923869a 0x249e0b68132924b 0x159621184210ac9) (w 0x22362b2888d0ad5 0x179a494c61d0901 0x11542ec492b88aa 0x74e0e983f4925b)) (q (w 0x17602f805d059d 0x17e24884870bdd 0x1be04e806f10d1 0x18ea167c4210bb1) (w 0x113c2f9448788b2 0x11242c0463b88a6 0x1ba31dc63b0b0a 0x4042ca406f8502)))) (q (q (q (w 0x11642c0492f89ee 0x1164272493188a2 0x138c21284f29267 0x24de22884f8926b) (w 0x120249cc4590aad 0xcbc2e24937926e 0x11543dc493b89da 0x24f619785828f73)) (q (w 0xb9426b832f0979 0xb961b283671276 0x224c26d80ff097d 0x224e0d78782897f) (w 0x24ee27e832f0be9 0x171a49ec93d09c9 0x1c5a1a8c50b06a2 0x324115493f8f92))) (q (q (w 0x250e30786629283 0xa6424b83a50d19 0x1a36005877900e2 0x178e2f184570afd) (w 0x6fa4a2c3c90cd9 0x1d4c17582bd0602 0xaf600e86e0837f 0x1ad2180c2ed0d69)) (q (w 0x1c5a4a3c2ed0322 0x20b422149498696 0x15ec20e85829297 0x1bfc1558320929b) (w 0xa1419d46ff8062 0x106c20e85dc929f 0x254e21085f092a3 0x25562f786f30bd5))))) (q (q (q (q (w 0x255e2c2815d0bd1 0x1de43e080270fdd 0x25444a985de92b3 0x25564aa85ec92a7) (w 0x17b24adc9530901 0x23f42e2495d8836 0x257e21085da91fb 0x25862de84210b85)) (q (w 0x101c29c831707e5 0x259622c857692c7 0xc7c191829f0675 0x1a8c432836e853f) (w 0x1a8e20e884086df 0x107442381bf06c9 0x6441ec41bf8716 0x4f2423c38b05da))) (q (q (w 0x213c1a34865804e 0x1bc14a484f8e9a 0x259e20e85c880df 0xc42980d10c4d) (w 0x1e3c05481eb027a 0x1926063864892d3 0x3bc06388531055 0x294415496b81d6)) (q (w 0x1e6a3c7c78f12d6 0x2a4077496b814a 0x1b5a4b7c63512db 0x10742f349718362) (w 0x19c153803092e7 0x31c075403180c2 0x135c02585c4854f 0x218e054886292eb)))) (q (q (q (w 0x21fa3f6c0970fd9 0x94410e487f812a 0x8e61288238843b 0x1c02453c107114d) (w 0x81412c470188aa 0x219e039886684b3 0xba225dc4930975 0x122c36642e9890a)) (q (w 0xe1612a83848d9b 0x211a10bc457042d 0x72c42548478916 0xafe1b982be9097) (w 0x22aa1b9c1b31101 0xecc498445788ae 0x1a9612d86a48767 0xed2440c25b11a5))) (q (q (w 0x95412e437586ea 0xed620e843684bb 0x85a215c4770855 0x124c1eb421784a2) (w 0x20ee128883a87af 0x2162215c47f0855 0x208c41a4859814a 0x1bc2411c0a901ca)) (q (w 0x50c42746f18186 0x12c3894347868e 0x135c20e84ce8e27 0x21744298658909f) (w 0x2a407580ef006e 0x25de22c84c691a7 0x20324bcc27307e5 0x29434b48bf917e))))))) (q (q (q (q (q (q (w 0x10dc379885a92f7 0x161424c857c8de7 0x10dc379838c90b7 0x1544408802c871b) (w 0xe361c689548de7 0x160a408c1bf0bc1 0x9f43b14437886e 0x1534263476384de)) (q (w 0x1db4068454d89ca 0x11642bd495581d6 0x20361c5880c92fb 0x160a4bfc4530afd) (w 0x12c0c0498188a6 0x1e360d6878c9307 0x1d8a4c2c03311a5 0xed213cc27904e6))) (q (q (w 0x1b2427c43b58716 0xcbc2fd893b0bfe 0x10da364c953071a 0xc3414f44378716) (w 0x7040d880a307ee 0x804424430d85f6 0x148c29284df0ec7 0x16541ae84c8930f)) (q (w 0x804310498984aa 0x188627089890a7e 0x262e2cd872b0a0d 0x262c12a86730de5) (w 0x1322339c621114e 0x3fc08080ed009a 0x1384067867301e6 0x51c09e467391ce)))) (q (q (q (w 0x166c3ce8596828f 0x262e07f84c88de7 0x4f411481290d6d 0x3340e381e3020e) (w 0x139a0f1c1ad013e 0x1ade27b84fd1176 0x1bce2c886f30b29 0x13f4279879d09f1)) (q (w 0x1e76379820109ee 0x13921c6c617071a 0x1b824c6c5710202 0x14ba4c7c1af0c1a) (w 0x15fc2bd84e50402 0x2042297c2510ae2 0x23cc1bb81a50b6e 0x1dc21bbc52f07c2))) (q (q (w 0x41c0e34811846e 0x218c0d6867291e7 0x1b22339c4e1065e 0x28c36b479d8f3a) (w 0x112437d4991835a 0x24ec2ff84f909ce 0x19cc4a9879d065e 0x11240d788148893)) (q (w 0x141408389848893 0x24f44c6854d0e56 0x153612885850afe 0x139c35b82371141) (w 0xcbc49e893b085a 0x254c1c687250d92 0x11241bb854d0c76 0x164440884f286ef))))) (q (q (q (q (w 0xddc4a6841d0bc2 0x19621bbc4490a5e 0x3cc36c80a90eda 0x7f40c9437786ee) (w 0xee425683610efa 0x139c227823705d2 0x17f427784dd09d2 0xcac49e893b0bfe)) (q (w 0x14bc1bb832f064e 0x1f142a741938892 0x262426185010aaa 0x3ac07381fd820a) (w 0x78c0fe40e7819e 0x6dc07388e7094e 0xdc47340e7812a 0x3cc25380ef01d6))) (q (q (w 0x39e0c9809501ce 0x41404383090f5d 0x4f40a388f7017a 0x19ec0f381eb034e) (w 0x2f604a8325036e 0x6de2ca82550a9d 0x2f60c980bd01cd 0x39e33d86d50f9d)) (q (w 0x78e46689530df5 0x1bca073c08f01cd 0x134a0f1c0bd03c6 0x3ec0818511114e) (w 0x78c29285ef034a 0x78e379819301ce 0x8a20fec109094d 0x12c436b42e98d52)))) (q (q (q (w 0xff4184c09d063e 0xc9437d859b0b2e 0xcae04e8658864f 0x17aa193c953064d) (w 0x233419388750612 0xc9405e89530326 0x2544c740bd83c6 0x1a8a05ec193017a)) (q (w 0x16442cd8571089e 0x107445d85e083c7 0xc260f186fb129a 0x1b341ec82eb075d) (w 0xe2c2fb810f0ea6 0x1b6445384a2821f 0xd7a175c50d099e 0x171c26c832780aa))) (q (q (w 0xf640ff82e3021e 0xbac20e838b0c5a 0xc2407980fb0206 0x121c39281e3031e) (w 0x43e0c980bd0c2e 0x17bc2ed841d10f9 0x43e05e8617021e 0x64e24387090b21)) (q (w 0x25342148237115d 0x17820f1c4870df6 0x64c37d81e3083a 0x2f40878617090e) (w 0x176c20e8628821f 0x2f430b810f0bde 0x6b430687ce817b 0x3c402688e7021f)))))) (q (q (q (q (q (w 0x64e40186210152 0x3b4264804d11cd 0x64c07980ff0db2 0x26220c9c4e11006) (w 0x64c42f80f30212 0x1ba0c9c8030a7e 0x7ac0828057028e 0xc8401989850cb2)) (q (w 0x139c073809d106a 0x1be0c98325065e 0xe2c23f870709c1 0x64e03782550a96) (w 0x42447380cf10bd 0x40c08a41e383fa 0x9540c981e30986 0xd34280411580de))) (q (q (w 0x195c07981050e2e 0x27441a89850cb2 0x45419784e101ce 0x218a037c06f04aa) (w 0x9140064115835e 0x1bc30b41938456 0x10741d8406f836e 0x16342c3845b037e)) (q (w 0x6de2c884e7065e 0x141c40182470759 0x139c0db80f301ee 0x211c26441b78b12) (w 0x1644401885f0212 0x57c00641e3805a 0x78c0db400d8326 0x12f20afc06f017a)))) (q (q (q (w 0x134424835d0402 0x1bc01680a901e2 0x107449b419382be 0x78e3b184f2836f) (w 0x7fe40d83a908e1 0x64c4c381ad05d1 0x1bc016815f031e 0xbae3cc84f88327)) (q (w 0x261a184c7990bb9 0xb40c980cf019a 0x115437d419380de 0xcbc175872109ea) (w 0x1aa425a4361883a 0x63c1b0803b05d6 0x1cd408642eb865e 0x3c4075804d0072))) (q (q (w 0x264417584de86c3 0xb40c9832f0bf6 0x228a0c9c15f00de 0x136c27582eb848e) (w 0x64c07980fb0202 0x23620c9c15f017a 0x2114116432f80ae 0x8ac0b188ce86ef)) (q (w 0x6b408c438d8d52 0x1aa41d7c22b0452 0xfec1a281fe8763 0x1aa4016875306ca) (w 0x63c04a898f0612 0x1bc0af80bd005a 0x11442e143b98326 0x263c4a9838c87fb))))) (q (q (q (q (w 0xb40af818f013a 0xec21c6c19300de 0xe3404e86590026 0x1bc016815f031e) (w 0x13040ff438d8326 0x1b5c18f82210d36 0xb404e898f0612 0x2f41dc8325071a)) (q (w 0x7fe0c9815f00de 0x7fc079885f0325 0x33406484fe8327 0x3ec0c980cf0613) (w 0xd820afc15f03fe 0x236a0c9c0bd0152 0x64c04a81ff931e 0x57c2ed841d00de))) (q (q (w 0x1dc407384f68327 0x149400983af045e 0x57c2ca806f0326 0x149403881fe81cf) (w 0x107403780e7019e 0x6fa073c15f0bb6 0x212410084ef09d2 0x64e20e860882bf)) (q (w 0x6da0dfc5910ae2 0x21240af820107c2 0x6de304857a82bf 0x6dc0af86091279) (w 0x57c20e81e282bf 0x2f422d81bf02bf 0x274073806f005a 0x195440684c8836f)))) (q (q (q (w 0x65c01687310b22 0x3c402680570d56 0x116c0af41978016 0xf344b2415f805a) (w 0x1bec33683d905c6 0x78e1c5841d031e 0x65a0ffc41d0df5 0x12f20cbc1b700de)) (q (w 0x40c080885f0dbe 0x139a0dbc0f3037e 0x6dc0cb438d9316 0x6fa0cbc0e700de) (w 0x14820dbc0e700de 0x42c05c43b188b2 0x116440743b980fe 0x23c0f481470772))) (q (q (w 0x25dc49983b10362 0xd740f782011262 0xb40ff808f9092 0x24c40e083b0828f) (w 0x51e0ff8147064a 0x28c18681b1052d 0x7a62bd860912a2 0x1b4c4a883250381)) (q (w 0x11640f4850d0df6 0x39c0a3857b0946 0x51e03781b7032e 0x4040e3885f09bd) (w 0x65c0db814701e6 0x65e192831e828f 0x1ec4145817700b9 0xa3c0338063029a)))))))) (q (q (q (q (q (q (q (w 0x182c2de810b05be 0xda404182e105c6 0x14340af86fb12a2 0xd401e800f0da6) (w 0x6fc0ff85c9006e 0x39c05e806f028e 0x5740cf821c80bb 0xf342ec80838dae)) (q (w 0x14cc04e82e30b7a 0x7fc2bd805d0bf6 0x51c0df80c1005a 0x25f202ec06f01ce) (w 0x6fc016805d03c6 0x1cb202ec06f01ce 0x7fc25180bd80ee 0x1bc0738147037e))) (q (q (w 0x65c047410b80ba 0xb41d8807100f2 0x51c0df805d0216 0x136a02ec06f01ce) (w 0x3bc038c0c7012a 0x40407d80f3011f 0x1bc07381bf00ba 0x1432085c147006e)) (q (w 0x3ec38484a3018a 0x51c0df805d0216 0x23a085c06f01ce 0x1b641d8408f806e) (w 0x3ec080810b011e 0x51c0df805d01e6 0x64a02ec0e700de 0x176c073857f00de)))) (q (q (q (w 0x8041c2405d80ba 0x23e17c83f680df 0x137a073c0a30f9d 0x2b4109410b8656) (w 0x42c4158121024a 0x15c2085c279015b 0x114c2bb414788b2 0x57e22c857e829b)) (q (w 0xba20bbc2550df5 0x9540bb8953035e 0x64e2f68553031e 0x16642a982550901) (w 0x154c0c7883a836f 0x22fc2e241bf8b06 0x189c26b804500ae 0x16640c78255114e))) (q (q (w 0x14542ef8553036e 0x17b42cc8193037e 0x28c4b8419380ba 0x64c28481b712a6) (w 0x1c842f8419380ba 0x24ac22c84510b06 0x78e22c8582836f 0x64c0db85091322)) (q (w 0x6de067819380ba 0x166406381bf0a29 0x1742f68193036e 0x6dc05e8508836f) (w 0x14220c9c19300ba 0x14220dbc0cd019e 0x145426b8855114e 0x64c07980fb0206))))) (q (q (q (q (w 0x217a02ec05d0b32 0xc0c4284193820a 0x1fec0dfc2fd0502 0x189c0548057131e) (w 0x264408541e98016 0x1fa210ec1e903ff 0x195431341bf837e 0xa3e10e892084f3)) (q (w 0xd2c14bc2370855 0x133c0c6818085d3 0x143431388a7008a 0xf2c3f482f70de2) (w 0x5742c8805d0152 0xa3c4a6841d0bb2 0xa3e10e87250c2e 0x172181c0570c4d))) (q (q (w 0xa3e147830d8792 0x87610e861712b5 0xcae0d8877907f1 0xa3c1b8821d0216) (w 0x221210ec05d0792 0xf242c9428f8792 0x2743b884f48773 0x263c11783b90792)) (q (w 0x11f402e81af0452 0x251402e43b988aa 0x87402e828f0772 0xee608d87be843b) (w 0x1782151c2a30529 0x253420e8591052e 0x87406781fe852f 0x86e10d850683ff)))) (q (q (q (w 0x1fba1ecc0cf0215 0x87405e81ff0152 0x125c03c83d8817b 0x2f61b880bd043a) (w 0x2f430b866d0901 0x1764054808283ff 0x3040ff894d083a 0x2f43368725043a)) (q (w 0x40425e4083861a 0x3ec18440bd8206 0x13fa0ffc803019e 0x20642c5421d81f6) (w 0x1322184c5970b26 0xc36483850701f2 0xf2c34989750301 0x135c0c681e90792))) (q (q (w 0x154c12a850900ba 0x189a0f4c0830b32 0x20c28481e9009a 0x9544a988d083d3) (w 0x25c404185530b32 0x8620f4c1e9013e 0xf6612f82198c22 0x18121e2c3c510c1)) (q (w 0xbf436143f790d6 0x1932214c0050526 0x102c047442b800a 0x102e1e68370811f) (w 0x9be139826f0639 0x20d40d780cf0ca5 0x1126053879a885b 0x176a227c8490b9d)))))) (q (q (q (q (q (w 0x652238c569120a 0x11c42a741958142 0x54c36783f4895b 0x83c33c44b1888a) (w 0x149225ec1310256 0x1f92260c0cd019e 0x130e13a82730026 0x97226ec1630231)) (q (w 0x164078425d845e 0x21a274c0a709c3 0x21e05d80bf039a 0x13642e389571305) (w 0x7e60fc855889d7 0x13be2f487b90b8d 0x13fe010801d0641 0x140624184850bd9))) (q (q (w 0x14be2e2841d0b79 0x1564299c4250b21 0x15363be85928a97 0x189c19084ff0529) (w 0x1c8c2a6454f8152 0x155621286ac8a9b 0x157c0ae817f0901 0x5fe12885bf0b16)) (q (w 0x161e2c581030999 0x152a2c6c10309a1 0x1f8a2fbc9350202 0x31429045fb814e) (w 0x131c07589191012 0x3cc4c68103012e 0x14bc45545fd8ae2 0x182612887388bff)))) (q (q (q (w 0x41c266818d0ef9 0x19c27f85268c1b 0xb1c16586eb114e 0xd6c31886ef06ae) (w 0xd5a308c187032a 0x1df2310c27f0502 0x1c941ad860d0c22 0x18440bf460d842a)) (q (w 0x1834079858712de 0x65410a84870e4a 0x133a0bfc58b0dda 0x63426884c50aaa) (w 0xbdc2a6c2510a9a 0x35408387150a9e 0x18841ad8487068a 0x854392817f0dda))) (q (q (w 0x1db427f805a8b0f 0x1c942a680a901de 0x25c428454d842a 0x153403382ad09fe) (w 0xb2c3be818707be 0xd5c17b82c70592 0x161c31886ef0e2a 0x1bb43108487068a)) (q (w 0x1872033c21502fe 0x153c1fd80970962 0xd0c060846101d6 0x118612882b10d5a) (w 0x229c27a88090a51 0x18c4230858d0202 0x18841ad8487068a 0x8540bf86ed032a))))) (q (q (q (q (w 0x19e03380f3046e 0x25bc2ac85550b21 0xd1440e84c9020e 0x1bb40ca835b04a2) (w 0x94431444618b26 0x13244b785590a66 0xac423080f30e26 0x85439280670b26)) (q (w 0x19e1e4817f032a 0x94426c818d09d5 0x1ea42f4417f842a 0x19c2e383c90e2a) (w 0x188410a8487068a 0x11863d9831e80cf 0x1652275c3910fa5 0x10742c845339162))) (q (q (w 0x354382454d8b32 0xc842a782950b0f 0x161c02e458d8152 0x22ac30e854f0152) (w 0x854243835b0c42 0x6d2280c0670a02 0x121c455458785f6 0x10942af45e9842a)) (q (w 0x10942b3460d8b7a 0x8dc2a5462d8bb2 0x121c37286d08c77 0xa1c2808067042a) (w 0x188438a830506ae 0xd6c2f4858d0c76 0x226436845018c42 0x121424485948bd3)))) (q (q (q (w 0x15a2280c0670a02 0x131231dc5db084a 0x1d6c2b7464d884a 0x17c2f082510b1a) (w 0x854243835b0c42 0x13da02fc50100ce 0x1df2033c7d91082 0x1d4407545018202)) (q (w 0x10742ed4653820a 0x85424386528caf 0xdc43b282f7062e 0x1bb430446538676) (w 0x133a339c52f0c13 0x3bc42a86350206 0x22ac30e8297083a 0x1a8c2c84297842a))) (q (q (w 0x1bb412882970b2a 0x1bb43a385ec852f 0x41404b83c9052e 0xc2c19d8325068a) (w 0x121c1a286530ce6 0xc2c310835b042a 0x1d14276429780be 0x13d2329c6ed0b16)) (q (w 0x189a339c7d90d5a 0x2f42fb832b0c6a 0xac41a180c106ca 0x134408382ac8cf3) (w 0x1df40c3818d07be 0x19cc33c84f50202 0x1322156c37104a2 0xd9407980ff12de))))))) (q (q (q (q (q (q (w 0x182421285590656 0x1c9415684e70b22 0x8541b886530dda 0x1826195896e855b) (w 0x19ce07980bd0bee 0x9441a280670dee 0x19e1b88339064a 0x3cc2fb804512d9)) (q (w 0x14cc15883650dfa 0xab403385930b2a 0xb2c16482c706b6 0x194c376830b06ae) (w 0x17c19282970672 0x19e1a28215090e 0x17dc156c85512dd 0x14ce1e4892f1082))) (q (q (w 0xd141b280f3017a 0x194e19c832504a2 0x2a431380d501dd 0x17c19288c281ab) (w 0x3fc29984c88cf3 0x194c273867901e6 0x1bb419c835b04a2 0x17c14b8067090e)) (q (w 0x3042774067842a 0xa5e082809701d6 0x107442083c90bdd 0xcec2fa82970bc2) (w 0x8542438251068a 0x17c185862106b6 0x1d1427e429780ce 0x166c37682970672)))) (q (q (q (w 0x17c0338325068a 0x19e212856e80bf 0x65418f80a90fc9 0xf7c360846a852f) (w 0x8d420e851489df 0x25cc2ec45338ce2 0x19a444f85948bb3 0x186614886188ca7)) (q (w 0x10c633080fb0861 0x2a406888fb0641 0x1f6427646698a9e 0x85433685fe8ce3) (w 0x1c8c2ec45ff8cd6 0x17fc33583450902 0x9441b8829705ee 0xfe214bc2150cda))) (q (q (w 0x17fe18f87e500e6 0x14ca32bc6570bd9 0x8d44544533842a 0x116433588aa8cf3) (w 0x1a4e13f87da8cf7 0x654334861d0cf5 0x172351c693042a 0x35606a83c909fe)) (q (w 0x35430e84591205 0x1a8c335829704a2 0xa5e4b385d481ab 0xe32351c0ab0ef5) (w 0x18ac1fa438d817a 0x101c0ca83710cd2 0x35410a86930a72 0xbec29b466980be))))) (q (q (q (q (w 0x1fe41b8883107ea 0x14e410a86690f62 0x35420384411132 0xe841f1453780be) (w 0x19a6054821f041e 0x101c34983c90bd1 0x124424a85948d53 0x1fe40b586688d6f)) (q (w 0x1aa41aa87b10542 0x54c44c85390a6e 0x17c06a84070882 0x5ae48d858a81ab) (w 0x10c6335843106c9 0x18c4195873f12a9 0xd1433d8431013a 0x1a4c19d866b064a))) (q (q (w 0x10c610a80d50616 0xd9229bc6710b15 0xa5c2a686030ce6 0xd5419283450c62) (w 0x35402f867b0cd6 0x3ec28844318862 0xd9442085950cd3 0x185630a85948ce3)) (q (w 0x19ce32b87470a5d 0x9441a284590ce2 0x3542188653064a 0xd94420892e8cf7) (w 0x173a354c653064a 0x1aa430186c19082 0xc941a286728d53 0xd1422c86a90ca6)))) (q (q (q (w 0xd5421880d504a2 0x25a2218c05f0cf6 0x13bc0da843f0722 0x198c1f981c505f6) (w 0x101c3f8821506e2 0xd6416482c700be 0x6d606a84310616 0xd8c0b582e3125d)) (q (w 0x6d40b5c6b706ca 0x3542188339064a 0x1ea42e541b5868a 0x6d43d885bb0cee) (w 0x17c10a83450cda 0x6d606a8431066a 0xce419283c902d5 0x716212850282d7))) (q (q (w 0x10c41a2816b0369 0x1f642c7416b81aa 0xcd40b587b109e2 0x35419284310672) (w 0xd5a02fc34500be 0x130a06ac27b04fa 0x17e10a805f0cb6 0x166a0b5c65d1251)) (q (w 0x6d633285f5091e 0x1d2a13dc6170d59 0x5ae0b5870d035e 0x9f637086bf131d) (w 0x12021b1c2550d8d 0x1c8c31644319212 0x2a42168658887f 0xeac242845e89df)))))) (q (q (q (q (q (w 0x15dc40e84c688bf 0x162c40e84c8890b 0x9ee4a6827a8ca7 0x197424046658afa) (w 0x6d41b8816a8ce7 0x17c0da86651212 0x155a0b5c3710dde 0x41c31484250c12)) (q (w 0x17f42bd8371090a 0x16142448617068a 0x6d61ad805f0ae2 0xc9437581070c21) (w 0x157c27685370eea 0x10c2242c3450b16 0x10c63768909087e 0x10c417b87490e29))) (q (q (w 0xd1432e84850dda 0xd6c064867f0c42 0x2a43ae4431836a 0x12162c6843f835e) (w 0x8b43f188a70719 0x3ac12180a70f0a 0x10c407980ed075a 0x1884064867f090a)) (q (w 0xd6c1b8816b036a 0x157c3ba84ec82d7 0x10c6064867e836b 0x1fda242c1ef1091) (w 0x17042af84ed0202 0x32420044898b16 0x5ae0b583ce8803 0x1614241894d0901)))) (q (q (q (w 0x17c24385830c2e 0x14de1e4816a8907 0x17f6182830b0e29 0x1062304c4ff0801) (w 0x8a4116823f074a 0xe9c304873c847f 0xcec38a823f07e2 0xb2416080c90862)) (q (w 0x120c1ad85fd06ae 0x67211fc16b0c42 0x1d6a188c3050622 0x121c2bd855704ae) (w 0x4621f8c6ed00be 0xfb41d381630c12 0x120e38a85e905f6 0x3c408c80db10cd))) (q (q (w 0x1826064840101da 0x18462ed81370ad1 0x47445380bd065d 0x36c07580ed014e) (w 0xc941158299074e 0x1a8430440db8192 0x63c06d815702c6 0x19cc31d854b005a)) (q (w 0x1bb424183390cba 0x1c541f685e881b7 0xcbc44b83a6865f 0x40438b43ed831e) (w 0x13f419c83ec8907 0x17842b781370906 0x113448785c70b36 0xd6c1a283c901b6))))) (q (q (q (q (w 0xb416082c9047e 0x17f41ab83f10cba 0x163206dc16b0c42 0x15fc17183450e22) (w 0xd6c02f85370aee 0xfb637680db0c42 0x70405584dd074d 0x1b8a0e0c27d065e)) (q (w 0x10fc1d284b501ae 0xb24310835b0382 0xc441ab83c90582 0xfb40b5823f01b6) (w 0x5ae38b857e81b7 0x7062be85550af5 0x8fe28280fb11bd 0x155c12b863d0381))) (q (q (w 0xf240b541c180be 0x15fc171869e8583 0x12342bb87250792 0x17c2bd85710b06) (w 0x1a3c38d432f8382 0x14e42f481ef076e 0x1a4c282823f01f6 0x8fe31e8571080e)) (q (w 0x8341c7898d02d5 0xe4c43885390882 0xd543d889010f86 0x15e41a28257047e) (w 0x704197821f080e 0x5ae06d805f0aee 0x223a0e0c6ad1195 0x8fe46e85c50c8a)))) (q (q (q (w 0x14402682990a51 0x6ec034878501ca 0xe5c2688155024e 0x1a640c3818d07be) (w 0xb416582c9058e 0xa6635685930bce 0xcbe28780fb0b25 0x19ac14c83578d5a)) (q (w 0xd64349816b0c3a 0xa6606d8371080a 0x19ac14c86ad0acd 0x19ac0e042998c3a) (w 0x19ac1ab41c18c3a 0xa6411f81c10c3a 0x17020e0c65d068a 0x6ea11fc9111092))) (q (q (w 0xc8414a801b09fe 0x19c408984348037 0x22c036801b064a 0x62c0c4847103b6) (w 0x4dc34c81871136 0xd142f685db03ee 0x1c2a00dc66b0c3a 0x1c5c00d406d812e)) (q (w 0x8fc349805f068a 0xb41e4823f1192 0x7041a285fd06b2 0x4dc281401b8d26) (w 0x136c03680450306 0x3ec08089070a1a 0xf240168669031e 0x23aa00dc1c10036)))))))))) (q (q (q (w 0x44e2c583450792 0x25c404880301d5 0x3dc07c84e70992 0x6c283811301e6) (w 0x6e32e81c102d6 0x10c41d6810705c9 0x19ac12383450192 0x3de0b5801b01b6)) (q (w 0x91c07b80f31145 0x6e06d801b02d6 0x53a07bc45509e9 0x14408641138296) (w 0xd84075860f0242 0x1fc418b824501e2 0x10241f987f30962 0x101c31885fd0cc6))) (q (w 0x6c0b584bd0d26 0x101c1b983cf01b6 0x52e06d801b02d6 0x17f4331891f0fe1) (w 0x6c203816b06e2 0xa7c69301b6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,76472970648196653763477643),(8,1026919682631073939),(10,657604719695413264),(12,1368201),(13,9150679556779249516726),(17,68915671629080378624761991),(22,507950),(23,7822338328240803946633),(24,435805674616520401644369838214),(25,1515583),(41,936862535503716487),(46,1117024661265236096),(47,133605495521339),(51,1135007169977966695),(54,10268844174),(55,38690090632493787752112145),(56,6752206471942394576920),(65,1116993321895460985),(66,9187573052623585460403),(67,534854175943384603354314457224),(71,139104530112690),(76,100616656593031),(77,873792346222944394),(86,9150458859502760444038),(94,83572547919905),(106,16913244355),(109,1135040711592886466),(111,1121530463204548777),(112,13355925639),(115,102816619479187),(123,128653062004760),(133,1116993322700849286),(135,842273745699758214),(137,9335174031211018723497),(138,133603213631551),(139,873790146729820294),(140,873792345753075846),(141,873796743799586950),(142,124804368777350),(143,122105197422654854925770786),(144,873791246241448070),(145,873793445264703622),(146,873797843311214726),(153,1026919682631098536),(157,12215189671),(158,11275657350),(163,12483256384),(165,601709589407530998175397806232),(166,927843786075037774),(167,40380047020381532796931813492403798172),(169,136905573990569),(172,2287662003909432811558),(175,131953878589552),(178,102266125508746),(179,128654404575370),(180,128655344099466),(181,8966113028603209269430),(187,549504033309073455),(190,8707655931444491026493),(191,623992509560986259244639019055),(201,100615851294873),(202,16309223571),(203,14094090329),(205,8892357563211104788625),(206,1099011913835569335),(209,517946396499173414),(210,8389328928),(212,1139544311555612853),(218,7600878297068635430960),(219,1116995522328051832),(220,1089973376486105234),(221,8154384215269987958920),(223,1089984369588846726),(226,819740902075195420),(227,100616052621459),(233,1094498966950027442),(235,950361788171845811),(239,62266837853083007162859654),(240,851282596369686674),(241,136351925100664),(242,873799495061913738),(244,1116993323237687424),(252,1116992773347082297),(254,102814606057617),(255,102814740168737),(267,481918149437308975),(268,55313890820063541456216090),(269,47152719132909313661984794),(270,5756041752418271633441),(271,9335174031210683580598),(280,4722659249284574347289),(284,68723436568605),(285,117269494144196338226946082),(295,837768498281513018),(296,516155),(299,12483739711),(300,1121523862846480534),(302,6973445756352400326703),(311,1769667),(315,14942313105852063088706),(316,824243404002672704),(317,1116994970760077370),(318,1094493469257687190),(327,16242319483),(329,117111881121927),(331,16644874359),(334,14027399318),(335,1117009269914534038),(337,113263053447302),(339,87971467542667),(342,100616052646033),(347,128656552321162),(350,8965959893569615552647),(351,297137347494716228791800496162),(352,8670807434757017124896),(359,128650847346794),(361,62127709175878),(362,58829241442318),(372,4612231019407604146208),(373,1139517370903298205),(375,8412670175645416308881),(377,8892357580805304238225),(378,292766965087731744),(382,133055135768722),(383,1121523863249158325),(384,563012083009323025),(385,113811735658635),(388,73148646090720161500233770),(390,10470162465),(392,1094496219781619895),(393,101167351947411),(403,932345738918305937),(405,133605830877331),(407,128653330300961),(417,50582501416986),(419,8929061902373466046641),(424,1135020366264770638),(430,62128312811537),(431,100616052613262),(432,9334894759099948515467),(433,4722875425365692899360),(438,66528238559257),(439,1117027414004105366),(440,1917155),(441,1099011915446182035),(442,307042983687456028022492430370),(443,56523849801464234482458638),(449,128657021952147),(450,4722659247634904252433),(454,10201727009),(457,136905573867689),(458,131957033337000),(462,4243237584543737667631),(463,4501487493026295537711),(470,873801694353555610),(471,58639839069354975732777094),(472,837749804301860987),(473,8929070894726830407803),(474,4722911480553876947000),(476,626468389197028833307495841926),(481,113809990828177),(482,9335151500564874297500),(483,9335151511563211866284),(489,113810192122001),(491,508966136822898735),(492,30409133081970023036149760904057323546),(497,139104060121269),(500,98967590600767),(507,76171477315281164759916679),(510,133054732394574),(511,972886384183664778),(512,102814874452103),(513,133055471313042),(514,139104530219221),(516,1121529913046163637),(517,1859791),(521,9150688575525389566132),(522,9298276039463032791218),(523,9298280542513911234761),(524,9298276039463032750258),(532,133054799724679),(533,133050974462087),(534,1094477526070288518),(536,12550643865),(537,118761148563591),(539,41209840714467895687758130748242477112),(548,10738606215),(551,8855468515433139003424),(555,70376663900219),(559,4612235521361185693788),(560,972859991072145482),(561,128655075270710),(562,136355885326525),(577,508957340729876505),(578,833228057832972320),(579,16912957563),(580,8855364996969582411823),(587,1094498968359362743),(588,563012083009683516),(589,16980418748),(590,819741454247182390),(591,14315123789751604543522),(592,1135006073687965820),(593,80273610948710),(594,87971266240659),(595,102815075868819),(596,3800308532600855978026),(597,1094478076094898330),(598,8855256877040736411698),(599,1089951383434608754),(600,75264635376617605148623000),(601,576522880616620064),(602,1094478076094898346),(603,4722911480553876881456),(604,68725382848541),(605,4169256928722756689952),(606,136904567079064),(607,85772108693537),(608,1080966725309087856),(609,133603750527158),(623,684627416971264024),(624,113809789468807),(628,13892796551),(629,1121528812863414441),(631,1094477526070345862),(637,8928926761944420646977),(639,14496686215),(640,562985691509030937),(644,1116972981198831736),(652,6715317473095985897526),(653,1116992773347090489),(655,819735405792378934),(656,837749804301860922),(657,80273610948672),(658,1080944184179867760),(659,927821796849270862),(660,1053922586415644778),(661,544971292731129894),(663,136353267245134),(665,9150287687527111827515),(668,1139547611231617208),(675,103366643761291),(678,16643973184),(679,972890782632960154),(690,12214788211),(707,8966067981611013931187),(720,824256598411174023),(748,136355146293354),(753,1080992565912625264),(756,1121530463741739208),(763,100065759649825),(764,4353895526037841174575),(765,106664641618058),(766,995412629463302338),(767,8966135552099978002614),(768,1117012018828288152),(769,1026940025743884441),(770,1094477526137757831),(771,102816753819818),(773,131951059845201),(774,113261912449102),(775,1026919683100868776),(776,1080963973643624487),(777,131951865233501),(778,1080949679992578107),(779,1523775),(780,1026932878716641415),(781,10738704531),(782,16644489335),(783,481917598943272974),(785,316949224232425177273548013600),(786,73449401720555920811966598),(787,12282183822),(788,8389574718),(789,837771247731761298),(790,128655075237994),(791,113809252540462),(792,1974499),(793,136904768422041),(794,100615113023631),(795,1058448728715903115),(796,626472924476817976968210743453),(797,131953610121328),(798,12483305530),(799,1134987379708313724),(800,9335151511563212128460),(801,16980418780),(803,1121496924475826326),(804,113810192179339),(805,113812004143243),(806,819734305005428752),(807,133606032556210),(808,16309330098),(809,7600707147089595334688),(810,80273946034240),(811,136355548946544),(812,824241204979908742),(813,1597623),(814,1491007),(815,136355683164224),(816,136351656632384),(817,1139547611231699122),(819,1139547611231748312),(820,1080949679992610849),(821,2031745),(822,15704998011),(823,1134992872366907451),(826,80273610948654),(828,4722659249284775673885),(830,4611978786491785805853),(832,136351858475181),(833,35665710034614558912618518),(834,36876591452328370553446455),(835,6604483882421530288226),(836,50582501416989),(837,102816753819802),(838,1094477526070386835),(839,6973445756352803045408),(840,4501523526771116867626),(841,14832705692),(842,3800308532600788828174),(843,113810192121991),(845,133055739748507),(846,38688024583653881836445721),(849,118760746180743),(850,463901001410535438),(851,35667554911710303526248495),(853,131955220938833),(855,1053945129088532618),(856,131951059542065),(857,1080943079768596527),(858,563012083009585200),(859,1966209),(860,702630265642000443),(861,38690090871222506590363704),(862,14094229639),(864,1080989812838547518),(865,115462613680263),(866,136351858401432),(869,136903694032953),(875,100617260548230),(877,4219236424356049666835867795292294),(878,9298280542513307254996),(880,1094477526070509718),(881,1094477526070542490),(883,139104060383445),(884,1139547611231781084),(886,2064513),(890,68725651423306),(891,50583440990240),(892,4464404833902378024992),(895,6826051995582883504262),(896,58830449401898),(897,9003105606932714192970),(902,1099011914909311159),(903,62129655578703),(906,972892982059008194),(907,62128581632032),(908,1139513522210095274),(909,1139547611231781052),(910,133605831155925),(911,1139547611030290645),(913,549497984585973839),(915,101167352135857),(916,576529479968391276),(919,819718361281486902),(920,36574175367826899372212256),(921,576529479699513403),(923,113809789468811),(925,70377133506640),(928,10335928353),(929,68727664689226),(934,101167352135848),(935,1121529913046130869),(938,68727060299793),(939,9039931532844889342146),(940,562985691509022737),(943,131957033336999),(944,1139544860908757149),(947,842273196279382070),(948,6863017558368784269427),(949,6899915550115226673305),(950,10738647179),(951,7600752195183987212422),(952,544971293200973849),(953,972862191974350927),(955,1053945679448522924),(956,14161469587),(958,562985691509030944),(959,133605831123122),(960,133055135768759),(961,103366643826845),(963,8854982147564640862233),(964,73448811159008440918442010),(965,102265051635847),(966,102816686727315),(967,73449401707052269158244490),(968,70376663506991),(969,1139544861915447469),(970,100615448510510),(971,1139544860908806301),(972,70376865292350),(975,4501523527323087593546),(976,6825871803763126566944),(977,14094033031),(978,50583440990237),(979,1094478076094660755),(981,1139544862318362829),(982,563008781253206045),(983,14497235097),(984,9335079443521531822237),(986,76473745663678468708729019),(987,8929197025757329211592),(988,58830046748698),(989,118760544854169),(990,1139544311555596466),(991,9335106446426121650314),(992,8929061901822569136274),(993,1121521666105114818),(995,76473745654669618575777965),(996,16912711773),(997,1139547609687875765),(998,76473487157030168680571050),(999,842273746773524627),(1000,1121529912375042229),(1002,1103514961828012178),(1003,119303186161696),(1006,76473265980763713637466300),(1007,1121530463741477031),(1008,8966176069101918019757),(1009,873796744135131270),(1011,945857638855549070),(1012,115462546571398),(1013,12550668435),(1014,10134568984),(1015,8929061901821495361670),(1016,1139544860371943580),(1018,15369437304),(1019,4169256924873861890073),(1020,15638012054),(1021,115462546571407),(1022,75264524664623017160548528),(1023,8929061901821495361679),(1024,87971467477131),(1025,102814740168768),(1026,9335174031210079281335),(1027,1121521666105172172),(1028,10268844167),(1029,98967590600768),(1033,62128313196576),(1035,102814606057614),(1037,4464621031976145002543),(1038,576511335140163601),(1039,977382834233852046),(1040,1094487969216225414),(1041,73146911993219184277545106),(1042,292768064398032928),(1043,100615112966278),(1044,1139547610761617589),(1045,7158165463545855164550),(1046,134704335896755),(1047,1135035757279961163),(1048,1049457474527674562),(1049,133606367969458),(1050,102816619282566),(1051,1080977172481056822),(1052,62129386946608),(1054,84122774093878),(1055,115462546514055),(1057,4612235521359776063548),(1058,770151273629868046),(1059,544997684231397393),(1060,508942495779250208),(1061,103916131229846),(1062,74055635513298410416554126),(1063,136349106495504),(1065,101167351849095),(1066,100616052646035),(1067,85766202204185),(1068,873798944500670602),(1069,76170960549679793349034042),(1070,101167351988371),(1071,100616052621465),(1073,12282380351),(1074,13356040359),(1075,103366643605651),(1076,101167352135833),(1078,116008879603804),(1079,1139543211641249949),(1080,124806650757288),(1081,8412557571359201657000),(1083,76473708765672976156090523),(1084,842270998262898835),(1085,1121521114201645228),(1087,100615448510488),(1088,4464621008333423632416),(1089,1053941280395296874),(1090,16242262139),(1091,927840490828922958),(1092,1139547611231748280),(1093,4243215040154167599151),(1094,16241836151),(1095,67078330433598),(1096,702641815480746077),(1097,1094478076094898333),(1098,98967590600806),(1100,16711983320),(1101,131951059410991),(1102,131953811923116),(1105,873801694353555613),(1106,113812004118673),(1107,10537279627),(1109,70376932425787),(1110,549498535348551759),(1113,292768064666468384),(1114,8590901307),(1115,4169256928722756698144),(1116,1139547611231649980),(1117,4612194960923368480800),(1118,9335174029561348661427),(1120,355820107844632593),(1122,806210858115325990),(1123,14563647520),(1126,16913416315),(1127,1089999761275011134),(1129,12349530272),(1130,15369650290),(1131,644048834728902694),(1136,5030488235405966308936566201245728),(1137,927820692370874383),(1138,1139536614034866332),(1140,138548129538064),(1141,1080914493405921312),(1142,16617053857906804223007045228454862882),(1143,76169041899118552712396847),(1144,133051376877661),(1145,824245053807550609),(1146,55617266144289887205113992),(1148,1121528810715816089),(1150,1117025762320244814),(1151,9335147005211651268781),(1152,9335174031210683146397),(1154,4464575972337149952047),(1156,16913350779),(1157,131957099815024),(1158,13087326310),(1159,138554572234864),(1161,119303186161693),(1162,292766964349526048),(1163,7158178965549248299142),(1164,707149264204210315),(1166,9003105606937009922230),(1169,10469744704),(1170,102262836715584),(1171,1026919682966642856),(1173,136355146326136),(1174,15704481894),(1175,131951596797985),(1176,16241868923),(1177,102264782938136),(1178,100065759649816),(1180,102266796204086),(1183,1134992875588280352),(1184,103366643761309),(1185,626472924476817994559859818664),(1186,16174760059),(1187,563012083009314833),(1188,68727060684832),(1189,9187523499831867146419),(1190,136351925067834),(1191,1117012018358452376),(1193,16644980855),(1196,8929174500610688868502),(1198,1117024656970113136),(1199,131949382230128),(1200,133054732361806),(1201,9335174031210079256727),(1202,113262180917326),(1205,100616052547719),(1210,9150512881256066572303),(1211,102264246067216),(1212,134156727894211),(1213,113811735707783),(1214,12483256422),(1215,1080966173405634672),(1216,1116994970424639603),(1218,12282232895),(1223,1094477526070378630),(1224,102816619323526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576914,get4 s2576914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53a0c4c8711285 0x226429c8153041a 0x6c203814b0672 0x1bdc475414b81b6) (w 0x53e1928489097e 0x13407280510c49 0x53c034c0690376 0xb2c163834502aa)) (q (w 0x19740a7802c81cb 0x394444815100d2 0xd141e48113074a 0xb2c163865d005a) (w 0x21c40a9833906b2 0x17f43f88241048a 0x52c10f816b0d26 0x1a600d80db080e))) (q (q (w 0x2c408d80cb01b9 0x6cc3fc8619015e 0xdc40bd86630962 0x11041c78639078e) (w 0x101c123849b0f86 0xe8c3038870815f 0xe4c057821f077a 0x1ec420383550c72)) (q (w 0xd4c3da82470936 0x5ac00d806906aa 0x123c13d401b81b6 0x17c2be85710b06) (w 0x18143b586c480d3 0x12d401d810b02ce 0xcac38684650956 0xec25a40af8c62)))) (q (q (q (w 0x2bc1e7403b8956 0xb02034c01b00d2 0x15dc034834501f6 0x2be02f85050ae2) (w 0x13942bf8201086d 0x1a8c30c83250792 0x1ec4041857b129a 0x6c06d80af06aa)) (q (w 0x15c4247857900d2 0xcea034c05f0b06 0x9f40f3801f103e 0x6bc05486e1131e) (w 0x6c03483110d26 0x2bc1238892815f 0x1a606d801b00d2 0x101c1a283710e05))) (q (q (w 0x15dc2be82b10cda 0x2be02f80db00d2 0x3ec1e487d70bd1 0x101c1a285050d26) (w 0x1a4057805f0ae2 0x1f4412740b181b6 0x24043d887c30726 0x2c42bc840706aa)) (q (w 0x1a400d805f015e 0xc5c0f340af81b6 0xdc447f887b0a72 0x101c40281af033a) (w 0x36c00d8069015e 0x243448285428037 0x4c24b851f0b12 0xfe40cf8009001e))))) (q (q (q (q (w 0x101c2da827504e6 0x9cc2ba80d507e6 0x6e02f801b04ea 0x1a620f84230be1) (w 0x1a42b5841b0ad9 0x2be13a897880d3 0x1ba420383bf0516 0xd3c34440b18c86)) (q (w 0x7421540cb8562 0x36e3fb802c81ab 0xbf206ec1d51119 0x3f41c240e5860e) (w 0x42e0c7859681fb 0x15ac17b80a9063d 0x11ec1a0832501ba 0x52e05584328227))) (q (q (w 0x111c222838f0ead 0xcfc15d8366829f 0x2a40f341558692 0x5ae18c844682cf) (w 0x15aa0c5c7f90729 0xd920cec0dd0152 0x11bc2f941bb88ee 0x189c16e854e8383)) (q (w 0xd2c08980c10403 0x67406e856b0642 0xc7a089c281064a 0x15ac0ce81130f02) (w 0xeba089c32501ba 0x11bc34d80e1001a 0x7b443983c1048a 0xc8418f886512b2)))) (q (q (q (w 0x16c42e9895309d6 0x38606e856b033a 0x44e19281130be6 0x12e428980c90401) (w 0x105c190831f12b2 0x165c07085f312a6 0x44c06e856b033a 0x20d402b84ae81c3)) (q (w 0x67406e856b021e 0x143bc87e88403 0x3c406083d8841b 0x11dc2c082370ffe) (w 0x8342cb847b08fe 0x3742b5819d0796 0x13540f78384847f 0x165c23b863510a6))) (q (q (w 0x93e06e856b0aa2 0x165c127840109f5 0x83411f81bf0226 0x3742b5819d0796) (w 0x8fe06783608227 0x15ac0ce87ef095e 0x66c3fe427b81ba 0x4340f581ed05e6)) (q (w 0x3c407784011046 0x15ac0ce8829049e 0x1f0c1df833101ba 0x17cc13d85b10ba6) (w 0x3844a983390226 0x1eac21e884c849f 0x1f0407886bd0d36 0x67413d824f0ffe)))))) (q (q (q (q (q (w 0x1f0c19c80dd0ad6 0x16c407085d312a6 0x832070c1130be6 0x15ac0ce80e10796) (w 0x41c07540e181ba 0x50415f41138192 0xea422e81c08283 0x25620e0c345045e)) (q (w 0x52c190831f0402 0x67406e856b064a 0x135408388f08403 0x17ac23b836506ba) (w 0x114077820101c2 0xe041ea424f833a 0x11dc0c182610382 0x17ac085859708fe))) (q (q (w 0xd942ee855101c2 0x42e12784770402 0x111c150875f03d5 0xce410581c18642) (w 0x165c24281c08403 0x3844a985eb0aa2 0x70606e856b033a 0xb8c0e0832506d1)) (q (w 0x3842f5810b0b86 0x202425740e188ee 0x135448c8193018a 0x3ec08184f90a26) (w 0x165c0ce80e10202 0x12ba06ec0dd0ad6 0x246440480eb018a 0x3ec289810309aa)))) (q (q (q (w 0x386079810109f2 0x12ba085c0dd0901 0x3840468093114e 0x40c27c851309aa) (w 0x24e2cb810101f6 0x1352070c0cf0c6d 0xda42e182ed00aa 0x8c4476419d8966)) (q (w 0x1efc2c081550c3e 0x179444282f700f6 0xcb419483c9063e 0x14c42d785d1064a) (w 0x55624a800b0126 0x125406e83c9119d 0x17aa0e0c59704aa 0x125404981c1033a))) (q (q (w 0x67605080f10b2e 0x1ec24083771261 0x5542f5831f031e 0x3c4022819d064a) (w 0x95424a80dd0142 0xf242f541558b2e 0x7062d086d6833b 0x21e2118c6051045)) (q (w 0xd3c3c4424f835a 0x9ee041859884c3 0x7aa13ec20903cd 0x8c605380cd0462) (w 0x148a14ac9850cb9 0x197214cc0a70142 0xd2c32942bb8152 0x3c413c863505a2))))) (q (q (q (q (w 0x1e340d781eb1046 0xcc23c859b0cba 0x9442b8829501e6 0x18cc13d42bf8576) (w 0x77c11f800d0292 0x9e4429863505a2 0x6bc0f5882301e2 0x11e42c4858f0f1a)) (q (w 0x9442b882950066 0x3632e82bf0576 0x3600688630cb9 0x202a0a4c345067d) (w 0xf2c35b423f892a 0x165c445855884f3 0x8fa13dc4950b22 0xa56098812b025e))) (q (q (w 0x8fa15fc4950b11 0x1bb4414846b048a 0x1642163c3910583 0x1a2428342cb892a) (w 0x12542c942e5892a 0xc6624a85588623 0x8fa19fc4950b2d 0xd2613d8209040a)) (q (w 0x11d402f84950611 0x17e188815d04f2 0xc2613c84950b15 0x1ec11f82090c55) (w 0x1bb433183f30386 0x7bc1a481c38cd6 0xb4318866b0886 0xd2631e84790d6e)))) (q (q (q (w 0x37e33580df0581 0x1eaa0bac1750691 0x19ac37687c300be 0xf2416582bf052a) (w 0x18f423c86b7005a 0x101c1ce833e80bf 0x19ac376863d00be 0xb41e483110596)) (q (w 0x22b202fc4790d6e 0xc24160c36b08ea 0x1adc16583c90622 0x19ac3768407067e) (w 0xf741ed80de8693 0xb1c1ef40df8d6e 0x1f0a163c6b70cd6 0xd2406f82c7077e))) (q (q (w 0xa5433586ed00be 0xb9202fc6b7057e 0xd141aa863d0562 0xaa423482c70516) (w 0xa5433583df0872 0xf241888309057e 0x17c1d486e70d6e 0x5d423542c78dda)) (q (w 0x1adc1ee86ed01be 0x11dc23a868481bf 0x5d41a3831882eb 0xb2c19f836b0c7a) (w 0xb9624a88e282eb 0xd1e23b84750d0d 0xd1c39384a90631 0xfec0c38479005a))))))) (q (q (q (q (q (q (w 0x101c19f836b087a 0x17c1d482c701be 0xc44165866b0dda 0x1f0a1a3c6b70792) (w 0xf9c0d083750572 0xa5422d847708ea 0xcfc1b583d1057e 0xb40ad81110596)) (q (w 0x8fc09f831908f2 0x5d41a381570f9a 0xc441fd8407087a 0x37c20886b70792) (w 0x19ac02f83a9058e 0x9e417241118dda 0x4443438726827f 0x101c21e833f06d6))) (q (q (w 0xea416380df07f6 0xf24165831100be 0x19ac376847708ea 0xb54184405f8d6e) (w 0x1adc1e4831105c2 0xcc417940df80be 0xa5435b805f057e 0xb406f813f0cd6)) (q (w 0x146c0fc405f88f2 0x164c353859081bf 0xa3423c802d08ee 0x15641e4805f063a) (w 0x17c24a831f0152 0x4fe13787148223 0xcfc203863107e5 0x2a40e0415b8dda)))) (q (q (q (w 0xb40f7827b0c4e 0x17c3338479088e 0x18f20bac6ed0cd6 0x1ec1e481750d5e) (w 0xc1434d82fd0016 0x1bb4335805f0cce 0xe0c0ba863c8343 0x103c17e807b00f2)) (q (w 0x17c33383c908d2 0x1adc0d086ed0cd6 0x11a420787b682eb 0x17c13c86ed0dd2) (w 0x19ac35b8175071e 0xc1400d87b68343 0x9e40ba838f0342 0x5d633586b700be))) (q (q (w 0x17c37681c30a71 0x1e7c19f41a18cd6 0x103c18287cb0342 0xa2c11f82cb06e2) (w 0x1bb423a838f0722 0x19ac15f82950d6e 0xcfa0d0c3110562 0x19ac02f86670582)) (q (w 0xc440d082cb0dda 0xea41e083bf076e 0x17e35b86ed02ea 0x19ac02f811102b5) (w 0x1dc078405f8d6e 0x2c002805b0dae 0x17c1844111813e 0xd9a0adc48100bf))))) (q (q (q (q (w 0x1974016417580be 0x1405287c08343 0x3f607e84cc8387 0x162c2af82530901) (w 0x73c10841f98c1a 0xd141b24211887a 0x9e60e582fe847f 0x1be213dc2ed06cd)) (q (w 0x74c3bb429583ee 0x6ac09683c90c62 0x74e22885968357 0x1a2215fc05f06d1) (w 0x2ac29242c1869a 0x108c45542c78146 0xb9621080dc8597 0x19217fc05500d9))) (q (q (w 0xbe145802f054a 0xb2152c27f0c31 0xc261d4847d07ae 0xedc18484510bd5) (w 0x12ba184c1d3110a 0x41427c815509d2 0xff422885b1075a 0x324123847d005a)) (q (w 0x7aa0aac3091262 0x2164184c2090272 0x602188c1190faa 0x3c41e580450d62) (w 0xc44002886703be 0x104c23e802d02ae 0x22140b081c90266 0x41c1bf81d30456)))) (q (q (q (w 0x91c064822902aa 0x4c1d941c99262 0x72423541df8012 0x3240aa81df075a) (w 0xff20aac931048e 0xd3438b81c9879a 0x233404981550a26 0x22144988163110a)) (q (w 0x722049c885033a 0xa3c2f5888505c6 0x676123894082ab 0xd3407d815506cd) (w 0x11d4049819d0a26 0x24e0e988cd1262 0x24a0aac2470f05 0x58c2a3409388a2))) (q (q (w 0x74e19288128393 0x12040efc2550019 0x394222422980be 0x1a2c099422b8806) (w 0x94c0064133828a 0x19d408a842884a7 0x14ec06680cf0f2a 0x14ea147c2510a7a)) (q (w 0x20c2a943118152 0x8b40b7801104fa 0x18bc1d781ad1096 0xc4439b80f100b2) (w 0x1524128853d08f2 0x1514147853b0a86 0x1204008c1df04a6 0x9f60cf821684a7)))))) (q (q (q (q (q (w 0x11ba147c0a903d5 0xc4612283c10036 0x249c1ef82f301f9 0xb402f84b502e6) (w 0x162c2dd859f0022 0xfd421d81ef0efe 0xc4420c820b09da 0x49c3a681ab0c62)) (q (w 0x210a07ec3cb035e 0x3f4117824306a2 0x16fc18885c70896 0xfec1e5858b0792) (w 0x3f60d7863107ea 0x17140f3831709d5 0x4412f877103de 0xf243bb822f00be))) (q (q (w 0x125c0d580fd110e 0x162c08081af0c62 0x81c43442438796 0x3f4443824309da) (w 0x3f60d783cb0356 0x132407f887f0d2d 0x1b820d5c0f30006 0xaf2121c027004a)) (q (w 0x21c432742bd803e 0x6bc371816f0266 0x125a099c1cb028a 0x5be08c811d04e6) (w 0x12aa188c4b510ce 0x6bc0f381ed0266 0x14346898e8267 0x12d40c7825c8633)))) (q (q (q (w 0xf341d285c10b16 0x17c008802d06e2 0x6bc0f381ef01fa 0xfdc21e832084bb) (w 0xdfc0038243048a 0x79c0a283f5039e 0x84a18ec1af03da 0x52c21e833f8ed6)) (q (w 0xc7425a87e1079e 0x7b40a28133000e 0x79c1fa81cf06fe 0x3f448b81cf835e) (w 0x9cc0f681330632 0x2a40d7825d092e 0x94e02f825281fb 0x11f423a81f50d39))) (q (q (w 0x4e4104828e84bb 0xc7609687768633 0x90618e82411211 0x11d4484880503d1) (w 0x22141b886af0006 0x1a7427a41e98446 0x11f423a81ef040e 0x93c0678528840f)) (q (w 0x143c103860503ce 0x91412385931106 0x22140f486e31212 0xcfa0f4c22f0482) (w 0x12ac12089090e36 0x12d43bb8173024e 0x79a0b9c88503d2 0xec0b986050622))))) (q (q (q (q (w 0x19b422a888503d2 0x5ce22a832e8077 0x7a6484866d02aa 0x2642103c40707e5) (w 0x3144794241800a 0x1c6038887e849f 0x9ea188c49306c5 0x9bc1ff427b8922)) (q (w 0x20e2468082863b 0x10b2087c005021d 0x9bc418432f8006 0xcfe24d87dc84df) (w 0xc7a0a8c1510dfd 0x9cc0a7434780f6 0xd2624584b6829f 0xba12ac25511c1))) (q (q (w 0x9441ec402f8256 0x20e213808284a3 0xed2152c2830549 0x96c34a434f8916) (w 0x1ce039834684b7 0x832118c23111a5 0x27410040a38146 0x80622a8592813b)) (q (w 0x1c6a106c4550b51 0xb26145846d0592 0xd1e01d81f708c5 0xd4623d84750d75) (w 0x242423783c10eed 0x242c1e5801b0d1e 0x7a423e847506a2 0x24b43368347110a)))) (q (q (q (w 0x22141b883f507f6 0xdc433141e98402 0x221448481e91256 0x174c00d846883d3) (w 0x19b21a3c37f06fa 0x1d7a01dc03b035e 0x12c26942a18542 0xd4e41687de86a3)) (q (w 0x187a1abc75909a1 0x1df426c4359831a 0x133a1adc4c70992 0x6cc1fc435d8c9a) (w 0x19c2f0436185f6 0xd8e1a5845e80cf 0x22e437481790c1d 0x7dc2f643678cc6))) (q (q (w 0x139a1bac5690b2a 0xdde2c885990f0e 0xe0e2ab84250af5 0x1ba20e2c1c50a19) (w 0xf5a0bcc8b902f2 0x8f42c2438f8752 0x1d821c8c66f0a0a 0x4dc4964393881a)) (q (w 0x11f41cec02d072f 0x24c0f481af08c6 0x228c0b943ad8cda 0x91c106866d01e6) (w 0x5ce484866d02e6 0x14e449581f70401 0x11ec23e81d903de 0x19b40d78463033e)))))))) (q (q (q (q (q (q (q (w 0xe74049890903d2 0x7a40d7846308fa 0x118a1cec66d0126 0x24c0f481af072e) (w 0xce407b43978cda 0x21240fb81f51256 0x6bc231820102e6 0xe74336809303d2)) (q (w 0x3de485847d005a 0x14ac49583350161 0xf2c202801b0402 0x24240cf80f70c62) (w 0x24c0f481af08c6 0x3de1d6839d0cda 0x148a0b9c10712d5 0xb4442a86551002))) (q (q (w 0x3e428380f30356 0x114c2d840f98992 0x11642bc41ab8aea 0x4a41ca82788403) (w 0x51c48985e8872b 0x11642828093080e 0x8043d88945068a 0xeb60498407015e)) (q (w 0x19b410283a1043d 0x87e0a981890126 0x18e21d0c6930759 0x2bc1d68283043e) (w 0xe8433683bd080e 0xeb419a80930e36 0xe8619a83ac843f 0x54c0c4824b0d25)))) (q (q (q (w 0x24c20383e30742 0x87c23383ad0506 0xaa61548538843f 0x24c1d6821f1112) (w 0x1654171858a843f 0x87e10f84868743 0x24ca1d6c2e30afd 0x54a1d9c1470202)) (q (w 0x101c05786430f86 0x121c374866d0776 0xe521dac21f0126 0x6240e582790552) (w 0x190c33683b7076a 0x121c0bc86e91172 0x78c10fc093043e 0x59e0f7816683c7))) (q (q (w 0xaa60d882fb1065 0x2fe05f81cd0175 0x162a0a9c40702a5 0x16420e6c50b046a) (w 0x12021a7c595069e 0x144104395843e 0x8ec0ac849e876b 0x6220acc1f103e6)) (q (w 0x14e40a988990396 0x247422241899172 0x136c07d84e68397 0x7ce397856683e3) (w 0x1ec19182dd0fd1 0xf8407880d5045a 0x148c39b81be80f7 0x3c41f080d500f6))))) (q (q (q (q (w 0xb412d859080f7 0x342ac807b02ae 0xb203dc0f1008a 0x4640738135030a) (w 0x162400681570072 0xf8403d80d5008a 0x3540df403981e2 0x189c3e7865505a2)) (q (w 0x6fa03dc0a90266 0x8b40d6865505a2 0x2a409985970072 0xe6313807b003e) (w 0x1ee2cd800d0c51 0x11435283c91135 0x144006802d0b22 0x139c07f881281cf))) (q (q (w 0x16541a785990672 0x7940f783250792 0x162419080e70ab2 0x7c010801d0006) (w 0x14426480050caa 0x39e0bc8188803b 0x1664006805f0f31 0x626079897a830b)) (q (w 0x13820d6c2d104a5 0x3f20f2c0c1014a 0x8f4286423b85a2 0xec04942538bc2) (w 0xda4192814a8077 0xb761e5860b00be 0xd3e0f3875f1295 0x17c16880110f41)))) (q (q (q (w 0x7aa1b4c3cb0d62 0x1b0c19a8369069e 0xb9411d814b0156 0xe5216ec2dd0796) (w 0x17c16880110476 0x8ee055842905ba 0x5f216ec0ab0851 0xb0c131825f030e)) (q (w 0x1f0c177804100a6 0xf340b4844f000e 0x52c055829301fa 0x7bc102820905ba) (w 0x2400182d10022 0x10611d83cb00be 0x1b0c0f5835303cd 0xb72029c3cb0156))) (q (q (w 0xb402080530c0a 0xd9a020c2d10022 0xd141a5859b0612 0xdc43a781e50682) (w 0x163c23d82e5079a 0x2ac36182f70b22 0x87c0d640418082 0x73c21440418082)) (q (w 0xf2c1e683710082 0x23d2020c1890156 0x5ec23940538406 0xea0bdc24b01c6) (w 0x63c41c417d8792 0x2ae05586c2830f 0x80201dc3cd0075 0xde41bf80930e1a)))))) (q (q (q (q (q (w 0x73e43283208313 0x1c20ddc3250375 0x77c31140718202 0x28428441e5831e) (w 0x1340744203814e 0x75430e4209818e 0x1fb407f80148477 0x6a07fc0a1014e)) (q (w 0x92e21180dd0796 0x17fc17b834b0e45 0x17841e486310c5a 0x108c06e847b01ce) (w 0x92c1e585bd042a 0x98e21281d50c3a 0x2c42f0834b0375 0xcd421180dd0662))) (q (q (w 0x75430e824b04c6 0x98c19c85f7084a 0x17da058c1d50c3a 0x6ee0ea861d0672) (w 0xa0419882f9027d 0x1c5c07d8590827f 0x2c431d84250a1a 0x128a125c1d50696)) (q (w 0x25c26782091012 0x16442fb8103032a 0x39c2f0824b01e6 0x187421180dd0036) (w 0x1c5c21285bd03aa 0x18ec07385e10696 0x6c21285bd0162 0x75421180dd0c3a)))) (q (q (q (w 0xb8c192873a8497 0x11dc2de80b10c76 0x98e21281d50496 0x81c1fa82790b0d) (w 0xeec38783710712 0x1ba445c84070752 0x92c3e1826300ce 0x108c06e85bd0036)) (q (w 0x1874058863b042a 0x10942d285c903aa 0xfd417d81e08497 0x1ba20f0c407040e) (w 0x7841b883bb047e 0x108c06e821508ee 0x16942e487c3064a 0xb240ea861d084a))) (q (q (w 0x16942e483350662 0x108c06e8407084a 0x72a0f0c1d50c3a 0x8540f081cb8816) (w 0x108c06e84070496 0x72a0f0c1d50c3a 0x92c10a81e10376 0x187421180dd080e)) (q (w 0x72c06e41e183aa 0x75430e82150846 0x6ec1b240dd8496 0x11dc1a580dd064a) (w 0x37621281e10bc2 0x178406e83fb0e51 0x11dc23d842503c2 0xeac1e6862c81bb))))) (q (q (q (q (w 0x92c058863b01ba 0x75421281e10bc2 0x37608382088163 0x18fc29288bb0a45) (w 0x185c08a85508377 0x214c0df411583be 0x4416880f1021e 0xf8430b81df0342)) (q (w 0x682087c2bb0066 0x43e08781df022a 0x33c33a80330461 0x77c0d0810f019a) (w 0xd3413d40338c2e 0x42c0ef8550821f 0xf7a085c05f0126 0x1ba08ac3c10f8e))) (q (q (w 0x200c01c406f8202 0x68605487728073 0x68a0e5c34b0685 0x186c26f415982b2) (w 0x7c407988a70892 0x1fec07840bd817a 0x77e20a810a8347 0x42a0f0c701110d)) (q (w 0xfd408541f187f2 0x8fe22685f48413 0x1cca125c3b50215 0x2f4273426380be) (w 0x9ee02f881c84f3 0x170215dc05f0595 0xf840dc42c386a2 0xb261f082fc8373)))) (q (q (q (w 0x42a165c05f06c9 0xbe408542dd880e 0xbe617d810a85cb 0x42a17dc3ef0215) (w 0x6cc08541af835e 0x6c60d8810a8367 0x197a12fc05f04bd 0xf8436e42fd87c2)) (q (w 0xcc624b810a8613 0x42a19ac6e90215 0x101408543438dc2 0xd4602f88aa869f) (w 0x42a1a9c7b50215 0xf843f743658e3a 0xda61f087c086cf 0x1ffa1c4c4090215))) (q (q (w 0x17c3c8439587c2 0xed63d3810a8757 0x42a1dbc6630215 0x1c6c08543bd8e1a) (w 0xf1e3de810a877f 0x42a1eac3e110ed 0x17c22b437386e6 0xf6645c810a87af)) (q (w 0x42a1edc5390215 0x1d3c08541a98352 0xf7e02f88b487bb 0x254a1c2c05f0709) (w 0xf841b743e387c2 0xf9e1f0896086df 0x42a1f6c3e111f9 0x258c08543ef8f1e))))))) (q (q (q (q (q (q (w 0xcae195810a87e3 0x42a02ec05f00b9 0x17c128408f811e 0x3561f080d484a3) (w 0x42a0dfc3e1037d 0xf84034432f865e 0x6e00d810a80d3 0x42a0fcc05f03f1)) (q (w 0x13bc08543f391fe 0xfde261810a87eb 0x42a0cac1950215 0xf840e14085810a) (w 0x81e103810a8387 0x42a057c0af0215 0x17c33c43f98cce 0x95602f825487fb))) (q (q (w 0x24a07ec0fd0215 0xf84115409387c2 0x42c02f82608457 0x5be0b7810a84c3) (w 0x100a099c1330215 0xf8444243ff87c2 0xaf615e810a8807 0x392202c6510215)) (q (w 0x90c08540e587c2 0x5e60bc810a8487 0x42a1c9c3930215 0xaa4085415382a6) (w 0xd861b0810a8553 0x1ba0d5c3e10355 0x17c0f2406f80be 0x39e073810a80bf)))) (q (q (q (w 0x15fa085c13f0215 0xaac014413f8c2a 0xa614f833b062a 0x56a0f2c03302b5) (w 0x10940ad433b8aca 0x3640e8808887c3 0xc7c03e80b3061e 0x1fac0d983b505f2)) (q (w 0x209c28f407d8142 0x2ce034815a8113 0x164c2c580cb0a0d 0x3661b883dc8197) (w 0x2f20e8c3450595 0xc3e40580bd8202 0x140c192834d0595 0xf7607d8558876b))) (q (q (w 0x253a1dac503076a 0x4042ac440784fe 0x40c2ac440989c6 0x1036453883c8817) (w 0x140a207c8090939 0x102c26243dd87ba 0x3cc41e80b88817 0xf7420787408823)) (q (w 0x134028851e881f 0x103c03fc07f0827 0x103c0268410882b 0x1fe1ee840f00fe) (w 0x18403182f31139 0x18430d841280c3 0xce4301803f0d02 0x3cc2ae85630666))))) (q (q (q (q (w 0xf7201fc07f07ba 0x105405d4061881a 0xf7401f80f300c2 0x104c24e84a4807f) (w 0xfc01583dd01e6 0xae204840b081e 0x25da01fc0fb0a29 0x1412030c1470206)) (q (w 0xafa031c57101f6 0x30c28a407f864a 0xcce1e6801a8177 0x186c45384490a45) (w 0x9e4080885687bb 0x7416a85928813 0x14426482e7008a 0x1a942c8401d8caa))) (q (q (w 0x13444d80390ab2 0xf4429f801d0a46 0x1f0c034401d808a 0x19740ad85630aba) (w 0x24c19d40698126 0xe6a12bc25705ab 0xac16583e5067a 0x159c1d483fb0126)) (q (w 0xc943cb81f30aca 0x95c123846f0776 0x1a42b783b506aa 0x1a401588c680d3) (w 0xd2c081859a80d3 0x87429141f391d2 0x540818522843b 0xb9e032810c802b)))) (q (q (q (w 0xcee2b7868309f9 0xcf61c886b90b35 0x4bc098812b07d1 0x17521cdc15b06ab) (w 0x22541a981370a56 0x158c2eb819f005a 0x8040c4844d080a 0xdf414482870126)) (q (w 0x4bc098812b1016 0x10841cd818986aa 0xd543144201912a 0x4c4097812b0942) (w 0xc9405e81a486a7 0x17543fa83090416 0xd4c211841b0ac6 0x1284405837b0512))) (q (q (w 0xc26098812f0256 0x76429581ef0fe9 0xb444a8425026e 0x4bc098812b1016) (w 0xef40cf856306aa 0xdfc1bc8309080a 0x10140eb88d483b3 0x9f420243098262)) (q (w 0x4ac097820084fb 0x8dc13e82018262 0x4bc098812b1016 0x172c1aa802d0af2) (w 0x4ac25081d90792 0x7820ecc12f0262 0x4c41e5889506d6 0x172c0ae812f0256)))))) (q (q (q (q (q (w 0x7861aa802d0792 0x7640f083cb068d 0x126c12388e483c3 0xa2414381e10af2) (w 0xc0c04441d983b2 0x172c1eb82970082 0x93406b83470666 0xdfc09884690936)) (q (w 0x6c42bc837d025e 0x35e18481d5080a 0x78644c83390979 0x35a126c4210b91) (w 0xd5413140d78402 0x4c409580d70942 0x13c2100c579025e 0xa5c2f483390a02))) (q (q (w 0x12842bc837f0506 0xb40c7820101ae 0x4c4095880b06aa 0x35e0ec85cf025e) (w 0x158c20f81e10ba9 0xde412683bc8257 0x35e09580d706fe 0xd5406b81d90d81)) (q (w 0xbbc16f40d78312 0x22ca027c0d7009e 0x112c0ad412b8d62 0xcf41c88570825f) (w 0x62605883828263 0x7661a280e700cd 0x147a0f0c3070bd1 0x149414c87ed01b6)))) (q (q (q (w 0x2a403a82d10022 0x8ac1f840db814e 0xcec2cd420180ea 0x7bc06f86290402) (w 0x1642115c08b03b6 0x4dc30884f30fee 0x8042b7422b8456 0x12ec31481ef01be)) (q (w 0xb411585590ad2 0x2a4168801106e2 0x5d43aa81d88403 0x159430e835d05da) (w 0x1f2437a806683b3 0x1874453869301ce 0xb9414581d90aca 0xacc100863b0aca))) (q (q (w 0x9cc18b80db056a 0xf2c15780a905ee 0x109425140db81ae 0x36e04b80da83b3) (w 0x7bc1ed83630c7d 0xfec1b681db0406 0x14a40f485250fda 0x4dc1e683cb0412)) (q (w 0x147c08e84a3084a 0x1d4139808b0fc6 0x4401683170152 0x24240d641db85a2) (w 0x80e1e6839c8403 0xf6c0a98389041d 0x19c1ed83b70c56 0x13c1ae81910d6a))))) (q (q (q (q (w 0x187431d809705ca 0xdc410181ad0c5a 0xf2c16f83cd05c2 0x2a403a827300ae) (w 0x36c18d802d062e 0x76a008c2d10022 0x802008c011014e 0xf3432080a90aca)) (q (w 0xc1414280e50796 0x4603a80110592 0x4406dc05501fd 0x3fc09086da81cb) (w 0x9fc1628097014e 0xb6c076803d056e 0x44079807504e6 0x15c072403d879a))) (q (q (w 0xf601e831b05be 0x9cc17881e105dd 0x3dc0d640e581ae 0x8ec07284be81ff) (w 0x2a4015809701fe 0x4401e83cb079a 0x49418740e5862e 0x39406381230242)) (q (w 0xb640768097014e 0x1d400880f3007a 0xc04033401184e6 0xf631d862d06ba) (w 0xa2a03ac2c90035 0x35c30140e581ae 0x1e06b800681ff 0x1ec2090c0d70f85)))) (q (q (q (w 0x35c403412381ae 0x64606b8872824b 0x66a011c0d70045 0x35c179419b81ae) (w 0x35e06b814e835b 0xa3a0a7c22f0529 0x76e09682050046 0x1d0a0f0c2b30249)) (q (w 0x1502100c26b04d2 0x109413682670bf2 0x99c16942038b46 0x83e2d5820984d2) (w 0x16da115c39f0b4d 0x8a42a042018402 0x39c3d58120849b 0x16cc0a4826385ba))) (q (q (w 0x994134824d083a 0x52610085a304d6 0x524101817d0ab5 0x156a100c20f0293) (w 0x806100820301fa 0x9a411583cd0b39 0x8042b9845904da 0x5242d582090a82)) (q (w 0xafc19281a08293 0x80621085a28343 0xfaa104c2d30b55 0x83e0a4826b04da) (w 0x100c2ce83c90411 0x52413482670076 0x83a104c2030ab6 0x5240cf82090402))))))))) (q (q (q (q (q (q (q (q (w 0x168c21083868403 0x4d40a4826d04ce 0x156c054820103da 0xb441e741358406) (w 0x229c29141498732 0x6c131420182e6 0x16241d5854d0407 0xac40ae869105a2)) (q (w 0xe320a4c14908b2 0xd2c13d84610672 0x2a405182010992 0x802104c2d10a9a) (w 0x8241144201849e 0xb440a4859b0196 0x32e22c82b10732 0x164406583e10ab1))) (q (q (w 0x1a006c459001a 0x8c08c40cb8632 0x3c2011c16302c2 0x28431f414980a2) (w 0xb1c0f54209814e 0x8e3c681630046 0xeec1d1834f01c9 0xc7c17c8118841f)) (q (w 0x9fc07f809b054a 0x24c1d283608137 0x8ac05381188457 0x235a126c5ad02c6) (w 0xbc086426388fa 0x100409d80430286 0x1844131802901de 0x11f4016816102ae)))) (q (q (q (w 0xc84092809b0502 0xa44049824d0646 0x8ac2d681630232 0x10c173402f84fe) (w 0xaf444e815501de 0xaac0178023035e 0xa44126829d0642 0x9fc04d822b0232)) (q (w 0x16b4049816102c6 0x23042694023921e 0x46405380f100a2 0x58c0ab822300fa) (w 0x16542e085ad005a 0x83c00d847d08de 0x16b40118093121e 0x24c0594023879a))) (q (q (w 0x10e08382ac805f 0x26e18f830b053d 0x2c002824f0edd 0xff2059c09f018a) (w 0x1874114412581ea 0x32e0ed80ca8277 0x18a20a1c21f03c9 0xcc16a41558066)) (q (w 0x1c0c8871882c3 0x7a40d785e28323 0xfcc0c841db8806 0x1b5c09c890f0046) (w 0x76c05481af0686 0x92a0c8c09302be 0x38429283cd0142 0x8c11640a18126))))) (q (q (q (q (w 0x7d407a825e81c3 0x3d6019851109ee 0x202419c866904a9 0x89c016822f01ea) (w 0x15a406480a70642 0x165407080a10322 0x3cc0a740e18066 0x6442b480ef044e)) (q (w 0xeec19a85ed0066 0xa44012802101ca 0x6c047859501c2 0x8c05085ad121e) (w 0x23e1e6890a804b 0x15a404b825d09ed 0x14ac2f640a18322 0x165405087e9010a))) (q (q (w 0x6740e48511045e 0x16b408d802d0c22 0x8c0c88569121e 0x23c01281b3033e) (w 0x8e01980931216 0x165435880f31229 0x8bc110814901d6 0x12b2050c033005a)) (q (w 0xf642ca85ed0322 0x243c2d685fb0142 0x23c012819f0036 0x8c00180931216) (w 0x9631d81e48047 0x24c0f2408f8046 0x42402a80e88143 0x16c40b813e81c3)))) (q (q (q (w 0x3cc08481050256 0xcc2ca800b000a 0x129c0af815a80b7 0x65202dc03300b6) (w 0x39611d84230672 0x205c00081590afd 0x1a9402280470092 0x1ac0ca85db0c22)) (q (w 0x15a401685cd0a5a 0xe12000c1350066 0x419c83750206 0x16c07084d30d62) (w 0x16542b4802d01ca 0x172000c033011a 0x60008005013a 0x184c07d81970595))) (q (q (w 0x1e406285950a22 0xd42000c08d0002 0x56a023c57f02be 0x12622c803312be) (w 0x56a02dc3cd0551 0x1164024805b0c76 0x3cc30d40498066 0x30c10c812480d7)) (q (w 0x116410a8511027e 0x2c41ef408d8b2a 0x3140598568818b 0xf1c10940498092) (w 0x27c04640e1876e 0x6024800109ee 0x600080c50ad1 0x126066842300f9)))))) (q (q (q (q (q (w 0x15fc024802302b5 0xeba024c0330002 0x2c0098005045e 0x97c000857f019a) (w 0x15a43c6803903de 0x143f580f30092 0x601980010afe 0x60a005c02302bd)) (q (w 0xcc0c040238066 0x1f601988248093 0x97a046c0331165 0xcc39840c58066) (w 0x3d601981dc81d3 0x9da07dc0330cf9 0xcc0164103826a 0x46e019888e805b))) (q (q (w 0x4ba092c033116d 0xcc017412b8066 0x184c3d28594805f 0xf62019c2470a22) (w 0x6942f7803303a2 0x4be07b81e48067 0x4d600583f50049 0x16543348431125d)) (q (w 0x53e32b81e4827f 0x4d618f82f90269 0xc8409a82430049 0x2c0a740258016) (w 0x4fc01283250066 0x2c054808e8017 0x9c00f82de8017 0xce0ea8188804b)))) (q (q (q (w 0x15fa047c0ab107d 0x8140b540ab90b6 0xf8c0f2413584b2 0x53e20181e4827f) (w 0x8a0acc56503c9 0x4c2011c8390702 0x92a0adc0cf018e 0x1f20b5c09f00b6)) (q (w 0x24940f2418183de 0xfe40a9818a8307 0x3d404580f082a7 0x109412d8137008a) (w 0x147c0cf8225005a 0x4740ab816f03e2 0x22e251811904e6 0x128c04584210141))) (q (q (w 0x3d632d83f68117 0x3cc022835f0061 0x230442480490996 0x1da429181ef031e) (w 0xaec28f40318a4e 0x4f407a81ab0062 0x49c0b8816d0a4a 0x5941e483cd025a)) (q (w 0x22c290802d02d2 0x792018c11902ae 0x4c0184049884a 0x6f414d81408117) (w 0x1f6046807d1026 0x87c07ac03303c9 0x49e11d81e4823b 0x4b622681d903c9))))) (q (q (q (q (w 0x1e8c17b81f30681 0x18407980eb0182 0x1441868431014e 0xac0308126826f) (w 0x50619c84fe827b 0xbec172807502f5 0x70c27f80b5000e 0x7ac04c81ed011e)) (q (w 0xc342188137027a 0x16400f8051000a 0x7e07980a70282 0x84407182cd08e5) (w 0x14c12481230172 0x3fc18681370102 0x7c09480bf066e 0x144053800901e6))) (q (q (w 0xffc1914017802e 0x5c077401f8642 0x112200bc0a701e6 0x5e00b838d01e6) (w 0x8a420d803f05f9 0x1e43d78339005a 0x79201fc40901a2 0xfc125405181ca)) (q (w 0x102404b830d00aa 0x25c07980ef01a2 0x14410e403f8812 0x3cc01f885f0056) (w 0x3ba01fc409002e 0x25c186803f009a 0xaa01fc0f30812 0x14601f804301ea)))) (q (q (q (w 0xa9c00b806b0029 0x1441c6809701e6 0x1e4164403f807e 0x14e19c80e680a3) (w 0xfa035c0910495 0x116403140758766 0xf3403583b101ba 0xfc00b80f700c2)) (q (w 0xfc0498075012e 0x25c0ff80ea807f 0xfc00b80f30812 0xe3408083dc802f) (w 0xfc00b843104f2 0x1fac096401781e6 0x67410480430a3e 0x29c08387eb0062))) (q (q (w 0x8a2018c8a70226 0x147c1d8802d0162 0x186c45384490a42 0xc60188043020e) (w 0xb201fc3bb0669 0x8cc17a40619092 0x186030815e80c7 0x20e2035c19f04c1)) (q (w 0x63c03182e300fa 0x1d62a681e480c7 0xc4203cc3ad0aed 0x6c029407d845e) (w 0xfc09080e680a7 0x20610f8158807f 0x23e22380d704dd 0x15ba048c7550bc1))))))) (q (q (q (q (q (q (w 0xd2c13d40a782aa 0xedc0eb82068163 0x24007808a816b 0xcc0a3811a8117) (w 0x4ec0fb80608173 0x5c0ea802d0172 0x7540f1813a80c3 0x1861e4802d00c2)) (q (w 0xfa05cc031099d 0x50c030403f8036 0x22c1d340338066 0x2d2030c27504e2) (w 0xefa045c3b7117a 0x2d6188822f071e 0x47409380330cd9 0x2fe00881528067))) (q (q (w 0xcc30e89390451 0x5cc3c540d7805a 0x38e052814901bb 0x1664423805d0992) (w 0xd9a072c5950b22 0x2a431386d700ee 0x3d601d813e80ef 0x6c436b40ff81ae)) (q (w 0xec03a409f813e 0xec0f2407581ae 0x14cc17a403b81ae 0x2a40448737018e) (w 0x195c4a6818f00b6 0x1d407f80330076 0x9201dc02d01ae 0x101c3008029056e)))) (q (q (q (w 0x52c14980d1020a 0x29402c84e10d2e 0xf3401d8003000a 0xe1e5801701ae) (w 0x154100835f0811 0x1022012c0f301f2 0xa6079830d064e 0xa01dc0810005)) (q (w 0xd9438f40598286 0xc540f0804e80eb 0x81c03a801102a6 0x1d60988310809f) (w 0x154039860b00fd 0x2a403b83670dae 0xec02080590842 0x22c2b7403b8006))) (q (q (w 0x15642ab85691176 0xec001802d0066 0x43202ac3cd06e2 0x1db40278339018e) (w 0x2a404481530e6e 0xcc16e832b015e 0x86a027c0030082 0x132439b82010182)) (q (w 0x251c02d80a90112 0x15c42ca85930b36 0xc020802d0066 0xf341b88055009e) (w 0xd2c05540598076 0x148402b862702b6 0x13c00180410b0a 0xec1e6837100aa))))) (q (q (q (q (w 0x3040ad825080b7 0x16410f80a90c4e 0x13c02d81bb00ae 0x1041e6803b06e2) (w 0x27c016800300aa 0xc01d80550082 0x1c41e140038796 0x2154324801507a6)) (q (w 0x25ec014802501a6 0xc019802b01e6 0x562c4803f0007 0x171a012c9490b35) (w 0x20e2014c5770efa 0x1a40c788490d96 0xb441b805f0ada 0xcc2b485590006))) (q (q (w 0xb40bb81828077 0x204c2178838809f 0x114c0a680791092 0x60c0c7804f1302) (w 0x18a027c003005a 0xbf421085830a6a 0xb402783ed0836 0x1560a1804f8006)) (q (w 0x15602a84210b21 0x4d40dc848503cd 0x2a41b4801f0542 0x15dc0e682f480af) (w 0x121418940598006 0x18e0e9877280b7 0x2cc02c82e300b6 0x63c054800300ae)))) (q (q (q (w 0xec016804f00aa 0x1564ae81e4809f 0x189c30a80c104a1 0x165435986350086) (w 0xb5a02bc0a90002 0x1662e086ab0586 0x16402186151229 0x2a400f828d00ae)) (q (w 0x42bf8595005a 0xec027897f0006 0x1df405a856e8003 0x157c0c789390276) (w 0xc01985590aae 0xb8c1c581868077 0xc4b2897d03c6 0x25d406e8626809f))) (q (q (w 0x17c2ef8023008a 0x13c0f2852f05c6 0xec02e80e5031e 0x13e001802d0002) (w 0x342c980150049 0xb400185710b16 0xf3a00ac04f0002 0x50c0274057807e)) (q (w 0xa6001802880b3 0xa402580230121 0x10c355835b00b2 0x540c7805700ea) (w 0x401d865b009e 0x11a00ac003005a 0x1df2011c0150cae 0x542bf85951136)))))) (q (q (q (q (q (w 0x30c1284029805a 0x87c01480430a22 0x15c2f782370152 0x16b401985690046) (w 0x16542bf80030002 0x9c1b44001802a 0x2a4051801f037e 0x5c00040158006)) (q (w 0x217401b882a8003 0x8e105885f06be 0x9e420481010401 0x8e079896b0046) (w 0x2541af839507dd 0x21540c980c70416 0x3cc011830d071a 0x7aa011c0330056))) (q (q (w 0x82c19c88f9039e 0xae081811e8053 0x95a01bc18d0119 0x5f40004015802a) (w 0x26403784f28077 0x20c20e8007099e 0x135c4ba8358800f 0xb443785d9000e)) (q (w 0x153400083c90726 0xc00a801b129a 0x107417485e0800f 0x135c3ac85f48087) (w 0x25342a680070086 0xec0f2802d0062 0xbec36b400781ae 0x38c42740478fd2)))) (q (q (q (w 0x5741e288c1008e 0xb431885d90352 0x2a429780010792 0x253400380030036) (w 0x5401d81e50a9a 0x2ec128404781ae 0x1c29980470086 0x7942a6894d0152)) (q (w 0x131a003c0d70076 0xb0201dc5850162 0x1a021c517105e 0xc44774007802e) (w 0x1c00a80010406 0xcc00185570ab2 0x1ac11c4047805a 0x400182030ade))) (q (q (w 0x156411a8015000e 0x11c28185570186 0x3401640478066 0xc2b8858b0b26) (w 0xea006c0010792 0x1c01182030062 0xc2bb80150002 0x5400182028097)) (q (w 0x1332027c001000e 0x5fc11b8023006e 0x1c1e4802d009e 0x3402580030002) (w 0x67c0e08626806f 0xac40e582170182 0x8dc05488c109a2 0x15c0ae835680af))))) (q (q (q (q (w 0xf240bf803700af 0xc027804b001a 0x401680470062 0x1fa44368626806f) (w 0x15dc01d80e30c6a 0x13c3e48023043e 0x540b58003006e 0x8e00380470152)) (q (w 0x142c2e387ad0b7d 0x54400c81ea8077 0x189c01a819b00ca 0x18d40d686590dae) (w 0xec021805701c6 0x42c0b580290046 0xb406c800d0152 0xf2401b804f0006))) (q (q (w 0x400a8047000e 0xcc32d855c8003 0xe0d380018002 0x2003c1630001) (w 0x884000400d819e 0x660648000802b 0x2011c0cd0001 0x6bc0004033845a)) (q (w 0xde1228000806b 0x201dc3310001 0x1d9c00040438686 0x12e4018000808f) (w 0x2027c8350001 0xdcc0004057877a 0x16e120800080b3 0x202ec3b90001)))) (q (q (q (w 0x6dc000405f83fa 0x1a6200800080cb 0x2035c4c10001 0x1abc000406f8862) (w 0x1ce118800080e3 0x203ac19d0001 0x3f400040778392 0x206099800080f3)) (q (w 0x2041c2bd0001 0x1e5c000408b8486 0x26619780008123 0x201cc0390001) (w 0x2294000409f85d6 0x2ae32580008147 0x200ec01d0001 0x2c00040af8196))) (q (q (w 0xc7c38f80508003 0x3b4026805c8017 0x2c6083809e80a3 0x2bc21e80370f25) (w 0x189c02780730016 0xf3c02d80a90c6a 0x35408c400b82c2 0x3ac0868075000e)) (q (w 0x444054809d0c4e 0x3540774007879e 0x3400c8827021a 0x444054809d000e) (w 0x1e049800b02b2 0x682005c01d0b29 0x2841f3895f05c6 0x1c5c4af401d82c2)))))))) (q (q (q (q (q (q (w 0x24c0f287c907ce 0x1e003801d0032 0x159400383cd029d 0x1cdc02d8826803b) (w 0x1c00e80410152 0x340118826806f 0x1c00e8041006e 0x760178007802e)) (q (w 0x11c03588810095 0xb8c031402f80ca 0x1c05481e507da 0x24c02a8093003a) (w 0x7400380f5000e 0x1064ae80a0806f 0xb40c7818100e5 0x740068023015a))) (q (q (w 0x1040038037030a 0x2a003c017000e 0x3b40e3885f017a 0xf24003401d81e6) (w 0x16c05481be806f 0x8400f404182c2 0x10400280a501e2 0xf2c003400582c2)) (q (w 0x452002c0050043 0x10605783c1067e 0xf5423687e70135 0x5403980d506de) (w 0x7c01381ed0006 0x8c0ea800d0112 0x66408640038152 0xc05780290082)))) (q (q (q (w 0xa440398019000e 0x7b400a80d501de 0x34044801f004e 0xe054802303aa) (w 0x7941f387b9059d 0x6406080030f92 0xdc0b080050126 0x36c07640038042)) (q (w 0x1607980ab01d6 0x1ea003c8490001 0x164401f801f884a 0x1fc07340218006) (w 0xe8400180170036 0x162c0018001004a 0x10940954025802e 0x94101859b0b22))) (q (q (w 0x8600180210b26 0x4bc012c3c906ed 0x156401080df0cc2 0x226c47186a48043) (w 0x2c02580ec804f 0x5e423d807a8017 0xbdc491801b0682 0x2bc35e80690182)) (q (w 0xe402180810106 0x6e00180210152 0x2a40f381ef0049 0x6c0018021006a) (w 0xdc407081de804b 0xe402181e70272 0x6c01280350152 0x120a00dc0030042))))) (q (q (q (q (w 0x863f682090696 0x5c010807d00ed 0xcc02288448043 0x68c042802d01e2) (w 0xb400d8001031e 0x6449f40258006 0x6c0168021004a 0xc01f8001002e)) (q (w 0x6c000818f036a 0x1a010c003005a 0xb400d8003002e 0x861e7802101be) (w 0x9ec06280b904a5 0x19c21281f50696 0x9600b812f126a 0x232014c01701f5))) (q (q (w 0xcb404782b90056 0xb2c00b83250652 0x8f401481ef03f6 0x9ec26280310a06) (w 0x1584271856f0696 0x5c01680250a3a 0x7e400183c90406 0x8400d83c901ee)) (q (w 0xf2430e812e804b 0x1a010c0250042 0xc01a802d02ce 0xdc40a280e0800f) (w 0xd4054804303ce 0x6a012c0030042 0x72003c021000e 0x8400384090032)))) (q (q (q (w 0x6e1e48024800f 0x15c0ef843d0639 0x8c08b83710116 0x2a4038804303ce) (w 0xf2400180350132 0x1e01080070036 0x1242c8401b879a 0x1c16880790ab2)) (q (w 0x2440e2401d8006 0x1bdc010c345069a 0x54c192801d02ee 0xb74103801101ee) (w 0xb400382d100f2 0xc00d83710002 0x164c22a801c804b 0x9406f88490036))) (q (q (w 0xb4403c802d0002 0x1c1e58003000e 0x963fb802c803b 0x1fc200fc01f0b21) (w 0x6402580150526 0x164008865501e2 0xb4416e83b7040e 0x156200ac3710006)) (q (w 0xc1688079003e 0x56003801b002a 0x30439b84e100b9 0x40bb80210682) (w 0x16417b801101ee 0x1e401682dd040e 0xc1e5837105a2 0x7e48481e48023)))))) (q (q (q (q (q (w 0x6c00380150022 0x24d401280148043 0x1e401083cb0c76 0x96001800705a2) (w 0xd2c05185190931 0x18b40088067007a 0x8431d818f0036 0x1c1e582d100f2)) (q (w 0x9401680150006 0x6c00e89088023 0x5430e81e4802b 0xc16880790022) (w 0x642044011800e 0x160038011000a 0x81c19c80bf00a5 0x1e1b880050006))) (q (q (w 0x1c00183cd007d 0x149c4488716800f 0xc000806d009a 0x2c4002805f1012) (w 0x156401385908023 0x145408784d6802b 0xc037800101d2 0x54355889b000a)) (q (w 0x41404f4015805a 0x4400a4019800a 0x142008c3cd000e 0x424404805f005e) (w 0xd2200dc005005a 0x16642ca84c905da 0x118a00ec89b0b22 0x7a44958397118a)))) (q (q (q (w 0x4400d801d03ca 0x1e01680070c3a 0x21a000c0030001 0xce408583210546) (w 0x424001809700de 0x46002805f1012 0x1f240ba401b879a 0x1aac003800500de)) (q (w 0x49200dc3cd0036 0x63c11f80a703ee 0x17c000800b0276 0xb400281091012) (w 0x54000c61d000e 0x42005c3cd0036 0x6002800105fe 0x1c484803d03c9))) (q (q (w 0xb4000889b0016 0x22443dc4001802e 0x30400685290a4e 0x2024084801900a2) (w 0x187400f800500be 0xbfc00083c90022 0xf240004007800a 0x4600182028017)) (q (w 0x7941ae827b0c19 0x1bc19c87c9073a 0x2c0088007000a 0x2c09740078002) (w 0x41e580070c3a 0x2dc3dd4001802e 0x2b4041808b06be 0x79c323800d0046))))) (q (q (q (w 0x401a80950102 0x9d4000c0050006 0x1600480008007 0x2003c2730001) (w 0x4c0004009801e 0x109401d855c8017 0x400180070842 0x16d440d8588801b)) (q (w 0x1842dc83a9040e 0x1494049820d089a 0x1c00180010b4a 0x794002800b0012) (w 0xb400085a5001a 0xc1e4820c8007 0x342d240038002 0x181e50002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h45 h48 h79 h87 h95 h96 h107 h109 h112 h115 h123 h125 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u111 := (R u127 (R u107 (R u79 Z2427 79) 107) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2576914 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1413,Z2978,(R (R u1 Z18 1) u2 2)⟩,⟨Z497,(R u98 Z1736 98),(R (R u63 (R (R Z3247 u47 47) u55 55) 63) u191 191),Z497⟩,⟨(R u48 Z796 48),(R u34 Z2134 34),(R Z3943 u87 87),(R u48 Z796 48)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2603,Z4062,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z127 65),Z1479,(R u63 Z3029 63),(R u65 Z127 65)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u98 Z1828 98),Z3493,(R u107 (R u79 Z551 79) 107)⟩,⟨(R u82 Z901 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3986,(R u82 Z901 82)⟩,⟨Z1239,(R u119 Z2727 119),Z4090,Z1239⟩⟩,⟨⟨Z289,Z1533,(R (R Z3118 u123 123) u128 128),Z289⟩,⟨Z618,(R u98 Z1936 98),Z3899,Z618⟩,⟨(R u18 Z985 18),(R (R (R u45 Z2299 45) u47 47) u173 173),(R Z4020 u87 87),(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),Z2794,Z4110,(R u18 Z1306 18)⟩⟩,⟨⟨Z400,(R Z1630 u160 160),(R Z3200 u190 190),Z400⟩,⟨Z722,Z2011,(R Z3922 u87 87),Z722⟩,⟨Z1058,(R u48 Z2448 48),Z4042,Z1058⟩,⟨Z1370,Z2912,(R Z4157 u115 115),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1429,Z2995,(R u65 Z27 65)⟩,⟨(R Z511 u66 66),(R u98 Z1742 98),(R u63 Z3268 63),(R Z511 u66 66)⟩,⟨(R u79 Z808 79),(R u98 Z2152 98),Z3948,(R u79 Z808 79)⟩,⟨Z1184,Z2647,(R Z4066 u96 96),Z1184⟩⟩,⟨⟨Z139,(R (R Z1496 u95 95) u125 125),Z3074,Z139⟩,⟨(R u107 (R u79 Z557 79) 107),(R u98 Z1839 98),Z3635,(R u107 (R u79 Z557 79) 107)⟩,⟨(R u82 Z907 82),(R u48 Z2236 48),(R Z4006 u115 115),(R u82 Z907 82)⟩,⟨Z1265,Z2753,Z4094,Z1265⟩⟩,⟨⟨Z306,Z1545,(R u63 Z3125 63),Z306⟩,⟨(R u79 Z647 79),(R u98 Z1948 98),(R Z3903 u96 96),(R u79 Z647 79)⟩,⟨(R u82 Z1000 82),(R u48 (R u45 Z2331 45) 48),(R Z4027 u87 87),(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2834 119) 127),(R Z4142 u115 115),(R u82 Z1323 82)⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1666 1) 34),(R (R Z3224 u125 125) u128 128),Z405⟩,⟨(R (R u79 Z772 79) u111 111),(R u48 Z2025 48),Z3926,(R (R u79 Z772 79) u111 111)⟩,⟨(R Z1075 u87 87),(R (R u48 (R Z2460 u47 47) 48) u176 176),Z4046,(R Z1075 u87 87)⟩,⟨(R Z1391 u123 123),(R Z2935 u185 185),Z4161,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1442 u96 96),Z3004,(R u65 Z31 65)⟩,⟨(R u107 Z542 107),(R u107 Z1781 107),(R u63 (R u48 Z3272 48) 63),(R u107 Z542 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3957,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,Z2691,(R (R Z4073 u96 96) u115 115),Z1192⟩⟩,⟨⟨(R Z191 u66 66),Z1501,(R Z3092 u188 188),(R Z191 u66 66)⟩,⟨Z597,(R u45 Z1866 45),Z3773,Z597⟩,⟨(R u82 Z914 82),(R u107 Z2252 107),Z4011,(R u82 Z914 82)⟩,⟨Z1277,Z2768,Z4098,Z1277⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1557 63),(R u63 (R u45 Z3136 45) 63),(R u79 Z331 79)⟩,⟨(R Z669 u109 109),Z1958,Z3913,(R Z669 u109 109)⟩,⟨(R u82 Z1010 82),(R u48 Z2345 48),(R Z4031 u87 87),(R u82 Z1010 82)⟩,⟨(R u82 Z1331 82),Z2859,Z4147,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1692 65) 98),(R Z3228 u125 125),(R u65 Z443 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2044,Z3933,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R u34 (R u18 Z2551 18) 34),(R Z4050 u96 96),(R u82 Z1108 82)⟩,⟨Z1395,Z2958,Z4165,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1470 u157 157),Z3017,(R u65 Z117 65)⟩,⟨Z546,(R u34 Z1810 34),Z3318,Z546⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2205 107),(R Z3981 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,Z2700,(R Z4077 u96 96),Z1224⟩⟩,⟨⟨(R u65 Z232 65),Z1510,Z3111,(R u65 Z232 65)⟩,⟨Z612,Z1905,Z3848,Z612⟩,⟨Z951,(R u107 Z2259 107),Z4016,Z951⟩,⟨Z1286,Z2782,Z4102,Z1286⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z1568 63),(R u63 (R u45 Z3140 45) 63),(R u79 Z344 79)⟩,⟨Z709,(R u119 Z1994 119),Z3917,Z709⟩,⟨Z1025,(R (R Z2377 u109 109) u112 112),(R Z4035 u96 96),Z1025⟩,⟨(R Z1363 u155 155),(R (R Z2884 u55 55) u184 184),(R Z4153 u115 115),(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1730 98),(R u63 Z3236 63),(R u65 Z450 65)⟩,⟨(R u48 Z792 48),(R u107 Z2093 107),Z3937,(R u48 Z792 48)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2577 82) 98),Z4058,(R u82 Z1120 82)⟩,⟨Z1404,(R (R Z2964 u123 123) u125 125),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1423,Z2989,(R u65 Z24 65)⟩,⟨Z498,(R u98 Z1737 98),(R u63 Z3265 63),Z498⟩,⟨(R u48 Z797 48),(R u98 Z2145 98),Z3944,(R u48 Z797 48)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R Z2615 u55 55) u179 179),Z4063,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z128 65),Z1481,(R u63 Z3031 63),(R u65 Z128 65)⟩,⟨(R u107 Z554 107),(R u98 Z1829 98),Z3495,(R u107 Z554 107)⟩,⟨(R u82 Z902 82),(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3988 u96 96),(R u82 Z902 82)⟩,⟨Z1248,Z2733,(R Z4091 u115 115),Z1248⟩⟩,⟨⟨(R Z298 u66 66),Z1534,(R (R Z3119 u123 123) u128 128),(R Z298 u66 66)⟩,⟨(R u45 Z628 45),(R u98 Z1937 98),(R Z3900 u87 87),(R u45 Z628 45)⟩,⟨(R u82 Z997 82),(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z4021 u87 87),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2795,Z4111,(R u82 Z1316 82)⟩⟩,⟨⟨Z401,(R Z1631 u160 160),(R Z3201 u190 190),Z401⟩,⟨Z723,(R u48 Z2019 48),Z3923,Z723⟩,⟨Z1069,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z4043,Z1069⟩,⟨(R Z1388 u95 95),Z2919,Z4158,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,Z2997,(R u65 Z28 65)⟩,⟨Z512,(R u98 (R Z1745 u66 66) 98),(R u63 Z3269 63),Z512⟩,⟨Z814,(R u98 Z2154 98),Z3949,Z814⟩,⟨Z1187,Z2652,(R Z4067 u96 96),Z1187⟩⟩,⟨⟨Z172,(R (R Z1497 u95 95) u125 125),Z3075,Z172⟩,⟨(R u107 Z558 107),(R u98 Z1840 98),Z3639,(R u107 Z558 107)⟩,⟨(R u82 Z909 82),(R u48 Z2240 48),Z4008,(R u82 Z909 82)⟩,⟨Z1268,Z2755,Z4095,Z1268⟩⟩,⟨⟨Z310,Z1546,(R u63 Z3126 63),Z310⟩,⟨Z652,(R u98 Z1949 98),Z3905,Z652⟩,⟨(R u82 Z1007 82),(R u48 (R u45 Z2332 45) 48),(R (R Z4028 u87 87) u115 115),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2840 119) 127),Z4144,(R u82 Z1325 82)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),(R (R Z3225 u125 125) u128 128),Z406⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u48 Z2028 48),Z3927,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2499,Z4047,(R u18 Z1089 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2938 u185 185),Z4162,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1446 u96 96),Z3013,(R u65 Z32 65)⟩,⟨(R u79 Z543 79),(R u107 Z1790 107),(R u63 Z3273 63),(R u79 Z543 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2166,Z3958,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1197,Z2693,(R Z4074 u96 96),Z1197⟩⟩,⟨⟨(R u65 Z221 65),Z1502,(R Z3093 u188 188),(R u65 Z221 65)⟩,⟨Z604,Z1882,Z3800,Z604⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2253 107),Z4012,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1280,Z2778,Z4099,Z1280⟩⟩,⟨⟨Z333,(R u63 Z1560 63),(R u63 Z3137 63),Z333⟩,⟨Z671,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3914,Z671⟩,⟨(R u82 Z1011 82),Z2374,(R Z4032 u87 87),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2880 u55 55) u184 184),Z4148,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),(R Z3229 u128 128),(R u65 Z446 65)⟩,⟨Z777,Z2053,(R Z3934 u115 115),Z777⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2557 18) 34),Z4051,(R u82 Z1109 82)⟩,⟨Z1399,(R (R Z2959 u123 123) u125 125),Z4166,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1471 u157 157),(R u63 Z3019 63),(R u65 Z118 65)⟩,⟨(R u107 Z547 107),(R u34 Z1813 34),Z3324,(R u107 Z547 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2211 107),(R Z3982 u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1227,(R (R Z2721 u55 55) u181 181),(R Z4078 u96 96),Z1227⟩⟩,⟨⟨(R u65 Z237 65),Z1513,Z3112,(R u65 Z237 65)⟩,⟨Z613,(R u34 Z1906 34),Z3854,Z613⟩,⟨(R (R Z965 u87 87) u115 115),(R Z2275 u112 112),(R Z4017 u87 87),(R (R Z965 u87 87) u115 115)⟩,⟨(R u18 Z1297 18),Z2787,Z4107,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z349 u87 87),(R u63 Z1571 63),Z3177,(R Z349 u87 87)⟩,⟨Z713,(R u119 Z2000 119),Z3918,Z713⟩,⟨Z1027,(R (R Z2378 u109 109) u112 112),Z4036,Z1027⟩,⟨(R Z1366 u155 155),(R u119 Z2889 119),(R Z4154 u115 115),(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1731 98),(R u63 Z3237 63),(R u65 Z452 65)⟩,⟨(R u48 Z793 48),(R u107 Z2106 107),Z3938,(R u48 Z793 48)⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2583 82) 98),(R Z4059 u115 115),(R u82 Z1121 82)⟩,⟨Z1406,Z2965,Z1406,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1424,Z2990,(R u65 Z25 65)⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),(R u63 Z3266 63),(R Z509 u66 66)⟩,⟨(R u79 Z804 79),(R u98 Z2148 98),Z3945,(R u79 Z804 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R Z2616 u55 55) u179 179),Z4064,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z129 65),Z1490,(R u63 Z3036 63),(R u65 Z129 65)⟩,⟨(R u79 Z555 79),(R u98 Z1836 98),Z3496,(R u79 Z555 79)⟩,⟨(R u82 Z903 82),Z2223,Z3992,(R u82 Z903 82)⟩,⟨Z1260,(R u119 Z2739 119),(R Z4092 u115 115),Z1260⟩⟩,⟨⟨Z300,Z1535,(R (R Z3120 u123 123) u128 128),Z300⟩,⟨(R u79 Z645 79),(R u98 Z1938 98),Z3901,(R u79 Z645 79)⟩,⟨(R u82 Z998 82),Z2329,(R Z4022 u87 87),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2799,Z4112,(R u82 Z1319 82)⟩⟩,⟨⟨Z402,Z1659,Z3222,Z402⟩,⟨(R u79 Z752 79),(R u48 Z2020 48),Z3924,(R u79 Z752 79)⟩,⟨(R Z1070 u87 87),(R (R u48 (R Z2458 u47 47) 48) u176 176),(R Z4044 u115 115),(R Z1070 u87 87)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2933 u185 185),Z4159,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1436,Z2998,(R u65 Z29 65)⟩,⟨(R u79 Z539 79),Z1746,(R u63 (R u48 Z3270 48) 63),(R u79 Z539 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2157 98),(R Z3955 u115 115),(R (R Z829 u96 96) u112 112)⟩,⟨Z1190,Z2671,(R Z4071 u96 96),Z1190⟩⟩,⟨⟨Z184,(R (R Z1499 u95 95) u125 125),Z3087,Z184⟩,⟨Z565,(R u98 Z1841 98),Z3641,Z565⟩,⟨(R u82 Z910 82),(R u48 Z2241 48),Z4009,(R u82 Z910 82)⟩,⟨Z1273,Z2757,Z4096,Z1273⟩⟩,⟨⟨(R u79 Z328 79),(R Z1547 u96 96),(R u63 (R u45 Z3127 45) 63),(R u79 Z328 79)⟩,⟨(R u79 Z656 79),(R u98 Z1950 98),Z3906,(R u79 Z656 79)⟩,⟨(R u82 Z1008 82),(R u48 (R u45 Z2333 45) 48),(R Z4029 u87 87),(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),(R u127 (R u119 Z2846 119) 127),Z4145,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),(R (R Z3226 u125 125) u128 128),(R u1 Z420 1)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u48 Z2031 48),Z3928,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2513,Z4048,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2946,Z4163,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1447,Z3015,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z544 79),(R Z1795 u115 115),(R u63 (R u48 Z3274 48) 63),(R u79 Z544 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2198 107),Z3959,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1200,(R Z2696 u115 115),(R Z4075 u96 96),Z1200⟩⟩,⟨⟨(R u65 Z225 65),Z1503,(R Z3094 u188 188),(R u65 Z225 65)⟩,⟨Z607,Z1894,Z3813,Z607⟩,⟨Z917,(R u107 Z2257 107),Z4013,Z917⟩,⟨Z1282,Z2779,Z4100,Z1282⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1562 63),(R u63 (R u45 Z3138 45) 63),(R u79 Z335 79)⟩,⟨Z701,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3915,Z701⟩,⟨(R u82 Z1012 82),Z2375,(R Z4033 u87 87),(R u82 Z1012 82)⟩,⟨Z1341,(R (R Z2881 u55 55) u184 184),Z4150,Z1341⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),(R u63 Z3232 63),(R u65 Z447 65)⟩,⟨Z789,Z2056,Z3935,Z789⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2560 18) 34),Z4052,(R u82 Z1113 82)⟩,⟨Z1400,(R (R Z2960 u123 123) u125 125),Z4167,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1473 u157 157),(R u63 Z3023 63),(R u65 Z125 65)⟩,⟨(R u107 Z548 107),(R u98 Z1826 98),Z3328,(R u107 Z548 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3983,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2722 u55 55) u181 181),Z4079,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1516,Z3113,(R u65 Z238 65)⟩,⟨Z615,(R u34 Z1916 34),Z3895,Z615⟩,⟨(R (R Z966 u87 87) u115 115),(R u45 Z2281 45),(R Z4018 u87 87),(R (R Z966 u87 87) u115 115)⟩,⟨(R u18 Z1299 18),Z2788,(R Z4108 u115 115),(R u18 Z1299 18)⟩⟩,⟨⟨Z391,(R Z1628 u160 160),Z3197,Z391⟩,⟨Z718,(R u119 Z2003 119),Z3920,Z718⟩,⟨Z1038,(R (R Z2379 u109 109) u112 112),Z4037,Z1038⟩,⟨(R Z1367 u155 155),(R u119 Z2892 119),(R Z4155 u115 115),(R Z1367 u155 155)⟩⟩,⟨⟨Z455,(R u98 Z1732 98),(R u63 Z3240 63),Z455⟩,⟨Z794,(R Z2115 u109 109),Z3939,Z794⟩,⟨Z1126,(R u98 (R u82 Z2586 82) 98),Z4060,Z1126⟩,⟨Z1407,Z2966,Z1407,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1428,Z2992,(R u65 Z26 65)⟩,⟨(R Z510 u66 66),(R u98 Z1740 98),(R u63 (R u48 Z3267 48) 63),(R Z510 u66 66)⟩,⟨(R u79 Z805 79),(R u98 Z2151 98),(R Z3946 u96 96),(R u79 Z805 79)⟩,⟨Z1182,(R (R Z2620 u55 55) u179 179),(R Z4065 u96 96),Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),Z3071,(R u65 Z130 65)⟩,⟨(R u107 (R u79 Z556 79) 107),(R u98 Z1838 98),Z3559,(R u107 (R u79 Z556 79) 107)⟩,⟨(R u82 Z906 82),(R u48 Z2235 48),Z3994,(R u82 Z906 82)⟩,⟨Z1262,(R Z2751 u125 125),Z4093,Z1262⟩⟩,⟨⟨Z303,Z1536,(R (R Z3122 u123 123) u128 128),Z303⟩,⟨(R u79 Z646 79),(R u98 Z1942 98),Z3902,(R u79 Z646 79)⟩,⟨(R u82 Z999 82),(R u48 (R u45 Z2330 45) 48),(R Z4026 u87 87),(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),Z2802,Z4113,(R u82 Z1322 82)⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1663 1) 34),Z3223,Z403⟩,⟨(R (R u79 Z771 79) u95 95),Z2021,(R Z3925 u96 96),(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1072 u87 87),(R (R u48 (R Z2459 u47 47) 48) u176 176),Z4045,(R Z1072 u87 87)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2934 u185 185),Z4160,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1441 u96 96),Z3003,(R u65 Z30 65)⟩,⟨Z541,(R u107 Z1777 107),(R u63 Z3271 63),Z541⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2158 98),Z3956,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1191,Z2690,(R Z4072 u96 96),Z1191⟩⟩,⟨⟨Z186,Z1500,Z3091,Z186⟩,⟨Z594,Z1852,Z3756,Z594⟩,⟨(R u82 Z912 82),(R u48 Z2242 48),Z4010,(R u82 Z912 82)⟩,⟨Z1274,Z2767,Z4097,Z1274⟩⟩,⟨⟨Z330,(R Z1552 u96 96),(R u63 Z3128 63),Z330⟩,⟨(R u79 Z658 79),Z1955,(R Z3912 u115 115),(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),(R u45 Z2339 45),(R Z4030 u87 87),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R u119 (R (R Z2855 u87 87) u115 115) 119),Z4146,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),(R (R Z3227 u125 125) u128 128),(R u65 Z440 65)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2041,Z3932,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R Z2537 u115 115),Z4049,(R u82 Z1107 82)⟩,⟨Z1394,Z2948,Z4164,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1469 u157 157),Z3016,(R u65 Z115 65)⟩,⟨(R u107 (R u79 Z545 79) 107),Z1799,Z3317,(R u107 (R u79 Z545 79) 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2200 107),Z3960,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,(R Z2697 u115 115),(R Z4076 u96 96),Z1202⟩⟩,⟨⟨(R u65 Z231 65),Z1504,(R Z3096 u188 188),(R u65 Z231 65)⟩,⟨Z610,(R Z1903 u109 109),Z3817,Z610⟩,⟨Z935,(R u107 Z2258 107),Z4014,Z935⟩,⟨Z1285,Z2781,Z4101,Z1285⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1566 63),(R u63 Z3139 63),(R u79 Z341 79)⟩,⟨Z707,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3916,Z707⟩,⟨Z1023,(R (R Z2376 u109 109) u112 112),Z4034,Z1023⟩,⟨Z1350,(R (R Z2883 u55 55) u184 184),Z4152,Z1350⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3233 63),(R u65 Z449 65)⟩,⟨(R u48 Z790 48),Z2064,Z3936,(R u48 Z790 48)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),Z4053,(R u82 Z1115 82)⟩,⟨Z1401,(R (R Z2961 u123 123) u125 125),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,(R u63 Z3025 63),(R u65 Z126 65)⟩,⟨(R u79 Z550 79),(R u98 Z1827 98),Z3488,(R u79 Z550 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3984,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R (R Z2726 u55 55) u181 181),Z4080,Z1235⟩⟩,⟨⟨Z288,Z1532,Z3117,Z288⟩,⟨Z616,(R u34 Z1922 34),Z3896,Z616⟩,⟨Z970,(R (R (R u45 Z2297 45) u47 47) u173 173),(R (R Z4019 u87 87) u96 96),Z970⟩,⟨(R u18 Z1303 18),Z2793,Z4109,(R u18 Z1303 18)⟩⟩,⟨⟨Z398,(R Z1629 u160 160),(R Z3198 u190 190),Z398⟩,⟨Z719,(R Z2006 u111 111),Z3921,Z719⟩,⟨Z1057,(R u48 Z2446 48),Z4038,Z1057⟩,⟨Z1369,(R Z2911 u128 128),(R Z4156 u115 115),Z1369⟩⟩,⟨⟨Z486,(R u98 Z1735 98),(R u63 Z3243 63),Z486⟩,⟨(R u48 Z795 48),(R u34 Z2131 34),Z3942,(R u48 Z795 48)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u98 (R u82 Z2587 82) 98),Z4061,(R (R Z1151 u55 55) u151 151)⟩,⟨Z1412,Z2977,Z1412,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
