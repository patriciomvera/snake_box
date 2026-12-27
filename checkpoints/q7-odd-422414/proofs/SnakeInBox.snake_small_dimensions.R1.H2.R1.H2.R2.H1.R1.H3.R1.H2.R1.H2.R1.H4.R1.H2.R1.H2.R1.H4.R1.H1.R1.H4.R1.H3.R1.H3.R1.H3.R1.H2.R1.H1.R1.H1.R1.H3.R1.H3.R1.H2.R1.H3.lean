import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2460605 : Store4 := (node (node (node (node (node (lf 1138823) (lf 66526963769369) (lf 1138823) (lf 1138823)) (node (lf 828746454143238280) (lf 2007157) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524493969) (lf 3359091) (lf 97318524493969) (lf 97318524493969)) (node (lf 127008023044231) (lf 119859250413626) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11476787339) (lf 12986944728738332016672) (lf 11476787339) (lf 11476787339)) (node (lf 103914654638235) (lf 136905574121656) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639543) (lf 3441023) (lf 8120639543) (lf 8120639543)) (node (lf 129207314768011) (lf 136354072559706) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 113811198697607) (lf 1908841) (lf 113811198697607) (lf 113811198697607)) (node (lf 794657) (lf 3359023) (lf 794657) (lf 794657)) (node (lf 846779546229620890) (lf 85772107743256) (lf 846779546229620890) (lf 846779546229620890)) (lf 5436465169)) (node (node (lf 1237015) (lf 8389501035) (lf 1237015) (lf 1237015)) (node (lf 837765199746654346) (lf 3227973) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 4094107681) (lf 1490998) (lf 4094107681) (lf 4094107681)) (lf 118211795902611))) (node (node (node (lf 10134610055) (lf 14698561690) (lf 10134610055) (lf 10134610055)) (node (lf 6107144219) (lf 136355885252788) (lf 6107144219) (lf 6107144219)) (node (lf 12416622741) (lf 3252619) (lf 12416622741) (lf 12416622741)) (node (lf 15638077641) (lf 117661569302606) (lf 15638077641) (lf 15638077641))) (node (node (lf 13624500363) (lf 15101198496) (lf 13624500363) (lf 13624500363)) (node (lf 846764701413228684) (lf 16980541676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136901614297269) (lf 83572547584016) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432139) (lf 136354475212896) (lf 14027432139) (lf 14027432139))) (node (node (lf 7674638256168252850312) (lf 136904835670185) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 123705863938193) (lf 3522863) (lf 123705863938193) (lf 123705863938193)) (node (lf 8389107741) (lf 119856968712216) (lf 8389107741) (lf 8389107741)) (lf 114912858316945)) (node (node (lf 118207768879251) (lf 130307900154029) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 3375457) (lf 15906349229) (lf 15906349229)) (node (lf 178126521466952) (lf 1785946) (lf 178126521466952) (lf 178126521466952)) (lf 16443416787))) (node (node (node (lf 84122371432583) (lf 6510338127) (lf 84122371432583) (lf 84122371432583)) (node (lf 102814874558603) (lf 66527500640313) (lf 102814874558603) (lf 102814874558603)) (node (lf 20804206647) (lf 3473785) (lf 20804206647) (lf 20804206647)) (node (lf 58829979639883) (lf 128656685744206) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 95118293082253) (lf 196819561537606) (lf 95118293082253) (lf 95118293082253)) (node (lf 1812127759) (lf 3449251) (lf 1812127759) (lf 1812127759)) (node (lf 136901614182553) (lf 100065222246416) (lf 136901614182553) (lf 136901614182553)) (lf 12322848423588720623630)) (node (node (lf 14161240211) (lf 199018853261386) (lf 14161240211) (lf 14161240211)) (node (lf 1482925) (lf 3522871) (lf 1482925) (lf 1482925)) (node (lf 139100906021037) (lf 100066027552796) (lf 139100906021037) (lf 139100906021037)) (lf 123709085556881)) (node (node (lf 118209782145171) (lf 7047094321) (lf 118209782145171) (lf 118209782145171)) (node (lf 166029477404686) (lf 3424615) (lf 166029477404686) (lf 166029477404686)) (node (lf 14228750536) (lf 2064508) (lf 14228750536) (lf 14228750536)) (lf 14430126278))) (node (node (node (lf 900812294115631238) (lf 778327) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 837755303000948874) (lf 16712106216) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12416639127) (lf 3416479) (lf 12416639127) (lf 12416639127)) (node (lf 129206375243915) (lf 123159664394326) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 5301739535) (lf 127558852821190) (lf 5301739535) (lf 5301739535)) (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (node (lf 21072666650) (lf 123154966773776) (lf 21072666650) (lf 21072666650)) (lf 114363102445710)) (node (node (lf 99516339658901) (lf 129758144512170) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524425) (lf 3375425) (lf 12416524425) (lf 12416524425)) (node (lf 1135011022429913260) (lf 123155772080156) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1728595)) (node (node (lf 101715631349911) (lf 24831230034) (lf 101715631349911) (lf 101715631349911)) (node (lf 401455) (lf 3441009) (lf 401455) (lf 401455)) (node (lf 118210990497927) (lf 119858981978166) (lf 118210990497927) (lf 118210990497927)) (lf 66526963769431)))) (node (node (node (node (lf 1204359) (lf 1794139) (lf 1204359) (lf 1204359)) (node (lf 828750302635278472) (lf 8389599349) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816485367955) (lf 3391859) (lf 102816485367955) (lf 102816485367955)) (node (lf 1035941177416278150) (lf 123157785346106) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 13624270987) (lf 1843408) (lf 13624270987) (lf 13624270987)) (node (lf 6936696433977169445004) (lf 2072701) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524279136281) (lf 3473791) (lf 66524279136281) (lf 66524279136281)) (node (lf 981897982156300426) (lf 138553095848026) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 6493974569610265067656) (lf 8121032807) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 6509830169) (lf 3440943) (lf 6509830169) (lf 6509830169)) (node (lf 1548349) (lf 1245208) (lf 1548349) (lf 1548349)) (lf 6510223437)) (node (node (lf 3691192343) (lf 1639378441399517260) (lf 3691192343) (lf 3691192343)) (node (lf 11879686315) (lf 3490127) (lf 11879686315) (lf 11879686315)) (node (lf 175925887434784) (lf 1523770) (lf 175925887434784) (lf 175925887434784)) (lf 120410953375891))) (node (node (node (lf 13355835527) (lf 14698496154) (lf 13355835527) (lf 13355835527)) (node (lf 6107389979) (lf 138554908508340) (lf 6107389979) (lf 6107389979)) (node (lf 16443187381) (lf 3375481) (lf 16443187381) (lf 16443187381)) (node (lf 14027399305) (lf 119860592590926) (lf 14027399305) (lf 14027399305))) (node (node (lf 7453250302387237781643) (lf 15101198496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846763051944411276) (lf 16980541628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107875993) (lf 85771570872336) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906513101) (lf 138553498501216) (lf 15906513101) (lf 15906513101))) (node (node (lf 10403094675) (lf 128108541313192) (lf 10403094675) (lf 10403094675)) (node (lf 123705863905425) (lf 3359031) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399665309) (lf 123155503644696) (lf 103916399665309) (lf 103916399665309)) (lf 123709085573321)) (node (node (lf 100615582834823) (lf 139104127393965) (lf 100615582834823) (lf 100615582834823)) (node (lf 15906218125) (lf 3490145) (lf 15906218125) (lf 15906218125)) (node (lf 1679561) (lf 1835104) (lf 1679561) (lf 1679561)) (lf 14295916693))) (node (node (node (lf 92919001325703) (lf 794719) (lf 92919001325703) (lf 92919001325703)) (node (lf 120407060603019) (lf 1693419988130267192) (lf 120407060603019) (lf 120407060603019)) (node (lf 170428060852246) (lf 3539321) (lf 170428060852246) (lf 170428060852246)) (node (lf 120410416455883) (lf 136353267253326) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 112710479126669) (lf 24025825383) (lf 112710479126669) (lf 112710479126669)) (node (lf 1288081172622163990) (lf 3482023) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 21072674875) (lf 102264245534736) (lf 21072674875) (lf 21072674875)) (lf 114912858300615)) (node (node (lf 7748434236364146507923) (lf 130307900334283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12081004712) (lf 3359035) (lf 12081004712) (lf 12081004712)) (node (lf 139100906021021) (lf 102265050841116) (lf 139100906021021) (lf 139100906021021)) (lf 123709085524113)) (node (node (lf 118209782145159) (lf 202317388120144) (lf 118209782145159) (lf 118209782145159)) (node (lf 20267261966) (lf 3359083) (lf 20267261966) (lf 20267261966)) (node (lf 1630279) (lf 113261375242286) (lf 1630279) (lf 1630279)) (lf 118211594469526))) (node (node (node (lf 10403029131) (lf 778319) (lf 10403029131) (lf 10403029131)) (node (lf 981886983818403986) (lf 136905574121656) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12282290327) (lf 3359103) (lf 12282290327) (lf 12282290327)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 5301985295) (lf 127558852821158) (lf 5301985295) (lf 5301985295)) (node (lf 270365) (lf 3440927) (lf 270365) (lf 270365)) (node (lf 12685107371) (lf 128652524994576) (lf 12685107371) (lf 12685107371)) (lf 113813011087502)) (node (node (lf 117108525703317) (lf 129758144315562) (lf 117108525703317) (lf 117108525703317)) (node (lf 15637881001) (lf 3473729) (lf 15637881001) (lf 15637881001)) (node (lf 1532087) (lf 136349911810076) (lf 1532087) (lf 1532087)) (lf 5839167571)) (node (node (lf 6789122479188201341064) (lf 3031156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3288719377) (lf 3457393) (lf 3288719377) (lf 3288719377)) (node (lf 127008023109831) (lf 123157516910646) (lf 127008023109831) (lf 127008023109831)) (lf 66526426882073)))) (node (node (node (node (lf 1204363) (lf 120410684874907) (lf 1204363) (lf 1204363)) (node (lf 1269787) (lf 139104933028053) (lf 1269787) (lf 1269787)) (node (lf 100067639189650) (lf 3424627) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027399367) (lf 136351925076026) (lf 14027399367) (lf 14027399367))) (node (node (lf 11476885643) (lf 15101198496) (lf 11476885643) (lf 11476885643)) (node (lf 720662262378037388) (lf 1711436585663037500) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120639513) (lf 3506559) (lf 8120639513) (lf 8120639513)) (node (lf 1053955576194228362) (lf 126458870415456) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 7674566190327676371080) (lf 136904835915977) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 88521223381137) (lf 3457327) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094124061) (lf 100065759117336) (lf 4094124061) (lf 4094124061)) (lf 6510223433)) (node (node (lf 5838675991) (lf 139104127639757) (lf 5838675991) (lf 5838675991)) (node (lf 15906218155) (lf 3490135) (lf 15906218155) (lf 15906218155)) (node (lf 175925887369248) (lf 1687630) (lf 175925887369248) (lf 175925887369248)) (lf 117661972979858))) (node (node (node (lf 11208417415) (lf 68725987057755) (lf 11208417415) (lf 11208417415)) (node (lf 102814874558611) (lf 2039929) (lf 102814874558611) (lf 102814874558611)) (node (lf 16443220149) (lf 3424633) (lf 16443220149) (lf 16443220149)) (node (lf 1044949476249747592) (lf 123159127523406) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 86321394720907) (lf 1884387) (lf 86321394720907) (lf 86321394720907)) (node (lf 846764701413179532) (lf 16980476092) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 136901614297257) (lf 1179664) (lf 136901614297257) (lf 136901614297257)) (node (lf 14027432077) (lf 138555109113976) (lf 14027432077) (lf 14027432077))) (node (node (lf 10403111059) (lf 136355079848104) (lf 10403111059) (lf 10403111059)) (node (lf 88521156264080) (lf 3408183) (lf 88521156264080) (lf 88521156264080)) (node (lf 139100906021045) (lf 136349643374616) (lf 139100906021045) (lf 139100906021045)) (lf 114912858284177)) (node (node (lf 118207768879239) (lf 130307833036972) (lf 118207768879239) (lf 118207768879239)) (node (lf 20267270191) (lf 3514795) (lf 20267270191) (lf 20267270191)) (node (lf 1745097) (lf 1884262) (lf 1745097) (lf 1745097)) (lf 16443416725))) (node (node (node (lf 92919001391241) (lf 6376087631) (lf 92919001391241) (lf 92919001391241)) (node (lf 120409073868947) (lf 1693419988130136120) (lf 120409073868947) (lf 120409073868947)) (node (lf 170428060852246) (lf 3375485) (lf 170428060852246) (lf 170428060852246)) (node (lf 129207314784459) (lf 138552290541646) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1171471) (lf 196819561537606) (lf 1171471) (lf 1171471)) (node (lf 1288081172622163982) (lf 3514795) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 172627352576026) (lf 113259361976336) (lf 172627352576026) (lf 172627352576026)) (lf 114363102478534)) (node (node (lf 86321931657363) (lf 129207851638955) (lf 86321931657363) (lf 86321931657363)) (node (lf 15637749927) (lf 3440955) (lf 15637749927) (lf 15637749927)) (node (lf 139100905971869) (lf 113260167282716) (lf 139100905971869) (lf 139100905971869)) (lf 1008921229322191048)) (node (node (lf 819738705199775878) (lf 202317387923504) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 792729753094504590) (lf 3244397) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 118211393167559) (lf 102266795671606) (lf 118211393167559) (lf 118211393167559)) (lf 14430126230))) (node (node (node (lf 13624254603) (lf 12986944728738600517664) (lf 13624254603) (lf 13624254603)) (node (lf 981886983818403978) (lf 16712106168) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515577) (lf 3383707) (lf 1515577) (lf 1515577)) (node (lf 120410416439435) (lf 126458467762266) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 113809185431687) (lf 127558852591782) (lf 113809185431687) (lf 113809185431687)) (node (lf 270361) (lf 3490079) (lf 270361) (lf 270361)) (node (lf 12685107355) (lf 136349106503696) (lf 12685107355) (lf 12685107355)) (lf 1712209)) (node (node (lf 954862087250813074) (lf 129207784521898) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102815948431499) (lf 3522881) (lf 102815948431499) (lf 102815948431499)) (node (lf 1532079) (lf 138548935098396) (lf 1532079) (lf 1532079)) (lf 6107619411)) (node (node (lf 720660063086346376) (lf 24831230034) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 118211393151111) (lf 136351656640566) (lf 118211393151111) (lf 118211393151111)) (lf 66526963769429)))) (node (node (node (node (lf 9799024774) (lf 14698561738) (lf 9799024774) (lf 9799024774)) (node (lf 3959660571) (lf 139104933028021) (lf 3959660571) (lf 3959660571)) (node (lf 12685090997) (lf 3539315) (lf 12685090997) (lf 12685090997)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103))) (node (node (lf 13624369291) (lf 1843360) (lf 13624369291) (lf 13624369291)) (node (lf 846764701413228692) (lf 1711436585662906428) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 101717107974297) (lf 3539327) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315628109) (lf 128657893703776) (lf 7315628109) (lf 7315628109))) (node (node (lf 7674638256168252850316) (lf 136904835915945) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 123705863938201) (lf 3506479) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389107771) (lf 113259898847256) (lf 8389107771) (lf 8389107771)) (lf 123709085573325)) (node (node (lf 5838921751) (lf 139104127639725) (lf 5838921751) (lf 5838921751)) (node (lf 12685025453) (lf 3244381) (lf 12685025453) (lf 12685025453)) (node (lf 175925618933792) (lf 1753174) (lf 175925618933792) (lf 175925618933792)) (lf 119860996235410))) (node (node (node (lf 13355901063) (lf 105181121517887267174711324) (lf 13355901063) (lf 13355901063)) (node (lf 120407060603027) (lf 66528306077785) (lf 120407060603027) (lf 120407060603027)) (node (lf 16443154581) (lf 3449251) (lf 16443154581) (lf 16443154581)) (node (lf 1663051) (lf 126457662455886) (lf 1663051) (lf 1663051))) (node (node (lf 95118293049483) (lf 1917155) (lf 95118293049483) (lf 95118293049483)) (node (lf 2214813711) (lf 3129438) (lf 2214813711) (lf 2214813711)) (node (lf 136901614280857) (lf 95667175669776) (lf 136901614280857) (lf 136901614280857)) (lf 12322848423588720623686)) (node (node (lf 14161207443) (lf 1925227) (lf 14161207443) (lf 14161207443)) (node (lf 1482921) (lf 3424567) (lf 1482921) (lf 1482921)) (node (lf 103916399599773) (lf 1277980) (lf 103916399599773) (lf 103916399599773)) (lf 123709085573265)) (node (node (lf 118209782161559) (lf 138554371571884) (lf 118209782161559) (lf 118209782161559)) (node (lf 166029477404686) (lf 3359079) (lf 166029477404686) (lf 166029477404686)) (node (lf 1745101) (lf 2031736) (lf 1745101) (lf 1745101)) (lf 12617996333166656897094))) (node (node (node (lf 110511187435657) (lf 778331) (lf 110511187435657) (lf 110511187435657)) (node (lf 120409073868939) (lf 1693419987324829752) (lf 120409073868939) (lf 120409073868939)) (node (lf 20804198422) (lf 3391869) (lf 20804198422) (lf 20804198422)) (node (lf 120410282221707) (lf 119861129461846) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 3154255887) (lf 128108608643239) (lf 3154255887) (lf 3154255887)) (node (lf 1288081172622131214) (lf 3547567) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 172627352576026) (lf 119856431841296) (lf 172627352576026) (lf 172627352576026)) (lf 114363102478478)) (node (node (lf 117108257235091) (lf 129758144512202) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416589993) (lf 3522875) (lf 12416589993) (lf 12416589993)) (node (lf 139100905906333) (lf 119857237147676) (lf 139100905906333) (lf 139100905906333)) (lf 941365585509941392)) (node (node (lf 84122774184073) (lf 202317119488048) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 3375473) (lf 1450033) (lf 1450033)) (node (lf 127008023060679) (lf 113261912113206) (lf 127008023060679) (lf 127008023060679)) (lf 14430027926))) (node (node (node (lf 10403045515) (lf 12986944728738600452128) (lf 10403045515) (lf 10403045515)) (node (lf 981886983751221386) (lf 16712007864) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825655833) (lf 3408255) (lf 3825655833) (lf 3825655833)) (node (lf 129206509461643) (lf 128657491050586) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 113811198697611) (lf 127008761233574) (lf 113811198697611) (lf 113811198697611)) (node (lf 270353) (lf 3522847) (lf 270353) (lf 270353)) (node (lf 12550758555) (lf 138548129792016) (lf 12550758555) (lf 12550758555)) (lf 6510223439)) (node (node (lf 954862087519248530) (lf 1941613) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 129204361715851) (lf 3547567) (lf 129204361715851) (lf 129204361715851)) (node (lf 1499311) (lf 1425454) (lf 1499311) (lf 1499311)) (lf 120410953392339)) (node (node (lf 828750302635278484) (lf 3031122) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97318524526737) (lf 3539313) (lf 97318524526737) (lf 97318524526737)) (node (lf 127007486173319) (lf 113262180548666) (lf 127007486173319) (lf 127007486173319)) (lf 66526963769417)))))
set_option maxRecDepth 65536 in
private def p2460605 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbe07e80f9065d 0x8460df8211035d 0x9da1d7c17303e1 0xc7417743b1865e) (w 0xe9412183a88767 0xede18e82d8876b 0xb721dcc08b0165 0xc3c18642dd856e)) (q (w 0xeee07e8166861b 0xaba1dec31d0581 0xc6a15cc2b90636 0xabc17483bf863a) (w 0xb4a1e1c2210783 0xefc18542d3863a 0xb061db82c0877f 0x9321e2c19b040d))) (q (q (w 0x240dc43c781aa 0xf2e18e82f68793 0x7340b843cd8636 0xadc15f41c98392) (w 0xb8418482f4839b 0xbda131c16904c6 0xc9415742f5877a 0xabc15b8326864b)) (q (w 0x5141ab42bf857e 0x1b40fb43cf82c6 0xf4e04580b487a3 0xe6a1d8c2430761) (w 0xce21eac213042e 0x9da19cc0c1017e 0x6140fb42918522 0xbbe1e582ee87af)))) (q (q (q (w 0x3c2169c2d305b1 0xbb417542c38586 0xb8e17682e285d7 0xac416742c7858e) (w 0xb3e04980068563 0xaba1e5c17b0369 0x47408a43218642 0x274002809a822b)) (q (w 0x2760e381708137 0xf6610d82190711 0xb2e16c831d0595 0xc8a15dc2b10575) (w 0x3c415782c505fa 0xb2615b82c8858b 0xea215ac2b50579 0x7d215ec37b0242))) (q (q (w 0x86c1b942fd83c6 0x86410b839686e7 0xf6e0ce8206872f 0xf760a3814506b9) (w 0xabc0b283b70635 0xede10b83a08637 0xe621efc21b0725 0xe921f0c2190426)) (q (w 0x7840fa43a58426 0xf9615f80b687c7 0x8ba1f3c2b305f5 0x9ba1f4c02704b6) (w 0xc7417943eb8356 0xc16187830485e7 0xc7418042d585aa 0xa9e14182a68603))))) (q (q (q (q (w 0xc7618183190599 0xc0a0c6c0db0319 0xc7408943038632 0x59213dc27b063b) (w 0x9f2160c0ef0582 0x4841a643ed8506 0xadc16b434d823e 0x94013825c856f)) (q (w 0x84011825c85af 0xfc6090816687df 0xe32159c2b305b5 0x66c1f9c2130436) (w 0xa0415443f587aa 0xace15982fa87ef 0xbee14081430555 0xdea1fcc2130695))) (q (q (w 0x25410443fb8426 0xff610983a6812b 0xab21ffc1e903c9 0xadc099440184be) (w 0xbd617a80ee8267 0x7da201c17503ed 0x9d2202c2230366 0xc3c178440784c2)) (q (w 0xc3e0bd81ba85e3 0x7d2204c01f036d 0x6140b8440b809a 0x103611181f70352) (w 0xa6414f810b0515 0x103e0d981f08217 0x104608e8241053d 0xa6414e80db0495)))) (q (q (q (w 0x8d617782348827 0x72c04e42ef84ee 0x97407283ea813b 0x1440f343eb84ae) (w 0x105e0ca820a882b 0x36e14c80db0539 0xb2e08982cb02cd 0x19610c80650165)) (q (w 0xa5615783bf0529 0xefe0c481850479 0x82410380270349 0x89c06481d6834b) (w 0x10660b7816d0446 0x1022128c26104a1 0x6fc1394409804e 0x107618f82ae8837))) (q (q (w 0xabc18b8319063d 0xa9618a82a4862f 0xb9211ac23504e5 0xadc19342e585da) (w 0xc56157813905db 0xc9c168c2df05a1 0x7d216fc2af0226 0x6d2007c1f1001e)) (q (w 0x7c20dac1b70016 0x88a18cc00f0306 0xf34157431f8356 0x8c61218230879b) (w 0x8fa0b4c2e102d1 0x81a170c239078e 0xbb415743c7832a 0x95c01481a285db)))))) (q (q (q (q (q (w 0xbb409a402984b2 0x9660bd81f08347 0xf8a176c0390169 0x85c1dc43e380d2) (w 0xc9e19382ae8773 0x5a2157c323055d 0x941f441698612 0xc8e0a281628613)) (q (w 0x9d21f4c2b905b1 0xacc13a43cd879a 0x10861688112883f 0x108e15580e904d9) (w 0x592212c32f04e9 0x8a2213c1470566 0x107c0b242298192 0xfa61f48166883f))) (q (q (w 0x8221e6c2610799 0x81a214c08503b2 0xad4059442b8352 0xb740b1442d864a) (w 0x10c60918292885f 0x1a219c1e90555 0x6d4003404d809a 0xbb20dac2050812)) (q (w 0x108c1544205857e 0x9da176c285057f 0xacc13b44238822 0x434144443582ce) (w 0x79a086c2a9055a 0x10de0fb81f1009e 0x8e221cc16d02ee 0x1bc0fb443b82ee)))) (q (q (q (w 0x5a4173820e887b 0x82c0f182ce82d3 0x78c003420f840e 0x98e0d38262859f) (w 0xb9e04b81a10415 0x61e11f81870475 0x7da09ec13d0559 0x5e40b8443f8302)) (q (w 0x110e16c81668883 0x796105805103c9 0x9f2222c1470635 0x5bc086444783b2) (w 0xc7c08644498356 0xbee17d81628897 0xf0410f4295852a 0x9a401280e08783))) (q (q (w 0x10ea070c25704ba 0x1cc21f4245848a 0x7960f2820684d3 0x82221dc14702c5) (w 0x592226c1e3011e 0x7a40d2444f828e 0xa1c094829a88a3 0xa1c0a682aa8253)) (q (w 0x105c132813c829b 0x5b40c4810a8537 0xc84182827888a7 0x99c0ab82ac88ab) (w 0x4b6096829e84cf 0x88a22bc0150105 0x109c13b44598352 0x92c067828a84ef))))) (q (q (q (q (w 0x55c06940cf8826 0x6f4111415582aa 0x109e0bd82388497 0x7da0f2c19303c9) (w 0x104a1e4c17d0792 0xf12142c16d050a 0xbb40b8445b83d2 0x7960b781e485db)) (q (w 0x9960b882650219 0x11760b68175086d 0x67c12e8021036d 0x82c02881b488bf) (w 0x9620dac19b078a 0x15c029446183be 0x15e0bf81ba80a7 0x5ec0fb804f04b1))) (q (q (w 0x91c098829e82ff 0x118e181827e848f 0x88414b827102cd 0xae4175830d05b2) (w 0x4da0b3c3250642 0xaf41494137856e 0x3402780068443 0x9c60be81f6809f)) (q (w 0x101a14bc12506f9 0xfc0dd42b38566 0xdf60d5825a85d7 0x11961058051040d) (w 0xf841ea81e30815 0x108603084208817 0x1a07ac0f701e9 0x119e1f0807100e6)))) (q (q (q (w 0x42a234c1f107c1 0x6ac22f40cf819e 0x5f40ba800702e2 0xfd41f9825707c2) (w 0x47418e827887eb 0x13c0fb431d8502 0x102c104446b83e2 0x11a40be800707aa)) (q (w 0xfcc1ed83f307c2 0xbd4203440b87aa 0x1c00f820a85eb 0x7dc0dd800908d3) (w 0xf5420581e308db 0xed2237c3f307c2 0x98411a82410216 0xf5420581df0546))) (q (q (w 0x42e1d2821307c2 0x50c13c8137060d 0xaa415681378502 0x42c1d5840b03b2) (w 0x82c04280970706 0x8b400383f507fa 0x11bc0b9817b02fa 0x78c1f981bd0356)) (q (w 0xf8420581df02e2 0x6da085c21307aa 0xfcc08583c908d2 0xf841ea840b03c6) (w 0x42c0ba846c8217 0xf8420581e307e6 0xa7c1d4410b87aa 0xb44089811d0246))))))) (q (q (q (q (q (q (w 0xfe40ec827f060e 0x1840f1800707a2 0x6240fb846707f6 0x77c0c9817102ea) (w 0x102c10983f3033a 0xf2408583e107aa 0xfcc085819d000e 0xf841ea840b03c6)) (q (w 0x47e08f82ca8217 0x5d607e82b3089d 0x3b20c9c17b03ed 0x62414f40ed81f2) (w 0xace0bd823e8427 0xaa13ec2d504f9 0x42a015c0e501d6 0xb741dd40e5844e))) (q (q (w 0xec01b833481d7 0xb5601d83e48597 0xe961bf808706a9 0x4ce0a38133064d) (w 0x8061d082010691 0x5c20c8c191035d 0x74c0b841af83c2 0x24c10541d183a2)) (q (w 0x5c03e41d38342 0xf26182827e8777 0x9321eac19b036d 0x2740db43e18312) (w 0xf962008274836f 0xf4a1bec1a906f9 0xc04c43d3842e 0x61c12643f38002)))) (q (q (q (w 0x10402b41878476 0x15e18482568083 0x8aa11dc317054d 0x85c1a4424d8172) (w 0xc5e10d8346854f 0x2140ec827d0271 0xd5a09cc20b040e 0xd4a13ec08b010e)) (q (w 0xb1c0d843f58112 0x3e40b241b181de 0xfa609083e8858f 0x11921eac03507a9) (w 0x67402743f98336 0x4be097829c87f7 0x2e406082270731 0xff606382268733))) (q (q (w 0xa82200c0850269 0x3e422242498492 0x102e07c80f08543 0x111612e80250415) (w 0x8a2233c0f90635 0x32c1134229839e 0x11a609083508197 0xa5e1a682970689)) (q (w 0xcc2097c287025d 0x17a143c33d0242 0x10b2025c04b03da 0xc04f405f8116) (w 0xcc05240018002 0x1ee02c807a8007 0xfa2095c12b08ad 0x11a41ad41ed81f2))))) (q (q (q (q (w 0x7760ee827e867b 0xcfa071c0e301a5 0x10b217ac33b05ea 0xf0a19dc2d5074a) (w 0xbc055434d837e 0x10e41fd83ca805f 0x109c17083e104b2 0x10da055c18702f6)) (q (w 0x61e0bd825903d2 0xab4144826b08a1 0x2241c0426b8556 0x3ec078408986a6) (w 0x43c0254037806e 0x3c610a81908097 0xb52087c0c5044d 0x86c10241918436))) (q (q (w 0x64c06a80aa840b 0x75a055c4270566 0x1c417e40d587ae 0xc841788232842b) (w 0x60a144c36d0486 0xa241b742d587ae 0xae416c82948513 0x86610c8366852b)) (q (w 0xc7c15642fd84d2 0xd6e0858171019e 0xd6c050815b07e5 0x7dc0ef8179044e) (w 0x42c10c807303ea 0x56c00040a185fa 0x116410540018142 0x7dc0ef817902e2)))) (q (q (q (w 0x42c10c807303ea 0x2861cb80018002 0xbf610b821b0715 0x1cc0bec1f702fa) (w 0x9c2000c0010142 0x75a050c21900e6 0x88c0ef817903a2 0x9c608581a503ee)) (q (w 0x284138816f0895 0x86403980010216 0x7dc0ef84408003 0x86c1c74271801e) (w 0xdfc0ba8394871f 0x3e410d82f50722 0x2e40de81d10596 0x5bc08582270446))) (q (q (w 0x284138815f06e6 0x56c10c80730002 0x105c0ca80e08003 0x1cc000822d04e2) (w 0x9a40af815b0432 0x2861cb80018432 0xe8a070c2170739 0x40be4195842e)) (q (w 0xe52000c0a100e6 0x49421a40738436 0x88c08540a18486 0x9a610b838082fb) (w 0x7941ed83ff057d 0x796002839707b2 0x7d204bc0970415 0x88a0d7c403035e)))))) (q (q (q (q (q (w 0xbf403881af038e 0x1c600382190216 0x2740ef840f040d 0x1a0d7c10b0446) (w 0xbd610c82150002 0x1c21cec217073d 0x6da038c2f50002 0xf6c10581df003e)) (q (w 0x9aa0dbc10b033a 0x43413680d101d2 0x1124074c1a503be 0xba135c10b0446) (w 0x174069809302ae 0x14094812d019a 0x82c04980cc805f 0xbc0c482ed032e))) (q (q (w 0xa14111822703a2 0x6dc085806f04d6 0x3a2017c21900e2 0xb540fb405d8896) (w 0x42c0db802f0446 0xbe03882190002 0x77c085809d0811 0x67410c83db0416)) (q (w 0x65c10340e980e2 0xbdc17982508253 0xe42096c26104e6 0xc0422341578436) (w 0x9cc0c782f7040e 0x9841218283025a 0x77c18c412d82ae 0x4b41ef8453019e)))) (q (q (q (w 0xe3c0858223037a 0xbc10c812d80e6 0x8b4222402f81d2 0xbe038802f0342) (w 0x5940fa81430865 0xbfc15382dd00de 0x27419783b10142 0x88c05c81bd039e)) (q (w 0xbf40af80e1044e 0xbc1db810b0432 0x31c10b835681d3 0x2840b282a70292) (w 0x9cc17f82dd065e 0x89c0de81cf0172 0xbf4085815f0446 0x3841db82610486))) (q (q (w 0xbc1ce80e9032a 0xa1404e817c8143 0x46414f40e98216 0x6f40b982350482) (w 0x7a411181f503e2 0x3a40ca80cf04c2 0x3841ce80a10826 0x42c10c82fd08ba)) (q (w 0x90c17740a1805e 0x9bc14283b7065e 0x27401580df02e6 0x6ec0de81cf038e) (w 0xfbc16b825704ba 0xbf4050819f08be 0x42c038802f01c2 0x114c0eb402b845a))))) (q (q (q (q (w 0x1c60ad8268805f 0x1a04bc197012d 0x78c04a40a182fe 0xdfa04ac097000e) (w 0x4a40d240978436 0x46610d833481bf 0x4a60d281a1040d 0x97c0d080570415)) (q (w 0xf9c203827502ae 0x113c10a82db000e 0x5f40de80010172 0x56c04b82fd07b2) (w 0x89c0af837301f2 0xbdc1f240578216 0x3bc16083bd0286 0x37c0ef81d10596))) (q (q (w 0xbf41ec81bd0216 0x1bc06a40df81f2 0x74412d80cd063e 0x82c0ef80250126) (w 0x1c06f81a1040e 0x5f408580b9042a 0xdcc00082fd07b2 0x89c02b807302be)) (q (w 0x118404e40578216 0x356015810b02fa 0x2e411e824104ed 0x89c038811b065e) (w 0x3540ca81f702be 0x73c01581bd02f6 0x1c6085817d00ae 0x86206fc0b901c9)))) (q (q (q (w 0x35402b407180e2 0x97c0a1841e81ab 0xaa4155832f01cb 0x89c0c380b902be) (w 0x73c0de802b01aa 0x42c038817d00ae 0x1c0d9846481ab 0x8bc17681e505c2)) (q (w 0x71c0e5802b0002 0xe5c085817d00ae 0xaa2000c07101aa 0x422d82ab01ca) (w 0x2740af832f01be 0x6f403880d5072e 0x42c0be8057039e 0x410d83768003))) (q (q (w 0x2540c082e08057 0x69202bc3d902d6 0x6f40ba40718856 0x77c0e8811902ae) (w 0x2e408583d900e2 0x17602e810a81ab 0xaa41568085026d 0x5c40d4831f0416)) (q (w 0x100206fc10b048a 0x6a41ad820b0286 0x18408a40e582d6 0x3940b883d70426) (w 0x9fc18382d1056e 0x354039805d01be 0x764117802b044e 0x42c1ec807103be)))))))) (q (q (q (q (q (q (q (w 0x62411c40d582fa 0xf6402b817102ee 0x604006823e80af 0x15c0178095087e) (w 0x74411782a3025a 0x5f41ec807103be 0x15e06a80970216 0x6a418f813d0415)) (q (w 0xf64085824502e2 0x4c4009808081bf 0x12c06680d300da 0x104c105815302a2) (w 0x5ac0d4809506b6 0xf640be822703a2 0xc1a009c14d0216 0x474140827901d6))) (q (q (w 0x5c40c482130532 0x17405c80df0026 0x25c02b8073044e 0x4640ec822f01aa) (w 0xf6403881df03a2 0x132009c10b02fa 0x7d41e382090252 0x4e2007c3d9001e)) (q (w 0x484015404b8352 0xc1c21083d6809b 0xa0c02583ed02e2 0x105c09f825a80af) (w 0x17608581a9063e 0x90c149830d0585 0xdcc1c782cb01f6 0x614027815d047a)))) (q (q (q (w 0x1740b882710312 0x15c04b82e7000e 0xac1ef8283009a 0x74408c81e303b2) (w 0xf64009800f03be 0x47a02bc10b02fa 0x31c030831701fa 0x1c09f8099087e)) (q (w 0x105c067825b004a 0xbc22981a9063e 0x77c0e8811900ae 0x89c05c800f03c6) (w 0x5f401583d90216 0xb32012c2a30026 0xf5c030811308c6 0xf641ef8265009a))) (q (q (w 0xfdc025402f8056 0xa62025c10b063e 0x6241098061063a 0xbc025817107ae) (w 0x3c0ef81d90056 0x4c0be802500e6 0x3ec08f402f87b2 0x1b40ae831706e6)) (q (w 0xa6c003827100c2 0x464017809705ce 0x2e40f181df03a2 0x940398227001e) (w 0xf64085817d0026 0xbec149400f8056 0xbfc17c82dd061a 0x8640d7800e8027))))) (q (q (q (q (w 0x410b8378801f 0xbdc1d98232804b 0x984070824304e6 0x8bc0be81bd0156) (w 0xedc17e8397073a 0xcbc1f8402b801e 0x9400480a1007e 0xe5c17e817b03ee)) (q (w 0x904218402f8172 0x11ac1e8823d054e 0x5fc0bd8025000e 0x89a01fc39705fa) (w 0xfc0cf830f005e 0xc1c18082dd0616 0x42c12c81d904f2 0x3c17e83b7072e))) (q (q (w 0x12e0908024807f 0x42c20280610225 0xf9c139825f04ae 0xa4c189831105a2) (w 0x8b401283970096 0x73c01f80e10486 0x654141802b037a 0xbf4085817d076e)) (q (w 0x1e403a402b801e 0xacc0fb829d001a 0x40bd818702fe 0x9ea006c39705fa) (w 0x8d4120829f023a 0x7d40f8806102e6 0x384209828103d2 0xe741178261001a)))) (q (q (q (w 0x6f42298195004a 0xbf40858397013a 0x10d407a832e804b 0x1d4004830f04aa) (w 0x47403c8241046e 0x340fb829d0532 0x40bd818702fe 0x617e80b9072e)) (q (w 0x7a40f881b307d5 0x94000822d0826 0x89c0de81cf013a 0x42c015822308a6) (w 0x9600782fd072e 0xc2c1d983af0461 0xafc14081e90526 0x940e3804b013a))) (q (q (w 0xe5c05580e10486 0x42c0be83b7045e 0x3a2015c00f05fa 0x8bc113802b001a) (w 0x3c085802505fa 0xf9c1758424801b 0xbc00482db0142 0xaa412f8253061e)) (q (w 0x2ac0bd818703ee 0x5f411381cf037a 0x42c0128397001a 0xae00783b705fa) (w 0x95c12f801304e5 0x89c02580b9037a 0xac0708243045a 0x94006817d076e)))))) (q (q (q (q (q (w 0xbfa009c00f0216 0x97c0a18273085e 0x7c40f482a90556 0x90c00981b30172) (w 0xedc025802b01c2 0x5f4113809d037a 0xbf40858025072e 0x40744013801e)) (q (w 0x6f40e782270026 0xbf4012800d02fa 0x7da000c10b001e 0xcaa004c00b0012) (w 0xe32005c0bf0176 0x3041d3400d8182 0x4e05d8356801f 0xe6a012c0bd0681))) (q (q (w 0x2ec012402b8182 0xbe0bc83d0804b 0xfe06080bb06b1 0x12e02a806900f9) (w 0xea2026c0bb06b9 0x3041bd40578182 0x1c600080b280bb 0x7ba039c001016d)) (q (w 0x410e40758002 0x20600080b480f3 0xb7a04ac001043d 0x415c40978002) (w 0x27600083268133 0x1072050c0010641 0x419240b38002 0x2de00082ae816b)))) (q (q (q (w 0xf0a066c0010629 0x409940cf8002 0x37e000845481ab 0x6c2070c0010781) (w 0x411d40e58002 0x3ae00081a281d3 0xf3207ac00107d1 0x415040fb8002)) (q (w 0x456000831a8217 0x7b208cc0010589 0x4233411b8002 0x4a6000833a823f) (w 0xd32096c0010511 0x40b341338002 0x17e000805e826f 0xfd2000c0010529))) (q (q (w 0x29209cc0710772 0x57c1af413d805a 0x9d20a6c2c7027f 0xba417b8095034e) (w 0x73404e40958386 0x326064822682a3 0x110a0abc03b027d 0x26416c41658132)) (q (w 0x6a4014416782c6 0x3f413a402984ae 0x5941f3829082d7 0x2f403240b7816e) (w 0x5760ae835e80cb 0xa920bac0550149 0x5ee13081778132 0xc8a0bec2e30169))))) (q (q (q (q (w 0x4841c2417f8176 0xe0400983ce830f 0x65606283ba8313 0x28a0cfc41903a9) (w 0x2f41a541a3811a 0x66412d41a58182 0xce4048813c8333 0xce20d3c0b9007e)) (q (w 0xf4a0d4c0b90086 0x214052415182a2 0x1e60fc8078835f 0x67a0d8c1df0411) (w 0xde20b6c16f02da 0x2b20cfc34900c6 0x6e04f809b0036 0xfa00fc01f013d))) (q (q (w 0x88204dc0b90152 0xdd204fc3a9076a 0xad40404187830e 0xd4c0a483868103) (w 0x6c053414987ba 0x5ee141817a8037 0x1f20d1c0550345 0x222084c0830212)) (q (w 0x5141aa408984fa 0x6de05f83308367 0x5aa0ddc0bf066d 0x3e413a416b8382) (w 0x70e0fc80ce8383 0x1ea0e3c0b9044d 0x16c03e407b824e 0x49e01880450392)))) (q (q (q (w 0x1ec093812b01a5 0xce401e8011007e 0xf60d2806b0172 0x33a035c1c7007d) (w 0x203dc0f9016e 0x3c2000c12503f6 0x51407540b782fa 0x28418281dc819f)) (q (w 0x33421480de81e3 0xcc401c8376819b 0x49603183428073 0x20601d80810169) (w 0x49e05f80bd0651 0x3fe08080ff01a5 0xd42080c29702c9 0x39c0ac40bb8176))) (q (q (w 0x17408780ba82b3 0x30c1bd405d836e 0x17602e8345038e 0x4040b282f70845) (w 0x31c0de80fd0132 0x32411382230662 0x4840b140bb80ba 0x2a40a1817a8187)) (q (w 0x4840fc81368203 0x940648126826f 0x9c052417d834a 0x31409e401d803a) (w 0x7641e480a0804f 0x4f60908096814b 0x7605c801d007d 0xe220dbc0a503e1))))))) (q (q (q (q (q (q (w 0x592032c34700ca 0x14a0b2c0fd017e 0xaec038405383c2 0x36403f40718226) (w 0x36602a80c70096 0x8aa0e4c1d904fd 0x12c06c80190316 0x36604380ea8033)) (q (w 0x62e0ce80a5040d 0x4540b180fd050d 0x1a08ac09d05ba 0xeaa0b1c18b07f2) (w 0x13602680c10192 0x13602680bf067d 0x1c205fc1210225 0x30a031c12300c6))) (q (q (w 0x422038c13505a6 0x10a061c06d0022 0x632024c049035a 0xc40b880d302f2) (w 0x2402241098066 0xce2091c0b90022 0x48e05c81230456 0x48c09ac22b0349)) (q (w 0x2e409a41238172 0x1f402d8108826b 0xce400880c30106 0x48c09a806d044a) (w 0x8ac01f41098172 0xe0a084c0b90212 0x89c19c41238182 0x32401241358172)))) (q (q (q (w 0x4609a8011034a 0x13407d837d001d 0x3dc0d581bd055a 0x35c06980e701c6) (w 0x5c402480c30106 0x1f402d8009005e 0xfc0d2801100da 0x71c05c83390212)) (q (w 0x24c080800e8013 0xfc05c802d03a6 0x2410740118672 0x113401f4025807e) (w 0x12606083aa805f 0x3fc1af803b01c9 0x11402181bd01ee 0x16c0068171002e))) (q (q (w 0x62c011819700b2 0xbc003802d003a 0xfc0d280090172 0x76012818f0672) (w 0x9c054805902b1 0x71c00e4023805a 0x3ac0b08096803b 0x6b40ba81e6804b)) (q (w 0x6ac0ea402f82de 0x8403b81a88087 0x7541be80270046 0x69405c80290612) (w 0x1c19c803f005a 0x2400e804300d2 0x860e381a5030a 0x5bc011c415005d))))) (q (q (q (q (w 0x2e401081f503aa 0x740c2803f034a 0x2dc0074021838e 0x7401581bd0042) (w 0x860b981c7001a 0x4bc133824701a5 0xa40b6810c8053 0x6f40b980b7001e)) (q (w 0x240c1802b001a 0x71c0d2803f030a 0x6140108043003a 0x6bc0124021838e) (w 0xa605c81f700c2 0xbe010801d086d 0xb4017805b0051 0xce401f8009000e))) (q (q (w 0x8421e805d0246 0x5c2014c1c7034a 0x7cc00b81e10046 0x8401480690096) (w 0xfc0d2801d0172 0xdaa00bc1c70672 0xff400540218182 0x5c01081cf024e)) (q (w 0xa00bc24d0017 0xf8c0fa817100a2 0x11a001c06900aa 0x6c0138159003e) (w 0x654001401f805a 0x8e02a80690172 0x2e401180190671 0x6603580690012)))) (q (q (q (w 0x2b40fa805b03cd 0x3ac012814300c2 0x48c02e808b0172 0x2400c8007005a) (w 0x740158339007e 0x55400f4023802e 0x16c03f801b020e 0x1bc09581f503ce)) (q (w 0xfc005801d0172 0x6400b80070672 0x2e0be80230012 0x5e02c814b0145) (w 0x660ad81050281 0x68c003809101ba 0x2e40688031029e 0xfc0d2800b0012))) (q (q (w 0x5c00c401d8672 0x5da00cc0b90016 0x5ec007819904be 0x36c02b400f8506) (w 0x3e00e80d3001e 0x3a00fc06f0255 0x3e024816f0516 0x694145805b034d)) (q (w 0x27a011c03f02a6 0x3a40158439041a 0x4614682830022 0x4402b81310491) (w 0x16c0b880990616 0x7c0078023034e 0x640a181530092 0x5c06980050672)))))) (q (q (q (q (q (w 0x2c0d2803f0122 0x26a002c01d0172 0x2c04880050276 0x5403e4005807e) (w 0x1a402a801701a6 0x2e40028007011a 0xfc0d2800b0012 0x14a002c01d0672)) (q (w 0x540b880d30206 0x2340348055032a 0xb401980070096 0xfc19c801d000a) (w 0x2c00480b9034a 0xac405f4005838e 0x2e03381168013 0xd44065829702fd))) (q (q (w 0x7741b3400f8072 0x17c18180610326 0x1ec09f40118166 0xe141c18015837e) (w 0x2041af401786fe 0x76045801982be 0x541cd401f86ca 0x5c00f838b0742)) (q (w 0x79c0f5801a802f 0x3140fa84390006 0x6e0e481f48007 0x70c181806106ce) (w 0xdbc0df80b300be 0x7e1b5836306ca 0xcdc03081430005 0x25c0b3818906ce)))) (q (q (q (w 0x4dc16e80fd0402 0x27407a81330242 0xe2c1d0839b06f2 0xb2a001c017003e) (w 0x57c1af80178192 0x54416e814d0366 0xc1b1801d013a 0x4940648138803b)) (q (w 0x59415a83330196 0x7e1ba8187016a 0x32c09280bb001d 0x54402f82dd065a) (w 0x7c0458205013a 0xd1a007c003003a 0x1c403181b307fa 0x22c007839306ee))) (q (q (w 0x3e001801d003e 0x97c0b580c9066d 0x51c04483a3055a 0xe040a680190286) (w 0x26417b809d05ba 0x67c06583368033 0xde4090811302ca 0xe8404e82d10032)) (q (w 0x44001800f0716 0x84001c36906c6 0x140788398801f 0x43c1a440118006) (w 0x2f400880130376 0xdba001c00f0006 0xa3c066400f802a 0x7f417b82630836))))) (q (q (q (q (w 0x4cc070809903fe 0xc127836f037e 0x461b282a306c6 0xd82009c0d50759) (w 0x10ec1b840158242 0x4c04c82d9002a 0xd940088363001e 0x6f41ea400f86d6)) (q (w 0xdbc07c807b0232 0xc007815f06be 0x1040b1401186d6 0x2603380088027) (w 0x6f4020807b06bd 0x560cd81b502c6 0xdec08d801306bd 0x66c008836f002a))) (q (q (w 0x462007c003001e 0x55c0af835f01f2 0xefa009c3650023 0x103413281a1009e) (w 0x88c0d8820b0412 0x59c0658296802b 0x661a88145022a 0xd0c10280cb0655)) (q (w 0x640388063028a 0x31c0318342803b 0x6cc038401f8176 0x21400f801d06ee) (w 0x36200ac015044e 0x7d200ec34f0292 0x1840fb8181059e 0x2ec0e98121012e)))) (q (q (q (w 0x54001800f003a 0xdbc001800f06c6 0x2ec00c40158026 0x64033813c8033) (w 0xdbc00a836706c6 0xf12007c00f0026 0x3e001800f014a 0x19c04b40138042)) (q (w 0x4a00ac05d057a 0x81a007c00f038e 0x5cc108818f0392 0xc1405a82e3036e) (w 0x4cc0fc83670142 0xdbc1b583650006 0x1400a83988027 0x340608011000b))) (q (q (w 0x76c03a400d8026 0x7140dc816902e6 0x1e40fc8095037a 0xb9404c82e90386) (w 0x51401a836b016a 0xdbc1b1810b0232 0x57c1af80f9023e 0x2ac1b380030406)) (q (w 0x46007822f001a 0xdbc050800906c1 0x8bc05583670022 0x3aa004c00d001e) (w 0x29c0778143015e 0xd7c02a808f01f2 0xb2401e815f000e 0xfc060809d000a))))))))) (q (q (q (q (w 0x2405c81a50246 0xe001800d0316 0x4a2002c087019d 0x2d415a8073002e) (w 0x284182801a800f 0xd1a003c00700c2 0x1cc0c882cb0196 0xec06580648013)) (q (w 0x2407982cb0162 0xad400383670002 0xdbc04e82c9016a 0x6001815f06be) (w 0x102c01d810b0729 0x57c1af83630002 0xa000c09d0592 0x702000c001038e))) (q (q (w 0x50c156825f0496 0xd7c04c82f7023e 0xcfa003c00302be 0xb241b1810b006e) (w 0x47c0a48229013a 0x57c1af8003000e 0x600181c70002 0x59c0c380050679)) (q (w 0x49404b40058002 0x5141a74007852e 0x1a002c00506c6 0x89c00280bb018e) (w 0xc0e380010006 0x8ca001c12d0003 0xac41b681110822 0xd9a002c0a105e2)))) (q (q (w 0x1400140078016 0x27416480ec8007 0x2741688110800b 0x27416881168013) (w 0x37c0ec81f500c2 0x2408e829d0502 0xb440018001000e 0x1409f8361013a)) (w 0x502ba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2460605 : (runProg 5 (evenMask 217) (s2460605,get4 s2460605 0) p2460605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h17 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u17 Z830 17)
  have u18 := Z883
  have u82 := Z884
  have u22 := (R u18 (R u17 Z886 17) 18)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u33 := (R u17 Z3989 17)
  have u50 := (R u17 Z4001 17)
  have u114 := (R u17 Z4002 17)
  have u19 := (R u18 (R u17 (R u1 Z833 1) 17) 18)
  have u21 := (R u18 (R u17 (R u1 Z836 1) 17) 18)
  have u25 := (R u18 (R u17 (R u1 Z838 1) 17) 18)
  have u49 := (R u18 (R u17 (R u1 Z840 1) 17) 18)
  have good : Claims4 f s2460605 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2242,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z615 u108 108),Z2965,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1214,Z3833,Z1214,Z1214⟩,⟨Z1792,Z4055,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z232 65),(R Z2460 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z700,(R (R Z3123 u108 108) u128 128),Z700,Z700⟩,⟨(R u32 Z1401 32),Z3883,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z1898,Z4131,Z1898,Z1898⟩⟩,⟨⟨Z345,Z2647,Z345,Z345⟩,⟨(R u32 (R u15 Z787 15) 32),Z3536,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R Z1498 u125 125),Z3918,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u56 Z2021 56)⟩,⟨⟨Z512,(R u56 Z2755 56),Z512,Z512⟩,⟨(R Z1070 u81 81),Z3635,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u32 Z1618 32),(R u17 Z3983 17),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2094⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2325 u110 110) u111 111) u125 125),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u15 Z622 15),(R (R Z3015 u114 114) u121 121),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u82 Z1328 82),Z3854,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1837 98),Z4103,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2485 u110 110) u111 111) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z721 u110 110),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1424,Z3895,Z1424,Z1424⟩,⟨(R u98 Z1932 98),Z4139,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z404,Z2693,Z404,Z404⟩,⟨Z818,Z3543,Z818,Z818⟩,⟨(R u32 Z1516 32),Z3930,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2041⟩,⟨⟨Z542,Z2789,Z542,Z542⟩,⟨(R u82 Z1120 82),Z3758,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u17 Z3997 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨Z172,(R u63 Z2390 63),Z172,Z172⟩,⟨Z652,Z3091,Z652,Z652⟩,⟨(R (R (R (R Z1363 u19 19) u25 25) u31 31) u59 59),Z3862,(R (R (R (R Z1363 u19 19) u25 25) u31 31) u59 59),(R (R (R (R Z1363 u19 19) u25 25) u31 31) u59 59)⟩,⟨Z1866,Z4109,Z1866,Z1866⟩⟩,⟨⟨Z287,(R (R (R Z2615 u49 49) u55 55) u59 59),Z287,Z287⟩,⟨(R u15 Z735 15),Z3333,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1440,Z3901,Z1440,Z1440⟩,(R Z1982 u55 55)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2721 u49 49) u55 55) u61 61),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z910 82),Z3579,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1535,Z3944,Z1535,Z1535⟩,Z2052⟩,⟨⟨Z554,(R u56 Z2878 56),Z554,Z554⟩,⟨(R (R (R Z1154 u19 19) u31 31) u55 55),Z3787,(R (R (R Z1154 u19 19) u31 31) u55 55),(R (R (R Z1154 u19 19) u31 31) u55 55)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u17 Z4015 17),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R (R (R Z2217 u108 108) u111 111) u123 123)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u63 (R u15 Z2401 15) 63),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z665 u79 79),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u95 Z1373 95),Z3875,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z1888,Z4115,Z1888,Z1888⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z2641 u119 119) u123 123),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z777,Z3341,Z777,Z777⟩,⟨(R (R (R (R Z1473 u21 21) u25 25) u31 31) u61 61),Z3909,(R (R (R (R Z1473 u21 21) u25 25) u31 31) u61 61),(R (R (R (R Z1473 u21 21) u25 25) u31 31) u61 61)⟩,(R (R Z2009 u111 111) u119 119)⟩,⟨⟨Z497,(R (R Z2748 u119 119) u125 125),Z497,Z497⟩,⟨(R u82 Z1010 82),Z3614,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1548 u96 96),Z3952,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2064⟩,⟨⟨Z597,(R (R (R u57 (R Z2933 u49 49) 57) u59 59) u61 61),Z597,Z597⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3828,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1781,Z4040,Z1781,Z1781⟩,Z2229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u108 108),(R u57 Z2966 57),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1267,Z3835,Z1267,Z1267⟩,⟨(R Z1795 u97 97),Z4056,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z718,Z3177,Z718,Z718⟩,⟨Z1404,Z3884,Z1404,Z1404⟩,⟨(R Z1900 u97 97),Z4132,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨Z400,(R u56 Z2652 56),Z400,Z400⟩,⟨(R u32 Z796 32),Z3539,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1500,(R u17 Z3920 17),Z1500,Z1500⟩,(R u56 Z2025 56)⟩,⟨⟨(R u15 Z518 15),(R (R Z2778 u22 22) u50 50),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1103 82),Z3686,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u17 Z3985 17),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,Z2103⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2326 u110 110) u111 111) u125 125),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z634 15),(R (R Z3016 u114 114) u121 121),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u82 Z1329 82),Z3858,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1838 98),Z4104,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z244,(R (R (R Z2486 u108 108) u111 111) u128 128),Z244,Z244⟩,⟨(R Z722 u110 110),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1428,Z3896,Z1428,Z1428⟩,⟨(R u98 Z1943 98),Z4140,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2696 u114 114) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z821,Z3572,Z821,Z821⟩,⟨Z1532,Z3931,Z1532,Z1532⟩,Z2042⟩,⟨⟨Z546,Z2799,Z546,Z546⟩,⟨(R u82 Z1121 82),Z3762,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1735 98),(R u17 Z3999 17),(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u98 Z2152 98)⟩⟩,⟨⟨⟨Z175,(R u63 (R u15 Z2392 15) 63),Z175,Z175⟩,⟨Z653,(R (R Z3093 u59 59) u64 64),Z653,Z653⟩,⟨(R (R (R Z1364 u25 25) u31 31) u59 59),Z3864,(R (R (R Z1364 u25 25) u31 31) u59 59),(R (R (R Z1364 u25 25) u31 31) u59 59)⟩,⟨Z1880,Z4112,Z1880,Z1880⟩⟩,⟨⟨Z288,(R (R (R (R Z2616 u19 19) u49 49) u55 55) u59 59),Z288,Z288⟩,⟨(R (R u15 Z747 15) u31 31),Z3335,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R (R Z1469 u21 21) u25 25) u31 31) u61 61),Z3902,(R (R (R (R Z1469 u21 21) u25 25) u31 31) u61 61),(R (R (R (R Z1469 u21 21) u25 25) u31 31) u61 61)⟩,Z1985⟩,⟨⟨Z455,Z2732,Z455,Z455⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3589,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1536,Z3945,Z1536,Z1536⟩,Z2055⟩,⟨⟨Z558,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z558,Z558⟩,⟨(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55),Z3801,(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55),(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55)⟩,⟨Z1746,Z4022,Z1746,Z1746⟩,(R (R Z2218 u108 108) u111 111)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u63 (R u15 Z2402 15) 63),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z667 u79 79),(R (R Z3119 u123 123) u128 128),(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u95 Z1384 95),Z3880,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z1892,Z4124,Z1892,Z1892⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z2642 u119 119) u123 123),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 (R u15 Z780 15) 32),Z3463,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u95 Z1475 95),Z3913,(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R (R Z2010 u111 111) u119 119)⟩,⟨⟨Z498,(R (R Z2750 u119 119) u125 125),Z498,Z498⟩,⟨(R u82 Z1011 82),Z3617,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3959,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,(R u57 Z2067 57)⟩,⟨⟨Z612,(R (R (R u57 (R (R Z2934 u25 25) u49 49) 57) u59 59) u61 61),Z612,Z612⟩,⟨(R u56 Z1192 56),Z3829,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1789,Z4041,Z1789,Z1789⟩,Z2233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z618,Z3003,Z618,Z618⟩,⟨(R (R Z1285 u81 81) u121 121),Z3837,(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨(R u98 Z1826 98),Z4063,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2483 u108 108) u110 110) u111 111),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z719 u110 110),(R (R Z3199 u61 61) u64 64),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u32 Z1413 32),Z3885,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z1901 u97 97),Z4135,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z401,Z2681,Z401,Z401⟩,⟨Z814,Z3540,Z814,Z814⟩,⟨(R u32 Z1503 32),Z3923,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u56 Z2028 56)⟩,⟨⟨(R u15 Z519 15),Z2787,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1109 82),Z3722,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u17 Z3993 17),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R (R Z2114 u97 97) u121 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2332,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z650,Z3071,Z650,Z650⟩,⟨(R u82 Z1332 82),Z3860,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1850 u108 108),Z4105,(R Z1850 u108 108),(R Z1850 u108 108)⟩⟩,⟨⟨Z275,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z275,Z275⟩,⟨(R Z723 u110 110),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1429,(R u17 Z3898 17),Z1429,Z1429⟩,⟨(R u98 Z1944 98),Z4167,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2699 u114 114) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z824 u79 79) u96 96),Z3574,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1533,Z3938,Z1533,Z1533⟩,Z2044⟩,⟨⟨Z547,(R (R Z2802 u114 114) u120 120),Z547,Z547⟩,⟨(R (R (R (R Z1151 u19 19) u21 21) u31 31) u55 55),Z3763,(R (R (R (R Z1151 u19 19) u21 21) u31 31) u55 55),(R (R (R (R Z1151 u19 19) u21 21) u31 31) u55 55)⟩,⟨(R u98 Z1736 98),(R u17 Z4005 17),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 Z2163 98)⟩⟩,⟨⟨⟨Z184,(R u63 Z2396 63),Z184,Z184⟩,⟨Z663,(R (R Z3094 u59 59) u64 64),Z663,Z663⟩,⟨(R (R (R Z1366 u19 19) u31 31) u59 59),Z3873,(R (R (R Z1366 u19 19) u31 31) u59 59),(R (R (R Z1366 u19 19) u31 31) u59 59)⟩,⟨Z1886,Z4113,Z1886,Z1886⟩⟩,⟨⟨Z300,(R (R (R Z2619 u19 19) u55 55) u59 59),Z300,Z300⟩,⟨(R (R u15 Z748 15) u31 31),Z3337,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R (R (R Z1470 u25 25) u31 31) u61 61),Z3906,(R (R (R Z1470 u25 25) u31 31) u61 61),(R (R (R Z1470 u25 25) u31 31) u61 61)⟩,(R (R Z2005 u111 111) u119 119)⟩,⟨⟨Z486,Z2745,Z486,Z486⟩,⟨(R u82 Z1000 82),Z3593,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1545,Z3949,Z1545,Z1545⟩,(R Z2058 u120 120)⟩,⟨⟨(R Z559 u79 79),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1178 u119 119),Z3813,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1777,Z4034,Z1777,Z1777⟩,(R (R (R Z2219 u108 108) u111 111) u123 123)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z2458 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z668 u79 79),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨Z1394,Z3881,Z1394,Z1394⟩,⟨Z1893,Z4127,Z1893,Z1893⟩⟩,⟨⟨Z333,(R (R Z2645 u119 119) u123 123),Z333,Z333⟩,⟨(R u32 (R u15 Z783 15) 32),Z3465,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u95 Z1476 95),Z3916,(R u95 Z1476 95),(R u95 Z1476 95)⟩,Z2011⟩,⟨⟨(R Z509 u66 66),(R (R Z2752 u119 119) u125 125),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1057,Z3619,Z1057,Z1057⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3960,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R u57 Z2076 57)⟩,⟨⟨(R Z613 u108 108),(R (R (R u57 (R Z2935 u25 25) 57) u59 59) u61 61),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3830,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1790,Z4048,Z1790,Z1790⟩,Z2235⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z2323 u110 110) u111 111) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z621 15),Z3004,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u82 Z1325 82),Z3841,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1828 98),Z4064,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z720 u110 110),(R (R Z3200 u61 61) u64 64),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1423,Z3886,Z1423,Z1423⟩,⟨(R u34 Z1922 34),Z4136,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z403,Z2682,Z403,Z403⟩,⟨Z816,Z3542,Z816,Z816⟩,⟨(R u32 Z1504 32),Z3928,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2039⟩,⟨⟨(R u15 Z531 15),Z2788,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z1113 82),Z3745,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u17 Z3995 17),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R (R Z2115 u97 97) u121 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z651,Z3085,Z651,Z651⟩,⟨(R u82 Z1334 82),Z3861,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z1852,Z4108,Z1852,Z1852⟩⟩,⟨⟨Z281,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z281,Z281⟩,⟨(R u15 Z726 15),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1436,Z3900,Z1436,Z1436⟩,(R Z1979 u55 55)⟩,⟨⟨(R u65 Z447 65),Z2700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z907 82),Z3575,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1534,(R u17 Z3941 17),Z1534,Z1534⟩,Z2046⟩,⟨⟨Z548,(R (R Z2805 u114 114) u120 120),Z548,Z548⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z3784,(R (R (R Z1153 u21 21) u31 31) u55 55),(R (R (R Z1153 u21 21) u31 31) u55 55)⟩,⟨(R u98 Z1739 98),(R u17 Z4013 17),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R Z2191 u59 59)⟩⟩,⟨⟨⟨Z185,(R u63 (R u15 Z2398 15) 63),Z185,Z185⟩,⟨Z664,(R (R Z3096 u59 59) u64 64),Z664,Z664⟩,⟨(R (R (R (R Z1367 u19 19) u25 25) u31 31) u59 59),Z3874,(R (R (R (R Z1367 u19 19) u25 25) u31 31) u59 59),(R (R (R (R Z1367 u19 19) u25 25) u31 31) u59 59)⟩,⟨Z1887,Z4114,Z1887,Z1887⟩⟩,⟨⟨(R u15 Z308 15),Z2624,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u15 Z749 15) u31 31),Z3339,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨(R (R (R Z1471 u21 21) u31 31) u61 61),Z3908,(R (R (R Z1471 u21 21) u31 31) u61 61),(R (R (R Z1471 u21 21) u31 31) u61 61)⟩,(R (R Z2008 u111 111) u119 119)⟩,⟨⟨Z489,(R (R Z2747 u119 119) u125 125),Z489,Z489⟩,⟨(R u82 Z1007 82),Z3596,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1546,Z3951,Z1546,Z1546⟩,(R Z2060 u120 120)⟩,⟨⟨Z593,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z593,Z593⟩,⟨Z1182,Z3826,Z1182,Z1182⟩,⟨Z1780,Z4038,Z1780,Z1780⟩,(R (R (R Z2221 u108 108) u111 111) u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z2459 u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z670 u79 79),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u32 Z1400 32),Z3882,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z1894,Z4128,Z1894,Z1894⟩⟩,⟨⟨Z342,(R (R Z2646 u119 119) u123 123),Z342,Z342⟩,⟨(R u32 (R u15 Z785 15) 32),Z3467,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u95 Z1487 95),Z3917,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u56 Z2019 56)⟩,⟨⟨(R Z510 u66 66),Z2753,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1065,Z3620,Z1065,Z1065⟩,⟨(R u127 (R u95 Z1597 95) 127),(R u17 Z3981 17),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,Z2091⟩,⟨⟨(R Z614 u108 108),(R (R (R u57 (R (R Z2938 u25 25) u49 49) 57) u59 59) u61 61),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1211,Z3832,Z1211,Z1211⟩,⟨Z1791,Z4053,Z1791,Z1791⟩,Z2240⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2460605 ok2460605)
