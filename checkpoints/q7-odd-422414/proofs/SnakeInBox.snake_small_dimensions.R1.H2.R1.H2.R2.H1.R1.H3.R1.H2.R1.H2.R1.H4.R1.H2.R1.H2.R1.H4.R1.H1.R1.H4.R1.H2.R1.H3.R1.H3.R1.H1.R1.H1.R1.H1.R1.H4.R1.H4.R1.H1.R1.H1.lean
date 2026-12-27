import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (lf 548871) (lf 33539064487979) (lf 56631493189671) (lf 3309941)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 7046766631) (lf 14027432081) (lf 14020102025498824900668) (lf 136351656640566)) (node (lf 32439284441139) (lf 136903762043033) (lf 3350935) (lf 128658296356966))) (node (node (lf 13745036271623) (lf 8389107741) (lf 66528037642343) (lf 3539325)) (node (lf 119859250954386) (lf 58829979639883) (lf 16443662563) (lf 12482723875)) (node (lf 58827831877675) (lf 133605361361107) (lf 3285391) (lf 14630469699)) (node (lf 3825639475) (lf 14832853203) (lf 3359055) (lf 3825639475))) (node (node (lf 113261375783046) (lf 11806492702015035408416) (lf 136905372803241) (lf 117657408552976)) (node (lf 1400995) (lf 7315628109) (lf 112434676557187076642734132) (lf 16107462768)) (node (lf 7315267629) (lf 14295916693) (lf 3178789) (lf 133054732320846)) (node (lf 11437260579666835947542) (lf 995415378645057692) (lf 3539291) (lf 11437260579666835947542))) (node (node (lf 46731190542357) (lf 47834058006599) (lf 68726792478797) (lf 10201096216)) (node (lf 25841275035655) (lf 14027448523) (lf 136905573990584) (lf 128654538260526)) (node (lf 3288719401) (lf 119311441748167) (lf 3522863) (lf 131956025983066)) (node (lf 66524279136281) (lf 133606435250403) (lf 3244397) (lf 66524279136281)))) (node (node (node (lf 1335431) (lf 1414164371814629418) (lf 1612345298024710182) (lf 3408249)) (node (lf 101165338624136) (lf 7047094345) (lf 132506990739664) (lf 119857237147676)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 1056831) (lf 117660227125306)) (node (lf 63225878470707) (lf 16711885001) (lf 3473729) (lf 15436054630))) (node (node (lf 900812294115631238) (lf 516151) (lf 66527500754985) (lf 3441023)) (node (lf 14832345237) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 13825761358)) (node (lf 90067113590792198824411146) (lf 981902380739747986) (lf 3416479) (lf 15704342595)) (node (lf 7852204085) (lf 1810651) (lf 3490127) (lf 7852204085))) (node (node (lf 1204243) (lf 680003) (lf 1925227) (lf 126453501706256)) (node (lf 1384611) (lf 15906480331) (lf 1117027413064843444) (lf 16644333688)) (node (lf 15906218155) (lf 16443482325) (lf 3309861) (lf 14362124374)) (node (lf 101167352135846) (lf 14832836817) (lf 3309923) (lf 101167352135846))) (node (node (lf 954862087250813074) (lf 56630687883271) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 56628540137479) (lf 62127843434573) (lf 1990891) (lf 11677958190)) (node (lf 62125695688721) (lf 14497276102) (lf 3391797) (lf 15435874405)) (node (lf 8120639529) (lf 1876069) (lf 3408241) (lf 8120639529)))) (node (node (node (lf 2617434119) (lf 4094124077) (lf 127008828350631) (lf 3539321)) (node (lf 972878684850651272) (lf 14564335817) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 11879653513) (lf 63228026200147) (lf 8658067569) (lf 126456320278586)) (node (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3178821) (lf 15704490090))) (node (node (lf 112161729937549) (lf 4228309039) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 2214830097) (lf 119860593524939) (lf 66528306159669) (lf 14631067738)) (node (lf 129205167055019) (lf 7852433491) (lf 3547567) (lf 1015875)) (node (lf 16443154611) (lf 68725718605853) (lf 3424599) (lf 16443154611))) (node (node (lf 5570453523) (lf 1679561) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 1482921) (lf 15906611405) (lf 66527500640313) (lf 102266258800686)) (node (lf 11142112670088899674150) (lf 48934106587159) (lf 3309863) (lf 131955757547606)) (node (lf 12282380454) (lf 1802448) (lf 3424615) (lf 12282380454))) (node (node (lf 47832447000599) (lf 127008023060679) (lf 132507057873069) (lf 131951596797976)) (node (lf 127005875314855) (lf 62127843385361) (lf 1925307) (lf 117659958689846)) (node (lf 7583703081) (lf 66526426882121) (lf 3506487) (lf 16107044965)) (node (lf 101717107875993) (lf 958565) (lf 3539313) (lf 101717107875993)))) (node (node (node (lf 13355786375) (lf 68723570860077) (lf 1044962122311188646) (lf 3391869)) (node (lf 12550643859) (lf 14564270217) (lf 1666395641519816786) (lf 11677319203)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 1056881) (lf 136351925076026)) (node (lf 133603213631667) (lf 1558297154291458130) (lf 3342661) (lf 136355683172466))) (node (node (lf 13892968593) (lf 3825606689) (lf 132506789404841) (lf 100065222246416)) (node (lf 352291) (lf 6241755211) (lf 68727597867061) (lf 15436374118)) (node (lf 4094009387) (lf 7852433429) (lf 3490073) (lf 15369617486)) (node (lf 31339772796967) (lf 14832853197) (lf 3391835) (lf 31339772796967))) (node (node (lf 1728659) (lf 1876173) (lf 1062978719843958954) (lf 10939990040)) (node (lf 1876149) (lf 1504253957957607498) (lf 13872528070709319761976) (lf 119858445107246)) (node (lf 11879702695) (lf 12617996333166656897094) (lf 3359023) (lf 14630559834)) (node (lf 3825655849) (lf 63229100089443) (lf 3342697) (lf 3825655849))) (node (node (lf 1253401) (lf 127008023044231) (lf 1974385) (lf 10469269532)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 68727329366077) (lf 126456051843126)) (node (lf 132503030849705) (lf 14564384969) (lf 3440955) (lf 16643981413)) (node (lf 833265998702641304) (lf 2007269) (lf 3473779) (lf 833265998702641304))))) (node (node (node (node (lf 548875) (lf 11584834534455804051498) (lf 1612345848116297798) (lf 3342709)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 13577380161132188794928) (lf 10469531676)) (node (lf 3825606697) (lf 16174948553) (lf 14020102025498824769596) (lf 12214829110)) (node (lf 32439150206995) (lf 16711885013) (lf 3375425) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 103916332548252) (lf 62129454243913) (lf 3359103)) (node (lf 1286173) (lf 50033081278475) (lf 16309313715) (lf 12483584058)) (node (lf 32438747488267) (lf 133605361377491) (lf 3293443) (lf 827459)) (node (lf 3557187605) (lf 14832853203) (lf 3408207) (lf 3557187605))) (node (node (lf 1187857) (lf 11806492700915523780640) (lf 8855486620552901755048) (lf 119856431841296)) (node (lf 1466531) (lf 7315496973) (lf 136905641320661) (lf 16241279011)) (node (lf 7315365933) (lf 14832836821) (lf 3195173) (lf 136353267253326)) (node (lf 11437260579666835849238) (lf 6376087639) (lf 3318163) (lf 11437260579666835849238))) (node (node (lf 10182981059645284720658) (lf 56630151028807) (lf 68726792478765) (lf 113259898847256)) (node (lf 56628540153895) (lf 14027448519) (lf 1121530463204868280) (lf 131953073193006)) (node (lf 62125695688745) (lf 118761685926086) (lf 3211569) (lf 133055537627226)) (node (lf 3825639449) (lf 1053968771944571042) (lf 3342701) (lf 3825639449)))) (node (node (node (lf 1335443) (lf 1532075) (lf 128108608643271) (lf 3424633)) (node (lf 118757524668552) (lf 14027399367) (lf 132506990739632) (lf 15369207836)) (node (lf 12416524455) (lf 1728595) (lf 778303) (lf 119859250413626)) (node (lf 63225610002451) (lf 14564270233) (lf 3506497) (lf 131957099724906))) (node (node (lf 900812294652502150) (lf 516143) (lf 66528037642313) (lf 3473791)) (node (lf 990895282651824268) (lf 120410416455883) (lf 2007157) (lf 14362001443)) (node (lf 90068884478223274941366282) (lf 1089990970819895442) (lf 3449251) (lf 16107044931)) (node (lf 93091568025198314593337364) (lf 1810525) (lf 3162451) (lf 93091568025198314593337364))) (node (node (lf 3422724115) (lf 811075) (lf 59930565173323) (lf 128652524994576)) (node (lf 1417379) (lf 14832771277) (lf 2039929) (lf 1015843)) (node (lf 15906250925) (lf 14832803989) (lf 3326245) (lf 15369683030)) (node (lf 12349530290) (lf 14765719760) (lf 3342691) (lf 12349530290))) (node (node (lf 954862087519248530) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 15369175064)) (node (lf 88858040197222780681601030) (lf 62127843434569) (lf 1990875) (lf 102266795671606)) (node (lf 3288702993) (lf 14430126278) (lf 3359031) (lf 15436914790)) (node (lf 8120639513) (lf 827491) (lf 3441009) (lf 8120639513)))) (node (node (node (lf 4764917767) (lf 4094124061) (lf 127558852821190) (lf 3187075)) (node (lf 1286291) (lf 15638077641) (lf 1990771) (lf 133051376877596)) (node (lf 15637815465) (lf 63228026216531) (lf 1056893) (lf 128655343566906)) (node (lf 100617462112403) (lf 1794139) (lf 3195205) (lf 133057014022256))) (node (node (lf 1187975) (lf 4094107697) (lf 108807751488355205353373736) (lf 85771570872336)) (node (lf 2214797329) (lf 128657491853515) (lf 68727329415253) (lf 1876003)) (node (lf 837765199746654370) (lf 6241853525) (lf 3383707) (lf 117661569302606)) (node (lf 12416622741) (lf 68725718556701) (lf 3473751) (lf 12416622741))) (node (node (lf 1220755) (lf 1745097) (lf 1630361895557480490) (lf 9664692240)) (node (lf 1876137) (lf 14832738445) (lf 13872528070710125199448) (lf 11677491246)) (node (lf 1360121175547961386) (lf 52232775720983) (lf 3326247) (lf 133055269191766)) (node (lf 1515577) (lf 1769680) (lf 3457383) (lf 1515577))) (node (node (lf 47832446984211) (lf 127008023109831) (lf 132507057627309) (lf 133051108442136)) (node (lf 100617059360903) (lf 14027448525) (lf 1794235) (lf 119858981978166)) (node (lf 7583703057) (lf 66526426882073) (lf 3522871) (lf 16108003440)) (node (lf 136901614297257) (lf 1876195) (lf 3359091) (lf 136901614297257)))) (node (node (node (lf 1368199) (lf 68723570860061) (lf 127558852591782) (lf 3416479)) (node (lf 1532051) (lf 15638012041) (lf 1666395641519816754) (lf 11678277678)) (node (lf 1400875) (lf 120410953392339) (lf 3162371) (lf 12483264570)) (node (lf 133602945163411) (lf 1558297154291458122) (lf 3211591) (lf 16241361010))) (node (node (lf 1433735) (lf 11806492702015303909424) (lf 136904835915977) (lf 102264245534736)) (node (lf 417827) (lf 7315497035) (lf 66528305913909) (lf 15704342563)) (node (lf 3020251149) (lf 14564368595) (lf 3391773) (lf 126457662455886)) (node (lf 31339772796951) (lf 14832853149) (lf 3440987) (lf 31339772796951))) (node (node (lf 14161436819) (lf 1876181) (lf 1941613) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 1504253957957607494) (lf 136904835801273) (lf 11677769774)) (node (lf 96768768688294) (lf 12617996333166656897046) (lf 3408175) (lf 15369715802)) (node (lf 3825655833) (lf 106993846205060452603936802) (lf 3359083) (lf 3825655833))) (node (node (lf 48929945346069) (lf 963883583378350214) (lf 62129722695761) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 16174948559) (lf 68727329235005) (lf 128655075131446)) (node (lf 132503030849681) (lf 16711885015) (lf 3473723) (lf 16644874360)) (node (lf 1116994424628740264) (lf 1892455) (lf 3506547) (lf 1116994424628740264))))) (node (node (node (node (lf 9518817198302440800262) (lf 1414164371881812018) (lf 1612345848116297766) (lf 3252619)) (node (lf 119309428007061) (lf 5973286983) (lf 13577380161131920359472) (lf 113260167282716)) (node (lf 7046832169) (lf 14027399313) (lf 14020102025498287898684) (lf 12482797626)) (node (lf 63225878454323) (lf 14564368537) (lf 3408193) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 103916332482716) (lf 62129454243881) (lf 3383707)) (node (lf 10478164998020239958036) (lf 58829174300683) (lf 16309182643) (lf 548899)) (node (lf 58827831894059) (lf 120410953375891) (lf 3326211) (lf 1876035)) (node (lf 7852171315) (lf 14832853195) (lf 3440975) (lf 7852171315))) (node (node (lf 14026940553) (lf 581699) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 1859747) (lf 14027432139) (lf 136905641320629) (lf 16241680498)) (node (lf 7315234829) (lf 16443449557) (lf 3227941) (lf 13825441870)) (node (lf 11437260579116744491030) (lf 6376087631) (lf 3514795) (lf 11437260579116744491030))) (node (node (lf 86321931657363) (lf 56630687948871) (lf 68727060930637) (lf 117657945423896)) (node (lf 30239724199943) (lf 114363102478534) (lf 136904768684216) (lf 133052584837166)) (node (lf 3288719377) (lf 14497276114) (lf 3162419) (lf 136354072559706)) (node (lf 8120639541) (lf 1089997568963535010) (lf 3285391) (lf 8120639541)))) (node (node (node (lf 10872832134) (lf 1548349) (lf 128108608643239) (lf 3449251)) (node (lf 118759605084308) (lf 14564270279) (lf 132506990543024) (lf 126454307012636)) (node (lf 15637749927) (lf 50033618231379) (lf 210015311609918) (lf 12483076154)) (node (lf 63225878437907) (lf 16711884953) (lf 3522881) (lf 133056611369066))) (node (node (lf 2885787659) (lf 4228341815) (lf 66528037642281) (lf 3506559)) (node (lf 18143888220177) (lf 129206509478091) (lf 68727597867123) (lf 14362632278)) (node (lf 102816082665643) (lf 1744981) (lf 3482023) (lf 16241279043)) (node (lf 12416622771) (lf 68725718605909) (lf 3359063) (lf 12416622771))) (node (node (lf 3422740499) (lf 598083) (lf 59930564976683) (lf 131951059927056)) (node (lf 1482915) (lf 15906513101) (lf 66528306077753) (lf 1335420)) (node (lf 1433647) (lf 1761367) (lf 3162407) (lf 126458199326806)) (node (lf 101167352135846) (lf 14765719760) (lf 3359079) (lf 101167352135846))) (node (node (lf 47830433718291) (lf 118211393167559) (lf 110016824881924623227781164) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 44535523123217) (lf 1990843) (lf 12214362166)) (node (lf 7583703085) (lf 1777753) (lf 3408183) (lf 15704342629)) (node (lf 101717107974297) (lf 860261) (lf 3457393) (lf 101717107974297)))) (node (node (node (lf 4765048839) (lf 8389107771) (lf 127558852821158) (lf 3219847)) (node (lf 1532061) (lf 14027399305) (lf 64329148555315) (lf 136349911810076)) (node (lf 12416524425) (lf 50033618214931) (lf 8658034801) (lf 131953878499386)) (node (lf 133602945179827) (lf 52233044189267) (lf 3260741) (lf 136355548954736))) (node (node (lf 1433745) (lf 4094107681) (lf 136905372803303) (lf 10939924496)) (node (lf 1297054836503805968) (lf 1679437) (lf 68727329415221) (lf 1876131)) (node (lf 1053944578930204834) (lf 7852466261) (lf 3227925) (lf 119860592590926)) (node (lf 16443187381) (lf 68725718491165) (lf 3490135) (lf 16443187381))) (node (node (lf 12013707411) (lf 1876169) (lf 15906726091) (lf 85772107743256)) (node (lf 1482925) (lf 1695823) (lf 13872528070710125199416) (lf 113261375242286)) (node (lf 1360121175547961382) (lf 48934106488855) (lf 3162411) (lf 136353804124246)) (node (lf 3825655861) (lf 14765719760) (lf 3506535) (lf 3825655861))) (node (node (lf 47832446984199) (lf 118211393151111) (lf 1067481769849749676) (lf 136349643374616)) (node (lf 127005875364007) (lf 132505178595533) (lf 133056612221114) (lf 12214640694)) (node (lf 91882494582086001678942224) (lf 14564384981) (lf 3359035) (lf 16241279077)) (node (lf 136901614297241) (lf 1908965) (lf 3391859) (lf 136901614297241)))) (node (node (node (lf 1630343) (lf 8389107765) (lf 127008761233574) (lf 3441021)) (node (lf 1794195) (lf 1663051) (lf 1666395641519685682) (lf 12214255651)) (node (lf 32438747504683) (lf 133605092925651) (lf 3187075) (lf 13825065027)) (node (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3244363) (lf 16644014200))) (node (node (lf 1695879) (lf 11806492702015303909408) (lf 136904835915945) (lf 9664225296)) (node (lf 811043) (lf 6241787981) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 7315234859) (lf 14832804051) (lf 3522845) (lf 128656685744206)) (node (lf 30239992635415) (lf 14832803997) (lf 3473755) (lf 30239992635415))) (node (node (lf 15944596496403) (lf 125358554317000) (lf 68727060930667) (lf 100065759117336)) (node (lf 1368103) (lf 1504253957890457670) (lf 136905574121688) (lf 15369355310)) (node (lf 1450033) (lf 12617996333166656798742) (lf 3457327) (lf 126458467762266)) (node (lf 8120639543) (lf 106994141352965631956762658) (lf 3391851) (lf 8120639543))) (node (node (lf 48930482233367) (lf 1035941177416278150) (lf 62129722695729) (lf 95667980976156)) (node (lf 8486322021408760414342) (lf 14027448465) (lf 68726792364093) (lf 131953610063926)) (node (lf 797232803100295312) (lf 14564384921) (lf 3506491) (lf 1015909)) (node (lf 1116994424494424216) (lf 57731273482279) (lf 3539315) (lf 1116994424494424216))))) (node (node (node (node (lf 1204359) (lf 1414164371881812010) (lf 1612345848116068390) (lf 3375481)) (node (lf 119309428007049) (lf 7047028807) (lf 132507057856689) (lf 117658213859356)) (node (lf 7046897705) (lf 16174948497) (lf 1056863) (lf 113262180548666)) (node (lf 32439284424723) (lf 136903762026649) (lf 3440961) (lf 136354877866086))) (node (node (lf 92919001391241) (lf 516155) (lf 66527500755017) (lf 3408255)) (node (lf 10478164998020239958028) (lf 58829979607051) (lf 133605898215603) (lf 1335363)) (node (lf 58827831861259) (lf 133605092909203) (lf 3350935) (lf 15435874371)) (node (lf 4094107701) (lf 14832853195) (lf 3457359) (lf 4094107701))) (node (node (lf 936845489248239752) (lf 614467) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 1103514964915290292) (lf 16643981347)) (node (lf 11879686315) (lf 14564368533) (lf 3260709) (lf 119861129461846)) (node (lf 101167352135846) (lf 6376054863) (lf 3162467) (lf 101167352135846))) (node (node (lf 117108525703317) (lf 47834057990151) (lf 68727060930605) (lf 119856968712216)) (node (lf 56628540203047) (lf 1712209) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 7583703087) (lf 118761685926086) (lf 3277107) (lf 14630748250)) (node (lf 3825541145) (lf 1089999767986790562) (lf 3375473) (lf 3825541145)))) (node (node (node (lf 1105927) (lf 4094124085) (lf 128108608413863) (lf 3473785)) (node (lf 118759605084296) (lf 15638012103) (lf 132506722107568) (lf 128653330300956)) (node (lf 12416589993) (lf 63227757764691) (lf 8658067577) (lf 15369453626)) (node (lf 92487031301390908245950482) (lf 136903761928345) (lf 3547567) (lf 136355146301546))) (node (node (lf 5033517067) (lf 4228341807) (lf 108807456308923179341512744) (lf 3539327)) (node (lf 2214830105) (lf 129207314800843) (lf 66528306159701) (lf 14630469667)) (node (lf 129204361732267) (lf 6241820755) (lf 3514795) (lf 16643981379)) (node (lf 12148170901) (lf 68725718605901) (lf 3408215) (lf 12148170901))) (node (node (lf 5570224147) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 1417385) (lf 14027432077) (lf 66528305946681) (lf 100067235512366)) (node (lf 26941189349415) (lf 52232775721043) (lf 3211559) (lf 128657222615126)) (node (lf 12349530278) (lf 1802456) (lf 3408231) (lf 12349530278))) (node (node (lf 47830433718279) (lf 127007486189767) (lf 132507057873101) (lf 128653061865496)) (node (lf 100617059377319) (lf 62127843434513) (lf 1925339) (lf 113261912113206)) (node (lf 3288670225) (lf 66526426882133) (lf 3424567) (lf 15705350250)) (node (lf 136901614297269) (lf 893029) (lf 3482023) (lf 136901614297269)))) (node (node (node (lf 1122439) (lf 68723570860085) (lf 1044962122311188646) (lf 3375485)) (node (lf 1794205) (lf 15638143177) (lf 64329148424243) (lf 10469998620)) (node (lf 15637881001) (lf 63227757748243) (lf 1056889) (lf 133053390143546)) (node (lf 102816619585683) (lf 12765570287955625001034) (lf 3293509) (lf 16107143280))) (node (node (lf 1695889) (lf 4094042145) (lf 132506789404873) (lf 95667175669776)) (node (lf 319523) (lf 5436448843) (lf 68727597867093) (lf 15435874339)) (node (lf 3288703019) (lf 7852499029) (lf 3277079) (lf 13825253454)) (node (lf 1499191) (lf 14832853205) (lf 3359067) (lf 1499191))) (node (node (lf 1466515) (lf 1745101) (lf 15906726059) (lf 10200834072)) (node (lf 1876141) (lf 12322848423588720623686) (lf 13872528070710125068344) (lf 117659421818926)) (node (lf 1360121175480811558) (lf 52232641470487) (lf 3326251) (lf 14362312790)) (node (lf 66524279136309) (lf 1859683) (lf 3211625) (lf 66524279136309))) (node (node (lf 10256632912558071889926) (lf 127007486173319) (lf 1080994217999302828) (lf 10201563160)) (node (lf 127005875298439) (lf 14027448521) (lf 68727329366109) (lf 15369420854)) (node (lf 132503030849709) (lf 136903762043093) (lf 3391803) (lf 16242221170)) (node (lf 136901614182553) (lf 1941733) (lf 3424627) (lf 136901614182553)))) (node (node (node (lf 13356032135) (lf 8389107757) (lf 1908841) (lf 3473789)) (node (lf 1794235) (lf 50033081294923) (lf 1666395090623021106) (lf 12215148598)) (node (lf 58827026571307) (lf 118211795902611) (lf 3195139) (lf 14362001475)) (node (lf 1482805) (lf 1558297154224275530) (lf 3342667) (lf 1482805))) (node (node (lf 1695919) (lf 11806492702015303843872) (lf 136905372803273) (lf 113259361976336)) (node (lf 1368227) (lf 7315529805) (lf 112434676543674628493180980) (lf 16107044899)) (node (lf 4094042157) (lf 16443416787) (lf 3293473) (lf 131955220676686)) (node (lf 11437260579666835947558) (lf 14832738461) (lf 3490139) (lf 11437260579666835947558))) (node (node (lf 46732801122323) (lf 1630279) (lf 62129722712141) (lf 102264782405656)) (node (lf 30239724216359) (lf 114912858300615) (lf 136905574121656) (lf 126455514972206)) (node (lf 3288719405) (lf 12617996332616565440534) (lf 3506479) (lf 128657491050586)) (node (lf 66524279136297) (lf 106994141370980030466244642) (lf 3457387) (lf 66524279136297))) (node (node (lf 48932092846103) (lf 1035945575462789254) (lf 13577380161132188991568) (lf 100066027552796)) (node (lf 3288670247) (lf 16174948557) (lf 14020102025498824900700) (lf 133053121708086)) (node (lf 1466419) (lf 136903762043081) (lf 3522875) (lf 1876092)) (node (lf 1531963) (lf 57731273252903) (lf 3277173) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa3cfc32306c5 0x59c31b47a187de 0x92c20147a382e6 0x2f420247a5848a) (w 0xa4412e47a7816e 0x1eae3d184848f53 0x160a3d6c6250b99 0x14c42c647af8c4a)) (q (w 0x1ec6306860a8b1b 0x18342f547b38b0e 0x5cc12045eb8c16 0x1ede1f084128f6b) (w 0x1b3a3dcc6250ab1 0x134a3ddc22b0452 0x18b428647bd8842 0x14323e0c52f0f7f))) (q (q (w 0x181c3e1c5330c46 0x1f1e31286068f8b 0x15d23e4c1eb09ad 0x170c2a445758c4a) (w 0x1f2e12780c70b2e 0x174a3e6c7c509ad 0x1f3e20485d38a5a 0x1ef23e8c10b0395)) (q (w 0x181c26a47d38f8a 0x15663d785588fab 0x72a3e3c7c70ad5 0x43422347d783a6) (w 0x1f6e31285e68fb3 0x143424287dd8c46 0x18142f047df8842 0x11ae063846b0a8a)))) (q (q (q (w 0x179a3f0c0e702a1 0x59c12047e38f72 0x1434298862e8fcb 0x1fa610986908fcf) (w 0x1baa3f5c0dd03a1 0x1eaa3f6c2270452 0x4940a947ab8842 0x8ac11386d08fdf)) (q (w 0x150430985648fe3 0x6fa0c7c0c7031e 0x103c222456583ba 0x85411d47f3851e) (w 0x1fde0da84c88feb 0x59c0a885590fe9 0xb3424547f9845e 0x10b424047fb891e))) (q (q (w 0xa441b4416382c6 0x1f6c2e647fd8516 0x13642f584808b9b 0x1ffe287845d0842) (w 0x14d2400c5750b05 0x3d420a45358c0a 0x20161c583d29007 0x1cca403c2fb07a5)) (q (w 0x1ab40064809807e 0x1a7e34f800c9017 0x185a406c6cd0019 0x89c11f480f8a66) (w 0x204e2f785a69023 0xf4a273c38d09cd 0x17142d448158606 0x15ba2afc55f0b53))))) (q (q (q (q (w 0x186c2c2456f8a56 0x206611f88178c32 0x15f240dc6250b6d 0x186c2bb481d8a5e) (w 0x207640e85be903f 0x185a358c6b10019 0xf0c3ab48219036 0x1a8c00648238ece)) (q (w 0x972412c0930d47 0x9cc172482785ee 0x209e1dc88269053 0x15ca314c6290a19) (w 0xfc39a47e78fce 0xf1c3a3482b8db2 0x14b42ae482d878a 0x20c62c48155105f))) (q (q (w 0x972419c7b90c2d 0xf0c379483585e6 0xf0c3ad48378de2 0x1ad400648398e96) (w 0x3241dc25d0d6b 0xf1c3568747013a 0x18942b5483d878a 0x20fe3d984d68ad7)) (q (w 0x70c420c56b0b05 0x14be29785709087 0x16b22d8c60d0b61 0x211630385ad8c4a) (w 0x14342ae85ef0c55 0x1582423c1550abb 0x16c42d245618a62 0x1bc40ee87549093)))) (q (q (q (w 0x213607a81d09097 0x159a427c61b0c31 0x6462a381910a42 0x14863a586ad01b5) (w 0x159e3bf86cd01b5 0x149e06385270a95 0x152e05f80c303a1 0x1ab604f809b0d61)) (q (w 0x1682366c80f0b41 0x186c2dc480f8c4a 0x21461cc85af0b73 0x1e5a429c5d1080d) (w 0x214a42ac74505f6 0x10d43a648538a56 0xb1c12e48578ea2 0xbcc42cc3d105ca))) (q (q (w 0x217607a841a90b7 0x1e1442fc3130eb9 0x854109869690c3 0x8fc3d7862290c7) (w 0x219611086238a1a 0x219e38882130d19 0x21a634982130e2d 0x21ae33e82210dd1)) (q (w 0x1212436c421080d 0x1a6c006486f8b9a 0x152e2a5800c8d37 0x14c1a580a900d5) (w 0x1aa6354800c90e3 0xd92439c1af00d5 0x2fc07d4875863e 0x122c149844481f7)))))) (q (q (q (q (q (w 0x17143164877891a 0xfd41fc84de8c5b 0x21ee0cb81ca90f3 0x21f61488297091d) (w 0x11da43fc52d0bd9 0x176a23bc3f7059a 0x49410345db8c4a 0x59412048818436)) (q (w 0x59441882409107 0x17da442c50b0a0e 0x18942f945f78c1a 0x221e087817c8c4b) (w 0x222628188170479 0x185a445c0e71109 0x1362446c44f0bb6 0x14ac30e488f8c0e))) (q (q (w 0x11d2295c60b0a06 0x213c304460b87ee 0x224e26a84ff1123 0x225611e88010409) (w 0x150444bc6130a35 0x18ea44cc0c7000a 0x2276383889b806e 0x70244fc61b0be9)) (q (w 0x181c2b684d706a6 0x17cc2fa85330a52 0x135a1a9c50b0a0e 0xd5c1a781c10f8e) (w 0x142c2838353093a 0xd4e0ae848c869f 0xd5e2fa861b0b9d 0x14a60a98559047d)))) (q (q (q (w 0x173e06e817f038d 0x146e28e851b0009 0x127228ec84f0bd1 0x186c2ad45f3895a) (w 0x77433a45f58aee 0x200410347c783b6 0x228e17c825c9143 0x140a298c5310afd)) (q (w 0x39c204457f895a 0x3141f983e4914b 0x229e2ba861687cb 0xd3e0c484ad069d) (w 0x223a454c1dd0481 0x108426c488f8842 0x12143ed85a09157 0x14b629685888b43))) (q (q (w 0x142c28382131129 0x14b629685ec8fb7 0x1d922f6c1890fb5 0x62424f47db83ba) (w 0x8f442081c0915b 0x177e2f785de915f 0x1772458c1890409 0x14c410145dd8c36)) (q (w 0x1f8e3f181529167 0x16aa45ac45b0911 0x93c18c85910c26 0x16ae25687448633) (w 0xf4c413c3b7104d 0xbec1e548b7879e 0xf401f869a9173 0xa6614c80469177))))) (q (q (q (q (w 0x1ed628585070f69 0x22f637181650c99 0x22f245fc14d02ce 0x141c45548bd8f46) (w 0x230622e85049157 0xd94136837504b9 0xa3413e48c386d6 0x231e1b58365118b)) (q (w 0x1742464c45d0905 0x1f4407d45d18c1a 0x1f461dc825c8c1b 0x972465c01f06d5) (w 0x1ff41b288cd8686 0x44c22248cf8596 0x972468c489091a 0x282469c37506f2))) (q (q (w 0xbec24648d580b2 0x23661c4825c91af 0x9720fec0cf03f9 0x6d426348db867a) (w 0x1f4246ec4dd09ca 0xdcc26b48df876e 0x107c27248e1895a 0x110a472c1d311c7)) (q (w 0x239e26e84e1022e 0x173624285cd080d 0x2236283888d0a09 0x141241ac2f71069) (w 0x49422e81531066 0xb92419c50b0a0e 0xf0c40548e985f6 0x18340e848eb8d62)))) (q (q (q (w 0x32476c0570c1b 0xf143ad46598cb2 0x185c28248ef8e72 0x225c2c845338a66) (w 0x842c8c24f000a 0x20c030805d0046 0x2262010c0ad0102 0x1012011c181030e)) (q (w 0x17621080e710de 0x1863a183c50ec9 0xf3a02ec50700b9 0x32040c365067a) (w 0xf1435440838192 0x21be02c80c98d62 0x237244bc30304b9 0x1bba478c4dd07f2))) (q (q (w 0x199a479c6f3078a 0x74247ac663078a 0xb2c1e748f78332 0x95c1c888f987a6) (w 0xf0c39948fb84a2 0x1ce247ec82d0e6a 0x202a47fc74b078e 0xf3a480c6a9078e)) (q (w 0x1d3a481c3d10522 0x18fa482c73d078e 0x1b5a483c641078e 0x1cfa484c6d5078e) (w 0x1c2a485c751078e 0x1d72486c7090786 0x1b62487c74d0786 0x199a488c6d70786))))))) (q (q (q (q (q (q (w 0x1412489c6650786 0x2456283845d0762 0x245e3a883c30ec1 0x9ea1f1c3f307c5) (w 0xabc1724919851a 0x6460c880c69237 0x72a48ec41107c9 0x12b43e641938326)) (q (w 0x24862dc8626923f 0x1642491c50d072e 0xd9214fc29f0546 0x88411e492586f6) (w 0x20fc11e49278a26 0xb4423a483f8a2e 0xe5c29985b688eb 0x24a622e844e8a67))) (q (q (w 0x972495c435091d 0x123a496c38b070a 0x1364497c15d083e 0x2362498c1eb0482) (w 0xbfc44b48d98706 0x12240a58474912f 0x11cc12e4475891e 0xaa499c87d0916)) (q (w 0xdaa015c047002e 0x189c286493584e6 0x12642e285fa926f 0x1f042df45fb8b7e) (w 0x45608a80288f83 0xaa429285810b3d 0x1f9c0e0459f800a 0x14be29785b48fcf)))) (q (q (q (w 0x17bc315c62b0a19 0x10522d3c2dd0b4e 0x3ea2f7c0f10872 0x18b42da49398212) (w 0x186c49b462d8a1a 0x13fc49ec6191277 0x186430d8626927f 0x16662cc824e8c33)) (q (w 0x16d2313c8170a09 0x186428245b58b8a 0x14c431746198a1a 0x11fa4a0c50d0412) (w 0x10842f5c7bd0bd6 0x249a4a1c6df0dc6 0x163c2b949458b1a 0x1c40f087e68ae7))) (q (q (w 0x252610d867c928f 0x8124a5c01d05c9 0x252c13f494d8436 0xdec473494f85ca) (w 0xb4416683ca92a3 0x236419f88e692a7 0x1f74286433f84ba 0x255621084028fbb)) (q (w 0x255e21e80f10829 0x256623f851d09fd 0x104c20a801f04f5 0x10724aec41f12b7) (w 0x15da3ecc4130fb2 0x24ee10385779276 0x253a4afc43509b9 0x21ac2814961855a))))) (q (q (q (q (w 0x259617383d092c7 0x93a1eac2e707a9 0x170c13185978b2e 0x2bc11e49678806) (w 0x404219496983d6 0x13824b5c4030812 0x17142df496d870e 0x16de3d785b68b7f)) (q (w 0x1ebe36f87d30dc5 0xd922bbc5770409 0x25c6484896f86ea 0x25ce3f881990f75) (w 0xe624bac09f0fe1 0xf4a490c50d1242 0xb5a4bbc3d10686 0x107c269497984ca))) (q (q (w 0x25f6139836292f7 0x24824bfc4350911 0x76c12049818fe2 0x21ce02a88729307) (w 0x6721f1c0c507c5 0x2fc07c419d8186 0x131e1fc84c681f3 0x4ca1f3c0c507cd)) (q (w 0x30409a41338182 0x3f605f80fc826b 0x1fda3f9c3f50fe5 0xfe426447f787f2) (w 0x110e1fa84428993 0x1112223c3f5088d 0x2e4095444587ea 0x1ef628a87bc8257)))) (q (q (q (w 0x12fa217c3ed085d 0x91c15444bf87e2 0x10c61f684308553 0x1302219c3ed0865) (w 0xfc425e44c187e2 0x3ae05b80ea897b 0x11a2236c3ef08d9 0x2e4094446987de)) (q (w 0x3b605b80ec8253 0xf72135c24504d5 0x2f41ed43dd817a 0xf7e05e83de87b7) (w 0x1fd20b1c51502c5 0x8a42b247f5844e 0x63e05d818e8acb 0x167a4c2c3bd079d))) (q (q (w 0x14643fc459f848e 0xa7e123829e8ff3 0x219242dc25110b5 0x148c00248658a26) (w 0x149629280048a47 0x31a002c51f0009 0x150c063451f8a82 0x150e2a280c68a83)) (q (w 0x31a2a2c547018d 0x15a40d540c78a92 0x151e2c9824e8357 0x1432127c595049d) (w 0x186c29d450d8c5e 0x6ae30d81aa8a77 0x14f229cc5c50a71 0x184c2e3453d8b1e)))))) (q (q (q (q (q (w 0x1536309854c8a93 0x122aac6130aa9 0x18542a040058c2a 0x151e30a85468a83) (w 0x15122a1c6050a85 0x179412745458bca 0x14fe2e1853e849f 0x165a291c5c30a45)) (q (w 0x16042a945698b86 0x155e2c085568aa7 0x32292c5810a49 0x33400640bf817e) (w 0x316062800c819b 0x32060c0c10019 0x32c00640c38186 0x1606353800c8197))) (q (q (w 0x322c7c6b90019 0x1b0400645938d8a 0x165e33d800c8b2b 0x322e1c6c90019) (w 0x18d400645c58d7a 0x2600480da801b 0xf72005c00b01b5 0x92c1ed40db8496)) (q (w 0xf7612583de87b7 0xf6a06dc3eb01b5 0xfac1ee43db87d6 0xf7e1f983e687bb) (w 0x1fd21f3c10d0fe5 0x8bc44045c78a26 0x181628a87aa8bcb 0x15a2309c25910b5)))) (q (q (q (w 0x1ba230ac37106de 0x97c172461b8a26 0x18d615089788c5f 0x1174374467b8daa) (w 0x13a4370842108fe 0x1b8c19f86e70d4f 0x1ae62dc85a2867f 0x19f410d89730aed)) (q (w 0x1a9a35ec17f077a 0xbec33d46c192ca 0x111424746c585ce 0x1b26305814b019e) (w 0x1b8c36287ab91a2 0x18ac409887f0d82 0x97437386bd12e6 0x13a437086d90dba))) (q (q (w 0x1b5c48886d10dd2 0x253433e46bd8dbe 0x207c36283cb077a 0x25cc31589371026) (w 0x244435e838311ce 0x1b7412e86df0dae 0x5fc27486e10db2 0x9744b786d10dd2)) (q (w 0xf8c27684a90dba 0x1af6374851309d2 0xf3a360c4ed0fe1 0x97435e83450692) (w 0x8cc26a46bd8dba 0x213c30384810a02 0x18ac49b87c310fe 0x21fc362833e8fe7))))) (q (q (q (q (w 0x13a4370862b1026 0x1b7412e831d0dae 0x1b0430d82e70dbe 0xcec19e86d90796) (w 0x97435e831d1222 0x1b8a19fc4eb0dba 0x1a9e17382ff0d4e 0x253433e83bf07a2)) (q (w 0x18ac49b887f103e 0x1b5402b88ba8d7b 0x1b440bf86bd078a 0xf8c25484ed0dd2) (w 0x1b0427486d9067e 0x84c11e46bd8dbe 0x216e1d583988feb 0x21fc2df86a707a2))) (q (q (w 0xc2c373862b0f7e 0x1b5419388ba8d4f 0x1af435383c51222 0x1b6419f86df0dce) (w 0xbcc33d46a78d82 0xefc33dc3d105ce 0x204c40f894d0cfa 0x1b5c488862b126e)) (q (w 0x1ba436888f906f6 0x1b7c25484ed02fe 0x1b8436c833f07c6 0x1af635386c109d2) (w 0x1b3a440c8f9067d 0x16d41ad80710c1a 0x196c003805b0f7e 0xe3436b89110652)))) (q (q (q (w 0xc2c440836d06f6 0xcfc12b86a70d7a 0xb4424643298d82 0xca630d83288d4f) (w 0xbcc3d783c50da9 0x22443de46bd85fe 0x1b8c3d7821b122a 0x1b741df84750cfa)) (q (w 0x1b8435e86e90dbe 0x109c21487ca92df 0x1af44b783d0884f 0x1b4406884450fe2) (w 0x22041b684ed0992 0x1b6419f82570dce 0x111619484ab09d2 0xefc264c9490a05))) (q (q (w 0x204c33d89498756 0x1fc43e1862b0c2e 0x22041bd86d71222 0x111437484ed0da2) (w 0x1b8436c833f0dbe 0xca619484ab09d2 0x160a19fc0070c19 0x1f7424144458f86)) (q (w 0xca630d83288cf7 0x211626b884506b5 0xca2440c2ab129d 0x5cc241432989d6) (w 0x25ce15982e492df 0x24444bcc97d0da9 0x52c3054987878a 0x18aa4c4c489091e)))))))) (q (q (q (q (q (q (q (w 0x1b8437189290bbe 0xc8418e89109317 0xbf43d184828643 0x87c293498d85ce) (w 0x16e43608936931f 0x264615083ab0736 0xec428288210735 0x97c3ec49938436)) (q (w 0x265e261895e932b 0x16a41e882e705b1 0xa844c886c10f7e 0x1b6427486e10daa) (w 0x89c49b499189d6 0x1b8c22e8505109e 0x15da4ccc6e10436 0x1b0420584a902fe))) (q (q (w 0x266417d88e91312 0xcf41a483ab053a 0xef433e86e90436 0x117440386e29333) (w 0xef433e89991326 0x26661e786e90dc2 0x1f0c2f3898d07a1 0x1b84371845d0d82)) (q (w 0xf424c6c6e909d2 0xd0c4c6899b85f6 0xca427489911332 0x13b436886dd04ba) (w 0x25e24c6c4eb0db2 0xc8448883c506ea 0xca427586d9131a 0x11fa190c6dd04ba)))) (q (q (q (w 0x263620f89798fba 0x113c12f83d70fb1 0x179c40785db05ae 0xb9c18087a30906) (w 0x266611085049323 0xeac1df886b0c31 0x267e2228240933b 0xf424aec3d712b9)) (q (w 0x249a4d0c3bf0602 0x40c0c749a3815e 0x9043d984d8934b 0x12240ae841f134f) (w 0x2434d49a9891a 0x37420d49ab8016 0xb624d6c25f083e 0x1b543df82a10b52))) (q (q (w 0x26be37082e705e6 0x1f2a4d8c0070141 0x117430c49b38242 0x207c22682068c33) (w 0x19f410d8937133a 0x1f041cd499d877e 0xc841d5899d136b 0x1b4437484e90dc2)) (q (w 0x26424cec6c109da 0x1b8c36a845d0542 0xca436e82ff05e6 0x1ba427486e10642) (w 0x72a4c8c99d07a2 0x1fc44d7499d8336 0x26be274832109da 0x8fa4dbc43508e9))))) (q (q (q (q (w 0xdc31b80ad02e6 0x18842c682a10daa 0x264c10d845d0a0a 0x19f44db86e308ba) (w 0xe341d583bf0cb6 0x1b8436e88f907a2 0x5fc3eb49b98dd2 0x1fc44d789b89377)) (q (w 0x13a427686d11322 0x19ea190c3210652 0x13ac36c467b88ba 0xc9c1b543218642) (w 0x1b5413988bb1323 0x26be36c8911078a 0x26ba4dcc27906d5 0xc86194832109d6))) (q (q (w 0xc82194c383132d 0x1ae41cb43218c36 0xa841e283130d8a 0xe6235cc2fb0daa) (w 0x1b3416b46c59042 0x1b3622e82a109fe 0x1b62410c3130731 0x1c44224987930e)) (q (w 0x11741508532908b 0xe5c2df85d48a67 0x26be15082650806 0x12324dec4450479) (w 0x26fe0ae850508b6 0x140c30b87f10f85 0x1b8427886d10436 0x1b7c210895908ba)))) (q (q (q (w 0x1b324e0c6e3095a 0x1b7437083df132a 0x1b8c37286e7095a 0x86c36285028d9b) (w 0x185c40d88208d8b 0x1b8422e84ff1043 0xc4c36286d109e2 0x265637186e7095a)) (q (w 0xeac4ca83650dad 0x1b424cac3210dca 0x117437089c389e2 0x271628184ff0436) (w 0x271e48888c312e1 0x19f419e8343132a 0x1ba41db86d9077a 0x140a4cac6dd04ba))) (q (q (w 0xe5c40d86170442 0xc4c17d86d50542 0x1b941d584ad0dae 0x112c27f49c98642) (w 0x112e42783970932 0x181c304881b0c4a 0x27241e949cb895a 0x1b1436884f10dc2)) (q (w 0xd0c1d586d70626 0xedc36c83bd0cfa 0xc8437286e7095a 0x265436e825d0dd2) (w 0x272640982dc932b 0xcf41a183651329 0xcf44e386dd04ba 0x265636e825d076e)))))) (q (q (q (q (q (w 0x26624e3c3131301 0xb9c23f85e9109e 0x90a2f4c45d0756 0xf4a4ccc6210b1a) (w 0x271c27886e10bd2 0x19f437483ab0dc6 0x1b54159894e8bd3 0x1b841ec86b9135e)) (q (w 0x257c36f898109e2 0xeac36b83130bd2 0x1b941db86d9077a 0x265426e841f0642) (w 0x1b7412e83430692 0x253424b83988bd3 0xb9c1e946b98a06 0x26be24b85029303))) (q (q (w 0x265419e89250bd1 0x239a2f4c6dd04ba 0x17a44c38971100e 0xedc19e8349132a) (w 0x17a636e825d0686 0xec411088210a05 0x1fc2410c6e7095a 0x256c36f4971812a)) (q (w 0x12b422e8942930f 0x261e20f89869287 0x21124cac1eb123d 0x14ac26b484583c2) (w 0x14ae25683b10442 0x12624e3c261053d 0x257426949cd8956 0x175c217495d8932)))) (q (q (q (w 0x250c371442f8a82 0x273e2f483ce9287 0xb624e8c3b10d89 0x1ba24e9c5bd1026) (w 0x274c1cf49d5895a 0x99c130806d053e 0x1a6436d835906b6 0x274e36a86d70626)) (q (w 0x181c0f589d509ad 0x1b9c19689d30b5a 0xb9c1c2865b06da 0x273c1ba85e907a2) (w 0xc8437286dd04ba 0x119c23287ca93a7 0x19f441086e893ab 0x1b5c19086e512e2))) (q (q (w 0x1b7412e89cf06ea 0x7ac059899e9043 0x18dc371882102e6 0x1b9c4e982fd05f6) (w 0x9744e783850cb6 0x18de2f483d10dba 0x12b43f881eb0f99 0x208637383210dca)) (q (w 0x1ba24e9c09d0d35 0x18dc36c84f31042 0x273c1c2865b06da 0x140231bc6dd04ba) (w 0x85441f4821909e 0x9dc4e949d783d6 0xf7c37489430fb2 0x242427782fb0dc2))))) (q (q (q (q (w 0xdb41ba82e71222 0xc8437283cf07a2 0x1b9c2f486dd04ba 0x10d44ad42778c6e) (w 0x74c25584e08bd3 0x85431146378a06 0x1ae61d886b89213 0x9044a1c52d0909)) (q (w 0x9dc1c189ce93a7 0xf3a4e7c6dd04ba 0x206448a49d98706 0x8fa40cc50b0442) (w 0x23e44e749159286 0xcfe02d833e9287 0xe5a4b1c84f12c5 0xf644c345fb8bf6))) (q (q (w 0xa844e585fb09a6 0x1b4427886e107be 0x1b5436b831313a2 0x135a2fdc6e5095a) (w 0x2843d880570fae 0x2524116861d0d9e 0xefc25684f10da2 0x107c23a86e28faf)) (q (w 0x1ec430b84d3138a 0xeac36e85bb1036 0x1f5c37082a10736 0xeac1df82cb0cfa) (w 0xdb436c86d5139e 0xc8437284ad1286 0x97c1b547d78dce 0x1b44362830b05b6)))) (q (q (q (w 0x1b3430b84f1101e 0xec42fd89c1138a 0x1b9c37284ad0daa 0x741b546c58dc6) (w 0x1b144b8867c8d9b 0x1f5c1e882e705fe 0xdb436c89cf0642 0x1222362c6e91286)) (q (w 0x265432d47d7883e 0x25724c3c37d1293 0xdb435e86d70626 0x273c31487b10bee) (w 0x248a35ec3210dca 0x17ec33e49238542 0x1af41e883ab077e 0x1b94256836d139e))) (q (q (w 0x1b9437389870642 0x1b14374836d0642 0x26aa2fdc9430db2 0x37420a46bd8dba) (w 0x117427f46c5883e 0x17862f0846892bb 0x122245ac41f1169 0x14024cac28f0516)) (q (w 0xae422749ab842a 0x149c2ec42b98582 0x271627786d89383 0x10524e5c4ad12b9) (w 0x100a4edc41d051e 0x9e41b447d78fae 0x277e2c1824093bb 0x25224f0c0570395))))))) (q (q (q (q (q (q (w 0x225c1e5836d0716 0x252612986e70dba 0x24824f1c89707a1 0x95c4f149e58756) (w 0x11744d549e78dba 0xeec26449ab8dc6 0xa5c4c444c98756 0x279c13b83030796)) (q (w 0x1b9425689ab09de 0x24dc42786e70dd2 0x213c26484ef0dc2 0x1ba437284ad126e) (w 0x279448142778dce 0x9dc36c83130bf6 0x1b4436b82d50dca 0x5c40f485c684ef))) (q (q (w 0x26ae27582768993 0xe6a4f2c4e904ed 0x279437089e98542 0x24dc2dc89ab0db2) (w 0x26ac1d589029357 0x124213bc2770642 0x279c4e749ab88b6 0x1b64189892293cb)) (q (w 0x1b844f283ab0772 0x1b9436b89cf09e2 0x25264a486e493cb 0xeac1dd8963126d) (w 0x1b94256894912c7 0x9dc37489e50dce 0x279e27882769293 0xc4c49183ab13c5)))) (q (q (q (w 0x279c37089490db2 0x1b5c36e89e504a6 0xd624a4c6e504ee 0x13b413b49e584ca) (w 0x13cc2fd49499292 0x1b824f3c27705aa 0xeac4e589eb89e2 0x213c13b89e71206)) (q (w 0x1b944a486e3126e 0x25a24a4c6e70dd2 0x1b824b4c67d10d6 0x1b7c24187b708ba) (w 0xa4c14586050f46 0x181619082e7060a 0x27540f481710475 0x141428184b9096e))) (q (q (w 0x9dc276894893cf 0xba4232847e84ef 0x278c1ba83ce9293 0x261e1b6898693db) (w 0xf2c18182ff139d 0x9dc4c383ce93df 0x261e37386e90dca 0x1ba437284ad12c6)) (q (w 0xa2c1b449638dce 0x17ec1bc881493e3 0x9c613883688bf7 0x17ee13b82d50bf5) (w 0x140c37082151385 0x1b8c49b884f1396 0x258c4c383ab0bf6 0x1ba437386e5095a))))) (q (q (q (q (w 0xf4c3ee86048bf7 0xde437388150dc6 0x1ba413b85fb0642 0x94421b898884ef) (w 0x17ee1ed8498886f 0x1054209801f01f1 0x73c0d6819c8c0b 0x1f7607b81ad83a2)) (q (w 0x9724b1c43f04b9 0x9721bbc37f06ee 0x23721c3c38f070e 0x10d44af838f8692) (w 0xd0c16587a8930f 0x94c21f88dc8f53 0x27ce23784889387 0x1af24fac43b11b9))) (q (q (w 0x85411e49f7821e 0x27ee10a881093f3 0x154607585230aa1 0x27f6129829311b9) (w 0x273c12b898d11b9 0xf2c17386dd13fa 0x2714370845d04ee 0x26364f786e30dd2)) (q (w 0x4a628f85550251 0xee44e789fd07a5 0x1b7413b86d9131a 0x18a42fb84988aab) (w 0x11fc20f8412931b 0x97c132845d0dbe 0xb9c44b82db0dc6 0x179c1c186dd07a2)))) (q (q (q (w 0x1b843df85a90f86 0x1ba413b837b0dae 0x236427783df0772 0x9dc2aa86d90dba) (w 0x27160cb81d08aab 0x5f24ffc1f309c9 0x216c4f74a01828e 0x1b9418987bf0b7e)) (q (w 0x95c4e7485b8aaa 0x98416d49ef84a6 0x1542501c5c90ad2 0x3fc00881bd0546) (w 0xd7c20382d7009a 0x127450183db04ca 0x121423f84f70932 0x1b6c1d583ad07aa))) (q (q (w 0x252418986990da6 0x1b744fa89428aa3 0xe624a4c27713de 0x16fc2e885f70aa2) (w 0x18a42f385a90b6a 0x1b8c20f87c30f7e 0x112436e885b11ba 0xc4c37489ef04ee)) (q (w 0x250a2a8c5550dca 0xda436e88dd051e 0x9dc2a886d713de 0x110c06884c68aa3) (w 0x9941b486d6898f 0x113c22d87d704be 0x262c2e885dd112e 0x1b7c1ec8629126e)))))) (q (q (q (q (q (w 0x1b9436e86e91292 0x15542a886e10542 0xc4c4f2455193de 0x216e18989208faf) (w 0xe7a4a1c89713e5 0x1b40378261053e 0x16fc1d6835b06b2 0x1b6c3df885b0b6a)) (q (w 0xe3432d836d0d32 0x9dc1bd86d70626 0x15462aa86e50aa2 0x1ba22aac62d0fad) (w 0xa4421b45518aa2 0x1b6e0fa84e08d33 0x27da42dc4e90aa1 0x2526244848f08e2))) (q (q (w 0xc841c4829307a5 0x1b824c5c2770aa2 0x185c27f845d10b6 0x262c26e84ab0f86) (w 0x9dc2a883210712 0x25244c4485b8dd2 0x10fc26e84e5098a 0x1b7442d86e3112e)) (q (w 0xc841c4825113de 0xf3a42dc2770aa2 0xe2442d89498756 0x9de13b85510642) (w 0x15461ee85490a3d 0x97235cc21b0d71 0x9cc209485b88de 0xb94146894e9317)))) (q (q (q (w 0x5d42a0856293cb 0x9d613a836882eb 0x158e220843501f5 0x166a4f9c1710a4d) (w 0x5b44f9459b8a8e 0x27d600d80f893e7 0x18062b486010979 0x106a466c2c71199)) (q (w 0xc9c1b249f7883e 0x281616484889407 0x281e17a84351052 0x228a504c2ad05c9) (w 0x9444b048a385ea 0x282e087848e92c3 0x1b22506c2b31051 0x28144c446c98592))) (q (q (w 0x1b2636488d0940b 0xa3c4c44a0f929e 0x94427584e912e6 0x1f1426c4a1185f2) (w 0x284e0c488ae8f8b 0xcaa50ac12708a5 0x9cc1b44a178676 0x286e02c89349433)) (q (w 0x287620982970fb1 0x7de21e81f709c9 0x137a07cc10901f1 0xd6a21ec43d03e6) (w 0xc4c1ac4a1f8626 0x1ebe25687ae9443 0xd8a511c4ad107d 0x223a512c26d064e))))) (q (q (q (q (w 0x24c45d488f8f86 0x23a2513c2770daa 0x18b45104a2984be 0x1b9c46887ae8c5b) (w 0x27bc41a837b04e6 0xdb436e82770daa 0x1ebc31686d68f5f 0x94430982d104be)) (q (w 0xf4c1e8836d0782 0x9dc36a89ef106a 0x289c37486d90dba 0x18b640e82068c27) (w 0xa343d7c3a505c9 0x27bc41a83b9139e 0x184c36e82770daa 0x1b544f7883507a2))) (q (q (w 0x1eba309c6dd04ee 0x184c1e947af84de 0x9dc36a89ef106a 0x11144b446138dba) (w 0xe241c586e70cb6 0x27bc41a83c10796 0x289c36e82770daa 0x184c372832104a2)) (q (w 0x9de30986e509d6 0x972190c28d12e5 0x186c13b46138692 0x974168848884ef) (w 0x25a621a84128c37 0x2372513c2f311b1 0x44c2234a2b89d6 0x24c34f4113852e)))) (q (q (q (w 0x28be1be8368945b 0x171a518c1eb0e01 0x86c2824a33888a 0x10ac21689d4946b) (w 0x28de31389fa885b 0x8f251cc52d1191 0x147a51dc1e5043a 0x27ea51ec15f02c2)) (q (w 0x972450c2151142 0x1a7a51fc3bf077a 0x3e2520c6f70016 0x290207cc01b02b2) (w 0xc4c4284a418012 0x1440c748519442 0x1f461a187d09487 0x29161c1894311b1))) (q (q (w 0x2902523c09b0d3d 0x10844d34a418dee 0xa6c01549a782ce 0x3f208cc0470232) (w 0xb44468410d821a 0x179445388c08537 0xe3c26e4a498436 0x237426388e6871f)) (q (w 0xd5e1ab8498898f 0x21da271c4ab09c5 0x114246ec0cf02ee 0x177c2408405029e) (w 0x292e283887f0ba6 0x1f8e46481250fc5 0x22ba30fca4b0c3d 0x84c285850703b6))))))))) (q (q (q (q (q (q (q (q (w 0x210e4218240915f 0x1402525ca1706d1 0xc944634a4d88c6 0x5cc51c89fa864b) (w 0x293e07a81ce9473 0x81a421c1db1085 0x2c44084a518bea 0x2cc3da4a538426)) (q (w 0x54c2fa82028f6b 0x295e14b841a94ab 0x72a52cc2730839 0x3ec068810b033a) (w 0xf6424c40d1835a 0x29760b4863a94b7 0x1dea52fc1890939 0x166c1354a6190f2))) (q (q (w 0x227c24e426b848a 0x1760b4805c8b37 0x6fa531c56102a1 0x262c3b54a658312) (w 0x260a533c3f307ea 0x15640a8498382ce 0xa5c14783688ab3 0xd9400e88c4851f)) (q (w 0x6c0d648c586d6 0x1072535c0d114d3 0x2952536c01b003a 0xd0c1b24a558a16) (w 0x8fa538c31f14df 0x120a539c165042a 0xdcc3e44a7585ce 0x5442e782028f93)))) (q (q (q (w 0x105253bc5610a62 0x85c1014a79886a 0x210a10bc22d0302 0x2cc285850700e2) (w 0xf4c1de8834845b 0x20d41e94843879e 0xf4253dc08d00ce 0xe144968835077e)) (q (w 0x20c411f4a7b94f6 0x29ec34480b10442 0x141c11686670ece 0xf0c47e88390a16) (w 0x29ee01b8642845b 0x8b61e188fd045a 0x23f4116816514f5 0xb8c47e422d8786))) (q (q (w 0x48c0ea889894fb 0x24343b385c7023a 0x1c84357875909e2 0x494276890c9133) (w 0x12444c875f07be 0x142c01e86b102a6 0x17c42c6856111fa 0x106c20e841f090a)) (q (w 0x37c072850714fa 0xbf4321816905ce 0x23f417d89170786 0x8b406e80e7121e) (w 0x1f6e1c687da9133 0x199c3ed80530119 0x44424647db83b6 0x2245248029122e))))) (q (q (q (q (w 0x141c27480530ebe 0x24341e887670756 0x1d941a787630136 0x1f6c04d838d121a) (w 0x23f401e88eb006e 0xefc34482d10ece 0xf441a1883904ba 0x82088c3c31132)) (q (w 0x29542b881230a72 0x13a43b181890382 0x142c10d88330ebe 0x5a439086af0eb2) (w 0x12044a285f08043 0xf7c22e8415083e 0x243427884ed0ebe 0x25fc48b81690042))) (q (q (w 0x244c1c88071015a 0xefc16886890222 0x141c12e8767056a 0x190c06e87db0a16) (w 0x243c01e88eb006e 0x23f441c822d01ce 0xd0c1d5836d0786 0x295a010c89907a2)) (q (w 0x243c06e802104de 0xf4c47e822d01ce 0xf435840219132 0x23f401086f313c2) (w 0x25fc4f240218786 0x1d8c25687668223 0x1ee42c18a52845b 0x190c285850702aa)))) (q (q (q (w 0x1a24356890d006e 0x15c0e880dd0126 0x23f401e83c30d62 0x23f401b864302ca) (w 0x13a43af45398786 0x17b42948763024a 0x243434482130162 0xf435886ad0126)) (q (w 0x59447e850b0a0e 0x20dc01081d30786 0xf0c47e8a7b0a72 0x14a643e885a8043) (w 0x289c1e84539891a 0x6244574571879e 0x17c616382b28bdb 0x20aa357c28d04fd))) (q (q (w 0x86010882d0786 0x12223edc3d90935 0x99416d482b887e 0x2266177848490b7) (w 0x1e5a2aec55d02ad 0x144423f48af8a32 0x22ce459850c91d7 0x242c9490d842a)) (q (w 0xcf4195490f8eee 0x266446049458746 0x266611080b10762 0x122c24782cd0c15) (w 0x56c01d80c0859b 0xfc07d460b82ee 0x276c13d4a498036 0x295602b81d094a7)))))) (q (q (q (q (q (w 0x291a52bc3e10839 0x89c3dd86eb0076 0x21da53ec22914f7 0x173243bc0d708e2) (w 0x1c54210817305de 0x2314384826510ee 0x37407a81590e22 0x1c1c38c850903a2)) (q (w 0xec438d45cd844e 0xb742d185b90736 0x1c44462870904ca 0x1c1c53e850b01ea) (w 0xa840e88227007e 0x1a0438585cd0e26 0x27402c863b0e0e 0x7d404d809300ae))) (q (q (w 0x29f401f803503e2 0x168e01d80cb044e 0x22c1b6852b0dd1 0x1b9c0e989ef00d6) (w 0x2312035c6e50cfa 0x23dc03545cd9372 0x7b428480170036 0x25d436c8a7d03ea)) (q (w 0x1fc404a809b0d36 0x2a035c5a30456 0x152a2d1c09b0e1e 0xec35e48778076) (w 0x1ac2d1854b0456 0x29f40f881ed044e 0x168e19180a080d7 0x1af646280f50081)))) (q (q (q (w 0x1fc249ac9351491 0x42c49a88c501ea 0x152c02b805903a2 0x231644b848e8217) (w 0x42e085803b0fe1 0x36e29385cb01b5 0xb6249ac2a105ad 0xb3c05549758542)) (q (w 0x1fb2167c3bf07a2 0xd4006410b8216 0x7c52549b98076 0x27242de48cb9196) (w 0x27be1cb825f1393 0x26c01d82290d3d 0x42c43bc09b10ee 0x26c465854a9493))) (q (q (w 0x13b42798a490f76 0xcc2a548cb8216 0x7452585cc94ff 0x13cc2a585cd807a) (w 0x42c46589c511ee 0x1d02085ca490f76 0x12b432748cb8b56 0x23e41e048f78ca6)) (q (w 0x8c436b4a49879e 0xf6437c4a4b8de2 0x2a0e13286f89503 0x272628589c90735) (w 0x2a1612a83f512b5 0x2a1e12882530781 0xdb41e74a899206 0x972546c3ab1517))))) (q (q (q (q (w 0xf92547c301060a 0x1202548c45909d2 0x2a560b38a938842 0x10de1298897086d) (w 0xf2a54bc4350915 0x17742284a99912e 0x100a54dc125126e 0x1c13e435786ae)) (q (w 0x25e254ec32b06d2 0x111a4bcc51108ba 0x45e26d8117052e 0x1ee609287b902a5) (w 0x1eda54fc12508a1 0x2112550c297051a 0x354112484586e6 0xb1c4b942238446))) (q (q (w 0x18aa112c94f04fe 0x26d213fc3d90f9e 0x1ac04647cf845e 0x1c641b9865e936b) (w 0x19641b985c29547 0xf3c1498612954b 0xc22553c3d311f2 0x722554c25304ae)) (q (w 0x1641b24aab8362 0x2abe14a8028955b 0x2ac6128892d1029 0xb3426f83450a51) (w 0x1104166452989ca 0x2ad604d80be9567 0xf4a55bc2290de1 0xde43e84ab991a6)))) (q (q (q (w 0xb541e388f30de2 0xd340104abb8dee 0x251602c89448043 0x23224fdc51313f5) (w 0xbe441548c98a22 0x15fe287857e85f3 0x287a460c5111181 0xf1431a4a1f8786)) (q (w 0x1f5e1e287d68c6b 0x28ea4e1c2551385 0x145454a4a3b8a1e 0x14ae287852a952b) (w 0x18023eec0070fb9 0xf142aa460187e2 0x228611388a08aab 0x28e2539c22b14e5))) (q (q (w 0x8a44c14a398a32 0x17b605785ec9307 0x2aca553c3f5154d 0x14543e94ab3819e) (w 0x247e287891e8fa7 0x2562499c0d71265 0x94444049598a22 0x206628888189103)) (q (w 0x2752444c5131111 0xfb421649d587de 0x24261138908885b 0x109a486c2271219) (w 0x14644cc442787da 0x269e11589a69333 0x1fca35ec01b0d79 0x145c4d447f38a1e))))))) (q (q (q (q (q (q (w 0x8be1178a769353 0x2882498c5171261 0x14544e54a218786 0x228628988a09397) (w 0x2372539c51314e5 0x14644c148dd81ae 0x248e1e289229307 0x2422428c3c310a1)) (q (w 0x144c48649098a26 0x26660b98998921b 0x1f8a4d3c519134d 0x3cc0d647e38a22) (w 0x2af6110888894ef 0xf642024abf8e36 0x2b0e22f87ca9583 0x101a562c01501d5))) (q (q (w 0xb141584ac784ca 0x67400380fa9593 0xfd41fb848a9597 0x1d141328788959b) (w 0x9f613e8368959f 0x111a568c19b03a1 0x1e72223c41513b6 0x10c24edc7890842)) (q (w 0x2fc0e744319382 0x73c07980be9383 0x2b5610d857e95a7 0x2b5e3c284210f31) (w 0x1dec004800b0b85 0x1076529841c95b3 0x294e3a984ad0ead 0x56a56dc10b0395)))) (q (q (q (w 0xc4c24c4add825e 0x2b861df88d295bf 0x1dec3bb84ad0efd 0x2034256890e95c7) (w 0x2b8c004800b0b86 0x2400580c495cb 0x2c05f4ae787e6 0x193c177874095d3)) (q (w 0x1e5c256879295d7 0x1a4c1d8876295db 0x2bc609c812895df 0x1c02579c0b9005e) (w 0xd242634af5895a 0x2bde21084d4898f 0x232257cc2211181 0x232228ec8c10a3a))) (q (q (w 0x27cc2cc4afb90fe 0x2bfe27883de95fb 0x73a580c373143d 0xa442724b038036) (w 0x24f42bf4b058526 0xdc4269493d8a1e 0x2c1e28789d5085a 0x12b4210861f0a01)) (q (w 0x107230fc45d0a22 0xf7c3ee80f5007e 0x2c2e0c481c09613 0x2c360f781f315cd) (w 0x2a4408d8a5102a5 0x197c10d88330cde 0x1964318809b02d2 0x252c46880370ce2))))) (q (q (q (q (w 0x196c414850b0cd6 0xb441df8655007e 0x244c1bc88d3119a 0xf241d5866b11ea) (w 0xe9c4f24b0f8996 0xe9e33283c70cc6 0x1ea419e897d1225 0x2c463358835104e)) (q (w 0xb1c589c8d31431 0x2c56588866b1052 0xedc1dc87af04b9 0x19ac5888b151226) (w 0x1ebc1d383d28f5f 0xe9c1dc8ab8874f 0xdec1e943a78cd6 0x2c561d389131623))) (q (q (w 0x2c5433a8b0f07a5 0x24521d3c677074e 0x141c058822102e6 0x195433a84210a16) (w 0x18c4489867712a2 0x209c3388349077a 0xbdc17d883505fa 0x1ebc33683a705ce)) (q (w 0x234c1b143a78cd6 0xa2c1d186650cd6 0x19ac1dc83b704ba 0xe9c33183c711ea) (w 0x8fc40b857e8747 0x234c1d183d28f5f 0x23d41e383b90cca 0xe8e33583a70cc6)))) (q (q (q (w 0x17121d3c8310475 0x20c63b7800b0012 0x245600580090181 0x1812587c7f104ed) (w 0x46c0ad4605886a 0x236c1b24b1581ba 0x2c5e01880aa91b7 0x1bba532c22714c9)) (q (w 0x163a4bac6fb12ea 0x2c663b5800b0012 0xb62487c00b121d 0x14322afc1530abe) (w 0xa443cf4a6394c6 0x1444315479f8516 0x89c2bb4b1b844e 0x2c761a287f68aef))) (q (q (w 0x71258fc167047d 0xc4c52f4187830e 0x2a9e55384e494bf 0x1994590c38d09c2) (w 0x74c0ed884b1647 0xa540228028964b 0x2c9e029808b008b 0xfe61fc83f509b9)) (q (w 0xb6413282a10f01 0x39c3c04b2985b6 0x2cae0aa87ef0df6 0x189a596c5c70f21) (w 0x28ca313c5c70a26 0x145c3ca4a338a26 0x13a437f4b2f8a32 0xefc4964b318df6)))))) (q (q (q (q (q (w 0x2cce1be874b0d0e 0x2b4a4cfc1dd133d 0xd141c8487b90f6 0x35606a81fc966b) (w 0x7f628882ef0cf5 0x1412316c62d0735 0xa341e94b378a26 0x1d2c44b88e904ba)) (q (w 0x12b425c855091d3 0x263e10e898e8aa3 0x6a425e89f30c05 0x12b425c80da9673) (w 0x4407640db8a02 0x77c0eb852681db 0x26604c880a83af 0x77e24084cd0a01))) (q (q (w 0xc661ca832f0631 0x101259dc12f1619 0x15342108955158a 0x1142562c51f0f5a) (w 0x29b420e4b3d8bbe 0x2086410858494db 0x202a59fc06b0395 0x89c3e14b418136)) (q (w 0x2d1621a84de9687 0x17825a3c38d09c1 0x2cf458d45e18a86 0xc1c2464b4988ba) (w 0x2d3622d8b4b8c82 0xbec4a7825311d1 0x2d3e17e83d291d3 0xf3c5a8c3bd151d)))) (q (q (q (w 0x24b45aac3d316a7 0xeac45c4b579342 0x294c511888906da 0x5cc44c4b598ea6) (w 0x2c4049868696b7 0xec5aec6411016 0x76c5914b5f806a 0x2d8647e87c29647)) (q (w 0x11341cd4b63807e 0x2d8c2c1444d8a0a 0x8542898227047a 0x2d8e27586f1164a) (w 0xeac43f89651191 0x8542e386270b12 0x2d7c5b1462788ba 0x89c44a49658e12))) (q (q (w 0x1d4c0c482150a26 0x25945af86f1164a 0xca444b48958e12 0x2206179888092cb) (w 0xf4a592c03b1079 0xbcc4964b63951e 0x160c5a1870896cb 0x43600d810c96cf)) (q (w 0x13025b4c2270c45 0x153428f43318662 0x2dae2e583da8983 0x278a462c43f1189) (w 0xd43204b6d93b2 0x225644a875696df 0x2da2055c3470155 0x89c4584b718426))))) (q (q (q (q (w 0xf441c28a8e9163 0x2dd63328b73879e 0x24ca5bbc1890aed 0x2d1429484e5068a) (w 0x1d2c3a88857152e 0x59c48443458e9a 0x102414384328a53 0x59c2e34287880a)) (q (w 0x25dc29c83d29267 0x5943a88641060e 0x14e63a5815d02ce 0x15d427488b10ea5) (w 0x14e45bcc5c70b06 0x1b5c3ab82151096 0x2dee38486f1112a 0x156611385590b8d))) (q (q (w 0x21f45bec2d104b9 0x2e061e98b7f891a 0x2e0e183897713c6 0x5740b28b858c82) (w 0x39c3fc87510ab2 0x1d3c09287570e96 0x171c3dc85828ab3 0x2df44f147b9844e)) (q (w 0x10dc183848d12ee 0x59c0b287510c82 0x15643a687b902ba 0x1d2c4258b7b0e9e) (w 0x22543ab86d70de2 0x13a43a945598e12 0x8545bc86f08ff3 0x2a9e5538b4696f3)))) (q (q (q (w 0x2de4591c1d31645 0x2de63ab86f10a72 0xb4416981190921 0xf4c1e888d9071a) (w 0x5943a88641060e 0x4663a5815d02ce 0x1d3c08c8b230f71 0x1b5c378855916f2)) (q (w 0x15663848757112a 0x22e4244836d12f5 0x15fc28083ab08b6 0x15e42ba87b10c2e) (w 0x15e617d82270406 0x116c22e88d70ea1 0x89c09288b28f73 0x22ce46c8814912b))) (q (q (w 0x20d446bc8d907a5 0x15c44bdc3bd077e 0xf4c1df88d89647 0x15241ed4b7987a2) (w 0x2df618383d296f7 0xcc624d8331093d 0x149c2a4860307b6 0x12c424d4b878a3e)) (q (w 0x2e262e480c707b6 0xf425c5c11d02a1 0x266c47e4b8d860e 0x2dfe1a18b7e9337) (w 0x206c427844d040d 0x89c2c185850aea 0x7bc0f98520971f 0x123c23989629723)))))))) (q (q (q (q (q (q (q (w 0x89c1034473891a 0x2e4e1ec849e92c7 0x12fa0e6c0dd0399 0xcd626a84d9066a) (w 0x258a236c2bb08d9 0x49440885830aea 0x2da60b38b68897f 0x1c2411387df0e99)) (q (w 0x89c3f747df8eaa 0x114a5cbc561172b 0x2e661ec89370bba 0x2e6e29385d9050d) (w 0x7ac332892d100d 0xbec274896116b2 0x1c2410a82270e96 0xb040a085e0973b))) (q (q (w 0x1d4c529893d0a02 0x28ec11e81e909d2 0x24243e185830c2e 0x89c355874908f2) (w 0x1c243ab82150a26 0x2a343e941418892 0x13a43a98a53127a 0x85411381410ea2)) (q (w 0x5063a687090eae 0x1564160c99d15a5 0x31c2138966973f 0x1ee4231832f0e66) (w 0xf6428082b90932 0x2e7c3a98a53127a 0x28ec11e81d303d2 0x185c2ee889f0ba2)))) (q (q (q (w 0x24dc314815d0b06 0x5043a789090f86 0x1aac3a4871f0e9a 0x1d5c10a8513044e) (w 0x293a0a0c7550e12 0x144c113823d03a6 0x5042228967842a 0x1c243ab8513044e)) (q (w 0xe4c4cd41418ab2 0x2e7e01f88fc9337 0x2a343de4ba189de 0x161c42787b10afe) (w 0x5cc5b747bd8b0a 0x2e8e5d0814096df 0x23f417d8a11141d 0x134a507c74b09d6))) (q (q (w 0x109c18c8403050a 0x1440c282b908c6 0x1f6c2bf8501065e 0x189442787b114b6) (w 0x16142c387ad0bb6 0x2232142c3d90b06 0x23a445c829d0756 0x1d2c44087b9125a)) (q (w 0xc6459287328633 0x5740f58665173e 0xf6414289fb047a 0x1c7c507875314a6) (w 0x144c11386ab0e92 0x1d543848757042a 0x2e8c3a7874d0282 0x185c0b68ac48633))))) (q (q (q (q (w 0x140451d89fb0992 0x1d4c52983d9050a 0x1d4422e8b9f09d6 0x1d345d1874f0632) (w 0x89c35587490e3e 0x1d5c10a8513036e 0x5042ac87550e12 0x13ac58443198dae)) (q (w 0x50418c8ba1173e 0x10120a0c5590dae 0x258c092814f0aa2 0x123c22d841f0a02) (w 0x1d443208307091a 0x5940b0815f0ba2 0x185c298815d02ce 0x1f0c28689090c52))) (q (q (w 0x89c35587490e9a 0x1d5438482150a26 0x5740b28b4a8633 0x854289845b097e) (w 0x36c54f44bf8e12 0x5840af85df0c2e 0x81c450857b0aea 0x49410a8513044e)) (q (w 0x2da43a880db897e 0x1aac3a484e90e9e 0x1d5438482150a26 0x1d5c0a0831907f6) (w 0x5945a685008633 0x1f0c484861702ba 0xc6452985290ea2 0x1d5c10a8513044e)))) (q (q (q (w 0xc660a087550e12 0x11744fd852d1529 0x1d34507875102ce 0x5043aa87570e12) (w 0x12fe274874f0632 0x1c24355874901b5 0x1d440b388a081b7 0x49425f83fb01b6)) (q (w 0x1c243ab84e90e9e 0x23f206dc1410eaa 0x12fe3aa84ef173a 0x1d440b387bd13f5) (w 0x1d5c10a874d097e 0x1d4c18c81410e12 0x12fe3aa80db14a6 0x14e43d783ab1335))) (q (q (w 0x89c27785130e8e 0x14b63a98709042a 0xf4422c82df0fb1 0x81c1eb811b1206) (w 0x1d1c47e83950932 0x1d543d783ab0e96 0x160c3128575044e 0x1614427850108b6)) (q (w 0x13bc289821513f6 0x12fc296875102ce 0xc640a087090eae 0x1d5406d8a530ea6) (w 0xb7e4bb8b80840f 0x29cc3a8815d1709 0xf64142861f13f6 0x1aac3a587490e3e)))))) (q (q (q (q (q (w 0x15e2142c2150a26 0x144c1138b591376 0x15643a98709042a 0x1ccc3ee883c872b) (w 0xa143a68125072a 0x1d4c52982070e9e 0x1d540a0831901b6 0xa162ac87090eae)) (q (w 0x59c22e882113f5 0x81c3a782850ea2 0x1d540a080db14a6 0x1c243ab82150a26) (w 0x506484875681b7 0x2584246845511d1 0x24c569420785f6 0x1ae40e98687050b))) (q (q (w 0x185c29885bf047a 0x2d8428687bf0b06 0x89c2778747040e 0x1d4c3ab82150a26) (w 0x1564274814102ba 0x1c30542078e12 0x139445c8b9104f6 0x291442e838f1386)) (q (w 0x1d2c10380f5086a 0x81e274855901b6 0x81c3a88b6f1211 0x81e5d087090eae) (w 0x36c38481190281 0xe9a0a0c2070dae 0x150c03181e701c2 0x167c154859d0a6a)))) (q (q (q (w 0xb40a28497073a 0x6140c683390586 0x29c45085030a0a 0x1a1c1d8894d014a) (w 0x206c29d884f1646 0x27ec2c185850aea 0x1d1c47e882d0232 0x1d24274875309de)) (q (w 0x144c11386ab0e96 0x36c3848757042a 0x50410386d70892 0x18e22e8750805b) (w 0x1d4432081731191 0xb9c46c82ff0602 0xec43438b79079e 0x16245c7887f0756))) (q (q (w 0x38610a85130e96 0x38411e81d30581 0x854289822709ea 0x156406d87090eae) (w 0x3863a3802d0e9e 0x1b5c09281191141 0x1d5c38480e10233 0x386016874f01b6)) (q (w 0x1d5c0a0c51316cd 0x1fec0318500828b 0x139426f88d90956 0x185c2e88405083e) (w 0xf645a180dd0c52 0x5740e9874d039e 0x5144fd823d12ce 0x1d2c36b84eb0ea6))))) (q (q (q (q (w 0x1d5c10a8513044e 0x1d3c2ac80db0e12 0x2a6a031c0e1005a 0xd1424683d908b6) (w 0x19040e98751060e 0x29cc11e815d02ce 0x89c3a9814113f6 0x1c243ab82150a26)) (q (w 0x13ac016874f01b6 0x18e5cf80e100c6 0x156404e8a771015 0x1d3c08c806309d6) (w 0x1c243ab80db005a 0x18e07781ce805b 0xc0406dc8d9079d 0x3be18088d881c3))) (q (q (w 0x1902070c0e107a1 0xe4459980b1006e 0x1d5449e87531422 0x1c243ab8215044e) (w 0xf4440389770756 0x44208cc02d05f6 0x46446c82d1058e 0x1d2c40382fb07a2)) (q (w 0x46605986648223 0xf3c4f18641070a 0x18b20a0c74b171a 0x5163a781250542) (w 0x89c49e875309d2 0x6363a38709042a 0x46c21f88cd08b1 0x12ac11784df09c2)))) (q (q (q (w 0x141428181d308b6 0x1f0c30b8a330a1a 0x144c113874b07ca 0x15641d58709042a) (w 0x10d4522898683cf 0x1d5c3a584e903ce 0xb45af86d70282 0xef444b8b7883cf)) (q (w 0x1d540f38144840f 0xeac5af86d7031a 0x85401682270282 0x44439987090eae) (w 0x29443f741118e8e 0x20143324145824a 0x1a1c44b825d015e 0x5041dd83b70772))) (q (q (w 0xc1c16f41e78e96 0x2d7c36b81650c82 0x4440ae874b0282 0x1f72088c02d03ce) (w 0x1f8c405874f09d2 0x89c05886870126 0xf4417387570e12 0x15640168b5f0dae)) (q (w 0x247c3fc874e8283 0x2dcc33281eb0c4e 0x1d543ef81410c82 0x146438482270e96) (w 0xdb41e882e70eae 0x5060888751079e 0x3841c681190c81 0xb40a083cf0e96))))))) (q (q (q (q (q (q (w 0xb45af86d702ce 0x1cca070c1110ea2 0xef40c683d3106a 0x199434386d71666) (w 0x1d2c05980b116be 0x1cca088c3ab005a 0xd436b8037031a 0x4461d581110c82)) (q (w 0x2de208cc1f51641 0x190434383bd151e 0x46433280b3015e 0x2a3c40241418e96) (w 0x2bc05886650c82 0xedc1dc868704ba 0x4440c6c74b0776 0x156407081410eaa))) (q (q (w 0x1622070c757005a 0xc14402411195f6 0x23f404b86868283 0x24b432082f30162) (w 0xf3c1e8874b16e6 0xbf404b88fc83cf 0x2cc05786410d0e 0x79e1e881e70cca)) (q (w 0x2d72117c0b10d0d 0x63447e803d006e 0xb601680e103ce 0x38634984ad0d2d) (w 0x22a20c6c1dd0cfd 0x5bc12041e782ca 0xaa6110868484f7 0x220a161c2651149)))) (q (q (q (w 0x18c216fc7c30b06 0x197218cc63903b6 0x188a19cc7c71462 0x39c423434582ce) (w 0xe763bb890e872b 0xe9e32881dd0c71 0x12fe11f823d02ca 0x14b634882210f2d)) (q (w 0x92439089230e51 0x14e6084848a8a6b 0x14ee06e81d3039d 0x13922a1c1550482) (w 0x1f942964551886a 0x2c0064579847a 0xa24300457b8012 0x145c0b3899e8b13))) (q (q (w 0xd1628c83448b3b 0x22a2cfc0e7158d 0x10222edc3430696 0x117439f460184ca) (w 0x63434a461f8e7a 0x29040ee8ad8831b 0x2400585968c4f 0x2400585948c5b)) (q (w 0x624189849e8f5b 0xc3e18785908f5f 0x24522c8c45d12b1 0x39c56047b9828e) (w 0x1c5457b87188f7b 0x4943c747df8e22 0x4943c547ef8e32 0x297438a47f98e2a))))) (q (q (q (q (w 0x1eb63b987ac9043 0xda22bdc6470af5 0x247c3c9482d943a 0x299c416483d8f2e) (w 0x4943c8482d84e6 0xfec41648478e36 0x21761fa8412905b 0x2ba241ec83d0f29)) (q (w 0x2b2c0e748818012 0x117449f488d8396 0x18b6345862c9143 0x22a64e080f7039d) (w 0x152a20cc4a70831 0x112253c0411436 0x89c1024045802e 0x8261138208840b))) (q (q (w 0x2532101c2270405 0xfe451548e9844e 0x10de12a8436921f 0x24d242dc3c710b5) (w 0x14645ad4915878a 0x250e12c8942926b 0x2a4a3f2c5190fc9 0x89c0a2494d8a2a)) (q (w 0x220e1158882828b 0x10c24acc25513f9 0x2e4094443187da 0x259e05c8af08253) (w 0x2c9a3f1c2270fc5 0xfbc2f0499b800e 0x231612988c48bc3 0xe520f3c22b03cd)))) (q (q (q (w 0x8c42ce43958462 0x250611389408b3b 0x2ca24fec2271655 0x8a44cf43c38786) (w 0x8e05d8022933f 0x24ea239c0d708e5 0x89c35c493b844e 0x169e1e285a68d73)) (q (w 0x2ac24f3c51913cd 0x89c5854a0f84aa 0x1f9611587e49437 0x25624f4c3c513d1) (w 0x145c0f342918522 0x256628b899e83cf 0x2dfa33dc5110cf5 0x2c0c2a5499f959a))) (q (q (w 0x112a518c9e11457 0x22a2225c5b9113e 0x25dc1c848a993c2 0x23ec184839187a6) (w 0x1c2655187089467 0x290638583b10d01 0x29463e2891f13b5 0x2ae1de80ab079d)) (q (w 0x296e1e7838513c5 0xe4252ec2650eb9 0x2532190c3d30642 0xbbc42d4a9388ba) (w 0xc8647d8320952b 0xae1e982990055 0x2400580bf0839 0x1d3c1b9866e8533)))))) (q (q (q (q (q (w 0x1f145288ad69537 0x2a7e256867694a3 0x2461e98aaf0121 0x9aa41eca511079) (w 0x2b4a135c405002a 0x65e56d810b032e 0x2b9426a84211631 0x12d43e54a518f5a)) (q (w 0x28d428082b9066e 0x27427a42b98436 0x1f2e3ee84a714fe 0xc0454788d30101) (w 0x1c2d186cc8103 0x104458e84a88b47 0x2954501819b06d6 0x10462d1854b064e))) (q (q (w 0x9e408b841903a1 0x152c36689dd01ee 0x28c42088a310126 0x10661d88ad4822f) (w 0xedc1dc843704b9 0x42c51845a389de 0x2ac60f589a6955f 0x542562c1eb0cb1)) (q (w 0x263c2cc4acb82ce 0x2b6657e894c95ab 0x16e0e8805b0359 0x165a56dc4a503a1) (w 0x342574c09b012a 0x2742a540d18926 0x2bde04d85c295e3 0x9f216fc22b05bd)))) (q (q (q (w 0x9f619582530676 0x231a57dc3131725 0x7a413d427d84fa 0x18c40b28b9484f7) (w 0xb244684afd8cde 0x25cc172825104b2 0x237623888dc92e7 0x732170c2e10561)) (q (w 0xc5c18741cd83a6 0x8f44dd8204861f 0x236218bc58b0afa 0x13ac53442ab8556) (w 0x288a2c5c4f3000e 0x21ac5114a698442 0x23f2584c6e50dd2 0x1732585c58b007a))) (q (q (w 0xf1439f45cd800e 0xf143214b1d8ec2 0x1b3400d8ada964b 0xf141164adb9616) (w 0x2b6c2e6422d9196 0x1a022c5cb0b0b16 0x222255fc50b157e 0xb255fcabf10c6)) (q (w 0x274a56dc02109da 0x142c283842103d6 0x20d418e88c29617 0xdd43fb48c385e6) (w 0x1fde4ce84a906f6 0x152c0cd83271406 0x2b6c2c584e907c6 0xdec1fc4adb89d6))))) (q (q (q (q (w 0x142c0f58abe964f 0x2b8c22e85ea957f 0x1084283876f0efe 0x1d541e387428bd7) (w 0x2cae2c58af09653 0x24062c5809d1201 0xb2599c2910611 0x162c5a5c80b0136)) (q (w 0xfc3064b4d8042 0x2d662c5854b00ae 0x23f4463805904f9 0x162c56d8b2b16b2) (w 0x1b241fa8a0495b7 0x26241fa87aa8d93 0x9b446882d10f57 0xa5c502426d92e6))) (q (q (w 0xabe4f282af0d92 0x1222295c1eb0a55 0x20fa364c3f507ee 0x240447e49898442) (w 0x1c1c1e2870a9203 0x1d9c1e2874496b3 0x2d76298896296b7 0x20ca42ec85d1439)) (q (w 0x1dbc34587a30436 0x273c3b9877f0e1e 0xb9401b826f04ba 0x13cc27783a5007e) (w 0xee41d58adb0a0e 0x168a137c3bb076e 0x2b6c1e8826f0d92 0x246442e426f969a)))) (q (q (q (w 0x13ac27783df07a6 0x162c13788fd15b6 0xe2421d890e874b 0xee41db825d074a) (w 0x23fc47e8adb07a2 0x168c1e843a584de 0x9bc47e88ff074a 0x2644062426f95b6)) (q (w 0x27b43ec43a587be 0x234c4668a09074a 0x9cc50c837b06f2 0xfec2c58a671052) (w 0xd8a1d2c26f15b6 0x2c9431f43a18742 0x11640a381328877 0x247435e87cb0056))) (q (q (w 0x295404d80f101ea 0xb44169836b0a96 0xde44698945119a 0x23bc2c583d306fa) (w 0x2b6c13783a51656 0x26c08b402b87a2 0xac1e9837b0a96 0x3c656d826f0b16)) (q (w 0x45e34283c50d11 0x3c413786c913d9 0x129420781d08267 0x10420a3c36506d2) (w 0x51c4698a31077e 0x13a42768475136e 0x1b2413781330056 0x275a015c0f115b6)))))))))) (q (q (q (w 0xc744be40f18a16 0x3d452a80c88267 0x162c1ba8a8f094e 0x51e4778adb0056) (w 0x51c1b2858b10dd 0x299c58941479656 0x2b6c1fd814705e6 0x9be48081478056)) (q (w 0x96c1c182e30fb1 0x2b6c17d858b1076 0xf7c13782f305ee 0xf3c015809d09de) (w 0x845a543a58752 0x51e2c58147074a 0x9bc0168a671185 0x51c595802109da))) (q (q (w 0xae56d83fb0056 0x51e28585071425 0x1dca137c1dd069d 0x12321d2c76b0bd6) (w 0x296450682c901f2 0xab446940f99052 0x234423788d28753 0x22e41bc83a91052)) (q (w 0xf7c07c882c881f 0xde43bd825c81f3 0x22444e544a586f6 0x1ddc3bd876f14a2) (w 0x34c06b87730efe 0x4a781b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(4,1026919682631073927),(5,1026919682631073939),(6,80274013601808),(16,14630510679),(17,2028404386284037923462673126735878),(21,1499231),(22,14362820694),(34,14027128969),(45,1089987120784138406),(46,2454451367624186462040841685164049),(48,1117012568180719711),(49,101167352111273),(53,12416393279),(64,125358755684497),(65,11342594182),(72,65288783417697960520188038),(76,963873135131672662),(85,117110606110860),(95,11208376454),(96,11476811910),(97,12013682822),(98,15234908294),(99,14905419600110310195234),(100,981897978263421023),(101,11611029638),(102,12147900550),(104,69520097640890996618215539),(106,136351858401432),(109,136904500281548),(112,1089956879851757596),(117,10846928735012546469894),(118,10847144907794660253719),(119,1121521666105155729),(120,309521584107460926705003397145),(124,5030636815415312214312760255307958),(125,1035923583082487942),(126,1035927981128999046),(133,14429921343),(134,128108541165735),(136,11843372707404541722672),(137,1117024664621359281),(138,900821639964467334),(139,981897978934190108),(140,16711606425),(148,247605539200129040543652315146),(149,10994736874783114616842),(153,8966158070098450620623),(154,128655344107691),(160,13490135185),(162,481918149437292591),(163,284754923237728342682875723798),(177,13577348635934796931113),(186,2271877479334687806636249575604240),(195,93694038682141518159069203),(198,1116992773615460380),(199,282280554095039643588122443794),(200,2312442300355490579888528234397714),(201,101167352160403),(203,968376736504209471),(206,1089973376486105234),(213,126034796609696959604080660),(214,1089973376687325330),(230,100617259786279),(235,123617129618052973334986786),(239,63145794043468081231188187460934246448),(243,11806461172968749006865),(251,1121523315305160857),(254,309519165923775795572653817873),(257,1414163272303001642),(258,172627352576050),(259,1121528813669032093),(260,172627285393450),(267,11585118260682304167978),(273,12685099164),(274,4746653366473757432139193024839814),(278,8929206029652008542303),(279,963856087935885329),(295,14794739153262386675778),(309,487301631484064890391735115939970007236679),(310,41210956509472332145486712976988307663),(311,37783396492989189209940023),(312,127008090284233),(314,118761685901447),(315,95663820357678),(317,96718788480622846145724433),(318,73148498570861901555843206),(319,316947410622438425180156444710),(322,101167352111261),(323,891425031574052344718489354278),(327,15638126793),(328,136905439715529),(332,571997215260455925765106925736),(333,614091105752709613889171071176),(335,2028466290842674116885172300431366),(340,927827293534535741),(341,9187505489833484738763),(343,614091105752669079293904158927),(348,19084608424911073897227272737965378333444705984738815713230877),(352,133603012305071),(353,108202661326189092844003375),(358,1085496168627437740),(359,112712559599764),(367,4722789852024097996817),(368,119860794851531),(380,1121528814205788361),(391,19109680895795185690677187267669344262),(395,129361814783591140580352032),(396,819738704729284624),(400,74962034874235885373218968),(402,8486488680436113498246),(404,1121529914053157077),(408,921139219441970303187357696050),(410,7627107077052457967525339045756980),(412,136351656902713),(415,1035943925054292115),(418,4169387533112218869792),(423,309521584070567438007828676663),(425,132506990542897),(427,35063091988392191936053318),(443,1121521666105204940),(451,1121521666105114777),(455,9187568547375831818456),(456,1117010369292337304),(458,4722830405312002261039),(462,1089970077414260850),(464,995415928669397190),(465,121506236194840),(466,41210976806738425268224266609692966992),(467,1116992772810154000),(468,8670996654669971448011),(481,100953940049925980071526479),(490,14765719633),(493,194620672491619),(494,194621209395299),(495,16242262243),(497,15705358563),(498,16242229475),(499,136355079839911),(508,16711983320),(519,614091105937177054076980560079),(520,614091710252454343313024540828),(524,114852565094406981922807837),(526,8523413693231168536710),(531,2454431560583041301546289728946210),(534,2535600816102142132265419658395682),(535,2271889873848535090615370251567138),(536,297137347494716228791800496162),(537,13282196226605859799080),(539,132506856513737),(541,981897978128883728),(542,1121530463137489065),(545,1080992019110232232),(546,176480206962750),(547,9150666051479267508390),(549,69288605738238080202272175032671887442),(550,63145347830456800377844449370605846571),(564,13429734148749316948012),(565,2515288693821595256373964144181282),(566,13429788193594314154028),(569,9187564032779745624237),(570,8892384613399460028624),(571,131957301846188),(594,977399330868134008),(595,5030636817228811678250033014865976),(606,13724918087124272185396),(607,6490985146439458115533167367938080),(608,10884029392041627942946),(611,5050926655077383331691285249196232),(612,11806479223655571611689),(625,1121523865061097589),(627,1121530463204606105),(646,237503102304318),(653,14351864145614343323654),(654,37783101309053563100954672),(655,14315123789751604543522),(656,963869287847886934),(657,14942159955973048975366),(658,15089733908562725388294),(659,15089887040847405711394),(660,4612194976866287083552),(661,37783396492986990253547545),(662,131951865233469),(663,2810167),(664,3547451),(665,21270183513565901537836806884918157372),(666,70730203804383279225266238),(668,1085497268139008167),(669,12281389095),(670,3547421),(671,3318049),(672,14499591230488700059682),(673,792372905794109106256211206176),(674,14794739135668052885538),(675,14499591248083033849922),(676,3187043),(677,12282118278),(678,3186983),(680,1121528813870317752),(681,3350823),(682,316947410474810426097557692478),(683,3350827),(684,117660227911766),(686,4722789855322632962086),(687,232756908816962648371146121258),(688,3547439),(689,9187564044322335940742),(690,1396182408629731366),(691,98967590600828),(692,14942313105852063088706),(693,3383607),(695,3449143),(696,136904500281551),(697,3547447),(698,3383611),(699,576512433376944178),(700,792354166447780899524224344096),(701,810742502202146832),(703,14020088512500852293692),(704,9798991939),(708,2434178864865653283477311055216692),(710,3547457),(711,126453636186214),(712,37783212016547851070570576),(713,133050705952882),(714,131951194325104),(715,85771705958428),(716,15052993570294320398402),(717,1878064824006098994),(718,4464621024276342235168),(719,108202698242195238399959087),(720,12359895052267089952816),(723,4722776353871411855422),(724,3514703),(725,927808051544481870),(726,3383639),(728,3449175),(730,3514711),(731,2842945),(732,3416411),(735,3514715),(737,136349240836216),(738,128652659441770),(739,1441220604195176496),(742,133055538454663),(743,101167351095335),(744,3449191),(745,3481959),(749,121510330310792),(750,3416427),(751,3481963),(752,277331515939561726010775109666),(754,11585118287070851620893),(756,75264524642109967228846280),(758,34760122461037210118594582),(759,1085494518957400233),(760,128657693294795),(761,13651153631026661179442),(762,2580783),(763,3449203),(765,111838699131638170830815314),(768,13208332681419566997542),(770,75264524642109965081100456),(773,1085463729074913426),(774,1035928531555958918),(777,1103507267864068296),(778,122408203798455938494070850),(780,316950433158366405037593706556),(781,72846340947973834312122568),(783,8855491110951476633678),(785,4722789855323505426464),(786,3383667),(787,9150404814659709632569),(788,230906032537662),(789,233105055793214),(790,810742502202245148),(791,114363102478407),(794,100949254004974105169363023),(795,940909693458729988909940834361),(812,83572682702872),(829,37783101309054662612598832),(844,1085496168560664777),(845,95667310608430),(847,100065357119542),(849,102264380375098),(851,1085489020191482032),(852,113259496652878),(854,12550455386),(855,1035947225669755014),(856,119856566419546),(858,15369126022),(860,63145348290971402350547985950191345693),(864,16308879423),(866,127008760471591),(868,16175112400),(870,14430126215),(877,1121530462130856089),(900,9150548933144977547322),(975,1094495120404390089),(976,13429788191944845393964),(977,95667176218673),(978,196819561537603),(979,196819561537571),(980,125359158403281),(981,74962293200719307437867208),(982,1080962878159519856),(983,111829881506892948957519927),(984,3449209),(985,3088705),(986,11806425166162566520849),(987,1094503917638443206),(988,1026919682966642856),(989,12215238719),(990,108203104088588605979025455),(991,235304079048766),(992,190773858123838),(993,227057741840446),(994,38690090808160015501213752),(995,136349642858551),(996,13872528070710125060121),(998,38690090862203211029659704),(999,38689094629935189449990191),(1000,1026942225773961416),(1001,36574286196931022201487422),(1002,15200693644017212915768),(1003,103367400792108542938767439),(1004,74962256293719262832951494),(1005,13651113095330943262770),(1006,1089998115900416135),(1007,7626800101776549144912080545464376),(1008,91277699689437103546294314),(1009,37783101309046964621803567),(1010,1441214006924009504),(1011,38689094494807957900247062),(1012,1080949679992578107),(1013,12282380327),(1014,12483739711),(1015,9150639005135377129515),(1016,12483674175),(1017,309521584107542002496432750654),(1018,96718788214908819870056477),(1019,601707171408358357520178626707),(1020,8855491099955487432747),(1021,132506722082992),(1022,14430118089),(1023,309521583996834513706558095408),(1024,2629947),(1025,1044962122311065775),(1026,13960290457),(1027,16175005903),(1028,117659488927822),(1029,117657543163990),(1030,9798991996),(1031,3383631),(1032,11806492700915725107232),(1033,3481935),(1034,16175005897),(1035,3121473),(1036,309519165923780305768411299869),(1037,3383643),(1038,2842939),(1039,3416379),(1040,8855274904080005603375),(1041,119861129740383),(1042,102265118572602),(1043,1026942225773895887),(1044,1040449725382910154),(1045,1121528814205796553),(1046,9150666051479267893455),(1047,3481903),(1048,1053941280395296874),(1050,125358554357967),(1051,981902378725531702),(1052,125908712865887),(1053,954875284611547270),(1054,41210976806737212578782457340136767544),(1055,36574286084318489246892064),(1056,2629943),(1057,125358822776989),(1058,316949224343168704206558650393),(1059,1053944575707963435),(1060,2810191),(1061,1117010367546572857),(1062,127005875388591),(1063,3416445),(1064,4243165518152600313926),(1065,1896072624640409638),(1066,114907287519310),(1067,9187528005075795230806),(1068,8412670175095660544198),(1069,1504258906229702735),(1070,9150666051479267909830),(1071,8486484121853924925523),(1072,8929260079443331440723),(1073,10469482555),(1074,4612109390880442679325),(1075,1035930179346415677),(1076,1089973374874959933),(1077,95667981099054),(1078,13208413754460270542886),(1079,981900731069022303),(1080,14832533653),(1081,116560246309013),(1082,118761685950611),(1083,12550791231),(1084,16711983288),(1085,102816686727343),(1086,132505715417264),(1087,3481969),(1088,1026919682631073959),(1089,11806492698715896414225),(1090,3505133601425021206545),(1091,833263249520951440),(1092,37783211921947516931080224),(1093,31133344988682524920381457),(1094,599232499111769452597506064552),(1095,316949224232528776009641082936),(1097,316950433453554850310979813432),(1098,38689574254271261716135983),(1099,132506453704913),(1100,111225898279992691517685777),(1101,113811936198672),(1102,102259816349712),(1103,3416435),(1104,316950433269073898224575283262),(1105,1085492868750647503),(1106,13208332681418425950255),(1107,3121467),(1108,15503655095),(1109,113643491664804369251631160),(1110,13651108582383788974135),(1111,16107184252),(1112,1414193508939948087),(1113,1121528813668892873),(1114,132505110683753),(1115,125359024177359),(1116,132505916866767),(1117,13892730926),(1118,131953073455153),(1119,131951059410991),(1120,14020088508102268911676),(1121,1094500068206715087),(1122,1121528813668868272),(1123,1035946125889749126),(1124,13577366650333239574576),(1125,1089984367642452046),(1126,1026942225639629000),(1127,1026942225505468625),(1128,74962293209726508034818248),(1129,125358889951436),(1130,119860928921756),(1131,136904500183244),(1132,136904500256972),(1133,8412710711890890293448),(1134,9150670557278186627245),(1135,125359158419656),(1136,930969599781064652067789275161),(1137,136903694680169),(1138,136903694032953),(1139,75264635363109006095352008),(1140,1414199006430904349),(1141,13577366650333306880080),(1142,1035928531287302278),(1143,125908712800351),(1144,1121529363693240532),(1145,981897980679020598),(1146,981897978665754648),(1147,1089950282781990928),(1148,1769677),(1149,136353804820632),(1150,119861130412127),(1151,125908444364895),(1153,1802441),(1154,1053959974374162527),(1155,963883579619401744),(1156,563001634427633696),(1157,1080981572138434655),(1158,563001634427650090),(1160,981902378188660782),(1161,981902376712265752),(1162,12322906976431257542726),(1163,1080983771698561119),(1165,1058466322915647686),(1167,37783396492988639521259576),(1168,4722789871818260496446),(1169,38689574245281106435366974),(1170,16711868626),(1171,11806479191216153165853),(1172,13356005721448725102666),(1173,1121528813870252208),(1174,125358889861273),(1175,132505110650929),(1176,7626978365443625745080110457028633),(1177,11806479219253901197359),(1178,1657386792259280913),(1179,228707009282110),(1180,1035925232752582790),(1181,576512433376944170),(1182,37783396492988639789695036),(1183,38690238436163497690366014),(1184,576512433309761578),(1185,1085496718383546573),(1186,16242155731),(1187,316949223531480426020239458329),(1188,1769565),(1189,114363102478471),(1190,13577348635934797389872),(1191,8486466158589753508040),(1192,75264635363109006095343816),(1193,15906570445),(1194,13208413754460270772294),(1195,1121523315976364201),(1196,544987235649716256),(1197,8560329705974331457736),(1198,114852675792886373922201692),(1199,1121530463808970968),(1200,8671005660219488985293),(1201,172627352576042),(1202,9187573055923462897873),(1203,247606446115881703097323814922),(1204,1121528813870399686),(1205,7302553858654636807934968194465862),(1206,1121530461929537689),(1207,13577380161132188794897),(1208,11678228543),(1209,614091105900292572028834799814),(1210,827014676003959744623006056502),(1211,1745104),(1212,37783101309060161110409278),(1213,1121521666373574813),(1214,1040450275608510671),(1215,1121528814205984976),(1216,1769553),(1217,11806425144171730042905),(1218,14497259677),(1219,75264561580636860640370904),(1220,309521584107429387213759315997),(1221,1044962122311327951),(1222,38689906390261073732845630),(1223,15089999657227509891106),(1224,133605092802707),(1225,316950432973840415854866948125),(1226,132506990485703),(1227,9187573055923462799573),(1228,37783101309053011734274065),(1229,972892429752672403),(1230,133603012305043),(1231,1085489020795486384),(1232,13758603409),(1233,11806479191216153141273),(1234,2312442300053332916468614301057042),(1235,36574175471422334782791712),(1236,596758433233301074223443673120),(1237,1085495067505197165),(1238,127000640020519),(1239,940873120095320660024565923891),(1240,119859250954375),(1241,145657470096019569166547312004427082432546),(1242,118757524668479),(1243,75264524655623515829674192),(1244,11745247248),(1245,12281389107),(1246,4722789855323505492000),(1247,940907275311942854472238596145),(1248,101167351873670),(1249,1121529364297220297),(1250,102816619479187),(1251,16617195862012337906097615151594356742),(1252,3394610780564324139071),(1253,114852565094406983399596124),(1254,1666466560019808338),(1255,918844286824349742),(1256,316950433268988321034756644893),(1257,316946806048744553038756577312),(1258,2535581007851665260734022372622370),(1260,16711909589),(1261,1117019159747502185),(1262,127008090284167),(1263,15200693611577592905760),(1264,12349530259),(1265,132506453770452),(1266,8486479672687237652682),(1267,4237577169922119083631047376055497164075794466),(1268,1558304301117038671),(1269,102816015007790),(1270,132506453770455),(1271,60147527928094857838059594),(1272,118761685917897),(1273,15089945614031377539106),(1274,100067236446375),(1275,127006881923177),(1276,96718788498637245863362592),(1277,1441220604195110944),(1278,91282533493058972573630511),(1279,1121523865061089449),(1280,797232803033186448),(1281,133605160050835),(1282,1085496168627699915),(1283,9187564043225576104141),(1284,1058460275534569670),(1285,1085495067505270953),(1286,70730683825120790760251596),(1287,16174882969),(1288,133606837706953),(1290,13355924648406880313355),(1291,1089990971155439762),(1292,127008090284239),(1293,11437499272096421175318),(1295,12618090910408166268950),(1296,12618090910408166268998),(1297,309521584070535899066608844832),(1298,8966090515553747280019),(1299,1121521666105155791),(1300,132505044336711),(1301,12349530258),(1302,100066095317046),(1303,14430027929),(1304,1507511),(1305,74962256217145972794523792),(1306,114852675792881974466011165),(1307,316950432973831391612175253536),(1308,37783101309046964621672465),(1309,11806479223652149010464),(1310,14315123789751940145186),(1311,125359158263965),(1312,8043618171438351753274),(1313,282280555164959807612756787240),(1314,9187564045425740382425),(1315,102816552108086),(1316,119861264679068),(1317,963870387493060671),(1318,114852675792886373519163437),(1319,127005942538415),(1320,511825890825898186263412883142650931126328),(1321,1089988765688963158),(1322,12282282131),(1323,1094503917571063974),(1324,1040455773166624934),(1325,132506453770393),(1326,8486484108109022879815),(1327,111829918476942290041921591),(1328,15369437304),(1329,38689094494803559316799526),(1330,11437499272096421175334),(1331,125908511481958),(1332,309521584070535899066340212765),(1333,8929260061856581927058),(1334,1040455773099507878),(1335,121510465020114),(1336,121510465020051),(1337,11806479189566281744401),(1338,13577744960948678787120),(1339,8929061901823173083271),(1340,1121528813870399654),(1341,12214329398),(1342,1491007),(1343,12282118289),(1344,8486321992267675230262),(1345,8486321976872633163830),(1346,1040457423172321486),(1347,121510666248348),(1348,14631379100),(1349,1802329),(1350,761945),(1351,125358554357905),(1352,1062978720112394410),(1353,111225787635561995961163824),(1354,12322934004626561294353),(1355,1121528814205984944),(1356,1085492869287575764),(1357,8634040080387332194393),(1358,4908912642396202648349303235002568),(1359,684613671666475032),(1360,1094503917571219657),(1361,9150422813659485626426),(1362,9150269687976640061527),(1363,136903694680217),(1364,1080981022584717456),(1365,1103483076057931942),(1366,14497276051),(1367,14429904959),(1368,36574175471422334178689049),(1369,1121528814071316649),(1370,12550725766),(1371,117659958689855),(1372,125358755676364),(1373,8154438261760695328822),(1374,37783211921947516662448157),(1375,3772914461354864234992746438590489),(1376,13208386729564038815782),(1377,153825742750172195952898288667683769876514),(1378,684627416702722105),(1379,13208337187767973437478),(1380,119860794867915),(1381,11142342361366476963878),(1382,16175112368),(1383,1035941172315086919),(1384,133602945056915),(1385,101167352111250),(1386,2535548813854562320350263904632866),(1387,9150675058121249792105),(1388,4103501831972760588003893858323376422833782818),(1390,1058442681200779430),(1391,13651113095330339184727),(1392,1026942225639727261),(1393,136355684065397),(1394,9150675030637351862389),(1395,124806650757288),(1396,12550455324),(1397,8929151952371149840465),(1398,1090003059340124272),(1399,8929206002164486258781),(1400,14698340486),(1401,247610677466957843638193053736),(1402,9150404784419448447030),(1403,136351992299640),(1404,14020088508102268911645),(1405,111829881547431942942285874),(1406,91282533141757310917795864),(1407,16242204859),(1408,103367622207080622914215958),(1409,12349530247),(1410,136903225057464),(1411,4192710258614144095408718211193115768867061794),(1412,4908773974369947028318131059015712),(1413,299615645461923304932227940377),(1414,1121521114201645228),(1415,102266259095598),(1416,16711868624),(1418,96768767647783),(1419,66498447197157976588845200),(1420,1035926881885814886),(1421,1909594969065898043),(1422,1080983771161690207),(1423,96718788444594050401951776),(1424,16711614617),(1425,136904500175005),(1427,16711983319),(1428,1117010369157464159),(1430,11806970107764993884208),(1431,16644964481),(1432,100063209406518),(1433,75264561576121164908560528),(1434,9150688561780017922200),(1435,1711436585126035516),(1436,2434178864865948503441732438204450),(1437,75264303263144142135746731),(1438,1914089222441812010),(1439,100617260572735),(1440,117660294627414),(1441,227057741840443),(1442,1121530463808970936),(1443,136905573728409),(1444,37783101309056862575353898),(1447,14497210513),(1448,1026942225102381201),(1449,1026939476323311761),(1450,125358822367377),(1451,125354862911633),(1452,981897980947456058),(1453,119860592869471),(1454,238048294428714),(1457,125358822817937),(1458,1026940026079535257),(1461,224307486441571),(1462,136905372762332),(1464,4722789853673432547357),(1465,125359090770065),(1466,8412706207187052707864),(1467,4722884448507866341431),(1468,136904500183197),(1469,213862125977699),(1470,16175005841),(1473,132506453409937),(1475,4125806661722910743014263376384913609589063714),(1476,549957784193497929607120731413282958934050),(1477,91276187042908412123127846),(1478,16175038609),(1482,1360145915297792047),(1483,1950117466483327023),(1484,316947410622438425180424880170),(1485,487304290122605574901487157182466651111458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97414583c90741 0x16421d0c3b70772 0x2b8c3b5876f0842 0x162e3b9877f0ef6) (w 0x24b426b81e10745 0xaba2c8c50706da 0xabe146891b0d32 0x168e41482c71419)) (q (w 0x20a4468426d84da 0x224a2f5c2c705a2 0x131c47346998a0e 0x1a345348788898f) (w 0xbbc51c46bd8f0a 0x1bbc37d86390dd6 0x26223e5c6fd0e06 0x20ce2858b5b045a))) (q (q (w 0x1e5c29680af1445 0x18c2448c7930ce2 0x3c434048938162 0x240634b80e10caa) (w 0x7841b684e91065 0xac479837d11ea 0xdf447a80af00c2 0xac55d86ee9067)) (q (w 0x884057883e921f 0x142c3bf8ae30d16 0x13ac1dd836d0fa2 0x12941be83a303c2) (w 0x1d7a48cc3750772 0x14d438e491d878a 0x1aea29ac50b0a0e 0x2c724c4c42d1182)))) (q (q (q (w 0xb4429a89891352 0x141441f84b9096e 0x8841d58585109e 0x249c2c387b109b2) (w 0xefc08b850b015e 0xdb44778b5b11a6 0x246403081e10a0e 0xf44487837d0746)) (q (w 0x234c1df81171066 0xf44487891911de 0x20ce48e873c8a6b 0x1ad229ac53507a5) (w 0xf1c3a246b5813a 0x247646f83d0907f 0x14d629a88ff11fa 0x262605780b30c65))) (q (q (w 0x15c25484ab157e 0xd841f180370142 0x233442c8a3f1052 0xdf41d189770756) (w 0x191a1b0c4ed07a6 0x1eb43ff8173006e 0x35c533876f0d92 0xdb41b080d901a6)) (q (w 0xf4c1be833907a6 0x1ba21b0c5350056 0xfc05787891562 0xdf446683a31052) (w 0x1e5c34b83d306da 0xd843bf826d147e 0xce44d143618a6a 0x16341e9837d0746))))) (q (q (q (q (w 0x1a5411088c10c42 0x1e3c1368a3f0f2a 0x142c1b0877b0f3a 0xf441d585350056) (w 0x1e344cc876286c3 0x38425688f715da 0x1174210869881c3 0x884296868f0d1a)) (q (w 0x38628580e11112 0xe8c1d580371312 0x1ba405789a68d33 0x1a6434b87970f12) (w 0xfc1d1802b0672 0xdf407c826d147e 0xac1e983d106da 0x206207cc3610a6a))) (q (q (w 0x1944056869982d2 0xfc34a80370dce 0x9b41d18a3f0f2a 0x1e3c1e983d106fa) (w 0x14d407c87650f3a 0x78436484a681f3 0xf441be83ab0746 0x1dec37b8a0d07a6)) (q (w 0xac28380f904b2 0x38207cc3610a6a 0x1a443cb87610762 0x9b6348864d0162) (w 0x19c21b0c8930ca9 0x222a253c64d0166 0x19443c386e70166 0x2af431947ff8cea)))) (q (q (q (w 0x222e28588f70ca6 0x1af45848ab11121 0x13c44c4850b1202 0x14d41d18a3f0bd6) (w 0xf44015833909d2 0xfc41488d306da 0xdf429a83a9006e 0x17ac3ff87008bd7)) (q (w 0x20a41be802b0672 0x14d41d48037007e 0xdc3da86468bd7 0x1dac45586110b1a) (w 0x19ac3d6898b03c2 0xfd43bd86f70d92 0x3641f980d301ae 0xf4c1b6837d0bd6))) (q (q (w 0x3e629a80f90056 0xf4c07c87d107a1 0x1bdc48c83d08bd7 0x3e401583d30bd6) (w 0x17ae276855881f3 0x26c466894b1015 0x20e41e9853507a2 0x3e4010802b0ab2)) (q (w 0x17b4279871881f3 0x3e229ac69500e2 0x77426b45ed923a 0x2b8c4e5861d0f62) (w 0x1dcc3b784eb0eee 0xdb428386c909de 0xeac01586f70ef6 0x3e41e983d10efe)))))) (q (q (q (q (q (w 0x20c22340f98bda 0xf143b145ed817e 0xde41e943c58e82 0x1ffe07c88fd0f5b) (w 0xc823d6c7ad01f1 0x20143d6855909e2 0x1ffc01080f90056 0x14760b9851c8643)) (q (w 0x1e5c2968aed0a05 0x224644586508fff 0x224e11084ad1111 0x1d5a480c1731615) (w 0xf1c342483f907e 0x13ac19049198d0e 0x1d4c1e38740923b 0x9442c8890e9297))) (q (q (w 0x18743d883d304aa 0xeec48c82210afe 0x12b419080f90756 0x252c1e887ad1652) (w 0x16463d6883f123a 0x201a35ec8ab0d79 0x164419080f9055e 0x2cc00642af8f5a)) (q (w 0x105c35e87fe921f 0x161c06e884f0f62 0x2c2412088850b0a 0xf7c4c488bd1116) (w 0xa3448d803f006e 0x142c283836d052e 0xabc2c8832101f2 0xeec1d583d3123a)))) (q (q (q (w 0x14d43cc428d8642 0xce414687550e02 0xeec48e87ad0056 0x20141e883a30642) (w 0xf1c37740f981f2 0x1992146c02b0de2 0x21e2157c663078e 0x7e606c80d303f2)) (q (w 0x1bec33f85e50dd5 0x105e49a864a8643 0x1c4c38a8af90e35 0x2be43ab45358d02) (w 0x1646343874f0ea2 0x10d420a81091565 0x13c42ac46058c0a 0x1af601580210ccb))) (q (q (w 0x253c4db8699122d 0x2444411874f0e8e 0xdc32080ad007e 0xe341d18389119a) (w 0x20e447e897b0d0e 0xf4c1bd802107a2 0x7e446f469981f2 0xe241e8802b0f5b)) (q (w 0x1a6407c83d3071a 0xf4c1bd86bc8d33 0xe343d6869901f2 0x3e41e983d10712) (w 0xcf446740f98056 0xb2c47788fd04ba 0x142c55e469981f2 0x23f43fe86988d7b))))) (q (q (q (q (w 0xb9c480469981f2 0x27b447e47ad81f2 0x4443da47ff91de 0x44607c82e702e6) (w 0x23f450180330191 0x23cc0f081110876 0x10ec54783750056 0x23bc47e80f90222)) (q (w 0x18401588f303c2 0x20cc34c87ff163a 0x22161be83ce9047 0x2d6c47e882311ea) (w 0x21d406448238d32 0x44421d8a8f0066 0x32647788fd01f2 0xdd454781110875))) (q (q (w 0x23f407c81e10192 0x32601588f311de 0xdf41b285cd10dd 0x208c06488f510df) (w 0x2c7403088fd16b6 0x32641986990ffe 0x1ec453286c509b1 0x141c2c185870ad6)) (q (w 0x1b161bd83ce8b0f 0x32634c88fd0192 0x1dca3ffc8c301f1 0x1ffc3bd8a670f5a) (w 0x1ffe07c82fb0166 0x3e417e86471185 0x20ce3d687809047 0x12a23ffc7ff1045)))) (q (q (q (w 0x322411c33d0692 0x9b43ca47ff8ffe 0x3e406482fd05f6 0x444070878e84db) (w 0x22440b989d313b6 0x141c19c898904da 0xbec173802b0a16 0x1e407c80c905fa)) (q (w 0xf7c416858b147e 0xbdc17d82e70ffe 0x38606480f90756 0xe8c136c2e3145d) (w 0x38606480f901c2 0x276c08888330f1d 0x142c283817313a6 0x1e419c80f905ce))) (q (q (w 0x1eb22c5c0b30056 0x1dcc323866b0166 0xdd446984a514ce 0xbf417d82f3079e) (w 0x38444280c901f2 0x1a1c496898481c3 0x20e408889991226 0x7743ab80210e8e)) (q (w 0x1d3c015883705e6 0xbf432082fb122e 0x840648839106a 0x84070875501f2) (w 0x1eb604d859481c3 0x1723ffca3f079d 0x254202ec0f905ce 0xfe419e834912fa))))))) (q (q (q (q (q (q (w 0xfe441a83cf06f6 0x3e417d82f71067 0x20de070837b0192 0x1d1c0b980b11031) (w 0x190417d89170e9e 0x2c8c34380f905fa 0x8406480e11072 0x8441b8757106e)) (q (w 0x27b2070c4eb0193 0x206607c830311be 0x193441bc0b10d79 0xedc1dd8a8f0d22) (w 0x14b241cc0f90756 0x2a3c2538a23012e 0xf3c1b6837d06ea 0x1e4c0ee8aed1072))) (q (q (w 0x142c40c86fd0f2a 0x32407080f90056 0xeec41b868a8a5b 0x13cc38748378756) (w 0xdb433580b301e2 0x191c41b83cf110a 0x189c275830715c6 0x34c06b877b0ee6)) (q (w 0x3e4015852d01b2 0x20643cb452d8192 0x14b6064852d0efe 0x19ca1d0c3a101f1) (w 0x2066327878d0222 0x232410a81730c75 0x183c427887f0a02 0x141c25684d70c12)))) (q (q (q (w 0x135e22e80f905ce 0x135c32881110ce9 0x3c2088c02b0672 0x192c38984ad0166) (w 0x2064088878f0cde 0xce41b68375151e 0x13cc1d08885079e 0x38406480f90056)) (q (w 0xe8406440f18a5a 0x1ed42c3858a8743 0xdb41ba8a8f0ca6 0x3e444283cf0cee) (w 0x1c0c1d0879d03ba 0xf7c3cd871b0056 0x13cc29680e101e2 0xcc35a40e18192))) (q (q (w 0x38412a82590612 0x32407c852d08f2 0xe8641380f881e3 0xf6402e803f0db9) (w 0x13ac1ce898b0ed6 0x1bdc3b787730c8e 0x34c06b83f50ef6 0xbf407080d907e6)) (q (w 0x3e401580f105f6 0x1e7c148405d8192 0xdec1fc80f911be 0xdec06483cf01c3) (w 0x88428e405d80ba 0x2a3c485890701e3 0x241447f883f112e 0xeac02e82e71232))))) (q (q (q (q (w 0xe761dd83b701f2 0x1dcc12e44d78192 0x1dfc078868a8a3b 0x209c296c76f0c8e) (w 0xbf41dd83ab05ce 0x135c17d82f70a3a 0x3e416580c9076e 0xf1c137870689af)) (q (w 0x13ac279894b0ab2 0x17414680c90056 0x17441f805d1652 0xd3c0f0867084df) (w 0x22dc3c98715125a 0x1dcc17984eb09e6 0xac07c82fb0dfa 0x1d4416a80c910aa))) (q (q (w 0x9bc17d879500ba 0xd3c389458781f2 0x9bc17e88190222 0x1742ac858701f2) (w 0x111a1a7c1dd0056 0x34c1d2883b0036 0xbec17982e7125a 0xf7c07c826f05ee)) (q (w 0xf3c1c2836d09d6 0xd3c064809d09ae 0xdb406484f309d6 0x4421a7c4d7079e) (w 0x1bec37f8111925a 0xbcc015834f0dee 0x161c07c826f05fa 0xdb406484f309d6)))) (q (q (q (w 0x1e621a7c4d7079e 0xd3c3bd878f0222 0x3e413782fd05e6 0x32427984eb0b0e) (w 0x44626b83cf06da 0x22ac3c482e310b9 0x1c450d856b0c0e 0x1c6c496867703c2)) (q (w 0x1dfc3ce87030f36 0x15641e7836d0222 0xac27584f307be 0xbcc26b805d0192) (w 0x161c07c826f05f6 0xf3c07789068223 0x76c10a81470166 0x1c1c4a588df00e2))) (q (q (w 0xf1c14682af107e 0xac0fc805d0ab2 0x44406484eb0522 0xe842b8405d81f2) (w 0x32401581f900ba 0x209c2b8405d8222 0xbec08880c90ee6 0x13cc02e414781f2)) (q (w 0xe741e7405d8192 0x32402e8111071a 0x51c29688b684df 0xeac1dd826f05fa) (w 0x44402e838d079e 0x17607c82e70192 0x2d4421d40c989d2 0x222405780b3022e)))))) (q (q (q (q (q (w 0x142c10a80c9045a 0x23bc5ad83ab01f2 0xac47981e116b2 0x13bc02e411180c2) (w 0x4461d18111022f 0x13740e984ab0d79 0x2b407c8293160a 0x246446f8a8f120e)) (q (w 0xeec07088ff107e 0xe8c0888699076e 0x2b607c83ab0792 0x288c54780b30875) (w 0x3e4285836d06ea 0x23cc0f088ef11fa 0x2d6c10a83cf0056 0x23d406483c500c2))) (q (q (w 0x23f43628b59015a 0x1742788117015a 0x2b6277802080c3 0x3e41e482e306d1) (w 0x18401580210ab2 0x18442c687b481c3 0x191c0f0882d14a2 0x34c06b86f70cd6)) (q (w 0x129428e80d907e6 0x3841e7837511a6 0xbf417d82f30a0e 0x32407c806105ee) (w 0x38601580210ab2 0x1564070837b1065 0xbdc17d802b0042 0x17427780f900c2)))) (q (q (q (w 0x21ba010c05d09e2 0x13bc01088fd0192 0x9b407c406180ba 0xac33280610042) (w 0x8602e80ad00ba 0xae5248a710141 0x1ff41b4801d1075 0xb2c01583bd0126)) (q (w 0x176289871a8057 0x1a02030c98906c1 0xaa056c65f015e 0x1f0a015c3d309da) (w 0x143c3cb40c98042 0x27a43b340e18a2a 0x8f207cc7910e8a 0x16fc2c180f90a26))) (q (q (w 0x4464b1857d0aea 0xda208bc0211211 0x14443ca4147803a 0x1f1c11e422d8a1e) (w 0x9b611682150f96 0x9be32581731659 0x160c30b89bf0b8d 0x27e2146c7c3042a)) (q (w 0x213c22642af844e 0xabc2c185851036 0x1d0c33181eb0222 0xdec1be82150a26) (w 0xeac39e87450e6a 0xb62088c021044e 0xd3e01082a1101e 0x1e721b0c4111461))))) (q (q (q (q (w 0xd8408b870312b2 0x28fc0ae848711a2 0xde43648475133e 0x13b427483c906f6) (w 0x9b21cec0210056 0x17042df858d062e 0x9b610a822713d2 0x9b401a87cf161d)) (q (w 0x8428982a10756 0xe8640b82ae84db 0x9b61be837b04d9 0x7ac11e85b713d1) (w 0x19dc51f851910c6 0x9b43bf87970f3a 0xdf41bd82270756 0xe8451a426d86f2))) (q (q (w 0x144c22e81eb0d12 0x1d843b28667147e 0xeac136875b0ece 0x9b61bc837d06f6) (w 0x144c0f58445055d 0x9b43c8878f0cde 0xac276837b06fa 0x44401084e9044e)) (q (w 0x4461ce84e90056 0x28fc33180af0d09 0x9b639c837d06f2 0x8411385130519) (w 0x1e7428b87c4851b 0xa360108227051a 0xa321cec0af0d1d 0x121c46883610672)))) (q (q (q (w 0x11d44cf8a3f083e 0xdec1be83790d92 0x13b427483ab0792 0x1f02146c02b06da) (w 0x89c1d0c9e90042 0x2bc34443a3965e 0x14721d1c3a30cce 0x8541d183bf0c32)) (q (w 0xdf411383430756 0x841bd8b2f06f2 0x28fc05786968747 0xdf41d1877f0cee) (w 0x28fc1ce43a386f2 0xde41d1876f0cde 0x9b4274828d06fa 0x1baa088c02b0222))) (q (q (w 0x23440ae836112b2 0xdec38c87a9133e 0xde451f837d015a 0x13b438788d305a2) (w 0x2abc3f6426d8042 0x14d4310858d124e 0x2b434081eb04da 0xde451f87190cbe)) (q (w 0x13a41d5837b06fa 0xac276871b0e1e 0x205451f402b8222 0x9b6262895e8223) (w 0xa3601080e70ab9 0xa6a1b0c2cb0d4d 0x11044ff429b8596 0xe8e0108532873b)))))))) (q (q (q (q (q (q (q (w 0x24a21d2c3f911cd 0x108449a43b78542 0xf1e18283d2878b 0x147a1e4c0211685) (w 0x2c4321441183ca 0x11160b3823a8877 0x1e72223c0210c45 0xeda243c5130a2e)) (q (w 0x844de43b787ae 0x8419c89bc89af 0x165c05786588a0f 0x142c01980608a17) (w 0xaa43a2450b8136 0x14761158b1e8553 0x1bf2296c5130ecd 0x1474493867103b6))) (q (q (w 0xc2c4f745338442 0x14d6010836506d2 0x29ba2aec513115d 0x84314433d867a) (w 0x15f601089588ae3 0x12222c3c0211241 0xcf454e458b8882 0x1d0a2dbc02b06ca)) (q (w 0x229c47446099196 0x2b84138460f8832 0x841ac4619947e 0xe6e010839a86b3) (w 0xe5a1ccc0210731 0x841ae43978042 0xd7e010835e86bb 0xe7a1adc02106b5)))) (q (q (q (w 0x8416c439f8042 0xb6e01082da85b3 0xb7216bc02105ad 0x8443242dd8042) (w 0x18a6010891e8c47 0x251a34cc0210fcd 0x844e846a78042 0x1af601087cc8d6b)) (q (w 0x1432362c0210fe5 0x8449b450d8042 0x1dae01087be8dbb 0x2112315c0210c55) (w 0x844a0479f8042 0x1ae601086b88f6b 0x9da3dfc0211325 0x8448642778042))) (q (q (w 0x1f0e01089788f83 0x263213fc02104fd 0x845b847cb8042 0x1f3e01087d28f9b) (w 0x157a3e9c02112e9 0x8449f455f8042 0x1fce0108b0e8fcf 0x15da3fec0211279)) (q (w 0x840fe45778042 0x203e0108b1a83fb 0x113240bc0211691 0x8444a444d8042) (w 0x19ee010867a9033 0x2e62294c0210a51 0x8453148278042 0xe5601083949067))))) (q (q (q (q (w 0x167241bc0211275 0x841a2459d8042 0x20e60108b76868b 0x223a41ec0211079) (w 0x84450483f8042 0x1f1601087c4908b 0xb7a225c0210895 0xb2415940218042)) (q (w 0xace17d848d129e 0x253a164c5130f35 0x16da16fc2d112fe 0x16d41ae45b791be) (w 0x2196289875690ab 0xbec4f286c90555 0x144c38142ab86f6 0x2216289867690df))) (q (q (w 0x225a444c5130f11 0x144c3bf488b87e6 0x224640982dc911f 0x278a0cac1950395) (w 0x144c3a24895911e 0x22564ec88949143 0x16f22f8c5f1129d 0xa8407c85bd9122)) (q (w 0x228413285130f22 0x13a44db88890be2 0x223c44a83ab0592 0x11d22f8c8650a5a) (w 0x1e42448c43f09d2 0x22442f848a78a26 0x2c4444788950592 0x13b402b80a08be3)))) (q (q (q (w 0xca427483e31046 0x17c41818897147e 0x17c644788950592 0x43c0a585130acd) (w 0xc0c44788c51056 0x208e132835e821f 0x137427284c5021d 0x17c446f8389087e)) (q (w 0x43e44a82c9111e 0x3f2262c2651631 0x237c1e540fd8036 0x207640e83988be3) (w 0x1d3a086c10d02b5 0x2d1a1e1c2a10786 0x4942af482b83a6 0x293c13b455f8542))) (q (q (w 0x224628e823d03a6 0x120244ac99f07a5 0x88434948ab91c6 0x110a45bc79b115f) (w 0x2aac5a2428f851e 0x52c495444383de 0xcfc463414b92fe 0x27ec3d0433f800e)) (q (w 0x41c21847a1824a 0x150a461c4810863 0x164a2a1c58d0ac2 0x232e01988c58126) (w 0x31c0ea820f0475 0x39408e81230a46 0x15840aa815301be 0x11a467c2290b1a)))))) (q (q (q (q (q (w 0x1e12023c08b0f52 0xb6c06e83ff0836 0x193c0b481551132 0x21c404548998e82) (w 0x185c4f34871879e 0x85428680c90b1a 0x1e32471c513044e 0x25438b48e789e2)) (q (w 0x1cb43ba88e311df 0xa043cd83ab0d86 0x1a4c51f8a0f0f26 0x1e62479c7770162) (w 0x201417b88f31666 0x1a4c51f8a0f077e 0x23ce32787770162 0x8ec0aa81cd0dfd))) (q (q (w 0x14342c68561119e 0x1b943f8871702ce 0xd4024809b00ae 0x1b0c39687750b26) (w 0x1a4c11080330a26 0x7363cd88f31196 0x77437f88a911a1 0x24b41688a0f03a6)) (q (w 0xc1c1e9838d0f32 0x23cc3bb81cd0f26 0x8ec06485828e5b 0x5ec372822b11eb) (w 0xb44396848d02ba 0xf4c349892d0442 0x7343c9830716ae 0x1ddc3cd851311e6)))) (q (q (q (w 0x1cb642786dc839b 0x2dca479c215106d 0x226247ec1cd0eee 0x24d416d841f04be) (w 0x18ac2f3882f1026 0x145c3c987410192 0x24b43cc82ff05e6 0xf441e782e7071a)) (q (w 0x1c5c11381cd0eee 0x164c01d86e5012a 0x193c05886930126 0xd437241cd91fa) (w 0xd432748998456 0x73433980b311fb 0x2e344cf811091ff 0x1b940b38793060e))) (q (q (w 0x193c3bb815d11fe 0x19cc05786930166 0x171c47748ff839a 0x1a4c44c80c90b06) (w 0x19cc059864f015e 0x1e640f58513039a 0xef45478b791133 0x1a4c059864f0eee)) (q (w 0x23be0e68673015e 0x23bc1e788d91131 0x2cc32789a10eee 0x73433980af0d26) (w 0xd413b41cd8f36 0x73647f81cc9133 0x1ed21a2c22b0689 0x1540ce48ef824a))))) (q (q (q (q (w 0x88428e4055835e 0x6be16282e0833b 0xb1642d88490fad 0x4a2170c2fb0295) (w 0x161a3ebc13d034a 0xc4c1cf48498626 0x10d4522895e91ff 0x278c16382de9203)) (q (w 0xbfc1c1838906f6 0x1574447848711b2 0x25fc567885085bf 0xeac3e882d10a5a) (w 0x21941c4836d021e 0x121c46c82ff06f6 0xf4416f855d111e 0x223c24388d905fe))) (q (q (w 0x201c16fc5130aba 0x1b6c44247d18aba 0x22c41af807b10de 0x14f429885b1014a) (w 0xe6442885c10b76 0xb7c28988630d2e 0x1574087852d0626 0xb7c1e946db890e)) (q (w 0x124c447838e90df 0x157416f8487021e 0x9da482c2df079e 0x1f4442490782aa) (w 0xd241a586db0116 0x1741e783ab147e 0xc4c16284f106be 0x16942d884ef0a5a)))) (q (q (q (w 0x2224022826510b6 0x43c48284350882 0x228443282df090e 0x225c18182e70fa2) (w 0x176447855d10de 0x97c13289691111 0x228443284870aba 0x16a416d42c58fa2)) (q (w 0x241420f84030baa 0xf6416282e71142 0x124c1ef85e91112 0x229c3e8886f0606) (w 0x121c2ae810f00ba 0x225c19e89ec80bb 0xf4c2ae805d111e 0x25fc4b0405d85be))) (q (q (w 0x43e17c88a304ba 0x1c52162c15b04ed 0x2a3c1e842df8312 0xcf61d589e885f3) (w 0x102243c8970911 0x3244ef452d800e 0x1c441ca86ea8abb 0xc4c1cc45a593fa)) (q (w 0x1b6e02e855c8bd3 0xf223e8c31306bd 0x17426b43c980ba 0x21be02e823c90cb) (w 0x6b23ddc7bb04ed 0x3242f34885800e 0xa2c2094889890a 0x17436e488f92b6))))))) (q (q (q (q (q (q (w 0x2282453c5b91143 0x242624f8905913e 0x1a62485c05d0ed5 0x16d41af469980ba) (w 0x24463968500921b 0x1572489c05d0f95 0xf0c16c491782ce 0x166e2cd86dc8787)) (q (w 0x18aa48cc05d088d 0x74c26b491b9026 0x247e278874e923b 0x24861158035139d) (w 0x2484278872d0b21 0x1d442888a3f0756 0x95c129874b0eae 0xc1c44a8b8c84a7))) (q (q (w 0x26c019880a8b23 0x254016480b805a 0x8ba49bc6871243 0x8be40586411242) (w 0x202e5078a3f14b5 0x15f204cc0990d0d 0x177c315492182ba 0x117428889109277)) (q (w 0x3f607e815a9223 0x18a21cac05d0729 0x24f63a987551096 0x2de41c685330d0d) (w 0x8bc1e9836d127a 0x14342c686d70e96 0x19ec48f45339496 0x94c5ba493d82d2)))) (q (q (q (w 0x24f43208a8f1306 0x8bc2ac853305ce 0x163423c874b0de2 0x1b5c52585eb0a1a) (w 0x24da129c75700ba 0x146448b45338c46 0x245e02681908bd7 0x8f40df81c3043a)) (q (w 0x5c40b6858d0ae6 0x32249bc55d0a1a 0xd4129493d80ba 0xb9c5bc868684a7) (w 0x8fc464884b0442 0x94c32081730482 0x1743a5822f0eae 0x3242f38583156e))) (q (q (w 0x156448f8ab700ba 0x10be082842e84a7 0x1054209801f1681 0x1d442ac8755086a) (w 0x8bc490464184a6 0x2623a5c6f10d0f 0x1354308858d124e 0x8bc2ac8ab71096)) (q (w 0x6c3ab850f0996 0xb8c447409982b6 0x26420f848f0826 0x8bc49082530ea2) (w 0x3243ea40998de2 0xb8e2658ab71096 0x1d2c308c2cd083e 0x294c3328099025a))))) (q (q (q (q (w 0x1d442ac86410a1e 0x184204cc75704a6 0x1d442ac8131025a 0x18463ab850f04a6) (w 0x43406784f10599 0x1d442ac861101fa 0x264378868704a6 0x18460dc8286819f)) (q (w 0x7644c7849b0bb2 0x157422385d30bee 0x1d3c1ec862b0ae2 0x1d3411786ab0e92) (w 0x2aca320c15d09e2 0x1d442ac80fd09e2 0xa94404468784a6 0x118c0c580c70a46))) (q (q (w 0x114424d801501c6 0x17dc201819f080a 0x107c29085d30bbe 0xf64413862b0ae2) (w 0x4b43a782cd1566 0x1904343811b0262 0x1aac3a4805d156e 0x15643a986f10e3e)) (q (w 0x1d343ab82530ea2 0x5606787550132 0x166413182fb0e65 0x118c230848d0a4e) (w 0x101422880e308b6 0x107c2e985df0806 0x1d3c16683d90c56 0x1a1c08d8131025a)))) (q (q (q (w 0x1c7c35587490ab2 0x1d3412987510de2 0x2adc02e84b3096a 0x33e3ab84ad0eaa) (w 0x13e42278af308a1 0x157422385df03b2 0x13c43a783d90c56 0x17455b80cf02ba)) (q (w 0x2643a68015096a 0x1bc411787490eae 0x5343a9855903fe 0x247a00ac55915fe) (w 0x1ccc27987470542 0x1ccc3b585a905b2 0xb9c00a8a4b0ab2 0x266129875105f6))) (q (q (w 0x1d52067ca5305c5 0x107c06787bd10ae 0x1b5c3a982530de2 0x54525862b0ba6) (w 0x123c0ae8532819f 0x19943a78757019e 0x292c1298751045e 0x5602e8099002a)) (q (w 0x5204cc05d0a19 0x141200ac55909da 0x237c1e740cf8e5a 0x4b648d863481c7) (w 0x62e2c186071261 0x111a0cfc213106d 0x2462129c05d02e6 0xf42131c0b10426)))))) (q (q (q (q (q (w 0x12b435a42e3933e 0x118e42a876a88c3 0x5cc08b44b584ca 0x156602e85708a67) (w 0x1f9a067c215019d 0x5bc2084635895a 0x104611f823d02d6 0x1a3a320c38907a5)) (q (w 0x114a332c7910762 0x77438c46879276 0x102e20584588d57 0x494378c05d0d0d) (w 0x1d3602e88188e97 0x1daa3a7c1890f69 0x14bc50d47558a22 0x286c42082ae8a5f))) (q (q (w 0x92c22787288f6b 0x11bc08747d5848e 0x140419b84bc821f 0x32430b8215019e) (w 0x1e641c38550897b 0x74c0ed81dd0ce6 0x5cc53a48098eee 0x21063d4899e904f)) (q (w 0x1cf439d8afb0e65 0x12d2399c7350e82 0x59c46444b580ba 0x28fc4d080da9097) (w 0x1f4613287d081b7 0x1d7e3b187db0ebd 0x215602e822b0ed5 0x1d7a42bc2e70f85)))) (q (q (q (w 0x18ca24ec49d0626 0x1ec42b8475f8442 0x24861fc8b62923f 0x24c602e81670909) (w 0x24ee06b89650295 0x2de249fc2ef05b5 0x10c24a0c6ef106a 0x7bc0ca44318512)) (q (w 0x251e07a8a6c832b 0x22ea1aec07106b9 0x1b5411386d10136 0x13bc52046d18456) (w 0x22ee46c84e48dab 0x1aa24a5c03f0da1 0x252c383803b0136 0x2642368c6d1044e))) (q (q (w 0x17447a494b84e6 0x97443e8a9891eb 0x123e220848e90fb 0x250a4a8c1670ff1) (w 0xdd4252494384ae 0x190617b8640894b 0xc924acc1ed0325 0x144c1574325800e)) (q (w 0x147628c851c855f 0x1b423f0c2310fc1 0x14640ce49659392 0x238628788e0833b) (w 0x2b2a3fac2270fe9 0x145c13d49698456 0x1186287846084f7 0x11d228bcacd1081))))) (q (q (q (q (w 0x1b2446844758d92 0xe3e1fc838e8d93 0x103a420c00711d9 0x14441d1440f85f6) (w 0xa6e128829a8747 0x98a2afc2270abd 0xfb42174263844e 0x33e11380ce885f)) (q (w 0x21123dac5130f69 0x146444845118a22 0x12fe11584be8a33 0x15e2187c249061d) (w 0x1bdc4a045798456 0x131e1fc84c6908b 0x20f23d0c13d0f41 0x89c18b40e181c2))) (q (q (w 0x150e1158542862f 0x20fa41ec05d047d 0x8c4146483f8a2a 0xa3612c829a8463) (w 0x33a14dc50f0c69 0x132c07040cf8a26 0x10be0af842e81c3 0x194a10cc2191499)) (q (w 0x29743a34513860e 0xcf21e1c3c305b6 0xb9c2ad83d10b72 0x1d7219ec55f172a) (w 0x1d1c3218761152a 0x157e48d8a948ab7 0x6be54884ef035d 0x166c44f849d10c1)))) (q (q (q (w 0x197c0f58718893b 0x10e429c84148c6b 0x14e60f086bc8873 0x1e52355c6ab0dd5) (w 0xaba430c6fd03ba 0x88438d489183ba 0x1e72431c8630d02 0x85451b48d18afa)) (q (w 0x1b241bc83ca91db 0x1d3e02e874e9283 0x291432086130795 0x10d417d89431202) (w 0x127c0bf884c8c27 0xf9624983d707ca 0x186a480caef0f35 0x123a1a1c3430f52))) (q (q (w 0x11bc2c5448f82f2 0x186e45e84468b17 0x36e5bc830501b5 0x268455c88d316a5) (w 0x17c615585f0860b 0xc9c4a583e30fed 0x261a193ca030336 0x183a3fbc4350686)) (q (w 0xc4c3cf460f8312 0x252e0fa8b46917b 0x216a48ec91d09c1 0x1e3a2d0c4210b42) (w 0x108c363872f1586 0x120c1f68421084a 0x17442443ed890a 0x212602e862a884b))))))))) (q (q (q (q (q (q (q (q (w 0x25524bac2a105b1 0x23aa4bcc26507b2 0x6cc04548eb88ba 0x84c34241b3811e) (w 0x25f60b2826292f7 0x20da4bfc3730315 0xf6c3e54985824a 0x262e0ed86669313)) (q (w 0x1d1c3b287c90ccd 0x147443047c980ba 0x113a28ec05d047a 0xbbc4b7498d8bbe) (w 0x1e2c57d878292df 0x26463a887930ec2 0x2692135c26b0805 0x8fc09d804b0346))) (q (q (w 0x163405380a5047a 0x13ac015404b8a7a 0x4ee0f58654814f 0x147a0d1c4931385) (w 0x7540ec8a3d1716 0x61e0398186847f 0xade15b82bf089d 0x171a087c257021d)) (q (w 0x206441985830372 0x206610a81250192 0x264e38983d90e21 0x1f824ccca810df5) (w 0x28fc1e8499f824a 0x10ce2ec84329343 0x246a4d1c5a905b9 0x50446f49a580ba)))) (q (q (q (w 0x1f141aa81c2934f 0x10141ee85cb03ae 0x14342b9862b0ba6 0xd562568a5e83af) (w 0x22a41fc1eb107d 0x2b7c3a449bd8676 0xfc41f587590eea 0x127624e86dc8e93)) (q (w 0x1e643cd8a930f19 0x2bec32547598f0a 0x16d41ad49bf8c92 0x273e0038a769393) (w 0xf4a4dec3411379 0x24b24e8c3f90102 0xb4e1e98b7305a6 0xe6a071c14101c5))) (q (q (w 0xccc27f41418b7e 0x263c2cc84b70d7a 0x32430b85830476 0x3242f384810856) (w 0x8ec23e85008667 0x6860d08b8893a7 0x1a3c3fe84f110c5 0x144634a84ad0a22)) (q (w 0x2dcc1e888270c65 0x179c1d584fd0d16 0x10b227ec5150192 0x13bc0f28689075a) (w 0xf3c1b6862909a6 0x13f448885010d1e 0x181c1d586830cf2 0x144428a80c90c2e))))) (q (q (q (q (w 0x18a227ec695095a 0x1a5427e813b1516 0xf3a27ec5110756 0x170a288c3d116ca) (w 0x5cc32546798126 0x222e194888a904f 0x22064408ae714f1 0x23324ebc9f514b1)) (q (w 0xb9450c85a31542 0x4ca2d1c02b04e6 0xac2d188a30f52 0x110450584e48267) (w 0x172425989888883 0xa8c1508523053e 0x196c29586e68547 0x15fc37344b38cfa))) (q (q (w 0x1b8c40d84350c2e 0xa841d883a3072e 0x148e370867d10d6 0x8a43f684ed0dfd) (w 0xf7c251884c8a57 0x1b9e27887168947 0x14ac11384a307c2 0x128e36086e487c3)) (q (w 0x128a1f0c22b07c2 0x42c52744a38456 0x213607a8a6d0d83 0xb5429583e10946) (w 0xb5442643e18da2 0x10dc371452b8da2 0x1b8429183a312b6 0xec436b831305aa)))) (q (q (q (w 0x1fc4278886b0cfa 0x1b4411583e10a56 0xdec1be84b28747 0x1b44150853506da) (w 0x27ac115867d0762 0x8ac29587f10746 0x2bfc3f843a387c2 0x12ce1f084930746)) (q (w 0x57438c8b3b02b5 0x1634303824311c2 0xc4c1f285fd0c4a 0x218c01680ad0cbe) (w 0x1ac0e98509044e 0x312121c49307be 0x90c4e283e58076 0x12cc07a86c1039e))) (q (q (w 0x8a453d83e10746 0xe8e1ef852a8487 0x1a8a1f0c4f109da 0xf8452a84b38076) (w 0x90c53e897101ea 0x89c2594243844e 0x2ad21f0c0950126 0x22d2259c1d101e6)) (q (w 0x1ec1af450985ce 0x16ec29e85b1014a 0xc4c42883990b82 0x1c4c150896480f7) (w 0x197c03d871709d2 0xe4c5208681015a 0xb413283e110c6 0x21dc38887ed155e)))))) (q (q (q (q (q (w 0x29636882270486 0xb063f6806b0581 0xdb44da8055167d 0x1c5c557802d10a2) (w 0x99405282c1044e 0x1fb45208aaf005a 0xe4c1f088770e22 0x15612186d1044e)) (q (w 0x1eec04d8b030d35 0x15411587f100d6 0x29602a84a280d7 0x1ee368826500f5) (w 0x29403d8aaf0dad 0xec4035865b015e 0x1b7c3dd867d10d6 0x25c402a82430456))) (q (q (w 0x180c25e405580aa 0x1f044f9849500d7 0x177c22e821708a2 0x24442868531101e) (w 0x1aa03dc227042a 0x1202035c22713e6 0x1f0403d84950b12 0x177c43f821708a2)) (q (w 0xcdc2868531101e 0xaf411382151222 0x26ca03dc45d019e 0x76415e807b0512) (w 0x21fc2e3867b0902 0xcdc286858d101e 0x33c11382151222 0x22c4035407b88ba)))) (q (q (q (w 0x1de439786c700f6 0x11e4116850d0a62 0x1e3c22e8227042a 0x6042bb407b8e32) (w 0x85423c822d00f6 0x24041d0407b8e32 0x24da052c7630592 0x1bfc06e81dd055e)) (q (w 0x2b5c3728803082a 0x19ec3e18167083e 0x11241ef87750d86 0x33e286858d0f32) (w 0x1541c988cb0149 0x29616a8aeb0f36 0x13cc3b180550f35 0x164a10bc2270e2e))) (q (q (w 0x237c52d422d8076 0x22cc46f4243941e 0x82144cb6d0772 0xb06059802180ba) (w 0xf42164c2e3100d 0xd7e0ae82e3912a 0x2e0c3274393860e 0x5740b381650f26)) (q (w 0x1a4a1ccc6e50eee 0x8841d0c717012a 0xe64223879b13f6 0x17410b80c90b06) (w 0xafc2354399839a 0xe6401d88c487c3 0x11ae0f081c2882b 0x1bfa24ac1cd022d))))) (q (q (q (q (w 0x74c251c1dd149e 0x1741cc821709ae 0x12f638b879b042a 0x4ac23485570bc5) (w 0xd761b9835c8257 0x1e6c234c05d11e5 0x14ae02e88368a47 0x46c09884690e2d)) (q (w 0x128c1cc41318732 0xdec2a8446983a6 0x15740e984690f32 0x1d4c0e6821700ba) (w 0xbcc50444a382ba 0x1e6c0ae849485e7 0xbac46144958e2e 0x179c10e821f08d2))) (q (q (w 0x111c2ae867b08ba 0x85c361878d0192 0x1d0427883fb039a 0x1743cd879302ba) (w 0x106a234c4a3092a 0x28640ac837b0226 0x1d4c1cc846904e6 0x269448a41138946)) (q (w 0x1ddc4f6875282b3 0x145c13888da88d3 0x1d4c3bb846906c2 0x20418441138226) (w 0x1ea41658a1904e2 0x20608987530eee 0xf4c1bd84bd0f31 0x13c40408753039a)))) (q (q (q (w 0x230430c88ae8103 0x2043c686dd109e 0x1d4c10b87770756 0x44c3c9805d0f36) (w 0x2943a04081879e 0xf7c3c6882d019e 0x1743cd81cd042e 0x2041bd81130f26)) (q (w 0x13cc3b184f10ea6 0x2041bd8799097a 0x12f2040c1cd0ea6 0x2682052c799039a) (w 0xe6c48082d905ce 0x9841868315053e 0x1c4231835b04ce 0x1d8c3bb87750d86))) (q (q (w 0x18ac40985710b62 0x17410b86dd0b72 0x1bfc10a8518819f 0x85c0648583019e) (w 0x1743cd8081039a 0x33c01f8740819f 0xdb4052838d0ce6 0x13bc12887170732)) (q (w 0xd2448e40cf91f2 0xf3c1e9829104ba 0x1c5c0e68217042a 0x1743cd877711b2) (w 0x13c40528793019e 0x13c420a8222814b 0x116427782b0819f 0x123420682ff05f6))))))) (q (q (q (q (q (q (w 0x27448041138916 0x16144278505045a 0x116c2378809047a 0x56c07a86ff0226) (w 0x86c02e81cd042e 0x13c434987170f36 0x1e6c0988399014a 0x57408b879a8263)) (q (w 0x13c438b81cd0262 0xbc15d812a8263 0x206c476839b027a 0x2aa095c9fb0b06) (w 0x278c12b80318062 0x534291812b0756 0x5ec0bb877708f2 0x11240e6815d0732))) (q (q (w 0x13c409880cf0e2e 0x1d8c052805d0f36 0x145c08840ab89de 0x11c4089815a8223) (w 0xd1c1838b17025e 0x278c1e883cf04ae 0x2941cc87770222 0x2960558131019e)) (q (w 0x76c3cc8b210ce5 0x21a2055c1d303ba 0x8b426b809b082a 0x1741cc81cd042e) (w 0xfc4a340ab8156 0xd341cc80ab0dfe 0x20605283df0102 0x2963bb8a3f116d)))) (q (q (q (w 0x5cc56b80ef0c9d 0x85c3bb867b11d6 0x19ca067c2e70102 0x1ddc1b6892d0316) (w 0x19ca077c1cd042e 0x23644968799107e 0x2043c282170eee 0x12c102411386da)) (q (w 0x1dd438b8869033e 0x1742868531039a 0x12e34982170156 0x111c07782510149) (w 0x73410b87990192 0xf4428b815d00ba 0xe2405284468157 0x85c28b815d0156))) (q (q (w 0x2ae1e8805d039a 0x29446088e70095 0x32412883bf0c2e 0xeac05587930226) (w 0x1e6c02e821707a2 0x1e3408b86e68097 0x179c32780cf02e6 0x1e4c08980c90602)) (q (w 0x1e6c02e81cd042e 0x249c1d040a58096 0x3240f58583055e 0x2db449687990ce6) (w 0x12c3d480a505fe 0x1740e682170eee 0x97c1b4404b8f36 0x1d0442d82db0ea6))))) (q (q (q (q (w 0x2043c282e705f6 0x1743b585a90096 0x29602583d3042e 0x1e343ac845d1155) (w 0x157438b81d309e2 0x12c3cd81cd022e 0x2943c980c90bce 0x12e10b805d0102)) (q (w 0xe64025817311f9 0x1f12025c0a50f26 0x22fc5ca408180ba 0x19d454f87ce814b) (w 0x33e274804a8157 0xab4414866d0156 0xdec33588d306da 0x9da055c6630da2))) (q (q (w 0x197c01b803f15fa 0x14342b0866309da 0xdec33a86770a1e 0x18bc4aa40ef8da2) (w 0x1b4428a862b0ba6 0xdd43358663106a 0x109a089c37b0cea 0x140422881a70272)) (q (w 0x181c30b85df09a6 0x1f2c064862b065e 0x12b428786290536 0x195c364867708b6) (w 0xf6433a82b50cc2 0x53c162412b8cda 0x37414183ed02ba 0x2554227811b027a)))) (q (q (q (w 0x177c1358687080a 0x12bc14e85e70ba6 0x44c064862b0962 0x19c428a84210f9e) (w 0x3bc02583d90256 0xdb41a686690cda 0xad41bd867506f2 0x198c41a86d111a6)) (q (w 0x3be33783750cd6 0x3bc41482c713d9 0x234c3318375106a 0x24a433b41138cd6) (w 0x44c338885d07ae 0x1b441bd862b0bbe 0x20a414e82730cde 0x198c1ba883501de))) (q (q (w 0x103a077c05d0cd6 0x2ac3384113851a 0x3bc15688290226 0x234c1bd8663106a) (w 0x199a055c3750cd6 0x1f3c02a80ef89de 0x19d40258677095a 0xdec336836d09d2)) (q (w 0xa3423789408227 0xdec0898671112e 0x44e1ba866b11a6 0x134a095c66b13d9) (w 0x15402584ad123e 0x19dc33381330a1e 0x250c20f812b11be 0x19ac469837906da)))))) (q (q (q (q (q (w 0x4be089837b0cea 0x17ea098c2210ff9 0x10b428f83110a92 0x2b52099c4ad0286) (w 0x69c099829b075a 0x17dc33486610cae 0x10ac08385150ae2 0x10b42b481a08267)) (q (w 0x140c28083ad08ce 0x19a433086570266 0x17dc0648617095a 0x10ac08385150ae2) (w 0x32430384d301de 0xdb402584ad0c52 0x112433588d3056a 0x19d428a811307f6))) (q (q (w 0x13a4097867106f6 0x13c432f40ef8cee 0x199a077c0ef044e 0x197c279867700aa) (w 0x97c2d34113844e 0x181c269841f0826 0x12b428782a10192 0x12c1ef86770cce)) (q (w 0x19d41b684ed09e6 0x2ac077866f06f6 0x116c243412f8226 0x2444280841f0ce2) (w 0x12a099c66b09a6 0x4cc256813989d6 0xdec33a837506da 0x44c06486170c0e)))) (q (q (q (w 0x197c10a80ef0cde 0x4ce02e8677025e 0x18ac12f88131229 0x11e428a82ef0fb2) (w 0x62e10d87fc82b7 0x28fc2d186550096 0x19ac44b812b0756 0xdec33a837506f2)) (q (w 0x4cc097865f0226 0x177c1db412b8cee 0x18c4287862b02b6 0x11743df8655060a) (w 0x19dc287812b0ce2 0x197c09986670542 0x19d41bc866b025e 0x2ac077866f06f6))) (q (q (w 0x12b4488412b8226 0x6a425b8ad8825f 0x1f143e782eb0bce 0x195c22e87c30192) (w 0xad41b686690cc2 0x2ac337866b11a6 0x19d4210851501de 0x19dc095866d06f6)) (q (w 0x140a099c1130ce2 0x6142138215065e 0x17dc26982190936 0x15c43e586070c2e) (w 0x19dc28784ad0192 0x198432b804b07b2 0x89c33a866d056a 0x13ac01589ec82b7))))) (q (q (q (q (w 0x4cc32f815b05aa 0x3bc33780ab0256 0xdb41bd866b11a6 0xf64150898c82b7) (w 0x12c333862b08b6 0x13b427981130d92 0x19dc287866f0cda 0x4ac05583790cea)) (q (w 0x19ac1ba8133112e 0x2ae1bd80ef02b6 0x12b4077c4ed0095 0x594318412b8cea) (w 0x28fc4ca83688267 0x140c22d82210caa 0x2ac33583ab09fe 0x185c1e786770a1e))) (q (q (w 0x143c09580ab0192 0x4ae08986770cea 0x85428183ab13d9 0x197c33a850f0cd6) (w 0x89c33a850f0e5a 0x4ae09586770cbe 0x56e54c831d06c9 0x1b244a984e90f55)) (q (w 0x56c275802b05f6 0x19dc09584ad0096 0x61633580ab0cea 0x9d40c28a250cb1) (w 0x12c0ad84eb0056 0x2ac335812b095a 0xf3a095c6750cee 0x29c4e1415b8156)))) (q (q (q (w 0x2ac335815b0b6e 0x2ac40340a78256 0x2ac1e940a7814e 0x1541d881308257) (w 0x68648d8914830b 0xeac1de81310ca9 0x19ac44b867513da 0x19dc02a804b0256)) (q (w 0x4c44c3815a8263 0x4c605580a70cd6 0x4c4333831b06c9 0x2ac335812b112e) (w 0x13ac0d086668263 0x13a428786630cde 0x19d41b1825f0226 0x225c0988997063a))) (q (q (w 0x29c50c812b05ce 0x29e055866b0cee 0x2ac0a38aad0cb1 0x4ae02e85068227) (w 0x4c610a8637055d 0x80a0a3c8a713d1 0x15cc2988a65162a 0x295c025415b8312)) (q (w 0x6a604986588343 0x73641b82371065 0x624532814f0405 0x6600c8028829f) (w 0x2e1a10bc2fb0591 0x13dc3e542198bee 0x18ac2ef844f1246 0x88e02e82a100aa)))))))) (q (q (q (q (q (q (q (w 0x26ba071c38d01c5 0x3242bb85870c2e 0x9b4440422d80ba 0x8e43e2414b8296) (w 0x179c21582eb090a 0x77a064c05d0192 0x8ec0f281e913aa 0x8f62cc89f300ba)) (q (w 0x1112133c0550e35 0x174444426b80ba 0x1f2a138c16704db 0x9d602e8313095a) (w 0x1741d784650fcd 0xa6e0bb8adc8507 0x12a14ec3230095 0x124c1ef42b18952))) (q (q (w 0xb16250804a8577 0x8ea120c05d0481 0x124c195423b80ba 0xb2602e84d8858f) (w 0x1352165c05d09a5 0x17424142d980ba 0xbae02e847e85b7 0x1402182c05d0901)) (q (w 0x174281430d80ba 0xc5624984f48623 0x12a0ccc1990095 0x66c025431b8986) (w 0xc7602e84848337 0x23c2191c05d1021 0x174353432b8926 0xca6194804a865f)))) (q (q (q (w 0x1ad21a3c7b70095 0x17435e434980ba 0xd864ce804a869b 0x1ae21b1c05d0f3d) (w 0x124c4c3439980ba 0xe8624987dc8737 0x1552148c4930521 0x284402543b780ba)) (q (w 0x6b624981ac87af 0xe3a1efc49314d5 0x124c4a2438f8926 0x9fe02e827e87db) (w 0x1f32202c49311ed 0x124c572440d80ba 0x105602e8576881f 0x1132213c05d0b4d))) (q (q (w 0x17419a442d80ba 0x111602e8882866b 0x20e2223c05d0fbd 0x124c070444d80ba) (w 0xae602e82b881c3 0x112a234c4931119 0x17418b444b80ba 0x11c624985cc862f)) (q (w 0x9f202dc49300b5 0xac025427d8926 0x8c602e82308057 0x131a23fca030095) (w 0x124c30444818926 0x121624988848907 0x233a243c05d0a85 0x1742d2448b80ba))))) (q (q (q (q (w 0x128602e87f4892b 0x1042251c05d097d 0x174096441180ba 0x118e02e8462825b) (w 0x12a254c4930e65 0x124c50b44af9276 0x12de02e859a8963 0x15e225ec05d0abd)) (q (w 0x65402544bf80ba 0x130e2498990832b 0x67a263c05d0c35 0x1742d0419f80ba) (w 0x135602e896e89a7 0x257226bc05d11dd 0x17429c44d980ba 0x13ae02e88bc89d3))) (q (q (w 0x1fda193c3270095 0x1744c244ed8926 0xe8e24983a289eb 0x1276249805d0939) (w 0x273a27bc4930e91 0x1744e944938926 0x1406445804a89ff 0xa8a199c05d0665)) (q (w 0x17440c42a380ba 0x1ae02e806a8a07 0x75a282cad10095 0x1740ef41d780ba) (w 0x4c602e813083bf 0x12a02ec05d0399 0x1e8c483404b8296 0x7364d38b728297)))) (q (q (q (w 0x1c0a283c7e90e29 0x51a286c6f300aa 0x20340a3c0550762 0x171435486ad15d2) (w 0x26c01d803f09e2 0x14560ee88928a1f 0x1a7a28bc1db10c9 0x10b44b145238a96)) (q (w 0x23a2216c3b10436 0xf6459e4535903a 0x115c09a45399092 0x1b6209ac20b0292) (w 0x526374827700aa 0x82e11382670e15 0x1c42133c93d0b05 0x2b0222bc71304fe))) (q (q (w 0x10c4182453d8842 0x1ef4375443185b6 0x135a2a1c7130e22 0xce431445498312) (w 0x14322aac7010e06 0xdf419c450d89e6 0x1c0453d836d0c52 0x1bba2abc37b0e06)) (q (w 0x3c01f830f04c2 0x258c34f8277024e 0x1a7437a809d0642 0x19fc375821b0df6) (w 0x236415a84ef09e6 0xd6c04c85310dee 0x242c2da8a1f0de6 0x1c0c53d836d08c6)))))) (q (q (q (q (q (w 0xa1a007c557002a 0x175c37c899901d6 0x150417f892b0a9a 0x5ac0f186fd0a3e) (w 0x5740b9816f02ca 0x2bc31c8623124e 0x1bd41dc84ef05f2 0x160c33f86f70d3a)) (q (w 0x132c2ac85d1127a 0x1bcc1d88424824f 0xe3432e806f024e 0x1bdc00788d90706) (w 0x155c00a87030cfe 0x2c1c37e400f94f6 0xc341d583b313c6 0xe1411081e50afe))) (q (q (w 0x1bdc376869d0672 0xb2c08386170cfe 0x5457a893d0c0e 0x3c38086290aae) (w 0x3e1b68a7b0e06 0x14dc1cb83ad049d 0x4c02680770546 0xc4c50f8a210be6)) (q (w 0x1e4376869d0dea 0x24b415a837d002a 0x17dc48585bf0b6a 0x28fc28886ef0ab2) (w 0xb2c21587cf0716 0x24f4303870315ea 0x202c37e836d14f6 0xe3438086f7001e)))) (q (q (q (w 0x1bc04b86f280df 0xf4377406f801e 0x1b451688ff138e 0x16fc1ac835b0026) (w 0x5448583130b6a 0x1a7437a832d06ea 0x1bcc32e8a7b06da 0x4e007806f012e)) (q (w 0xedc13689f70df1 0x9dc0b48471002a 0xb9c01d801b003a 0x278c37e82f90c72) (w 0xf4400988350dde 0x1bdc04b86f3145a 0x4e1b6800f14f6 0x4c3d48b790aa9))) (q (q (w 0x29ec1b686f700de 0x1ea44f8400f801e 0x33c19040138dee 0x57411d406d8e06) (w 0xb4c49e80470b06 0x29ec3d48085010e 0x11e0e986f716e6 0x11c52485db16e5)) (q (w 0x2bc32e86f7039a 0x2c431c87030442 0x9c022406f8cfe 0x88402383d300de) (w 0x18e4057865d0e06 0x25da023c67f0162 0x2c431c8027008a 0x1be33f80af0cba))))) (q (q (q (q (w 0x14c43678a4700d9 0x29240078099006a 0x73453d802500de 0x197437b80b10c72) (w 0x222012c67f015e 0x1974019869f00a6 0x19fc0588639015e 0x1a7a012c025008e)) (q (w 0x94023c0930066 0x5cc33d8b3080db 0xf4437e800f05ce 0x29ec37b880b079e) (w 0x1b431c80250e06 0x201414a808a80df 0x9437b8a3f0716 0x134c37c407780de))) (q (q (w 0xb9c0d080150e02 0x1bf4007837d071a 0x202c1e783d10df6 0x1bac0b28215028a) (w 0x1c0c37b80a9012a 0x1b431c803b0d9e 0x1a7c00d801d0dde 0x196012807700ca)) (q (w 0x20d40378805147d 0x9403b80670dee 0x1bdc4d0406580ca 0x16a406787d280cf) (w 0x1be379806d9216 0xb9c0078a7b012e 0x19a03bc02505fa 0x1de01280771206)))) (q (q (q (w 0x1c0c2e380ef0dd5 0x2cdc4d586fc810b 0x2140ae823713ce 0x1bb434e86f50672) (w 0x1c04032870314f6 0xe2449e85830c2e 0x28fc3d48281052e 0x29ec37b80770756)) (q (w 0x18e203bc00f004a 0x197403b80858166 0xa443ff407780ca 0x1bdc5aa8084810f) (w 0x1dc032865d004a 0xce410a886e804b 0x1b4449e8583004a 0x254375870305aa))) (q (q (w 0x1de00780ce80cb 0x52042c00f0271 0x1bf457084371506 0xb9c17783d11342) (w 0x242c2d487d305ba 0x1dc53d86fb0542 0x11c31c86f70de6 0x19604280650dde)) (q (w 0x1f4c25e83470df1 0x4c00a84250dde 0x1bcc37e890b0b52 0xa2c44b82f70526) (w 0x28fc1dd83bd05ce 0x1bdc1e783d30756 0x4e023863914f6 0x1444173813900dd))))))) (q (w 0x24b41c583bf00ce 0x1bdc009800f00ca 0x29ec036401394f6 0x4c5bc82e7144e) (w 0x11e37b81390de6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(4,1026919682631073927),(5,1026919682631073939),(6,80274013601808),(7,119309226369078),(9,136351656943670),(10,14362787926),(12,900829338156531849),(16,30789479956497),(17,2028404386284037923462673126735878),(18,12214255649),(21,995415378846400626),(22,14362820694),(24,7859231813089889591440),(34,14027128969),(35,977381185234550838),(37,616566985868173859837609050226),(42,8389353535),(45,950361788238839923),(46,2287662003359341396001),(48,85772108693537),(49,101167352111273),(53,20771621605576233810990787261303758882),(61,74962034730071763123576887),(64,544992735422562360),(65,11342594182),(67,9187505488183680016499),(72,65288783417697960520188038),(76,3539006),(82,11142914363603156426799),(83,132505580797976),(85,119311441264664),(86,837755302798901281),(95,11208376454),(96,11476811910),(97,12013682822),(98,15234908294),(99,14905419600110310195234),(100,36574175403863393710882849),(101,11611029638),(102,12147900550),(103,1925234),(104,69520097640890996618215539),(106,136351858401432),(109,136904499765393),(112,72544035224150439612629048),(113,1121521666238914705),(117,10846928735012546469894),(118,10847144907794660253719),(119,1532018),(120,37783101309053563100700689),(124,12766200861180407283804),(125,1035923583082487942),(126,8486322025807343861928),(133,14429921343),(134,8597218666330316988586),(135,75264524660125465249964237),(136,1085492869354356893),(137,14429650968),(138,900821639964467334),(139,68723436552224),(140,16711606425),(148,247605539200129040543652315146),(149,9150404799259163983904),(150,32342566113845914806902846),(151,37783396492999086156791868),(152,940931153109909574209830871072),(153,684626311486234648),(154,1941675),(156,1794162),(157,702645112874147868),(160,235851418918986),(163,563008783400951837),(164,14631157806),(165,11142617126028152651814),(167,6369444173129812637842476311650351),(172,3948013103325702045758),(173,1072109273214080734491128037431),(177,13577348635934796931113),(186,2271877479334687806636249575604240),(194,563016481593057309),(195,93694961032858202682998803),(197,37783396492987538264776733),(198,1116992773615460380),(199,282280554095039643588122443794),(200,2312442300355490579888528234397714),(201,101167352160403),(202,136901480063090),(203,968376736504209471),(204,102816619585650),(205,100617327632498),(206,11806479219253095694365),(207,3959767069),(208,1058472919313989746),(209,1121528812863561843),(212,86321864425496),(213,126034796609696959604080660),(214,837770147146121331),(215,1062978720112451754),(217,118759403757704),(230,125359023661201),(235,11053877419088275192193349978912437587221630205986),(239,7708226811039945284971416212938800),(243,11806461172968749006865),(251,1121523315305160857),(252,136904567079064),(254,37783101309046415067316241),(257,1414163272303001642),(258,172627352576050),(259,1121528813669032093),(260,172627285393450),(261,14631256127),(267,16174932144),(268,4694475664285441633123424192337446827991564322),(273,37783175096033157212422223),(274,4746653366473757432139193024839814),(278,37783175028475312564830267),(279,14362001441),(280,56628540203050),(285,1441185969646010416),(286,2329668621640077112017333238393589183991879522461111713826),(287,64473683330875471024555292341729280034),(288,1441185969377509408),(289,132506453762201),(297,508940846780121105),(305,32438814482449),(307,2629694),(309,11806425148020893351983),(310,508963937866727472),(311,96722699293977305908994104),(312,508963937866727471),(314,37783396492990838746046526),(315,11677450286),(317,11806461176816637050897),(318,69521278376644494291419251),(319,4243233078742872473638),(321,4612208498112677388350),(322,101167352111261),(324,136905372762331),(326,1117025214175879373),(327,1080992019110355112),(328,136903225057395),(332,571997215260455925765106925736),(333,1085496714558021798),(334,120410953375858),(335,2028466290842674116885172300431366),(340,113260167282749),(341,9187564042676088807631),(343,1441220604195176480),(344,1099002567986659442),(345,596757829582484924594896044208),(347,1630361895557537869),(348,2329664114094884505091516547099688827202001722914122252317),(349,15705333875),(352,30789479899153),(353,108202661326189092844003375),(354,16443531378),(355,981901281160478835),(356,1693419987324829752),(357,1693419988130267224),(358,1085496168627437740),(359,112712559599764),(363,1504246261309063238),(364,1693419988130267192),(365,1657386792527724592),(366,183623744045126),(367,8855274888140710928435),(368,1121528813870244013),(369,16174940336),(373,1657386792527921232),(377,129206509478086),(380,125359091253393),(386,1657386792527921200),(390,1711436585663037500),(392,1711436585662906428),(394,128657491705971),(395,1927641249855528992),(396,819738704729284624),(397,136905641074802),(398,1657386792259289136),(401,1441184870067208224),(402,1035948325248549011),(403,8634044614227690414194),(404,1121528813870293106),(405,1121523865061326963),(407,4464503913093844582425),(408,921139219441970303187357696050),(409,1393961290351289868872409633420785229786054690),(410,931043344219167655751412285492),(412,136351656902713),(414,3948013102774603874351),(415,8486470661088258408595),(417,8892375604000712237256),(418,62126433886240),(420,4612208486017445355549),(422,544999332492329016),(423,1860045476083662927),(425,132506990542897),(426,916113412467674390415538610231),(427,35063091988392191936053318),(428,1540279456911474758),(430,12618117929805699014681),(431,16174940209),(432,101167351881842),(433,4464634531228745654297),(443,1121521666105204940),(451,1121521666105114777),(455,1121523865396904051),(456,1117010369292337304),(457,16174424113),(458,56628540211247),(459,1558296054712647754),(460,940939013525403965817992208413),(461,75264524642111067210317939),(462,1121528812863414441),(463,190221619183690),(464,1040433780785995891),(465,8634116658627051675711),(466,9187577558973267247304),(467,1116992772810154000),(468,8670996654669971448011),(475,34760417753075723381891134),(481,100953940049995807582715983),(482,13577348635934461648913),(483,14497161361),(484,3383355),(490,14765719633),(491,132505044328562),(493,194620672491619),(494,194621209395299),(495,8486340044054076735603),(496,2515288693821595278891962281033762),(497,15705358563),(498,15235145874),(499,136355079839911),(502,14832787571),(508,16711983320),(514,648584874647511056),(517,71335294376443485124878506),(518,32438814507037),(519,9150395803062139527283),(520,7870367244415686439280907911430161),(522,4027015218),(523,111229809129352856005836879),(524,114852565094406981922807837),(526,8523413693231168536710),(530,517964540790104126),(531,409871001766641726),(534,940939013525403961419945697309),(535,277330306866150144393750110242),(536,61146921975065661993044060364001869858),(537,15053083657681976754216),(539,132506856513737),(540,1085497268072366249),(541,981863889644036125),(542,1121530463137489065),(544,1121528812863619241),(545,9187564043223428407462),(546,1441182670238515217),(547,931005871798895159290219675704),(549,1032479775976032704315389599826),(550,63225945612343),(555,579425458482892557694504747046),(560,37783396492986989851140125),(564,569508639911113083534869594227),(565,93696215411453014768295958),(566,13429788193594314154028),(568,119861196939379),(569,9187564032779745624237),(570,1085496168627806416),(571,131957301846188),(575,118761685409906),(576,75264487744115471537471603),(577,1117005965138223182),(578,837770147146031219),(579,1950159247186976800),(581,8782530966338483356790589680271378),(583,1121528812326477993),(585,837770147750010995),(586,91282533493061179851276335),(590,579425459663488706752232800306),(592,1441184320109936669),(593,96723215973965194959642656),(594,119311441690744),(595,1080947483117223969),(596,7505070978810781986970028349177906),(599,1121528813869965426),(600,981904029939548275),(601,102816619577519),(602,3800425643785434152982),(603,522480784197009458),(606,4169428079254035742737),(607,11806997156850347401248),(608,10884029392041627942946),(609,7505085835300621971024521898885170),(610,69519876230419213707763783),(611,8855220860884745682976),(612,11806479223655571611689),(618,1657386792527716369),(619,58827831918639),(620,14020088509751939129436),(625,1121523865061097589),(627,1121530463204606105),(628,4464634531777159290905),(629,36574286205931623916429337),(630,75264524642111067210186867),(634,58827899101231),(635,1666451723256750181),(638,74959156763271189135605788),(639,7708107968795989421022639668297784),(640,9187564043226381426802),(641,37782879745444551734984751),(642,100616455217266),(643,1080966175620202557),(644,132498466873425),(645,102814807425057),(646,102816551526454),(647,1532079),(648,125359091212441),(649,132505177915408),(650,309521584070553913464782585885),(651,279256165937053721),(652,96722588789153246166351904),(653,14351864145614343323654),(654,792356587398716327545924870176),(655,14315123789751604543522),(656,963869287847886934),(657,9798991926),(658,15089733908562725388294),(659,15089887040847405711394),(660,563012079788089376),(661,4027015210),(662,113261375807632),(663,12654984380961251581974),(664,3547451),(665,563012079787966481),(666,37782326473739374294351901),(668,4243237584543737692202),(669,12281389095),(670,108203325485551235583762470),(671,3318049),(672,14499591230488700059682),(673,7261682063565781206096727329161263),(674,14794739135668052885538),(675,14499591248083033849922),(676,517972784979566639),(677,12282118278),(678,3186983),(680,1121528813870317752),(681,3350823),(684,3440702),(685,827016490278295077665666449487),(688,3547439),(689,9187564044322335940742),(690,1396182408629731366),(691,98967590600828),(693,3383607),(695,3449143),(697,3547447),(698,3383611),(701,810742502202146832),(702,66524144861216),(703,14020088512500852293692),(704,9798991939),(709,9187564045424129581225),(710,3547457),(711,126453636186214),(712,16174678161),(714,131951194325104),(715,85771705958428),(718,544997681010171936),(719,108202698242195238399959087),(724,3514703),(725,927808051544481870),(726,3383639),(728,3449175),(730,3514711),(731,69521647338553068435914952),(732,3416411),(734,190770569625670),(735,3514715),(737,136349240836216),(738,128652659441770),(739,1441220604195176496),(743,101167351095335),(744,3449191),(745,3481959),(749,121510330310792),(750,3416427),(751,3481963),(752,277331515939561726010775109666),(754,11585118287070851620893),(756,1558308699163549783),(757,508940846511808544),(758,9150666051479267328134),(759,1085494518957400233),(760,616566985831280373339457708232),(761,13651153631026661179442),(762,2580783),(763,3449203),(768,13208332681419566997542),(770,75264524655623515695136942),(773,1085463729074913426),(774,1035928531555958918),(775,37783396492986988307603485),(776,59822521210098784730594229708680224808),(777,9187564045425673273551),(778,122408203798455938494070850),(783,8855491110951476633678),(785,562984041503260701),(787,9150404814659709632569),(788,4612231017210124419128),(790,810742502202245148),(794,1116994972370288697),(800,16711803081),(812,83572682702872),(818,1053928081825964123),(828,136349979033720),(829,4612194984014522073136),(844,279253966913945622),(847,100065357119542),(849,102264380375098),(852,113259496652878),(853,1116994974383554617),(854,12550455386),(855,1035947225669755014),(856,119856566419546),(866,37783396497502685851615294),(870,14430126215),(872,639039),(874,8670807469944476508218),(877,34088618950688),(888,481939041164967978),(900,9150548933144977547322),(933,3948044625223417815087),(934,481918149437308975),(935,63225878470698),(938,235303877877822),(943,702640715096104976),(976,7383589410300383433029353218596896),(978,196819561537603),(979,196819561537571),(982,131953945788528),(983,111829881506892948957519927),(984,3449209),(985,3088705),(986,37783174879837282938126358),(988,1026919682966642856),(989,12215238702),(992,68723436568618),(995,136349642858551),(996,113648177610738079072419930),(999,4464634545523806371902),(1000,103367400792108542871592982),(1002,199027308986435),(1003,2373311824781095194888908734529546),(1005,13651113095330943262770),(1008,11142297321521979711530),(1009,37783101309046964621803567),(1010,1441214006924009504),(1013,12282380327),(1015,9150639005135377129515),(1016,12483674175),(1017,12483674158),(1020,8855491099955487432747),(1021,132506722082992),(1022,4612231017210392854588),(1024,2629947),(1025,1044962122311065775),(1027,16175005903),(1029,132506453254297),(1030,9798991996),(1031,233104854622267),(1033,3481935),(1034,16175005897),(1035,4612194984015730008106),(1037,3383643),(1039,3416379),(1040,8855274904080005603375),(1041,12618036865013211848726),(1042,102265118572602),(1043,1053921485226065969),(1044,1040449725382910154),(1045,136905573474361),(1047,3481903),(1048,1053941280395296874),(1053,954875284611547270),(1054,1441185969645944864),(1056,126456119541907),(1057,125358822776989),(1058,9187433411894454108214),(1059,1053944575707963435),(1060,3473470),(1061,13577366650333239574575),(1063,3416445),(1065,1896072624640409638),(1066,3506223),(1067,7711302034893602357310),(1068,8412670175095660544198),(1069,1504258906229702735),(1071,8486484121853924925523),(1072,1117024661197946937),(1073,12483526717),(1074,34088887451680),(1075,1035930179346415677),(1078,13208413754460270542886),(1079,1441185969646010400),(1080,118759336648840),(1081,116560246309013),(1082,118761685950611),(1084,16711983288),(1085,102816686727343),(1086,8892357585203552157872),(1087,3481969),(1088,75264524642111064458494120),(1091,833263249520951440),(1095,8560329705974331482318),(1096,11806479223651947700256),(1099,132506453704913),(1100,9731293230),(1101,113811936198672),(1102,102259816349712),(1103,3416435),(1104,3407934),(1106,13208332681418425950255),(1108,15503655095),(1110,13651108582383788974135),(1112,1414193508939948087),(1116,132505916866767),(1117,1121523865866567864),(1119,131951059410991),(1120,14020088508102268911676),(1123,1035946125889749126),(1124,13577366650333239574576),(1126,1026942225639629000),(1128,1116960881000185888),(1129,125358889951436),(1130,119860928921756),(1131,136904500183244),(1132,136904500256972),(1134,9150670557278186627245),(1135,125359158419656),(1137,2535600816101810032318700660940834),(1138,136903694032953),(1140,1414199006430904349),(1146,34088887451696),(1148,1769677),(1149,136353804820632),(1151,1558308699096408138),(1153,1802441),(1154,3039294),(1156,517967838720802866),(1157,3506238),(1158,1932092074401251350),(1159,657604719426150425),(1160,4612208498113751007292),(1161,522480785270915134),(1163,2312442300355490579888528234397719),(1164,34088887386144),(1168,136903694909585),(1170,16711868626),(1171,11806479191216153165853),(1172,13356005721448725102666),(1173,1121528813870252208),(1174,125358889861273),(1175,132505110650929),(1176,1657386792259289135),(1177,11806479219253901197359),(1178,1657386792259280913),(1180,1035925232752582790),(1182,3383358),(1183,1504264403250888721),(1187,8523413693231168676015),(1188,1769565),(1189,136905573720217),(1190,13577348635934797389872),(1191,8486466158589753508040),(1192,8855491099951259574315),(1194,13208413754460270772294),(1195,1121523315976364201),(1196,100617461899411),(1199,1121530463808970968),(1200,8671005660219488985293),(1201,172627352576042),(1203,247606446115881703097323814922),(1204,1360149213027319846),(1205,7302553858654636807934968194465862),(1206,1121530461929537689),(1209,614091105900292572028834799814),(1210,1504261105521393743),(1211,1745104),(1212,886401642377635721902182555727),(1213,927827290380279867),(1214,32438747373585),(1215,1020135437826175645975656529945),(1216,1769553),(1217,11806425144171730042905),(1221,981868287690743863),(1223,15089999657227509891106),(1225,8634112156672665083962),(1228,8634112154473641828406),(1229,972892429752672403),(1231,91277847448039477437923375),(1232,125358285848733),(1233,235850546364486),(1234,2744382),(1236,596758433233301074223443673120),(1238,127000640020519),(1240,119859250954375),(1243,75264524655623515829674192),(1244,11745247248),(1245,12281389107),(1246,117112149581960),(1247,7505070978808051422927532427984912),(1248,101167351873670),(1252,1932092624492707862),(1253,114852565094406983399596124),(1254,1666466560019808338),(1256,136903694934161),(1259,69823804979453883109982376),(1261,1117019159747502185),(1262,127008090284167),(1264,12349530259),(1265,132506453770452),(1266,8486479672687237652682),(1268,1558304301117038671),(1270,132506453770455),(1275,127006881923177),(1277,1441220604195110944),(1280,797232803033186448),(1282,1085496168627699915),(1283,9187564043225576104141),(1287,16174882969),(1290,13355924648406880313355),(1292,127008090284239),(1293,11437499272096421175318),(1295,12618090910408166268950),(1296,12618090910408166268998),(1297,309521584070535899066608844832),(1299,1121521666105155791),(1300,132505044336711),(1301,12349530258),(1303,14430027929),(1304,1507511),(1305,74962256217145972794523792),(1309,11806479223652149010464),(1311,125359158263965),(1312,8043618171438351753274),(1313,282280555164959807612756787240),(1314,9187564045425740382425),(1316,119861264679068),(1319,127005942538415),(1322,12282282131),(1328,15369437304),(1330,11437499272096421175334),(1334,1040455773099507878),(1337,11806479189566281744401),(1340,1121528813870399654),(1343,12282118289),(1346,1040457423172321486),(1347,121510666248348),(1348,14631379100),(1350,761945),(1351,125358554357905),(1352,1062978720112394410),(1355,1121528814205984944),(1357,8634040080387332194393),(1361,9150422813659485626426),(1362,9150269687976640061527),(1363,136903694680217),(1364,1080981022584717456),(1369,1121528814071316649),(1372,125358755676364),(1376,13208386729564038815782),(1378,684627416702722105),(1379,13208337187767973437478),(1380,119860794867915),(1382,16175112368),(1385,101167352111250),(1392,1026942225639727261),(1395,124806650757288),(1396,12550455324),(1400,14698340486),(1403,136351992299640),(1405,111829881547431942942285874),(1406,91282533141757310917795864),(1408,103367622207080622914215958),(1410,136903225057464),(1414,1121521114201645228),(1416,16711868624),(1420,1035926881885814886),(1424,16711614617),(1427,16711983319),(1430,11806970107764993884208),(1432,100063209406518),(1434,9150688561780017922200),(1436,2434178864865948503441732438204450),(1442,1121530463808970936),(1447,14497210513),(1450,125358822367377),(1451,125354862911633),(1454,238048294428714),(1461,224307486441571),(1462,136905372762332),(1465,125359090770065),(1468,136904500183197),(1469,213862125977699),(1470,16175005841),(1475,4125806661722910743014263376384913609589063714),(1478,16175038609),(1482,1360145915297792047),(1483,1950117466483327023),(1485,487304290122605574901487157182466651111458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec26c834f0c2d 0x1c0c1d582e7019e 0xef442281390de6 0x137425582070dfa) (w 0x2de41e78a3f0526 0x11e00980470dee 0x2de4023800f010d 0xc32009c6f70026)) (q (w 0x126a023c585109e 0x2c400640658372 0x1b618984b680cf 0x624037c2290d31) (w 0x216109844c80ef 0x17fc2ec86110661 0x7540ec85450a4e 0x22e0b08b9a810f))) (q (q (w 0xd2c04681150bb5 0x70407681be8153 0x41e11b814e81db 0x4562bd80b10c59) (w 0x49e32880b10d29 0x2a120a2c211170d 0x76c010416987e6 0x257c0da88808373)) (q (w 0x6d60bc81770aa2 0x7cc0f78b0d0531 0xa8435441c182d2 0x26c35688ff0b8a) (w 0x9860ee886e849f 0x522143c90d1215 0x274351428b89e6 0xa661d885e8852b)))) (q (q (q (w 0x113421284fb096d 0x2282151c1890626 0x14e215ac8c1109e 0x1543bf42d388ba) (w 0x89c38784f30eb6 0x1ce401e860c85ef 0xf6457d822302fe 0x1d6c18985671632)) (q (w 0x35c29085590bee 0x88e07780d301b2 0xfe420789490895 0x104c12f8a2106da) (w 0x34c2b383f507e6 0x88c18980d901ae 0x143c2ac88a10b62 0x35c290875b05ee))) (q (q (w 0x88e07780d301b2 0x88e11184f10edd 0x9ac17fc1d31461 0x1dec252832a861f) (w 0x1ff41fa825b04b2 0x25434583b10442 0x36406985670446 0xbdc077875b01ae)) (q (w 0xc86019883a8447 0x562196c2150efd 0xb9c39c8169098a 0xfdc1fa848905f6) (w 0x34c06c80d70a42 0xf44215885682b3 0x21fc4278583047a 0xebc25c88a1127a))))) (q (q (q (q (w 0x244440783ab066e 0x1dbc0ac8773056a 0x1acc1f48567019e 0xcb43ad82f70e4a) (w 0x56606b80d901a6 0xa120b4c267061d 0x98c47a868b03a6 0x9dc01a864702e6)) (q (w 0x5a619682f702d2 0x59424883070af5 0x35c06980d902ba 0x23d2133c3f707ea) (w 0x1dcc566815d05fe 0x1c3c19682f702d2 0x99c3b941698446 0x3bc387422382ce))) (q (q (w 0xa160ae8acc84cf 0x3640e988790c4d 0xfe2187c0d701a6 0x99a0fcc1f9071a) (w 0x5a40fc877b02b2 0x1bdc196844c82b3 0x2a34225426782d2 0x159c207876f0c52)) (q (w 0xc3c133870f09e2 0x5a40fc877b1142 0x14840ac831305ee 0x1d6c06980d901ae) (w 0x99e133870e82b3 0x142a1a3c37d06c9 0xb1c1a3834f812a 0x9dc111857d0136)))) (q (q (q (w 0xbdc12d82670a1e 0x5a40fc877b0dee 0x88c44c426782b2 0x3bc387832d11ea) (w 0x99c0b4830f05ee 0x28bc00c808e84cf 0x66069825506fa 0x1b6c14281730ee5)) (q (w 0x191c00c866b0166 0x7ec18782f704ce 0x5a40fc80d901a6 0xcb4432401982b2) (w 0x45a0acc2f70e1e 0x159c0978773050a 0x1c3c19684ef0ede 0xbdc06b80d901a6))) (q (q (w 0x6409c8b270ef6 0x5620b4c01909e6 0x6427981b7061e 0x7e6279801882b3) (w 0x21b413280390e71 0x3740b9857b14c2 0x174414281cf0ee6 0x21942ac891903a6)) (q (w 0xfd41f988031632 0xcb40ac86f705ee 0x35c0b485210e1e 0xe60fc80d301b2) (w 0xe413b82231231 0x7e4387832d05ee 0x45404e83208073 0x35c069825501b2)))))) (q (q (q (q (q (w 0xe400c825b04b2 0x24c200cc019012e 0x74c0e44039883e 0x35e0c485f281a7) (w 0x36606783e30561 0x21620acc01904b9 0x6446941698032 0x7e600c88968393)) (q (w 0x24b2111c01911b1 0x644db42558032 0x2e00c800a84b3 0xe6a004c0190011) (w 0x641bb425b8032 0x99e00c89ec84bb 0xe1a142c01913c5 0x6452242c78032))) (q (q (w 0xc3e00c8a2685ef 0x2332190c019151d 0x645b9432d8032 0xdd600c8b7886b7) (w 0xea21bbc01916ad 0x6446f43878032 0xea600c8ae08737 0x2d521d6c019147d)) (q (w 0x6417c43af8032 0xece00c85b685f3 0x2ae21dcc0191015 0x643dc43bb8032) (w 0xf8e00c85f0877b 0x22ea1a1c0190685 0x6430943e98032 0x36e00c80da87e7)))) (q (q (q (w 0x13b2087c019021d 0x6444043f58032 0xfe600c89a087ef 0x90a207c0190a21) (w 0x6414442438032 0x104e00c8b6c8513 0x21f20e6c0190399 0x64088442b8032)) (q (w 0x38e00c80e28223 0x12a225c01911ad 0x64103404b8032 0x118e00c8842840f) (w 0xa1200cc0190369 0x6d612b8251075a 0x2ce2128c07108d5 0xad44328919066e))) (q (q (w 0x1d2c3f942579222 0x1c14113824b048e 0x11ae4d1890a850b 0x8a4248c247048a) (w 0x9144d18854894b 0x129438e44c5848e 0x281c12e8a18894b 0x13b601f84a489a7)) (q (w 0x201a21cc43913ad 0x1c7c1ac84fb86da 0x17743ea845b0872 0x1eec42a88a10b6a) (w 0x91407782bb09da 0x8a422481b70492 0xfc1424439894a 0x982142c4a50872))))) (q (q (q (q (w 0x8544584439842a 0x92412588ac894b 0x1446278870489db 0x148614280cf0e51) (w 0x1484276c90509d9 0xa143948511044e 0x92c2568912850b 0x91414345218492)) (q (w 0x13b438242878492 0x924123839e89db 0x33c27884ec8a6f 0x142422744ed8452) (w 0x204c2ef840305ae 0x9142ac88490ba2 0x1c9c114824b048e 0x14262768729050a))) (q (q (w 0x100c20f82fb0911 0x116c12285590ba2 0x1b4442485df089e 0x1c9c27687290496) (w 0x142438e8247050a 0x177c4948730850b 0x1f4330444f9092 0x14261bd8a1880fb)) (q (w 0x1b4448585bf0a6d 0x113c394453785aa 0xbce17981c8889f 0x92c12384ed089d) (w 0xa1611482850e56 0x1c7409c85370e41 0xc9e0678326889f 0x113c16e82271349)))) (q (q (q (w 0x3bc3828247048a 0x924125890885bb 0x884398444f85ba 0xebc31e44ed90ca) (w 0xdb427680210d06 0x8ac48585b506b2 0x1982276c2450492 0x133c03f872f1296)) (q (w 0x16d4255835909da 0x914143890b1226 0x8ac16e82490496 0x10ba03fc2850dda) (w 0x1b6c2f58081034a 0x19840f5844f1226 0xdb41bd837d0e5e 0x1c7403f871f1432))) (q (q (w 0x924352824b098a 0xfec11582dd049a 0x107c173827080ff 0x257c26e83d30e56) (w 0x1cc4290872f06f6 0x92412589130956 0x1cc20d2c22b05ba 0x1b4c11582718a42)) (q (w 0x252c03e442f85ba 0xa1c2da84ab06b2 0x10bc397890b1226 0x8ac124824b048a) (w 0x1c7c03f82850dda 0x1f616e86d3034a 0x102203fc3871051 0x15640bf85d10fd6))))))) (q (q (q (q (q (q (w 0x8ac1258245089e 0x1bb4369807d0e4e 0x9c416e407d850a 0x26c01d8580834b) (w 0x694113870500fa 0x14441d141a58e5e 0x1bb403e82dd044e 0xfc03e4271850a)) (q (w 0xa1c235871c850f 0x1c141138247048a 0x1e9408080ea870f 0x412582450812) (w 0x603e814d050a 0x4042a9847b0865 0xb5c20480010faa 0x17e440985d30bbe))) (q (q (w 0x91c12283570932 0xb7412682490496 0x127c08087d68003 0x10243d287d508a6) (w 0x16bc2e985df113e 0x92c12382450b66 0xb7412480030e46 0xe394807d029a)) (q (w 0x107c20189a30ba9 0xc1ac836d09ba 0x1c7c27880010956 0x124413881970e4e) (w 0x9241258247048a 0xa1437684cb00fa 0x1c740d2838703fe 0x2bc2504001850e)))) (q (q (q (w 0x1f605984448007 0x1bf43ca84390e29 0x160c28e41018f2e 0xa520cbc22b127a) (w 0x82c3f882270076 0x82e115828b034b 0x82a113c50f0515 0x16f2122c1a510f6)) (q (w 0x1ab42e2824f0542 0x9940d2809b05aa 0x694278803b0da2 0x91c0cc84b2848f) (w 0x8ac0a44199834a 0x5260d2809f0332 0xb5406289470b1d 0x26c122810b0da2))) (q (q (w 0x524105803b034a 0x1d1c02a87568293 0x42c0d2809f0292 0x8a40d2850d048a) (w 0xdbc14f842680ab 0x1ada085c05506e2 0x52605b80bd0c02 0x2620ccc0551215)) (q (w 0x15449e409980aa 0x1542838864834b 0x8a602a88a08417 0x41a115c0550a2d) (w 0xe2c1d641078472 0x1eb4049820a848b 0x15c0e581d3000e 0x92606787f8848f))))) (q (q (q (q (w 0xd413b805d084a 0x1d4412380b10c9a 0x1d840e8834701ba 0x24c02b86910e2a) (w 0x1c04e80590f5a 0xec43cb405780aa 0x2743b08057048f 0x1d8202bc0930d22)) (q (w 0x24c348809d048e 0x27a4067878a848f 0x1d44212890b0b7e 0x1643b0873f068e) (w 0x92e02a8247013a 0x1d8415182490a55 0x15438a821b013a 0x11fa124c05504ee))) (q (q (w 0x9243a8837d045a 0x92c01f87970436 0x1eb438a809d0ec2 0x1bf40498691000e) (w 0x15e02a824700ae 0x141210dc0550849 0x76c03e422d81ea 0x91e4dd841480fb)) (q (w 0x7fc34885070006 0x7fe02a893d0b06 0x1a44124c1db0005 0x24f42c180570ce2) (w 0x15c0ff86708497 0x24c12540578126 0x15e02a80570dfa 0x7fe02a80e704a1)))) (q (q (q (w 0x15e02b809b0e29 0xd32122c245081d 0x914231424b80aa 0x55602a8154848b) (w 0x5420a9c05502a5 0x1540ab415180aa 0x90602a824082af 0x8ea126c0551079)) (q (w 0x1540e1423b80aa 0x93e02a886e8387 0x7120dfc055037d 0x15431141c580aa) (w 0xa1602a892684e3 0xcba143c0550c51 0x154362428b80aa 0xb7602a855885af))) (q (q (w 0x26a2197c0551091 0x430a434d80aa 0xd66000852486af 0x146a1c3c0010a8d) (w 0x4002438b8002 0xe8e02a83b6800b 0x28ea13bc05504ed 0x15451143b780aa)) (q (w 0x9fe02a827e8813 0x1ff2207c0550f9d 0x1540fe442580aa 0x109e02a867a83fb) (w 0x8a217c0551231 0x15407040238002 0xae600082b881c3 0x1462040c0550101)))))) (q (q (q (q (q (w 0x15436d443380aa 0x113e00088e28873 0x9ea229c0010915 0x154208427b80aa) (w 0x11ae02a84b48823 0x1bc223dc0551221 0x1543aa447f80aa 0x4b602a812c8917)) (q (w 0x12f2248c055096d 0x154263449980aa 0x94e02a82528967 0x13a225ac05510c9) (w 0x1540c344b780aa 0x8fe02a823e830f 0x127225ec0550bd5 0x154136449d80aa))) (q (q (w 0x131602a84fe84db 0xcca263c05509f9 0x140a199c00100aa 0x1540eb44cf80aa) (w 0xa0e02a828283af 0x8f202ec05500b9 0x4aa000c00100aa 0x15413a412b80aa)) (q (w 0x52e02a814a847b 0x9aa097c055025d 0x1544bf426b80aa 0x32602a80c884eb) (w 0xb4a130c05504c1 0x15428a42d380aa 0x62e02a818a89d3 0x115a15ac0550569)))) (q (q (q (w 0x15447a445780aa 0x3b602a80ec89db 0x942151c0550545 0x15412b425180aa) (w 0x40602a810084af 0x160a02ac05500d9 0x81c209406d834a 0x13f60b28152840f)) (q (w 0x10bc1278173074d 0x1e3a1d3c0990b1a 0x1e4437d87131122 0x110e07a844289ff) (w 0x140e56085d3065d 0x2722286c1d30969 0x12dc0378199092e 0x66224bc1e100e2))) (q (q (w 0xec40644b78b6a 0x7a428f450f84ee 0xedc2178439043e 0x124a288c1a50b06) (w 0x194a28ac0cf09e2 0xa9450a4517855e 0x17c0c181aa854b 0x150410781e50976)) (q (w 0x3ac2a78005070e 0x17e1c5851e800b 0x60e13289a30331 0x9da0d5c2df0df9) (w 0xff424d42df949e 0x22c44008260870f 0x47409180228977 0x26429882050a56))))) (q (q (q (q (w 0x10941d884c68047 0xdf443844c78996 0xdf40d94519802e 0xdaa0d9c0170a32) (w 0x8a258c3690962 0x77411a81d90ef2 0x20405986508a33 0x44c1bd841f0672)) (q (w 0x6cc019801b0836 0x106e13c89dd06da 0x12c420d84f30741 0xd3a003c279000e) (w 0xcf4325434f8366 0x2cc31d863f0c86 0x44c1338277117e 0xcc01e802b0076))) (q (q (w 0x6ce067834f0366 0x1c13c836b053a 0xd9c1f683ce800f 0xa76277847084f3) (w 0x6c24a805b0d99 0x22fc04f803b04ee 0x15841bc839b04ce 0xec13b829d0132)) (q (w 0x1c019801d04f2 0x4e40d9800788e2 0x21409c4007800e 0x2bc414a8597004a) (w 0x16e04e8007012e 0x18ea042c8630899 0x243c055409f8166 0xefc04983cd06fa)))) (q (q (q (w 0x23541a340ab800e 0x2ac1dd41b380c2 0x11443840ab8366 0x20c059811306fa) (w 0x24c003800d019a 0x11602d81b30156 0x9c53f80cd03f5 0xd044de831f011a)) (q (w 0x2744003832106ca 0x9e1be83d306fa 0x1a5a046c02b07a1 0x218c0578695084a) (w 0xdec1e883ab0752 0x9c08983d3011a 0x1164418408d806e 0x16540b384770fc6))) (q (q (w 0x3340658083101a 0x21d406280c10d46 0x1c190803504ee 0x2b240e4830705ce) (w 0x16c04682fd0602 0x1ec3ce4045808a 0x1ee02b859480b7 0x1da041c8f90611)) (q (w 0x9da03bc44d046a 0x131416c408d82f6 0x30604a80448157 0x142c2cb802700cd) (w 0x11404d80070182 0x75c42982dc800f 0xfe01f8276804f 0x8aa022c17704ed)))))))) (q (q (q (q (q (q (q (w 0x1c42354067842a 0x33624782768183 0x9320bbc2331161 0x6ac261417b828a) (w 0x12920d5c229113e 0x2d20d9c229103e 0xc4c1a440b58a7e 0x75e18984608393)) (q (w 0x95a004c0090839 0x84c25a41fb842a 0x1bec0fd86fc84af 0x9e637a869d0dd6) (w 0x172a076c4c101d9 0x55214ec3dd06b2 0xa0abc15712a2 0x218c25a400383d6))) (q (q (w 0xc0652781d305fb 0xc7e38084a50f39 0x2862190c2150975 0x1c6a03fc2fb00fe) (w 0xcf638c86ab050e 0xb2a1a0c3b90ced 0x57420f89fb0f66 0xd26256848d0912)) (q (w 0x1ec44fd892f0595 0xc34310861d0b1a 0x12b410a834908b6 0x286413982f28597) (w 0x95e12b867e84e7 0xbce08b857d0e05 0x844107817101d9 0x12d41ad83388693)))) (q (q (q (w 0x19fc37e8213074e 0x9821acc013069f 0x48410143498692 0xb7e0e982de86b7) (w 0xd9e05b89690d7d 0xba4199823503bd 0x11740b3884b02c6 0x1c6438987150e36)) (q (w 0x185c2f3870d0e0e 0x8545ae42e9834a 0x26438a87970ff2 0x1c54097871a86d7) (w 0x16a1bcc7190e26 0xd221ddc86103ba 0x6242be81dd0b3a 0x1e0c3b486b70df2))) (q (q (w 0xb742b781a50b06 0x1144236847e8693 0x178c30183310402 0x17dc10782110a4e) (w 0x3fc281433185ba 0x12d421c8331020a 0xee4336410587b2 0xdb41d743bf8d1a)) (q (w 0x10a40b780810ca6 0x1344008846a879b 0x99413f840301d6 0x50c1f040eb87b2) (w 0x7a4119894d063a 0xbaa13fc42103ca 0x93a15bc2b708be 0x17ca023c45b008e))))) (q (q (q (q (w 0x97c185886d0b9e 0xd5c016836906ca 0x7a42328467018e 0xb5c1db81d30d56) (w 0x181c2e885f705b2 0xb74210836d0b06 0x1c4438a840f034a 0xbae256870d0d42)) (q (w 0xcd629386030669 0xede1f883ef0619 0x3220c1c2a10305 0x326003822f06e2) (w 0x2ae0f284b90155 0x902025c4410095 0x1b4219424182e2 0x9060ec824087bb))) (q (q (w 0x12320c9c1ef0325 0xdfc0d14135826a 0x18e0f9806286ff 0x74c2558047152d) (w 0x15444af8019042a 0x1e4200cc00f0e06 0x1f043c440478366 0xe9418589cc87c3)) (q (w 0x205c36543a586ca 0xfb605c80bd0d76 0xfbe39e842d0d09 0x20218dc31b12d9) (w 0x1d92207c0dd13ee 0x106e24d8767095a 0x213c2dc881f07dd 0x10761d8853487df)))) (q (q (q (w 0x1d8434887970626 0x114624b865e8883 0x11661e889030611 0xb2214ec0bd0539) (w 0x1f4438341e183c2 0x12dc164c7110e16 0x197c128871888bf 0xa5c23a446181ce)) (q (w 0x1cd41f78744852f 0x97c50282e487df 0x150c38888a5083e 0x4f401342e59326) (w 0x106a013c94d0fc2 0x1f6a09ec1890f5e 0x106e39d87430b56 0x1c621f7c3ef0e0d))) (q (q (w 0x199a0f0c65f03c2 0x190a232c6550732 0x119e3298633085a 0x12b4532838705b1) (w 0xd7433742d98312 0x1c416443878f1e 0x10842cf446b8cbe 0x1c5438887190e0e)) (q (w 0x2084210802688db 0x1c3435087150e32 0x6942f380990ac2 0xe643b2402781ce) (w 0x42a238c7190f3a 0xe8c132807300ea 0x16d438587070592 0x35c3c442c98332)))))) (q (q (q (q (q (w 0x35e388878710be 0x99c1d488150759 0xbec087844a8753 0x1c2422887188897) (w 0x3142f64451805a 0xa1c0dd8a1e88ef 0x1541ed85c906ae 0x1c2c256823d0506)) (q (w 0x16d438a871b0e32 0x3cc13b40558332 0xee01d827681e7 0x9da020c14d0081) (w 0x5340be417982f2 0x3d607a827682fb 0x3ea01ac03504ed 0x53444340fb829a))) (q (q (w 0x3460a680d08377 0x9da141c14d07bd 0x26e413b43578c16 0x11fe569827687bf) (w 0x9da244c14d0ac5 0x534234448f9006 0x12560a6884088d3 0x24e224bc8dd04ed)) (q (w 0x53430244a5829a 0x13060a68a00896f 0xcfa086c10d04ed 0x534296433f829a) (w 0x3f607e82768987 0x9da259c14d0965 0x56c13b43e587ca 0xa6e14d827682b7)))) (q (q (q (w 0x9da0a5c14d0295 0x110c13b414d845a 0x110e28a8276845b 0x9da180c30104ed) (w 0x124c13b406380c6 0x6600c82768927 0x562117c007045d 0x2b9c0044277887e)) (q (w 0x10fe23286768013 0x7841ae89ad04a1 0x78638c865f1546 0xd74128825f081d) (w 0x6642da80151536 0x94633780990ae6 0x1d12015c02b04cd 0x23e2133c76712ea))) (q (q (w 0x11bc205435d871a 0x9541a1832d02d2 0x25dc1e88807141e 0x83c19a440b85f6) (w 0x12d4303817102da 0xcd60ee81a50afa 0x17440c3829d0585 0xa7604c82dd0ae6)) (q (w 0x64410f815f09d9 0x12e42b281c3009a 0xa1c12585730852 0x1c4407380990102) (w 0x6460ee86a10e1a 0x39c0e180750045 0x13b40b080990ae6 0x33a143c1dd0497))))) (q (q (q (q (w 0x584011440f8366 0x15cc0e184ed00ea 0xd431d40238132 0x12e601a86528853) (w 0x15f40b98429055e 0x160c0db810103ba 0x10c01844c5834a 0x10a4018c1110856)) (q (w 0xc40ba4043836a 0x1b2c3be8789079a 0x6d402182af041e 0x5741068863027e) (w 0x125c0ee857d096a 0x6942c184c508f2 0x2e32021c59d0063 0x5d631d813f8222))) (q (q (w 0xabc09fc13f0ca5 0x12d40ae886302ea 0x4040ee80210afa 0x6942c180310086) (w 0x13bc1e04031836e 0xbec1e88977051a 0x6d635082c88087 0x1d43a2810b0ecd)) (q (w 0xb6405e840100e6 0x6d409e8a1b14ca 0x2642b981a50c0e 0x35c05ec2dd0bee) (w 0xb7407085f709ee 0x8bc00384ef007e 0x35e06781dd0062 0x299409e83fd0101)))) (q (q (q (w 0x17dc27b81b5017a 0x20604c82dd0ae6 0x12b43078363077d 0x1c443c4875d10be) (w 0x30438340bd8102 0x8bc003865f0e12 0xefc05886488183 0x33a09ec079006a)) (q (w 0x8bc00384ef017a 0xc406b81dd007e 0x1c6c2568446817b 0xd442f9878881af) (w 0x29940c48a1b01ce 0x69430380e101ae 0xb742fb80990ae6 0x13b4100815081c3))) (q (q (w 0x6fc2b088bf004e 0x9e04c857301ce 0x80414e826b0e7d 0xdc236805d0246) (w 0x6fc0e18075004e 0x15cc0d2858301ce 0x38416e85d10132 0x8bc05e844903ba)) (q (w 0x24cc3c440278062 0x77401387110f06 0x9e05e81a50b06 0xee412180430101) (w 0x9c0038a650cbe 0x15cc0ff80e703ba 0xc411780bd0132 0x5742e384608103))))))) (q (q (q (q (q (q (w 0x10c10b83b90682 0x2f40ff81dd004e 0xe5a070c031045e 0xdc41a8829f1482) (w 0x1c1c38583b906de 0x1c3438d865f0322 0x1cdc143415180ea 0x1740918201053a)) (q (w 0x204070813902a2 0x70c05d804d00ea 0x15cc2df81ff037e 0x69404c81990b06) (w 0xc4117844901ce 0xc60ee8027017a 0x59417183070c91 0x854276805d82ba))) (q (q (w 0x77401887110f12 0x49a013c027017a 0x103c3ce40318772 0x128a013c0270e32) (w 0x20610a81170726 0x55205dc037024d 0xe5438840bd81ce 0x2f435b8b8681c3)) (q (w 0x69c07081890422 0x59c1a28241097a 0x2642b081a50b06 0x126a05ec2dd0bee) (w 0x2e1a0d3c3f107d6 0x844532820f01be 0xe5438886b70312 0x10a206fc16704d6)))) (q (q (q (w 0x7fe21c81b582e6 0x46c16d845b035d 0xb9c226874f046e 0x1c540b380e0835f) (w 0x4741ca8b8681c3 0x7640ea82030172 0x69c0b380df046a 0x107c27140df8312)) (q (w 0x97c18584070922 0xb742e8836906ca 0x10e40b984b8823b 0x4761c0811c84bf) (w 0x69c26585290179 0x2f60c482dd0bee 0x6942c180df0f2d 0x17dc04c85310ae6))) (q (q (w 0xa4424040df85ba 0xa361bd8b11079e 0x74c0ed8b210cbd 0x1c540ffc1ff053b) (w 0x914431429f804e 0x2c8433b4245885e 0x97c0e981db0593 0x9c14f81b30f2e)) (q (w 0xf3c1d5821a84bf 0x13bc385846b071a 0x1c5424585b5007e 0x97c11780270e36) (w 0xb6601d807a853f 0x179c0428375035e 0x9c12f829f034a 0x118c1878374835f))))) (q (q (q (q (w 0xa7e10a820484bf 0x26429880bd0f2e 0x6bc22480e10312 0x6cc06f40bd804e) (w 0x11240d780bd01c2 0x1a4205ec0270996 0x2f406740df86ee 0x2c45a7863a817b)) (q (w 0x6be0568681071a 0x1d41c581230e9d 0x19dc08e8015030e 0x71411f81d303b6) (w 0x1b2c3c480e714ca 0x2642b98561036e 0xb742fb8189034e 0x48e43a8158823b))) (q (q (w 0xb1c18d827709c9 0x8fe003844a830f 0x1a0413881651135 0xe3440342718e36) (w 0x16fc033846484ef 0x2640cc86170a62 0x9c408e8277034a 0x8fc01f84ef04be)) (q (w 0x4760678027017a 0x8fe0ed80710f69 0x9c601d80930b1d 0xb0e38882c30e0d) (w 0xdec1bf83b30825 0xb6e431822a858f 0x11ac1dc8a410435 0x5438d82890e16)))) (q (q (q (w 0x47405e81b7058e 0x47601381990b6a 0x212163c2db0ced 0x2f4013811d040e) (w 0x2f60108516804f 0x11da013c027019d 0x5cc21c411d8126 0x1c540da857c861f)) (q (w 0xec08e41b58e32 0x3fc05b80ec86a3 0x10e45328211041e 0x69c04c8573096a) (w 0x3b60c482dd0bee 0x7540bb86c702f5 0x6cc07681dd03b2 0x160c29885f7034e))) (q (q (w 0x6241e4809905ba 0x5ee2978b0081ff 0xfec22480ff0369 0x13bc02a40ff804e) (w 0x8bc02ac3fb0892 0x3fe01380ff0e1a 0x10520d9c03b0cf1 0xd44042436390c6)) (q (w 0x18207fc0ff004e 0x24c4064365806a 0x13ac38543698076 0x197c2778015095a) (w 0x6dc1dc83a90e36 0x13a21b7c71901fe 0xdbc340871b0daa 0x1c40bd43718e32)))))) (q (q (q (q (q (w 0xc840bdc3410ece 0x1e7411f86748643 0xce427780150642 0x8fe0db83b90752) (w 0xdc411f88630975 0x13bc238432181fe 0x16142ba881b109e 0x1a54109824f0b06)) (q (w 0x3fc1b88321047e 0xc4c1a380148703 0x90c3b2841d0616 0x1a543ce83810f8e) (w 0xdc40c4823f0642 0x18ea11fc0ff036e 0xdbc34080350162 0xec0d44313847e))) (q (q (w 0xd543e4407180e2 0x6dc19c817b095a 0x207c44f8607063e 0x1c450d856d0ad6) (w 0x6dc1dc833909de 0x1a5c058865282f7 0xc7e21d86888353 0x16340ad815d0475)) (q (w 0x7741aa85fd02b7 0xd409381a9063e 0x5ec43183650486 0x8fc003822f0626) (w 0x167438a40ff81fe 0x8620bdc0ff0e32 0xb740ec81d50422 0x1e5425e8529068a)))) (q (q (q (w 0x40210cc6c70ef2 0x6dc2ce83c90b06 0x62410c817b01fe 0x9c1fd844902f6) (w 0x8dc229417b81fe 0x29940d380b7082a 0x1bc2b985f700e6 0x624117809905ba)) (q (w 0x8bc02a80268433 0x171a02ac70d02f6 0x16342b98531029e 0x86402a414f842a) (w 0x1560bd80ff03ba 0x62410c82350829 0x5ec02a8719046b 0x5d4431405581fe))) (q (q (w 0x15f401084b502ba 0x5d60db87190d56 0x218a0bdc05501fe 0x22440f3815d027e) (w 0x1e7209fc57d04c2 0xf242c1813f0102 0x15407f81b702f6 0x1d407281c4827f)) (q (w 0x1a0414c871a80eb 0x90c1dc85bf0e16 0x1c02a84510332 0x86202ac13f045e) (w 0x2642b980750a32 0x62409f822f01fe 0xc1202ac0cf00aa 0x7540a2407582ce))))) (q (q (q (q (w 0x1e5c25e83450482 0x3960c481a70d96 0x10c40aa84f900c9 0xb742f385610bee) (w 0xd140ea81a50132 0x1c5438d84bd02ce 0x132c01383fb0d42 0x97c431406580aa)) (q (w 0xfc38a80ff868a 0xd14220413f80aa 0x4fc0c4825f10c6 0x13bc2848015007e) (w 0x4fe0db802700aa 0xfa0a2c25f035d 0x15409f8145046a 0x4fe02a802707e6))) (q (q (w 0x5da0bdc1cd0c75 0x264076842f0a62 0x1c540ff805482ef 0x263c5b58064835f) (w 0x9040d78345043e 0x1c5438d81a50b06 0xfec22486a10e1a 0x8541644065804e)) (q (w 0x3b40bb81d303b6 0x12cc06f867082ef 0x854294806711d2 0x160c29885f701ca) (w 0x5dc0d2809905ba 0xfec22480650312 0x19602a80270996 0x10d417b838f0825)))) (q (q (q (w 0x154013806501bf 0xc241ae865e80cb 0xdd406d8291013e 0xf4c4cd83de81cb) (w 0xb9c01c4177871a 0x2c41e9838f02ee 0x1a041c681f7079e 0x6942f380e5015a)) (q (w 0x1c403b40398e2a 0xa4418488f9071a 0xd8c117837501b6 0x4fc03280390312) (w 0xe411a802700aa 0x19409f8055004e 0x33c013805501be 0xe61a48786804f))) (q (q (w 0x13c0b6820f00bd 0x10e425a80b701d2 0x2642b98a651436 0xb742fb8189034e) (w 0x13e0d285830482 0x25c0424055854a 0x19610e896680bf 0x10bc0ea816d0251)) (q (w 0x24a40178065096a 0x1c54120871b05a6 0x1c3438889930e26 0x8a42ee81a50b06) (w 0x924347402f804e 0x14cc32440658cde 0xeec02a40778f12 0x8a42ee81b70836))))))))) (q (q (q (q (q (q (q (q (w 0xb742fb83d9093e 0xba02ac189004e 0x107c273408580be 0x13c20181d31316) (w 0x12a457d82a504ca 0xc2c2558925002a 0x6dc1ec849f0936 0x177416e85f70ba2)) (q (w 0xe2027c1890452 0x1d7201cc1b700aa 0x13c00a87890546 0x11c0db8039051a) (w 0xbc0138085007e 0x6ac1468100805f 0x160c0db8085005e 0x115a017c027034a))) (q (q (w 0x1c1c1328afb037a 0x1c44389870b08be 0xbbc4df4039804e 0x12a401a83c30ab6) (w 0x1c6435580d6809f 0x38c06d80ac80ab 0xe438384d50c76 0x1c6c22e8055028a)) (q (w 0x179c0db87130e2a 0xb742fb81a50c0e 0x156017822f004e 0x1264325408580be) (w 0x6aa05bc73d0f02 0x62401f8085009e 0xbc003822f00aa 0x17dc0cc85a9036e)))) (q (q (q (w 0x2992017c02705ba 0x1d34073899f0466 0x384017404f8312 0x49402783e080ab) (w 0xa7c3c8404f8312 0x154042c189009e 0x15842b98531005e 0x6d2017c0270132)) (q (w 0x1a5202ac71503fe 0x77422682130366 0x44a06bc3fb01da 0x17c18a40df9642) (w 0x386013805500bf 0xdb41d583d5084d 0xde419e89cb046e 0x69430b81b70e32))) (q (q (w 0x1c54013871301c2 0x5ec18a40e38e36 0x1c1c07284d5015a 0x1c6c22e80e3028a) (w 0x6942f387130e2a 0x9c02f80e1004e 0x2e605c836681c3 0x1c6c22e821f0861)) (q (w 0x1f941a2859d03aa 0x1a84389871502ce 0x179c2c1802f07f6 0xbe01380e1034a) (w 0x3840178549008d 0xe341e9402f804e 0xcca056c375015a 0x1aac4e58163057a))))) (q (q (q (q (w 0x117417380ad0e32 0x1c5438d81671096 0x179c0db870d0e26 0x2e401781a50c2e) (w 0x38401380990ac2 0x76c590866e8173 0x6dc59681d30776 0x2e401381a50b06)) (q (w 0x41c07080b90a92 0x15cc298802f0172 0x218a017c0e10132 0x109c1a282e706ea) (w 0x1c6438d81670e26 0x1c5402a80270b3a 0x1c1c26a842880ab 0x1c5438d845d007e))) (q (q (w 0x9c0d285e70e26 0xf441288628173 0x2b435582e909da 0x59c38d842705ce) (w 0x1c4c38a80550172 0x15601381b70d42 0xabc3be89db0669 0xfb401783bb00b6)) (q (w 0x6dc0d285830202 0x12f205cc055004e 0x6942c181010776 0x12d41a8886281c3) (w 0x9c0db83bb0172 0x19c432b81fa8173 0x85403383b70cde 0x12d40e98aa681c7)))) (q (q (q (w 0xeac098836910c6 0x185c2c1838d079e 0xc3c32940e5834a 0x1e5c33b80db03b6) (w 0x69430b80e281d3 0x19dc07482da81c7 0x9c02a80e501c6 0x2e601780b90996)) (q (w 0x9c05c81b701c1 0x1e2c294879081c3 0xe34582808281d3 0x74c1bb825f06ea) (w 0x260c25e88630cee 0x160c02a83450a52 0x20e05c80e1034a 0x74c080c31b1241))) (q (q (w 0xabc2598107871a 0x20c3cb821501c6 0x160c01784cb00aa 0x9c05c80e1034a) (w 0x192c058868e8107 0x1924096863e8173 0x1a14096868c81c3 0x38611780e10162)) (q (w 0x160c5968035104d 0x2d406340e3834a 0x1324055816d02e6 0xda410a83b70b8e) (w 0x185c30385830146 0xed400040a380f2 0x5cc31f86330192 0x2ac27683b7066e)))))) (q (q (q (q (q (w 0x218c0d482b508f6 0x38c01a803f0146 0x1541f681b70776 0x181c2f3858300b6) (w 0x9c04181a50c2e 0x194c05986768003 0xa041d5844e8147 0xedc47d8a3308b2)) (q (w 0xd401f80a3042a 0x1541f680070002 0x20c0d2861700b6 0x402000c2d9004e) (w 0xda40d4405b871a 0x9bc255882a8157 0x2ac10a82b50622 0x160c1c683cf0756))) (q (q (w 0x60403540b58c2e 0x9bc2e3806f08ba 0x8541db83ed0b06 0x19ba035c1a50c2e) (w 0x1ac11c81db1192 0x28c038837505ce 0x15401a80b500c2 0x179c01780010996)) (q (w 0x9c041822f034a 0x2bc348400185b2 0x2e54596406b8ce2 0x6942c1805502ce) (w 0x401380990ac2 0x1e2c10a84f4816b 0x6dc1dd80b50f2e 0x31e000802700aa)))) (q (q (q (w 0x16c33b84cf00c9 0x133c33740c981b6 0x160c0648b210146 0x2d40e981db034a) (w 0x20c02a802f02ce 0xbe0638001004e 0x22fc06d85e50d21 0xbc3cb878b099e)) (q (w 0x404c8531018e 0x197a000c02700aa 0xec412402f813e 0x47c0af87e080ab) (w 0xcc41ad80868107 0x174404c853107b2 0x6240d382290bba 0x21e0ec82dd0bee))) (q (q (w 0x14c41ca82330409 0x1e2205ac1890132 0x3f2043c6cb010e 0x1f040ae811b1566) (w 0x412043c087022e 0x160c15780ed0d96 0x69c11485dd034a 0x21c16e85f70312)) (q (w 0x10e410e808a810f 0x17440d28583049e 0x7645cd408b85ba 0x39c041808b03aa) (w 0x1c4c4c987110e36 0x423c86a10e1a 0xb742e880990ac2 0x2d40a7408b804e))))) (q (q (q (q (w 0x4441e740b58f02 0x15f41b6886302ba 0x6dc38c833d04c2 0xd2c04840c78002) (w 0xd401d88f90782 0x2acc1c683cf0486 0x8ac0e9815d0cbe 0x81c43184b5085e)) (q (w 0x9c0d28583018e 0x132c04340918002 0xea41458014810f 0x854431879d0682) (w 0x62400081b7089a 0x2440c48047010e 0x40138479036e 0xa241218450808f))) (q (q (w 0x8bc00380010072 0xb742fb8047007e 0xe4013805e8073 0x11e10380b88073) (w 0xdb431d83af10c5 0x22c0c881e704c2 0xe40d285830e36 0x13c05a879080bf)) (q (w 0x2642b9856100be 0xb92027c039004e 0x6dc4c982c305f6 0x9c16e85d10002) (w 0x214027822f0072 0x15842b985310072 0x11ca01cc0270132 0x4d407e404f808a)))) (q (q (q (w 0xb9c096405f819a 0x1c1c3858015010b 0xfc09c83a905c6 0x9842be886302ba) (w 0x40138713036e 0x218c14e824e810f 0x40438719040e 0x1c440d285830072)) (q (w 0x8740b08916810f 0x93c21c81bf0386 0x2642b981a50b06 0xe3447c81868117) (w 0x74c0ed865f0d56 0x21c07380830116 0x1c3438987110e36 0xe400081b70d42))) (q (q (w 0x20e01380990ac2 0x4e4043c2e704cd 0x1e74179815d05c6 0x6642d48039036e) (w 0x20c013803f0f22 0x394163408b8002 0x20c000808b040e 0x1a5421687648117)) (q (w 0x13fc33a83b90486 0x2460008027036e 0xb9c17d812d0cc5 0x54336866f0cce) (w 0x37c072813900be 0xabc0ae81d30122 0x22c4488067022e 0x160c01c8001036e))))))) (q (q (q (q (q (q (w 0x26429881a50c2e 0x20c01381990b7e 0x494118878880bf 0x224403380908117) (w 0x6dc27f808b0123 0x14c40d286170b06 0x9c0cc85bf0132 0x1a5a045c05f0106)) (q (w 0x44238207033e 0x22c02f8083004e 0x192c02d866e816b 0xabc53981d309ea) (w 0x22c05a821500ce 0x160c01c808300be 0x8ba02dc027034a 0x8e4011405f8496))) (q (q (w 0x1e244cf80e7046e 0x1a02033c22f0efa 0xd41dc863b0162 0x16c01f87110182) (w 0xd405c40838002 0x1cf413283870772 0x22e01f822f0f02 0x236183808d05c5)) (q (w 0x5fc06c40b58156 0xf3c0378b350676 0xc0c1dc811100e2 0xc7a060c2e303f2) (w 0xce406040c781c2 0xb9c09c80c70772 0x8bc00381b705c6 0x6642da808b007e)))) (q (q (q (w 0xc43e3408b811a 0x22c0ae85c703ba 0x20c0d28583011a 0x16c05a80270072) (w 0x21438540318002 0x1c4c3888707015a 0x26040964083845e 0xfbc05c838d027a)) (q (w 0x81c0468365063e 0xfc11780270452 0xe4018813900b6 0x201c0a840318002) (w 0x6440e1836d00e6 0x1aac07380790486 0x1c4438d84610e32 0x15cc00081b70d42))) (q (q (w 0x8bc0cc85bf0132 0xa1a039c03100b6 0x1db43c8878f042a 0x8e41db802280f3) (w 0x1e4033899f042a 0x133a011c22f01ce 0x8c3c0878900ba 0x2642b081a50c2e)) (q (w 0x16c013800100e6 0x51404140238062 0x194083805e80bb 0x81c3b68781008e) (w 0xa24431805d09ea 0x160c01c8001040e 0xc40118027034a 0x154431402380b6))))) (q (q (q (q (w 0x6942c1871904c2 0x218c04383f88063 0x16a43ce803f04c2 0x6942c184ff0332) (w 0x4e40138437036e 0x8c01880d70002 0x185c2c180908073 0x16fc04c8531034a)) (q (w 0xc601c80310332 0xe601881750001 0x218c329830707f1 0x2043ce826103ce) (w 0x6dc01884370072 0x40d285830046 0xee43404031804e 0x27c31d865f0162))) (q (q (w 0xee41284039811a 0x77400381b70172 0xfbc4ba831e808f 0x24c1f24055804e) (w 0x2cd419d817f0562 0xeb403883cf00de 0x7e402380550772 0x8a404682e305ce)) (q (w 0x8bc00381990b52 0x171c0ae803f086e 0x56c09c81a50b06 0xe405a821503ba) (w 0x9c00080990062 0xee433a40398046 0x23432881270166 0xe601880010072)))) (q (q (q (w 0x2c40ae85910c75 0xee4431868109da 0x694303802303c2 0x6642da80990ae6) (w 0x774018822f0002 0x59428982e280ab 0xc1c051405b82ba 0x13b443183b907f2)) (q (w 0xc4013843700b6 0x4011803903ba 0xc1c27a804680b7 0x8542e3815d05c6) (w 0x160c0ee805500b6 0x8c01c8031034a 0x1942018c001004e 0x5740b282e3060e))) (q (q (w 0x1c643ce878f099e 0x401380390062 0x197c08b86768063 0xe621c838d03b6) (w 0x10dc01883f50825 0x11e00080270046 0x7e40ae80390095 0x11c2578329059a)) (q (w 0x8c0188435004e 0xbec44740398002 0x104c12c83f50a02 0x10d421b8039000e) (w 0x401180270062 0x192c059866e8003 0x6642df88fe8047 0x1e444138116804f)))))) (q (q (q (q (q (w 0x132c13c87028063 0x11e00788068073 0x1561bf825d0245 0x12f40d285e704fd) (w 0x1c0437c8529032e 0x1a7437a80250dfa 0x112401f80010dd6 0x17e45f848680b7)) (q (w 0x152a032c099006e 0xfc02d8495007a 0x1bf4294870280b7 0x4375802500cf) (w 0xdc052406f807e 0xfc032806e80e3 0x2e404985c480cb 0x24c340406f806e))) (q (q (w 0x1c431d86a30162 0x2642b0806f006e 0xf401f805b00ca 0x594122863480b7) (w 0xfc16a889d0042 0xb413a865880e7 0x1e61dc83a90126 0x16c0d282fb0086)) (q (w 0x1944539879c8103 0x160c03980370102 0x10ba039c03f034a 0x227403c816510c6) (w 0x16c16a871905f6 0x18ca040c03f034a 0x160c0f580030042 0x13f43284003834a)))) (q (q (q (w 0xdf435740838fde 0x2bf4121880712e6 0xbec04180790006 0x2642b08081006e) (w 0xfc039805b034a 0x24c0214003807a 0x170a039c05b0d46 0x24c10a84ed158a)) (q (w 0x9540ae80430146 0x201c10b8961006e 0x16c01e807305f6 0xcb2021c003000e) (w 0x201c1e889e5052e 0xc003804305f6 0xafc3d0400380b6 0x126c266807504da))) (q (q (w 0x8042e585e307b6 0x15842fb81530a4e 0x8440f485830bce 0x69404c82dd041e) (w 0x10e0b38345097a 0x59c04c856102a5 0x1ce2df831680b7 0x1d620682fb06bd)) (q (w 0x19fc10983450dfa 0xfc00086eb0026 0x8f45bd851080f3 0x1c5438d870b02ce) (w 0x10a040c6a10e1a 0x1ec29486cb0efa 0x9cc277802d0102 0xe8422483fb007e))))) (q (q (q (q (w 0xef2021c0790006 0x22a410b840b03e2 0x18d4204408192b2 0x1952042c71b09f6) (w 0x21e33b866703ae 0x11543b38a291441 0x9d41a682cb0b5a 0x21404381eb06e6)) (q (w 0x152c040809310c6 0x13bc17d807f005a 0xc03c83a10086 0x15840ab4043819e) (w 0x14ec25e407f8132 0x16a03fc71500fe 0x1fc1b580e9024a 0x16e03c8043007e))) (q (q (w 0xfe4431835f085d 0x10c02d82fb086e 0x1cc14c40438006 0x1d942e180930d2a) (w 0x85406784ef0742 0x1c64139879d005a 0x402187010006 0x158401b808280b7)) (q (w 0xfc021805b0132 0x16e01e811c8087 0x13b405081d313c1 0xf401f807b02ce) (w 0x9402d886309de 0x1ce00180010086 0x22a404080d50375 0x1cc10b80370a96)))) (q (q (q (w 0x4012803d007e 0x77a039c0030086 0x1c6c0b3826b08ba 0x1ba03cc7130e2a) (w 0x1584431807900e2 0x2642c185e70c2e 0x1cc01f803d034a 0x2ec001804300b6)) (q (w 0x16e001804300b6 0x152c1f383150a09 0x25dc0b483430736 0xbec403843707a2) (w 0x9401e807300b6 0xe00080030086 0xf8a021c2bb096d 0x16e17d82ab0346))) (q (q (w 0xfdc2f782c50879 0x403386ea80df 0x2640b3848680cf 0x1304548407180ae) (w 0x11bc17a858b091a 0x34401b8055055a 0x33c01e803f09a6 0xc9c29140558006)) (q (w 0xf40684073807a 0x19c038803f00ce 0xdaa038c0cf007e 0x1c4001803f01fe) (w 0x1c4000804680e3 0x3ec28681ce808f 0x218c0878223073a 0xf4103803f00aa)))))))) (q (q (q (q (q (q (w 0xc540388003008e 0x11e038800300b6 0x437580750cfd 0x1560388003040e) (w 0x22e425284db039d 0x253c11282b3140a 0x33c09c83d700e6 0xbec0238055007a)) (q (w 0xc01f800100e2 0x5f423a8b8c808f 0xfc15d804312ae 0x24ac1f982e1086a) (w 0x194001804705f6 0x4241628a788087 0x2e340dd817d168a 0x24ac021804b0686))) (q (q (w 0x19417d843505c2 0xc01f80470c82 0xdc08c8060807f 0xfc000802504be) (w 0x2bc413e40038006 0xc24981ad01ea 0x10e53f805e807f 0x163a023c03b0a95)) (q (w 0x15fc381404b8076 0x19fc30b83ab0426 0x4c38083c906b2 0x10e202ac0010dd6) (w 0x16e08b842f04fe 0x17e0018325007d 0x19638c82eb0e35 0xb5a038c2630d29)))) (q (q (q (w 0x25e424187450c3e 0x1ce19785d30842 0x1cc32885330f39 0x19427780770062) (w 0x15402f802d0006 0x16413e4065806a 0x19402a8493118e 0xf1431d40738006)) (q (w 0xc38c87070e22 0x1e9c43f805a80eb 0x16e19785d30842 0x4408580490019) (w 0x9943e883a310da 0x16c0b9863f0c86 0x6642da84490886 0xcbc2e984210f4e))) (q (q (w 0xa9c13480048023 0x255415b814305e2 0x2534217831d004e 0x5cc13d83d90a7a) (w 0x431f873d0e6a 0x177c43f82290006 0x10843d380990b1a 0x105a002c32f0ba6)) (q (w 0x1084008800512f2 0xcbc2e9887f0006 0x1d0c24c8650800b 0x1601a8003000a) (w 0x5cc217827110cd 0xd403a80050c92 0xb427b832f10fe 0x19416e85f700e6))))) (q (q (q (q (w 0x15c0d6400580aa 0x4407980be8023 0x154002801180ae 0xe9414883ca800b) (w 0x9e16e85f706f6 0x185c1d581310e05 0x26641e480270b06 0xdec02f84ef0dd6)) (q (w 0xa52013c0050002 0x13bc22b80dd090a 0x4375870704ca 0x45c3a240498006) (w 0x156001863f02e6 0x194c211847d0571 0x5cc20186450c66 0x10bc1ec817102da))) (q (q (w 0x99404b88630062 0x13bc01a80550292 0x177c2e9802d0092 0x9c0d28617065e) (w 0x5cc433842e804f 0x9c01a8649012e 0x19fc1cc8702804f 0x437580130de6)) (q (w 0x26429881a50c2e 0xcaa024c1990b7e 0xdec01f8875051e 0x239421c405580c6) (w 0xe8c0b9893506da 0xc383870b0c76 0x3202dc1a50bce 0x19604986a90932)))) (q (q (q (w 0xc31f897b04a5 0x84c12384a080e7 0x6942c184990c66 0x124c032805b00e6) (w 0x12401a8055005a 0x1601380050006 0x14388803500ed 0x1400886fc800b)) (q (w 0x4609c80058002 0x66415083ab0281 0x33c37986fb069e 0x437580130dde) (w 0x9e00880050006 0x1d2024c093008d 0x5cc2334055806a 0x163443180310646))) (q (q (w 0x69430b80990a62 0x12401a81990b7e 0x33c197887f00aa 0xc60138011000a) (w 0xe7c20a81211485 0x40c150819f03ca 0x1d843ca878b0646 0x82c3b887150e7e)) (q (w 0x12401885070d22 0x16fc04c858d0002 0x9c00180cf0332 0xe2008c0050022) (w 0x4400280cf0002 0x165426c880c804f 0x137401d84ab0b8a 0x56422c82930756)))))) (q (q (q (q (q (w 0x1a410682cf0446 0x2aa40e981f5096a 0x24c06d837508fe 0x69430b80cf0006) (w 0xe61b0847e8063 0x15643184b503a6 0x9c00281950062 0x4603380058022)) (q (w 0x152a013c09d14fd 0x44018c033092a 0x7c0d6405b800a 0xc19f84b104fa) (w 0x130c0218098803f 0x1600880050006 0x12008c1170f2d 0xffc0aa400580b6))) (q (q (w 0x1c4431d8935127e 0xe9a021c0030e0e 0x4c33f8213006a 0x16e00086eb0dfa) (w 0x14024886307b9 0x15c023406980b6 0x218a02dc05b00d2 0x5cc0fe406981b6)) (q (w 0x1c1c31d871b0e26 0xd431c40738006 0x19fc109842f02e6 0x437586fd0026) (w 0x5cc16f843880ef 0x31453640798c76 0x12140018093007e 0x10cc431807f81ea)))) (q (q (q (w 0x143a040c1a50b06 0x1e410a8081029a 0x6942c1843300d2 0xb64002807700b6) (w 0x22a2033c06700b7 0x1425e806983a6 0x42002c05b00ce 0x1652008c715117e)) (q (w 0x15c00880678066 0xf3a002c05b000a 0xbe2008c3c70736 0x441c183890736) (w 0x1401880248023 0x49a02dc0350002 0x13bc024831f098e 0x21fc03a80ab042a))) (q (q (w 0x14012805b065e 0x49a03bc0cf0002 0x8bc05b812f0cf2 0x21fc03a80ab042a) (w 0x1401d8003065e 0x16425580d880eb 0x218c2a5847b0336 0x1d402480b90156)) (q (w 0x4012803b00ee 0x121202cc05b000a 0xc0a5804101ba 0x20bc0008005004a) (w 0x33c02c805b065e 0x2645cb80b680eb 0x16445f807500e6 0x14117800300b6))))) (q (q (q (w 0x1d6049854a80b3 0x218c03bc06904d5 0xcc03a81a50b06 0x140128059006a) (w 0x218c27640798002 0x11a040c8a903a6 0x1e42023c0f514aa 0x13b4039821509ae)) (q (w 0x740e881a102fe 0x1040e983a101ee 0x11c45f80031152 0x14000802500b2) (w 0x15c033401d80f2 0x74c2e3879680b3 0x6c0d281cf0b06 0x16416c88bf0b2a))) (q (q (w 0x1401280570e2a 0x270200ec01d0002 0x1660fa805793c2 0x1da02bc03300ad) (w 0x9401a81a50b06 0x16c06d88630002 0xcc06d805900d6 0x1400e8001004a)) (q (w 0x1660498a2a806b 0x8bc00180650095 0x854051404b8126 0x74c45f823b0086) (w 0x4012811900b2 0x204c417887f006a 0x140d28583065e 0x43803a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1695930),(2,16107651104),(3,1761313),(4,69823362217048873356296358),(5,98967590600851),(6,80274013601808),(7,119309226369078),(8,16711901329),(9,12215099446),(10,14362787926),(12,5050916748230382704389428429045792),(14,16644964538),(15,69521278376633501658013743),(16,30789479956497),(17,1053925885352951841),(18,12214255649),(19,14698340497),(21,1085487371393810546),(22,14362820694),(23,837753103238774817),(24,126456119304239),(26,16107651217),(28,101167351611438),(29,1105966),(31,7932937721840910884910),(32,113259362435119),(33,8855473085559998390319),(34,132503030833198),(35,15503646766),(36,12282208302),(37,569508638914813237876224278561),(39,9187564032779745599534),(42,6863013039921319755808),(43,12349530257),(44,12349530269),(46,75264266383184935740981281),(47,69521315270121649077116974),(48,85772108693537),(49,136901479964718),(52,15503646777),(54,321),(55,75264524642086325446869106),(56,9150287688076464881681),(58,12282208390),(61,16107225200),(62,1441182120482643985),(63,8523233532200354734126),(64,1040433780786167856),(65,91283050019909639678656559),(70,16174424110),(76,432),(81,83572548403233),(83,132505580797976),(84,66801121486524786490343558),(92,1053928084376207393),(94,11806564757959805886496),(95,11208376454),(97,12013682822),(101,11611029638),(103,1925234),(104,69520097640875602649964591),(105,100617260679225),(117,3992233582707386744269500476126972255016435752),(119,1532018),(120,37783101309053563100700689),(122,127005875298350),(124,12766200861180407283804),(134,8597218666330316947502),(138,6641602578040793202721),(139,68723436552224),(140,16711606425),(149,1116992773347049504),(153,684626311486234648),(156,1794162),(157,702645112874147868),(158,8892366555561784098849),(163,563008783400951837),(188,132503030800430),(193,481941791085092943),(194,563016481593057309),(197,4612231017210392829981),(198,1116992773615460380),(199,282280554095039643588122443794),(201,136901480063123),(202,136901480063090),(204,428),(206,11806479219253095694365),(207,3959767069),(210,413),(212,85771571658785),(220,247723820176318481),(224,75264155630656302309892268),(228,37783212025546253091168285),(252,16174973137),(257,1414163272303001642),(259,16712081565),(260,172627285393450),(269,63228093358167),(273,16711885004),(275,1531950),(276,416),(277,32989040082969),(278,9187564043223428407342),(279,704545),(289,16175030425),(294,175925887369248),(299,6715317436811498143776),(301,9187564043225978830963),(305,32438814482449),(315,136905372590233),(321,8486340044052197433391),(322,1441220603993653277),(324,16712081627),(332,12765709912188457246749),(333,1085496714423746606),(340,113260167282749),(349,15705333875),(352,30789479899153),(367,127005874397230),(369,16174940336),(382,102265050824736),(383,1499193),(384,8523233532200287060000),(390,1711436585663037500),(394,128657491705971),(396,819738704729284624),(399,981870490338148385),(407,424),(412,136351656902713),(416,132501688254488),(417,1085495068377948360),(425,132506990542897),(427,1085462629093359662),(442,16711811229),(456,1117010369292337304),(457,16174424113),(462,1121528812863414441),(464,1040433780785995891),(465,4243215057748501389391),(468,16174997661),(476,16174522521),(484,3383355),(495,9798270992),(500,136904768585912),(503,126039150752949568481230926),(514,648584874647511056),(520,960738189015586722443776229393),(521,16712081628),(522,4027015218),(524,114852565094406981922807837),(530,563016481593065532),(535,4026925088),(543,7708172398803540567059825733099544),(545,129204898291758),(546,1441182670238515217),(564,569508639911113083534466506799),(568,7708172398804647650946117236842525),(570,1085496168627806416),(579,1950159247186976800),(580,9187564044321865908271),(583,1044962122311065646),(586,126456119320623),(590,70730646931578211273465906),(592,1441184320109936669),(593,96723215973965194959642656),(595,1080947483117223969),(599,1121528813869965426),(602,4026990624),(607,11806997156850347401248),(634,58827899101231),(638,166029410254865),(659,15089887040847405711394),(661,4027015210),(664,3547451),(677,12282118278),(678,3186983),(688,3547439),(691,98967590600828),(710,3547457),(711,126453636186214),(715,85771705958428),(730,3514711),(735,3514715),(738,128652659441770),(739,1441220604195176496),(745,3481959),(749,121510330310792),(752,277331515939561726010775109666),(762,2580783),(794,1116994972370288697),(812,83572682702872),(818,1053928081825964123),(847,100065357119542),(852,113259496652878),(854,12550455386),(856,119856566419546),(943,702640715096104976),(1009,37783101309046964621803567),(1021,132506722082992),(1030,9798991996),(1033,3481935),(1041,12618036865013211848726),(1066,3506223),(1069,1504258906229702735),(1073,12483526717),(1081,116560246309013),(1082,118761685950611),(1119,131951059410991),(1128,1116960881000185888),(1151,1558308699096408138),(1201,172627352576042),(1205,7302553858654636807934968194465862),(1211,1745104),(1214,32438747373585),(1221,981868287690743863),(1240,119859250954375),(1245,12281389107),(1287,16174882969),(1316,119861264679068),(1322,12282282131),(1337,11806479189566281744401),(1347,121510666248348),(1348,14631379100),(1362,9150269687976640061527),(1379,13208337187767973437478),(1395,124806650757288),(1396,12550455324),(1403,136351992299640),(1432,100063209406518),(1470,16175005841),(1478,16175038609),(1482,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd4021803b0095 0xd408c84a7000a 0x40028025003a 0x160c2e380a28087) (w 0xbc03f88bf0792 0xd402c81d30232 0x140008025003a 0x32c0e0404b8086)) (q (w 0x1f8c2b3405b8076 0x17d410440658196 0x3dc0e8817f172a 0x22fc011812500ca) (w 0x10c02580cf00b6 0xb9c02c81f303de 0x1c001809306ea 0x7408c802f094e))) (q (q (w 0x1401a8001004a 0x7401a811900c2 0x160008005004a 0x84c00ec2df0969) (w 0x1c1c5638710806b 0x1fec1f440438006 0xaec14d8ae68097 0x123c11680f500c6)) (q (w 0x400c86ea80b3 0x1421a8059000a 0x192c4be868e8033 0x12844dd820280b3) (w 0x49427e86330426 0x15840d2858300b2 0x1d202dc0990a62 0xd4c21740658066)))) (q (q (q (w 0x25dc1e0886305a2 0x3c5c6802700ca 0x4002830707a6 0x4c19c8256804f) (w 0x1782033c0010dd6 0x153418683b501d6 0x10440b584ad0316 0x198c3188677005a)) (q (w 0x17c334866d0cae 0x7a40f586350276 0x12d4217801d03ca 0x160c30b85d310c6) (w 0xc00081a5065e 0x19c024802708f2 0x4ca035c0050486 0x218c25a842f03d6))) (q (q (w 0x90c0358097004e 0xbb442d406b800a 0x13bc3c783d912d6 0x149c01682650bb2) (w 0x5ac0f1805f0f0e 0x7440985d302de 0x11e41978263096a 0xc3a186c70ef2)) (q (w 0x84c33a80270ca2 0x90c03380490d2a 0x17e0358719000a 0x17c04b816500e1) (w 0x9c03587190ca2 0x185c20c870280bf 0x1c0437983c90cfe 0x19e00086eb0026))))) (q (q (q (q (w 0x1aa42c78aa50745 0x24c01d802d0d62 0x1400183b90752 0x2a41e7406b80be) (w 0x283c17181f9070a 0x1c421f863480e3 0x10bc25a815d03d6 0x14c4013844310c6)) (q (w 0x6642df806b0132 0x17c03381a50c2e 0x1ce02f8315000a 0x1cc00e804910c5) (w 0x11c200ec05f00ce 0x1a5430b85310b7e 0x1ac0d280990332 0x1a52035c01d00be))) (q (q (w 0x1c640358049006a 0x7602f8067003a 0xd631d86350889 0x1ae0d285830179) (w 0x7ac1a08a730c61 0xd40d2858300d6 0x9c00283b9006b 0x1ce00e81a50b06)) (q (w 0x101431981c90ca5 0x10bc0b2863b0c86 0x7c016807310c6 0x17c033801d004e) (w 0x18ec0b2848680e7 0x1d4034806a80eb 0x74013809900e6 0x1e7202fc05f00ce)))) (q (q (q (w 0x19440b28719022e 0x7600e805f004e 0xf7c1dc80b30cb1 0x9e01d80050126) (w 0x2742cb80b107bd 0x7b4044405f8076 0x28408a802900a6 0x283c038804502f2)) (q (w 0x9c02f808d00c2 0x7401280050076 0x24c14140278002 0x9c000801d004a) (w 0xa41d0854a8053 0x400e80250126 0x86c21287668053 0x1045c683ab10c6))) (q (q (w 0x8bc00280030486 0xee0148027003a 0x2a24212809d1019 0xc1c1d5839110c6) (w 0x1840028007171a 0xee014801d0076 0xcc4d8824300c1 0x90c2384045800a)) (q (w 0x185c2df85310cea 0xf2442a8099015e 0x11401d87190d2a 0x1400e80270052) (w 0x741038004803b 0x43408d852a804f 0x12d40ae81d309ca 0x19fc00c8213085e)))))) (q (q (q (q (q (w 0x43758025001e 0x7401381190053 0x2c0fc804e8077 0xfc1bd819310ea) (w 0x9c0148063000a 0x1054021400b803a 0x72c06e841f02fe 0x5740e981cf0096)) (q (w 0xa4431842f096a 0x174c0168005004e 0x2e005801d065e 0x2c01fc08d00c1) (w 0x2e01d8027000a 0x1c0048a5506ad 0x2c00c80f5045a 0x14001802900c6))) (q (q (w 0x18e2003c027003a 0x84c217816516fa 0x1bac012800f0cfe 0x1c01380050002) (w 0x72c0d884688013 0x2e002839d09c2 0x10bc0b2805b0c75 0x44277800f90c6)) (q (w 0x1c00e8009004e 0x66237848c8023 0x1224021803300b5 0x127425584df083e) (w 0x7e40e5817f0032 0x73c1c1822301ba 0x12d40ae81d30016 0x7c0168863085e)))) (q (q (q (w 0x1419785d30022 0x2400e8007004e 0x125402280d08017 0x1c01380090016) (w 0x96c5438342800f 0x1c21a84130512 0x1e002801d004e 0x84c00282430255)) (q (w 0x437580130cfe 0x144411802c8013 0x7940c7802b009a 0x10542da81370206) (w 0x67c0cc842f096a 0x4c33f82130012 0x1bd437787010df2 0x1400180010dd6))) (q (q (w 0x1c09c400b800e 0x19401a80828023 0x6942c183b90092 0x6606780990ac2) (w 0x760058007000a 0x7e003800b00aa 0x7400f8031001d 0x2e003800b019e)) (q (w 0x1c0a00ec007019d 0x7e009867f028e 0x1bbc00486f31662 0x2600380030002) (w 0x6600380050032 0x2e004800b0602 0x2c0078393085d 0x24067801910c6))))) (q (q (q (q (w 0x8a004c007000a 0xbc051821509ea 0x33c1dc804900ca 0x1c0008009004a) (w 0x60c09e400b800a 0x18418f80b907de 0xc04680470452 0x940678011045e)) (q (w 0x1400380010012 0x20424a400f8016 0xb44246854b02ba 0x2e3418389770782) (w 0x4012800f008a 0x1400880090016 0x2c022800f0082 0x1bba004c0030012))) (q (q (w 0x443798003003e 0x6000801d0df6 0xe40e9820705f9 0x1400480070002) (w 0xe40fa8207007e 0x240008007000a 0x14c409289628017 0x18ea007c09900b2)) (q (w 0x10bc0e9816500ae 0x4067805d096a 0x4443180070016 0x460028009040e) (w 0x12d400781d300ad 0xf4c26d8474801f 0x104c020830700ae 0xc008800f008a)))) (q (q (q (w 0x1c0058001019e 0x14004820710c6 0xc257806e8007 0x1c0048001032a) (w 0xe2788001800a 0x2002c4f30001 0x26c0004007812a 0x2e07780008013)) (q (w 0x2007c6ad0001 0x2ba4000401195ee 0x611380008033 0x6400781470d51) (w 0x884126401d8012 0x4e009867f0e06 0x8ac331401f80da 0xa8433240238552))) (q (q (w 0xa12012c21b11fe 0x943b386891316 0x16340cc85bf0046 0x67432a40238132) (w 0x12fc0ed86770ce2 0x12d43af8652804f 0x9c00940218042 0x744064013917e)) (q (w 0x2401980278b8a 0x52015c0030053 0x7c011807d014e 0x84009831902ca) (w 0xc00280990b1a 0x1c01580610002 0x3406982c08027 0x9a00ac0bf0cb2))))))) (q (q (q (q (w 0xbfc01040238012 0xac0308013000e 0x176a009c001000e 0x234400f4027802e) (w 0x128c0c682330442 0xe14439401f8042 0xae0478089038e 0x9c004801d0b89)) (q (w 0x21541d585bf01f2 0x1c1c683cf1492 0x40018013000a 0x2642c6801e803b) (w 0xa640128684803f 0x9611781a9063e 0x16fc0118033003e 0x7e002800710aa))) (q (q (w 0x215401085bf0049 0x5c00d802b03a6 0x7400f80290082 0x1c00080130006) (w 0x6e40064005800a 0xf400486590d3e 0x1c01b80610002 0x30c00a4007800a)) (q (w 0x240008007007a 0x1712000c005006e 0xc00682e701e2 0x9dc01b83d300f6) (w 0x2440683b1071a 0x401e800f0032 0x6144064001800a 0x4400780190012)))) (w 0x2c002803d0002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h32 h55 h59 h61 h75 h79 h80 h95 h96 h97 h112 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1452,Z2610,Z3848⟩,⟨Z588,Z1799,(R Z2881 u55 55),Z3945⟩,⟨(R u18 Z974 18),(R u112 Z2052 112),(R Z3199 u61 61),Z4048⟩,⟨Z1236,Z2259,Z3613,Z4153⟩⟩,⟨⟨Z146,(R u32 Z1516 32),Z2652,Z3879⟩,⟨(R u77 (R Z669 u69 69) 77),Z1866,(R u125 Z2943 125),Z3985⟩,⟨Z1032,Z2096,Z3324,Z4083⟩,⟨(R u18 Z1290 18),(R u125 Z2308 125),Z3680,(R u18 Z1290 18)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R u32 Z1631 32),Z2691,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2991,Z4010⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3488,Z4111⟩,⟨(R Z1364 u59 59),(R Z2380 u126 126),Z3741,(R Z1364 u59 59)⟩⟩,⟨⟨Z472,Z1751,Z2761,Z3926⟩,⟨Z923,(R u71 Z1988 71),(R (R Z3120 u123 123) u128 128),Z4029⟩,⟨(R u32 Z1187 32),Z2198,Z3543,Z4129⟩,⟨Z1404,Z2525,Z3813,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1473 u13 13) u61 61),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨(R (R Z612 u75 75) u80 80),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨(R u82 Z997 82),Z2060,(R u63 Z3236 63),Z4054⟩,⟨Z1248,(R u112 Z2266 112),Z3617,(R Z4157 u126 126)⟩⟩,⟨⟨(R Z190 u66 66),(R u63 (R u32 Z1560 32) 63),Z2656,Z3883⟩,⟨(R u77 Z704 77),Z1875,(R Z2962 u123 123),Z3994⟩,⟨Z1044,(R Z2112 u97 97),Z3331,Z4093⟩,⟨(R u18 Z1303 18),(R u125 (R u77 Z2312 77) 125),Z3686,(R u18 Z1303 18)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2700,Z3912⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R Z3017 u126 126),Z4014⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3495,Z4116⟩,⟨(R (R Z1389 u95 95) u123 123),(R u112 Z2472 112),Z3773,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z509 u66 66),Z1766,Z2776,Z3932⟩,⟨Z937,Z2014,(R u127 (R u125 Z3161 125) 127),(R Z4033 u126 126)⟩,⟨Z1192,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3564,Z4141⟩,⟨(R u32 Z1412 32),Z2541,Z3827,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1502 32),Z2636,Z3864⟩,⟨(R Z617 u80 80),(R u98 Z1836 98),(R Z2911 u128 128),Z3957⟩,⟨(R u82 Z1008 82),Z2070,(R u63 Z3266 63),Z4059⟩,⟨Z1260,Z2273,Z3632,(R Z4161 u126 126)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u63 Z1571 63),Z2671,Z3895⟩,⟨(R u32 Z791 32),(R (R Z1900 u69 69) u97 97),Z2969,Z3998⟩,⟨Z1064,(R u34 Z2125 34),Z3339,(R Z4101 u126 126)⟩,⟨(R u82 Z1323 82),Z2339,Z3719,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3091,Z4018⟩,⟨(R Z1151 u55 55),Z2174,Z3505,Z4120⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3787,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z522,Z1780,Z2783,Z3936⟩,⟨Z952,Z2030,(R u127 (R u125 Z3165 125) 127),Z4039⟩,⟨(R u32 Z1200 32),Z2231,Z3578,Z4145⟩,⟨Z1428,(R u34 (R u18 Z2561 18) 34),Z3832,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1509,(R Z2644 u123 123),Z3874⟩,⟨(R u77 Z650 77),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1012 82),Z2086,(R u63 (R u32 Z3273 32) 63),Z4063⟩,⟨Z1274,(R (R Z2299 u13 13) u61 61),Z3641,Z4165⟩⟩,⟨⟨(R u71 Z336 71),(R u32 Z1623 32),Z2680,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2978,Z4006⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3437,Z4107⟩,⟨Z1343,(R u112 Z2357 112),Z3735,Z1343⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R u98 Z1740 98),(R Z2749 u119 119),Z3921⟩,⟨(R u82 Z914 82),(R (R Z1982 u7 7) u55 55),(R Z3096 u59 59),Z4024⟩,⟨(R u71 Z1161 71),(R Z2191 u59 59),Z3536,Z4125⟩,⟨(R u32 Z1399 32),Z2499,Z3800,(R u32 Z1399 32)⟩⟩,⟨⟨Z565,Z1792,Z2859,Z3941⟩,⟨Z964,Z2043,Z3195,Z4044⟩,⟨Z1215,(R u112 Z2254 112),Z3593,Z4149⟩,⟨(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),Z3839,(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1469 u61 61),(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z590,(R u34 Z1800 34),(R Z2883 u55 55),Z3947⟩,⟨(R u18 Z981 18),(R u112 Z2054 112),(R Z3200 u61 61),(R Z4049 u126 126)⟩,⟨Z1241,(R u112 Z2261 112),Z3614,Z4154⟩⟩,⟨⟨Z159,(R (R Z1549 u96 96) u126 126),Z2653,Z3880⟩,⟨Z671,Z1867,(R u125 Z2956 125),Z3986⟩,⟨Z1037,Z2102,Z3325,Z4087⟩,⟨(R u18 Z1296 18),(R u77 Z2309 77),Z3682,(R u18 Z1296 18)⟩⟩,⟨⟨Z353,(R u32 Z1632 32),Z2696,Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z2994,Z4011⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3489,Z4112⟩,⟨(R Z1366 u59 59),(R u63 Z2394 63),Z3756,(R Z1366 u59 59)⟩⟩,⟨⟨(R Z483 u2 2),Z1752,Z2762,Z3928⟩,⟨Z926,(R u71 Z1991 71),(R Z3121 u123 123),Z4030⟩,⟨Z1189,(R (R Z2217 u111 111) u123 123),Z3546,Z4130⟩,⟨(R u32 Z1406 32),(R Z2537 u97 97),Z3817,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u125 (R u77 Z1493 77) 125),Z2623,Z3860⟩,⟨(R (R Z613 u75 75) u80 80),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3954⟩,⟨(R u82 Z998 82),Z2064,(R u63 Z3246 63),Z4055⟩,⟨Z1251,(R u112 Z2267 112),Z3618,Z4158⟩⟩,⟨⟨(R Z191 u66 66),(R u63 (R u32 Z1562 32) 63),Z2664,Z3884⟩,⟨(R Z723 u80 80),Z1880,Z2965,Z3995⟩,⟨Z1046,(R Z2115 u97 97),Z3333,Z4095⟩,⟨Z1311,Z2329,Z3697,Z1311⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1669 1) 34),Z2706,Z3913⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),Z3071,(R Z4015 u126 126)⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3496,Z4117⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3774,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z510 u66 66),Z1768,Z2778,Z3933⟩,⟨Z938,Z2017,(R u127 (R u125 Z3162 125) 127),Z4034⟩,⟨(R u32 Z1196 32),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3572,Z4142⟩,⟨(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3828,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨(R u79 (R u77 Z645 77) 79),(R u98 Z1837 98),Z2912,Z3958⟩,⟨(R u82 Z1009 82),Z2076,(R u63 (R u32 Z3268 32) 63),Z4060⟩,⟨Z1264,Z2276,Z3633,Z4162⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u32 Z1617 32),Z2673,Z3896⟩,⟨(R u32 Z794 32),(R (R Z1903 u69 69) u97 97),Z2971,Z4002⟩,⟨(R Z1070 u69 69),(R u34 Z2128 34),Z3341,Z4103⟩,⟨(R u82 Z1328 82),Z2348,Z3721,(R u82 Z1328 82)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R Z3092 u59 59),Z4020⟩,⟨(R (R Z1153 u7 7) u55 55),Z2177,Z3506,Z4121⟩,⟨Z1394,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3789,Z1394⟩⟩,⟨⟨Z528,Z1789,Z2795,Z3937⟩,⟨Z960,(R u112 Z2039 112),(R u127 (R u125 Z3166 125) 127),Z4040⟩,⟨(R u32 Z1202 32),Z2233,Z3579,Z4146⟩,⟨Z1429,(R u98 (R u82 Z2577 82) 98),Z3833,Z1429⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1510,(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨Z1023,Z2091,Z3317,(R Z4064 u126 126)⟩,⟨Z1277,(R (R Z2300 u13 13) u61 61),Z3644,(R Z4166 u126 126)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u32 Z1628 32),Z2681,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2981,Z4007⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3452,Z4108⟩,⟨Z1344,(R u112 Z2359 112),Z3737,Z1344⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1742 98),Z2753,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1983 u7 7) u55 55),Z3117,Z4026⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),Z3538,Z4126⟩,⟨(R u32 Z1400 32),Z2511,Z3801,(R u32 Z1400 32)⟩⟩,⟨⟨Z569,(R Z1794 u97 97),Z2871,Z3942⟩,⟨Z966,(R u112 Z2045 112),Z3196,Z4045⟩,⟨Z1218,(R u112 Z2255 112),Z3594,Z4150⟩,⟨(R Z1442 u96 96),Z2594,Z3840,(R Z1442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1470 u13 13) u61 61),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z607,(R u34 Z1801 34),(R Z2884 u55 55),Z3949⟩,⟨(R u18 Z983 18),(R u112 Z2055 112),(R Z3201 u61 61),Z4051⟩,⟨Z1242,(R u112 Z2262 112),Z3615,Z4155⟩⟩,⟨⟨Z172,(R (R Z1550 u96 96) u126 126),Z2654,Z3881⟩,⟨(R Z694 u13 13),Z1868,(R u125 Z2957 125),Z3989⟩,⟨Z1038,Z2103,Z3327,Z4088⟩,⟨(R u18 Z1297 18),(R u125 Z2310 125),Z3683,(R u18 Z1297 18)⟩⟩,⟨⟨(R u71 Z386 71),(R u34 (R u1 Z1663 1) 34),Z2697,Z3910⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z2995,Z4012⟩,⟨(R u18 Z1095 18),(R u98 Z2157 98),Z3491,(R Z4113 u126 126)⟩,⟨(R Z1367 u59 59),(R u63 Z2396 63),Z3763,(R Z1367 u59 59)⟩⟩,⟨⟨Z486,Z1763,Z2767,Z3929⟩,⟨Z934,(R (R Z2005 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨(R u32 Z1190 32),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3553,Z4131⟩,⟨(R u32 Z1407 32),(R Z2538 u97 97),Z3823,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z1500,Z2624,Z3861⟩,⟨(R (R Z614 u75 75) u80 80),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z3955⟩,⟨(R u82 Z1000 82),Z2065,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4057⟩,⟨Z1254,(R u112 Z2268 112),Z3619,Z4159⟩⟩,⟨⟨(R u1 Z200 1),(R u63 Z1566 63),Z2665,Z3885⟩,⟨Z788,Z1881,Z2966,Z3996⟩,⟨Z1051,Z2117,Z3335,Z4097⟩,⟨(R u82 Z1316 82),Z2335,Z3716,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1714 34),Z2710,Z3914⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3086,(R Z4016 u126 126)⟩,⟨Z1129,Z2170,Z3498,Z4118⟩,⟨(R (R Z1391 u75 75) u123 123),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3784,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨Z516,Z1777,Z2779,Z3934⟩,⟨Z940,Z2018,(R u127 (R u125 Z3163 125) 127),Z4036⟩,⟨(R u32 Z1197 32),Z2223,Z3574,Z4143⟩,⟨Z1423,(R u34 (R u18 Z2557 18) 34),Z3829,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1504 32),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1838 98),Z2921,Z3959⟩,⟨(R u82 Z1010 82),Z2077,(R u63 Z3269 63),Z4061⟩,⟨Z1265,Z2277,Z3637,Z4163⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u32 Z1618 32),Z2678,Z3899⟩,⟨(R (R Z799 u15 15) u48 48),Z1905,Z2972,Z4004⟩,⟨(R Z1074 u69 69),(R u34 Z2131 34),Z3415,Z4104⟩,⟨(R u82 Z1329 82),Z2349,Z3722,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1737 98),(R u125 Z2734 125),Z3918⟩,⟨(R u82 Z910 82),Z1958,(R Z3093 u59 59),Z4022⟩,⟨(R (R Z1154 u7 7) u55 55),Z2179,Z3517,Z4122⟩,⟨(R u32 Z1395 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3791,(R u32 Z1395 32)⟩⟩,⟨⟨Z532,Z1790,(R Z2804 u126 126),Z3938⟩,⟨Z961,Z2040,(R (R u125 Z3175 125) u126 126),Z4042⟩,⟨Z1205,(R u112 Z2250 112),Z3589,Z4147⟩,⟨Z1430,(R u98 (R u82 Z2583 82) 98),Z3835,Z1430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u79 (R u77 Z657 77) 79),Z1852,(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z1025,Z2093,Z3318,Z4079⟩,⟨Z1286,(R (R Z2301 u13 13) u61 61),Z3665,(R Z4167 u126 126)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u32 Z1629 32),Z2682,Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z2989,Z4008⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3458,Z4109⟩,⟨Z1355,(R u112 Z2368 112),Z3738,Z1355⟩⟩,⟨⟨Z460,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z3923⟩,⟨Z917,(R (R Z1984 u7 7) u55 55),(R (R Z3118 u123 123) u128 128),Z4027⟩,⟨Z1182,(R Z2195 u59 59),Z3540,Z4127⟩,⟨(R u32 Z1401 32),Z2512,Z3803,(R u32 Z1401 32)⟩⟩,⟨⟨Z572,(R Z1795 u97 97),Z2872,Z3943⟩,⟨Z967,(R u112 Z2046 112),Z3197,Z4046⟩,⟨(R Z1229 u96 96),(R u112 Z2256 112),Z3595,(R Z4151 u126 126)⟩,⟨(R Z1446 u96 96),Z2598,Z3841,(R Z1446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1471 u13 13) u61 61),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z611,(R u34 Z1802 34),Z2898,Z3950⟩,⟨(R u18 Z985 18),(R u112 Z2057 112),(R u63 Z3235 63),Z4053⟩,⟨Z1247,Z2265,Z3616,Z4156⟩⟩,⟨⟨Z184,(R u63 (R u32 Z1557 32) 63),Z2655,Z3882⟩,⟨(R Z695 u13 13),Z1872,Z2958,Z3991⟩,⟨Z1043,Z2106,Z3328,Z4091⟩,⟨(R u18 Z1299 18),(R u77 Z2311 77),Z3684,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z405 u80 80),(R u34 (R u1 Z1666 1) 34),Z2699,Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R Z3016 u126 126),Z4013⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3493,Z4114⟩,⟨(R (R Z1388 u75 75) u95 95),(R u63 Z2399 63),Z3765,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z498,Z1764,Z2768,Z3930⟩,⟨Z935,Z2011,(R Z3123 u128 128),Z4032⟩,⟨(R u32 Z1191 32),(R (R Z2220 u75 75) u123 123),Z3559,(R Z4132 u126 126)⟩,⟨(R u32 Z1411 32),(R Z2539 u97 97),Z3826,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1501 32),Z2630,Z3862⟩,⟨(R (R Z616 u75 75) u80 80),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨(R u82 Z1007 82),Z2067,(R u63 Z3265 63),Z4058⟩,⟨Z1259,Z2269,Z3620,Z4160⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1568 63),Z2670,Z3886⟩,⟨(R u32 Z789 32),Z1892,Z2968,Z3997⟩,⟨Z1053,(R u34 Z2122 34),Z3337,Z4099⟩,⟨(R u82 Z1322 82),Z2337,Z3718,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3087,Z4017⟩,⟨Z1130,Z2171,Z3500,Z4119⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3786,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z521,Z1778,Z2782,Z3935⟩,⟨Z948,Z2021,(R u127 (R u125 Z3164 125) 127),Z4038⟩,⟨(R u32 Z1199 32),Z2226,Z3575,Z4144⟩,⟨Z1424,(R u34 (R u18 Z2560 18) 34),Z3830,Z1424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1507,(R Z2643 u119 119),Z3873⟩,⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1839 98),Z2922,(R Z3960 u126 126)⟩,⟨(R u82 Z1011 82),Z2080,(R u63 (R u32 Z3271 32) 63),Z4062⟩,⟨Z1273,(R Z2297 u61 61),Z3639,(R Z4164 u126 126)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u32 Z1620 32),Z2679,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z2977,Z4005⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3427,Z4106⟩,⟨Z1341,(R u112 Z2356 112),Z3733,Z1341⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R u98 Z1739 98),(R u125 Z2735 125),Z3920⟩,⟨(R u82 Z912 82),(R Z1979 u55 55),(R Z3094 u59 59),Z4023⟩,⟨(R (R Z1155 u7 7) u55 55),Z2183,Z3525,(R Z4123 u126 126)⟩,⟨Z1398,Z2488,Z3794,Z1398⟩⟩,⟨⟨(R Z533 u15 15),Z1791,(R Z2805 u126 126),(R Z3939 u126 126)⟩,⟨Z963,(R u112 Z2042 112),Z3194,Z4043⟩,⟨Z1212,Z2252,Z3591,Z4148⟩,⟨Z1440,(R u98 (R u82 Z2586 82) 98),Z3837,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 Z1515 32),Z2647,Z3877⟩,⟨(R u79 (R u77 Z660 77) 79),Z1854,(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨Z1027,Z2094,Z3319,Z4081⟩,⟨Z1288,(R (R Z2302 u13 13) u61 61),Z3670,Z1288⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u32 Z1630 32),Z2690,Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2990,Z4009⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3473,Z4110⟩,⟨(R Z1363 u59 59),(R u112 Z2370 112),Z3739,(R Z1363 u59 59)⟩⟩,⟨⟨Z469,Z1746,Z2756,Z3924⟩,⟨Z922,Z1985,(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨(R u32 Z1184 32),(R Z2196 u59 59),Z3542,Z4128⟩,⟨Z1403,Z2513,Z3806,Z1403⟩⟩,⟨⟨Z575,(R Z1796 u97 97),(R Z2880 u55 55),Z3944⟩,⟨(R u18 Z971 18),(R u112 Z2051 112),(R Z3198 u61 61),Z4047⟩,⟨Z1235,Z2257,Z3596,(R Z4152 u126 126)⟩,⟨Z1447,Z2604,Z3847,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
