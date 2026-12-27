import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2575318 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102266258800686) (lf 90119) (lf 90119)) (lf 12416524455) (lf 15906513101) (lf 25099698290)) (node (node (lf 11745222795) (lf 133054732320846) (lf 11745222795) (lf 11745222795)) (lf 12953460909) (lf 1728711) (lf 3440927)) (node (lf 32437673615379) (lf 33539064422427) (lf 9298167940976811344028) (lf 3408225)) (node (lf 53330676293663) (lf 680003) (lf 1135039063399366828) (lf 131951596797976))) (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 1071970524325265550) (lf 16846119099)) (node (node (lf 14027071631) (lf 136354475212896) (lf 14027071631) (lf 14027071631)) (lf 16308986035) (lf 16711753881) (lf 3408175)) (node (lf 120409073885339) (lf 35738222026781) (lf 1876069) (lf 3391851)) (node (lf 106113677893785) (lf 1876169) (lf 132506789224625) (lf 131951865233436))) (node (node (node (lf 2885787659) (lf 12885729344) (lf 2885787659) (lf 2885787659)) (lf 12685025453) (lf 15101206735) (lf 1139548161054572732)) (node (node (lf 10403094675) (lf 133057014022256) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 1810525) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 130857454813382) (lf 3342709)) (node (lf 1859747) (lf 7047028807) (lf 138005152948451) (lf 10604068894))) (node (node (node (lf 13758472331) (lf 868419) (lf 13758472331) (lf 13758472331)) (lf 35737416622125) (lf 133605361361107) (lf 3547567)) (node (lf 1252013892092182534) (lf 11511308765289616048152) (lf 139103322218715) (lf 3359055)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 9150666052578913616040) (lf 3383707)) (node (lf 11745435815) (lf 120410416455883) (lf 68727329415253) (lf 14631067738)))) (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 15906480269) (lf 8121032761)) (node (node (lf 13892706439) (lf 14630559834) (lf 13892706439) (lf 13892706439)) (lf 132504104607913) (lf 1745049) (lf 3178789)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 1843297) (lf 3514795)) (node (lf 53330676293657) (lf 1728707) (lf 16175194319) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 837764100167843978) (lf 53331750412361) (lf 1711436585663037532)) (node (node (lf 936836692953890952) (lf 16107044965) (lf 936836692953890952) (lf 936836692953890952)) (lf 1482805) (lf 1558296054712647706) (lf 3162419)) (node (lf 120407194820747) (lf 68723570860061) (lf 958565) (lf 3244397)) (node (lf 123708011454621) (lf 1026937276964864194) (lf 1085498367650955440) (lf 10603487262))) (node (node (node (lf 10403029131) (lf 133053792796736) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 16174948557) (lf 2048238)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 12416606375) (lf 53332555816989) (lf 3522881)) (node (lf 121506840682651) (lf 106115557138589) (lf 130857051930790) (lf 3309943)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 134706483585203) (lf 138549069316126))) (node (node (node (lf 11611119757) (lf 16241279043) (lf 11611119757) (lf 11611119757)) (lf 62126769446959) (lf 133605361344659) (lf 3293453)) (node (lf 10268876937) (lf 12953526441) (lf 139103053766861) (lf 3539279)) (node (lf 87971601793166) (lf 1441187618913452064) (lf 1630362445917470762) (lf 10939990040)) (node (lf 11745419399) (lf 981897982156300482) (lf 112434528969722038816768052) (lf 1335397)))) (node (node (node (node (lf 1204363) (lf 15369355310) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 1504246261309063182) (lf 16712114361)) (node (node (lf 113810124955787) (lf 133055537627226) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 2040009) (lf 3309861)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1585320401323032608) (lf 3260771)) (node (lf 123705863954589) (lf 696387) (lf 16040714415) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 62128917192777) (lf 139105067245757)) (node (node (lf 936845490254872712) (lf 16643981413) (lf 936845490254872712) (lf 936845490254872712)) (lf 4094107701) (lf 138003542139091) (lf 3359035)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 2007269) (lf 3375473)) (node (lf 8265006124671624773784) (lf 13893181639) (lf 7852679251) (lf 105563719991326))) (node (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 16175079633) (lf 3227907)) (node (lf 10182981059645284720658) (lf 1507494) (lf 68725987057749) (lf 3227973)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 13282160193960214593576) (lf 3187075)) (node (lf 1876137) (lf 14027399305) (lf 133605898215603) (lf 12483584058))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 11879702701) (lf 7852433491) (lf 3522841)) (node (lf 828750302635262088) (lf 16711622825) (lf 123709890928797) (lf 3342675)) (node (lf 10738720910) (lf 106115288670369) (lf 68727060930667) (lf 10201096216)) (node (lf 1384489) (lf 1679437) (lf 139104664576181) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 136351119769646) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 1071971074416656582) (lf 16980599003)) (node (node (lf 113811198697607) (lf 15369764960) (lf 113811198697607) (lf 113811198697607)) (lf 12148170899) (lf 15101239449) (lf 3309863)) (node (lf 102814874558611) (lf 1126002723126591642) (lf 123709823778976) (lf 3211625)) (node (lf 12953329823) (lf 1679555) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 11342651529) (lf 13087801408) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 123709085573321) (lf 139104664395965)) (node (node (lf 5570224147) (lf 16107044970) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 990912328639266970) (lf 3522875)) (node (lf 8043618171440365453450) (lf 106115557187757) (lf 16040878279) (lf 3506545)) (node (lf 811043) (lf 13893165191) (lf 7718330451) (lf 119857371365406))) (node (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (lf 1071953480082866318) (lf 12470512450370236071954) (lf 3350935)) (node (lf 954862087250813074) (lf 66524816023605) (lf 68725987057693) (lf 3293511)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 16175145129) (lf 3416479)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 1099011914909499570) (lf 1597603))) (node (node (node (lf 43432789794823) (lf 13825253454) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 1810645) (lf 3391773)) (node (lf 50029859676187) (lf 106115288604825) (lf 139103053717661) (lf 3490139)) (node (lf 35736342749213) (lf 106115221553312) (lf 139104396091597) (lf 123155503644696)) (node (lf 3825606697) (lf 14832738507) (lf 9150688575524852891828) (lf 16643981347))))) (node (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (lf 11342766217) (lf 14027432077) (lf 2039929)) (node (node (lf 13892706443) (lf 136353267253326) (lf 13892706443) (lf 13892706443)) (lf 132504104607917) (lf 1720518) (lf 3473695)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3440993)) (node (lf 35736342732825) (lf 811075) (lf 1080994217999302828) (lf 133051108442136))) (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 1712209) (lf 1135045111048782010)) (node (node (lf 14027202701) (lf 138553498501216) (lf 14027202701) (lf 14027202701)) (lf 16308920467) (lf 1117015867118911640) (lf 3457327)) (node (lf 102815008776339) (lf 68723839311931) (lf 827491) (lf 3457387)) (node (lf 123705863938201) (lf 1745101) (lf 1085498367919587536) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 15369502784) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 16174948559) (lf 1139548160517701820)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 53332555817045) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 130857454813350) (lf 3162487)) (node (lf 434211) (lf 4899528713) (lf 138005152948403) (lf 131951999451166))) (node (node (node (lf 95118293049483) (lf 1597546) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688749) (lf 16309248211) (lf 3383707)) (node (lf 1253401) (lf 12953526453) (lf 123709890977949) (lf 3408207)) (node (lf 1288047087694594062) (lf 35738221944865) (lf 59930564976683) (lf 85772107743256)) (node (lf 11342766215) (lf 113813212455051) (lf 68727329415221) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 8707854109071898132620) (lf 1693419988130267192)) (node (node (lf 11745353871) (lf 15369715802) (lf 11745353871) (lf 11745353871)) (lf 16174686377) (lf 1843401) (lf 3195173)) (node (lf 50031738707987) (lf 103916399648923) (lf 53332555735073) (lf 3539297)) (node (lf 88521357631641) (lf 1859779) (lf 16175194287) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 62127843434569) (lf 1711436585663037500)) (node (node (lf 936845489046913160) (lf 16108003440) (lf 936845489046913160) (lf 936845489046913160)) (lf 3825639475) (lf 1558296054712582170) (lf 3309875)) (node (lf 120409073901723) (lf 35738221977629) (lf 1876195) (lf 3260781)) (node (lf 12953329817) (lf 1630279) (lf 1085497268139327664) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 132506252353737) (lf 3162371)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 12349489318) (lf 51133398294557) (lf 3547567)) (node (lf 121508719730843) (lf 139101174472885) (lf 1908841) (lf 3342711)) (node (lf 1417379) (lf 13490512009) (lf 138005018599635) (lf 11677319203))) (node (node (node (lf 13758603405) (lf 16241942642) (lf 13758603405) (lf 13758603405)) (lf 62126769446957) (lf 8929206032956583854226) (lf 3293461)) (node (lf 12416393365) (lf 12953526425) (lf 121510733389981) (lf 3162451)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 1433767) (lf 927853687049044106) (lf 139104933028083) (lf 1876131)))) (node (node (node (node (lf 1335435) (lf 11677810734) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 1504246261309030414) (lf 16712016057)) (node (node (lf 113811198697611) (lf 136354072559706) (lf 113811198697611) (lf 113811198697611)) (lf 63225878437907) (lf 1646745) (lf 3326245)) (node (lf 87421711769739) (lf 1126003273486450858) (lf 193520556703776) (lf 3309923)) (node (lf 10805829785) (lf 696393) (lf 1974385) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 123709085573325) (lf 139105067180253)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 121510733439131) (lf 3391803)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 15638225095) (lf 3408241)) (node (lf 319523) (lf 13893181639) (lf 7852679219) (lf 10603749406))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 8855446076609906966728) (lf 3260675)) (node (lf 86321931657363) (lf 1458342) (lf 53332555767837) (lf 3293509)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 13282196222757233557544) (lf 3219847)) (node (lf 1482925) (lf 1908937) (lf 1126034063570518226) (lf 12885426211))) (node (node (node (lf 25840603750411) (lf 16913031292) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 1745107) (lf 3244315)) (node (lf 1269787) (lf 16711622809) (lf 139103322218701) (lf 3359067)) (node (lf 10671571086) (lf 106115490054320) (lf 68726792478765) (lf 13087473688)) (node (lf 3288670247) (lf 7315529805) (lf 139104933028053) (lf 16107462768)))) (node (node (node (node (lf 873787397950750854) (lf 138550143057966) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026554891) (lf 936862535504150670) (lf 16980598971)) (node (node (lf 113811198828687) (lf 15033253984) (lf 113811198828687) (lf 113811198828687)) (lf 16308936883) (lf 16711852185) (lf 3326247)) (node (lf 120407060603027) (lf 1548349) (lf 1859683) (lf 3309929)) (node (lf 15100813471) (lf 1745091) (lf 1657386792527724592) (lf 123155772080156))) (node (node (node (lf 13490135177) (lf 113262583201856) (lf 13490135177) (lf 13490135177)) (lf 12684992683) (lf 132505178595529) (lf 139104127525053)) (node (node (lf 3422773267) (lf 16241279082) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 1126020867820241050) (lf 3277117)) (node (lf 8043618172539877081226) (lf 106115557187741) (lf 16040878247) (lf 3539313)) (node (lf 1368227) (lf 13893165191) (lf 7718330419) (lf 123155906297886))) (node (node (node (lf 7453250302387237781643) (lf 1876035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1071953480082833550) (lf 14698586323) (lf 3416479)) (node (lf 954862087519273109) (lf 35737953443865) (lf 68725718556701) (lf 3342663)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 16712016073) (lf 3473789)) (node (lf 1368103) (lf 58829174300683) (lf 1126033512673722546) (lf 13825064995))) (node (node (node (lf 43433863536647) (lf 15369617486) (lf 43433863536647) (lf 43433863536647)) (lf 12953460911) (lf 2007253) (lf 3522845)) (node (lf 32437539397651) (lf 136902151184553) (lf 139103053652125) (lf 3539291)) (node (lf 53328528793629) (lf 1597507) (lf 139104396091565) (lf 10201374744)) (node (lf 7046832169) (lf 15906480331) (lf 9298262528114529304756) (lf 16644333688))))) (node (node (node (node (node (lf 548871) (lf 11677491246) (lf 548871) (lf 548871)) (lf 15637749927) (lf 15906611405) (lf 8121131113)) (node (node (lf 10671480967) (lf 138552290541646) (lf 10671480967) (lf 10671480967)) (lf 16174686381) (lf 1843413) (lf 3490079)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3473761)) (node (lf 53328528777241) (lf 1630403) (lf 1135037413527748780) (lf 136349643374616))) (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 53331750412365) (lf 2072701)) (node (node (lf 14027202721) (lf 868453) (lf 14027202721) (lf 14027202721)) (lf 133603213598867) (lf 1794139) (lf 3506479)) (node (lf 120407194820755) (lf 68723570860085) (lf 860261) (lf 3506539)) (node (lf 12953329821) (lf 1876173) (lf 1085498367919587504) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 12885770304) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 132506252353741) (lf 1139544861982818492)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 53332555817037) (lf 3473729)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 127558517047462) (lf 3211639)) (node (lf 368681) (lf 7047094345) (lf 134706483716307) (lf 133051511095326))) (node (node (node (lf 112710479093899) (lf 16107044931) (lf 112710479093899) (lf 112710479093899)) (lf 35737416622121) (lf 14698569875) (lf 3178761)) (node (lf 10330428900450345582600) (lf 12416622745) (lf 139103053766869) (lf 3457359)) (node (lf 1288047087694561294) (lf 35737953509409) (lf 58830516477995) (lf 86871619387416)) (node (lf 1384615) (lf 120410282221707) (lf 68727597867093) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 1695823) (lf 16712114409)) (node (node (lf 13892837519) (lf 14630600794) (lf 13892837519) (lf 13892837519)) (lf 16174817457) (lf 2040033) (lf 3227941)) (node (lf 50031738707979) (lf 138001394393259) (lf 193520556802128) (lf 3162467)) (node (lf 10805829789) (lf 598083) (lf 1958095) (lf 95667980976156))) (node (node (node (lf 13355786375) (lf 12483117114) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 936845490254889100) (lf 16241279077) (lf 936845490254889100) (lf 936845490254889100)) (lf 4094074931) (lf 1558295504352788506) (lf 3326259)) (node (lf 120409073868947) (lf 68723839311925) (lf 1908965) (lf 3342701)) (node (lf 15100813465) (lf 43435608825863) (lf 1990771) (lf 95668115193886))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 15101206729) (lf 3187075)) (node (lf 945853788618653843) (lf 1507506) (lf 51133398229021) (lf 3178821)) (node (lf 103914654638229) (lf 106115557073053) (lf 66528037642313) (lf 3424633)) (node (lf 1417385) (lf 1712329) (lf 138005018599603) (lf 11678277678))) (node (node (node (lf 13758734477) (lf 16643981379) (lf 13758734477) (lf 13758734477)) (lf 62126769446953) (lf 1744981) (lf 3277079)) (node (lf 12416458905) (lf 16711688377) (lf 139103053766813) (lf 3277139)) (node (lf 10738720922) (lf 1441187618644951072) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 11745419399) (lf 981896882577490058) (lf 136905641320629) (lf 868387)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (lf 32438747504683) (lf 1504245711217672206) (lf 136905574121656)) (node (node (lf 96217938911367) (lf 138553095848026) (lf 96217938911367) (lf 96217938911367)) (lf 11289920812058490978322) (lf 2039961) (lf 3162407)) (node (lf 102815008792731) (lf 1126003273486450842) (lf 15101305041) (lf 3342691)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 62129722695761) (lf 13087506460))) (node (node (node (lf 1188989886728839174) (lf 138550948364346) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 7315365933) (lf 132505178595533) (lf 139105067180221)) (node (node (lf 1812127763) (lf 16912449637) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 138003407855819) (lf 3473723)) (node (lf 8043618172539944263826) (lf 95509714816837451367415836) (lf 16040927399) (lf 3457393)) (node (lf 352291) (lf 1646791) (lf 64329148555315) (lf 13087522846))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 1728595) (lf 3293443)) (node (lf 99516339658901) (lf 1515577) (lf 68725987057741) (lf 3342661)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 16712081641) (lf 3375485)) (node (lf 1876141) (lf 1646729) (lf 1126034063570518194) (lf 12886237248))) (node (node (node (lf 43432789794827) (lf 119860592590926) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783081) (lf 14832804051) (lf 3277083)) (node (lf 17044376608779) (lf 106115288703129) (lf 123709890863261) (lf 3391835)) (node (lf 1318945) (lf 106115490054304) (lf 110016824868412175078228012) (lf 113259898847256)) (node (lf 3825541159) (lf 7315496973) (lf 139104933028021) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 1071971074416656526) (lf 16846315739)) (node (node (lf 7600842271574514024582) (lf 131956428636256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 133603213615283) (lf 16711950537) (lf 3244331)) (node (lf 102814874558603) (lf 35738222026805) (lf 13060808269526108487714) (lf 3342697)) (node (lf 123708011454623) (lf 1679561) (lf 1657386792259289136) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 119859653066816) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 14027448521) (lf 1139548161054703836)) (node (node (lf 5570256915) (lf 16643981418) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 1126020867820175514) (lf 3350935)) (node (lf 1286173) (lf 139101174472891) (lf 15235342503) (lf 3277173)) (node (lf 1400995) (lf 1630343) (lf 7718199347) (lf 10604027934))) (node (node (node (lf 1207006484530044938) (lf 1597541) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 1071952929991475342) (lf 16309199059) (lf 3482023)) (node (lf 17044108140563) (lf 66524816023593) (lf 123709890978005) (lf 3162443)) (node (lf 1302559) (lf 9298023808193998979228) (lf 16712016041) (lf 3506557)) (node (lf 1324080283297005574) (lf 99739700883462732043010058) (lf 2007157) (lf 13825761358))) (node (node (node (lf 43433863667727) (lf 13825294414) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607919) (lf 1745045) (lf 3359007)) (node (lf 50029725442067) (lf 9150449853405299277976) (lf 9298167940976811344076) (lf 3318163)) (node (lf 35736342749209) (lf 581699) (lf 132507057627309) (lf 15369175064)) (node (lf 7046897705) (lf 13758980237) (lf 9298276040562678857908) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087653934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 14832738445) (lf 8121131065)) (node (node (lf 11745222791) (lf 123159932829786) (lf 11745222791) (lf 11745222791)) (lf 12953460905) (lf 2040021) (lf 3522847)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3490145)) (node (lf 53330676293661) (lf 1663171) (lf 1974511) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 783720904639398026) (lf 62127843434573) (lf 68726792364093)) (node (node (lf 792721504878035080) (lf 1876074) (lf 792721504878035080) (lf 792721504878035080)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3522863)) (node (lf 102815008776331) (lf 68723570860077) (lf 893029) (lf 3539307)) (node (lf 15100813469) (lf 1876181) (lf 1085498367919390896) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 131954281152576) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 15101206733) (lf 2056431)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 68725987057755) (lf 3506497)) (node (lf 103914654638235) (lf 139100906021021) (lf 130857454583974) (lf 3252619)) (node (lf 434217) (lf 1646791) (lf 134706483716275) (lf 136350046027806))) (node (node (node (lf 112711552835723) (lf 16107724912) (lf 112711552835723) (lf 112711552835723)) (lf 62125695688745) (lf 16309182611) (lf 3244301)) (node (lf 10805780629) (lf 16711622837) (lf 121510733455517) (lf 3490127)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 1630362445917470794) (lf 10200834072)) (node (lf 11342766215) (lf 120410416439435) (lf 68727597867061) (lf 1876003)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 15637881001) (lf 1504246261309063238) (lf 136905641238713)) (node (node (lf 96217938911371) (lf 131956025983066) (lf 96217938911371) (lf 96217938911371)) (lf 8855301943827497320616) (lf 1843353) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 138001260044443) (lf 193520556802080) (lf 3195235)) (node (lf 106113677910173) (lf 630851) (lf 1958063) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 62128917192781) (lf 1711436585126035516)) (node (node (lf 936845490254889096) (lf 16242221170) (lf 936845490254889096) (lf 936845490254889096)) (lf 7852171315) (lf 121510733439179) (lf 3211577)) (node (lf 120409073868939) (lf 35738221912093) (lf 1941733) (lf 3285391)) (node (lf 15101075617) (lf 1468213065706651654) (lf 7852679267) (lf 102265185058846))) (node (node (node (lf 10403045515) (lf 13825065027) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 16174948553) (lf 3195139)) (node (lf 15944596496403) (lf 12349489318) (lf 68725718605853) (lf 3195205)) (node (lf 121508719763613) (lf 139101174472877) (lf 66528037642281) (lf 3449251)) (node (lf 1482921) (lf 15638077641) (lf 138005018468531) (lf 12482723875))) (node (node (node (lf 112711552966797) (lf 16644595832) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 6241820755) (lf 3293463)) (node (lf 12416393353) (lf 12416524441) (lf 139103322218709) (lf 3293523)) (node (lf 87971601793166) (lf 106115557171377) (lf 1941613) (lf 105563317338136)) (node (lf 1368199) (lf 981897982089117834) (lf 139104664576213) (lf 1335402)))) (node (node (node (node (lf 1335443) (lf 133052584837166) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 113813078204559) (lf 16980599027)) (node (node (lf 113810124955783) (lf 15033213024) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 16711950549) (lf 3211559)) (node (lf 120407194837147) (lf 1126003273486385306) (lf 15101304993) (lf 3178857)) (node (lf 123705863954585) (lf 1646787) (lf 1657386792527921232) (lf 113260167282716))) (node (node (node (lf 10268778631) (lf 12885450816) (lf 10268778631) (lf 10268778631)) (lf 7315234829) (lf 14027448525) (lf 139104664527037)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 1126020867820241098) (lf 3506491)) (node (lf 8043618172539944263818) (lf 106115557187765) (lf 15637995687) (lf 3482023)) (node (lf 417827) (lf 1695943) (lf 64329148424243) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 15033172035) (lf 13624369291) (lf 13624369291)) (lf 1071953480082866342) (lf 63228026200147) (lf 3326211)) (node (lf 117108525703317) (lf 35737953542169) (lf 53332555702301) (lf 3211591)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 16175145161) (lf 3391869)) (node (lf 1876149) (lf 1663051) (lf 1126034063570387122) (lf 1335363))) (node (node (node (lf 25840603750407) (lf 123159127523406) (lf 25840603750407) (lf 25840603750407)) (lf 11879702697) (lf 16443416787) (lf 3293467)) (node (lf 32437673631771) (lf 136902151184565) (lf 139103322218653) (lf 3473755)) (node (lf 18144022470681) (lf 106115489988768) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 7046766631) (lf 14027432139) (lf 9298276040563618513076) (lf 16241680498)))) (node (node (node (node (lf 1543626759) (lf 12482797626) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 1071971074416623758) (lf 16846315707)) (node (node (lf 11879587983) (lf 133055940280416) (lf 11879587983) (lf 11879587983)) (lf 12550824083) (lf 15101141145) (lf 3359023)) (node (lf 120407060603019) (lf 35738222026797) (lf 1089996469384528034) (lf 3359083)) (node (lf 10805813401) (lf 1745097) (lf 132507057660081) (lf 10469851164))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 132506252353743) (lf 1139548161054703804)) (node (node (lf 5570453523) (lf 16912449642) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 1126020317460381850) (lf 3375425)) (node (lf 51131384602653) (lf 103916399665309) (lf 16040648871) (lf 3309941)) (node (lf 1466531) (lf 1646665) (lf 63228563054643) (lf 15369224222))) (node (node (node (lf 10537246859) (lf 1876163) (lf 10537246859) (lf 10537246859)) (lf 1450033) (lf 14295916691) (lf 3514795)) (node (lf 17044108140551) (lf 66524816023577) (lf 123709890977997) (lf 3244363)) (node (lf 17044242358287) (lf 1581121) (lf 136905372803241) (lf 3539325)) (node (lf 11745435815) (lf 99740291179273090748661770) (lf 68727597867123) (lf 14630469667))) (node (node (node (lf 10671480971) (lf 131955220676686) (lf 10671480971) (lf 10671480971)) (lf 16174686383) (lf 16443482325) (lf 3408159)) (node (lf 50031738724379) (lf 1531963) (lf 8265136760400524181660) (lf 3375457)) (node (lf 53328528793625) (lf 614467) (lf 139104127393965) (lf 10201415704)) (node (lf 11879653543) (lf 14832771277) (lf 991347) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x103a2bac5270ae9 0xf341d448cd885a 0x19f63b0867c919f 0x1d8435f48d18d7e) (w 0x2356084816091a7 0xdb4364c6610d91 0xdb432f86c691af 0x3cc18a48d98d0a)) (q (w 0x1d363a7874c91b7 0x424413474f8d86 0x237e1e684a291bb 0x1a7a470c4930751) (w 0x60428948e38ec2 0x239e33e86fe91cb 0x1bfc358c7610d61 0x1b4c37e869091d3))) (q (q (w 0x1a7a475c3950392 0xb5416648ed91a6 0x816102856091df 0x233a478c463096d) (w 0x23ce20f88cf87ee 0xea247ac7610e61 0x176a21ec437087a 0x198434348f7818e)) (q (w 0x23e647187308d0f 0x1e8247dc26906d9 0x1a0a47ec88f0992 0x1e8247fc6a30e6e) (w 0xc843cc49018642 0x4240b1490386d2 0x1082483c181120b 0x86412748f391e6)))) (q (q (q (w 0x6fc152801a9213 0x2436220841e9217 0x1aa2487c19b02e1 0x72414a86890ea2) (w 0x24461f184188d53 0x17f2489c32306cd 0xc9431549158586 0x10042d243258bce)) (q (w 0x166248bc6470b52 0xf2133c2670a9e 0x191c48849198056 0x246e47f81629223) (w 0xda40b1831b11b5 0x198c32e86bf0d06 0x18fa34fc69f0d46 0x1afa46dc23b047e))) (q (q (w 0x7ac2a1491d8d62 0x24862f585d6923f 0x592491c6190c91 0x1c02492c36b11a2) (w 0x1eb2493c7570eb2 0x1c24383492982da 0x1444496c6c71257 0x1b9639b86e4925f)) (q (w 0x1b9a498c28906f1 0x24ce35286e78e12 0x1b0249ac8e70a21 0x6a49bc7570eb2) (w 0x1bca49cc11b023e 0x24f637f893b8ec2 0x1aca49fc65f0d6d 0x250e33f89418eb2))))) (q (q (q (q (w 0x209249fc93f0df1 0x24e641087d11272 0x1f8642a87e10035 0x24e40908119023a) (w 0x251649d87549273 0x251e3ff88730035 0x1f5641c87d50035 0x1f963f288590035)) (q (w 0x1f4641087d10035 0xea24a4c3b70831 0xdda4a5c4f309de 0x25361a786430486) (w 0x186427483e10979 0x238624488e0929f 0x1a8a4a8c92d06d5 0x1b1412886a38cba))) (q (q (w 0x14c41ab863e92a7 0x25560ea81d70a5e 0x4d609b80110269 0x4c209bc4330751) (w 0x6a219c0150032 0x255e1d487eb8fd6 0x25661c38389096d 0x256e29785310c79)) (q (w 0x138428c84b7119e 0x1984353495d8c32 0x257e13783768d4f 0x19224b0c1eb05a5) (w 0x13a41d449638b1e 0x1d5e3ac875692cb 0x1a2a342c65f0d09 0x259e0e486af0ea6)))) (q (q (q (w 0x197e32f87070a21 0xe524b4c26f03b1 0x14c431f496b8d9a 0x1ffc0ec496d8a5e) (w 0x196434947ff916e 0x188432446598392 0x25be30d86488d27 0x25a24b8c12302d9)) (q (w 0x8e4189496984ea 0x17524b9c33906e6 0x25de29589758a62 0xb4a4bcc0510631) (w 0x1f824bdc1bb037e 0x25f609581270246 0x5ca4bfc5790b45 0x120a4c0c127011e))) (q (q (w 0x21224c1c3850712 0x17524c2c84b0bfe 0x254c1b549878bd6 0x262e092816c9313) (w 0x1bfc4c6c7610dc1 0x1bd24c8c413131f 0x155446249938eb2 0x265e1db841e932b)) (q (w 0xdda4ccc6e50d05 0x26761a7899b8506 0x267e0dd81bf0595 0x10641c383f90751) (w 0xaec16549a18a32 0x137c09a805a9347 0x268c4b449a587f2 0x12da4b4c99f03d6)))))) (q (q (q (q (q (w 0x163c2a3499f87ce 0x7ac12e49a383d6 0xc8c19087a6934f 0x1e8c19088309353) (w 0x1e34199881a9357 0xe141c58548935b 0x26c646c8164935f 0x259e458896705c1)) (q (w 0x26ce3e688070035 0x260c4bdc97b0035 0x21443ee801a936b 0x1e6c07c88868fbb) (w 0x14ac29885d2936f 0x94447f81649373 0xaf42e182a69377 0xcdc14b8312937b))) (q (q (w 0x14b42988614937f 0xf341e985a89383 0x271632e87349387 0x1e6c45184cf110d) (w 0x1d863b0871e938f 0xc1a4e4c3bb083d 0xdb24e5c3290432 0x23e42cc49cd92a6)) (q (w 0x12c02880a691f3 0x273e0c5816c8097 0x2746316893706d1 0xd6a4e9c11102d9) (w 0x14bc2c249d5857e 0xae415f831493af 0xda448e830493b3 0x27763a8864a93b7)))) (q (q (q (w 0x277e0e480070d12 0x25f210bc2170436 0x864129497d810a 0x93c476836a93c3) (w 0x1934325800693c7 0x193638f856a8c97 0x193238fc7570e65 0x4943f2464d8cc6)) (q (w 0x279611c82288e67 0x1acc4f3c7590d41 0x247648e830693d3 0x86440c49eb86d2) (w 0x10ec1d449ed9066 0x198633086b893df 0x1d5235cc3290f31 0x23d437049f18d62))) (q (q (w 0x1cd432e86c48dc3 0x1cd627289648cbb 0x17e247ac8f9049d 0x6447048f988f6) (w 0x27ce09684ba92cb 0x1ad44fac7370e45 0x190c163863c93ef 0x27ee10c856a93f3)) (q (w 0x15ac4fbc9f7060d 0x27fe3ac872093fb 0xc1a2cfc59f0b05 0x196e32d831b0d66) (w 0xc0a359c56f0c85 0x279c3904a018cc2 0x279e23f86428e43 0x280e1c38389097d))))) (q (q (q (q (w 0x1bae36687510dd5 0x1b3436ec7510db9 0x26ca502c39507ba 0x2c2503c0970136) (w 0x15c43174a0987aa 0x283614882cc9417 0xea2507c6431099 0x118c25f4a11890a)) (q (w 0x15c42cd4a138c3a 0x16341db8420942b 0x25262c68948942f 0x1e4250cc4df0751) (w 0xcc2414a1b8652 0x287e23c83a8943b 0x5ca510c3ff079a 0x11ec1d44a23824a))) (q (q (w 0x121424583a8944b 0x28a61208356944f 0x1462515c3b90905 0x12741d44a2d8322) (w 0x28c614882d2945f 0x2072519c1cd05f9 0x137450c4a358432 0x4de21c813689bb)) (q (w 0x10e62c4843f0831 0x1da63b987690035 0x28661bc82bf06ed 0x198e33187550c5d) (w 0xe5400389dd0d99 0x18e416385fc8d9b 0x112e22583a893bb 0xb4a51bc07f02dd)))) (q (q (q (w 0x152c30a4a398542 0xa8418c4a3b85aa 0x9041ba4a3d8c8e 0xf3428c4a3f86f2) (w 0x290e18d86429483 0x143a522c47b0c79 0xe8c281495192a2 0x1c2439c45018a02)) (q (w 0x291e23f85d28a07 0x962524c3c70905 0x239c2874a4b84f6 0x12fc1fc84ba949b) (w 0x31c1858130949f 0x187c15085da8617 0x294e3ac867e94a3 0x29560d784470a31))) (q (q (w 0x12ec25b805707d5 0x2966199836894af 0x296e15e85c90bf1 0x1bca2c2c4050b09) (w 0x1692331c4a70cc6 0x263c2864a5d8512 0x159a52fc42d0822 0xf2c01e4a618ae2)) (q (w 0x15542d443cb805a 0x29960d0837494c7 0xea237aca530de9 0x28ba529c49f0932) (w 0x11142254a2f892e 0xf6407c84aa888b 0x168c12185848897 0x1cdc37b4a678b52))))))) (q (q (q (q (q (q (w 0x1c8e2b684a70e46 0x58c39bc8e70a25 0x29ae07b816094d3 0x18f2536c61f0c91) (w 0xa401e4a6f8c2e 0x120a014c0b1015a 0x131c2554a71876e 0x15c027841c94e7)) (q (w 0x29de49e850e94eb 0x140c3834a798952 0x1c1e13685988a07 0x1c1a53dc2a10ba9) (w 0x64c0b4454f8a9e 0x263c207416980fe 0xc6c18b47078a26 0x29fe216859694fb))) (q (q (w 0x150a540c05f00b5 0x144a541c1e50ab2 0x10b440a4a858852 0x2a261a88374950f) (w 0xb42545c3470f19 0x1b541ca4a8d85de 0x2a3e49b862e8dab 0x1c2c548c6c914b1)) (q (w 0x2a56194878c9527 0xc1254bc1710f59 0x140c2864a998652 0xc4c4004a9b8b2e) (w 0x165a54ec31b0652 0x2a7e21688cd0dc2 0x1eb2550c28906e5 0xcc1684aa3811a)))) (q (q (q (w 0x2a9e216859a954b 0x2aa63c681910f59 0x150a555c20705a1 0x2abe2ae8aad83ca) (w 0x18a2368c6d10729 0x1432558c5970e3e 0xeec2a44ab38dfe 0x15041028548956b)) (q (w 0x2ade17682d0840b 0x17ac5374ab99006 0x2af630882cc9577 0x146255fc1090611) (w 0x2b0e2118ac1834e 0xe52562c1090955 0x146c2e946d38da6 0x176c15e85fc958f))) (q (q (w 0x6045514ac98ba6 0x444042801a9547 0x1eb43c6811302e2 0x5d40c081871252) (w 0x14423e6c8070f9a 0x2b362088acb931e 0x42407c8a8b1001 0x1bae37583949517)) (q (w 0x200a567c9910a25 0x1be2568c181051a 0x11e425b46f98e12 0x2b4e47483088e13) (w 0x143a379c8d30de5 0x18f440d48d39526 0x29ba549c4c1098e 0x27c43164ad59296))))) (q (q (q (q (w 0x2b662aa85a295af 0x2b6e0b6804f02e1 0xa9a101c2031231 0x14c42fc42a7837e) (w 0x17ee29885fa8bf3 0x11aa28fc1c10a3d 0x6f4114446b8712 0x89e0de82268453)) (q (w 0x24522fbc5310bed 0x14c42fe49158a62 0xfb61c383ec8bfb 0xfaa2c1c52f0b05) (w 0xe1c1f443eb870e 0xfbe1c383ee87d3 0x1582467c387119d 0x14bc2c045618a5a))) (q (q (w 0x24660df89bc8b03 0x23e24dec091140d 0x6f44f248f98a62 0x281e2988a5a93cb) (w 0x15424eec47f13b9 0xdf41d745518a4a 0xf7e1bf83de875f 0x154a1eec37f07b9)) (q (w 0x14a42f445538a4a 0xa560db82948bd3 0x11622bbc5270aed 0x6d410f44598702) (w 0x7760d981dc843f 0x167a28ec1b90a39 0x6dc354459f8a5e 0x25a61b789688d53)))) (q (q (q (w 0x28824b3c7f912cd 0x13d44d24a5b9306 0x85e0da8216934b 0x1a32ac655000d) (w 0x193c00346578cae 0x194632880068c9f 0x722003c653000d 0x1a2c0e446538d12)) (q (w 0x1a2e34681c88d13 0x722346c68f0391 0x1b3c1ca41c98d22 0x1a3e3a28600872b) (w 0x1802348c7490c01 0x1d0c30046cf8e96 0x19e63ac86788c03 0x19ea338c6cb0ce1))) (q (q (w 0x1d44386467b8d96 0x1a563a886948d97 0x1c3a300c7510c01 0x1d4c327470d8ea6) (w 0x1a263a986888c9f 0x19421cac7530729 0x1d1c34546518e8e 0x1b463a386d08d17)) (q (w 0x1caa387c72f0e21 0x1cbc00347118e5e 0x1a36397868c800f 0x19aa334c6fd0cd1) (w 0x1bf4337466b8dfa 0x19de37e86768cdf 0x1bba36cc6fd0db1 0x1bf432a46ef8dfa)))))) (q (q (q (q (q (w 0x1b4e37e86d28cab 0x1ab234dc6bd0d35 0x1af432b46ad8d7a 0x6ee0dd801a8caf) (w 0x6a0e0c1c10035 0x6fc00d41bd837a 0x72e0e5801a837f 0x6a35ec7d70035)) (q (w 0x1eac00d46fd8fd2 0x1cbe3fb801a8e57 0x6a3a1c7f30035 0x1fec00d47458f16) (w 0x6e3f7801a8e8f 0x762006c00d03b1 0x5c0ec40138026 0x7663ec81d8802f))) (q (q (w 0x147629183830a39 0x147a3a4c85f0fd5 0x11dc503451f8a56 0x1d4629889dc8e97) (w 0x1af20e0c38b0381 0x217437e46bd86f6 0x76642f81d88dfb 0x1caa2cfc4010b3d)) (q (w 0x21ac397472b8f6a 0x1d0e43387428e5f 0x1d1a3a2c7950e89 0x218c00d474790de) (w 0x1d4e20389a48037 0x1d6606583bd037d 0x2a623c5c9930dc5 0x185c32447ab81fe)))) (q (q (q (w 0x4c00681be8faf 0x1fa619083688fb3 0xa5422c86ef0d55 0x13d454a862c8fd7) (w 0x15411347ef8982 0xc5411d82268fe7 0x4406487f78632 0x2176180856a8ff7)) (q (w 0x1aaa431c65d0b35 0xb424d2c2950caa 0x11d452349dd83b6 0x175423b85da940f) (w 0x26664cc8162948f 0x3cc0b74a95882a 0x2b762558a9980e2 0x1eb256fc5870c91))) (q (q (w 0x14c1f64ae182c6 0x2842571c41f0832 0x275a508c8071022 0x2b962d185a90486) (w 0x160a573c6f50959 0x1962574c641048e 0x25142554aeb8662 0xca426780ff0c5e)) (q (w 0x2bbe038817095db 0xdda578c1ef0375 0x19741b54af3869a 0x133c2254af58646) (w 0x2b1e22a8ac695ef 0x205257cc4ad0ace 0x2a3c1b54afb95be 0x84c1508a9c951f))))) (q (q (q (q (w 0x146c5304a9d8c5e 0x2bfe079816c95fb 0x146c2ed4b018956 0x147432b87149607) (w 0x1e403a80dd160b 0x27d40b1816114c2 0x5dc37d86f70d0e 0xf6426780f90896)) (q (w 0x13d42238ac0960f 0x2c1c584c78d1583 0x1f2c402848f0ed6 0x2c1e40988150b5a) (w 0xdaa57ec9f515f9 0x2a742b5486390c6 0x1bdc49d89f50eaa 0x2bb4400819b1602))) (q (q (w 0xf6440a8571099e 0x284458387ad1026 0x10443c584ac953b 0x5c4241807108aa) (w 0x44c08889b3077a 0x2b0c0c8816d01e6 0x1eb454e878d09ea 0x204c1ec8a11160e)) (q (w 0x2b0e2c68648953b 0x202254eca9d1012 0x2c061eb83d91292 0x2a72583c0f302ad) (w 0x344d94a9d95be 0x175a585c013002e 0x2c3e1488b0d88aa 0xc54189857f0fe5)))) (q (q (q (w 0x1042588c4f30c86 0x111c50849999332 0x2c562798a549627 0x374237854d0d99) (w 0x12b43058075003e 0x1d340b181610956 0x1afc361867d1276 0x177418d8a8b06d2)) (q (w 0x20444038ad50c86 0xfc43e58805101e 0x284454e881b09e6 0x1d8457c446f85be) (w 0x18dc1b486bf1276 0x2c42366c56f0636 0x11545814a8b8542 0x12b42b38af98522))) (q (q (w 0x1ac449d8761060a 0x200419083690d7e 0x1e3407c86cd1516 0x2024237856f034e) (w 0x5d458086490b1a 0x2c5440182df0a32 0x123c3b588191026 0x206c50884f31626)) (q (w 0x1eb2237c815153a 0x2c4c28c846f0336 0x2a7440d8a1109e6 0xda43a7860a88df) (w 0x168c2ee831b0a96 0x161c2bc8ad50c86 0x2c5440182df08de 0x146424781750ed6)))))))) (q (q (q (q (q (q (q (w 0x204440388191626 0x284454e881b09e6 0x2c04409446f891a 0x1d3e50883ff0d9b) (w 0x15c440a828d0b4d 0x191c409874f15da 0x13d43c683ff080a 0x185c40d861f1002)) (q (w 0x2c023a7c46f1422 0x181c4894a8b87fe 0x1d542d387ef04be 0x1bec49d88150d92) (w 0x2a2c57684ab0ae2 0xffc20284c11032 0x1fbe27a878d01fe 0x28443f7874f1005))) (q (q (w 0x185c40d86471026 0x1d3e237861f1002 0x2832366cb130d99 0x19842d3830506e2) (w 0x15bc2b886fb102a 0x133c1948aed0956 0x6a43d6878d0212 0x133c58447ef833a)) (q (w 0x3fc5544a8b8956 0x1afc49d8a8b0212 0x200c19182df06d2 0x1b34247876b0fde) (w 0x1d3c589851902ea 0x191c50888131032 0x187c40086171036 0xa8c166446f88de)))) (q (q (q (w 0x11be246846e8d9b 0x23ba3a7c55514cd 0x97c54747ef8522 0x15542d185a90ade) (w 0x2a3e2b88aec9517 0x137c478c61d11e1 0x27fc2b34a9d87ee 0x2c0e19e86429553)) (q (w 0x28442378a9d1015 0x2c2626f8a54953b 0x69c3938a910f19 0x2a46401817514c2) (w 0x161c2d185330905 0x2b2428d8a91102a 0x2a4640988111036 0x159c1d58595081d))) (q (q (w 0xc2c2ed851b0906 0x120c1de89b28b2b 0x161c2d14b11824a 0x152c5888595102a) (w 0x26343b0874d0c16 0x51c1b486bf0d86 0x2b5432185dd0636 0xf841fd88091522)) (q (w 0x12dc16f83d707ca 0x123c231876b149e 0x14640ba8b091006 0xe8c4098811100e) (w 0x11bc40584df0c3a 0x123454e88191422 0x1656233848288df 0xdda508c3bd0905))))) (q (q (q (q (w 0x2a7612f8a918636 0x12a256ac3ab081d 0x16243244b09928a 0x2aa655486e29623) (w 0x198e2b883d90cc5 0xca407f8b090c59 0x2c4e2ff88189613 0x16dc2544b15902e)) (q (w 0xda258bc62d0f56 0x205a58cc16111a2 0x15bc2cb4b1b8bfe 0x2140b84b1d8c7a) (w 0x65e0cb8170963f 0x26ca584c4cf1611 0xdda590c129024a 0x165a591c2830672))) (q (q (w 0x2b5c3d54b258ae2 0x16c626785bd0b62 0x17cc593cae90c79 0x2ca607984bc8be7) (w 0xf5c25b4b2b87ae 0x133c07f8b16965b 0xdb432e859c962f 0x3e426784a8965f)) (q (w 0x2cce16385f89663 0xdda59ac2eb14c9 0xeac2414b3784be 0x2cee01884829673) (w 0x2cce31e8b330c85 0x17bc2608ae91525 0x2ba640388110752 0x1dac1a882eb06e9)))) (q (q (q (w 0x2cf60c0817f1006 0x1bc41d7839308b1 0x10c05e86570db6 0x233425384ab0046) (w 0x2d0622485a2967f 0x2d0e2b382310aed 0x2d02585c8111615 0x17c41aa8b0b0ab2)) (q (w 0x161c2bc8a930c86 0x2d06264878d0982 0x11625a2c18712a1 0xf6425346eb8dd6) (w 0x2d2601183ae968f 0x2d2e2168411119a 0x14325a6c1db0a85 0x195c36d4b4f9256))) (q (q (w 0x13ec1d44b518046 0x1b2437444f989f2 0x10445a4840e96a7 0x2d5622a84829693) (w 0x23345abc4a70756 0x263440983d916b3 0x10b428686ff1276 0x1cb25adc815101a)) (q (w 0x14745544b5d8cb2 0x1b4c36b87131696 0x2cf454b4aa9872a 0x24ac208851300e2) (w 0x165c3988739131a 0x204c1ec8aa90a9a 0x2064402880f0ade 0x2a5e40a842d1036)))))) (q (q (q (q (q (w 0x2a3259ec3d90e0d 0xd545858a8d83ca 0x2a5c54986430be2 0x205c57483a30946) (w 0x130c264878d1626 0x20345ad84c1098a 0x2912549c81b1012 0x2b7c5494a4588f2)) (q (w 0x29145994a939016 0x2a5e0c48368948b 0x206c54986171635 0x15c43144a939032) (w 0x161c2ab854095d3 0xa341bb4b1b876a 0x2d6e1da85409697 0x2d7e17c82f51615))) (q (q (w 0x2d862d383cf0b49 0x2d8e1de81ef0a91 0x204c1ec8b3f14bd 0x143437f898d1276) (w 0x2c4c3e58805085a 0x2d9614685a8967f 0xea431485791035 0x2044403846d08e2)) (q (w 0x2f45824b678ade 0x129c2b380430046 0x1d8420784110956 0x143437f898d1276) (w 0x4244944b0587b2 0x146c0ba8a511002 0x1d8449585670a1e 0x1bac5b387550eba)))) (q (q (q (w 0x129c07980bd08aa 0x205c402880f0956 0x17943144b678ade 0x5d43898a930da6) (w 0x1d542b3850f0a3a 0x264c49d89f50e02 0x20144078b670dee 0x129440985091032)) (q (w 0x1f5c5724b678ade 0x10945b3839d0aae 0x15bc58284230852 0xf642c387cb100a) (w 0x205c59f88151026 0x2d22582c40d1626 0x1bb436b84590726 0x8c05e80070c9e))) (q (q (w 0x104425584a70086 0x1bfc4c6893b081e 0x2b4449440238a1a 0x2b4628781750b4e) (w 0xb545b3c29b0599 0x1564142860b1616 0x20642d185a70a96 0x2b44381874d0b0e)) (q (w 0x3cc05e86eb08e2 0x201440784ab094e 0x205c40983d90b0e 0xa343e68802817b) (w 0x24ec05e47038b4e 0x1094381850f0dfe 0x2c1401184230852 0x20542c3881307b2))))) (q (q (q (q (w 0x2c4c3e58805167e 0x1c0e22e85d2817b 0x17bc3814ad188f6 0x1f5c40d47038c2e) (w 0x205c2c380bd098e 0x2aa44094b059626 0x175259fc805101e 0xf644094b698be2)) (q (w 0x15bc1df8b3f16d7 0x144c0ba8a92967f 0x15342cb87391256 0x2cfc40983d91552) (w 0x1034402880f0ade 0x131458984a50a12 0x206405e84c70986 0x15365828815085a))) (q (q (w 0xf64289898f1691 0xd4440188130f9a 0xe5436b8643077e 0x185c402880f077e) (w 0x1daa36bc815085a 0x1b241b482df033e 0xd4428988030e16 0x2a4c32181750636)) (q (w 0x130425285091032 0x13243c684c71036 0x2054216854d0dae 0x206c3c68617160a) (w 0x131426384c30992 0x2c4c40b80bd0982 0xa1c58540bd881a 0xdd41bc834b0a9b)))) (q (q (q (w 0x5d40c38803129a 0x263e08f89b28daf 0x2a4e25b84bd08ca 0x694554c28d06f1) (w 0x2cfe1fe80a8960b 0x1b5c4018b5f0ed5 0x2a236bc187030a 0xb3c1fe80ed01de)) (q (w 0x14f44678a570946 0x176c241847b078e 0x2c84063809d0bae 0x12ec02b8a111366) (w 0x205c30e8463096e 0x103440888070bfe 0x202c26085091032 0x196438e40ef817a))) (q (q (w 0x2db630e8ade96bf 0x18b45b7c9270a1d 0xda4496850e96e3 0x17fc5b6881696e7) (w 0x165c302862896eb 0x27143ab88130ae2 0x10b428687050e02 0x20640778b75102a)) (q (w 0x120a5bac0bd1016 0x2dde25b83d715aa 0x26345bb8a490e69 0x2054216850d0dfe) (w 0x118c5ba881b16da 0x201c2ff88170c3a 0x2f440588191022 0xaf458540bd81de))))))) (q (q (q (q (q (q (w 0x84601c821081df 0xf262a483c90a85 0x2dd618c8345044d 0xc5a51eca3d14d9) (w 0xc845a24b77867a 0x2de616385fc968b 0xb325bdc11d062d 0x111428c4b7d818e)) (q (w 0x2e0642e84aa96ff 0x2dfa3fdc0cb0ff5 0x155c5724b83890a 0x11ba5c2c39d0b0e) (w 0x203458a8b878916 0xa8416540bd817a 0x2e2e32c87409713 0x2e3627584e70751))) (q (q (w 0x18b416a85dd0c29 0x1c04364875706d2 0x2a2c21185110e16 0x28445904a8b8aaa) (w 0x5d44944b8f8966 0x2e460c6816c9253 0xbb41b94b93822e 0xc6c4d68803172b)) (q (w 0x1d5c2cd862f04be 0x14443828701138a 0x15c45c9878d09b2 0x2f456f8815085a) (w 0x1eb4405881b1026 0xfec24084b8972f 0x15542a085a315ca 0x5ca572c51f0c8e)))) (q (q (q (w 0x2c84572816d0142 0x15542a185410066 0x191c403851f017a 0x1444493862e9733) (w 0x1e32493c4d90652 0x10b42b889271726 0x204c4068b99102a 0x2e5c31088011036)) (q (w 0x2e4e3d6880d1016 0x1f34590802f1571 0x1eb405e816d02e2 0x20344058b9302ea) (w 0x2ae62bc863c8f9b 0x18645c9c42d15f5 0xb4415c82a6972f 0x2e6e0f78b9985a6))) (q (q (w 0x104437287050a25 0x5cc1eb8071173b 0x4945cd4b9f897a 0x2e7c590c12b1642) (w 0x202c5cb880b0c32 0x61c4a68802972f 0x2c840b646d78dae 0x1f345cb81750f5a)) (q (w 0x1f3640587ad101a 0x2054590c5870e9d 0x2044211842d172f 0x249c5c6878c973f) (w 0xf6c2a9821f077e 0x29842b4871d0d3a 0x178c2d786590d16 0x18a431781fb0466))))) (q (q (q (q (w 0x201c2b885970b36 0x1d843e5880f1022 0x1d5c38289c50dfe 0x87e26085110e02) (w 0x1a762c38a5b0e9d 0x205410f8b8f1251 0x180c4088b9f0d3a 0x206c40987ad017a)) (q (w 0x1d3e24880bc8d3b 0x1cd2494c2d506d9 0x201c3e6869d0e9e 0x202c40688171022) (w 0x1d3e23988ce8d3b 0x5fc3e6c4950ed5 0x124424383a8971f 0x2e8e2ad85409743))) (q (q (w 0x24a25adc55b16b5 0x126c1d449298d92 0xc8c1b4449b8942 0x2e9e29b82d0974b) (w 0x11945d4c11b0975 0x2a4e54983e51366 0x1e344c7c11b131d 0x143c21184d915ca)) (q (w 0x2b9640d88070a26 0xb325d5c32306d5 0xbb4141861501de 0x1c2c3648bab1006) (w 0x245c400825f15ca 0x5fc5578adf0c42 0x2e8424a83bd0ed6 0x20442c385550a82)))) (q (q (q (w 0x201c28f80bd1036 0x1204596870681df 0xbb430a4ae58756 0x26b42ee8803165b) (w 0x1e3426c862f0c52 0x2b942a281ef1526 0x1d5c2cb8ba10a96 0x144c3828701138a)) (q (w 0x2f440d8811100e 0x2e3c05e49ad885a 0xf5c4c784b8971f 0xeac24083bd0e0e) (w 0x249c2a5878d0a82 0x18844e288010b2e 0x144c4d687050c8e 0x20542168571171e))) (q (q (w 0x204c403851f01de 0x1a74406880b1036 0x263e30c8ade81df 0xaac03c829313bd) (w 0x19841b48163060a 0x168a149c6c90d0e 0x121c25b8579119e 0x15542a084811742)) (q (w 0x144a4d6c6190b0e 0x2c725c7c42d171e 0x185258ec54b0c1a 0xa4a5d6c5f505ce) (w 0xc1c1b5826d043a 0xd14401880101ee 0x15fc321831b069e 0x1e345d68b0b0456)))))) (q (q (q (q (q (w 0x15140f781e51526 0x1dac0bf8ae5163a 0x19844e28ba1092a 0x2e3c38587050d92) (w 0x201c4d68815085a 0x1f2c402880f1022 0x1a62149c619017a 0xa4c07749ad8caa)) (q (w 0x1a74406880b102e 0x3be40988070a3e 0x1dac0bf821f172d 0x2f43018b9f092a) (w 0x2044510881b1026 0x2e8210fc817100e 0x201c077821f09d2 0x203440580bd1022))) (q (q (w 0xd0432040ef8d3a 0x152c2a0421f8bea 0x2f424680ee8527 0x1a7614f82d281df) (w 0x12a2549c3550c85 0x2bd42ce4b1d927e 0x16bc3b08a6095eb 0x15c42cb8ab10e62)) (q (w 0x152c2aa8815085a 0x204c1ec8817017a 0x197a558c0ef098e 0xd54585465f8846) (w 0x108c56a4b8f86a6 0x2b562c385a30a82 0x103a5cbcba70905 0x1bfc4c6893b16ae)))) (q (q (q (w 0x2e9e2638b9f8a1a 0x20045d7c2970599 0x2c2c4a8832305ce 0x16a4142825f0516) (w 0x161c5b288030312 0x10b440a84950ed6 0xc8c4a84bb18846 0x2ec45b58ba69767)) (q (w 0x3bc05e8ab1098e 0x2e7e2168b9e9563 0x144c03881750151 0x263449582030822) (w 0xeac39887390a92 0x10043238a9f0b2e 0x1914320856f0812 0x1304264878d171e))) (q (q (w 0x2054216851f173e 0x152c30685550aba 0x2034558881b01de 0x124440388111742) (w 0x36254fc0bd092a 0x55c0ad87ad0222 0x1c1c037817502fe 0x2abc1d58b0b171e)) (q (w 0x2e9e5d6876b0a82 0x6242a283ab0e0d 0xd445c7880303ca 0x2ed60f282d09763) (w 0x19042bf86111616 0x2e9c3238bb10c86 0x2e8426084c90f1a 0x1dac24388071022))))) (q (q (q (q (w 0x2b525d3cbad092a 0x1bfc40a898d0af2 0x2e845d3850d173e 0x25fa56ac8071022) (w 0x108c21688150b0e 0x3bc54f851f15aa 0x2e844068ab11036 0x25fe4038811017a)) (q (w 0x25fa54fc93d0955 0x2f424680ef16d6 0x25fe55e85d481df 0x20140118555150d) (w 0x15c454d4a878f96 0x2a1a55ec42d1563 0x131c1ec80ef0b5a 0x185256ac0bd1026))) (q (q (w 0x143c2f6870b1252 0xa1414581891616 0x2d942d4880304be 0x108c21688150b0e) (w 0x16b43e588050046 0x16aa011c0bd01de 0x8c3b54929850a 0x204c1ec80bd092a)) (q (w 0x2a2a56acad5098e 0x2b5440d4b0b8646 0x2e3c3c64ad5901a 0x157426084c90c82) (w 0x24b42894a87950e 0x10b4401818906d2 0x1e3440a831b06a2 0x13042648b410c82)))) (q (q (q (w 0x2a1c30a802305aa 0x201c5d084950ed6 0x204c1ec85ad1022 0x3bc30b80bd0bd6) (w 0x1442011c80d15aa 0xe4c2a94a878a06 0x1a2439e87190bd2 0xadc1c9c2330d1a)) (q (w 0x166c314862f03f6 0x1c1438089c50eae 0x10b42b88abd0a1a 0xfec25b473d8b5a) (w 0x1cf457d4abd880a 0x204c30187cb101e 0x1cf6077861d017a 0x206c56ac4e91575))) (q (q (w 0x118c5d08abd0e7a 0x187405e8811100e 0x8c405880d01de 0x2e4c57284828e7b) (w 0x1dac08b87ad02fe 0x187423184950976 0x3bc40d84d90f1a 0x8c405880d017a)) (q (w 0x2e82572c73d0982 0x2bee30e8463157a 0x1cf42608ae51576 0x202c05e8811100e) (w 0xc52011c0ef0046 0x10b4592473d8542 0x2e8457d8ad495cb 0x2bee2bd863e95ab))))))))) (q (q (q (q (q (q (q (q (w 0x12a25a0c33906e5 0x1b2c329415f82be 0x8c24e846e96d7 0x2c5a011c0bd01de) (w 0x6340b740bd8652 0x32c4d940ef811a 0x15240f78a71059a 0x127632383b71222)) (q (w 0x202456188070a3e 0x2ac440a49118046 0x2e844888423086a 0x8c4048811100e) (w 0x204c309854b1036 0xedc2a04911901a 0x2340b84ab18b1a 0x5d40bf87ad162f))) (q (q (w 0x8c55888089727 0x45c046816e973f 0x5fc0c287ad0f1a 0x147c5cf4ba782ea) (w 0x18f2488c911100e 0x252424e83f907f6 0x202428f8437093b 0x20445d089110046)) (q (w 0x24463068613100e 0x2e7e403851f1561 0x244601188091222 0x26f603889bd15c1) (w 0x2b8604480831365 0xf7e4b586dd07bd 0x152c2aa8b251029 0x17ce2f983a88dbb)))) (q (q (q (w 0x12f24dec0f31379 0x4240b34bb1971a 0x24464888b1482cf 0x29c258ac0510839) (w 0xf4c1f083a908b6 0x2ede40888071292 0x2ee61eb8b55094d 0x9b432c4bbb8832)) (q (w 0xaac354426d84d6 0x108c36e8b2c977b 0x97c2cc46dd9602 0x2cb630a83730a96) (w 0xc8c40186dd1701 0x187c30e88011016 0x2b1c25346dd8ae2 0x7ec1c94ac794c2))) (q (q (w 0x7ee15b85970b36 0x2e8456383e11015 0x7ec211894907ae 0x1f2c4078811100e) (w 0x1d8449d88190b5a 0x18bc38289c50dfe 0x1c043ab86290bba 0x24ec40c86dd0ae2)) (q (w 0x1c144e286ff0ec2 0x1d5c31485dd0c5e 0x7ee40985710e02 0x202215bc1a506e9) (w 0x7ee40d802303f6 0x17a21c9c2ed06e9 0x1f3236ec6d30e7e 0x206401188091726))))) (q (q (q (q (w 0x244440681fb0a1e 0x185c56141fb902a 0x24440fd80231012 0x1cfe1fc8a1e83f7) (w 0x2e0454d84231601 0x1d5c314862f0c0a 0x1bfc380893b0ec2 0x2bf410247cb8ae2)) (q (w 0x2c045dd84930dee 0x14345c984230ed6 0x20441db87cb0a1e 0x180c40a80231012) (w 0x1874400880b1026 0x206c32486470c3e 0x1634406891103f6 0x24443eb80231012))) (q (q (w 0x7ee01188090b1a 0x168a3e5cb8b0bd1 0x16242aa894907f6 0x10d44f747cd886a) (w 0x203e46b870a9003 0x2b8246bc3b715c5 0xedc4798a7108ce 0x24441d18811100e)) (q (w 0x8c40481fb0b12 0x2a6e2318a7093df 0x24444f7858911ae 0x27be011880903f6) (w 0x10ec1d4845d14e1 0x201c4f78435886a 0x20240fd89111022 0xec457141fb8046)))) (q (q (q (w 0x24460c783768877 0x144a4f7c55914b9 0x108c2cbc5970a06 0x2b1e558854b176e) (w 0x206457ec5551561 0x105c25c4b018bfe 0xf742b344178906 0x8c580880887bb)) (q (w 0x147c2b88ac69603 0x8c40488071026 0x20340fd84c71016 0x2c02409c81b102a) (w 0x205c40388130a3e 0x87610e856c9027 0x12ec08d8a2b1365 0x1e342608463133e))) (q (q (w 0x1874011880909b2 0x206c263880b1026 0x2ad2409c80d03f6 0x11a45d4481583de) (w 0xeec2a34ab58c3a 0x100424e43bb83de 0x15745c7851f0c8a 0x2e7c5d086130c1a)) (q (w 0x204440385ff1032 0x11cc235449d902e 0x2c060648a70958f 0x1304011849d1011) (w 0x13243c68813093b 0x2e0640681fb1016 0x2e2e2a083d30409 0x2e3e1d185791665)))))) (q (q (q (q (q (w 0xf844a789bd0841 0x29c422d84650752 0xedc2c68811100e 0x2edc21183cf0e6e) (w 0x2034403851f1562 0x8c40488131702 0x16341d98ba2929f 0x204c3eb894e8767)) (q (w 0x157417886149027 0x26f61d18582929f 0x8c404858d1025 0x2e06281859c9027) (w 0x205c2ff84951031 0x202c4098ba70ed6 0x20340fd881b098e 0x23825c9c0231012))) (q (q (w 0xee44d94b9f886e 0x2b8420e841f07ce 0x13643c68b93156a 0x130440d84c71016) (w 0x8c404880d03f6 0x20444038b9e9367 0x20244098ba70ed6 0x206c263880b0046)) (q (w 0x16344d981fb101a 0x1274403c0231012 0x7ec40584c90f1a 0x1f5c403449d901a) (w 0x5d436b449d893a 0x201c491849c8daf 0x1904161854c893b 0xd444a6837506ee)))) (q (q (q (w 0x1eb455181708a9b 0x5d42a688030302 0x127432386d70f1a 0x7ec2608813100e) (w 0x8e0118809101a 0xc520fdcb87102d 0x1234589449d9216 0x8e01181fb0046)) (q (w 0xb2a0fdc93f060d 0x1b9c392454d8522 0x1b9e245894a8daf 0x17ea3c6c2430c7d) (w 0x144a3d6c61508f6 0x84c2b448079702 0x203607f84a89013 0x234a408c4c71765))) (q (q (w 0x13644a8481389b2 0x264428648d38666 0x131c4978baa927f 0x2646194862e925f) (w 0x93a2a8c5510c15 0x41432b460b91da 0xcb41b449b38202 0x18b2570c2d91547)) (q (w 0xace19683690566 0x2c4e13082650ca5 0x2e06191891d1755 0x40e08181070ca9) (w 0x2e1e27a84f10751 0x15da5c9c61f15bd 0x13245a243f387e6 0xc7416b8368973f))))) (q (q (q (q (w 0x98413281c89747 0xc5c15d8318974f 0x2ece09083169753 0xa4a5dbc3fb144d) (w 0x21c12d42938a36 0x2efe13f82589777 0x2a7e0848a9f0a19 0x972299c5330b45)) (q (w 0x27ca4f2c25b13ca 0x130428749f38c42 0xfb61fb83ec9783 0x143c5e1c93d094d) (w 0xbe617c8378978b 0xc52579c28115e5 0xd241ba4bc7854a 0x55c060815a9793))) (q (q (w 0x2f2e0cc83788183 0x169a5e6c1e104ad 0x3fc4e54bcf8482 0x2f4e07c816297a3) (w 0xca44e589f11415 0xee4044841e93e3 0x186439a84ba97ab 0x2f6630e85da97af)) (q (w 0xdaa4fbc9f70ad9 0xbcc1664bdb923a 0x23de23388f697bb 0x107a1f6c3ed083d) (w 0x118c2ed474f8e9e 0x277e11789de97bf 0xfaa5f0c0ed0945 0xb425f1c4bf149e)))) (q (q (q (w 0x6243bb4be583d6 0x2fa64f4830697cf 0x28aa5f5c2191135 0x4a43994bed88e6) (w 0x18845f588268e67 0x27262c689c897df 0x15aa4f4c9e90605 0xf4c2a34bf18e42)) (q (w 0x2fd61db854897e7 0x120a5fbc12902dd 0x2a1c50a4bf9958e 0x18fc20284fe950f) (w 0x27044594bfb8c82 0x14ac2968ab097fb 0x285c3a78a7097ff 0x1204479474f876e))) (q (q (w 0x23b41264c0188e6 0x300e1eb856c91db 0x199e328866700b9 0x301611f824900b5) (w 0x15224f4c9e904a5 0x10ea603c02f0062 0xc5221dc39d079a 0x90c2c14b7596ea)) (q (w 0x1532604c3730c7e 0x1984126830303b6 0x15542a1454d8d4e 0x30362bf86429817) (w 0x502518c1db1461 0x29ea067c0fd019e 0x23d207ec61b0bd6 0x10b42cb414184d2))))))) (q (q (q (q (q (q (w 0x23d62168b9c8b2f 0x1e5a5cec4630ba5 0x303e41187b701ee 0x20bc3e180f70f41) (w 0x304e26c850e9823 0x20ea60ac42d0821 0x1f43d84c1784d2 0x186c5814c199076)) (q (w 0x4c006872e9607 0x343e84c1b915e 0x2a3a60ec82b0026 0x6ec12b4a8f87b2) (w 0x764009800d037a 0x307600b8c1c983f 0x11aa60fc017183d 0x1caa610c4b308ea))) (q (q (w 0x308e3df800d0026 0xf6450a86e10821 0x1efc00b8c22984b 0x4c00b87d49847) (w 0x2452613c843001a 0x95a614c5d5148e 0x10044eb4c2b8b16 0x1f524ebc5a50b52)) (q (w 0x95a616c123024e 0x2c7a617c2070402 0x26c1f54c318326 0x17e204dc4bf149e) (w 0x162c2c149e793ce 0x190431f8227080a 0x89a619c64711b6 0x190c11f85830b16)))) (q (q (q (w 0x30cc32383a308fe 0x30de06382d2986b 0x1e9a2fbc9e70bed 0x4e24f3c4c70992) (w 0x11cc2514c3988c6 0x30f622285a89877 0x30fe1f584b90c45 0x1e3a620c5871385)) (q (w 0x1472621c8270992 0x103a38ac6590e2a 0xf642084c4587b2 0x312604a8172988f) (w 0x6f4232809b1445 0x4ac3108a031892 0x7a4169409b844a 0x31263098ab09447))) (q (q (w 0x21603f80851369 0x4ac4da8ac71421 0xe8c2514c4b824e 0x187c5e34c4d873a) (w 0x1e6426c8894978f 0x11e432049e793ce 0x2fe630f8bf8989f 0xdd2628c5eb0c7d)) (q (w 0xc3c12e4c53866e 0x10142c1430f8c92 0x2c362ee8b0c98ab 0x14161ce839f0a09) (w 0xde24e3c9e7138d 0x15c43e049e785f6 0x315662a864098af 0x147c2a14c598c7e))))) (q (q (q (q (w 0x11341d44c5b8c3e 0x224395444d888e 0x10b42884c5d8106 0x96c028822898bf) (w 0x81c10081cd185e 0xa141458c22985f 0x2ece1a38bb298c3 0x2e12631c33d06e5)) (q (w 0x31961cf8397088a 0x319e2aa85870b49 0x169a58ec0ff1639 0x15c0984c698b0e) (w 0x31b61448c6298d7 0x12aa637c61b15bd 0x113c1d44c7187b2 0x48431084ba889f))) (q (q (w 0x31d61a9864098e7 0x184c10783d30ac1 0x7740e3829498ef 0x2ec32a86990d56) (w 0x93c18183070042 0x1afc47186b1049a 0xc1a63cc21906ce 0x238c358824f0086)) (q (w 0xd9c63c86bf18f7 0x86463d4c798432 0x31f610c856898f7 0x150a63fc4c70f71) (w 0x119c2ed4c818aba 0x321602b813a9907 0x261a643c2ed1681 0xbb416549878c2e)))) (q (q (q (w 0x322e1e785609913 0x5b2646c2e906f1 0x32c1534c8f986e 0x22fa648c2bd0b92) (w 0x163c4d34c9387b2 0x32560288256934f 0x13bc64bc5830c89 0xd2461144ef8746)) (q (w 0x325412d4c99869a 0x326e1ce8a52992b 0x327614482831845 0x5cc09381231369) (w 0x32860c3892e993f 0x772628c61718a1 0x1c6434a8395000a 0x14940fb85530e2e))) (q (q (w 0xe5619d8374800b 0x144a26fc4df144d 0xd5c3214719885a 0x147a651c40900d6) (w 0x90c2cf451f8716 0x30860648c208b3f 0x87a2c2c52f0b09 0x161c56c421f8c36)) (q (w 0x1cfe1c3873e95b3 0x31724f7c58713dd 0x18745ef4c5d811a 0x1f6600b87d897bf) (w 0x316a5d9c61b1765 0x16345fa4c5b8c8e 0x1d661c4875897eb 0x295a652c00f11c1)))))) (q (q (q (q (q (w 0x26e45644ca792b2 0x1bae1c086ea9593 0x1b725cdc00b1735 0xdfc1ef46dd8a52) (w 0x30061c48c0087bf 0x328a469c18711a5 0x29c45f1406d80da 0x2a2e2c38a8a9947)) (q (w 0x2dda3ecc1d90fb1 0x18845fc4b778c36 0x235e2c688d697f3 0x16c23a7c58d0e9d) (w 0x101c03645b18652 0x30764158c1c80db 0x17f652385fd0ba9 0x143a654c33313a1))) (q (q (w 0x32b626c8cab9256 0x32be171834b06e5 0x95c64a823f0451 0x32c630c84bc8453) (w 0x1692659c2bb0599 0xb4a65ac52d0a5e 0x7640dd4cb78546 0x10b459e4cb98026)) (q (w 0x32f60c287909977 0x32fe2a183c90ac1 0x5b2660c1af0f75 0x18743244cc396fa) (w 0x2d7e5af8552998b 0x2f22663c53b0ba9 0x155430a4cc9831e 0x3336045890e9997)))) (q (q (q (w 0x333e30a82bd0599 0x3400980170e8d 0x5ca669c8b319a3 0xf642564c37986e) (w 0x335e1ec856c99ab 0x21325b4c61716d1 0x25143164cd9898e 0xa0c6434b319662)) (q (w 0x26fc3f9831499b7 0xc4a4dfc33703a6 0xa846144cdd8c3e 0x15ec2fb8afa99bf) (w 0x338627a8a2695f7 0x3400980170381 0xa5c3ec4ce38a56 0x339e00b81ba99cb))) (q (q (w 0x2d02674c1d90026 0x11dc2fd4ceb84de 0x1aee34686ba99db 0x12f2677c0df0cad) (w 0x2852678c6210242 0x2efa38fca0b0e3e 0xd0c6724bbf8b16 0x3392679c319062e)) (q (w 0x337267ac281050e 0xa841664cdd8542 0x78c67282cc99ef 0x33ee13686d499f3) (w 0x17dc67ec61b0c7d 0x1d2c61086408bef 0x260c1e38a1e99ff 0x34063208a1f8906))))) (q (q (q (q (w 0x315630d8c5519f9 0x186c2fb89bd0bf1 0xbc16849bd98aa 0xa8414b85fa98ab) (w 0x340e14f82cc8bf7 0x34164de82430bed 0x3392683c1eb0595 0x342616682d103ca)) (q (w 0x2c362548b0d0c59 0x342e17382f119c5 0x343611f858f044d 0x343e30d83410629) (w 0x344602a80591425 0x1da25f4cbe9049d 0x343be8013002e 0x18643204d138efa))) (q (q (w 0x4c006801a9a2b 0x6f268bc8a7002e 0x17f268cc017001a 0x346e17682e919c6) (w 0x5c009800d0fb9 0x3dc3cc4d1d90f6 0x34860b189051a3f 0x2fc610c8bf11211)) (q (w 0xb2a691c61b0625 0xa0c0ec8d258376 0x1f6400b8013001a 0x2a8466585310bea) (w 0x3492550c3730506 0x4c3ec8017001a 0x349e0ec860317fa 0x34a6550834b069e)))) (q (q (q (w 0xc1410c80f70f3d 0x348433f89410606 0x185431b89ee9a57 0x157e6948aa10abe) (w 0x27f231bc5eb0c29 0xf6444349ef8432 0x42468f49fd90ee 0x347e176855e9543)) (q (w 0x95a694c33d1a45 0x17fc3a34d2d8426 0x5c006872f1a5f 0xa0c29882c30026) (w 0x347c52e85a50c8a 0x334252ec6170c8e 0x17fc60d4cd185c6 0x334666882e3002e))) (q (q (w 0x4c00b800d0fc9 0x334410085429a63 0x17fc3c14cd18a3e 0x34d62ff88a09a67) (w 0x191c6684d37913e 0x4243c44cd18a5e 0x17fc4494d3981fe 0x334269ec8911a77)) (q (w 0x185c68f8a5d0af6 0x18d631a85a494bb 0x24121b7c64706de 0x34c2668c24f11fe) (w 0xa342d24d319132 0x191c1b78a5d0c66 0x191c31a837286df 0x17fc44f436f86de)))))))) (q (q (q (q (q (q (q (w 0x29761a583748c6b 0x104260dc0171835 0x20ca69fc24f1266 0x27741264d418bfe) (w 0xdbe146836e9a87 0x12ea6a2c5870a85 0x351e2318a4f143e 0x24526a4c19906ed)) (q (w 0x9a41b54d4b88f6 0x353e0fb85529a9b 0x26ea6a8c07d10ed 0x1f40b349bb80fa) (w 0x54403584fc82cf 0xecc1d44d5382aa 0x17a435687409aab 0xa3a2f4c2af052a))) (q (q (w 0x15c463e46ad840e 0xe241cd8ac88e83 0x88c66e4d578716 0x133c5984d598672) (w 0xa842eb4b318666 0x357614083769ab7 0x12aa519c1d31465 0xb6463c41fb83f6)) (q (w 0x2a5a6afc5ff063a 0x13443694a978d92 0x2bae1968aea9ac3 0x1b52285c50b1415) (w 0x35826b1c4d509a2 0x7bc1684d6189aa 0x177c2f387149acb 0x93c01081dc8bbf)))) (q (q (q (w 0x10c42894715849a 0x13442168a049acf 0x28546b384c709aa 0x1d5c4e2892b1416) (w 0xdac36086c50d8e 0x35a634a8714940b 0x2244e44d6b8ca6 0x35be045816e9adb)) (q (w 0x35c632b86db075d 0x2dca51bc113146d 0x15b25b9cb710c0e 0x1ac43b083071656) (w 0x35d6082864a9ae7 0x2b12640c1e11901 0x16a26bbc3690de6 0x2b045294d7988a2))) (q (q (w 0x18bc2b184aa94a7 0x292e1098a4a8ac7 0x2c3224bc4970889 0x1922586c7571326) (w 0xbd45324d7b8b16 0x97c1b542f58692 0xc1465586b69afb 0x35fe19480f709b2)) (q (w 0x112a67dc42f19f5 0x2d8439a4d818dea 0x361623e815a9b07 0x361e28c84990899) (w 0x362630b85eb0c81 0xea20cac19505f1 0xbe62d389c3080a 0xdd24e1c1011ae9))))) (q (q (q (q (w 0x131c3164d7585ee 0x36362bc83a89b17 0x942655ccab0e49 0x1cd43204d8f84be) (w 0x1dc03986549b23 0x16641e285529b27 0x365611982350b36 0x365e0cd84510a31)) (q (w 0x151217cc47905f1 0x23fc1274d998a3e 0x36766b08ba69b37 0x15aa6cfc3d91589) (w 0x8642b88c7b140a 0x9a41b586bf0ec2 0x11242274a058646 0x31ee10c8302889f))) (q (q (w 0xc1c18180bb1779 0x368603480ac977b 0x2da2556c20f1559 0x2d742bb4da38536) (w 0x3696304859896bb 0x24126d3c6050b31 0xf644fd4da980fa 0x36ae03e8cd093f7)) (q (w 0x2fa20d6c1ad1b0d 0x8dc3334be98432 0x37406f83f50082 0x29ac0a183070c5e) (w 0x1a1c33d86610eae 0x3dc194870b0e02 0x232c26388928083 0x8de1128b7a8287)))) (q (q (q (w 0xd721fac11d19e5 0xd7618a83190476 0x19463288673021d 0x199e0b288ff04a5) (w 0xcd2339cb0d0cfd 0xccc3cb43358d76 0x91c1208c668cf7 0x29ae2ae85468d77)) (q (w 0x17ea5bdc0770205 0x5922fdcccb08f6 0x77c12d4d8780fa 0x4c68c4dad84ee) (w 0x14bc67e4d1983b2 0xd046984cfd8a62 0xcbc0e44daf868a 0x23ec1b582dd05b2))) (q (q (w 0xa2c3ec432f84d2 0x40c5d34db1850a 0x306e4578c1a9b67 0x317a553c269154d) (w 0x36de5538db58a06 0x140e62f850314fd 0x29ca6dcc2691831 0x31fc3e44a7387b2)) (q (w 0x1e8419988c498ff 0x1e8407c888e9b77 0x36fe49688fa9b7b 0x13246c04dc198be) (w 0x223c45c807d02c6 0x370e3d087c31b7a 0x13246e2cd8117a5 0x135c26986d49b8f)))))) (q (q (q (q (q (w 0x372e26085109b93 0x23226e6c68717a5 0x17fc3e24dcf8bfe 0x21d407f87969ba3) (w 0x375616a82d09ba7 0x375e128836d03b6 0x37661c583850a81 0x36826edc9c50b31)) (q (w 0x2c0994da1850a 0x23ec6dd4ddd8012 0x33946874ddf86d2 0x4b43ee4d0f8026) (w 0x35c0a94de1825e 0x35407844e789ce 0x47c08d87dc81e3 0x34960df8d249bc7))) (q (q (w 0x22024f6c9ed1179 0x6cc1294de58bfe 0xb945b341b3836a 0xdf41bf8a949bcf) (w 0x37ae1548ba69bd3 0x21fa6f6c1ef0381 0x1d126f7c87d0ae2 0x37c6009800d002e)) (q (w 0x1d0a0b4c11302d1 0x37ce009800d002e 0x23aa6fac1870f2d 0x23ae44487df10a6) (w 0x37de45f84c71119 0x37e61ac824502a5 0x1e422f6c5ed1995 0x86455f4dfb82f6)))) (q (q (q (w 0x37f62648790957f 0x34626ffc4c90895 0xd3c57d4e018472 0x381607b81629c07) (w 0x373437d4e0782f6 0x38266ff817b1b9b 0x1f043cf807d1c0d 0x3482703c82d10fa)) (q (w 0x1ee43cc807d02f6 0x22f2705c82510ea 0x2f4a706c8330432 0x334a707c4c9126a) (w 0x3162708c34f0696 0x272a709c1d30696 0x1e943e38e1581ee 0x382a70bc8331196))) (q (q (w 0x86445c4e1997a6 0x373457b4e1b905e 0x2aa60d58aa89b9b 0x3876411807d0f5d) (w 0x383a4f4c21913d1 0x38643c74e0f885a 0x1a1c70fcd211c33 0x22146bf87969c43)) (q (w 0x38963aa8a0a9c47 0xdca713c3391ab9 0x6244234e298506 0x5fc3b74e2b8f02) (w 0x6243b24e2d8302 0xb8c6694e2f8302 0xddc1ba8281050e 0x4c00687e09c63))))) (q (q (q (q (w 0x5ec3b14e33802e 0x6143c44e3582fe 0xdca71bce350eca 0x22ac6f94e39851a) (w 0x10b407b8a689be7 0x1e043ba876d00fa 0xf647034e3b8ec6 0x144c38586871c16)) (q (w 0x370e6e1842d11ea 0x370a707c07d1c1d 0x222c7194e3d80fa 0x38fe1408d489c67) (w 0x33f46728d191a51 0x38fe1a78e3e9a53 0x1a1c69c8c711c0d 0x381e37f893b0e16))) (q (q (w 0x38663d78e1d1c31 0x12943858e070d0e 0x390626c87a49c0f 0x390e3cb84d91109) (w 0x391646284d90f41 0x1e5c44287db0081 0x391e38586871b52 0x3926140828d1be5)) (q (w 0x220a720ce411195 0x17fc60d4e4b9bca 0xa1c0d289e69c9b 0x39460d283789c9f) (w 0x7fc1058b890f59 0x2f4a729c2e9039e 0x39563d3888500fa 0x2212498c2e91261)))) (q (q (q (w 0x6143cb4e579bde 0x6143d04e598eea 0x37bc31741858f02 0x1bd46384e5b910a) (w 0x2ff43ec46f582c6 0xd341a48e329cbb 0x39861a882b69cbf 0xdca731c7d9130d)) (q (w 0x74c7014e658502 0x348c4df8d189c07 0x186c68f8e0319ca 0xdca701c33d19fa) (w 0x14ec2ed4e67850e 0x39ae29f84829cd3 0x39a41654e6d85a2 0x33142318e6c9cd3))) (q (q (w 0x14e456884a29cdf 0x329a568c483076a 0x39c648a83a308fe 0xed402b87090945) (w 0x28446a38483136a 0x26e473885d70546 0x142473782ed08c6 0x399a384c61d01c6)) (q (w 0x39ce0e681cf06b6 0x382a384ca9b0e11 0x1c2c3438e1911aa 0x2ac12283729ceb) (w 0x39d42874e778502 0x382a73ac509138e 0x1a1c49d8e1f02be 0x39d4287870b0dfe))))))) (q (q (q (q (q (q (w 0x56a0afc509138e 0xbb41664e1f834a 0x39e629a82d09ceb 0x192473a8c910c2a) (w 0x19241768e6d05da 0x1c2c0388e209cf7 0x38861ea850f0156 0x39f628489c71499)) (q (w 0x57a73fc10914f1 0xb1c15b4e8182fe 0xb2c29d85fd0baa 0x30742638e7e856f) (w 0x39fe0bf8e330ffe 0x28fa741c3f900b5 0xa6c73f8e85834a 0x39ec22a8e81056e))) (q (q (w 0xb4a15bc6490e12 0x1512743cc290a76 0xea43ac8e8987a6 0x1be0ea806f00c6) (w 0xe7414081a50051 0x1bc70f84fd07fe 0x17441648e7f069a 0xadc17180d91d0e)) (q (w 0x355c32480e30a12 0x1154740845d08ce 0x346a037c7091cf6 0x2b4215bc2e30fb2) (w 0x39ec32480e30a12 0x14f4241406f80de 0x2b462e782cc8eb3 0x185273dc5370905)))) (q (q (q (w 0x2b4416685c3172e 0xd340318e1e8b87 0x38647238e0a95a3 0x57c73e850f0702) (w 0x1f64568815f938e 0x128c1d3847d08f2 0x284424189b5076a 0xb3414d82a30b9e)) (q (w 0x1c2407185090b86 0x128a705c06f02fe 0x6940584e1f9636 0xffc1ce82030502) (w 0x6ec0318ad109fa 0x39fc06c82d303de 0x1154233845d1d02 0x1c2407185090712))) (q (q (w 0x1762031ce0b05c6 0xed429e84a308f6 0x18c1698ad18906 0x382c17680e30a12) (w 0xd340d2837680c7 0x14b43ec828302be 0x17341648cbf0a86 0x382c17182ed00c6)) (q (w 0x191c0bf87090a12 0xba45da406380de 0x57e648861480df 0x382e1438e511ce5) (w 0x2252031c06f00c5 0x169a723c8350212 0xa3446b894907f6 0xd2465c4e738886))))) (q (q (q (q (w 0x32e674281a506ea 0x173e56185cf14e1 0x39fe0318e7d859a 0x39ca579c1a515e5) (w 0x1c240318e738b12 0x10ec2e582049d03 0x2b0c53883b717fe 0xf5401e42058b1a)) (q (w 0x1c24740820487ab 0x18e73f82ed00c6 0x346a21dc55913ad 0x14ec66f45cb85c6) (w 0x187c1668a3905da 0x18c384ca6d0542 0x1f341c58ba080c7 0x3dc4f84d1b95fa))) (q (q (w 0x39346694e7f89b2 0x22f2743caf31d03 0x17fc4574e179c2e 0x2ffc5c54e8b97fa) (w 0x3a3e2c68e8d876e 0x2aa748c51f17e9 0x10b47224e938796 0x12e274ace430a26)) (q (w 0xaf46654e97823e 0xbb466787ac857b 0xe4c052840a9d33 0x74c15d8581172a) (w 0x2e8415389b500c2 0x120c06584b50962 0x188c17682cd1306 0x7bc29a85370c92)))) (q (q (q (w 0x27041688e990aaa 0x119453844b185da 0x39b429b85a49d37 0xd6c06582470906) (w 0x2c141b982bb054e 0x18c16682d1051a 0x2b7c5fa8c3e9d3b 0x128c23c83a30a3e)) (q (w 0x31c0658483078e 0x30fe5cc82d30022 0x20c446489270f45 0x1c2c3308e170bfe) (w 0x1694211856f0a26 0x116c241853716ca 0x14247408e1f15e6 0xa342c3851f01c6))) (q (q (w 0xb8c61f8adf0c46 0x12c474e850901c6 0x1e922d2c17f00c6 0x2d9641988cb1afe) (w 0xe8c3ec84531ced 0xf2c1da84a3074e 0x44065809d0906 0x23021e5c2cd054e)) (q (w 0x10b47214c3f8bfe 0x387273bc50f0a26 0x388e128807d1c46 0x1a944958e950a1d) (w 0xdcc0d2825f1c46 0xb3414882bb06ea 0x30fc7204e2385c6 0x1e9273bc50f1cee)))))) (q (q (q (q (q (w 0x1fe44658e410082 0x3a560bf883310da 0x328a47ac07d11e9 0x32fc00880cb0c8e) (w 0xf2a74ecb9905a6 0xb440ed81ef1c46 0x12c42d2824b0a12 0x388e071817f00c6)) (q (w 0x2e6416980c71d39 0x1e8c26c80409d3b 0x21a441887f51192 0x39dc0bf8e950bfe) (w 0x388c1718e8115e6 0x1694031817f0962 0x12c42d2851f1d1e 0x86445f404180c6))) (q (q (w 0xefc1d744b1906a 0x12f43d286db171a 0x224c07980f71366 0x36a40b1841301be) (w 0x1bfc343898d02ca 0x23d428983d70e16 0x21b40bf807d085a 0x26d22d2c7f91166)) (q (w 0x220a711cb9903de 0x169641988c30b4a 0xb32020c06f0081 0x10522fdc2ed0bf6) (w 0x1bfc4c6893b16ae 0x131c1ec807d0a1e 0x22f444988cb1106 0xdcc19b8e4c96af)))) (q (q (q (w 0x371a74ac28d1682 0x22ec44887a300fa 0x3a0457985ff1102 0x5fc5ab8e9505c6) (w 0x2b7c03185fb0c42 0x18847394dc78082 0x371e0208adf1b8e 0x1eb24dfc297137d)) (q (w 0xbb432489bf0a6a 0xb4429b829f17f2 0x92c1768e99059a 0x2d0667a8b409d2b) (w 0x3a2e1668e8b19ca 0x26d41de8c770a89 0xc5c14f82c90446 0xf6445d4e9f862a))) (q (q (w 0x271c2ff8a5f1a7a 0x3a7c3108b571b7a 0x392c03e816301e6 0x2bcc73b870b0d0e) (w 0x3a2c1718e810672 0x10474a85090a3e 0x2d5e6e3817f00c6 0x230a73bc52d0a81)) (q (w 0x147c7464c3f987e 0x3a545ab8e8b8b1a 0x18e6e3804100c6 0x2d5e725842d187d) (w 0x34226e3c5ff1185 0x18c17481d1039a 0xd3c71440418082 0x38a62c387d680c7))))) (q (q (q (q (w 0x37724f4c07d13d1 0x339a259c1490966 0x339e00981d9001a 0x1f41ec81091529) (w 0x17fc72588bb1122 0x38e274fc5ff1062 0x18c16687d90696 0x18e56f836f0a5a)) (q (w 0x1a1c6d484431105 0x169c21185130e16 0x334c449857b0506 0x387a71ccd1f1066) (w 0x3a7c1d5848308e6 0xb8c71c8e730a3e 0x161c037861900c6 0x38a468f850915be))) (q (q (w 0x18e071817f0082 0x18c70182e918d9 0x18e020824b1c52 0x1692636ce790c6d) (w 0xf6447a45a590de 0x30241a787d89c07 0x3244251839d0742 0x79429d8e6d0e06)) (q (w 0x31b416682d10536 0x302630b87d70a12 0x1f470e810910e9 0x128a70fc16502c2) (w 0x120c1e385390e06 0x21d426487969c73 0x2ac71080711b86 0x190c1b8824915e6)))) (q (q (q (w 0x13fa1b8c34f129a 0xe74009837115e6 0x175425188df0a62 0x7bc29d81bb07aa) (w 0xba430b8ac305a6 0xb8c22e84631306 0x1f5c1768e3908ce 0xd4471e43718a12)) (q (w 0x3a2246fcc591a3a 0x18fc20283a9076a 0x237c0ea834f0c82 0xdc416485d11922) (w 0x260c71c845d08c6 0x302417182ed05d2 0x5fc07185091586 0x1043eb861700c6))) (q (q (w 0x237e1a78e6486e3 0x1e923c6c78d18b1 0x220c46188931c1e 0x120c1e384a2929b) (w 0x285c1c388f29c1f 0x11aa479c3b70b1a 0x2e52710c0cb090e 0x1f643188e3d8502)) (q (w 0x120c29b8bad0c2a 0x2ed449186491c42 0x18c64e082d1059a 0x18c4736853502bd) (w 0xb4416683710082 0x160c23a864482bf 0x313423581d30696 0x160e0658c91054e)))))))))) (q (q (q (q (q (w 0xf2c0e9834b192d 0x383c1d1847b08f2 0xf2e16881ef176a 0x160c15386191c25) (w 0x57c1e580cb1922 0x38c284824b059a 0x57e031804106e2 0xf2e2408c770a81)) (q (w 0x25340388dc31bc9 0x345a2c1caf30156 0x34747198df31c06 0xf2e28f83ca992f) (w 0x191412482430b05 0x23e41d1847908a6 0xf2c2418e0f078e 0x7bc1ea8c97069e))) (q (q (w 0x147c2848923197e 0xf2e17482ed05c6 0x20c4129856518f9 0x1a9c3b088f51176) (w 0x30fc72585ff00e2 0x143c602870b0dfe 0x130461084af0ade 0x4c1a786410c7e)) (q (w 0x17e40ed84a30742 0x119422d8b991c46 0x14fc74e44af8a12 0x191c28f84af0906) (w 0x29e40848830895f 0x19042608d3d0bfe 0x15961a7845511f2 0x159470788f9189d)))) (q (q (q (w 0x16942578c97069e 0xbb417483cb0c8e 0x38c284815f05c6 0x1041b8806302fe) (w 0x147c3188e8c82bf 0xbb474643cb8b1a 0x147c0af858d0796 0x57e031804106e2)) (q (w 0x383a1b8cc431049 0x21440f781bb0ff6 0x1a1c0b1807d1472 0x3144260850f0e16) (w 0x92c6868c351606 0x15407987d70a12 0x337430d82a1062a 0xf2e0bf80e3067a))) (q (q (w 0x2c0c1bb84b30379 0x1f5c2c683ca895f 0x34221e5c04102be 0xcf467e82ed1cca) (w 0x33fc47c8d008967 0x15fc11f8d2316ee 0x12cc2b2c9bd0bee 0x186c4df833d19fa)) (q (w 0x33d416645838496 0x57c03185828b4b 0x2b0a020c3cb0082 0x170c56f40638c36) (w 0x32b435b415f85da 0x160e2aa8e988797 0x2ce420a415f82be 0x1474389865500f6))))) (q (q (w 0x15b4086810b08aa 0x24ec3b08c71094e 0xf6428786ff131a 0x2b7c30e87b918fe) (w 0x8642d687a90f66 0x1043db87af0f82 0x1040af87c71ba2 0x97c728878880f7)) (w 0x1f0c2b88a15124e 0x1f243d782ed0f82 0x1043db87c3085a 0x2bf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4427691501835755520039),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948714),(17,1425454),(20,62871522110316105037971596),(32,7121154834522479779865),(37,792727553399939208),(49,16980238523),(54,76473782386005639286915213),(55,1581225),(61,41875570438028963768315590293055602713),(66,10671505551),(77,986391134476787871),(94,940939013525403965817992208413),(96,8117414157133615882380),(103,703177750965524787600633831443),(119,113810125070490),(120,6789217058629136621704),(126,1139547611231699131),(129,122407096840658888262115334),(154,981886983952629915),(155,8412728724089973891266),(160,34156139369243293977493518),(161,9298276025712023183453),(175,4103680162532580621213759908077828437656731673),(179,86441553765684210439544854),(180,87421711753355),(194,8855139800492855271457),(202,869291496448450713),(203,123705729687694),(214,1026944424864137369),(217,166029410197518),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(228,14905419600110310195234),(229,873793445264703622),(236,107214464712872),(238,161630893957126),(253,27808651491857247890653210),(257,109962371203209),(258,1117026314358571215),(264,8560118009301034123417),(267,2170465435547780508135207559380998),(270,13355924648406880313355),(271,1139547609687875765),(275,95669055742090),(276,8781717634463827353766),(283,9224218816400803995787),(307,13577348635934796931113),(310,123616834470152191827386402),(329,130855172120675),(330,1378164161628233746),(339,1089973376486105234),(345,114859759342597481028821024),(347,623997346629702119525748932776),(350,1121528810715914419),(378,106115020071065),(380,72846562308902718558191792),(389,6973675491067398676618),(391,8781492448434473623694),(402,14020088512500382261301),(407,67132504457827065467285634022837059613),(410,2515266397298923014271456770277404),(430,623997344747949569275357003930),(439,1139548710609158337),(440,8265123232005697019962),(457,136902151209120),(458,869297544769044637),(471,179225227747334),(473,136904365957321),(477,130857454657671),(484,130857051955366),(485,1418702608608264221),(490,92369178402950),(494,7343049349592778218679346689310730),(495,262473514573395310948597170186),(500,119860593524939),(501,113263389532298),(502,71939129979843309844152458),(503,119860593516682),(505,13429788193594314203180),(506,75566276283478535056892043),(523,8117553796213210562703),(537,878304192523108507),(538,8966203112691391389890),(540,1085491219147604166),(541,9298244511513506578601),(542,1026937277300465858),(546,8892357587952331268290),(549,104576031414278396255133725),(550,1026944424327389378),(551,1085492868750647490),(556,1522279351851835410),(565,1089990970819895442),(567,1094498417932353582),(587,9187564041576979767490),(589,1121521665232617625),(590,619043469044415206315850285190),(599,23112626415458884382766890488408269654040658460810),(600,1135009369000632363),(601,139104932602043),(622,8412728729038447247554),(623,1026944424931451074),(627,66196547657538609962229900),(631,76473561182720885484126380),(636,9335079443521531822237),(640,1135030266232520860),(641,34156139369260889183739936),(642,1135028616763613340),(645,940872212958198065235281543201),(654,23757471843),(655,1982691),(665,8892402629996925550791),(678,130873008645351149733797930),(679,13577348635934797078569),(680,931039717331005828321834893352),(681,1621361843598065704),(687,1139547611097211064),(688,1117024664621220008),(689,7708172341677700124820318760296474),(690,42041906583190285751288268720338067636),(698,13429788191944845393964),(699,13429788193594314162220),(704,138554573168812),(705,1135044011537342657),(706,138554371711148),(714,16309076115),(715,4169450606599229530144),(719,15906513073),(722,1026926830463418545),(728,4612203982417885093917),(741,76171551102239317522006188),(743,16309149875),(751,309521584144376938896866738210),(756,4427745561524495081490),(758,1121529914052772021),(761,5132068675008003042503825859084482),(764,1117027414004367540),(765,1135044011469840571),(766,76171551124784806201032882),(768,26106331250),(773,1445681871819456526),(794,133055940337760),(795,1139547611231748280),(805,14351864145614343323654),(806,1860046026913169450),(807,14499438098204019736582),(808,1825580289944514897476308764278790),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,1878104952422088730),(814,3023169),(815,1932159145617358880),(816,3547451),(817,309519165923766794971811274812),(819,14206428078128464511811598),(820,3318029),(821,3318037),(823,3318039),(824,3547417),(825,5821670599716483247289810708561946),(827,3318043),(828,3416349),(829,7600761188634916823101),(830,3383583),(834,3514655),(835,3547423),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,26307657842),(840,27112964210),(841,15973703867),(842,3186983),(845,3350823),(846,12550717587),(847,6146189136449948229232385472061454),(849,3481903),(851,3547439),(852,34458075442046894512341010),(854,8855301948225745174700),(856,3383611),(857,1139548159443697773),(860,8043483046404751335483),(861,136905372442797),(862,80273610948675),(868,3547457),(869,3187043),(870,16308961427),(871,27381399666),(872,14647165200672710262850),(873,14942313105852063088706),(874,15052993570294320398402),(875,2974031),(876,3318087),(878,297140974714950986839901093940),(880,3023183),(882,3481935),(883,1139536065151606978),(885,34458075586179676921987090),(887,3318099),(889,2842945),(890,264946977058585738679398121486),(892,3514715),(894,80273610948709),(897,139104530219221),(899,3579028681705518579744),(900,138554774134971),(902,3219811),(903,3285347),(904,3285357),(906,11143157505202449629224),(908,1585329197751590944),(911,37783101309053563100954672),(912,2973999),(913,32342381650910976496189482),(917,711649014735487006),(919,1089951383434608754),(921,8265127720761850642528),(922,9335079443522806939842),(923,157786428801056),(926,1126033510123397274),(927,125359158288584),(928,109412398870107956040917039),(929,1080944184179867760),(930,702641815480746012),(931,1116972981198831736),(932,125903880405126),(933,136355885244595),(934,3449209),(935,15302516878),(936,136355885326525),(937,557139818393957665187208216715),(939,3416445),(940,15235432615),(944,3383659),(948,684627416971264024),(965,2842959),(966,9335178535360401998001),(981,11585118278274758623261),(982,9298280542513306992820),(997,2434178864865468816020628893401122),(998,136905372590285),(1000,837749804301860922),(1002,864771402066083904),(1003,16980533486),(1004,1026919683100868776),(1006,927821796849270862),(1008,981864992377716826),(1010,1008886590141939808),(1012,11806208973589243494429),(1013,4206235996807699521554),(1015,466995),(1017,95669055742107),(1019,9224214307853307166858),(1021,1126015917870137491),(1023,1135006073687965820),(1024,8892357580805304344770),(1027,4169432588351288246304),(1028,1630397080600928354),(1030,12765561280206010277917),(1031,1589806406348177440),(1032,37782510941170765541015584),(1033,4612122903329129103389),(1034,130857052004487),(1070,109411771653769707727052827),(1073,34156139261156903793066016),(1126,12322934001327489499206),(1127,125358554357963),(1128,2629919),(1129,563003284097728541),(1130,10551947470165694996502),(1131,119860727767244),(1132,1292568830941724704),(1133,1139548161054187691),(1134,8264979067335235330075),(1135,139101174431917),(1136,125358017364121),(1137,3383599),(1138,1585320400517603359),(1139,2892063),(1140,2892091),(1141,539769061058762446553242501160),(1142,1445681871819456550),(1143,1458233),(1144,133605428519114),(1145,125358554341518),(1146,34155733428288629485338655),(1147,1126033512673271955),(1149,11806425149669892284448),(1150,8855419025868775497821),(1151,2482463),(1152,8855139778499468304443),(1153,792347517355601883927392223264),(1154,10551947470165694996494),(1155,86441775180659589822799886),(1156,11142315338119512449038),(1157,8965991420966902775942),(1158,1071980420265459854),(1159,15100797070),(1160,869298093987979421),(1161,11806479192865622130736),(1162,1135043461982617785),(1163,1130536013192077488),(1164,1130538209128112274),(1165,1364608281359892494),(1166,1445688469694529562),(1167,130857454813359),(1168,9335178538109382574258),(1169,16980492507),(1170,19647258394216945615552526),(1171,37782916796570231252451357),(1172,1085497268139327661),(1173,3514721),(1174,2892097),(1175,309514329630138468605683433504),(1176,132504104542368),(1177,2744623),(1178,1292586425543950368),(1179,3121473),(1180,707150362641645626),(1181,3383643),(1182,2892123),(1183,3579082725451138383886),(1184,3416379),(1185,2580767),(1186,3121499),(1187,1134987379708313724),(1188,13960339658),(1189,9335079445721964413122),(1190,41210936187441391024980355749647745055),(1191,16712106153),(1192,3579082717203525926944),(1193,1445681871819423758),(1194,9335178527110843547804),(1195,64080595611984007657504902),(1196,137453719216323),(1197,139105000005852),(1198,76472860111863345319526560),(1199,869298093920985248),(1200,1458351),(1201,2048175),(1202,125358017028243),(1203,74957828291418468139728920),(1204,1026926830597578927),(1205,14315123807345938333762),(1206,139105000005820),(1207,16980492475),(1208,102815075917971),(1209,9224241334399545000109),(1210,1126033512875180210),(1211,137455262802098),(1212,9224214307851964899467),(1213,106662426919046),(1214,842260551895736410),(1215,1126036812349587634),(1216,102816082550923),(1217,195),(1218,136355683762240),(1219,1139547611231699122),(1220,19647258394225192422604814),(1221,120407261962387),(1222,3383631),(1223,16980517083),(1224,14020088505352482938909),(1225,3416411),(1226,1135044010932404336),(1227,130855844044942),(1228,24181431311140196295327758),(1229,1085473625686253728),(1230,1139543209829310624),(1231,9224362949183415115915),(1232,4827778054336911403977479103758496),(1233,15570878639),(1234,282270278151781429998077952006),(1235,11745443982),(1236,1134992872366907451),(1237,8929061886975671803965),(1238,10883876259756947619846),(1239,15973507238),(1240,19647110820264355939139598),(1241,123615100291544634567647238),(1242,9799024774),(1243,8265123215508995563547),(1244,137455262802130),(1245,23878056036510077672480790),(1246,626472622208523625060424384684),(1247,1126006022265544878),(1248,16711983288),(1249,117570471193471488694116358),(1250,3481969),(1251,1135030266030686301),(1252,114363101986951),(1253,94905289007684416478355482),(1254,19647110820272602746191886),(1255,87421711761561),(1256,37783211921949166198521888),(1257,87971601817747),(1258,9298010295746184970396),(1259,9298244511517264707756),(1260,1126002723596443802),(1261,19647258443769736931311642),(1262,1507367),(1263,16616688737389691836617105506075492358),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,8781487944834846146698),(1267,1121502421899878560),(1268,264943046905883796468719206431),(1269,19647258443769736394440730),(1270,1116994973847191595),(1271,32644945066126123295170586),(1272,309519165923766777377276010522),(1273,990912328639144083),(1274,3481963),(1275,32342381569829139229523994),(1276,1139548160517701813),(1277,109411771653779054783848495),(1278,8265123242997524987979),(1279,3416427),(1280,1950091627960090666),(1281,137453651910810),(1282,20771479611373918284407259527203119136),(1283,1126033512673812693),(1284,936859235224125580),(1285,14020088508102268911676),(1286,1507379),(1287,75566571580014598082756672),(1288,1720455),(1289,133605361270938),(1290,13577366650333239574576),(1291,13893189774),(1292,106115020226720),(1293,7084252354570109820987),(1294,14094229639),(1295,125359158345932),(1296,125359158337730),(1297,11946811527),(1298,1103507266723184834),(1299,125359426732226),(1300,7084401006900703273116),(1301,14094557319),(1302,1013430876397363357),(1303,1121521666641985730),(1304,417831),(1305,1116998273120706712),(1306,7084387452663326171179),(1307,87971601817739),(1308,16308986022),(1309,136905573081145),(1310,133603213525146),(1311,106115221528736),(1312,123709823721632),(1313,1139548160517701693),(1314,9335178537559559864540),(1315,1126033512673747122),(1316,1720521),(1317,1071962825931472939),(1318,157786428899360),(1319,1126020317460406426),(1320,133605831098555),(1321,1026944423119003801),(1322,123709823754433),(1323,75565981279710536562999490),(1324,11806479192865420607517),(1325,15302631633),(1326,1139516820946329760),(1327,4169401060405050687502),(1328,13356005721448725102666),(1329,1121528814340014256),(1330,869298094524833945),(1331,76171219038349435975999696),(1332,3579028655864109285390),(1333,1121527162387898534),(1334,16309403835),(1335,1139544862452711644),(1336,1720527),(1337,104576695564622343550132250),(1338,1071971074416271499),(1339,190771777732640),(1340,3579082731498653351962),(1341,1126034063570518203),(1342,1126002722589589565),(1343,13577312604388730871887),(1344,7453250304037310546059),(1345,132507124908201),(1346,1585320400450560032),(1347,309519165923789313519569469472),(1348,1139516820946157725),(1349,616566981956874076480680198176),(1350,1384601),(1351,37783101309053013278023709),(1352,106114684551229),(1353,9335178530961013186717),(1354,23879015370781403396653070),(1355,15975317252734481530905),(1356,87971600752655),(1357,16309248207),(1358,106113609998385),(1359,29319845736435871566487583),(1360,981870484633411611),(1361,11806479192865420779552),(1362,13356171399),(1363,111225344855148633803726895),(1364,132504104665241),(1365,11879653542),(1366,130857051824297),(1367,136905171419305),(1368,15571108047),(1369,226505905635408),(1370,1094495670428213395),(1371,16711688358),(1372,9335178535360469369037),(1373,1139547611231781084),(1374,1126030213669077197),(1375,94904624852840169098043423),(1376,15101173917),(1377,2048207),(1378,12765561280205473407007),(1379,133055538421906),(1380,76171551124784806201295058),(1381,1508759207657734176),(1382,29319845686895725909377038),(1383,3579028681705249832974),(1384,74962366942648608872521880),(1385,1589803107410591770),(1386,9335174031210213761218),(1387,1418702609883824188),(1388,136905372827856),(1389,10738720907),(1390,104577987070891935062900751),(1391,2048241),(1392,11806479223652350337056),(1393,8781632078167615832262),(1394,111225787599529900205940815),(1395,1292583126337929242),(1396,14020088509751939129436),(1397,123617277192009961460531234),(1398,4612172457219889520669),(1399,10738720783),(1400,106663836270730),(1401,12953428125),(1402,309519165813032273038830600224),(1403,104576695564619044209549341),(1404,1126033504149856307),(1405,626473226892803397595906343085),(1406,136905372745935),(1407,10738720795),(1408,13892804755),(1409,1139540462862344379),(1410,132504104665245),(1411,8117414157133615824923),(1412,4612208486017445355549),(1413,5050916750343899878843975983390752),(1414,8458383848191200402402953375744026),(1415,1126034063569346611),(1416,16779190479),(1417,117269494144196338226946082),(1418,8781587041621250498699),(1419,13892845727),(1420,19647258430245742634549270),(1421,16175087817),(1422,11621863147636018077725),(1423,10738720903),(1424,9298280541963283046608),(1425,1085473625619144864),(1426,13577366650333239771216),(1427,9335178535360402260172),(1428,1126020867820175387),(1429,1126020867819135003),(1430,911199133549191299056666550380),(1431,34155991687204313848217632),(1432,37783211917454912755327005),(1433,76473782579687914410311892),(1434,106115489833113),(1435,106115489857585),(1437,14094033031),(1438,32342344752913181934403616),(1439,7674768884197953224840),(1440,8412584595156324737197),(1441,7383693401798483610300883088785451),(1442,3579082717203458818077),(1443,12765628834750780817487),(1444,12323893258702270578760),(1445,132504104698016),(1446,130857454813223),(1447,235851754471504),(1448,98832305488410670100766730),(1449,2744641),(1450,1622099),(1451,9150675063624981815377),(1452,856755456660822032172137963594),(1453,136905171419337),(1454,2515296122368525333366585419956258),(1455,297137347420929252496962289698),(1456,1085498367919333552),(1457,15973761159),(1458,5111781294600513032167596247744543),(1459,16308961461),(1460,1139544311555596466),(1461,13097638680886774136866),(1462,16309428443),(1463,209463475404832),(1464,4612208489316651335712),(1465,37783396411922745173442592),(1466,76473782304933148607332490),(1467,1139516821147566234),(1468,1135043461982617789),(1469,1002758937318736161087940681743),(1470,12349300883),(1471,72846193360509895997669536),(1472,37781330205425513064038426),(1473,8892357587952868016288),(1474,138554640040137),(1475,8412728729037172129949),(1476,133603213639846),(1477,9150666055327692898502),(1478,8412710713539151020189),(1479,76473782579687914745856205),(1480,10671595674),(1481,16309428411),(1482,136902151209136),(1483,15638085816),(1484,133053390569618),(1485,16241868935),(1486,1126034063570518235),(1487,3579078213603831447581),(1488,136904500150466),(1489,11806208973589042167833),(1490,11806479192865622130720),(1491,122105197422654854925770786),(1492,1126002723327918234),(1493,11806479192865622065184),(1494,139104932921525),(1495,12550865077),(1496,619038936494991912686215995546),(1497,1139531114798727325),(1498,1507497),(1499,1067478471113531586),(1500,1558357084788719707),(1501,1071953480082833543),(1502,6368958896100940945220405467365416),(1503,132502896590990),(1504,193528878342176),(1505,1589821252104241226),(1506,3579082731498653696032),(1507,1094478076094660755),(1508,869295895300276381),(1509,106115221553311),(1510,1071953480082866345),(1511,8892402629995650326701),(1512,94905289007702009469853725),(1513,10551947455322220896270),(1514,130855844044935),(1515,76472970792326687394119834),(1516,1094498968963530930),(1517,19647258443765338347929626),(1518,16711565465),(1519,133605831172274),(1520,9150593983438124425377),(1521,9224358440635716550794),(1522,1507503),(1523,8043465016613079097377),(1524,32340979549718945017839630),(1525,1008859097048932395),(1526,14295883911),(1527,9261274451721691979819),(1528,32644945066125572801159182),(1529,130855374209190),(1530,15168299174),(1531,986376289995833483),(1532,138001998373010),(1533,626473226745148367570164220060),(1534,15369437304),(1535,1876175),(1536,1071982069801410702),(1537,1630414672719790122),(1539,130857051480199),(1540,626471110977250460196918198369),(1541,1121528814340161702),(1542,9335178522163913654445),(1543,7600896314770914394139),(1544,8855274911783164182555),(1545,1585335794820972573),(1546,12322934001327489499150),(1547,7600923311624432263215),(1548,7600923336362504347663),(1549,1089970077414260850),(1550,837768498281513018),(1551,71939498793112749145948328),(1553,810742502202261534),(1554,309519165923762285324668370958),(1555,864790096045736000),(1556,76171551124784806201073842),(1557,1085464278964977830),(1558,7084391984856363483200),(1559,1071958978312134825),(1560,10671562887),(1561,9335151511010368905354),(1563,91270136619150),(1564,73450028905343130795131018),(1565,1117015867051802776),(1566,596759038582136557562832109744),(1567,136355684155504),(1568,16174882992),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,136904365957305),(1573,1089973924832436370),(1574,136354475909272),(1576,1139547611231781052),(1577,869297544769216672),(1578,12349202567),(1579,711637468185468958),(1580,9335178535360401997996),(1581,1130531062839468198),(1582,113809252540446),(1583,12987016787981905813536),(1584,1085466478122352670),(1585,1139516821147680944),(1586,1135039612551176393),(1587,136905372827824),(1588,132506990543024),(1589,7490215850328657715346),(1590,1139547611231805624),(1591,16980517051),(1592,12765628834750780792858),(1593,990912328639144093),(1594,9335178535359059763357),(1595,16108036281),(1596,18943669321190374361728578988364128290),(1597,11585037196439035723823),(1598,13355929156955920621615),(1599,9298140884736309698590),(1600,1121527164266995881),(1601,1126033512673460371),(1602,8043694749126906568850),(1603,1121502422638133421),(1604,136902151127206),(1605,1117024664621293736),(1606,106114684625056),(1607,91270203826323),(1608,134704335896755),(1609,1134975281925840971),(1610,1071953480082833547),(1611,39881261948926776445162583303443972127),(1612,7121294485151041167390),(1613,1026944423589068953),(1614,8892199937224012447774),(1615,102815008669830),(1616,309514329630138468605683433501),(1617,1126020317459988618),(1618,125358017028231),(1619,9224362949183415107788),(1620,37783211921949165929889821),(1621,199567870754848),(1623,139101174407344),(1624,1139531666702287002),(1625,12685082805),(1626,132507124932784),(1627,16308813971),(1628,564558995374088326893951664262),(1629,34156102444244244965670944),(1630,7084252339176946802713),(1631,9150666055327558205606),(1632,869283249372528670),(1633,101165808476307),(1634,16309403867),(1635,9224471048770557460647),(1636,869295895300268189),(1637,136905574195384),(1638,15100928159),(1639,136904768422069),(1640,225322920576877649162462814222),(1641,1116991675178483832),(1642,12765628834200420999194),(1643,13355924648408021327914),(1644,9298023757610624966720),(1645,1121528811319943341),(1646,133603280773290),(1647,76171551124784806201090233),(1648,1026944424931246237),(1649,124806650757288),(1650,1026923531391565992),(1651,1026919682631073959),(1652,8412526040113757872262),(1653,869297544769167533),(1654,1135041812513841332),(1655,1012654900665982928595003260938),(1656,990912328102273181),(1657,75566276283478535056892058),(1659,16308986040),(1660,8412557571908487667847),(1661,153824247165813226898073070772647151149090),(1662,139103590383803),(1665,12550865043),(1666,5132068674705845428602065605001393),(1667,12349489327),(1668,125356876431532),(1669,136904432885932),(1670,131407545720970),(1671,76472970648190606449524875),(1672,133605361016971),(1673,810742502202212376),(1674,1139544860909068476),(1675,98967590600810),(1676,1026919682631098536),(1677,136905372762319),(1678,927840490828922958),(1679,139104932995265),(1680,86446239585456102966550542),(1682,873799492578656390),(1683,1121497474366013608),(1684,76471679380617293550944424),(1685,4421951549024385426292226694307854),(1686,1071953480082833451),(1687,1116972981198831731),(1688,1008905284121591904),(1689,133051108499480),(1690,136354475171936),(1691,136355684024416),(1692,711654509138894875),(1693,136354072518746),(1695,24181431311148993462222862),(1696,136351925035066),(1697,1360188245757255722),(1698,132506722255014),(1699,1126033512808013978),(1700,106115489988767),(1701,138555110105273),(1702,11806425149670160719904),(1703,1621361843598065703),(1704,8265069139324829949967),(1705,5111721883152100232447106416328852),(1706,75264045004238355592478914),(1707,1135044561695826115),(1708,1094480824873885835),(1709,1126034063570387131),(1710,106115489964192),(1711,2454436501159933558788927737159714),(1712,122408351372412926619615298),(1713,123315045737123898500644930),(1714,1507463),(1715,1585329197751541792),(1716,14352927002824930574376),(1717,6125535304028468298201679662481442),(1718,13960339591),(1719,96218006151322),(1720,21763284487978060213207046),(1721,8377254202826782809875593961103402),(1722,1121502422705283232),(1723,1866207010990629628061817726304287),(1724,1085498367651094704),(1725,16779190447),(1726,1441249191900184608),(1727,37782510797047329315872797),(1728,86744375574962615928217629),(1729,5132046388762602327766608530391216),(1730,8117526762517664342156),(1731,10551893420373096783894),(1732,1139547611231649980),(1733,14020088509750865256508),(1734,76473450488747293545136322),(1735,1360184397399375886),(1736,626473226745166382517624258748),(1737,122406174417886809864421391),(1738,111234457600773036735569960),(1739,132506252443807),(1740,133056477839526),(1741,1292559484488859662),(1742,170157800778040553344717729201773397532706),(1743,104576031414278396255363103),(1744,8892267487368991449230),(1745,139104530219189),(1746,13577348635934797013040),(1747,13577348638134156230704),(1748,86441553765684210439553055),(1749,225328965611808598279024017439),(1750,130853629141134),(1751,9335061411529963667552),(1752,1085492866602918065),(1753,136128068075627420567365118791552516448262),(1754,13614206086488030568480),(1755,279807093454708262015361998880),(1756,62266763971508573785415695),(1757,9298239962829606625341),(1758,8855419025868774957083),(1759,13023910258534722691104),(1760,279803768724178326555694850080),(1762,264946977058585738679398146062),(1763,136355548913776),(1764,123314123386407213708361757),(1765,1585388571379499040),(1766,309517351944682983435171766286),(1767,138554706460793),(1768,133051511152670),(1769,8043708243427744768027),(1770,1359929),(1771,96725207695351221758197774),(1772,15973810371),(1773,1914091971288039472),(1774,981871590655615111),(1775,792357796324418850233786949664),(1776,8080601748622762098766),(1777,8080601732130087682126),(1779,16308936857),(1780,2914887322415409610766),(1781,122108185952827929656680482),(1782,124805778129034),(1783,1080977168656080974),(1784,8412526040113757782044),(1785,1080962878159519856),(1786,7600761173241754034209),(1787,1135026959979126877),(1788,41875144472763757057525538908229812372),(1789,7084252339176946802719),(1790,7084252339178893434944),(1791,104576031436796394391986205),(1792,1026919682966642856),(1794,10551803340134145040398),(1795,480512933486175994477323145448552061591584),(1796,32342344752912628957028366),(1797,1135013221453201577),(1798,1116994970222714923),(1799,1117015867118993560),(1800,9335169500120178032760),(1801,9335178535360402038965),(1802,94905289007684416478371869),(1803,777502516148277351237173575727),(1804,47524322924691855586526018585160441888),(1805,1080966172666880043),(1806,7600896314764337471503),(1807,5801308950768048777592174132060182),(1809,133053390405770),(1810,15200680128819680215100),(1811,106115422855328),(1812,16980533489),(1813,8855301930079440609313),(1814,864774697848676383),(1815,711652310518341665),(1816,1116998823077740664),(1817,981883686357368922),(1818,702645111263338527),(1819,711654513232846881),(1820,76473708770191971362422936),(1821,39881018510486676760595051154692628504),(1822,136902151209133),(1823,139101174341791),(1824,9298275991627162722397),(1825,9298086840441269624910),(1826,9298239962829606887517),(1827,9298140900131283918875),(1828,869293696008650864),(1829,136355683876942),(1830,1089970077414260857),(1831,136902151053469),(1833,9298280515572252156073),(1834,5801393130689613225708247631265823),(1835,1135039061318017102),(1836,7600761203479598972961),(1837,114857251103380087652335676),(1838,6789212565475876470904),(1839,8043649714780571410522),(1840,139101174431901),(1841,626472924476817994559859818664),(1843,106115490054313),(1844,9224466542969960726706),(1845,16040738983),(1846,16040739000),(1847,16309248184),(1848,623997346814246135751838908601),(1849,132505782575297),(1850,16711688370),(1851,130857253486790),(1853,15638085799),(1854,16309149880),(1855,309519165923789295375412879389),(1856,1117025760575848616),(1857,66800715464475091397607563),(1858,106115221528733),(1859,9150675037784714313885),(1861,136355684155599),(1862,1117024664956977359),(1863,136355549823183),(1864,16242040998),(1865,62871485216827957081915532),(1866,9298280542510689771567),(1867,8117553796212875042955),(1868,1135044011537268929),(1869,14698537107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c28e826316d5 0x15c43a08a15064a 0x57c3e385ff0f82 0x1c043b089c50eae) (w 0x10b428986ff0e0a 0x1ef43d4807b0f86 0x1043db87af0f92 0xe4c7278c9880f7)) (q (w 0xdd47058c9882bf 0x308a192c04104c7 0x170e17182e915e6 0x5d471b8041064a) (w 0x57a03dc0e300f6 0xc9671b815f834a 0x1ec02087bf1a35 0x1d5c50587c08bef))) (q (q (w 0x1364194850f0e02 0x1f243d7815f0f12 0xc9402085f70f86 0x10ea2fbc04101c6) (w 0x2b8a21dc1cd0512 0x16244a48c6907f6 0x327421a8631876e 0x1efc6628e7d05c6)) (q (w 0x1ec2c480410f6a 0x1042fb87c71ba2 0x18a419385de886b 0x1d5c3a082671416) (w 0x1c143808761138a 0x99e2b8850f0dfe 0x1f041338a9b18fd 0x1f1c3e487bd0f52)))) (q (q (q (w 0x17fc3e342678f86 0xc9c13387c4864f 0x38dc2e1826284cf 0x17dc21a826702ea) (w 0x1043d780e300f6 0xbb463687d680f7 0xd2c2fa8d9084c7 0x186446f8c230922)) (q (w 0xbb45da87b50f7e 0x132469c84aa84cf 0x1e2413387b907b2 0x144c37f893b1cc2) (w 0xc943d787b7085a 0x1f04176855f0f86 0x99e02080e300f6 0x29e428785bd15a5))) (q (q (w 0x39843c48d390992 0x99c2c689230f72 0x1ebc3e08219064a 0x1ec13180410f8a) (w 0x399a131c2ed01c6 0xa6c63d8c230636 0x237c2318e690522 0x1f5c30b87c10f5e)) (q (w 0x1ee42648e0684cf 0x39843c48267064b 0x10b4289870b0cc2 0x161c3e1858d0f6e) (w 0x99e020807b0fae 0x99c0ba8a891c6d 0x38e2133c07b01c6 0x1e24192843588c6))))) (q (q (q (q (w 0x38c284851315e6 0x16343db842d04c6 0x308c3eb85870f86 0x99c171804105d2) (w 0x2bcc71b407b80f6 0xb8c1748c2300f6 0x374402080e304ce 0x1ee02082630f8e)) (q (w 0x2cb2131c5fb064d 0x18a450585dd0636 0x1c1438089c50eae 0x57c3c484d90a1e) (w 0x98c3e183270ae2 0x1f0467b87c90f8a 0x38da0afc04100f6 0x38c0af8175072a))) (q (q (w 0x1c243e2415f80f6 0x1ec17687c70bfe 0x16920afc04102be 0x1ec0af8c630f7e) (w 0x10d43dc42638082 0x143c37f893b18e2 0x2c0c1bb84c102ea 0xc54686823901e6)) (q (w 0x14241508d5919ba 0x1edc4b787c1067a 0x1f1c6e8861b1586 0x8fc06484ae84cf) (w 0x337452883150472 0xcf430d82a11ab2 0xba41338c22864b 0x57c13182e305da)))) (q (q (q (w 0x106071804100f6 0x1ee17a834d1be5 0x345a071c3cb1395 0x35fa0afc2f5069a) (w 0x22fc0af879f141a 0x6ec6444263905a 0xd2471b4267802e 0x379c1ad43959a26)) (q (w 0x39fc0d287628797 0xdd41b9828d0f02 0x23a418344af8efe 0x157e26381090a1e) (w 0xc6c2af8e6f0eed 0x1e1c3bf8219095e 0xdd2257c0410eda 0x8642af45a58356))) (q (q (w 0xd3472f8c1d0ffe 0x38622afc31b05ea 0xb3414885cf18f6 0x143c38586870cc2) (w 0xc6c284855f138e 0x39bc25785a504c6 0x382c1ca4263976a 0x5d41ba83790482)) (q (w 0x1d7c2858a14872b 0x1ffc10c854d0e76 0xbd40af807b183a 0xde4120825f0636) (w 0xde4146817506ea 0xe541e58bb502ea 0x5d41ba83790482 0x209203dc04104c6)))))) (q (q (q (q (q (w 0xd6a0afc78f01f2 0x17fc3c242639966 0xf2e3c18583072b 0xbd4532834d1d01) (w 0x10455483ca895f 0x2f2468943cb80f6 0x39fc3b18e85034a 0x1db43c387810efe)) (q (w 0xde414082628a17 0xf2c24a850a84c7 0xdd22a6c041176a 0x153425781ab04c6) (w 0x2ed402083cb0a16 0x46c3a3407b80f6 0xde41438c9884c7 0x1f620d0c1a114ca))) (q (q (w 0xb346f382d103ca 0x1040d087648797 0x39f43db41a180f6 0x1ee469c81fb07b2) (w 0x12be3e08adf0c3a 0x1d7c3308a0d18f5 0xca425787c31416 0x8640d0878909b2)) (q (w 0x1ec3d787c90f82 0x1f1424a83268343 0x1ec02087650342 0xb8c5798d1280f7) (w 0x1ec17581a185d2 0x38c3bf44af8082 0x12bc71a876301ee 0xbac3b2876d0f0e)))) (q (q (q (w 0x34ca03dc04100f6 0x347c02087851c52 0x12be60480e380f6 0x2cd40d08e6100f5) (w 0x68603d804106a2 0x38ea257c4af00f5 0xdcc04f848711e6 0x1d9471a877d06ea)) (q (w 0x142e02080e30342 0x142c1a7834b1a25 0xe54020807b176a 0x12be02084af0f06) (w 0x68471a8ac31c75 0x185c02080e30eca 0xbb43c28d3300f6 0x1ea071c041095e))) (q (q (w 0xd3c64b44af9c52 0x1174648846317f6 0x379c1688e6d03ca 0x1f5c1758509059a) (w 0x38c0d086171586 0xf2a257c4af00f6 0x5d40bd8a3f0f3a 0x38c17581a1095e)) (q (w 0xd2c1438df0895f 0xdd41bc8a3f0f3a 0x2aa20bdc17502f6 0x3a344a6450b85d6) (w 0x142c28f8923092a 0x157e3c683728a9b 0x12547368e111922 0x2ed42a68647059a))))) (q (q (q (q (w 0x38c257850b05d6 0x392a285c07b0342 0x94c038807d0e9e 0x76c18486b50d46) (w 0x86407b82d10522 0x20c445d87a3059a 0x68430185ff115e 0x142c25780e305d6)) (q (w 0xbac0d0807b02f6 0x1254071417b81c6 0x32441a7855e8343 0xbac16683cb1cda) (w 0xf2e3eb85870c2e 0x6843e38dd10f7e 0x1ee0bd80e300f6 0x2ed44df89731a25))) (q (q (w 0x3a54176861f0542 0x1e14125804100f6 0x2d0468440e38082 0xbac5fe817b859a) (w 0x34ca071c0e300f6 0x10403d80e30e12 0x12be3108ade8343 0x29b44df853b0bf9)) (q (w 0x142e30f82a11712 0x142c2ff88af02f5 0x684125860305d6 0x93a071c07b01c6) (w 0x1e746f8417b9236 0xa1c4df8d128343 0x318c1ba81ab0502 0xcf430d80410496)))) (q (q (q (w 0x28e20d5c0e300f6 0x1dcc3eb83250a76 0xba468987851a66 0x6ac17182eb05da) (w 0x10603d804101c6 0x81203dca0b111d 0x3492071cac30c3a 0x5b40b8811318aa)) (q (w 0x1fc5fb41ab8d9a 0x142e6b28d24840b 0x330c2a6c08502e1 0x160e02081990abf) (w 0x351a2d2c0910e9d 0x187423181291372 0x173e2e885448b87 0xada2fbc4631675))) (q (q (w 0xba41768d570396 0xf4401e41cb8e92 0x323a15bc0a7015a 0x1534151846715a2) (w 0x160c17682eb0a12 0x224a1e8c0410332 0xd344cd40bd817a 0x274c51b8e228bf7)) (q (w 0x15344c586228c7f 0x1040cc83d115be 0x1d264e9854c8c83 0x2d5c49f478d8332) (w 0x2c0424183ab1c96 0x262c03889c70192 0x1e342a6816d02e2 0xbb41e881990c82))))))) (q (q (q (q (q (q (w 0xf4602085090b06 0x356a2c1c61d1739 0x161c54146418c3e 0x237e1438e488f1b) (w 0x29ea474c3a118c9 0x163c48f48f98c3e 0x247e0c68a369237 0x326a49fc2e7199d)) (q (w 0x186c5ba4397872e 0x25ce30f8cde929b 0x2d7a4cdc2bf1965 0x74c57d4a0d8a4a) (w 0x6e60dc85de947f 0x2ec22efc52716b9 0x70c6af4a659406 0x7160e28d948387))) (q (q (w 0xe5a53dc61b1a09 0x18746a343978742 0x6e629481b89507 0x204a17cccb505f1) (w 0x161c5854813830e 0x2aa60cc80409513 0x2b464b88c4b02d9 0x2b42569cac71675)) (q (w 0x2b4602083d11552 0xc540f781230395 0xb342e583391ab2 0x2b4430f82a11472) (w 0x34620e5c04107a2 0x191c2d343d1847e 0x32322e5c57b147e 0xb8c52e4ad1850e)))) (q (q (q (w 0x2b8e4b8808494bb 0xbac70783a7002d 0x330c0648e3f15a2 0x13c52e8ae31c46) (w 0x38e2571c16d02e2 0x2b8c3eb854d08ce 0xbb4571c55f05d6 0x1040e58aa90abe)) (q (w 0x15c444d41cb8a12 0x12dc1518c6a9553 0x314a57dc5db0976 0x3fc3d34b0385c6) (w 0x13c62788d849617 0x1e9a596c10917d1 0x1e8259ac7c902ee 0x334a59cc7c302ee))) (q (q (w 0x334a19cc339066e 0x1e945a0caf30692 0x2d765da8c1a96af 0x99a24cc49916fd) (w 0x76472e800d0026 0x270430183371ca6 0x27c2133c24105da 0x28240144b5f81fe)) (q (w 0xddc11c8d289413 0x2dae52e833d19ba 0x2dd60f5858f197d 0x25a45cec2e306e9) (w 0x9d45ba852b19c6 0x9ec548426f84de 0x257e1a6895e92d3 0x1e1a548cb390f01))))) (q (q (q (q (w 0x2d944504b39966a 0xc14587880c96cb 0x18d2587c6b11276 0x8c0d78bb18396) (w 0x30161748be497ef 0x302628f8bf716ea 0x23c2610c51f16e9 0x27bc26089c707ae)) (q (w 0xca407b857113e2 0x1e6c41387bb1136 0x310e07b8304986b 0x133c5af4c4b8652) (w 0x1ebc3e087890f72 0x6640d78c3496bf 0x302438480230396 0x313c0d7889c989f))) (q (q (w 0x228a627c0230396 0x8c0e58c4f035e 0x314e29c8482989f 0xb4a2e9ce710ba6) (w 0xba45ba8c638b9a 0x313c4b181eb17ca 0x72c69b4c099812 0x9045688e4c989f)) (q (w 0x30241ba833706f2 0x31944cd835a98cb 0x30241ba83790482 0x31b64b8854c98cb) (w 0xb8c6048e271d01 0x1922644cc6505d2 0x32431184830a7e 0x5b42a68c8f024a)))) (q (q (q (w 0x3dc03e8be8991b 0x345c68e8c1d0652 0x324612f82810342 0x325e2238983144d) (w 0x275412281d51412 0xb8c122cc9106ee 0x3a3c01182e905d6 0x32346e88dcf0a3e)) (q (w 0x72c6328c090c6a 0x1f0a31acc890046 0x30d444e4a0996be 0x191c6634b5f9146) (w 0x9045b3835a986b 0x2cea1adc37506f2 0x2d9e027800b1872 0x120c29e8d4b0bb1))) (q (q (w 0x26d42338c8f0546 0x5b40b8804f16ce 0x118c30e85d296cf 0x91450445d3998a) (w 0x2d7c17482eb05c6 0x19fa122c0230396 0x2cd472a83770cb6 0x1e1c44a80f70502)) (q (w 0x1e9c25887ff0f92 0x38c2e98245106a 0xb8c17582e916ce 0x18d4384802306b6) (w 0x8ec4ea46359812 0xde41bb8257061a 0x7ac4b1858f04de 0x8a137cc090c6a)))))) (q (q (q (q (q (w 0x6a60d4830d9762 0xdd417182e91d0d 0x9bc384833b0352 0x18d60d2826e8353) (w 0x196e64c8b9d1845 0x28261ba83491c99 0x1bc50482e31d01 0x28261378af30c6a)) (q (w 0xef463b85cf05a5 0x5c44da8b3b03de 0x157c4e9816d0226 0x397c5968d168b9f) (w 0x2ca2596c31b069a 0x2fa41eb861d09c6 0x15c403e8bf1165a 0x1ffc6988d171a3a))) (q (q (w 0xd2412f88df183a 0x2bcc1ba83790636 0x27bc54e8bf089c7 0x15c403e810907b2) (w 0x1ffc68b8d1d1c66 0xb8c2e98c1d1be6 0x2bcc32d80e309c6 0x18d450485cf15a2)) (q (w 0x9bc0d480230396 0x9be6028c208353 0x30145ba8c631411 0x6a60d481eb12c6) (w 0x6bc7188ad10671 0x72c0d788a089c7 0x196e0d486359032 0x27c42608c970a31)))) (q (q (q (w 0x1f1c7188b5701ee 0x230c4598c8d117a 0x138c419806f1032 0x72c450865b1196) (w 0x2d9a271c1a91032 0x9122e7c55f0b9e 0x173c1ad80e30ba6 0x72c45088cb035e)) (q (w 0x138c38481a91032 0x6bc7188ad11682 0x6a440c81cb1142 0x6a628f8cbe81c7) (w 0x32fc631826f01c5 0x7ac4b1858f180a 0x72c45140e381c6 0xb8c5e442459036))) (q (q (w 0x20c470a88ba86b7 0x2e7466944e38f46 0xce64988b230672 0x58c33f89411c2d) (w 0x2fdc31a45d381ee 0x2c8c5818e4c8c6b 0x9244ea465b80de 0x11441bc80290b4e)) (q (w 0x161c5a5828d1882 0x196c1868249891e 0xc36071863500de 0x146432dc28d05f1) (w 0x393240cc58708a2 0x1bc18685fb06b6 0x922186c0e30c6a 0x38c0e588a10672))))) (q (q (q (q (w 0x17ec1ad8cd28673 0x18d4011830d0672 0x2b22186c0e300de 0x11544064339940e) (w 0x1adc4fe86f914e2 0xca407f8bd103f6 0x226c44389c70432 0x63c41382450f36)) (q (w 0x67601181cb033a 0xca40fd8e7313f9 0x221c4e389b70432 0x9143dd879b1136) (w 0x91601181cb104e 0xc0ee419d833a 0x6dc34486a90d2e 0x148c2938c7c8007))) (q (q (w 0x8cc15681f30006 0x242455f830704a6 0x6bc0ce40038432 0x27fc3518002833b) (w 0x6de33f86831282 0x301a0cec1a50339 0x13c2fd89b519c6 0x5c41718b670222)) (q (w 0x161c21d855f02da 0x10ec124824483e7 0x8ce2c38cc5033a 0x34c20dbc109036d) (w 0x17ec1ad81d91032 0x72c0ce81f30466 0x1c2421d8cc50046 0x676071830d0b0e)))) (q (q (q (w 0xdda119c46714e1 0xf4411d8c690142 0x30145f282e3183e 0x32d40f58c2b04b6) (w 0x38c0ce827d0b16 0x186c4df856481c7 0x2bea0cec33d19fa 0x91630b846309c2)) (q (w 0x31c2033c0670815 0x132462f8249927a 0x2a843dc42ad81fe 0x67407142e39a72) (w 0x14e42e28482833b 0x8c0e58859064a 0x1541138c330332 0x6741508cdd062a))) (q (q (w 0x38c19e861b12de 0xc366278022833b 0xc9603e81b71b51 0xd6e1928435110d) (w 0x163443b81990f76 0xc342d687d70796 0x72c44d8899104e 0x38c0ba819d0046)) (q (w 0x29ec1748b6a833b 0x297419e837706ea 0x21dc2d6835a85d3 0x2bcc698430d8b1a) (w 0x5dc568879b06b7 0x1f5c1e58779061a 0x228457187bb1762 0x72c44d8899104e)))))))) (q (q (q (q (q (q (q (w 0x67452e82e90046 0x314c122419d81c6 0x6bc0ce424588c6 0xf2e1a78d5c861b) (w 0xf2c74043d1983a 0x38c1868a5d00de 0x119c7358c8e886b 0x2b441e8443b8a9a)) (q (w 0x167c32143d194ba 0x13dc1a8851906ee 0x5dc0db8d208acb 0x344c6118e3300fa) (w 0xf2c68b8d1d0342 0x1594247824515a2 0x185c561843b07a2 0x8c21a85ad0fae))) (q (q (w 0x6741868a5d05d2 0x1f5c137419d81c6 0x676071819d0b1e 0x8c0e587d71a6d) (w 0x6bc071819d0b0e 0x7644a58b828343 0x68452e899d1a62 0x14b403780230396)) (q (w 0x38c56f836f0aae 0x2842e541a1833a 0x307c12d834f133a 0x68413e81eb195e) (w 0x1f5c1b7806f0a5a 0x38c0ce858715be 0x175c23d8e0e8143 0x1ec20cec4670546)))) (q (q (q (w 0x6c20d0ce2d1c5e 0x6be05780ab00be 0x7661268db904a5 0x91640e81890ed9) (w 0x25c2137c92b0e31 0xc6c188427d8326 0xb4c0658b9885d3 0xdbe2638a0a861b)) (q (w 0x186c18b83451a1d 0xf2c1118d0e8797 0x84c18d89e28797 0x6f21e8c319062a) (w 0x10d618b8315053e 0x23ea21dc8ed06d5 0x201c38586090d92 0x23ea2abc2690a26))) (q (q (w 0x37ec3d845658cba 0x171609289b48b3f 0x12ac254847107bd 0x172e2c8842087bf) (w 0x18261b686090b39 0x1e2231acdfd1079 0x167e2cf81870302 0x1c2641d81810f6d)) (q (w 0x20ea406c4ed0975 0x2066422883d19aa 0x206e3ea81810e55 0x2f6201dc03b0151) (w 0xbf2476c2a308d2 0x3340ef82c101d6 0xa8c23386cd05a6 0x1b363c58c448583))))) (q (q (q (q (w 0x176c2ec86171a95 0x24c602c8b148f17 0x131c49ec32316e5 0x162c13c8bcc933b) (w 0x18ee31d8d82936f 0x36724dfc58b1245 0x32c16649d595c2 0x171609485c493e3)) (q (w 0x281e3e08c710f6d 0x28266308181184d 0x203253dc1870e89 0x604421480d8c32) (w 0x1fbc1824ae38f7e 0x1fbe36386b706d2 0x7a404c859113c9 0x7a630c8b8e8133))) (q (q (w 0x2c5f6846b1455 0x2b4e0058ad295f7 0x17442a38c77059d 0x320a581cbf50b1a) (w 0xa7c4a64b158546 0x2c8e1f284b6929b 0x10661c283870831 0x2ca6296852f0b45)) (q (w 0x12f2596c5850b4d 0x12f25a0c3e5025e 0x254a5a5c3e714ea 0x2e2a4a9c8fb04d2) (w 0x16540e04b579cee 0x11944f945958a3e 0x2c8e5918ca693e7 0x25e25afc2690b31)))) (q (q (q (w 0x25e664f82a1024e 0x2dae4f280550971 0x34b25c5caad1769 0x84c3264b8f84be) (w 0x22cc43783a88c9b 0x235a5cec48d0916 0x329a5d8c94907f2 0x118630e83a308c2)) (q (w 0x282a5dacdd3060d 0x20b441788350666 0x11fc2ec4bc98f1e 0x49c3a145d988ea) (w 0x2a7450a4bcd8246 0x22ac43383a897b3 0x2fde06280d897db 0x1e3a604c9a70045))) (q (q (w 0x31c260fc76d0306 0x31c444a46cd8d9a 0x2252610c8bf110a 0x1ec4464b0b9616) (w 0xf6410c8d3e80f7 0x3084254807a9867 0x169a61cc7571326 0x7e434642298452)) (q (w 0xacc11685290dda 0x18b423884591756 0x36a443e422d86d2 0x1afc10c867d111a) (w 0x2132346c36b1702 0x20f4422883b151e 0x1f0a627c8470f22 0x1edc3e08789151e)))))) (q (q (q (q (q (w 0x2fc1164c538f72 0xc1c61c8305036a 0x1afc3ab89411352 0x2a84690867f0cfa) (w 0x12a435c40bf98a6 0x1dda0dac9931872 0x2a443bf8775151e 0x12a235ccc5302ee)) (q (w 0x2b7420a44a98212 0x2cb2547c98d1276 0x21da56ec5fb051a 0x60442247098e12) (w 0x60441e4b2d9136 0x1b3608486cc9873 0x1f641ff85d912ad 0x34671801316c2))) (q (q (w 0x275c1078add002e 0x69465a8a190b0a 0x191c1468af3160a 0x2dc354428d8c2e) (w 0xc140fc826b0556 0x19845d5836911aa 0x396c3af86c90d0e 0x21d441d81090646)) (q (w 0x9ae3db887910fe 0xc8c56289451415 0x221c44d89fd0f76 0x1fba2c2c83f113a) (w 0x30e43dc45d98df2 0x275e59687c08d53 0x35d250cc91f0fb9 0x292c01143498692)))) (q (q (q (w 0x24146d4856b00e2 0x1bec37b868713ea 0x27f43dd8571158a 0x292e44e88871136) (w 0x28de0ba8a370e85 0x166c54eca9d1415 0x2b762b887310eaa 0x27ec50589690045)) (q (w 0x1bdc49d89f50eaa 0x27f43dd8571158a 0x25a644e88871136 0xbd446f82eb06f1) (w 0x5d43e1817f0f02 0x24ec3ab856285d7 0x27ac5d286bf0d82 0x1dd45c382df1ba6))) (q (q (w 0x123c24583231106 0x21ec43a883b091a 0x130443b887d110a 0x104454c8c70960b) (w 0x2a661ec898d1276 0x2e1c596cb670abd 0x145c5b3cb2916c3 0x191c28a848d0916)) (q (w 0x2a3a61cc61f0c2e 0x1bb400383ad031a 0x42c23884590dd6 0x31c4253862d021a) (w 0x1afc360893b0eae 0xc8c17c825f1756 0x1f8c41f83f107fe 0x13f4451889710ae))))) (q (q (q (q (w 0x13041ec8c390a02 0x2c1423c86470b5a 0x145c5b043ad8c2e 0x222c375c48d0916) (w 0x185c30f83ad110e 0x226c45386ea875b 0xeb61d6861f0c2e 0x2f44375c27f0045)) (q (w 0x2a3e12f8bab0f22 0x1e9c426832106d5 0x1bec3648661151e 0x2a3e12f8d3918e2) (w 0x1a36191868d0dd5 0x1ee444a883d1542 0x1a344224b6184be 0x34e454787c1117e))) (q (q (w 0xbe45c3825f16c2 0x130428a848b1652 0x97c3648baa8d1b 0xffc56282f90df6) (w 0x226c41f89fd0f76 0x1a3427e88a3110e 0x11e432384c1075a 0x31c21d6c617160a)) (q (w 0x24ec547c16d01e6 0x2bfc2ec8c7096c3 0x2f462608c4f0646 0x18bc61cc9371749) (w 0x1df42b882df0646 0x2e1c5f68b9d1086 0x11e42608bd109ea 0x13d628b848b091e)))) (q (q (q (w 0x2c2c1b486f318e1 0x1e1c5c389a905be 0x13d445b884d1196 0x122c247848d0982) (w 0x1e6461c899089eb 0x1ddc5c3857105be 0x2254447883d1126 0x130427a8bd19116)) (q (w 0x13d6245848f091a 0x6d418280cf0fd5 0x1afc36086b10cf2 0x2e9407f85e70bca) (w 0xc8c16f879f13a2 0x211445e877f170e 0x13d445388bf111a 0x1304246848f0916))) (q (q (w 0x157a067c6170b5a 0x1d7c3648ba505aa 0x22740c683231416 0x1404451889b107e) (w 0x185c58284c1019e 0x176456240cf875a 0x314c69c81b58646 0x6d227ac3d9189e)) (q (w 0x2e1c3df88430212 0x6d61ec84c109ea 0x2e1c4d482df1aed 0x213446587870f92) (w 0x13041ec81b5116e 0x26d20dac4c117a2 0x2a43a982c10056 0x27ac011821304ba))))))) (q (q (q (q (q (q (w 0x101c09a807100fa 0x2a8419180bf05be 0x22f43bf8a27170e 0x229c3e088bf108a) (w 0x123c2458517036a 0x16b42608515091a 0xae30f86170c8e 0xac05fc5851145)) (q (w 0x130458283ad019e 0x60c3cb402b8c2e 0x123c2458b870eea 0x33e43b887b1076) (w 0x2d9a0dac1830f3d 0x191c28a848d0916 0xb060ba861f0c2e 0xb541398c790045))) (q (q (w 0x128c6f3855f1a62 0x226c3f188570b5a 0x20fc30b88a30646 0xbe41058b2104be) (w 0x22641ce83ff14ce 0x185c32382c109fa 0xb06015817508f2 0x7ec10c8ccd0045)) (q (w 0xc8c0ba83d915fe 0x1ddc0c18798875b 0xbf42af43ad875a 0xeb45c381d703a2) (w 0x122c24781750982 0x60c3d343ad891a 0xeb445b8787170e 0x2e1a1d6c48b091e)))) (q (q (q (w 0x6d227acc4f1086 0xeb4453877f170e 0x6d6247848b09ea 0x27ec0798d6f0045) (w 0x1d5449d876118e2 0x227419185711416 0x228c443889b107e 0x185c26082c1036a)) (q (w 0x6d601580cf02ea 0xb061ec8d3903f5 0xeb63dc81790f31 0x1ec22afc9a90582) (w 0x5de3c8876f02ee 0x1e7a2afc2190abd 0x5dc2af87c102f2 0xbe45c3827f0046))) (q (q (w 0x1454247848b1652 0x864011455f8982 0x42417c81fb04fe 0x27f43dd83ff0646) (w 0x228c443889b107e 0x11e4260855f09fa 0x5f43b1455f819e 0x2ce435c8c530bb3)) (q (w 0x1efc0be877c8bcb 0x122c27a85e5170e 0x6d42af80bf091e 0x185c32384c10056) (w 0x3fc19481fa8057 0x145c0f940bf87b2 0x6d630f8617091a 0x332417a86130945))))) (q (q (q (q (w 0xbe41448d3103e7 0x17ec1ce83ff14ce 0x140427e8899031e 0x11e430b8647036a) (w 0x123405044f58056 0xc6c13d8d488bcb 0x1d544fd8a0b0046 0x21dc37b893b13ea)) (q (w 0x22740c78a8f0ae2 0x228c44388771136 0x130427a85e50a02 0x196a27ac02b0c2e) (w 0xac28ac6470a2a 0xa3614685008d73 0x1ae601586170d72 0x17944518a4b10ed))) (q (q (w 0x185c32384c10d72 0xa3235cc4f50056 0x21da28ac6170a2a 0x14542f288a312d2) (w 0xac27a86b902ea 0x3472015c6170982 0x62414287751bce 0x221443a883b1022)) (q (w 0x128a27ac25f0c2e 0x3cc5908515939e 0x2eac41e884518e2 0x1c2c37f86c91276) (w 0xe7428084c10a1e 0x142427e83ff074a 0x31c441e46b988f2 0x2fa435083231326)))) (q (q (q (w 0x30c400d47539212 0x44404580230ea6 0x5b403880f30226 0x20f23a9c17502e2) (w 0x2c8425147eb97ce 0x140426086b90ea6 0x13f41ff83a5073a 0x1e1a35cc4790a12)) (q (w 0xb7416d88cb092a 0x3084180856b0bbe 0x1b2449d876106da 0x1c2c37f831f063a) (w 0x1ff445f850f12a2 0x30c44e989468bbf 0x5d40c48787123e 0x225442683d90bbe))) (q (q (w 0x82c27a86b9117e 0x164c53382f904be 0xe9428086470982 0x142427e83ff07e2) (w 0x13d630b802b08f2 0x30c40b681111431 0x143c0ba81890eea 0xc8c72d875d1256)) (q (w 0x2a1a35cc8851076 0x1d4e4088847085a 0x22a423885730f95 0x362c31781f90fe2) (w 0xc8c1598ba51416 0x282c2b8885c88e3 0x129c3a98471108e 0x1c2c3648c7107b2)))))) (q (q (q (q (q (w 0x1d5c37f87611276 0x1ea238c50f0e02 0x14522b9c83d0646 0x31c423880f30c06) (w 0x143c37f893b0a12 0x22c0c680ac8a2b 0x2044134825f0046 0x15cc28a88451172)) (q (w 0x145628787010eae 0x44452f8c31146d 0x5d40b8816d00e2 0x143454c86fe8ea7) (w 0xf643a98e2b085a 0x2d3c3ae475382ea 0x223c2b9842d0ebb 0x30c44e9801a8f97))) (q (q (w 0x21140c4877f123e 0x14540ba87cb0ea6 0x2a640a481728a2b 0x297c28680710dfe) (w 0x225446283d9085a 0x13d435c8515117e 0xe7428085ad0982 0x142427e840707fe)) (q (w 0x13d630b802b08f2 0x21d441d87091021 0x1ec228ac509110a 0x2eac41e88451b3e) (w 0x1c2c37f86c91276 0x379c50446b98a1e 0x82c35c81a1050a 0x1ae630b825f0a2a)))) (q (q (q (w 0x1f241ec81810bbd 0x1ae445f8895109a 0x299c17c825f0a2a 0xe9432384c10b26) (w 0x142427e83ff07e2 0x13d430b802b08f2 0x2214384826a8a2b 0x2b144ce87b084d7)) (q (w 0x1bfc49d83d908e2 0x2e411645df8a1e 0x23542548323060e 0x1f043f688450212) (w 0x198449d87570bbe 0x1bfc38086c90d0e 0x282a116c50f0e16 0x6043e1842d0eba))) (q (q (w 0x10b454f45df8646 0x177c42387b10d73 0x1f2c11689d707b2 0xf6435c422d8a12) (w 0x22fc44a88c50f92 0x1454135822d0bbf 0x185c2d684c109ea 0xa3227ac02b0a12)) (q (w 0x145630b828d8a12 0x181468e82f71105 0x81c12f85990502 0x18a418d837506ee) (w 0x1c044e287571cb6 0x22146f7850f0e0a 0xbdc664437790fe 0xbdc7278d1c85ef))))) (q (q (q (q (w 0x1d4e05086b995e6 0x1d7618d8b37150d 0xbd446f81951be5 0x393c6f9419595e6) (w 0x2bcc0ca84a305ee 0x1ea0cac509085a 0x2d8444787ed97b2 0x393c68b4811831e)) (q (w 0x2844b4c2f715e6 0x1c144e286ff1022 0x65428687010eae 0x22fc5b088949023) (w 0x65428686ff1022 0x13040c785150ea6 0x142427e839d0a02 0x13d423c86170056))) (q (q (w 0x185c146802a832b 0x6941bb428d89ea 0xdde28485010982 0x347401c82870161) (w 0x5fc3ba8af305ea 0x14043db837702ea 0x142427e840707fe 0x367c3e1428788f2)) (q (w 0x217463842f5911e 0xdde3b0893b07b2 0x282c0d2842d17b1 0x271437f893b05ea) (w 0x143c38087570e0a 0x69405645158982 0x8c038827b84f6 0x1f044468da9120a)))) (q (q (q (w 0x143c38586870a2a 0x2a7450a45158982 0x1c1438089c50eae 0x5d4175842d0a1a) (w 0x1dfc24a80a085d7 0x145417587c102fe 0xa3414385df0982 0xffc20384f5032a)) (q (w 0xac284850109fa 0xae23c86170982 0x123428b86171659 0x187c415848b170e) (w 0x30c408887d0832b 0x5d4122816d02d2 0x1bfc0c68b60850f 0x140441382870a1e))) (q (q (w 0x20b441284c1032a 0x187c30b802b1046 0x2bdc379836c832b 0x1db460f878f05be) (w 0x12342478b871066 0xb545cb42879056 0x1c2c22a86c906da 0x209c0c0850f178a)) (q (w 0xbe41e9825f050e 0x288432384c114ce 0x20b441283d91056 0x185c41a881d1046) (w 0x187c0ca802b0f5e 0x2f244a28af6850f 0xa3641a882d0f1e 0x1bfc12f864d04b1))))))))) (q (q (q (q (q (q (q (q (w 0x317c543802300e2 0x6042168db714be 0x15c41468ce1104e 0x6543d78287105e) (w 0x20ac32384c1103a 0x20941ec8617106a 0x187c0158823105a 0x6d40f98500832b)) (q (w 0xf4c1058283183a 0x185c3238a6705f2 0x187c4158a2108f2 0x10b454c8adc836b) (w 0x17942808827031e 0x209426081b5105e 0x187c4168617106a 0x2884323865a836b))) (q (q (w 0xac30f81951056 0x387413d802283e7 0x209c2038a5f00e2 0x20bc2f2850109fa) (w 0xf640ca81b503e6 0x2094411882d1442 0x130423c802b1056 0x20e2015c61f0c2e)) (q (w 0x260c015419582fa 0x2fa0dacadf0057 0x86416041f38432 0x36a414886728417) (w 0x1e7c03e81791a56 0xc8c69c820b0f82 0xe741cf84fc8417 0x15b457c84a684b3)))) (q (q (q (w 0x1ac41ec821918f6 0x279a13dc7611276 0x2dcc44142878512 0x1aa4443428d90ee) (w 0xbae16a8ba48583 0x8c35f867d1b51 0xce628d833889eb 0xa1c2fd83491a61)) (q (w 0x20ec1918e5a850f 0x14564b180228693 0x5d42e7420b8416 0xbfc2d6826b051a) (w 0x9ec3aa426b8646 0x10b4559428d9416 0x211441f857106ee 0xdde191883b108e))) (q (q (w 0x159c57283ab0525 0x26343b089c5188a 0x15c421687550eb6 0x31c2149c3d91416) (w 0x1f0a2efca0b128a 0x33c58245fb98ae 0x193656f85ce819f 0xbfc015848d0a2e)) (q (w 0x161c2af868c8cb7 0x313a2afc509019e 0x130432d855f0416 0x33e284802b019e) (w 0x1b043ab8adf0ae5 0x1e6416f818314b2 0x33c4498777107a 0x123c246802b0982))))) (q (q (q (q (w 0x15042c388aa819f 0x120419188a70cc6 0x21ec4dc884308aa 0x3384295852d1116) (w 0x33e01584c1019e 0x33a105c1790bb1 0x2b7c13540cf8bca 0xac06784c11076)) (q (w 0xbfc0c585ce84d7 0x157c11685848abf 0x16b4260826b036a 0x96423c84a30a02) (w 0x6245b7422d819e 0x21dc41d87750692 0xd26554889c84d7 0xa3644e828d1135))) (q (q (w 0x11c413d8e251c55 0x62449744718b5a 0x1dfc216884504d2 0xddc14684711172) (w 0x11c63e5888686ef 0x9ac23883770a29 0x8b430184951642 0xffc1d2802b0982)) (q (w 0x8b6067847909fa 0x5c2135cb470f81 0xd6a0a4c1730292 0xa3418d837505f6) (w 0x279a143c28710ee 0x8c4af8d3104ea 0x63c05082f7050e 0x8c1a489fa84eb)))) (q (q (q (w 0x28444d89631642 0x1eec56286f713ea 0x226c1ec84c104ea 0x1404015888710ee) (w 0x11e427e83ff074a 0xa1e050822c84eb 0xa361ff83a51641 0x63c46f8e4f0051)) (q (w 0x15c44fd435b85ee 0x143437f876112d2 0x163c0114377885a 0x19241ad837708e3) (w 0x101c1ff84c10d72 0xd6c020851486b7 0x11e427e82590a02 0x10624a802b04ea))) (q (q (w 0x1c044e287570fd9 0x223c216850d0e0a 0x2234260818f051a 0x10b40d2875c86b7) (w 0x1d5c590888f00f6 0x1ee40bf850f0e02 0x21d43bb888d06b6 0x9d414384950082)) (q (w 0xffc1d285010982 0x8b423c80cf09fa 0x21d4216888e8083 0x8b617a88b8819f) (w 0x308213ac3d914c1 0x60c1b486bf1276 0x1e9c26089a905be 0x28442642879616)))))) (q (q (q (q (q (w 0x232c3c3828705eb 0x22dc246848f19c2 0x29dc56242878082 0xbfc326435b8302) (w 0xf641ad87c90316 0x228c4268885117e 0xac26084a3112a 0x10423c82590a02)) (q (w 0x22dc590418b850e 0x297c038817284b3 0x4243e48259118a 0x22fc61083d901e6) (w 0x1bfc49d8895110a 0x12543c381890a1e 0x228c426818b0982 0x10414388b71442))) (q (q (w 0x308212cc0a10317 0x1bfc0b7893b01e6 0x10b452f850d00e2 0x13040c7828d118a) (w 0x221444a88bf07b2 0x2b140bf8a7682df 0xf64260816f0f92 0x1e1c4428895117e)) (q (w 0x13f40c58259092a 0x10414385011146 0xc840fd404188f2 0x27f410c816f81fe) (w 0x1eea0c5c89b0f36 0x167c41f879b02f2 0x9ae254826a84b3 0x1f0a143c27f04b5)))) (q (q (q (w 0xc22146c7b7085a 0x2d445a4435b8432 0x3114086810b182a 0x1ea43e08a0707b2) (w 0x42e216826b0702 0x20ea086c18b107d 0x97c1b3418b9bea 0x84c16a82570d92)) (q (w 0x2f942c781eb0df6 0xc840118c7103f6 0x1e6c08689fd01fe 0x130444d8877107e) (w 0x9ae4aa86e6821b 0xac17f8041021a 0x143c49587ee821b 0x1e5c0c5832106ef))) (q (q (w 0x2120c5c83b1ba6 0x3cc28d8173162a 0xf6463882190ada 0x22e41348b9e8abf) (w 0x157a2b9c8450f3e 0x143c37f893b0ec2 0x161648088468abf 0x1c40798a5f03f6)) (q (w 0x157c0ba817102da 0x143a2afc21907b2 0x157c12c8d390492 0x62c4b180230ae6) (w 0x9ac0da84c1021a 0x43601582ff0082 0x1b241b482d517c9 0x143c134870b0046))))) (q (q (q (q (w 0x223c0c38321168a 0x43441e88870f32 0xbfc01584c104d6 0x5220c5c1b50082) (w 0x5f41924249810a 0x268c01182490f76 0xac2d6889b033a 0xf4c1e3877910ee)) (q (w 0x226441f84f911c2 0x1040c584fb09ee 0x143c6df80228abf 0x1dd40c482df1346) (w 0x15ce41d888310fe 0x24ec6d4810b0459 0x1c2c37f8687131a 0x13041248e2f0a1e))) (q (q (w 0x1c40a48c188217 0x211442383d914be 0x15cc4d180230216 0xefc1e983c7033a) (w 0x11e401584c10946 0x2b8c56d8af08217 0xf645e2854502ea 0x229c22a84670902)) (q (w 0x14ac296887b1372 0xac260810b11c2 0x62c27d84f7036a 0x8a085c55f0082) (w 0x1ddc16f8dc11346 0x23841e983c70fd6 0x20f4443888f09f2 0x42c44588751126)))) (q (q (q (w 0x6d40c584f709f6 0x42e05080410982 0x3fc0fd82190a29 0x123444d879b13fa) (w 0x198413d8bb48293 0x67610c870b0dfe 0x8b643e8e590a1e 0x6743cf80ff161d)) (q (w 0x10b40c2419d8dfe 0x674116850f0a1a 0x5240868d1f0a2a 0x2fec18d84950982) (w 0x123402085eb08f2 0x8a086c02b0216 0x157431b414997ca 0x384c1a78e3305f6))) (q (q (w 0x2fec086818b1a3e 0x17ac24684790056 0x1bea086c0410216 0xd442538843152e) (w 0x115416a83d90636 0x2704453877d12da 0x2264445887b1372 0xac260810d09f2)) (q (w 0x124424a848d0082 0x9d2020c9830216 0x11543b08ac90a36 0xccc5e486630eaa) (w 0x20d43c7881d105e 0x1b02085c823105a 0x36f416f8a59161a 0x230c3d087810f86))))))) (q (q (q (q (q (q (w 0x17ec03e83d0821b 0x2c3472d862f01e6 0x9a41b586c10eae 0x360472a410d821a) (w 0x22143d388bf0f92 0x1ec407c85de8317 0x20ec42388450f22 0x340a086c18b021a)) (q (w 0x1540de82271466 0xc6c66e83151bba 0x11bc1508c6d021a 0x1304020810b12c6) (w 0x6d428b85050056 0x60c3c4410d8a02 0x5de0bb820b0eca 0x140428b810d18da))) (q (q (w 0xac02081b50216 0x19ec442410b8982 0x42c2478500821b 0x2132085c501090a) (w 0x11ba0c5c7a702f2 0x5d40cecd4d12c6 0x1e6419985010a0a 0x672105c83d112a)) (q (w 0x1d7c36485010a0a 0x22543cc833300f6 0x67644784c1107a 0x1ddc0cb897d02d9) (w 0x6740bc81830f72 0x1ec3af86c90416 0xac26081b5111e 0xccc02088250a02)))) (q (q (q (w 0x42c41e88950f32 0x25e44da40e381c6 0x140424680e28217 0xa7411087d881c7) (w 0x82e11b849c833b 0x67618b819d0629 0x2eea116c2a112c1 0xa2c60e424983da)) (q (w 0x242c3fb427b850a 0xbee0f78a38853b 0x1cf402a81190379 0xc6c5b9435199ba) (w 0x209444982fb06a2 0xf4608a89ce877f 0x9d4314854f0371 0x24ec4e289f50eaa))) (q (q (w 0x198c25383310dee 0x1c920dcc57107b2 0x9d21e9c42d169e 0x338441383d30672) (w 0x20bc41981b908aa 0x208c4168835103a 0xd420dcc4c11056 0xce617d88f90ea2)) (q (w 0x12a1e9c1190381 0x28f467186ad041a 0xd0c0a785951712 0x14e429d814b067e) (w 0x258c17d8a6d06a2 0x10407181b50372 0x10b445c414b8056 0x6e40a58338829f))))) (q (q (q (q (w 0x6d407180410056 0x317c1b18a148297 0x1c943b0892b0e62 0x78453541b9885a) (w 0x6f418943398b1e 0x8dc105890b0232 0x8de2c78c808417 0x1c7a1b1c02b12c5)) (q (w 0x9d4134842d0372 0x207441788270046 0x6e6411882d106a 0x53a1e9c11d07a5) (w 0x53e20a841307b2 0x6e4237c2fb06a1 0x52c24683630a36 0x1040da802b01c6))) (q (q (w 0xd2445144818982 0x342c0f282ca893b 0xcfc165cce30542 0x146c0dc84810686) (w 0x1040da80e3091a 0x6e61b1814b0982 0x15c46db84950489 0x207441788270046)) (q (w 0x1206411882d106a 0x6e424082a112fd 0x13040a5848d06c6 0x52e0da80410056) (w 0x1aa20dcc88b19c1 0xefc49c829d12f2 0x6e4443822d05f6 0x20f441288950982)))) (q (q (q (w 0x29fc3548db48373 0x151c0ce854b022a 0x82c1de81ed0672 0x20220cec58f1116) (w 0x8dc3b082570a36 0x38cc3aa825f03c2 0xcfc1a1807b0e3e 0x15c42c7819d0636)) (q (w 0x1ee447842d111a 0x36dc35483d10fd5 0x1234443807b1016 0x223444785710372) (w 0x21d444a8825107a 0x10401584c10296 0x28403dc1b501c6 0x81c5798c1c8297))) (q (q (w 0x63c17b891106ea 0x208c70e8a5e831f 0xd347278c1c833b 0x8c0ce82f7031e) (w 0x20bc41383d912c6 0x11ba0c7c823105a 0x13040c7819d8676 0x674412418f891a)) (q (w 0xac03d814b031e 0x1ee0da80e30082 0x38e1d283a709f9 0x52e23a847f0c81) (w 0x2e820c7cdc10a29 0x61c44e419d89f6 0x6043e341b58f42 0x338c73141b99142)))))) (q (q (q (q (q (w 0x263449d8b5883c3 0x2b7c4178c5f0dfe 0x61c41183d90982 0x1e3c135881d104e) (w 0x20b4412807b0056 0xb7c0c741ed8082 0x20bc249876d048a 0x209c40e883315be)) (q (w 0x208c0f684f709f2 0x10401584c11056 0x14c4373418f80f6 0x14ac373420b91f2) (w 0x82e0c7807b0416 0x8b639e805519b9 0x83417781b10161 0x30d40098b89040e))) (q (q (w 0x8b431c8341068a 0x1ec17d810b136a 0xffc1d28a6d0542 0x82c0a584ff080e) (w 0x1652085c02b031e 0x2c0088b150a72 0x63c0158a6d0216 0x89c6528a328217)) (q (w 0x25b41168a2319ee 0x13ec1a3835119ba 0xac0c782a10216 0x7b2085c0a100f6) (w 0x20ac03d810b033a 0xd14165414b8082 0xbec0e0822d0682 0x17ac320846701fa)))) (q (q (q (w 0x8c6028c1c81fb 0x31440e5834b069e 0x1b9c5d08827080a 0x42c07e882b0296) (w 0xae020802b00f6 0xe2c03dc38914a1 0xae020802b1042 0x276a020cb650f8d)) (q (w 0x2f9416982d50522 0x81c60d40fd83d6 0x52e0c887908217 0x1e3a0c7c3d917e1) (w 0x2094411882d1b8a 0x7b62198a02833b 0x54a105c61b1191 0x13c397420d80be))) (q (q (w 0x8de0b8816d0192 0x91643588af19c1 0x9ae363892b11c9 0xa76216870b0a25) (w 0xada165c92b0a25 0x2e9215bc25f0092 0x52217bc90511a2 0x18c464433985aa)) (q (w 0x353419c83688677 0xd3619e82668673 0x26221b1c08d0e9d 0x7ac40b819b15de) (w 0x1234050884903b6 0x66c647854c86eb 0x2121bac375077f 0x5c40b687a30222))))) (q (q (q (q (w 0x1e0c1ba81750306 0x12340508849091e 0x14dc61e88c086eb 0x120c13484850a7e) (w 0x33341df8237102e 0x22bc12f819b163e 0x1234050884910d6 0x274c4b889aa877f)) (q (w 0xefc1ba819b0a9a 0xdd624680a11092 0x285a1dfc51f1559 0x35e4460440587ce) (w 0x1f44e6825f04d2 0xedc29f85371102 0xb7c1ba87c502fa 0x76c46380a11092))) (q (q (w 0x101e24681eb102e 0x1afc5fc86b109c5 0x232404e8a590022 0x15e43d180ab1292) (w 0x31a4560840907f6 0x97c13488c115be 0xb7c1ba87c502fa 0x7bc46380a11092)) (q (w 0x113451381eb102e 0x80c457886b090a 0x12343c184070916 0x1d3c4404407891e) (w 0x101c4e6807100fa 0xdd43e2817d115e 0x2124247878305be 0x205c0ed88c70142)))) (q (q (q (w 0x2432203c48d03d6 0x1c403e88810b1a 0x10ce041841e8813 0xda452c820b1355) (w 0x1884418420b8f46 0x58c5e980f71122 0x1e8c10586bf0cfa 0xb7c1ba87c502fa)) (q (w 0x123446380a11092 0x69c1228b8288df 0x21ac4578adf08de 0x146223ac48f0f06) (w 0x2242122c1a7048a 0x21ac4578bd309be 0x145223fc3750f8a 0xdd43e2817d11f6))) (q (q (w 0x231c050884905be 0x10ac1d74481891a 0xf5c2088415075f 0x3a2c25e86db1102) (w 0x3d406f88910cae 0x2f4c23f80f3016a 0x19f44c6816302ca 0x1e8c23784810d7e)) (q (w 0x5f43fa8869048a 0xdd43e2848f0f06 0x230424680a11092 0x121422640f588ea) (w 0x22bc03880f581ea 0x22bc07a424590d6 0xedc44040f590d6 0x6a2204c07d0812)))))))) (q (q (q (q (q (q (w 0x163c6d6825b04fe 0x91407a84090046 0xdd43e2848d080e 0x1f44cb888081eb) (w 0x9a4424424580e2 0xdd607a889f0396 0x10744e483e70e5d 0x22bc3a744078b1a)) (q (w 0x107603e84128813 0x24a2033c57d00cd 0x108c3078ced0af6 0x227c0e5814888df) (w 0x11d642482ed01ea 0x11d623a80a11091 0x282a229c3f708a5 0x484679447f8982))) (q (q (w 0xae41388c1a8903 0x95c5f282d3040e 0x42a271c1eb0b1e 0x13e4464410b8472) (w 0x26ac191823982b2 0xc0c06180c70792 0x8ec4188b990a3e 0x21ac4578221047a)) (q (w 0x138c109858f08ea 0x13ee0f582d30522 0x1ac427d83bf1835 0xb4c15c858f0d7e) (w 0xefa27dc1eb05a2 0xefe0f582d10b1e 0x30c06383c90471 0x2e644d5851f174a)))) (q (q (q (w 0x306c110823d1062 0x13ec1b4831b077e 0x163c23a886b115e 0xb4c15c82d509c6) (w 0x1f12061c1eb05a2 0x96c06181810116 0xb4416982b90216 0x163c23a80f5113e)) (q (w 0x592061c4e303d6 0x10b439b410b9b36 0x93211ecd870473 0x7d44ef43bf83ea) (w 0x93c05a8045004a 0x1a9c0b2816304a2 0x22021e4c2b10d0e 0xf24038807d0812))) (q (q (w 0x21a4456836d06d6 0x30c40b84750fea 0x227c289870b0d92 0x84c17444e381ea) (w 0x76c16a825306d2 0x3cc14f869d059a 0x22404181630e5e 0x30c40b847500e2)) (q (w 0x105a174c8af0e9e 0x22442c4846505f2 0x58c483872f01e6 0x102403880890106) (w 0x21ac22182e91062 0x11d412f80f5113e 0x3941e1803485d3 0x38416b8369056a))))) (q (q (q (q (w 0x1c3328b130cda 0x2d401380470c96 0x361c20e841102c6 0x994174888100fa) (w 0x1a1c338898d09c6 0x1c2c37f86c90d4e 0x1fd443488ad0a26 0x205c23a80f5113e)) (q (w 0x32ac2b540358186 0x1b541ec83f30986 0x10a432b86510e5a 0x11bc40640e5884a) (w 0x89c4488a3f11b6 0xb44072803f020e 0x84c12981db004a 0x1e8c30d83171176))) (q (q (w 0xcb419588311192 0x21a445682a9063a 0x164c07a889f0fea 0x11d4130807d006a) (w 0x361c05a86a701e6 0xc6c06188170d0e 0xad60ee825281cb 0x1a9c03e8655008a)) (q (w 0x1a543438d87016a 0x354c0758b968657 0x186c2d4819f08d6 0xa7c323820b0c42) (w 0xc044188311062e 0x943c182530426 0x1b4c236832b01be 0xc6c0728ba71626)))) (q (q (q (w 0x1fd443488ad06d2 0x1094214807d0846 0x97c07a889f006a 0x1a9c079847504ca) (w 0x30c40b86871b0e 0x358c5b940e59102 0x169c6208d8c8417 0x22bc2c3820b1192)) (q (w 0x227c43488ad10d6 0x94a105c47501ea 0x37c32a804513ba 0x1abc236820b05c2) (w 0x2e9c32c86890da6 0x97c3fa8869115a 0x30c40b826104ca 0x11d41b082d5016a))) (q (q (w 0xb862c38a628417 0x39410582d9118e 0x11d435386871b0e 0x30c40b807d0846) (w 0xd444084250852 0x39612f80f5113e 0x37aa105c25f05c1 0x15642368c1b0da6)) (q (w 0x16a42bd85790752 0x2324180c5a71882 0x82c463858713aa 0x22bc072870b0a1e) (w 0x1fd443488ad10d6 0x108c061881708ea 0xd444084250852 0x39612f80f5113e)))))) (q (q (w 0x22b443588af0601 0x205c23a87f510d2 0xc062c3825f0186 0x1c6c16c85e70aa1) (w 0x23246b18d610cb2 0x21a445688c70602 0x164c07a889f0fea 0x30c40b826104ca)) (q (w 0x143c170832b88ea 0x1b0c363874d1256 0x1094214842301ca 0x3d444f80351102) (w 0xe584be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,492781045625923436016862688574027442896910),(2,4427691501835755520039),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948714),(17,1425454),(20,62871522110316105037971596),(21,133605495619790),(26,8929309561863151026207),(29,7674750846159473983628),(32,5111781306086415294320222111416352),(37,792727553399939208),(49,16980238523),(51,72845898136035275971076235),(54,76473782386005639286915213),(55,1581225),(61,133605830975675),(66,10671505551),(76,932347389192257671),(77,986391134476787871),(80,2031809),(94,63145348291007673556275872826944610333),(95,309517351981630540618521722909),(96,8117414157133615882380),(97,16241778802),(103,8855419053355559501905),(113,1135033015212941530),(114,599235824395327830124990291995),(119,113810125070490),(120,6789217058629136621704),(122,16242188402),(126,6456653192763430666266),(129,122407096840658888262115334),(133,14508844018487257410486286),(134,9298086840439994327101),(154,981886983952629915),(155,8412728724089973891266),(160,34156139369243293977493518),(161,9298276025712023183453),(164,1507374),(165,8301899612819110232092),(167,100954160811876113608917006),(175,8043618171433854951451),(179,86441553765684210439544854),(180,87421711753355),(183,27808651491859996669722653),(187,864778000343957537),(189,14508844018487257410519054),(194,8855139800492855271457),(197,9298023790048297885727),(199,267427390608980068933149515790),(202,878307482668359705),(203,123705729687694),(206,4422075381113056139688066926501902),(208,864778000075071521),(212,9150675063627129880742),(213,8965991419316360437917),(214,1026944424864137369),(215,4543774792309250200227002010656904),(217,166029410197518),(218,8855446047466539458593),(219,710612040883680386502258581518),(220,9150593953745940783137),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,299613830707999702000601530415),(226,13578425000094364835885),(228,14905419600110310195234),(229,12952805423),(236,747778050492341194612722188326),(238,161630893957126),(240,76473745663674068514472104),(244,76473708765689470978318541),(246,9224358432388037197980),(249,309517351981630540618521763869),(253,27808651491857247890653210),(257,109962371203209),(258,120407261962379),(261,136905372598321),(262,8117288054694580748427),(264,8560118009301034123417),(267,2170465435547780508135207559380998),(270,13355924648406880313355),(271,1139547609687875765),(275,95669055742090),(276,72846562218811482409656486),(278,1126033510123397259),(281,16309149843),(283,8929174479168399786098),(284,1292595221972508704),(286,34155733428273785071722518),(290,73148793673675548626509839),(292,130853696299143),(300,1008911880251736097),(305,74961481197161656525832312),(307,9298280515572386455729),(309,1445708812069117983),(310,123616834470152191827386402),(311,1932106369059119136),(314,109412398870107956041179215),(317,1085469776858718266),(318,102815008759955),(323,1085498363825406094),(326,8855364983771751915550),(329,4827523004835021350212966113992764),(330,1378164161628233746),(334,1945617167941230624),(339,1089973376486105234),(342,279806791223248854758038175773),(345,114859759342597481028821024),(346,91284746278112118821732358),(347,415996215951847645601070104625),(350,1121528810715914419),(352,8265123235304366096417),(357,235851754373152),(368,136905372598448),(369,981871590654828571),(372,53175245827271789096207468114791890975),(373,11806749441829015871520),(378,138555109113920),(379,309512515282083774287235506190),(380,8892402621749313159344),(381,16308985991),(384,626470808782756559091787169841),(389,6973675491067398676618),(390,133055068455078),(391,8781492448434473623694),(402,282282671080404632231871774751),(403,136350045986846),(405,62478746438708576109858901363532562481),(407,67132504457827065467285634022837059613),(410,2515266397298923014271456770277404),(412,1441214007528095776),(413,1089984921827508338),(420,1080987064260730976),(422,1121502422772441265),(424,75566829717335840614752390),(429,11585037195888675905562),(430,623997344747949569275357003930),(433,15302516895),(439,114852565058373787260248124),(440,8265123232005697019962),(442,1089933789570146351),(443,29319845619331285131722778),(457,136902151209120),(458,136349643333656),(459,15101141145),(470,8043492070646436339745),(471,12027786087352043626502),(473,136904365957321),(477,130857454657671),(479,11142090152090762821673),(484,589385676195802809921743210661550512922638),(485,9335079424827686338699),(488,102815008792729),(489,1022419930287661190),(490,92369178402950),(494,7343049349592778218679346689310730),(495,470970237928200221631537325737655631298570),(500,119860593524939),(501,113263389532298),(502,71939129979843309844152458),(503,119860593516682),(506,75566276283478535056892043),(514,120410415939723),(515,73148092697451881598926962),(516,133054799659122),(524,130855844044995),(526,12322785372643577421855),(537,1071971074416623755),(538,75565021909394467343908998),(540,1085491219147604166),(541,19647258394225192691089440),(542,1026937277300465858),(546,8892357587952331268290),(549,104576031414278396255133725),(550,1026944424327389378),(551,1085492868750647490),(553,8855446076609906958536),(556,1522279351851835410),(560,1094495670428672206),(565,1089990970819895442),(568,1957934),(570,16241279040),(575,14020520860263969022012),(576,75566276427603069115891869),(587,9187564041576979767490),(588,72846193360509894789431449),(589,1121521665232617625),(590,1135039062525976672),(596,12765561280206010277919),(599,16175030459),(600,1135009369000632363),(601,139104932602043),(622,8412728729038447247554),(623,1026944424931451074),(627,66196547657538609962229900),(631,76473561182720885484126380),(632,8301994203254759858316),(634,97022716900882642953830431),(636,9335079443521531822237),(641,34156139369260889183739936),(645,106664977121418),(650,2048046),(654,23757471843),(655,1982691),(665,8892402629996925550791),(678,10738720914),(681,1621361843598065704),(683,36574175444396339576037408),(688,1117024664621220008),(689,7708172341677700124820318760296474),(690,13614206068893428342816),(698,13429788191944845393964),(699,13429788193594314162220),(704,138554573168812),(705,134156727894235),(706,8855301932278463569979),(715,4169450606599229530144),(722,125358218403979),(728,4612203982417885093917),(737,133605360918667),(738,120407194820742),(741,932356186829086862),(745,2810231486030599995779489387459335799288602638),(754,1843393),(756,4427745561524495081490),(758,1121529914052772021),(761,5132068675008003042503825859084482),(763,133605360787591),(764,1117027414004367540),(765,1080950780377014302),(766,76171551124784806201032882),(768,26106331250),(772,911220587444230069240163860512),(773,1445681871819456526),(792,1085487370924056752),(794,8043645193034236928064),(797,5132046388762307148335130596581552),(799,1089973375143764125),(805,14351864145614343323654),(807,14499438098204019736582),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(814,3023169),(815,1932159145617358880),(816,3547451),(817,309519165923766794971811274812),(819,14206428078128464511811598),(820,3318029),(821,3318037),(823,3318039),(827,3318043),(828,3416349),(830,3383583),(834,3514655),(835,3547423),(837,14647165183078376472610),(839,26307657842),(840,27112964210),(841,15973703867),(842,3186983),(845,3350823),(846,12550717587),(847,6146189136449948229232385472061454),(849,3481903),(851,3547439),(852,8043645194133748531233),(856,3383611),(857,1139548159443697773),(861,136905372442797),(862,80273610948675),(868,3547457),(869,3187043),(870,264946977058590268120166260767),(871,27381399666),(872,14647165200672710262850),(873,14942313105852063088706),(874,15052993570294320398402),(875,2974031),(876,3318087),(878,297140974714950986839901093940),(880,3023183),(882,3481935),(883,1139536065151606978),(885,16174686254),(887,3318099),(889,2842945),(890,264946977058585738679398121486),(892,3514715),(894,80273610948709),(897,139104530219221),(899,3579028681705518579744),(900,8265069192108837552161),(902,3219811),(903,3285347),(904,3285357),(906,11143157505202449629224),(908,1585329197751590944),(911,37783101309053563100954672),(912,2973999),(913,32342381650910976496189482),(917,711649014735487006),(919,1089951383434608754),(921,8265127720761850642528),(922,9335079443522806939842),(926,1126033510123397274),(927,125359158288584),(928,109412398870107956040917039),(929,1080944184179867760),(930,702641815480746012),(931,1116972981198831736),(932,10738720925),(933,136355885244595),(934,3449209),(935,15302516878),(939,3416445),(940,15235432615),(944,3383659),(948,684627416971264024),(965,9150679559528296947890),(966,16175087785),(981,11585118278274758623261),(982,9298280542513306992820),(998,136905372590285),(1000,837749804301860922),(1002,864771402066083904),(1003,16980533486),(1004,1026919683100868776),(1006,927821796849270862),(1008,981864992377716826),(1010,1008886590141939808),(1012,11806208973589243494429),(1013,8043645190835213647905),(1015,15790705694060463783962),(1017,95669055742107),(1019,9224214307853307166858),(1021,1126015917870137491),(1023,1135006073687965820),(1024,8892357580805304344770),(1027,4169432588351288246304),(1030,1139531116342124698),(1031,1589806406348177440),(1033,563003284097794077),(1034,130857052004487),(1036,104580127104928642834628634),(1037,58034269170230913495998497),(1073,34156139261156903793066016),(1126,12322934001327489499206),(1127,125358554357963),(1129,563003284097728541),(1130,10551947470165694996502),(1131,119860727767244),(1132,1292568830941724704),(1134,8264979067335235330075),(1136,125358017364121),(1137,3383599),(1138,1585320400517603359),(1139,2892063),(1140,138554640179401),(1141,539769061058762446553242501160),(1142,133605831172243),(1143,1458233),(1144,133605428519114),(1145,125358554341518),(1146,34155733428288629485338655),(1147,1126033512673271955),(1148,134156727894203),(1149,11806425149669892284448),(1150,8855419025868775497821),(1151,2482463),(1153,792347517355601883927392223264),(1154,10551947470165694996494),(1155,86441775180659589822799886),(1156,11142315338119512449038),(1157,8965991420966902775942),(1158,1071980420265459854),(1159,15100797070),(1161,11806479192865622130736),(1162,1135043461982617785),(1163,1130536013192077488),(1164,1130538209128112274),(1165,15571108015),(1166,1445688469694529562),(1167,10671595659),(1168,9335178538109382574258),(1169,16980492507),(1170,19647258394216945615552526),(1171,37782916796570231252451357),(1173,3514721),(1174,2892097),(1175,309514329630138468605683433504),(1176,1071971074416402571),(1177,2744623),(1178,1292586425543950368),(1179,3121473),(1180,707150362641645626),(1181,3383643),(1182,37783396411922745173434400),(1183,16712007861),(1184,3416379),(1185,2580767),(1187,1134987379708313724),(1188,13960339658),(1189,9335079445721964413122),(1190,9334894770095198986378),(1191,16712106153),(1192,3579082717203525926944),(1193,34154552733070276633559054),(1195,64080595611984007657504902),(1196,137453719216323),(1197,139105000005852),(1198,76472860111863345319526560),(1200,1458351),(1201,2048175),(1202,125358017028243),(1203,74957828291418468139728920),(1205,14315123807345938333762),(1206,139105000005820),(1207,16980492475),(1208,102815075917971),(1209,9298276039463032807609),(1210,1126033512875180210),(1211,137455262802098),(1212,9224466514379235483782),(1213,106662426919046),(1216,102816082550923),(1217,195),(1218,136355683762240),(1219,1139547611231699122),(1220,19647258394225192422604814),(1221,120407261962387),(1222,3383631),(1223,16980517083),(1224,14020088505352482938909),(1225,3416411),(1226,1135044010932404336),(1228,24181431311140196295327758),(1229,1548469),(1230,37783396411922195417620512),(1231,9224362949183415115915),(1232,4827778054336911403977479103758496),(1234,282270278151781429998077952006),(1235,11745443982),(1236,1134992872366907451),(1237,8929061886975671803965),(1238,10883876259756947619846),(1239,15973507238),(1240,19647110820264355939139598),(1241,123615100291544634567647238),(1242,9799024774),(1243,132502896591017),(1245,23878056036510077672480790),(1246,626472622208523625060424384684),(1247,139104395944111),(1248,16711983288),(1249,117570471193471488694116358),(1250,3481969),(1251,1135030266030686301),(1253,94905289007684416478355482),(1254,19647110820272602746191886),(1255,87421711761561),(1257,87971601817747),(1259,1008911880251326497),(1260,1126002723596443802),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,8781487944834846146698),(1268,264943046905883796468719206431),(1270,1116994973847191595),(1271,32644945066126123295170586),(1272,14161477779),(1273,120960977428627),(1274,3481963),(1275,32342381569829139229523994),(1276,1139548160517701813),(1277,109411771653779054783848495),(1278,8265123242997524987979),(1279,3416427),(1280,1950091627960090666),(1282,20771479611373918284407259527203119136),(1285,14020088508102268911676),(1286,36271648728982117673140258),(1287,75566571580014598082756672),(1288,1720455),(1289,133605361270938),(1290,13577366650333239574576),(1291,13893189774),(1293,7084252354570109820987),(1294,14094229639),(1295,125359158345932),(1296,125359158337730),(1298,1103507266723184834),(1299,125359426732226),(1300,7084401006900703273116),(1301,14094557319),(1302,1013430876397363357),(1303,1121521666641985730),(1304,417831),(1305,1116998273120706712),(1306,7084387452663326171179),(1308,16308986022),(1309,136905573081145),(1310,133603213525146),(1312,123709823721632),(1313,1139548160517701693),(1314,9335178537559559864540),(1315,1126033512673747122),(1316,1720521),(1318,157786428899360),(1319,1126020317460406426),(1320,133605831098555),(1321,1026944423119003801),(1322,123709823754433),(1323,75565981279710536562999490),(1324,11806479192865420607517),(1325,15302631633),(1326,139101174407328),(1328,13356005721448725102666),(1330,75566276427611317466275994),(1331,76171219038349435975999696),(1332,3579028655864109285390),(1334,16309403835),(1335,1139544862452711644),(1336,1720527),(1337,104576695564622343550132250),(1338,1071971074416271499),(1340,3579082731498653351962),(1341,47153494035810483368894497),(1342,1126002722589589565),(1344,7453250304037310546059),(1345,133605965389978),(1346,1585320400450560032),(1348,616566981956874076480680189984),(1349,616566981956874076480680198176),(1350,1384601),(1352,8855148809893817745441),(1353,9335178530961013186717),(1354,23879015370781403396653070),(1357,16309248207),(1360,981870484633411611),(1361,11806479192865420779552),(1362,13356171399),(1363,111225344855148633803726895),(1365,11879653542),(1367,136905171419305),(1368,15571108047),(1370,1094495670428213395),(1371,16711688358),(1372,9335178535360469369037),(1373,1139547611231781084),(1374,1126030213669077197),(1375,94904624852840169098043423),(1376,15101173917),(1377,2048207),(1379,133055538421906),(1380,76171551124784806201295058),(1381,1508759207657734176),(1382,29319845686895725909377038),(1383,3579028681705249832974),(1384,12953395360),(1385,133055537864839),(1386,9335174031210213761218),(1387,1418702609883824188),(1388,136905372827856),(1389,10738720907),(1391,2048241),(1392,11806479223652350337056),(1393,1031429878388105249),(1395,1292583126337929242),(1396,14020088509751939129436),(1397,123617277192009961460531234),(1398,4612172457219889520669),(1402,309519165813032273038830600224),(1403,104576695564619044209549341),(1405,133055538389127),(1406,136905372745935),(1408,13892804755),(1409,8966198599745780891814),(1411,8117414157133615824923),(1412,4612208486017445355549),(1416,16779190479),(1417,117269494144196338226946082),(1418,137455262777491),(1419,13892845727),(1420,19647258430245742634549270),(1421,16175087817),(1422,11621863147636018077725),(1423,10738720903),(1425,9224362949183415107723),(1426,13577366650333239771216),(1427,9335178535360402260172),(1428,132507124932816),(1429,1126020867819135003),(1431,34155991687204313848217632),(1432,37783211917454912755327005),(1433,76473782579687914410311892),(1434,9297870667660967288857),(1437,14094033031),(1438,32342344752913181934403616),(1439,7674768884197953224840),(1440,9224362949183079407755),(1441,7383693401798483610300883088785451),(1442,3579082717203458818077),(1445,75566645367005737670795403),(1446,130857454813223),(1449,2744641),(1450,1622099),(1451,1117024664956977350),(1453,136905171419337),(1454,1089972276974420082),(1455,13577312604388730609711),(1457,15973761159),(1460,1139544311555596466),(1461,39548995546995263852230228404205830286),(1462,16309428443),(1464,4612208489316651335712),(1465,37783396411922745173442592),(1466,1117024664151253160),(1467,1139516821147566234),(1468,1135043461982617789),(1469,1002758937318736161087940681743),(1470,12349300883),(1471,72846193360509895997669536),(1472,37781330205425513064038426),(1473,8892357587952868016288),(1474,138554640040137),(1475,8412728729037172129949),(1476,133603213639846),(1477,15973761193),(1478,8412710713539151020189),(1479,1071952929722081323),(1480,10671595674),(1481,16309428411),(1482,136902151209136),(1484,133053390569618),(1485,16241868935),(1486,123709286875256),(1487,3579078213603831447581),(1488,136904500150466),(1489,11806208973589042167833),(1490,11806479192865622130720),(1491,122105197422654854925770786),(1492,1126002723327918234),(1493,11806479192865622065184),(1494,139104932921525),(1495,12550865077),(1496,121510666305743),(1497,1139531114798727325),(1499,1067478471113531586),(1500,1558357084788719707),(1502,6368958896100940945220405467365416),(1503,132502896590990),(1504,193528878342176),(1505,1589821252104241226),(1507,1094478076094660755),(1509,106115221553311),(1510,8855279415932480438384),(1511,8892402629995650326701),(1513,10551947455322220896270),(1514,130855844044935),(1515,76472970792326687394119834),(1517,19647258443765338347929626),(1518,16711565465),(1519,133605831172274),(1520,9150593983438124425377),(1521,9224358440635716550794),(1522,1507503),(1524,32340979549718945017839630),(1525,1008859097048932395),(1526,1080980472493310064),(1527,9261274451721691979819),(1528,32644945066125572801159182),(1529,130855374209190),(1530,15168299174),(1531,954879131560116373),(1532,138001998373010),(1534,15369437304),(1535,1876175),(1536,1071982069801410702),(1537,1630414672719790122),(1539,130857051480199),(1540,11409670190),(1541,1121528814340161702),(1542,9335178522163913654445),(1543,7600896314770914394139),(1544,8855274911783164182555),(1545,1585335794820972573),(1547,7600923311624432263215),(1548,7600923336362504347663),(1549,1089970077414260850),(1553,810742502202261534),(1554,309519165923762285324668370958),(1555,864790096045736000),(1556,76171551124784806201073842),(1557,1085464278964977830),(1558,7084391984856363483200),(1559,1071958978312134825),(1560,10671562887),(1561,264946674421302480245042307086),(1562,1099011915781652647),(1563,91270136619150),(1565,1117015867051802776),(1567,136355684155504),(1568,16174882992),(1569,11584825526706189361181),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,136904365957305),(1573,11585118260681968443421),(1574,136354475909272),(1576,1139547611231781052),(1578,12349202567),(1580,9335178535360401997996),(1581,1130531062839468198),(1582,113809252540446),(1583,12987016787981905813536),(1584,1085466478122352670),(1587,136905372827824),(1589,7490215850328657715346),(1591,16980517051),(1593,990912328639144093),(1594,9335178535359059763357),(1595,16108036281),(1596,18943669321190374361728578988364128290),(1597,11585037196439035723823),(1598,13355929156955920621615),(1599,9298140884736309698590),(1602,8043694749126906568850),(1603,1121502422638133421),(1605,1117024664621293736),(1607,91270203826323),(1609,1134975281925840971),(1610,1071953480082833547),(1615,102815008669830),(1616,309514329630138468605683433501),(1617,1126020317459988618),(1618,125358017028231),(1619,9224362949183415107788),(1620,37783211921949165929889821),(1623,139101174407344),(1624,1139531666702287002),(1626,132507124932784),(1627,16308813971),(1628,564558995374088326893951664262),(1629,34156102444244244965670944),(1630,7084252339176946802713),(1631,9150666055327558205606),(1632,869283249372528670),(1633,101165808476307),(1637,136905574195384),(1638,15100928159),(1640,225322920576877649162462814222),(1641,1116991675178483832),(1643,13355924648408021327914),(1644,9298023757610624966720),(1645,1121528811319943341),(1646,133603280773290),(1648,1026944424931246237),(1649,124806650757288),(1650,1026923531391565992),(1651,1026919682631073959),(1652,8412526040113757872262),(1653,869297544769167533),(1655,1012654900665982928595003260938),(1656,990912328102273181),(1659,16308986040),(1660,8412557571908487667847),(1661,153824247165813226898073070772647151149090),(1662,139103590383803),(1665,12550865043),(1667,12349489327),(1668,125356876431532),(1672,133605361016971),(1673,810742502202212376),(1674,1139544860909068476),(1676,1026919682631098536),(1678,927840490828922958),(1680,86446239585456102966550542),(1682,873799492578656390),(1683,1121497474366013608),(1687,1116972981198831731),(1688,1008905284121591904),(1690,136354475171936),(1692,711654509138894875),(1693,136354072518746),(1695,24181431311148993462222862),(1696,136351925035066),(1697,1360188245757255722),(1698,132506722255014),(1702,11806425149670160719904),(1703,1621361843598065703),(1704,8265069139324829949967),(1706,75264045004238355592478914),(1707,1135044561695826115),(1712,122408351372412926619615298),(1713,123315045737123898500644930),(1714,1507463),(1715,1585329197751541792),(1716,14352927002824930574376),(1717,6125535304028468298201679662481442),(1718,13960339591),(1720,21763284487978060213207046),(1721,8377254202826782809875593961103402),(1725,16779190447),(1726,1441249191900184608),(1731,10551893420373096783894),(1732,1139547611231649980),(1733,14020088509750865256508),(1735,1360184397399375886),(1737,122406174417886809864421391),(1739,132506252443807),(1740,133056477839526),(1744,8892267487368991449230),(1745,139104530219189),(1746,13577348635934797013040),(1747,13577348638134156230704),(1748,86441553765684210439553055),(1749,225328965611808598279024017439),(1751,9335061411529963667552),(1752,1085492866602918065),(1753,136128068075627420567365118791552516448262),(1755,279807093454708262015361998880),(1757,9298239962829606625341),(1758,8855419025868774957083),(1760,279803768724178326555694850080),(1763,136355548913776),(1764,123314123386407213708361757),(1765,1585388571379499040),(1766,309517351944682983435171766286),(1769,8043708243427744768027),(1770,1359929),(1771,96725207695351221758197774),(1772,15973810371),(1773,1914091971288039472),(1775,792357796324418850233786949664),(1776,8080601748622762098766),(1777,8080601732130087682126),(1779,16308936857),(1780,2914887322415409610766),(1782,124805778129034),(1783,1080977168656080974),(1785,1080962878159519856),(1787,1135026959979126877),(1788,41875144472763757057525538908229812372),(1791,104576031436796394391986205),(1792,1026919682966642856),(1794,10551803340134145040398),(1796,32342344752912628957028366),(1798,1116994970222714923),(1805,1080966172666880043),(1806,7600896314764337471503),(1807,5801308950768048777592174132060182),(1812,16980533489),(1813,8855301930079440609313),(1814,864774697848676383),(1815,711652310518341665),(1822,136902151209133),(1824,9298275991627162722397),(1825,9298086840441269624910),(1826,9298239962829606887517),(1827,9298140900131283918875),(1829,136355683876942),(1835,1135039061318017102),(1837,114857251103380087652335676),(1838,6789212565475876470904),(1845,16040738983),(1850,16711688370),(1853,15638085799),(1857,66800715464475091397607563),(1861,136355684155599),(1863,136355549823183),(1864,16242040998),(1865,62871485216827957081915532),(1867,8117553796212875042955),(1868,1135044011537268929),(1869,14698537107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc287820b0655 0x58c340867d0e9a 0x205c03e842301ca 0x220421284290186) (w 0x39607a889f006a 0x2fc430c8b2b02f5 0x130c19a88910432 0x227c32c86d51b92)) (q (w 0xac431284c101ea 0x205c23a836d06d6 0x22b443487f50186 0x1e0c24d88c68417) (w 0x21ac45782db05ba 0x12f4448432b88ea 0x186c07983d707b2 0x8bc418817b0ad6))) (q (q (w 0x1c9c195820b063e 0x22b41b6836b0792 0x1f423a87f510d2 0x82e26080c3102e) (w 0x1b546e484c3021d 0x11400386570cea 0x93c48480b5004a 0x238c6c3816304a2)) (q (w 0x22ec10586bf0cfa 0x1fd443488ad0af2 0x205c03e80f5113e 0x195a003c56f0186) (w 0x93c05a8025008a 0x238c6c3816304a2 0x20c2105c07d0cfa 0x1afc5d5832b895e)))) (q (q (q (w 0x358c26388910416 0x21a445680071192 0x30c40b84750fea 0xd444084250852) (w 0x1e07280f5113e 0x131c5d5832b1121 0xcae23a80f5113e 0xb346d882991231)) (q (w 0x1914323861b0b4e 0xcac46442998c86 0xdac16a831b0532 0x130423a88af06da) (w 0x186456c8b328657 0x11b426188c91122 0x1afc10586d51ac6 0x22b426080070656))) (q (q (w 0x205c21187f510d2 0x220421284290186 0x39407a889f006a 0x1b241e4836c800f) (w 0x1c28789510e16 0x22b4440807d01ca 0x3d444f87f510d2 0x1e061881708ea)) (q (w 0xdb41e480710811 0x1a9c34382e912a2 0x22b4287870b0d92 0x3d444f87f510d2) (w 0x1c061881708ea 0x15e428f8d5481cb 0x34244188bab1192 0x332c170847b0486))))) (q (q (q (q (w 0xb5443588af15b2 0x2322174c47506da 0xf8444884c70532 0xb7c3c188e107f6) (w 0x22bc17488c71292 0x108c07a889f10d6 0x3942608007006a 0xc6c1b682d50f8a)) (q (w 0x2f3a072c47506d6 0x2abc60d42998af6 0x15542bd8bad0a3e 0x76c74842e995b2) (w 0x30c40b824504a2 0x39435f88e30b12 0x1f1400380350846 0x1cbc74d863081cb))) (q (q (w 0x97c20480830112 0xd4211800701ca 0xbbc10840078f8a 0xb8201ac1e50ab2) (w 0xba2072cad90486 0x161c43588af089e 0x1b1c21482ca8423 0x23245448bab1ac2)) (q (w 0x1f3412f88810422 0x121c56f8691122e 0x22bc30185551742 0x227c43488ad10d6) (w 0x1e8a108c47501ea 0x224426c85c51722 0x227c191899d16e6 0x1c5cd847501ea)))) (q (q (q (w 0x9164188211118e 0x2e7c3d1818d0c7d 0x20c423a80f5113e 0x10a421283008597) (w 0xeac1ec87070846 0x227c53884831102 0x248c44882cb01ea 0x91446488bb0b0e)) (q (w 0x64c2514245800e 0x2c6c1228473046e 0x20c45cd82110a3e 0x2e42108c00701ea) (w 0x2a2c4634237822a 0x227c19984d916e6 0x1e8a122c47501ea 0x31bc4648245046e))) (q (q (w 0x15d2003c0070422 0x194a108c2191756 0xac40fe82350c02 0x27141b6836b0b36) (w 0x144c38587050d92 0x227c3fa88ad100e 0x23041ba847501ea 0x8de0618817000e)) (q (w 0x1d3a122c1fd1419 0xba612882cb80e2 0x22bc16a82d103b6 0x2204061881706ea) (w 0x3d444f8237085a 0xf2a180c0071182 0x132446487a3023a 0x101c3978891098e)))))) (q (q (q (q (q (w 0x22bc1688d0303de 0xba2195c0f5113e 0x22041ba88af03ee 0x1c4608237085a) (w 0x3d444f80c3102e 0x2834196833a85d3 0x220421887f505d2 0x1c4608237085a)) (q (w 0xcd607a889f08ea 0x232419dc61b0c85 0x130418d856f0c4e 0x8bc6b4871686c3) (w 0x166417483350aa6 0x1b1c495850f06c2 0xdd423a830111f6 0x8dc21880c3102e))) (q (q (w 0x1c46080f5113e 0x944038832a845f 0x342416881cd03b6 0x24ac1b6850f05aa) (w 0x8bc39d87390d92 0x205c1ba8475115e 0x10b444084230186 0x230407a889f046e)) (q (w 0x8ac506422f800e 0xac42cc8d0903fa 0x143c1b6836105aa 0x238c49586bf0e62) (w 0x1fd4457822f0d4a 0x30c40b837508ea 0x3d444f82370862 0x1f120fec0071182)))) (q (q (q (w 0xa9c55f80c701de 0xa4441881d31176 0x3bc2fa8b5c81df 0x190c30c82cd1122) (w 0x9142cc856f0c8a 0x250435f836d05aa 0x11d43fa86a111c6 0x205c00388c106ea)) (q (w 0x350a077c8c70186 0x205c1ba88bb0432 0x2422115c8310186 0x22bc07788bb0596) (w 0x10c4061881706ea 0x227c11b842d1102 0xc6c00388c101ea 0x232418e831f1356))) (q (q (w 0x11d40fe88310646 0xefc6b540ef8982 0xba610c88ba845f 0x1b24353836d045e) (w 0x1fd445680ef0e76 0x2304061881706ea 0x20c418e831f000e 0x8aa077c47503fa)) (q (w 0x1b24353836d05aa 0x7f4077850f0e16 0x30c40b837508ea 0x1c46080f5113e) (w 0x30c174881681df 0x2ec01089a483fb 0xc0c21d89e30086 0x1fd443481fd060e))))) (q (q (q (q (w 0x353435f86b106ea 0x205c00388c108ea 0x844d6422b8186 0x278c38a80430176) (w 0x7f418383030876 0x1fd4434822b038e 0x1afc35888e306ea 0x1c46084751a9a)) (q (w 0x1662010c0c3102e 0x1430d83450d66 0x224426384c31192 0xb4c178840719ca) (w 0x76c03882d10d3a 0x227c457843b13c6 0x1304463837501ea 0x11d46a686c5138a))) (q (q (w 0x30c40b80071182 0xc64065872e8087 0x18846398b4b1ada 0x131c3d188910242) (w 0x84c03188c911a6 0x130401088310086 0x22042c680ef12a2 0x108c2168431085e)) (q (w 0x11d407a889f046e 0x205c00388c106ea 0x76c4e640218186 0x10b474588808087) (w 0x227c01086030aae 0x1c460847501ea 0xdaa003c0c3102e 0x86364836d0792)))) (q (q (q (w 0x18e36486a71bad 0x273c0888c310e5d 0x1f143c187a302d2 0x1c0c08189030e) (w 0x1e07a889f08ea 0x2c205dca2102a5 0x1ac061c15301d2 0x3d62168ace81df)) (q (w 0x172a0b4c4c7094d 0x1b8420941c787da 0x8ae18d847e83fb 0x131c41f84cf0295) (w 0x8de2c785488297 0x16a174c30f02e5 0xf9c53a89310126 0xc3e30c8ca68603))) (q (q (w 0xcae2aa85871bb1 0xcd65f286131235 0xd860cd844d0a31 0x2f5c1eb80f31331) (w 0x2a521bac619096e 0x12dc5eb83d701e6 0x2a4a1e1c61912b2 0x2b9c48243c98af6)) (q (w 0x1cd468a43f38212 0x10264a18306880f 0x1cf220bc269165d 0x2e1c24c44258c3e) (w 0x131c287446d872e 0x11d635f88fa88df 0x11ee2ac85870b51 0x11fe03584490161))))))) (q (q (q (q (q (q (w 0x67224cc0d302a5 0x74c147419d86e2 0x1f43054371839e 0x12aa24dc26911f6) (w 0x17d462c44a38992 0x68c23644e383a6 0xc543f9831288db 0x13ee481883c862b)) (q (w 0x1b5227ec6e71489 0x128a27fc42b084e 0x31ac25d44a381fe 0x158c1834501896e) (w 0x14360bc87e88a0b 0x145e1a083451be5 0x14e608c811d0e85 0x8942c7808104b9))) (q (q (w 0x2adc050454983d6 0x30fa2a8c1eb0a9f 0x269a2a9c1eb1472 0x28e428f858f180e) (w 0x154c1788df30442 0xa7c3a1829717ca 0x7ac16981eb0a92 0xeb61d6883c8a93)) (q (w 0x20ba27dc82509f6 0x20fa2a9c88f0212 0x9a4126455f9c5a 0xe4c13383788ac7) (w 0x159c430426785da 0x12b22b9c37f0706 0x1974553457588aa 0x16561fb8b3e8afb)))) (q (q (q (w 0x4409687fb17c5 0x15f62be8d4c8b3f 0x14622d4c39d1949 0x10520d1c4f70346) (w 0xb945d745cf80fa 0xbe651082f88bb3 0x30ac139c2730fb1 0x157a2efc297136e)) (q (w 0x6843bc87bb02fa 0xdac49b8d8a8343 0x179e1348a148abf 0x3032300cac1145d) (w 0x182e279861b068a 0x302a2efc2250bbd 0x11dc235460f8b0e 0x2314134884c88ef))) (q (q (w 0x18be60b887e8c4f 0x83231bcc7f0f75 0x18e60ba8259023a 0x114a31fcae31131) (w 0x5d405343cf879e 0x1f641788d0888a7 0xf644cc4641852e 0x1e6a328c89b0c9b)) (q (w 0x226c451887703e6 0x7ce4e38827110e 0x58a32bc19b0a99 0x3920dbc109036e) (w 0x91224bc1d5092e 0x276468c4245878a 0xb9c2f643c58402 0xe4c19e82668bdb))))) (q (q (q (q (w 0xe141c3842084cf 0x10841fb841e867b 0x196e1208e5c8843 0x3fc44389231145) (w 0x250418183090652 0x226c10c824d0d42 0x19760e5879b0b1a 0x196a332c199162d)) (q (w 0xe4c1bc8ad10576 0x39721c9c2ed0c06 0x58a140c1ff0502 0x312c35b86850596) (w 0xa4472e834f1146 0x1eec3cd80f7059a 0xa041b981e5104e 0x199416889c10c06))) (q (q (w 0xb341c981a502ea 0x72c2f280a105da 0x97c32e42818046 0x69414082bb172a) (w 0xa4416881db0726 0x209c05082ed059a 0x69601181cb0bca 0x72c0d2848d10ed)) (q (w 0x69605085510046 0xaf2140c34f1c79 0xaf617682cd05da 0xb2e25485b71b15) (w 0x25044c98757060a 0x131c48281090cfe 0x72c561887686e7 0x154401181a50c36)))) (q (q (q (w 0xb445638e7a8727 0x188473a829f1d32 0x72c43b8ac30c3e 0xe4c05082ed0046) (w 0x19046834393834a 0xbb44e0839319d6 0x6962f281a50142 0xb321c9c5351d31)) (q (w 0x28e2254ccdb0c82 0x338c4ba45b7805e 0x187c51e823b078a 0xf1615f82010542) (w 0x1ee0de81c100f5 0xb3416983c50849 0x14ec47b43c58542 0xa8430f82d3078a))) (q (q (w 0xb4c29d8a6c8c83 0x2cc43db465b8542 0x21d441d88850f2e 0x49c097858d068a) (w 0x6ec674822d023a 0x29b432081a505f6 0xe241698201078a 0x14c42ee8a5108aa)) (q (w 0x187c32d85d50586 0x2532161c2a1059a 0x1d2c18c4389825a 0x12f45a08059164e) (w 0x196e09784e10976 0x2f5a1c4c0110711 0xb4232ec39f08b6 0x19b60f1866585e2)))))) (q (q (q (q (q (w 0x1d62338c69f04a5 0x386a339cbdf08c6 0x203412c467584d2 0x1a062428b9c8cf7) (w 0x7a2116c61f0459 0x4445c841e989d2 0x9262c7824889d3 0x125a01ac28b0069)) (q (w 0x267c59144978656 0x1a3600489788d13 0x2fa1a8c61f06a1 0x164418040bf899e) (w 0x120631084808603 0xbe234fc0111299 0xe9c32e42f9996a 0x1ab65948a668cbb))) (q (q (w 0x71a357c15d1c3d 0x18842cf41c78b22 0x8a62c582288b23 0x2f2a077c19f01dd) (w 0x2c0c538459f84be 0x84611882108d67 0xdd2118c52907bd 0x23448743758e6a)) (q (w 0xf7e0f28664811b 0x16a2294c61f0d19 0xedc35945a98742 0xa4e26382928ccb) (w 0x8a001c1090005 0x45c4e7468d80fa 0x1ae621e8bd48d67 0x138427e8bb70979)))) (q (q (q (w 0x3fc3cd44fd8c32 0x381407b84088d87 0x12b42df8cd68dc3 0x133426586d28b7f) (w 0x22bc0158a6e8dcf 0x349a38bc5310a5e 0x1bc397c0a105da 0xe4e1c986928e6f)) (q (w 0x1cba39ec61d12c5 0x2846438b95066e 0x32bc1a78736866f 0x33421a7c0a1172a) (w 0x3304443807d17d6 0x156c0ba8199080e 0x17d45d68a5d0696 0x284176860317fa))) (q (q (w 0x21640d2834f04be 0x154401181cb104e 0xa04397434b8bca 0x1be050806f0696) (w 0x1be03784b30141 0x1bc1518e7b1d31 0xb3405082ed13e2 0x72c2a781ef0fca)) (q (w 0x179405082ed0046 0xd2e2b889268503 0x17a2140c5510501 0x18ac07d84db0b6a) (w 0x272c63d87411416 0xca44a089ff0eae 0x167c03e87ba81f7 0x3ec350824d04a6))))) (q (q (q (q (w 0x1e6c1a4889b0432 0x180c5fe88271972 0x4400480a105da 0x6940f281db0502) (w 0x8c0e588a3113a 0x1bc2f2854f03d6 0x37341c9888681f7 0x5d445181a500fa)) (q (w 0x8c0e5889b04ce 0x8b42f2806f03d6 0x153c0f28337069a 0x1be07d82810142) (w 0x3ec050819904cd 0x1bc65c879a81f7 0x8c0e580fb0f76 0x442a781e503d6))) (q (q (w 0x2ff42f282810012 0x1be05082ed0c06 0xbb43018bfd0952 0x39d405040fb8142) (w 0x1eec4f48826849b 0x934148889b0332 0xc6c1768379034a 0x76c0e580a1172a)) (q (w 0xaf439740fb81f6 0x3ec03782830512 0xbb40a4854f0142 0xfa2037c5e50142) (w 0x143c3dd40a187ee 0x6660f5823681f7 0x4ec09a804902b5 0x6966fc8154826b)))) (q (q (q (w 0x22fc44a83251069 0x20ca0e5c8850f92 0x208a11bc76d05be 0x9363db88750212) (w 0x99e55084091a41 0x57e690815f02c5 0xa0623382a50bb5 0x4ea0ffc1ff1555)) (q (w 0x324c44a4283809e 0x5d40ab82588513 0x6e60dc884a857b 0x1eec443865110ed) (w 0x21dc24d889c85db 0x108c07243378f76 0x36241238aba8693 0x159c36b8410869b))) (q (q (w 0x58c6d98020869f 0x1a1c357807d01be 0x11bc5b9870b065a 0x207c414876d098e) (w 0xde641288230f9e 0x22121c9cd510f75 0x1f443f43e9898e 0x1bcc57b44078f86)) (q (w 0xccc41a440994b2 0x31d2254c9a90f1e 0x4d40aa44b38be2 0xfa61f48874826b) (w 0x9ca26dccd91079 0x1ac0ab427384f2 0x63458f4279833e 0x16642168e568a9f)))))))) (q (q (q (q (q (q (q (w 0x4943ea45518b3a 0x9a401145678252 0x211c216883a8b3f 0x176e216882e8b6b) (w 0x143c28984291ac5 0x1d9416f87c68bcb 0x8b41138cdc8bd3 0x27146d283668be3)) (q (w 0x17d63af875b0d92 0x194627b8a411449 0x1ab236bcac1144d 0x18ce32385a30c66) (w 0x12141198c5d11e5 0xc9c3e2802b0f7e 0x1efc3da84dd091a 0x3e469c878e8d5b))) (q (q (w 0x1e743ca894a8de7 0x1bcc412472f89ee 0xc8441d46f39542 0x86443e47378f2e) (w 0x1f0c0bc87a08e97 0x1d46134859a8e9b 0x289c43585ff0d01 0x4ca3a9c60b03aa)) (q (w 0x13dc2708a33032e 0x190c6288cf70b6e 0x1094320823f00f6 0x1d4c5368cdd045a) (w 0x1ee037861b068a 0xaa212c2f31ac9 0x100417047539426 0x2474286475998ce)))) (q (q (q (w 0x61c3b7450d8642 0x1e6a3adc7630ef2 0x2b5c183475d8306 0x1e8e5c38a2c8f07) (w 0x1efe0768c491465 0x27fc25385b919ad 0x20ec35083d91326 0x21343df82530296)) (q (w 0x211428f869f044e 0x1a740ed82550046 0x84c02881bd1a06 0x2b4c038816d1072) (w 0x52e0b984a50b5a 0x1aec41f8293108d 0x17fc41d884b0336 0x213441e831b0f7e))) (q (q (w 0x191c30d8621184e 0x8041888319057e 0x21240b68d03053e 0x6f61e2851f108a) (w 0x212253c5ff1095 0x2120dec173037a 0x6f60b981bd0d3a 0x2122dcc0530fa9)) (q (w 0x188404d87f7053e 0x6f4028814b107a 0x26e0b983c51092 0x7ea0a5c49f09b9) (w 0x185c26d41bd87b2 0x16341dd449f8c3a 0x136e08484ac8777 0xeea35dc58d1029))))) (q (q (q (q (w 0x2a6c28f43bb8aaa 0x199457d47bf8d76 0xeee1dd87bf03de 0x262078c2e501e1) (w 0x9a440340998012 0x1f1624781768f7f 0x1fb603787cb84b2 0x5e63ea81790e89)) (q (w 0x1fce18d822d0951 0x1fd618d83170951 0x83e2a1820f197d 0x202647d892d0e31) (w 0x6f2405c5ff0f49 0x6f641988bd13da 0x2e82408cb93000d 0x1f3619587cd17fe))) (q (q (w 0x161c65a87591741 0x183a40bc32b102b 0x1a418cce719c6 0x10841d448499c52) (w 0x21765d8802a8843 0x1af400d8a050fa9 0x1bf64a387430dfa 0x10861db8bff0841)) (q (w 0xba6174803317f1 0x1a8c1848a3104a5 0x58c33f86831282 0x13c403484ee90d3) (w 0x1464560844d0ca2 0x97c17c44ef89ee 0x30e0cf80c285f3 0x12ec1eb84c11599)))) (q (q (q (w 0x372c25b44bf897e 0x266433e83d70dfe 0x12de25f80f302c6 0x3812143c58b050d) (w 0xae44b044bf9286 0x172c02c81c689e3 0x172e0f5869c838f 0x26e0378c2d0135)) (q (w 0x2612328c1eb17e9 0x147c48d8be50c26 0x2582435c06f1006 0x9dc613886b0536) (w 0xa6e037880304e2 0x32541248cb70fa9 0x7ac2c7886b0536 0x1e4214dc06f1006))) (q (q (w 0x8ac18b480381fe 0x15a41eb8213097a 0x8ae310857114c2 0x1da21cac48d0729) (w 0x1dcc3be82330d72 0xe5400387750b1a 0x4dc513894907c6 0x12143be87730eea)) (q (w 0x15a62ff8006872b 0x1b9c197c6bf065d 0x266437a867d0856 0x5dc03e80f917a6) (w 0x2b041b087630eca 0x1dec3b8876707b2 0x3e63b787730efa 0x1b6c36c820b065d)))))) (q (q (q (q (q (w 0xebc1e1432f84d2 0xcbc2b4846306ea 0x1d9c3b2817700fa 0x1dcc3be877b0ee2) (w 0x13f2197c7630ede 0x2ecc197812b1506 0x196c3b48227003a 0x182c07c87770b22)) (q (w 0x10343c284851296 0x1bc3c0876b0efe 0xe544b186490b0e 0x122c3be8773144e) (w 0x30d451c40f9891a 0x19043b4822d16f2 0x17fc00382fb0542 0x1e14242864901f2))) (q (q (w 0x187c2b440f9891a 0x3e6246878501f2 0x146c191821913ed 0x2b243b7876b01e6) (w 0x258c1eb83e517c6 0x1874478846300de 0x289c31285ff000e 0x10342468785090a)) (q (w 0x3e43b683950efe 0x122c3be877309ba 0x2740e68e92865f 0x51c1ab8a290906) (w 0x257432189f90b8a 0xff41fd8a1117c6 0x118c4b183e507ee 0x289c2ff800711e2)))) (q (q (q (w 0x10342468785090a 0x1dcc26e80f9072a 0xd7c30c848b0efa 0x1dba0a3c32f0f0e) (w 0x15a20a3c14700de 0xcbe24687850c2e 0xdd63b9877d0899 0xebe3b9877d06c1)) (q (w 0x5d41d78dab0ec9 0x86413483750a32 0x1db424289630ed6 0xe540a3877701f2) (w 0x1df43b9894b0efe 0xcbc037876f0916 0xa642ac8d1286eb 0x15e432189f90b46))) (q (q (w 0xdd43c08587088a 0x289c245894b065e 0xa66242877d0ee6 0x35f2197c6d70ec5) (w 0x15bc37d85a70d92 0x133c57680ff0956 0x29543b7832f0646 0x1db45138b8302ea)) (q (w 0x51c3bb83d901f2 0xa643c3877f072a 0x1dcc24284450b0e 0x21742b443758efa) (w 0x1dcc3be844506ea 0x51c2468785090a 0x15c4576832e86eb 0xa643c383750f02))))) (q (q (q (q (w 0x1db40a3877707b2 0x1dfc3b9877d01f2 0xd9419c40f9872a 0x18ac3af85f50d92) (w 0x27146d341478c0e 0xdac2fa86c50c56 0x130c262896a8533 0x2c7c4e98768865f)) (q (w 0x38bc1af875b123e 0x2e821afc1750ef2 0x2f7c003436589d6 0xe5607c877886eb) (w 0x12ea1d7c61f000d 0x10e442843c389c2 0x1a1fdc385070e 0x33f441544398fae))) (q (q (w 0x11364908006888b 0x1a262c02b1575 0x175400344fd8bfa 0x107c2d08c8a8ad3) (w 0x13c4d345798a82 0x1a7404387468b43 0x16842d3c9a703d6 0x163c0ff81a88b43)) (q (w 0x7ac45985df03d6 0x28f40f5825712c2 0x6a62c785a70b42 0x6a60d482550d39) (w 0x6a404380810e8d 0xe5c35681ac8353 0xd7c3b741ff8f6a 0x4241918304872f)))) (q (q (q (w 0x169e19183068b43 0x1a2eac0811501 0x16b4153446388c6 0x177e30e8006854f) (w 0x17e22ebc5d7000d 0x242c00345f58b5a 0x147e2d6851e8bf3 0x1a2e3c5c7000d)) (q (w 0x173400345d18ba2 0x17062e080068b9b 0x1a235c5ad08d5 0x17ac00345fd8c2e) (w 0x17be2f780068bd7 0x1a22ec45d000d 0x119c003446988d2 0x17262e4800688cf))) (q (q (w 0x1a303c5ad0c45 0xa9400342a18542 0xa8e1518006854b 0x1a305ca13000d) (w 0x29b400346179592 0x187e55d80068c3b 0x1a311ca6f000d 0x16b459946419472)) (q (w 0x1ab638180068cb7 0x2e6a35cca47000d 0x2b5400346d98b5a 0x1b9e55a80068db7) (w 0x1a381c5ad1731 0x30a4003475b978e 0x1d964c380068ec7 0x1a3b3c973000d))))))) (q (q (q (q (q (q (w 0x33dc00345838b06 0x1dae47c80068ed3 0x1a3b6ccdd000d 0x3144003477b9712) (w 0x21765b480068faf 0x26f2435cd57000d 0x344400348818b5a 0x227e54180069123)) (q (w 0x1a456cd89000d 0x379c00348af9b46 0x23062d68e4a9177 0x1a0d5c1ab000d) (w 0x30d400345c38b86 0x232658a8006918f 0x1a468c8ed000d 0x16b40f4478b8f16))) (q (q (w 0x234e2d68ad283d3 0x1a186c5ad0619 0x14a400346658cca 0x236e47b80068a53) (w 0x1a015c02b000d 0x118400342fb85f6 0x237e478800688c3 0x1a116c22d000d)) (q (w 0x16b46cc435186a2 0x23c651e800691db 0x1a161c2c3000d 0x1cf400345ed8bda) (w 0x1eb62d687ac8e7b 0x2b1a1e2c3c5000d 0x19cc00348f38b5a 0x23de2d68e908ce7)))) (q (q (q (w 0x1a2dbc5b7000d 0x16b423b48f992ee 0x8ce119800688ef 0x1a1a6c34d000d) (w 0x1d4c00341e183c2 0x12ce25980068b5b 0x1a2f8c5f1000d 0x1fcc00342818502)) (q (w 0x1fce5b680068ea7 0x1a24fc49f000d 0x17dc0034901996e 0x240e54d80068bef) (w 0x6b2003c4c5000d 0x1614417414b8296 0x223410c8562898b 0x30da485c825111e))) (q (q (w 0x1922045c08b03d6 0x163c04a800b05d2 0x16fe1ec85be85d3 0x11f40a682c501b5) (w 0x1d6c23380cd01ce 0x26d206dc971054a 0x39e4c082e90b96 0x3fc26783290a09)) (q (w 0x9dc1388012829b 0x9de58e87aa84e3 0x211441d80bf0f21 0x30409d8156817f) (w 0x20f448580228183 0xa960ed806f03d6 0xb1630c8d3b0bf9 0x9162cd82450b31))))) (q (q (q (q (w 0x60c44386010f31 0x20f442a888b0fd6 0x31dc2a142e98eee 0xca62fe851f0c8e) (w 0x7ac47184750045 0xbcc1748329054a 0xb14447861b05aa 0xca630c806f107a)) (q (w 0x21d42468719110d 0x13e4322860d1562 0xc8412287990ade 0x35345d1831b063e) (w 0x12543bb82e911f6 0x1afc398826916b6 0x1a9447180231256 0x147c32382a503d6))) (q (q (w 0x21543ef888b0bfa 0x180c30d8825111e 0x1864037883d058a 0x33ea152c32905a2) (w 0x6241af42c58862 0xca6216870685d3 0x191c2a18c7705a1 0x2a2a1afc5fd0a3e)) (q (w 0x2a223ac33309b2 0x31c2eb450581d2 0x9041ac459b8192 0x1eae0ba85188eb7) (w 0x18aa3f5c5ff0055 0x18ea485c6c10eae 0x7541a687d70482 0x1cbc322457b8af6)))) (q (q (q (w 0x1e540c187728c77 0x200c41e472f9072 0x1b0e36188868f2b 0x200e3d280ff1125) (w 0x3c00a881b10b1 0xa1403480b09223 0x246624981a0922f 0x68248ec3c717e5)) (q (w 0x5d427b806f0e92 0x1d760c4875c89ef 0xe5c3ae8cbd107d 0x1cbc4218a268ebb) (w 0x210e27b875d09e6 0x289c3be81830f39 0x1cbc3ae84f31086 0x19ea27bc06f09ee))) (q (q (w 0x376c36243c38786 0x284233dcd4d04d2 0x29ec3ea472f91e6 0x50e0a188a09087) (w 0x24862548a1b1099 0x1daa493c91f12ad 0x1a04298852b0bfe 0x18ec45b4681874a)) (q (w 0xe8418d83230642 0x16aa31dc52f0a62 0x14bc296825f08a2 0x2ac40158d968b57) (w 0x14ac24688b30bfe 0x51c63c49298a5a 0x1c5c3ff88a70ae2 0x1f9c24688b30bfe)))))) (q (q (q (q (q (w 0x309c415863b10b6 0x1a040ea81d703a2 0x8c55889291156 0x167c295852d1236) (w 0x24a4455848d16ea 0x75c0e88c270a56 0x16ac455414783aa 0x2fa445345ab84d2)) (q (w 0x20ac03e863b0212 0x17fc558876b10f6 0x14b4298852b1166 0x8c24685ab1116) (w 0x309c296852b1236 0x7540e881471846 0x111445b414783ae 0x17fc2c144458636))) (q (q (w 0x22cc29581470a62 0x17fc4594147891a 0x16ae27683568b07 0xba412f880f08dd) (w 0x22cc5fe82f318ce 0x2264613852f0bfe 0x7540e887ff028e 0x12be257888b03ae)) (q (w 0x12bc16a85ff17f9 0x12be298852b0ed6 0x162e2c5827f1969 0x24ac3be81890a25) (w 0xb541b386c705e6 0x51c44c85831382 0x7443ff8c270646 0x1e722c1c1d703aa)))) (q (q (q (w 0xf6410c81fb160e 0x38c45384c71942 0x22642c185df1116 0x1ffc6138323028e) (w 0x38e0eb81d503a2 0x61c31f81ab0f39 0x1afc4898bab05aa 0x23e41488c7b0d62)) (q (w 0xc8c0a3889910be 0x7540eb81d1184e 0x38c45385830046 0x110c05280a310f6) (w 0x168c65a842304be 0x20ac1ac852f0a5a 0x7540e887ff095e 0x161c2c5802303ae))) (q (q (w 0x76c0c4843a8147 0x2ff41798d450efa 0x32d412f85ff1166 0x8c45382190b0e) (w 0x744613852d0a56 0x51c44c81d503ae 0xeac59e40a58b16 0x2ffc2a084f710f6)) (q (w 0x17fc4598bfd05e6 0x222c211852d0a56 0x13b43238633114e 0xc84322896d0f3a) (w 0x14b429880a50636 0x75c0e88c270a5e 0x28c0a3889903aa 0x13b45888716814b))))) (q (q (q (q (w 0x17f4311896d06ae 0x14c40eb82ff014a 0x296051852f03aa 0x28c0528c6f1055) (w 0x13b42c687168147 0x10e4311896d06ae 0x14bc0ea853103ae 0x16ac4ad40a58bfa)) (q (w 0x38e0ea81d712da 0x246a0d5c4c118bd 0x3112257c52d0a56 0xeac21685631266) (w 0x150c2a0887b03b6 0x14b4295888b17fe 0x7540eb81d1184e 0x28c45581471132))) (q (q (w 0x229c07180230432 0x3702071c82b095e 0xbcc16a887b09ee 0x17fc4598bfd17fe) (w 0x7540eb81d1184e 0x28c45581471132 0x256c05280230982 0x32ea071c0e30b1e)) (q (w 0x150443d82e90756 0x22cc5fe8bff05e6 0x309c296852b0bfe 0x22640ea81d703a2) (w 0x229c05188ab028e 0x2940718647054a 0x2c7c49340a58146 0x61c31f879d13a6)))) (q (q (q (w 0x12bc0118a0502ea 0x20ac05287ff114e 0x14841d383a50742 0x744613885f10b6) (w 0x51c44c81d503ae 0x1e72052c0a31156 0x61c31f877d07a2 0x75c0e88c270312)) (q (w 0x2940a3889903aa 0x35342f3844481c7 0x1c2c38286c9138a 0x10b445380e30e32) (w 0x14b42958ab110f6 0x29417f81471132 0x7540eb81d1184e 0x12bc01180a31156))) (q (q (w 0x206c3f240a380de 0x1442071c083014b 0x10f420d41479786 0x15c0a941d18106) (w 0x28c0e84057809a 0x7560cf820c83a3 0x75e49084a91039 0x15e0ba805704b1)) (q (w 0xf8c026803b0751 0x28c21e808303a2 0x20741a5884c8077 0x1e4441f8845108e) (w 0x836235802a83a3 0x1960328e8302ad 0x2e821d0c0a30dad 0x13ac10643a58146))))))))) (q (q (q (q (q (q (q (q (w 0x28c1d4420d8746 0xea605188ce874f 0x26821f1c0a311c1 0x28c52d441b8146) (w 0x12a60518734888b 0x4da257c0a312c9 0x28c65241378146 0x14860518a2689ef)) (q (w 0x4a00bc0a3002d 0x28c00640138146 0x14ae05185f2801b 0x1b6a296c0a31705) (w 0x28c5bf452f8146 0x150e0518a208a63 0x13e22c1c0a31719 0x28c3a744f98146))) (q (q (w 0x168e05187d88b17 0x30022d5c0a317ad 0x28c40045f38146 0x18ee051873e8c67) (w 0x33e231fc0a319c9 0x28c50f46818146 0x1b6e051889e8daf 0x346238bc0a314a5)) (q (w 0x28c2d247358146 0x1cfe0518a648b4b 0x36c21e5c0a30795 0x28c26e474f8146) (w 0x1df60518ce089bb 0x113a3cec0a3170d 0x28c05d444f8146 0xd8605183608177)))) (q (q (q (w 0x12020d6c0a30359 0x28c23644818146 0x1f660518e0088db 0xfd221ec0a30879) (w 0x28c67343f58146 0x78605181e08fcf 0x9ca300c0a30c01 0x28c41842738146)) (q (w 0x1e8e05187a29003 0x13ba1b1c0a306c5 0x28c0a544ef8146 0xd9605183648297) (w 0x9c20ffc0a303fd 0x28c26f42718146 0x137e57583688147 0x74c173868105a1))) (q (q (w 0x20dc53e8d4c8d03 0x86440f861b16ee 0x21c4079856d0426 0x1a1435f8a6102c6) (w 0x1a8435288e313fe 0x21b2350c38306fe 0x168c2ff82d105e2 0xc5c18c8ba9068a)) (q (w 0xc6630d81db078a 0xeec407c5ff10d9 0x4bc35e884f0586 0xdfc2568853025a) (w 0x19fc4c98de90702 0x242440f80f302c6 0x207c12883190d42 0x1a8412782131212))))) (q (q (q (q (w 0x142ff83c48633 0x1cc40b1859901e6 0x298439387610d0e 0x207c18c88710ae2) (w 0xdfc350890904a2 0xe441c6838f0706 0xe041bf84da8633 0xe041bf8168871b)) (q (w 0xe3e530886082d3 0x233421681871595 0x138427688570f26 0xe461bf837d0982) (w 0x37a226dc5fd12c5 0x213c08d807d0fda 0x17141f086bd0f66 0x293c46f868901e6))) (q (q (w 0x177c1bd85210146 0x284439e880508c6 0xc845ed43e188c6 0x207c3c982190d43) (w 0x4a4097811f0f96 0x2184037883701e6 0x1396272852a8fdb 0x12ec2e288e50f65)) (q (w 0x218453088710722 0x10b42ef806f106e 0x263437f86e313fe 0xf8442b88cd1422) (w 0xe0c432837d06fe 0x29340b1439188c6 0x201413487ec9037 0x182c02484450602)))) (q (q (q (w 0x28ac35e83e70d12 0x118c1c8884f0466 0x177c037883710ca 0x182c2228a748603) (w 0x177c2c483e7133e 0x20121c8c4630602 0x13c54a807d177e 0xc041bf837d01e6)) (q (w 0x1bc41b87b30302 0x224436d83e110ae 0xe462e18391109e 0x14ca1f3c4631421) (w 0xfac2418abd07ee 0x1af411988d10b0e 0xc042ef88df07ce 0x2d121f3c39108c6))) (q (q (w 0x161c40f879305f2 0xdec36d812d0236 0xf8442b806f106e 0x4c217cc4c10602) (w 0x1b6c32086d709d6 0xe4423186bd143a 0x4c61f382f907ce 0x2ac254806d061d)) (q (w 0x1c1c3a788710846 0xb5415c81871026 0x2a943c9884f05a6 0xf1c019802d0062) (w 0x171409581170772 0x118c09886db0906 0x20dc1bd837f06fa 0xf8442b85df00de)))))) (q (q (q (q (q (w 0xdfc0a3402d8602 0xdec22740338702 0xf2467186ac8263 0x21c43c985fd0966) (w 0x214c26084c70992 0x12241744147805a 0x20dc28481470066 0xce016885300de)) (q (w 0x23c44028219103d 0x15b40798213136e 0x1b8c4c989ff095a 0xe0c1bf837d188a) (w 0x51e01688530702 0x18743d9838d103d 0x1e4c37c88e90f46 0x131c267872510ae))) (q (q (w 0xdec1bf87230ada 0x21c42c383810706 0xae6430802d10a6 0x327c3d942f98426) (w 0xb0c20a85cf00e2 0x12b437b86e505f6 0x86440f88f101e6 0xbe46bd88050572)) (q (w 0x214c1c0837f06fa 0xae217cc861005a 0x207c43088050432 0x1eca15cc2f9075e) (w 0xe3442b87930f46 0x24ec3ab8169029a 0xd9c35f86c10d62 0x2f9411482d504be)))) (q (q (q (w 0x207c19182b903d6 0xdec17c83af170a 0x214c438806f106e 0x215a0a6c861005a) (w 0x4c42118033090a 0xedc4274033829a 0x15640f281470a8e 0x108c43085870066)) (q (w 0xe92019c849029a 0x4c62f585fd1572 0x51e21682e90e0d 0x12b437b89f5071d) (w 0xe0c1bf83c501e6 0x21c401988650702 0x10e20a6c02d10a6 0x8b20b4c6410a76))) (q (q (w 0x22bc35e87e7068a 0xebc0f781690502 0xa841668201029a 0x71c4d3414d8c82) (w 0x20c2c5884e838f 0x123c3b84281909e 0xfcc0c0817d10ae 0x1bc41b838106fe)) (q (w 0x53440f802d10a6 0x25c11986bc8573 0x213c03882b90f66 0xa06427858b0502) (w 0x269c43882130b4d 0x424037883709b6 0x173c40286fb0cc2 0x214c1c686f70dca))))) (q (q (q (q (w 0xa040a6881f005a 0x1eca15cc37f06fa 0x5ca174c2b9121e 0x1b8c4c984ad01e6) (w 0xdf41748857119a 0xb4429838106fe 0x1ecc01988650502 0x6440b642b98572)) (q (w 0x12b407f879301e6 0x264c1c687b30702 0xae403884150dc6 0x214c1bf837d0502) (w 0x6460a6881f005a 0x64442b89cf028d 0x3cc07f87b30f26 0x1b8c4c984ad071a))) (q (q (w 0xa0415c8071082a 0xcc432814d103e 0xdfc1be802d10a6 0xb603788370702) (w 0x1c0c35e88f31439 0x45c08a81130222 0xca2019cb91005a 0x1eb20a3c37f06fa)) (q (w 0x15546378c5b0592 0xa5c0a3886515be 0x1d620a6c02d06f6 0x5cc0b683a5013e) (w 0x24fc15380c70323 0xa06016837b0aaa 0x21944668b530671 0x53440f83210502)))) (q (q (q (w 0x21b41bf837d109e 0xcc3c981870bfe 0xb442b806f106e 0x169406586bc829b) (w 0x21b40a683bb14e2 0x21c2065c02d0bfe 0x51c4328c6f08ea 0x51e0378837030e)) (q (w 0x2334207834910c9 0x207c3f486bf131a 0x21b417387e7028e 0x8041b1884f0bfe) (w 0x32c16682d305aa 0x61c016837f06fa 0x1bc41b80330f26 0xc84621403390ae))) (q (q (w 0x51e038858a8197 0xc620a6c5431291 0xcc3d9818104d2 0xa0642b806f106e) (w 0xa044328afd101d 0x147c430858b00e2 0x363c6334297805a 0x15cc307856f03b6)) (q (w 0x21b435389ff10ca 0x17fc37486e30502 0xa5c42785cf00fa 0xdfc1be88610a3e) (w 0xce01987b3005a 0x1cc42b68b8f0b39 0x10b4371898d13fe 0xedc432884f119a))))))) (q (q (q (q (q (q (w 0xdf42ff886d0c1e 0x7ac42b838306fe 0x246c2a581990b1e 0xcc402802d0a3e) (w 0xedc486403390c2 0x123440742818b1a 0x4ca016c033005a 0x41c0b1403391b6)) (q (w 0x374677407580ea 0x147c1d74107805a 0xae6473846e852f 0xb262a7891f0fa9) (w 0xb22098c02b0261 0x2fc50742c989d2 0x1ec2174c40d0432 0x116405c81670cae))) (q (q (w 0x147446487130dde 0x20fc66b88190a36 0x132c4fa86850df2 0x7ec35a86b70c6a) (w 0x1e44174831b060e 0x21341ec85fd0f2a 0x10342528219017e 0x2e620684a50056)) (q (w 0x36a42f783610f61 0x1154260813f0bae 0x20642558291107e 0x198437c83090946) (w 0x27bc39387250d0e 0x17f405c856f13f6 0x1e543c883d91072 0x86405f884d094a)))) (q (q (q (w 0xbc43d640b9881a 0x11c6b840bf8aba 0x29a405a80270782 0x1f447a823d01ea) (w 0xa3a023c02d085a 0x32014c0290482 0x78c320413f8cda 0x4644da4167801a)) (q (w 0xcfc1a18167023a 0x23640b141678eda 0x7ee2328ca283c7 0x2f5211ec45b074d) (w 0x1d22147c5890886 0x6543b9418d831a 0x6448841958f6a 0x5fc1d088a285d3))) (q (q (w 0x5fe43987c9166a 0xb40b28b7b02c1 0xc0624a878085f3 0xfb209fc681027d) (w 0x2b0a184ca170b1a 0x12546e34319875e 0x4b409787428653 0xd864b080228693)) (q (w 0x3cc70d88ef0a19 0x1e8441787c3018e 0x46c0928847025a 0x31c03789610046) (w 0x21a2096c6db024b 0xcd40118e1b00fa 0x1194538887f0a3e 0xd8e417812d1b8e))))) (q (q (q (q (w 0xdac1b481f91779 0x278a1b3c6c90cc2 0x2ac70d807d04be 0xcd41ea8023013a) (w 0x147c1fe83f71716 0x191c43f83230972 0x328c53888c50b06 0x20342488495074a)) (q (w 0x371c0378465108e 0x20bc1b18c11025a 0x49400880190016 0x440fd436382ba) (w 0xdf6310837b824a 0x2dc438585b31401 0x386c3d08e451826 0xc8c44e802309d2))) (q (q (w 0x2314423848d066a 0xdec152806f0a3e 0xd8c3e1812d1b8e 0xcd61be882f094a) (w 0x5b4194848d0341 0x5d40928dc700de 0x5b2092c12d066a 0x61c1bb412d8326)) (q (w 0x211c3d0882f11fa 0x2272194c06f098a 0x2f340888329091e 0x2c092812d01e6) (w 0x23f40c2850e8223 0x10e16a8042825b 0x6163b2885d05f9 0x371a194c12d1139)))) (q (q (q (w 0x278445c4335891a 0x76c1b486bf11c6 0x323c011807105aa 0x66c66681711986) (w 0x60c3f7892b0652 0x1e040378847098a 0x1e8407f82ff0222 0x3fe092888f09d2)) (q (w 0xc6c6dd861b0869 0x48c00880190016 0x4b2194c0ff105e 0xca41b486c71256) (w 0x340c04d82d509d2 0x494005897102ea 0x227407f882f0222 0x48c19a80da8223))) (q (q (w 0x36e08880ff105e 0x20ba07fc0190741 0x2c18d832306a2 0x44603788470032) (w 0x1462096c0fd0045 0x335a194c52109e6 0x41a1b1c3d91686 0x1c9c343816100ea)) (q (w 0x1c3c388851d06c6 0x133422c86ed0de2 0x2bdc22584ad0996 0x36f43d087f10166) (w 0x3fc54887810f86 0xcd445c83d901b6 0x1d643f8125111e 0x1f4059c2a306c1)))))) (q (q (q (q (q (w 0x1d437d868717a6 0x4943e187a1111e 0x36c07f8a91066a 0xcd4119848f10fe) (w 0x8c2c5840680eb 0x19f40b1807112c2 0xb3416a83690d7e 0x1bc42381810546)) (q (w 0x1d444e80db0f86 0x58619288b881ff 0x494447823310fe 0x1f0c03788470302) (w 0x8c03a889d01b6 0x23140888dba86c7 0xd8a088c06f108e 0x2c1a8882f12c2))) (q (q (w 0x3fc18d82a30032 0xf140b4803286c7 0x4442fe8363098a 0x36c092801101fe) (w 0x17f4226403380de 0x44623380cc81ff 0x19520b4c02d042d 0xb43684217805a)) (q (w 0xdde01686d286c7 0x1b521bdc02d12d5 0xb4325437d805a 0xe06016864e86ff) (w 0x40a1c1c02d0db9 0xb44d94103805a 0xe3e0168c78871b 0x70a1c8c02d1ac1)))) (q (q (q (w 0xb46b141c3805a 0xf060168a048773 0x270a1e3c02d1b25 0xb46e443d5805a) (w 0x86016802087c3 0x13fa105c02d0415 0xb416243e7805a 0xfb601685e4858b)) (q (w 0x23c2016c02d065d 0x2874320416782ce 0x2244478432f88c6 0x49419783490e86) (w 0x7944cd82fc865f 0xa84169822d059a 0x1d417d874300de 0x1f0a116c48f091a))) (q (q (w 0x6d4715818107a2 0x1f0a0dac89d108e 0x22e420388fd0dea 0x8c0798539179a) (w 0x21fc17d8549078a 0x6d444e832f111e 0x8b618c806f045a 0x12ca18cc15d0de5)) (q (w 0x1bc164432f8bfa 0xd2630c83c28593 0x15e21e1c58d0841 0x23cc53843d18b1a) (w 0x103e0f7870287ef 0x12ea202c0830809 0x1652210c5df08c6 0x60417a4435806e))))) (q (q (q (q (w 0x1f2424784951146 0x28420bfc17f0f0e 0x11541f942f58ba2 0x113617887fe8897) (w 0x1ffc11d82fb06a1 0x59c3b482e505de 0x21cc0be87cb0f0e 0x8ee037884d02ba)) (q (w 0x20d4320853b0c39 0x2582172c8350ece 0xf1c34842ef8542 0x1e1c31380dd03c6) (w 0x2c6430182f318ce 0x21343fe82d505ca 0xd7407982cd00de 0x74c1a182470482))) (q (q (w 0x8c03782a1075e 0x18721aec31b05fe 0x7943ff82c7118e 0x11321e3c2a10ef6) (w 0xd741e382e5057e 0x1f416142bf85fe 0xb5432081db0ce2 0xafc3b682130ed2)) (q (w 0x213415083af0046 0x1daa15fc2ef00de 0x49c0918ded0c22 0xafc3e48641078a) (w 0xafe3b482ff05ca 0x16dc3c381971145 0x1e9c4a38183030e 0xf1408a81270246)))) (q (q (q (w 0x213415f823b0f92 0x1e740d6411580de 0x72c0be818b0f0e 0x454037884d10e6) (w 0x8a20c5c8e90f92 0x8a0cbc1eb04fe 0x45422881970316 0x65e63d80228317)) (q (w 0xc120d6c3db0439 0x1e02022c303008a 0x6040be889d0e2e 0x211c3e188670e9a) (w 0x8a651a8844843b 0x1eba11dc37f0ca5 0x213215fc81d0302 0x56a0c0c7c90302))) (q (q (w 0x652172c06906aa 0x17fc43742ef891e 0xd7621684b68607 0x24121e3c5710a05) (w 0x237a1edc4c7126a 0x13b40f6444d8982 0x1bfc38c445992b2 0x128e2788be488eb)) (q (w 0x11ea255c51f1635 0x2e9c0a4447b8516 0x131606e8216895b 0x53e0a780cf0825) (w 0x132e41e81091039 0x1254266c5ff0371 0x13ce223852089e3 0x5e06982e5002d)))))))) (q (q (q (q (q (q (w 0x120a172c3e50e7d 0x100c05344ff91e6 0x5d458f40a7815e 0x1f2c00783a0815f) (w 0xf8a281c0af00de 0x237c28181a1086a 0x2bc007806f02ea 0x24642c144358bee)) (q (w 0x1bc3e584350efa 0x160a21ac0af001e 0x1bc0d082590b52 0x3c05180af001e) (w 0x13c421a45098f56 0x1bc05785090342 0x81c120800c886b 0x32284c0b102ae))) (q (q (w 0x2c448b828b01e2 0xf8c0358175006e 0x2bc2478259001e 0x142462a453380de) (w 0x2c00485b70276 0x2a404380b106e2 0x21e12c806b02ea 0x21a15fc2bf104d)) (q (w 0x2cec469820d0a66 0x2a404484350016 0xf8c0358175006e 0x123c0378259001e) (w 0xe840bb4087815e 0x1bc04381a1041b 0x682043c0af001e 0x3c037803709e6)))) (q (q (q (w 0x1f621b8c087015e 0x81e12d825d040e 0x18f4311861911e5 0x27f41ec86a884b7) (w 0x15842a2851b069e 0x29c0e68071005e 0x3542b8875b06b2 0x5d409d815313ae)) (q (w 0xf3412c83710846 0x10f43848403092a 0x5fc244844f043a 0x150c200825b0012) (w 0xef4241800b010e 0x140c0d0800f07c6 0x237a017c06f015e 0x150c01780a78bfe))) (q (q (w 0x12241d484950372 0x1bc043800f0342 0xb3a017c0af0a06 0xef424185c903ce) (w 0x3409d815301d6 0x2de42fa835511be 0x240ba802f058e 0x12542a182590016)) (q (w 0x12241f184030752 0x21c00785030342 0xbec006c06f015e 0x2c0068cf10e5e) (w 0x12241d4854304b2 0x21c00785030342 0x1da2006c06f015e 0x33c41de848308d6))))) (q (q (q (q (w 0x3ac24483a90016 0x5d42a1800d02b6 0x21c00783e30806 0x2bc28181a104b2) (w 0x29c060402f80de 0xea4201800d005e 0x125424483e30372 0x140c0d082590a86)) (q (w 0x2400780af010e 0x12e2006c06f02ea 0x237a017c4650236 0x21e03781a109e2) (w 0x16b42ff84a10371 0x2942c18405023e 0x9640d0800d1222 0x13ac257808700de))) (q (q (w 0x1bc12c81a1010e 0x46c1a4817e810f 0x29e037825908ca 0xf8a057c1811145) (w 0x29c052813b87ca 0xe1c03781a1001a 0x4ec0d040a7810e 0x12ba09dc38700de)) (q (w 0xaec0d2417f89d6 0x1194066817f02aa 0x5d409d80a501a6 0x1bc12c81a1001a) (w 0x46c05240cd8c4a 0x21c05380cd023e 0x21e006806f04b2 0x5f4053c48f01f1)))) (q (q (q (w 0x3403787d50e56 0x33400a83a0819b 0x540a540cd810e 0x1caa09dc06f02ee) (w 0x1bc066813b02f2 0x1f12066c087001a 0x33400c83a100de 0x5d40b64087810e)) (q (w 0x1d140c180a6819b 0x33409481170ace 0x5d44c5800d00de 0x6243598396819b) (w 0x3403787e50faa 0x21c06681751316 0x4ec0ba82048277 0x210c3f2413b810e))) (q (q (w 0x1bc09d816b00fe 0x3340ba898b001a 0x210c399413b810e 0x33409d8129022e) (w 0x1bc0ba80871316 0x61c3d24087801a 0x1d7424a85ff094e 0x14f43c540cd80de)) (q (w 0x45e2418c8f1986 0x1d740ba8495019a 0x1bc09c80c9018e 0x2e442240cd810e) (w 0x32406381168277 0x4e406684951a6a 0x1bc3ae808702ea 0x5d456d817502da)))))) (q (q (q (q (q (w 0x2b4104803c818f 0x63406340cd8152 0x5d40158518818f 0x129c0c1880a8273) (w 0x1bc00c87ab0efa 0x123409c8d2f091a 0x23424780f9001a 0x148400c854c811b)) (q (w 0x21c0ba808d088e 0x54279408d818e 0x33209cc0c7011a 0x123c245852100c2) (w 0x5d403f8015001a 0x186063808d0272 0x18403782ef09e5 0x100c24c846a811b))) (q (q (w 0x4a063c3a307fe 0x8a066c35506a6 0xb344d3829106b6 0x3cc141805501d6) (w 0x2a3406682bd026a 0xafc12c808702ea 0x2940d083e30806 0x3ae037800d00c2)) (q (w 0x15c459286050c55 0x6e40578323043a 0x3ac19780168273 0x1d5c3988139151a) (w 0x1b8c4c685ff0cc2 0x108c0ba8c450dd2 0x21c16082bf04b2 0x113c22283ab0e12)))) (q (q (q (w 0x12540dc83850912 0x184037808d0342 0x184037808d13ae 0x4e606b81d481d7) (w 0x31e06380c908d5 0x163c0f582711929 0x4244f780230946 0xf642b886630c6e)) (q (w 0x3423389d7014a 0x1bc05784550582 0x1bc0578323043a 0x190c54680cc8297) (w 0x119c052814b0bfa 0x340ba8483018e 0x1224227854304b2 0x1bc0d083e30802))) (q (q (w 0x3ac38482bf010e 0xba40378061011a 0x31e0378061011a 0x2bc54682c7002d) (w 0x1b3424f84c70b36 0x108c1d584a713ae 0x20fc38482c1057e 0x125406387b1010e)) (q (w 0x100c2a1815b02a6 0x34c0ba82e907c6 0x1bc04682590342 0x54c064848300c2) (w 0x34c1f185430806 0xba412c81a102ea 0x5e030806f011a 0x8c60c8c3313ad))))) (q (q (q (q (w 0xa0c229825f04e2 0x4d415e80d501d2 0xb0415f81a102ea 0x3ae12c805f0e12) (w 0x198418382190535 0x275c40c86fb026b 0x108c075831b16aa 0x1ec404384cb057e)) (q (w 0x3400b80a5018e 0x18404682e90a86 0x4d4374414b80de 0x3ac18d89d7188a) (w 0x132c38482c1057e 0x150c0a583ab0f62 0x31c17480870846 0x1840468017014a))) (q (q (w 0xf8a00bc06f001a 0x5c17481a1086e 0x5c220806f00c2 0x2360ca820c802f) (w 0x13c401540c78342 0x1e741d383f9029a 0x64030808700de 0x27bc05940eb8912)) (q (w 0xfbc1ec840b0ade 0xb04079801113ae 0xafc0dc85ff0e12 0x123c24a8b010636) (w 0x3ac035815302b6 0x1bc0ba8493074e 0x6400b8061010e 0x1bc3e580d30912)))) (q (w 0x27bc37540eb80c2 0x56c1418504826b 0x52e12c8175057a 0x52c31d814d0fd5) (w 0xba40438493002e 0x29402f84950372 0x123c12c800d01d6 0xa5c06f00c2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,60153936233633231935652183663821709326),(2,4427691501835755520039),(3,9335174027361251868786),(6,1105953),(9,98967590600843),(11,14027276321),(13,80273610948714),(16,8782530966035846037480816169443342),(17,1425454),(20,39881059109979086861708983563801788556),(21,121510666289266),(22,14315123814493904920648),(23,990912328102027411),(25,1080944732324888602),(26,16174620825),(29,64080706283441251599720587),(32,5111781306086415294320222111416352),(33,55918980662457585532928014),(34,1414163272303001611),(35,279806186760284986654058610719),(37,792727553399939208),(43,554663636010172039685301428257),(48,12483551265),(49,15975173128199684227086),(50,507612241893141447603477659787),(51,72845898136035275971076235),(54,76473782386005639286915213),(55,193),(58,131956496031856),(61,139103321940141),(66,10671505551),(67,14698364961),(69,11745353875),(70,1013415479879073825),(76,113811937157255),(77,102815008604224),(80,119860794867915),(81,123709890977986),(82,67706930159792552986853409),(83,1843224),(87,9298167925029865488417),(89,9865936942),(92,3894608915651711632163347192307759),(93,63173532132227236062462092),(94,63145348291007673556275872826944610333),(95,1135044007376003187),(96,4462669911486872350414054800588938),(97,66498594717059124198318220),(99,105563720712225),(101,11584848044704326213661),(102,1139514620849135755),(103,8855419053355559501905),(109,131952066846832),(113,554659706595276793534137548833),(114,136905372598445),(115,12550791327),(117,102264850243617),(119,66498594847673958953861273),(120,815239504021627016),(122,4169401053257620783118),(124,15100739608),(125,12987516721075648200734),(126,6456653192763430666266),(127,1139547609016713330),(129,14942272545964605792262),(131,15089589791725851959306),(133,14508844018487257410486286),(134,9298086840439994327101),(136,801725406000603250),(138,138551015473266),(139,74961149250346672117145714),(146,131956093378672),(150,2398346977998564229146),(152,76473745654661373446602866),(154,596740597888049885609707659290),(155,1013426478418354370),(156,8117526745474831425675),(157,475416127398818515905950474287),(159,136901748424839),(160,34156139369243293977493518),(161,9298276029017134923869),(163,1695759),(164,1507374),(165,103366576513057),(167,827016489835519112375316299790),(175,86446239720617418101612558),(176,4868060589058638580897858648801311),(179,102815746990194),(180,264949393471234821048244518918),(183,27808651491859996669722653),(189,14508844018487257410519054),(194,626465971271593633750669525106),(197,623994625882480171105301528690),(198,1302685),(199,267427390608980068933149515790),(200,1121528811386822810),(203,11585338963452659982386),(204,15168225455),(206,4543799555341645202306292611538958),(208,1008911880251703329),(209,1139534414742790297),(212,1116995523670302840),(213,12987503185538090393632),(214,13355924648407215857675),(215,4543774792309250200227002010656904),(217,166029410197518),(218,8855446067262782308385),(219,282282671080314553641247957006),(220,9150593972440189042721),(221,873790146729820294),(222,5030498147992929212796438984491034),(223,873796743799586950),(224,124804368777350),(225,36573953939340721308172335),(226,13578425000094364835885),(227,981898531509231758),(228,14905419600110310195234),(229,5111707024243891983220304289062944),(232,5111761499046008215265495122182176),(234,8117274542246364086411),(235,1135012671697158205),(236,747778050492341194612722188326),(238,161630893957126),(240,9335173996571838972018),(241,19647110820264355939172366),(244,9335169526510470668403),(246,9224358432388037197980),(249,623989487689438337708596133935),(253,1126020313701834890),(254,1661872248266997774),(255,123705662578718),(257,109962371203209),(258,120407261962379),(259,8781483443984602022030),(261,1022662088029581465168818470943),(263,9150666055327558344870),(264,60486364449180741304786930597185806368),(267,1823976541990764550),(271,1139547609687875765),(275,95669055742090),(276,864793387331870763),(277,7708211984171665776226566818062434),(278,131953945624688),(279,6125535305539773151177804836323362),(280,57491484122092335728539755907505143818),(281,13892739186),(283,9150422813657874776121),(284,1292595221972508704),(285,247603725516224686323537100806),(286,986404330562715842),(290,7464223873909382364845528995692578),(292,11812593799),(294,8043708259925788049435),(300,1008911880251736097),(305,74961481197161656525832312),(307,539789007449265794708884676622),(309,1445708812069117983),(310,123616834470152191827386402),(311,1932106369059119136),(313,1085466478256726191),(314,109412398870107956041179215),(315,37782326473739374294351901),(316,8117490733720444027033),(317,1085469776858718266),(318,102815008759955),(320,15101190286),(321,8043618172539877081231),(323,132502896558222),(324,1135026961186938955),(326,8855364983771751915550),(327,16174932103),(329,589297241801150067164601507900),(330,1378164161628233746),(331,16846184635),(332,309521583996838996413585424416),(333,524334),(334,1945617167941230624),(336,12550824050),(337,12013690994),(338,139105067204698),(339,837768498751094899),(342,279806791223248854758038175773),(345,114859759342597481028821024),(346,91284746278112118821732358),(347,415996215951847645601070104625),(348,1292601819042373664),(350,554663635604325655665584472097),(351,8265006138415519318049),(352,8265123235304366096417),(353,12550291534),(354,2292159902540046377447467346436130),(356,10671595584),(357,517286689366230118061172669833153459150879),(368,136905372598448),(369,981871590654828571),(370,75565944323166493513826443),(372,1008913531800895521),(373,11806749441829015871520),(374,4543799555340611914434281862283278),(378,124806583345266),(379,309512515282083774287235506190),(380,1002817873374779577945752330262),(381,12550463602),(384,136905304703000),(385,16644595827),(388,981898531508961418),(389,6973675491067398676618),(390,116010960339059),(391,9335043413625672417484),(394,9224218816401005461676),(396,981886983817388059),(402,282282671080404632231871774751),(403,136350045986846),(404,1139534414743093408),(405,16712081603),(407,1139531664151781490),(410,131956495769712),(411,39881383643377746458808254021031510048),(412,1441214007528095776),(413,1139540462862303419),(414,130855776837774),(421,309519165923789306921090285597),(422,1139547609687761010),(424,7158183480144126066802),(430,5071144682122899533368505380626446),(431,139105067204774),(432,1458222),(433,1787984033285242952),(434,1121517817948553373),(435,8782565638935674197615564604915744),(439,114852565058373787260248124),(441,2535585955985303143781221217329166),(442,124259512238194),(443,1824012830304206920),(444,2431061650217814913501919617662676736611188767),(445,1747451636638908488),(446,1837523629186318408),(447,1751918947952836614),(448,1769933346462318598),(449,36272091640008665385730100),(452,1139531114798760083),(454,15089702383366206349318),(455,2312459633631955943478551856406562),(456,14942425704640249831496),(457,8265069173412978876431),(458,10201333784),(459,1008911879848075288),(464,15101083805),(466,16711778498),(467,116561924391106),(470,8043645194137707954209),(471,16845856882),(473,136904365957321),(476,15053106169082507141192),(477,16711803015),(479,11142090152090762821673),(480,2535581007247792759326507889188896),(481,954876933879382158),(482,12550619250),(483,309519165923820841466545692704),(484,9335178533709792256157),(485,1139513521337483403),(487,8855486617253091852491),(488,74961739676782311945601166),(489,1022419930287661190),(490,14351832620417824284678),(493,309514329630138465305336471566),(494,7343049349592778218679346689310730),(495,2039977),(496,15052993577442286829597),(497,13691797657),(499,15053052125886106181711),(500,9298140911124588765262),(501,113263389532298),(502,123323420671525002857275424),(505,27506087995559712257204238),(506,9224214303454858027147),(507,119860660158579),(509,132506252238926),(514,14698537099),(515,8855364983772758269967),(516,2535566147130843148933458909454365),(519,102264380383347),(523,34155991687204313848209440),(524,130855844044995),(525,589327468599550683531280171168),(526,12322785372643577421855),(528,120960977158258),(530,16711360647),(537,1071971074416623755),(540,16980492402),(541,19647258394225192691089440),(542,116562259992770),(549,63774194625391914270318606),(550,120410080165981),(551,132505379938498),(556,9335178521613486735518),(558,14295916658),(560,990912328840626290),(561,14698569842),(563,14161174642),(564,120410684416114),(566,1085491218274820249),(567,1585335794821455904),(568,1957934),(570,1855545175393820704),(571,1103501769634365555),(573,16174940329),(575,8892253978219376779400),(576,986391134141218973),(587,136905372737709),(589,279798327561762288056119066655),(590,1135039062525976672),(593,1482927),(595,136352327688256),(596,1139532216458084546),(597,16174882931),(598,122108296633292372115333154),(600,1135009369000632363),(601,9335178522162302787698),(603,5071144682122309160996953009676302),(607,11621714496409299034126),(610,122404993754203550075928582),(613,8043645209524696244251),(614,9150593972440189001761),(621,16979976306),(622,1013431426891710658),(623,8296297847301297351307029624668192),(625,9335178538109181067445),(626,5132068675008003001967580922052802),(627,66196547657538609962229900),(628,10671595667),(631,76473413541197257288974493),(632,8265006123022021451809),(633,15101206722),(634,97022716900882642953830431),(635,13691461767),(636,1139532215182966941),(637,792347518684199853932508037176),(638,76171551124775457265172594),(639,119860056178803),(640,619036518643388704525888225426),(645,106664977121418),(646,19647221536763092773609498),(650,2048046),(651,9335133469124001595504),(654,23757471843),(655,1859699),(660,102815008645234),(661,626473226929687867000272519362),(662,1085491220019953824),(663,1139547609620824178),(664,8892344074404669964448),(673,14832771266),(680,911200040096040562996972101680),(681,8855419042361449373723),(683,36574175444396339576037408),(687,309520072249192106574746091552),(689,11142342363015744405542),(690,13614206068893428342816),(691,8080538682834816122944),(692,1126034062429274226),(698,1558361475654434842),(699,13429788193594314162220),(701,626472924403076050413944152178),(702,279807093454649707523289243680),(704,138554573168812),(705,995415927595483293),(706,8855301932278463569979),(709,1695886),(712,986401580642582675),(715,4169450606599229530144),(717,1126034057664290930),(719,95665095450673),(720,94905288935630121780789279),(721,98968060395688),(722,13892837515),(725,9335038905077571535002),(728,4612203982417885093917),(730,8855365002463449587776),(731,102813934870642),(732,7490242865328479584320),(735,7343088965789655503642497999257626),(736,138005152817266),(738,120407194820742),(739,134705409581170),(741,12550791315),(742,138003944464498),(743,12322780866295170981919),(745,2810231486030599995779489387459335799288602638),(746,7453272829182474403979),(747,1126034061355532402),(748,12550840473),(749,8855274878243026100282),(751,16846119026),(755,111225787599529898595065903),(756,9150296712868308394014),(757,139104933027954),(758,136905372377202),(760,846779545961201778),(761,130856045371534),(764,7158178972145177116786),(765,1080950780377014302),(766,16980598898),(768,136904298741917),(771,1135045109437907059),(772,911220587444230069240163860512),(775,136905372745894),(779,76171551124775459412918386),(783,1139547610761887858),(791,8855365002462174257199),(792,1085487370924056752),(793,1085484072456282306),(795,9298167939323516395550),(796,554663635604321152065554440225),(799,102816351092904),(800,12550717554),(806,264946674421302465400494309390),(808,15168299183),(811,15100797074),(812,15089887040847405711394),(813,76473782579684614801621107),(814,1139531116543754394),(815,1932159145617358880),(816,3547451),(818,131955288227954),(819,14206428078128464511811598),(820,3318029),(821,3318037),(823,3318039),(825,120408469987442),(826,8855274860648692310059),(827,3318043),(828,3416349),(829,34156139369243294849949728),(830,3383583),(834,3514655),(835,3547423),(836,1126020867820241035),(837,14647165183078376472610),(838,95662813470735),(839,26307657842),(840,27112964210),(841,15973703867),(842,3186983),(845,3350823),(846,12550717587),(847,1139513521740136595),(848,19647221500734295821754394),(849,3481903),(851,3547439),(855,708167596529302768272017711126),(856,3383611),(860,1126024165952209010),(861,15168299143),(865,8265123215508995792923),(868,3547457),(869,3187043),(871,27381399666),(875,14832779468),(876,12483354739),(877,14698102898),(880,18136064199188913963900942),(883,990912325082046578),(894,41875550120942832367278529289457623072),(897,102265722650739),(900,8265069192108837552161),(902,3219811),(906,11143157505202449629224),(908,1585329197751590944),(911,37783101309053563100954672),(912,2973999),(917,711649014735487006),(919,119856566427763),(921,8265127720761850642528),(922,98967590625448),(923,7600923335263932358715),(926,14698274930),(928,109412398870107956040917039),(929,1080944184179867760),(931,1116972981198831736),(933,927784408151613483),(936,13577312604387119996975),(937,9297861651115192885309),(939,3416445),(942,1008911880117485601),(944,3383659),(945,76171551124775457600716914),(948,12550865010),(949,134155586723954),(957,102816686588018),(958,123709890773149),(961,37783211921946417352228890),(966,16175087785),(977,8301971691855974490269),(991,34155991763773754454695968),(998,16712081615),(1000,837749804301860922),(1002,864771402066083904),(1003,1139547610761625714),(1006,927821796849270862),(1008,981864992377716826),(1010,1008886590141939808),(1011,98967590600871),(1012,11806208973589243494429),(1015,15790705694060463783962),(1017,16175030386),(1018,76171550773456201677545533),(1019,9224214307853307166858),(1021,1126015917870137491),(1024,1121528810447405224),(1025,9150566931048664883227),(1027,4169432588351288246304),(1028,34155733428283682287116320),(1032,16174768242),(1034,136905372483760),(1035,16712081584),(1037,3579082699059637731342),(1060,16980516978),(1073,34156139261156903793066016),(1076,17833390022427487640961038),(1077,1135044561695432818),(1088,626472622134502461034737270899),(1096,120407999996018),(1110,1139547609687883890),(1117,12147957874),(1120,136353267212366),(1128,124259511984242),(1129,119856365101171),(1130,10551947470165694996502),(1131,119860727767244),(1134,8264979067335235330075),(1135,120960977551474),(1137,3383599),(1138,1585320400517603359),(1141,539769061058762446553242501160),(1142,127556637737075),(1143,1458233),(1144,102815746965618),(1145,119860928594035),(1147,13892894835),(1149,11806425149669892284448),(1150,8855419025868775497821),(1151,2482463),(1152,11141275762),(1153,14698537074),(1154,10551947470165694996494),(1155,86441775180659589822799886),(1156,11142315338119512449038),(1157,1445724207648178236),(1162,1135043461982617785),(1165,15571108015),(1166,15973556390),(1167,10671595659),(1169,16980492507),(1170,19647258394216945615552526),(1173,3514721),(1174,2892097),(1175,309514329630138468605683433504),(1180,707150362641645626),(1181,3383643),(1182,37783396411922745173434400),(1183,16712007861),(1184,3416379),(1188,13960339658),(1191,16712106153),(1192,3579082717203525926944),(1193,34154552733070276633559054),(1200,1458351),(1201,2048175),(1203,74957828291418468139728920),(1207,16980492475),(1208,102815075917971),(1213,106662426919046),(1217,195),(1220,19647258394225192422604814),(1221,120407261962387),(1222,3383631),(1223,16980517083),(1224,14020088505352482938909),(1225,3416411),(1226,1135044010932404336),(1228,24181431311140196295327758),(1229,1548469),(1235,11745443982),(1239,15973507238),(1240,19647110820264355939139598),(1242,9799024774),(1245,23878056036510077672480790),(1247,139104395944111),(1250,3481969),(1251,1135030266030686301),(1253,94905289007684416478355482),(1259,1008911880251326497),(1264,11142315338119445266446),(1265,19647258394225192691040270),(1266,8781487944834846146698),(1270,1116994973847191595),(1272,14161477779),(1273,120960977428627),(1274,3481963),(1276,1139548160517701813),(1278,8265123242997524987979),(1279,3416427),(1285,14020088508102268911676),(1288,1720455),(1291,13893189774),(1305,1116998273120706712),(1309,136905573081145),(1313,1139548160517701693),(1316,1720521),(1318,157786428899360),(1319,1126020317460406426),(1323,75565981279710536562999490),(1324,11806479192865420607517),(1328,13356005721448725102666),(1332,3579028655864109285390),(1336,1720527),(1337,104576695564622343550132250),(1340,3579082731498653351962),(1346,1585320400450560032),(1348,616566981956874076480680189984),(1349,616566981956874076480680198176),(1354,23879015370781403396653070),(1361,11806479192865420779552),(1363,111225344855148633803726895),(1368,15571108047),(1374,1126030213669077197),(1375,94904624852840169098043423),(1377,2048207),(1391,2048241),(1392,11806479223652350337056),(1396,14020088509751939129436),(1397,123617277192009961460531234),(1402,309519165813032273038830600224),(1412,4612208486017445355549),(1417,117269494144196338226946082),(1420,19647258430245742634549270),(1421,16175087817),(1423,10738720903),(1426,13577366650333239771216),(1446,130857454813223),(1451,1117024664956977350),(1455,13577312604388730609711),(1457,15973761159),(1461,39548995546995263852230228404205830286),(1464,4612208489316651335712),(1465,37783396411922745173442592),(1466,1117024664151253160),(1468,1135043461982617789),(1470,12349300883),(1472,37781330205425513064038426),(1477,15973761193),(1487,3579078213603831447581),(1490,11806479192865622130720),(1491,122105197422654854925770786),(1493,11806479192865622065184),(1494,139104932921525),(1496,121510666305743),(1500,1558357084788719707),(1504,193528878342176),(1517,19647258443765338347929626),(1518,16711565465),(1520,9150593983438124425377),(1522,1507503),(1525,1008859097048932395),(1526,1080980472493310064),(1527,9261274451721691979819),(1530,15168299174),(1531,954879131560116373),(1537,1630414672719790122),(1540,11409670190),(1543,7600896314770914394139),(1544,8855274911783164182555),(1545,1585335794820972573),(1548,7600923336362504347663),(1553,810742502202261534),(1554,309519165923762285324668370958),(1555,864790096045736000),(1559,1071958978312134825),(1561,264946674421302480245042307086),(1563,91270136619150),(1565,1117015867051802776),(1568,16174882992),(1570,12322906976431257542726),(1571,12322906976431257542670),(1572,136904365957305),(1574,136354475909272),(1582,113809252540446),(1583,12987016787981905813536),(1584,1085466478122352670),(1591,16980517051),(1593,990912328639144093),(1595,16108036281),(1597,11585037196439035723823),(1598,13355929156955920621615),(1599,9298140884736309698590),(1602,8043694749126906568850),(1607,91270203826323),(1610,1071953480082833547),(1619,9224362949183415107788),(1620,37783211921949165929889821),(1624,1139531666702287002),(1633,101165808476307),(1640,225322920576877649162462814222),(1641,1116991675178483832),(1665,12550865043),(1678,927840490828922958),(1682,873799492578656390),(1688,1008905284121591904),(1690,136354475171936),(1693,136354072518746),(1695,24181431311148993462222862),(1696,136351925035066),(1702,11806425149670160719904),(1703,1621361843598065703),(1715,1585329197751541792),(1718,13960339591),(1721,8377254202826782809875593961103402),(1725,16779190447),(1731,10551893420373096783894),(1733,14020088509750865256508),(1739,132506252443807),(1744,8892267487368991449230),(1748,86441553765684210439553055),(1751,9335061411529963667552),(1755,279807093454708262015361998880),(1763,136355548913776),(1766,309517351944682983435171766286),(1769,8043708243427744768027),(1770,1359929),(1775,792357796324418850233786949664),(1776,8080601748622762098766),(1777,8080601732130087682126),(1782,124805778129034),(1783,1080977168656080974),(1785,1080962878159519856),(1787,1135026959979126877),(1791,104576031436796394391986205),(1794,10551803340134145040398),(1796,32342344752912628957028366),(1798,1116994970222714923),(1805,1080966172666880043),(1806,7600896314764337471503),(1824,9298275991627162722397),(1825,9298086840441269624910),(1826,9298239962829606887517),(1827,9298140900131283918875),(1835,1135039061318017102),(1837,114857251103380087652335676),(1845,16040738983),(1863,136355549823183),(1867,8117553796212875042955),(1869,14698537107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c2b7825f031d 0x17fc015840b01de 0x20414187090046 0x5c03880e300a6) (w 0xe9c04382c1057e 0x6e417484890926 0x3ac052805f092a 0x1842478259001a)) (q (w 0x4d42c040ef80de 0x3cc20583d90ade 0xac0ea805713ae 0x1c2412c805f0582) (w 0x90406685ff00de 0x2a4056803901d2 0x52c18d80ef0786 0x2941d381b900be))) (q (q (w 0x125412c82bf05d2 0x3ac24784890926 0x21c006806f02ea 0x184063801700c2) (w 0x293c36b401780de 0x484231842100af 0x5c1d7806f04b2 0x464069811080c3)) (q (w 0x5c00680a50bf2 0x1bc17482590342 0xba420583e2810f 0x3402d80e30056) (w 0x17c08e80610022 0x68400b8259010e 0xdbc41f40a580de 0x309437182690eae)))) (q (q (q (w 0x16040528423188e 0x8c4eb82c1036a 0xc6c38480710baa 0xaf41a380af0686) (w 0x3402d80e30056 0x17c08e80610022 0x1bc12c8017010e 0x113c14580b0814b)) (q (w 0x35c0098039014a 0xaf431c8343067e 0x5d402d80e30056 0x18417481a1001a) (w 0x17c00b811d0022 0x16e0378259010e 0x29606a833f02a1 0xd1c31b871f015d))) (q (q (w 0x34fc15e807d0636 0x10f4384802b07b2 0x108c0da80bb01ae 0x12c054825f0516) (w 0x14401180130072 0xba41098223044a 0x2944eb80610582 0x964043811d00be)) (q (w 0x5d400b806f0342 0x10f406b80ba8097 0xe601c80a90142 0x35c01d83b1074d) (w 0x55c0a880650056 0x14c01c80130686 0x17c052804b00b6 0x5d40308087023a))))) (q (q (q (q (w 0xba412c81a1002e 0x13c40d0403980de 0x123c01cc03900de 0xe601c806f011a) (w 0x5d400b812702d9 0x25c44da403b8072 0xe400b800d02ea 0xe4c176400d8076)) (q (w 0x2ac0278158802f 0x24008803d01b2 0xee2f984828073 0xefa025c463096d) (w 0x884011405183f2 0x18609783ca80b7 0x8a032c92d0671 0x11cc1d340878dfa))) (q (q (w 0x28610b8698811b 0x2dd2052c8dd110d 0x2e0445140a99716 0x4943a140ad814a) (w 0x2c61038be4815f 0x2ee129867504a1 0x13245268da90259 0x228441987a50642)) (q (w 0x9642ff84a71126 0x2c2063c31902ba 0x672058c1eb0946 0xa6c05880fd00e2) (w 0x75c12583190b0e 0x1034424815d04b2 0x132452640cd818e 0x674001879f1136)))) (q (q (q (w 0x1a8c33f89ff1282 0x57412c815f0d06 0x12b41b540038046 0xb5415584d706ee) (w 0x2a1426983210196 0x20f43cc84fb149a 0xc4448887104a 0x1a8c35f86ff0366)) (q (w 0x19fc341867d1282 0x334011807d02be 0x31c0ae8259081a 0x31e03882868007) (w 0x6641ec83ab1529 0x7ac063851f117a 0x2afa066c1090197 0x42445e89ed0b7e))) (q (q (w 0x264c4ff80231066 0x8c6d4867f1282 0x6e441980cd01a7 0x3360ae85ff1126) (w 0x92464a89011369 0x35e2c381eb04fe 0x33442440d9819a 0xc6c13c83e281c7)) (q (w 0x131c5b983790056 0x42472388211066 0x103407980a50996 0x209c539882c81d3) (w 0x22f46fb893c81d7 0x3ac192889b108a 0x58c33f89930396 0x8c03e80e301d2)))))) (q (q (q (q (q (w 0xc206815d01b2 0x6fa001c00d019a 0x128c1518273192a 0x7ac2c3801d12c2) (w 0xc1405b8b18803b 0x6b400e838d06fe 0xdec1dc86cb0a3a 0x1ac43b0892b150a)) (q (w 0x22341b486bf0d8e 0x22243ef8be505aa 0x1344412832310aa 0xc1a00ec89509aa) (w 0x1abc4f0802507aa 0x1afc33e88e30d62 0x2a141bd88eb15c2 0x99413083670e16))) (q (q (w 0x1f4446821913c6 0x134426a801d0046 0x212444a832316e6 0x209444487df081a) (w 0x221c160883d1126 0xe0ae80cd0006 0x17fc06985ff0195 0x760068d410212)) (q (w 0x32e23684a305f9 0x3362c38c2f1042 0xb5406684090f1d 0x336416881d17ca) (w 0x1f46e683a10f1d 0x212441a80cd0046 0xc00e8821105a 0x34e19180fc819b)))) (q (q (q (w 0x4240ae829b0316 0x36620688490496 0x72c17b82df014d 0xc9442288bd1092) (w 0x33406c802300fa 0xc00e840d02ba 0x11b43bb401d801a 0x21540ae83ad02fa)) (q (w 0xc6407e40a7907a 0x2f9461780cb019b 0x225419180a70b0e 0x224c2ff88551092) (w 0x7441e88250006 0x8641d082668197 0xc8c065802300fa 0x209442a8849112a))) (q (q (w 0x17fc44680a7107a 0xe00e80031126 0x381200ec10901a5 0x29e2648a4d028e) (w 0x302065c0031181 0xf44219806b013e 0xedc46b86311762 0x2f6a060c4430b0e)) (q (w 0x304318831b04be 0x27b405387a50886 0x147c0ae85ff1142 0x1e346a084a70212) (w 0x29e28f80cb0ca2 0x10fc140809f0c61 0x3045d885308183 0xfec060c43f090a))))) (q (q (q (q (w 0x29e00180cb014e 0x1062065c1bb17e9 0x29c42440d38886 0x22141f48b7281b3) (w 0x86416f850c81c7 0x123c43e879701f2 0x8c07188770742 0xc8c4418851003a)) (q (w 0x208c126883b110a 0x36606c800302ba 0x1f42049c093038d 0x8cc221828f0866) (w 0x29c06c8587076e 0x66404981c081d3 0x112c24140938132 0x252420f83d700e2))) (q (q (w 0x11745384099876e 0x3642c380990c66 0x161c06980e9014e 0x8cc04940a781b2) (w 0xa3c3f04093876e 0xedc11984430866 0xc43a8d3b0b0e 0x2a2001c00d014e)) (q (w 0x8e46e340a78a3e 0x230405380231b52 0x10b41348c32814f 0x1f42ff8dc7117a) (w 0x29c2c780231182 0xc6a08d3b1a6a 0x34e0d384ee814f 0x19f46d480cd0045)))) (q (q (q (w 0x1e9419083390d7e 0x17fc43788c30742 0x29c0018d411182 0x1c453440a79a76) (w 0x36628f8e8e819b 0x1d0a053c0a70006 0x3405340e98106 0x136c46240a7894e)) (q (w 0x22e41928023003a 0xc43f882f111e 0x17344b140eb814e 0x163c5f28961041e) (w 0x3be2ab802303d6 0x208c4198827085a 0x4762c780b08223 0x4b6011812180e2))) (q (q (w 0x4241ec83251332 0x228421688bd026b 0xc9444d414b9106 0x19141218c94829b) (w 0x171c2d182f5037e 0xc6c1078c2f0546 0x2f942518961117e 0x163c0f5801d01fa)) (q (w 0x10b42ab81350046 0x6fa0a8c9830212 0x83c15182f50102 0x7ac5f289610162) (w 0x226c19280230b1e 0x52c015898302a2 0x130c1bb40818222 0xb7428780b18392))))))) (q (q (q (q (q (q (w 0x155c47d842f0862 0x22142fe89630046 0xce418f8323063a 0x1f6c43c86bf0dfe) (w 0xa5410b86aa82a3 0x1cc55f81c3016e 0x21f408e802304d2 0x241446a8071003e)) (q (w 0x21dc0a8867d0d62 0x4440a580810fb6 0x221c06780ee803f 0x29c001801f1126) (w 0xe8418c401f81d6 0x30bc24782fc8103 0x2de2c78be50946 0xeac24180810ae9))) (q (q (w 0x8437486fb0b9e 0x2dc0118e1d04d2 0x20a43e7882d07b2 0x7c075815d1042) (w 0xce41d081d68103 0x163c0f584db135e 0x3be053801f01d6 0x108c3bf81a30f3d)) (q (w 0x182416f83210962 0x353445e8bab19a2 0xc94134807d11f6 0x271435f80ef0046) (w 0x7c07586830cfa 0x2412077c081014e 0x2040778da9025a 0x1cdc06988848103)))) (q (q (q (w 0x3be428831b0646 0x864088c0b70045 0xce435f86b1060e 0x208c126887d01de) (w 0x3ac001815d0102 0x34c44a4081803e 0x5ec18d83230632 0x9a403e821913c6)) (q (w 0x209444680b70046 0x3ac040885510ea 0xea00fc01f0006 0x24c01181b700e2) (w 0x163441783b71172 0x10cc04487d08077 0x8c2ab8423083e 0x209c1db82330126))) (q (q (w 0x23ea040c58d1066 0x8c4f68269045e 0xce418f831d0126 0x1a0c33e86a30d7e) (w 0x241a05bc7f91162 0x20445080b7028e 0xc053801f0076 0x1340ac879a816f)) (q (w 0xc2418d8321190a 0x11f40388bdb142e 0x226c21e81b70432 0xe2c13485570a86) (w 0x2645ab80230846 0x2dc1db82330126 0x57401d80810212 0x7c2c680a70006))))) (q (q (q (q (w 0x1c40db80228077 0x20bc45c82810126 0x254c0ed86648103 0x123c0388023046e) (w 0x1e9204cc2810126 0xc8c19088cb01a6 0x27b205bc86f0636 0x34e1838071023a)) (q (w 0x1afc33e86b1120a 0x2de08480b70672 0x3e413482df03c5 0x24c24780710046) (w 0x26408480b70502 0x29c001803b0102 0x2243f0403b803e 0x155c2118433083e))) (q (q (w 0x1c9c60140818046 0x1c409b80211292 0x2044438281090a 0x24c01182690432) (w 0x8cc5ab851b111a 0x2094449888f076e 0xec3ef888910aa 0x7c2c680a70006)) (q (w 0xa6c19288448007 0x29c41d881d107a 0x51c0db401f8006 0x20f4053829b108a) (w 0xe00f8003103a 0xa00fc0d503a9 0x19641f64003801a 0x113a040c2d70077)))) (q (q (q (w 0x67c0348da109ce 0x7745d389888113 0xfb204cc2db05ae 0x2645d286c71256) (w 0x41c1c082170d2e 0x259a04cc32301be 0xbac46540a78102 0x1d1a05bc9bf17ca)) (q (w 0x3cc5ed40d588ca 0x33621180cc81d7 0x3be28f8b1b0951 0x16cc07e89ed0f05) (w 0x232c3d2804101ee 0x75c020c15d0bfe 0x13040018d4101de 0x7b430c850681df))) (q (q (w 0x1a3207cc39b0732 0xed45268e050332 0x17fc46088a10f4a 0x12a41a588ca825b) (w 0x228445e87a5085a 0x17fc4608dc7025a 0x130428f80ef1a82 0x3be0ae800301f2)) (q (w 0x21bc42c893d10e5 0x66401140f99042 0x22f446583b50782 0x17fc6e388b11142) (w 0x160c2558d410a3e 0xc07784ed01f2 0x3be0ae84cd0982 0xe9a07cc45b0005)))))) (q (q (q (q (q (w 0x7a418780f91636 0xc0ae861908b2 0x390445040f98a3e 0x3e40eb85ff0082) (w 0x8f2020c0ef1a82 0x11640f4830f1636 0x8f207cc51f0c32 0x4b608f84bb05ca)) (q (w 0xb542d98be5032d 0x19843ab8ba50c5a 0x143c38587010d92 0x17fc4658323117a) (w 0x2da09bc15d01f2 0xf5c20a86e90d92 0xeac063830d0972 0x3f40cc81eb01e6))) (q (q (w 0x284413184ba816f 0x2e92063c12d01aa 0x35635f86ff0102 0x2ac2118411131a) (w 0xe9c09c8785007a 0xf94029804d07ae 0x1fe4458811f1d2e 0x313422480c2809b)) (q (w 0xbc08d83eb07fa 0x2640b2402f8e8e 0x29a438581010d0e 0x10a400f878511ca) (w 0x4c1548ba70722 0x12d41d3844f00ce 0xfc08f804d08b6 0x9845b180c7005e)))) (q (q (q (w 0x1f44f1825f04ca 0x4dc05b802313da 0x1fe445088cb0646 0x161c2ff88c11162) (w 0x57428f878d01f2 0x1644f2401f9a82 0x7c020402f934e 0x2c6c181800301de)) (q (w 0x8f4653401f8a3e 0x10630c845903d2 0x19f435880d31c09 0x3dc19083390d7e) (w 0x163c054404d9066 0x11d4471824e80cf 0x230c4f6807d04d2 0x2a601188831142))) (q (q (w 0x7c28f80670bfe 0xc8c07b80fc803f 0x129c006801e8187 0x1aec74d8746803f) (w 0x31e00184050a3e 0x10145fa8e9b0375 0x17fc06340d38d76 0x143a00fc01f018f)) (q (w 0xd9c38586910722 0x12dc4f1842904c2 0x35c01189ed00fa 0x118c42488cb0646) (w 0x228441988b10bbe 0x6e4001801f1106 0x1cf405440ef82ba 0x6e400f800301de))))) (q (q (q (q (w 0x1c844f040a982ba 0xc48180a881df 0x13645b940a9803e 0x21243c7883503ae) (w 0x3e641380a9003e 0x118c50889390db5 0xc00f80f9094a 0x269c44889e481f3)) (q (w 0x3874011858f03d6 0x57423184b700e2 0x8208dc8230bbe 0x4de011807d04d2) (w 0x3e4417842d0235 0xc00f8823104e 0x1bfc5e088de81f3 0x58c54a867d07ae))) (q (q (w 0x75c07e802300fa 0x1b6c07980f91092 0xc23184830756 0x15dc63e4139803e) (w 0x1ca4609851d07e2 0x27d449586cb07c6 0x98458987750d16 0xb7c16c86b50d6e)) (q (w 0x14341838bdb05ba 0x1cdc07e80230432 0x21e43ed887d0f2e 0x7b436d80f30272) (w 0x3e405485df02ba 0x2a600f80030b26 0x1b9c34481c10c2d 0x160a07ec5df08c2)))) (q (q (q (w 0x21ac09cc0fd1492 0x118c50885df1092 0x7c00180a9028f 0xe4c25f89ca8153) (w 0x1e6c07b8d7b0046 0x228c09c80f782ba 0x2a444d88591092 0xc2ef84631422)) (q (w 0x8a054c0f9003e 0x130452640d781ae 0x4943d085011c0a 0x57403e84b7085a) (w 0x8641348bda8297 0x21f4607873710fe 0xdd20a5c15d0296 0x1b9c34481bf0382))) (q (q (w 0x54623185df09da 0x11642318a110296 0x1cf4011815d0bbe 0x4e40a541538006) (w 0x1cf401184631422 0xc2ef815310d6 0x4e605480f9003e 0x9a40bd80f30db5)) (q (w 0x54e0ae83930432 0x54c0aac73d0045 0x2a409c889b113a 0x3400f800301f2) (w 0x177c22c886a8153 0x7c48180a881f3 0x1b843c840a98006 0x7c424814703ae)))))))) (q (q (q (q (q (q (q (w 0x211440e82190006 0x2a414d815d1832 0x4e42da804a8273 0x20fc001801f0bbe) (w 0xa6c0ae8c191076 0x7c481800d0152 0x174c3d2401f8006 0x2dc011807d034e)) (q (w 0x10429688cb0646 0x147c0ae8b1b09ba 0x17fc419886f1182 0x15bc30c865a8083) (w 0x3cc12288cb0cba 0x1cec18f8323063a 0x1df401089e302f6 0x1e9403e82690936))) (q (q (w 0x19c026802313da 0x21bc41980411186 0x17fc46088b10ff2 0x129c00f80030a3e) (w 0x19cc51982ce8083 0x190c247830b06ae 0x1a2455e815113f2 0x118c2108a571422)) (q (w 0x12e27080f90bbe 0x5740018041003e 0x19cc48a82ce809b 0x3f428082a30b36) (w 0x284405184610842 0x2a607c85df08c6 0xc020801f009a 0x12c054401f82ba)))) (q (q (q (w 0x7e006801e8083 0xc00f8903018e 0x7e264816e8007 0x24ec3ab82cb0b41) (w 0xc8c35f86c10d62 0x13648583688097 0x2a60798cb10995 0x11ba05bc0df0989)) (q (w 0x121c22740c78dfe 0x4e6303864881f3 0x39423d8bad1001 0x51e19580f90aaa) (w 0x4e600185870272 0x39423d85ed1001 0x7ca09cc0030272 0x54e4e381d71516))) (q (q (w 0xc19580f90271 0x7ac1af896281f3 0x1a9c0d980208273 0x56e28f891a82af) (w 0xfcc4a085bd157d 0x101c6d483d90cfe 0x57443f882f1172 0x1a2c394821082d7)) (q (w 0x85416d82d7048a 0x5ec0f189c50d7e 0x109c13486830cfa 0x29444e8395120a) (w 0x1f8c44b8877110e 0x33a0b7c393104e 0xb4287416b82d6 0x24ac46a80dd06fe))))) (q (q (q (q (w 0x1b1c03980770cfa 0x9343ba81e30d7e 0x23ec43c88230fb6 0x574216843104d2) (w 0x254410a80b0805b 0x130c53c40b197b6 0xc7c32c837d08ae 0xb416d82d70162)) (q (w 0x208c3ed824d0eea 0x10bc218826910f2 0x33c0b5815d085a 0x57409c802302de) (w 0xc24a80f90c06 0x154c2038a688163 0x1cb4108416b82ba 0x1f6c3ba8107045e))) (q (q (w 0x55c70e807d00e6 0x1d4429282b1046a 0x9a43df88fb1a9a 0x260c1d283f102d6) (w 0x1a9c34389c50d5e 0x239438587050d92 0x5a0b5c49502ba 0x4e4011816b014a)) (q (w 0xc07c80b102ba 0x743468372802f 0x10b4462882f0646 0xc8c02583388163) (w 0x21fc411888507d2 0x2c606780b10097 0xc8c00e84f50671 0x21dc44388a3113a)))) (q (q (q (w 0x2c944164139904e 0x4dc0ad816f8a96 0x14443858705138a 0x209441a882f098e) (w 0x1a3209bc8290f9e 0x23140bbc3db003a 0x4845344179911e 0x8e46d441218212)) (q (w 0x592090c1210046 0x4141c6810700f2 0xc8c135833880f3 0x5e4090889502fb) (w 0x12c43a4121826e 0x5c09c80b10242 0x176c411401781f2 0x2c60b080228097))) (q (q (w 0x48643f85fd12c6 0xc6c33d8a3b0059 0x22b42b78023092a 0x17ac015800712c6) (w 0x33c02581210bfa 0x21dc0a68886800f 0x1c0b5402d904e 0x17f44b18023005a)) (q (w 0x231400e80b0800f 0xf0443e402d90fe 0x21e4442801d0046 0x33c025802d085a) (w 0x1d8413a882c8163 0x144438686ff0a3a 0x208c41784c70d1e 0x4860018603106a)))))) (q (q (q (q (q (w 0x4d609a8177117d 0x7600e859f125d 0xb400e81351109 0x5f4447401d8242) (w 0x2c400e8825112a 0x3e400b80070272 0x97c0ab40078006 0x108c20e86e9102a)) (q (w 0x183c49f87e701ca 0xeac48d802307be 0x161c2aa851f0a82 0x246c0118e1d002f) (w 0x20a4410815d0a3e 0x7600185551046 0xb62f6827b102d 0x17ac2bd894f1001))) (q (q (w 0xb2058c5ed0b0e 0x239200ec003003a 0x9a4010802d8e16 0x18644b180231c3a) (w 0x3963e7882902ba 0x6640b783ab03f9 0x8439d40f99236 0x3e401182690bce)) (q (w 0x12e2010c7cf1052 0xc3402a83c70982 0x269c01789e50a96 0x8c2c781eb1236) (w 0x20d401080711c3a 0x574416851f01ca 0x74025882f1046 0x74025811b000e)))) (q (q (q (w 0x3bc63e401d800e 0x5c2918527114a 0x246c0ed802300fa 0xcac2aa851f0c1e) (w 0x205200bc003003a 0x12e21d802184be 0x246c0ed80230432 0xc8c28f887d0c1e)) (q (w 0xcac2aa898f110a 0x740018007002e 0x15629a8702802f 0x39621681251246) (w 0x119402a8923000d 0x8c03e80e5096e 0x5c003861912c6 0x396608881a80ab))) (q (q (w 0x190c1aa81b10051 0x37cc295806d0afe 0x21a2014c423085a 0x15fc32183551822) (w 0xf7c0118e1b1be6 0x1244254852b175a 0x57430c845912c6 0x14fc186406d8006)) (q (w 0x26242bf8a4281df 0x3bc2a281db0fce 0x12dc03682690c92 0x1244254852b0052) (w 0x147c1ef8055175a 0x258c011849500fa 0x1c0ae861908b2 0xa600b801d0006))))) (q (q (q (q (w 0x160c62f81d700c9 0x55c39d40558982 0x9a457a859d116a 0x55c016406580fa) (w 0xb613480650a4a 0x1b60f581250e05 0x1c44d3802f16d5 0xc34036805501ea)) (q (w 0x163c0f581990756 0x1b6001855b0a3e 0x574260858301c9 0x3044722881a81cb) (w 0x103c05740ef82ba 0x74c01c40f5824a 0x2fb42058581048e 0x2ac02984b908b6))) (q (q (w 0x2401e805f023e 0x17e06e80988073 0x12e418681db0cce 0x12543c08039079e) (w 0x3bc07a803f023e 0xc8c4f1825f01ca 0x1fc445489951c36 0x1f4001855b07be)) (q (w 0x5c014806d0046 0x19201cc007003a 0x1b40118039085a 0x5c00e80070a96) (w 0x19f406a40398052 0x17c13282611b0e 0x1e04191803f13c6 0x22a470d88c501ea)))) (q (q (q (w 0xa7202fc07d0fe2 0x10b4016406582ae 0x8c24a807d00be 0x21a016c51f1236) (w 0x5400c805f8332 0xb401c800f070a 0x1c00180290a3e 0x3472014c017003a)) (q (w 0xb627186430afe 0x1ac46b985bb18f5 0xb418d83390d7e 0x214443f84a90a56) (w 0x21f410c861907be 0x18644b180230922 0x13442f182c48073 0x396c3158b250aa2))) (q (q (w 0x246c3ab89c50a96 0xce401186c10d8a 0x221419183c10ae2 0x21e428f887d0072) (w 0x5c01487db10fe 0x5e00e80070006 0xa62ef84590a5d 0x52c46280c30045)) (q (w 0x177c1b280550f42 0x574001802908c6 0x163c0f5802e8073 0xd74038807d0046) (w 0xe446f8689015e 0x118c50885df0fe6 0x17a017c0030922 0xe1400a80190656))))))) (q (q (q (q (q (q (w 0x2844014802f0716 0xbe001815d08c6 0xba01cc11f05c9 0xbe003801d002e) (w 0x64195845900bd 0xe2c0078385002a 0x28446f140558bbe 0x130472184630842)) (q (w 0x17e05888851512 0x1304276873712a1 0x2eb42a5867a80db 0x187c68e831b0ade) (w 0x9a4036834d115a 0x17ac4a789630046 0x1141ee406d8bbe 0x1c4c36f82af0a3a))) (q (q (w 0x13441c883630706 0x396c3158d6709aa 0x1ac43b087571256 0xce435f86c10d8e) (w 0x1b444283231bde 0x21f443c805f10fe 0x7400b8055005e 0x1294001860302ba)) (q (w 0x15540ad4017800e 0x86401089e2803b 0x7401183931136 0x5744c788a30646) (w 0x21644138003000e 0x37c11d401d802e 0xb6c18f81050202 0x278c0bd810b05ae)))) (q (q (q (w 0x1de444d8219066e 0x8c24a839304d2 0x1f8c0ae861912c6 0xf9a010c89d112e) (w 0x178c592859904da 0x246c315854b0bc2 0x1f8c44d851f093a 0x1b043ab8877112e)) (q (w 0xc8c19c86c5138a 0xc00380211146 0x5c00e889d104e 0x9a4484889a805f) (w 0x238c01780230726 0x228c19183390d7e 0x57400e889d0042 0x5c41380070006))) (q (q (w 0x113c2c18460803b 0x278c12f82e11882 0xc8c07b83930432 0x2c46bd88a30046) (w 0x216444d85df02ba 0x282c1eb844c8043 0x1d843ab851d14c2 0x1a3c35f86c10e1a)) (q (w 0xa445183230672 0x227444d88270c06 0x74413815d0042 0x1e00b8003000e) (w 0x2c2426785b304ed 0x144c23780ce802f 0x860e080ca803b 0x163419e84870785))))) (q (q (q (q (w 0x3a6c4c180208053 0xeac476402f880a 0x1562c68438808b 0x17e2b884d91321) (w 0x1b641980bd1195 0x8a043c77d0a59 0x254011409983be 0x2c612b8022812b)) (q (w 0x8a05ec24b044d 0x23c01140c383d6 0x32e12a8022811f 0x1fea04ec24b0139) (w 0x246c01140cf8496 0x39612587f681ab 0xc52077c24b0d3d 0x92c2c840f58496))) (q (q (w 0x3e6125838881ef 0x6f2080c24b0be1 0x172c01141058496 0x46e0d480228217) (w 0x8a045c08b0045 0x136c01140e781ce 0x4861038022823f 0x8a092c4a30045)) (q (w 0x24c011411d823a 0x8e03380228127 0x1eba00bc5b1002d 0x19e037881d000e) (w 0x2a2209ac06f057e 0x76c0224137898e 0x4e61cf84e4808b 0x52e0cd84f30651)))) (q (q (q (w 0x5362b883310489 0x15bc49581ab0c3d 0x56e6a6857d0d8e 0x1f5c260856f1b6d) (w 0x56e0ad831b115a 0x1ec43dd87c30f6e 0x4c6297813082bb 0xa20b0c0c311ed)) (q (w 0x4e20b5c3a5073a 0x240c04941398746 0xc193409382c2 0x1bc114416180de) (w 0x1f9448f879a82df 0x35b4219802082ef 0x1ed42c685570846 0xa02010c3b70f86))) (q (q (w 0x8cc01087bb18ba 0x24f2010c7c70bfe 0x240c42487c918fe 0x1ec401087c70bfe) (w 0x24c03780030f5e 0x17fc48180c082f3 0x24c01081790f76 0xc3da87b10f8e)) (q (w 0x5b2010c00d00de 0x27c422f80c917c2 0x2c6c069848307ee 0x17fc43783b71d1e) (w 0x26d2060c0210a3e 0x8cc2d2858b012e 0x30601080c1012f 0x32601085ff012d)))))) (q (q (q (q (q (w 0x1a820bcc0d9012d 0x18c43d2880304be 0x147c58d80d30f46 0x5e404b843f10de) (w 0x324419884b1c1a 0x84049806f0182 0x3062468021801a 0x10c4217893b0461)) (q (w 0xfc08486bf0abe 0x22345d58323125e 0x226c45f801b1bee 0x58c47f89e08037) (w 0x2fd403884cb03b6 0x24c28f816b01a6 0x211441c881d0042 0x130437340c980de))) (q (q (w 0x1d5402f8ae90f22 0x21342ee87410ec2 0x11a428d80ff0bae 0x177c3ea82a311a2) (w 0x5aa02fc3bb080a 0x20f40db80ff80e2 0x211441f80c900be 0x1bc40e8839108e)) (q (w 0x53202fc0930042 0x1ac0ac40c98562 0x314287831b0982 0x57c0528339074a) (w 0x260c1fb8a710aa6 0x1afc0b180f3005e 0x1a9447186851256 0xa40ed80710176)))) (q (q (q (w 0xeec28f83b317ea 0xa602f80930042 0x20c3e8402f80aa 0xeec410823302d6) (w 0x10ca035c0290042 0x16341db816b019a 0x2ee37e87e4814b 0xeec03784050466)) (q (w 0xf02062c0930042 0x2940848e471112 0x2ec10c8015015a 0xeec206806f0036) (w 0x31404982690042 0x17c014806b005e 0x29200dc0290466 0x219c01084050aa6))) (q (q (w 0x2bc2a98032805f 0x6c44e802f0e86 0x6e01083bb0052 0x108c2b78bb10c89) (w 0x10ec40381410636 0x76c2a5860d00e2 0x2fd4558816b01a6 0x15413487b50a3e)) (q (w 0x1f041e082190f92 0x1ef43d887c30f76 0x84037801b0f5e 0x6e00680c10126) (w 0x6e00d87cd0041 0x10e4324861907ed 0x2ec3e840298b1a 0x2440b5402f80de))))) (q (q (q (q (w 0x6c014802f002a 0xa601083bb0126 0x29c428f8c4913e1 0x6c0108029012e) (w 0x8424680210f9a 0x114209401b801a 0x118c1ae402184a2 0x5ec02782b68053)) (q (w 0xf940d880a9097a 0x11940b787d5025a 0x20fc60c884706ba 0xe9c254801b1076) (w 0x1ec400186190272 0x1194207806f1072 0x306441d861906ba 0x211c248849507be))) (q (q (w 0xc00d883f0536 0x20f2017c06f0f62 0x6c41d84cb0c9a 0x11c2cb403380de) (w 0xbc42680458ae2 0x16d414d8c190066 0x1ec441d883f108a 0x6c03787d3108e)) (q (w 0x3543098148805f 0x2022023c51f0046 0x238c0ec81db1baa 0x1f04023821908ea) (w 0x1c3db87c30f76 0x6c0378067005e 0x1bc003829a805f 0xbc08f40478036)))) (q (q (q (w 0xa4c0aa87b880ab 0x11c402a87c90646 0x1bc3d887af005e 0x1eec00d87b70f82) (w 0xa202ac0470f86 0x16d460c80330bbe 0x211c41d883f108a 0xbc00d806f000e)) (q (w 0x5743e3402980aa 0x10b41e085570f92 0x1edc3e187bb0f82 0xa43d787bd0f62) (w 0x6c037802f00aa 0xbe30980d48053 0x22c019c0c30e05 0x30dc38140558052))) (q (q (w 0x158c12781db00e2 0x9a423a88e31c1a 0x1bc46085ff094e 0x17e014801b00aa) (w 0x16ac25e84650b71 0x159c30c84a902e6 0xb243c840679306 0x2114033883d055a)) (q (w 0x1bc00d883b103a 0xb240e840678922 0x1bc2da86d900ce 0x19e02f80290036) (w 0x12f423280531369 0x1ae30c84a90b56 0x22e2e2808502e5 0x2622048c0290db2))))))))) (q (q (q (q (q (q (q (q (w 0x7ec0eb8647169a 0x152c048801109d2 0x1cec035851f0aa2 0x17140b9807100c6) (w 0x1b64134898300de 0x15400d80670922 0x208a048c02900be 0x1e7a049c01b0e96)) (q (w 0x10b462f8c450992 0x5cc2b181130126 0x1c4471898d1256 0x23ec4a986bf0d8e) (w 0xa9c15282cd05aa 0x14dc29f893f0c92 0x26d427f81db0756 0x2f6a04bc6d90e06))) (q (q (w 0x208c6e980930e6e 0x2022052c01b00de 0xa72054cb7d05aa 0x2a40b9807100c6) (w 0x9a404b84e9014a 0x271c0eb8950812f 0x2a60c6826900de 0x17c0338091012e)) (q (w 0x371c02fc02900aa 0x22e06d808a80cf 0x1243f7865f0155 0x5cc2c288fd01e6) (w 0x211c12f8085031a 0x2e7c3d0404981b6 0x12541018049031a 0x12443a1808b111e)))) (q (q (q (w 0x1bc42387030db2 0x17c01480db105e 0x15c25d404980ce 0x278c0ed8bef061a) (w 0x1ac45183231312 0x209c399817300e2 0x15e037883f10b2 0x1b0c1908beb17b5)) (q (w 0x15c02fc18d0f36 0x17fc45086d90922 0x20fc1348029104e 0x154024889d00de) (w 0x25404789b48093 0xa402480b3023a 0x25404781be80ab 0x171202bc11d06c2))) (q (q (w 0x19e23186db1422 0x211416480b9107a 0x6c037881d1076 0x1cdc07586da80d7) (w 0x208c049818d014a 0x1ac134801b00de 0x22e024802900aa 0x158c02881f7082d)) (q (w 0x11d434d88e30e2a 0x10b42ab86cf1c1a 0xa403582690116 0x782028c0550092) (w 0x17ac1a6832f129e 0x21f405283c1110a 0x9a400d882310f2 0x22c0ad80a88117))))) (q (q (q (q (w 0x14403580670056 0x12400d80550052 0x1ae03f817280a3 0xf6400f818d0f41) (w 0x19c44788b91c36 0x21fc417806f108e 0x4a4035408b8036 0x144045805480d7)) (q (w 0x15a028c0490052 0x19c02f40578166 0x20fc02a889d04d2 0xa40248051104e) (w 0x2c7c4bd402980de 0x1260cd898b040a 0x124028c13b1079 0x44401440558592))) (q (q (w 0xc841c7405f80de 0x7fc1d085e90f12 0x17fc13487c10f52 0x1f1c3e187af0f62) (w 0x17c03780030052 0x20ec25380548117 0x22c00d806f103a 0x1e9202ac02900be)) (q (w 0x1d5c024818d00da 0x1afc36086b11276 0x20cc13488cb1756 0x45a024c14b0bfe) (w 0x66c32b82a308ce 0x22c02a804900db 0x195a024c02900be 0xa4045804900ea)))) (q (q (q (w 0x2112014c029091a 0x1ec460c883d036e 0x12600d806f103a 0x25ea014c9830051) (w 0x349202ac4e9123e 0x5b40b88cc3009e 0x6240bb405f85e6 0x1d7409e84e90592)) (q (w 0x5d458f805f072e 0x34014405f80de 0x18dc23180fc8053 0x1f241918b730982) (w 0x1eec3d887af0f8e 0x1d600d806f0006 0xac25983c91845 0x58403a85fd02a2))) (q (q (w 0xc01a846d0036 0x13da015c02900de 0xdc0788c6108fe 0x1bc00180290056) (w 0xd62ff80d68057 0x17fc2c3843900e9 0xa404387c7006f 0x23203ac06f0006)) (q (w 0x28440f78c4d123a 0xac2c3808700ea 0xdc014402b8052 0xc01581a70f8e) (w 0x247461d403780de 0x161c01b81ef1422 0xa4015819f034e 0x1f1c01a80288057)))))) (q (q (q (q (q (w 0xb8a01ac06f0006 0xf8201bc0f30db6 0xda416c850f0cb2 0x99449586bf150a) (w 0x2f6c35b86b104c2 0x7fc3dd8037060e 0x1f1c2ff87c10432 0x6c3db87bd0f52)) (q (w 0x1ebc3d887890642 0x3ea01bc06f0006 0xb8c21080410982 0x1f0410c830701e6) (w 0x1b1c2ff86b11256 0xdc2f487e90d7e 0xac3c48321006a 0xc3d887af0f8e))) (q (q (w 0xe006801b00de 0xa42aa851f01a9 0xd60a380288057 0x1e41f640378006) (w 0x1a94342892b02c6 0x5bc30781db04a6 0x213424a876f0a3e 0x20ec41f8c19006e)) (q (w 0xa403787d31082 0x6c001802b026a 0x6c0378006806f 0x12201bc037000f) (w 0xdc02380070fe6 0x1e001848d0052 0x86430781db0095 0x1f2419187c10a3e)))) (q (q (q (w 0xc014802b006a 0x1c03787b10f5e 0x118409b87b88057 0x114422787bb08f2) (w 0x21243e48c6105c2 0x1ebc3d8802b0bda 0xa400d806f000e 0xbf2001c00d0006)) (q (w 0x5240928c8f01da 0x30c28f878d0066 0x1e014800300de 0x64c035898b12f5) (w 0x1b5c1f584b88057 0x1ac4bd8465189a 0xc015801b0b8a 0x1bc253402b8db2))) (q (q (w 0xc8426481048067 0x20cc44988030f4a 0xcc00d85ff1182 0x1b6402a802b000e) (w 0x365a003cd350006 0xae00180290146 0x1e940a580171195 0x17fc02a88331126)) (q (w 0xac001819b163e 0x6340014007800e 0x2fc1428800802f 0x155449f8147102a) (w 0x19c003c0070052 0xc8c071402b8006 0x6c4118883110a 0xc0038056806b))))) (q (q (q (q (w 0x2074028883a806f 0x1c020c01b00de 0x20cc5b98834808f 0xa24258801e8093) (w 0x41200fc7a7112a 0x7c5b988931006 0x11c0f980350092 0x5c0eb89c7006e)) (q (w 0x6c03784390056 0x1b40148587000e 0xd60068003000e 0xa6c01582c90081) (w 0x4c2020c003000e 0xa401a80070036 0x20d400f8884808f 0x11c01b81f302a6))) (q (q (w 0x17c020802b002e 0xd4001801b00de 0x17043c640038052 0x2b7c24b8801129e) (w 0x1c01a80030bda 0xbfc001c9830052 0x5e1168002800f 0xa00dc3410005)) (q (w 0x4bc001401f867e 0xae09580028053 0xa01ac1270005 0x46400140378246) (w 0x11e18980028083 0xa024c3170005 0xd1c001404b8c36 0x156188800280a3)))) (q (q (q (w 0xa003c007021d 0xebc00140578c42 0x19e150800280bf 0xa02dc05b0005) (w 0x88c001406b853e 0x1d61a2800280db 0xa03cc3430005 0x25bc00140878c82)) (q (w 0x23606780028117 0xa047c21f0005 0x31cc00140919022 0x25634e80028127) (w 0xa04bc63f0005 0x1dec00140a58ed6 0x2ae44080028153 0xa056cde10005))) (q (q (w 0xf2c00140b39b5e 0x2ee68180028173 0xa05fc27d0005 0xf4c00140c185f6) (w 0x3361a88002818b 0xa067c0e50005 0x23c400140d598de 0x38e349800281af)) (q (w 0xa072c4810005 0xcec00140eb81de 0x3c607a800281df 0xa07ac0f70005) (w 0x27cc00140f787ea 0x3f6161800281f7 0xa082c3c50005 0x16dc00141098bb2))))))) (q (q (q (q (q (q (w 0x3e607c8002821f 0xa03dc07b0005 0x14a400141018202 0x26e04d80028223) (w 0xa085c10b0005 0x46c00141138456 0x39e0738002822f 0xa08cc2970005)) (q (w 0x59c001411b827e 0x47e28b8002823b 0xa08ac1150005 0x18400141238ed2) (w 0xbc404c82d08007 0x1cd417382d080c3 0x266030805b0196 0x39400f80790e69))) (q (q (w 0x11c5bc8568803f 0x1452023c6b900be 0x21a011c0230232 0x25c16940798186) (w 0x30c02d851f0f1a 0x17fc08b40238046 0x8e03c80231812 0x26406b851f005d)) (q (w 0x30c16882e70242 0x1caa017c4710046 0x16e03881e311a6 0x10402d86010341) (w 0xa6c037811d01ca 0x97c17982d500c2 0x13c07980990162 0xb9c2388121005e)))) (q (q (q (w 0x106061802305a2 0x10408580e30265 0xb9c090802f009e 0x11c4061802305a2) (w 0x15c25e402381ce 0x1c6c0e281c8805f 0x238c4c680208083 0x23ec20b86bf0a96)) (q (w 0x5a4129402184d2 0x16e05a80a0809f 0x186134833310c5 0x10e04a80430175) (w 0xb4403ccc7711d9 0x2e43ea81ef077a 0x1a1c0b180f301d6 0x129a04cc06f053a))) (q (q (w 0x306441f809907be 0x3ba04cc06f1076 0x12a4050c3a50afe 0x2cc2718d310163) (w 0xeac27f40b38096 0x226c05989fd0b9e 0xf7c374870b0e32 0x1f413480430922)) (q (w 0x9a403e80630046 0x1d401640b38046 0x12a43ee83a50236 0x1e5a03ac04b0006) (w 0x1304264802d00a2 0x1d443a83a50a1e 0x12c0ab80430e16 0x8c24883df04d2))))) (q (q (q (q (w 0x3e403a405190f2 0x90400940758046 0xf40d7808f005a 0x284421184c10fba) (w 0xe9447985130a1e 0x21dc24a804b00de 0x4e1ef849100ea 0xb60468e6b0129)) (q (w 0x10410b80dd05f1 0xce447d82b105b6 0x1c143648687138a 0x21d401680130e16) (w 0x1c4039807700ea 0x1f6c43b877500a2 0x125424880b310f2 0xf7c30180990096))) (q (q (w 0x2282009c0230116 0x1f42ff88b100ca 0x4c01ec8c104d2 0x37ca009c0230132) (w 0x12c08f84e30162 0x1e8427c80a08083 0x22e443f86fb1bfe 0x8fc0244051911e)) (q (w 0x58c27c80f301de 0x14470486870f42 0x21fc2488041111e 0x47c2718df31172) (w 0x8c20383df0096 0x4c6e38013113a 0x2114022883e8027 0x106037884d0fa6)))) (q (q (q (w 0x76c128826f0d49 0x10b401082d505a2 0x254a010c26900fa 0x11613489890192) (w 0x1c7416a8aeb0099 0x353c0fb82d10bc2 0x109c02281db000a 0x1cec3a88b5f0856)) (q (w 0x127444d88a302ae 0x9a401087e3112e 0x8603e86030082 0x1060f783bd11d9) (w 0x390c017805901ed 0x44c2d786290982 0x15c07a87dd015a 0x10400e887d110a))) (q (q (w 0x1cec3af85510a96 0x395c1ef870b0e4e 0x2214037862f10ee 0x24ac072801c8083) (w 0x32411787390426 0x23ec196810d0662 0x10436486a70672 0x1f6c43c83df0c06)) (q (w 0x1bc317883b110a 0x8443e88770046 0x129a00ec0130046 0x8c00e806f007a) (w 0x227445483ec803b 0x5642128bf68043 0x7c034845b015e 0x13047228093025a)))))) (q (q (q (q (q (w 0xaa42f18df30c5a 0x3cc24880210cb2 0xda435f867d02c6 0x9841ef87f11152) (w 0x8c037884704ca 0x231444e870b0ebe 0x362c447401f80ae 0x2bac32c801f0bc6)) (q (w 0x22a4385875f0042 0x98444e88c50fe2 0x8c037884704ca 0x84c00082b4803f) (w 0xf625280e5000e 0x223c0a780270205 0x1a5437f898d007a 0x2e9c58980210cee))) (q (q (w 0x58c1968aeb016a 0x29641b48ddf02ca 0x7c36486a70d0e 0x231443f87f11152) (w 0x211c13283df113a 0x59200fc02300de 0x2e9c3858687016e 0x12543c082d70102)) (q (w 0x2ec0f78743007e 0x99400f82d505a2 0x1fc4454802304c2 0x1bc42388c510fe) (w 0xb6c180401f913a 0x1afc1b5836d15d6 0x55c38580210416 0x1fc44548023003e)))) (q (q (q (w 0x1bc42388c510fe 0x4c00e84071b8e 0x1f9c16940138046 0x1ec04b80f10036) (w 0x1234009401d8096 0x1784575862a803f 0x353c0fb80050e3a 0x1145af842b084e)) (q (w 0xca002c5710bce 0x16c0b14021803e 0x86c012867d03ba 0x278c4c489250d7e) (w 0x7c4055831b06d6 0x1f403d801d039e 0x9a42ff87f9117a 0x7400288ca803b))) (q (q (w 0x1d7c45e87f91162 0x1f403185ff0e76 0x8c01088c104d2 0x4c19a801f0026) (w 0xc23b8482800b 0x14d429f81bb0c2a 0x23ec16a82d103de 0x22c016829d0d92)) (q (w 0x1bc3d880230096 0x8ba001c3df0f86 0x1a9c07288fb0426 0xcb419887890d92) (w 0x15f4030873b0c6e 0x1f242b885e71b6e 0x155c3e383df0006 0x1ef43d487bb051a))))) (q (q (q (q (w 0x1ec413487c10f6e 0x8c00287c300de 0xe0028327091a 0x24fc40082851029) (w 0x16001855507be 0x137a009c0530139 0xfb413082650102 0x94a00ec6bf0dfe)) (q (w 0x1a6c08381dd0436 0x774027401f81be 0x861328b130d2a 0x1b2401082d71545) (w 0x99400f83ed0e16 0x58c6c380b501be 0x238c03e801d0cfa 0x259c52c401d803a))) (q (q (w 0x7e72087a50566 0xac419881f5014d 0x22c43fc803a8043 0x1f40b2867d0dfe) (w 0x224009802e804b 0x334c2608e410286 0x228401282a90566 0x1afc33f87571196)) (q (w 0x8c03e81650cfa 0xa44da40138f0a 0x4c15c889301ea 0x129c1308265003a) (w 0x228445887f900de 0x17fc45e80d51196 0x161c28f8b630f1a 0x1f40b280050006)))) (q (q (q (w 0x844d840138046 0x1bfc00989bb124a 0x8c03e81650cfa 0x22c43fc806f094e) (w 0x142ff88cb1142 0x1a009c00301aa 0x512010c4c709b2 0x1b042f0867901a2)) (q (w 0x1fd452c8ca900ba 0xf8c072800707e2 0x1e07984a500ae 0xf642e7898d018d) (w 0x4240368734804b 0x224c07a80070e8e 0x40138021004a 0x19ac337867701c2))) (q (q (w 0x2d8c5d389670cd2 0x1e1413282610a3e 0x22c43fc88cb003a 0x605a8023117a) (w 0xbc07280590e8d 0x1304720814301f6 0xcb45b880079142 0x228407980010bc6)) (q (w 0x628f8b631196 0xf8c3a38039003d 0x1d5c35f805701ea 0xae433f867d1126) (w 0x743c2800102c6 0x8c03e826104ca 0x232c45088b10ff2 0x628f8b63117a)))))))) (q (q (q (q (q (w 0x1c2c45080070a1d 0x224a003c07d00c6 0x3cc01481630572 0x40218747000e) (w 0x1e3458d8b630026 0x129c45088cb0a3e 0x161c002806f0bfe 0x8c03e800301aa)) (q (w 0x37341d087a48003 0x17fc46588bd1126 0x8c03e800101c6 0xc06a8587000a) (w 0xc9a000c0051182 0x1f52000c001000a 0x2ac463b80bb0106 0xeec03787cd02d6))) (q (q (w 0x34c02183f68007 0xc01182690046 0x2ec07440038a3e 0xc0b58ab118ee) (w 0x407f851f0776 0x2001c0010f9a 0x232a002c00301b2 0x1e450889308de)) (q (w 0x24ec2218bb91291 0x35400381430dfe 0x1e2ff8893076e 0x1214318809f0835) (w 0x2c6c003843f0502 0xc28f83b701a6 0x3400080050b12 0xe39789b48003)))) (q (q (q (w 0x160b9807f1369 0x1c416a89530135 0x2540b982cd03b6 0x16002806b01b6) (w 0x142c0b9803100f1 0x14004800b03de 0xa002c0010046 0xe01a802b006e)) (q (w 0x160068001000a 0x152003c0010322 0x1e3405e87e71336 0x2fc04a80bb1466) (w 0x1c042801100d6 0x147c000802302e6 0x1bc0008003000a 0xe40487ba8003))) (q (q (w 0x40b180f30209 0x407e802300fa 0x5c2b28aa6800b 0x1e00080230bf6) (w 0x16d2004c849002d 0x19f437f851301aa 0x684005c83f000a 0xb540ed80a88023)) (q (w 0x8c13488fb04a2 0x400440138002 0x1afc00880130013 0x1f4341867d0d46) (w 0x407e8023000a 0x3543e140118342 0x19c01188ef0006 0x1ec40d0800101fa))))) (q (q (q (w 0x2b7c2da40038022 0x402f883f0a26 0x684002867d0dfe 0x7600080908023) (w 0x1afc0098091002d 0x1434186a30cfa 0x407e802300fa 0x48a008c0110342)) (q (w 0x407e800705aa 0x408a87bb0122 0x68400180110f62 0x1e0f280868007) (w 0x1ec080801b184e 0x702008c0010046 0x118c1ba80f50d12 0x402f80230146))) (w 0x3f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,8265069193210631536792),(2,157243182153759),(3,1384562),(4,16980131952),(5,626465367325233200586197041183),(6,33),(8,1139534413803552832),(9,96725208276351309024854030),(11,16107061360),(13,16980091061),(14,1974466),(15,8302021234750410604678),(17,1589294),(26,10671579275),(27,10671579283),(35,76171551124775457130889330),(47,2056306),(51,1466482),(55,193),(61,16980385965),(67,1359986),(82,16376414322),(96,1106034),(98,124805107114118),(102,873801692340076658),(103,1125997773713391663),(106,2072817),(126,933966),(128,103365636669487),(130,1261682),(135,9597673586),(136,10671448178),(138,16912449650),(194,626465971271593633750669525106),(314,109412398870107956041179215),(326,8855364983771751915550),(332,309521583996838996413585424416),(567,1585335794821455904),(638,76171551124775457265172594),(683,36574175444396339576037408),(717,1126034057664290930),(825,120408469987442),(830,3383583),(849,3481903),(937,9297861651115192885309),(945,76171551124775457600716914),(1117,12147957874),(1162,1135043461982617785),(1213,106662426919046),(1242,9799024774),(1279,3416427),(1377,2048207),(1391,2048241),(1465,37783396411922745173442592),(1518,16711565465),(1553,810742502202261534),(1599,9298140884736309698590),(1782,124805778129034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575318 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x15ac28d8213008d 0xf6402f857104ea 0x8456f88468043 0x1234060801f107a) (w 0x17c4228011022a 0xc00080fd00ce 0x34002867f13fe 0x1afc00940118f62)) (q (w 0x1f4341867d0d46 0x407e8023000a 0x6c0038c228027 0x5c009807b0202) (w 0x8c0068001003a 0x3040668788800f 0xa6400dc31b0666 0x4542b8848d0f8e))) (q (q (w 0x9a400987c1000e 0x3400e80170022 0xe00180010046 0xdc6f682010309) (w 0x4440678087059a 0x19c001805f0046 0x18443b140078002 0xb3401b8ded014a)) (q (w 0x8c08880cf010e 0x1c000806700be 0x17c56140038006 0xe03780010006) (w 0x1e000806717ba 0x407e840d0015 0x2c00980088017 0x19c33980868013)))) (q (q (q (w 0x11bc41e400b8002 0x1d4c4da4011907e 0x7bc062859b06d2 0x41424482d5122a) (w 0x22ec16684fd010e 0x4033800300be 0x45400580070022 0x19f435f86ff0012)) (q (w 0x155a002c001000a 0x1f1c06a87c3051a 0x8c00080fd081a 0x31fc00d8b728013) (w 0x1f1c0058009022a 0x143d887bb000e 0xa002c00d0002 0x5c2002c005091e))) (q (q (w 0xdc4bd810f01da 0x19c08282cd006a 0x1bc0018001000a 0x2001c00f0003) (w 0x640004005802a 0x400189b48003 0xa 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h61 h72 h75 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4018,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59)⟩,⟨⟨(R u72 Z329 72),Z4111,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u72 Z1222 72),(R u108 (R u107 Z2198 107) 108),Z3463⟩,⟨Z630,Z1455,Z2378,Z3759⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R Z2801 u117 117),Z3936⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R Z2010 u111 111),(R u127 Z3166 127)⟩,⟨⟨(R u72 Z388 72),Z4139,(R u72 Z388 72),(R u72 Z388 72)⟩,(R u91 Z1274 91),(R u108 Z2269 108),Z3538⟩,⟨Z654,Z1503,Z2541,Z3803⟩,⟨Z815,(R u98 Z1737 98),Z2904,Z3957⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4071,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1113 82),(R u72 Z2046 72),(R Z3226 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),Z2329,Z3615⟩,⟨Z694,Z1533,(R (R u115 Z2641 115) u123 123),Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2943,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4093 u117 117),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1184,Z2096,Z3339⟩,⟨(R (R Z536 u27 27) u43 43),(R Z1418 u27 27),Z2358,Z3680⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2699,Z3881⟩,⟨(R u115 Z950 115),Z1880,Z2971,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R u59 Z3080 59)⟩,⟨⟨(R u72 Z333 72),Z4125,(R u72 Z333 72),(R u72 Z333 72)⟩,Z1226,(R u108 (R u107 Z2253 107) 108),Z3488⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2435,Z3763⟩,⟨Z796,(R u98 (R u65 Z1694 65) 98),(R u127 Z2840 127),Z3940⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1074 u117 117),Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u72 Z401 72),Z4145,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3553⟩,⟨Z659,Z1510,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z819,(R u98 (R Z1745 u66 66) 98),(R Z2910 u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R u72 Z2053 72),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1369 91),Z2333,Z3619⟩,⟨Z701,Z1538,(R (R u115 Z2646 115) u123 123),Z3856⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2948,Z3980⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4097,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1191,Z2109,Z3378⟩,⟨(R u108 Z606 108),(R u91 Z1425 91),Z2363,Z3688⟩,⟨(R (R Z771 u75 75) u95 95),(R (R Z1629 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨(R u91 Z960 91),(R Z1899 u117 117),Z2989,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R (R Z1982 u47 47) u55 55),(R u108 Z3113 108)⟩,⟨⟨Z341,Z4130,Z341,Z341⟩,Z1235,(R u108 (R u107 Z2257 107) 108),Z3495⟩,⟨Z645,(R Z1494 u95 95),(R (R Z2459 u47 47) u64 64),Z3771⟩,⟨Z807,(R u34 Z1716 34),(R u127 Z2852 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2028,Z3210⟩,⟨⟨(R u72 Z405 72),Z4149,(R u72 Z405 72),(R u72 Z405 72)⟩,(R u18 Z1299 18),Z2308,Z3589⟩,⟨Z665,Z1515,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z826,(R u107 Z1777 107),(R u59 Z2915 59),Z3966⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u72 Z2057 72),Z3321⟩,⟨(R Z483 u2 2),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2341,Z3635⟩,⟨Z718,Z1542,(R Z2670 u51 51),Z3866⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),Z2958,Z3986⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,(R u72 Z1211 72),(R u34 Z2125 34),Z3439⟩,⟨(R Z612 u75 75),(R u91 Z1429 91),Z2368,Z3706⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1649,Z2755,Z3926⟩,⟨Z970,Z1905,Z2998,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R Z2005 u111 111),(R u127 Z3153 127)⟩,⟨⟨Z345,Z4134,Z345,Z345⟩,(R u91 Z1264 91),(R u108 Z2262 108),Z3505⟩,⟨Z650,(R Z1499 u95 95),(R (R Z2485 u111 111) u128 128),Z3794⟩,⟨(R u72 Z811 72),(R u98 Z1731 98),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4066,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1103 82),Z2042,Z3222⟩,⟨⟨(R u1 Z421 1),(R Z4158 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R Z2324 u111 111),Z3596⟩,⟨Z669,Z1528,(R u115 Z2632 115),Z3831⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1790 107),(R u59 Z2926 59),Z3971⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4086,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1179 u95 95),(R Z2088 u43 43),Z3328⟩,⟨(R Z509 u66 66),Z1407,Z2345,Z3649⟩,⟨Z722,Z1548,(R u115 Z2680 115),Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,(R Z2962 u123 123),Z3992⟩⟩,⟨⟨⟨Z318,Z4106,Z318,Z318⟩,Z1215,(R u108 (R u98 Z2154 98) 108),Z3452⟩,⟨Z622,Z1437,Z2374,Z3739⟩,⟨Z780,(R (R Z1657 u95 95) u128 128),Z2793,Z3931⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3015,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),(R u98 Z1944 98),Z3071⟩,⟨⟨(R u72 Z330 72),Z4112,(R u72 Z330 72),(R u72 Z330 72)⟩,Z1223,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3464⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),Z2379,Z3760⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),(R Z2802 u117 117),Z3937⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,Z2011,(R Z3175 u117 117)⟩,⟨⟨(R u72 Z395 72),Z4140,(R u72 Z395 72),(R u72 Z395 72)⟩,(R u91 Z1277 91),(R u108 Z2275 108),Z3540⟩,⟨Z656,Z1504,(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z816,(R u98 Z1739 98),(R Z2906 u128 128),Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4072,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u72 Z2047 72),(R Z3227 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2330,Z3616⟩,⟨Z695,Z1534,(R (R u115 Z2642 115) u123 123),Z3850⟩,⟨(R u18 Z887 18),(R u34 Z1803 34),Z2945,Z3977⟩⟩,⟨⟨⟨Z281,(R Z4094 u117 117),Z281,Z281⟩,Z1186,(R u107 Z2102 107),Z3341⟩,⟨Z565,(R u91 Z1421 91),Z2359,Z3682⟩,⟨(R (R Z748 u31 31) u47 47),Z1620,Z2710,Z3918⟩,⟨(R u91 Z951 91),Z1882,Z2972,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z1955,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u72 Z334 72),Z4126,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u72 Z1227 72),(R u108 (R u107 Z2254 107) 108),Z3489⟩,⟨Z637,Z1479,Z2450,Z3764⟩,⟨Z804,(R u98 (R u65 Z1695 65) 98),(R u127 Z2841 127),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,Z2017,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u72 Z402 72),Z4146,(R u72 Z402 72),(R u72 Z402 72)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z660,Z1512,(R u98 (R u82 Z2577 82) 98),Z3814⟩,⟨(R u72 Z820 72),Z1746,(R Z2911 u128 128),Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2054,Z3317⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2336,Z3620⟩,⟨Z707,Z1539,Z2647,Z3857⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2955,Z3981⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4098,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1197,Z2115,Z3418⟩,⟨(R u108 Z607 108),(R u91 Z1426 91),Z2364,Z3697⟩,⟨(R (R Z772 u75 75) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u115 (R u91 Z961 91) 115),(R Z1901 u117 117),Z2992,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4029 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R (R Z1983 u47 47) u55 55),(R u108 Z3117 108)⟩,⟨⟨Z342,Z4131,Z342,Z342⟩,Z1254,(R u108 (R u107 Z2258 107) 108),Z3496⟩,⟨Z646,(R Z1495 u95 95),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3773⟩,⟨(R u72 Z808 72),(R u34 Z1720 34),Z2859,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2039,Z3211⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u18 Z1303 18),Z2309,Z3591⟩,⟨Z666,Z1516,(R u115 Z2623 115),Z3827⟩,⟨(R u18 (R u1 Z833 1) 18),(R u115 Z1778 115),(R u59 Z2916 59),Z3967⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),Z2058,Z3323⟩,⟨Z486,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2342,Z3639⟩,⟨Z719,Z1545,(R Z2671 u51 51),Z3868⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z1839 98) 108),(R Z2959 u123 123),Z3987⟩⟩,⟨⟨⟨Z314,Z4102,Z314,Z314⟩,Z1212,(R u108 (R u98 Z2145 98) 108),Z3445⟩,⟨Z618,(R u91 Z1430 91),Z2369,Z3733⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2762,Z3927⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3003,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4033,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1039,(R Z2006 u111 111),(R u127 Z3154 127)⟩,⟨⟨Z346,(R Z4136 u117 117),Z346,Z346⟩,(R u91 Z1265 91),(R u108 Z2265 108),Z3506⟩,⟨Z651,Z1500,Z2488,Z3799⟩,⟨(R u72 Z812 72),(R u98 Z1732 98),(R (R Z2883 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4067,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1107 82),Z2043,Z3223⟩,⟨⟨(R u1 Z423 1),(R Z4159 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R Z2325 u111 111),Z3602⟩,⟨Z670,Z1529,(R u115 Z2633 115),Z3832⟩,⟨(R u82 (R u65 Z859 65) 82),(R u115 Z1791 115),(R u59 Z2927 59),Z3972⟩⟩,⟨⟨⟨Z244,Z4088,Z244,Z244⟩,(R Z1180 u95 95),(R u107 Z2091 107),Z3331⟩,⟨(R Z511 u66 66),Z1411,Z2348,Z3651⟩,⟨Z723,Z1551,(R u115 Z2681 115),Z3877⟩,⟨Z917,Z1868,(R Z2964 u123 123),Z3993⟩⟩,⟨⟨⟨Z319,Z4107,Z319,Z319⟩,(R u72 Z1216 72),(R u108 (R u98 Z2157 98) 108),Z3458⟩,⟨Z624,Z1438,Z2375,Z3741⟩,⟨Z781,Z1659,Z2794,Z3932⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3016,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4020,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R u59 Z3073 59)⟩,⟨⟨(R u72 Z331 72),Z4113,(R u72 Z331 72),(R u72 Z331 72)⟩,(R u72 Z1224 72),(R u108 (R u107 Z2250 107) 108),Z3465⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2380,Z3761⟩,⟨Z790,(R u98 (R u65 Z1689 65) 98),(R Z2804 u117 117),Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2013,Z3177⟩,⟨⟨(R u72 Z399 72),(R Z4143 u117 117),(R u72 Z399 72),(R u72 Z399 72)⟩,Z1280,Z2276,Z3542⟩,⟨Z657,Z1507,(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨(R u72 Z817 72),(R u98 Z1740 98),(R Z2907 u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4074 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),Z2051,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),Z2331,Z3617⟩,⟨Z697,Z1535,(R (R u115 Z2644 115) u123 123),Z3852⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2946,Z3978⟩⟩,⟨⟨⟨Z282,Z4095,Z282,Z282⟩,Z1187,(R u107 Z2103 107),Z3351⟩,⟨(R Z591 u44 44),(R u91 Z1423 91),Z2361,Z3684⟩,⟨(R (R Z749 u31 31) u47 47),Z1623,Z2719,Z3919⟩,⟨(R u115 (R u91 Z952 91) 115),Z1887,Z2977,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),Z1958,(R u108 Z3111 108)⟩,⟨⟨(R u72 Z335 72),(R Z4128 u117 117),(R u72 Z335 72),(R u72 Z335 72)⟩,(R u72 Z1228 72),(R u108 (R u107 Z2255 107) 108),Z3491⟩,⟨Z638,Z1482,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3765⟩,⟨(R u72 Z805 72),(R u34 Z1714 34),(R u127 (R u115 Z2849 115) 127),Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4060 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u72 Z403 72),Z4147,(R u72 Z403 72),(R u72 Z403 72)⟩,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3561⟩,⟨Z663,Z1513,(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u72 Z821 72),Z1753,Z2912,Z3963⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u72 Z2055 72),Z3318⟩,⟨(R Z455 u75 75),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2338,Z3632⟩,⟨Z709,Z1540,Z2664,Z3860⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1836 98) 108),Z2956,Z3982⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4099,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1200,Z2117,Z3427⟩,⟨(R u108 Z610 108),(R u91 Z1427 91),Z2365,Z3703⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u115 Z962 115),(R Z1903 u117 117),Z2995,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,(R Z1259 u27 27),(R u108 (R u107 Z2259 107) 108),Z3498⟩,⟨Z647,(R Z1496 u95 95),(R u108 Z2472 108),Z3774⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),Z2871,Z3948⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4064,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u18 Z1094 18),Z2040,Z3212⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),Z2319,Z3594⟩,⟨Z667,Z1525,(R u115 Z2627 115),Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),(R u115 (R u107 Z1780 107) 115),Z2921,Z3968⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2064,Z3325⟩,⟨Z497,Z1394,Z2343,Z3641⟩,⟨Z720,Z1546,(R u115 Z2678 115),Z3873⟩,⟨(R u82 Z912 82),(R u108 (R u98 Z1840 98) 108),(R Z2960 u123 123),Z3988⟩⟩,⟨⟨⟨Z315,Z4104,Z315,Z315⟩,Z1213,(R u98 Z2148 98),Z3446⟩,⟨Z620,Z1432,Z2370,Z3735⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),Z2778,Z3928⟩,⟨(R u18 Z972 18),(R u34 Z1924 34),Z3004,Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1043,(R Z2008 u111 111),(R u127 Z3162 127)⟩,⟨⟨Z352,Z4137,Z352,Z352⟩,Z1268,(R u108 Z2266 108),Z3521⟩,⟨Z652,Z1501,(R Z2512 u51 51),Z3800⟩,⟨Z813,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4069,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R u72 Z2044 72),(R Z3224 u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4160 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R Z2326 u111 111),Z3613⟩,⟨Z671,Z1530,(R u115 Z2636 115),Z3847⟩,⟨(R u82 (R u65 Z862 65) 82),(R u115 (R u107 Z1792 107) 115),(R u59 Z2928 59),Z3973⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4089,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R Z1181 u95 95),(R u107 Z2093 107),Z3335⟩,⟨Z513,Z1412,Z2356,Z3661⟩,⟨Z724,Z1552,(R u115 Z2682 115),Z3878⟩,⟨(R (R Z941 u27 27) u51 51),Z1874,Z2965,Z3994⟩⟩,⟨⟨⟨Z320,(R Z4109 u117 117),Z320,Z320⟩,Z1217,(R u108 (R u98 Z2158 98) 108),Z3460⟩,⟨Z625,Z1446,Z2376,Z3756⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2795,Z3933⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3017,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4021,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1949 98),(R u59 Z3075 59)⟩,⟨⟨(R u72 Z332 72),Z4124,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u72 Z1225 72),(R u108 (R u107 Z2252 107) 108),Z3467⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2381,Z3762⟩,⟨Z793,(R u98 (R u65 Z1692 65) 98),(R u127 (R u115 Z2837 115) 127),Z3939⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u117 117),Z2014,Z3197⟩,⟨⟨(R u72 Z400 72),(R Z4144 u117 117),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨Z658,Z1509,(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨(R u72 Z818 72),(R u98 Z1742 98),(R Z2909 u128 128),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4075,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R u72 Z2052 72),(R u127 Z3254 127)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),Z2332,Z3618⟩,⟨Z700,Z1536,(R (R u115 Z2645 115) u123 123),Z3854⟩,⟨(R u18 Z891 18),(R u108 (R u98 Z1827 98) 108),Z2947,Z3979⟩⟩,⟨⟨⟨Z283,Z4096,Z283,Z283⟩,Z1189,(R u107 Z2106 107),Z3375⟩,⟨(R u108 Z604 108),(R u91 Z1424 91),Z2362,Z3686⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u115 Z953 115),Z1893,Z2978,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1011 82),(R (R Z1979 u47 47) u55 55),Z3112⟩,⟨⟨Z340,Z4129,Z340,Z340⟩,Z1230,(R u108 (R u107 Z2256 107) 108),Z3493⟩,⟨Z643,Z1493,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3767⟩,⟨Z806,(R u34 Z1715 34),(R u127 (R u115 Z2850 115) 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2025,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u72 Z404 72),Z4148,(R u72 Z404 72),(R u72 Z404 72)⟩,(R u18 Z1297 18),Z2307,Z3582⟩,⟨Z664,Z1514,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u72 Z823 72),(R (R Z1770 u43 43) u51 51),(R u59 Z2914 59),Z3965⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4079,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u72 Z2056 72),Z3319⟩,⟨Z460,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2339,Z3633⟩,⟨Z713,Z1541,Z2665,Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2957,Z3985⟩⟩,⟨⟨⟨Z293,Z4100,Z293,Z293⟩,Z1210,(R u34 Z2122 34),Z3428⟩,⟨(R u108 Z611 108),(R u91 Z1428 91),Z2367,Z3704⟩,⟨(R (R Z774 u95 95) u111 111),Z1643,Z2753,Z3925⟩,⟨(R u115 (R u91 Z963 91) 115),(R Z1904 u117 117),Z2997,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,Z1997,(R u127 Z3151 127)⟩,⟨⟨Z344,Z4133,Z344,Z344⟩,(R u91 Z1262 91),(R u108 Z2261 108),Z3500⟩,⟨Z648,(R Z1497 u95 95),(R u108 Z2474 108),Z3793⟩,⟨Z810,(R u98 Z1730 98),(R (R Z2880 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4065,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u18 Z1095 18),(R u72 Z2041 72),Z3221⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R Z2323 u111 111),Z3595⟩,⟨Z668,Z1527,(R u115 Z2630 115),Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u115 (R u107 Z1789 107) 115),Z2922,Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4085,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1177 u95 95),Z2070,Z3327⟩,⟨Z498,Z1406,Z2344,Z3644⟩,⟨Z721,Z1547,(R u115 Z2679 115),Z3874⟩,⟨(R u82 Z914 82),Z1852,(R Z2961 u123 123),Z3991⟩⟩,⟨⟨⟨Z317,Z4105,Z317,Z317⟩,(R u72 Z1214 72),(R u98 Z2151 98),Z3447⟩,⟨Z621,Z1433,Z2371,Z3738⟩,⟨Z778,(R (R Z1656 u95 95) u128 128),Z2779,Z3930⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3013,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,(R Z2009 u111 111),(R u127 Z3163 127)⟩,⟨⟨(R u72 Z387 72),Z4138,(R u72 Z387 72),(R u72 Z387 72)⟩,(R u91 Z1273 91),(R u108 Z2267 108),Z3536⟩,⟨Z653,Z1502,(R Z2539 u117 117),Z3801⟩,⟨(R u72 Z814 72),(R u98 Z1736 98),Z2901,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,(R u82 Z1109 82),Z2045,(R Z3225 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4161 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R Z2328 u111 111),Z3614⟩,⟨Z687,Z1532,(R u115 Z2639 115),Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2932,Z3974⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4090,(R u72 Z275 72),(R u72 Z275 72)⟩,Z1182,(R u107 Z2094 107),Z3337⟩,⟨Z517,Z1413,Z2357,Z3665⟩,⟨Z735,Z1606,Z2691,Z3879⟩,⟨(R u91 Z948 91),Z1875,Z2966,Z3997⟩⟩,⟨⟨⟨(R u72 Z328 72),Z4110,(R u72 Z328 72),(R u72 Z328 72)⟩,(R u72 Z1218 72),(R u98 Z2160 98),Z3462⟩,⟨Z628,Z1447,Z2377,Z3758⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2799,(R Z3935 u117 117)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u63 (R u59 Z3019 59) 63),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
