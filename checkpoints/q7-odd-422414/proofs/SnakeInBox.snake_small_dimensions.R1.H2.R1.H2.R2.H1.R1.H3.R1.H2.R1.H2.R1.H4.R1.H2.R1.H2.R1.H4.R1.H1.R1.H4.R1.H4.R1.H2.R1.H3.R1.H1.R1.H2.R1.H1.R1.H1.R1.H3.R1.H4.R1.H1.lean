import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113261375242286) (lf 155659) (lf 155659)) (lf 3288703019) (lf 113813011087502) (lf 68727329366109)) (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 102266796671155) (lf 16711950553) (lf 3457327)) (node (lf 85837127663781805736280076) (lf 11584825526706189451290) (lf 1843297) (lf 3359079)) (node (lf 417827) (lf 5973286983) (lf 129758144512202) (lf 138548129792016))) (node (node (node (lf 13490069641) (lf 15369420854) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 123709085573265) (lf 2072825)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 12765570287405265141786) (lf 3506491)) (node (lf 17044242358287) (lf 68723570860085) (lf 63229100089443) (lf 3285391)) (node (lf 56628540153895) (lf 58829979639883) (lf 1135037413930598604) (lf 16644243480))) (node (node (node (lf 112161730035853) (lf 138550948364346) (lf 112161730035853) (lf 112161730035853)) (lf 3288719405) (lf 6241820755) (lf 3514795)) (node (lf 119309428007063) (lf 101167352135830) (lf 68725987057749) (lf 3162439)) (node (lf 18144022470673) (lf 175925887434800) (lf 2007269) (lf 3342709)) (node (lf 7046766631) (lf 5436448843) (lf 1666395641519685682) (lf 16644276252))) (node (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 97318323159184) (lf 14564352151) (lf 3490079)) (node (lf 50031738740763) (lf 136901614280857) (lf 123709890863261) (lf 3359067)) (node (lf 6509830169) (lf 125358554317000) (lf 7047274537) (lf 3539327)) (node (lf 58827831877675) (lf 1695823) (lf 136905641320629) (lf 138549069316126)))) (node (node (node (node (lf 1237129) (lf 15369355310) (lf 1237129) (lf 1237129)) (lf 4094042157) (lf 53331750412361) (lf 1711436585663037532)) (node (node (lf 3422773267) (lf 15436914790) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 16711884953) (lf 3277107)) (node (lf 121506572230797) (lf 103916399583387) (lf 12986944728738600517664) (lf 3539303)) (node (lf 368681) (lf 7047159881) (lf 129207784521898) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 16644489270) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 1728595) (lf 3162371)) (node (node (lf 100615985504407) (lf 16644980850) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 120410684874907) (lf 3350935)) (node (lf 10551960966121102950414) (lf 8389107757) (lf 133606435250403) (lf 3482023)) (node (lf 100617059377319) (lf 99739700883462732043010058) (lf 7315726385) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 827459) (lf 43432789811215) (lf 43432789811215)) (lf 3288719377) (lf 7852499029) (lf 3211535)) (node (lf 7969822190145161576596) (lf 1515577) (lf 68725987057693) (lf 3195211)) (node (lf 2214846489) (lf 1441184869865881632) (lf 1612345848116068390) (lf 3219847)) (node (lf 11879653543) (lf 7315628109) (lf 133605898215603) (lf 100066161770526))) (node (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 63225878454323) (lf 118761350283414) (lf 3227941)) (node (lf 85232590957988797898440714) (lf 1116994424628740248) (lf 9298167940976811344076) (lf 3539291)) (node (lf 123705863954589) (lf 1468229558448218178) (lf 1049465172316979368) (lf 95667175669776)) (node (lf 58827831861259) (lf 52232104534031) (lf 9298262528114529304756) (lf 13825064995)))) (node (node (node (node (lf 1368207) (lf 16644423726) (lf 1368207) (lf 1368207)) (lf 12684992683) (lf 5436465169) (lf 16980549869)) (node (node (lf 29138736029715) (lf 16242221170) (lf 29138736029715) (lf 29138736029715)) (lf 7852236853) (lf 9150593986187708924056) (lf 3424567)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 15101305041) (lf 3342697)) (node (lf 1876137) (lf 14564335817) (lf 7315742765) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3227907)) (node (lf 12282175639) (lf 30239992635415) (lf 990912328639266970) (lf 3506497)) (node (lf 87421577519247) (lf 139100906021045) (lf 1876069) (lf 3391859)) (node (lf 127005875314855) (lf 129206509478091) (lf 202317388120112) (lf 113260167282716))) (node (node (node (lf 43433863667727) (lf 16241279043) (lf 43433863667727) (lf 43433863667727)) (lf 3288670225) (lf 16443416787) (lf 3211543)) (node (lf 1269787) (lf 3825639449) (lf 123709890977997) (lf 3408207)) (node (lf 6509830175) (lf 811075) (lf 127008828350631) (lf 3473789)) (node (lf 11879653513) (lf 13758980237) (lf 133605831098546) (lf 119857371365406))) (node (node (node (lf 114910844559497) (lf 128657491050586) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 1777753) (lf 3162407)) (node (lf 120409073901723) (lf 33539064487979) (lf 9298154428528259072156) (lf 3375457)) (node (lf 88521223381137) (lf 15503794375) (lf 58830516477995) (lf 113259361976336)) (node (lf 102816082665643) (lf 12322848423588720590862) (lf 136905641238745) (lf 15435874339)))) (node (node (node (node (lf 1630375) (lf 113261912113206) (lf 1630375) (lf 1630375)) (lf 11879686285) (lf 123709085573325) (lf 16980353213)) (node (node (lf 116560313385109) (lf 16913309820) (lf 116560313385109) (lf 116560313385109)) (lf 16443154611) (lf 12765570287955625001034) (lf 3359035)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 15101272225) (lf 3506539)) (node (lf 125356406571176) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 16309248211) (lf 3350935)) (node (lf 1499287) (lf 1396146124410372118) (lf 53332555817037) (lf 3195205)) (node (lf 87971601760398) (lf 1135011022429913260) (lf 958565) (lf 3539315)) (node (lf 15503581351) (lf 128656686547147) (lf 64329148555315) (lf 15369207836))) (node (node (node (lf 11745239183) (lf 123159127523406) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 16443482325) (lf 3359007)) (node (lf 32437673615379) (lf 136901614297269) (lf 139103053766861) (lf 3162451)) (node (lf 2214830097) (lf 1745097) (lf 127558852591782) (lf 3408255)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 13724904574675183108148) (lf 126454441230366))) (node (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619602099) (lf 15101272277) (lf 3326251)) (node (lf 119859250970779) (lf 11584825526706189451290) (lf 6510338079) (lf 3514795)) (node (lf 1008894837821505688) (lf 15503843527) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 102266259734699) (lf 114363102478534) (lf 16711884985) (lf 16912449571))))) (node (node (node (node (node (lf 548875) (lf 119858445107246) (lf 548875) (lf 548875)) (lf 4094009387) (lf 1712209) (lf 68727329366077)) (node (node (lf 1812127763) (lf 16644833376) (lf 1812127763) (lf 1812127763)) (lf 133053122248883) (lf 15101272217) (lf 3506479)) (node (lf 121506840682651) (lf 1414162721943142426) (lf 53332555800657) (lf 3408231)) (node (lf 811043) (lf 7047028807) (lf 129758144512170) (lf 85772107743256))) (node (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 123709085556881) (lf 2072801)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 121510733439179) (lf 3522875)) (node (lf 10551681742394114621454) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 56628540203047) (lf 50033081278475) (lf 1135037413930598572) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 7852433491) (lf 3547567)) (node (lf 119309428072601) (lf 828762948696850582) (lf 53332555767837) (lf 3211591)) (node (lf 2214846493) (lf 175925887434784) (lf 1892455) (lf 3252619)) (node (lf 3825606697) (lf 6241755211) (lf 1666395090623021106) (lf 138548935098396))) (node (node (node (lf 11745353871) (lf 133054732320846) (lf 11745353871) (lf 11745353871)) (lf 1466419) (lf 14564253847) (lf 3522847)) (node (lf 50031738707987) (lf 136901614182553) (lf 139103322218653) (lf 3391835)) (node (lf 6509830161) (lf 1630279) (lf 13282128667113555558440) (lf 83572547584016)) (node (lf 32438747488267) (lf 44535523139655) (lf 139104664576213) (lf 11677319203)))) (node (node (node (node (lf 1368201) (lf 126455514972206) (lf 1368201) (lf 1368201)) (lf 7315267629) (lf 5436465225) (lf 1711436585663037500)) (node (node (lf 5570256915) (lf 15704342629) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 123709622493337) (lf 3309875)) (node (lf 121508719730843) (lf 102816351084699) (lf 12986944728738600452128) (lf 3178857)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 63228026200147) (lf 3187075)) (node (node (lf 10671562903) (lf 138554706460786) (lf 10671562903) (lf 10671562903)) (lf 31339772796967) (lf 120960977617098) (lf 3375425)) (node (lf 88521357615255) (lf 8389107741) (lf 128658297356515) (lf 3506545)) (node (lf 11745435815) (lf 99740291179273090748661770) (lf 7315529777) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 1876035) (lf 43433863553039) (lf 43433863553039)) (lf 401455) (lf 6241820693) (lf 3244303)) (node (lf 7969822186296669536392) (lf 3825655861) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 53328528793625) (lf 581699) (lf 1612345298024710182) (lf 3375485)) (node (lf 12416524455) (lf 14027432139) (lf 134156727894226) (lf 102265185058846))) (node (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 14497235094) (lf 3260709)) (node (lf 102815008792731) (lf 1116994424628641944) (lf 8265136760400524181660) (lf 3244381)) (node (lf 88521357598865) (lf 13893181639) (lf 1117020815994978472) (lf 100065222246416)) (node (lf 90067113590792198824411146) (lf 52232104501263) (lf 9298276040562678857908) (lf 14630469667)))) (node (node (node (node (lf 1630351) (lf 138550143057966) (lf 1630351) (lf 1630351)) (lf 11611234445) (lf 6510223437) (lf 16980549853)) (node (node (lf 10182981059645284720658) (lf 2031717) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622771) (lf 1794139) (lf 3473719)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 15101304993) (lf 3359083)) (node (lf 1482925) (lf 15638077641) (lf 68726792478765) (lf 119856968712216))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 14698586323) (lf 3260675)) (node (lf 12282224791) (lf 1396146674501828646) (lf 120410617757850) (lf 3522881)) (node (lf 720663361889681550) (lf 103916399599773) (lf 827491) (lf 3424627)) (node (lf 15503532199) (lf 129207314784459) (lf 202317387923504) (lf 119857237147676))) (node (node (node (lf 9961593097067841052682) (lf 2031683) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 401449) (lf 14295916693) (lf 3244315)) (node (lf 32437673631771) (lf 3825541145) (lf 123709890977949) (lf 3457359)) (node (lf 18143888220177) (lf 630857) (lf 127558852821190) (lf 3539325)) (node (lf 15637815465) (lf 14832771277) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 114910844690577) (lf 133055537627226) (lf 114910844690577) (lf 114910844690577)) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3162411)) (node (lf 102265185861787) (lf 33539064487963) (lf 9298167940976408625308) (lf 3408225)) (node (lf 123705863938201) (lf 1646791) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 129204361732267) (lf 12322848423038629232654) (lf 136905641107641) (lf 15704342563)))) (node (node (node (node (lf 891803995751956616) (lf 119858981978166) (lf 891803995751956616) (lf 891803995751956616)) (lf 15906250925) (lf 114912858316945) (lf 139104664395965)) (node (node (lf 116560313417877) (lf 128658296356966) (lf 116560313417877) (lf 116560313417877)) (lf 12685090997) (lf 104575551798932480008470554) (lf 3391803)) (node (lf 8117414157133615890572) (lf 4094124077) (lf 15101206689) (lf 3539307)) (node (lf 1368103) (lf 1663051) (lf 139104127639757) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 133055538430163) (lf 3416479)) (node (lf 1253401) (lf 101717107957927) (lf 68725987057755) (lf 3227973)) (node (lf 87421510402190) (lf 1135011022027194524) (lf 1876195) (lf 3178869)) (node (lf 15503646887) (lf 128657491853515) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 13892722831) (lf 13825253454) (lf 13892722831) (lf 13892722831)) (lf 97318457409704) (lf 14832803989) (lf 3408159)) (node (lf 50029859659795) (lf 101717107875993) (lf 121510733389981) (lf 3277139)) (node (lf 6509830173) (lf 1876169) (lf 127008761233574) (lf 3441023)) (node (lf 1400875) (lf 14832738445) (lf 13724936101521842143284) (lf 128653464518686))) (node (node (node (lf 7674638256168252850316) (lf 15369764960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945179827) (lf 16711885013) (lf 3359023)) (node (lf 1286173) (lf 1414163272303001642) (lf 6376087631) (lf 3539297)) (node (lf 1008894837687255184) (lf 1892551) (lf 130307900334251) (lf 128652524994576)) (node (lf 128654538801323) (lf 936862535504150670) (lf 136904835801273) (lf 100067235512366))))) (node (node (node (node (node (lf 1161964990027153418) (lf 123156980039726) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3020251149) (lf 53331750412365) (lf 68727329235005)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 133053390684339) (lf 16711885001) (lf 3522863)) (node (lf 86322065875085) (lf 103916399648939) (lf 53332555735073) (lf 3424615)) (node (lf 368675) (lf 5973352521) (lf 129758144315562) (lf 86871619387416))) (node (node (node (lf 13490135177) (lf 128655075131446) (lf 13490135177) (lf 13490135177)) (lf 26941189349391) (lf 123709085524113) (lf 2040033)) (node (node (lf 1252030384833749010) (lf 16644915306) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 16443154581) (lf 121510733439131) (lf 3309885)) (node (lf 10551960966121102983190) (lf 8389107765) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 10847144907794660253730) (lf 58829174300683) (lf 1067481769849749676) (lf 86871887822876))) (node (node (node (lf 17043571204107) (lf 14630469699) (lf 17043571204107) (lf 17043571204107)) (lf 3288719401) (lf 6241853525) (lf 3383707)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 68725987057741) (lf 3342663)) (node (lf 53328528793629) (lf 175925887369248) (lf 1612345848116297798) (lf 3449251)) (node (lf 7046832169) (lf 7315497035) (lf 134706483716307) (lf 10603487262))) (node (node (node (lf 13892837519) (lf 16644685902) (lf 13892837519) (lf 13892837519)) (lf 32439284441139) (lf 14161600663) (lf 3178789)) (node (lf 50031738707979) (lf 833265998702641304) (lf 139103053717661) (lf 3473755)) (node (lf 88521357631641) (lf 56630151028807) (lf 136904835915977) (lf 85771570872336)) (node (lf 58827831894059) (lf 52232104534087) (lf 139104664576181) (lf 12214255651)))) (node (node (node (node (lf 1630345) (lf 128654538260526) (lf 1630345) (lf 1630345)) (lf 7315365933) (lf 6510223439) (lf 1711436585662906428)) (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 136903762026649) (lf 3359031)) (node (lf 121508719763613) (lf 103366643826858) (lf 12986944728738332016672) (lf 3211625)) (node (lf 1417385) (lf 14564270279) (lf 8389501035) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 63228026183699) (lf 3195139)) (node (node (lf 12282175639) (lf 16913465468) (lf 12282175639) (lf 12282175639)) (lf 31339772796951) (lf 120960977617050) (lf 3408193)) (node (lf 88521357615247) (lf 95509714816837451367415836) (lf 133056343867619) (lf 3539313)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 7047094321) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 15435874371) (lf 25840603750411) (lf 25840603750411)) (lf 3288719377) (lf 14564368595) (lf 3424531)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 2214846481) (lf 614467) (lf 128108608643271) (lf 3391869)) (node (lf 15637749927) (lf 14832738507) (lf 134156727894194) (lf 10603749406))) (node (node (node (lf 114910844559501) (lf 15369715802) (lf 114910844559501) (lf 114910844559501)) (lf 63225878470707) (lf 14497136790) (lf 3309861)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 9298167940976811344028) (lf 3342685)) (node (lf 123705863954585) (lf 127007486189767) (lf 1925227) (lf 102264245534736)) (node (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 16712114393) (lf 15033172003)))) (node (node (node (node (lf 1368215) (lf 102266795671606) (lf 1368215) (lf 1368215)) (lf 15906218155) (lf 6510223433) (lf 16980549821)) (node (node (lf 99516339658901) (lf 2031845) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 51133398278219) (lf 3522871)) (node (lf 8117414157133615939732) (lf 102816283967642) (lf 15101272273) (lf 3391851)) (node (lf 1876141) (lf 15638143177) (lf 8389501005) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 12483076154) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 16309199059) (lf 3293443)) (node (lf 1302679) (lf 1396146674501828630) (lf 1810525) (lf 3547567)) (node (lf 87971601793174) (lf 139100906021037) (lf 860261) (lf 3473779)) (node (lf 12282355879) (lf 129207314800843) (lf 202317119488048) (lf 123155772080156))) (node (node (node (lf 9961593105863934074890) (lf 16912449603) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 401425) (lf 14832836821) (lf 3375389)) (node (lf 50029859676187) (lf 11511025036863824265240) (lf 139103053766869) (lf 3490127)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 127558852821158) (lf 3359103)) (node (lf 15637881001) (lf 15906513101) (lf 68727329415253) (lf 10604027934))) (node (node (node (lf 6493974569610265067656) (lf 16644784218) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3244331)) (node (lf 119857371906203) (lf 33539064422427) (lf 6510338139) (lf 3473761)) (node (lf 123705863938193) (lf 15503843527) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 129205167038635) (lf 114912858300615) (lf 16712016089) (lf 16241279011)))) (node (node (node (node (lf 10268844169) (lf 123157516910646) (lf 10268844169) (lf 10268844169)) (lf 12684992653) (lf 123709085573321) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 12765570287955625000986) (lf 3440955)) (node (lf 1302559) (lf 4094124061) (lf 1013430876934635680) (lf 3244397)) (node (lf 30239724216359) (lf 50033081294923) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 94568470151309) (lf 133053390143546) (lf 94568470151309) (lf 94568470151309)) (lf 96218677297294) (lf 1744981) (lf 3449251)) (node (lf 48932092846103) (lf 100617327796375) (lf 53332555816989) (lf 3293509)) (node (lf 1318945) (lf 4094107697) (lf 1908965) (lf 3277173)) (node (lf 3288670247) (lf 128657491869899) (lf 1666395641519816786) (lf 128653330300956))) (node (node (node (lf 96217938927759) (lf 15369617486) (lf 96217938927759) (lf 96217938927759)) (lf 97318457409680) (lf 9003002018649834406036) (lf 3440927)) (node (lf 32437673615371) (lf 136901614297257) (lf 139103053766813) (lf 3342675)) (node (lf 2214797329) (lf 1745101) (lf 1908841) (lf 3473791)) (node (lf 32438747504683) (lf 15906480269) (lf 139104933028083) (lf 133051511095326))) (node (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213615283) (lf 14564368537) (lf 3408175)) (node (lf 85835946946058649289785356) (lf 1414163272303001626) (lf 6376087583) (lf 3162467)) (node (lf 319523) (lf 1646665) (lf 130307900137643) (lf 133050571571216)) (node (lf 128655344107691) (lf 114363102478478) (lf 1121530463204868280) (lf 102266258800686))))) (node (node (node (node (node (lf 1171593) (lf 11677769774) (lf 1171593) (lf 1171593)) (lf 7315234859) (lf 5436465229) (lf 68726792364093)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 14564270233) (lf 3162419)) (node (lf 121506572230805) (lf 103916399648923) (lf 12986944728738600517712) (lf 3457383)) (node (lf 434211) (lf 7047094345) (lf 1062978719843958954) (lf 10200834072))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 26941189316623) (lf 1008921229187940496) (lf 16913465568)) (node (node (lf 10671562903) (lf 138554169589866) (lf 10671562903) (lf 10671562903)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3326269)) (node (lf 10551960966121102983182) (lf 4094009373) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 10847144912192706764834) (lf 58829979607051) (lf 1135037413527748780) (lf 10469269532))) (node (node (node (lf 25840603766799) (lf 15033172035) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 7852466261) (lf 3162383)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 53332555702301) (lf 3162443)) (node (lf 18144022437905) (lf 175925618933792) (lf 1612345848116297766) (lf 3187075)) (node (lf 7046897705) (lf 6241787981) (lf 134706483585203) (lf 95668115193886))) (node (node (node (lf 13892968591) (lf 138552290541646) (lf 13892968591) (lf 13892968591)) (lf 63225610018867) (lf 14497235142) (lf 3195173)) (node (lf 85231410240267290920763402) (lf 1116994424628740264) (lf 139103053652125) (lf 3490139)) (node (lf 88521357631633) (lf 1468216364308684866) (lf 136904835915945) (lf 86871082516496)) (node (lf 58827026554891) (lf 43435743043599) (lf 9150688575524852891828) (lf 12482723875)))) (node (node (node (node (lf 1237135) (lf 133052584837166) (lf 1237135) (lf 1237135)) (lf 11879686315) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 16241279077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852204085) (lf 123709622395033) (lf 3408183)) (node (lf 121506572181645) (lf 103366643826842) (lf 15101305049) (lf 3309929)) (node (lf 1482921) (lf 15638012103) (lf 7315742797) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 12470404363979179180050) (lf 3219847)) (node (lf 1253527) (lf 31339772698647) (lf 120960977551514) (lf 3473729)) (node (lf 88521357582479) (lf 103916399665309) (lf 133056612303075) (lf 3359091)) (node (lf 12282306727) (lf 120410416455883) (lf 202317388120144) (lf 10469531676))) (node (node (node (lf 43432789794827) (lf 15704342595) (lf 43432789794827) (lf 43432789794827)) (lf 401453) (lf 14832804051) (lf 3178773)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 123709890978005) (lf 3359055)) (node (lf 53328528793617) (lf 680003) (lf 128108608413863) (lf 3416479)) (node (lf 12416589993) (lf 15906480331) (lf 134156727763122) (lf 113260301500446))) (node (node (node (lf 97317584773257) (lf 126458467762266) (lf 97317584773257) (lf 97317584773257)) (lf 63225610002451) (lf 14094483606) (lf 3326245)) (node (lf 120409073885339) (lf 1531963) (lf 9298167940976811278492) (lf 3318163)) (node (lf 123705863954577) (lf 13893181639) (lf 59930564976683) (lf 9664225296)) (node (lf 90068884532266470469812234) (lf 12322848423588720623630) (lf 16712114361) (lf 1876003)))) (node (node (node (node (lf 1630359) (lf 12214362166) (lf 1630359) (lf 1630359)) (lf 12685025453) (lf 6510223377) (lf 16980484317)) (node (node (lf 117108525703317) (lf 16912449637) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 51133398212635) (lf 3211577)) (node (lf 8117414157133615939724) (lf 1548349) (lf 123709622460577) (lf 3457387)) (node (lf 1876149) (lf 15638012041) (lf 8389500973) (lf 10201374744))) (node (node (node (lf 42333143965709) (lf 15369453626) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688294) (lf 133605361361107) (lf 3326211)) (node (lf 12282224791) (lf 1396146674501730326) (lf 53332555817045) (lf 3178821)) (node (lf 87971601793166) (lf 139100906021021) (lf 893029) (lf 3506547)) (node (lf 127005875364007) (lf 119860593524939) (lf 1990771) (lf 10469810204))) (node (node (node (lf 10671497359) (lf 119860592590926) (lf 10671497359) (lf 10671497359)) (lf 97318524526737) (lf 16443449557) (lf 3522845)) (node (lf 50031738724379) (lf 101717107974297) (lf 121510733455517) (lf 3539279)) (node (lf 53328528777241) (lf 1679561) (lf 1044962122311188646) (lf 3383707)) (node (lf 15637749897) (lf 14027432077) (lf 68727329415221) (lf 15369224222))) (node (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 1549287205720621080) (lf 3309867)) (node (lf 119859250954395) (lf 32439015923739) (lf 6510338127) (lf 3490145)) (node (lf 123705863905425) (lf 1695943) (lf 1630362445917274154) (lf 15369109520)) (node (lf 129205167055019) (lf 114912858300559) (lf 16712016057) (lf 2031651)))) (node (node (node (node (lf 11342585993) (lf 12214640694) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 114912858284177) (lf 3129438)) (node (node (lf 17044108140563) (lf 16644882534) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 12765570287955624935450) (lf 3473723)) (node (lf 18144022454295) (lf 8389107771) (lf 1859683) (lf 3309933)) (node (lf 56628003282983) (lf 58829174317131) (lf 130307900154029) (lf 133051108442136))) (node (node (node (lf 112161729937549) (lf 16644522042) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 5973385299) (lf 3482023)) (node (lf 101715094462613) (lf 101167352135846) (lf 68725718605853) (lf 3342661)) (node (lf 18144022470681) (lf 4094042145) (lf 1941733) (lf 3309941)) (node (lf 3825541159) (lf 1679437) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 113810124972175) (lf 126457662455886) (lf 113810124972175) (lf 113810124972175)) (lf 97318457376912) (lf 14564352199) (lf 3473695)) (node (lf 50029859659787) (lf 136901614297241) (lf 123709890928797) (lf 3211609)) (node (lf 53328528744465) (lf 1876173) (lf 7047274569) (lf 3506559)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 136905641320661) (lf 16644292638))) (node (node (node (lf 7674638256168252833928) (lf 128657893703776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213631667) (lf 15101272265) (lf 3440943)) (node (lf 85837127663781805736280084) (lf 1414163272302936090) (lf 6375989279) (lf 3342691)) (node (lf 352291) (lf 5436416071) (lf 129207851638955) (lf 16644177936)) (node (lf 1417261) (lf 114363102445710) (lf 2072701) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2012457c43908cd 0x1662458c775049a 0x92c3b448b38a6e 0x13dc1f648b584aa) (w 0xe441b048b7881a 0x10041ff83b11173 0x10041c583fc9177 0x22fe12a877e917b)) (q (w 0xdac460c0af08d9 0x1c02461c3b106c2 0x1d5c32c47018eae 0x494463c6ab118b) (w 0x232e3ab86aa9193 0x544466c0e10249 0x21d43ef883f09ea 0x234620d83fc919f))) (q (q (w 0x190c35948d380c2 0xd1c32086b08d67 0x34418748d58cc2 0x196409288cf11af) (w 0x9541a386ab0c8a 0x1dfc27a8151059e 0x21d441487df0f42 0x236e12a834691b3)) (q (w 0x124246ec0e11065 0xfe42e284670722 0x184431186210b02 0x14a42a948df8bc6) (w 0x238e310888291c3 0x3c23648e58c46 0xe54474c3ff11cf 0x188c44148eb8726)))) (q (q (q (w 0x23be057846e91db 0x230c478c48706c1 0x23bc2e285810762 0x18462f186110a82) (w 0x2362461c7570cf5 0x20a43ef87a10142 0x16c0328011058e 0x23ce2a088bb08c2)) (q (w 0x23d60a884f90a19 0x23de43780e11071 0x2d41cc841f11b1 0x11b404e80090172) (w 0x185431085c711e6 0xd8447583b511ca 0x237c2a085e30762 0x3c45d46118c22))) (q (q (w 0x1504308846708de 0x231437846118bc6 0x187a46cc1291177 0x237e320875f8ebe) (w 0x23ae09488e58cc2 0x23ce32287550c3d 0x23d247cc7570de1 0x1d5c3aa48fb9176)) (q (w 0x23fe30f88fd8de2 0x1d5c34c49018a1a 0x241620b87669207 0x62c35e86ef0cd9) (w 0x18fc383490786aa 0x492485c54b1213 0xddc30848fb91f6 0x19ee465867a8c23))))) (q (q (q (q (w 0xb02486c3b50955 0x7342b5490f8592 0x244e21c84aa9223 0x22e248ac00f07fd) (w 0x24661ff89178796 0x1d5448dc7570e45 0x184431088a4923b 0x106c20f83608c23)) (q (w 0x198e3218662923f 0x166435d87430e39 0x7dc11e459986aa 0x248e0d1822a9243) (w 0x1c8a492c1b50589 0x9fc18649279186 0x24ae12583469253 0x24b634087290cbd))) (q (q (w 0xb1a497c09d0581 0x49a498c54b0336 0x24d60a8893381c2 0x1f4248cc9190801) (w 0x1f4a49bc4f509f2 0x24de49b886909fa 0x24e60a8814d0ee9 0x4e249dc1b90ab1)) (q (w 0x1d1c343493d82de 0x9d60c582750cca 0xd02343c0b70275 0xa7c2f5493f863e) (w 0xe2c1c8846c9283 0x24b649681269287 0x1aaa46bc31711ad 0xed43de49459206)))) (q (q (q (w 0x8ba4a3c7b30f62 0x197c4a4c63f0d02 0x1d3c379494b8252 0x1b7c23b494d8e9a) (w 0x2ac09a462f8c5e 0x25460558138929f 0x253a4a9c069026d 0x1be437b495582da)) (q (w 0x142c4acc6b112af 0x257639486d292b7 0x1a0c36ac6f90da9 0x1a4631e869092bf) (w 0x1ab24b0c8bb0a15 0x1b824b1c74d0e9e 0x259e37889658eae 0x196c4b4c74f0d35))) (q (q (w 0x25b60b2894e92d7 0xfe24b7c9650e95 0x1d6c30f497186ea 0x13641d784ae8eb7) (w 0x23c623e88f092e7 0x1aba4bac63f0d01 0xb2415b49499292 0x25e620c836092ef)) (q (w 0x25ee43d84f510d9 0x1aac346c7570d19 0xbf24bfc2b712fb 0x246c32c498184c6) (w 0x1a04394875c8cb3 0x260e11786818c3e 0xb1a342c6430d09 0x13641b04985836e)))))) (q (q (q (q (q (w 0x26263a7874c930f 0xbf2320c6410cc1 0x198635586450d32 0x1d243334699868a) (w 0x4ea333c18b0d2e 0x1a411c498b80d2 0x263e35b8354931b 0x19ba4c8c8990331)) (q (w 0x173231cc18b0c72 0x264e29d866f8a82 0x1bc24cac8ff0a15 0x25641a249979186) (w 0x266e0fb82369333 0x1a3a4cec1f70b09 0x17742e6468f92d2 0x26862948582933f))) (q (q (w 0x1b3a4d1c9490689 0x269e37889a58eae 0xffa4d4c74f0dc5 0xdac1ff49ab86ea) (w 0x197e4ae865e935b 0x18be1aa862f0d71 0x26be40084ff0f8d 0x8f24d8c1b70ab1)) (q (w 0xc743e149b3836e 0x232c3aa49b5863e 0xcac4dbc61f068a 0x1ef419588a69373) (w 0x1f7c27e88749377 0x1f7c27f8864937b 0x270646a8128937f 0x199e449866705a9)))) (q (q (q (w 0x270e43e84f90fb1 0x1f744e2c5210fb5 0x2726290887e938f 0x271e4e384f91102) (w 0x21ea14bc2970135 0x44a4e5c7d709f2 0x35443449cd89b6 0x15042e549cf8f6a)) (q (w 0xf2c21349d18a76 0x274e1ff84010722 0x21a24eac63f0e4d 0x275e3da8885097e) (w 0x276629f83d50b4d 0x276e1ac835d084d 0xba24eec7570e25 0xd1a174c2eb031e))) (q (q (w 0x25241a342eb8492 0x10a425949df8492 0x1cca4f1c39b13c3 0x246c38947338e8a) (w 0x1cbe3ab872e93cb 0x1c4a4f3c37707fd 0x64c17347139196 0xddc00d48cb831a)) (q (w 0x206c0d1886e93d3 0x27b60d189de93d7 0xffa4f7c1d50731 0xa6c18749f18806) (w 0x19841a149f38526 0x216427d88688cc3 0x27de3a3862893eb 0x27e60c580050cca))))) (q (q (q (q (w 0x1dca4fdc1df03ce 0x1cc24fec0f100ae 0x19ec1a247318e9e 0x18a400249ff845a) (w 0x262439246298c56 0x280600b83fe8c57 0x7f2501c9750455 0x1d3c33e4a05841e)) (q (w 0xb3c3d04a078d36 0x25164a282fe9413 0x282e41f81e51021 0x283644084f710c5) (w 0x283e40e84f71031 0x284644184f710c9 0x284e43384f71109 0x215a50ac0f10959))) (q (q (w 0x27d64fa84f509ee 0xc0a234c36308d1 0x68c1184a1784da 0x190e32186a29433) (w 0x14b2351c1a30a95 0x240c3a5452d8a76 0x287603281389437 0x1002349c63f0d25)) (q (w 0x9342da4a1f876a 0x246c3674a21882e 0x18fe31f86ae8d9f 0x246e27b84f90f9d) (w 0x246c42c84ff0fa5 0x288e49b83b51237 0x1982512c1db0479 0x7dc11c4a27863a)))) (q (q (q (w 0x7240e889e89453 0x18fe31f87269457 0x289a347c68f0565 0x13e43ca472784da) (w 0x10c1164a2d8f0a 0x207427c87c8945f 0x28ce13685c29463 0x135625584d5130d)) (q (w 0x261e1a1897d0569 0x28d640284f90f8d 0x28de43f84f90fb5 0x8e251cc7290e2d) (w 0x8e251dc211042e 0x1a4c3834a3d8392 0xbf2349c54b0566 0x1d3c38a470784da))) (q (q (w 0x290632182fa947f 0x2884493c9270459 0x1945074a43849a 0x20bc27b8832948b) (w 0x292603289f4948f 0x217a525c1a30565 0x1b62526c87d09ee 0x1d1c36346d98e8e)) (q (w 0x1b1e1aa83a90d6e 0xc52527c58d0c1d 0xdac2364a5183b6 0x295600883fe94a7) (w 0x1c142bc83e50a95 0x19fc31d863d0e2a 0x14840f282310cfa 0x18ee28c813887cb))))))) (q (q (q (q (q (q (w 0x1c1231ec58d0b65 0x146409a47058e8a 0x295e1ba84008e2b 0xd8252cc4d1095d) (w 0x13442554a5b89a2 0x297e00c846e94bb 0x11541b04a61802a 0x299603483fc94c7)) (q (w 0x299e008801907f5 0x11aa534c01908d9 0xf342564a6b871a 0x29be0c9826094db) (w 0xd82538c47908d9 0x11ba539c47908fe 0x98c1634a7586ee 0x29e60c682ec94ef))) (q (q (w 0x296a53dc44f06c1 0x63412e44cf899e 0x144c09b425d84be 0x29f61fa846684bf) (w 0x25e253fca390aed 0x1a42004979883a 0x217427d886c9503 0x19143a5860e9507)) (q (w 0x144fb86b68c8b 0x9ac4fc46b786aa 0x13ec43a49f784ca 0x9fc1634a8590ca) (w 0x2a265038a16950f 0x1e22545c27f0629 0x4da546c7fb059e 0x14ec2954a8f82de)))) (q (q (q (w 0x218427b887e8a57 0x200427b88049523 0x26664cc85089527 0x13b6276835d09dd) (w 0x11aa277c6f90e55 0xecc2574a958872 0x23c44604a9789b2 0x2a6e22c85ca9533)) (q (w 0xfe254ec31d0d31 0x29ac2374a9f876a 0x2a86023876a94d7 0xf6c03c4aa38ff6) (w 0x29b42594aa587a6 0x2a9e13f85d094db 0x196a2a8c5510a59 0x23fc2844aa98e9e))) (q (q (w 0x2ab64d487589557 0x1ada557c61f0932 0x15621d1c39d0746 0xd0a35bc3930716) (w 0x171c2f34ab18656 0xbdc2e14ab38532 0x19143704ab58af2 0x16342b946458932)) (q (w 0x1b8e55486e28dc3 0x2aa6070849f119a 0x122e247848b06c1 0x126438b87290dc9) (w 0x1432247c3a10af2 0x12420781271176 0x238e47188848e2f 0x2ade1b08433076d))))) (q (q (q (q (w 0x5063b181410f05 0x2ae603f800700f5 0x127a55dc37508dd 0x28f411e4abd8976) (w 0x2afe4b38508947b 0x166c2c04ac1893a 0x4e2562c3b11587 0x2b2602f8ac782d6)) (q (w 0x1732277c4ef0ded 0xa3c1a146f784fe 0xc9430583251597 0x157c20a85ae959b) (w 0x2b260558ac8959f 0x2b4628689a707d9 0x16ba569c3170621 0x10342864ad5881a))) (q (q (w 0x187c3aa87570de2 0x2b5e0a587888eaf 0x187a56cc8e51199 0xb6c1624adb8eb2) (w 0x12ec5554add835e 0x1d343a7875895bf 0x1d66304874d8c3e 0x182a35fc6bf06a9)) (q (w 0x642aa4ae18e96 0x237c3734ae38aa6 0x258e4b1860e91bf 0x4d2572c75d0c3d) (w 0x23e42834ae7827a 0x190c3b047558eaa 0x1a5247cc61f0606 0xad43b086958d6a)))) (q (q (q (w 0x5c2354ae98c3e 0x5845554aeb88ce 0xff400983f895db 0x2bc6007840095df) (w 0xbf2579ca7506ee 0x11545754af58646 0x2baa57cc4ab15ef 0x5c1624afb88e2)) (q (w 0x2e41604afd8032 0x1d3e3a78ada95ff 0x2042580c40d0b65 0x259c2854b038c4a) (w 0x3840a8849d160b 0x247648e861e960f 0xb1a584c0570271 0x2c3605b8b0b94d2))) (q (q (w 0x1552587c1cf0589 0x1aec1aa4b118362 0x2c4e1bc855a8d77 0x24462a989110ab5) (w 0xbfc34dc74f0d35 0x2b5e56b87c68e9f 0xb0258ac1630ed1 0x3841814b178be6)) (q (w 0x2c6600e80768607 0x15a252ec3b314b9 0x38424f4b1b839a 0x1af635e8354963b) (w 0x187a58fc3b30955 0x147c2e54b2189fa 0x174414c85ea9647 0x1d5430f4b258b96)))))) (q (q (q (q (q (w 0x2c9e05a8b088eab 0x5440b187c70ed2 0x1be43734b29827a 0x117604b845c8dcf) (w 0x160237cc47915d5 0x1a6c17e4b2b876e 0x2c8447e850a8d37 0x34424e48fd8976)) (q (w 0x187c556849c9643 0xc1410881f8955b 0x2cbe1ba8466965b 0xfc2598c049024d) (w 0x1ca423686d306c6 0x187c475875d013a 0x1ca616783468da7 0x17a22f3c5410bcd))) (q (q (w 0x15044a045e98a82 0x17ae2a085ea8ebb 0x15a22d2c53f0b49 0x14f42b545698a7a) (w 0x169e29f85a68ad7 0x168a2d0c53f0b41 0x292449b45a38a7e 0x29262a08ab29283)) (q (w 0xda20f6c17f03d9 0xd341d643698696 0xeae1a683aa875b 0x7ba1d4c34d0751) (w 0x14d42b141ef82fe 0x176e29c85da8ac7 0x9da2ecc5390bb1 0x60413942778302)))) (q (q (q (w 0x10be1a7842e84e7 0x7aa218c34f0861 0x5f40d341eb82fe 0x6960be81a4834f) (w 0x14921b3c34b06cd 0x60c29145258306 0x149e0c185268a47 0x2332522ca451461)) (q (w 0x2b456e48cd89fa 0x2ace27a8abc815b 0x9d249ac4f91269 0x1fdc33342758302) (w 0x27ee0bf89fa8ccf 0x2b421d1c34d0745 0x13fc38b4abd89ee 0x2b4627a8ade8e2f))) (q (q (w 0x2b0247dc4f911f5 0x13e447e4ac189ea 0x18d631a800491fb 0x1231bc6370009) (w 0x18c4002462d8c5a 0x1631980048c63 0x62a047c64d011d 0x19a40c546338cca)) (q (w 0x1996335818a8c9b 0xd520c5c66d0315 0x1d8430f43558d72 0x23e3a2808e8c3f) (w 0x1bf232bc6b50cad 0x1d1c36046698e8e 0x191e3a386468cd7 0x19ca336c7470ce1))))) (q (q (q (q (w 0x1d2436446718e8e 0x18b63a4862c8ce7 0x18c21aac74906a9 0x1d0c32646318e86) (w 0x1ad63a186ba8c9b 0x1992002c7210009 0x1bbc31a46658e42 0x1ae637786bc8c6b)) (q (w 0x1a9a33cc6a90cf1 0x1aa431b46a78d52 0x14961a885248c6f 0x149a291c3510a45) (w 0x14cc292452786a2 0x148e29985228a4b 0x14ba293c5330a4d 0x1144524452f8a76))) (q (q (w 0x1aee27e8aa88d53 0xa0235ec14f0e2d 0x286c30546c18376 0x1bbe18e83428d93) (w 0xc54187821103f5 0x1c5e47986aa8dfb 0x16ca390c91d0b65 0x27423547438c7e)) (q (w 0x1d1e31a868a8e8b 0x17423a4c44f1535 0x49a3b0c5cd08a2 0x1f1a50dc3f30cbe) (w 0x28e45724a49824e 0x18e254dc80d0dc2 0x18fc1a24aa98652 0x10a45914add863e)))) (q (q (q (w 0x2c8e03289aa95bf 0xd1a3a1c7430689 0x18dc36e4b338e2e 0x2cde21485ce966b) (w 0x243a59cc1e1120d 0x1634390490f84c6 0xc7c07787fc8e43 0x2cee55883430f52)) (q (w 0x49259ec37b08dd 0xe8a59fc75f0c82 0x113c57b43a3885a 0x2d06359834295ef) (w 0x19162c683a10c89 0xd225a1c7170685 0x18321a4c7530d66 0x2cc09a4b458b76))) (q (q (w 0x2d263a6860c968f 0x16245a5c2150b4d 0x2742364b4d8b02 0x24be131892e969f) (w 0x2baa5a8c6b90e1d 0x12a45774b538866 0x2d5e0b6895096ab 0x4e25acc0b50271)) (q (w 0x16544834b5b8166 0x24742d74b5d8b2e 0x2d7e2c685ae923b 0x2d861cd80d1095d) (w 0x11aa5b1c3b51699 0x18fc2da4b658852 0x12fc24e4b67868e 0x26408d4b6981aa)))))))) (q (q (q (q (q (q (q (w 0x2db6009846e96d7 0x1d52557c3a1155d 0x2ac2354755881a 0x1394273836096df) (w 0x2dce28f85c296e3 0x2dd62f1843508b9 0x18225bbc1610685 0x2ca42854b798b1a)) (q (w 0xd8c214846696f7 0x119a5bec8b70932 0xdc42a94b7f8876 0x103447f8b7a9703) (w 0x10c636d843091ff 0x2aaa36dc37b1181 0x2ac09948c19652 0x2e0e294858096f7))) (q (q (w 0x115c5c2c4350b95 0x178e2f18b8488af 0x17325c2c0b108d9 0xb431b4b878bca) (w 0xee25c4c3f107da 0xab41394b8b879e 0x1ad437584cc971b 0x16f4046842e8d6b)) (q (w 0xb41d646eb8b7e 0x1da016c3f107da 0x5c44788b8f87a2 0x11bc04f800d0f12) (w 0x10c027809d0c6e 0x141435f8127024a 0x201c40484030812 0x130426287e30ffe)))) (q (q (q (w 0x1e22282c4c90f52 0xfb40a5836311de 0x1af43b485050a1a 0x34407687c715d6) (w 0x10e425584ad0736 0x141626487a9096a 0x1af605a80af15ad 0x2a623b4c0b91679)) (q (w 0x11b2477c3b31012 0xd8c2364ad786f6 0xf241e18572967b 0x2e4e21c8aea9723) (w 0x119a388c6390e21 0x25342844b9586e2 0x2e664ac8508972f 0x16fc375808d1669))) (q (q (w 0xe3c2aa408d8b7a 0x186c18746eb8ab6 0x1d7457f461b8b9e 0x2e6e077830e966b) (w 0x2caa151c2a30bd5 0x2e0e2948b83079a 0xc445cec2950505 0xdcc2364b9f862a)) (q (w 0x2e8e1b983609743 0x17325d2c9610249 0xd1a2f2c5e504fa 0xc7c4db4ba78d56) (w 0x101c2ca85ae9753 0x2d9604e8b648b2b 0xd0a5d5c27f057d 0x135c1b04bad8592))))) (q (q (q (q (w 0x3c09a4baf89b6 0x1ea40768bb1826e 0x4f43e38bb382b6 0x16241ec8b4a976b) (w 0x19d40f64b4b8b02 0x2d456b4bb78c9a 0x2eee05a846c9773 0xecc55b8bbd86e6)) (q (w 0x1ea407684ad095e 0x142c28684c908e2 0x2024206875f12ae 0x2efe40987c707c2) (w 0x2eca5e0c6bd0269 0x2ece3e38bbf027a 0x12d45dfc40d1329 0x1f1a5d9c8051766))) (q (q (w 0x2eca5e0c13d1782 0x20443108805176a 0x2d442b14bb39006 0x7141c484c1098a) (w 0x16bc2d9850b0a1a 0x2b943af89d512ae 0xfbc36785b296a3 0xe6c0b38043116a)) (q (w 0x3b425781350276 0x10342c68b508d9f 0x20343ff88070a86 0x18042b94bb59026) (w 0x12bc214839b0b7a 0x13243d480ed095a 0x2f16206850a9787 0x1ccc51f89571786)))) (q (q (q (w 0x14843ad8adb0ebe 0x1f1c4018bb51016 0x183a5dac813101a 0x1324191850b129a) (w 0x20145da880e929b 0x3c09b4bb59766 0x1ea2367c0ed0d9e 0x4f43e386cf02b6)) (q (w 0x1034409880d0b1a 0x2ecc4028803176a 0xb1414982848d9f 0x2c343fd4bb3858e) (w 0x1b3a586c26304da 0x2bd2367c8110c42 0x3b43fe87a9161a 0x11c45e080d101e2))) (q (q (w 0x255c5df840d0a0e 0x204c56d875f12d2 0x2042283c4b50f8e 0x188428347fd8c42) (w 0x201440788110d9e 0x113448b45079006 0x52c24487888d9f 0xd8248bc4710a1a)) (q (w 0x18a257ac48508f6 0x1fec4c785c104de 0x142c05c84730c02 0x1e2421486bd0a1a) (w 0x13c477846708da 0x7e235ec36306ca 0x23be2c085890b3e 0xd841b185650aa5)))))) (q (q (q (q (q (w 0x16041cd83b3116e 0x2c3428f808c961b 0x13c28584c10c02 0x1ccc4ae89570b16) (w 0x2b943af8b510da6 0x23620685430eb6 0x2b5a369c5651701 0x2d4c0464b0d8172)) (q (w 0x1f8c3ff88071012 0x20444018507101e 0x6ec546408d900a 0x1acc22f8b3b0ab2) (w 0xecc37d84ab095e 0x17d457a848911ea 0x10340a8808d08e2 0x200c28388051012))) (q (q (w 0xfb2046c8111026 0x201c1cd83ef0d7a 0x18e235ec7e30ffe 0x16cc35f8561049e) (w 0x201c5678acd0b5e 0x1602404c7e30ffe 0x1314404858b0d7a 0x204c0a8850b0982)) (q (w 0x2b6c4c4875b0e66 0x255c57289d512ba 0x203c30f86b30ebe 0x20442068917081a) (w 0x14b44018507100a 0x234405875f12ae 0x11541e988b8811b 0x12d40a889948d7b)))) (q (q (q (w 0x141c0468805081a 0x5445a8408d8ffa 0x20262a187ff100e 0xb1245cc31f0685) (w 0x20222a7c46d0a9e 0x2026409840d0b1a 0x203248bc31f0689 0x9a42df48099012)) (q (w 0x19e431c81eb0bae 0x18223f1c7e3100e 0x1f8c35f84c10baa 0x16bc2d982010ac2) (w 0xe941cf8acf0aea 0x201c54d840d0b1a 0x1d2c39185210ffe 0x28fc3ad873311e6))) (q (q (w 0x2024405880d15b6 0x141c402880f1026 0x2364088621011a 0xc32283c3b31585) (w 0x16ac30747e38506 0x2a3631b86cc9013 0x2b0e319867103d5 0x2b363ad87330b79)) (q (w 0x154a046cb030119 0x12ec47f4b3b8aba 0x2014046881311ff 0x16d2046c8110c42) (w 0x147c2c14add95ba 0x2044312808c96a3 0xe8e21583a2811b 0x17325a9c4bb0ea9))))) (q (q (q (q (w 0x7d41864b17962e 0x25945be4b8184fe 0x2840924b7d934a 0xf641e784aa976b) (w 0x2f061e98360977f 0x20125e1c27f061d 0x1d525a9c47116a6 0x1bc432086d50a0a)) (q (w 0x11c440288f30ebe 0x14160468b531006 0x173a5a9c40d16bd 0x204a5e3c5e104fa) (w 0x2012282c7fd0a0a 0x200a47fc81311fe 0x23428288ff1726 0x2bfa046c8110c42))) (q (q (w 0x14a4369450584fe 0x2044312808c8da7 0x23fe1ba8552811b 0x2922019c0330d8d) (w 0x2302363c04300ca 0x7e2460c80508e2 0xddc4744a49842a 0x170c14585da91d3)) (q (w 0x100c4744aff8b7a 0x23cc378850b1793 0x201404688011652 0xb242fe48c19182) (w 0x1b1a5e5c5d31653 0x2ebc25746c781a2 0xd641b58b7e979b 0x2f46354861c979f)))) (q (q (q (w 0x1b1e1da86c7095d 0x12ba5e9c3b515dd 0x2d561da890d16aa 0xd9a5eac37514a9) (w 0x18e25ebc3550d86 0x9d25ecc24f04a6 0xe6c1fe4bdb8512 0x2f7e032813a97bb)) (q (w 0x2f8635c873f0bb1 0x2f825f1c3cd14c5 0x172a5f2c291088e 0x18225f3c4350bbe) (w 0x2342304c60f17ca 0x117c1fc48d18762 0x2fa61d883f897cb 0x29ea5f5c39b0801))) (q (q (w 0x1a241394a7b879a 0x16bc277850c84e7 0x156c2ae8bd50806 0xca344c37511fe) (w 0x28fc4ea8575159e 0x148456d8ae51536 0x163404687ff100e 0x198c3634033901a)) (q (w 0x14341bb86fb0802 0x12d45aa83b50806 0x201446084bb1006 0x202a363c08d1002) (w 0x14bc019858d0d12 0x23440086c7101a 0x230425d84c50982 0x2d8a344c80f100a))))))) (q (q (q (q (q (q (w 0x3c56b852d11de 0x12bc07783770802 0x542ad46c7876a 0x202c1ba880788da) (w 0x11c4363852f0066 0x131426084b50d12 0x12ec40184c90f52 0x200440288c11026)) (q (w 0x15e2019c80f011a 0x27c447d468983d2 0xddc53a800f013a 0x12b406880ed0f8e) (w 0x12d45c9843908e2 0x23440084c90f52 0x204c25d88030066 0x2c4a019c8051182))) (q (q (w 0xde42ac46c78376 0x113421d47a98376 0x203602d89e69017 0x2442019c7fd0065) (w 0x11b23fec553072a 0xf541b04813802a 0x27c627785b49183 0x5443c48ac90f8d)) (q (w 0x2004402803302c2 0x20140198b15011a 0xdac45740339606 0x1e260548138811b) (w 0x15aa54dc1db0ae9 0xfa564c39503a6 0x35c24e43d187a2 0x24462948910962b)))) (q (q (q (w 0x7dc11d81b90a55 0x2f5605a813a96ab 0x7ba5f6c37708d9 0x1fea5f7c6330ce2) (w 0x2fc611f824b0476 0x1f243c5805712a1 0x58c0a881610ed6 0x16144124951827a)) (q (w 0x11b25f9c58b0b1a 0x7dc4124bf58906 0x1324125899897ef 0x2fe60b387ab0656) (w 0x11b25fdc6251051 0x1c5600780130e2a 0x11c420789511201 0x4c23688190ed6))) (q (q (w 0x2914007806500ae 0x20aa4a8cbfb103a 0x2ff64148a458c42 0x20525ffc6211051) (w 0x127440d80f1122e 0x189a600c0d10852 0x3004235817b0912 0x1bec37886b312ca)) (q (w 0x4f440e84c90a16 0x1eac03589510272 0x30065fd8bff1056 0x18a42a58365131d) (w 0x2042dc8037006a 0x18342ea810101fe 0x205441383230602 0x1c044c480f10872))))) (q (q (q (q (w 0x1bcc40d86570c86 0x143456086fb0de2 0x11c428c881d0992 0x6e4214846d1046) (w 0x76c0cd8a610032 0x9243fd82390476 0x2ffc4158c01047e 0x207c3f288170f56)) (q (w 0x254409c813d01a2 0x12ec4ad8916806b 0x205412a8bfd006f 0x3b4075881d1036) (w 0x4e409e803502d2 0x100440c403592a2 0x20aa040c39b0742 0x12f425f881d0c46))) (q (q (w 0xc060ed823881ff 0x190c12587fb05fe 0x205418e823f01a2 0x2d409c81670f56) (w 0x2ff232bc76b12a2 0x2062380c50b0992 0x1c04201840d13ce 0x4f449e881d12b7)) (q (w 0x2d409c81670f56 0x195c37d876b12a2 0x12a4200465781e2 0x283c4f3ca7506ee) (w 0x254405a893d0cae 0x113448c46578ed6 0x2b0653a837708da 0x2fc2600c9511042)))) (q (q (q (w 0x20424f4bf192a2 0x1bc40fb8965104a 0x10343fd87010472 0x300440c80190496) (w 0x8fc09e80d101ee 0x2fc40b387ab01fe 0x207432b881b09ea 0x254405a8139127a)) (q (w 0x259c38040818ed6 0x2064214840d093a 0x20842388ac108d6 0x4f449e881d01a2) (w 0x4e40b387ab01fe 0x195e3b58951016a 0x1fec2c68bf717e5 0xcac5fc860f0e03))) (q (q (w 0xe6c41486211056 0x1bcc4b28989093e 0x3dc32b85090de2 0x1eac068849301fe) (w 0x1dac49e881d02ce 0x254405a8139027a 0x195e206881881ff 0xd14358895712b5)) (q (w 0x206c0788815063a 0x2040b387ab01fe 0x4f43b5893d103a 0x2064a880b50272) (w 0x20407fcac1141d 0x20843b580b5127a 0x208407f408192a2 0x206207fc50112a2)))))) (q (q (q (q (q (w 0x1fee410840f1582 0x208456080351031 0x25443fd808112a2 0x2d6409580ff0102) (w 0x2fec40e403592a2 0x258c48b4035806a 0x254401a8bd48103 0x3fe31f863c806b)) (q (w 0x18da31fc67b0459 0x183233dc0d901ba 0x1fee1928343051e 0x254612082450c65) (w 0x256e18f8945122d 0x258e06d80df0c69 0x2fc627084df06c1 0x2fce18c82d10685))) (q (q (w 0x2fde12082450315 0xc52469c3b111a5 0xc425fcc311052a 0x147c59d4c0181de) (w 0x300e02c823a9677 0x115a602c1f70621 0x10c5f54c078a52 0x302600c823c97d7)) (q (w 0x281611d8a050479 0x1f22605c1ad0aa9 0x5a409b4c0d806a 0xffa608c0eb181f) (w 0xf2c1dd4c1380d2 0x160c1e783b6982b 0x269c1f74c178b12 0x306e41081989833)))) (q (q (q (w 0x307613e85e10b99 0x307e09c801308d9 0x8da56fcadf0dc1 0x87401f4c21835a) (w 0x49a08ac113022a 0xd82611c0d509fa 0x17e4236436d86da 0x12243ca4c25858a)) (q (w 0x1f7a613c2cf1106 0x272c1d78c2995ea 0x30ae27c89371236 0xf542c281db1485) (w 0x28d41b0852f0aba 0x250c2ad85590ece 0x16c03384390866 0x10c579800f0022))) (q (q (w 0x272c4b883750802 0x290e27c89371236 0x2a7c2c089431181 0x28c461287de985b) (w 0x28d4126822f0346 0x4402d80670ece 0x290c4e184010086 0x30be48d84f906ee)) (q (w 0xd1253bca771461 0x68c53b4c31862e 0x1a14397822f0b86 0x1f7a53bc72d0e46) (w 0x30d63f08c338c42 0x30b43918a370c7a 0x30bc29688c3049a 0x19c3b38a351486))))) (q (q (q (q (w 0x2bbc200840300b6 0xddc53a84390866 0x1f4c49b891b1396 0xd842198af89487) (w 0x119a57cc9cb126e 0x2be41fa8c2b9856 0xd8421987d31236 0x106c20f89371396)) (q (w 0x16c1fd43f59236 0x1154256441b86ee 0xfd44064af986c2 0x30a41cc43f59236) (w 0xddc48d4c2f8aba 0x30e6579891a986f 0x246c1bb87d31856 0x30f62e985fc9877))) (q (q (w 0x1cbc46d8bcb0b79 0x18f439687230d66 0x2bd41c9816304aa 0x290a46dc41706c2) (w 0x290e48d8401001e 0x246c4e588db075e 0x1f841fa87670fa6 0x10e43ee84330852)) (q (w 0xebc1fc48db926e 0xfe261fc9371236 0x1c8c4ee86e10736 0x1d9c20b891b0b5e) (w 0xfd62c687d307ea 0x11b41fa8009185d 0x236c61f836115ea 0x1f843ef84331396)))) (q (q (q (w 0x24dc21c89c7146e 0xfd648d83771876 0x85461b89d9153d 0x10e429685810b12) (w 0x2bcc51189371236 0x150c48d83f51446 0x1b2e32686ca87eb 0x16ca46dc3a90516)) (q (w 0xddc5214af38b16 0x27942da4a439236 0x30cc1fa49e58af2 0x156c614881287eb) (w 0x1f641ba89cb0a5e 0x24dc1d78a2307ea 0x10e46154c299236 0xdd43e989371852))) (q (q (w 0x290c48d83f50fb2 0xebc57a888287eb 0x13e42338c391487 0x272c48d893707ea) (w 0x30c2614c91b06ee 0x30ae11d830f047e 0x30be1fa84f911c5 0x67c0f381df11b5)) (q (w 0x8b437085c30b7a 0x1a144ee872f045e 0x30bc31e872d0e46 0x14b46168a37138e) (w 0x21e424983e10a86 0x10e444084290fda 0xefc201804308c2 0x12a41fc839106c2))))))))) (q (q (q (q (q (q (q (q (w 0x19c02d88b1146a 0x272c49b84331232 0x13e448d8c2908be 0x1a1411645bd87ea) (w 0x161439681db0e5f 0x156c2ae852f0b6a 0x22c42de887d0ab2 0x4402d83d5146a)) (q (w 0x100c1c8836100ce 0x12a448c83f90086 0xfd427c891b1396 0x117c49b84330872) (w 0x288c25745bd9852 0x442ad48db926e 0x10cc48d89cb1232 0x30b6614845f126e))) (q (q (w 0x246c4e580671231 0x30a422f89370866 0x221453b863c985f 0x246c1c8842712e6) (w 0x28d423088810852 0x30b44e189c7146e 0x24dc61484390a5e 0x30bc45885bd11b6)) (q (w 0xfe22dec3f509f2 0x272c2de83f99486 0x24dc614845f1236 0xfe22dec3f509f2) (w 0x4402d85bd0806 0x13e422f891b1396 0x10c49b8c2907ea 0x10cc48d89cb1232)))) (q (q (q (w 0xfe6614845f126e 0x16f631e81e5124d 0x246c1fc8af108d9 0x238a46dc91b06ee) (w 0x170c39a8a390dc2 0x28dc1cd88810852 0x204c35b89c3138e 0x10cc1d7836106d6)) (q (w 0x13e41fc891b1396 0x24dc614843907ea 0x30aa471c8db1446 0x15e40fd871b0d66) (w 0xc5418781db0422 0x238c131826d1066 0x1dd44e18147138e 0x10e4440841f0d6e))) (q (q (w 0x288c51b84a90736 0x3c54c8a2d1026 0xdac23680b91462 0x30a421983af06c2) (w 0xfe41fa84f91396 0xfd648d893711b6 0x23a220fc6e11109 0xfd648d83f907ea)) (q (w 0xfd42518aef1235 0x22f21fcc9371852 0x250c48d84a3001e 0x10cc1fa83d306c2) (w 0x24dc61483f91396 0xfe65368af887eb 0x2982251c06307e9 0x4ec0788a050952))))) (q (q (q (q (w 0xfd44fa83b3016a 0x8fc0ed895a8e37 0x2984509823b047a 0x20cc068887b09aa) (w 0x2d409c813d01e2 0x236e25183f513ea 0xc74471c9450689 0x8ec11e823f03b6)) (q (w 0x8fc54e491b827a 0xb3c3ca4927827a 0xacc5088489126f 0x76c50b869d0d22) (w 0x283c13689270472 0x66c00c81b508da 0x236c21c8a0d1236 0x20cc3da80b50272))) (q (q (w 0x27d406880f101da 0x1c6c5ea83f50946 0xcea38dc3f50946 0x128c5ea48db852a) (w 0x246c09c494387ea 0x20cc3da80b514c2 0x250c06880f101da 0x21ec38d83610866)) (q (w 0x1c6e1fa84a313ea 0xdcc23684851105 0x1c6e38d83f5016a 0x9b44938301142d) (w 0x249e05a83f48603 0x1c6c251887b1582 0x1c6e405846c8947 0x2f024adcb5907e9)))) (q (q (q (w 0x270e25984af089e 0x30541ff438b8716 0xffc367846c938f 0xddc53a8a810d9f) (w 0xb3c4bf83429397 0x18c4ad497f863a 0x10e42e84a2387ea 0x98c1368881145b)) (q (w 0x172c14c85d09463 0x80c4fc4a358872 0x28d414085d0946f 0xb3c3c84a438872) (w 0x1a441598a110912 0x2834180826d0d3a 0x64530846d0872 0x344511891b0336))) (q (q (w 0x3b43d880f1105e 0x27d403180b50276 0xc0625184f707ea 0x29de12a80ff122d) (w 0x20bc3d881b51235 0x34407880ed025a 0x27d425184f707ea 0x246e1808a0f1446)) (q (w 0x246c511c0630d0d 0xc061fa8301141e 0x2a0248dc1b70589 0x249c1bb8a750952) (w 0x250e1fa83011286 0x272e03480b51395 0x13d4180894310da 0x4e2180c3f50946)))))) (q (q (q (q (q (w 0x128e1fa80b51282 0x25fa4a0c1610f25 0x5641a2494382aa 0x309c40e497f863a) (w 0x29d4226846c953b 0xe6c4f24af986ee 0x100c1fa805f0802 0x8b45f5857893cb)) (q (w 0xd1c35588c313ba 0x15744f2877502ba 0x92c2ad85590a3e 0x295a5e0c301100a) (w 0x2fae1fa83b500ca 0x2fac43f83791781 0xfdc5bd4bc18946 0x21ec25183f51386))) (q (q (w 0xc744a2897e982b 0x3c407688330f6a 0x2f024a2c3f501a2 0x251460a8795059e) (w 0x147c2ae89e50eea 0x21fc1bc855b0ab2 0x68c43e86b717d6 0x2014125819b0946)) (q (w 0x19409b49458602 0x1945ad49e587ea 0x256a5e0c3f516b7 0x20cc07889c307ee) (w 0x1adc5f5887f03ca 0x21ec25183f5128a 0x20740d1887d0336 0x2c8c18088051782)))) (q (q (q (w 0x20141fa81a310fa 0xfde5e0881d0602 0x27405389430f29 0x1ed4032813907ea) (w 0xfd407880ed1066 0xfdc5e0881d0946 0x78c31a43f793ca 0x190c1a082ff17ee)) (q (w 0x1c2413582650d66 0x1a4e0d1854b0d26 0x147c518868f05f9 0x2a7452681a30d26) (w 0x11bc235836306f6 0x20143f68879108e 0x283a347ca0f0602 0x1ade131826d058e))) (q (q (w 0x2834355890305fa 0x11bc124843912fe 0x44009831d0eea 0x4c441987b500ae) (w 0xfd406880f101da 0x256c5d88301100a 0xfde25183f507ee 0x8b24a1ca0705f5)) (q (w 0x29242c049459512 0x275451049c38b12 0x170c2ac87350aba 0x2a442c4851f0a5a) (w 0xc0440081db03ca 0x25124f2ca0d09ee 0x2ecc01a89e50492 0x12a421c8a0d0d6e))))) (q (q (q (q (w 0x4c3b8846f0852 0x4c441780570022 0x128c1fa80d101e2 0x13dc18088010086) (w 0x4d41fa413187ee 0xfd4032800f0262 0xdec3498a4c8263 0x290c237851f06c6)) (q (w 0x283c3938a0d0872 0xd8c2a543f7863a 0x10041c583fc8947 0x1a4e1b883608717) (w 0x289a098c13112b5 0xb1c16282630592 0xc0412588049003 0x67e0cf89f8900b))) (q (q (w 0xfd4095897b1581 0x9343b649458262 0x4ac4f3894492b7 0x18ca4a2c13107ea) (w 0xd2c5eb497b8ce2 0x170639885c093cb 0xaca4f3c6850455 0x249c09d4a0784da)) (q (w 0x2222493c94507ea 0x222629d853d11fe 0x2aea394c24b0e51 0x1b3e1ba8a570d9e) (w 0x117e226845f1231 0x21ea4a2ca8d0751 0x11b2510c85d09ee 0x1ec2513c395071e)))) (q (q (q (w 0xd1418e879102ca 0x28c6125813d0e52 0x9b450684390d1d 0xd14355890305fa) (w 0x344098813d063a 0x3b43da80f11066 0x1a3e15483f513ea 0x68c00d837b1499)) (q (w 0xc044938a930336 0x4ec402868e9493 0x1c0a347c3f5124e 0xfa42a58579147e) (w 0x28341f2852107d6 0x27d40cd8a610872 0x20021f2c3011526 0x270a1f4c131027a))) (q (q (w 0x298421c852d0602 0x27d441983e90376 0x2a440f283e487d7 0x298452684a907d6) (w 0x1a3c50783e90376 0x2a4c41988590f6a 0x3b407880d10602 0x249c4fa83f50276)) (q (w 0xc7412588e287cb 0x4c409e8a9103ca 0x270c1f5c3011526 0x298421c852d0602) (w 0x13dc41783e90376 0xfa453084a913ea 0x1ec4078882f01a2 0x4ec07683e509ee))))))) (q (q (q (q (q (q (w 0xfa61fa892713ea 0x1dc434f824d1405 0x7e41078aa5142e 0xecc2c384ab03b6) (w 0x14b45088af5177e 0xc0454989f5141a 0x1a3e493882f1442 0x28c2381c62110cd)) (q (w 0x147c2a587090d66 0xfac524868f1486 0xd8c1bd800d149a 0x2a4c098846f08d6) (w 0x20bc50787b10602 0x27d407880ed07d2 0x13dc1fa813b01a2 0x270a347c92707ca))) (q (q (w 0x1ec41f584390a5a 0x1a3c25480d101da 0x3c41f284f7105e 0x249c4fa83f50276) (w 0x28421f5c5430602 0xb3c1fb468f924e 0x2a4c4fa8131027a 0x12243c88a0f0602)) (q (w 0xfac5268ad70d1e 0x1fa441787b107d2 0xf9427b885b1086 0x4ec06880f101da) (w 0x2d449389f507ea 0x15a42fe43e587ea 0x11ac2fc8a1087d3 0x170c0cd8429058a)))) (q (q (q (w 0x1a744ba87330462 0x4bc02182fb0d3e 0x7941fa813107ca 0xfae18f83011526) (w 0x4bc1f580110d6d 0x14841fa813107ca 0x9b44a143eb949a 0xc7c1f58a0f1432)) (q (w 0x2a4c1f2804303ca 0x170a1f5ca4d0602 0x28fc398857913c6 0xfde2908a190cfa) (w 0x283c1fb81db173d 0x4c41f2812d0086 0x28341808a9307ea 0x2eb416243f793ea))) (q (q (w 0x4f418883170022 0xfac52383f7025a 0x170c39c86b31426 0xfd40978b6d0852) (w 0x293429083e50262 0x30945084569941a 0x76c118819b0026 0x170c39c86850ad2)) (q (w 0xc04549804307ee 0xfd40978b6d0852 0x293429083e50262 0x284c50683eb148e) (w 0xfdc13186fc87ef 0xc0450683eb148e 0xfd409883e5025a 0x12ba180c56d1426))))) (q (q (q (q (w 0x284457a83b31696 0x2884096801308da 0x10e41808a910a5a 0x4c41fa812f16da) (w 0x169a180c9f507ca 0x445d943eb843e 0x15a62388b3c87ef 0xc0650886210601)) (q (w 0x19f600880130ab5 0x19f423784390a5d 0xdc41fc468f8026 0x189a1fcc46f08d6) (w 0x4c00885590bea 0xf94097830115ae 0xd8234ec13107ea 0x1a3c54b8559144e))) (q (q (w 0x10cc00880130d3a 0x27d4510830107f2 0xfd41f2812f025a 0xfd41f280650262) (w 0x4be00b855a825b 0x28ba098c40317b9 0x2cc162430183b6 0xfd60d1887c87cb)) (q (w 0xfe6132832105f5 0x1622347c5210b7d 0x1d9a1e7c583079e 0x1dc234ec04b00a2) (w 0x1a7634e87cf008e 0x16d234fc9af0065 0x14447546b78822 0xfd61fa881c9003)))) (q (q (q (w 0x20162068c190a19 0x2214471c32b0f69 0x250e1d98a58924f 0x172a4d7ca4b0065) (w 0x3ac09a49e38872 0x280e264850893eb 0xd82506c0a11381 0x10341f74a0f97ce)) (q (w 0x160c1f583109423 0x290430f43eb879e 0x19da50bc31f1427 0xc5250cc1eb0c6a) (w 0x18c09c4a2181e2 0x1cda517c0a7144f 0x4411b473792ae 0x29060f88a318472))) (q (q (w 0x1296252844f0875 0x293a523c7d70331 0xcac0ac84bf0692 0x17343b0875c8693) (w 0x29260318a3a8ebb 0xc32525c5290ab5 0x72c11b4a4d8536 0x5ac5844a59839e)) (q (w 0x2a3619a87e29513 0x2812548c025018d 0x160a549c23d03e6 0x2a5e0f9859d8b3a) (w 0x2a960f88a3b0621 0x293259ec0630275 0x72c11a4a4d8526 0x12f43e14bad839e)))))) (q (q (q (q (q (w 0x5b409c4bc18976 0x11ac2f985ca97af 0x30561d083ec97d7 0x306653080190e35) (w 0x8f2613c1cb0475 0xee2614c2c70616 0x2cf21dcc4b314da 0x6d41634b3d816a)) (q (w 0x30b60758b3c9857 0x1c6e009871b16d9 0x30be05a80130275 0x2f043d984c910ed) (w 0x30c629088229783 0x305a61bc3310619 0x174c59b4c1783ee 0x275e5e089d6966f))) (q (q (w 0x8ea61cc58d0fb5 0x6ac6014c3b8372 0x6ac02c8234987f 0x10941b04c4184b2) (w 0x5411d44238846 0xcdc6004425801e 0xa240428b8c9803 0x1d7c36a83ee971b)) (q (w 0x2bb2621c4fb0742 0x1f42622c501025a 0xe8424f4c478742 0x312e07784ac9893) (w 0x15aa48ec58d1239 0x17ee2fd81d5072a 0x2382626c4bb0fa1 0x1552627c395071a)))) (q (q (q (w 0x18940964c518ace 0x30740dc81f898a7 0xdec2ad81930fbe 0x17c44094c558a52) (w 0x1b042e687610bd6 0x315452385ff03ea 0x2384294855b039a 0x1b042ad45f186f6)) (q (w 0x105c31187d28d83 0x8ac46187230b6a 0x19f403c8767049a 0x17742b58393072e) (w 0x1b042e685f10fc2 0x84c0f981f50f8e 0x76c62a8a47041e 0x156c0e6819b0aba))) (q (q (w 0x17c61bd88e10a52 0x1f5c3ef8565141d 0x17c41e7837b11c2 0xed41fe45f18a52) (w 0x5841678b328d83 0x14844858ae48f8f 0x283e1d088a69217 0x332599c285057d)) (q (w 0x2ed2011c023015e 0x12b44eb4bb5827e 0x19b40d34c55896a 0x69e0e085630e16) (w 0x24e43b381630fa5 0x1c2e47880ce8383 0x206249cc4d114e5 0x14f458d4c5780a2))))) (q (q (q (q (w 0x2c7627e8b1c9637 0x30aa544c0a71511 0x11f45ba4c2b8172 0x2da627e8b6896eb) (w 0x24ca598c4ff1661 0x13e43af493389fa 0x2c964e88b2498b3 0x28625f0c53917c1)) (q (w 0x3c5b64a1982fe 0x123e27d848e98b7 0xda5aec53716b9 0x5f40cf403789ea) (w 0x13962728b74833f 0x28425bac485179d 0x13dc5e24a1189ee 0x201627b8804978b))) (q (q (w 0x2aba3aac4f70ea9 0x9541a44aaf89f6 0x2f3e18e89b68693 0x15262ec2150b49) (w 0xeea325c6310c96 0x17ac2e644a7894e 0x6d45d94c5f8ec2 0x318e211851c98c3)) (q (w 0x151a632c4b50959 0xed41c54c678a42 0x163e2c789068717 0x8ea483c9570a11) (w 0x2caa634c0430336 0x3c1624c6b8a7e 0x1bcc4c48a4e98db 0x1554375856a98df)))) (q (q (q (w 0x31ce03083fe98e3 0x158a63ac1f90b05 0x6d41f247118e22 0x1dd4208885898ef) (w 0x24f602e893c98f3 0x31ee2c183cf0b4d 0x2bca63ec8950331 0xe842bc4af393aa)) (q (w 0x320605882c098ff 0x2942641c27f0eb9 0x13845394a5181a2 0x321e29d8198990b) (w 0x17a2644c2790331 0x80c561445188a2 0x322e1d78a728bd3 0x28c252bc06714ad))) (q (q (w 0x31bc5e24c8d83ee 0x323e07784ae98df 0x18f2648c32b149d 0x3222315ca4f0c56) (w 0x324e18a83110666 0xb1264ac0590479 0x32241604c978172 0x1afa64cc015035e)) (q (w 0x18943e94c9b97b2 0x327e033823c993b 0x11ac237838d14c5 0x32861bd855894c7) (w 0x446364ca38a56 0x31ec10d858298db 0x329e0da8c96994b 0xafa654c39b0965)))))))) (q (q (q (q (q (q (q (w 0x6c46444cab836e 0x1832656c2c1058a 0x1d2c59bc49d166e 0x32be3af88f30dce) (w 0x17c63ee85f10fb5 0x321a658c26d0569 0x321a659ca4d14b2 0x23a265ac2d905ba)) (q (w 0x206265bc12d0a1e 0x1eca65cc85f0346 0xe844344cbb81a6 0x38465d4cbd90b2) (w 0x35c07087a49977 0x13ec27e87ce997f 0x68c050879a9983 0x51c0a587749987))) (q (q (w 0x331e43d8198998b 0x252a4cbc9970459 0x1f2c05080470346 0x33263c6876d1072) (w 0x257e116895f07dd 0x227a4f3c9e70c3d 0x12b2665c8290346 0x333621c8a6d14c6)) (q (w 0x333e1c78395115d 0x23665e2805111b1 0x28da50dc4ff1435 0x3346117822b0056) (w 0x1672669c4711725 0x17bc37b459d83ea 0x29844904cd59906 0xd1266bc43918b6)))) (q (q (q (w 0x5241a14cd98496 0xbc0f64cdb859e 0x169a66ec2fb05fa 0x14442c43dd87ba) (w 0x3386028894a99bf 0x96a5b4c6e316d1 0x74412d4ce3839e 0x173a672c07b00ee)) (q (w 0x64c53c4ce784fe 0x88410d807a94f3 0x33a60d5823a80f7 0x2aa2675c4c10d71) (w 0x76c2bb4aa9864a 0x33be5ec874099db 0x2652678c02b03dd 0x130435f48099012))) (q (q (w 0x33bc2ec4cf3898a 0x76c63d4cef851e 0x8ac678822e99eb 0x33ae2628cea99e3) (w 0x4da67bc1b91625 0xf242cc4cf980ba 0x33ee51c85748b33 0xda267ec4bb0a15)) (q (w 0x2bba362c6370d8a 0x19c5024cff8806 0x340e0da823a9a03 0x31b46814d0580ce) (w 0x341e0088a869a07 0x3142684c0dd0c51 0x33ec5724c51835a 0x5445a14d0b8b1a))))) (q (q (q (q (w 0xec42c24d0d89f2 0x34461c085449a1f 0x127a689c40314c9 0x2cda68ac60f0ade) (w 0x8d259bc9891352 0x345e15c80430336 0x342267ec41719f9 0x12ec5d24d0981b2)) (q (w 0x326a68cc4f901c2 0x12f458a4d1b8826 0x176e22185da9a3b 0x24a336c66d0c65) (w 0x239459840938896 0x239625e89948897 0x347e11881210571 0x18a2690cd090c65))) (q (q (w 0x149c2a34d238146 0x284e0f28a129a4b 0x170a693c6ab0681 0x148c2edc5bf0bb6) (w 0x18cc31c86690e82 0x34a602686348a47 0x158a0eec1dd0455 0x8342d985b1070e)) (q (w 0x38459b4d2b8412 0x34b607089810976 0x34be107821b0b09 0xbfc17d808917b5) (w 0xd9420483ec9a63 0xeb636686bf075a 0x246a699c26919b9 0x7545884d35884a)))) (q (q (q (w 0x34de1cd83fa9623 0x2ea269cc3650a89 0x1444994d3b8496 0x34fe04e82c49a7b) (w 0x21d213bc74704ed 0xcea3a3c8ad0976 0x350618783150422 0x3a6318865301d1)) (q (w 0xca6a1c0670475 0x10c0cd82270476 0x22413b4d45847e 0x19c61d42778302) (w 0xb3412883469877 0x352625d860c9a8f 0x1ec22cfc59f0b09 0xb2c3194d4b8656))) (q (q (w 0x32560fb8c949a9b 0x1dc26a7c1f50b3d 0x15626a8c417081a 0x1244754d538ace) (w 0x2d2625d8b489aab 0x355e0f882570471 0x20a262bcc570f91 0x1440944d599412)) (q (w 0x357612589b69ab7 0x260a2cdc59b1a1d 0x15f45c549838346 0x2c061258b008afb) (w 0x2c04277c4ef1789 0x10344f88bc49717 0x357e1d08ab29a1f 0x35863c084bb0ee5)))))) (q (q (q (q (q (w 0x24aa626cc4d0fc1 0x2fda6b1cbc512b2 0x130c35f4bf78d72 0x98c34d4d65898e) (w 0x2cce0d88b329acf 0x1d3c32082251265 0x38418f875f1752 0x66c16482c49ad3)) (q (w 0xbfa6b5c22f068e 0x1ac43508345044a 0x26a41e0849e9adb 0xf0625c8adb132a) (w 0x33ca483c9070d05 0xcac4564d6f9552 0x2b444154d718f82 0x35d601d81129ae7))) (q (q (w 0x2e02505ca0b1149 0x19440524d77866a 0xb5c13d8c80814b 0x35e61c38be08ca3) (w 0x39a6bdc26d0d35 0x39e04586310ca6 0x18c6131809d15d1 0x194e0ad81630ec9)) (q (w 0x12726bec1bb0a55 0x21821d1c49f0746 0x25645e24d7f8b1a 0x360e04b80ce9b03) (w 0x2f3a6c2c15b0f61 0x12ec4384bcf82b6 0x39431a4d87914e 0x10c1fd40e381c6)))) (q (q (q (w 0x12c625a84b081cb 0x662181c1e50605 0x68c633420f841e 0x20fc0f288a49b13) (w 0x12f44b08c229b17 0x210449987e09847 0x20bc02887ca9b1b 0x36462068c229b1f)) (q (w 0x364e0a881610f09 0x36560a581450f05 0x36543c281570f49 0x36460288d9082af) (w 0x21926cac86d0331 0x36662858d97881a 0x57e0a7815f0f09 0x57c3b3814b0ec5))) (q (q (w 0x366e6bf886682bf 0x36764338d7f0c1d 0x44408b845b0131 0x367e0078a868223) (w 0x2c9252fca5f0589 0x363443b4da188ae 0x210407088769b1b 0x36960238d609b47)) (q (w 0x2b026d3c7fd08d9 0x1444024da980b6 0xdd44448da6900b 0x36ae00a8c709b4f) (w 0x36b6118802f024d 0x36b26d3c5431b4d 0x1d7c30f86410d0a 0x63c5994dad809a))))) (q (q (q (q (w 0x36be29e85529667 0x1f026d8c37508d9 0x364643288751b22 0x270a6d9c3751231) (w 0x105c31e4db5876a 0x36e62c687589b6f 0x6c60d881d30aa9 0x662496c92d0459)) (q (w 0x105c3b24dbb8f72 0x36fe63681389b7b 0x1ea1f2c1bb07c9 0x1ee2d185a107aa) (w 0x155a584c0b31611 0x10e462d4dc18b92 0x1dfc02588649b87 0x129e1e684a69b8b))) (q (q (w 0x3052110c22107b9 0x13d468e43dd89f6 0x338627f8ce0982b 0x1c4267ec4f519f9) (w 0x5fc56147118a6a 0x17a60bf85e89587 0x2e922ccc5370b31 0x13dc46c44f989f2)) (q (w 0x2e960c48d2a91b3 0x20024fbc18113ed 0x13d4611480189fe 0x112e27f844a9847) (w 0x312268ec4f51a59 0x13d45a44c4989f6 0x5160a28c2289eb 0xeb21d1c4fb0745)))) (q (q (q (w 0x103c1f743ad89ee 0x2dc0788c1889ef 0x85610a819889f7 0x21fa5a4c0b71b7d) (w 0x51c3b24c198b1a 0x5060a08784828f 0x51e0a0813f028d 0x31ea2dec4110b79)) (q (w 0x6a44cd421f843e 0x308e0db8c709337 0x1ed2139c00504e5 0xd8c5a7413f827e) (w 0x34ae0ed82fe969f 0x10e452e8a7315d5 0x369c0e68daa9a5b 0x16f20e6c8ff1626))) (q (q (w 0x34c17e45bd849a 0xb1a6d3c32311ff 0xd826d5c5fb1b82 0x54c3b34b95972a) (w 0x5060a381410f4a 0x6620a3c4bd10e9 0x92c115415383e2 0x37060b0878c9b7f)) (q (w 0x2ec26e3c05d158d 0xc5c4ff4dc981d6 0x5443d249ff83b6 0x5443e74dcb82b6) (w 0x373e26e84ac9b9b 0x326a6e8c1510fb1 0x1a6c20a843f0512 0x30541a18aab0782))))))) (q (q (q (q (q (q (w 0x12f45e780d711ca 0x1b9c47986ab063a 0x12ec40448e58ebe 0x23cc3a58ba9063e) (w 0x2f3e26e87c09013 0x12aa175c71705d5 0x5843b14c9b896a 0x31243e74dd382c6)) (q (w 0x148463f4dd58fb6 0x37663a484e89baf 0x34726edc1510fad 0xbf26eec969063e) (w 0x1ac43508343121e 0x243e0b78b088d43 0x5a409c4ddf825a 0x4b407b80f91bc3))) (q (q (w 0x1f4427f88569bc7 0xde42964cc19982 0x270e1da8a1f1386 0x17aa641cc830a09) (w 0x28d44f184790c46 0x17ae629812d1726 0x28d61d783f707f5 0x29ca6f2c6230259)) (q (w 0x37a60968de7912a 0x314c6f484191469 0x11b4096852b0bd6 0x340251ac0b906ee) (w 0x13fc42e4d01836a 0x10cc5d144ff8fae 0x4b45398aeb08da 0x37b662989be9bd7)))) (q (q (q (w 0x27c4a24a35946a 0x8b409186e103ce 0x1cd434286631472 0x93429085c30e72) (w 0x229445487a10fbe 0x214c3bf889f115a 0x50413188110fee 0x3440778043058e)) (q (w 0x12bc20d83fb14ce 0xefc2688419075e 0x17ac2498c531bd2 0xf846f28a350a56) (w 0x29d4214812d17ea 0x48e05c837708da 0x48c033851507fd 0x2e4096837708da))) (q (q (w 0x8f40e781528247 0x48c4df41418476 0x12a41fd412398a6 0x287423686870a2e) (w 0x4b41bb8a7500ca 0x3c4343441b8172 0x2e40da80631766 0x4b41fb863a89a3)) (q (w 0x1c5409d45178172 0x29a231dc12d01e2 0x48c31d8bb30a2e 0x48e29585eb0172) (w 0xdec21c852f0ab5 0x48e09181bb0ed2 0x10e452e89d11bd5 0x188c5b14517825a))))) (q (q (q (q (w 0x13fe0968deb09fe 0x17ae096897915dd 0xd7c1ae83b3137e 0x145c2968c5309fe) (w 0x225227fc0b90246 0x26d434c473598a6 0x12c4ef4699907e 0xb243bf88651022)) (q (w 0x4f434c82630582 0x2ecc1fb819b0272 0x188c06880f101da 0x22d439a8deb1286) (w 0x13fc6ef841b09a2 0x48c28b8c53025a 0x32b414243f78172 0x17ec0c7818d0586))) (q (q (w 0x11fc20dc53d0ad6 0x6ec586837b0ab2 0x2e4091851707ee 0x2e8a091cc53025a) (w 0x29cc575846d086a 0x48c4de43f7825a 0x6bc0cc44d198a6 0x320c5438a79170e)) (q (w 0x1a1c6f1850504fe 0x4b41bb806517ea 0x13fe05c812318a6 0x2e40918de30d0d) (w 0x1a666298a848a2f 0x14ac27f87358246 0x10ec53a44ff89a2 0x2e434c873995f2)))) (q (q (q (w 0x145a27fc4ff0246 0x2a0c03287390dee 0x14ac26884ff0a82 0x17aa268c0b90246) (w 0xfdc39a835d0762 0x145a1fbc4d10172 0x13f463a87d700c6 0x65429f886d0dee)) (q (w 0x48c1fb853b0a82 0x1ce454243f789a2 0x2e40918c5307ee 0x15642fd82c287ef) (w 0xf92161cb130b92 0x2e41618cc11b56 0x11e421d837b0376 0x1da4091812d161a))) (q (q (w 0x1184592412387ee 0x12aa161c48108f2 0x114c06343e594fa 0x24ac125894887ef) (w 0x13f6125822e89a3 0x16c227fcdaf0ff9 0x10cc4bc45178496 0x1a665888b328bf7)) (q (w 0xdc4375c8130dd5 0x4b444a8c8a8e6b 0x1ff65f284aa8faf 0x37b409686250fae) (w 0x379a3ebcded11d2 0x252609689458902 0xf94219889512f1 0x1f5c20c89490c4a)))))) (q (q (q (q (q (w 0x29ca1f2c12d1bda 0x8fc11b47d78762 0x11e43eb85ea9293 0x18941f289bc8bd7) (w 0x10d457543e5825a 0x11fc44a83608faf 0x32dc6f649bd8902 0x14441f249bf87ca)) (q (w 0x2d2a1f2c9bf025a 0x14463a48b2514f6 0x16f223fc47f11d1 0x1dfc408883f0096) (w 0x16f643288ad114a 0xf924dfc1590ec5 0x18c2de49df964e 0x2d431d89df0272))) (q (q (w 0x188c28c8a8507ca 0x84c01e45bd825a 0x1c9a01ec58507be 0x22a441f87c102aa) (w 0x10e406880f101da 0x26f43d08a5d1286 0xf940918d59006a 0x16f409684790906)) (q (w 0x104407f45bd950a 0x18ee09584ac81ff 0x32428e845b14b5 0xb246ac80ab02da) (w 0x22541f28123025a 0x2ac412a80fe8193 0x5a40b787c10efe 0xf94096851d027a)))) (q (q (q (w 0x379445680c9099e 0x4b44328895114a 0xecc01e40ff8b7a 0xf9431d846a807b) (w 0x1abc579803c88b7 0x2ac412a841106c2 0x116c3e0877f0866 0x147409e816902de)) (q (w 0x32444a83e5025a 0x22542678de5115a 0x16f409680ff10ca 0x3260558dc6807b) (w 0x2ac5b784a50269 0xf601e8a8481ff 0x116e0aa815d0ec9 0x12961f283771825))) (q (q (w 0x22943e083490efd 0x23a21a4c875115a 0x16f6096803d0a32 0x287231dcb2307c9) (w 0x23a431d852b0586 0xf940968623007a 0x3fc1f242c38b7a 0x4dc25383fc81ff)) (q (w 0x17c1a4413787ca 0x2fc407f81371412 0xf9401a86230a3a 0x4b401e85bd0246) (w 0x26fc3c140ff8586 0x4e42318918826f 0xd26096847907ca 0x227c408815d13d9))))) (q (q (q (q (w 0x10c02f87a10efe 0x120c2528a090692 0xb0c29781cd01fe 0x48c1f28035007a) (w 0x3fe44a85bd025a 0xf407f85eb11d1 0xf207fc895025a 0x322c3fe412391d2)) (q (w 0x3fc44a84cf0246 0x287201ec03d025a 0x11fc09640ff814e 0xf92091ca85007a) (w 0xd6c1ab8deb016a 0x22ba01ec03d0246 0x324442041238d26 0xf2161c7ad1076))) (q (q (w 0x2d5a01ec12d0c4a 0xd260558bf50026 0x146c23fc0b5183d 0xf41f2812d0a2a) (w 0x4b605a8bde807b 0x31c066829d0135 0x12961ea858087cb 0x21da09bc45b026d)) (q (w 0x116e45388671892 0x239a2deca4f10e1 0x50c3b245eb8026 0x2abc3ed463b829a) (w 0x1272349c7d10f9e 0x1e02393c03d01c2 0x17ac34347fd8092 0x1e5466287d29023)))) (q (q (q (w 0x1444c1415f82be 0x1f6c412889b11cf 0x373442c49bd807a 0x277e0a8887e937f) (w 0x9d24f6c1630ee5 0x5443e84a35810a 0x29764ef87da94b7 0x1dd253ec9651891)) (q (w 0x2d2454e4a8382ce 0x5243c14a858592 0x312417a8a4e95e7 0x28e4373874b0aee) (w 0x1634572875f11e6 0x5843ce4b11807a 0x2d2e01e8aaa9667 0x1db24afc04b12bd))) (q (q (w 0x2e8e6e081631512 0x2f7e01e8d67195d 0x14a41ec874909e1 0x2844644be59706) (w 0x31aa464c03d19b6 0x260459b4c138a76 0x314e01e8ba89303 0xd661ab835909d1)) (q (w 0x1dd2635c429155d 0x322e6e9879502ba 0x2ec25acc05d16b1 0x31ac5754c91827a) (w 0x1b8c6244c6b90ce 0x68c3408230995b 0xf646ec4caf807a 0x260265bcb830a52)))))))))) (q (q (q (q (q (w 0x260635586ad1206 0x101420487fb17c1 0x26543598989088e 0x187c56d84f515a2) (w 0x231469e4cc1807a 0x25845984cc58d56 0x116a4b0c03d081e 0xc7c6ce445b91be)) (q (w 0x36ae18f8bde9acf 0x2b5a588c3a11621 0x9543bd4daf8156 0x2c4658887da9b9b) (w 0x19124e8c9d11729 0x3846d54645807a 0x307e0818c1e972b 0x3843ef871504bd))) (q (q (w 0x12d418f8bdf01a2 0x1c5601e898084bf 0x4ce05585eb0265 0x58406887df0f42) (w 0x20245ef8ddd027a 0x220c01e831f15b6 0x317a12fc4b504be 0x21d24c0c1970a76)) (q (w 0x36bc3ce425f84be 0x163443f880902c2 0x2b6c4c4831f0c1e 0x359c3128b11007a) (w 0x36ac56d80e11312 0x2f7e01e825f096a 0x2f9465b853f17e1 0x97c5ef8b830da6)))) (q (q (q (w 0x202664888088da7 0x10a4557862510fe 0xc7c30685d30b96 0x359c06880e11622) (w 0x12d412f8dab0a56 0xf43698adb1312 0x2c465ca87ce8c1b 0x202601e880910b1)) (q (w 0x59466089371171 0xf430f86b3027a 0xd3401a8bb11012 0x127406888110932) (w 0x2b6c4d48aeb0852 0x16dc25a831f007a 0x202612f862509da 0xa2c5f083891a71))) (q (q (w 0x161428f81db05f6 0x1d5427a84470b02 0xe6c1ce83d9063e 0x13a43ec87cd0fa6) (w 0x10a422787270932 0x2c44575803d096a 0x1c1430686251012 0x2b6c3ad86431352)) (q (w 0x16dc25a86d30c3e 0x97a27ac03d04be 0xd8c59d425f8c4a 0x27541ee857316a6) (w 0x1d2c3a889a513ba 0xe84527858d081a 0x2dc60f88108c1b 0x1d4616f8c808da7))))) (q (q (q (q (w 0x2026527896f1891 0x196c408c9691a39 0x52c05088d8926f 0x236601e89948297) (w 0x25044b7c5eb1631 0xf6c46c813d13da 0x2bac22784e907a6 0x97c434840d096a)) (q (w 0x2c7212fc4f510ae 0x13d601e8151160a 0x2c524f6c03d16f9 0x189445648df91be) (w 0x3440994b0584be 0x4f40b0849d0f46 0x12d456d89951352 0x2c1c3f04133807a))) (q (q (w 0x2bac20684290266 0x21dc25a8b05110a 0x4ce01e825f10ce 0x4ca12fc14315e5) (w 0x3446d54af38a1e 0x2c160b280ab026a 0x2c146d580e10fbd 0x115424884ed096a)) (q (w 0x21d40998af306b2 0x359c0b08b96960b 0x2c1e01e88590f22 0x262430787551831) (w 0x232a588c03d15b6 0x440fc80c5058e 0x2db42e48063000e 0x161409a8139020e)))) (w 0x31605581650b02 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(17,972878685924491417),(22,6775141880085588885621298107613254),(25,11677712430),(26,12215115830),(27,37782510941179011878223904),(30,95),(61,9298226494914899878030),(64,37782916774041237999452192),(70,1094495120471482569),(71,127242468005662085500534803),(73,10183021592041931055122),(82,1765440742353985554),(86,12282306713),(98,41210997079244810504903597236757438617),(100,96217938993297),(113,14942272563558670942235),(114,936862535504150543),(115,205517995937372218446829543434),(116,222849156487367541195838472202),(127,113810192195737),(136,56826155070416369027842188),(138,66498447071048940483936400),(145,73450766964291902237212876),(150,13892837530),(151,127008760971415),(152,113808983597131),(153,76171292748756839762083899),(155,85772108693537),(159,8264843959342521901081),(160,68915671633582329186009230),(162,3579078221848289452046),(163,1117012560865632285),(165,29319845682378930330525721),(169,8412557569709665771688),(171,711654513232846881),(175,1008893188151312417),(197,14905419600110310195234),(207,2089335797133173826439968242941962),(210,1324114368627277863),(211,472934040799199271),(216,1040455771018895529),(224,123155906691105),(230,136354945843407),(238,11142099159290017587238),(245,10994520702001000833034),(246,10994736874783114616842),(247,10994736881380184383498),(263,1026919682966642856),(266,1067478468093370536),(271,9298226495469085237418),(272,16913375373),(302,11879694480),(303,85772107784223),(313,163425616602537183590800834570),(314,282280554095039643588122443794),(315,34456821090472030252523530),(331,116560246309013),(337,1135043461982617789),(353,114857251076347499066916922),(372,136351858475160),(373,423369154452783121),(384,1360181105307025455),(385,94904624852840169098043423),(420,15100797081),(426,14499591248083033849922),(428,1135030266232520905),(435,179225630408775),(436,179227241021511),(438,8523422699330979070151),(453,8670996655768945770638),(465,7017998479299053705295269300813850),(468,12175256455500821782538),(469,12175328513094859710474),(470,4549806655356813774617112663118893514687528970),(476,1053962723422486682),(480,3579091738697572548634),(487,129207784546474),(488,111611974123661),(494,12322906976431257542726),(498,65289816399338940839149704),(500,75264635318065311360942248),(501,9298217483319410770074),(506,8486511180284925698087),(507,65289853522512868277403784),(508,11585118260682304167978),(525,5030636815113080754897255318995094),(527,109417084843002236905455690),(529,1026944424327389329),(530,11812593815),(535,1522266157712302098),(536,1801502528748806162),(549,355801964828901393),(552,1135041812513841332),(555,133605831155925),(557,623992510003987340192511655962),(558,73752592536779443454320793),(559,1026940026213752974),(564,118761349890119),(575,14496825503),(581,1026944424662892697),(583,32342381650910976496230442),(593,1612398074918617126),(594,1058470171273437386),(595,128657693171867),(600,986403780672307293),(615,1026944424931451080),(616,252227420206399502),(618,9335079442422691348680),(626,1139544310682984601),(630,1135030266232520860),(631,1661881594988322848),(634,29319845736435871566487583),(635,100948885029553636389298190),(636,29319845686869884500394006),(637,8929066405422263689371),(638,166029410222094),(639,1117019716349272262),(642,133603213639863),(643,1139539913509396685),(648,623996742166823856652758524104),(651,202317388120111),(657,503638508409663170661393010583121042931746),(658,194621209362531),(659,194621209395299),(661,15705358563),(662,16242229475),(663,16242262243),(679,8597223188622178967702),(680,133056142303399),(689,1621353597059530792),(692,10067058759),(693,136355079848104),(702,130305953980587),(711,18112901908010467452966108524538298402),(714,1657393389329047629),(716,307042076882487431396084695084),(717,1139539912234213546),(718,1139539913509134509),(719,1058458625931321514),(720,138554371817676),(721,138554371817644),(722,130307833036972),(723,138554371571884),(734,114856586921469712085499964),(736,1878064824006098994),(748,1675403390463148084),(749,112443752373284640605503538),(753,139104530219221),(754,1139544311555645621),(755,1117027414004367540),(756,247606446115881703097323814922),(757,1769615),(760,1040418382992457758),(765,8412728727938398822607),(772,63140865383266934065693321275441217602),(774,571966081029748775686446374972),(776,1139545412208287850),(781,76473524203656097062863002),(783,3539038),(788,1751936541212688394),(789,4612167954170420625456),(790,1769950939722170378),(791,30226429389155004641198104),(792,806227352735907895),(793,14315123789751604543522),(794,1823994135250616330),(795,1842008533760098314),(796,15089887040847405711394),(797,85771570913311),(798,1657393389530382384),(799,1445681871819456526),(800,3514655),(801,3547451),(802,37782879880570134554337340),(803,3186959),(805,193138595101796551330933891082),(806,14647165183078376472610),(808,133602945179801),(809,85771571437601),(811,927841585306673206),(812,3023135),(815,2744607),(816,2213875032012842336282),(817,3547423),(818,14794739135668052885538),(819,74955503988154381854113816),(820,3187043),(821,3187015),(822,10884029392041627942946),(823,133606032556210),(824,3186987),(825,3219787),(828,3350827),(829,15089733922307694649371),(830,15503999119),(832,2482270),(834,3547439),(835,100615985512590),(836,13355924648406880313355),(838,3383607),(839,13651113095330943262770),(840,3449143),(841,70730204155700334916419614),(842,3547447),(844,8929264587446643253417),(845,423371354281492506),(846,927828394320977935),(847,113261375897646),(848,129361814882669232803545114),(849,13208332681418425950255),(851,3350845),(852,136355885244595),(857,3547457),(858,2515266406971510306941989988876316),(859,1657381842778980369),(860,14942313105852063088706),(861,27808651491856696322809878),(862,125359158403281),(863,15052993570294320398402),(864,1058466322915647630),(866,30830265051111517839310858),(867,127008761307319),(868,1418702609883955260),(869,12212194965348715659298),(871,1040456872140914830),(873,995414277186904221),(874,3514703),(876,3187027),(877,15503917209),(880,1630371791766306890),(881,2842911),(883,3514715),(885,1040455773233684678),(887,1441184320109936669),(891,1099011914909311159),(892,15101239506),(894,1053945129088696474),(896,61057653792546199668441134),(897,136903023099982),(898,3449191),(899,11585073225236054728730),(901,68916298818366239090573448),(904,31738066224962816010682402),(905,2974017),(906,794830952076856124832513220634),(907,2629726),(909,133055537922191),(912,563008783602286640),(915,12765561280206010277919),(916,1441182120482701337),(919,1950085030084952078),(920,3416435),(921,3449203),(922,127008761381065),(923,3039585),(924,133055538389142),(929,486432744248049696),(930,14497234967),(931,1135043460169736285),(932,133605831188693),(934,3121246),(935,423371354281426970),(936,136901480038553),(938,53332488683599),(939,436900846807670816),(940,563013732344250460),(941,3440734),(942,9298276039463032791218),(943,3506270),(944,133605831123122),(948,15503868087),(964,824246703410585742),(980,127558852665527),(995,436900844592824345),(1003,16309223637),(1009,8929070911221921120426),(1021,14020966716625668972576),(1022,9297807599670978142223),(1024,355810211233259542),(1026,29319698108436786014584863),(1027,127008761381062),(1028,37782879880570134352855066),(1029,133055538471123),(1030,13960339601),(1032,1032515439619671655611281924127),(1033,14497136807),(1092,15369625702),(1111,133605361385670),(1112,1008901983707070513),(1113,13429788191944845393964),(1114,11678122033),(1115,1504255607157899334),(1116,1441220604195176480),(1117,2892063),(1118,113813011112078),(1119,16644177969),(1120,1067478470241165512),(1121,3383599),(1122,3383583),(1123,2629919),(1124,2213857004418918203417),(1125,136351858475181),(1126,10551947470165694996502),(1127,86447346669393529881239574),(1128,1058459725644046478),(1129,1058459725644292241),(1130,157783677075488),(1131,102816283074587),(1132,53332488618016),(1133,1135011021960085660),(1134,8264979067335235330075),(1135,3468402267056396263453),(1136,1094503917638443206),(1137,1008892086827352125),(1138,2028481149145902771803269584125981),(1139,31133308198777168998031391),(1140,14497218767),(1141,423355959239426062),(1142,16980574304),(1143,8670987640872774353070),(1144,125358889861273),(1145,3383390),(1146,1585320401054597151),(1147,8486484160886587252763),(1148,423370803921633306),(1149,29319698112917294823981078),(1150,4612122917624390877215),(1151,11584825526706189361181),(1152,436900846807679008),(1153,3383611),(1154,711647912471961630),(1155,11179163809515064459296),(1156,3481959),(1157,4243233078744483151910),(1158,1058466873409683663),(1159,123707340349585),(1160,74962366992199753001402566),(1161,133605428519114),(1162,114363102445719),(1163,1441220604195110944),(1164,8412692695292820635790),(1165,1040432681274695830),(1166,563008784273490000),(1167,1026937277300465809),(1168,1058448728514674830),(1169,11142297321521979711530),(1170,101167352111254),(1171,1135030261869445181),(1172,1094478076094898346),(1173,175925618925600),(1174,232747236229669978938445873166),(1175,101167351095319),(1176,108205613165563492789141574),(1177,10551947470165694996494),(1178,10551974509357457203214),(1179,710651029405472784137509625887),(1180,1026944424931451097),(1181,127558852591791),(1182,1013406134097330321),(1183,1441220604195176496),(1184,981868288160776225),(1185,1058469622188712090),(1186,15101272268),(1187,7490080713748104462364),(1188,96218677297201),(1189,232747236229651964539936358414),(1190,309517654397566396361548759069),(1191,87971601793177),(1192,14315123789751940145186),(1193,932341340871843994),(1194,123705729695897),(1195,3514721),(1196,2892097),(1197,837748699420827695),(1198,3481935),(1199,232756908816962640674497576977),(1200,29319845682366284873023505),(1201,14942272563556993196059),(1202,3383643),(1203,2892123),(1204,3416379),(1205,2580767),(1206,87421711761561),(1207,7969930276536218427532),(1208,127007553347786),(1209,1139531116141191322),(1210,3481903),(1211,1396217593001721878),(1212,1026944424327389391),(1213,11031603344631304355874),(1214,2629943),(1215,1441184319573041169),(1216,1135043461848539314),(1217,3800452647788931833870),(1218,1040432131183337622),(1219,2213861520664204410902),(1220,3416445),(1221,932341340804694166),(1222,932341891634380959),(1223,14315123807345938333762),(1224,1135006073687965820),(1225,16309330098),(1226,436900847076114464),(1227,1589797059895312398),(1228,29319919527920163138961440),(1229,8670811988390934077609),(1230,1062978718233223343),(1231,1139547611231699122),(1232,1094504467595583658),(1233,2213825487468333629454),(1234,3383631),(1235,2892111),(1236,3416411),(1237,127007553347726),(1238,114363102470286),(1239,93698170950993854387904562),(1240,1044962120432017583),(1241,1040432130981970062),(1242,138548934582331),(1243,51681073430560),(1244,563001633689305117),(1245,1135035759427665981),(1246,579425458335512279681155334191),(1247,1008919576832491553),(1248,28411823012470417455759374),(1249,73148683042801838890270862),(1250,8633787858466026315806),(1251,8634058125027915120782),(1252,8634085096041432768608),(1253,125358218535071),(1254,66196252509633430609363084),(1255,8265123215508995563547),(1256,8966158070098249269452),(1257,8265118739953760731278),(1258,3481969),(1259,1135030266030686301),(1260,138554371612844),(1261,123159598211216),(1262,3383659),(1263,1053965465220816927),(1264,120410080493651),(1265,134156727894235),(1266,3689727159996663791687),(1267,423364756406353958),(1268,932336392398291080),(1269,8486484158686758821927),(1270,124829560305550052312080458),(1271,65289669010057027776749704),(1272,194070782279728),(1273,102816753819802),(1274,842261101920100502),(1275,247607957310063223078939590666),(1276,247607957051759260403119570954),(1277,264949393987766175309473579026),(1278,6899798441129872670736),(1279,6973639401789924311054),(1280,114363102060686),(1281,106390084249006641569333277),(1282,1053944579131490446),(1283,11437499272096421175334),(1284,136349642858551),(1285,1117021362932006955),(1286,232749654376484134973912326158),(1287,9298212923638247186507),(1288,1504255607157899278),(1289,3948026603128125538351),(1290,990912328639144095),(1291,563001634427650090),(1292,19949416053143706691321866),(1293,23879015370781403396653070),(1294,113810192195734),(1295,1058466322848465038),(1296,986391134678106271),(1297,100617059295386),(1298,96218408665131),(1299,96218006151318),(1300,1058448728581857422),(1301,932342440987377806),(1302,133605831172274),(1303,96218006151321),(1304,11812593834),(1305,13651108582383788974135),(1306,282280554095039643588122443799),(1307,2028404386888390116774549011972106),(1308,3481963),(1309,103915594293390),(1310,96218677321870),(1311,3416427),(1312,102816149790893),(1313,1094498968963334326),(1314,136901412487222),(1315,810742502202261534),(1316,103915594293407),(1317,1094503917571063974),(1318,102816753819818),(1319,1711436585058926652),(1320,102816282927131),(1321,118761148981398),(1322,114363102445735),(1323,127007486197935),(1324,101716571013289),(1325,981871586695659553),(1326,1053965468711075873),(1327,115461070446742),(1328,1720487),(1329,1026942225169875094),(1330,936862535503962271),(1331,114363102478503),(1332,14496882838),(1333,14094508182),(1334,120410617782426),(1335,99517681959056),(1336,123709353934998),(1337,125359426838732),(1338,14094557334),(1339,4612167947571941343249),(1340,136351858401432),(1341,1026942225236975816),(1342,15237492540627860709402),(1343,1914089222441615402),(1344,932356186829086879),(1345,8264866511983597060112),(1346,8265118714112619839545),(1347,1094477526070509718),(1348,10671562897),(1349,1094477526070542490),(1350,76473487157030168680571050),(1351,1013397337668722830),(1352,7969898751338826875028),(1353,837765749569536142),(1354,133605361385622),(1355,1139539913509036205),(1356,125358017396889),(1357,1630397080600928354),(1358,1008925625757204537),(1359,1058466322915647686),(1360,6715263390866586460175),(1361,6715398548333900587023),(1362,842269349196808334),(1363,1094498968359362743),(1364,15089999657227509891106),(1365,436900847076180000),(1366,423388948615282714),(1367,481935743771099215),(1368,1441220603993653277),(1369,12765709902292852490266),(1370,7505387856700126030729720984199195),(1371,8412665670396320243912),(1372,936845490254913676),(1373,127007687565462),(1374,29319698112943136233275424),(1375,12802477288001505001504),(1376,125358218330254),(1377,247605539200129040543652315146),(1378,1139539913509298381),(1379,716156463458951310),(1380,136355079987377),(1381,1441216206215749664),(1382,522480785271013458),(1383,1657384043413250121),(1384,563003285842886688),(1385,102815746965565),(1386,1657384043480358991),(1387,15503917206),(1388,3468397745861227175958),(1389,3407966),(1390,4612154436773059362848),(1391,109416789780675346681192522),(1392,1855551773738893372),(1393,15571149026),(1394,3473502),(1395,87421510402081),(1396,423369154989801494),(1397,1769682),(1398,436900847076179993),(1399,13960339658),(1400,113813011087511),(1401,76171292766772887673225275),(1402,136904500256972),(1403,1810645),(1404,14295883926),(1405,1720409),(1406,13356171447),(1407,112443752373284640605765714),(1408,1657384043010449455),(1409,15100919854),(1410,623996742166760800759074234427),(1411,41875428505731507375282841557502902331),(1412,100616052662417),(1413,118759538180246),(1414,15503917239),(1415,824256049930616982),(1416,70730425151801365461852220),(1417,127008761307302),(1418,104575551798932480008347677),(1419,75264598406563314047271062),(1421,128108541313191),(1422,12765561280205473407007),(1423,1058466873409683661),(1424,12765845008632473411666),(1425,127007553347743),(1426,9298276039463033012434),(1427,10738720913),(1428,1121530463204868153),(1429,8707921672962785788108),(1430,103915862737067),(1431,127008090243279),(1432,10551893412126692425745),(1433,1053925882802741281),(1434,9298276040561604878514),(1435,8458366497383650343857979038072858),(1436,145657470096019569166547312004427082432546),(1438,11745353882),(1439,423355959239458838),(1440,238048294404128),(1441,51681073496096),(1442,114852565067372739238002739),(1443,100616052662426),(1444,101167351988383),(1445,53332488683552),(1446,1135036313881903306),(1447,14496096279),(1448,129758144053347),(1449,13577366647034503503951),(1450,8375664079363223412878),(1451,123705729687694),(1452,96218006151313),(1453,113811735707807),(1454,309517956149306867213540851746),(1455,1657393389530579024),(1456,120960976511003),(1457,9298217483321558556876),(1458,14496194583),(1459,468418345470132256),(1460,10588994098295986184221),(1461,544757697290793403921059741836),(1462,14094090383),(1463,118761349963929),(1464,1139536064882999453),(1465,1666456664415027250),(1466,1121529362753642697),(1467,1441205211099496473),(1468,1711436585663029340),(1469,720663361889706126),(1471,1089990971088339142),(1472,8966176069101918019757),(1473,73450951463264434129682638),(1474,118760544854169),(1475,1139544311555596466),(1476,8296332500252484433236495423520786),(1477,3984933619667954950176),(1478,1378133375638200343),(1479,62871706699349633019265160),(1480,1630361895557636173),(1481,16309248216),(1484,11843246596168608317472),(1485,986391685037965469),(1486,133053592027315),(1487,1089973926376063130),(1488,14497161366),(1489,837756948375355425),(1490,1657522581810946093),(1491,226503153811488),(1492,563001634427633696),(1493,1094477526137757862),(1494,833262149740863630),(1495,1026942225773822109),(1496,10738720922),(1497,1089973376687325334),(1498,86441664338046867269173273),(1499,2150183021712667094620374800023562),(1500,15503917215),(1501,14497136799),(1502,14497161375),(1503,130306826453197),(1504,1135026963334570077),(1505,1094478076094898330),(1506,1585320401323024416),(1507,1121529911972421813),(1508,14497210449),(1509,1121523865060548665),(1510,8412701696994047139994),(1511,1139547059999432732),(1512,76473708738656327737770163),(1513,129207314809039),(1514,10671571086),(1515,1013397337601654926),(1516,1842027226665984034),(1517,282280554205729115229634494482),(1518,114363101986891),(1520,35365286459720864111280180),(1521,1026942225639629000),(1523,136905506963669),(1524,1058460275534569670),(1525,9187573047675716051094),(1526,14497210518),(1527,2150183023526277184971203076702218),(1528,1026944424931295389),(1529,1441184319908610073),(1530,123708346933398),(1531,2028448957264014187371642673815586),(1532,102816485294234),(1533,15100985398),(1534,12214829110),(1535,16980033590),(1536,1139531114798727325),(1537,96768768655505),(1538,1058449279075868826),(1539,1094503917571219669),(1540,109413152407694),(1541,1044962122311000233),(1542,12214255646),(1543,1013397337870123150),(1544,1013412731167154318),(1545,1058471821144867020),(1546,12765583798204147130397),(1547,8670987648019868377263),(1548,1053965466496508000),(1549,819754099772031030),(1550,1121529913046163637),(1552,1040428282691272873),(1553,9150625516330956480680),(1554,1121505171148685462),(1555,833262699832221838),(1556,56524034363536096271450254),(1557,12282380463),(1558,102816082550941),(1559,13355966618),(1560,8486321992267675230262),(1561,16979836958),(1562,10604216350),(1563,1139513522210095274),(1564,1053929182612791326),(1565,127007485984943),(1566,1121523865061097589),(1567,96768768680081),(1568,96218677321873),(1569,481935193277063182),(1570,53332488683545),(1571,8043492043707663343646),(1572,12765628834750780792858),(1573,990912328639144093),(1574,9298140884736309698590),(1575,1094503917571219657),(1576,1121523315976298665),(1577,68723436552224),(1578,9298167934925336166493),(1579,7600878300365559554063),(1580,28723388447),(1581,1720463),(1582,130307833036971),(1583,9298276039463032750258),(1584,1089973376687399062),(1585,68917073743777711762178193),(1586,120410617364573),(1587,13208386729564038815782),(1588,96768767614991),(1589,76170296556971180673433691),(1590,12349530255),(1591,37782879903088682245521440),(1592,1117019716348870822),(1593,936862535235526801),(1594,8707921672960638042284),(1595,101167352111263),(1596,1008919575893114961),(1597,1135036313881641130),(1598,136351522848936),(1599,13355924648408021327914),(1601,9298276039463032807607),(1602,1026944424931434653),(1603,124806650757288),(1604,8412557571359201657000),(1605,123155504037921),(1606,129205167063215),(1607,990912328102273181),(1609,68915671624569631903293594),(1610,1058448728514674833),(1611,12349530278),(1612,8412557571909225906343),(1613,120410617757789),(1614,136899801645086),(1615,113811198918822),(1616,15571148966),(1617,128658431565990),(1618,1135036313881682090),(1619,12349530287),(1620,120410617364555),(1621,1040432681274720431),(1622,10588913034053053702170),(1623,463901001343385614),(1624,11437499272096421175318),(1625,8375664084311025746090),(1626,1121521114201645228),(1627,623995230714383416589069009102),(1628,8486430115490425069607),(1629,981870484633411611),(1630,8265123242997524987979),(1631,711654509138894875),(1633,69518842685763405895426071),(1634,97019654687312215718232095),(1635,1008905284121591904),(1636,313090685323162480354054090190139173494816),(1637,1117019163639275559),(1638,1094500068474699926),(1639,133606300934345),(1640,411077715929231053555777641852316439298066),(1641,16309248089),(1642,9298253512116429856951),(1643,1094503916765667503),(1644,175925887361056),(1645,1441184869798633497),(1646,777516413555760094553181634604),(1647,8265069139324829949967),(1648,23878056036510077672480790),(1649,101716705263788),(1650,62870562861605474578579596),(1651,1099011913835569335),(1652,96768768680078),(1653,122408351372412926619615298),(1654,1630397080600928330),(1655,35365286531782855188946978),(1656,747805852612901954708832616486),(1657,123315045737123898500644930),(1658,1135036313881641003),(1659,127008761307311),(1660,788217906391629969),(1661,1914089222441812010),(1662,12987070831177366765585),(1663,13893189713),(1664,1053956124741918895),(1665,101167352119471),(1666,113811735838895),(1667,1094477526070378639),(1668,14351864159359312584731),(1669,563008783870836778),(1670,53330340937759),(1671,3837359667078278545440),(1672,13208337187768711716937),(1673,932356185285451857),(1674,63145347823023719496319548222385512474),(1675,767576023550124882096065527823),(1676,309514329630138465305336471574),(1677,2028481146123219314910669719347234),(1679,6288294709540321106910483858055195),(1680,2028404386283927211470834052096027),(1681,117570471175457090184601610),(1682,108211921663782136115421222),(1683,226503422312496),(1684,122406174417886809864421391),(1685,1414224295265525786),(1686,1094503917369958619),(1687,129206173704365),(1688,52174511276858908223245567086349860904),(1689,6369414462570566893675908771987500),(1690,1040432681274704047),(1691,936862535235256395),(1693,563001634427625504),(1694,86441553765684210439553055),(1695,101167352037399),(1696,9298001285247925452954),(1697,113811266068646),(1698,51680335159311),(1699,1441182120080048145),(1700,14020088509750865256508),(1701,927827293534535741),(1702,117269494108169190139822114),(1703,1058458625931436205),(1704,113259362132049),(1705,1121523314097201318),(1706,3468343687822224572433),(1707,842269349196734606),(1708,136351656902713),(1709,86441664446142054620454934),(1710,51681073422368),(1711,104576695564622343550132250),(1712,9298140877039728304144),(1713,3579082724899838877728),(1714,123314123386407213708361757),(1716,37782400260703023943385119),(1717,792372905794208177751364730894),(1718,129357276573792385525563407),(1719,2535548817784198423396314847182882),(1720,138555109376061),(1721,76169041687463665823301664),(1722,66498483964537087903039633),(1723,9335147005211651268781),(1724,289712427452832603640900894772),(1725,4243174508307478405146),(1726,128658095661223),(1727,1053955570891857998),(1728,1445708812874539040),(1729,65289853400915678606860424),(1730,927827291655487521),(1731,9298212975316300472413),(1732,108203104088588605979025455),(1733,1117021362930966571),(1734,708177872841491411418101317646),(1735,7600896314764337471503),(1736,5030577385828178222144018270388255),(1737,86871619936289),(1738,981883686357368922),(1739,136353267064913),(1740,106394622638942783173001248),(1741,1135035762783133774),(1742,114857251076358489888112700),(1743,1094477526070509711),(1744,9298276039463033053394),(1745,9298140900131283918875),(1746,623987671570099849361830961167),(1747,11585118260681968443421),(1748,125358218330257),(1750,3468199575932750782475),(1752,127008090218646),(1753,8523422702080093708430),(1754,8670987648569691291822),(1755,13577366647034033340433),(1756,563013732277141596),(1757,810742502202245148),(1758,702640713217220636),(1759,166029410254886),(1760,837753100084658209),(1761,16309248143),(1762,1117005966949605391),(1763,788217356233130129),(1764,102815075917981),(1765,86871888371745),(1766,128652524994609),(1767,1139531116342124698),(1768,1035914782559707169),(1770,856725236946700783730016108570),(1771,109412029908202684592807978),(1773,125904685375521),(1776,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c425a831f1621 0x2bcc5828489160e 0x2c1e25a813308e2 0xb040ed85c90b0d) (w 0x206469880b714be 0xb2416782d30416 0x190c4c48b770c1e 0x266437d86f30d66)) (q (w 0x1e4418f81610a12 0xf42db885910b6 0x22e41678d308b0f 0x25a43598253049e) (w 0xc7c56d861f1752 0x16dc2c281db007a 0x2c46244879510f2 0x92c54287170681))) (q (q (w 0x4f46458b590066 0xf4244831f1622 0x11c425a87548e2f 0x11c424485870e2e) (w 0xf345828b07096a 0x115457984e907b2 0x340c01945878266 0x22e411f82c90496)) (q (w 0x232438a881d122e 0x1e5418f80e10292 0x122425a88690fa6 0x364c5554715807a) (w 0x2c1424485870e2a 0x4cc5798471096a 0x103442b4587807a 0x1c5e1d086e08e2b)))) (q (q (q (w 0x2ac09a80d108b5 0x2c7222dc03d02ca 0x2a1601e8151157e 0xe84542845b0fc1) (w 0x21dc4428867114e 0x54406287e088b7 0x12d4248845b1556 0x2214276847105de)) (q (w 0xf6444c835917c6 0x161c099845509d2 0x1e8a062c03d15e6 0x11c425a848915da) (w 0x2bcc0998885018a 0x1dc2062c03d0b0e 0x2a62099c7cf029a 0x188c062445586e6))) (q (q (w 0x161e55788a488b7 0x2a1629d853d15c5 0x21fa55fcaed0f21 0x56c4344af39666) (w 0x30543d84b058f66 0xf46cc4b0790ae 0x1ed40a187d29623 0x116c4414b199b96)) (q (w 0x2cce271888288b7 0x14a41ec85e309d5 0x188c4344b3b9706 0x1d7c4ab8b1096b3) (w 0x2e0e01e84b516fb 0x116a5cac9571789 0xa042e64b839706 0x2dc40cb853b0a82))))) (q (q (q (q (w 0x10343e746d38da6 0x2e8605c8ba0972f 0x188c01e88df0f69 0x31425a8aeb0852) (w 0x3145ac80c51666 0x1b9c58a87c091bf 0x1eca58ac03d0ebe 0x2bac2148b1502b6)) (q (w 0x2c5646f8b83096a 0x1b4e5b886d31bb5 0x1b4a1a0c24b0681 0x237c58a82ef177a) (w 0x1f7a369c0c51706 0x237c3698b1582a2 0x2e5c4ca46d39706 0x188436948df807a))) (q (q (w 0x14a439a46d3818a 0x2d6662287909667 0xf455587551b09 0x143c23884b51106) (w 0x1d5455f4b718da6 0x217255fc03d08e2 0x11c455f88f10eaa 0x139c36984b508b6)) (q (w 0xd1a22dc0c516e2 0x188422d46d39ab2 0x9fc59a40c5818a 0x147c38b445b8dee) (w 0x1d2c21489dd164a 0x1eb419582c30c8a 0xb0e417883b1082 0x191601e8d591685)))) (q (q (q (w 0x2afe3c281550f49 0x2d409c8057026d 0x97e12f8abe966b 0x3543d88aaf0f79) (w 0x1a4c56d89a9093a 0x352c4334abf807a 0x2dc66b886449687 0x2e0e276850f161a)) (q (w 0x2e0c2958c8316e1 0xb0e25a80c50586 0x144c1618b3504bd 0x144c27642c389da) (w 0xf43a68d9c9707 0x2bac2148abe9753 0x13b416183490906 0x174c56f42c3896a))) (q (q (w 0x2b6c6dc8aaf147e 0x113c37c43498742 0xb0e27682c30df3 0x2a1a55fc0c5107d) (w 0x341c09c4adf94d2 0x11fc2418b71016e 0x1a041164b7189da 0x17ac672869d0496)) (q (w 0xf4c2c28d4f03b6 0x26745c18b0307b6 0x13c41ec83cd157e 0xf416184ed0df2) (w 0x2afc5b8850f0587 0x2cd2340cb8309da 0x1f0a23fc47f0906 0x120c1614b358286)))))) (q (q (q (q (q (w 0x2e0c340847f04be 0x27f409a42c389da 0x1f443c98b570156 0x11fe0a1815502b2) (w 0xcac25a874d0b79 0xf416188770f66 0xf409e8d5c8d03 0x1d3423f8d5c8e9b)) (q (w 0xf641e6899d1606 0xcac34086f909e2 0xb0c43b88310f66 0xb0e01e84ed018a) (w 0x229a1a4c03d0691 0x68c3b5447f98d6 0x189416144f18ef2 0x9f40a942c389da))) (q (q (w 0x13b62128ad682a7 0x1264624802901cd 0x1bc44d2896507de 0xf41d0840f0a16) (w 0x1f6c3e687c50ece 0xc440a9830e81cf 0x1a060dc8c0282a7 0x25840938cad0ef5)) (q (w 0x10a423446f9807a 0x1d3601c81fa88d3 0x6ec4b0c0b9150d 0x5445d187ca93fb) (w 0x2abc43f4b039066 0x2a7413189ae96e3 0x1d6c57585d10d22 0x21f440e8b710852)))) (q (q (q (w 0x1f4a4d7c03d0a56 0xf443e881d11ce 0x2c5e2308b1691cf 0x11d423987fb17ed) (w 0x1e4c4a087c715da 0xf43f5886b108a 0x2e0e075896c95db 0x200409380a301d1)) (q (w 0x1f4452d80511b5a 0x1aac3208aed1706 0x2b6c479875f1312 0x1fac42280fb0346) (w 0x2742576c03d1062 0x274626f84e1190a 0x2b6c18789a91641 0x161c01e8ba9062e))) (q (q (w 0x2c8621484b50b92 0x2254287873517e1 0x14ec59089d08a1f 0xb0c41f86270a1e) (w 0xcfc31e450f818a 0x27744ab8723178a 0x1c8a19fc40d0e32 0x7ac31e802f14fa)) (q (w 0x149437f867917b2 0xc9419f86e10aee 0x18342c6840d0652 0x20d442088330742) (w 0x150c3f3882f1076 0xa9c643460d8446 0x41c0f885f70ace 0xc3c186837b1276))))) (q (q (q (q (w 0x328a083c5c50b92 0xccc0cc81b90ace 0x2bac29d8107065e 0x12d42db86250c1a) (w 0x17161bd893a820f 0x15d2083c1070bea 0x183643388611afe 0x354a37cc6f901cd)) (q (w 0x6e42ad4719835a 0x314083855b86f6 0x18aa083c2c30a1e 0x1c5c125840d067e) (w 0x20ec42088330066 0x1ca219fc03d105e 0x20643c881611732 0x24aa39ac03d10b2))) (q (q (w 0x21fc54e87170e26 0x1a7437c8713910a 0x34408180770382 0x1f6a37cc0fb096a) (w 0x356c38bc7e10e2e 0x1bec378866313ba 0x44409e87130a12 0x2401987350df2)) (q (w 0x316c237809d016a 0x1af41ed837b13fa 0x2bac238848915ea 0x147c19f853b178e) (w 0xb0c2878625020e 0x1be601e84b5018a 0x52e412814b0f39 0x11d435689890c11)))) (q (q (q (w 0x1e4439a89bf0e52 0x210c4338d7f1032 0x1f4a389c85910b6 0x1a74331812701ce) (w 0x127403b86e90382 0x3ec25a80d10206 0x24389830f007a 0x2ee456b85eb015e)) (q (w 0x39e01e8033096a 0xf443f8af30a11 0x1c4e60c888481f7 0x15cc3898d930a11) (w 0x28e437880fb0742 0x3ac24e86e512ca 0x1cd4187803d01a2 0xcc07384710912))) (q (q (w 0xefc1e983db13fa 0x10a422785c909d2 0x147c19f85b70df2 0xb0c2878625020e) (w 0x39e01e84b5018a 0x3ee624814b1ba9 0x159c1bd81b30ab1 0x39c1978333190e)) (q (w 0x31425a851f067e 0x41c161850f0c4a 0x370424489ec81cf 0x163431e8b8b0e46) (w 0xcc1d0824b081a 0x20bc41d88411066 0x31e44af414b807a 0xf443f87750742))))))) (q (q (q (q (q (q (w 0x1be61bd8806867f 0x1e5412580511419 0xf440e8a9d0fa6 0x201e3e987950292) (w 0x364c284896701f5 0x1cd406880eb100e 0x8b207dc03d08e2 0x76c021833f120e)) (q (w 0x2d4188824b0276 0xcfe01e813d02ce 0x44419f8755100d 0x27f4019873501f6) (w 0x30741ed8625096a 0x3ee01e848908e2 0x44613f8b17154d 0x6642b381b30aad))) (q (q (w 0x1be407d833306f6 0x13a41af814b183a 0x189408380e70e92 0xb0c06284b50a1e) (w 0x2b5452d84ee81cf 0x15640a9855d01d6 0x21b41bd81b90e32 0x8dc28f8a9a81f7)) (q (w 0x8fc0d68c5113ba 0x16f43158d950e96 0x3ec18b832f0666 0x3ee20688710b1a) (w 0x2e2c52d8b831281 0x189443480fb1006 0x20c4438858d10ea 0x12d4073885710ee)))) (q (q (q (w 0x2192073c2c3018a 0x2c9421484b50b0e 0x3ee073852b0e92 0x2f52083c24b1379) (w 0x3ec43a414b81d6 0x20ec25a834881f7 0x3ea0d6c841105e 0x2e0c4df41b38c4a)) (q (w 0x2b3c3048b591556 0x2b6c47989890e46 0x210c4338d7f10be 0xcfe01e885910b6) (w 0x22121afc75510fd 0x11c41af83490eaa 0x277c20688fc8693 0x10a45b88693155e))) (q (q (w 0x30b41a48aeb08fe 0x1d2427483bf067e 0x3140d681b30a56 0x12d42db82c301ce) (w 0x1d7c5798b948693 0xd7e214803d155e 0xd7c2e5447f95d6 0x14ac5c1847f0bda)) (q (w 0x2bac238875486bf 0xd7c0838aaf0852 0xd2401e8033135e 0x6b42db84b5067e) (w 0xefc06282c301f6 0x14ac3a481b309d2 0x2e456f410781ce 0x3ec0d681070222))))) (q (q (q (q (w 0x3ee073852b018a 0x24744c4855f0c11 0x21ac4228adb0eaa 0xefc01e840d0b1a) (w 0x12d40d984e910d2 0x21dc42b87490b6e 0x14ac07d886f10e2 0x8fc51840e781ce)) (q (w 0x2bac2e48c1681f7 0x2baa083c1f7061a 0x42c1f583150b92 0x13846098a73020e) (w 0x41e07381f70586 0x42e1ec83cd1339 0x42c088caf709d1 0x41e55f80e7020e))) (q (q (w 0x2a142888c851665 0x14427e41ad8a52 0xcc43287df1996 0x41c0d68ae512ea) (w 0x372401e82c301ce 0x41e1618abf0a26 0x6b66428ba117e1 0xb0c083827f1302)) (q (w 0x321a083c627157e 0x2a1c24881af0ca2 0xf346a780b915be 0xd6457b84e908b6) (w 0x116467341b381ce 0x294424e433f889e 0x2b6c34289a9045a 0x41a1a4c03d0c3e)))) (q (q (q (w 0x2c0c5e243598c4a 0x20bc41988f30de2 0xf41ac80c5096a 0x32e412589e686bf) (w 0x4345d84459807a 0x8b2086c0eb0622 0x76c0a580430496 0x187c3428033021a)) (q (w 0x1444cb410d807a 0x5841678d6288b7 0x1a7409e8ce488ff 0xf40198349132a) (w 0x116412588e7081a 0x10a42e485eb0296 0xf40ed803315d6 0x237c22d8bc48297))) (q (q (w 0x434403824b1b26 0x52c23884890e6a 0xf40ed8033096a 0x42c6a785810b0a) (w 0xf4c08382c306be 0x13a41e683db07b2 0xd640738cb715ee 0x353c65a8504821b)) (q (w 0xf641e6858106be 0xd640838af709d2 0x200a083c10d01ce 0x12d41df810b15da) (w 0x21a443781111062 0x39c1618359196e 0x206c062887710ae 0x21b40d6410d820e)))))) (q (q (q (q (q (w 0x66c33a8cf08223 0x165c5d5864d0d0a 0xb2416982d10df6 0x92c6b18bc51716) (w 0x6cc3a887931282 0x1fac435856d096a 0x215c434827f10ee 0x444274810b1006)) (q (w 0x20c4086833f0586 0x31608380e7018a 0x188455f40e78c46 0x9544e04107818a) (w 0x4d2086c03d0092 0x3124068861b0c62 0x2abc2148adb1352 0x2652088c03d096a))) (q (q (w 0x220c0a5c40d02b6 0x219425a803d0f82 0x10a457d41ad81ce 0x6ce01e8aaf1556) (w 0x28240558b6d0271 0x12d455781110852 0xb0e0ad87bc8223 0x21d444181b31149)) (q (w 0x44416188828367 0x6cc5828b19027a 0x41c0738865018a 0x52c40e4111896a) (w 0x12d443281110f56 0x2cea088c03d01ce 0x1e620a5c0c50c46 0x5643b341b3929e)))) (q (q (q (w 0x2ac56342c38f4a 0xcfc6c887de867f 0x1a1411780431b8a 0x358c5e28a090df6) (w 0x12d412588831996 0xcfe414803d10ca 0x216207dc0fb068d 0x2a243ba43499b0a)) (q (w 0x1ed40aa81590f2a 0x194c544878286b3 0xd41ac847f02b6 0x12d419f8b190692) (w 0x2bdc275810b0066 0x41c088814b01ce 0x2c5444140e7807a 0x20740a887c88217))) (q (q (w 0x12d45be88828223 0x39c01e80c509c6 0x4f46e4810a8297 0x39c27181070296) (w 0xedc4ce40e7818a 0x2ab2083c4e70c2e 0x311c3ed414b807a 0x31431080e6867f)) (q (w 0x1bdc4fe852a81cf 0x39c0628abf0c26 0x92c49687de8693 0x4403a81c10d3a) (w 0x1a7c5438ce30016 0x42405c850503b6 0x24a406880eb0206 0x138c19b81071786))))) (q (q (q (q (w 0xd2455f8d77035a 0x188401e80c501ce 0x18ec16140c5818a 0xb24131866081cf) (w 0x40e0db891b058e 0x4a2083c03d0249 0xf42864109807a 0x4a601e8508824b)) (q (w 0x127a093c03d024d 0xf424e41ad807a 0xd2601e849a8587 0x142a1acc03d0931) (w 0xf4250435f807a 0xfbe01e83ee877f 0xfb21f8c03d07e1 0xf41f943ed807a))) (q (q (w 0x116601e88ea87e7 0x270222dc03d1295 0xf44dc447f807a 0x126601e89988923) (w 0x23ca24dc03d15d1 0xf430f449d807a 0x128601e875a893f 0x1d7a271c03d15b5)) (q (w 0xf457244e7807a 0xb601e802c89d3 0x23e2275c03d1711 0xf459f44ef807a) (w 0x142e01e894c8a13 0x2402019c03d0065 0xf450b450d807a 0x144601e891c8a1f)))) (q (q (q (w 0x2b32289c03d1215 0xf43e34557807a 0x16f601e8bb48b0f 0x3322309c03d0eb1) (w 0xf434d4617807a 0x187e01e8d0a8c37 0x284a315c03d1a29 0xf43904631807a)) (q (w 0x194601e8d3a8c77 0x2cda330c03d136d 0xf44f34675807a 0x1a6e01e89828d27) (w 0xf0234fc03d1a89 0xf43a743c1807a 0x1c8601e8d548df3 0x357239ac03d1ad1))) (q (q (w 0xf46bd474f807a 0x1d6601e8db88eab 0x280a27bc03d09ed 0xf4175475b807a) (w 0x1d5e01e875685d7 0x356a3afc03d15b1 0xf447247c7807a 0xaf4007823c807b)) (q (w 0x200e37384e6857b 0xca403c1a308b5 0x185c40a48df8472 0x239611d80328c2f) (w 0x25c2473c0490211 0x3c38d48eb875e 0x23ce5a783f08e37 0x22aa47cc6251101)))))))) (q (q (q (q (q (q (q (w 0x11d435f49018c42 0xd8c1f8490788e6 0x247633d89069217 0xca496c9590249) (w 0xb2411f89419a6a 0x252e1a28cd90686 0x16ca4a6c24b101d 0x1bc4391835f0792)) (q (w 0x2e45f649598826 0x260602883f092bf 0x260e20284b906bd 0xb04235829908a1) (w 0x4a214cc5fd0c42 0x18da228c6b112ae 0x3bc6494995813e 0x23143788124932f))) (q (q (w 0x26763e3840d1333 0x20c01781bf146d 0x424093822f045a 0x26be14686630d0a) (w 0x18da4dbc6211151 0x49c1168083005e 0x14446288c30f8e 0x26f64d3835e9373)) (q (w 0x26fe0f289171165 0x24024e0c1c70e21 0x26bc1a249018c0e 0x35aa4d7c6b3068e) (w 0xb124e8c6b30d0a 0x11b414c838f1636 0x1df21c7c48905be 0x5843cf81631512)))) (q (q (q (w 0x46a4efc1510fba 0x198c24f406d80da 0x27b6075894e93cf 0x280e44086251151) (w 0x262427149df93be 0x284e24e8d26941b 0x24f250bc6b3093d 0x28f251bc033084a)) (q (w 0x10344964a5183ee 0x296e37684ca925b 0xfc2539c1e509dd 0x269e2068125134e) (w 0x2a7a53ec32b19b1 0x27d21c8c391071a 0x3c425749f582d2 0x2a7e25d83589537))) (q (q (w 0x100227dc50509f5 0x13ec16249c7938e 0x148445244fb816a 0x1b8e37183be9557) (w 0x2ab636b8663024d 0x2abe106820705fd 0x2e9a556caad07dd 0x25ac17f4abf893a)) (q (w 0x1e544e788c892d7 0x1ccc25048c9903a 0x2b1e25a835e939f 0x13a2566c1f701f5) (w 0x9542d94ad993aa 0x19d625f867495b7 0x16f22e0c5c109c5 0x2d0424f4adf81aa))))) (q (q (q (q (w 0x29fe53f84e895cb 0x4a2270c4e11ae9 0x231c0834ae98976 0x2bce4d7849e95db) (w 0x96a46ac8d5024d 0x13a257bc18f0326 0x12745704afb9472 0x14431f4ae18b1a)) (q (w 0xdb231fc24b1256 0x247c1fe83ff075e 0x2c0e20b835e86db 0x327a582c40d0249) (w 0x9546db4b158372 0x2c6e36a84e6962f 0x2362590c3a114fd 0xe841df4b338976))) (q (q (w 0x2cee506860e966f 0xbfc01581e113f1 0x25a42738641024e 0x101c35f49f989c6) (w 0x132446c44078816 0x2cee18f8b3a8817 0xff41ff838d17c5 0x2cfe0a186ee871b)) (q (w 0x1242576caed0685 0x2bec2bc44918286 0x8645f8804095f7 0x741ff807706de) (w 0x14741e6842100b6 0x2bba020c4210906 0x1f02020c0410842 0x9b427743cd8286)))) (q (q (q (w 0x2b7e5b48ade9683 0x25f6658897d1171 0xd341a88573109d 0x182c22485d8969f) (w 0x12743a5831f1676 0x228c0f2869296b3 0x34840934b69907a 0x198c16582cd0636)) (q (w 0x2dc624f8abf0cc2 0x348c17e83190c65 0x34246a64b7d8242 0x27dc5be85090936) (w 0x13c5bec49f0c86 0xd1c5b8831b059a 0x2dc624e86ab068a 0x11b25c4c3cb171d))) (q (q (w 0x2843af490b9216 0x2e5626e8c8e971f 0x22f25ccc4a915d5 0xd5c22a4ba1876a) (w 0xb3c050847e88ab 0x2e8e4ab835e88ff 0x1b245dc8bb020d 0xd7c434406d80e6)) (q (w 0x2ea602883f2974f 0x23925d8c04708b5 0x18725dac23f0496 0x219a5dec5410a7e) (w 0x19825eac8851422 0x103431d4bdf862e 0x1e540a487d297c7 0x272443e4be59b26)))))) (q (q (q (q (q (w 0x1f3c5a987e09393 0x92c31e4bf78fb6 0x1a3e34788709807 0x1f4a609c5911585) (w 0x197c5d44c15989a 0x1443ec465f8f8e 0x307e6ed887a9833 0x2362623cd5118f1)) (q (w 0x28345274c51982a 0x31ae0fb8582941b 0x2ec263cc9e71265 0x4743ba88b102be) (w 0x32061c389c09163 0x320e0e589f30331 0xdfe1bf83830b5d 0xf2e20083cb07fd))) (q (q (w 0x352252ac01914a9 0x186a2ddc7270b76 0x2a1a393c509125e 0x2f0a497c019002e) (w 0x173466a84a90c2a 0x9fc1dd852b154e 0xd245d343bb8a0a 0x1aac358896512ae)) (q (w 0x339c09e892b0852 0x3d44eb85ef143a 0x321c6bb83330c4e 0x24a418a8a4d01a2) (w 0x6bc28282c90afe 0x287c1cd81b50066 0x24bc13f82c70022 0x17343088cd48693)))) (q (q (q (w 0xeec201856d0692 0x6ec52a83cb0802 0x9fc05c82c70022 0x257a1a4c92f0a0a) (w 0xd2449783ff0a2a 0xeee0088d9e8693 0x24bc43285f91025 0xeec1a489610a0a)) (q (w 0x17be48484e88693 0x320c337cc870cdd 0x72c13f8a8b0422 0xb041638bc30536) (w 0x17cc236421184fe 0xc261848a3092c3 0x31742d281931519 0xddc1d784008b4b))) (q (q (w 0xb7464b4a1d80ce 0x14fc10a4a4d835e 0x19be3378198842b 0x172a52ac3371735) (w 0x5d427045dd8bba 0x1060bb804089c3 0x2eda23fc14908fd 0xc2c15e4a8d82fe)) (q (w 0x16862d285a0857b 0xf22d2c207137d 0xd6c22a403d82b6 0x4360a6810c86b7) (w 0x106a1c7c0b1071d 0x12245c94395872a 0x11560338ce88837 0xcc619a8331190d))))) (q (q (q (q (w 0x203230cc619061d 0x36cc40949bf923e 0x2a9e589867d06ea 0x22f645e88c107f9) (w 0x142a3fec7fd0fc1 0x1e52285c40d0b1a 0xb0a09fc157027e 0x24dc49a41578852)) (q (w 0x169c59542c3863e 0x1e4c050881a9183 0x302c0e98c20926b 0x2cae6ab8032926f) (w 0x1db43c080370ee5 0x1f2c01b87e09737 0x38459b4ba78fa2 0x1e545c78832966f))) (q (q (w 0x2ede3e98869103a 0x8f2587c1c9161d 0x10c34e803303e2 0x283e50788769817) (w 0x2caa62ec0a10a11 0x10c6058b2b80a2 0x21fc3898b209817 0x2f52641c86910b2)) (q (w 0x139a5eac867141e 0x2e6a648cb1112ae 0x1d9a5cdc7751aa2 0x2e9e5d38c9384aa) (w 0x1f4a4ccc999024d 0x9543304ca398a2 0x266c0e78baa995b 0x337c3e9499b8352)))) (q (q (q (w 0x32d625d88669757 0x26d43d6832b1081 0x32d665a8856936b 0x2c2265bc377138d) (w 0xb4c1a34cc182ce 0x1ae435f818b17b2 0xc7c0404cc98c5e 0x1284382854a8103)) (q (w 0x160410a858899ab 0x1ed40ac8774842b 0x7cc2cf41598ca6 0x337e6cb85b28ca7) (w 0x33ca673c8b50cc1 0x341e09481250812 0x183c3fd820b0c65 0x342e1a283430386))) (q (q (w 0x2c1456e838919e5 0x92c20689b9178a 0x336435889570d56 0x8045464d15863e) (w 0x347617e82fb005e 0x613a80011519 0xb2416080b70fbd 0x349e3118be484eb)) (q (w 0x153a698c1b90479 0x22922a7c0b105be 0x157c3fb88530b1e 0x16d42d985350ac2) (w 0x33414e80c68b1f 0x35465f87ac853b 0x2caa65dccbb1062 0x79437c4b2b8086))))))) (q (q (q (q (q (q (w 0x34e61678792997f 0x2b6a69dc14d0ed5 0x92c2d94d458822 0x1cd60a887349a97) (w 0x24a24f2c9e50a89 0x220a109c21d0426 0x1dfa10ec8650eae 0x1dfa0b1c88302c6)) (q (w 0x18ca6a6c7c102ce 0xb2c166895103ba 0x71c0df854683bb 0x10d423e846a92a3) (w 0xdc462786ea9a9f 0x28245bb46eb8a52 0x56c3ca4d518f42 0x148441c4d538f06))) (q (q (w 0x30c44124d559076 0x8f400c89c69863 0x7944914d5b80d2 0x359e33b81ee9abb) (w 0x13fa69dcd3b0f91 0xd822a9c5530bea 0x2dea603cc07189e 0xa8408b4c4f80ae)) (q (w 0x4f45ad8be48543 0x35a607083be96b7 0xea26b5cad90b69 0x14dc1e2820d0d96) (w 0xf1602389ae8753 0x1b2e42887dd0efa 0x31a1e2c2490789 0x272420f444d889a)))) (q (q (q (w 0x299c162441f90fe 0x228419587ba94cf 0xfec00b8a669ae3 0x17de2fb8c969aeb) (w 0x299e6ba800f14cd 0xb1416381d51911 0x22d455f4d758a7a 0x36160a487de9af7)) (q (w 0x8842c04d918f42 0xf1424f43d187a2 0x20cc3288884878b 0x22e446388cc9b2b) (w 0x365e240895e918f 0x274a500c00f1401 0x257c1bb8d9700ca 0x367e2fc895e9b33))) (q (q (w 0x66c3108da5045d 0x127c5a582c50d0a 0x22d46cc8439120a 0x257c23880b914ea) (w 0x105c3bb48b58446 0x22d439c83af06c2 0x2e457c840314ce 0x11c4286895f090a)) (q (w 0x12164af85f912be 0x14323bbc0b91b51 0x11c457e83ff0806 0x16c2a0853d0bfa) (w 0x12143bb84851b3e 0x6c03883fe890b 0x257c05c837713a6 0x365c03381b50476))))) (q (q (q (q (w 0x121443d8776916b 0x12166cb88b50066 0x365c4af837713a5 0x446124485890a) (w 0x121605c8377090a 0x12145ad848912bd 0x114c22644859b2e 0xdbc0128398889b)) (q (w 0xdbe05c8a74804b 0x16c00e804100f9 0x8fc52040418842 0x24ac1a389b50066) (w 0x4409d47778686 0x22d605c8c9709f6 0xcc028824b15e5 0x1ebc3d387b7036a))) (q (q (w 0x2c643d28c970f62 0x22d62428625116a 0x314c46c85ab1675 0x2c6458481589483) (w 0xca533c625027a 0x299c66c8af3836a 0x98c17e89030d56 0x1eb44da82c1058a)) (q (w 0x299e0688621116a 0x22d453380b301e5 0x5844a78d5294cf 0x1a1a4a7c13d1632) (w 0xca57cca6718da 0x12143d88d15194e 0x299c4a78af90f4a 0x1e9c3db88b50f5a)))) (q (q (q (w 0x1f0c31287b50f5e 0xc9468d48b58c42 0x161c57284c1082a 0xb3c0b08b4b0a1a) (w 0x1edc23884890f06 0x18943da87af0f4e 0x22d43d586210f86 0x36f440687b0929f)) (q (w 0xca533c403081a 0x8fc1258425884a 0x2bc3c182cf157e 0x1eac5dd846d1632) (w 0xfa257cc625116a 0x114c04d818f054a 0x32c2c387828137 0xdcc0068bb50136))) (q (q (w 0x1eac57c8019002e 0x1ed44a785eb116a 0xdec57c409b8c4a 0x354a04dc94f0136) (w 0x56458c81611512 0x24643ab87b0854b 0x1ee42388c5b08f6 0x26c31287b5054a)) (q (w 0x2baa1f4c09b15d6 0xb3c3c184890136 0x4c00c8bb5157e 0x18943da82a507d2) (w 0x315204dc8b50f56 0x237a1f4cbc10872 0x1ec245ac23f0496 0x255c5e2835f1a26)))))) (q (q (q (q (q (w 0x1ed431087770d62 0x237e04d82c90c4a 0x237c0ac80631aad 0x18c0a048df8c4a) (w 0x26c3dc8dbb0396 0xf045ec89068283 0xa943d98abf188a 0xb8406880f10f06)) (q (w 0x237c0a0828713e6 0x1ed43d787a70f6e 0x1e9e04d82c90c4a 0x3443d58c5d0f05) (w 0x26c4f982d905c2 0x1ec408687648f6f 0x2840e78455187e 0x26c16487ab05ca))) (q (q (w 0x36043bb410d8f06 0xb742428dbb0f62 0xb2431287b50c42 0x33fc3d842e58136) (w 0x1ac44ab8bc506be 0x4341718dbb0eee 0xb243da862105ca 0x189458c87b70136)) (q (w 0x1162086c7a70f4a 0xa9455f42e58086 0x26c16486250f6a 0x43608680330496) (w 0x10c030822d0065 0x16ac2c283fd03b6 0x162c3d884031b7a 0x183c5e2835f0f7a)))) (q (q (q (w 0x230c4c48957149e 0xd0c35586ad0d62 0xb243e186250f6a 0x188408689b50136) (w 0x43631287b5054a 0x115631282a50f69 0x1eac38389130f7d 0x98c593812b1616)) (q (w 0x2ddc355890305fa 0x2a6c3c189b50f5a 0x26c2fc82c91512 0x18845e084af01a2) (w 0x43425a86250f6a 0x231459581268257 0x6643d887770d56 0x1ee416c82dd090a))) (q (q (w 0x1154068809b0592 0x12bc09580f30f4a 0x18943da86211782 0x36ea307c10d096a) (w 0x1e0c3bb82e105c6 0x142424e80a10d56 0x12bc068809b0592 0x18943da86211782)) (q (w 0x1eac22a810d096a 0x43609587a50c1e 0x4343b28255157d 0x43604d82c908aa) (w 0x26c2fc8b9901e9 0x200c559412b821a 0x10c61342e38f66 0x49c11f80331b76))))) (q (q (q (q (w 0x198c1a3892b0eee 0x26c16486210d66 0x1e9409589f3093e 0x2c5c3b2412b8136) (w 0x28443d8894700be 0x1eaa02fc39b0086 0x4ec04e80b9056a 0x3c46a0826300be)) (q (w 0x25944ea8ab30f66 0x1aac357868d134a 0x18843e186250f6a 0x4341cd809b0592) (w 0x1ddc0a0803280bf 0xb24310805f1256 0xb8a02fc12b0136 0x4ac02f89f301e2))) (q (q (w 0x18843e186250f6a 0x17e086839b0136 0x27cc0a080631549 0x26c22a805f01a2) (w 0x5061258abe8257 0x26c164812b0066 0x302c508412b88aa 0x121435587b1134a)) (q (w 0xb7415d8dbb0eee 0xe6c16486250f6a 0x27cc3108d41021a 0x26c22a805f01a2) (w 0xd7a095c12b0f4a 0x255c1418a6707d2 0x350431287b50d62 0x17c06889f30c42)))) (q (q (q (w 0x17e095809b08aa 0x1ef40ed858d14fd 0x8fc0198c8d1462 0x115402f83471256) (w 0x26c16486210f86 0x2b9202fc10d0736 0x26d404d810d8592 0x1ed4152805f0c42)) (q (w 0x63c537405f8c4a 0x4ae6d08aea8137 0x31c2097c015025d 0x15aa0eac55503aa) (w 0x1f020ebc39703ae 0x11c42f5405f80be 0x6d4614813a854b 0x24aa15dc0b300c6))) (q (q (w 0x274424f42e3925a 0x87e10f8582872f 0x27e21f4c5110fc1 0x214156881f102e) (w 0x1424128828902fe 0x314c57286f90c36 0x3445734251863e 0x155600a8ac088ab)) (q (w 0xd82307cb130022 0x11ec3eb468d8796 0x14ec0328db28eef 0x1e9e12a87808f07) (w 0x1a361ba88890d19 0x83a3d8c96706b1 0x31dc1638b0f0526 0x31fc3f947b38466))))))))) (q (q (q (q (q (q (q (q (w 0xd7a3dbc17f0306 0x1d045ac47d793e2 0x143c5ec85b911bf 0x28e42c683f90aea) (w 0x2b8424f864309d2 0x2f6446f492d863e 0x186c08f82b491bf 0x1acc16582651172)) (q (w 0x47e18f849f0d2a 0x10546d380e10995 0x1bb435f826d0e0e 0x127c3218bd911be) (w 0x47c59d83c7063e 0x16e46bc85b08997 0xfe42ba850f125a 0x190c2748a3913aa))) (q (q (w 0xc7c5708449093e 0xfe62c68b3b078e 0xf1c1fc83871671 0x24fc31d85b1059a) (w 0x127c35984e913aa 0x2cec18f8ae10892 0x73443243878b1a 0xf1e36a857107da)) (q (w 0x1b8424a808b085d 0x157c44f83c70b86 0x224c42986bf0706 0x1cc42748a3909ce) (w 0xc7c570844909c6 0x1b7441f858d1676 0x2e442908710878f 0x28e42d683c706a6)))) (q (q (q (w 0x237c5ec8b3b09d2 0x1fdc127883f0b1a 0x21921a9c89304a6 0x132c20387df131a) (w 0x1c1c29783530a22 0xcc0ed85b704da 0x92c4968bd911be 0x214c3fb8387047e)) (q (w 0x112424f86431126 0x163459d831f15c2 0x11521a9c83f114a 0xad430d87df013a) (w 0xb2c132811f1172 0x127c34a86b306a6 0x41a08fc83f063e 0x5bc59342659a12))) (q (q (w 0xe1e5f98d2086a7 0xf1e0fb8ca51919 0x1f741fcc14d0895 0x218c11e877d00c6) (w 0x7dc58a81b9192a 0x7dc18880d10a5a 0x112e2428862880f 0x23642c3840d104e)) (q (w 0x1e7c0b0880f0496 0x2c0422544559152 0x203c27489d51202 0x92c3a78587104e) (w 0x22a43cf8161101e 0x102435f444b88aa 0x241c5a5850d096e 0x115627389571306))))) (q (q (q (q (w 0x125612282d3157d 0x112e454844b11f1 0x26bc028804110c5 0x5cc4f687dd0d96) (w 0x245c195883d0f7e 0x253433086231156 0x224444788510fea 0x1aac24f844b101e)) (q (w 0xc42020c9df093a 0x5c407781170e9a 0x33e08780ce8997 0x247c013847100ee) (w 0x12d426b8baf1696 0x3bc0b8838b0996 0x132e4db88aa804f 0x224401387bf0656))) (q (q (w 0xc5c16488810896 0x218c02181410e9e 0x214424f89af00a2 0x1fd402089df0496) (w 0x132a013c80f111e 0x1d3c013883d063e 0x28d2013c80f13be 0x2da418181bf055e)) (q (w 0x1d7c407888f1146 0x352a181c9df107a 0x1c7c4c788b3082a 0x12dc0438d290c52) (w 0xff41cd8b1d077e 0x1d7c07083030ada 0x139c373883d0636 0x138c4b484e913aa)))) (q (q (q (w 0xa34440849d12b2 0x13402181410e9e 0x127c4d7805110c6 0x1044ef824b10a2) (w 0xc0e407888f0fea 0x19dc0c581bf19e1 0x142404383be8ae3 0x15c44b186350b73)) (q (w 0x1b9c2b683fd0736 0x15c6274897509ce 0x36c284809d0e71 0x6b2365c87313be) (w 0x35411585b10ade 0xcb40df81c7097a 0x22042b888a30316 0x25d44ea84e70dce))) (q (q (w 0x5043a7828d09d2 0x144431804d0086 0x92c428849f135e 0x223c3fa804113be) (w 0xc0c17786a5101e 0x2d2c238802481ab 0xec21e84b706c2 0x10542ae8ce50d7e)) (q (w 0x1efc6a585b102e2 0x21440ff8327041a 0x1d3c2258891111e 0x12744ac84e913aa) (w 0x277c40788810496 0x111c5bc40258082 0x23f467883851992 0x6fc57487350976)))))) (q (q (q (q (q (w 0x255c012818b01aa 0x2624274897509ce 0x12744ac86ab09c6 0x5043a7828d1102) (w 0x19dc026863710e6 0x218c01386cb1a52 0x127c4d7804300a2 0x1044ef824b10a2)) (q (w 0x963fa880f111e 0x143421e8389131d 0x94201891f1ad6 0x218c01386cb0c52) (w 0x25644d78051009a 0x1fd4125849d093e 0x203c448888f10a2 0x9602089df1102))) (q (q (w 0x139c37380db0b71 0x12d44de83ee804f 0x10625984ad0736 0xe6c3788ac70955) (w 0x3440938aad118a 0x1fd41e240418082 0x277c407888f10a2 0x2aca012c0250efa)) (q (w 0x2a2422540d58736 0x1efa0b8c0250fba 0xc7c195883d1706 0x9601287dd0896) (w 0x5c43be82490cc1 0x132c01289df101e 0x5c611f8680804b 0x28428482f30569)))) (q (q (q (w 0x2c9a0d6c49f0d2a 0x181c33041bf82ce 0x5400789208457 0xc0e1678ae4856b) (w 0xa9a225c40d0815 0x261204ac09505c2 0x12ec26542a78526 0x241a170c9df11b2)) (q (w 0xa3c57244cb932a 0xa3e5ec8aa915c2 0x14342b8c38919e6 0x14440e2885111b2) (w 0x22ac24e87230c7a 0x223c4ef88a3136e 0xc8441e45b98fea 0x182c1048c8d0316))) (q (q (w 0x223c3fa81c50b52 0x8ac2d941c5804a 0x22ac24e872313be 0x18145658be08457) (w 0x1d2c355822b038a 0x16e42868445093a 0x23644288ceb098a 0x716455888f13be)) (q (w 0xa2466e8c8d1079 0x25a44ef822315ca 0x2f64012856d09c6 0x16d4303820b0457) (w 0x33cc33b81c50b5e 0x223c42887f519d6 0x277c46c849d0e46 0x22720e2c8ab0b72))))) (q (q (q (q (w 0xb42a288631876 0x9437f86cd0a4e 0xc8433c822a8643 0x16bc2da86070416) (w 0x13140e283810712 0x1c1444787f51156 0x257424e87230942 0x277c46c850d09d2)) (q (w 0x26dc17085b90ada 0x2b3445c883c838b 0x16ca105c9df004a 0x198431088ab0c0e) (w 0x23640e2823f1152 0x71624e872313be 0x16344518407078d 0x223c42889590c12))) (q (q (w 0x198418b874b004a 0x1aac4558917107a 0x140c1c289df093a 0x33b4451422b838a) (w 0x3bc1cd8c050622 0x21cc25a8607191e 0x20f41158ad11696 0x22ac19589170f7e)) (q (w 0x28e424e86ab004a 0x277c330831709d2 0x31cc3be422b936e 0x94206841710c6) (w 0x237c41e42e18806 0x82c1e388270596 0x15dc44e88a3036e 0x66c2a881db0a92)))) (q (q (q (w 0xff411d82390736 0x218c3be836300c2 0x105c2d585ad05c2 0x8fc4db88ab081a) (w 0x9444787f50456 0x127435584a10e0a 0x71420184e91472 0xddc0338400804b)) (q (w 0x17d456441c5876a 0x74c0e485588417 0x74e20c8be88393 0x32ca012c0251405) (w 0xbcc24d422b842e 0x23ca11cc50915ca 0xc32170c8e70092 0x6dc11b8cab0456))) (q (q (w 0x319c2d486928457 0xca179c4e91212 0x8dc01943219a02 0x10665028032880f) (w 0xf7224dc2631955 0x18943d045519636 0x9540a68c528b5b 0x181621d8aea8b73)) (q (w 0x9231ecc2b0065 0x12e44c746a59496 0x2c9c6c946cb896e 0x1b7609e8c8b0f2a) (w 0x92383ca2d0049 0x12440c471f9022 0x12443247358ed6 0x2842d640498efe))))))) (q (q (q (q (q (q (w 0x228412688068e9b 0x2db409d477d808e 0x1efe1b18d368f3f 0x922e8c5d10049) (w 0x2a1430747dd8a42 0x1fd64fb82fa8c1f 0x185a403c7330a45 0x333c267461792b6)) (q (w 0x317c012480f818a 0x17362e680249023 0x271c51687dd15f5 0x7dc18588a50a56) (w 0x10041cd889f03b6 0x327a3eec37700ce 0x19c44a87dd0aaa 0x287c4e580f88aab))) (q (q (w 0x1f761bb8067112a 0x180c2e9861d1159 0x28e42b985bf0b16 0xc5c25084e90e66) (w 0x9413685210eaa 0x129c6808a431052 0x227c452852b138e 0x19c200839b01a2)) (q (w 0x15543ee883f06ee 0x15564f38126894f 0x28f23eecb15094d 0x19c51d482780ce) (w 0x209c5fc831118fa 0x53433047dd8fba 0x310c43a48278efe 0x5244c3483d914a)))) (q (q (q (w 0xc5c3d080a11ab2 0x1162428c8290fbe 0x218e24f86951a2e 0x2fd4439c4710439) (w 0x2744a4801908da 0x1f74330823f10c6 0x214441487df062e 0x2a2c188831504c6)) (q (w 0x1dfc6208c7c90a3 0x21441e6814d0666 0xf363ef831117f2 0x18c5248a3d18f9) (w 0xf365fc8311079a 0x31f433080ad1b21 0x252418b8235042e 0x16441340ad836a))) (q (q (w 0x252451187df015a 0xc5c5ce8295036a 0x2bea056c311079a 0xc5214ac3a11432) (w 0xf360fb80ad815a 0xf3443280d107f1 0x7dc3ee877f0fbe 0x20f21e6c06300b2)) (q (w 0x5343ef43f98822 0x2d8459848278efe 0x12d44ae864109ee 0x103c46c84e909ce) (w 0x370c297855a89ef 0xcac685483d879a 0x12bc0748629096a 0x188c1cd83a5115a))))) (q (q (q (q (w 0x2b429081db15f6 0x344041883d113e 0x1d2c32088831662 0x139c39084f70d56) (w 0xbbc6e18025093a 0x1fdc44988530086 0xf3443287df114a 0x164413877f0926)) (q (w 0x10c1fc44f780c6 0xf3627b83cd10ca 0x1dfa1fcc6231159 0xf3603383cd00b2) (w 0x2d1227bcc93157d 0x127430d814b0e96 0x209e0a1805e8e43 0x1f7a41ec6251631))) (q (q (w 0x1552413c83d104e 0x2f8c417455580a2 0x2daa41ec8411076 0x1d8a10cc219042e) (w 0x1e123b1c7670292 0x1d8e3b1815d029a 0x2146070831f05f9 0x3472431c32f190d)) (q (w 0x22060e1826d0596 0x13c6278804b1971 0x92447c9a10049 0x16dc14244398872) (w 0x9ee13d8024850b 0x9213ec27d0049 0x172c01245e18bc2 0x173e2e780248b97)))) (q (q (q (w 0x179a294c5290049 0x16dc29745e78b6e 0x17262e480248a5f 0x10ea141c5b70505) (w 0x1844012443b8b6e 0x10d621a80248c23 0x9221bc4370049 0x9fc01245c78b8e)) (q (w 0x177e2ef802484ff 0x92296c5b70a59 0x2a1c0124891964a 0x228e2db8b7e913b) (w 0x922f1c5e30049 0x139401248a991c2 0x1d263a4802489cb 0x923b0c7610049))) (q (q (w 0x22bc01248ab97ce 0x14162828024915f 0x92459c9110049 0x234012445788ae) (w 0x23862db8b74811b 0x2eca473ca430049 0x307401248f98b6e 0x24465f580249203)) (q (w 0x923aec75d0049 0x2e4c012492d933e 0x25264f18024928f 0x9237bc6f70049) (w 0x2e1c01249299252 0x253e5e38024929b 0x924adccd70049 0x2a5401249879702)))))) (q (q (q (q (q (w 0x267e6668024931b 0x922f2c5e50049 0x16dc38d49a19a5a 0x1ce62db87388e37) (w 0x270a1cac5b70729 0x16dc34c49b78b6e 0x31606280248d33 0x924dec9fd0049)) (q (w 0x54c01249139226 0x270e6bb802482a7 0x92091c1230049 0x16dc14c49df9516) (w 0xe3e2db838e8533 0x923f1c5b70fc5 0x2f0c01245dd8bba 0x16862db85a093c7))) (q (q (w 0x921a4c3490049 0x19bc01246758cea 0x84610880248cdf 0x202a4f6c5b7173d) (w 0x106c012480b8b6e 0xeee1dd80248837 0x924c9c9930049 0x334c012492f925e)) (q (w 0x84e109802493e3 0x924cdc99b0049 0x1bac01242c38586 0x27ce60380248dd7) (w 0x924fec5b718c1 0x4ac0124a039a9e 0x1dde3bb80248257 0x1812502cdc30049)))) (q (q (q (w 0x203c01245b78b6e 0x18161038922804b 0x1ae4387818b0ac6 0x352c2da83c90712) (w 0x214c3fb89d512ea 0xd1235cc24b1126 0x18cc18d82f90402 0x1acc16682cb055a)) (q (w 0x10a40a542f98c86 0x2364238871508d6 0x27a4407cc831696 0x76c09e826100de) (w 0x1bc515880e80df 0x8ec49081db03e2 0x4e409e80d1047a 0x189461689d7016a))) (q (q (w 0x2cf407880630c42 0x2d2c0a5886880df 0x11c4214813d101f 0x1bc00c881314c2) (w 0x30b4310862513ae 0x4e459e80f101a2 0x19ba037c063016a 0x14ac0f8830b0bca)) (q (w 0x1732337ca291462 0xc3430ac3310c2a 0x344214880e93d3 0x4e428c8471027a) (w 0x3c45308063016a 0x203e00c8813167a 0x2ef40cc821b0c39 0x27a4183827d0d52))))) (q (q (q (q (w 0x12d44eb866f0466 0x298428c880b101e 0x6e400c81ab1026 0x4e459e80f1185a) (w 0x86e0378063016a 0x17c0a3c1471105 0x229462488648467 0x139c3738875094e)) (q (w 0x2b242e2430781a2 0x8cc18344a79772 0x8cc5ab86d28467 0x8fc24e86ab094e) (w 0x1bc10d823b1242 0x4f459e80f1185a 0xaec03180b50272 0x86e4058a6080df))) (q (q (w 0xee2119ccbd083d 0x18ac17f42bb8872 0xc1e06b84bf0646 0x2afa191c6431a55) (w 0x18846ac44a79ab2 0x13a42908cfa897f 0x18ae42f88610a33 0x19be4128b211031)) (q (w 0x203e2d98c810b61 0x20ec41c8d891029 0x288e20a8d1a93d3 0x331c515c1610db9) (w 0x1cf639e85da945b 0x20ba51dc40d1579 0x29ca521c8330eae 0x12044144a4984da)))) (q (q (q (w 0x299e3ab88189497 0x3032537c16d1ab1 0x14720a1c7ab0286 0x1c2a067c48b019e) (w 0x442245c13d1042 0x33c245810516f6 0x4f441080770076 0x14546c140cf8286)) (q (w 0x2a24088448b8846 0x4f441080cf0916 0x122e00780cf8286 0x122c06684830221) (w 0x33e09e80cf00ae 0x371c02b8ce300e9 0x23c401d88cb0222 0x4f441084830912))) (q (q (w 0x30606780c10286 0x29c0638105189d 0x4160a180c1027a 0x122e04b810f18c5) (w 0x50c24580af018d 0x414088813d1042 0x3c03a41058182 0x46c14d8c1b039e)) (q (w 0x4f431284df1196 0x29c088411b8286 0x2fc082811b0537 0x108c14d40bf819e) (w 0x208405f800f00ee 0x44205fc105027a 0x208403b84230272 0x2fc0638097020a)))))))) (q (q (q (q (q (q (q (w 0x46e0a180c1027a 0x108c17381cf00fd 0x46c02b81110c4a 0xa7408280cf1042) (w 0x4f405f80c7012e 0x2fe00e81430182 0x2fe05f80351a75 0x1e2c01a81490f91)) (q (w 0xc7c57240bf817e 0x30640a80bf1056 0x2afa067c3b31225 0x269417041058592) (w 0x76c45a4111918a 0x46e18f8c530df2 0x23620a1c529078d 0x71c6b7429b8c02))) (q (q (w 0x145615585be8917 0x180641f8d5d113d 0x1ac2385c0470d35 0x69415948cb9746) (w 0x29fe2438be4834b 0x2dba542c13d164d 0x2bd44144a878906 0x10e45368a8b9042)) (q (w 0x188c4484a95928e 0x2a6e22b84390902 0x177621c85dd1051 0x177441588bb0eb5) (w 0x28543d580d10f92 0x27405f8c4b095a 0x2074238843908de 0x177647388af1536)))) (q (q (q (w 0x10e45368af5128d 0x5e403b475b9042 0x11bc53a800d0e6a 0x41c093809d0086) (w 0x3c446287c9017e 0x106c23881290de2 0x13cc1e983db128e 0x22443ad80d101de)) (q (w 0x14044738439017e 0x41a0bcc749096a 0x298c33183db813a 0x5e409484d90df6) (w 0x251c2388a9b103a 0x10e405f80f10f92 0x34425a882111ce 0x28ec40e4179952a))) (q (q (w 0x11c454d881909e7 0xe6c1b1894706ee 0x2fc0bc89130bba 0x14ac4d084f282f3) (w 0x29d41b1837b1032 0x10e441080bf08de 0x11c4489839b02f2 0x14243e44179928e)) (q (w 0x5e404e80bf016a 0x5e621c84ad01a2 0x24e4279c7571039 0x5e405f84711032) (w 0x28141c645dd9042 0x17740bc88210d7a 0x18dc4834179928e 0x299c1d78aee871b))))) (q (q (q (q (w 0x2ff4568881b1516 0x11c405f850d0806 0x20622eeca4b103a 0x148a279c0bf09e6) (w 0x18c69847358636 0x1d6e02589d08e93 0x20743ba82cf05d5 0x2742175cc8b0f2a)) (q (w 0x1d1c4414891813a 0x206c69c82b68e8f 0x28561cd83ec9177 0x1462525c06f0065) (w 0x92c4914a638b1a 0x29d610381ee94cf 0x1c9a545c6251129 0x252443647278592))) (q (q (w 0x22563108894952b 0x1ce254dc0b913f9 0x25b45164ab38172 0x290406887b9183e) (w 0x14c425d8721007a 0x2a2c43d884b0fde 0x20dc44a8991063e 0x25b60cb8191032a)) (q (w 0x4f40b081b3183d 0x20820d9ca8b10f6 0xa141608799059e 0x12b42fe84610912) (w 0x290445c84b50592 0x21ec29e85410366 0x65c0ca81911322 0x189c41b849d0d56)))) (q (q (q (w 0xb020d9ca8b112a 0x2ddc08d82c9001e 0x98c3a8879902c2 0x3443aa861b1042) (w 0x2a2c43d86270366 0x64444a8991063e 0x12743558195032e 0x46e4b6886d106e)) (q (w 0x16341478acf19e5 0x21ec42587ef0a62 0x143a0d9c2531516 0x12ec54a428599ea) (w 0x21ec2a0853b141a 0x22544c8831f1516 0x20dc0ca81970322 0x98c14248218236))) (q (q (w 0x46c410888d1326 0x64444a89910a76 0x46e41b8195032e 0x307c3cc8b830f71) (w 0x2a2c43d816102b6 0x188444c42858236 0x2d4c12985708f33 0x14c45f18757178a)) (q (w 0x2a2c43d884b0fde 0x2aa22b8c49d0e46 0x198455f85b1038e 0x1fbc29881b319e6) (w 0x12743918acf1096 0x6ce545887b0b1a 0xca422384131991 0x1d645a5835f0ff6)))))) (q (q (q (q (q (w 0x222456781b3141a 0x14c42c6857110ba 0x255c142884b0fde 0x6440378a4718b2) (w 0x2a2c43d8195032e 0x12743a587230d56 0x14fc29d8c6b111a 0x31f2037c7990236)) (q (w 0x1bc0ca81970322 0x11c42fe8c7c80df 0x21ec29e85411696 0x6440a082c91516) (w 0xcc1428195032e 0x1054245411b80de 0x14c43038d4b0b62 0x2a2c43d884b0fde))) (q (q (w 0xa140a0874f0496 0x1bc019849d0e46 0x187444c41918236 0xc5c08d84b50322) (w 0xa1403780330e9e 0x2b6a037c53f0a82 0x934385411b882e 0x6565fa874c8323)) (q (w 0xd7a0cbc6250fbd 0x44c07341b38f62 0x3843714113827a 0x122e0238458850b) (w 0x257a142c2851199 0xa14419453188c2 0x36243bd428590d2 0x1e0229dc76b0ef2)))) (q (q (q (w 0x113c08a453d8efa 0x9345d8411586ba 0x14f629e882a849b 0x14fe3ba8d6106bd) (w 0x1004201839b0365 0x150600780171402 0x15c60378435137d 0x1dcc4f5814f0499)) (q (w 0x18442e6424d8fa2 0x2edc3af824c8c0f 0x18463ef815f0c2e 0xba40ec859d0331) (w 0x188430885e504ba 0xfd4458461780de 0x1c2e25d85408dc7 0x328c371824d0a7a))) (q (q (w 0x936019815f013a 0xba40ec83310619 0x18442bf85c904ba 0xcc12686210c2e) (w 0x242b88429013a 0x100c20080150d4a 0x3c1e583610726 0x2bc474843508ca)) (q (w 0x76603784610a62 0x181a126c57f193d 0x350c2b6809b0502 0x9944c7424d849a) (w 0x21143f5886b1062 0x19046d184bb098a 0x139c284850d088a 0x2edc1268ca311b2))))) (q (q (q (q (w 0x542b8815f013a 0xd841be84030802 0x10d4232800f0796 0x76415a846111d2) (w 0x7660378531015e 0x1f4c3e88c4d0a81 0x228c4ed88e8849b 0x976230846503b2)) (q (w 0x34418981191975 0x8840c982830a12 0x14b42c18c7b043e 0x1e4c48e8830843f) (w 0x131442287eb10d6 0x23642868da30e16 0x274142809d0a12 0x1a544f588ba8443))) (q (q (w 0x225c1c64265893e 0x12e43d188550ff2 0x62a140c50d11fa 0x347c123824304ce) (w 0x21e41fa892312c6 0xa0440e87ed108e 0xa4132802706b2 0x142437386850d2a)) (q (w 0xcc273849f08b2 0x88604e8221056a 0x21bc450870b10f9 0x27410f81db0442) (w 0x1184451844f08a6 0xe6c12e880d0806 0x934232800f0802 0x10a40ec8531015e)))) (q (q (q (w 0x9c0148280843f 0x2742a084590a12 0xcc1258d6a8443 0x2741108285056a) (w 0xa6c2d742218806 0x21dc24e85570e46 0x147c2ae822110d2 0x93410f8b130ab2)) (q (w 0x100c00a81d90852 0x10041cd825d101a 0x87e23280af001e 0x35643af8cb10f91) (w 0x88604e82b5107e 0x8840198d590281 0x188443a849f0d2a 0x76429880af043e))) (q (q (w 0x7640578be483b3 0x7640078a1e83b3 0x119457841d988ca 0x155c61e877e843f) (w 0x1dec29d85210aba 0x25dc25087050322 0x88624f86950346 0x1de443e814f0915)) (q (w 0x57c5518458829f 0xcc0a780af0442 0x53e2308429013a 0xa4145808904e5) (w 0x14242ab85c3156a 0x2fc4128c3108b2 0x128439987e5102e 0x15e2044c4e3147e))))))) (q (q (q (q (w 0x35945814221944a 0x1dec43f80e90c6e 0x9bc1368221109e 0x155c2e185390302) (w 0x1284399849d0de2 0x161a074c4e3147e 0x1e74110cd43047e 0x1484110879a849b)) (q (w 0xa407489c9049a 0x2bc0af84590a12 0x2242978b13013a 0x10a404e800f029e) (w 0xd841be839b0926 0x545898433075e 0x14c40ec852f043e 0x2452044c06f0872))) (q (q (w 0x10cc2328089123e 0x27b43e5408980de 0x170c2bc826d03b6 0x138c4e28733147e) (w 0x1f243ed87d90942 0x12a400a8b130112 0x10e4297821f0736 0x2260ec85310852)) (q (w 0x224232800f138d 0x10c200408983b2 0x53e310884081d3 0x3c4e385fb07fd) (w 0x57e037808908ca 0x45411f89b50cc1 0x188c28d8d430226 0x108411e81f3007e)))) (q (w 0x25e4229841d14f6 0x248407c806f1242 0xffc1e58401143e 0x92c3b186d2807f) (w 0x189424e86ab0842 0xffc057803f0066 0x14c400a815f001e 0x1fc08908ca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(2,1805979736741134346),(17,972878685924491417),(18,8597209682773582397554),(19,409868250168680467),(22,827043686533867342118183862342),(25,1425454),(26,12215115830),(27,37782510941179011878223904),(30,30226724568579882954801181),(31,116012369559703),(32,542281209391555010140188172302),(36,1117005966949474319),(47,1277980),(54,66498631664601462463430801),(55,229),(61,9298226494914899878030),(64,4612172457768638611488),(70,986407079543119986),(71,127242468005662085500534803),(73,10183021592041931055122),(74,75264635128894884081279129),(77,12148154512),(82,1765440742353985554),(86,1116995523670524058),(95,12214255649),(96,1135009372893020214),(98,121510666289266),(100,96217938993297),(103,1058466873409642610),(106,12766061198457352970266),(113,14942272563558670942235),(114,936862535504150543),(115,86871888756769),(116,113813011087375),(125,1441248099434954784),(127,113810192195737),(129,571983612963129055019895357466),(130,12415533088),(131,1288047087694594070),(132,1288047087694561294),(133,136354475524129),(134,12415631392),(136,124829560228981707861385233),(141,202317388062737),(143,1117021362931605559),(145,69823878784449526273507442),(146,1585320401054597152),(147,1288047087694594062),(148,1585320401323098144),(149,1135043460707532914),(150,13892837530),(151,15503999127),(152,113808983597131),(153,927828394321231905),(155,85772108693537),(159,8264852999535111446559),(160,3758481440),(161,9298217486068189880434),(162,3579078221848289452046),(163,1117015867520688157),(165,50583642456090),(167,136901680922682),(169,68915708536074926610923634),(171,1558361475721682970),(172,123155772473377),(177,136354475409441),(184,127005338247217),(188,120408737988662),(197,14905419600110310195234),(200,463901001343295505),(202,8301926628362580910103),(203,15100788766),(207,2089335797133173826439968242941962),(210,767611684168065468537604784168),(211,472934040799199271),(214,18438295717155610491609113),(216,1040455771018895529),(217,29319845736436971480891424),(223,10671595665),(224,123155906691105),(226,129207314800815),(228,127006882013353),(230,136354945843407),(233,1058469621383405766),(234,1117019716349010086),(235,16644907145),(238,7870322672225898957079418149060642),(245,10994520702001000833034),(246,10994736874783114616842),(247,10994736881380184383498),(261,15638143153),(263,1026919682966642856),(264,842273745968218226),(265,842273747243212914),(266,1058470170803470504),(268,544757696995631995089851752600),(269,119861331419251),(270,1117015866715340832),(277,69823841746828046554751146),(281,60152678555913023355153157013407359072),(284,2176968032515577339926),(296,450647957179610338971116322833),(303,86871888822305),(314,1116993324847669278),(315,34456821090472030252523530),(317,100617462112370),(318,102816485367922),(319,102816619585650),(321,100067639189619),(327,1012672735015357640706493792288),(330,17780412345093373533898017019485372426),(331,116560246309013),(332,75264192533139554221342835),(334,7969808679346279465096),(336,66497598520821549844570252),(337,1135043461982617789),(338,1171545),(339,8523229028602338467990),(346,129205167054999),(349,1053962723153625202),(350,6899906540717217112215),(353,37783138157505163081015310),(368,827030392408090240864179445777),(369,3579064710501329395744),(370,78617229123606),(373,8264961083726608728111),(377,34760639186070445586989094),(380,71952335094390630085134960507564015639),(384,1360181105307025455),(385,32989040082969),(387,940939013525403961419945697309),(388,851283145722814619),(400,1053956124741918766),(401,1950152650922614810),(415,8634058098081557733406),(416,175925887434799),(420,102816619053134),(425,15100797073),(426,14499591248083033849922),(428,1558296054712647754),(429,1646745),(431,1585320401323032608),(435,179225630408775),(436,179227241021511),(438,69823878784447326914224270),(439,14094557367),(447,202317387866183),(451,435578046347533668746836626380672779640857),(453,8670996655768945770638),(455,1121522763334623347),(456,1058466323519627465),(458,614088687937914312288799735923),(459,6752183897313234911246),(465,7017998479299053705295269300813850),(468,2211005499581924213504224828604426),(469,12175328513094859710474),(470,4549806655356813774617112663118893514687528970),(476,1053962723422486682),(477,102816619290738),(479,1558295504352788506),(480,436899196801646618),(482,30225580672271335360290833),(483,1135036313881764015),(485,113813212414094),(486,136351992635535),(487,129207784546474),(488,9298217483318403924109),(493,1288112508703596570),(494,12322906976431257542726),(498,65289816399338940839149704),(500,9297870640721590616094),(501,9298217483319410770074),(502,1504246261309063238),(503,1504246261309063182),(504,1504246261309030414),(505,1504245711217672206),(507,65289853522512868277403784),(508,16644841596),(515,96768433111086),(517,563003285104230429),(524,1053944578527313966),(525,136903895752818),(527,896344759403363218228358414410),(529,1026944424327389329),(530,11812397102),(535,1522266157712302098),(536,1801502528748806162),(538,14295916658),(539,120410819158130),(540,14698569842),(541,119860996235379),(549,563003285037121565),(550,7859263322892843270280),(552,1445708812874612768),(554,1010189298781438891347935494169),(555,124259378307186),(556,17594266599438),(557,14508844000472858901004302),(558,73752592536779443454320793),(559,1026940026213752974),(564,118757322809415),(575,247724369865023502),(578,16711803063),(583,32342381650910976496230442),(584,68722698215453),(586,25841274978329),(588,3579082729847909646368),(589,1040432681274695731),(590,413),(591,432),(592,420),(593,1612398074918617126),(594,1058470171273437386),(595,1116992773346951200),(600,986403780672307293),(607,139100435972153),(613,16617317561419301641822435184342130698),(615,1026944424931451080),(616,252227420206399502),(618,9335079442422691348680),(624,8301958157414907936913),(625,416),(626,1139527814250438770),(627,428),(628,424),(629,1012735900393213761054998544402),(630,127008089964719),(631,32438948806682),(632,69520835506133846053937167),(633,1008919578443186230),(634,29319845736435871566487583),(635,711647909720096798),(636,29319845686869884500394006),(637,842274297670262939),(638,166029410222094),(639,1117019716349272262),(642,102816686727282),(643,1139539913509396685),(644,17594266632214),(645,37782879903081534077534237),(646,53332220182560),(647,68723436568618),(648,68726658236496),(649,517972787932479526),(650,111829918476946136319320103),(651,202317388120111),(652,517973337956999210),(657,503638508409663170661393010583121042931746),(658,194621209362531),(659,194621209395299),(660,129208120270962),(661,15705358563),(662,15436898419),(663,15705333875),(671,871585958248666644077842006032),(679,9187528014428624052377),(680,481935193277063238),(681,127008761389254),(682,355810211233259546),(685,15503999151),(689,1621353597059530792),(692,10067058759),(693,136355079848104),(702,130305953980587),(707,53330005327897),(711,7464540823129261119710281981100076),(714,1657393389329047629),(716,307042076882487431396084695084),(717,1139539912234213546),(718,1139539913509134509),(719,1058458625931321514),(720,8744810645413869043827),(721,138554371817644),(722,7383589410300383433029353218596896),(723,138554371571884),(726,15100739608),(731,119861264679027),(732,68723436412945),(733,517286689366230118061172669833153459150879),(734,10551785325185745502233),(736,63779392602162),(738,15571148975),(739,134704335839346),(740,124808731189362),(741,134155586912370),(742,134155586650226),(743,134154512908402),(744,124258908258418),(748,1675403390463148084),(749,112443752373284640605503538),(750,14564114486),(751,136905641074802),(752,136905640812658),(753,139103389261938),(754,1139534963089514610),(755,1117027411990839411),(756,247606446115881703097323814922),(757,1769615),(759,359),(760,1040418382992457758),(763,136904835522726),(768,747790745615525795312550936623),(770,91277921235013572783104045),(772,63140865383266934065693321275441217602),(774,109417084888092659004588074),(775,15503999183),(777,68727262249052),(778,9334903784442890092658),(780,1139532214310420634),(781,32989308665882),(783,68726658187306),(788,1751936541212688394),(789,70730646877534465519370282),(790,1769950939722170378),(791,30226429389155004641198104),(792,481918149437308975),(793,14315123789751604543522),(794,1823994135250616330),(795,1842008533760098314),(796,15089887040847405711394),(797,68726658039856),(798,12282380334),(799,2914837791066583990303),(800,3514655),(801,3547451),(802,1116992773347049504),(803,3186959),(805,193138595101796551330933891082),(806,14647165183078376472610),(808,68723436544032),(809,1058458625931337901),(811,927841585306673206),(812,3023135),(815,23879015370789649801011222),(816,4026925088),(817,3547423),(818,14794739135668052885538),(819,74955503988154381854113816),(820,3187043),(821,3187015),(822,10884029392041627942946),(823,70729761325728686972256298),(824,3186987),(825,3219787),(826,1032495794575179479080858001434),(828,3350827),(829,15089733922307694649371),(830,15503999119),(832,127005405601937),(834,3547439),(835,100615985512590),(836,13355924648406880313355),(838,8523350638987691802726),(839,916146359274931756155043266610),(840,3449143),(841,26391433527334),(842,3547447),(844,8523413677836462268531),(845,463901001410535438),(846,927828394320977935),(847,3288653839),(848,129361814882669232803545114),(849,13208332681418425950255),(850,1058472919313989746),(851,3350845),(852,136355885244595),(857,3547457),(858,2515266406971510306941989988876316),(859,1657381842778980369),(860,70620267543939110368260368219540676648),(861,27808651491856696322809878),(862,125359158403281),(863,15052993570294320398402),(864,1058466322915647630),(866,30830265051111517839310858),(867,127008761307319),(868,1418702609883955260),(869,117269494288334069109948482),(871,1040456872140914830),(873,11807033199947459985440),(874,3514703),(876,3187027),(877,15503917209),(878,123155503128600),(880,1630371791766306890),(883,3514715),(885,129208120057970),(887,1441184320109936669),(891,1099002566443196530),(892,32989308600346),(894,1053945129088696474),(896,61057653792546199668441134),(897,136903023099982),(898,3449191),(899,124259512238194),(904,31738066224962816010682402),(905,1135035763991093344),(906,981897974974726225),(907,896344759403038889784344436766),(908,1121523314097250473),(909,14630903923),(911,1032479775902164654429017956383),(912,37783175028475312430604314),(915,55310570122401846132989978),(916,1441182120482701337),(919,1950085030084952078),(920,3416435),(921,3449203),(922,4125806660891960694058131874778857705832775714),(923,3039585),(924,119860660191347),(926,120906233110587044828446770),(929,486432744248049696),(930,14497234967),(931,1135043460573380701),(932,127005338452127),(934,1013393482733314071),(935,4026916896),(936,136901480038553),(938,517946946456313882),(939,53332220174368),(940,68727262240860),(941,1072111387911765720222245584913),(942,9298276030114432434290),(943,409860003831472150),(944,124259109585010),(945,86871620321313),(948,15503868087),(955,16711852146),(961,8523418198480466337951),(964,824246703410585742),(975,115459392487574),(979,138548129792049),(980,127558852665527),(985,68915524023598193443070102),(987,1630431714076123171),(991,936862531476611143),(995,10551893420373096783894),(1003,3837359667078345654304),(1006,1117006519592149162),(1009,6936818044912748806259),(1018,52174227238944534428444760434744295434),(1021,14020966716625668972576),(1022,9297870661063897899023),(1024,355810211233259542),(1025,347),(1026,29319698108436786014584863),(1027,573056111261534617207921430499201758068770),(1028,37782879880570134352855066),(1029,119861331779699),(1030,13960339601),(1031,911156513674562002119505051682),(1032,9298276030114096889970),(1033,14497136807),(1043,10604478497),(1054,76170960639791918406385712),(1064,11585118278274758623263),(1073,8375673092609590755485),(1081,1117015867454504992),(1088,52174531574135881641439197620817240110),(1095,1062978720179241074),(1096,130872971697813208642543630),(1102,842273746773524594),(1108,1058473471284658290),(1109,136904366006386),(1111,120411020378226),(1113,74962071826278523992588402),(1114,11409670193),(1115,1504255607157899334),(1116,1441220604195176480),(1118,8744783628215493673102),(1119,16644177969),(1120,76170997623369657875005612),(1121,3383599),(1122,3383583),(1123,37782289436121743336136726),(1124,4543799548086983461980589080707103),(1125,1445708812874547232),(1126,10551947470165694996502),(1127,86447346669393529881239574),(1128,1058459725644046478),(1129,1058459725644292241),(1130,2066251526631850197006),(1131,102816283074587),(1132,53332488618016),(1133,1135011021960085660),(1134,8264979067335235330075),(1135,309519468192151197979343462434),(1136,1121516167875862643),(1137,1008892086827352125),(1138,96768164479022),(1139,1017933924792713330),(1140,14497218767),(1141,1040451924406165709),(1142,16980574304),(1143,8670987640872774353070),(1144,125358889861273),(1145,12323397862743259406350),(1146,1585320401054597151),(1147,8486484160886587252763),(1148,837770147146154099),(1149,29319698112917294823981078),(1151,11584825526706189361181),(1152,1121520564580032626),(1153,3383611),(1154,711647912471961630),(1155,123314123386405014953541657),(1156,3481959),(1157,12323397901226233946126),(1158,1058466873409683663),(1159,123707340349585),(1160,9187496477684279722098),(1161,120960977551474),(1163,1441220604195110944),(1164,8412692695292820635790),(1165,1040432681274695830),(1167,1026937277300465809),(1168,1058448728514674830),(1169,11142297321521979711530),(1170,101167352111254),(1171,1135030261869445181),(1172,846779546565165170),(1173,175925618925600),(1174,1139547610090455154),(1175,109413957820530),(1176,108205613165563492789141574),(1177,10551947470165694996494),(1178,8043600154838469697559),(1179,1040455770481967273),(1180,1026944424931451097),(1181,127558852591791),(1182,1013406134097330321),(1183,1441220604195176496),(1184,1040432681274703918),(1185,1058469622188712090),(1186,15101272268),(1187,14698610802),(1188,134155586986098),(1189,1441278886632980512),(1190,1139534962686836850),(1191,1121511768487010418),(1192,1612345298024603689),(1193,932341340871843994),(1194,123705729695897),(1195,3514721),(1196,1855536377958367264),(1197,1058466321506099314),(1198,3481935),(1199,14497210551),(1200,1121531010678726806),(1201,14942272563556993196059),(1202,3383643),(1203,2892123),(1204,3416379),(1205,1292566082363932698),(1207,7969930276536218427532),(1208,127007553347786),(1209,1139531116141191322),(1210,3481903),(1212,1026944424327389391),(1213,11031603344631304355874),(1214,37783174879837282938126358),(1215,1441184319573041169),(1216,12322785372643577421855),(1217,12986944727088460570656),(1218,1040432131183337622),(1219,8670816494190054449266),(1220,3416445),(1221,932341340804694166),(1222,120411019985010),(1223,14315123807345938333762),(1224,1135006073687965820),(1226,123615100178952994213257226),(1227,68916852234211894783967389),(1228,29319698112917294823981070),(1229,8670811988390866919538),(1230,29319698108421941600968726),(1231,1026941121899708530),(1232,1058471271858921586),(1233,2213825487468333629454),(1234,3383631),(1235,3579064710502268796942),(1236,3416411),(1237,127007553347726),(1238,114363102470286),(1239,8782530966338077492384473463119886),(1240,1044962120432017583),(1241,1040432130981970062),(1242,138550948626493),(1243,71032472508611137922777203),(1244,8377647825138995449960361045000223),(1245,1135035759427665981),(1246,127006143864946),(1247,125358554341521),(1248,31738066224965565326655522),(1249,9335110950026084720754),(1250,8633787858466026315806),(1251,1053962173465280654),(1252,8634112177563386011744),(1253,125358218535071),(1254,66196252509633430609363084),(1255,371),(1256,130872972157180921396854798),(1257,8265118739953760731278),(1258,3481969),(1259,1135030266030686301),(1260,138554371612844),(1262,3383659),(1263,842273747041992818),(1264,120410080493651),(1265,846779546565034098),(1266,7261360160768999016160686343028808),(1267,287),(1268,7261682063565781206096727329161263),(1269,8486484158686758821927),(1270,842273197286178931),(1271,65289669010057027776749704),(1272,14697775193),(1273,8671010171516301705330),(1274,1013412731167154326),(1275,247607957310063223078939590666),(1276,1193225992035504769351963476334033625973735442),(1277,264949393987766175309473579026),(1278,837770147750133875),(1279,6973639401789924311054),(1281,117108257243250),(1282,14698012786),(1283,11437499272096421175334),(1284,136349642858551),(1285,1117021362932006955),(1286,68726658138172),(1287,9298212975317508284491),(1288,1504255607157899278),(1289,4026990640),(1290,1504313881341321286),(1291,321),(1292,19949416053143706691321866),(1293,23879015370781403396653070),(1294,120410416455855),(1295,1058466322848465038),(1296,986391134678106271),(1297,247617327407619541977706930210),(1298,96218408665131),(1299,96218006151318),(1300,1058448728581857422),(1301,123155503652897),(1303,96218006151321),(1304,11812593834),(1305,13651108582383788974135),(1306,282280554095039643588122443799),(1307,1013406683853103150),(1308,3481963),(1309,3579064710502537543712),(1310,96218677321870),(1311,3416427),(1312,563003285909757984),(1313,8265069188805604884512),(1314,136901412487222),(1316,4243233054552609906714),(1317,12550660142),(1318,16711606441),(1319,1711436585058926652),(1320,1058448728514699406),(1321,118761148981398),(1322,1139531114798792861),(1323,127007486197935),(1324,101716571013289),(1325,123313975794438577060413468),(1326,1053965468711075873),(1327,115461070446742),(1328,1720487),(1329,563013182521401386),(1330,936862535503962271),(1331,1360143716006092842),(1332,14496882838),(1333,14094508182),(1334,120410617782426),(1335,9150598470542459920441),(1336,123709353934998),(1337,481917599077490714),(1338,10994750418568285085706),(1339,4612167947571941343249),(1340,136351858401432),(1342,1441220603389673501),(1343,1008925627032780833),(1344,932356186829086879),(1345,8264866511983597060112),(1346,10671497249),(1347,123709152288921),(1348,10671562897),(1350,262473513392659557448776220682),(1351,1013397337668722830),(1352,7969898751338826875028),(1353,837765749569536142),(1355,1139539913509036205),(1356,125358017396889),(1357,102266863738995),(1358,1008925625757204537),(1359,12765709902292852555850),(1360,6715263390866586460175),(1362,842269349196808334),(1363,1040456873416491215),(1364,15089999657227509891106),(1365,1117021358166696035),(1366,24181431311140196295327758),(1367,1414190210337841178),(1368,1441220603993653277),(1369,119860660461683),(1371,8412665670396320243912),(1372,936845490254913676),(1373,127007687565462),(1374,29319698112943136233275424),(1375,3758489632),(1376,125358218330254),(1377,247605539200129040543652315146),(1378,1139539913509298381),(1380,136355079987377),(1382,11806974655902626807840),(1383,1657384043413250121),(1384,563003285842886688),(1385,102815746965565),(1386,1657384043480358991),(1387,15503917206),(1388,369),(1390,4612154436773059362848),(1391,37782289539703984942719001),(1392,68727262240828),(1393,15571149026),(1394,4026990624),(1396,12987070831177367224352),(1397,1769682),(1398,2213861508018545573910),(1401,12282290222),(1402,136904500256972),(1403,12148154542),(1405,58830449360938),(1407,112443752373284640605765714),(1408,1657384043010449455),(1409,1585320401322639377),(1410,1585320401054588960),(1411,856720401243413320762238025787),(1412,100616052662417),(1414,15503917239),(1415,100617193595030),(1416,12987624833855320195104),(1417,127008761307302),(1418,127007485976746),(1419,1657393389530521617),(1420,123155906789409),(1421,335),(1423,1058466873409683661),(1424,486447589735653418),(1425,127007553347743),(1428,1121530463204868153),(1430,103915862737067),(1431,127008090243279),(1432,10551893412126692425745),(1433,563003285842821152),(1434,1134992876326101023),(1435,104576031409769848825667615),(1437,68726725247035),(1439,1441184320109928477),(1440,517946396431958042),(1441,1135020366264647741),(1443,100616052662426),(1444,101167351988383),(1445,53332488683552),(1446,1135036313881903306),(1447,199027308986435),(1448,129758144053347),(1449,13577366647034503503951),(1450,8375664079363223412878),(1454,309517956149306867213540851746),(1455,1657393389530579024),(1457,9298217483321558556876),(1458,14496194583),(1459,468418345470132256),(1461,544757697290793403921059741836),(1462,14094090383),(1464,2028436574840827119644608366379039),(1465,1666456664415027250),(1470,136123914096138964260731154650880610000906),(1473,102815008792729),(1474,118760544854169),(1476,7564079388915934544008),(1477,3984933619667954950176),(1478,1378133375638200343),(1479,3357573164031870754841),(1480,1630361895557636173),(1482,1139531115805499549),(1483,927828391167139870),(1484,120411020419227),(1485,5111721883151878862502219238080528),(1488,1058466322848489614),(1490,1657522581810946093),(1491,5111707018198229804413790208655390),(1492,12322780866295170981919),(1493,8265069173412978876431),(1494,833262149740863630),(1495,1026942225773822109),(1496,14508844000472858901004305),(1500,15503917215),(1503,130306826453197),(1504,1135026963334570077),(1506,1585320401323024416),(1508,14497210449),(1509,1121523865060548665),(1510,8412701696994047139994),(1511,1139547059999432732),(1512,76473708738656327737770163),(1513,129207314809039),(1514,827020117203354897943815487502),(1515,1013397337601654926),(1516,1842027226665984034),(1517,282280554205729115229634494482),(1518,114363101986891),(1519,12683968544),(1520,35365286459720864111280180),(1521,563008783803605040),(1522,123155906756641),(1526,14497210518),(1527,2150183023526277184971203076702218),(1528,1026944424931295389),(1529,1441184319908610073),(1530,123708346933398),(1531,911200039874679658851469107230),(1532,102816485294234),(1533,15100985398),(1535,16980033590),(1536,1139531114798727325),(1537,1657393389530382383),(1538,1058449279075868826),(1540,109413152407694),(1542,12214255646),(1543,1013397337870123150),(1544,1013412731167154318),(1545,2211047596191724694479830755115018),(1546,9298167939323516395550),(1547,8670987648019868377263),(1548,8486213898727913283599),(1552,1040428282691272873),(1553,9150625516330956480680),(1554,1121505171148685462),(1557,12282380463),(1559,13355966618),(1560,8634112154473641828406),(1561,16979836958),(1562,10604216350),(1563,1139513522210095274),(1564,1053929182612791326),(1566,1121523865061097589),(1571,123159127916625),(1572,12765628834750780792858),(1573,990912328639144093),(1576,623989487689222115993114116126),(1577,68723436552224),(1579,7600878300365559554063),(1581,1720463),(1586,120410617364573),(1587,13208386729564038815782),(1588,96768767614991),(1589,1062978719843836079),(1590,12349530255),(1591,37782879903088682245521440),(1594,8707921672960638042284),(1596,409860003831472142),(1599,13355924648408021327914),(1601,76170960720874311200276522),(1602,1026944424931434653),(1604,8412557571359201657000),(1605,123155504037921),(1606,129205167063215),(1607,990912328102273181),(1608,1117005963795857440),(1611,12349530278),(1612,8412557571909225906343),(1613,120410617757789),(1614,136899801645086),(1615,113811198918822),(1616,15571148966),(1617,76170591758938245439946782),(1618,1135036313881682090),(1620,120410617364555),(1622,4026794001),(1623,463901001343385614),(1624,11437499272096421175318),(1625,8375664084311025746090),(1626,9298140911124588765262),(1627,128657491878030),(1628,8486430115490425069607),(1630,8265123242997524987979),(1631,481918149437284378),(1632,100615985537169),(1633,69518842685763405895426071),(1634,97019654687312215718232095),(1637,1117019163639275559),(1640,411077715929231053555777641852316439298066),(1642,56631426072614),(1644,175925887361056),(1645,1441184869798633497),(1647,13577920644214764085296),(1648,23878056036510077672480790),(1649,101716705263788),(1650,62870562861605474578579596),(1651,95667175784480),(1652,96768768680078),(1653,122408351372412926619615298),(1655,35365286531782855188946978),(1656,747805852612901954708832616486),(1657,123315045737123898500644930),(1659,127008761307311),(1660,788217906391629969),(1662,12987070831177366765585),(1664,1053956124741918895),(1665,101167352119471),(1666,113811735838895),(1667,8276094665860160089353458796740640),(1668,14351864159359312584731),(1669,7870515857365382719099762496520224),(1670,53330340937759),(1671,3837359667078278545440),(1672,13208337187768711716937),(1676,309514329630138465305336471574),(1678,52174349017582079009859655311515041832),(1681,117570471175457090184601610),(1682,108211921663782136115421222),(1683,139098825359393),(1684,122406174417886809864421391),(1687,129206173704365),(1689,6369414462570566893675908771987500),(1690,1040432681274704047),(1692,981868287690743863),(1694,86441553765684210439553055),(1695,101167352037399),(1697,113811266068646),(1698,202317387915281),(1699,1441182120080048145),(1700,14020088509750865256508),(1702,1116981228944457744),(1704,11807033183451094679607),(1706,8634112156672665083962),(1708,136351656902713),(1709,8634058125026035843231),(1710,91277847448039477437923375),(1711,104576695564622343550132250),(1712,9298140877039728304144),(1713,3579082724899838877728),(1715,14905446625006609326090),(1716,12765556771658043711519),(1717,6979977264),(1718,129357276573792385525563407),(1719,2535548817784198423396314847182882),(1720,1135033560404377661),(1721,76169041687463665823301664),(1722,8597025012095827361942),(1725,95667175751712),(1726,128658095661223),(1727,1053955570891857998),(1730,136350045315097),(1731,9298212975316300472413),(1732,108203104088588605979025455),(1733,1117021362930966571),(1734,708177872841491411418101317646),(1735,7600896314764337471503),(1738,9298167921727169224736),(1741,1135035762783133774),(1742,114857251076358489888112700),(1745,9298140900131283918875),(1752,127008090218646),(1754,8670987648569691291822),(1759,166029410254886),(1766,128652524994609),(1767,1139531116342124698),(1768,1035914782559707169),(1771,109412029908202684592807978),(1776,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c3d584bd1605 0xfa044c81d0ed6 0x11f448c403f816a 0x119a089c06f08c6) (w 0x34644154115807e 0x2fc40e881b102a 0x10ec062415f8f92 0x1cba0ecc35d09b6)) (q (w 0x87e349849f09e2 0x23c2110c06f06c1 0x1bc4bc424d80de 0x9960378a9884bb) (w 0x2462139c06f156d 0x1bc0cc428180de 0xa160378af48333 0x2eba145c06f0d79))) (q (q (w 0x1bc459429b80de 0xc4e0378ac085d3 0x1b3a198c06f1395 0x1bc26a436180de) (w 0xe4e037845e871b 0x32221fac06f0845 0x1bc64c43ff80de 0x108e037899e883b)) (q (w 0x2f32227c06f1341 0x1bc0a9445f80de 0x48e037812282a7 0x3212231c06f099d) (w 0x1bc5f8446580de 0x122e037899688fb 0x247a107c06f041d 0x1bc4df44cf80de)))) (q (q (q (w 0x136e0378aa689ab 0xdb2278c06f1179 0x1bc1c5436d80de 0x146e03789f28717) (w 0x92298c06f0f65 0x1bc49c402580de 0x19842248cee80df 0x11265708a0d15ca)) (q (w 0x64c16c841d192d 0x14ee1578abe883b 0x2bea29ec62110a5 0xd441a6803303ca) (w 0xfc6d84541905a 0x15c61428557965e 0x28ca2bcc3310f99 0x2ea22d7c34f06a2))) (q (q (w 0xd346b445fb9636 0xd2c2fd4607869e 0xd3454f45fb869a 0x10e40954611869e) (w 0xd441a586a28c2f 0x14f629e88548d7b 0xd342748a390dc2 0x189442346cf86a2)) (q (w 0x1e3c5f287288dc7 0x21342ab84890902 0x17ec38288430d7a 0x1f3424e86ab0942) (w 0xc041c5470b8ffe 0x211442180f11442 0x21544238611116e 0x170c13186210c4a))))) (q (q (q (q (w 0x1ccc342895d0dce 0x128424f84e909ce 0xd3c1a8834d0696 0x213c12588530e16) (w 0x108a180c7ff0d9e 0x80c5f7470b813a 0x223c0fa81988e5f 0x15742b385b10b16)) (q (w 0x214c57185291202 0x1ffc125849d0e46 0x1af23bac84f0a52 0x1dd435ec84d0bde) (w 0xc063ff86cf0602 0x211c0688a8f0edd 0x22dc1df80430096 0x257437387cd07e6))) (q (q (w 0x211427484e70bf6 0x1b3e1a7834d0696 0x1b3c47385290d79 0x150442787ff0552) (w 0x273c2d746cf8602 0xc0441686cf0b5f 0x16be2d7882c8d9f 0x12042ab47758602)) (q (w 0x1e665d0838c8efb 0x14a42ab845709b5 0xe341c8808c8f63 0x1af2046c439076a) (w 0x15043ba884f0f62 0x1ffc18086cf1086 0xe4640186068603 0x15064168947108a)))) (q (q (q (w 0xc042a082b517d9 0xddc4a389c68a83 0xa022a0c5410bd6 0x115c140c06706ee) (w 0x115e2a083010a56 0xad42a0c0670625 0x71442246bd8602 0x115c35e882d0722)) (q (w 0xe4618085790602 0x2bea22bc621078d 0x115c4278b4f1826 0x170c429856104ce) (w 0x1c143998a390a8a 0xd2c17784a109d2 0xc4248351069a 0x16bc1808223069e))) (q (q (w 0xe42683910a5a 0xe4645b86e310a5 0xd2c274857992ba 0xe0018843069a) (w 0x17942ce89370331 0x50e294814303ee 0x210a2cec8e71089 0x188c42388b7162a)) (q (w 0x1af60fb8b148bcb 0x213c57d81db1629 0xc1a8834d0d7a 0x273c2e146bd8602) (w 0x16be35e85ae8d9f 0x214a0e9c1d31289 0xe4442146bd8c4a 0x1b541a6834b0b5e)))))) (q (q (q (q (q (w 0x303c3d7439189ce 0xefc3e680d101ae 0x16741a7834d0c0e 0x20b429484e70dce) (w 0xc0400183910286 0x33dc180459d8552 0xe4600183910a52 0x22dc021859d108d)) (q (w 0xd2c1c8884307e6 0xe4627386d5069a 0x28e437085e510a9 0x213c57d84e903b6) (w 0xc27386d50722 0xc041a8834d0696 0xc0621c87688007 0x11c43c781611475))) (q (q (w 0xd341a589470836 0xe4642986bd108e 0x10e41c8836f1085 0x6ca1c8c003102e) (w 0x28ac25d834f069a 0x18844238855081a 0x21143a883490c4a 0xc40b827f0722)) (q (w 0x2e440b41b390a6 0x121440b459d8006 0x16be42988430006 0xd2c30385790dc9) (w 0x20b41c88845069a 0x25fa2bcc5af0366 0x1dbc37482550d66 0x5a40b783bf0f5e)))) (q (q (q (w 0x2dc343813901a2 0x6cc416834f069a 0xc40b8391108a 0x1a1a2f2c5790f9a) (w 0x1b444d483bf01a2 0xd2c2f28847116e 0xc40b834f069a 0x1f342d78391108a)) (q (w 0x5a45a345798af2 0xefc06b87af01a2 0x26a430387cd069e 0x15e402183f30da2) (w 0x21141a6834b0b5e 0x205c0d9882d0722 0x184429e40d78006 0x1b444d480d7108e))) (q (q (w 0x16bc2bc804307e6 0xd341a58391108a 0x103c1528abc81af 0x4d409e81670ede) (w 0x2dc1a6834b0d0e 0x11b20d9c003102e 0x23e453080191016 0x2dc06b80ed01d6)) (q (w 0x6cc152c003102e 0x1ffc12483968367 0x10c0d9884300d2 0x59c3b7813d0d0e) (w 0x205c05b82a5026a 0x1b3a0d9c8470006 0xa9606b834f06a2 0xd2c66a434f84c6))))) (q (q (q (q (w 0x5043ff439186a2 0x66c1c8884d130a 0xd3c16082c70592 0x6cc3d7815b016e) (w 0x6ce4238003102e 0x24c21a7c31d11fd 0xa9425082630e0a 0xd441a5884d0b3a)) (q (w 0xd821a5c003102e 0x12b21c8c09d0086 0x1f32139c3b304e6 0x25c21cbc1b30bf6) (w 0x1ea21f9c5570516 0x121458681bb072a 0xc40b83971086 0xe5e2ce834b01ae))) (q (q (w 0x26144d9809d05c9 0xa9457d826303b6 0x1f340a88351069a 0x211c00188170366) (w 0xa961cb87ff0696 0x246c1648acd11f1 0x6cc3e6815101ae 0xe5c3ff81b7108e)) (q (w 0x213c00188170696 0x2e424f86b3054a 0xe35e8003102e 0x35e20e8a4d0331) (w 0x1a9429484ff1025 0xdc411041b38c4a 0x6ce1bd81b2854b 0x13c172c0df024d)))) (q (q (q (w 0xd3600189948697 0x1b121a8c86302a5 0x266404183830062 0x144402899d134e) (w 0x96a041c003081a 0x284a1b8cab9042e 0xeec03f8d59047e 0x3394077871b000e)) (q (w 0xdc40c7818d0672 0x120401d8223062e 0x2ae20c6c62302ea 0x5d40c68b6b15ee) (w 0x5d601d835d0446 0x6640d780b91139 0x636494832f0666 0xce612a814d157d))) (q (q (w 0xdc62a284690b85 0xb141a282bd15a5 0x231416486ab057e 0x10c11f812711aa) (w 0x6dc0fb8921046e 0xed42528bd2857f 0xfd428e439796c6 0x129602b813a88d3)) (q (w 0x306465c44ff816a 0x2a945fc81988a7b 0xc4a2bcc1f714a2 0x25ac083459d8086) (w 0x17964828ba68b5f 0x1f822fdcd731039 0x17d417446078292 0x2b5c1bd86eb1152))))))) (q (q (q (q (q (q (w 0x154c2e4846e85d3 0x26ba2a9cad706f6 0x8bc0be853b103e 0x25d424f880100a2) (w 0x8ba308c00309d2 0x92c27489751996 0x20fc60887c08d7b 0x188c456865114fa)) (q (w 0x2f1422286b88d8b 0x1b14441821d081a 0x1af40218035059a 0x92c14686110fbe) (w 0x139c4ab84e90282 0x21943a7849d0d56 0xc4b181068d73 0x1b163938ae48d7b))) (q (q (w 0x10241a58d230d95 0x139c2868b4b0c82 0xe042a846cf8006 0x140e00185030d96) (w 0x1b8e0cc83ff186d 0xba400a837b0d49 0x10fe21f83588d4b 0x7362ab84890399)) (q (w 0x3092372cb1b1301 0x1ba61bd81bb0172 0xb3c050814912f9 0x1c9e4ab86a08dd7) (w 0x22e20b3c16719f1 0x2dca3b4c4bb1196 0x2534176476f8852 0xc4fd4775925a)))) (q (q (q (w 0x1600180048f1f 0x18da31ac0030c69 0xc35a46378006 0x1ea6001898e8d6b) (w 0xd5235fc0030d7d 0xc31443558006 0x18b6001862c8c53 0x1822275c00309d5)) (q (w 0xc5f046098006 0x1ece0018b5c8f5f 0x19ea3dcc00312c5 0xc50c467b8006) (w 0x67e001819e8f9b 0x33423f7c00319d5 0xc67947ff8006 0xeb600183ac9007))) (q (q (w 0x348a402c0031a51 0xc4fb48178006 0x20b60018d089043 0x9da2ccc0030b31) (w 0xc07142778006 0xf6001803c81c7 0x241a41bc003135d 0xc4dc48438006)) (q (w 0x211e00189f8908b 0x2dc2424c00316f9 0xc317484b8006 0x192e001864a8c5f) (w 0x341a426c0031445 0xc1e2484f8006 0x11560018454878b 0xa521c3c003070d))))) (q (q (q (q (w 0xc6b742958006 0x1fd600187f490a7 0x132a365c0030d95 0x231409340038006) (w 0x215635580d10997 0x2176256806f128d 0x8ea431c44f0a55 0xca436c033047e)) (q (w 0x235c57242818502 0x4fe08e813e90f7 0x232210cc1930431 0x6ec47c413f827e) (w 0xd1417a822c9113 0x1acc3428127111b 0x223e273849f0c82 0x198244ac0d30df1))) (q (q (w 0x29dc3b54899917e 0x228e41288151056 0x22a640e8b030ed5 0x1f4c3d2840b0fc1) (w 0x22c621c84ac8f4b 0x1e02459c01d1711 0x2cd40a6847d08d2 0x4f430387a30906)) (q (w 0x5361ae83570fc2 0x1f840a681511109 0x25c1b98220829b 0x11a400680c688d3) (w 0x2cd40a8888517ea 0x1e8c12687e1027a 0x1f320a6c14d0c0e 0xe8463f8573040e)))) (q (q (q (w 0x924025822c88d3 0x17be2f78c668c0f 0x84245dc0d10aa9 0x21041a488bb0172) (w 0x7d44de852a9177 0xb5c16d88111322 0x1e8c0c6850505be 0x9fc08e8149104e)) (q (w 0xb5e45d80328293 0x28a401980510691 0xd7a16dc1270086 0x100c0b7888513ae) (w 0x268a03cc07900ea 0x1e43c082490096 0x2274019800b0336 0xeec05988671452))) (q (q (w 0x63413f8a21090a 0x1e416d87e080f3 0x1aac35888c512ae 0xc5c10b80d10686) (w 0x84c0fa898713be 0x5be17782d680f3 0x2bb404e81b51139 0xc344ef831701a2)) (q (w 0xb6416e899103e2 0x9fc28282c9115a 0x258437b416f82de 0x1e444e8d7d125e) (w 0x22b416e82d91322 0x5bc3f080b30592 0x2cc10840798a0a 0x5be03c81490fc2)))))) (q (q (q (q (q (w 0x2cc3d18bd71109 0x1f0c0aa815b0776 0x5243f0816f01d6 0x18c019407980f2) (w 0x55658187808293 0x56e0e1820117b5 0x13dc18f83390ed9 0x127435583431b1a)) (q (w 0xeda0b7c4e70c82 0x1894697856b06ae 0x14b42ac8b0f1aea 0x305c0fb83bb046e) (w 0x19c0078013036a 0x5bc5fa87628427 0x84c63686230592 0x16400780130086))) (q (q (w 0x23e4502816f80c6 0x13da007c00f036a 0xc4429680d1057e 0x188c10b80e7078e) (w 0xb2452c81990916 0x5bc04d83bb00c6 0x3c0fb823700b2 0x662007cc6d036a)) (q (w 0x18e11d82c5039e 0x2a4c03182931855 0x3c49082c5036a 0xc4a007c0b9036a) (w 0xe9434440638172 0xbec01782fc82df 0x186c15685088427 0xafe31486328493)))) (q (q (q (w 0x1f2a064c0c90065 0x1034020415182a2 0xb5e17985188083 0x2bc2b5848915ad) (w 0xe244e042db86b6 0xd1c582828d05bb 0xbce35586f1068a 0x49a153c2a71235)) (q (w 0x14ec34f82af10f6 0x236217dc4e70c82 0x1b5420283ef0786 0x61c19643a589ce) (w 0x12e442180030d4e 0x19ac3d441878976 0xfc41f78369073a 0x61c1af86f1134a))) (q (q (w 0x2f41a38343049e 0x198c1a589330212 0x51423a84730d66 0x8341794145881a) (w 0xda20c3c5b50b66 0xfc44c187a90cd6 0x11cc0a286d70df6 0x16ca0a2c40d08ea)) (q (w 0x1b5c39683dd0b32 0x2f4466832c873b 0x198c1a2834705a2 0x41a196c39d0d66) (w 0x158c06d85b50cb2 0x6140c4834d0c6e 0x1a9c3868369065a 0x1b2c42183550cd6))))) (q (q (q (q (w 0x11cc25d84bd0972 0x514027840d08ea 0xd7c4b383a2830b 0x244047865c8313) (w 0xd2c1a68106811f 0x27e04f86348123 0xca196c8370df5 0x18a4365434d9362)) (q (w 0x36c24b83ed0702 0x18b405243698696 0xca052c34b119a 0x7414e439d8496) (w 0xa4c2e743a3815e 0x18b43614293853e 0xf941fb846a853f 0xf960cd82b88787))) (q (q (w 0x44e1b081130aad 0xfb624380af1521 0x33a1fbc7ef0315 0x113421d40cf8536) (w 0x113624485ea8877 0x15c05a8bf502c5 0x11ba02bc44d0026 0x1d2226c46d1016)) (q (w 0x4e203ac07d07ae 0x15e05a813d00ae 0x16b4312815d0efd 0x15e02b8a851916) (w 0x113c3b181750831 0x28144a38483128a 0x209c62588b114c2 0x93203ec43900ae)))) (q (q (q (w 0x1f45f281c11166 0x251c02b813d1226 0x29fc14d407d940a 0x209c4a3807d08ca) (w 0xd6c14d407d80ae 0x57602b8be51632 0x97c1b980af17e9 0x15c0ae84d308c6)) (q (w 0x2640ba89cc82bb 0x1fc02c8af70066 0x251401d847900ee 0x1474241825f0ec6) (w 0xf5e02b813d02ba 0xa8601d82a109c1 0x23e405f8b41107d 0xa8406880ef0012))) (q (q (w 0x96c0cc823d03b6 0x2c0038ab90432 0x1d8c01d83d7003e 0x120c23c894504be) (w 0x15c09e86250a3a 0x42a03ec15d00fa 0x1f45f2815d8912 0x85c0cc43d780ae)) (q (w 0x45e03f8117039e 0x8840cc837313dd 0x1da01cc03b0072 0x25c01c84638bd6) (w 0xf5c1d180c7019a 0x2c640e080af003a 0x15c09e807d17ca 0xf5e09e896e80fb)))))))) (q (q (q (q (q (q (q (w 0x70428e835b08f9 0xf5e02b813d07ae 0x147423e802108c5 0x4f41eb8be50ec6) (w 0x16dc01243d780ae 0xdcc010839911d2 0x1d8c28e84df08fa 0x1f402b813d17ca)) (q (w 0x11f408783ec8043 0x25c01c40258a3a 0x741d180cd018e 0x8405780250382) (w 0x8602b813d07ae 0x39c057801d0785 0x15c09e802104be 0x1a6c6e8887c8043))) (q (q (w 0x164019823f0086 0x45a012c0570382 0x2fc1dd82c501f2 0x2bc5648559004a) (w 0x1c6c00980110912 0x316c0ec8af700fa 0x1dc02c807f00b6 0x93401d813d003a)) (q (w 0x8424181c11632 0x544419402580ae 0x5d404c84e08073 0x1fc02c803315ee) (w 0xec232847900ee 0x2f9401089450ec6 0x15c012825f027a 0xef403d83de80ef)))) (q (q (q (w 0x66415080f91242 0x1c55c821904b6 0x203403b801f0016 0x11e44a284650076) (w 0x2f9412f87630c46 0x4f403e8021004a 0x2fd40e0400b80ae 0x2400680570ec6)) (q (w 0x2f9453883f4803f 0x34004801f003a 0x3612004c00b00ae 0x7e02b85ad0c4a) (w 0x8ec11e81cf041d 0x1a7458d83f08043 0xd8c00c80210066 0x3342018bf50bd6))) (q (q (w 0xfd412e8133053a 0x120c05780c7012e 0x7c0058009027a 0x2bc24183c300ae) (w 0x7e004813d003e 0x179c2e382c705cd 0x532012c61d0c42 0x167c52e80250c76)) (q (w 0x73c671820f042e 0xf5403a8021047e 0x8840ec8b890032 0xd6c57585eb08da) (w 0x3340638097099e 0x2c201813d0746 0x2bc0e08b190012 0x57402b801f17ca))))) (q (q (q (q (w 0x2600f805717ca 0x882005c9b50ea9 0x47c456401f94d6 0x2cdc60a8358804b) (w 0xf741d086d11352 0x1d621a846680af 0xca03bc2350065 0x153c14c407b80c2)) (q (w 0x88203ec0b105be 0x111c3d7407f86d6 0x352439087fb0812 0xc7c25d8b3315a2) (w 0x1aac27189890782 0x20dc24f4097893a 0xe4c23740b18496 0xfc09c40c788da))) (q (q (w 0x2d940a540cd80d2 0x2744c640e78a12 0x43e06d850881f3 0x45e017803115f5) (w 0xca08fc1f10065 0x1c640194133954a 0x53618f83028297 0xca0a8c31b0689)) (q (w 0x15e401940fb81f6 0xd44199815282bb 0x50e0a1803282eb 0xc0a0f8cacd0065) (w 0x1b643d4420f90a6 0x8d656887a28433 0x220211dc8dd10d1 0x1a64611425b867a)))) (q (q (q (w 0x97e3ab885e84bb 0x1aac629825b1171 0xa662718969093a 0x5f411842a18ca2) (w 0x8448d42e782fe 0xd4618f84488667 0x1f841adcc151481 0xe4e57d88a486e7)) (q (w 0x209216fc2df1a69 0x206440a87ab0a16 0xe8e5cb87a48733 0x1f9440a83511049) (w 0x19b40d243c1903e 0xf5e0818032834b 0xa9e0db82a70665 0xa9a199c09d05d1))) (q (q (w 0x49c1eec09d0086 0xfb627386410a12 0x1b3c1f8c8170a05 0xd2c4498829114a) (w 0xb821fac4e70c82 0x357c41d42e188e2 0x27408144099066 0x1104002843088c7)) (q (w 0xe8459b8c49004e 0x2144164849a800b 0x233432d8969118e 0x10c6070831f08c6) (w 0xe463af839118f1 0xca1f6c0e107d9 0x3841f684638aaa 0x23ec1ee899887db)))))) (q (q (q (q (q (w 0xa9e05c82a687bb 0x11960db80b911f1 0x21d443280e108c6 0x205c3194463907e) (w 0xc64015825308f3 0x212c63c875f0636 0x20a4136861b09de 0x219407088930fee)) (q (w 0x118e231883f08fb 0x121e02782531091 0x2662231c46310e9 0x1dfc4e984170086) (w 0x118a245c4711106 0x118e43a883f0722 0x74a24dc5dd0aad 0x118a0e9c55706ea))) (q (q (w 0xbcc2da44638012 0xfb441f42f3881a 0x11c458644bd90ca 0x12f443488570eae) (w 0x1fdc19983f4897b 0x1274378875f178a 0x118c25e883f1106 0x22921fac87510ca)) (q (w 0x1edc41f80e1000a 0x1b9c24f86630696 0x21942718a3f09ce 0x118c1fa81b310ea) (w 0x14d429b85b0800b 0x20fc1c8800487eb 0xd7a002c00910ea 0x213a1c8c405098a)))) (q (q (q (w 0xb4431c84059086 0x12f633384638722 0x7b4269c6350ced 0x198c36a82e089bf) (w 0x103c24f84e70a1a 0x103e14c886685c3 0xca139c27308bd 0x1c8c179446588ca)) (q (w 0x150c18d849d09c3 0x34c557450b8fee 0x11141e485990d6a 0x16d45e28b050712) (w 0x1ac448189d512ae 0x252c3a186ab0d5e 0x17fc2b684930a16 0x11921e4c40d1126))) (q (q (w 0x20fc00283c90496 0x148c18c8ae48793 0x94c321873104b6 0x127c271824b049e) (w 0x1fdc414826d1096 0x150c1e484659126 0x21942ff883f0ada 0x20a415088ac8793)) (q (w 0xf24313450b9126 0x178c09143c99106 0x1429485070a36 0x121a091c3c90c4e) (w 0x212c22c83c9849e 0x1aac0a884e0890f 0x2c402189b682a3 0x295c3fb88930066))))) (q (q (q (q (w 0x295c01944e1876a 0x1427081228a0f 0x14a467b8db489c3 0x48e002812309c2) (w 0x13861d989451619 0xcc35580510995 0x118418f81031296 0x12bc25588ad01a2)) (q (w 0x1384586806f0c46 0x140918865107e 0x11942ff850a80df 0x15b40378865107e) (w 0x48c0e986a50a86 0x2f14441406f8012 0x12d424e86f110ca 0x1f04136834e8247))) (q (q (w 0x8b21a7c83f1052 0x14412581511186 0x219441f88831416 0x223a230c0330fee) (w 0x2c2232c0510496 0x156c23044cb9756 0xca230c52f0a86 0x14dc56a44e18ab6)) (q (w 0x1bc230450b8a6a 0x14bc36344618012 0x14bc307451b80de 0x1186230806f0a3b) (w 0x153e23083010009 0x158e21c80b91575 0x34c18e8249167d 0x3e22b5c49d0d56)))) (q (q (q (w 0x219410e848708e2 0x1fdc4498461000a 0x20a441f811d0216 0x34445840f98a9e) (w 0x2745a58509096a 0x155c21c84711576 0x220c07c80050a9f 0x3e6230811d0216)) (q (w 0xcc028824b106d 0x11860be8dbe8217 0x18da2bcc67b0a11 0x2c22bcc5790146) (w 0x171e43285b780a2 0x2c22f3c8930fee 0x47441a87e71b1e 0x18de31180f88c5b))) (q (q (w 0x14432cc65110cd 0x49c125888c8cbb 0xcc31686370cba 0x1aac320868504ba) (w 0x14bc24e84e7093e 0x24002830100de 0x9742b1851b04bb 0x945fd4005800a)) (q (w 0x1407c806f0c6e 0x186030836c800b 0x225207cc9fd0065 0x2f3c257425d863a) (w 0x27f21b6c0d101a6 0x233c4148033013a 0x139c320811d0bce 0x11f623e88748a37))))))) (q (q (q (q (q (q (w 0x158e441851b0552 0x19dc17c892b03d9 0xac18d86350c52 0x20a45a087550146) (w 0x38463c804300c6 0x224c3fb8875119e 0x1274355849f023a 0xeaa0f6c4e70c82)) (q (w 0x15401386490ce6 0x21ac31940558c96 0x220a1d5c0e1105a 0x20fc2b6856303da) (w 0x20b4027812683db 0x2b9418c8633102e 0x121c12d824f04a6 0xcc54d88291096))) (q (q (w 0x1fdc44988650bce 0x190c2738641107e 0x1b46824563893e 0x13c426e838d08a6) (w 0x20a418b8ba10d82 0x1be4021877f0f82 0x49c08d825d1682 0x16241b6858b03b6)) (q (w 0x158c6da83b50b02 0x127427387230c82 0x15b4296883f1106 0x1fb408e84ca80db) (w 0x14036425d90f2 0xaa428d406d83da 0x7b423e883e83db 0x21221b6cab303db)))) (q (q (q (w 0x7840f4864b1a8e 0x31e40518a491682 0x2294467882901c2 0x47444987f710ea) (w 0x139c320849d0d56 0x7b41f0836d107e 0x10ac3d441ed80da 0x220a1b6c0270c52)) (q (w 0x2a6c01941ed83da 0x1bb2215c5e7071b 0x5bc5c884cd0af2 0x14845e284450ad6) (w 0x2294432821d1052 0x127437887f7113e 0x28fc2ff842b107e 0x124c002806d09c6))) (q (q (w 0x25441d4442b83da 0x2bec2ba804d0632 0x2c4290874f0282 0x1fdc44f88a51416) (w 0xcc25087051126 0x138c51f8d01107e 0x114e1f08493000a 0x1424093809d0b39)) (q (w 0x170c21484ad01a2 0xd3c290826d09ba 0x190444f88a51052 0x190c250873309ce) (w 0x10ac229883f093e 0x220c0f6800500da 0x26242dd885080db 0x1aac356890312ca))))) (q (q (q (q (w 0x34142b141ed863e 0x314c0198829047e 0x22b444986510542 0xd3e2b6806d107e) (w 0x7860f085930ae9 0xa3c2c68acf1005 0x227c4528a4f0857 0x1d2c39188930fee)) (q (w 0x314c45c81c3093a 0x127435588ad063e 0xd3c0368005107e 0xd3e1fc806d9106) (w 0x20a21fcc00f0065 0x224c2b68299001e 0x3e41f86510066 0x1afc2af837f0a89))) (q (q (w 0x2b841478b910baa 0x22942c68521141a 0x242451c81c3001e 0x13a46298ae513aa) (w 0x1fdc44f883f063e 0xd3c002806d1126 0x2141348846801f 0x2f12036c5090c36)) (q (w 0x21d21a7c40d06d2 0x114e41f837f81c2 0x22b43e084dd1161 0x114c41f80d301a2) (w 0x2e42114453801e 0x133c4d6822088fb 0x17ac23889988997 0x9ec01044cf8086)))) (q (q (q (w 0x2e40da8c2b058a 0x179c28dc03309e3 0x133e432840d099e 0x1354245454591da) (w 0xdbc4af843506ee 0x122e2a288ed0a02 0xce21e4c3c91095 0x76c3bf84ef055a)) (q (w 0xdac110859b11a2 0xbe2277c09d018e 0x127c19c8045102e 0x150443240458a12) (w 0xcc5058a6685f3 0xf2443284ef05f2 0x10c3e087a109ca 0x15ac5c78685013a))) (q (q (w 0x20a424f850918f2 0x227c45688750916 0x3c00288930fee 0x13c217cc83f08a6) (w 0x1504019448b8086 0x140621c836e89df 0x1512267c4cf1105 0x3c456843906de)) (q (w 0x14aa1b7c2f908a6 0x239c489801f0766 0x1e8426e84e50872 0x20a42b580a10f82) (w 0x3c17c883f013a 0x114c002836f0a12 0x14ac067824c89cb 0x10e4473898d14d6)))))) (q (q (q (q (q (w 0x15ac05087c30f46 0x27427288411056 0x3c002836f0a12 0x13c2067c2f908a6) (w 0x27c458242f9940a 0x93c129800086df 0x214448b8cd90512 0x196c46289690d56)) (q (w 0xc7c46388cd0b5e 0x1904350400181c2 0x114c69e83f888a7 0xaa42678001013a) (w 0x33c18f88930ada 0xf8441f887501c2 0x92457244cf801e 0x2140ad44e59052))) (q (q (w 0x214417f88b9122e 0x196c46289690d56 0x18a0adc0e1063e 0x40ad81270086) (w 0x3c2b684cf10ca 0x38427282a91126 0x33c41f831f10ea 0x56e02c80328003)) (q (w 0x62a17fc31f0d89 0xca433044cf8f72 0x1506682803289cb 0x20fc18f837f0d89) (w 0x11c40734545819e 0x206a2b1c4bb15a2 0x214015864b014a 0x49c65f82490302)))) (q (q (q (w 0x944284861b0df2 0x22e46ac80bb06fe 0x139c320883f063e 0x33c24e86ab114a) (w 0x11f2000c5450002 0x3c000825181a2 0x14046c7851a86ff 0x19041bf81270086)) (q (w 0x474000800f09ce 0x14e429b860a88fb 0x70c10084bc8a8b 0x1bc417e89170512) (w 0x196c46289690d56 0xc7c0838aed0b5e 0x286a25ec7f71126 0x13c41cd803300a2))) (q (q (w 0x3cc14d83631226 0x108c5358b6d08de 0x47415484bd013a 0x140443240f38872) (w 0x218c38340f381e6 0xa6e4b482fd04c6 0x41c164809d14bd 0xa6c356865b1172)) (q (w 0x10e418f80f31106 0x3c002847d06fe 0x108a002c001019e 0x5e412480d1015e) (w 0x2b946ac831f15ca 0x4002883f063e 0x18a000c00f019e 0x280c03f400580ce))))) (q (q (q (q (w 0x41c021809d018e 0x3e6d1811d1b1a 0x1fe1268a530441 0x662063c71f0d59) (w 0xb04162827b0352 0x346409886ba819f 0x2400040f38976 0x20da0d4c6210003)) (q (w 0x31e213dc68505ce 0x21a440e829b8792 0x20cc3f6887910b2 0x1bb41d284cc85cf) (w 0x10b4138808e86ff 0xc314809117b2 0x61425c86cb0d7e 0x514239804f0312))) (q (q (w 0x7cc0cc408f88ea 0x51656c850a8123 0x32d418f81ed1295 0x10340c2c82f10ce) (w 0x331401941898e2a 0x221418f84311296 0x7b6419885910d2 0x2f6416f88430f19)) (q (w 0x20d42da8595047e 0x94c1a342718fce 0xe244e0871105bf 0xca43f3854304e2) (w 0xb6404842719296 0x8fc41d8d35046e 0x15742b385b516be 0x10c4d34091836e)))) (q (q (q (w 0x2444d88363054e 0x26243fd810b04e2 0x1bd437986b313aa 0x210425d835f0df6) (w 0x24641a87e71062 0x11c4047807d0f45 0x10c444b87f907ba 0x542047c0e10a86)) (q (w 0x34f401b88c50ff2 0x150c04780330496 0x19ec1ed8102811f 0x1fac03e87931086) (w 0x200a03ec47110d6 0x21144c08add0706 0xe4403e80330496 0x26944ab88f506be))) (q (q (w 0x252c35586b1118a 0x1fac4358877063e 0x215a03ec091011e 0x7b40c4807d030a) (w 0x219c136885080fb 0x127c2068643105e 0x2102047c6570e2a 0x40e41880919666)) (q (w 0x21dc3fc829b1055 0x11ac4b281568217 0xd7c04e85dd0de2 0x38425d8d190eaa) (w 0x93c16583aa82af 0x1d544258ae504a6 0xc7c0ab87eb1036 0x42e08181450216))))))))) (q (q (q (q (q (q (q (q (w 0x215c433831f02ad 0xb9c04781030216 0x1f600081a900fa 0x252a047c40d105d) (w 0x1034433831f018e 0xda085c715011e 0x219a0abc431073a 0x246048815707da)) (q (w 0xe041c48b5f0059 0x252a0abc67306aa 0x20c443b831f142e 0x18840f6810b0122) (w 0x2902048c00100fa 0x23c2068867196a 0x61616682de8217 0x1c3c0c58ba51a15))) (q (q (w 0x36c3fd87b90c52 0x102419984f881b7 0x26241a5818501b6 0x1acc331896513aa) (w 0x1bec37886f50de6 0x20bc40a84bb06be 0x150c41a87e71082 0x2024174882481b7)) (q (w 0x206404e831f0976 0x38408e815f1056 0x10a41b1805682bf 0x1e8c244846b08da) (w 0x27419980a1114e 0x219c599811d0ebe 0x42c06d815f1666 0x1fac24340578c42)))) (q (q (q (w 0x21c206dc83110d6 0x1fac06d833306a2 0x21dc418881b10d6 0x1f4310805710ae) (w 0x21fa02bc0910002 0x22143af833306a2 0x20cc3f6887910d2 0x403e862100ae)) (q (w 0x24604e872680af 0x36e0478b33029d 0x3462085c0e10aa9 0x2462068bc50122) (w 0x53e06d810b0719 0x53c0afc5630e05 0x53e00080db01c2 0x11dc1d6838109d5))) (q (q (w 0x1b7c06e80d908c6 0x55c3628253049e 0xc7c62988b90722 0x21ac3f5862110ee) (w 0x1b5428688d9088a 0x1bc4355856d09ce 0x21da0c4c49d0e46 0x15745e541ed8c42)) (q (w 0xc7c2888ae11172 0x8dc0f68000846f 0x1aac238818910e2 0x1c5442b849d0a1a) (w 0x15c0a7883110de 0x23cc08440578002 0x1bc44d286fb0cc6 0x33a0a7cbc50916))))) (q (q (q (q (w 0x4241cd809d0ca6 0xa142fc848b07de 0x1bc433189a5029e 0x210425d8bc50df6) (w 0x18b401980010c42 0x31e2067c82f011e 0x31c48b414f8916 0x92c3108867063e)) (q (w 0x33c0a780330216 0x292063c0570002 0x1d5c01386410006 0x12e402784e70ebe) (w 0x1fe420684f5155a 0xe0708a0f112e 0xc18f84bb0121 0x36c07082a90c42))) (q (q (w 0x21441448a348007 0x198c32188b9119a 0x1d4c129824f0d66 0xc7c6bf8a4f0102) (w 0x218442d8867196a 0x36c15480030c42 0xe02b8001018e 0x6d427880131849)) (q (w 0x215c2db80330172 0xc00087eb10d6 0xbfc442400380ae 0x8ec41980010c42) (w 0x188408140038006 0x158c4334057811e 0x225c3fc83c88103 0x38463c80971056)))) (q (q (q (w 0x15c07086210102 0x2741e4890a8103 0x139c24384710daa 0x1c5442b881b0a1a) (w 0x15c04087eb10d6 0xc17380030002 0x2060dd8ca08007 0x16d444b827b0e59)) (q (w 0x246028824b15ba 0xc18080b91111 0x296316838c812f 0x29454d84650065) (w 0x62c04f8508814b 0xb4c18c831b070e 0x5043a78791009a 0x2a6c019838f0162))) (q (q (w 0x1aac3f4885b0002 0x25c052882f093a 0x34436482fc812f 0x172c25682630ba6) (w 0x25c1b7409f8ba2 0x29624e86f10006 0x31e53085f30589 0xa1432f8363115d)) (q (w 0x108c536839b013a 0x114a067c4390966 0xc7c12881270172 0x173a06dc82f10ce) (w 0x274131846b018e 0x1904481810705fa 0xcc66c8d6d0d56 0xc7c06d825105f2)))))) (q (q (q (q (q (w 0x421c862110ce 0xc04b80a5105e 0x31e1a88884814b 0x2eac067885519b1) (w 0x221418f82f90066 0x2164419811d0c42 0xc00080a5012e 0x222c14c88a6812f)) (q (w 0x33e28788a0814b 0x127439181870cc1 0x954088815081b7 0xf2433d81268217) (w 0xdfa088c4e70c82 0x2f141e48111088a 0x127437881450eae 0x15942e2414f8ad6))) (q (q (w 0x34c19141878442 0x2f143d585850df6 0x206425a81d907b2 0x16451285ae81a7) (w 0x34456b809d002a 0x61c1d980d3095e 0x20ac18f8aeb0866 0x177432b810b0ed6)) (q (w 0x150c40a88190fca 0xe240d340158a5e 0x24412580831346 0x156a02cc31f00a2) (w 0x195c02c8033002a 0x206440a87e51056 0x25c2a181a90006 0x5c401940158002)))) (q (q (q (w 0x18b43b680db00b3 0xb842a187e7011e 0x153459482388107 0x2462358467013a) (w 0xa1409483b31935 0x174c214809108e2 0x1bc413685bf0b86 0x147c2508733093a)) (q (w 0x20c41740918a5e 0x18b427040838122 0x5400080030106 0x2463fc814e8107) (w 0x124c2b681450542 0x53c11b80a481a7 0x103424e86ab0b6e 0x187c3fc410b828a))) (q (q (w 0x53e0bf81830fe6 0x1d5c0a784710215 0x54249808301a6 0x20e00080030352) (w 0xb2c244884d046d 0x314c45c84c10f22 0x219c37582a11482 0x20c42d882f0fd2)) (q (w 0x6a400a849d0d56 0x34413940158002 0x11dc134837d0c36 0x1b7c231882505aa) (w 0x1eac25a824f0d2e 0x13040ab81c3046e 0x112c5208c530722 0x13cc0608657063e))))) (q (q (q (q (w 0x20543f285dd1056 0x1aac2498819103e 0x1b5424e87230de2 0x2b3c317408389ce) (w 0x1604284858b0142 0x2bac13984a901a2 0x34e238849d0e46 0x42e222820f0c5d)) (q (w 0x157c28880d31075 0x12d4222810b06fa 0xe440c28bc50f5a 0x2104521808f0896) (w 0x1aac41a87e71072 0x14b4041849d0de2 0x1aac11b82a081a7 0x1d5c2388091093a))) (q (q (w 0x124c069840d028a 0x61421540918106 0x219c1508a4118a6 0x217c42d882f0fd2) (w 0x1c8c35580830122 0x6a400a8083893a 0x5604b80030002 0x29b405080d111f5)) (q (w 0x11c424482850f1a 0x5e421c808f128e 0x53c28583c88123 0x10e424e87230082) (w 0x2182020c5290c42 0x216c3f4886706a2 0x188429480910082 0x25c001817911ce)))) (q (q (q (w 0x1c52020c001002a 0x1e52048c12515d2 0x11c42448935046a 0x11b421982a481a7) (w 0x24cc3c6414588d6 0xd842448043126a 0x55e04e80a10aae 0x150c2ab847b0d19)) (q (w 0x1164320815682e3 0x90c410415789ce 0x10a42584183848e 0xe6c2e18a4f030f) (w 0x298c37082f705ea 0x62606888231862 0xafa0d3cc090801 0xdc404382910ac2))) (q (q (w 0x1c1417e85c30b7e 0x127c32184a10e66 0x131410c41a9813a 0xbd42218a4f085e) (w 0x1484531868f0b86 0x1284399874b04da 0x2b3c070886b01b2 0x36624e87230b1a)) (q (w 0x38643785631141 0x11c406987471695 0x7a42df85390352 0x9b45a085210406) (w 0x28425087330eaa 0x80c26f40d38a12 0x2d04051817f0056 0x32e415c41a98eaa))))))) (q (q (q (q (q (q (w 0x60c49141b59002 0x6d442f885b05ee 0x116440080430716 0x1a4406880dd0e16) (w 0x60e24f86850942 0x243458f824d0f21 0x10e42388b4b096a 0x142404e80a1131a)) (q (w 0x215a0c1c1830aaa 0x2344265415f82be 0x31a415c41b59406 0x766250869108b2) (w 0xd9a0f4c057107d 0x1e3a0f6c0a3053e 0x1a4415c826f04ce 0xa2413b420f8942))) (q (q (w 0x122441f4219856e 0x13540f4423588d6 0x6443b682350872 0x2843c68a031072) (w 0xae2050c09d102a 0x64601481a30432 0xbc10086351acd 0x28c0908caf0d36)) (q (w 0x49c0188a1083d3 0x45403f4031809e 0x13e110836b049a 0x42203fcac50bc6) (w 0x198c34a81070322 0x16e02d8a1e822b 0xed406680690f31 0x1db467e8840819b)))) (q (q (q (w 0x33f43f041919062 0x244a10cc7d10ece 0x8d647583af07a6 0x314211bc08f0205) (w 0xdbc0a3423b972e 0x51e2738957178a 0x4be097867d0271 0x139c4ab8bc11789)) (q (w 0x91e4ab836e8487 0x1a45328ba1084d 0x2d8c1ea8a6484a3 0x9a61da8db50b02) (w 0x5c2128c3b504a1 0x2994019427191c2 0x1eb420b840a84e7 0x2bea13bc8410eda))) (q (q (w 0x1ccc2e184291952 0xc1c3b942898942 0x254a14dc7810eca 0x7cc01940f781ee) (w 0x7de0fb803283e7 0xca033c0670065 0x6ac01941b98372 0xa7e49d80328357)) (q (w 0x7ea0fcc22303f1 0x8f401941fb8446 0x6de0db8032847b 0xca02ec05d0065) (w 0x964019406980d2 0x95e12b803284b3 0xca152ca810065 0x88c59642a7947a))))) (q (q (q (q (w 0xb5611188ee85a7 0xca16fc8d30065 0xcc401942e196aa 0xbd6610803285cf) (w 0xca17bca2f0065 0x305c01942fd9462 0xc1e490803285ff 0xca191cbad0065)) (q (w 0x24f401943319316 0xd5667480328667 0xca1b3c95b0065 0x340c019436b9966) (w 0xdf61118c7486e3 0xca1bfcc9f0065 0x88c6da43879846 0x54e0a98032871f))) (q (q (w 0xca1cec2230df9 0x13b401943a58d02 0xeb62e280328757 0xca1e4c9250065) (w 0x31ac01943d3980a 0xf6654b803287ab 0xca1edcc8d0065 0xc2401942bd857a)) (q (w 0xf7650e80328613 0xca1f6c22319cd 0x88c6bd44019336 0x10266ad80328447) (w 0xca213c5310065 0x350c01943c7878e 0xad615a80328857 0xca115c22b0065)))) (q (q (q (w 0xf3401940ad815a 0x10be3ee8032879b 0xca0e2c1c50065 0x115c01944318e92) (w 0x5d60ba80328867 0xca0b3c1670065 0x289c01940218042 0x336066803288a7)) (q (w 0xca0ecc1d90065 0x1401941a7834e 0xbe617c8032800b 0xca128c2510065) (w 0x3dc019406180c2 0xe3c3b7890c8067 0x115e00087de81ef 0x33403980190855))) (q (q (w 0xe3c1288273054a 0x1ce2968ac5076a 0x281c55f819b10d9 0x3fa128c49f0d2a) (w 0x944504827382ca 0x162c08d42a580d2 0x76c323858300a6 0x1a6c49181dd0056)) (q (w 0xa94125892b0346 0x127439186ab07c2 0x1f04004849f0d0a 0x224c43a889f007a) (w 0x1cc41f88830fee 0x1ce29684570002 0x94412a805d0efd 0x157c2cc42a5957e)))))) (q (q (q (q (q (w 0x19846b585b30636 0x1114152846584b6 0xaa435c821d11b2 0x103444f88930ada) (w 0x1274391888310ca 0x20fc004849f0c86 0x1ce2ff845700e6 0x9546a684250271)) (q (w 0x1a455f86ef047e 0x33209cc49d0d56 0xf444c887502d6 0x282413987c1063a) (w 0x33644987f70272 0x58c0b08a890db9 0x220c41f8457019a 0x169408d8052819b))) (q (q (w 0x77432686470e3a 0x2564342831b03c6 0xb3416586ab0e46 0x127c3a7869b0d26) (w 0x41258141093a 0x2444987f707c2 0x220c44f80cd1996 0x17a029c2a9107e)) (q (w 0x6fc3bf40cd863a 0x8342cc411b8f82 0x1adc6a288990abe 0x111408d806b04aa) (w 0x87446c8723028e 0x2194206856d093a 0x115c03985ff1106 0x189c0048053113e)))) (q (q (q (w 0x1ae501804e80a7 0x3b41c540738762 0x6fc3b6411b80d2 0x51e31180528273) (w 0x22e43228a6f05ed 0xc7c24e86ab0552 0x95451b877e82c3 0xbdc5044163847e)) (q (w 0x58409e8163127e 0x19420b0c49d0d56 0x51c45681610012 0x43ef883f00a6) (w 0x51e0d4812680a7 0x1cba0b0c62100a5 0x20e434d89230056 0x14cc2df41638fce))) (q (q (w 0x21426941a98a72 0xac0bf820303de 0x248c50382b3056e 0x148a0f1c1a30d36) (w 0xc6c5038319033a 0x78c41c87f104da 0x58a0cec24b0682 0x92c3a781850596)) (q (w 0x127435588350282 0x21320b1c49f0d0a 0x1ec08184cb087a 0xc943b681c505be) (w 0x1f9c6868abf0672 0x1520f1c841106a 0x40c41884170826 0x10c06880290716))))) (q (q (q (q (w 0x15b415784590a12 0x30f202ac3e10fce 0x10a42a485c10aba 0x274236846b06c6) (w 0x1c1424f86950572 0x10f4317420d8942 0x104c16f84cb15a2 0x40c0c88831082a)) (q (w 0x142402180d10716 0x15410682ad08b2 0xb24167878d0912 0x20d43e5801503c6) (w 0x210427389571066 0x15641c805302c2 0x2afc3d682550271 0x4e624e86ab1562))) (q (q (w 0x9a413b816b0065 0x5943d6403384e6 0xcc417844b05ee 0x15409c82cf0f1a) (w 0x14b40b088331082 0x18cc41681468067 0x2afc11c82090632 0x6a424f86631a1a)) (q (w 0x15613684a10e66 0x18cc157882d0a11 0x1984244831b041a 0xb3c165825b0f46) (w 0x22840c280550592 0xa643f087f9110a 0x1aac32187330352 0x15b424e849f0942)))) (q (q (q (w 0xcc136816100a6 0x198413989b480ab 0xa6412d82cf0f46 0x5842b6806904a2) (w 0x6a424f864300aa 0xcc13684a10e66 0x95402e8780828f 0x11142328abf04a2)) (q (w 0x219c2068757178a 0x51c14c88851142 0x1c8c32187330352 0x127424f84a10de2) (w 0xcc13681610ada 0x134424403380aa 0xc6c3f087f91b1a 0x1aac66c8651030a))) (q (q (w 0x15624f8663093a 0x8320a3c6510fc1 0x1e8c0d1816b8912 0x194439482c91142) (w 0x9b424e86ab0282 0x15b4019816303c7 0x1894004816100a6 0xe6c21f403380a6)) (q (w 0x1fec1fe86090f66 0x12ec20184150826 0x20c403d8b3315a2 0x1f9c01981c50322) (w 0x139c4ab86e7106a 0x6143a581611082 0x15a104c49d0d56 0x255c104882f06de)))))))) (q (q (q (q (q (q (w 0xcc029883309ce 0x1e040da87a28413 0x14240228b8f013a 0x36346d188770086) (w 0x5843f087f9112e 0x6d624f86630066 0x9240148cad0c95 0x1aac45c831f08b2)) (q (w 0xd6c3e94029893a 0x604156826b0052 0x15140e182cb1a3a 0x6d418f8c531172) (w 0x5842b683e1038a 0x12743a586ab0412 0x219a014c49f0c86 0x1274378888506de))) (q (q (w 0x16e4243864a841b 0x37422c874b0a8a 0x127435588b90492 0x9ac1568181063e) (w 0x127c32182cb1a3a 0x1aac45c8c530386 0xc7c24e874b0a8a 0x1f4c1b787ce8387)) (q (w 0x1bc42b6820d0386 0x8ec3e941c3893a 0x70c128c0030473 0x82401981610052) (w 0x1f2c05081148053 0x365401982a91072 0x286014849f02c2 0x60c32881b50005)))) (q (q (q (w 0xa46ca80a1028e 0x189401981610552 0x64472402980a6 0x287c4da8661047e) (w 0x20ba050c0690236 0x1274378883306de 0x1de4544879a8237 0x16a437f85270a8e)) (q (w 0x15b412a88df17b2 0xc7c2a284a10e0a 0x604155849d0e96 0x151416682cb1a3a) (w 0xc7c0a68c531172 0x15b4050820d0236 0x1aac014803302c2 0x127c321849d0e96))) (q (q (w 0x46e17380288143 0xbda02bc0571065 0x9546b0416582ca 0x5943d181bf0b0e) (w 0x22144338bc513ae 0x21ba0c1c49d0de2 0x149c2a3887d1666 0x2f642d585a90dfe)) (q (w 0x314c250870511be 0x12743a5831f0a8a 0xb2c68e81810556 0x314c45c8545059a) (w 0x46c02b8183063e 0x1aac3a586430142 0x5842b6849d093e 0x15e014803300a6))))) (q (q (q (q (w 0x1a8c34d836301d1 0x128438288a10496 0xed428f86510143 0x15c0b18161071e) (w 0x194410640e98ada 0x58c019816101d2 0x282074c56d00ae 0xae4293809d00e6)) (q (w 0x7743d182f10cd2 0x36fc0a087290e9e 0x1fe444b88a10346 0x1a1424e86ab0ada) (w 0x1ce328849f0d2a 0x1f0c02581bf1ac1 0x21dc01e869b178a 0x225c450824b10ce))) (q (q (w 0x194424e86f10ff2 0x36540b180e900e6 0xcc0b0856d00ae 0x2402986250052) (w 0xce1bb82648053 0x14e161804301e5 0x128439981a9081d 0x68431c405784da)) (q (w 0xc0c5f98a070636 0x12743558455059e 0x1ccc0d4849f0d2a 0x1e8a039c26d0942) (w 0x336a050cc530b0e 0x1f843d182cf035a 0xc0a074c49d0d56 0x1bc3ef40f3936a)))) (q (q (q (w 0x82c472406f8052 0x2ee40dc8149075a 0x692037c02900de 0xc6c18c81bd02fa) (w 0x1a545728abf140e 0x128439981a9093e 0x240a0411b84da 0xb2c18d880682c3)) (q (w 0x19443a784a1059a 0x15b43fb88930282 0x9b403780290a86 0x117a037c009107e) (w 0x1a94014416381da 0x52037c06f0303 0x10c1384183838a 0xa4154807d02ae))) (q (q (w 0x1884037407d80de 0x169c1be84e082af 0x13820d0c02902ae 0xa40d083b305aa) (w 0x6962b383ac8343 0x243e581831065 0x170c06889e08307 0x1284399826d1682)) (q (w 0x60c1678138835b 0x2bc0d688410f1a 0x147c0ab81db0afe 0x543e541398012) (w 0x153423341839066 0xb242e984290bfa 0x9b465885bf0b86 0x1ccc24f86950a3e)))))) (q (q (q (q (q (w 0x52445a41b58942 0x20bc047818301b6 0x4e40da87e71066 0x15c400481a10a86) (w 0x1bc1428145013a 0x92c06d41398052 0x1f9c417808f037b 0x27409c8d95036a)) (q (w 0x242b88285028a 0xa40ab806f0a86 0x15fc0d641398342 0x16120a2c51f03b6) (w 0xe40c141ad83f2 0x4e41d985068073 0x58c3d641c38052 0x210441781830896))) (q (q (w 0x240ab81451066 0xd5c0d085850386 0x60a0a2c1390766 0x1ccc2e1826d0862) (w 0x23ac21480290942 0x27645df857b0012 0x147c0ab8029028a 0x6b20a2c1390342)) (q (w 0x58e0a281390766 0x170c1368b01105d 0x127425087230e66 0x2447584291b2a) (w 0x58c2c589d9177e 0x147c0ab8029028a 0x1ba09cc1390342 0x20ca0a2c0290ae2)))) (q (q (q (w 0x1d140da4163846e 0x147c2e18429050a 0xa4250873304da 0x58c0ab88c100de) (w 0x240a281570272 0x1f42f287d2828b 0x4e40a282df0343 0x1a413841ad82ae)) (q (w 0xa409c806f035a 0x322c1398158835b 0x51416f81ad0382 0x1fe40a88884828b) (w 0x1ccc0d4829904b6 0x128402b811b0c86 0x15e136849d093e 0xa42b681630a86))) (q (q (w 0x514004815982ae 0x1f43e541458272 0x1ccc0d4805480fb 0x1f413681570942) (w 0x2ccc2018b2280ab 0x55c01488411062 0x614165873480fb 0x6a43fc81410e9e)) (q (w 0x1ccc0d6c65104da 0x15b424e84a10d56 0x365402a807d0a86 0x15600481570052) (w 0x150c2b681ad02c5 0x127435581570052 0x1f602a84a10e66 0x4e609c81450012))))) (q (q (q (w 0xa41da859f0ae1 0x51609c81f300de 0x9c4034807b0341 0x5140ab806f0052) (w 0x33c43018514828b 0x1a143998671101e 0x127c25086330e46 0x1d3c16582cd093a)) (q (w 0x20d442081410496 0xa42a1856d0fce 0x1cdc092416382ae 0xfcc238840301ee) (w 0x9b41da855712e2 0x36541c7851f02c6 0x55c014814500aa 0x1db202ac13903fe))) (w 0x92c12a80ed02ce 0x112c0c180db0f5a 0x20cc420882f011e 0x8f8fce))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,8265123243002826063903),(2,13893034030),(4,33),(5,76169189527141825707958298),(7,389324902861498689486504998939078905036831),(10,67707446794710361238143007),(15,116562327077014),(16,833264898251276334),(17,972878685924491417),(18,1135043461244207159),(19,409868250168680467),(20,129208052826167),(22,827043686533867342118183862342),(24,100955857912324294663462923),(25,13893206169),(26,12215115830),(27,37782510941179011878223904),(28,8265069188810302971962),(30,3689785713937504026653),(31,14161666199),(32,69823731151933641047932959),(34,2028387053913787259697558878035983),(36,1117005966949474319),(39,116562125750425),(41,4198768307423682060053040760872982),(42,71032656976051871058157600),(43,41875225637042124684704623658032021536),(44,127003324194862),(45,1058466322848465041),(46,87420906364974),(47,1277980),(48,8523382166934332252206),(49,13893034126),(51,13892706350),(52,113810124955694),(53,932357283320610930),(54,19109822904841900322993826641530314778),(55,136355213951031),(57,19109741767785215393657205465542819865),(58,118761551609970),(59,792727004046802990),(60,1135009922716500082),(61,113809185431598),(62,581899526353645297330037317664),(63,9335110971468171911282),(64,15571148983),(65,2810232854472160451390663093337340347116945439),(68,871577495546406289803884019744),(70,1139539913039536242),(71,5111721883454110317389937237245984),(72,106393515834313753963986976),(73,10183021592041931055122),(74,75264635128894884081279129),(75,8265069188811980013599),(77,12148154512),(79,4584369330238999902557572564484155),(80,76167934882801648849518624),(82,623992506203507665308861448224),(86,1116995523334848558),(88,3689560502618242146318),(95,12214255649),(96,1135009372893020214),(98,121510666289266),(99,5111721851716154709859310709784608),(100,87421443252270),(102,10469482555),(103,9298194897142962077738),(105,188589250708934022071946361353561479328341560091992090),(106,12766061198457352970266),(107,136901748514988),(108,318540519436469499767315842607278624858139),(109,30831187428854747728461856),(112,623991301077699336354522193946),(113,1824007880823816219),(114,936862535504150543),(115,7969407821038171185178),(116,76168156491464247265910816),(121,9297996768445903142937),(124,837770146072125486),(125,1441245343005392928),(127,113810192195737),(129,76170370253860637745037344),(130,12415533088),(131,1288047087694594070),(132,1288047087694561294),(133,170157800778040558483021428972267636015136),(134,12415631392),(135,409845160357314579),(136,1012665178195782736859827011615),(137,127007485796494),(138,8782565639842110285384908540207126),(139,58830448975883),(141,34760380715454793553133600),(143,102815948431406),(145,1117015867722940448),(147,1288047087694594062),(148,1585320401323098144),(149,1135043460707532914),(150,13892837530),(151,127008760922271),(152,113808983597131),(153,842268248410013742),(155,85772108693537),(159,554663030772336848386302378015),(160,3758481440),(161,1058472918575366190),(163,9297870614329485951006),(164,10671480878),(165,1121523314097201198),(166,562982392705581081),(167,16913350691),(168,1020093423558577686669863174176),(169,6936818037214422122542),(170,106394769933687039560744992),(171,139103993020471),(172,4766920919889800465279173517492256),(173,9731956782),(174,1058448727105191982),(175,616560033621783824605076774938),(176,458799),(178,87421711753262),(179,716158662750642222),(181,616549755797043306982610976806),(183,13355924648407215857675),(184,1121523314701435022),(186,68613440102104832433602606),(188,120408737988662),(192,129205099446327),(193,67707446794734001946312736),(194,175925551767584),(195,986399379404070995),(196,34714790017238424358510784356969220106534003327003),(197,14905419600110310195234),(198,842273747042017394),(200,871585958027161600006392594464),(202,8301926628362580910103),(203,15100788766),(204,12081004712),(206,33800793904509212887382192755716296096430286102575),(207,255045873156951779398740230154),(210,136904701190190),(211,932356184949768238),(212,203417369485362),(213,11342766126),(216,1040455771018895529),(217,129208120254578),(219,127005875298350),(220,15503515694),(222,30831187428854747661352992),(223,10671595665),(224,123155906691105),(228,127006882013353),(230,127008761307289),(233,129208120254671),(234,1117019716349010086),(235,16644907145),(236,53194765430097064021450774),(240,13356005718149585920045),(241,623997043918122889518109810720),(244,2150190451166623591223145204506647),(245,10994520702001000833034),(246,193140409412957761349448032266),(247,10994736881380184383498),(248,11806974655894640771104),(251,129205167022126),(253,128654404575279),(263,2332742053813524014039424399884310),(264,842273745968218226),(265,1414163272303001611),(266,1058470170803470504),(268,871585958027035499216826007582),(269,119861331419251),(270,1117015866715340832),(271,69520835506133846121111594),(272,14228750536),(273,79168595681312),(277,69823841746828046554710062),(281,60152678555913023355153157013407359072),(282,1040451924339040370),(284,76170591758964638953504798),(285,623989487689438322311473397790),(286,93469629595694),(289,9298140883636797956128),(291,15828292766239862415392),(292,18136064266755552825303066),(294,14564294809),(296,76170591758964640833585184),(299,97318390079534),(300,97318121644078),(302,8265069139324829958175),(303,8486430071511235362848),(314,1116993324847669278),(317,130869909538296972857040910),(318,102816485367922),(319,102816619585650),(320,119311240388654),(321,100067639189619),(322,16711885004),(324,66194370739048437453832234),(325,14832836817),(327,1012672735015357640706493792288),(329,115461137539186),(330,2170460491344405912926766057537546),(331,116560246309013),(333,63145348291008882482235112238170464272),(334,7969808679346279465096),(335,127558852591662),(336,37783175091530654948974624),(337,1135043461982617789),(339,93469830922286),(346,129205166858286),(349,1053962723153625202),(350,6899906540715874902062),(351,30225064149929771279728650),(361,103915862712367),(363,4243233078741328805926),(365,128108608159897),(366,31738066301526758991953954),(367,1058459725644046382),(368,8375664079362954739758),(369,3579064710501329395744),(370,10551947455322220773387),(371,13892837422),(372,129208119640178),(373,8264961083726608728111),(377,8357263911404589678882698687692832),(378,1040428282355720238),(380,120408805097518),(381,56523849355593576647745559),(382,11812552750),(383,8670987648019868377134),(384,127008291348594),(387,1058448727910498350),(388,851283145722650670),(393,13892763790),(400,1053956124741918766),(401,833259400894464046),(406,874015892652067958760598134798),(408,932332544376094766),(409,1013397337400287278),(415,8634058098081557733406),(420,102816619053134),(421,10551947481160811274251),(422,1044962120432017454),(423,3925385819705525377156455075451391926396510235),(424,37783138202546107157069856),(425,15100797073),(426,96768365805614),(428,1558296054712647754),(431,1585320401323032608),(432,127007485771918),(435,1058466321505599534),(436,30512035821975053840924863109280808301809214152731),(437,8375664084310824402990),(438,156546505979483799592708013790430352367626),(439,12987494178888591466528),(440,101167352119342),(441,623989487689222115991704829982),(447,113810863341614),(451,9150625516330956423214),(454,102266863247406),(456,12987070831176561827872),(457,1117021357025607722),(458,614088687937914312288799735923),(459,1135036313882026191),(460,4746593934772442385430269997269024),(462,1053945129088532527),(465,623989487246500290660818747422),(466,127005405356078),(468,2211005499581924213504224828604426),(469,127008089964590),(470,15571148846),(476,1053962723422486682),(477,102816619290738),(479,1558295504352788506),(480,70729023455975085982531616),(481,7969714101555081429128),(482,3689560502618242146321),(483,1135036313881763886),(484,101167351906350),(485,113813212414094),(486,136351992373294),(487,129207784546474),(488,9298217483318403924109),(489,1058449279075696686),(490,1062978719843835950),(491,571983612040386526817326202906),(492,1139539913509019694),(493,129205167063086),(494,120410416455726),(498,1396207697397170198),(500,9297870640721590616094),(501,9298217483319410770074),(502,79168864116768),(503,1504246261309063182),(504,1193225997186932651774779505996663598293901322),(506,24696889392),(507,2535548817784198423388617124937762),(508,129207717257262),(511,842273747646120104),(512,8670811988390463815726),(514,8276094665860160089348510792810521),(515,96768433111086),(516,8634058125025700208686),(517,563003285104230429),(524,1053944578527313966),(525,136903895752818),(526,136901748514997),(527,896344759403363218228358414410),(529,120406859235442),(530,11812397102),(531,6752305562130656182318),(533,113811265994798),(535,1117006519592108078),(537,1121525514999652398),(538,14295916658),(539,120410819158130),(540,14698569842),(541,65894242415656458538516595),(548,37783138202546107224178720),(549,563003285037121565),(550,119860056211571),(551,129207717552242),(552,1445708812874612768),(553,87971601760302),(555,16644522142),(556,17594266599438),(557,14508844000472858901004302),(558,73752592536779443454320793),(560,166029410254883),(561,479138343840596640478122039811007288967193),(564,7342497225312352008643822783447050),(572,2028377149487147582856308617043978),(575,247724369865023502),(578,16711803063),(583,32342381650910976496230442),(584,68722698215453),(586,25841274978329),(588,3579082729847909646368),(589,127007486033974),(590,413),(591,432),(592,420),(593,1612398074918617126),(594,87421510402193),(595,1116992773346951200),(607,139100435972153),(615,247615512838131851835461591067),(616,252227420206399502),(617,164379270201354),(618,14228775057),(621,127008761348303),(624,15503999022),(625,416),(626,68722698330144),(627,428),(628,424),(631,13892763694),(635,711647909720096798),(637,842274297670262939),(638,166029410222094),(639,10671571089),(641,960673812940915499691307376719),(642,102816686727282),(644,17594266632214),(645,202316918300751),(646,53332220182560),(647,68723436568618),(648,68726658236496),(649,517972787932479526),(651,202317388120111),(652,517973337956999210),(653,100614844334126),(654,128658364293235),(658,194621209362531),(660,129208120270962),(661,15705358563),(662,15436898419),(663,15705333875),(669,247724370401951767),(670,569514684466311547505743290383),(671,871585958248666644077842006032),(672,113811735838766),(674,208915598712892),(679,69823546688956921161187359),(680,481935193277063238),(681,127005606723698),(682,355810211233259546),(683,15503917263),(689,4612122917621169643546),(692,10067058759),(693,265742616732360733),(696,136904701501644),(702,130305953980587),(707,53330005327897),(711,7464540823129261119710281981100076),(716,37480722275694266527842348),(717,1139539912234213546),(720,8744810645413869043827),(721,138554371817644),(726,15100739608),(731,3689704624953277808671),(734,10551785325185745502233),(736,63779392602162),(739,74961001325051180709314591),(740,124808731189362),(742,134155586650226),(744,124258908258418),(748,1675403390463148084),(749,112443752373284640605503538),(750,14564114486),(751,136905641074802),(752,136905640812658),(753,139103389261938),(756,247606446115881703097323814922),(757,1769615),(759,517972787999858726),(760,1040418382992457758),(763,136904835522726),(765,76170591596771825752129568),(768,747790745615525795312550936623),(770,91277921235013572783104045),(771,1360130521329647633),(772,7707625168855826912316079257256008),(774,109417084888092659004588074),(775,15503999183),(776,6714970653592272502815),(777,68727262249052),(778,9334903784442890092658),(779,1135043460707606642),(780,1139532214310420634),(788,213857293451274),(789,70730646877534465519370282),(791,3689749681293335527448),(792,481918149437308975),(793,14315123789751604543522),(796,15089887040847405711394),(797,68726658039856),(798,12282380334),(799,2914837791066583990303),(800,3514655),(801,3547451),(808,68723436544032),(811,927841585306673206),(812,9298086797557765627936),(816,4026925088),(817,3547423),(818,14794739135668052885538),(823,70729761325728686972256298),(824,3186987),(826,1032495794575179479080858001434),(828,3350827),(834,3547439),(835,100615985512590),(840,3449143),(841,26391433527334),(842,3547447),(845,463901001410535438),(849,13208332681418425950255),(850,15772475506),(852,136355885244595),(857,3547457),(860,9150621001736144674848),(862,122414291183437625738649622),(863,1837523629186318408),(873,11807033199947459985440),(874,3514703),(877,15503917209),(880,1630371791766306890),(881,9334894775044209459368),(882,360331405596942367),(883,3514715),(884,16711999671),(896,61057653792546199668441134),(897,136903023099982),(898,3449191),(899,124259512238194),(905,1135035763991093344),(907,896344759403038889784344436766),(909,14630903923),(911,1032479775902164654429017956383),(916,1441182120482701337),(921,3449203),(924,119860660191347),(926,120906233110587044828446770),(929,486432744248049696),(934,1013393482733314071),(935,4026916896),(936,136901480038553),(938,517946946456313882),(939,53332220174368),(940,68727262240860),(941,1072111387911765720222245584913),(942,9298276030114432434290),(944,124259109585010),(948,37782510941179011878289440),(954,76472896852210410891444338),(955,16711852146),(958,136904701649103),(961,8523418198480466337951),(964,824246703410585742),(967,32342455257719094366240786),(975,115459392487574),(979,138548129792049),(980,1747451636638908488),(984,129208120107122),(987,1630431714076123171),(988,1824007879146070043),(991,936862531476611143),(995,10551893420373096783894),(998,2140029502325308669962),(1003,3837359667078345654304),(1009,6936818044912748806259),(1018,6368924221690545846916723656425482),(1022,9297870661063897899023),(1023,50180385232885341968731617219062284306),(1024,355810211233259542),(1025,15053106169082507141192),(1026,14942074387581001416719),(1030,13960339601),(1031,911156513674562002119505051682),(1032,9298276030114096889970),(1033,14497136807),(1035,14351814606019314769930),(1043,10604478497),(1054,76170960639791918406385712),(1064,11585118278274758623263),(1065,309515236545922659105659748386),(1070,1013430326775726194),(1081,1117015867454504992),(1096,130872971697813208642543630),(1100,136349106012192),(1102,842273746773524594),(1105,623992508823287644078219903008),(1108,106393737087166692446355488),(1109,136904366006386),(1112,120960977158258),(1114,11409670193),(1115,1504255607157899334),(1116,1441220604195176480),(1119,16644177969),(1121,3383599),(1122,3383583),(1128,1058459725644046478),(1130,2066251526631850197006),(1132,53332488618016),(1133,1135011021960085660),(1135,309519468192151197979343462434),(1137,1008892086827352125),(1139,1017933924792713330),(1147,8486484160886587252763),(1152,1121520564580032626),(1154,711647912471961630),(1156,3481959),(1159,123707340349585),(1160,9187496477684279722098),(1161,120960977551474),(1163,1441220604195110944),(1169,11142297321521979711530),(1171,1135030261869445181),(1172,846779546565165170),(1173,175925618925600),(1175,109413957820530),(1178,8043600154838469697559),(1184,1040432681274703918),(1185,1058469622188712090),(1186,15101272268),(1187,14698610802),(1188,134155586986098),(1191,1121511768487010418),(1192,1612345298024603689),(1194,123705729695897),(1195,3514721),(1196,1855536377958367264),(1198,3481935),(1202,3383643),(1204,3416379),(1209,1139531116141191322),(1210,3481903),(1213,11031603344631304355874),(1217,12986944727088460570656),(1220,3416445),(1222,120411019985010),(1234,3383631),(1237,127007553347726),(1242,138550948626493),(1245,1135035759427665981),(1249,9335110950026084720754),(1250,8633787858466026315806),(1251,1053962173465280654),(1252,8634112177563386011744),(1256,130872972157180921396854798),(1258,3481969),(1259,1135030266030686301),(1262,3383659),(1263,842273747041992818),(1265,846779546565034098),(1266,7261360160768999016160686343028808),(1267,287),(1268,7261682063565781206096727329161263),(1269,8486484158686758821927),(1270,842273197286178931),(1274,1013412731167154326),(1279,6973639401789924311054),(1281,117108257243250),(1282,14698012786),(1283,11437499272096421175334),(1284,136349642858551),(1287,9298212975317508284491),(1290,1504313881341321286),(1308,3481963),(1311,3416427),(1312,563003285909757984),(1314,136901412487222),(1317,12550660142),(1318,16711606441),(1319,1711436585058926652),(1322,1139531114798792861),(1325,123313975794438577060413468),(1327,115461070446742),(1329,563013182521401386),(1332,14496882838),(1337,481917599077490714),(1338,10994750418568285085706),(1340,136351858401432),(1345,8264866511983597060112),(1347,123709152288921),(1348,10671562897),(1350,262473513392659557448776220682),(1358,1008925625757204537),(1360,6715263390866586460175),(1364,15089999657227509891106),(1365,1117021358166696035),(1373,127007687565462),(1375,3758489632),(1377,247605539200129040543652315146),(1383,1657384043413250121),(1384,563003285842886688),(1386,1657384043480358991),(1387,15503917206),(1391,37782289539703984942719001),(1394,4026990624),(1396,12987070831177367224352),(1397,1769682),(1401,12282290222),(1405,58830449360938),(1407,112443752373284640605765714),(1410,1585320401054588960),(1411,856720401243413320762238025787),(1412,100616052662417),(1414,15503917239),(1416,12987624833855320195104),(1417,127008761307302),(1419,1657393389530521617),(1420,123155906789409),(1423,1058466873409683661),(1424,486447589735653418),(1432,10551893412126692425745),(1433,563003285842821152),(1437,68726725247035),(1440,517946396431958042),(1441,1135020366264647741),(1444,101167351988383),(1445,53332488683552),(1446,1135036313881903306),(1448,129758144053347),(1449,13577366647034503503951),(1459,468418345470132256),(1462,14094090383),(1473,102815008792729),(1474,118760544854169),(1477,3984933619667954950176),(1478,1378133375638200343),(1480,1630361895557636173),(1482,1139531115805499549),(1483,927828391167139870),(1484,120411020419227),(1485,5111721883151878862502219238080528),(1490,1657522581810946093),(1493,8265069173412978876431),(1496,14508844000472858901004305),(1500,15503917215),(1504,1135026963334570077),(1506,1585320401323024416),(1508,14497210449),(1512,76473708738656327737770163),(1514,827020117203354897943815487502),(1515,1013397337601654926),(1516,1842027226665984034),(1518,114363101986891),(1519,12683968544),(1521,563008783803605040),(1522,123155906756641),(1530,123708346933398),(1531,911200039874679658851469107230),(1532,102816485294234),(1533,15100985398),(1535,16980033590),(1536,1139531114798727325),(1537,1657393389530382383),(1542,12214255646),(1546,9298167939323516395550),(1559,13355966618),(1560,8634112154473641828406),(1561,16979836958),(1562,10604216350),(1564,1053929182612791326),(1571,123159127916625),(1572,12765628834750780792858),(1577,68723436552224),(1579,7600878300365559554063),(1581,1720463),(1586,120410617364573),(1590,12349530255),(1591,37782879903088682245521440),(1601,76170960720874311200276522),(1605,123155504037921),(1607,990912328102273181),(1608,1117005963795857440),(1611,12349530278),(1614,136899801645086),(1617,76170591758938245439946782),(1618,1135036313881682090),(1622,4026794001),(1624,11437499272096421175318),(1627,128657491878030),(1630,8265123242997524987979),(1632,100615985537169),(1633,69518842685763405895426071),(1637,1117019163639275559),(1644,175925887361056),(1647,13577920644214764085296),(1648,23878056036510077672480790),(1656,747805852612901954708832616486),(1671,3837359667078278545440),(1672,13208337187768711716937),(1682,108211921663782136115421222),(1683,139098825359393),(1689,6369414462570566893675908771987500),(1692,981868287690743863),(1695,101167352037399),(1698,202317387915281),(1704,11807033183451094679607),(1706,8634112156672665083962),(1708,136351656902713),(1710,91277847448039477437923375),(1712,9298140877039728304144),(1713,3579082724899838877728),(1717,6979977264),(1720,1135033560404377661),(1726,128658095661223),(1727,1053955570891857998),(1731,9298212975316300472413),(1732,108203104088588605979025455),(1733,1117021362930966571),(1734,708177872841491411418101317646),(1738,9298167921727169224736),(1741,1135035762783133774),(1742,114857251076358489888112700),(1745,9298140900131283918875),(1759,166029410254886),(1766,128652524994609),(1767,1139531116342124698),(1771,109412029908202684592807978),(1776,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3435f83810059 0x10340de8056805b 0x15a07bc7f910ce 0x3dc32885430ada) (w 0x1542a1808f0ada 0x221202bc02902ae 0x23c02b88790542 0x55c01485430ada)) (q (w 0x1f40ac402980aa 0x189400480550052 0x119a014c18100de 0xddc1ee803f050a) (w 0x15e22b805589de 0x115a037cacf07ed 0x110452d407d8c42 0x2cec08885c3073e))) (q (q (w 0x221442c89c9083e 0x20c2b587ed0e26 0x124c2718a3f0552 0x1284399826d0352) (w 0x157c08540838052 0x29043ab81850722 0x1f143e787e117ee 0x1aac04187d90fa6)) (q (w 0x115c24e87230de2 0x1ccc13681a900fa 0x29401480390942 0xa402b803900fa) (w 0x1b8403d813080af 0x188442081910206 0x1bc46aa883b1066 0xa42718a3f093a)))) (q (q (q (w 0x368a041c05708ae 0x53c15480d301b2 0x23dc070408f8052 0x2144434408f811e) (w 0x190c052808f110a 0x9b402b8029093e 0x1f4a047c07d0106 0x20c03e808f06e6)) (q (w 0x1f4128408380ae 0x15e00480570106 0x20f2041c621107d 0xe6c02e81a7116a) (w 0x298c370876d03b6 0x20cc0418841162e 0x1c8c41c8d551076 0xa42718a3f093a))) (q (q (w 0x3343aa405d80ae 0xcc4047c0d101da 0x10640cd82b9013a 0x9b4014849f0d2a) (w 0x2ac25f40cd80d2 0x344198809d1962 0x33420481db1682 0xa424f86950552)) (q (w 0x10a404784ac819b 0x9b425087330b86 0x229444f85210246 0xa402b805d019a) (w 0xc6415f408f8c42 0x2b940be8087049e 0x1a545038cb1157e 0x1ccc13681a9093e))))) (q (q (q (q (w 0x127435581850942 0x18bc1b2855081a7 0x5bc06982cf10ea 0x1bc44328b05081a) (w 0x170c22181a9093a 0x9b425087330b7e 0x14842718a3f1722 0x22944418c91113e)) (q (w 0xa4066808f0c42 0x2a047c05d00ae 0xf92005c0d101da 0x1a41988419013a) (w 0xe6c0c340cd8052 0xa401240d38b86 0x1bc46328bc481b3 0x14842e18429093a))) (q (q (w 0x38613684a10e66 0x163452085d700dd 0x16fc070886703c2 0x138c51f87230a42) (w 0x1284399826d0352 0x1be24e86ab030a 0xb2c5a9824f05b9 0x97c42f88a102a2)) (q (w 0x1c8c0a7806f0236 0x1a5406680a5093a 0x9b402b800b093e 0x1be02e8029011e) (w 0x272420f80d31675 0x2c0378713110a 0x138c51f84a10e66 0x17413680570052)))) (q (q (q (w 0x5c198400b811e 0x76c4e38b4101a2 0x15c01480690812 0x1e8a00bc00b00ba) (w 0x21dc121807302ca 0x59a034c8a110ce 0x35843aa89d701a2 0x1a458b831f1482)) (q (w 0x15c24e8723029e 0x23c0058017014a 0x294119805d0052 0x174047800b002e) (w 0x2401484e3147e 0x17a200bc6230017 0x18940004057864a 0x1a6312845680bb))) (q (q (w 0x5c005862501b1 0x16ac5ef861c8017 0xac62483ef096a 0x10b42e98295022e) (w 0x1b9c36a85c30b7e 0x375c250873309ce 0xe842b985910b16 0x1cf200bc4e3147e)) (q (w 0x1be3c7866504de 0x33641658dbf0406 0x20ec0a081a30ac2 0x20d441c8d5513d2) (w 0x127435582a90fce 0x1ccc382849f0d0a 0x1ce00580290942 0x1e740d182c902d5)))))) (q (q (q (q (q (w 0x1274355889b033a 0x1ccc13681a90d2a 0x1a14250800b00e6 0x1ca44528029093e) (w 0xa4005849d0d56 0x357419e8a06811f 0x29613686310346 0x23c0528621113d)) (q (w 0x127c34a868500e6 0x1ce00485ff0016 0x100c02183fb105d 0x13f41b1839b07ce) (w 0x68c35186e11806 0x20e46aa883b1082 0x127c342849d0e46 0x138c51f84a10e0a))) (q (q (w 0x23e039800b0052 0x2c01481e31149 0x33a066c08f00e6 0x29613681e5014a) (w 0x23c05280090199 0x1a1434a800b00e6 0xe24401400b893e 0x54406487a680e7)) (q (w 0x23e44288670f46 0xa4005852f09c1 0x3360bf8460814b 0x33e2c68329101d) (w 0x1d3c16580831082 0x1f9c41d824b1256 0x1c8c355800b0a86 0x34e01480a5093a)))) (q (q (q (w 0xbcc0cd8b1310c9 0x150c1258dbf1106 0x1a14066849d0e46 0x7943a7831b093e) (w 0x188c310852f114a 0x34c01480a50016 0x6a415088a681b3 0x386250873304da)) (q (w 0xbcc05081cd10cd 0x2c2a1852f1b2a 0x18c418d849d0e46 0x794287824b019a) (w 0x34c06c80e104da 0x294014849f0d0a 0x2c31280248017 0x2e004802901b2))) (q (q (w 0x1d645a584470bb1 0x14341c48510814b 0x1d040528853082a 0x20cc22483251552) (w 0x61431288350fce 0x2c41f849d0d56 0x20c42080291076 0x2963c185568107)) (q (w 0x203a069c0a30ffd 0x127416583290e46 0x36612581410e9e 0x1d2c42986091695) (w 0x127420a8413059a 0x92c31d81410e9e 0x1e0c26d40e18b1a 0x3de2b8855706ba))))) (q (q (q (q (w 0x12c208856f07dd 0x20a081c6071a8a 0x9542c340838012 0x6fc1b2877f0c5e) (w 0x260c25b87c10aa2 0x2194648803d081a 0x1fdc441821d10ea 0x239c1738893113e)) (q (w 0x1f7c452849d0de2 0x20c00082a90a56 0x180201ec0290016 0x127c34288a50496) (w 0xf6004803d0052 0x5940df88bf0da5 0x22640648d508223 0xaa408887c1063a))) (q (q (w 0x20c441849d0d56 0x38c1d440c988ae 0x14945398393022e 0x203c0c586ff0556) (w 0xc6c31c81511b7e 0x224c4418d8b0596 0x5043a788a5030a 0x1c8c34280cd0496)) (q (w 0x32424e849f0d56 0x150c041800b0052 0x155a01ec009007a 0x188401e40c98912) (w 0x123421b845c81c7 0x18603085df09ae 0x39c1ae84d51ac1 0x21dc6c6800f008a)))) (q (q (q (w 0xaa447384891b46 0x198c295800b007a 0x3a444b87f9093e 0xa40718083023a) (w 0x3c4738002801f 0xa4295800b0552 0xd4454687f4801f 0x127c321814f049e)) (q (w 0x1d2c18f854518a6 0x1aac45c82cd0596 0x92406e8045893a 0x2c007831f1172) (w 0x38c24e86ab0106 0xb9c3f0400f8052 0x39e071800f01bb 0x5940df87a70141))) (q (q (w 0x2c15488e70486 0x1f84014852b0106 0x38c0738867001e 0x226c1558d24801f) (w 0xd4410985a90dfe 0x53c02288df17b2 0x1284382849f0c86 0x1d2c18f854518a6)) (q (w 0x127435588b90596 0x38c041800b001e 0x324074400f8052 0xf4041811d0082) (w 0x374020c0e3001e 0x6fc079404581c6 0x1e0424e87f9011e 0x114433815104aa))))))) (q (q (q (q (q (q (w 0x1fe424e80410fc2 0x3c2a180e30106 0x1840168d7e8083 0x1ef43ce877b0a1a) (w 0x12ec26285ab1b0e 0x2f641a884c90982 0x53c5208cad11be 0x151427386d518a6)) (q (w 0xb2c18f849d0e96 0x38c005814d15ca 0xc7c007803d0052 0x21fa007c0830082) (w 0x3c3f68879018e 0xa407180830016 0x229c6ae88a08017 0x127c342824b0ca2))) (q (q (w 0xa400580e30106 0x5440648866801f 0x12740a786510142 0xa401e80e30106) (w 0x2c125800f0a86 0xf2c021847e801f 0x15c41ba87a30fc2 0x365201ec0c901ee)) (q (w 0x24071800b001e 0xa401286230017 0x248a005c00b0c4a 0x1f22007c1df0482) (w 0x96000800b071a 0x9401a80b701f1 0x12ec52040298016 0x205440e882b1036)))) (q (q (q (w 0x143e440418016 0xdfa000c0010016 0x2dc5798541084e 0x60058001006a) (w 0x126a022c00b0069 0x18841cb40618016 0x20c31080408107 0x2041c52d0002)) (q (w 0x2041c083090a 0x2544036408f8c42 0x104060831f0312 0x1f943e4808f1056) (w 0x1d2c6188825103e 0x2c40a8823093a 0x28fc25087330e0a 0x2c01a808309c6))) (q (q (w 0x314a020c001090a 0x1e2a036c8a71b9a 0x22a405e82df00d6 0x1ab437988b915d2) (w 0x14c25d871f013a 0x207402081791036 0x23c415831f0f92 0x1041e0800b102a)) (q (w 0x106005808f1056 0x14e4388b170ee5 0x11400084850081 0x12140308001090a) (w 0xd5c0b840018002 0x105c45140418ae2 0x2030c00b0ed6 0x303402e80018012))))) (q (q (q (q (w 0x41fc805d8016 0x4190805c8003 0x18c00588288003 0x1efa02ec45700ca) (w 0x194452240838806 0x2c05f881500ba 0x602e84850002 0x262402ec6090251)) (q (w 0x1c9420a841312ae 0x23e2d887d70e56 0x1bc43a5895900b9 0x28614680ce80bb) (w 0x19603280b50625 0xa012c6210049 0x2072001c7c902f2 0x400587c9002a))) (q (q (w 0x18e433c8d32802b 0x1314129824f005a 0x2ccc4ae8969088a 0x138c28688d918a6) (w 0x1f8418f840d09d2 0x1f143ea87cf0fa6 0x15b40008183012e 0xa016c01500fa)) (q (w 0xdc2001c0010016 0xdc3b4823f0592 0x1f8420682f90fa2 0x25c3e587cf0fa6) (w 0x1f401680030002 0x1b9404e8568805b 0x25c619407d8eae 0x25c0a380150002)))) (q (q (q (w 0x40168039002a 0x1ac412387d08073 0x18843f08917006e 0x1f4c206824b08ae) (w 0xc04b87cb0f9e 0xb6000802d0072 0x1d5c1f4828f00e5 0x1f8420687d50f8a)) (q (w 0xc7c637874304a6 0x60c01287e11872 0x1f4c3e7840d0fb6 0x54000802d012e) (w 0xe63288c34804b 0x540c18097004a 0x404b40158002 0x1f7c012c0150006))) (q (q (w 0x2e41eb852a80e7 0x10e4458809f01a2 0x31bc25a8c15063e 0x18843f08c39063e) (w 0x1f3c3e987db00e6 0x401680250f96 0x1f2a001c0150006 0xe00180250072)) (q (w 0x20ac03081bf0731 0x5600180010016 0x9600580350005 0x21cc236402d871a) (w 0x50416482c50032 0x9401cc001016e 0x26d2030c02d0006 0x64310844d01da)))))) (q (q (q (q (q (w 0x10c1628687016e 0x5043a789d10592 0x2dc016849f0496 0xb60308003004a) (w 0x2f142148b07105d 0x11c44b2895708d6 0x336424c86ab0d62 0x92c00089d7136a)) (q (w 0x92c3fb80da80c3 0x92c4e84073881a 0x1ed204bc0b70086 0xc740258b491506) (w 0x5043a789d10592 0x20cc05b824b093e 0x2c40e800110b2 0x7f4191409f8006))) (q (q (w 0x146a05fca7905da 0x33040c840c18292 0x2f141b7862113ae 0x1bc4001802d105e) (w 0x92063c001093a 0x96001802d0182 0x206c35c80371489 0x205432b81790496)) (q (w 0xa060c0010016 0xb406080250072 0x12d424c4039804a 0x3b42958b1f136a) (w 0x297c488801f08e2 0x188421c898d0846 0x196200fc777016e 0x2e6c063849f0eb6)))) (q (q (q (w 0x188405b80611982 0x30401c801f0002 0x941258003005a 0x1cc0008864803f) (w 0xe600f8543004a 0xe435286210029 0x1c0a00ac02d003e 0x306000882f0ca2)) (q (w 0x2f540c8803700a5 0x274436b86fb0e5a 0x1846608b9b0096 0xba4060840d0c42) (w 0x92c00a80b70602 0x401280030072 0x92000c02d003e 0xfe4000c001013e))) (q (q (w 0x5631280008007 0x2dc199401f8052 0xa60348000804b 0x2db42278293017d) (w 0x10e405b8a8714be 0x7c000800b02f2 0x2e00086250052 0x114a00fc0450051)) (q (w 0xa6a016c1690166 0x26d4036834504aa 0x1d2c24f86430d66 0x9427386e7093a) (w 0x2c001883f0c46 0x4014801f005a 0xc743e04003802a 0x127c04b8de10e9e))))) (q (q (q (q (w 0xc0148001016e 0x600a801f107e 0x2001c7170fa1 0xe4420240018012) (w 0x4f45848c8a8017 0x7e1778000802b 0x131c26183830c5d 0x1d5c5e280bb0a16)) (q (w 0x220c3e08ad5116e 0x25740f888651ab2 0x13a435586f10e46 0xed458c8001093a) (w 0x16242c58c010736 0x7dc29683d5078e 0xdbc43240258002 0x300458c8883011a))) (q (q (w 0x424e86f103ee 0x8fc58c86608053 0xc5418b830901de 0xb600081f7061a) (w 0x9631380250051 0xffc2d98259188d 0x8fc24e802d0e46 0x162c20383b50002)) (q (w 0x2bcc1e3858907b2 0x940fb852d07aa 0x185431340298002 0xa4494840104fe) (w 0x9600081f7004a 0x4012852d0865 0xc5c6568770804b 0x40ae83d302b6)))) (q (q (q (w 0x401283668053 0x1aa42d0861c804b 0x295426e8dcf12e6 0xb600080ef066e) (w 0xcc212823f094d 0xce033831307ba 0x13746e7857d17a1 0x3bc19b8b9514aa)) (q (w 0x186425740378002 0x2bec144839b04c6 0x148444f40398002 0x144a01cc039008b) (w 0x49c28483e705f6 0x198c43287df1052 0x148457d8001093e 0xe4068830b113e))) (q (q (w 0xcc452800103b6 0xb401b4033804a 0xb601280331632 0x227a019c42f0001) (w 0xb2c33083270b1e 0x11141e68829116a 0x21943ab8bc5081a 0xcc02f80fb1106)) (q (w 0x1aac0168c011632 0x9424e87230de2 0x298c456402d8002 0x1c4c28c4037913e) (w 0xb4313403990fa 0x217c22587ba805b 0x205c39d405394c6 0x344214850915fe)))))))) (q (q (q (q (q (q (q (w 0x2bec1cd84af0956 0xc429084b5088a 0x219c4508757178a 0x1274378882b0ff2) (w 0x13a44ae849f0cc6 0x14c030c4a10e66 0x1a64f6800080a7 0x1f82036c6210059)) (q (w 0x27e3ec808d94c6 0x21fa05dc0550059 0x9e400040398072 0x30613e8000817f) (w 0x2063c32f0001 0x7dc00040cf83ea 0x376077800081b7 0x2071c0f10001))) (q (q (w 0x3ac00040e78616 0x3ae186800081d3 0x2076c3110001 0xc5400040ef861e) (w 0x3ce00f81ee81e3 0x207bc01f03d5 0x47c00040f984fe 0x446182800081f7)) (q (w 0x208bc3350001 0x1414000411b913a 0x48e1708000823f 0x2092c3eb0001) (w 0x7c3e641299202 0x4e617f80008263 0x209ec01f1719 0x4cc0004145860e)))) (q (q (q (w 0x51e1ff80008267 0x2b0a0a4c7010001 0x7c678414d803e 0x5464a78000829f) (w 0x20abc36b0001 0x2e0c000415382a6 0x58e1ce800082b3 0x20b2cc8f0001)) (q (w 0x1f8c000416793be 0x5ae27d800082d3 0x20b7c3db0001 0x7c4000417193c6) (w 0x5f615e800082f3 0x20c0c3490001 0xeec00041838422 0x6264978000830f))) (q (q (w 0x20c8c3c70001 0x8ac000419d856a 0x2b605680008343 0x20d4cbf90001) (w 0x270c00041ad879a 0x6f600f8a74836b 0x20e1ca4b0001 0x107400041c593ea)) (q (w 0x50e0a18000839b 0x206bc0d70001 0x634000417582ea 0x5760ae8000831b) (w 0x20eec6e30001 0x7c234400180f2 0x78600f81e880f3 0x15a08ac01f0229))))) (q (q (q (q (w 0x7c00b4057803e 0x5941b28a14802f 0x102c1c887bd0216 0x103425a8621114e) (w 0x222c0c28757178a 0x21fc3f988611136 0x127437886ab104a 0xb401284e912ba)) (q (w 0x12d40b2401f8176 0x18ac2bb8bc50736 0x1bc402980610b1a 0x14e2748a39093a) (w 0x7c0368039013e 0x2405d81db004a 0x1861538198803f 0x1b610082030cc1))) (q (q (w 0x2140438c310b85 0x1b409840858146 0x4cc030406d8056 0x1ef4225886080c3) (w 0x1b40294087914e 0x22d42484053810e 0x188402988850f6a 0x198c093804301ba)) (q (w 0x3442848085093e 0x14e250873300d2 0x37402983a30fa5 0x7c31080bb00d2) (w 0x7e0048025005a 0xb638380e70575 0x14ac2f18281128d 0x185a029c01f004a)))) (q (q (q (w 0x14c00f80250a56 0xdbc441405380aa 0x188424e86f110ca 0x251a029c053003e) (w 0x14ac4a486170bda 0x24029801f004a 0x98c02285c2803f 0x1ccc1dc863d0852)) (q (w 0x39c31e40458942 0x11602288a480a7 0x14295802d00a6 0xb12012c01f004a) (w 0x3b418b80b9021a 0x56c09384f6805b 0x8f424f86630086 0x14c1648c9680a7))) (q (q (w 0x94579802d01a2 0x3ec06b4025803e 0xf22012c01f004a 0x3b418b8ae50592) (w 0xb24029402d8172 0xb406883c915e6 0x2400f80b9004a 0x96555889e803f)) (q (w 0xb600c821b1025 0x1564118a631055 0x3b201bc0371149 0x19c65b406d862e) (w 0x27e00f80db010f 0xdfc08b81ab0331 0x27e04f81a901da 0xd3c5e283f10a11)))))) (q (q (q (q (q (w 0x87443288750062 0x224c3fb87df1052 0x229433186f10daa 0x7c24f849d09ce) (w 0x220c00480db013e 0x216a04fc627015a 0x2ccc41540bb8a16 0x13ba086c6571036)) (q (w 0x1f7c2848117813a 0x4ce004809f01a2 0x49c021802d0479 0x29a2016c49f0cc6) (w 0x14240a28471013a 0x3443ef81ad043a 0xfc20b2c133013e 0x21d42848bc50062))) (q (q (w 0x1f7c414821d10ca 0x1c8c36a80bb0fee 0x139c45286630de2 0x594099849f093a) (w 0x2400f809f01a2 0x1edc1b4409f9106 0x198c2068757178a 0x1b5424e86f1093e)) (q (w 0x2ec2748a3909ce 0x27a099c49d0e46 0x45c22c41658c42 0x45c0218cb6822f) (w 0x2f7208bc52d0322 0x2714201857300f6 0x328c3ed8c390432 0x127437887d90fc2)))) (q (q (q (w 0x14b40c884e91472 0x1ee0b2801f022e 0x13ba08bc0190289 0xa0457541ab833a) (w 0x6b645584ef007e 0x27c03d81ab0a56 0xc4013807880f7 0x219c50785210357)) (q (w 0x64443b88a1114e 0x1b5424f86630a5a 0x78e2748a3909ce 0x8043d4867101ed) (w 0x16345f184c1159e 0xe445e2803114c6 0x215c435886f10e2 0x1c8c378849f0cc6))) (q (q (w 0xc627386d5093a 0x103407bcd9b0c55 0x5342b089e483cb 0x148410182910baa) (w 0x366c4308d9d0c26 0x2ec099841310be 0x1d2c391852d0322 0x2ccc2748909093a)) (q (w 0x7942b180df0976 0x2440188b33070a 0xc624e86f103c6 0x37e296823b0322) (w 0x18bc15783810a95 0x260c1a784b70a12 0x22844338757178a 0x127c33187f910ee))))) (q (q (q (q (w 0x242427386d50de2 0x127439180bb09d2 0x42c1c48d108267 0x1fac4378391178a) (w 0x13a448486f110ae 0x2ec24f86b3030a 0xa20a6c49d0e46 0x2ccc2b1840d01a2)) (q (w 0xb3c0998091029a 0x127435986f102f2 0xa60c8851f093e 0x2462f5811708d9) (w 0x59403d80290219 0x10c0ae4029803e 0x426083810901a2 0x2d4c56785610215))) (q (q (w 0x1d5c5e283910b1a 0x1fac437887110ee 0x1c8c05d86f110ae 0x18a4281410b893a) (w 0x1d5c1a58bc5004e 0x1fe44538867141e 0x2ec378849f0cc6 0x182208bc49d0e46)) (q (w 0xe1420684131b36 0x45c5748b330976 0x1c8c37880bb0216 0xa4086849d0e96) (w 0x59403d80df0476 0x11b2014c009003e 0x27454e82af0946 0x198c484810902f2)))) (q (q (q (w 0x147c24f84e90d66 0x207404f86210322 0x1ee014887d0fa6 0x10c5278497024d) (w 0xe6c1d381a700ae 0x21e401c841f03b6 0x18840d6888510fe 0x14ac43487d3013e)) (q (w 0x28e424e874b0cc6 0x127c359818509d2 0xa440e801f00f6 0x320c02b84488073) (w 0x1e44e48621110a 0x216465e834b004e 0x198c51c81850072 0x21fc24f84e90d66))) (q (q (w 0x1f4c40e809f00f6 0xa443487ed10f2 0x14014c009003e 0x7c29681390073) (w 0x59c0c680f480af 0xa400f80db00ae 0x941d081aa80af 0x1b5424f866310ca)) (q (w 0x21d42748a3909ce 0x5c131863c804b 0x943ec87cf138a 0x2f1200bc8a510ea) (w 0x8ec01288611b0e 0x2424e86f1002e 0xe402b8029003e 0x9c1a58078802f))))))) (q (q (q (q (q (q (w 0x272465e88590012 0x5c3e9886910fe 0x127c27486631472 0x5e00f80570072) (w 0x5c012c0f90c79 0x18840c840178052 0x1884018823a80af 0x14b402b8039003e)) (q (w 0x148403c4031802e 0x13a43208a390696 0x32f442c84e7004e 0x1f4c43e886910fe) (w 0x15c01c80090062 0x9400b801f0a5a 0xda00bc1c30052 0x7e0ed80db0c46))) (q (q (w 0x185a013c01700d2 0x10e442e40298c46 0x6a40304031802e 0xe60138030806f) (w 0x1f6a02bc623002d 0x19ba030c7d9011a 0xe404340798292 0x1e4415407b81b6)) (q (w 0xa8c2e640799036 0x4c0ca40878222 0x5c212835503b2 0x54c077826300f2) (w 0x76c0958435010e 0x14ac02b807b077a 0x1e601c802701b6 0x1f3c3e88c391641)))) (q (q (q (w 0xa5a046c7db0fc2 0x2bc01180cb02e6 0x7440e786d30906 0x10d4043815301de) (w 0x23403c823f0256 0x15c24e86ab00f6 0x76c0138039002e 0x8e05680db0a56)) (q (w 0x1de2013c0551049 0xe63fe877b14c6 0xe400e81770785 0x2cc404e874d0906) (w 0x139c32081270a12 0x188c01380f700c2 0x7e00f8016803b 0x14b417e80571949))) (q (q (w 0x15600f80328073 0xcec5fa800d0539 0x1d34241804902ee 0x1da024c09d024e) (w 0x124241821714d2 0x49c02188290e9a 0x16f40494049813a 0x814414810101fa)) (q (w 0x18a4098864f0406 0xa1c00e817f0056 0x1424042804902d2 0x19540688017024e) (w 0x1ccc2738641093a 0x7c01c80550942 0x8c06e805700be 0x49c3ef401d8fbe))))) (q (q (q (q (w 0x139c3208cb70086 0x8c068802c8073 0x763ef801d003e 0x5a00fc0db0065) (w 0x7c295801d0052 0x7c01180d10072 0x231435586d2803f 0x120c3ef874d0212)) (q (w 0x8fc0ce809117f6 0xa2016c01702de 0x5c00e802d0a56 0x188c14e88108053) (w 0x120c5fa8173001a 0x36284809d0e9a 0x1f3c3e8833f077d 0x3d42148bfb001a))) (q (q (w 0x34427386e70ba2 0x14ac00e801701ce 0x7c01680230052 0x2fd400c823c801b) (w 0x2740218bfb0e9a 0x190400b8509024e 0x3401180d109ce 0x3b2006c0090fbe)) (q (w 0x1894006401983b6 0x5a006c1c3002e 0x3200ec00d07f2 0x1140184005800a) (w 0x1600e8005001a 0x2e405f80210791 0x34579871b0c7a 0x1d840434005800a)))) (q (q (q (w 0x3400280f902e2 0x1602b801d0a56 0x7612c8257028d 0x5c31280050159) (w 0x39c31e800c800b 0x34fc284401f800a 0x34457980530592 0x343ef8005003e)) (q (w 0x70c00b86250012 0x3629784e1000b 0xc5c33080591131 0x5e004800501de) (w 0x1092006c0db0019 0x54c2a9837b0392 0x5c0028111001a 0xbf2011c069003f))) (q (q (w 0xa600f80ed042e 0xdc17a80130391 0x5c06080290332 0x5e00f80050046) (w 0x27409380430035 0x1f7c27385090c82 0x6e41d6837b03ae 0x24002801701a2)) (q (w 0x7540d88940802f 0x31b200fc1b7070e 0x101c076821702ae 0x7c297814501b6) (w 0x8e0028017036e 0x311c2ac855d16cd 0xfe400982c90382 0xdfc011817d058a)))))) (q (q (q (q (q (w 0x101c0d0823f003a 0x6dc29780db028a 0x940028017003e 0x31bc40e4017802e) (w 0x76412882b1032 0x98404d821702d1 0x101c0ad80130296 0x5c00681b9047a)) (q (w 0x6940cc400d800a 0x7e002801701f6 0x4c14f85f50bd5 0x7c0dc823d0047) (w 0x26a00fc005002e 0x26ac01f801b00e2 0x6e41bc80670856 0x219c56f87908037))) (q (q (w 0x275c09f8d0f10ae 0x1f4424787ce804b 0x275c00e80250be2 0xeb416d82bb0aba) (w 0x17c0a983170286 0x8fc0118122803b 0x5d40ed801b003a 0x63c31286210352)) (q (w 0x10a4094851f000a 0x3400b801f02a2 0x41c001860c803b 0x1cb4391866313ba) (w 0xf7c04e84030b6a 0x17d41108ad70076 0x10d4062855d0aca 0xef400b8621075a)))) (q (q (q (w 0xe00283a5047e 0xc2fa809b0755 0x37407581db075a 0x64c2d180c1018e) (w 0x344094851f0c42 0x5440a1801d0036 0x340028017003e 0xc21c80f48007)) (q (w 0x5c00f8151003a 0x31c04a4003801a 0x1784001882717ca 0x34312801f0182) (w 0x17dc1a64003802e 0x325c16c80210026 0x1400181b7002e 0x108440640038386))) (q (q (w 0x364a18944800b 0x36fa00bc6b90005 0x6e27489751996 0x36fc11689230a79) (w 0x6c001401d8496 0x784093401b83b6 0x1b43a7401f88b2 0x1884004801b0006)) (q (w 0x864bd814e8037 0x6449140238406 0x81c4bd81bc804b 0xca4267886e8053) (w 0x14ec45083970a12 0x1d3c3498923003a 0x50416586ab030a 0x1274391824b07ea))))) (q (q (q (q (w 0x762748975019a 0x14b43a783170032 0xe6c1b683588033 0x2ccc25d84150826) (w 0x234440e881b169a 0x13462b8bfb072e 0xf14058876b0086 0x643f2881f1056)) (q (w 0x6627386e70a5a 0xac016c67101e5 0x8bc19483250c66 0x92c3a781851b7e) (w 0x1f643e487e10346 0x25d400c87c50faa 0x15b424e84e90d56 0x226c05088a08033))) (q (q (w 0x33418b80250057 0x1c8c125874f0282 0x962748975093a 0x144c021808318ad) (w 0x2c460186e10452 0x20ac6188027104a 0x943f2881f1046 0x127439184e3147e)) (q (w 0xc607287ce804b 0x100c1f1822f0736 0x300c12586e106c6 0x1f840d189c50a26) (w 0x943ec87c90fb6 0x13a451f872312ea 0x6600c84e3093a 0x9613382cb0565)))) (q (q (q (w 0x24001801b0031 0x17bc29a878e8033 0x1a6c00f8085048a 0x1ccc273864108b2) (w 0x5fc2508691004a 0x33444987fe8037 0xb60168632803f 0x24ac16680231b7d)) (q (w 0x68c011c24b0e9e 0x16dc0f6820e8067 0x14d40f3817f0ac2 0x13a44848d890706) (w 0xb201bc1a30a26 0xfd41018037009a 0x3341668dbf0036 0x1aac125874f1256))) (q (q (w 0x13a44ba849d0e46 0x25d4116401b8346 0x134c079402d89d2 0xc94014402f805e) (w 0x1d3c06c801d030a 0x15b43f888871142 0x1ce200ec49d0d56 0x344284809d072e)) (q (w 0x92c0c287fe8053 0x216c3f4802519b2 0x13400e81a30052 0x155428481270146) (w 0x190400c80d10a5a 0x25d424e86ab09ce 0xc250869109d2 0x6141948020803b))))))))) (q (q (q (q (q (q (q (w 0x68c0128cd90496 0x1f143ea87d90fc2 0x1274355856d003a 0x128434884e912ea) (w 0x3545a6401d8006 0xe5c468881d1036 0x10c62b8aa117f6 0x207c3e4882b0162)) (q (w 0x139c373801d0fca 0x64068852d0006 0xb2c15787fe803b 0x24ac66c824b030a) (w 0xa63f888870043 0x941258185003d 0xa40d186210e9e 0x13a44ba849d0d56))) (q (q (w 0x142405184a10d22 0x640688003003a 0xde0128022803f 0x128435589750d22) (w 0x1f142b6849d09d2 0x7c3ec81a30faa 0x2ffc00e401f8006 0x157c0f6401d803e)) (q (w 0xa200fcd890a26 0x13a44ba849d0d56 0xe606885090006 0xe40d180250035) (w 0x640688509010a 0x7425087330d22 0x100c018401b8006 0x300c34d839b07ce)))) (q (q (q (w 0x144c1b1824b0dc2 0x1f6c4e287e10346 0x1274391801b0fb2 0xc00e84e91472) (w 0xa601480028037 0xda00fc1a3003d 0x68c066801f1116 0x49c042804d0052)) (q (w 0x1aac06885090aaa 0x1a543318685093a 0x12843998705093e 0x71c037401f8006) (w 0x36243998225157e 0xb5c0ef84a10e0a 0x127c34a81a3004a 0x68c24f868509fa))) (q (q (w 0x1f143ea87db138a 0x6c2ff801f0fb2 0x6e00e80030032 0x1d3c09e828d0bb5) (w 0x1ccc24e86ab1256 0x1cfc3458c310942 0x1ccc2848085100a 0x6406881270942)) (q (w 0x74001849f0cc6 0x17fc00d87c90fca 0x254414687fe803f 0x24ac3a7824b0452) (w 0x1a1424e86ab004e 0x30c42508705093e 0x7c411881f0fca 0x1f242848127010a))))) (q (q (q (q (w 0x128433187330036 0x6400e80d1093e 0x216c01040198006 0x142404e80a306c2) (w 0x127435580510086 0x6e24f8685019a 0x763878ba50315 0x144432401f8f72)) (q (w 0x9611382b68043 0xc24f868509f9 0x9c157892a804f 0x9e22c849d0d56) (w 0x8461980298006 0x8631080031866 0x10c0898a090281 0x30cc00c8003004e))) (q (q (w 0x92010c6210042 0x282424f84a70d2a 0x1f940588002804b 0x1f240018c57103e) (w 0x17742ab8021004f 0x1b6a010c0190042 0x92c30840318912 0x76c5a885be806f)) (q (w 0x180c016822f0556 0x92c0a0874f0b16 0x1ccc24f868501b2 0xa43e287e10942) (w 0x6401085430006 0x8c4100802e805b 0x22c2e0402f845e 0x62c01188050556)))) (q (q (q (w 0x165c16682cb0c06 0x5043a786b30d0a 0x150c24f801b01b2 0x6402887e910b6) (w 0xc02888670ada 0x2eaa01cc021005a 0x92c312832905e6 0x1f843e2854319b2)) (q (w 0x1f7c39180030f9e 0x8424e849f0d66 0xb601680390032 0x1fa44338d9b01b1) (w 0x642a1802900a2 0xa601680030042 0x642a18c3901b1 0x1f8401687c50006))) (q (q (w 0xba014c0290042 0x147c21485c30562 0x49c066860f1576 0x1a14399809d0146) (w 0x127c25084590c82 0x14742b6800309ce 0x1040898024805b 0x10c00c80290006)) (q (w 0xb4001801b0242 0x2412012c0190052 0x2b4428687d100b6 0xdd42ab87d308e2) (w 0x843f0802903a6 0xa428e80250032 0x155c01380218032 0x6600c80210bba)))))) (q (q (q (q (q (w 0x2e458683950101 0x6431080218376 0x103403e8800804b 0x943748626804f) (w 0x224440040258032 0x82014c051093e 0x92c01440218c4a 0x640108024805b)) (q (w 0xa145cc83b68043 0x8540678125079e 0x9652681cd01ae 0x92017caa90809) (w 0x64010852d0c42 0x92c0148864804b 0x94014c0190006 0x214a01ccc33004b))) (q (q (w 0x35ac46c85610712 0xe43f0874f0eae 0x1f3c3ea87c5172e 0x9412580210fb2) (w 0x65c3e940218006 0x171a010c0250042 0x1a1439180bb019a 0x188424f849d04ba)) (q (w 0x1c8c05040258006 0x218424e81410e9e 0x150c3f488670496 0xc00c802d0006) (w 0x1afa01cc0250042 0x214c55487590baa 0x2564382841512a2 0x5043a7863b0a42)))) (q (q (q (w 0x2164430849d0942 0x217c42d87e910ce 0x6401c824b005a 0x189401280210006) (w 0x2f8c64e40258052 0xc12586210fc2 0x943e787db0fbe 0xbc57240218042)) (q (w 0x139c4ab839108c6 0x118c5548342804b 0x1bc40058241048a 0x14dc28b400b8d56) (w 0x31b403140298a6a 0x8400181410592 0x13fc00cc0090032 0xa0c0c981fa8043))) (q (q (w 0xbaa016c16300d2 0x2ee423884890a1a 0x8462380190006 0x1a40ed821e805f) (w 0xc010802f0496 0x2d0c5e289268043 0x275c27389570e9e 0xe6071802f81d2)) (q (w 0x188400c80030042 0x127c04b86868043 0xc00c80210077 0x6400186210072) (w 0x8409680188043 0xfe05a87388073 0x6401c80e30042 0x1cc44140218012))))) (q (q (q (q (w 0xe635c854310ca 0x4b401080458006 0xfc01c40498032 0x64001804901c6) (w 0xec00140218042 0x5aa01dc0210032 0xc01fc24b020a 0x2400c803b0042)) (q (w 0x2d4617844c8043 0x1260fd80ec8077 0x17aa029c6250041 0x251423640558902) (w 0xb4617803b1286 0x8400c80b50006 0x2cc02a813a805b 0x17ac006844c8077))) (q (q (w 0x4c00c813b0042 0x6401680b30276 0x29e446d8048801b 0x71464b82c70c46) (w 0x34059813b0022 0x64001802d0076 0x8400c89550042 0x641a98020801b)) (q (w 0x3a409b82228023 0x4dc01f40139ab2 0x44029801301d2 0x4600c800d0006) (w 0x2f5c003843b18b5 0x5b400680e3014e 0x1e01080190022 0x229443281030efd)))) (q (q (q (w 0x127c34284e70daa 0x59a006c49d0e46 0x18fc46a81db01a2 0x1c0c087df00a2) (w 0x47a008c0030496 0x1c00880138592 0x27406881828023 0x60400187c7024e)) (q (w 0x6040018051000e 0xb3c40c4019800e 0x1c35240218f22 0xee0a08002805b) (w 0xdc001403f97ca 0xb3c3e440218042 0x2f9401f80210f0a 0xde08a849e8043))) (q (q (w 0x11201fc9e70031 0xb3c0a040498c42 0x16b40018bfb00a3 0x30ca010c0090042) (w 0x2f9427386410032 0x139401240538042 0x125402987e10016 0x1f143ea87850fa6)) (q (w 0x139c24e86410032 0x8400381810006 0x9d40a0400b97ca 0xc004803f0c4a) (w 0x2c010800701f2 0x38c05981828017 0x38c05a84228033 0x3c402189fe8043))))))) (q (q (q (q (q (q (w 0x96001813b01de 0xb4c0bd83d10231 0x26409284a5019e 0x1e7c01285c90182) (w 0x18843bb8009026a 0x8406280030496 0x2d401780070016 0x8431080090006)) (q (w 0x20a2012c0070016 0x11141c485990c0a 0xb8c66f8b67113e 0x230c1258b11081a) (w 0x255c35789d50d56 0x220c432892b0d62 0x242b685ff005a 0x946ac86270006))) (q (q (w 0x6fc081853e804b 0x230c4d289d512ae 0x1abc3588d871782 0x244958d630d56) (w 0x38c15d402f881a 0x34e459987a280a7 0x24206802f059e 0x1560288794805f)) (q (w 0x15401785870f21 0x92c310803500a6 0x94001800b0012 0x5840014025800e) (w 0x1894012802f9ab2 0x640054025805e 0x36fa00cc007004a 0x1aac0ee88c303b6)))) (q (q (q (w 0x46c495819b035e 0x47400180b704ea 0x188400381b501f2 0x1dd2029c0250016) (w 0x46c1608d7d0396 0x9407c800b016e 0x19d2029c053000e 0x358c3da886911c6)) (q (w 0xb241a389d70d5a 0xb0412580d101d2 0x3e400180b70306 0x14c00380010302) (w 0x5400c80250016 0x1dfa000c0250016 0x1344409804b0902 0x243c0cd82c90312))) (q (q (w 0xc05b811b0582 0x2c003818101f2 0x60048001004a 0x41f08181005d) (w 0x356401d400b800e 0x1c00083e10302 0x9ea00acd270c42 0x127424f87230052)) (q (w 0x961968ae88033 0x1e543cb87870f26 0x1df4001803d08fe 0x10c0038571046a) (w 0xbe2ab84710082 0x206c40e80251055 0xc01787e5103e 0x8d43be83e10302))))) (q (q (q (q (w 0x10402180070ae2 0x1ca2012c55708e2 0x1f2460a87d308a2 0x11c412580250f0a) (w 0x1df42b88557046a 0x41f081810006 0x244a012c015000e 0x28141d783fb0516)) (q (w 0x10e4575828506ee 0x1e6a017c001000e 0x1c0018051006e 0xca40cf87fe8077) (w 0x43c342804d05a2 0x116424a81410e9e 0x208c40d882b093e 0xec3f2881f0f16))) (q (q (w 0x158a01dc0030496 0x1443e4403d83c2 0xb343ff40418f0a 0x12e1468cc30146) (w 0x1e2c5fd80bd0bf5 0x1a1401480cd0096 0x5043a789350e46 0x60401d849d093e)) (q (w 0x92c003800107c2 0x60400180410006 0x54003800107c2 0x24005802f004a) (w 0x4b2000c00100ca 0x45442f400b81c6 0xc003849f1002 0x1c01b8002802b)))) (q (q (q (w 0x1c20d8000804b 0xde0038946805f 0x25d435582cb0045 0x93426c8b1e8077) (w 0x40038439006e 0x201bc02f0c4e 0x10600380f90ea2 0x225c3fc85b710cd)) (q (w 0x540f0815e8097 0xc01387e910be 0x8e4001825d021a 0x5040d1803a802b) (w 0xee3ec849d09d2 0x68c4f586bd0039 0xa40668023055e 0x1c8c4ba82cd0596))) (q (q (w 0x5043a786410d56 0x15b4273849d09d2 0x2f24599401d8006 0x7440e881b1056) (w 0x15b40008489002a 0x560168621006e 0x1f143ea803b0f91 0x15b4001802d002a)) (q (w 0xc3d88038802b 0x219200ec015000e 0x8e1258ccb19c2 0xd8c1268075009d) (w 0x1dfc021854b11a2 0x4545d8845b0e12 0x4001889f1996 0x8c03f851f000e)))))) (q (q (q (q (q (w 0x1c001824b0002 0x7b402182e48047 0x151c1b1855f0796 0x1a0c38286410a96) (w 0x332c43a89230cfe 0x76c1f0889f0fee 0x1fc035851f0b36 0x1c011809d008a)) (q (w 0x7400a80370002 0x5441480030496 0x92011c0150fbe 0x220c43a88ad007a) (w 0x20a4001889f0fee 0x5400e80230fbe 0x4200ac0370ada 0x1894008c0150082))) (q (q (w 0x1c0d98016802b 0x6200ec0150022 0x92c002877f008e 0x4400a801d0006) (w 0x2afa002c011032e 0xc002824b0026 0x2212002c009000e 0x463f6871301b2)) (q (w 0x1c8c43087e90141 0x12740a080270e9e 0x4064804b0496 0x1431080030a86) (w 0x1400186210022 0x34c01240118a86 0xa4066802b0346 0xb34165872312ea)))) (q (q (q (w 0x5043a7849d09d2 0x1884009c0030496 0x2062008c0050022 0x12ec2c68b8b0192) (w 0x206c00086211056 0x560018005104a 0x23c2af849d00b9 0x92c41584bb0b1a)) (q (w 0x206c40f80070c42 0x209400a88230006 0x140178011103a 0x188407087e08023) (w 0x1c00187d50f8a 0x1f2400287db0fa6 0x153c01c40118022 0x5644180070006))) (q (q (w 0x21d4165801f0035 0x150c0a080b1030a 0x1c8c01486ab0e9e 0x13a44ba80cd093a) (w 0x20a400880150006 0x3c23c40158022 0x227c165804d004a 0x3340a080b1030a)) (q (w 0x1c8c35588a50052 0xc2748975093a 0x20a40088015000a 0x3e00887df0022) (w 0x1043ef4011807e 0x3e004800f0022 0x120c36d40118c46 0x4a00ac00f0002))))) (q (q (q (q (w 0x2fec0088015000a 0x240078197001e 0x188c3ae811e8023 0x3e431280150a56) (w 0x1c002800f0022 0x1c294812e800b 0x1bc40aa8884801f 0x463a7849d0656)) (q (w 0x183a009c0310001 0x2ac5018039014a 0x1400080070006 0x12009c0090026) (w 0x200ac0011512 0x194024401982b2 0xcc01a401b800a 0xd140668d71051a))) (q (q (w 0x14d435986851256 0xc1af87d70df6 0x76000800502b2 0x7444288e307d9) (w 0x40ac802113ae 0x92c003856d000a 0xc009801b002a 0x1200ec015188e)) (q (w 0x17a00ec01d00ca 0x56401789d70022 0x6c00280010006 0x3843e1401f802a) (w 0x275c4dd80890022 0x127437883ed000e 0xc27489d50052 0x8400887b48043)))) (q (q (w 0x33400c89d70006 0x6c00284e912ea 0x460018015003a 0x44005801f0d71) (w 0x2400980050006 0x40b6800e8017 0x46312800a801f 0x14005800f002e)) (q (w 0xc00a800c801f 0x5b407f8011001e 0x2400080050016 0x1e240618b848007) (w 0x2a416081870312 0x1c002800301f2 0x2 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h67 h69 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4022,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z3194⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1282 u73 73) u81 81),(R u107 Z2255 107),Z3540⟩,⟨Z695,(R Z1472 u61 61),Z2435,Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4043,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u82 Z1121 82),Z2046,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z518,Z4157,Z518,Z518⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3595⟩,⟨Z735,Z1507,Z2499,Z3823⟩,⟨Z926,Z1866,(R Z2800 u120 120),(R Z3938 u60 60)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4064,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1184 32),(R u34 Z2122 34),Z3337⟩,⟨Z601,(R (R Z1390 u95 95) u123 123),Z2341,Z3642⟩,⟨Z779,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),(R Z3959 u60 60)⟩⟩,⟨⟨⟨Z336,Z4109,Z336,Z336⟩,(R (R Z1234 u96 96) u120 120),(R u107 Z2200 107),Z3465⟩,⟨Z634,Z1436,Z2370,Z3733⟩,⟨(R u32 Z796 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2654 56),Z3886⟩,⟨Z1032,Z1958,Z2995,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4027,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1087 18),Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R u107 Z2259 107),Z3559⟩,⟨Z706,Z1481,(R Z2458 u64 64),Z3792⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4048 u60 60),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,Z2064,Z3317⟩,⟨⟨Z544,(R Z4165 u60 60),Z544,Z544⟩,Z1341,Z2320,Z3613⟩,⟨(R Z749 u31 31),(R u32 Z1515 32),Z2525,Z3830⟩,⟨Z948,Z1874,(R u56 Z2872 56),Z3943⟩⟩,⟨⟨⟨Z309,Z4087,Z309,Z309⟩,(R u32 Z1190 32),(R u34 Z2134 34),Z3384⟩,⟨Z614,Z1394,Z2345,Z3663⟩,⟨(R u32 Z783 32),(R (R u32 Z1632 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2958,Z3964⟩⟩,⟨⟨⟨Z346,Z4124,Z346,Z346⟩,Z1242,(R (R u107 Z2218 107) u111 111),Z3491⟩,⟨Z643,(R Z1443 u96 96),Z2376,Z3741⟩,⟨Z807,(R (R Z1770 u3 3) u43 43),(R Z2696 u120 120),Z3900⟩,⟨Z1043,Z1973,Z3016,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4032 u60 60),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1107 82),(R u56 Z2021 56),(R u128 Z3214 128)⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R u18 Z1306 18),Z2275,Z3575⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),(R u128 Z2475 128),Z3800⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u56 Z2757 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3321⟩,⟨(R u107 Z548 107),Z1355,(R Z2327 u125 125),Z3618⟩,⟨Z761,Z1533,Z2541,Z3835⟩,⟨Z952,Z1881,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3949⟩⟩,⟨⟨⟨Z320,Z4097,Z320,Z320⟩,(R u32 Z1199 32),(R u98 Z2151 98),Z3424⟩,⟨Z618,(R u32 Z1406 32),Z2357,Z3682⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1669 1) 34),Z2636,Z3877⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z398,Z4128,Z398,Z398⟩,Z1254,Z2223,Z3498⟩,⟨Z660,Z1452,Z2380,Z3758⟩,⟨Z814,(R u107 Z1780 107),Z2719,Z3906⟩,⟨Z1051,(R Z1983 u55 55),Z3111,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4038,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1114 82),Z2039,(R u128 Z3219 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4152,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3589⟩,⟨Z722,(R u32 Z1501 32),(R u128 Z2480 128),Z3808⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1850,Z2778,Z3933⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2102 107),Z3328⟩,⟨(R u107 (R u67 Z558 67) 107),(R (R Z1367 u31 31) u59 59),Z2331,Z3633⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1548 u96 96),(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u67 Z962 67),(R (R Z1901 u69 69) u97 97),Z2921,Z3954⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4105,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1214,(R u98 Z2160 98),Z3460⟩,⟨Z630,Z1424,Z2363,Z3697⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨Z1021,(R u98 Z1948 98),(R Z2989 u60 60),Z3975⟩⟩,⟨⟨⟨Z402,Z4133,Z402,Z402⟩,Z1262,(R u107 Z2250 107),Z3525⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1468 u31 31),(R u63 Z2392 63),Z3763⟩,⟨(R Z826 u96 96),(R u67 Z1791 67),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4024,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1081 18),Z2011,Z3195⟩,⟨⟨(R u1 Z417 1),(R Z4139 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1285 u73 73) u81 81),(R u107 Z2256 107),Z3542⟩,⟨Z701,(R (R Z1473 u31 31) u61 61),Z2446,Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4044,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1129,Z2052,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,(R u82 Z1332 82),Z2307,Z3596⟩,⟨(R Z745 u31 31),Z1510,Z2511,Z3826⟩,⟨Z935,Z1867,(R Z2801 u120 120),Z3939⟩⟩,⟨⟨⟨Z300,Z4079,Z300,Z300⟩,(R u56 Z1186 56),(R u34 Z2125 34),Z3339⟩,⟨Z610,(R Z1391 u123 123),Z2342,Z3644⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2594,Z3854⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4111,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1235,(R u107 Z2205 107),Z3467⟩,⟨Z637,Z1440,Z2371,Z3735⟩,⟨(R u32 Z797 32),Z1746,(R Z2671 u60 60),Z3895⟩,⟨Z1037,Z1959,Z2997,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4028,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1089 18),(R u56 Z2017 56),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4143,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2262,Z3560⟩,⟨Z707,Z1490,(R Z2459 u64 64),Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2753,Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3318⟩,⟨⟨(R u107 Z545 107),Z4166,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1343,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨Z751,(R u32 Z1516 32),(R (R Z2537 u81 81) u97 97),Z3831⟩,⟨(R u67 Z949 67),Z1875,(R u56 Z2875 56),Z3944⟩⟩,⟨⟨⟨Z310,Z4088,Z310,Z310⟩,(R u56 (R u32 Z1191 32) 56),(R u34 Z2135 34),Z3385⟩,⟨Z615,(R u32 Z1395 32),Z2351,Z3665⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨Z353,Z4125,Z353,Z353⟩,Z1247,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3493⟩,⟨Z647,(R Z1445 u96 96),Z2377,Z3745⟩,⟨Z808,(R u107 Z1777 107),(R Z2699 u120 120),Z3901⟩,⟨Z1044,Z1976,Z3017,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4033,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1108 82),(R u56 Z2025 56),(R u128 Z3215 128)⟩,⟨⟨(R Z483 u2 2),(R Z4149 u60 60),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1316 82),Z2276,Z3577⟩,⟨Z719,(R Z1498 u125 125),(R u128 Z2477 128),Z3801⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2762,Z3930⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4056,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u107 Z2091 107),Z3323⟩,⟨(R u67 Z555 67),(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R Z772 u111 111),Z1534,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u67 Z953 67),Z1886,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z4099 u60 60),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2152 98),Z3445⟩,⟨Z621,(R u32 Z1411 32),Z2359,Z3684⟩,⟨Z788,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2965,Z3972⟩⟩,⟨⟨⟨Z399,Z4130,Z399,Z399⟩,Z1256,Z2236,Z3517⟩,⟨(R (R Z665 u69 69) u73 73),Z1453,Z2381,Z3759⟩,⟨Z816,(R u107 (R u67 Z1781 67) 107),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨Z1053,(R Z1984 u55 55),Z3113,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4040,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1115 82),Z2041,Z3222⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4153,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1325 82),Z2298,Z3591⟩,⟨Z723,(R u32 Z1502 32),(R u128 Z2481 128),Z3809⟩,⟨Z917,Z1852,Z2787,Z3934⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3331⟩,⟨Z565,Z1369,Z2332,Z3635⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1552 u96 96),(R u98 (R u82 Z2577 82) 98),Z3842⟩,⟨(R u67 Z963 67),(R (R Z1903 u69 69) u97 97),Z2922,Z3955⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4106,(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2161 98),Z3462⟩,⟨Z631,Z1428,Z2364,Z3703⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨Z1023,(R u98 Z1949 98),(R Z2991 u60 60),Z3976⟩⟩,⟨⟨⟨Z403,Z4134,Z403,Z403⟩,Z1265,(R u107 Z2252 107),Z3536⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3764⟩,⟨(R Z829 u96 96),(R u107 (R u67 Z1792 67) 107),Z2733,Z3913⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2006 u111 111),Z3117,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4025,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1082 18),Z2013,Z3196⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1286 u73 73) u81 81),(R u107 Z2257 107),Z3543⟩,⟨Z702,Z1478,Z2450,Z3787⟩,⟨(R u18 Z886 18),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4045,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1132,Z2055,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R (R Z536 u3 3) u43 43),(R Z4160 u60 60),(R (R Z536 u3 3) u43 43),(R (R Z536 u3 3) u43 43)⟩,(R u82 Z1334 82),Z2309,Z3603⟩,⟨(R Z747 u31 31),(R u32 Z1513 32),Z2512,Z3827⟩,⟨(R Z940 u3 3),Z1868,(R Z2802 u120 120),Z3940⟩⟩,⟨⟨⟨Z302,Z4083,Z302,Z302⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3341⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),Z2343,Z3651⟩,⟨Z781,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2946,Z3961⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4112 u60 60),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1236,(R u107 Z2211 107),Z3488⟩,⟨Z638,(R Z1441 u96 96),Z2374,Z3738⟩,⟨Z804,Z1752,Z2681,Z3896⟩,⟨Z1038,Z1969,Z2998,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4029,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1094 18),(R u56 Z2019 56),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),Z2265,Z3572⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),(R Z2460 u64 64),Z3794⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u56 Z2755 56),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3319⟩,⟨⟨(R u67 Z546 67),(R Z4167 u60 60),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1344,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z752,Z1525,(R (R Z2538 u81 81) u97 97),Z3832⟩,⟨Z950,Z1877,(R u56 Z2878 56),Z3945⟩⟩,⟨⟨⟨Z314,Z4091,Z314,Z314⟩,(R u56 Z1192 56),(R u98 Z2145 98),Z3405⟩,⟨Z616,(R u32 Z1399 32),Z2354,Z3670⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1666 1) 34),Z2623,Z3874⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z395,Z4126,Z395,Z395⟩,Z1248,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3495⟩,⟨Z648,(R Z1446 u96 96),Z2378,Z3749⟩,⟨Z810,Z1778,Z2700,Z3902⟩,⟨Z1046,(R Z1979 u55 55),(R u128 Z3109 128),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4034,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1109 82),(R u56 Z2028 56),(R u128 Z3216 128)⟩,⟨⟨Z497,(R Z4150 u60 60),Z497,Z497⟩,(R u82 Z1319 82),Z2281,Z3579⟩,⟨Z720,(R (R Z1499 u95 95) u125 125),(R u128 Z2478 128),Z3803⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u56 Z2767 56),Z3931⟩⟩,⟨⟨⟨Z249,Z4057,Z249,Z249⟩,(R Z1176 u95 95),(R u107 Z2093 107),Z3325⟩,⟨(R u107 (R u67 Z556 67) 107),(R (R Z1364 u31 31) u59 59),Z2329,Z3620⟩,⟨(R (R Z773 u95 95) u111 111),Z1535,(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨(R u67 Z960 67),Z1892,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4101,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2154 98),Z3451⟩,⟨Z622,(R Z1418 u60 60),Z2361,Z3686⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2971,Z3973⟩⟩,⟨⟨⟨Z400,(R Z4131 u60 60),Z400,Z400⟩,Z1259,Z2241,Z3521⟩,⟨(R (R Z666 u69 69) u73 73),Z1455,(R u63 Z2385 63),Z3761⟩,⟨Z818,(R u107 Z1789 107),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨Z1058,Z1985,(R u128 Z3114 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4041,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1119 82),Z2042,(R Z3228 u125 125)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3593⟩,⟨Z724,(R u32 Z1503 32),(R Z2483 u111 111),Z3813⟩,⟨Z922,Z1854,Z2788,Z3935⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4062,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3333⟩,⟨Z575,Z1381,Z2333,Z3639⟩,⟨Z777,(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u18 Z971 18),(R (R Z1904 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨Z334,Z4107,Z334,Z334⟩,(R (R Z1232 u96 96) u120 120),Z2166,Z3463⟩,⟨Z632,Z1429,Z2365,Z3706⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2647,Z3884⟩,⟨Z1025,(R u98 Z1950 98),Z2992,Z3978⟩⟩,⟨⟨⟨Z404,Z4135,Z404,Z404⟩,Z1268,(R u107 Z2253 107),Z3538⟩,⟨Z692,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2736,Z3915⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2008 u111 111) u119 119),(R Z3121 u123 123),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4026,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1083 18),(R u56 Z2014 56),Z3197⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R u107 Z2258 107),Z3553⟩,⟨Z704,Z1479,(R Z2456 u64 64),Z3789⟩,⟨(R u18 Z887 18),(R u34 Z1811 34),(R Z2751 u125 125),Z3920⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z1135,(R Z2063 u120 120),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨(R u67 Z543 67),Z4161,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1337,Z2311,Z3604⟩,⟨(R Z748 u31 31),(R u32 Z1514 32),Z2513,Z3829⟩,⟨(R Z941 u3 3),Z1872,(R Z2805 u120 120),Z3941⟩⟩,⟨⟨⟨Z308,Z4085,Z308,Z308⟩,(R u56 Z1189 56),(R u34 Z2131 34),Z3382⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2344,Z3661⟩,⟨Z782,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2948,Z3963⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4113,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1239,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3489⟩,⟨Z639,(R Z1442 u96 96),Z2375,Z3739⟩,⟨Z805,(R (R Z1768 u3 3) u43 43),Z2682,Z3897⟩,⟨Z1039,Z1971,Z3015,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4031,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1103 82),Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z429,Z4147,Z429,Z429⟩,(R u18 Z1303 18),Z2267,Z3574⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),(R u128 Z2473 128),Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u56 Z2756 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u43 43),Z3320⟩,⟨(R u107 (R u67 Z547 67) 107),Z1349,(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z755,Z1532,(R (R Z2539 u81 81) u97 97),Z3833⟩,⟨(R u67 Z951 67),Z1880,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3947⟩⟩,⟨⟨⟨Z315,Z4093,Z315,Z315⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2148 98),Z3412⟩,⟨Z617,(R u32 Z1400 32),Z2356,Z3680⟩,⟨Z786,(R u34 (R u1 Z1668 1) 34),Z2630,Z3875⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨Z396,Z4127,Z396,Z396⟩,Z1251,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3496⟩,⟨Z654,Z1447,Z2379,Z3756⟩,⟨Z812,(R u67 Z1779 67),Z2710,Z3904⟩,⟨Z1048,(R Z1982 u55 55),(R u128 Z3110 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4036,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1113 82),(R u56 Z2031 56),(R u128 Z3217 128)⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,(R u82 Z1322 82),Z2285,Z3582⟩,⟨Z721,Z1500,Z2479,Z3806⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R u56 Z2768 56),Z3932⟩⟩,⟨⟨⟨Z262,Z4058,Z262,Z262⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3327⟩,⟨(R u107 Z557 107),(R (R Z1366 u31 31) u59 59),Z2330,Z3632⟩,⟨(R (R Z774 u95 95) u111 111),Z1536,(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨Z961,(R (R Z1900 u69 69) u97 97),Z2912,Z3953⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4104,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1211,(R u98 Z2157 98),Z3458⟩,⟨Z628,Z1423,Z2362,Z3688⟩,⟨Z790,(R u98 Z1735 98),(R Z2644 u123 123),Z3881⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z2972,Z3974⟩⟩,⟨⟨⟨Z401,Z4132,Z401,Z401⟩,Z1260,(R (R Z2247 u43 43) u60 60),Z3524⟩,⟨(R (R Z669 u69 69) u73 73),Z1464,(R u63 Z2390 63),Z3762⟩,⟨Z821,(R u107 (R u67 Z1790 67) 107),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨Z1064,Z1988,(R u128 Z3115 128),(R Z4013 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4042,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1120 82),Z2044,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z513,(R Z4156 u60 60),Z513,Z513⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3594⟩,⟨Z725,(R u32 Z1504 32),Z2488,Z3816⟩,⟨Z924,Z1855,Z2789,Z3937⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4063 u60 60),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1182,(R u34 Z2119 34),Z3335⟩,⟨Z594,(R (R Z1389 u95 95) u123 123),Z2339,Z3641⟩,⟨Z778,(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u18 Z972 18),Z1905,(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨Z335,Z4108,Z335,Z335⟩,(R (R Z1233 u96 96) u120 120),(R u107 Z2198 107),Z3464⟩,⟨Z633,Z1430,Z2368,Z3726⟩,⟨Z795,(R u98 Z1740 98),(R u56 Z2653 56),Z3885⟩,⟨Z1027,Z1955,Z2994,(R Z3979 u60 60)⟩⟩,⟨⟨⟨Z405,Z4136,Z405,Z405⟩,Z1274,(R u107 Z2254 107),Z3539⟩,⟨Z694,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2745,(R Z3916 u60 60)⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),Z3177,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
