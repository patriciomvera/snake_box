import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 14698586323) (lf 3383707)) (node (lf 711647915559436422) (lf 12416622771) (lf 14832803997) (lf 3490127)) (node (lf 50029725442059) (lf 4094124077) (lf 59930564976683) (lf 3473791)) (node (lf 10805780625) (lf 1646729) (lf 112434676557187076642734132) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 133057014022256) (lf 13355901063) (lf 13355901063)) (lf 166029477330958) (lf 14832804051) (lf 3326245)) (node (lf 14161191059) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 120409073885339) (lf 139100905971869) (lf 68726792478797) (lf 133050571571216)) (node (lf 1482925) (lf 120410416439435) (lf 2039929) (lf 16241680498))) (node (node (lf 11476787339) (lf 132503030800529) (lf 52233044189267) (lf 3359031)) (node (lf 17044108140563) (lf 66524279136281) (lf 1612345298024710182) (lf 3285391)) (node (lf 8117414155484147122316) (lf 581699) (lf 1135037413930401964) (lf 133051108442136)) (node (lf 3288670247) (lf 15906611405) (lf 68727329366077) (lf 12482797626))) (node (node (lf 1140973575) (lf 133602945179827) (lf 51133398294557) (lf 3440961)) (node (lf 12282159239) (lf 33539064487979) (lf 66528037642281) (lf 3375481)) (node (lf 2214846493) (lf 12027736542807803314182) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 7181017131) (lf 1974479) (lf 8658034801) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 16309248211) (lf 3244315)) (node (lf 1187857) (lf 12416622741) (lf 139103053717661) (lf 3293523)) (node (lf 32437673615371) (lf 68723570860061) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 417827) (lf 58829979623499) (lf 139104664576213) (lf 1335363))) (node (node (node (lf 92919001325703) (lf 138554706460786) (lf 92919001325703) (lf 92919001325703)) (lf 7583703085) (lf 16443416725) (lf 3195179)) (node (lf 12013756563) (lf 101717107957911) (lf 133056612294818) (lf 3539303)) (node (lf 120409073868947) (lf 1135011022429847708) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 6912548903) (lf 981897982156300426) (lf 13872528070710125199448) (lf 16912769148))) (node (node (lf 13624500363) (lf 1466419) (lf 12765570287955624935450) (lf 3506487)) (node (lf 30238650327059) (lf 8120639529) (lf 127558852821190) (lf 3457393)) (node (lf 17044242358287) (lf 630857) (lf 1657395039200706664) (lf 10469269532)) (node (lf 7046832169) (lf 1504253957890457614) (lf 14020102025498287898684) (lf 126456320278586))) (node (node (lf 5301739535) (lf 6863008549520194945170) (lf 68725718556701) (lf 3547567)) (node (lf 101715631349911) (lf 1414163272303001626) (lf 132506789404873) (lf 3473785)) (node (lf 2214830105) (lf 15503843527) (lf 134156727894226) (lf 100066161770526)) (node (lf 7181000715) (lf 1679505) (lf 3187075) (lf 126457662455886)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 1089990970819895442) (lf 3440927)) (node (lf 1204243) (lf 9002857885867424759956) (lf 6376087583) (lf 3473755)) (node (lf 50031738707979) (lf 8389107757) (lf 129758144512202) (lf 100065222246416)) (node (lf 1466531) (lf 58829979607051) (lf 139104933028021) (lf 14631067738))) (node (node (lf 1812062219) (lf 925745) (lf 14094483606) (lf 3440943)) (node (lf 29139004497941) (lf 12282290327) (lf 958565) (lf 3359083)) (node (lf 33537319477275) (lf 12483739806) (lf 132507057873069) (lf 102264782405656)) (node (lf 6912532487) (lf 7315628109) (lf 136905641238713) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 63225475784723) (lf 121510733373595) (lf 3440955)) (node (lf 10268893331) (lf 136901614297241) (lf 127008761233574) (lf 3391859)) (node (lf 10551960965571011592206) (lf 1679561) (lf 16175177961) (lf 10469531676)) (node (lf 12416524455) (lf 113813078204559) (lf 139104597278908) (lf 136351925076026))) (node (node (lf 2080497671) (lf 1482805) (lf 16980353243) (lf 3342661)) (node (lf 828750302635278472) (lf 12685107371) (lf 136905372803273) (lf 3391869)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 2007157) (lf 119857371365406)) (node (lf 129205167022219) (lf 16174882961) (lf 3285391) (lf 136353267253326)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 3288653839) (lf 7852433491) (lf 3178789)) (node (lf 3422773267) (lf 31339772698647) (lf 1859683) (lf 3514795)) (node (lf 120407194837147) (lf 139100906021045) (lf 1941613) (lf 9664503824)) (node (lf 1417379) (lf 129207314784459) (lf 1135043461982863540) (lf 15704809578))) (node (node (lf 5033385995) (lf 62125695672337) (lf 14094483606) (lf 3162419)) (node (lf 954848893111279762) (lf 3825655849) (lf 56631493189671) (lf 3178861)) (node (lf 103914386186389) (lf 1441222253529727008) (lf 139104396091597) (lf 10201374744)) (node (lf 127005875298439) (lf 15906480331) (lf 16712007864) (lf 131953610063926))) (node (node (lf 17043571204107) (lf 63225878437907) (lf 120960977617050) (lf 3277117)) (node (lf 10671546515) (lf 1116994424628740248) (lf 62129454243881) (lf 3277173)) (node (lf 720663361889681550) (lf 1630279) (lf 64329148424243) (lf 126454307012636)) (node (lf 15637749897) (lf 13893214353) (lf 25636634718) (lf 15435874371))) (node (node (lf 87420906365067) (lf 4094107701) (lf 139103053766861) (lf 3359055)) (node (lf 32437673631771) (lf 12550758555) (lf 1117020816129196200) (lf 3359103)) (node (lf 10805829777) (lf 7047159881) (lf 68727329415221) (lf 131951999451166)) (node (lf 4094009387) (lf 63228026200147) (lf 3449251) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15435874405) (lf 1138823) (lf 1138823)) (lf 7315234829) (lf 16309199059) (lf 3293449)) (node (lf 927820697673220230) (lf 12685058227) (lf 16980353229) (lf 3539279)) (node (lf 50031738724379) (lf 4094124061) (lf 1630362445917470794) (lf 3506559)) (node (lf 725166411895472272) (lf 1663051) (lf 139104933028083) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 166029074677774) (lf 16443416787) (lf 3162407)) (node (lf 10403111059) (lf 1396146124410372118) (lf 133606435250403) (lf 3359079)) (node (lf 120407194820755) (lf 139100905906333) (lf 68726792478765) (lf 136349106503696)) (node (lf 98967590600866) (lf 129206509461643) (lf 66528306077785) (lf 16643981347))) (node (node (lf 13624270987) (lf 97318323159184) (lf 51133398212635) (lf 3408183)) (node (lf 30238247673875) (lf 3825639449) (lf 128108608643271) (lf 3375473)) (node (lf 1302559) (lf 614467) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 3825541159) (lf 1695823) (lf 14020102025498824900700) (lf 113262180548666))) (node (node (lf 43431850270727) (lf 133603213631667) (lf 68725718605901) (lf 3473729)) (node (lf 6715326495144419672198) (lf 33539064487963) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 2214846489) (lf 13893181639) (lf 134706483716307) (lf 138548935098396)) (node (lf 58827831877675) (lf 1695889) (lf 1056889) (lf 16912449603)))) (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 14698569875) (lf 3375389)) (node (lf 82208726765350394861289480) (lf 16443187381) (lf 139103053652125) (lf 3342675)) (node (lf 50029859659787) (lf 4094074909) (lf 130307900334283) (lf 86871082516496)) (node (lf 811043) (lf 58829979639883) (lf 139104664576181) (lf 13825064995))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 401449) (lf 1098999269653364884) (lf 3244331)) (node (lf 14161240211) (lf 12416639127) (lf 827491) (lf 3178857)) (node (lf 120409073868939) (lf 1532087) (lf 110016824881924623227781164) (lf 10200834072)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 13872528070710125199416) (lf 102266795671606))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 12765570287405265141786) (lf 3522871)) (node (lf 30238650327047) (lf 8120639513) (lf 127558852821158) (lf 3482023)) (node (lf 10551960966121102983190) (lf 827469) (lf 13577380161132188991536) (lf 10940022812)) (node (lf 7046897705) (lf 1504253957890424846) (lf 139104127525053) (lf 128655343566906))) (node (node (lf 2080497675) (lf 8929043885775664726162) (lf 68725718491165) (lf 3178821)) (node (lf 720660063086346376) (lf 1414163272302936090) (lf 132506789404841) (lf 3187075)) (node (lf 2214830097) (lf 13893165191) (lf 134156727894194) (lf 102265185058846)) (node (lf 90068884532266470469812234) (lf 16174915729) (lf 3195139) (lf 128656685744206)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 1744981) (lf 3473695)) (node (lf 1812127763) (lf 1499191) (lf 6375989279) (lf 3490139)) (node (lf 85232590957988797898440714) (lf 8389107741) (lf 129758144512170) (lf 102264245534736)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 136905641074869) (lf 15435874339))) (node (node (lf 2885804043) (lf 7583703057) (lf 1720470) (lf 3457327)) (node (lf 86321931657363) (lf 828762948696850582) (lf 1892455) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 4094107697) (lf 139104127639757) (lf 10201096216)) (node (lf 56628540137479) (lf 7315496973) (lf 16712106216) (lf 12214640694))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 120410684874907) (lf 3473723)) (node (lf 10671562903) (lf 136901614280857) (lf 1908841) (lf 3424627)) (node (lf 88521357615255) (lf 1745097) (lf 132506990739632) (lf 113260167282716)) (node (lf 15637749927) (lf 113813011087502) (lf 139104060407996) (lf 138550948364346))) (node (node (lf 43432789794823) (lf 3825639475) (lf 14832853149) (lf 3211591)) (node (lf 1269787) (lf 12685107355) (lf 136905372803241) (lf 3416479)) (node (lf 10805829789) (lf 1646665) (lf 68727597867123) (lf 10604027934)) (node (lf 837764100167843978) (lf 1974417) (lf 3293443) (lf 138552290541646)))) (node (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 2886000655) (lf 7852466261) (lf 3227941)) (node (lf 5570256915) (lf 30239992635415) (lf 63229100089443) (lf 3162467)) (node (lf 120407060603027) (lf 103916399599773) (lf 68727060930667) (lf 126453501706256)) (node (lf 1482915) (lf 120410282221707) (lf 1117027414004367540) (lf 16107044899))) (node (node (lf 9597722763) (lf 3288670225) (lf 66526426865689) (lf 3277107)) (node (lf 954862087250813074) (lf 3825655833) (lf 1612345848116297798) (lf 3244397)) (node (lf 6936696433977169445004) (lf 1441222253529661472) (lf 139104396091565) (lf 126454038577176)) (node (lf 819747502366670982) (lf 1810637) (lf 136905574121656) (lf 133053121708086))) (node (node (lf 1140973579) (lf 92484965266054652776169490) (lf 120960977551514) (lf 3350935)) (node (lf 12282159251) (lf 1116994424628641944) (lf 66527500755017) (lf 3309941)) (node (lf 1318945) (lf 56630151028807) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 8560118009301034123400) (lf 1695945) (lf 8658067577) (lf 15704342595))) (node (node (lf 113809185431691) (lf 7852204085) (lf 121510733389981) (lf 3408207)) (node (lf 50029859676187) (lf 846779546229620890) (lf 1117024664621220008) (lf 3383707)) (node (lf 88521223381137) (lf 1646791) (lf 68727597867093) (lf 133051511095326)) (node (lf 7315234859) (lf 63227623530515) (lf 3482023) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 14295916691) (lf 3457297)) (node (lf 927828394321764490) (lf 16443154611) (lf 14832738461) (lf 3162451)) (node (lf 32437673615379) (lf 8389107771) (lf 1630362445917470762) (lf 3539327)) (node (lf 319523) (lf 50033081294923) (lf 136905641320661) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 138554572243056) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1450033) (lf 14295916693) (lf 3309863)) (node (lf 12013723795) (lf 12416639155) (lf 128658297348258) (lf 3424615)) (node (lf 120407194820747) (lf 851282596235411612) (lf 68727060930637) (lf 138548129792016)) (node (lf 1368103) (lf 129207314768011) (lf 66528306077753) (lf 16644333688))) (node (node (lf 11476885643) (lf 131953275011216) (lf 12765570287955625001034) (lf 3424567)) (node (lf 30238650343447) (lf 8120639541) (lf 128108608413863) (lf 3408241)) (node (lf 18144022454287) (lf 680003) (lf 1974385) (lf 138548666662936)) (node (lf 7046766631) (lf 43435743043599) (lf 14020102025498824900668) (lf 119859250413626))) (node (node (lf 2080514063) (lf 133602945163411) (lf 51133398229021) (lf 3506497)) (node (lf 1253401) (lf 33539064422427) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 2214846481) (lf 15503794375) (lf 134706483585203) (lf 10603487262)) (node (lf 3959775243) (lf 16174932113) (lf 1056881) (lf 119860592590926)))) (node (node (node (node (lf 1335443) (lf 16912449637) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 16309182611) (lf 3359007)) (node (lf 10035244966473436872712) (lf 16443220149) (lf 9298154428528259072156) (lf 3359067)) (node (lf 50031738740763) (lf 8389107765) (lf 130307900137643) (lf 9663963152)) (node (lf 1368227) (lf 50033081278475) (lf 134706483601589) (lf 13825761358))) (node (node (lf 1138699) (lf 7583703081) (lf 14161600663) (lf 3309867)) (node (lf 14161436819) (lf 12282388631) (lf 860261) (lf 3309929)) (node (lf 6862900449933387776138) (lf 1532063) (lf 139104396091627) (lf 10939990040)) (node (lf 3691307015) (lf 6241755211) (lf 13872528070710125068344) (lf 12214362166))) (node (node (lf 112709673787531) (lf 63225610018867) (lf 121510733439179) (lf 3359035)) (node (lf 10256632912558071889926) (lf 136901614297269) (lf 1044962122311188646) (lf 3539313)) (node (lf 10551960966121102983182) (lf 827477) (lf 1657395039200706608) (lf 100066027552796)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 139104597410012) (lf 131953878499386))) (node (node (lf 43432789794827) (lf 8929061900174174208146) (lf 14832853205) (lf 3227973)) (node (lf 828750302635278484) (lf 1414162721943142426) (lf 136904835915977) (lf 3219847)) (node (lf 2214797329) (lf 127007486173319) (lf 134156727763122) (lf 10603749406)) (node (lf 129205167038635) (lf 1974473) (lf 3227907) (lf 131955220676686)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 3288686631) (lf 5973385299) (lf 3490079)) (node (lf 3422740499) (lf 31339772796967) (lf 1810593) (lf 3539291)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 129758144315562) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 139104664330421) (lf 15436374118))) (node (node (lf 5033287691) (lf 3288702993) (lf 14094483606) (lf 3506479)) (node (lf 99516339658901) (lf 1515577) (lf 57731273482279) (lf 3457387)) (node (lf 85837127663781805736280076) (lf 1441184869865881632) (lf 139104127639725) (lf 113259898847256)) (node (lf 88859811120682653817520134) (lf 1679563) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 918828892453732493) (lf 63225878470707) (lf 120960977617098) (lf 3506491)) (node (lf 10268893319) (lf 136901614182553) (lf 66528037642343) (lf 3473779)) (node (lf 10805829787) (lf 1745101) (lf 1990771) (lf 119857237147676)) (node (lf 12416589993) (lf 1695949) (lf 1139544861982818492) (lf 13825065027))) (node (node (lf 5301723143) (lf 4094074931) (lf 139103053766869) (lf 3342663)) (node (lf 17044376608787) (lf 12550824107) (lf 136904835670185) (lf 3441021)) (node (lf 88521357598865) (lf 5973286983) (lf 66528306159701) (lf 126454441230366)) (node (lf 1417261) (lf 1080977173958426768) (lf 3326211) (lf 14630559834)))) (node (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 166029477363750) (lf 7852499029) (lf 3260709)) (node (lf 5570453523) (lf 1396146674501828646) (lf 106993846205060452603936802) (lf 3260771)) (node (lf 102814874558603) (lf 139100906021037) (lf 62129722712141) (lf 128652524994576)) (node (lf 1417385) (lf 129206375243915) (lf 1135041812513849524) (lf 16107462768))) (node (node (lf 13624254603) (lf 7583703081) (lf 66526426767385) (lf 3309875)) (node (lf 954862087519248530) (lf 8120639543) (lf 1612345848116297766) (lf 3309933)) (node (lf 8117288054694580748428) (lf 1441222253261226016) (lf 139104127393965) (lf 128653061865496)) (node (lf 1035920284480454790) (lf 1941709) (lf 2072701) (lf 136351656640566))) (node (node (lf 43431850270731) (lf 92487031301390908245950482) (lf 120410617757850) (lf 3375425)) (node (lf 10671546503) (lf 1116994424494424216) (lf 66527500754985) (lf 3342709)) (node (lf 18144022470681) (lf 56630151012359) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 1400875) (lf 16174932169) (lf 8658067569) (lf 16107044931))) (node (node (lf 113810124972175) (lf 7852236853) (lf 139103053766813) (lf 3440975)) (node (lf 50029725442067) (lf 1548349) (lf 1925227) (lf 3408255)) (node (lf 10805813401) (lf 15638012103) (lf 68727597867061) (lf 136350046027806)) (node (lf 4094042157) (lf 63228026183699) (lf 3514795) (lf 133055537627226))))) (node (node (node (node (node (lf 1335431) (lf 16107044965) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 133605361361107) (lf 3211543)) (node (lf 927828394321764486) (lf 12685090997) (lf 16980353181) (lf 3277139)) (node (lf 50029859659795) (lf 33539064504349) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 352291) (lf 58829174317131) (lf 136905641320629) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 401453) (lf 16443482325) (lf 3162411)) (node (lf 14161207443) (lf 101717107957927) (lf 133056343859362) (lf 3457383)) (node (lf 120409073901723) (lf 1135011022429913244) (lf 68727060930605) (lf 85772107743256)) (node (lf 3691323431) (lf 1053962173398221003) (lf 66527500640313) (lf 16912449571))) (node (node (lf 13624369291) (lf 131953274978448) (lf 12765570287955625000986) (lf 3473719)) (node (lf 30238247673863) (lf 3825541145) (lf 127008828350631) (lf 3441009)) (node (lf 18144022421519) (lf 811075) (lf 62129722695729) (lf 86871887822876)) (node (lf 3825606697) (lf 1504253957890457670) (lf 14020102025498824769596) (lf 12483076154))) (node (node (lf 43432789811215) (lf 133603213598867) (lf 68725718605853) (lf 3522881)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 136905372803303) (lf 3449251)) (node (lf 18143888220177) (lf 13490512007) (lf 133605898215603) (lf 10940039198)) (node (lf 7181131819) (lf 1974477) (lf 3162371) (lf 13825253454)))) (node (node (node (node (lf 89070240874630) (lf 128658296356966) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 133605361344659) (lf 3408159)) (node (lf 10035244966473436856328) (lf 16443154581) (lf 6376087631) (lf 3391835)) (node (lf 50031738707987) (lf 4094009373) (lf 129207851638955) (lf 10939924496)) (node (lf 1400995) (lf 58829174300683) (lf 139104933028053) (lf 14630469667))) (node (node (lf 2885787659) (lf 401425) (lf 1720518) (lf 3359023)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 893029) (lf 3342697)) (node (lf 8043618172539877081226) (lf 1499295) (lf 132507057873101) (lf 100065759117336)) (node (lf 6912663591) (lf 7315497035) (lf 13872528070709319761976) (lf 113261912113206))) (node (node (lf 95118293049483) (lf 63225878454323) (lf 121510733439131) (lf 3391803)) (node (lf 87421443301523) (lf 136901614297257) (lf 127558852591782) (lf 3359091)) (node (lf 10551960966121102950414) (lf 11953940565911115726914) (lf 1657395039200673840) (lf 102265050841116)) (node (lf 11879653543) (lf 13893198023) (lf 139104597409980) (lf 133053390143546))) (node (node (lf 5301723147) (lf 8929061901273685835922) (lf 14832853197) (lf 3293509)) (node (lf 828746454143238280) (lf 12685107379) (lf 136904835915945) (lf 3375485)) (node (lf 88521357631641) (lf 15503777927) (lf 133605831098546) (lf 113260301500446)) (node (lf 129204227498123) (lf 1646737) (lf 3260675) (lf 133054732320846)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 3288686607) (lf 6241820755) (lf 3522847)) (node (lf 5570224147) (lf 31339772796951) (lf 1802400) (lf 3318163)) (node (lf 87421711769739) (lf 103916399665309) (lf 129207784521898) (lf 119856431841296)) (node (lf 1384611) (lf 129206509478091) (lf 1135043461982863572) (lf 15704342563))) (node (node (lf 2885902347) (lf 7583703085) (lf 1622166) (lf 3522863)) (node (lf 117108525703317) (lf 3825655861) (lf 57731273252903) (lf 3506539)) (node (lf 103914654638235) (lf 1441222253529727024) (lf 130307900154029) (lf 119856968712216)) (node (lf 127005875314855) (lf 14832738507) (lf 16712106168) (lf 128655075131446))) (node (node (lf 1171471) (lf 63225610002451) (lf 990912328639266970) (lf 3522875)) (node (lf 12282175639) (lf 833265998702641304) (lf 62129454243913) (lf 3539315)) (node (lf 10805829783) (lf 14228750536) (lf 64329148555347) (lf 10469810204)) (node (lf 15637881001) (lf 16174932173) (lf 1056863) (lf 14630469699))) (node (node (lf 5301854223) (lf 7852171315) (lf 121510733455517) (lf 3293515)) (node (lf 17044376608779) (lf 12550824091) (lf 1080992019110232232) (lf 3539325)) (node (lf 10805829785) (lf 7047028807) (lf 66528306159669) (lf 128653464518686)) (node (lf 3288703019) (lf 1728595) (lf 3350935) (lf 126458467762266)))) (node (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 166029477363726) (lf 7852433429) (lf 3309861)) (node (lf 10403094675) (lf 1396146674501828630) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 120407060603019) (lf 139100906021021) (lf 62129722712109) (lf 131951059927056)) (node (lf 1482921) (lf 129207314800843) (lf 1135043461982617780) (lf 16241279011))) (node (node (lf 10403045515) (lf 7583703057) (lf 1794139) (lf 3391797)) (node (lf 1237015) (lf 66524279136297) (lf 1612345848116068390) (lf 3342701)) (node (lf 8117414157133615939724) (lf 11806492700915523780640) (lf 1080994218401956012) (lf 131951596797976)) (node (lf 1384489) (lf 1679501) (lf 68727329366109) (lf 138550679928886))) (node (node (lf 17043571204103) (lf 92487031319405306755432466) (lf 1810525) (lf 3408193)) (node (lf 12282224791) (lf 1531963) (lf 66528037642313) (lf 3252619)) (node (lf 18144022470673) (lf 12027628456416746422278) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 3959791659) (lf 13893181585) (lf 1056893) (lf 16241279043))) (node (node (lf 113810124955787) (lf 93091568025198314593337364) (lf 16980353237) (lf 3457359)) (node (lf 32437539397643) (lf 4094124085) (lf 59930565173291) (lf 3441023)) (node (lf 10805813393) (lf 1908937) (lf 112434528969722038816768052) (lf 138549069316126)) (node (lf 7315267629) (lf 12470404363979179180050) (lf 3547567) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea416c409085d 0x12f2417c341068e 0xf4a418c1850316 0xd64217483386f6) (w 0x20de118854e906b 0x183241cc6fb0d45 0x20f632e883b8df6 0x1b9c318483f8296)) (q (w 0x210e37d865c9083 0x199a422c10d0295 0x17f433246678bfe 0x1b92332c615067a) (w 0x211e33086e58dce 0x1322424c23f0679 0x1bec317484b8946 0x213e26a85a8909b))) (q (q (w 0x214630086f90bb1 0x1932429c6fb0df1 0x1a5c30f464d8df6 0x21561a781950cde) (w 0x130442bc5fb0d4d 0x214e42986e090b3 0x210c317485b8bb2 0x21761cf84548c5f)) (q (w 0x115242fc1d309f5 0x1bec36148618812 0xf641ef835690c7 0x21962ff861687bf) (w 0x1442433c1af0439 0x213436148698ac6 0x21b6118833c90d7 0x1c12381c7030bb1)))) (q (q (q (w 0x185e30b85d90bfe 0x21be31986cb0c25 0x10da438c3030eb9 0x4340a6487381aa) (w 0x20de26a883690eb 0x1dac43bc1e7043d 0x21ee2d3854e90f3 0x21f60c88267001d)) (q (w 0x186431cc6eb0c71 0xa7212ec19504ba 0xc1419b487f857a 0x220e145859e9103) (w 0x221611684e10a95 0x1a8a443c37b086d 0x22262a486a390c6 0xdec1b883d706ad))) (q (q (w 0x2236437814c9117 0x1972447c28104d1 0x18c411048918c9a 0x225630086ee9127) (w 0x1a0233fc6cb0cfd 0x17e432246818d32 0x183644a860c912f 0x226637886f30cbd)) (q (w 0x1bec346489b8676 0x19562fe8654913b 0x183c327c6f30c9d 0x195632a8692913f) (w 0x1bba3c8c791001d 0x1ea400748a1913a 0x1e1e3c3800e8f53 0x11fc451c3db06ad))))) (q (q (q (q (w 0x229e24b88a58906 0x1762454c46f1145 0x11fc1ab46ff8dfe 0xe5422d48ab8906) (w 0x17ec319439588f2 0x22be3318221115b 0xd5a458c2b50541 0x1bec32048b387aa)) (q (w 0x211e42385ac916b 0xa8445bc8b50cb9 0xa842fe86489173 0x225c30848bb8c2a) (w 0x1e0e3c1800e8c23 0x176431986cb0e01 0x18da45ec2210c67 0x11e41ab46378bfe))) (q (q (w 0x230637986f0917f 0x18d2461c5fd0c29 0x17f630a82210bfa 0x187412f85f10c75) (w 0x1856335834e8be3 0x17de0ca85f70c41 0x1162310c3a108b5 0x160c2db4635814e)) (q (w 0x231e2058432918b 0x144a464c5830ad5 0x22bc19d48cb8946 0x233e37d8678919b) (w 0x1a3a468c3ed1155 0x178c3be48d38de6 0x13c41f3835691ab 0x16dc2dc88d78b1e)))) (q (q (q (w 0x236e2c185b291b3 0xf2c46ec67f0c25 0x2106420864491bf 0x1d8a470c3a108a9) (w 0x1be2471c3050606 0x1be62ec833b1086 0xc0c3ac48e58626 0xc0c3e748e78f92)) (q (w 0x12443ff48e98ebe 0x135425f48eb8efa 0x1df424987f091db 0x1996332814e91df) (w 0x1dda3c6c78d001d 0x23ce3bd88f18936 0x6f247ac4050865 0xdfc27c41bd831a))) (q (q (w 0x185c0a744f98aa6 0x23e62fd86c891ef 0x23ee103820f0a29 0x1ac247ec3bd0a85) (w 0x79c17546b18df6 0x67c16c48ff8612 0x8bc19e42d985b6 0x8bc457833c85b7)) (q (w 0x1b9c36948af8bae 0x1b3a328c6510da7 0x75412146fb8df6 0x240e44c83389203) (w 0x6bc3fb49058b8e 0x6bc45749078f62 0x242644c85c6915f 0x190a485c6b10ddd)))))) (q (q (q (q (q (w 0x1b3a486c6d10de6 0x1b8a367c5c7112a 0x1b8e2d585c31182 0x225619c889105d1) (w 0x1864487c6eb0bcd 0x7a4488c1950002 0x15d42d6491383c2 0x24562b9877c8aeb)) (q (w 0x88a368c6f30da1 0xaf440e491783ce 0x245648a877e9233 0x246e10f862f0675) (w 0x24762eb822f060a 0x179e2f485e70001 0x157a2f4c8c10d89 0xaf43a1491f8ae6))) (q (q (w 0x79c3e849218576 0x24961ee83569247 0x13022ffc5ff0cad 0x64c2534657835e) (w 0x249e2fd8646894f 0x24a602280470a2d 0x145a495c90d0abd 0xcf2020c0410086)) (q (w 0x8cc2a7492d857a 0x24c62968512925f 0x198a33cc8630cf1 0x15c42e648638bf6) (w 0x175c18188949267 0x218e43186c8912b 0xbf42e84935867a 0x14b42e649378ae2)))) (q (q (q (w 0x24ee12a88949273 0xa7a45fc475117d 0x10c249ec339116e 0x4a422c493f81a2) (w 0x1ad636586b49283 0x249c35346538ca6 0x250e12a82e8924f 0x194e283865305d5)) (q (w 0x174a359c6f30d65 0x17fc17349458a32 0x21ae435821e928f 0x174a4a4c1a50999) (w 0x1bac342494b884e 0xffc4a6c66b0d0b 0x15cc3f9494f869e 0x22a623688a892a3))) (q (q (w 0xe7c22e4953892e 0x21262eb884892ab 0x1c7a4abc58f0ba1 0x17224acc231045e) (w 0xd8c21b495b8a36 0x257e1e7843692bb 0x15324b0c40908b9 0x1b9c35249638a36)) (q (w 0x1b9e1b483d28d4b 0xd5a4b2c46f08b5 0x11bc22a496788de 0x25ae06d843292d3) (w 0x11624b6c0a30865 0x13fc2a5496f876e 0x10e227fc21d097a 0xdec1ab497186d6))))) (q (q (q (q (w 0x8724b9c437076a 0xd5a420c2a11082 0xa2c2ce49758842 0x10ca4bbc5b30b72) (w 0x11b44b349798156 0x91c0ce824492cf 0x116c0aa8496848b 0xc24367855e848f)) (q (w 0x10ba367c5d704aa 0x55c24b497b879e 0x134c2b885b292fb 0x18c435384fe92ff) (w 0x18042fc85fb0d86 0xa8432086450c8e 0x6bc2eb82c109aa 0x17e614082d689ff))) (q (q (w 0x16cc2db81d709ed 0x153c35184be8bf7 0x8cc27f46318bae 0x19061ed88b289ff) (w 0x144428b820911f9 0x1a8e396800e8c8b 0x180630086ef0b91 0xd3c000890f0cd5)) (q (w 0x92c12989108cd7 0x1fc424787fe8d4f 0x10cc21084968e5b 0x65e0cb800e9167) (w 0x1eba487c3ed06ad 0x1cda4c0c7b1091e 0x15aa4c1c735091e 0xeec24b49858932)))) (q (q (q (w 0x26262048432930f 0x262e23c839908b5 0x11644c6c4270ad1 0x11cc22c498f880e) (w 0x264e23885d09323 0x75e2d981d70b6d 0x22de14f88b70679 0x6524cac0650e21)) (q (w 0x80c42a45f18be2 0xb14164841f0766 0x4cc09a85c70b92 0x197430586ef0672) (w 0x4d64b7845c8267 0x183a1d9c2630add 0x214c2d6441f8de6 0x1bf2305c5730bb2))) (q (q (w 0x1764222885391a6 0xe141c6866a92df 0xc4c07d8132870b 0x133a099c5e302c2) (w 0x15a24cbc37f06f6 0x83c2e649998946 0x115402383aa9337 0x18440a7499d88b2)) (q (w 0xc4c19c499f853e 0x211c19c49a18bbe 0x5fc1fa48478bc6 0x268e1aa8353092e) (w 0x180622286010d19 0x1a3a4d2c51b0a05 0xf9c487441f883e 0xe2c07d84488d1f))))))) (q (q (q (q (q (q (w 0x269e07c814a921f 0x26a61ab84010751 0x14424d5c3690871 0x26be1cb89ad8a66) (w 0x15b24d8c2630ad5 0x13ac26549b38492 0x185c42249b5836e 0x26e637e85d8936f)) (q (w 0x1bc637886f30df9 0x26ee2e186fd8bb2 0x1712338c671069d 0xab421949bd8dde) (w 0x270630b814a937f 0x270e34986990e05 0x1b2c380c7010bb1 0x222644484ba938b))) (q (q (w 0x17224e3c5510b65 0x21f2378c5d90de2 0x17fc38249c983e2 0x27362ec82ed1397) (w 0x26824e7c371085d 0x19a432549d18cce 0x176414f87050c97 0x10bc01084328cd3)) (q (w 0xdac00d83d28043 0xc24174497192e2 0x275632582a293a7 0x16e24e7c021139d) (w 0x216c42749d7859e 0x27661de8356909f 0x12ea364c9c50d91 0x7442dc49c589aa)))) (q (q (q (w 0x15aa0e8c4ef0996 0x6dc26549db854a 0x19b41a749dd89de 0xdb61b684d08cdb) (w 0x217e264885f09a1 0x17324efc4e70b65 0xe644b449e18b06 0x278e2b885c692d3)) (q (w 0x15a2337c66f069d 0xa142cf49e58932 0x16ba4f3c5690ade 0x71427245af90b6) (w 0xd3a4f4c4bb0982 0x1a64349434f929a 0x1a66095845c8d27 0x1a324a6c9cb0bb1))) (q (q (w 0x11d42e6468d9086 0x144402483a89087 0x253417449cb8a26 0x27ae23f85cc929b) (w 0x214c22349ed8b12 0x11b442e48538bb2 0x27c645585cc93df 0x5324f9c369085d)) (q (w 0xaec19e49f580ce 0x19c46f814c93ef 0x12960c984a491bf 0x6ea136c19104d9) (w 0x64c25441bb831a 0x9ae0c8826a8953 0x9ba0f9c18f03e5 0x644134426f8322))))) (q (q (q (q (w 0x223e0c8888e84d3 0xd82271c4ad09c5 0xd0c1c943618682 0x7ae0c381ea8727) (w 0x1602272c4ad09c9 0x12c42bf45818962 0x97e0c4825e8aff 0x14aa12dc18904b5)) (q (w 0x12bc294452b895e 0xffe1a283fe8a53 0xd7a0dac1850369 0x62c24f435f8682) (w 0x12760c5849c893f 0x23d2250c18b0941 0x124442249f981a2 0x9760c4825c908b))) (q (q (w 0x244a4d1c4811345 0xd0c1c24913830e 0x237e24988de870b 0x2472c5df11c9) (w 0x17d400045f38be6 0x17ae2f580008beb 0x22f6c5ed0001 0x18640ca40018bde)) (q (w 0x186630d81948bdf 0x65230dc61d0329 0x18fc13f41958c3e 0x176638285d884ff) (w 0x181213fc6f304fd 0x1bac34d46058d96 0x187e37586228c3b 0x18a2311c6eb0c4d)))) (q (q (q (w 0x1bb42f546278dda 0x17b636f85ec8bd7 0x19b230cc6df0c31 0x1b0434e46298dbe) (w 0x636080008c7f 0x180a30dc6c10c35 0x1a5c33b46038d2e 0x19de34b86888cdb)) (q (w 0x19ba2f9c6970be5 0x196c2fa466f8d2e 0x6360c6800e8beb 0x3a0cdc19b001d) (w 0x63c00741938326 0x6460c8800e831f 0x3a0ccc199001d 0x1d9c007465b8f12))) (q (q (w 0x1a5e3ca800e8d13 0x3a34dc7a1001d 0x1d2c007469d8f3a 0x1b2e3d2800e8d83) (w 0x3a36fc799001d 0x1c0d1400f8e1e 0x2e00581a2800f 0x127a006c00d0345)) (q (w 0xd1c24e41a3868e 0x127e1a384a0893b 0x12720d1c4ab0345 0x12ac24f449d8956) (w 0x12862ef8880893f 0x19ea375c5e1106d 0x40c4e946ed91a6 0xaa6154888e8de7)))))) (q (q (q (q (q (w 0x16aa382c0a50865 0x1c0c8470f8666 0xc0c19c474b8016 0x136c26e88548ecf) (w 0x1e56428865c8f13 0x15323ccc6c90a99 0x10ca3cec33b10c6 0x107c0a647a1817e)) (q (w 0x20de2f9863c8f4b 0x11bc440c3b508a9 0x27ee1cd845a93a7 0xa7a4e9c40913a5) (w 0x10844c649fd8c96 0x15ac211856e931b 0x280646e814c93ff 0x280e2e8820f0a7d))) (q (q (w 0x100c4f94a0593d6 0x2826118854c940f 0x277a505c3110bed 0x18342e44a0d8b0a) (w 0xc14431833a8c1b 0x2846233890e941f 0x15324f2c3f713c9 0x8fc2a64a1391f2)) (q (w 0x285e2fa86a0942b 0x15b250cc7950679 0x28041e44a1b87ee 0x9244c24a0180ce) (w 0x1bc628d86f0930b 0x11623ccc51b0f31 0x287e0798a1d87ee 0x171a510c36f0871)))) (q (q (q (w 0xd741e54a239182 0xff41c2406380c6 0x289637e85c6870b 0x1802513c6670671) (w 0xce2300c51b0716 0x199c19f4a298f2a 0x1564223433f8dee 0x1742515c5c70de6)) (q (w 0x226c2e34a2d8846 0x226e2b984670626 0x145c517c2090a85 0x10da519c5111463) (w 0x5b419e4a35817e 0x14a433786bc946f 0x28e650b849c8d7b 0x215251dc39f08b5))) (q (q (w 0x173251ec5270a4a 0x28fe2c78a039406 0x28ca520c58f0b99 0xfdc2194a43873e) (w 0x119c0818a2a948b 0x291e431854e9457 0x291c19d4a49867a 0x3ec2338446948f)) (q (w 0x293614685d29497 0x17342e9828d0b35 0xd641fb842e949f 0x14aa529c44514a3) (w 0xf1a52ac50303f6 0xe2c4b74a5394a6 0x295e00a836092df 0x10ca52cc49b0a05))))) (q (q (q (q (w 0x122c1ab4a5b81a6 0x29762e9848b8912 0x111252fc4990ac1 0x17dc35f4a6187ee) (w 0x153c0e385aa94c7 0x146c2e14a6589c2 0x10bc053841094cf 0x29ae1b28a69886e)) (q (w 0x1322294c6bb0a51 0x29aa536c36509d2 0x12642ae4a6b86a6 0x29c61b284c894df) (w 0x10da539c0d7086d 0xdfc2a94a7586ca 0x29e6069843694ef 0xf1a53dc4030865))) (q (q (w 0x21ca52bc3c914ae 0x128c4f34a7d86de 0x2a06251851094ff 0x1624541c4030ad1) (w 0x2a1e1dc83aa950b 0xffa544c29704b5 0x2a2e2ae855b013a 0x2a3629783990a21)) (q (w 0xf2c1e380350725 0x28860708a208727 0x2a3e1d883ad0a05 0x1aba02ec05d0be9) (w 0x130c2174a918bee 0x2a561b2842e9527 0x7ca1a7c34f1515 0x15cc5334a97840e)))) (q (q (q (w 0x2a6608f896094cf 0x4ac54dc3a508b5 0x13441be84ca953b 0xbce17985d2953f) (w 0x128c54083b71395 0x2a8e1b784369543 0xd5a552c367086d 0xdec2174aa786ce)) (q (w 0x2aae124829e9553 0x1282556c65d0679 0x1be2557c23d0592 0xe0c5304ab1860a) (w 0x4ce233813294c3 0x28f4164823d066d 0x17242e3857d0af6 0x2ad629285489567))) (q (q (w 0x2ade1a9837b14d1 0x157a55cc0bf1489 0xe0c22d4abb87ee 0xef41aa8a4e957b) (w 0x2b061de8a4e957f 0xce2561c539149d 0x11dc1ab4937926e 0xf04517447b88f6)) (q (w 0x16d2517c5110a2e 0x3745514ac58ae2 0x2b2606e8436958f 0x6ea0eac1d50b71) (w 0x2b2e26584c90046 0x14bc2884acd83a2 0x2b462788356959f 0x145c29b804503e5)))))))) (q (q (q (q (q (q (q (w 0x13b45384ad38a22 0x2b560708aa294e3 0x277c56bc42712ed 0x13c44bb4ad989ce) (w 0x25d44e74adb86a6 0x14d447d85d295bb 0x2b7e299835691f7 0x1162570c3050671)) (q (w 0xc1419d411b8236 0x2b96211899c95c7 0x16d2573c2490565 0x26b2574c591059a) (w 0xc642e849ad8732 0x14cc1794aeb8b22 0xdfc4bb498b9316 0x1b4c2ad4aed86a6))) (q (q (w 0x19c3324aef8dfe 0x16cc26984be95e3 0x2bd616685b695e7 0x2bde29a83230ba5) (w 0x154a57cc58f0b65 0x75629684f303aa 0x153a57dc2050485 0x67c2ce4a0f941e)) (q (w 0x144a57ec5fb09ee 0x1b0c4974aff8932 0xe161fc83849603 0x15ba57ac58715e9) (w 0xbdc1344b03881e 0x2c1614080a9054a 0xd5a583c0c50295 0x14ec2e74b098776)))) (q (q (q (w 0x2c362518a709617 0x1322515c3091455 0x8240f94b0f86d2 0x2c4e2c985b69623) (w 0x2c561a9858f0bf5 0x160258bc42306ad 0x2c662ad856104ee 0xd5a51fca3f06ad)) (q (w 0x116a520c8bf1482 0x9342ae4b1b88f6 0x14cc52745798af2 0xd8c5344b1d86ae) (w 0xe5c5674b1f86a6 0x2c8620089f2959f 0x17da591c5730b8d 0x12f2592c237047a))) (q (q (w 0x9720d5c4dd0356 0x29142234b2784e6 0x25ae206896a9653 0x2cae20185850ad1) (w 0x2cb6207812908b9 0x10ca597c3d71249 0x12944c64b31881a 0x2cd614182689667)) (q (w 0x25d259bc52d14ed 0x18ec12d4b39876e 0x2cf6124856a9677 0xdb259fc2551279) (w 0x103c08d41b98372 0x10dc05389f28237 0x15c42af436d86d2 0x2b0e1aa8ac29683))))) (q (q (q (q (w 0x13bc5a1c2d50b71 0x2d1e1aa853e968b 0x211a5a4c11502b1 0x155458f4b4b8ae6) (w 0x195632a82ea969b 0x10245a7c363085d 0x2c764558b1c96a3 0x16ea5a9c5910b6d)) (q (w 0x10844e74b558b22 0x1ade34086b696af 0xbaa3d2c7a51421 0x40c2234b598bfe) (w 0x167c0d0854296b7 0x7c053818c96bb 0x2d861b5843696bf 0x2d8e2f7862303d5))) (q (q (w 0x145a5b2c2cb0f79 0xc4c3df4b678946 0x2dae18485c896d3 0x2db626f84e11479) (w 0x258a5b7c5250a99 0xe2c3d8486390c6 0xb14186833896e3 0x89c11585ee96e7)) (q (w 0x41c08585f296eb 0x121424083568217 0x255e244895696ef 0x2de6113822b0329) (w 0x12142418b690e99 0x2dee14185d096d3 0x2df622d80ab08a9 0x28c654084a31461)))) (q (q (q (w 0x2c0e3c1887d1605 0x23fa4f2c9e51349 0x12440a64b7f8206 0x102c4b64b8181f6) (w 0x27f605f89fc9707 0x16ca5c2c8bf08b1 0x2bf44bb4ad795ae 0x2e1e05f888695fb)) (q (w 0xa825c4c5190a99 0xad4486c55b121a 0x2e2e2d985b90ae2 0x2e362178b5f086d) (w 0x249e15089270981 0x152c25e82150a09 0x175c47c88570d6a 0x258c0f3886a971f))) (q (q (w 0x175c15d893c90d7 0x1b3e2b986ce927b 0x22da49ec3031279 0x22e419e48b78576) (w 0x2e4e05281909723 0x117422d84211611 0x2e5614282689613 0xce25cbc56f0ad2)) (q (w 0xc0c15d88b99172 0x10242b74b998bae 0x15a4142856e9737 0x7e44884b9d8812) (w 0x2e74134856e973f 0x175c45b4ba18812 0x8fc4318ae2916f 0x175c49088b890c7)))))) (q (q (q (q (q (w 0x2e8e15d8b909173 0x132426881d30375 0x2e961b484368377 0x25412a8a17093d) (w 0x13040f381e50022 0x87411082a1053a 0x197442688b51072 0x285e0d785d7067a)) (q (w 0xcea5ccc1691731 0x21225d3c30302d6 0x5b450b4ba982da 0x142250bc2bb045e) (w 0xdfc2dc4bab8932 0x2ebe1e08542975b 0x2c4628b8b110a21 0x13425d8c0d90d45))) (q (q (w 0xdec5844bb386d2 0xd5a5dbc3d3176b 0x6944cb4bb986ca 0x2ef61b481ba9777) (w 0x24425dfc39f0a2d 0x156a5e0c1b10352 0x19442af4bc38936 0x2f1e31185ee978b)) (q (w 0x8725e4c6d10abd 0x95414e4bcb8c6e 0x27de11889f6979b 0x2442317c62f0439) (w 0x1e1a5e7c3470956 0xdf421b4bd1860a 0x2f5610a82e697a7 0x2f5e2b081af0939)))) (q (q (q (w 0xb5a5ecc0690441 0x2f6e2db81d7050e 0x2f7610482110095 0x2c425efcbd30b71) (w 0x79c48e43d187a2 0x2f861178ae2923b 0x1c7c40c891d1049 0x28b45c2491d8f9a)) (q (w 0x132a5f1c35308ea 0x15cc4004be589ce 0x95449e4be78ffa 0x2fae24d87f897d3) (w 0x173a5f6c49b0ab9 0xa043a58535063a 0x2b42db81d7111e 0x2fbe2c1856b0ad2))) (q (q (w 0xee628983b90a2d 0x2fc603480770e15 0x2fc43b780650e29 0x2fce03b88f697e3) (w 0x25925fac2310cc9 0x10242b44bf78732 0x1dbc07c875297f3 0x3e43ae4bfb8f86)) (q (w 0x144a5fec7cd0ef2 0x2cac1ab4bff8a62 0x223c0f683b91803 0x75c2db82810e96) (w 0xa062b58569015a 0x177c447c5e51049 0x16cc1bf82809807 0x251e4a385d88503))))) (q (q (q (q (w 0x1c34d4c05860a 0x1c3c34c078016 0x1042604c00d0016 0x30362278c0b8842) (w 0x303e003800b0d11 0x303a33cc6790791 0xcfc4ad4c0f801a 0xcfe189816b08ce)) (q (w 0x15062a983bd0a81 0x132a608c4a309a1 0x252c2cd4c138946 0x305629a85129297) (w 0x13e22ccc94b0b31 0x14b42a9494b8a62 0x17dc35081a2982f 0x30661c583c68347))) (q (q (w 0xeae22e81350755 0x1fba202c40506ad 0x15cc40d495192a2 0x1c942b987209837) (w 0x125c4c3848c983b 0x30862c185ce983f 0x14fa611c49b0f69 0x15c450d4c258782)) (q (w 0xd441a9848c9437 0x1dda614c497184f 0x30942e84c2b8a36 0x840714c258b9e) (w 0xfbc1ab4c2d8866 0x17742a44c2f87d2 0xe9408f845a9863 0x30d626a854a9867)))) (q (q (q (w 0x2545444c378462 0xd4c3474a8984e6 0x14b452689389873 0x30ee45585d2949b) (w 0x154a61ec4e70aa5 0x1ddc5ff894b1526 0x163c46a891b03ce 0x22ac34785cd0846)) (q (w 0xbf40ce8bf1045e 0xc743b5820b040e 0xc8c3a3870b02d6 0x252e29d83ed1876) (w 0xe2c38186810791 0xf844a54a93891e 0x30fe023812c9297 0x22aa4a5c3f31295))) (q (q (w 0x16442d94c4189e2 0x311618f81829887 0x75c623c58f0d1d 0x312e2c781d69893) (w 0x164414388ab0ba1 0x14b42e74c4d89e2 0x310c62685b6989f 0x310e6248c0f0b22)) (q (w 0x1dc2624c5910b99 0xe2c2244c4d8716 0x314e1f8835698a3 0xdc262ac12108b1) (w 0x315e2088a69000a 0xa042b582a50b6d 0x276c14042a58a16 0x11e42e6450b8946))))))) (q (q (q (q (q (q (w 0x31660f3850493b7 0x2c4262dc15b092d 0x6de0db82690012 0x15bc2c389c9181e) (w 0x50262ec4a30ad2 0x132a62fc74705fa 0x272460784eb036e 0x2a0428b8a310412)) (q (w 0x2b438241b78946 0x318e1b7868898c3 0x1a22632c04918c2 0x15bc633c36f081a) (w 0x3196251804918ca 0xe94203870518c5 0xee41b2835713fe 0x317a631c4a318ca))) (q (q (w 0x1bbc2e185c508ce 0x15c421485db10a2 0x100c54285690efe 0xea4247803d008e) (w 0xd5c4c68c630ee2 0x144c1dc851906ca 0xda43b784a318ca 0x16340db403d8efa)) (q (w 0x27fc2018a850ad2 0x27640dbc4a306aa 0x317e01e8a810006 0x319c0db8adf13cd) (w 0xf454084a306de 0x317201ec36518be 0x303c27784cb0046 0xf42518a810412)))) (q (q (q (w 0x16141ab83b9076a 0xd94251803d0b0e 0x319c2b441b798ce 0x145a0dbc4a3036e) (w 0x6dc0f78513054a 0x16e2152c4a3007a 0xd5c2768a9f054e 0x7bc1dc82a50b0a)) (q (w 0x6dc13089dd181e 0x2b32152c4a3007a 0x27241dc835709da 0x128c2c2858704d2) (w 0xf40db80090006 0x128c1528281054a 0xee45dc42a5807a 0x128c15289ff054f))) (q (q (w 0x7bc0e88c0e9393 0xa942b585871392 0xf6251803d036e 0x6de29784e906ad) (w 0x6dc27d83511461 0x15ac4ff85870b16 0x2a040dd8c0f04c2 0x74c001804903de)) (q (w 0xf442584a309a2 0xf425184d1171a 0xa961bf84fa84c3 0xf442584d103a6) (w 0x13b4600458b8946 0xee401e884b0b16 0x2a0a2c5c4a304c2 0x2ffc0db8c0f0b1a))))) (q (q (q (q (w 0x212c26881d30b16 0x128c1308513007a 0x6de2768356807b 0xca2130c2b1086d) (w 0x1c02193c3270342 0x9b2194c49b10b2 0x9b61428565015a 0x162e1a9835507e9)) (q (w 0xe2c40f458d92ee 0x10bc1be89ce90b3 0x27761f98bf09393 0xab45ca4a8387c2) (w 0x100c2198569014a 0xf43bd4acd93fe 0x2e56279854095bf 0x16e2583c15d160d))) (q (q (w 0x1daa600c42f06fa 0x153262ec32b065e 0x14cc2e94c5f928a 0x31960ee851498c7) (w 0x1452633c473092d 0x1eba634c3b5077a 0x16541ab4c6b80ee 0x30360558c0c98db)) (q (w 0x2b8a421c5891085 0x17744b14ae38bbe 0x1d2e006874a92c7 0x256a591c5db1645) (w 0x123c487495b8bba 0x292e2488a4a921f 0x28424fac49313e9 0x124443a4a11891e)))) (q (q (q (w 0x2dce2ed8b7290eb 0x30da5e7c18b179d 0x17944314c378bc2 0x2fa60b48be890c7) (w 0x2e5249ec1691279 0x17844274b95833a 0x182e2ed860a909f 0x280244dc5db1135)) (q (w 0x17845324a018926 0x24162ef890494cb 0x28f2507c5dd141d 0x12b45b64a3d895e) (w 0x2dbe2ee8b6e96db 0x1e225e0c1851781 0x179419f4789895a 0x2140018086867f))) (q (q (w 0x21e2ee8ab4810b 0x2f82533c5e114cd 0x17944fb4ab58bbe 0x25be247896e93ef) (w 0x3012558c5df1561 0x8fc19f4be18bbe 0x262e23c898a867f 0x1be2435c5dd10d5)) (q (w 0x167c2b54c058606 0x140964c6f93fe 0xc4c4824c718006 0x12f263ac7d318e7) (w 0xe7c5db4c778936 0x147c28e885498f3 0x31f61da83a898f7 0x13ea2a0c4d30a81)))))) (q (q (q (q (q (w 0x20aa63fc4cb153e 0x7ca640c81709aa 0x7ce28985110092 0x150a641c0d70e51) (w 0x209a642c5130772 0x2072643c81309aa 0x1b2a644c80f09aa 0x322e003800b001a)) (q (w 0x10ca646c38b0a11 0x28c0714c8f8846 0x14ec2cc8b0a9923 0x2c00681929927) (w 0x340c64c95800e 0x1676211859c992f 0x326641285731041 0x1ef232cc61b0cb1))) (q (q (w 0x109c57e4c9b8ae6 0x327e26a85aa993b 0x116a650c4090041 0xe9434c4ca38242) (w 0x256c2f489628d33 0x329647c89628bd3 0x153a653c5990b9d 0x2d1c2cd4ca989a6)) (q (w 0x16da5a3cc25194e 0x8cc3854cab8b1e 0x32be1c1845c995b 0x32c62ed86fd1645) (w 0x1bbc2238a1b0b8d 0x286e38188510d26 0x1dda659c4010d1d 0x32d63bd803d807a)))) (q (q (q (w 0x258265bc255053d 0x27ca65cc0450092 0x2f0a65dc6410842 0x175c5c84cbd8ae2) (w 0xc4c11f8a469723 0x1354523c5d702d6 0x1d142fd87270e86 0x1cfc21384810e0e)) (q (w 0xf8432083e31156 0x32fe65d873b07b6 0x1cc41fb86cf0e85 0xcb4217858d0e5e) (w 0x30bc4168741065e 0x117c1bd837f07da 0x11cc39384930e52 0x1cd4237846d06ae))) (q (q (w 0x32fc4c184710e8a 0x2ec606e8bb08d9f 0x1c005800d0d45 0x266e4cd85d0997f) (w 0x3cc1fb8bc505d9 0x21d25e2c45b08aa 0x63a660c0670c2e 0x1e32661c00d000e)) (q (w 0x3316006800b000e 0x331e3f481af0f5d 0x1d52664c4f30b71 0x53443a8ccb81f2) (w 0x333e2738aca999b 0x194a562c4d31589 0x434665465383ce 0x334645584969997))))) (q (q (q (q (w 0x334e1ab84210041 0x33563d581e70f6d 0x335e081810d0e8d 0x336624784910edd) (w 0x336e0d780c50e75 0x21d266ec8d3121d 0x3a437c21f10de 0x1c34b4cdf8016)) (q (w 0x301a670c00b001a 0x17f45c04c07801a 0x21be032886e8bfb 0x20525e5cbcb0bb1) (w 0x20b2671c7bd035e 0xdec4164ce586fa 0x6441d089c899cf 0x20b42b684c3014a))) (q (q (w 0xd5c213898d1942 0x4d44c4896119ca 0x1c02672c40908b2 0xcc5cf4ce98bba) (w 0x2c1a675c221043a 0x2e4c2194ced81f2 0x8c449a8c3699df 0x12f42b88984926b)) (q (w 0x225c35285ab10fe 0x7b460a49858dca 0x33c6118833a982b 0x33ce15d81630671) (w 0x2fd267ac27b0329 0x1943324cf782c2 0x6bc4074cf9845e 0x33ee11088770f6e)))) (q (q (q (w 0x223e250888f066d 0x33f62f285e31045 0x331250cc2bd1431 0x15b267fc2d305aa) (w 0x1954224426384c6 0x340622f813e8cab 0x282a437c1e710dd 0x2c9436e4a0b861a)) (q (w 0x341601981ea9a07 0x9ee13d8d030afd 0x15fe10e8d050441 0x68e2b9857d0345) (w 0x87410f80130369 0x28ee0908a3a9a07 0x34162d585c10a95 0x187e2f7861f1a05))) (q (q (w 0x11062208417129d 0xa724a7c6b50a09 0x1bec1a74d038c96 0x341e08485e6869f) (w 0x14a22dac4e70b69 0x2d642ec45298c32 0x2d661ff85608c33 0x342629783990a29)) (q (w 0x125c685c481185d 0x172428084489a1b 0x3446506868e9a1f 0x305a689c0cb0bcd) (w 0x107c4874c1789d6 0x345e53b88be9a2b 0x12722c0c4190b01 0x15c455d4d198d42))))))))) (q (q (q (q (q (q (q (q (w 0x346e2c185d09577 0x139230bc61713e9 0x347625e84c106ee 0xd5c68fc4ed0b71) (w 0x88c0a482a29a43 0x341e0828d069a47 0x3246894d258bde 0x251e0f389469a27)) (q (w 0x349e05f82b5053d 0x2f62458c0bf1161 0x187424e4bd9835e 0x16042b04d298bde) (w 0x1b7424e85818aba 0x34ae2f785f70c3a 0x1572696c4a317dd 0x1a7c0ca849d0aee))) (q (q (w 0x1c403585f29a5f 0x34ce0ef821c9a63 0x153269ac5890ba1 0x652100c1fd0402) (w 0x121c24b4d379a62 0x1040228bb69a73 0xfac6294d3b8a2e 0x314e0f382e687d7)) (q (w 0xbac1738099164d 0xa2c14385ce964f 0x2c9e59383389a7b 0x14aa531ca630a55) (w 0x1afc2954d3f875e 0x1b742c04d41875e 0xfc452e4d4384b2 0x35163578d1c94bb)))) (q (q (q (w 0x8c45584d478bee 0x352e03b88749a93 0x2de24bfc97f0b89 0x1c3c61a4d4d9a62) (w 0x125a387c5e309aa 0x32943314d4f8302 0x1d7c2b98762994b 0x354e15e874c9aa3)) (q (w 0x24b241bc83704bd 0xd642674d55845e 0x17b430481129aaf 0x62404c88368227) (w 0x20de11d833c8c13 0x145218ac6590629 0xc4c3a945378a6e 0x356615b85ee8cb3))) (q (q (w 0xa02511c5711445 0x16e2140c5650ace 0x82c61e44f589ea 0x7b429b4d5b841e) (w 0x3576038810a8a6f 0x1cba635cc6b0ed1 0x355a5b2c92116ca 0x1dc0a74d57834a)) (q (w 0x358611886f89abf 0x16da661c00b1985 0x153a6b1c59105a6 0x6bc45e46c98d92) (w 0x208c296881c917b 0x8bc034891a9acb 0x1c8c15e87109acf 0xcec19c822f1ad3))))) (q (q (q (q (w 0x1242868a869ad7 0x9061208c168a1b 0x27e04f84290179 0x10a63ae83131049) (w 0x2a1e3ae80fb0ff5 0x1d4a6b6c2491299 0x21d26b7c7e50206 0x2ac430c88c3042e)) (q (w 0x35c608683050e06 0x28a26b9c2e5043d 0x35d63be8769057a 0x2e026bbc4e70b71) (w 0x21b42144d799186 0x3466f4d7b8672 0xa143a54cdf800e 0x1d84189882a9afb))) (q (q (w 0xc002812e9aff 0x84e17e8212825f 0x21ba6c0c10d0f55 0x248c40e486f845e) (w 0x33630380cc9247 0x3b2303c3030e11 0x8c450c40ed816a 0x177c6b84d838bc6)) (q (w 0x35862f28d609ae3 0x11126c2c2551299 0x1264260468d8d1a 0x11241c284469b0f) (w 0xb4c2c385b6870b 0x362e01985f29b13 0x36363f5851b0fd9 0x1fc26a9cd530ec1)))) (q (q (q (w 0x30226c7c7af057a 0x174a604c3230642 0x3434e4d9188fa 0x2152006c00b000e) (w 0x364e3fa878f0fae 0x1e6c40387dd10a9 0x365637b85c690ab 0x365e08781110be5)) (q (w 0x28026ccc1af18ed 0x1f42500c38b01f6 0x366e3e487cd193e 0x1ffa656ccad0ef1) (w 0x2074415876116fe 0x79c40c4d9d8fa2 0x21ac38f4d9f8f9a 0x3686389871d0e4a))) (q (q (w 0x368e3e988750efd 0x36963e180770ed5 0x1dac3bf886b0ef1 0x369e1d2819690d7) (w 0x2e026d4c2cd16a5 0x1d8c3f98dab80ee 0x1f9403487169b5b 0x36bc11982209b5f)) (q (w 0x1fca6d7c7fb0e2e 0x36342e44db19b1a 0xe7c5884db38fe6 0x36de3a588c89b6b) (w 0x2fee5f98bfb1381 0x20026dcc52d03e5 0x131c21c4da39b46 0x1f4c08688008873)))))) (q (q (q (q (q (w 0x13e0278140898f 0x19438b810d0e25 0x64a6ddc14f0296 0x207a6dec0db01c2) (w 0x2c3a6dfc7d303ce 0x108c53442a5854a 0x325a6e0c36913e6 0x1f9264bc00b000e)) (q (w 0x52c03b8da5021a 0x13542d74dc3829e 0x166c29e8ae48b5f 0x166a29ec5d10ba6) (w 0x2b54365459b991e 0x1d3c07d87c495cb 0x2a661d28a98991f 0x1b22011c0230379))) (q (q (w 0x146c60d41bd89aa 0x306e28d89ba8d93 0x87a6e2c18f0a2d 0x256c3fd488d911a) (w 0x1c8c03487f09b8f 0x27e147809e9b93 0x3022147c0d31761 0x123c60c4bb1863e)) (q (w 0x24be2f2892e9813 0x30d2436c5e510d9 0x11fc5024c198bc2 0x30d60d08c92940b) (w 0x68a35ec4af0d79 0x12bc29441a38316 0x11061a284408a53 0x33e2649c17b1a19)))) (q (q (q (w 0x57c5004cf982ca 0x298e2578a629403 0x1a9a49ac5e51269 0x124c5f946a78312) (w 0x185e249861697e7 0x3142559c5e51565 0x16245024c51891e 0x68e25881a2940b)) (q (w 0x28626aac5e31aa9 0x17743cc4a198bc6 0xe1624783848f33 0x330a660c48f1981) (w 0x2b0c6364dcb8412 0x1d8a6e6c8bf0ba2 0x57c5c04dcf8206 0x1de40ae875c9ba3))) (q (q (w 0x1d6408187f682bb 0x2cee0008b3a9ba7 0x28d20aec15d0e7d 0x19d41af4a3586b2) (w 0x30c651e8c309bab 0x2c3c5d981d30549 0x1ddc656886a854b 0x3e4174486b97e2)) (q (w 0x375e44383f4961f 0xd5a459c8b3185d 0x261c5dc4a95952a 0x21e43bb4dd9886e) (w 0x335c665877090f3 0x3776058827e9bb7 0x231a6efc18f1909 0x8c410e4de181b6))))) (q (q (q (q (w 0x3796213856c9bc7 0x2c6a6f3c32f0ef1 0x18bc19d4de9823e 0x37ae05189788c5f) (w 0x320e05f89c11905 0x4ea6f6c4030ad9 0x11f422c413b82f6 0xdc644383709bdf)) (q (w 0x362e0ca80111b15 0x2fc38186931651 0x1bb46044b299382 0x1e563ca82da8ddb) (w 0x37c60c4818b0ac1 0x30d241bc2c9106d 0x37ce6dc8931040e 0x37d649882071b71))) (q (q (w 0x2dea2e5c5cb1a2d 0xe7c6e24285850a 0x345e143832496f7 0x26226e2c0bf118d) (w 0x25fc5c74df781b6 0xcec32f86631182 0x8c42eb83130a36 0x2bf41de8c3a92ff)) (q (w 0x31c26fcc68f06ae 0x37e409b832b065e 0x113c2008367092e 0x3842198ca1086e) (w 0xcbc097444f95aa 0x2592097c44f0656 0x10041b38357076a 0x4bc0708433086e)))) (q (q (q (w 0x1dc424987e4825f 0x2596197844f99b2 0x4bc070843706d6 0x33660708b60825f) (w 0x10041b38c2f07e9 0x336455f899d086e 0x3284070812f08e2 0x10dc2008aa6825f)) (q (w 0x124c3f44aa78042 0x218c3f94dfb8eea 0x24746d087eb0f86 0x21ac5f889590926) (w 0xd544c3815b185e 0x3840978cd9154e 0x1de424987ec825f 0xcbc195812e90d7))) (q (q (w 0x1ca42498734825f 0x3841f38aa6923b 0x25a4553412f825e 0xe645694da18812) (w 0x36842538aa717ee 0x2b5419580e1025e 0x1fdc2488774825f 0x2004248877e95a7)) (q (w 0x4bc5b0844e9b43 0x123c3f4412f81c2 0xcbc0974dfd8fee 0x1fec24787ec825f) (w 0x380624787169bff 0x2f9e4a8848f17cd 0x1d3a629c8e318a5 0xab42b74c7598ea))))))) (q (q (q (q (q (q (w 0x380e20484330812 0x381634484930f19 0x381e3bf84930fe5 0x382663a88e31209) (w 0x14542b68c0116b9 0x11b41ab82ad0556 0xe9465c845508e2 0x25a44b584330326)) (q (w 0x4bc2048e03094a 0x1a24248879096bb 0x1fec24887788f23 0x37b62c48dec9c07) (w 0x1ca2705c4030c81 0x2922706c7370922 0x23ac707c4d50596 0x56c32082310b0a))) (q (q (w 0x382c15684970ada 0x380c2278ad30bae 0x2d7406f80d71c1a 0x15b421386409c23) (w 0x113c7088e0b055a 0x383a708cb5d01be 0x16142fd4e0f8bae 0x385624887c49c27)) (q (w 0x384470bca7b0c81 0x212430387129c23 0x38444b246078672 0x8c4707496596ba) (w 0x1a5c06b86a302c6 0x2d7609786cb0d3a 0x1744453817d0649 0xacc2cd832b05ba)))) (q (q (q (w 0x634344896516ba 0x65c0cc81910336 0xb760978e0508e2 0xb745aecb150c81) (w 0xb766f0812f1c0a 0x10164ae84050865 0x1e4422780db07aa 0xb7609782dd1c23)) (q (w 0x1bec4e28a511785 0x294624d86ef1072 0x29442e2832b17a1 0x1ea428d85d70ae6) (w 0x2f4609786df0d3a 0x10044bdc97b08a9 0x56c4bf4e198c82 0x386423986c112a6))) (q (q (w 0x1ea424d8bd10d96 0x1a5c34e86df1c0a 0xb744b2812f0d36 0x12443bb42dd9bc2) (w 0x4bc708469b8ff2 0x2dec70242dd85ba 0x2594253812f1bc2 0xcac58846df85ba)) (q (w 0x25fe248871692a7 0x36c202839712a5 0xb7436f844f0f22 0xb764b284a7025e) (w 0x23841cbc4010c81 0x14f23c8c4710dbf 0x293c29f81a1041e 0x14f6238899d0802))))) (q (q (q (q (w 0x13a29fc471157e 0x2ec005811f0646 0x2457489d70306 0x116c08f8182809f) (w 0x13c1bf8a3f0736 0x14fc58a8497185e 0xb743c8847101ae 0x2b0429e40bb92ca)) (q (w 0x2ec1b884368a7b 0x2ee16e812f0f22 0x299a29fc6df05b9 0x22a429f46df94a2) (w 0x1e461cd84548a7f 0x126c4a9c4930fdd 0x1b0c35889a511e6 0x23ce2eb851b0a92))) (q (q (w 0x29463bb84930fd5 0x2f0a4a9c9530ef5 0x115437d8abf87ee 0x23cc2a483830d86) (w 0x146c2eb84d50ae6 0x273a479c95314a2 0x2bb457e8ac18802 0x21ac6fd88f311de)) (q (w 0x259405d88f39c0e 0x15cc36f4ae98a7e 0x1b5465e85b68dbf 0x126c4358b8f0556) (w 0x37ec528896512a6 0x134c4e48bd307ee 0x11bc1ab851b15ae 0x117c36f88ef08da)))) (q (q (q (w 0x29444b2895315d2 0x37ec43580bb1c0e 0x24a422d40bb8a7e 0x259425384710a7f) (w 0x1b5616e80bb074a 0x25941d284a70a7d 0x382229fc2dd0176 0x28bc29f4ae98596)) (q (w 0x129c05d83a50daa 0x28b205dc2dd12ca 0x35c19d843305fa 0x383c3668e0d0cce) (w 0x56c32082310dd6 0x380c56985d7114e 0x22ac05d88eb089e 0x259405d844f163e))) (q (q (w 0x1d5424887468a7f 0xcec706831302fa 0x1b3433382311c1e 0x175c24b815b0a92) (w 0x307236ac51b09aa 0xb2c70785ab02da 0x3aa516c4d50bae 0x8fc60e4b7b884a)) (q (w 0x175c1658a2d0b56 0x1b544754a2d89aa 0x380c29f8da115a6 0x1dea36ac0bb0d36) (w 0x1b7a5c7c7fd0922 0x14fc36a8da108be 0x2e3c7018ad311d6 0x14fe05d869b12ca)))))) (q (q (q (q (q (w 0x222426982ab0b71 0x108c219842f06b2 0x2d746d08afd0a36 0x1a6c24d853f0bf6) (w 0x2c7c7018ad30bae 0x259405d8b8f089e 0x10cc13685d08a7f 0xcec06b82b305fa)) (q (w 0xad43338e0d034a 0x24d43668e0f0c62 0x56c375823109aa 0x22ac58a88a711d6) (w 0x14640f883590a86 0xf4c1ea864117ba 0x10449485110a2e 0x380c58f853f0746))) (q (q (w 0xb7405d8ad3089e 0x1064b284a70bae 0x380c119897f1959 0xb7657683f48177) (w 0x10229fc5d70c0d 0x385462e4041865e 0xf8402046078656 0x1b5609289fa8c63)) (q (w 0x116a375c313108d 0x1f121cdc39b0256 0x1fca49ac7c3091e 0x1a3a4b2c801091e) (w 0x18c4227897f9582 0x106197804107da 0x2eca318c2310441 0xda41b68b8d0326)))) (q (q (q (w 0x3814205894093f7 0x124c3b549418736 0x1e444ce4b8d8f86 0x2f4670087148f23) (w 0x2f763a9848f0ea9 0xd9465ec261099d 0x124c38544e989d2 0xe9422a4e018e2a)) (q (w 0x37847028e09933a 0x113c1ab846d0802 0x4bc1f083ed07ce 0x116c02285149c1b) (w 0x15345288519074a 0x198c70288f912c6 0x175c0ad8ae31bc2 0xcac5c6844f025e))) (q (q (w 0x125c706886b0462 0xbf43618c5e9c23 0x21dc48d884d18bf 0x79c2008c2f17e2) (w 0x113c2eb8a510f22 0x35c6eb4e158462 0x30bc28a8183077a 0x116c2008045023e)) (q (w 0x381470a83a508aa 0x4bc227815b1bc2 0xcac5c68e0d10d6 0x4be24b8e111c0e) (w 0x32f61b2837f1979 0x4bc237846d06ae 0x1902097c041089e 0x283a590c0411642))))) (q (q (q (q (w 0x8c40ad84cf09a6 0x10dc24b86070562 0xda45908e031b42 0xac609780411c1a) (w 0xdb44f988a91815 0x4ba303c12f0082 0xbf43ce4a0f9642 0x17342e882310a32)) (q (w 0x380c4538dc102b6 0x383402085d7141e 0xac630382b1025e 0x104303ca070c81) (w 0x10619782b1025e 0x1043b484930f5d 0xac62eb8b3e825f 0x1712249c4d31291))) (q (q (w 0x217a3cec5d71206 0x217e1a8894106de 0x2942440c8811339 0x3804347886b10c6) (w 0x56c4408401185e 0x157c32889429207 0x174c079857105fa 0xed41de845b13b6)) (q (w 0x194612a8a7106ae 0x116c17e80f31285 0x276e1a883b51bf2 0x2eb405f82b5196d) (w 0x17fc4ed8357110e 0x126c2b086d70c96 0x381c29e86511bf6 0x254c12a84971206)))) (q (q (q (w 0xfdc2548a51025e 0x194644084010d1e 0xd5c1b2837f0991 0x134242fc68f10be) (w 0x2504551836f003e 0x16f4479885f05ba 0x1004617868f0952 0x217e3288b8d1102)) (q (w 0xed41de82f308b5 0x3ba179ca7106ae 0x1c06a82d50052 0xc7c18e809f0306) (w 0x25046fc85fb08b6 0x30bc3478351076a 0x2122003caeb092e 0x15c45e186d70cce))) (q (q (w 0xdfc5d685b3056a 0xbcc6fd800706ae 0x381c24b853d02b6 0x254c3288b8d10be) (w 0x21ac1fb84a914a2 0x10046178e010d1e 0x28c70240079102 0x10cc014c4591c12)) (q (w 0xf9c34784010042 0x10cc4b4802885e7 0x31945e240298042 0x4ba328c3b5077a) (w 0x2fc14f485f857a 0x1b5c4fe888691e7 0x954328891f06ae 0xbe428a49038ae6)))))))) (q (q (q (q (q (q (q (w 0x25061da83bd17ee 0x6bc2d586e51125 0x37ec5f8823309aa 0xdfc1bd8b5f099e) (w 0x38144a08357154e 0x217c4818b8d153a 0x254c2eb88ef0ae6 0xfdc179886b025e)) (q (w 0x10046178e010816 0x22da449c0070052 0x2fc12a891d047e 0x4b45518b8d02fa) (w 0x1454022818f05f2 0xed41de8bf715fa 0x380444982dd15da 0xa42058401185e))) (q (q (w 0x125c0ad82f310d6 0x16f4003812f12a6 0x15dc0c58d289127 0x72411c84ad09aa) (w 0x15342a4855f0ac2 0x191c32188f90da2 0x146444380bf196e 0x23bc5278b1d10be)) (q (w 0x30bc70084fd0bae 0x8e64a9812f04aa 0x190e1de89330ca1 0xad465b85711255) (w 0xdfc5d680bf0b66 0x8e43218357110e 0x21ac097895304aa 0xa420083f705e6)))) (q (q (q (w 0x8e600388931c0e 0x37ec11981af1745 0x2d7c06a84cf123a 0x2a9c1bf837b017e) (w 0x2a744c58e0506ae 0x30bc7008239171a 0x56c435840b0802 0x381c24b82f30052)) (q (w 0x4bc2eb80071126 0x8e6347853c800f 0x199c37289370b55 0xbce2eb86cd0d8e) (w 0x1ee43978e0f0f69 0x25ec003453d8082 0x2922003c007072e 0x12443d84397847e))) (q (q (w 0x24b2321c0410ed2 0x56c32185d70462 0x1b5c33384970c8f 0x27cc24c83f70ab6) (w 0x113c4758b8f054a 0x190a328c0071c06 0x2ec2a746d7857a 0x1b5c2d586e911f2)) (q (w 0x194456984d50bae 0x2e3c6d0857307c6 0x113c1f08e0311d6 0x124438540bb800e) (w 0x3a407144918e2e 0x2ecc21b85b7003e 0x1041b48dc106da 0x6bc4934651889e))))) (q (q (q (q (w 0x222426985b9056a 0x10cc21780bf06b2 0x2b4c2fd849b0846 0x1a6c254851b0ca2) (w 0x36843218b8f0bae 0x113c3208e0315da 0x134c4ac8a488dd3 0x37042db85b3056a)) (q (w 0x113c701815b0bae 0x10bc1e7864490bf 0x217c25385fb0846 0xf841f186410dd2) (w 0x113c05d8aed092e 0x20d44e240bb800e 0x108c2d586e11072 0x19042eb8a030ae2))) (q (q (w 0x126c05d83d50dae 0x2b4c26a8b8f0d36 0x380c47584a9054a 0x1916003844f07c2) (w 0x229c322865116b9 0x2ec22784a907c2 0x23e45044645800e 0x173428c86470cc6)) (q (w 0xf8470185d71b82 0x23ac22780bb114e 0xbcc2a44647800e 0x56c2eb85110a32) (w 0x135425388a70dae 0x380c475864715a6 0x113c05d864507c2 0x289c36642f3800e)))) (q (q (q (w 0x174428c82fd0a92 0x175c21784230b9a 0x135417983cf02b6 0x23ac36b864715a6) (w 0x229c1f08e030c82 0xbce003844f0176 0x229c179885f16b9 0x113c05d83e107c6)) (q (w 0x25ec4404007800e 0xbce00380bb8812 0xf841ea8a050c81 0x102442e80288c8b) (w 0x23aa014c2f3000e 0x100c4f98e130dae 0x113c1f083db0c82 0x1242179c029000e))) (q (q (w 0x1246014844f07c6 0x175c24b815b072d 0x23ac26a82f30922 0x100c4f98ad31c26) (w 0xf841ed86411c06 0x1e0038029089e 0x1b9415084930b55 0x2fc37b86f50c96)) (q (w 0xd94435843714ce 0x1c22f85d71872 0x381c2b98a51025e 0xbce2538a2e8053) (w 0xa2248cb5106ad 0x2432014c9530952 0x133c51781a50932 0xfdc09780070052)))))) (q (q (q (q (q (w 0x254c7038573085e 0x1b7c5178a508053 0xaf40148dfb094e 0x10bc05f88ef089a) (w 0x254c22f888715da 0x21ac2388e07025e 0xd5c1bd837f0d1e 0x22a4003846d08de)) (q (w 0x339c1ab4029800e 0x1c236846f0052 0xa41f0844e8053 0xa9436f8ad2825f) (w 0x1a6c254812f1c06 0x36845c788eb08be 0x1c2278b1f1156 0xf3c17944938052))) (q (q (w 0x1904210842f13e6 0x2c7c4558493025e 0x4be014844f000e 0x2cca249c5d70dc5) (w 0x191e320840313e6 0xa4097844f000e 0x279c59c8a2e8ca3 0x6bc151469b931a)) (q (w 0x9244e286a90c96 0x10bc2b68ad306b2 0x109c05f84990946 0x229c701869b0806) (w 0xf841ed86411c2e 0x23ac0978651092a 0xa4321844f000e 0x190e64e85fa825f)))) (q (q (q (w 0x108421389f30bf5 0xf841ed86410ca3 0x1c014844f025e 0x116c014c155000f) (w 0x1c4443187aa825f 0x113e3dc87bf0f6e 0x56c64c8429108d 0x383a354c00702e6)) (q (w 0x1c4439786d7847e 0x1043dc87bd0f6a 0x1c0bc815b0dbf 0x1d6449d87c88dc7) (w 0x1c0b9815b1026 0x25945f386ea8dd3 0x1bd60d7887e8dd7 0x1f4a41ac5d70a99))) (q (q (w 0x1c4718313065a 0x198c11f8a129073 0x175c4238339183a 0x217e0b5870690bb) (w 0x1c9a375c1690dd5 0x1fe2435c70902da 0x363428d8889891e 0x22243f548939bfe)) (q (w 0x211c364885c9113 0x1c0bc815b0626 0x15342bb8c7a908f 0x138426f85ad0aea) (w 0x198c52486e511f2 0x1c9411f8ba90cc2 0x207c3d387e3101a 0x175c35488471052))))) (q (q (q (q (w 0x15d6003817902b6 0x146c24e8a8b1035 0x18543ce861d0d0a 0x1aa625685a309aa) (w 0x175c2d586c90a91 0x1aa63ed86a88d93 0x2ea2475c24d10fd 0x1d6c477c23f194a)) (q (w 0x1d743b187090e4e 0x24760a98458921b 0x1e742d1892f1839 0x1c0bc815b10ba) (w 0x247648e843290bb 0x128c59e4927800e 0x2c46fe859f04fe 0x16ac5b684d504e2))) (q (q (w 0x11a42df87d70f1e 0x259439685d708ce 0x1e2c5b68a469257 0x15f42bd8dff0faa) (w 0x1e3c5b649338e5a 0x24cc247892f0fae 0x37fc396857b0afa 0xd54203899c9267)) (q (w 0x5a40b68708926f 0x6440cd8c6e9283 0x5dc5b289a092a7 0x25ee003804102b6) (w 0x1bd63dc86f51021 0x326440d833f0ff9 0x276e6a88573183a 0x1d6428d84d50925)))) (q (q (q (w 0x241418984290eb6 0xcb43e8449393b6 0x27f606c8b3093b7 0x119c2494a03800e) (w 0x283e3ae88250ff6 0x283a4a9c19312a5 0x283e3ae871f02d6 0x1cfa42fc85f0e4d)) (q (w 0x1c22509c71f02da 0x289e60e872518e6 0x10124a9ca0312a5 0x377a202c00701b2) (w 0x55c21b4a038332 0x1f0a527c00706ca 0x1a43ea878b142e 0x55c21b88af06b2))) (q (q (w 0x56c0208981065a 0x22be003817917a2 0x123e3f7848f0ff9 0x79c6b38d6f05d5) (w 0x338c5c84a178606 0x17a2528c0410f7a 0x32642e345e9847e 0x1c8a533c8250852)) (q (w 0xd9c2184a27944e 0x2a9e36b8c988863 0x2a6a501c1931405 0xcb40034a9b824a) (w 0x2c86189895a95a7 0x20b2598c3130f39 0x15c44824b339772 0x16e42d982b5167b))))))) (q (q (q (q (q (q (w 0xdac5644b3f82b6 0x17e42b54ac9800e 0x1eaa2fcc5b703ae 0x2e363db874d11fe) (w 0x2e3e389892f0f99 0x2e46388892f0f71 0x1f2c3e68b210fa5 0x73c5ca4ba38e9e)) (q (w 0x73e66784e70996 0x2ba449e89b317cd 0x2fc196893502d2 0x109c52d84331306) (w 0xd5c4b28bdd0842 0x260400388ab16ee 0x1cb41dd845f0082 0x37f45dd8840927b))) (q (q (w 0x37fc27f823303ce 0x2fc1f78bd107da 0x1044c082c1110e 0x2b4c53c89351306) (w 0x2224003893d06f6 0x230459044ff8e5a 0x37fc44985490d8a 0x273c2d989df09a6)) (q (w 0x25945ee8421084e 0x175c4558b7706ae 0x13fc1dd845f1112 0x170c44c8ba88d8b) (w 0x160c4c189651126 0x16cc53c82b50ae2 0xdec5d68dff17a2 0xfb455b83ef06fe)))) (q (q (q (w 0x175c22f84ff0d8a 0x25f421944ff800e 0x24d2420c4030d8b 0x193450b8893865a) (w 0x2f746aa893d8cba 0x125c5e8815b02e6 0x260400385d707e6 0x2cc24d9c72d0082)) (q (w 0x2b1c0034a1782d2 0x2f4449e8ba89663 0x56c0b9817917ba 0x26041608dff0bae) (w 0x26cc24b80070082 0x24f644484ff0e5a 0x260c4d9c177092d 0x24f627f8007127a))) (q (q (w 0x2d625cac9b3000d 0x17d432e868b0df6 0x3fc19c87d70f1e 0xc0c06180c70206) (w 0x175c12a8be91276 0x2eee20189ce96b3 0xb5c2dc4bc3941a 0x277c0e884e70b26)) (q (w 0x126c5ac8892978b 0x12a42478bc51bfa 0x37fc34784131786 0x2f740ad888911de) (w 0xaec0bc8bd102e6 0x2e544c18007092e 0x1044c084ff127a 0x160c5ed8d1a9127))))) (q (q (q (q (w 0x2f6c4e385d49817 0x1756020868f0b1e 0xb5c60584a903a1 0x16e41fa83bd1892) (w 0x2f4411f8a4909a6 0x260c15d815b02f2 0x25942ea8dff1302 0x125c5ca85d71126)) (q (w 0x10400384ff127a 0x37f455f89ce983b 0x1bec2d98571183a 0x2ea4524865d09a6) (w 0x123c2ea8dff047e 0xaec44989651816 0x260c0ad817917a2 0x175c49e8b95092e))) (q (q (w 0x1044c08889000e 0x23bc4b2489389fe 0x2adc15a89831816 0x2f4449e8bad172a) (w 0x224c1f683ef1bfe 0x13fe020888909fe 0x13fa444c6d7101d 0x283c41146478c8e)) (q (w 0x224e27f83e307c2 0x320447784931039 0x224c513823f1492 0x1042eb8b651282) (w 0x39427f83e307c2 0x12a41528b770927 0x117c1ed83e10c8e 0x1084320464789fe)))) (q (q (q (w 0x1c32386cf14b6 0x13fc24a88a709fe 0x23bc444881c8c8f 0x175c11f8a491902) (w 0x222602080e516ca 0x1c49ec97d1c2d 0x2afe27f8647141f 0x1c5c39284670e11)) (q (w 0x5cc44984931112 0x13fc1f1800702b6 0x124e02080e516ca 0x125a444c16d1111) (w 0x12a415286470926 0x124e27f83e1157e 0x1c1c39f8921067d 0x1d1439b873d0e5e))) (q (q (w 0x1040b981770e4e 0x13fc1f183e1000e 0xcfe3238493092e 0x1f34249c49b16b1) (w 0x1ee440c88110eba 0x13fc1f080411042 0x224e003817302b6 0x1d643e481030dd1)) (q (w 0x1ba600381730fee 0x20743b084930fa1 0x5cc0ad8c8709aa 0x2afe3748893000e) (w 0x1c8438484930e25 0x2afc524823f0e3a 0x13fc1f185d70dd2 0x224c003817302b6)))))) (q (q (q (q (q (w 0x1ed436b87108927 0x10444984930f7a 0x124e0ad84ff07c6 0x1d0439381031275) (w 0x124c39887370e5e 0x12a4152841315a6 0x2d9427f83e10c8a 0x104323833f172a)) (q (w 0x1904003817302b6 0xa96323849709fe 0xf6c19fcb77092d 0x181c2548bbc8927) (w 0x191627f8ac90082 0xcec15d83130e4d 0x258c36686671092 0x1b12323c23f0bae))) (q (q (w 0x17ec21180070ca2 0x19041f083db0c8a 0x2202152c4ff054a 0x125427fc68f0802) (w 0x1e444a94645854a 0x1b1615284950812 0x23406180c700b9 0x71411d81cd1172)) (q (w 0x19bc33886ad09c6 0x10f421d85ab08d6 0x18142ba8c9914ce 0x198433188c10dca) (w 0x10a439f897b0cbe 0x1e6c3ee88070eba 0x19143f687b91046 0x2d940b9815b0bae)))) (q (q (q (w 0x12cc020800702ee 0x1c7a02ecb310d8a 0x12540bc805d09fe 0x1b1202ec007054a) (w 0x25fa046c2a51942 0x11ac1a741c587da 0x10f421d8c730cba 0x15d464c897b0936)) (q (w 0x1d7439f88211022 0x71441187dd100e 0x56c152843f00ba 0x1c0bb8b6502e6) (w 0x206202ec08d0082 0xa9424a805d09fe 0x10244b3888080bb 0x125a046c2a519ce))) (q (q (w 0x7361f681c592ce 0x1d7438f816b18e5 0x117c2368473185e 0xaf464c8497069f) (w 0x1040e687b91046 0x17602e82a5011a 0x7344b38401124d 0x17441283ed0d1e)) (q (w 0x218c3e7405d854a 0x1aa227fc7211036 0x137c292851b08d2 0x1b24423885d1646) (w 0xc4c0ad82a5087e 0x5e40bb8173121a 0x1c8a322c545000e 0x13fc322881d0c8e))))) (q (q (q (q (w 0x197437d815b089e 0x1984372865f1182 0x24344bd866311f2 0x5dc0b9804116ca) (w 0xcb42a2800702f2 0x1d02227c05d000e 0x13fe390881b11de 0x31cc47785731039)) (q (w 0x250448684ff144e 0xdec53c86cf16ca 0x11b42398967185e 0xa94003804108be) (w 0x125c046805d0a8a 0x2222227c08d089e 0x2fc36788b91292 0x1c940b5883914f2))) (q (q (w 0x1d8c1bf837b110e 0x11b42398967185e 0x1043df82a5000e 0x9341858ddc89ff) (w 0x147c28e86710bee 0x23e427085a30a9a 0x10ec32f86631492 0x15d45d4843d047e)) (q (w 0x5e43b187450e4a 0x175c0ad817302ee 0x1e9c40f8545000e 0xaf4414880d0fc6) (w 0x125a28ec0410f7e 0x20ac28e84a909fe 0x17602e808d089e 0x220420484010471)))) (q (q (q (w 0x176152805d08e2 0xa94046c8a91c31 0x339c576405d80ba 0xd5a11cc47112ce) (w 0x115c1da83f5178a 0x1044e7843302a6 0x125c0bc8b95011a 0x125a227c0070472)) (q (w 0x10041ab83b5025e 0x2ec2548aed089e 0x2ee02e82a50472 0x17411c897d000d) (w 0x13dc2dc412f854a 0x6740cc82d71662 0x30ec2e6828d064a 0x116c1de86d5024e))) (q (q (w 0x4bc4438973147e 0x1754440858b0816 0x125c0b981790176 0x1740468239172a) (w 0x17615280070082 0x24da046c3130bd1 0x26644e740bb92ce 0x109c5748be7025f)) (q (w 0x1a3c5bb89410842 0x117c02e83ed07e6 0x109c097428d92ca 0x174614848d0842) (w 0x37f2097c3bb092a 0x2f44425816d0dae 0x2ddc1f7837f06f6 0x2f42152c05d025e)))))))))) (q (q (q (q (q (w 0x5a40b68bdd1a16 0x37fc1528be7120a 0x259422f8305051a 0x1044c082c1126a) (w 0x339c4b3428d8e5a 0x209464c834e854b 0xd3e236868f1046 0x9140ed81a50439)) (q (w 0x63c14881ef1986 0x145413780b903ba 0x221c226840b01ba 0x1740038041085e) (w 0xe041bd837f0d1e 0x11cc2368c2f12ce 0x8fc42688f91712 0x14fc513865d0cc6))) (q (q (w 0x175c617834f1282 0xb645b286cf08be 0x165c23983270082 0x1b3c14682a508da) (w 0x16cc0b68b3c8173 0xdfc15d830517a2 0x117c0978b7707de 0x4be020898112ca)) (q (w 0x108421980bf17d1 0x2adc5bb835717ba 0x260449a812f091e 0x2e411c83bb0082) (w 0x24cc57440b98d9e 0x37fc11f88351256 0x24d4182805d0d1e 0x23e433086e50cbe)))) (q (q (q (w 0x1cb416089a10cc6 0x2f740b480411302 0x1c0bc8bd112ca 0x4be24b80071082) (w 0x4bc0edc173092d 0x110448f412f800e 0x10f4257846b0df6 0x285c574865d0186)) (q (w 0x5a44d08be90dd6 0x2f9c160896517ba 0x1044c0848f04aa 0x1cb400381db126a) (w 0x4be05c8983025e 0x2c6058824b04fd 0x135c6fe84a303a1 0xb5c0df80b11b26))) (q (q (w 0x119c2df84690b0e 0x149c59f85b90b66 0x8fc41a84d316de 0x5cc5ee805d148e) (w 0x197c003817917a2 0x56c19c866311f2 0x260c15d83050bae 0x1a3a058c0411302)) (q (w 0x37fc1f682399786 0x1a845eb40b18162 0x1f5c21985f507ee 0x30c06380ff030a) (w 0x24ec5e686f3017e 0x2c424782550562 0x197445a864d0df6 0xaec182833917ba))))) (q (q (q (q (w 0x4bc24b815b02e6 0x25944c18981126a 0x13f400380410bae 0x254a058c0b900ba) (w 0x17443083a51942 0x2082097c0b10172 0x1a3c02087b91206 0x2fdc1ab424580ba)) (q (w 0x100402e8a4f0052 0x28b448188128053 0x1b940038179048a 0x175c18283390cc2) (w 0xa420083f702b6 0x1582122c05d124e 0x291c12a8bcd096a 0x1c8c41387611046))) (q (q (w 0xa43718245102a 0x249c1fb84010d1e 0x5cc09780b90162 0x1bec45a800702f2) (w 0x175c18283390cba 0x9160208b6502b6 0x8d410180e7011d 0x28b425a86bd0542)) (q (w 0x18743428a8b093a 0x18141d886150b56 0x10f445a86fb0dca 0x198c63a879d0876) (w 0x15cc5a5865d0cc2 0x1d3c3e783131342 0x1eac3e387c10e26 0x13f42eb82450fa2)))) (w 0x4bc058843f00ba 0x5cc0ad804116ca 0x47c00702f2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1294431),(5,98967590600843),(6,1080962878159519856),(7,657604719695413264),(16,1720455),(17,126457193234599),(20,1040451924607115359),(30,1094501713648107550),(32,1499231),(39,2821383227403651632271058591972326056456749195),(46,1917023),(49,12322888963681947885575),(66,113260302041231),(67,1657393389933232205),(70,4612194984015327109137),(71,5111781300646249119562991020007449),(79,134700644655253),(88,9298140911130561937503),(92,9298154421929444048991),(93,8966171582546465898696),(102,14462490561363849658374),(118,6789217058629136621718),(133,122407096840658888262115334),(137,1825580289944514897476308764278790),(141,1094495670428213395),(151,76171477315270169576276063),(153,68457777383735339923533166140278956061),(154,120410617782426),(157,56825306493165181198278796),(174,8855148809893817745441),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(209,37783396502000237560561704),(213,13208413748962376736809),(218,10847144912192706764806),(219,1121524415823773900),(220,1040455772629557383),(221,1040455772025569414),(222,4722911480553876996144),(226,14698479776),(230,16175030432),(231,76171514199766513923932342),(232,136904701657257),(234,1139547611097555113),(235,16712106153),(237,14765252765),(245,10994736881380184383498),(249,1062978719843827884),(256,1657395039200321581),(265,8707655931444491026493),(284,1121529914052952264),(288,9335137998015349203089),(291,120960977551519),(301,11289668611578937106450),(302,282280554095039643588122443794),(303,11289920815357093109778),(304,13289054375),(305,1099011913835569335),(308,837769598330101906),(309,1089971177462849682),(310,134704335896755),(317,2434178864865948503441732438204450),(320,9187573052623585460403),(322,139102986346675),(327,87421308977176),(338,16309264603),(339,8671010170416454492330),(340,837771247530205330),(344,284754923237728342682875723798),(365,1441222253261094929),(366,76171514204273410408284304),(377,76171255940846432051503306),(394,2515266397298923014271456770277404),(403,138551150198940),(404,38689869460746878073749542),(415,13423083677),(431,1468216364308684806),(432,1468229558448218118),(438,15503843475),(440,1035941177348767878),(450,57491443542417847953778846112267059206),(457,827043686533885362014251483206),(458,1139531116141191322),(459,4722875446805901082641),(461,990912328303599755),(469,8634062630277010899082),(473,1094498968359362743),(476,129207784546474),(488,71032730763035317487394954),(495,14228775057),(501,16174973073),(511,1522266157712302098),(514,113813144887391),(527,2842911),(532,1135039057962598461),(536,115462211027079),(540,1040456322586566806),(573,121510733349021),(581,139103053611165),(583,1089990970416447583),(584,1094495120203047116),(585,13892845725),(590,194620672491619),(591,194621209395299),(592,1441220604195176496),(594,15705358563),(595,16242229475),(596,16242262243),(611,9298140900131283918875),(625,13282160193960348811304),(626,13282196226605859799080),(628,132506654941367),(634,136902688047273),(636,9150670557827942449320),(645,9187577560622870356153),(646,130305953980587),(660,277331515939561726010775109666),(661,13429788193594314162220),(667,1058458625931436205),(670,594280737699965559322167345184),(672,9298244509314483322985),(700,13651153627726985224245),(703,91284894117785883143143462),(704,921139219441970303187357696050),(709,131955691208848),(710,76171514204273412153131152),(716,9150688575525389566132),(717,1117027414004105366),(718,1135041812513841332),(727,38690090848697360352739384),(730,1121530463808970936),(741,9335137990317962666160),(748,28992077918),(755,14351864145614343323654),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,9187577560622265974936),(765,1121530463741853896),(766,27504833454818269948256270),(767,3547451),(768,21270183513565901537836806884918157372),(769,3318025),(770,3481873),(771,16309346511),(772,282270278373146871828672757766),(773,4612231017210527285304),(774,10589007627788311298108),(776,2547999),(779,4722722284834474115089),(780,4722789854223926640666),(781,14794739135668052885538),(782,3187043),(783,50180425894264476946820392258879422498),(784,990912328437547147),(785,3186987),(787,3219755),(788,14647165200672710262850),(791,4722636725238385393696),(792,166033839407118),(793,20335034462),(794,990912324880752787),(795,3547439),(796,3186995),(799,3285347),(800,1736911),(801,76171514204273412019036360),(805,3547447),(806,3383611),(807,3416379),(808,9187559534128256377032),(809,3984978645767349035034),(810,232760536037143348928926007322),(811,1612345298024710199),(812,927827293534535741),(813,80273610948675),(818,316941061880069820791631560718),(819,3547457),(820,4722789852024635015190),(821,2028448957264014187361744988487686),(822,3318091),(823,14942313105852063088706),(824,15052993570294320398402),(827,3318099),(828,1661879944848424974),(831,3481935),(832,3514703),(834,3187027),(836,711649014735487006),(838,11843233084270147420234),(839,1974484),(841,3514715),(843,1035908187906162790),(844,1058466323049701515),(845,623996742166846378499186073800),(846,1080944184179867760),(849,684627416971264024),(850,3449191),(851,2028404386284037923462673126735878),(856,3383659),(857,3416427),(858,3481963),(859,2974031),(862,277331515939597768003812868140),(864,702641815480746012),(869,1116972981198831736),(871,121506236194840),(872,3416435),(873,3449203),(874,990912328303370379),(879,614090803520912394321415028768),(882,3449209),(883,127007486197902),(884,4908912642395095600450019858513975),(886,1562807900677201990),(888,38690238422652149052440636),(889,11585118278274758623261),(890,93700606493217119598936114),(892,576512433376854048),(893,3383667),(894,25569525854),(895,28186771550),(896,28455207006),(897,28723642462),(898,14094327955),(903,931042135182645058132356423741),(933,98968060395688),(947,11806492700365767835677),(961,819735405792378934),(963,837749804301860922),(964,2454431560583041301546289728946210),(966,927821796849270862),(968,8634067138824709456011),(970,576512433108287505),(972,563012083009699888),(976,1720343),(978,20771357884727134605634768046089519118),(980,1134987379708313724),(1046,16309248198),(1047,196819561537603),(1048,196819561537571),(1049,113813011112078),(1051,11806492734449621663761),(1053,3383583),(1054,2629919),(1055,11843233051280771596310),(1057,1139544312226996437),(1058,10551947470165694996502),(1061,1094503917638443206),(1062,3383599),(1063,4464634545523806421080),(1064,27717009502),(1065,4722789871818260496410),(1066,594245071879327059109264850984),(1067,3481959),(1068,9298212923638247186507),(1069,25301090398),(1071,702645114417455128),(1072,133605428519114),(1074,3547423),(1075,1360143716006101034),(1076,9039999100585275711690),(1077,702645114417455132),(1078,175929444204576),(1079,3948013091777675517969),(1080,1080949679992578107),(1081,13288808583),(1082,10551947470165694996494),(1083,1360145915297792014),(1084,91282533294887394091450382),(1085,111225898316026437010137136),(1086,1094477525801844870),(1087,1396182408629731366),(1089,1135043461982617785),(1090,13577380165530571079721),(1091,1646742),(1093,1085493968262193286),(1094,28411527837543640338743310),(1095,96723363809080383468142640),(1096,2629947),(1098,28714165183877209697525786),(1099,3449143),(1100,3121473),(1101,37783396492986987569217565),(1102,3383643),(1103,2580767),(1104,3121499),(1105,14228775116),(1106,16980353231),(1107,16980238496),(1108,14832853199),(1109,16980353224),(1110,3481903),(1111,65894057952691829588033561),(1112,1396217599444312102),(1113,10738647185),(1114,3383607),(1115,28714017582901922745229334),(1117,1292563883072208918),(1118,4722830405312002261006),(1119,139103053766856),(1120,3416445),(1121,3514655),(1122,139104933011640),(1123,14698070163),(1124,1139547611231699122),(1125,1094504467595583658),(1126,4722636725238116909070),(1127,3383631),(1128,16980517085),(1129,3416411),(1130,136350046101534),(1131,1139547611366039785),(1132,139104932995256),(1133,139104933011688),(1134,2744607),(1135,2914900833214291722257),(1136,990912328639307915),(1137,138548934582331),(1138,563001633689305117),(1139,1035930179346415677),(1140,1089973374874959933),(1141,11437526324480443850790),(1142,13208413754460270542886),(1144,8633787858466026315806),(1145,1396198901371297842),(1146,14295416979),(1147,4722789838828884639758),(1148,3481969),(1149,1139539913106604205),(1150,138554573168812),(1151,11585118287070851473434),(1152,101716705247376),(1155,1035947773277192231),(1156,11843386224801097678908),(1157,3121515),(1159,104576031414278396255133725),(1160,2028404384168011861222355525255174),(1161,264949393987766173110248816646),(1162,9298275992726473170974),(1163,1360145915297710094),(1164,1117021357562339383),(1165,4722636725238385344526),(1166,990912328638931103),(1167,13651153631026661179442),(1168,136349642858551),(1169,1117021362931564587),(1170,132505379922124),(1171,990912328638931039),(1172,129207784136843),(1174,11806492734450561318944),(1175,202317723664401),(1176,1139543212648317098),(1178,981897980947456058),(1179,8966171583096624423118),(1180,1139544862318485724),(1181,284754923200821343185275166746),(1182,133605428420767),(1183,115462009725075),(1184,85771570913305),(1185,11585073225236054728730),(1186,139102986403949),(1187,4722848419710847377458),(1189,1139543208487010334),(1190,4722789854223926706202),(1191,1914089222441812010),(1192,9298248997517256466510),(1194,1058466323049865370),(1195,1139547609218121885),(1196,16107307057),(1197,14020088508102268911676),(1198,13893181590),(1199,13893197974),(1200,133605361270938),(1201,1657393389933256752),(1203,14832853192),(1204,129207314825421),(1205,16308953235),(1206,14094131347),(1207,4722848418613416312911),(1208,115462614106247),(1209,14228742294),(1210,121510196510920),(1211,1135044011537268948),(1212,10403102867),(1214,14765252759),(1216,981897980679020598),(1217,981897978665754648),(1218,8539496120686536751460354921783334),(1219,1679520),(1220,16309248150),(1221,1139539913039519931),(1222,133605831188693),(1223,1094498968963555482),(1224,120410617389210),(1225,139104597270716),(1226,819734300642762767),(1227,15503794342),(1229,139104597278893),(1230,8634067138824709456076),(1231,232749654376493142173167042574),(1232,1441220603993653277),(1233,131955691208861),(1234,13356005721448725102666),(1235,86441664356061815668711446),(1236,7785453852792479875210),(1237,127007687565462),(1238,1139539913509396685),(1239,1139539913509298381),(1240,1099011914909311159),(1241,14765252761),(1242,1085494518957400233),(1243,38689094625413994817773590),(1244,27918336094),(1245,4722929496601989464156),(1246,15200693646216236204092),(1247,14094360755),(1248,4722789838828884672534),(1249,23287824478),(1250,13208413754460270772294),(1251,136905574195437),(1252,128108541395150),(1253,8707921672962785788108),(1254,4722789853673566847002),(1255,126457931743432),(1256,1950127361886519325),(1257,16309248205),(1258,1950088878576943126),(1259,136904768413865),(1260,15906537672),(1261,136350113136698),(1262,132504976867343),(1263,136905574195431),(1264,1139547611231781084),(1265,14020628948305098539068),(1266,896342341883292443312474710090),(1267,9298276039463033012434),(1268,7302553858654636807934968194465862),(1269,139104597410005),(1270,139104530301141),(1271,1058466323251216591),(1272,139104597409992),(1273,15503868111),(1274,10551893412126692425745),(1275,1441214006856777753),(1276,14295441555),(1277,127007485673606),(1278,16308756627),(1279,133605831123122),(1280,3948013102772724670481),(1281,9298240006262598221958),(1282,9335147007963584700620),(1283,133606166667471),(1284,202318730371180),(1285,15089999657227509891106),(1286,1121529914053157077),(1287,133605428420703),(1288,104576695564619044209549341),(1289,1080947483117223969),(1290,1657395039200706577),(1292,544987235649716256),(1293,4929066279031579845472555744329754),(1294,120960977158227),(1295,120960976576539),(1296,127007687368839),(1297,15385688009759605358652),(1298,4722929496601049923644),(1300,576512433376919584),(1301,63145348290971402350547985950191345693),(1303,9298240006267967611082),(1304,76171292834334579537576138),(1305,9298240006267967471818),(1306,581655),(1307,11806492698715963465745),(1308,262474119589653374185372729350),(1309,8670960626971927077021),(1310,2535581007851665260734022372622370),(1311,76473745650166570851860680),(1312,9335174027361318961352),(1313,76171182131347190535807180),(1314,1228883),(1316,4722875446805901213728),(1317,12765709898993713274909),(1318,1139543212648267957),(1320,614087777147822907971950870550),(1321,104584406245095610207821898),(1322,7383693401798483610300883088785451),(1323,100957333674376439056121928),(1324,13355960682703672369226),(1325,14094164121),(1326,9335137998562219237521),(1327,1666456664415027250),(1328,12766097270135124099163),(1329,307042983687456028022492430370),(1330,13873608934620694192169),(1332,133055538430150),(1333,133056410894537),(1334,132506655146185),(1335,1666456664482406450),(1336,136904701657289),(1337,13289054361),(1338,15503794326),(1339,132506990485680),(1340,13288857753),(1341,16309198998),(1342,15503401095),(1343,76171477315286115515269330),(1344,1094504467595583690),(1345,16174530575),(1346,139104530219221),(1347,8855419025868774957083),(1348,1378133375638200343),(1349,111838108835827811588194388),(1350,1085496717980950733),(1351,1630361895557636173),(1352,13318999609771288756258),(1353,576519582283063310),(1354,127007821807820),(1355,103916332474506),(1356,1094503916765421707),(1357,1058466873409265803),(1358,1058466873409495179),(1359,127008761258150),(1360,73450951463264434129682638),(1361,15503376519),(1362,13490110599),(1363,41875590804596726880740428356360806417),(1364,1720521),(1365,1396214294534086678),(1366,1855553418979311648),(1367,11806479223655571611689),(1368,563001634427633696),(1369,517282369375258677201055587897399556145186),(1370,1441220604194979857),(1371,16242131145),(1372,679959),(1373,1666466566462398514),(1374,120960977158219),(1376,1035948325114331336),(1377,9335169527061703000269),(1378,136901546647657),(1379,15503450247),(1380,13892640863),(1381,1044962122311057576),(1382,133605831123130),(1383,1085496717980852429),(1384,1121528814004502732),(1386,15503646855),(1387,1135044011537268957),(1388,9298280542513911357661),(1389,1135044011537342665),(1390,1035949424156180680),(1391,1058472916629209118),(1392,11806492736649853075488),(1393,1441220604195110944),(1394,9150625492688973152376),(1395,828762947891413043),(1397,1139547609687875765),(1398,138555177189577),(1399,4722888963654916227154),(1400,2596381185873150654672487250575377),(1401,13208990287230585585702),(1402,136905506611381),(1403,1139539913106366621),(1404,139104932921557),(1405,97318256050320),(1406,76171514204273412018962632),(1407,129758144053347),(1408,1855553422804975633),(1409,601707171482019217629267410998),(1410,12416606363),(1411,86441664338046867269173273),(1412,120410080870554),(1413,1139544862318100653),(1414,1121529913650503881),(1415,11584825526706189361181),(1416,1058470170803519626),(1417,136903493353653),(1418,1139547611030405333),(1419,134704336044232),(1420,921139219441970303187357958226),(1421,986399382491603098),(1422,9335169527061300281544),(1423,133055538389193),(1424,14020088508102268911645),(1425,14020088512500852293692),(1426,15089945614031377539106),(1427,3568546647687712776215439100349208780087820320),(1428,38689094629935186631188506),(1429,136905506963669),(1430,1094495119531794579),(1431,16174973135),(1433,1094501717742616780),(1434,851282596369686674),(1435,1139543212648112304),(1436,121510196502728),(1437,1338782651207984607975840436797446),(1440,1666466560019677234),(1441,136904768299161),(1442,136904701190297),(1443,626472622208523650349258932396),(1444,5903674262249538740366),(1446,119860660609139),(1447,14094557385),(1448,133605361311945),(1449,139104932528309),(1450,1139547610493157557),(1451,1035949424625959112),(1453,104575551798932480008347677),(1454,1139547611030405327),(1455,116009685147786),(1456,13892763783),(1457,2150183023526277184971203076702218),(1458,136351656902713),(1459,1094503917571096746),(1460,995408229805039670),(1461,114852675792881974466011165),(1462,2535600816102142132265419658395682),(1464,8043600130098720235574),(1465,1441220608355901472),(1466,1747451634491203618),(1467,14832697501),(1468,1819509228529131554),(1469,7859263322892843270280),(1470,120960977551507),(1471,11585118287072999202845),(1472,10551947455322220896270),(1473,14698111123),(1474,1139531116342476954),(1475,1646615),(1477,616564261504849560192244039702),(1478,777497073694674804765800972314),(1479,13577884604425044820026),(1480,13577884602226021564470),(1481,98416425255046),(1482,14765203551),(1483,8966135548799832473746),(1484,28714165179367012799029270),(1485,133605831172274),(1486,133605831172277),(1487,16616688737389691836617105506075492358),(1488,8966135553747634798738),(1489,940910601039015830519781490746),(1490,15503843478),(1491,11806492700365230940177),(1493,1630427866859126826),(1494,16711753912),(1495,1135039063399309484),(1496,1139514620849135674),(1497,127008761307302),(1498,120410080862362),(1499,986402131404865678),(1500,127007821758663),(1501,1094501167584100552),(1502,1040455772629549190),(1503,1058470171944542378),(1504,255045873673483131460744527882),(1505,9187573055922254758088),(1507,11031603344631304355874),(1508,1878064824006098994),(1509,576512432571498534),(1510,11437499272096421175334),(1511,29922832695026112912244742),(1512,981897978128883728),(1513,15638012054),(1514,11584825526706189508647),(1516,11142297334716589015057),(1517,1121530460318908568),(1518,981897978934190108),(1519,136902688047254),(1520,563001634427650090),(1521,1139531116543705242),(1522,1121528813870399654),(1524,34760122461037210118594582),(1525,8634058074443668545626),(1526,13651113095330943262770),(1527,9335174031210683580598),(1528,113260302041103),(1529,576504185160458262),(1530,316946805679701568679156301838),(1532,134156727894235),(1533,4178636939805184104236677517795350),(1534,8855274911783164182555),(1535,1085496717980573866),(1536,136903292166328),(1537,16913399937),(1538,4722789853673432547357),(1539,1089970077414260850),(1540,1504261105521385542),(1541,9335174031209676587160),(1542,133055739748507),(1543,810742502202261534),(1544,1094503917571063974),(1545,1094503917638443174),(1546,1139539913509134509),(1547,9335137998015349260457),(1548,13577348635934797389872),(1549,38690238436166247341867100),(1551,1135026967093182620),(1552,1139547611231781052),(1553,8486321992267675230262),(1554,9335151511563211866284),(1555,1135028616763613340),(1557,8633787863964255625246),(1558,945855987910377618),(1559,1736849),(1560,61147023387112470661561340508800090146),(1561,1058466873409249419),(1562,9335169527061702738093),(1563,1657391190910009447),(1564,1974473),(1565,139104060244156),(1566,1121528814205984944),(1567,7490215850328657715346),(1568,1139547611097538781),(1569,9335174030106943537182),(1570,76471531802146809119441040),(1571,139104933028081),(1573,139104932765865),(1574,8043492043707663343646),(1575,1139544862318485692),(1576,12765628834750780792858),(1577,11585690271164783878194),(1578,990912328639144093),(1579,73148498570860252624437448),(1580,1630362445917470779),(1581,1802273),(1582,12281397278),(1583,124528694463670396377342000),(1584,1466515),(1585,1139539913106628796),(1587,14698152093),(1588,15772262570),(1589,927841589400092687),(1590,1139545409590984885),(1591,9298276039463032750258),(1592,837756402579759239),(1595,13208386729564038815782),(1596,1058466322848104590),(1598,119860593516682),(1599,9150666051479267508390),(1600,9298276032309361516649),(1601,453133812519817181157262573592),(1602,9298240006267967209642),(1604,9150639029324163661929),(1605,1116991675178483832),(1606,13355924648408021327914),(1607,8043618171433854951451),(1608,6715326496793754263686),(1609,10537345169),(1610,124806650757288),(1611,98967590600871),(1613,9150404784419448447030),(1615,113643749955257346237980728),(1616,16309248135),(1617,990912328102273181),(1619,9335169527061367193780),(1620,1657452764567838768),(1621,139104932765880),(1622,1080950781651591198),(1623,120410617364555),(1624,4612231017210527318076),(1625,16175030483),(1626,1040418382992457758),(1627,11437499272096421175318),(1628,133605361016971),(1629,15503958223),(1630,15503794359),(1631,810742502202212376),(1632,38688983890906357032017937),(1633,98967590625448),(1634,927840490828922958),(1635,1035941176207327271),(1636,136905372401833),(1637,981870484633411611),(1638,708167594684214036332414230542),(1639,9187564043226314096808),(1640,16980181152),(1641,121509726716039),(1642,1053944579600334891),(1643,711654509138894875),(1644,13893034119),(1645,8486186851288941322263),(1646,126034464712438064106168349),(1647,810742502202146832),(1648,1035926881885814886),(1649,1117019163639873575),(1650,133606300934298),(1651,16309248201),(1652,233104854622302),(1653,411077715929231053555777610326019267510278),(1654,86441664356074460052430873),(1655,115460734533766),(1656,1441222257086529568),(1657,11806492700915456532505),(1658,122105824769582096451960866),(1659,316946805679701568129266270222),(1660,4722789852023024173073),(1661,91282533493058972573630478),(1662,16644964481),(1663,9187406391946964574286),(1664,6936696433977169379421),(1665,1950089428668399654),(1666,62481180045575623294736281731837919280),(1667,117570471193471488694116358),(1668,1085496717511073962),(1669,14832345233),(1670,10738704529),(1671,517286689427102108695301729244003095109658),(1672,136905507086567),(1673,117570471175457090184601610),(1674,86744375574962615928217629),(1675,851282596570955932),(1676,224307486441571),(1677,1139547611231649980),(1678,891425031574052344718489354278),(1679,136904701452472),(1680,1121523315037012152),(1681,767614100285683726121861111835),(1682,16616688732437931716369072554770653190),(1683,1396217599444312114),(1685,4125806661722910743014263376384913609589063714),(1686,9335174031210683621558),(1687,549957784193497929607120731413282958934050),(1688,14942159955973921456143),(1689,1360119526280503334),(1690,1139544311153205436),(1691,2028404384168011861222356397735951),(1692,16979853469),(1693,8670987648569691422859),(1694,139104060121269),(1695,13429788193594314154028),(1696,15053101672080754696236),(1697,8276139231400080858972935762116627),(1698,1010267275345448851108805279782),(1699,487304290122605574901487157182466651111458),(1700,563012082136997920),(1701,10551947481162623221791),(1702,247607957051781775102520213519),(1703,14765203601),(1705,1116992773615460380),(1706,1441218404903288849),(1707,127558851551271),(1708,117269494108169190139822114),(1709,1121528813870096557),(1710,122407096840658888262115343),(1711,10551960991959693385750),(1712,62128715694112),(1713,139104932503705),(1714,9335169524304802873450),(1715,4722722300228375150609),(1716,1116992772810154000),(1717,96723215973965199523151904),(1718,6604510890821396422682),(1719,8043708243427744768027),(1720,4612109406824099479583),(1721,11142108172536653242382),(1722,614073271440088721703009779742),(1723,136905372786872),(1724,15827716260403152658446),(1725,96723363809133164656787488),(1726,134702188298408),(1727,1135043456009175101),(1728,6863008500583537827867),(1729,544997683627483168),(1730,38689869402176441069002778),(1731,1612413468081176614),(1732,136905506594969),(1733,16616688715104353277841031299877453839),(1734,8855491110951476633678),(1735,1117005969499996217),(1736,1139540462795194525),(1738,15938563409164618137660),(1739,122407096840672632358789126),(1740,13208386729564038815799),(1741,7626800101776549144912080545464376),(1742,777502516148493557006649753720),(1743,1080992565912535083),(1745,708177872841491411418101317646),(1746,927843788423381007),(1747,8670956114573656211590),(1748,139104932520117),(1749,10551947481160811274269),(1750,708177872398634426966338699295),(1751,91282754799957861403934758),(1752,9298240005716868702286),(1753,7707939643711617773674649356976188),(1754,8670987648569691291786),(1755,76473745663672969002844328),(1756,9335137998015013798060),(1757,708167595791243879977809338390),(1758,124806851911818),(1759,1135035761441079339),(1761,5801308950768048777618012655312918),(1762,14698045463),(1763,940906973449409311594649436220),(1764,1117005966950203407),(1765,130304208887976),(1766,626472622208528145703354466485),(1767,9297861642867312123931),(1768,10551947454772330766350),(1769,8486484144393913065499),(1770,1837511533753065478),(1772,127007821398166),(1773,981871590654828571),(1776,14698340499),(1777,166033839439910),(1778,1094496219781808306),(1779,131953677172766),(1780,986399382491603083),(1781,1269907),(1782,139104530112690),(1783,1139531116342124698),(1784,203417369329699),(1785,76473708765689471985008826),(1786,9335137998015013822650),(1787,133605361115283),(1788,9187568546275246276796),(1790,1035947774887903327),(1796,8117553796213143863435),(1797,16309182671),(1801,9187573055373639852232),(1803,16309149846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15843478aa70939 0xfdc20086a10abe 0x197422c85f50df6 0x30c06380f301fe) (w 0x954158893b0672 0x1d8c3e988290606 0x1efc3d387e30e4a 0x5cc0bc808f1056)) (q (w 0x13f400385d702b6 0x4bc05c80b100ba 0x2e424b804116ca 0x3cc50e891e811f) (w 0x1c9c32e88950df6 0x125c0ad81730672 0x1c2eb8b65060a 0x10439782550e86))) (q (q (w 0x23c3a287310e82 0x23e05c80b1025e 0x2e42048927092d 0x10046fc40e78162) (w 0x5cc4938029064e 0x39c003849715da 0xcb405c80b1011e 0x22dc29e4029800e)) (q (w 0x25042b68a510492 0x124c7058427017e 0x1b3c4ac86411c2e 0x181c1f183e1092a) (w 0x283c0208b650052 0x384c320408f8052 0xf6c1f08607011e 0x7bc47e408f8052)))) (q (q (q (w 0x129c58885170a22 0x55c21b8369079e 0xa41f0805d000e 0xe8c17940b1811e) (w 0x2b242108a0313e6 0x1743208405092e 0x2c405cc3e107aa 0x1ba2014c08f0052)) (q (w 0xcb4014408f835e 0x108452d4029800e 0x1a3c073c4970163 0xd5a097c00702ee) (w 0x296c4438403130e 0x7be00380d302ee 0x2adc4c388b307e9 0x5dc069812f03de))) (q (q (w 0xa2097c0070052 0x221c4b34203972a 0xa400380d30406 0x9160ee862e8407) (w 0x3ac07882890179 0x3c6101812e817b 0x5dc0698e170171 0xa607880070052)) (q (w 0x144205cc52d1395 0xd5c4b980f1877a 0x10cc02e84a30806 0xd1c51c412f910e) (w 0x30c06380ff030a 0x95449d8bcd0ac2 0x1bec097848f17d2 0xb6c1fb865d116a))))) (q (q (q (q (w 0x22bc49a84331bfa 0x2f4415d832d02ae 0x56c0b9817917ba 0x17427e80070bae) (w 0x31e4c180411302 0x212c5cc81af1bf9 0x121c1bf837b17ba 0x2604014805d1156)) (q (w 0xcb449a89830082 0x31c24b40ff800e 0x22ac5c380fe825f 0x22aa07fc029025e) (w 0x3fc24b812f956e 0x2e52063c029018e 0xa406381ef025e 0x116c2008972818f))) (q (q (w 0x125c0aa8157124e 0x31c0148471000e 0x31c4528028818f 0x31c003893d01ff) (w 0xf8c1f086de825f 0xbf41224155818e 0x174428b8b65011e 0x108c2538b1502aa)) (q (w 0x56c4af8433174a 0x229c320895912fa 0x175c07f8b95065a 0x17401480070082) (w 0x4bc06383e307c2 0xe7c23882468083 0x17401480c70082 0x250442f4007800e)))) (q (q (q (w 0x10650c87b68053 0x17639881690e9d 0x1f0c3e586ed18a1 0x176c412408f8f8a) (w 0x314440040c78bc2 0x200207fc81f0fe6 0xedc1d3412f9b9e 0x21dc0208d9c82ab)) (q (w 0xcd432e884d0c9a 0x1f42020c00711c6 0x1c02087ab1432 0x7be6e387f88083) (w 0x1044a0816b0e4d 0x7ba020cb65045e 0x230446980ff088e 0x1c6ba4203800e))) (q (q (w 0x7400d8436848b 0x176c2ee88228037 0x5940b08708803b 0x1d3c07d808e848f) (w 0x1dda047c76b0f8a 0x92e3b8876f12de 0x8fc06282bb15e1 0x5f40bf87310e26)) (q (w 0x1a3a137c00702b6 0xc14559427f8902 0xa3633c89628513 0x1edc40780771179) (w 0x80a148c0070eee 0x1952101c0bf148a 0xac6003838b19ae 0xb663b881610ea9)))))) (q (q (q (q (q (w 0x256a179c1630e4d 0x1bbc2838c5105ca 0x1c0c42886b50d26 0x1c28d85dd19d2) (w 0x7be18281ee864f 0x1d3c5d188a11421 0x2d6a19ac7d30f96 0xd3e4e783f71386)) (q (w 0xda60038d6d1435 0x128c1e0898d0919 0x177c1b443a39542 0x9fc3a98d6f0612) (w 0xe9e22f87f30fca 0xfdc3598bab172d 0xe2c0f3896f1372 0xda21eac00705be))) (q (q (w 0xf543ad84058206 0xf56182845f065e 0x5ac220c3f30e2d 0x176415e86671342) (w 0x1d543ff832f0f62 0x27f411c800707aa 0xf562ef8c27074e 0x36fc1c588e30ca9)) (q (w 0xf5440f8801025e 0x1c16f83a708be 0x125460f43a784fe 0xe8c4e7842107ab) (w 0xe9c13f8c27089b 0x1c0b08d70874f 0x1fcc3f2876f0ea6 0xc1466b8368889f)))) (q (q (q (w 0x79c15844578bbe 0xe9c22f84568563 0x23fc44f8ccc88af 0x5840038ccb00ee) (w 0x115c3b887f90eaa 0xac222bc3a7089e 0x200422f881f11c6 0x11341d3844f08ae)) (q (w 0x31441f42b1984e 0xda21d3c00719e6 0xfdc554444f860a 0xac613f82b088af) (w 0x25ba234c0071561 0x1fcc4e7848f87ee 0x6bc319822289ff 0x1c594451d800e))) (q (q (w 0x270c07f453d821a 0x14fe27989d681ff 0xc9a2afc3051b65 0x2ee421b43278716) (w 0x354c0698481090a 0x199c570832f16ca 0x7422781030bb2 0x15d6003845f0562)) (q (w 0x161e3ae83270eb5 0x1284193823f0e39 0x17643338b651426 0xfd22cbc007003a) (w 0x165c069843706ca 0x12042ba832f185e 0x113c0818587090a 0x744dc88c10abe))))) (q (q (q (q (w 0x15d6003845f0562 0x15d43bc83270eed 0x117c4dc88c10abe 0xc9e00382b1003a) (w 0x113a2bac0070c01 0x7422f8327021a 0xdcc55943278562 0x2074182859796ee)) (q (w 0xe2c3cb88051032 0x11142af85870686 0x199c46988c10206 0x117c2ec89b9089e) (w 0x279c1fb8007003a 0xac419384a5131a 0xc9c37e81ee864f 0x1c158801d08be))) (q (q (w 0x10161848404864f 0x199c46085970ea5 0x117c2ec89b9080a 0xc143c587d50fce) (w 0x743f687f1000e 0x1af41d78a52889f 0x1ee415e84a103fe 0x4342bd8779065e)) (q (w 0xda42e485c706e6 0x1f743ae830516ee 0x1014193844f09fa 0x234c2ec866708be) (w 0x1c0c34089b91182 0x165e00382b1003a 0x12fc3a681b3179d 0x15f41ad832f0976)))) (q (q (q (w 0x4440878cd70a4e 0x17242e38ab309aa 0xc14557875906d2 0xe8c3ab87490ea2) (w 0x117c2028327089e 0x26e446085d90cce 0xac400e86ff0d4a 0x28f2087c0070b2e)) (q (w 0x1f643c98b7706e6 0x1a8424f89c48223 0x20bc55985f706b6 0x2abc08884d51062) (w 0x2a8429384af08be 0x171c28c857d0af6 0x13f42aa845f0b92 0x26e446085d90cce))) (q (q (w 0x44600386ff0d4a 0x1c53f8a611461 0x113c18281108b47 0x165c158801d064e) (w 0x365c67a410f821e 0x24bc031888f0396 0x20541f78723047e 0x17242e385a30a4e)) (q (w 0xc14240848506d2 0x202c411876116ee 0x1b0c08787a30fc2 0x199c46988c10d02) (w 0x26e43818851080a 0x113c00e845f0bb2 0x43e00382b1064e 0x10dc0d082af18dd))))))) (q (q (q (q (q (q (w 0x128c1b28543153e 0xd6c1c941119542 0x2a840ca87f70cda 0xd2428c85270afa) (w 0x2abc55985c90b8e 0x1c0c33388c10d02 0x13f422f85d91372 0x1f943c787f50fae)) (q (w 0x1fec00e8007060a 0x43c15883270ffe 0x12140db85b2821f 0x171c2b881b78902) (w 0x23042af8587060a 0xac422f89b9080a 0xe8a193c007021e 0x43c1938b0d16ee))) (q (q (w 0x17ec18289e2864f 0x16ca1a4c45f184e 0x171c2b8836986fe 0xc1400389b91182) (w 0x230422f834916ee 0x43c19380071372 0x158c26443278562 0x2a541a4c4ed06ca)) (q (w 0xe4e24281b716ee 0xc9a154c0a50551 0x15c451243278bbe 0x16cc2618568889f) (w 0x157e61587788993 0x161e0ad823115c5 0x109c2cbc4c9085d 0x199c2c345bf8842)))) (q (q (q (w 0xe8c60f81ef0dee 0x16fc1c987fb08be 0x7be193810f0562 0x117c613844f0bf5) (w 0xc1415887fb0bba 0x1c087832703de 0x15c4484888e83df 0x1c5c2d982b5047e)) (q (w 0x2ddc617837f175a 0x43c22f81ef0902 0xc1415887fb0bba 0x14644e5410f864e) (w 0xc9e0ad8c1e83df 0x117c1d1812f01fd 0xac408788250bca 0x168c40f40ff800e))) (q (q (w 0x1c4dc896f11a6 0x4bc1a481b6825f 0x12145bb8a9507ee 0x1fcc22f80ff0902) (w 0x43c41285e51002 0xd3c3b140ff8562 0x1794400845f184e 0x43c07f82b1104a)) (q (w 0xfbc392412f800e 0x320442886c3125e 0x6de00388250bca 0x8fc3a28667146d) (w 0x1c9453c82b50bb2 0x1794617837b175a 0x2ddc0db8481104a 0xac408780ff025e))))) (q (q (q (q (w 0x59466040ff800e 0x3fc3bf8c2f0e4a 0x20043f9812f0902 0x43c15888250bca) (w 0x31e063882a81ff 0x2692087c16105e5 0x1354497412f8716 0xac61bd8a78836f)) (q (w 0x1ffa179c5e30fe1 0xd9c43943498bc6 0xd9e0038850869f 0x10cc5cb80a50add) (w 0x1c45d814a889f 0x21b443883388b0f 0x1c2ec866716ca 0xd5c1f682b1065e))) (q (q (w 0x175607f848308fe 0x17542ebc8d119f9 0xb2c64145d581fe 0x1df41818d750672) (w 0x10cc05f89b70e8e 0x234c333844707ee 0x1c66b89b90bb2 0x3fc2eb85d508be)) (q (w 0x1fea2eac0ff090e 0xc0c45583ed1ac2 0x1c07f84870eaa 0x38455245d58baa) (w 0x1a4c5ad886a8bd3 0xd4c61782b10e06 0x1c1bd842f07ee 0x180466b88528c03)))) (q (q (q (w 0x22ac1bd842f07ee 0x1c2ea80ff08be 0x1c5a300c0ff090e 0x121c3aa8c2f02d6) (w 0x17542eb860108fe 0x8c419b45d581fe 0x16cc1bf88aa8baf 0x3fc2ea86018b06)) (q (w 0x175654a84a481ff 0x181e1a983510ad2 0x6ea227c5d5089d 0xd9454f8437003e) (w 0xcf230ac4a30bab 0x1c37c462f96ca 0x177c2f1882a8c67 0x2074487877c8c8b))) (q (q (w 0x286444e87f10ec2 0x2d9419e8b690cba 0x26e2323c00708be 0x1a4020465599ba) (w 0x38c19687c30e26 0x84410685528083 0xbd4042804b00aa 0x10452d808f05ee)) (q (w 0xd6426182ad07e6 0x10bc4e78b93014a 0x2634669856d0866 0xf541aa8421084e) (w 0x55461380ff08be 0x279c24c812e8083 0x15d437783f70d62 0x1d3c3e683131746)))))) (q (q (q (q (q (w 0x19143e187cb0fa6 0x1560038a288097 0x15421482310c8d 0x1914195832d16ca) (w 0x2da46c18d7e810b 0x36b2047c0070852 0x1d8c40f877f1a2a 0x21424641558fe6)) (q (w 0x10422f80ff0096 0x1ca40b48746810b 0x10a6087832d07ab 0x212087c10f07a9) (w 0x3fc020804b0852 0x19643f9408588be 0x207c32a877e87ab 0x18ca214c0070626))) (q (q (w 0x25641958645011e 0x12c042848d0302 0x12e22f804101fe 0x1c4dc82031381) (w 0x1d8c378875a810b 0x9140428a8701f6 0x12c60f4085800e 0x1de437e8b208097)) (q (w 0x1c0b0877f0eee 0x1acc2b889e4811f 0xe2c4dc8c1b12de 0x1d4c3ad875d0407) (w 0x1c322808f0ec6 0x12e193804a811f 0x1f34097890b1641 0x1f0c3e587d30e9e)))) (q (q (q (w 0x354c334874c864f 0xcb404283d50852 0x23a042c0070c8a 0xc9c1318085065a) (w 0x15b424c80bf0492 0x1084213898d0866 0x3fc22f80410096 0x12e1dd8adc8083)) (q (w 0x2162ec82bd13a1 0x106613844d0081 0x1ffc19580850f61 0x1f144008645000e) (w 0x216020875501fe 0x2140b0832d0ee1 0x1043aa80ff0f8a 0x21600382028083))) (q (q (w 0x2c1a00ec01d018d 0x1d843be87bd01f6 0x2c02047c0070e86 0x1fec6d78717109a) (w 0x80e27f881e818f 0x2002131c2bb0e6d 0x309c11c43278bbe 0x292c3b742398082)) (q (w 0x292c3bb44298ea6 0x1114214838b0eb6 0x2e043b74429800e 0xcd43b5444d8ea6) (w 0x23438943358f86 0x1f2c3e9874f0f9a 0x206465485b2811b 0x11142e3838b0ae2))))) (q (q (q (q (w 0x198c44e88c111f2 0xc4c19d865d0cbe 0x1a3443644ff800e 0x5e4196808c8c8f) (w 0xf54306844c811b 0x197a226c5df1b1a 0xfdc19d85971446 0xa3227fc4ff0626)) (q (w 0x1c3ad875d0716 0x25645f8844d09fe 0xe9a146c1550bbe 0x1dbc3d783d501f6) (w 0x1ee2226c7530e6a 0x33c44d0873f0576 0x15c42cb44ff8626 0x230421485c707ee))) (q (q (w 0x13fc32e865f113a 0xaec5fa44ff8626 0x1d743938077018a 0x1c27f87470e9a) (w 0xcac0aa85df089a 0x23419a828d0302 0x56c11c80ff08be 0x2264678428d8082)) (q (w 0x1fec19383131642 0xcd640087550ff2 0x56c11c845f051a 0x1c2ef89b8851b) (w 0x20942f28202889b 0x55421488d3089a 0x273c1fb815b011a 0x117c0ad828d066a)))) (q (q (q (w 0x23611c8c2701fe 0x1c4a0aac5bf1c25 0x1f2c3a7876b1402 0x2a1c3d242038f86) (w 0xa3600388190ef2 0x8e40aa808d183d 0x1c42046c041184e 0x17ea0aac71b035e)) (q (w 0x12341e0823910d2 0xe8c4e78b571672 0x1066138041011a 0x3792046c7051859) (w 0x9fc02042398842 0x1f0c4b787ca866b 0xad405f8cf88747 0x170c44281a28783))) (q (q (w 0x23e435a86ef025e 0x11141888691113a 0x1c28d838b0aea 0x12042428a948853) (w 0x1f4421483f7089b 0x1f0c3e587d30f9a 0x10a632284b308be 0x1fb4246c2310f31)) (q (w 0x13fe00387f30fd6 0x3cc17e81dd05f5 0x230c0a88337043e 0xaf4118865d115a) (w 0x2144380870300ee 0x20743bb87b71032 0x117c19684ff12de 0x1c2b383f70c8a)))))))) (q (q (q (q (q (q (q (w 0xd9421b80bf0656 0x2dda226cb77089a 0x10a4195844d0baa 0x10a607f8041066a) (w 0x357a1c9c4810725 0x1ee43bc873f018a 0xe4c214444d800e 0x1c24644298082)) (q (w 0x1fec3fc8801091b 0xe8a214c3350852 0x1fa21d1c01d08be 0x1fc46c687ed186e) (w 0x8c440c44ff8fe6 0x13fc4b782918522 0x117c19588510d86 0xfdc1d1832d003a))) (q (q (w 0x10a4252898d13ce 0xe8e00380ff066a 0x1dc11888bd0f61 0x7419687710656) (w 0x1f1400387f70ff6 0xcd407f83a30fca 0x177404243a38852 0x1f343e187cb08be)) (q (w 0x23cc5e940858fa6 0x16dc2d98249056a 0x1bfc2b888970ad6 0xcac00387af1376) (w 0x12943f98d8d0bbe 0x1a4433f83c889ff 0x1c125844500ee 0xcb4148838b08ae)))) (q (q (q (w 0x3fc0428b7709fe 0x10419a84290746 0x2141958c0308be 0x1dc2042c33501fe) (w 0x1ec419688bd00ee 0x1f9411880070656 0x17743fb80ff0f8a 0x10a404287fb1002)) (q (w 0x21c3384085866a 0x170426a8c19164a 0x366c3e4827d0af6 0x1b0c37085a31566) (w 0x214446988c10cba 0x1e143d582bd1372 0x1f442ed87c10f8e 0x9fc00387cd0fa6))) (q (q (w 0xdcc242848108be 0x444042408796ee 0x7ac0d48bc68223 0x87c1108311061a) (w 0x230432e88ad1566 0x26e442887011b4a 0x8c408887c9065e 0x1e1c01683ed0f9a)) (q (w 0xdcc04385e912d6 0x10422f848516ee 0x1f1c3c2808509fa 0x1f4c3e885db0f82) (w 0x1a6a043c00701fe 0x3412088c4a30c2a 0x363c559823109aa 0x1e2c3f987ed0fd2))))) (q (q (q (q (w 0x26e446087e70faa 0x214437086c30cba 0x1cfa13ec007003a 0x22f406289591926) (w 0xaf40d780770542 0x1c40887b90ef2 0x324c26a8b908523 0x19746c1862f0f6a)) (q (w 0x1c11888510d86 0x1c6c0b287748747 0x8c41d18c2f037a 0x1bfc44b827d0522) (w 0x18c213ec007003a 0x1df44118ce300ee 0x1c04456827d0fe2 0xdcc1968007003a))) (q (q (w 0x444240808708be 0x1045bb8085066a 0x44615e8984803b 0x76043832b0039) (w 0x21e0d78cdb0ee9 0x1c4a13ec1650cc9 0x8c445e806907de 0x1f0c2ef83ed0f9a)) (q (w 0x1f4c3e480070f56 0x1045bb839301fe 0x47418d82fa8523 0x272c1d485430412) (w 0x16cc2178563145e 0x1a3c242837f06f6 0x214148848116ee 0xa04554411d8082)))) (q (q (q (w 0x21400e8b77023a 0x2fc13e411d8082 0x2eb44438713056a 0x1f341188007185e) (w 0x1f4c24085df0d1e 0xcbc6d2876b16ee 0x3fc00e811d0082 0x1ee200ec11d0656)) (q (w 0x31a08ec811035e 0x9fc3fd84d507de 0x2ddc30a87f7035e 0x20042ed80850082) (w 0x743ff801d0f62 0x221c1e08716810b 0x1dc40038c2f175a 0x1042408b77065a))) (q (q (w 0xc9c04280ff0f8a 0x3fc3e2832b003a 0x178c4b7401d803a 0x1f1422f86010fa2) (w 0x11fc22783f70f96 0xfbc5c740418906 0x135408886c7010b 0x1f240d783ed0f9a)) (q (w 0x1eac3e885e30c2a 0x31c2c18368818f 0x743e180411156 0x4c419b404181fe) (w 0xfdc6c18231088e 0x19aa063c007152a 0x111408080fd0712 0x106c2b483f7088e)))))) (q (q (q (q (q (w 0x4442d581b30ae2 0x12943f485af09aa 0x199c37288d3018e 0x1fb42ec86ff1372) (w 0x1ebc45583730d1e 0x1d4c3f582f31b1e 0x1f543c587e50fe2 0x11fc241845f0fce)) (q (w 0x1bfa063c007003a 0x22ec6af40fd800e 0x234400e4101800e 0x1d6c67b88188263) (w 0x33dc3fd4209800e 0x1dc104896f0eaa 0x33f4196824b057a 0x1c1b28437017e))) (q (q (w 0x1ffc4b7881c8413 0x22ac54a83f70412 0x31c23f848308be 0x74020813119fa) (w 0x1da40b08d5e8413 0x111434a8865065a 0x2a5421b83f7017e 0x1edc1c588ab06ca)) (q (w 0x117c10487b10e9a 0x7423f84830082 0x2aaa104c007018e 0x10cc2b7864b017e) (w 0x117c4b783f70bb2 0xe5c38e427d800e 0x20640b084d507de 0x9f43ad8777101e)))) (q (q (q (w 0x1df213ec4a5057a 0x1c3b0881d0caa 0x9f622f8cfd04fa 0x1c5a140c0071431) (w 0x58426a83ef072e 0x1dc43fb87fb057a 0xcb413e87550ffe 0x31c0988cfd0082)) (q (w 0x31e00e82091156 0x9f647c83ef1721 0x1ed43dc84d50e02 0x7445580c70f7a) (w 0x1c104813119fa 0x120c30a8356818f 0x82600e84a3150a 0x331c08886c70a9d))) (q (q (w 0x1fb43f484d50462 0xa4667e87f10f5e 0xc6e4088bd90e3d 0xd840f586270ce5) (w 0x87c0fd81ad071a 0x153411083c90796 0xcd6003871b00d2 0x882088c4d50221)) (q (w 0xcd40d781111b92 0x213446788f90636 0xcf432e86610cc6 0xac41f7892112b2) (w 0xc6a19ac37319fa 0x184c45683ef12b2 0x1d743bc80771702 0x1d646d587748637))))) (q (q (q (q (w 0xd840d7811086c3 0x21b432e86611076 0x1dc2fe4361857a 0xd843b0877d19c6) (w 0x33f419a831b0462 0x21b408886608637 0x1fdc3fd82bd035e 0x3fc455831b0ffe)) (q (w 0x4c41488cfd09fa 0x44600e80c70412 0xc6e1588b651491 0x1dc5c0827d0c25) (w 0x1354118831b0ed2 0x1d343da87b91156 0x33f408887b10f7a 0x31c10481310522))) (q (q (w 0x5ac38540c7803a 0x91c19681118e8e 0x31c00e847f185e 0x10600e84870082) (w 0x1dda063c00710a5 0x14b461d4131989a 0x9f62c181d68413 0x102148cc951b6d)) (q (w 0x181a020c01d0c02 0x1f2c3e885e3091e 0xfdc323431b8f86 0x366a19ac007152a) (w 0xc6c2b8833510b6 0xe2c02e87310596 0x1f0c3e587d10bc6 0x176003868f0f9a)))) (q (q (q (w 0x1741f782b10405 0x117c241847f1156 0x121c07f87c5003a 0xcac020405d803a) (w 0x984268405d80ba 0x212101c3650946 0x3ec0a6861311f2 0xcbc3b58da502c2)) (q (w 0x1f2434787cd09aa 0x7423f88ab0406 0x1743a787d10f8a 0x121c00380ff0082) (w 0x1804020832b003a 0x91c088401d803a 0x315a02ec3f30083 0x21600e89cf16ae))) (q (q (w 0x2dda07fc9510fe1 0x1c0a5411194d6 0x53e003814e8297 0x5420a6c0070299) (w 0x1c2244151800e 0x91e00384448407 0xf22158c0070895 0x1c1e5431b800e)) (q (w 0xd8600383c6866b 0x23da1b4c0070799 0x1c3324389800e 0xe4e00388e4871b) (w 0x182a1cbc007133d 0x1c4d343a3800e 0xf1e00386688783 0x26e21e4c0070bb1))))))) (q (q (q (q (q (q (w 0x1c38143cb800e 0x106e0038700879b 0x2732214c00714ad 0x1c4e04445800e) (w 0x11260038a2a888f 0x2f82031c00700c5 0x1c194444b800e 0x113e0038aee8653)) (q (w 0x213a22bc0071809 0x1c4dd4485800e 0x13fe0038ccc891f 0x25322b3c0071961) (w 0x1c50d4575800e 0x165e0038cec8af7 0x251a2d1c0071a1d 0x1c3cc45af800e))) (q (q (w 0x170e0038d488b7f 0x22f22eac0071795 0x1c30c45d9800e 0x17f60038cf88bd3) (w 0x360a300c0071ae1 0x1c6b04607800e 0x18360038d848c17 0x306a30ac0071119)) (q (w 0x1c6dd4619800e 0x191e0038bfa8c4f 0x1e5232ac0071b85 0x1c0de4659800e) (w 0x1e0038d5e837b 0x20a2332cd790799 0xa1c60346698bbe 0x163c0eb85b70ba2)))) (q (q (q (w 0x173429c853b06ae 0x271c2e6466d8b1e 0x1a3c1f688ab0b1e 0x19b2334c6690cf3) (w 0x177c40b466d86a6 0x1fcc03487248d1b 0x177c3f946918bbe 0x1aa62ef877e8d2b)) (q (w 0x1a3c1a983e11785 0x177c40f46b18cd2 0x1b162ef87248d7b 0x16ca363c3ed12cd) (w 0x237a364c5831882 0x19c0a746cf81e6 0x1b7e032814e8daf 0xcd2371c8650dad))) (q (q (w 0x10846ec46e9946a 0x35dc145859c8dd7 0x11c455b46ed93be 0x1be6649875e8de3) (w 0xb5a088c4730221 0x233c19a46fb8516 0xef41fa46fd8cba 0x20f40a646ff8ba6)) (q (w 0x1c0e07c8ba70e03 0x35c24b86eb0865 0x23d2382c1810dd7 0x2b8c414472d81b6) (w 0x13c458b47958f9e 0xcd23ccc5b90b6e 0xcac136479d80ee 0xcd2136c5b70566))))) (q (q (q (q (w 0x2f4c27b47a591ba 0x1fe607c814c8fc7 0x19ae20b809b0cd5 0x2e7a41ac1c30439) (w 0x24c01b80170386 0x53c0a68221043e 0x20e613c88650c6e 0x9b241fc40b1355)) (q (w 0x8e21b84330046 0x30f2420c58f13bd 0x20d430f48478a62 0x9b40e987e29093) (w 0xcea0e9c4330b72 0x20e6333833d1072 0xcda0e9c2d103a5 0x17cc0ca82b705fe))) (q (q (w 0x69c0d681df03ca 0x199c31b8221043e 0x79643283c883bf 0xfbc390415182a2) (w 0x121c455875f02d6 0x199c37782889097 0xf241b387cf104e 0x1f7c404832d0b1a)) (q (w 0x1dec41485df0f3e 0xdfc410872102ca 0x212c1b9845f07b6 0x5ac3af8b7707da) (w 0x16dc41342898e42 0x171c15a82bd0ae2 0xd9c33386ef0942 0x1eec3e782310792)))) (q (q (q (w 0xc4c3bd832f065a 0x117c649875f02c2 0xa2442588290bbe 0xdfc1f9882086ff) (w 0x199c1e442898512 0x56c144849686ff 0x5b468587208513 0xa243a081690ebe)) (q (w 0x1112144c15b092e 0xc4c678458d83ce 0x49e093845a9097 0x21362968b371875) (w 0x16442db82870ba1 0x2146621877c909f 0xac2429c49b1039 0xedc1d4441f883e))) (q (q (w 0x1a0c432814c876f 0xf841f9869090b7 0x9dc5e046919806 0xdc25781fb0132) (w 0x156c2b0882f097a 0x1a941588c8d0a06 0x19f446986b30da2 0x9de1c5849b0cf6)) (q (w 0xe2c13b86910635 0xc9c1fb868d0d2a 0x108c2d984d30802 0x1ac42aa8adb139e) (w 0x1914601868f07c2 0x9dc4e586bc84ef 0x273c2008423138e 0x1ac42aa8adb094e)))))) (q (q (q (q (q (w 0x1a3c1f083e70c8a 0x1e9436b42779806 0x55c354432780ce 0x10bc05f8359064e) (w 0x56c13b86ed0866 0x1b1432286b10aaa 0x300c1f0869507e6 0x125c56c8b5684ef)) (q (w 0x2b6c1f0868f04ee 0x300c32286b10aaa 0xaac5ed85d084ef 0x229c5d285b701d2) (w 0x33f458a858f0ca2 0x19041f0835304ee 0x19162f187d08557 0x20744138a591029))) (q (q (w 0x19ee2f188268ca3 0x3233ec5e51041 0x9543e6400d8bca 0x1a462f1881c8d1b) (w 0x1d8234ac5e30e85 0x43446a81730bc6 0x17943e646a98206 0x1af62f2875c8d63)) (q (w 0x1de2362c5e50ff5 0x1a4c62847a58bca 0x217e35c852a90bb 0x194a334c6690cf5) (w 0x1c8a329c6450d52 0x120c561467b8502 0x218e2f187bc8d53 0x21a615585e50fd9)))) (q (q (q (w 0x21ae243817f092d 0x29a421b80e91189 0x9545a0487386b2 0x328c09b86b10ba2) (w 0x9dc22a83f7092e 0x5e41f78cd09103 0x2a1c43988de910b 0x5f43d2871f0b16)) (q (w 0xaac13b81771a9e 0x125c0ad85e519fa 0x2226034833490e7 0x40c4a1832f0f71) (w 0x17fc19686b10606 0x5cc44486bd0d06 0x1af62f286c5092e 0x504086831f0d61))) (q (q (w 0x1af43d2818311be 0x19f420880a10156 0xfd41de83bf13c2 0x33f413b88870866) (w 0x21cc362849702b6 0xaac2c585e50e3e 0xc9c4be87a48143 0x56c38f80a1017e)) (q (w 0x32050c5e5092e 0x9dc57585d1063a 0x14d4006414199fa 0x17442e68a3f050e) (w 0x16dc0eb8cfd04ee 0xfbc1f48c2f0b1e 0x321dfccfd04ee 0x302c57a82cf041e))))) (q (q (q (q (w 0x29a446289e11a36 0xefc2c580a106b2 0x33f4155827710e6 0x266c2d8804e8143) (w 0xb34070800d0d3a 0x30bc67e827701be 0x264a027c49701d2 0x1e92166c591050e)) (q (w 0x116c07988df065e 0x13c21b897306b2 0x1c7c24b815b1bc2 0x13e05085e5185e) (w 0x25cc1ac86cf08b5 0x5dc07487a5086e 0x125c0ad804f05ae 0xb342f28c2f0e3e))) (q (q (w 0x13e13b8cfd0142 0xb3636a8ac70d39 0x193c06b89430f71 0x27d4015860f01de) (w 0xb343d2818318e2 0xc74079809f0d62 0x116c5be82fd0646 0x341de83b50ba6)) (q (w 0x19f42c883f509ee 0x23142db85b9175a 0x56c67e82ab009e 0x1c7c13b80a1092e) (w 0x65a006c5e5185e 0x27c1cd80ef01aa 0x174c22d8b7d064a 0x7641fa83bd076a)))) (q (q (q (w 0x5f416a85b9175a 0x6740cf84970556 0xae67e827703ae 0x54c19288870dfd) (w 0x125c155845b024e 0x25f44b9404f84ee 0x67c24b8183009e 0xae617802b033a)) (q (w 0xc6c05f86e30d05 0x13e033838312e6 0x1b4407088810f71 0x65c1ac860f086e) (w 0x3cc08f88df13ea 0x1e94027845b16fa 0x125c0ad802b02e6 0x1794617871f0142))) (q (q (w 0x340eb85830cfa 0x345a006ccfd04ee 0x266c2db81d70282 0x344d1858f1326) (w 0x28467e82ab04ee 0xae00e8ab6801b 0x9dc00688ab08e2 0x22ac4be400d8556)) (q (w 0x76a027c43307da 0x27242d9409f890e 0x3be1f68cd08143 0xd2407784711239) (w 0x14b44ce412784ee 0x1a3c00641418a72 0x342a8815395f2 0x54c13b41d984ee))))))))) (q (q (q (q (q (q (q (q (w 0x235c27889f082a7 0x340a9c1d902a6 0x234400641d984ee 0xcb432941db84ee) (w 0x9dc00681d901de 0x1a4428c82fd0716 0x76c49c85cd0ba2 0x7641a48277001a)) (q (w 0x1a3c211804e859b 0x13e166800d04ee 0x13c21f8cb3024d 0x1a3a027c00d03b2) (w 0xd22093c52d13da 0x1acc4ce86510716 0x108c28c8551099a 0x17442e983590c1e))) (q (q (w 0x1c8c18f83270dae 0xaac34783f30306 0x3bc0ad804f11aa 0x1a4413b800d0d52) (w 0x345404741d98952 0x11c424383490ec2 0x9dc34881d908be 0x32dc32282a1034a)) (q (w 0x3145b2800d0cd2 0x13c46a88630d2a 0x174c1f98c44811f 0x1914047852d092a) (w 0x9dc0778669196e 0x13c46a8695018a 0x23e006886316ca 0x23a0eccded0d1d)))) (q (q (q (w 0xa7c12481d90bc6 0x3145b28277001a 0x13c46a88630d2a 0x1b5c1f98722811f) (w 0x9dc00680ef02b6 0x23544318695018a 0x192446185e3009e 0x108c217408f811e)) (q (w 0xb36348893903b3 0xd6433f831b0716 0x3ec5c088df0c26 0x9dc077815b0692) (w 0x1a3c02788d500ce 0x23744fa42cf801a 0x2e141c180f30636 0xfb4167840108aa))) (q (q (w 0x5f43b0815b0d1e 0x6042f1872300ce 0x235413b800d01de 0x340778495009e) (w 0xd6416642cf84ee 0x19fc18d83350716 0x56c46a88750c26 0x13c19586450d1e)) (q (w 0xb3c04781db01de 0x1c8a047c277001a 0x4dc2e942cd8bc6 0xd242008def0282) (w 0x60c1668067011e 0xb3c0ed868f07e6 0x3bc02788d50556 0xc6a027c277001a))))) (q (q (q (q (w 0xe0c079808f90b6 0x2d0a09bc455170a 0x754254414189e6 0x75627988db03a2) (w 0x17320edc15b01dd 0x210434742cd988e 0x23e1c5808e859f 0x9dc0068153009d)) (q (w 0xbcc1668276801b 0x271c00688690556 0xaac179868f0b1e 0x125413b800d10d2) (w 0x34434827701de 0x13e1b38aac801b 0x1eaa0a9c0650299 0x9de67d87c90bb2))) (q (q (w 0x152155c8bf0ba1 0x5b432c42cd801a 0x14441da89ca85ab 0x173427888be85af) (w 0x13c42e680850b66 0x36a4662853b0b66 0xb5438a40858a7e 0x6a42ea42d587d6)) (q (w 0x14241d78a630456 0xf2c35981e718b2 0xc9e2ae824f05e7 0xb56042858f05a9) (w 0x24c41dd82070ba5 0x14ec61d43498a76 0x13c429f8da9198a 0xb3c16a82b50b72)))) (q (q (q (w 0x1f0a1cdc3e1001a 0x126c1cd831d05e6 0x13c41ab83490fd6 0xb5415a82c30b72) (w 0x1fa43c585450b7a 0x129c3f7858f03ea 0x331400680850b06 0xb3c1f0853f1b52)) (q (w 0x3f4369832685ab 0x1fbc24d878b0f86 0xd5c1a487eb0656 0x1cd416885b909e2) (w 0x1fa42a285bd05aa 0x14fc6d48cc503ea 0x160c253858f0ae2 0xf8400682cf010a))) (q (q (w 0x16e44588434810b 0x12f419484d306b2 0x1a9444b87e9198e 0x15c422783f701fa) (w 0x2143d782cf001a 0x12f216ac3e10fde 0xb542d984d3198e 0x21407e86a50fd2)) (q (w 0xb5600683e1059e 0x2b4585831d04d1 0x15a42b58d6319fe 0x21446285830bf2) (w 0x126c16a40ad87c2 0x13f425280ad0fde 0x2b616783e10fd2 0x12449c8471076d)))))) (q (q (q (q (q (w 0x1fac498852d0a22 0x12662383e1015a 0x12425386c913c1 0xf8405687eb0a5a) (w 0x58c1d34049859e 0xb5647c841a815b 0x106c02788f910f5 0xc9e233840485e7)) (q (w 0xf2a1cdc1610ea5 0xe0c10143a79792 0xefe1f6833e876f 0x16ca1f4c0ab0335) (w 0x1bec2dc44058986 0x1ad420d44358b66 0x17741b389bc892b 0x86415044cd8a36))) (q (q (w 0x13ce0bb88a689e3 0x13de6a783ef1155 0x9d429fc0950be1 0x192c19c829d0542) (w 0xf2411e82370cce 0x9d42f84237809e 0x6842c88c248aa3 0x15c428c870e8b17)) (q (w 0x17e60be83be8b63 0xf32322c2951a39 0x75465346498d02 0x12a4253819f0a5a) (w 0x194e23d8a3a8ca3 0xbde2b282f708b1 0x97c24f863f0c75 0xa7415084bd012a)))) (q (q (q (w 0x1a942d5857d035e 0xf2212fc6e5112e 0xe0c18d449f9a06 0x440f189108acb) (w 0x111c0a682eb0066 0xf2c32783cd1186 0x19a600686328c7f 0x123a33ec16b0606)) (q (w 0x30fc22c448f8ae6 0x5843b3469188aa 0x36c070869c8d2b 0x1ac600683ca8d53) (w 0x1d6a24ac4950a11 0xaf43e846bd82c2 0x1b3e006804e8d8b 0x1b563fd810d0f99))) (q (q (w 0x13e2371c9d50791 0x111227cc19d0a76 0x17741e6444584aa 0x1bfe00685d48df7) (w 0x1eec14486071041 0x19f43af470f865e 0x125c3908173045e 0x1e9619687cf07e6)) (q (w 0x9fc3af837f0ecd 0xcb43e782890f4a 0xcbc3dd82bd001a 0x22ac336427f8e1e) (w 0x1c8411784691052 0xa241f6868f07e6 0x9fc413832d0f9e 0x174c103851286ff))))) (q (q (q (q (w 0x318c4ab8d208cdb 0x13c17e88e9056a 0x209c118800d0c16 0x20842e1882904fe) (w 0xcb43e7828906fe 0xad468f848a8e1f 0x1c3c305804f11d2 0x8c413f8827001a)) (q (w 0xdfc41085c31052 0x1c3e19687cf0512 0x4fc60382110ba5 0x5bc277848b01e6) (w 0x1d042658a9f05da 0xaec0d282950b16 0x17543af82fd0bfe 0x115c30583c9009e))) (q (q (w 0x1c3c254881b03ce 0x209c006832f0f76 0x170c414823104fe 0x1f3c144837f1042) (w 0x79c2ea4211865a 0x301a176c7cf1036 0x2bdc2c8835709ea 0xad42e88c6312ae)) (q (w 0x182c02782fd11d2 0x170c414827f104e 0x6bc17687cf0512 0xcbc3dd82111026) (w 0x341bf88210462 0xedc3fe427f865a 0x774172847d0a2e 0xf342ea88e90d26)))) (q (q (q (w 0xbb413f845f0c16 0x8442538813035e 0x20842e182311052 0x1eec3e7800d06fe) (w 0x846144832f065a 0x8443bd82890a79 0xc14414847d0ffa 0x117c00687cf11d2)) (q (w 0x9fe00682890c66 0xd9c3198c5f1051 0x343e7828908d2 0x31e43fe427f84fe) (w 0x8443bd80f3021a 0x9fe118827e85cb 0x2c9a176c1e510e9 0x5c6838b7505fe))) (q (q (w 0x88c0a682270456 0x19740f388770712 0x17fc432863706ce 0x20821bfc00d0792) (w 0xdfa1dbc27f07ca 0xcc4032837f8526 0xc04692814c88af 0x219406582b70572)) (q (w 0xf241c4804f0c66 0x2fc5d244f5801a 0xba417f85ee8a7b 0x3562387c1491a26) (w 0x1c3c22383c71a0e 0x341e485ff0d4e 0x1c3e0d28bb28d4f 0x20243ef84571035))))))) (q (q (q (q (q (q (w 0x8443bd82890f3e 0x115e1db87210f9e 0xe7c3af83dd1635 0x5343fe80f301f2) (w 0x8443bd828910ea 0x1dec032865d1076 0x1943bd47a58422 0x7940a648138422)) (q (w 0xa24172881303cb 0x115c00682110ef6 0xb963e783b70e42 0x14b42e983dd0915) (w 0xcec414875f05fa 0xa241178ab50e06 0x343e782110ef6 0x115c3d282e500ae))) (q (q (w 0x20843e783b70e42 0x26a422c42e584fe 0x11ec58d83551866 0x1c843af8c3907d6) (w 0x8bc3fe80f301f2 0x219441c8d4b029a 0x20243ef80770792 0x8443bd82890f3e)) (q (w 0xede3f78821001a 0xdfe03b837f0661 0xae403680730d4d 0xcec19e84f50602) (w 0x1b600683670cba 0x1fbc1db837f1035 0x20243ef827f05ca 0x8443bd82890f3e)))) (q (q (q (w 0x1c0419d42118f9e 0xb961cf8d3a84ff 0x11521bfc0a30c69 0x89460b43b78802) (w 0x13d603b836888af 0xa8231ac2d316a9 0x59436f47018576 0x1d7e2a787788dbf)) (q (w 0x258a146c28d0ff5 0x2fb43ad47a58462 0x1fbe00683cc8f9f 0x20923fec4230821) (w 0x8c43f648138462 0x1ff63fe85b69037 0x13d21cec39d0a29 0x1dd2413c00711ba))) (q (q (w 0x2564319485b80ee 0x21a6189870890c7 0x1d743bc80770519 0x2b0a146c7ed104a) (w 0x163c155487388f2 0x10045c242ab86a6 0x10e4252487586a6 0x367a21ccb9b0812)) (q (w 0x160c2b4487b8462 0x22260f68bfe9103 0x2b82446c3551409 0x1794678488f8bbe) (w 0x1e4647087909127 0x212a44ac8e11c11 0x178c41b45e58bca 0x19560a186548bc7))))) (q (q (q (q (w 0x2d5a41bc3531c25 0x584381484b86a6 0x18662ee86188e07 0x174a0dec5e10379) (w 0xd1433548998a72 0x4de45f81368cd7 0x197444fc00d0675 0x123a450c14f1076)) (q (w 0x35c0e9448f8bb6 0x194117827e83a7 0xc7418c8c9484ff 0x22c615e8768915f) (w 0x276245bc4ad0979 0x158c21748b99066 0x1194230866e9177 0x91c0798d0088c3))) (q (q (w 0x1a438f48bd8562 0xaa6154856c919f 0xb5a264c5850991 0x3143d848d58a5e) (w 0xb2c3e848d78e6e 0x4343e148e18e62 0x532472c76f0fca 0x15ba27fc4ff191e)) (q (w 0x2002477c40d04ce 0x51418d485990b2 0xbce11f82f2828b 0x1eaa479c8b10ef9) (w 0xaf441146c58d8a 0x235405c48f58f72 0x1cbc0d7849e91ef 0x83c4f0449f8e76)))) (q (q (q (w 0xaf4447420f9a36 0x140c35b831a91fb 0x1de403b87ec8d6f 0x2be06880ae91ff) (w 0x238c3a783130fa5 0x103c133856c91c7 0x162417785d09207 0x2416217837b06ae)) (q (w 0x145a484c053027d 0x37a2485c5111b96 0x2a5c28a490d8742 0x28c0c9856e9223) (w 0xe9421984591726 0x247643084090042 0x249e39482cb0ef9 0x2266245889906ad))) (q (q (w 0x268a0d1c1a30a09 0x2682495cc2f07e6 0x1ac2497c747021e 0x1de459089339182) (w 0x1d1c455877f08be 0xf4688893596ee 0x10cc262826c9277 0x9b606b82d1086e)) (q (w 0x2274460844918b9 0x224c32e865f0c9a 0x1de456b826d021e 0x1dc449d877b15b2) (w 0x1d1c189800d12ce 0x9b6455877f16ee 0x112639482cb125d 0x56c385822f1135)))))) (q (q (q (q (q (w 0x1df43b886eb0e0a 0x2c8c37b86670892 0x1df43bf87470626 0x193c5bf8c5c8893) (w 0x1dfc3a387710d62 0x9b4224877b007a 0x117c4b388ab16ee 0x197402e833884db)) (q (w 0x16d2224c00d06ce 0xad447985c70ae2 0x24d435884491182 0x1dfc22f85df0626) (w 0x9b45bb87471156 0x155c097403d807a 0x17743b8876f0496 0xdb4208412f8eee))) (q (q (w 0x1acc09789f30842 0x117c3bb86190796 0x177401e877b12ce 0x4be455877f0ef2) (w 0x1df4125c3130acd 0x22ac3bf877b08be 0x11265bb8747007a 0x1d1c45583130efd)) (q (w 0xa5419b44c596ee 0x7742b08de30462 0xe0c51785150932 0x18dc32e8769048e) (w 0x1dc41e588d30da2 0x14643bd83c912ce 0xd9c37784c50b92 0x1774136803d025e)))) (q (q (q (w 0x117c455877f0ef2 0x16dc6938432825f 0x15c409783f70ab2 0x192c22484c50b8e) (w 0x117c1b383c90dde 0x9b401e877b0ed2 0x22ac3bf87790bba 0x117c2b3877a825f)) (q (w 0x4bc01e8ad90efa 0x1dfc18988ab0efe 0xf65bb87471156 0x1d1c3bf845f0495) (w 0x1dec455877d16ee 0x171c2b885fa825f 0x17741b386ef0626 0x1dfc22f812f0ef2))) (q (q (w 0x2ddc3a3803d1156 0xf41f0804a825f 0x171a097c12f04db 0x1d1c22f85710626) (w 0x17741b386ef16ee 0x9b4455877f0ef2 0x1da40d784bc8893 0x1dac19584d50932)) (q (w 0x17ec193877d0d36 0x2ddc3a389670ee2 0x106c42b803d0eea 0x22ac3bf87790bba) (w 0xf6097844904da 0x9b401e89350eed 0x1edc496881c807b 0x11261c5831a84db))))) (q (q (q (q (w 0x1f1407d8cd70e9d 0x13b445544c59996 0x156618187528aaf 0x1c422dac1e70bd1) (w 0x36043d845c982ca 0x177e13e82908bbb 0x256438f81651071 0x1e6c40387dd001a)) (q (w 0x1d8424287588c9b 0x5843ae465f8eba 0xc0c2f4469b8ef2 0xb2c39346eb8206) (w 0x1c162aa8ada8def 0xae45ba8d330bdd 0x70c25e489b856e 0x14d4336489d8396))) (q (q (w 0xef61de8c3c8cdb 0x101c2b68b050b6d 0xf745978b090b0a 0xa1c14843dd873e) (w 0xa1e68d88c504fa 0x2352148c4891a69 0x126c3e44407951a 0x308c3db44898f96)) (q (w 0x24b60f3886691ab 0x1392497c00d0791 0x2d9415049358d5e 0x24f631681ea9277) (w 0x1fba4a0c3ef12cd 0x83c14349479186 0xf8c1f08958841f 0x1c7c0b28778850f)))) (q (q (q (w 0x17262e487689293 0x5944a6c5f90e0d 0x434158495182c6 0xb5616a854e92a7) (w 0x1c844abc0651071 0x255a3bdc7df0ef6 0xc4c3ac47df845e 0x8940274957902e)) (q (w 0x25964ac804e92bf 0x34324b5c7df0791 0x894109497b82fe 0x22ca109c33d0672) (w 0x35c4bfc04102b6 0xfbc0e24981821e 0x5160a28202838b 0xc3441c82b91a6d))) (q (q (w 0x182c1e4804f0622 0x8c402742038462 0x261647180549307 0xb1416485a71861) (w 0x2db413a8d2e8b4f 0x17842d58c9f09c2 0x19bc2d385270ae6 0x123c36186d30a4a)) (q (w 0x1d5c1b380fd0ace 0x18642f087510e92 0x25a454a44e18ae6 0x113c1fb83f90eaa) (w 0x17dc20986a1093a 0x123c13c852716da 0x1d443a487570ace 0x15cc30c875b0bc2)))))))) (q (q (q (q (q (q (w 0x17842d685a90396 0x1b821fcc573090a 0x151432f83f906ce 0xfe63b085730bc2) (w 0x137c2d583330a9d 0x6dc24e44858bc2 0x1c2453285ef0c3a 0x1d243ab8c1f038a)) (q (w 0x1d1c3ef8708836f 0x6dc0ad81770302 0x1c9c1d3844f04ea 0x1384209843b082a) (w 0x1b0c3708527090a 0xd9c1e48567091e 0x1d243ab861907f2 0x15cc2de85e10ea2))) (q (q (w 0xcac3a641b78ec2 0x8fc23482810e9e 0xfe60ad81810e12 0x6dc1fc845f092d) (w 0x10a43a943f98ec2 0x19d433883e3075a 0xbcc5b98b250e12 0x1d243ab82930c5e)) (q (w 0xf34340865d0ea2 0x1b8464f843d0876 0x56c2b985e106ce 0x6dc22f8727092e) (w 0x1d841fc86f70746 0x1d34195898485e7 0x1bdc24b815b05e6 0x1d842de85e107f2)))) (q (q (q (w 0x2e5a0dbc1b708be 0x29b2179c1bb085a 0x277c1ab837b1176 0x2f921bdc3bd141a) (w 0x2cba1decc97192a 0x16da1fcc01d140e 0x100c2c284330552 0x1a3c1f68bba8553)) (q (w 0x10f655489ce8853 0x22042b5840d1669 0x1a72242cd1b0b06 0x10ba26fc7a90b86) (w 0x13242174405880a 0x123440e44c986ae 0x13861728db4891b 0x1a292c00d1305))) (q (q (w 0x11f465145a7818a 0x1eec19582108bc3 0x8ac163804e8423 0xb1e0068658809f) (w 0x1c843a0861982da 0x84615d82108cb3 0x208232cc7410cb2 0x341b3465f9306)) (q (w 0x1962338c65d0cdf 0xa24006865f07e6 0x1be2108c7410422 0x196627b88290626) (w 0x8bc41083f30e41 0x1964108465f8462 0x1bde19688e88cb3 0x1bdc243832d0f29))))) (q (q (q (q (w 0x19643bd8177092e 0xf24404879f0c66 0xa2400683670cba 0x22a108c65f0422) (w 0x25c1584025804a 0xf343498107088e 0xa2628685d28117 0x31422382e3053d)) (q (w 0x24e2158c3c90c96 0xb8c1e3450d8b96 0x172e006844700aa 0x158232cc32f0e5d) (w 0x179c314825107f6 0x14ac53186b90d76 0x7fc0e4854704a3 0x17541bb8035002a))) (q (q (w 0xf2431b8c770446 0xf2c368841b10ae 0xfee24d8495075e 0x127a295c97b0e0d) (w 0x26c42b5824916ca 0x176c2b885730422 0x1c1a24fc4a50e86 0x56c1f9833b045e)) (q (w 0xcee2e3845f092e 0x56c0b9896b0e51 0x151e39c87330e56 0x1c9c4bd8707077e) (w 0x1974377833b0626 0x1d0c2ed849f06ce 0x8bc295449f8e8a 0x13741898ceb0e4e)))) (q (q (q (w 0xcec04a82750196 0x1bbc43f82a10b56 0x199c31b864b0dc2 0x1ccc39583c906ce) (w 0x1ca40d785db0e72 0x1cbc3a2832d16ca 0x30b219dc7430656 0x18ca295c4091206)) (q (w 0x89c188897b12a2 0x25409985f10e4e 0x21fc15084db09ba 0xd9c07e864b04be) (w 0x1ca429587370792 0x15f4108832d16ca 0x6bc19d85710ae6 0x176c39c87330e56))) (q (q (w 0x13f416f87430e8a 0x1cec24f832b0e5e 0x97e1f084288267 0xf8419dc3ed0095) (w 0x126c29485c48853 0x113c23186ef058a 0x18cc02a82350476 0x1cdc2b983670ace)) (q (w 0x1004108870707ee 0x97c0ad83f3087a 0x10a424b83e10d1e 0x176c0998731060a) (w 0x1d142a2872b0e86 0x110c18d41338e76 0x5cc394806713ea 0x8d60ad84670e4e)))))) (q (q (q (q (q (w 0x25bc1c185110e79 0x19fc4698235048e 0xf2420d83cb10ca 0x1c1c1fb8737138e) (w 0x342008423094e 0x1a3c12f83f3087a 0x1cd40998745092e 0x8d60ad89d08267)) (q (w 0x1962099c33b0265 0xf84099423b8bb2 0x1d14233824a8267 0x1c9a123c2110e86) (w 0xfcc38382470a8e 0x91e3a187450bb6 0x1c9a19dc6491811 0x125c22f84810496))) (q (q (w 0x8443478743048e 0xc4c6ca42478e8a 0x1ca211ac467046a 0x8d439381730bfa) (w 0x125c3a283f30e0e 0x15c4219800d017e 0x277c56c86ed056a 0x8d609982471aee)) (q (w 0x8444a837f0d45 0x1cdc4b384010866 0xf9c1f6868f046a 0x2ec19d8736846b) (w 0x91e2ed87350e7a 0x26344be88ef1859 0x91c2518acd0766 0x1d0c219842f06b2)))) (q (q (q (w 0xfb411a8a0d0806 0x1d1409983e10d1e 0x8d623883f88267 0x241405282ad04d1) (w 0x37b420182850866 0x8d611a868f07ce 0x174a123c13304be 0x14643938731063e)) (q (w 0x23c35b80fb021a 0x2e439e849b0716 0x844077815b0e6e 0x1cec1aa8247094e) (w 0xfcc383872900ce 0x1a3c23f83e10e6a 0x100409b408f8266 0x1ca4033808f026f))) (q (q (w 0x1cd41a980ef02b6 0x1a3c1f9870707c2 0xd4c560408f8266 0x273a125c68f07c2) (w 0xab634783e106a6 0x178c28181fb04a1 0xd6c1ae84650066 0x2a4c33386d30d6a)) (q (w 0x3f420d833b12de 0xe2c24d84950792 0x118436d8b1884a3 0x25bc12886d306b6) (w 0xab41fb80fd0676 0x1cdc05c873d0936 0x27c393800d0496 0x1cd41f98707011e))))) (q (w 0x1a3c1aa841307c2 0x1ccc395873b094e 0x56c2de85450e72 0x91c108813301de) (w 0x11f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1288072926284996630),(5,98967590600843),(6,129),(7,657604719695413264),(13,1171591),(14,133605495619790),(16,1720455),(17,9187514477789003972758),(18,370271081194294296269087961412092477669382),(20,85772108693537),(21,121510666289353),(30,121509457936414),(32,86871888756769),(36,139104932995150),(37,126458669940936),(39,70371495903257),(42,70372771168288),(46,132501755625505),(49,1504258905692315655),(54,2028436574840827119644608366379039),(66,1139547611097129038),(67,8486213926214093299735),(69,4722776351119813894163),(70,945855989319712920),(71,132506587430936),(79,16979845277),(80,1121530463070601422),(86,4722636729085937795097),(87,7748434236364347834515),(88,121510330359961),(92,76473450479738995181469900),(93,8966171582546465898696),(94,64078972100324597892792456),(99,576511335945879578),(102,14462490561363849658374),(115,117108727079065),(118,6789217058629136621718),(119,16980517024),(120,129207784546506),(126,3440768),(127,9298276038911934242894),(128,23878351220444054044270614),(133,122407096840658888262115334),(135,86871888822305),(136,133056410919069),(137,1825580289944514897476308764278790),(141,1094495670428213395),(142,1080990366620844071),(147,139104530342123),(151,1089992619281596446),(152,8634058098081557733406),(153,138554639581208),(154,120410617782426),(155,626463856426240058804872142862),(157,56825306493165181198278796),(160,136905372278937),(162,856755455886031752330605764639),(165,1288047087694594070),(166,1288047087694594062),(167,1288047087694561294),(168,576477796478664718),(169,1288047087694594065),(170,1035927979517337616),(174,8855148809893817745441),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(209,60150102410084754279964678472482504744),(213,13208413748962376736809),(218,10847144912192706764806),(219,9150287690829002579996),(220,1040455772629557383),(221,1040455772025569414),(222,66528037625904),(226,14698152081),(230,16175030432),(231,76171514199766513923932342),(232,136904701657257),(233,1121528264047124633),(234,1139547611097522345),(235,16712106153),(236,16443416774),(237,16980516897),(239,71947061667895796344796043814839140366),(242,576478346570055694),(245,10994736881380184383498),(247,8670987648019868516461),(249,1062978719843827884),(256,1657395039200321581),(257,21270183513563784884468148630477594642),(260,1139543212648104124),(263,139104933011676),(264,1982578),(265,792352958149339777471309348896),(282,139104530342119),(283,21269960407058144420950095176262762528),(284,133605495578802),(285,48060409716397297771937806),(288,9335137998015349203089),(290,74960116142588953004081182),(291,133606837256216),(301,11289668611578937106450),(302,282280554095039643588122443794),(303,16309428454),(304,13289054375),(305,981868287690743863),(308,837769598330101906),(309,1089971177462849682),(310,792356587177355434948380983328),(311,3772926850426921886609963504558111),(315,747786514375157185347024453646),(317,2434178864865948503441732438204450),(318,139104933011625),(319,4722636716441554075665),(320,66524144861216),(322,139102986346675),(323,1695793),(324,9335043406478376927403),(326,5111761502069282085066998115336224),(327,87421308977176),(328,1139544310683238557),(338,16309264603),(339,8671010170416454492330),(340,136905506857146),(341,1139547609620979900),(344,316931088352774505984667410457),(355,3758358545),(358,4026990624),(359,139104932995303),(362,70376328331312),(363,1062978719844090062),(364,981871590655082529),(365,1441222253261094929),(366,76171514204273410408284304),(370,1058470171944542347),(374,4722776342873476685838),(377,601708682897543649348914659462),(379,9039999091788108751027),(394,2515266397298923014271456770277404),(397,183623744045070),(403,8965694149300729634845),(404,4722884455657577693222),(410,183623744012302),(413,576519582283063366),(415,13423083677),(420,9335137998015013953709),(423,13490135175),(431,1468216364308684806),(432,183623744045126),(436,1504245711217672206),(438,15503843475),(440,1035941177348767878),(445,1121529914053157040),(447,120960977133715),(450,57491443542417847953778846112267059206),(452,576478346570022926),(454,38687692479194765440761870),(457,68722698223645),(458,1139531116141191322),(459,16926990841650492131688462),(461,927827290380050463),(462,1062978718434410635),(465,563016481593032760),(467,576524531696025650),(469,8634062630277010899082),(473,1094498968359362743),(475,120960977641674),(476,129207784546474),(478,9187564043223227007144),(479,16174547101),(480,10551803340134145040406),(483,576491542320398358),(484,3539072),(486,3506304),(488,71032730763035317487394954),(490,1135020366264647741),(494,9187573055923731259599),(495,14228775057),(500,950359037580492934),(501,16174973073),(509,1427416491869816153541429444918280167153254434),(511,1522266157712302098),(514,1121530463137849554),(515,1085496717980844237),(525,3473536),(527,1292583126337929242),(536,115462211027079),(538,1121523862779265176),(540,8966171582544116768918),(542,15436759246),(544,132505781616656),(546,4722884429266077171738),(547,576478346570055702),(548,1504261105521385486),(549,68723436568618),(550,708174244735740890134583304224),(551,576524531696156754),(555,9335137998015349202993),(564,68723436552224),(573,121510733349021),(578,76473745663672971687313590),(580,8634112156672665083962),(581,139103053611165),(582,1117021358837923953),(583,563016481593196636),(584,1094495120203047116),(585,13892845725),(586,576519582752784426),(590,194620672491619),(592,1441220604195176496),(594,15705358563),(595,16242229475),(596,16242262243),(610,8043618172539943247899),(611,9298140900131283918875),(612,9187573050424495276232),(614,563013732679901244),(623,76171181730478439482744864),(624,1058470171944542394),(625,13282160193960348811304),(626,13282196226605859799080),(628,132506654941367),(632,11437233557518913028111),(633,139102113751193),(634,1504245711217672223),(635,16979796113),(636,9335169526511208628397),(639,86446239720617418101612558),(645,9187577560622870356153),(646,76473561187229983072297136),(654,576517380843585550),(658,7583760416),(660,277331515939561726010775109666),(667,1058458625931436205),(670,15503843351),(671,2312442300355490579888528234397719),(672,9298244509314483322985),(675,5940558740447446630417),(680,2312442301262406305528384630046738),(683,1139547610560651485),(684,927827290380279867),(687,8855491084563197567006),(690,183632065585166),(691,563016481593065532),(698,576493741612089370),(700,13651153627726985224245),(701,601692661014597148005957599258),(703,91284894117785883143143462),(704,921139219441970303187357696050),(707,16926990787607296603275286),(709,9335174029561348718773),(710,576519580135342106),(715,10551803352778528759833),(716,9150688575525389566132),(717,1117027414004105366),(718,1135041812513841332),(721,63145347830456800377835441619514777626),(723,10551893424771143295001),(727,576519580202524722),(728,931042139757982528365619109949),(730,576519580202524698),(735,68727060914224),(737,68727060520992),(740,819742003264143393),(741,2176968032515577339926),(747,1441222257086529592),(748,576517380843634702),(750,8043618185727237677083),(751,1139547611231322284),(752,1139531115805499549),(754,1441220607818858525),(755,14351864145614343323654),(756,576493741612023834),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,16174522521),(765,1121530463741853896),(766,576491540709556241),(767,3547451),(768,562999985160060959),(769,3318025),(770,3481873),(771,66528037232672),(772,282270278373146871828672757766),(773,7583793184),(774,4722884429816101527578),(776,2547999),(778,1771076599854733148174),(779,4722722284834474115089),(780,3758301201),(781,14794739135668052885538),(782,3187043),(783,50180425894264476946820392258879422498),(784,990912328437547147),(785,3186987),(787,86446239720610821031845910),(791,96723215973969597569564704),(792,166033839407118),(793,70372771102752),(794,1139547610493132953),(795,3547439),(796,3186995),(799,11693206324639258850398830625206598190873434079250),(800,1736911),(801,76171514204273412019036360),(802,59822521210098784730594229708680224808),(803,510087517066062512720043040790),(805,3547447),(806,15975961310915394265102),(807,3416379),(808,9335142504913243177129),(809,8670956116774760177821),(810,86446239810705903323439126),(811,1612345298024710199),(812,87421375397912),(813,80273610948675),(818,4722776328030002585614),(819,3547457),(820,4026925088),(821,2028471242300489109506482273075206),(822,1139539913509404845),(823,413),(824,321),(827,3318099),(828,16980582641),(829,9150233609146070204432),(830,32438814482449),(831,3481935),(832,3514703),(834,3187027),(836,711649014735487006),(838,8855274888140710928435),(839,1974484),(840,66499000698567076326113426),(841,3514715),(842,11806492700365767827485),(843,1035908187906162790),(844,1058466323049701515),(845,1080950782457413665),(846,1080944184179867760),(849,684627416971264024),(850,3449191),(851,1115127104275570395223909618900013957127421958),(852,1080964526017429616),(856,416),(857,3416427),(858,3481963),(862,1053928081825472543),(864,702641815480746012),(866,1116994974383554617),(867,16175046875),(868,1139547611231822045),(869,1116972981198831736),(871,3758489632),(872,3416435),(873,3449203),(874,8855419042361449373723),(875,10551893412126692392977),(879,157232243326993),(881,576490992228941846),(882,3449209),(883,127007486197902),(884,183623743627278),(885,576510784042254365),(886,9298280542513911357651),(888,139104463069385),(889,11585118278274758623261),(890,93700606493217119598936114),(893,28723617905),(894,176476918431758),(895,3221569574),(896,1396146123604959254),(897,38687803159658657807998990),(898,1135044011469906035),(903,127008761307175),(918,14295687315),(933,98968060395688),(943,111230030553340381506175006),(947,11806492700365767835677),(961,819735405792378934),(963,837749804301860922),(964,2454431560583041301546289728946210),(966,927821796849270862),(968,1053963273782313099),(972,1121528812528042168),(974,183623744012319),(976,1720343),(978,202318529044587),(980,1134987379708313724),(999,916146356987535491015058538524),(1007,1072094763337013057207394361361),(1009,1080992019109970070),(1015,428),(1020,10551803340134145040398),(1022,9187568539678109270162),(1033,138554572242993),(1037,131955220398129),(1043,2914918868503589281814),(1046,16309248198),(1047,196819561537603),(1048,196819561537571),(1049,113813011112078),(1050,1360118426768850985),(1051,1121529913986040021),(1052,8782600301256811027694468970307598),(1053,3383583),(1054,2629919),(1055,1040451924338589843),(1056,1139547611097522389),(1057,1139544312226996437),(1058,10551947470165694996502),(1059,9187564045425672847533),(1060,50180425894265383714990096123265630242),(1061,126458669998286),(1062,1139543212648005808),(1063,139104932823221),(1064,9335137963375833579550),(1065,9150638968851158327395),(1066,594245071879327059109264850984),(1067,3481959),(1068,9298212975317508284491),(1069,1035914782559559695),(1070,15827788350986566361114),(1071,14315231909132372639788),(1072,133605428519114),(1073,1080943083996545056),(1074,3547423),(1075,1360143716006101034),(1076,702640715096104976),(1077,16979828881),(1078,175929444204576),(1079,3948013091777675517969),(1080,1080949679992578107),(1081,9335169527061702992077),(1082,139102919499930),(1083,1360145915297792014),(1084,91282533294887394091450382),(1085,1080992565912018987),(1086,1094477525801844870),(1087,1396182408629731366),(1088,1139547611231699154),(1089,1135043461982617785),(1090,16979845265),(1091,1646742),(1092,1085496717980688557),(1093,1085493968262193286),(1094,1139544312495554773),(1095,1441220604195176480),(1096,2629947),(1097,175929444237344),(1098,990912328639283339),(1099,3449143),(1100,9335137985368885264541),(1101,960732748074450556284108587042),(1102,1612345298024603689),(1103,175925887369248),(1104,2213825479221526577166),(1105,14228775116),(1106,16980353231),(1107,16980238496),(1108,14832853199),(1109,16980353224),(1110,3481903),(1111,1139535512979595432),(1112,819742001720664094),(1113,10738647185),(1114,3383607),(1115,1612345298226266150),(1116,1067469673812541582),(1118,856711332602670283501880361034),(1119,139103053766856),(1120,3416445),(1121,3514655),(1122,139104933011640),(1123,14698070163),(1124,1139547611231699122),(1125,1094504467595583658),(1126,4722636725238116909070),(1127,1080943082922958863),(1128,16980517085),(1129,3416411),(1130,8634112154473641828406),(1131,8043600154838469697559),(1132,139104932995256),(1133,139104933011688),(1134,2744607),(1135,2914900833214291722257),(1136,1116994972370288697),(1137,138550948626493),(1138,8043708259925788049435),(1139,1035930179346415677),(1141,11437526324480443850790),(1142,13208413754460270542886),(1143,133605830910099),(1144,8633787858466026315806),(1145,1116992773749678110),(1146,1117024661197946937),(1147,9335137998015014060238),(1148,3481969),(1149,1139539913106604205),(1150,11806479223651947700256),(1151,1080977170870697999),(1152,101716705247376),(1155,1035947773277192231),(1156,66498484090639526938230929),(1157,1058470170803470504),(1158,986402131270672523),(1159,104576031414278396255133725),(1160,8707921659766699933834),(1161,264949393987766173110248816646),(1162,9298275992726473170974),(1163,1360145915297710094),(1164,1117021357562339383),(1165,4722636725238385344526),(1166,133606435160283),(1167,13651153631026661179442),(1168,136349642858551),(1169,1117021362931564587),(1170,132505379922124),(1171,1116979579207491614),(1172,129207784136843),(1173,13825712273),(1174,11142315362309506523184),(1175,432),(1176,1139543212648317098),(1177,381),(1178,15053083657681976754216),(1179,8966171583096624423118),(1180,1139544862318485724),(1181,93700901424933019733770262),(1182,14905446625006609326090),(1183,115462009725075),(1184,14832853137),(1185,11585073225236054728730),(1186,139102986403949),(1187,287),(1188,1080950781652107297),(1189,1139543208487010334),(1190,1085453831522942992),(1191,1914089222441812010),(1193,12765556771658043711519),(1194,1058466323049865370),(1195,1135033560404377661),(1196,16107307057),(1197,14020088508102268911676),(1198,13893181590),(1199,97315369451552),(1200,133605361270938),(1201,1657393389933256752),(1202,1080943083996512288),(1203,14832853192),(1205,38689315873739144752783377),(1206,14094131347),(1207,4722848418613416312911),(1208,115462614106247),(1209,14228742294),(1210,121510196510920),(1211,1135044011537268948),(1212,10403102867),(1213,1286289),(1214,14765252759),(1215,86871888805921),(1216,100615918420001),(1219,1679520),(1220,16309248150),(1221,1139539913039519931),(1222,133605831188693),(1223,1094498968963555482),(1224,120410617389210),(1225,139104597270716),(1226,819734300642762767),(1227,15503794342),(1229,139104597278893),(1230,8634067138824709456076),(1232,1441220603993653277),(1233,131955691208861),(1236,7785453852792479875210),(1237,127007687565462),(1238,1139539913509396685),(1239,1139539913509298381),(1241,14765252761),(1242,1085494518957400233),(1247,14094360755),(1250,13208413754460270772294),(1252,128108541395150),(1253,8707921672962785788108),(1255,126457931743432),(1257,16309248205),(1260,15906537672),(1261,136350113136698),(1262,132504976867343),(1263,136905574195431),(1267,9298276039463033012434),(1268,7302553858654636807934968194465862),(1269,139104597410005),(1270,139104530301141),(1271,1058466323251216591),(1273,15503868111),(1274,10551893412126692425745),(1275,1441214006856777753),(1276,14295441555),(1277,127007485673606),(1278,16308756627),(1279,133605831123122),(1281,9298240006262598221958),(1284,202318730371180),(1285,15089999657227509891106),(1286,1121529914053157077),(1288,104576695564619044209549341),(1290,1657395039200706577),(1295,120960976576539),(1296,127007687368839),(1305,9298240006267967471818),(1311,76473745650166570851860680),(1312,9335174027361318961352),(1313,76171182131347190535807180),(1318,1139543212648267957),(1322,7383693401798483610300883088785451),(1325,14094164121),(1326,9335137998562219237521),(1327,1666456664415027250),(1329,307042983687456028022492430370),(1332,133055538430150),(1333,133056410894537),(1334,132506655146185),(1335,1666456664482406450),(1336,136904701657289),(1337,13289054361),(1338,15503794326),(1339,132506990485680),(1341,16309198998),(1342,15503401095),(1344,1094504467595583690),(1345,16174530575),(1346,139104530219221),(1347,8855419025868774957083),(1348,1378133375638200343),(1349,111838108835827811588194388),(1350,1085496717980950733),(1351,1630361895557636173),(1352,13318999609771288756258),(1356,1094503916765421707),(1357,1058466873409265803),(1358,1058466873409495179),(1361,15503376519),(1362,13490110599),(1364,1720521),(1370,1441220604194979857),(1371,16242131145),(1372,679959),(1373,1666466566462398514),(1374,120960977158219),(1376,1035948325114331336),(1378,136901546647657),(1379,15503450247),(1381,1044962122311057576),(1382,133605831123130),(1383,1085496717980852429),(1384,1121528814004502732),(1386,15503646855),(1387,1135044011537268957),(1391,1058472916629209118),(1394,9150625492688973152376),(1395,828762947891413043),(1398,138555177189577),(1401,13208990287230585585702),(1405,97318256050320),(1406,76171514204273412018962632),(1407,129758144053347),(1409,601707171482019217629267410998),(1415,11584825526706189361181),(1416,1058470170803519626),(1417,136903493353653),(1418,1139547611030405333),(1422,9335169527061300281544),(1423,133055538389193),(1426,15089945614031377539106),(1429,136905506963669),(1430,1094495119531794579),(1431,16174973135),(1433,1094501717742616780),(1435,1139543212648112304),(1437,1338782651207984607975840436797446),(1442,136904701190297),(1443,626472622208523650349258932396),(1444,5903674262249538740366),(1446,119860660609139),(1447,14094557385),(1448,133605361311945),(1449,139104932528309),(1454,1139547611030405327),(1455,116009685147786),(1456,13892763783),(1457,2150183023526277184971203076702218),(1458,136351656902713),(1459,1094503917571096746),(1461,114852675792881974466011165),(1464,8043600130098720235574),(1465,1441220608355901472),(1466,1747451634491203618),(1467,14832697501),(1468,1819509228529131554),(1469,7859263322892843270280),(1470,120960977551507),(1472,10551947455322220896270),(1473,14698111123),(1477,616564261504849560192244039702),(1478,777497073694674804765800972314),(1481,98416425255046),(1483,8966135548799832473746),(1485,133605831172274),(1486,133605831172277),(1488,8966135553747634798738),(1490,15503843478),(1494,16711753912),(1495,1135039063399309484),(1496,1139514620849135674),(1497,127008761307302),(1498,120410080862362),(1499,986402131404865678),(1500,127007821758663),(1502,1040455772629549190),(1503,1058470171944542378),(1504,255045873673483131460744527882),(1507,11031603344631304355874),(1510,11437499272096421175334),(1511,29922832695026112912244742),(1514,11584825526706189508647),(1519,136902688047254),(1521,1139531116543705242),(1525,8634058074443668545626),(1527,9335174031210683580598),(1528,113260302041103),(1529,576504185160458262),(1532,134156727894235),(1534,8855274911783164182555),(1535,1085496717980573866),(1536,136903292166328),(1542,133055739748507),(1543,810742502202261534),(1544,1094503917571063974),(1545,1094503917638443174),(1546,1139539913509134509),(1551,1135026967093182620),(1552,1139547611231781052),(1558,945855987910377618),(1559,1736849),(1561,1058466873409249419),(1562,9335169527061702738093),(1564,1974473),(1565,139104060244156),(1566,1121528814205984944),(1569,9335174030106943537182),(1571,139104933028081),(1573,139104932765865),(1575,1139544862318485692),(1577,11585690271164783878194),(1578,990912328639144093),(1580,1630362445917470779),(1581,1802273),(1584,1466515),(1585,1139539913106628796),(1587,14698152093),(1588,15772262570),(1589,927841589400092687),(1590,1139545409590984885),(1591,9298276039463032750258),(1595,13208386729564038815782),(1596,1058466322848104590),(1598,119860593516682),(1599,9150666051479267508390),(1600,9298276032309361516649),(1602,9298240006267967209642),(1604,9150639029324163661929),(1605,1116991675178483832),(1606,13355924648408021327914),(1608,6715326496793754263686),(1609,10537345169),(1610,124806650757288),(1611,98967590600871),(1613,9150404784419448447030),(1616,16309248135),(1619,9335169527061367193780),(1621,139104932765880),(1622,1080950781651591198),(1623,120410617364555),(1625,16175030483),(1626,1040418382992457758),(1628,133605361016971),(1629,15503958223),(1630,15503794359),(1631,810742502202212376),(1633,98967590625448),(1634,927840490828922958),(1635,1035941176207327271),(1636,136905372401833),(1637,981870484633411611),(1639,9187564043226314096808),(1642,1053944579600334891),(1644,13893034119),(1645,8486186851288941322263),(1647,810742502202146832),(1648,1035926881885814886),(1649,1117019163639873575),(1650,133606300934298),(1651,16309248201),(1653,411077715929231053555777610326019267510278),(1655,115460734533766),(1657,11806492700915456532505),(1667,117570471193471488694116358),(1668,1085496717511073962),(1670,10738704529),(1672,136905507086567),(1673,117570471175457090184601610),(1675,851282596570955932),(1676,224307486441571),(1678,891425031574052344718489354278),(1681,767614100285683726121861111835),(1685,4125806661722910743014263376384913609589063714),(1686,9335174031210683621558),(1687,549957784193497929607120731413282958934050),(1688,14942159955973921456143),(1692,16979853469),(1694,139104060121269),(1695,13429788193594314154028),(1696,15053101672080754696236),(1697,8276139231400080858972935762116627),(1698,1010267275345448851108805279782),(1699,487304290122605574901487157182466651111458),(1701,10551947481162623221791),(1702,247607957051781775102520213519),(1703,14765203601),(1705,1116992773615460380),(1706,1441218404903288849),(1707,127558851551271),(1709,1121528813870096557),(1710,122407096840658888262115343),(1713,139104932503705),(1714,9335169524304802873450),(1715,4722722300228375150609),(1716,1116992772810154000),(1717,96723215973965199523151904),(1719,8043708243427744768027),(1721,11142108172536653242382),(1723,136905372786872),(1725,96723363809133164656787488),(1726,134702188298408),(1731,1612413468081176614),(1732,136905506594969),(1733,16616688715104353277841031299877453839),(1735,1117005969499996217),(1736,1139540462795194525),(1739,122407096840672632358789126),(1740,13208386729564038815799),(1743,1080992565912535083),(1745,708177872841491411418101317646),(1746,927843788423381007),(1747,8670956114573656211590),(1752,9298240005716868702286),(1756,9335137998015013798060),(1758,124806851911818),(1759,1135035761441079339),(1762,14698045463),(1766,626472622208528145703354466485),(1768,10551947454772330766350),(1769,8486484144393913065499),(1770,1837511533753065478),(1773,981871590654828571),(1776,14698340499),(1777,166033839439910),(1779,131953677172766),(1781,1269907),(1782,139104530112690),(1783,1139531116342124698),(1784,203417369329699),(1785,76473708765689471985008826),(1786,9335137998015013822650),(1787,133605361115283),(1803,16309149846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c0d2893b0e5d 0x192c21b84d1017e 0xcec25483c906b2 0x166a125c00d09fa) (w 0x1cf4526893902ae 0x151c0c141578496 0x22ac347884102ae 0x4cc077843f14d6)) (q (w 0x23c1f08735048e 0x1a8a044c089001a 0x225421980210146 0x1a3c1f3840110ea) (w 0x1cda047c13308e2 0x23c1f987070112 0x1c9c33e87068113 0x8c43a2809f110a))) (q (q (w 0x1cc4044873f0b86 0x155c46d408f865a 0x11b459940ef841e 0x1d0a099ccbb003a) (w 0x7432081bd106e 0x1cfc099873b054a 0x16e45b241338112 0xb541e384d3056a)) (q (w 0x8c4099821104aa 0x56405f897d130e 0x22439f808f02b6 0x1cbc1968731001a) (w 0x22141938744811f 0x8c4006867d0e0e 0x1c9c181860d0422 0x3cc09281170e6e)))) (q (q (q (w 0x1cc4006872f011e 0xcbc044873f065a 0x8846ab8334811f 0xb54456867f09a6) (w 0x1cbc2ec873b0836 0x1fc39a8959065e 0x1cfc047805700f2 0x1a8a03cc00d0112)) (q (w 0xf2456381df0122 0x1ccc39585d90e76 0x1cc432c800d0e72 0x23e02b8079065a) (w 0x5640b9867d0e4d 0x22439f823f011e 0xcb403c828f0e62 0x564118808e822f))) (q (q (w 0x1cfc08b870702f2 0x23e03c828f0112 0x1e414781791165 0x1cd4034823a822f) (w 0x1a8c563836b0e76 0xa3c21b84330156 0x8fc0478079001a 0x22439f81170e0e)) (q (w 0x224305873e80f3 0x25ec3ef8706811f 0x1cac04783030e4e 0x1e439487390e66) (w 0x43a08bc00d0792 0x45c099c15b1a72 0x594234411780f2 0x43c0474157847e))))) (q (q (q (q (w 0xc140ab870712f6 0x22439f81170e8a 0x23e39880790e52 0x45e41d865d1125) (w 0x11cc05f810f0296 0x1ca4044873f1312 0xfdc04641df80f2 0x1cdc19580c70af6)) (q (w 0x23c03c800d03be 0x182a0efc74508be 0x22439f8111021e 0xdf4321423b80f2) (w 0x1d0c1fb842f15ae 0x1cdc11d8567018e 0x1d1422f800d0112 0x2f7a11dc1df0422))) (q (q (w 0x1543a180bf056a 0x1ca40068567088e 0x259c087821100f2 0x1e40ef823b08e6) (w 0x1cba02ac74508be 0x1ce4399872b0406 0x1d1439f832b0e52 0x11cc393810f01ea)) (q (w 0x1e4394800d0112 0x1d0a0efc055011e 0x29a41be856712ee 0x3ec3938b770902) (w 0x1ca410881df0e6e 0x1543a2845f00f2 0x80e1ed801c83bf 0x1cd211dc47316ee)))) (q (q (q (w 0xd8c05f8383104e 0x26244b3896106b2 0x43c07d8737105a 0x3cc03c87290e4e) (w 0x15602a81df0476 0x154189823b0e4d 0x42c1c241df8e8a 0x8840d481b1032a)) (q (w 0x1a4c31b823100ee 0x1cec39a86fb0792 0x77c1088111163e 0x11cc5bb873706e6) (w 0xc4c188830d0e4e 0x1ccc395874500aa 0x34044873f0e72 0x15622f80790e52))) (q (q (w 0x111c00886930709 0x2c7c39a8665079a 0x3439c872b0422 0x22ac1b9813308be) (w 0x1ca4238873701f6 0x154243872700f2 0x15445584710406 0x199409b873680ab)) (q (w 0xfbc39a872700ee 0x341f1886b185e 0x44603c81330e52 0x8fc2a687df0d99) (w 0x4dc18f8944826f 0x4cc24b87070306 0x1ce4399872b0222 0x15403c8729001a)))))) (q (q (q (q (q (w 0x23e044873f011e 0x1ce4399872b12d5 0x25ec2f287268223 0xf2433381110e0e) (w 0x1cfc03c8729001a 0x56c04787450112 0x7202ac055092e 0x1ba436b4079854a)) (q (w 0x1bc41fa408980ce 0x842047c3bb05ba 0x226c5e641119822 0x4de5f782108267) (w 0x77e12a8bd51799 0xe9a101cb9b0421 0x8ee12a8445143e 0x91e38880670f5d))) (q (q (w 0x92e39180670fe1 0x125a128c8c50421 0x31402a428f803a 0xd4429c8c3a855b) (w 0xcee07d858685bb 0x8421a8c47108b1 0x15bc108428f851e 0x8d611a821086b7)) (q (w 0x8421b3ca771875 0x2ec108437d99ce 0xe163698d2a8177 0xc1e183824f05d1) (w 0x23cc1e4ccad0d9d 0x21c434d86328797 0x353a1e6c00d0f9a 0xfe61f181c5003a)))) (q (q (q (w 0x56c1fc44298422 0x5121fcc10f0082 0xf46a741458716 0x792221c3ed007b) (w 0x1f0a0f2c00d00ee 0x7943f987e50c02 0x118e00685d688c3 0x14a216ac00d05a9)) (q (w 0x58c383446583fe 0x594394447f8e16 0x206223fc47f02da 0x86c37144819912) (w 0x1116006844504aa 0x84224fc8cf0fd9 0x102410845039196 0x14ae2b482108813))) (q (q (w 0x8422a3c56d0421 0x21f410844a38946 0x12a62aa84a88ad3 0xcf22b1c5630421) (w 0x3419b433d801a 0x9ae2aa826a866f 0x842208c5550821 0x1624108456b8b06)) (q (w 0x15be00685ac8adb 0x16aa2bdc00d0b51 0x100c108457d801a 0x103e20782108807) (w 0x1532206c40d0421 0x342a4454d801a 0x152e006854a8a93 0x171a2c1c00d0b89))))) (q (q (q (q (w 0x16141084587801a 0x99e13382108b0b 0xce2132c2650421 0x342a74339801a) (w 0xe2600683888a9f 0x8421c6c00d0719 0x1554253458992c2 0x16a62aa8976894f)) (q (w 0x8421d9c3b30421 0x279c10845ab931e 0xf1e00683c68b5b 0x8422e2c9ed0421) (w 0x274c10845c7911a 0x175e50682108bab 0x3f22edca850421 0x3420d40fd801a))) (q (q (w 0x178e006896e8837 0x842314c98d0421 0x210c108463393fe 0x111e00684468c93) (w 0x84232ccb2b0421 0x1554535465f9502 0x1ade41682108cfb 0x2ada35dc55515d9)) (q (w 0x2cb410846d78aaa 0x1bc62aa8b1c8dc7 0x84237bcb510421 0x3448d411b8236) (w 0x1bee5d082108df3 0x2bf2390cb9d0421 0x2c0c10847278aaa 0x1ce62aa8ad68e67)))) (q (q (q (w 0x30322ccc5550b31 0x3419447418aaa 0x142e28582108653 0x842227c00d089d) (w 0x31bc10847519192 0x1dee65082108eab 0x30d23cacbf90421 0x3084108479f8aaa)) (q (w 0x202656682108f77 0x2d1a410c555194d 0x2e5c10848298aaa 0x210e65c8210905b) (w 0x33ca2bac00d0ae9 0x3394108487d801a 0x226e4c48210911b 0x16ba2d1c00d0b45))) (q (q (w 0x34b410845af801a 0x80600682009177 0x185a462cb670421 0x341224617801a) (w 0xb6e00682da848b 0x2fca2ecc00d0bb1 0x342f448c9801a 0x232e0068d668bd3)) (q (w 0x23322fec00d0bf9 0x3430648cd801a 0x166e2aa859a8c1b 0x2daa467c5551b99) (w 0x3432348e9801a 0x20de41b82108c8f 0x842481cded0421 0x15546f944918922))))))) (q (q (q (q (q (q (w 0x21ce2aa8872920b 0x84248dce170421 0x34056493b9bee 0x7600e8210815b) (w 0x18ba28ec00d0a39 0x24dc108462f801a 0x21864308210926f 0x31a4a2cb330421)) (q (w 0x27f410840c7801a 0x844006832692a3 0x190e2aa8642864f 0x9ba07fc55501fd) (w 0x1554376426f801a 0x20e600688388ddb 0x84213bc00d04ed 0x236c10848819102))) (q (q (w 0x1b26364821091b7 0x1a522cec5550b39 0x343814695801a 0x18fe006863e8e07) (w 0x1d9a11bc00d046d 0x346b54767801a 0x25a6609821092c3 0x1252332c00d0cc9)) (q (w 0xbdc1084495801a 0x19462aa865085ef 0x1ff20a8c00d02a1 0x344410847fd8aaa) (w 0x1d7e006875e92df 0xe9a21cc4390421 0x3413f43a7801a 0x25de0068d7a84ff)))) (q (q (q (w 0x8422efc5df0421 0x49c108491d923a 0x218e0068862824f 0x2852375c00d0dd5) (w 0x342c64983801a 0xbb600682ec8b1b 0x4ba13ec27d0421 0x2a64108412f8aaa)) (q (w 0xf761ee8210930b 0x9b2477c8ef0421 0x344af426d801a 0x1216242821092bf) (w 0x13a148c2910421 0x344b5404f801a 0x16d600685b492d7 0x8424b2c00d12c9))) (q (q (w 0xbcc10844c98992 0x83e107821085e7 0x842154c2a90421 0x343ef498994f6) (w 0x26360068a088fbf 0x842109c00d0425 0x34158437b86f6 0x22e006808a8563)) (q (w 0x8421fdc00d07f5 0x8e4108425f84be 0xa9615282108473 0x842077c0ef0421) (w 0x1554047407980f2 0x36006823a811f 0x84211dc3f90421 0x25046a742119b12))))) (q (q (q (q (w 0x155643887cc87f3 0x2176233885d0fdd 0xb32438c5730af9 0x168c17549418576) (w 0xc2608184670612 0x174c2e8853918d9 0x106c24d894e88cf 0x1ddc4788c588a73)) (q (w 0x36643d545a38eea 0x16024a7c7cb0f92 0x9541e3498f8db2 0x1cfc3dc82bb1333) (w 0x269612a858c933f 0x319a4d3c4f70e21 0x24744ce49b182e6 0x26de4308409076a))) (q (q (w 0x1d340b383ef0e21 0x26e639788ab090e 0x269e4dc816b134d 0x316c4d384870e99) (w 0x353c0588c1e934f 0x1da40b4872f07f2 0x1c440ad89a702c2 0x151a058c74d02d6)) (q (w 0x3432054c0ab0152 0x26e605889a782b6 0x2dda4ddcc930161 0x56c0698497110e) (w 0x2c64dd85c90162 0x2c4397816d0e21 0x251c0a640b19372 0x11cc01545c981e6)))) (q (q (q (w 0xae24b8b7707b6 0x1ecc4b549b982e6 0x1da405887ad0f02 0x26e64bd89b90e22) (w 0x125a4ddc4730039 0x248c17349bd82fa 0x13e610584f89383 0x192629d86490d1d)) (q (w 0x270e11280690bb1 0x271e2dc82b50d9d 0x266a4e6c2950ab9 0xb324e8c471188e) (w 0x1e7a4e9c6c503b6 0x13e632489d109f2 0x248c15e81df066d 0x17fc173864b0cce))) (q (q (w 0xc7417e892f04aa 0x274c32489d10f3e 0x1e7c18e82fd0526 0xd5a4e9c64913a2) (w 0x144c261850d03b2 0x13e453b855313a6 0x21cc3cf820b040e 0x76629d864913a2)) (q (w 0x13e60d0831d1041 0xc8c29d84870ba5 0x19260ce8cce8a1b 0x106a4e8c0650bb1) (w 0x19142c049d390ae 0x186c2fb86d90d5e 0xd9a322c2b70572 0x19144af82cd05fa)))))) (q (q (q (q (q (w 0x16f42a287c70f0a 0x1a940ed853b03ea 0x351a36cc0fd0da6 0x22dc0d789d58456) (w 0x7d42a286cf035e 0x22da4ebc0fd0d4a 0x9344eb8645052a 0x173c2b8855d0312)) (q (w 0x16f42a286d9063a 0x1a940ed853b03ea 0x2e236cc0fd0da6 0x1c7205cc34907c2) (w 0x14ec1b383eb1386 0xc742e7858f0092 0x14ec36c849b0912 0x76425380b90b42))) (q (q (w 0x1b1417e82cc8693 0x1b6629d879f09f2 0xc7429d895f06cd 0xfdc52d8774916f) (w 0x1243fb85e3121e 0x117c45b82bb0e76 0x203c3ac831d0ba6 0x1b6405c83490f92)) (q (w 0x14ec14986b111a6 0x129c0ec850d03b6 0xd26181860c863b 0x19122f1cdd30eb2) (w 0x7743fa893117d6 0xb9c15e8103030e 0x151418187671286 0x129c0ed81f50b7a)))) (q (q (q (w 0x24bc2ff866704aa 0x178c07e86d30d4a 0x40e0ec850d063a 0x1f3a36cc49b0eb5) (w 0x14ec2e785710172 0xaf436c86448173 0xbf410382cd1262 0x40c3a487570172)) (q (w 0x3f435286d30bc6 0x1514253831d04aa 0x14340ed81f50b7a 0x29bc32440b983b2) (w 0x14ec2e7879f0ae2 0x15c44f583568207 0x1264254855d18d2 0xb320ecc0fd0da6))) (q (q (w 0x7644988923057a 0x82c10382e714ee 0x95408182fd1ab6 0x76c29d829305be) (w 0x1b4c49785ff0172 0xfb4104410381fa 0x7663248d5b0952 0x15f42b888d10b99)) (q (w 0x1b1419c86610dca 0x40c2a984d30fa2 0x13e43cf82fd0416 0x14ec0ed80b903b2) (w 0x171434740b98526 0x2e605c853b0207 0x7660b080fb03c9 0x8820edc44502a1))))) (q (q (q (q (w 0x344c2f781a7045a 0x29444d4207828e 0xd5a052c6fb0406 0x10242d5813506fa) (w 0xbdc3ca420b894a 0x82a116c0a50406 0x1dec4a287830d32 0x80c1338409026a)) (q (w 0x1dec399420b814a 0x82a133c0a50256 0x82e11682670c52 0x1dec3c180a31135) (w 0x10244308459008e 0x11c37b8966808f 0x23a423887be845b 0xf0428c860f1182))) (q (q (w 0x1eac3b4874d0a2a 0x1a6409289851086 0x2c422880a30f06 0x2fc3bd804708be) (w 0x1da2051c4091136 0xe940c980d9104e 0x2c405185890706 0x1adc1ac877b0416)) (q (w 0x8b43d7889b017e 0x12941b289668147 0x28c02386b70416 0x28e325892e808f) (w 0x1ac2105c3011a55 0x75421a422d91a6 0xb9e15e833884cf 0xbde4978667066d)))) (q (q (q (w 0x48e09181250f0d 0x14e218ec93312b5 0x7ec0f543378a36 0xfb633f841a86fb) (w 0x2742222c47318a9 0x5fc63342338466 0xad42db892688a3 0x13e4292877889f3)) (q (w 0x108c1f083e308fe 0xe2227cc0d70c82 0x15c03d86a302c6 0x336405380bf07a6) (w 0x2fc1c4450d81ae 0x10229dc05709f2 0xec29d815b027a 0x109427c850d007e))) (q (q (w 0x336404086410842 0xee1e984f90a1a 0x1c4c313810d083d 0x3c1d0832b0e2e) (w 0x1941c440818706 0xec23f83f70102 0x29c27c8cd901ae 0x14943e6403b817e)) (q (w 0xee1f1803a8103 0xea09ec959113d 0x35a4367403b885a 0x107e1f1828700ca) (w 0x3a212c4a30375 0x1e0c34e86970466 0x22b420d42338d12 0x29c4fd823289f3)))))))) (q (q (q (q (q (q (q (w 0x8ce1f083e30076 0xb543bc85fd0e3d 0xf8c15a82870a1b 0x2d94286453b87c2) (w 0x16dc1f083e3050e 0x143626784d30a76 0xf8c143847f0c5d 0x14342fd866f0cba)) (q (w 0xf84211823301aa 0x2fc5af83db0c82 0xe22119c42d0076 0xf841f183cb083e) (w 0x1de44798524850f 0x125c0ad82868797 0xec05f86410842 0x1ff40748496850f))) (q (q (w 0x190420084030842 0x8cc00180e3050e 0x10844be80a70076 0x47c22e403b8c82) (w 0x104400e40a78742 0x28e05182a081d3 0x9ea119cacf080d 0xc741668669083a)) (q (w 0x32b444f427b899a 0xc7614c86ce850f 0x12521edc32b0f59 0x1f041a3834303ce) (w 0x27cc01d8ba4880f 0x89417e884c8823 0xaf419e82e7083b 0x10b620887d4883f)))) (q (q (q (w 0x13361a2834312a5 0xd040d789d30981 0x226a286c7d9068e 0x7e45b1453b817e) (w 0x106c33f83608b57 0x14321b0c3430682 0x14361b087d50822 0x171637b89671239)) (q (w 0x1f5c116c22d0999 0x1e42266c7c10b8a 0xd9432d8967123a 0x102451086b71bc2) (w 0x27122e2c50d0f5a 0x1f641a3834113a6 0x1db411d88268b9b 0x2fc06f84730faa))) (q (q (w 0x1754219891d0922 0x17343f08409106e 0x1eb41a183410a8a 0x1f5206fc5c50a1a) (w 0x13340ad80bf104e 0xcbc3b681cd1136 0xd0406f87dd0656 0x37e28687ad0686)) (q (w 0x1eb420483b3080d 0x37c25287db0a1a 0x11d451f40df8b8a 0xece28683da8687) (w 0x1f04197822d0ed9 0x1f5c28687ad0766 0xc0c58740df81be 0xece1b0842c845b))))) (q (q (q (q (w 0x1f744e285b30fc1 0x1a9441784d307c2 0xd0422780fd0ae2 0x1f6406f8345068e) (w 0xd843ea40df8766 0x7c55140df81be 0x4421a0c4250222 0xa9a130c34104c2)) (q (w 0x16da153c2610946 0xd0615385850a16 0x1eba1a2c403054d 0x19fc27a8d8f072e) (w 0x2b7c541814f0c26 0x125c19680bf02b6 0x35f44da882d0866 0xe0c1ac8bff07c2))) (q (q (w 0x9243148261118a 0x128c29582a70c66 0x2b2a1a3c341068a 0x10cc63f84fb055e) (w 0x140c1a38543033a 0xa9c31983530772 0xd061a283410946 0x241a2c3cf0751)) (q (w 0x9841dc88c50682 0x268c19243418946 0x174414282ef079e 0xd0449885350ada) (w 0x231415386330c52 0xa9e13084a30a06 0xb5e251864105ad 0xb5c1aa83cf1395)))) (q (q (q (w 0xb5e13084a30cbe 0x128c31982f51011 0x276416b42a7854e 0xd9413042a7854e) (w 0x13b421a4261854e 0xb5e00e820e854f 0xce2177c0f903c9 0x1b3a17ac14b107a)) (q (w 0xcf20b2c23f02ca 0x3c2192c14d107a 0x1162078ca43073e 0x21f21a0c4011096) (w 0xd1e0b185a7107a 0xd8622d8b7d0259 0x30ba1cbc85b198d 0x2423886910802))) (q (q (w 0xf3e1cf85888767 0xf6e087897b08fd 0x2ef406dc0db107d 0x8ac5314407800a) (w 0x1c92212c1ff0462 0x5a43b3442d92f6 0x5b60b682da886b 0x1ee441188fd0f99)) (q (w 0x226c1304475904a 0x224c47a82cc88ff 0x1492248c66f0cba 0x20e2266c7ed1b1e) (w 0x8840c2831d0f66 0x22b449788c900ee 0x1ed227dc0df0836 0x338c1408503837a)))))) (q (q (q (q (q (w 0x8c420d88ad0442 0x8c428187bc8a17 0x20ac2e189da8a07 0x140c3038b6509ee) (w 0x23cc28580691ad2 0x1334292823109f6 0x1d403785e68a07 0xdc689450b81be)) (q (w 0x1de2286c0df03ca 0x1f34286852b865a 0x2dd4285822305c2 0xa74140809504ea) (w 0x47441188f50542 0x140c403879b0f72 0x22b407e8897099a 0x1f32281c4910836))) (q (q (w 0x150e170850d865a 0x1a722d3c32d0aa9 0x5c40ac811516c2 0x442f3802d0b4e) (w 0x204403e85430a3a 0xa8405f809512ca 0x9d45ba811d11ea 0x124407e88970dea)) (q (w 0x208c3dc8281100e 0x5322a1c0df0f36 0x344c6988223006e 0x2dd45bc85430796) (w 0x1bd4150809504ea 0xa0444b88ad1186 0x3f420d87ef0922 0x1ee43cd8807023a)))) (q (q (q (w 0x150e06f88f51046 0x17ba2e2c53d0711 0xa8414e8d1304ea 0x8ac2e2821900d6) (w 0x12441408897044e 0x1ee43cd880701fa 0x37c2a188f51046 0x5c60b88b488a87)) (q (w 0x37c0a78d5d0295 0x12ec1ba857a8b8b 0x1294052437589b6 0xa7c308814a8977) (w 0x7c1b78110853f 0x314295401f9546 0xfb61f6879c8223 0x4a6094812b0d39))) (q (q (w 0x2b226dc5550599 0x85c3fc40ad8aaa 0xf342f488c30a57 0x1d743e687790fde) (w 0x1fe22bdc69b0aaa 0x93c0fb81c71b16 0x17a426d83cd1186 0x1e6c3f784470aea)) (q (w 0x1d743e68779100e 0xf3606f869b0aaa 0x5740af83f90e3d 0x10ca0aec75d0ef2) (w 0x2ff405645cd8d52 0x34439f877908e6 0x37ac22c889b01b2 0x2b649d87b9081e))))) (q (q (q (q (w 0x178e4a484510475 0x178c46683f912b1 0x23fc17e83470e7e 0x1fb43bc811d05f6) (w 0x255419684a30a1e 0x15a41ad832b0f72 0x103c22e80ad000a 0xeaa1a3c0091bd6)) (q (w 0xd6c1a384a506da 0x240568569081e 0x138a056cdeb000a 0x14c09d43478d5e) (w 0x4ee222815c80a7 0x2b44aa84a9080d 0x2ff41e6436d9bd6 0x126c6cf84948757))) (q (q (w 0x37ac4aa88191022 0xe0c195836d015a 0x21da1b6cdeb08ba 0x1bfa1e6c81909f2) (w 0x106c45689171a9a 0x102c1b6440781be 0x37bc225882486db 0x16bc2aa8deb0816)) (q (w 0x367c1b687b904aa 0x102c4aa8819015a 0x11621b6c7cd1bd6 0x344219440f88f6) (w 0xcb443e8778888b 0x19bc32e87b905fa 0xca41ac893f0e7e 0xcac5de8811023a)))) (q (q (q (w 0x206405684a9000a 0x102c6f5836d12aa 0x13e467782fa89f3 0x204424d849503ba) (w 0xcac22e8383177a 0x255440c84a906da 0x37ac00480050816 0x2fc464436d815a)) (q (w 0x1de420584330276 0xdb61b687ed065a 0x173227cc49b1031 0x103a287c40b0012) (w 0xad416088231802 0x3142cb83c70eba 0x1fbc46187790e7e 0xeaa207c7b904aa))) (q (q (w 0x143c20780af0166 0xdb43e68deb0122 0x2be2058c61015a 0x2be05780cf118d) (w 0x2564059c2bb0d9d 0x143c6e2899e8757 0x2b41b687cd015e 0x229c27b8082815b)) (q (w 0x6ea057c009000a 0x176440884a307a2 0x1403e8959079a 0x15c3e687b90012) (w 0x1fb422488188377 0x5d403e815886db 0x5bc2d3813c80fb 0x307a0b7c15b02ea))))))) (q (q (q (q (q (q (w 0x14041892b015e 0x5bc0ac89f90012 0x33c056866f0cba 0x179c09987cc815f) (w 0x225c02d8061065a 0x106c07e85d9115a 0x25445d28811023a 0x33c403879b0122)) (q (w 0x1c7c4ac80df0f72 0xcbc06780af00fa 0x16c0558a5a80b7 0x18606c847e80b7) (w 0x297a03ec2bb02d9 0x2ae4d58bbd07ee 0x2ac08e82bb1799 0x95402d873f000a))) (q (q (w 0x1ac4368892f0c96 0x1d72055c32f0f72 0x1f421a871f02e2 0x19bc32e82bb0376) (w 0x1cfc055832f0f72 0x1f606c82df00b6 0x5640b8815b0755 0x16c39f811501b2)) (q (w 0x136a055c32f0f72 0xaec16f875d02d2 0x16c39f832f0f72 0x2ac4bd808280b7) (w 0x1f4004800500b6 0x1e424b405b8a1a 0x20e0be849280fb 0x1e6c055c0df12d5)))) (q (q (q (w 0x16c3bc80af900e 0x2522067c97b0e3e 0x33c0b1873f1926 0x111a067c05b0ef2) (w 0x16c3bc80cf150e 0x16c067869b015a 0x2fc0c088b2822b 0x16c3bc8115055a)) (q (w 0x1c7c0af81e4822b 0x2a1c3ae87ed022a 0x16c3bc80ad019e 0x1de40af80ae822b) (w 0x1c7c067875d00b6 0x31a057c11507c6 0x33c54387fb08be 0xfdc056805b0ef2))) (q (q (w 0x1ee400486a90866 0x1cb46174115815e 0x125a0afc0af0f72 0x33c02d8183022a) (w 0x237c3f6411582be 0x10dc4fc83590c82 0x1aa40af871f022a 0x2405787b90d36)) (q (w 0x16c3bc80cf150e 0x2954646405b815a 0x37c48940af8716 0x45606f85ec819f) (w 0x17ca000c0df0001 0x37c2fa415f81be 0x5be06f85e682db 0x42a0b8c0df0bd5))))) (q (q (q (q (w 0x37c5e0410b81be 0x6ee06f878882eb 0x34c21e6c0df19d5 0x37c68943d181be) (w 0x10d606f8d06881f 0x1822089c0df0225 0x37c6cb444981be 0x15a606f88388a1b)) (q (w 0x1a9a2cbc0df0c7d 0x37c03645a781be 0x173606f87de80db 0xfea2f1c0df1675) (w 0x37c10343fb81be 0x1ee408e80a281bf 0x4443dc82bb0147 0x209a088c32b0f72))) (q (q (w 0x4ec217820786b2 0xe843f6832d0ef2 0x1a7422e80bf0706 0x10243bd81291136) (w 0xcb42264129815a 0xcac3f687ef1186 0x44639f81110822 0x3bc4c3817d0519)) (q (w 0x4ee094801d1366 0x1340c088bd12ed 0x1a4c33382fd09ee 0x1fbc49782cd12b2) (w 0x1a743dc88f50502 0x4ec195882300b6 0xd9440c83570716 0xfdc21b87fb08fe)))) (q (q (q (w 0x1fb408884330806 0x190421b83710252 0x1c7a026c4330806 0x26cc6a787790112) (w 0x1fbc46186810277 0x1341b587ed003a 0x13621b81290222 0x13462d86410039)) (q (w 0x13609484330806 0x10bc1ad83591b0d 0x225c35282a30492 0x2fc408811d01fa) (w 0xcac3dc804d0076 0x5e41d541118822 0x232409d87790e7e 0x230c340849702b6))) (q (q (w 0x7402680bf0fde 0x4443f687b90252 0x50c262404d8656 0x4a61f08b5c8223) (w 0x227a09dc1430c8d 0x199c31b814d1ae6 0xa363f7892f1186 0x20ca1adc3a10b11)) (q (w 0xdae1ad803f0742 0xcbc00483bb0d21 0xd6c08f832b0812 0xd5c4df823886e3) (w 0x47c348836b06e2 0xcac1ad84090012 0x182c3bc4009865e 0x1c7a1adc1250473)))))) (q (q (q (q (q (w 0xd6c079827f0c16 0xf84305857a86b7 0xdae471812501e6 0xdac1b8c3e30081) (w 0x714020436b824a 0xeae19781c582b6 0x1c7a11cc8e30471 0x182c3e6875d0e06)) (q (w 0x1ec03f89590472 0x238c1d583e100ae 0x1fe07c85e880f7 0xdac03d83a1176d) (w 0xec443890c80f7 0x1ee195807b014e 0x116c01d8887117d 0x29e03d83a108ba))) (q (q (w 0x8e63a08b4f117d 0xf7c61d82fd06b5 0x25fc41988b9165e 0x8e422a803b0802) (w 0x1ec19780090742 0x26053803f023e 0x19a419c823f1ad1 0x1d1a03dc92f0cce)) (q (w 0x2072053c77f0bca 0x207c3db87cb11fa 0xdae454862086b7 0x129c45c840913dd) (w 0x1141d082e50a2a 0x12ec022c36b007e 0xb96004836b0256 0x146417e82390ba5)))) (q (q (q (w 0x1eac62c82eb0f7e 0x23543db8cd5171a 0x24bc2ff811f01e6 0xdac09586b10d66) (w 0xca211cc0450012 0x6bc0b684d71baa 0x1f343e48785129e 0xd243ad43ab934a)) (q (w 0x8e406483ab0f96 0x230c352814d0022 0xb943f780fd088e 0x47c079802d0786) (w 0xdac095804507c2 0x269405242398012 0x12943b487770ed6 0x113612b82a28777))) (q (q (w 0x1f2c03881af0756 0x192c0ed81510f92 0x54607e86a5125e 0x1d6c114830701bd) (w 0x9dc3cb88050f96 0x32406581470756 0x18dc2ff86a502a2 0x574172892f01fa)) (q (w 0xf841dd82390162 0x2401683c3008a 0x494095811f01e6 0xdac01f86e706d6) (w 0x102422c40098742 0xfe47780a4805b 0x87a022c15b130d 0x31da06fc22f00d2))))) (q (q (q (q (w 0x5dc0e6411f93a6 0xc4416485ee8257 0x19745b986690d9e 0x223c39241478cde) (w 0x5765fe857a82a3 0x76e2ba8297088d 0x8a646d827d0fc5 0xef211cc16f0bdd)) (q (w 0x9de4ef81410b26 0x231a172c3fb0a71 0x1a343dc40d981b2 0xa7e062829e860f) (w 0xa2e6bb828b13bd 0xa7a1b5c83b0295 0xb9a14fc2550582 0x119a160c9431122))) (q (q (w 0xce21d0c3210916 0xeae12d82c304ea 0x2322066c1710199 0x59c3a743bb818a) (w 0x59c3b143fb8e26 0x59c391445d8e4a 0x59c3ad44678ec2 0x5c433941678e3a)) (q (w 0x2ddc36b89ba82e3 0x1d8c0db875c898b 0x2f45bd8432836f 0x64c0c88754817b) (w 0x26cc563804a8323 0xd3e06e8b61069e 0xfea28ac15b067d 0x14520b3c167134a)))) (q (q (q (w 0x1544598167154a 0xcb419780b1069e 0x37400d815901e6 0x46463e416782b6) (w 0x5641a780290006 0xc0b38b1116c2 0x6c1968ac7094e 0x56c459815b01ba)) (q (w 0x246c03e401b81ba 0x6e0ad801b01ba 0x10203ec4a50b59 0xe0400d815b067e) (w 0x9c4bd810e81bb 0xf6a013c01b01ba 0x3a4218401b8036 0x190424b847316ee))) (q (q (w 0x3540758005016e 0x2f4013815b0036 0x140ad801b01aa 0x11cc62d4005804e) (w 0x159c233401b838a 0xa94617808f08ba 0x117c23681cd1152 0xd4402a815b092e)) (q (w 0x238c21980d31322 0x152013c3511322 0x464360816914b6 0x3640028027024a) (w 0x1b041a480b0804f 0x49408c832f0246 0x102406c800501e6 0xfe466f408f804e))))))))) (q (q (q (q (q (q (q (q (w 0x65c0b58169197e 0x14360819b0332 0x2ed421b400581b2 0x10e06981590086) (w 0x140218c2f0051 0x10040478c6702b6 0x1600d815b004e 0x6e24984c5092d)) (q (w 0x34c52d888712e9 0x56c24b801b0052 0xbda013c005008a 0x5a415d875d0462) (w 0x238c02a83f30162 0x22140ad832f1a1a 0x56c61780e7004e 0x23743ce4027804e))) (q (q (w 0x10e6ed860c8053 0x1163a781610ed5 0x2c402184f711c5 0x8ec0878981008a) (w 0x20aa021c027000a 0x269c0214045891a 0x23e4c383f48087 0x104002815b0035)) (q (w 0x151a002c0270086 0x26ca00dc4030b0a 0x9ac17d4027803a 0xf6c04183708087) (w 0x34e427b8040816f 0x152205ec15b07b6 0x134c26186bd03de 0x17ec2d98145085e)))) (q (q (q (w 0x6dc34086930d86 0x5841cd87ef0cde 0x4bc16c8421084e 0x1a6c1f783f9185e) (w 0x117c4c3804100ba 0x56c1ed849700f2 0x56c01580bd016e 0x642002c005065a)) (q (w 0xad42dc402b8336 0x8c42b4892e8083 0x111c55c80c680bb 0x13241a9894480f3) (w 0x2f617e82e6816f 0xca2063c107088d 0x1252009c013002a 0x20d200ac0370072))) (q (q (w 0xc144a040d3838e 0x376180884881b3 0x3b2073c15f0c49 0x143c34e40e985a6) (w 0x3b60b786aa81d7 0x200438b81570f89 0x2ac38a41078ee2 0x61c0c28222821f)) (q (w 0x197405f836a8233 0x496182827a8247 0x4be3bf83050489 0x516111887b0441) (w 0x90a0abc8e30599 0x313c52e8599033e 0x566296879f109a 0xc8c44f84571915))))) (q (q (q (q (w 0x56e0ac82fd0642 0x1c4a0b0c2911131 0x1f1c055816787e6 0x13dc15641698f0a) (w 0x65e08681e482d7 0x1a520ccc00502d2 0x91c3a684f716ca 0x58c2fc87368337)) (q (w 0x1c5a0b1c14305b2 0x2ac22041c592f6 0x58c0f7c7f50f1e 0x277417641638332) (w 0x58c1f081430f86 0x8ee27b87128333 0x91e3f8841f0f5d 0x1fca135c3e30e25))) (q (q (w 0x1f0c3f887af11fa 0x17441d0859a84f7 0x26fc48142918916 0x9d422442a58806) (w 0x111c1e3805900be 0x1f9202cc2cd0712 0x140b181990822 0x58e20785ee80bf)) (q (w 0x794464814900b9 0x1e143e187cd0333 0xbde02f82d98f8e 0x224c32e883b1a95) (w 0xc8e4bd8bf08643 0xbb433388930ab2 0x65c3f68143125e 0x26f20cbc05f05ee)))) (q (q (q (w 0x260c0e242ed890e 0x200424385d30a32 0x79417e83050222 0x199c3fd87c51126) (w 0x1f9433786c3125e 0x111a02fc05f032e 0x2ac38941978a7a 0x14208805e838b)) (q (w 0x12b4257854a80bf 0xcfe0f3884885ef 0x18b21a4c1430661 0x2ac391434f82be) (w 0xdc60f287f086d7 0x1ef4411823100d9 0x22321c0c80b0f46 0xabc5c989691252))) (q (q (w 0x128c23f801f0406 0xedc34742af80be 0x2b921cdc4e912ce 0x224a1d0c3a51bc2) (w 0x238c21b80f90246 0x11cc23883650ec2 0x48e3e8805f12ce 0x1dc32e883b0ff1)) (q (w 0x30cc3b083031126 0x378456a86cb0246 0xe6c411805f0fa2 0x48e02f87f10742) (w 0x1e344d487a11191 0xe946f08ad509d2 0x1f4a1cdc39b0732 0x11cc23888e30ace)))))) (q (q (q (q (q (w 0x3cc0f243a188be 0xede3e183a108b6 0x15405f82cb05e9 0x238c539843701f2) (w 0x11cc2388365036e 0x1bc217ac05f12ce 0x182c0ae43db997a 0xf6c5018c3311c6)) (q (w 0x2df422a840115aa 0xe6c0a183b705ea 0x31fa091c05f0246 0x2b546d38193031a) (w 0xe6c09183a51bc2 0x17e4096412380be 0x10cc44a837f1922 0xd5420084590042))) (q (q (w 0x50c02f86c70d1e 0xe043e842f58246 0x2d7c4cb437f8fe2 0x11644b986f1074a) (w 0x1c4a1c0c87508b6 0x3cc0a183b30c2e 0x4b4229896c8737 0x9bc1c0839b06c2)) (q (w 0x30ba096c143092e 0x1a2c24e8a8b0826 0xc3459287130d42 0x1b3c0b285730da6) (w 0x4b43e980fd059a 0x1f343d586c50742 0x10fc3e387850f86 0x48c17a837f00be)))) (q (q (q (w 0x111a096c4b309fa 0x6dc21b80f9017e 0x259c239847106ca 0x353c5b2426f80be) (w 0x1ee4181807b059a 0x13dc38443618e9a 0xc0c02a86170737 0xd861b082c1053e)) (q (w 0x26e40be829f00a9 0x1ebc2ac82c0853f 0x125c079829f06c2 0xbbc0db429f8702) (w 0x10cc2058a02836f 0x266405f843706de 0x6dc4dc8c33057a 0x9bc14f84cd00be))) (q (q (w 0xbd41bf805f025a 0x29415781238246 0x104402f81230946 0x36c0c64123800a) (w 0x36e0dc80091766 0x26aa096c05f0952 0x2420480db1b7a 0xc0c0ed869481b7)) (q (w 0x636337865d01f2 0x46c3c881930b59 0x14ec2e5411b926e 0x53a0dbc2bd0327) (w 0x14ec46441b98196 0x378c3cd426f8f86 0x664411429f830a 0xabe40587a30fe2))))) (q (q (q (q (w 0x50c0a783230275 0x43a160c7ef1186 0xfb46f88c2f0fce 0x10cc1ac83f70802) (w 0x2fc07e86d3086e 0x11445f8410f8582 0x230c0a1814f0276 0x10d45ba413b8fde)) (q (w 0x43e087805e85eb 0x23fc03b85c30fe5 0x11c44db43238286 0x25121b0c05f021e) (w 0xaca1b7c46d08de 0x99405484391106 0x46c2d686911b7a 0xdbc49b802d0f22))) (q (q (w 0x48c1b084091442 0x140a1805f021e 0x2a4091812c8153 0x2a602f80a901b6) (w 0x1fe206dc16b0e11 0x1a3a08dc74d0336 0x43c0918c390176 0x30bc38940bb80be)) (q (w 0x2a436287cd02ca 0x59406d85ca825b 0x46c0c68d530eba 0x1fbc461866f0cba) (w 0x1ec199806c81b7 0xaf427b880b0f46 0x64c6c78b6511ea 0x171c09680db1372)))) (q (q (q (w 0x2ec02f810f0152 0x9bc02f406d8246 0x2542cb407b821e 0xf043d9878104e6) (w 0x71c07c818d045a 0x238c16686691aa6 0x24bc2ff87ef1186 0x26e40db804481b7)) (q (w 0x11d41ad807b01b6 0x2ec036866f0cba 0x2a4091805f021e 0x23d415e804480bf) (w 0x14208805e808b 0x1b6181807e80bf 0x1ee02f84a71209 0x3203fc671083d))) (q (q (w 0x1e4c19f400d8ae2 0x1fea054c80f1006 0x36e30080bb8b86 0x93c087c175080d) (w 0x16d42d78109020a 0x20743d1880b1246 0x92c18d87f08237 0x1a043b0886b07c2)) (q (w 0x7741c187ef00da 0x129c29689310a22 0x141469f8494825b 0x1afc36e858105c2) (w 0x1b4c17f83010bee 0x7fc282419381fa 0x19a408dc11b03c6 0x1e8c405889d0326))))))) (q (q (q (q (q (q (w 0x205440e849b0a8a 0x20ac09680fd0d4a 0x70408f419b8fa2 0xb3436781930392) (w 0x1acc0cd81b78936 0x1514096881d0d62 0x17c40a87a31016 0x1532096c82b0fa2)) (q (w 0x1d8424385d30a32 0x1f4417e83030666 0x66e33786c30c16 0x1d9c391897b0ec1) (w 0x19743e8819b02ca 0xd40af419b8cde 0x53424a80110383 0x96417182e1088e))) (q (q (w 0x17dc0ca86dd0b02 0x1fbc46182ff0602 0x208a0f1c0fd0da6 0x4b6415812d0336) (w 0x66e3ac85f90e75 0x2ac116c3f30e49 0x1ec125c7a7101a 0x3cc5f1868e80f7)) (q (w 0x17e403389f509fe 0x11c4659899c84cb 0x50c6d284ff10e6 0x2ac38983e112f6) (w 0x1e143e387ef1186 0x238427b81c484df 0x9be03d826e838b 0x1c2413283e10ea5)))) (q (q (q (w 0x230c02a85f909ee 0xc0c17e82cb0fde 0x31646a0849484cb 0xace24d81e70bee) (w 0x1d6c3ac87490eae 0x1c3438c82b285c7 0x8ac1f9871d0e36 0xc0413286cf045e)) (q (w 0x1ec2a2812d05fe 0x9bc02f86b10d66 0x1b6295806c84cb 0x230c2a2822705c6) (w 0xb2416286690fde 0x8bc4a642b3859a 0x19a416582b307e6 0x1acc1378265059a))) (q (q (w 0x1ec096805f0d62 0xccc2a7407b8496 0x8fc11d424b89aa 0x8ee166866911c2) (w 0x2043c287c70389 0x21b42aa41c580f6 0x994435895884cb 0x996367866f0cba)) (q (w 0x9be16582310e7d 0x8fe3ae823f0735 0x1b63f788c300d9 0x9bc03682ed047d) (w 0x1c2211fc2cd0cd2 0x1d243ab84f70156 0x15417682cb00aa 0x8fc13283030596))))) (q (q (q (q (w 0x71603d812d038a 0x238c12581650859 0x209440b866f0d86 0x209402f812d0c16) (w 0xdaa03dc07b038a 0x4b640587a307e6 0x19c24783ad0635 0x154c38987c30a32)) (q (w 0x134c0dd897b07c2 0x238c18882250876 0xb3436783a30afa 0x1b842de88e10e62) (w 0x2dcc2b987ef0d02 0x1e1403d866f0cba 0x1192033c05f0f92 0x159c2c182c908d6))) (q (q (w 0x238c3a782cd0cd2 0x16f43c280670bf2 0x2dcc2b986ef0a8a 0x19bc32e84fd025a) (w 0x134c418406780f6 0xec40cd85530a52 0x1b4165851903fe 0x159c2c18225038e)) (q (w 0x19c1828469111e 0x1a94096857316e6 0x19bc07e865d0dde 0x13f42a2807b00be) (w 0x1ac4359811a80cf 0x207418284690936 0x1ec02f88150fa2 0x148c30d406d80ce)))) (q (q (q (w 0x96c471863b0b06 0x238415e82c90bf2 0x46e3c287c70b7a 0x6ec2908a8f091d) (w 0xe8c2be8311082a 0x157404e811b059a 0x1bbc36986b316e6 0x1ac4227865d0dc2)) (q (w 0x1f2c244866f01fa 0x46e2b987850f92 0x1c2408480630199 0x24c0cd87490ea6) (w 0x2a0c1c487f9029a 0x1a04461805f0286 0x26f41f983e10fde 0xaf4165845f00aa))) (q (q (w 0x46c18282cd0ace 0x1ec02f806700da 0x208c2e187d080c7 0x247c0d28ae680cf) (w 0x10cc1ac83f711da 0x1b1447080d714e6 0x1a94369857d056a 0x19bc07e84d50dc2)) (q (w 0x1b62b987c90f9a 0x71c2e1879b0a51 0x159c1d882cd058a 0x19bc377858303fe) (w 0x11a40338573060a 0xdd420b8854825b 0x146c408849b089e 0x160c1d881ff025a)))))) (q (q (q (q (q (w 0x1bbc35281c7058a 0x11a416685670dc2 0xc142b9866f01fa 0x17c031806700da) (w 0x16c42e8406380f6 0x8ec033c2fd0ba6 0x1b84243825f0daa 0x1f443e4866f0d86)) (q (w 0x18c263811100be 0x25ec055871680db 0x1b4086878f0fea 0x10241a8406d8222) (w 0x4463e9807b80c6 0xb203dc0f300f5 0x3e403d876308e6 0x18c03680f30222))) (q (q (w 0x174c2b18df480db 0x1c4a03dc52d1272 0x50c0a98da507ca 0x4463f788c3029a) (w 0x22ac033412d85b2 0x1f24096823b12ba 0x19bc37086c30fa6 0x4443e68447017e)) (q (w 0x44602f806d0fa2 0xbf413f83eb0e45 0x14b449c85d30ada 0x12942ed8b2e825b) (w 0x594452812c82cb 0xf8c391412d86e2 0xabc3d1880b0156 0x18c02f882b025a)))) (q (q (q (w 0xc445412d80da 0xd5c1da842f1222 0x24e42e98aa90ada 0xe00e852d00f6) (w 0xbfc1808095021d 0x79c2da858d00d6 0x1fac3f3878b029a 0x111c0f288c30fd2)) (q (w 0x2492001c0030fde 0x1c6a03dc3d7054a 0xa0b2c73b09ee 0x17c031834900f6) (w 0x21b412587e88007 0x50c47f81e51126 0x53433786c30cba 0x4b4001805f128e))) (q (q (w 0x1c7a001c06d0222 0x246a03dc7b902d6 0x4b62238111817e 0xe001806d00c6) (w 0x118405583e30e49 0xc03687a7101a 0x5ae29d84468007 0x5aa0cdc4711239)) (q (w 0xe001806d00c6 0x1b618281171089 0x17c12f83211045 0x1f443ff8003060a) (w 0x444036411780c6 0x45c3f883e11046 0xc3e887ff00c6 0xf0c0b482d880db))))) (q (q (q (q (w 0x1b546178106822f 0x1cdc06b898903de 0xc1408682cd0596 0x41e2de8143022e) (w 0x246c06b88e10a49 0x41c47283e10daa 0x170c36a410d8286 0x41c472810d07c2)) (q (w 0x1b40f281078286 0x1f0a086c0630006 0x97208bc107025a 0x89c04a82730fea) (w 0x15d416686010456 0x41c1498469088e 0xc0868117060a 0x42a083c06300da))) (q (q (w 0x8f411b81950366 0x1f14188825f0daa 0xb9c3e387850f92 0x177414088fd057a) (w 0x436337865d16e6 0x41c031806d03ca 0x9ea08bc00300be 0x43422381170222)) (q (w 0x17c083866f0cba 0x1b403180030b7a 0x2384239815680db 0x3cc016889b01ae) (w 0x18c03680030b7a 0x5bc5bc8146820f 0x19745b9806b07a2 0x41c0b5410d8cde)))) (q (q (q (w 0x1f2083c06d00c6 0x1d843658477074a 0x15416582cc80fb 0xb406b80e100fa) (w 0x102449d889b0b12 0x12bc2c1402d81e6 0x3e4016407d8962 0x1b403185bd00be)) (q (w 0xb60018107060a 0x15c448e845f0b0d 0x9241018547094a 0x102432788c105d2) (w 0x183c29d814a81c3 0x41c016830501c2 0x1b4001806300be 0x1f0c10386b6805b))) (q (q (w 0x129405f8383079e 0x17c052889b0b12 0x3cc016806300da 0x1b4031853b088e) (w 0x35406886ca81c3 0x12946a989851136 0x11c052818d11fa 0x19bc32e8305059a)) (q (w 0x38418282cd16ca 0x18c001806d005a 0xfaa001c00500be 0x139c46d402d9082) (w 0x18e2eb83ea80bf 0x15a2036c58f06ad 0xcf2052c6370232 0xc1430640d1847a)))))))) (q (q (q (q (q (q (q (w 0x1b5441287cd0f72 0x2ee05d880081ab 0x6e2068c2b901a1 0x4140ba407380e6) (w 0x332401140e18212 0x1674219402381ae 0x1c141ab40d793be 0x3e62538a8d0682)) (q (w 0x24c46dc82051099 0x93c07041079bea 0xc143f585af122e 0x3cc02487f301f2) (w 0x1f0c146814d044e 0x24bc31b87ef1186 0x38600187e70fd2 0x112c2f4824f05e9))) (q (q (w 0x1fcc1828469042e 0x1f9c07080710092 0x386001878b0f86 0x286204856b0141) (w 0x35e14580bf01ad 0x2e2a07cc44b102d 0x10bc05f81a507ee 0x13b41b28a75099e)) (q (w 0x75c5d88d168213 0x163c15585350b6e 0x4464d683571482 0x14d42db81391a2d) (w 0xaac43a84010856 0x22fc1ab8a410b1e 0x4b64d68a71022f 0x10d4403811d0265)))) (q (q (q (w 0x225c27d81e50462 0x1cc497863701fa 0x2da039c7ef1186 0x2af205bc4090baa) (w 0xd641b284f5117e 0x10dc2008bb88267 0x16142db41398866 0x51e2b883a68287)) (q (w 0x22043a8840d04d1 0x157420c83fe82d3 0xddc1af416b8ac2 0x3240b8835e8367) (w 0x93406741718196 0xe24151807104ae 0x11220dcc0fd112e 0x1c415182a104e6))) (q (q (w 0x24f20ddc031035e 0x176401b81f702be 0x32406581490a3a 0x52c0dd814e838b) (w 0x1d320ddc8650c96 0x11120e3c7af05de 0x32bc24a41d78816 0x3f4369856107ee)) (q (w 0x1c24184871683df 0x2fc443c41f78e4a 0x1b42db41ff995a 0x21ac3a3406d89da) (w 0x1fc16683c90606 0x1dac097829311e6 0x80e00282930006 0xefa102c8850e25))))) (q (q (q (q (w 0x181c26d420782e6 0x197420f809f057a 0x8b2101c2030cde 0xaf41638167111e) (w 0x19bc32e860708ea 0x80e00282030526 0x8bc11bc3f30e35 0x140c279862e8477)) (q (w 0x1df41498231000a 0x19bc32e88230006 0x142e1423d8406 0x208c3e8823d1056) (w 0x129c081423d8406 0x151427e8d65020e 0xc141f989608207 0x40c4158005047f))) (q (q (w 0x1f44149866f0cba 0x228a081c23d0406 0x8f64d78203962a 0x16e42db8abb1391) (w 0x83c050801c849f 0x97603883cc8143 0xd5a132c2930661 0x16aa134cb4d162a)) (q (w 0x1f242ec88670066 0x26bc134426f8f0a 0x9ee08184a709c2 0x40c13d82a90c81) (w 0xa2e15a824e84f7 0x12ac2ae42a5853a 0x134c16a42a98962 0xaae29282310082)))) (q (q (q (w 0x474183828b1799 0x192c14982ab0f9a 0x28407e86d3125e 0xd3a13dc10304f6) (w 0x61c0fc81eb012a 0xa7415080330022 0x6bc2ec8867179a 0xbfc0d38d2a8517)) (q (w 0x1e4c12a8301179a 0x8c4231828b0f92 0x9ee002827a8517 0x182c06882b704dd) (w 0x1f1c3e680810462 0x24bc31b866f0cba 0x12fc56283a684df 0x10dc219835907ee))) (q (q (w 0x24bc32582a3017e 0x17ea157c0fd0d4a 0x169a159c43706c6 0x368c165c06b00e2) (w 0x344180877f0f4e 0x19bc32e88930b86 0x1de2171c92f10ca 0xa4c27082e301aa)) (q (w 0x1b4c15484a704f6 0x13f4137825501fa 0x1de42e1877e81ab 0xba60d782ae85c7) (w 0x14942e182b5102e 0xad415742ef84aa 0x125c35d8642855f 0x238c4a0805485eb)))))) (q (q (q (q (q (w 0xbd617a817302ee 0x1e6c3bc80730fd9 0x9ec14980d505de 0x1ce27e810304de) (w 0x1ca06ac1730925 0x14081827b05ea 0x4ee29d813a80e7 0x6040be88e30279)) (q (w 0x4ec32a82ad051e 0x24bc432866f0cba 0x25041fc873e827b 0x26c4471860b10c6) (w 0xbd6132827b051f 0x35447183e310c5 0x27dc0138744860f 0x9e337865d104a))) (q (q (w 0xc9c190cc930eb9 0x3643fd871f0e7e 0xc1c01385c3156a 0x9bc337865d05ea) (w 0x1cc13d84fd04ca 0x2b442dc4027800a 0x2ac13540738286 0x9ae3c287c70ed6)) (q (w 0xd5a137c3e1004d 0x21f213dc7051582 0x1dfc3a282bb0562 0x442158c66f0cba) (w 0x238a088c8f71872 0x22419c876b02e6 0xfcc3cc8713056a 0x12c4e7849707ce)))) (q (q (q (w 0x1f0c25381110e0a 0x22647189408097 0x1974137804b004d 0x1a0449788650cde) (w 0x1d12025c1030fde 0x2260bb81730112 0xad41f982c702a1 0x1b4c337865d049e)) (q (w 0x41c025825501fa 0x9bc0138103094e 0x9e002802704be 0x22c43bc80050a49) (w 0x1f32025c2930efa 0xe12081c7d10c0e 0x3f415c82b70602 0x208c29285c30c16))) (q (q (w 0x11d2088c7a31016 0x19bc26d865d013e 0x12c14982bd0c0e 0x95408880270246) (w 0x9c25984fd0206 0x17fc0ef84a08097 0x40e18286670c96 0x59a025c0050095)) (q (w 0x44614986c5058e 0x355411641518096 0x77e20f88fd02cf 0x1d84181888512c1) (w 0x1df411f882b02b6 0x544337865d03be 0x12c01381230526 0x184179404b800a))))) (q (q (q (q (w 0x2b7c251801f08fe 0x12c14980270246 0x12c08481168097 0x10842024061804e) (w 0x19f41ab858f1336 0x45e62583568213 0x2442036c06d0b71 0x11e41cc85d31536)) (q (w 0x126403041238a66 0x48c013804b025a 0x34f45a9406184ca 0x45e33e81168247) (w 0x325c485834509a1 0x155c2d9400b8016 0x7440058591109e 0x2c29981f28017))) (q (q (w 0x155c565400b825a 0x2e005819d0cda 0x213c4558d63054d 0x18408b412d992a) (w 0xb3208bc0270096 0xbf427785b9056a 0x4b408b848318c6 0xa4c013804b0016)) (q (w 0x4240054117800a 0x18414980270096 0xed447d400b822e 0x2e08b800b0906) (w 0x182c06882b70415 0x1e9c41280618a4a 0x16a2084c2550552 0xef208bc4e704ee)))) (q (q (q (w 0x4b66bb8b4505a6 0x15342bf85c11399 0x1b0c31b86d30c46 0x19bc49780fd0bde) (w 0x8c430582b70572 0x1f1c3e687d30a4a 0x54600584fd0f0a 0x56e132800b051d)) (q (w 0xc445058d1902a1 0x19bc32e80d10c16 0x1e143e387cd0fa6 0x2c01384b309fa) (w 0x218c190873e82a3 0xc142e180d90de6 0x19742ff86d30212 0x19bc49780fd0176))) (q (q (w 0x13f40ad815104aa 0x2c01385a10966 0x5cc0ab40bb8096 0x35dc24b82b504ca) (w 0x9c05d84e70e72 0x2e002804b0016 0x12c05dc0b704c1 0xd0a005c00b004e)) (q (w 0x13e4408402786a6 0x1dfc18282868097 0x197417389c08213 0x2c49785ff0cde) (w 0x95c4c7415184aa 0x4c0abc0cf0c36 0xadc0a28de303f2 0x6bc26a84d91126))))))) (q (q (q (w 0x253c3e587cd0102 0x1e143e387c90912 0x18dc337865d0526 0x3f436986a5125e) (w 0x6bc15741458016 0x197440c880f0516 0x954154864b0cde 0x18dc07e81450da6)) (q (w 0x20742d0800b125e 0x56e00588190c0e 0x6bc49683331799 0x241a0b9c2550b5e) (w 0x6b428c850d1b22 0x3446f1854d032a 0x5cc40888e70462 0xa7c17e82ff0602))) (q (w 0x56c0f389a50b5e 0xa4c0a282550552 0x18dc33786c30cba 0x3f4369892f0c96) (w 0xa2c0050b7a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,16644522015),(2,33),(3,1288072926284996630),(4,14698537099),(5,15772106807),(6,74054824005140013426073642),(7,657604719695413264),(9,517972787932028935),(10,58830448975883),(13,136903493304434),(14,121510666289266),(15,129208119517298),(16,1720455),(17,9187564042673739718809),(18,370271081194294296269087961412092477669382),(19,76473745650166570784825548),(20,157785220759583),(21,9298275986130812846194),(22,1139547611097522321),(29,14161666199),(30,900806797161537566),(31,1017933924523991154),(32,16712007737),(33,465521978768795551508016021619),(34,76171477301774763587739703),(35,120408737988662),(36,139104932995150),(37,8855491124144945102947),(38,131953945624688),(39,2751725593),(41,61964384938171274156474513),(42,1245208),(44,282267860447734166629275320337),(45,16107331696),(46,4169414539314941124622),(47,1139547611097522290),(48,276896101591522423837835427811601871885259855049801760),(49,1121528813869736050),(51,931042140053053872351306637373),(54,1139547610426212536),(57,1121528812058116210),(60,414381195644887066),(61,76473413347497382798090256),(62,208915598712892),(63,9335137998007966294048),(64,1080966169043075104),(65,13892821145),(66,1139547611097129038),(67,8486213926214093299735),(68,76169189549684017462698016),(69,409868250168680467),(70,945855989319712920),(71,1080977173689663632),(79,16979845277),(80,1139547610359119986),(81,8855473083357954768918),(82,15975330754185635553294),(83,96723363439837994205577246),(84,50183103494211076549645555246727299116),(85,450378656582459409),(86,131956093378672),(87,7383693401798483610300884095459404),(88,12214255649),(89,30239791251481),(91,136904701599858),(92,139104395567159),(93,136904970133618),(94,1441255792728006688),(99,409845160357314579),(102,16321753051493542756696070),(103,32342455257716895141478406),(104,1441214006856851488),(105,166030081343529),(106,13892837533),(107,9298280541963483504663),(108,562982392705581081),(109,8855419008822787964959),(110,411078048925831928424854919469011013287970),(111,166031557738513),(112,4888630233094413367289814651764767),(115,1328580582980009990),(116,9187293788211378331798),(117,8855423544313554976880),(118,1625818158386462726),(119,139104932913266),(120,9298240006267967594703),(124,9298194897142962077738),(126,420),(127,9298276019114752237646),(128,23878351220444054044270614),(129,15975443381011771490359),(131,1139543212648317114),(132,792357796324427900863952191518),(133,14942272545964605792262),(134,2535600812170365878114905330147334),(135,145657968880994446161649843402404968677386),(136,9150670530328608038944),(137,222846737750257574251306500102),(138,1787947744971800582),(139,76171514199764860696469619),(140,20267163662),(141,41210956509472330595527811888132341792),(142,1080990366620844071),(143,517972787999858726),(145,139104932954293),(146,2535598340524442599377111708090400),(147,139104396075122),(148,139104932905167),(149,132505849290905),(150,1121528813869957273),(151,76171477040524195503800350),(152,8634058098081557733406),(153,827020419324106808711864508447),(154,120410617782426),(155,9335174026812032729202),(156,127008291520662),(157,8080601748070253985823),(158,623994322949904826874521190431),(160,136905372278937),(161,136903493353586),(162,9335133491663922421815),(163,134697892593714),(165,1288047087694594070),(166,1288047087694594062),(167,1288047087694561294),(168,74960263522849375241297952),(169,1288047087694594065),(170,1035927979517337616),(171,276878198151856822903196080689049770859957377495744518),(172,76473708761182570668073075),(174,1080966175754780784),(175,1823976541990764550),(176,9335137978771009937522),(177,2028377149487147582856308617043978),(178,1139537156407230480),(179,96723363813619171628343328),(180,76473745587089785239273586),(181,111838108831314865574789138),(182,1841990940500246534),(183,1751918947952836614),(184,193140409412957761349448032266),(185,93702893371527069541294135),(186,31133529438102815655477258),(198,265742616732360733),(199,94018043199622),(200,76171477031510404481728626),(201,4036603680928788265304912132200573380002644002),(202,14905419600110310195234),(203,1040445315523797018),(204,4169414564054086975519),(205,139103993290866),(209,60150102410084754279964678472482504744),(213,13208413748962376736809),(217,1468231208118312966),(218,10847144912192706764806),(219,4036603680928788265304912242890043921801691168),(220,19109822904840388575423500195379535894),(221,1072090532207288853195393327126),(222,66528037625904),(224,14942200488369695350790),(226,262474420308425724203454652439),(227,62266395027590213861113887),(230,16175030432),(231,76171514199766513923932342),(233,1121528264047124633),(234,1139547611097522345),(235,14698094739),(236,50033080918045),(237,18136064266755552825303066),(241,1382809556954843590091062144868479267229663263),(242,43432857034778),(245,10994736881380184383498),(247,66194370739048437453832234),(251,63145348291008882482235112238170464272),(255,747788327911550634074047643678),(256,202317723312173),(257,9335174029561080438988),(258,1139512970976903184),(259,16174538909),(260,1139543212648104124),(263,139104932823154),(264,136901345615986),(265,96722773211589328304013344),(276,9335174029561079971954),(281,132506923581645),(282,139104396042354),(283,132506587021328),(284,247603725516224686323537100806),(285,132506587021361),(286,76473745650167121278943439),(287,96723216239698468057604128),(288,9335137998015349203089),(290,9150404802557564420126),(291,6490997545790706143291930548224032),(293,13577348635934461501497),(296,139104932528242),(301,11289668611578937106450),(302,411077715827796721407591144832127819989007),(303,16175120498),(304,129208120197234),(305,981868287690743863),(306,12483543095),(307,76473745654669071705620632),(308,626472924366146532920622940275),(309,932347388050751520),(310,96723216208173269390852128),(317,623997044324469261067932500083),(318,139104932405362),(319,270233571908861969),(320,66524144861216),(322,139102986346675),(324,9335043406478376927403),(326,265738768441663502),(328,626472622171449992925896949875),(335,166042362265635),(338,7505259151439593693720241800364070),(340,203417369485362),(341,16711032864),(342,83566574952471),(343,75259875486049720714280998),(344,76168156491464247265910816),(345,9187577558973267173526),(352,927843779967442966),(355,3758358545),(357,2028387053914156230609479758241807),(358,4026990624),(359,139104932995303),(362,7584153648),(363,1139547609553813618),(364,8855364999162297057311),(365,175925618802705),(366,139104395829436),(369,9298239963925561212958),(370,2515303549404408924402198767779874),(371,1441218405239021600),(372,9187307274267624136754),(374,16979828889),(375,623997043918122919205192261664),(379,202317723639856),(388,940939013525403961419945697309),(394,2515266397298923014271456770277404),(397,183623744045070),(398,247724370401951767),(401,76171182000650979570343951),(402,2066251526631850197006),(404,517972787932479526),(410,183623744012302),(411,4612203994514123972650),(412,175925887434784),(413,225322014140726817328243908630),(419,15053047625036465766440),(429,792357796619918102712984354848),(435,1139543212715114672),(436,1504245711217672206),(438,100954161428932486692036622),(442,113652235457531251960594505),(445,1121528813869990002),(446,10994750418568285085706),(452,17594266599438),(454,2066251526631850164238),(457,68722698223645),(458,1139531116141191322),(459,69520835506141546326319119),(462,1062978718434410635),(465,563016481593032760),(467,63779392602162),(469,792374110107909430037184716818),(476,129207784546474),(477,355814609279770649),(479,16174547101),(483,30790016974870),(485,9150666024536668110878),(486,50180385232885341968700090921890496518),(488,1823976542863245327),(490,1135020366264647741),(494,9187564045424867795058),(495,14228775057),(500,950359037580492934),(502,5302173727),(508,14698094737),(511,1522266157712302098),(513,14295916658),(516,14698569842),(519,14351814606019314769930),(520,1892559),(525,424),(526,1139543212646965297),(527,96723400707168341942788128),(530,4575283464424284102690),(532,87971199066226),(542,15436759246),(545,1085454381883727902),(547,17594266632214),(549,68723436568618),(550,11437499269896189689875),(564,68723436552224),(570,792357796619945124310748626976),(573,121510733349021),(575,129208119640178),(576,9150666053128802877545),(578,76473745587108477205397618),(580,8634112156672665083962),(584,1117024661197520928),(586,58830449360938),(590,194620672491619),(591,1080977169931173903),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(605,8634112174819372351602),(611,9298140900131283918875),(614,9150666037732418633760),(623,76171181730478439482744864),(624,1058470171944542394),(625,13282160193960348811304),(626,13282196226605859799080),(632,11437233557518913028111),(633,139102113751193),(634,1504245711217672223),(635,16979796113),(637,819698566112215071),(641,9150666050928169631776),(645,1751943688038268943),(646,14942272559708702466054),(654,56628540162062),(658,7583760416),(667,1058458625931436205),(668,517973337956999210),(671,2312442300355490579888528234397719),(672,9298244509314483322985),(673,74962256185607575356833823),(676,202317723697256),(677,1657386792527921200),(678,202317723697200),(680,2312442301262406305528384630046738),(684,927827290380279867),(687,8855491084563197567006),(690,183632065585166),(691,563016481593065532),(692,130869909538289826031460366),(693,139104933027954),(695,1693419988130136120),(700,13651153627726985224245),(702,1693419988130267192),(703,91284894117785883143143462),(704,921139219441970303187357696050),(705,1711436585663037500),(709,9335174029561348718773),(710,58827831918618),(718,1135041810433212531),(721,896339319089276680710371368990),(727,58827899101234),(730,58827899101210),(735,68727060914224),(737,68727060520992),(738,122414291183437625738649622),(740,85214298890254),(742,15975330746489054158865),(748,56628540211214),(749,139103389261938),(751,1139547607003398258),(752,1139531115805499549),(753,143617366974359995321851920390),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(763,15089887040847405711394),(764,16174522521),(765,1121530463741853896),(766,30788406132753),(767,3547451),(768,562999985160060959),(769,3318025),(770,3481873),(771,66528037232672),(773,7583793184),(778,1771076599854733148174),(780,3758301201),(782,3187043),(783,50180425894264476946820392258879422498),(785,3186987),(787,86446239720610821031845910),(788,124259646742642),(791,11807033199947459985440),(792,166033839407118),(794,1139547610493132953),(795,3547439),(796,3186995),(800,1736911),(802,33801217365467661710479232388333880489371964375074),(805,3547447),(806,15975961310915394265102),(807,3416379),(808,9335137993614417010803),(809,8670956116774760177821),(811,1612345298024710199),(812,136904366006386),(818,409845160357371918),(819,3547457),(820,4026925088),(821,2028471242300489109506482273075206),(823,413),(824,321),(827,3318099),(828,16980582641),(829,9150233609146070204432),(831,3481935),(832,3514703),(834,3187027),(839,1974484),(841,3514715),(844,1058466323049701515),(846,1080944184179867760),(850,3449191),(856,416),(857,3416427),(858,3481963),(866,1116994974383554617),(868,1139547611097440370),(871,3758489632),(872,3416435),(873,3449203),(874,8855419042361449373723),(879,157232243326993),(881,986399381619105906),(882,3449209),(884,183623743627278),(885,50031738830877),(886,9298280541963484291187),(892,270242368740130830),(894,176476918431758),(895,3221569574),(896,1396146123604959254),(898,1135044011469906035),(903,127008761307175),(912,124259512262770),(915,76171514195260713998024819),(918,14295687315),(933,98968060395688),(936,1139547610090455154),(943,13577884589029197217822),(947,1441184320109936669),(957,14697947250),(961,819735405792378934),(963,837749804301860922),(968,1053963273782313099),(970,134155586986098),(978,202318529044587),(980,1134987379708313724),(989,1139547610761625714),(1009,1080992019109970070),(1015,428),(1022,9187460449436949430387),(1033,138554572242993),(1037,131955220398129),(1040,9335169523759611019379),(1044,626472622134709627167352127603),(1051,1121528264047370354),(1053,3383583),(1059,9187564045425672847533),(1062,1139543212648005808),(1064,9335137963375833579550),(1065,9150638968851158327395),(1067,3481959),(1068,9298212975317508284491),(1070,4612167953620597448730),(1071,14315231909132372639788),(1073,131951059501088),(1074,3547423),(1075,1360143716006101034),(1076,702640715096104976),(1077,16979828881),(1078,175929444204576),(1079,3948013091777675517969),(1080,13872514559911175979064),(1081,9335169526510470668403),(1083,1360145915297792014),(1087,1396182408629731366),(1088,1139547610090717298),(1090,16979845265),(1092,1085496717980688557),(1095,1441220604195176480),(1097,175929444237344),(1099,3449143),(1102,1612345298024603689),(1103,175925887369248),(1104,2213825479221526577166),(1110,3481903),(1111,1139535512979595432),(1112,819742001720664094),(1114,3383607),(1117,9335174026812368273522),(1121,3514655),(1124,43432857034774),(1125,355817358729936913),(1126,270242368471695374),(1127,626472622171535567917967384691),(1130,8634112154473641828406),(1131,8043600154838469697559),(1132,139104932995256),(1137,138550948626493),(1141,11437526324480443850790),(1143,124257364500594),(1144,8633787858466026315806),(1145,1116992773749678110),(1146,1117024661197946937),(1147,9335137998015014060238),(1148,3481969),(1150,11806479223651947700256),(1151,1080977170870697999),(1152,101716705247376),(1153,139102516559986),(1156,66498484090639526938230929),(1162,9298275992726473170974),(1163,1360145915297710094),(1164,1117021357562339383),(1168,136349642858551),(1171,1116979579207491614),(1172,129207784136843),(1174,11142315362309506523184),(1175,432),(1176,1139543212648317098),(1178,15053083657681976754216),(1184,32989040082969),(1187,287),(1189,1139543208487010334),(1194,1058466323049865370),(1195,1135033560404377661),(1196,16107307057),(1200,11807033199946923212832),(1201,1657393389933256752),(1202,131951059468320),(1203,14832853192),(1207,136905372786802),(1208,115462614106247),(1212,10403102867),(1213,1286289),(1217,202317723697169),(1219,1679520),(1220,14295416946),(1221,1139539913039519931),(1222,24696987756),(1225,139104597270716),(1226,819734300642762767),(1232,1441220603993653277),(1233,131955691208861),(1234,517972784979566618),(1238,1139539913509396685),(1239,1139539913509298381),(1241,14765252761),(1244,12215099446),(1251,136904767307808),(1258,487304290122605574901487157185215698616354),(1268,7302553858654636807934968194465862),(1275,1441214006856777753),(1281,9298240006262598221958),(1285,15089999657227509891106),(1288,104576695564619044209549341),(1305,9298240006267967471818),(1312,9335174027361318961352),(1329,307042983687456028022492430370),(1334,132506655146185),(1342,15503401095),(1345,16174530575),(1348,1378133375638200343),(1349,111838108835827811588194388),(1350,1085496717980950733),(1352,13318999609771288756258),(1358,1058466873409495179),(1361,15503376519),(1370,1441220604194979857),(1391,1058472916629209118),(1401,13208990287230585585702),(1405,97318256050320),(1407,129758144053347),(1417,136903493353653),(1431,16174973135),(1435,1139543212648112304),(1446,119860660609139),(1449,139104932528309),(1456,13892763783),(1458,136351656902713),(1464,8043600130098720235574),(1465,1441220608355901472),(1466,1747451634491203618),(1468,1819509228529131554),(1472,10551947455322220896270),(1473,14698111123),(1490,15503843478),(1494,16711753912),(1495,1135039063399309484),(1503,1058470171944542378),(1507,11031603344631304355874),(1510,11437499272096421175334),(1511,29922832695026112912244742),(1528,113260302041103),(1543,810742502202261534),(1546,1139539913509134509),(1558,945855987910377618),(1559,1736849),(1564,1974473),(1566,1121528814205984944),(1569,9335174030106943537182),(1575,1139544862318485692),(1577,11585690271164783878194),(1588,15772262570),(1589,927841589400092687),(1596,1058466322848104590),(1600,9298276032309361516649),(1602,9298240006267967209642),(1605,1116991675178483832),(1609,10537345169),(1613,9150404784419448447030),(1621,139104932765880),(1625,16175030483),(1626,1040418382992457758),(1633,98967590625448),(1634,927840490828922958),(1635,1035941176207327271),(1637,981870484633411611),(1639,9187564043226314096808),(1644,13893034119),(1645,8486186851288941322263),(1648,1035926881885814886),(1649,1117019163639873575),(1668,1085496717511073962),(1678,891425031574052344718489354278),(1681,767614100285683726121861111835),(1685,4125806661722910743014263376384913609589063714),(1687,549957784193497929607120731413282958934050),(1697,8276139231400080858972935762116627),(1698,1010267275345448851108805279782),(1699,487304290122605574901487157182466651111458),(1701,10551947481162623221791),(1706,1441218404903288849),(1716,1116992772810154000),(1719,8043708243427744768027),(1723,136905372786872),(1735,1117005969499996217),(1736,1139540462795194525),(1740,13208386729564038815799),(1743,1080992565912535083),(1745,708177872841491411418101317646),(1752,9298240005716868702286),(1759,1135035761441079339),(1768,10551947454772330766350),(1773,981871590654828571),(1776,14698340499),(1777,166033839439910),(1779,131953677172766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2c3e687a50fa5 0x514005866f0d86 0x2064177835a82b7 0x2c337865d0526) (w 0x3e20cec15b028a 0x3e612a81e702e6 0x56c07c80050339 0x24bc31b864b028a)) (q (w 0x56e0c3829e828b 0xad40368177130d 0x19743e6886d0d8a 0x258c3e941738cde) (w 0x8c44fb873102e6 0x51414987cb0f9a 0x2c33786c30cba 0x344c9417384ca))) (q (q (w 0x8c4136400d88e2 0x18440c419d9032 0x954154866f0cba 0x18dc0ad80fd0da6) (w 0x51c2e74061925e 0xc428c816f0136 0x21dc2f7854d035a 0x197411880d11bc6)) (q (w 0x1b4c154866f0d86 0x24bc31b815b01fa 0xbfc17e89a503ce 0xc612a85af0602) (w 0x208c43589590501 0x67418180310eba 0x19bc32e82930922 0x1fec24f836c828f)))) (q (q (q (w 0x1d7400680d510d6 0x16bc01882fd0606 0x51c2d0806103ce 0x1a040a284b30b7a) (w 0x954132800b0fde 0x170c40f400d82e6 0x11cc4d940319032 0x6b428688010e8a)) (q (w 0x3444fb8de3032a 0x112c17f8301104a 0x79c4d285af18a6 0xaa4006815b0062) (w 0x1974132817304aa 0x24bc2ff86370cde 0x1400580fd0da6 0x5a4141858a801b))) (q (q (w 0x3400582930ea2 0xc407784a48063 0x51606483cc80c3 0x8c433786c30a99) (w 0x181c03087d0828f 0x1863e6800b001a 0x1f4c11885bf0f95 0x1863e680610016)) (q (w 0x260c03485010635 0x14030406981be 0x129400680ee80c3 0x5a600580318062) (w 0x197423a80450a49 0x1cac09240458cde 0x36403e873d0e7e 0x5ce33786ef060a))))) (q (q (q (q (w 0x74614980030795 0x4943b1416982d2 0x4963ad875d0eae 0x49404181730561) (w 0x56c171813d031a 0x34497863702d2 0x7442d0800b00c2 0x256406f867a824b)) (q (w 0xa4c27984f7099a 0x1d7206fc92f0c6e 0x18bc292895912f6 0xc0c0f380df16ca) (w 0x19bc32e8491033a 0x49400580610526 0x1160058293008a 0x23a018c00b0062))) (q (q (w 0xad464980d5175a 0x149447180890e8a 0x18430585c313ee 0x114337865d024a) (w 0x50c61740898062 0x223c43182b5011f 0x1840448825060a 0x114337865d001a)) (q (w 0x245a006c0050062 0xa4c25d40318a16 0xbf41f88160808b 0x18616382cd0e46) (w 0x2dd412982950061 0x24bc31b86690b5e 0x8141324031856e 0x27c44287088113)))) (q (q (q (w 0xb1c13280890ece 0x226337865d057a 0x544181809f0ec1 0x27e04487d104ca) (w 0x18603085f91241 0x1d9c4b084f71241 0x27c03087610606 0x2243e8866f0cba)) (q (w 0x186002800d0526 0x1392044c24d0629 0x8ac044409f9522 0xb34367829d03fa) (w 0x219a044c92f0c96 0x275206ac1e1044e 0xb3436780890616 0x342a284890c8a))) (q (q (w 0x1f1c3c285a10b7a 0x3f436986a5035e 0x184497863701aa 0x37e00587cb0f92) (w 0xdea092c1d5199d 0xba209ec6cf044a 0x8da0a8c2b504aa 0x345e682db035e)) (q (w 0x24bc325866f0cba 0x236400640df81be 0x37e03080df056a 0x129406f86c90909) (w 0x184006800b0526 0x139c096826681bf 0x3405c829301be 0x2752030c00500c2)))))) (q (q (q (q (q (w 0x197419c86cf061a 0x37e07e86a50cde 0xadc096c2b91a8d 0x1f4c0d780d501be) (w 0x1f1c3e584890f92 0x18dc00685450f0a 0x18407e86a5125e 0x54408141618016)) (q (w 0x168408d4103901e 0x18400687d302c2 0x40c1ad411b8016 0xa4c08d80f9103e) (w 0x192c31b866f0cba 0x140058061125e 0xab402c871281f3 0x238c1df85f902fe))) (q (q (w 0x197407c800d0672 0x1a3a02cc0610cde 0xc02c82b50286 0x14fa02cc00d01f2) (w 0xa74150830d0456 0x19bc32e83390d9e 0x1daa081c92f0c96 0x1cc02c898702ee)) (q (w 0xad415d87310d8a 0x1f4c0d780d50206 0x1e143e387cb0f92 0x18dc07c800d0526) (w 0x1660058061125e 0x1841498003025d 0x1ce1eb80728237 0x11600580f90089)))) (q (q (q (w 0x4ac3b083090ffd 0xa4c1ad87430bf2 0x4be030800d0016 0x147406a822b0595) (w 0x36fc40b877f10ce 0x18dc40f87a7101a 0x1640058061125e 0x1ddc018876e82a3)) (q (w 0xf8409d81618eca 0xc1403e800d01f2 0x19740a8888f0dde 0x4ee02c800b0cde) (w 0x46c07c80730019 0x19740a8888f056a 0x98a039c0590cde 0x18040ed8ccb0bf2))) (q (q (w 0x19744478305001a 0x4ec03981610cde 0x544182807d111e 0x2c33786ef0cba) (w 0x142c3f9407380b2 0xbfc12983e116ea 0x6bc28e82e710fe 0x203440b882b125a)) (q (w 0x4ba08dc1e70f4e 0xd6c08d88fd01b2 0x1bbc32e800d0526 0x17fc32586370cde) (w 0x1843f78693125e 0x46e03980590016 0x81c40086eb0ec5 0x1840068dbf008a))))) (q (q (q (q (w 0x11603980590016 0x4ac0e681790e0d 0x23c38e412b801a 0x7dc1f18d6e811f) (w 0x16bc0c48031040e 0xad4095808f0b6a 0x1f406c888f156a 0x1cc08d8045060a)) (q (w 0x197407c800d00b2 0x24bc2ff866f0dde 0x2c03087ef0d26 0x4440064031800a) (w 0x8fc0b3882a808b 0x19bc32e8293008a 0x1160028061001a 0x3202cca0b068d))) (q (q (w 0x1040228031027a 0x340e784a909ce 0x114149803100c2 0x8a2005c0050016) (w 0xd54013400d8076 0xc60418746804f 0x1063828b1306ad 0x124429286c30495)) (q (w 0x13cc5b240458cde 0x1da42e185250f7e 0x2c3d580b10f72 0x8c40de40618006) (w 0xc3bc877d0eea 0x1861f08061065e 0x12742ae85a505a9 0x187c2fb82e10d42)))) (q (q (q (w 0xc0416486370da6 0x149449780fd05fe 0x182039c2310c16 0xbfc06e40618822) (w 0x24bc30585250c6e 0x1cb43fe407d8462 0xad405f83df0866 0x19429284470e4a)) (q (w 0x230c6d18825098e 0x18419887ef01b6 0x182041c4a709c2 0x20c135408f8252) (w 0x23c13582e3011e 0x23e41b86408107 0x1420880610106 0x178c36d85808107))) (q (q (w 0x366038806b07a2 0x182c02e86d104f2 0x2043c380910d62 0x2c3c287c70912) (w 0x336407580830b42 0x36e004833100c2 0x1c640f38091021d 0x2a41ef871d001e)) (q (w 0xc04032806b02b6 0x1494146863705fe 0x8c4005892f0c16 0xcc40048cd901d6) (w 0x36c0308083004e 0x36443a3400f8b7a 0x1dac2d183030a32 0x182c00786b305fa))))))) (q (q (q (q (q (q (w 0x336407580830d62 0x33a007c0090662 0x227419b809100e2 0x12243e9878700ba) (w 0x1a943e387cb0f92 0x1494305827901fa 0x36fc0ba86fe804f 0x2a4048806b101a)) (q (w 0x137c14683010b86 0x18dc13c815b004e 0x2c497860b0a4a 0xb8c3b540278462) (w 0x3ac041800f004e 0x3e004833119b2 0x31c1fe80950ac1 0x174368827901b2))) (q (q (w 0x2043e286b10c16 0x1f1c3e6876b0912 0x1842d0800b0f0a 0x136416a40278106) (w 0x1b0c17b83d1032a 0x74c39e40818cde 0x4142c684470182 0x2a2060c06104b2)) (q (w 0xa3413c83010102 0x2c118860b0a4a 0xbaa040c92f0c6e 0x1b540db80d303c6) (w 0x20446cf88190096 0x56c0608081100e 0x24bc32786b30c6e 0xcc403085a10d62)))) (q (q (q (w 0x16f400780270106 0x17dc6a181748103 0xc040d486d10722 0x1bfc358849504f2) (w 0x8c40f386cf0cd2 0x1dd447887710eee 0x2043b287730ef2 0x1842d085bd004e)) (q (w 0x1044007c00f0106 0x21bc1f1871e804f 0x206434e80090ff6 0xcc466c87cd00b6) (w 0x170c3d4405b8106 0xcc466c80091bc2 0x16e02d802704d6 0xf8c21980bf0c4d))) (q (q (w 0x2d3439385fb0846 0x9c02d894700c2 0xec15940278822 0x10442b584a51102) (w 0x9c04780608077 0x3c17140278822 0x3e013876b0822 0x1dac007803b05c5)) (q (w 0x140418061004e 0x9e02b80a4801f 0x182a007c3e1001d 0x1ee44dc874d0606) (w 0x2c197803b8f56 0x3e00283e1001e 0x30ba02dc97b0e8d 0xfbc01e4061906e))))) (q (q (q (q (w 0xee005803a807b 0x182c47c86e500cd 0xb8c20d80fd08e2 0x1df43ba876b0ef2) (w 0xad44b240678006 0x26b44d18357175a 0x1daa040c97b001e 0x7fa041c00f05b2)) (q (w 0x20c14681090102 0x129c4bd895917e2 0x19bc32e841b115a 0x1d1a040c00f00ce) (w 0xbdc2ac83030332 0x20c047c2310c16 0x22b4040815d02b6 0x206007841b11f2))) (q (q (w 0xa3415a825105c5 0x25ec4ac8bf112ca 0x572054c083001e 0x56c04180a9011e) (w 0x19c20d88f9115a 0xa32033c081001e 0x20c007895917e2 0x7942ac860a8103)) (q (w 0x2044bd8ddb02ba 0x19e033800f0106 0x1d7c31884b70669 0xc0c3a3897b17e2) (w 0x1dbc3bc82310c16 0x19fc04180670eea 0x3c20d88f9115a 0x30ba033c03b065e)))) (q (q (q (w 0x149447182b51956 0x32d2040c97b0c16 0x12cc03e81e700e6 0x1df43b587730eca) (w 0xec19780030016 0xec0018de700ce 0x8840408bf080e7 0x106c456800f0386)) (q (w 0x172040c5250462 0x34ac65a87bb0646 0xb842a685190102 0xbf417f830103ce) (w 0x182c23482f700fa 0x2c118808302b6 0x23e42d080670966 0x3f4369841b115a))) (q (q (w 0xec197800f00e6 0x5744bd864c80cf 0x3c497877911fe 0x1401d8067065e) (w 0x17e449382c68077 0xc4bd870b0076 0x8bc221870a80cf 0x1dac181803b0cd2)) (q (w 0xc0c16689270006 0xc3b580670e8e 0xb440114003800a 0x19e0c084288047) (w 0x3c00581c70f55 0xc011803b0bf2 0x38412f40238076 0x2143f986010fca)))))) (q (q (q (q (q (w 0x1ce01d800f0f86 0x235a03eccb30075 0x2c3d587af1a96 0xfb40394081801e) (w 0x1fbc46180230102 0xb0405f843706b2 0x10cc03e8003001e 0x8e00782c1017e)) (q (w 0xe1c2d7827314c5 0x6dc44e85090326 0x1ddc47885a303ce 0x16f4621810703ea) (w 0x1dac2d0803b0a8a 0x1dd43b787730eca 0x106c42b86b10d66 0x1c2a039c4a7001e))) (q (q (w 0x19743bf8ab507e6 0x1dac01d866f00e6 0xc011803b04be 0x53c01487148047) (w 0x10bc05f83590bfa 0xfcc54182b50866 0xb3c0078d770dda 0x25bc01d80030046)) (q (w 0xa601d80230006 0x1ce01d894b1885 0x10bc44783590df9 0x35dc3768a83056a) (w 0x8c01d80730efe 0xa43b7876b0006 0x18c3854073801e 0x17c3bf83051196)))) (q (q (q (w 0x1dbc0398cb503ce 0x3c01180290ed6 0xe00280030076 0xea007c2c50849) (w 0x1c42011c003040e 0x19a4117802987e6 0x1eac058874d0606 0xcbc011803b0016)) (q (w 0x2e16f80038006 0x20aa011c04d0005 0x21c201dc815066e 0x207440f84811232) (w 0x13633786e10f6e 0x1dfa01dc03b1045 0xc64001405f866e 0x1ce18b800280c7))) (q (q (w 0xa03ec1ed0005 0x484001408183e2 0x21617d80028107 0x7aa047c31f0005) (w 0x2c12d40a98016 0x30619580028163 0xa069c32d0005 0xbc400140db85f2)) (q (w 0x38654e800281bb 0xa075c98b0005 0x2c54440f98dc6 0x41e34c8002820b) (w 0xc52084c00b0afd 0x14dc001410f8016 0x44e00581128223 0xa08dc6530005))))) (q (q (q (q (w 0x30540014121915e 0x4ae00585f08253 0xa097c8890005 0x2c2f1413b91de) (w 0x546005837c827b 0xa0aec5e10005 0x2c1d540038086 0x58600581c48087)) (q (w 0x6ea0b3c00b0aa1 0x2c04441698016 0x40e00581028113 0xa22005c00b01b1) (w 0x366047815d08fa 0x25404b88d50ac1 0x840c840958192 0x86204803f0e42))) (q (q (w 0x842cf86290f21 0x8639087950812 0x23543df8c9b0ab5 0x5764298814807f) (w 0x5ce3da83370f7d 0x27a20bbc2810ed1 0x5e620781710d56 0x17e3ba805f0eed)) (q (w 0x1d343df8313113d 0x5dc3be417f9372 0x1efc50887ae8303 0x1ec44dc87b70e9a) (w 0x1edc0b987b8831b 0x17e02f877882e7 0x1d1a0c8c67102fd 0x1df4458877f1342)))) (q (q (q (w 0xf544a087348327 0x53400884468353 0x21720dbc7ef1186 0x1ebc3d8874d01f6) (w 0x6ee3b487b70f7e 0x205c40f8c811b31 0x21c1e341c58f7e 0x21e07e8897053a)) (q (w 0x8c463c82f7004d 0x24bc1e585030d86 0x1143da40278cde 0x378c2928ce3057a) (w 0x774022c41b115a 0x7362a18502838f 0x71e00283cb038e 0x378c10f8867072d))) (q (q (w 0x31c5e741d18462 0x140c022854283a7 0x150a0eac3cb008b 0x17c0b985030c0e) (w 0x150a01dc04d0076 0x9e1e58503004e 0x17e1c481610299 0x17413c821b04b9)) (q (w 0x150c15485250462 0x9243a58091037e 0xbf404280030252 0x7540c384910a06) (w 0x106c1e586d1115a 0x4a60e384a70d62 0x6540b0c1cb0a91 0x20840eac1f50a32)))))))) (q (q (q (q (q (q (q (w 0x1ac048815f1052 0xbdc02e800300e2 0x8c40ad82fd04f2 0x19bc36184910a4a) (w 0xf2c0e6841b115a 0x4a600281c70252 0xbdc28981d51909 0x58406741d58462)) (q (w 0x13401d81c50a36 0x1c404883d103aa 0x9e417b85690006 0x1494118815b05fa) (w 0x1b0c45688570922 0x19bc20d892f0796 0x73409481c7094e 0x92404241298796))) (q (q (w 0x4a20e2c2fd02c3 0x8f40e84129800a 0x2441e641c7894e 0x77410d81cd8006) (w 0x4a406881c703ab 0x149413c82fd0cba 0x24bc2b480710c16 0xbdc20d88ad02b6)) (q (w 0x71e33786c30462 0x76e4d78c7904d1 0x15a402b81c70f5e 0x24bc09484a709f6) (w 0xbdc20d88ad02b6 0x71e33786c30462 0x7e40efcbc70211 0x6bc43380d103c7)))) (q (q (q (w 0x13f40e387750ed2 0x106c456815b0cba 0xbdc305852504f2 0x71e33786c30462) (w 0x1fdc2ae851f03a5 0x134c1ca85710a92 0xad42dc82030b6e 0x1c4305852504f2)) (q (w 0x56c497856900d6 0x8c417b841b115a 0xc7414a866f0d86 0x219c6f181d1101e) (w 0x106c456852503ba 0x19bc32e80d10462 0x79e100819483a7 0x74c001809102be))) (q (q (w 0x1ac4368812901a2 0x149413c82fd0cba 0x1ac03881c70c16 0x22b40ad892f0ad2) (w 0x1b0c11882f70836 0x2640f741d38cde 0xc22387b103ba 0x2c0488095018e)) (q (w 0x15a40e988d50f6e 0x24bc2de81290b42 0x22b40ad86b10da2 0x149413c82fd0836) (w 0x1b0c11882f70c16 0x732005c1c70cde 0x176406881dd0026 0x1da43bb81af10ce))))) (q (q (q (q (w 0xbdc0e3800b0eea 0x8c40ad82fd04f2 0x1b0c456860b0a4a 0x2e337841b0cba) (w 0x71e11886e90719 0x5460fd8bc702a1 0x23fa0e6c3cd0cd1 0x230c02f805703b6)) (q (w 0x1e6c09484a70fde 0x2c40887b90ef2 0xc2c06741d389fa 0xb3411580950196) (w 0x191404486cf0146 0x22b442b82e501aa 0x1ac420d83290da2 0x4740e9804b1032))) (q (q (w 0x201c3bc87b91022 0x16842de800b0f36 0xabc14e400b8252 0x1fdc08581948113) (w 0x3c422383110147 0x219c0e8831d102e 0x1974068860b0dfe 0x1740388525056e)) (q (w 0x19bc361823105ee 0x74620d88ad02b6 0xadc02e807103aa 0x56c06882f705fa) (w 0x129c118860b0a4a 0x22b433786c30cba 0x8c40bf41d38836 0x19bc32e81d303ab)))) (q (q (q (w 0x76e31180a883a7 0xc4418685ef0066 0x182c0688de30442 0x1da43bf81af0462) (w 0x74c3b287730eea 0x19bc20d865d115a 0x258c40b41d389fa 0x24400141eb901e)) (q (w 0x6bc43383cd03ba 0xbf415b807103d6 0x56c06882f70ad2 0x24bc118860b0a4a) (w 0x22b433786c30cba 0x1e943db41ed8836 0x19bc36181ed0f7e 0x1ddc3d2877e83db))) (q (q (w 0x74c33786c303da 0x93415b829c83a7 0x19a4188810883db 0x4541e8862b16f2) (w 0x1fec51983830116 0x1c403580f107b2 0x209427e805f11fe 0x1de43cd80ab0e3e)) (q (w 0x3c620d88ad100e 0x206406a812d01bd 0x7b407880df8096 0x230c4568857112e) (w 0x4743f7841b01fa 0x201c3dc8811104a 0x129c00581d30f36 0x2e00281290b42)))))) (q (q (q (q (q (w 0x24c429680dd1041 0x592084c00b094e 0xa0410c8389018a 0x197467181af1aaa) (w 0x95c1e841298cde 0x20744028b7910fe 0xf4c3c5412d8f2e 0xd64256838305ca)) (q (w 0x126c194811f092a 0x219c02b8077025a 0x7b420d88ad0a3a 0x33a096c0fd112e) (w 0x32c115811f095a 0xe242ec805f012a 0x7b436987ef1186 0x74e0c380fd112e))) (q (q (w 0x7e4405815d0c89 0x85c36786690502 0x1514096818703a6 0x3f4369841b10ae) (w 0x33c1e88222825b 0xa8412b8b790196 0xaf443f8281037e 0x200c40a880f19c2)) (q (w 0x4a40f6812d0f26 0x106c45685bd0172 0xce2094c0fd112e 0x208417e8669001e) (w 0x14e424a8519075e 0x3e337865d0b7a 0x7be10d82150149 0x15dc31d80430ab9)))) (q (q (q (w 0x640678001019a 0x197410b8389012a 0x1e0407e86d30cde 0x137426087b703d2) (w 0x24bc3d981ef097a 0x1ed420d885711aa 0x13ec1f287ae8087 0x1734388800f0086)) (q (w 0x1ed446a87bd0f6e 0x24bc09487810f66 0xbf40ee81608087 0x23c40d7800f053a) (w 0x1df43bb88b1048a 0x10c3b287750ed2 0x2c08480fd112e 0x13ec1128b36801f))) (q (q (w 0x23dc62180491482 0xf8409782330a5a 0x1c741f287ea8087 0x1e2c1f2870c819b) (w 0x366419484ad05ca 0x147403b8065019a 0x12b43224109835e 0x1b3c24d8d9901aa)) (q (w 0x1dc0328217019a 0x6bc084818703a6 0x215c45685a10a8a 0x33607e86d30836) (w 0xeec084c1410e75 0x173438d83e50fd2 0x3343c9880319c2 0x33649785bd0172))))) (q (q (q (q (w 0x6c41d7816f10bd 0x22b41118539092a 0xd7407641298836 0x4a410a83291a3a) (w 0x24c00a822b044e 0x794464807709f6 0x1ed446a87b70092 0x16f42a280cd0f02)) (q (w 0x33620d88570b42 0x3343b480b910a1 0x129c00785a10086 0x103c5ba400f8016) (w 0x17c0f682a100d6 0x1e9c40682bd0502 0x225c3f788c31056 0x17a021c1af01fa))) (q (q (w 0x22b43f788c30232 0x2f4042405f8836 0x43205eccc30e96 0x12fc26084ad0316) (w 0x2fc064843706b2 0x1c40d7841b10ae 0x13f402f82bd0542 0x33607e8897035e)) (q (w 0xa045ba840f0541 0x363c3f3878b03da 0x1ac03b80fd112e 0x3c066804281db) (w 0xf9439140cd89fa 0x1dc03280cd0fe2 0x33600584fd00be 0x15f402cc37900b1)))) (q (q (q (w 0xaf417381bf0746 0x205440b8ce10ae6 0x1b8406687931006 0x3c2a2866f0cba) (w 0x336253800b025e 0xb9c2be80590add 0x16615e865d0dc2 0x14741f2850b0edd)) (q (w 0x95c094c08503ba 0x225c2f7887f0492 0x89c38582fd061a 0xb1c16681bf01fa) (w 0x22c460781af02ee 0x1dcc3ba877d0efe 0x4bc00780cd0eca 0x363a066c4a70016))) (q (q (w 0x15f43d884f512aa 0x12d425c810b0072 0x1ecc3c081b102ea 0xdc05441618f7a) (w 0xfdc0b0818b8446 0x18e405883a70aba 0x89c5bc8b750c46 0xe240a680a50126)) (q (w 0x24bc3d9878109fa 0x1b843f786811186 0x1b4c20d88ad0cde 0xf9463540b181fa) (w 0x1c445b980b102c3 0x326c33780ab0cba 0x1ed43b487bf0f7a 0x2c06687810f66))))))) (q (q (q (q (q (q (w 0x58c0dc40cd801e 0x6ac17281e903c2 0x203440f849b0652 0x23ac20d88570f4e) (w 0x6fe07e8897035e 0x57c0d584ad0329 0x7a40f0849b1b32 0x147402f80950196)) (q (w 0x215c45683890232 0x6bc47586d30836 0x35120f7c0fd112e 0x32c0e481e902da) (w 0xe242ec851d012a 0x6bc25e80fd0da6 0xffa0f8c41b10ae 0x1aac35686850216))) (q (q (w 0xe9c20a837909c6 0xa6414d83a30afa 0x15cc33786e1034e 0x7242be41f38196) (w 0x88411180cf057e 0x15f20f9c1f311d6 0xaf408681f5895a 0x1b4c33786e1012a)) (q (w 0x7bc038857301fa 0xaf4150829d0312 0x6bc07e8897037e 0x1dc1f287f0837f) (w 0x207405581f10e46 0x6fc40587a302ba 0x8ac02c415d8a8a 0x205440b85730502)))) (q (q (q (w 0x15140ae87931006 0xd411c41bf8cde 0x14e424a80130a46 0xf843b740358a3a) (w 0xd4067835d03ef 0x195c2ae88eb04ae 0x1dfc47881af0356 0x1dd448a877d0eee)) (q (w 0x215c0df87650ee6 0x3f436988970836 0x160c1d8866a837f 0x27409e82750ace) (w 0x6c400c8328813b 0xe240a68015013a 0x157437787ef1186 0x215c1ba80fd0da6))) (q (q (w 0x27633786e10836 0x27409ec3e118d5 0x23543de8c9b0f6e 0x1ed43b4803f0f7e) (w 0x1b4c0df87810f66 0x3c00580cd01fa 0x225c0d78088819b 0x6cc25e408981fa)) (q (w 0x2bca0d9c1af0cae 0x10cc21b859d06b2 0x7320fdc1af017e 0x6cc25582b916ea) (w 0x1c40b6816f0cea 0x17c03b88ad00d6 0x224126825709fa 0x106c42b81fb0542))))) (q (q (q (q (w 0x6240d780fd112e 0x314084416f8112 0xf9438d41098712 0x1dc03287e9039b) (w 0x5bc670810903fb 0x2c066812f001e 0xc6c0fb416f894e 0x14740ee85170706)) (q (w 0x1fbc3408a830eea 0x5be253800b02de 0x46402f849b03e1 0x1c720f8c41b115a) (w 0x19d40d9849b07ca 0x2240c4825702da 0x1dc038841b10ae 0xd2044c06500d6))) (q (q (w 0x264139889d019e 0x5e422382a10546 0x126c6cc832906ee 0x1fac3f987e70f16) (w 0x1c403b806b0112 0x16842a281af03e2 0x3f444b841b10ae 0x4fc23d87f6806b)) (q (w 0x2de40bd80510216 0x1c6c17e830d12ae 0xad405582cd0d9e 0x1c14219859d0b6e) (w 0x2fc06580c50e76 0x4241c4814d19c2 0x200c3c987ef1186 0xd40fe8035102e)))) (q (q (q (w 0x7240f0809e80a3 0x2a0c044c5d90a3a 0x366432b83770af2 0x1dd43bb877f11e2) (w 0x1b4c02887650ee6 0x5bc20d80fd10ae 0x3342d0800f0a8a 0x2ac014400f8016)) (q (w 0xa63b487810f66 0xddc0e4816d1269 0xca408f82210032 0x31ac1f2899480a3) (w 0x2c00780288133 0x85c022400b800a 0x6540858078801f 0xbdc06887ff08be))) (q (q (w 0x150c140828503f2 0x9c04284910a06 0x3c37f818703ba 0x19bc361865d04e2) (w 0x1c40d7800b00c6 0xf32007c4fd00be 0x2052013c15b1016 0x3e00788110c0e)) (q (w 0x16cc15080bf0fc5 0x16440cf8b53056a 0xa607e8897035e 0x152439d84d30c69) (w 0x1464014881113ee 0x1974005800f0246 0x3212007c66f0d86 0x129c0e840298342)))))) (q (q (q (q (q (w 0x230c0d780f0808b 0x77402288110fde 0x9c4253800f0052 0x76c2f7400f8016) (w 0xae40f18de2808b 0x1e6118860b10da 0x1dcc3ba8779035e 0x2c138800f0eca)) (q (w 0x106c456866f0cba 0x134c2a5400f89fa 0x48c2c885190b76 0x27e15a824b0f7a) (w 0xe0c6f1808b02e9 0xa4519831103ba 0xf643d8809f0f7e 0x1ac635899518f2))) (q (q (w 0x182c02e886d00ae 0x1ed43b487b90462 0x129c00787810f66 0x1b0c32e800b04e2) (w 0x3e20d88ad0cde 0x7a4014c37702e1 0xbdc0dc8d990652 0x6746f183330786)) (q (w 0x150c436815b0572 0x18c2c584910a06 0x22b433786c30cba 0x22e0d7841b10ae) (w 0x13640cc81710371 0xddc25681e9030e 0xca420d88571b32 0x150c076409f835e)))) (q (q (q (w 0xec04f882303de 0x11201dc1af009a 0xbdc0fc809f00d6 0x56c15c8de303a6) (w 0x1974118860b10da 0x106c456866f0d86 0x37c4124045835e 0x1684022879b100e)) (q (w 0x9c40d7808b0076 0xee20d8857115a 0xbf40f5858b1029 0x8c4305886d057a) (w 0x1b0c32e803b1022 0x25c2b0403b8cde 0x4c06782570546 0x13641188de30bb2))) (q (q (w 0x1ddc47881af1b32 0xec3b987750ef2 0x106c42b88ad04e2 0xee07e86d3112e) (w 0x1ef42c587a50f7d 0x182c11882fd037a 0xec3da87b90f6e 0x2c33786c3001e)) (q (w 0xee0d786fe801f 0x13620d88ad043d 0x28a045c2d30081 0xc443f4814b18f2) (w 0x6b40d3831d00ae 0x13433484fb1186 0x2c13887ef0dfe 0x205c3ba88030f26))))) (q (q (q (q (w 0xa6c085816a80af 0x8641c4814d0192 0x1fbc4618677035a 0x113204bc0fd0da6) (w 0x88c03583d1081e 0x3f44568897012e 0x2dd430e849d0836 0x2c138805716f2)) (q (w 0x1dd4401879309fa 0x2cc10b838880af 0xee4045873b018a 0x2c253805703ba) (w 0x48a02bc775001e 0x3c00580570a5a 0x25e140881480af 0x19bc02c409f80ae))) (q (q (w 0x205c2b9809f0456 0x200c3c9800f0a8a 0x2bea02bc057102a 0x24c4426820907e2) (w 0x67c253805700c6 0x17a02bc00f0016 0x3c02b84fd1506 0x28e064844c813f)) (q (w 0xaec1dc808b0e51 0x2ce01d86cf03ba 0xaec4a081c5010d 0x129c1dc808b0e52) (w 0x142c12b82a4819b 0x77428e83e50ede 0x8bc5ba870b019a 0x2c13884a70166)))) (q (q (q (w 0x1b4c44b81af001e 0x1dcc3b2805701fa 0x4a438540b3813e 0x1cc5ba824904ae) (w 0x64c0c0887f1aaa 0x1d943b980b30efa 0x3c0058271013e 0x225c337865d035e)) (q (w 0xea039c05701fa 0x24c442681dd044a 0x129c02b807300c6 0x46a02bc00f0016) (w 0x2a3413d8b2f06a6 0x42c07b87b10e9a 0x1e0425381b102ea 0x24c0c587b50f66))) (q (q (w 0x230c27e8389029a 0x58420d88ad0fde 0x2dd411387110c46 0x9c40c880ab16f2) (w 0x1ecc3c0800f0016 0x2c2039c0570ed2 0x1efc0398c9b0132 0x1da4007800b04e2)) (q (w 0x31aa039c0570f6a 0x8942ca821f165e 0x24c44268c4f03ba 0x106c456807300c6) (w 0x3c00584a700ae 0x7a40d3816280af 0x134110838903c2 0x102039c41b115a))))))))) (q (q (q (q (q (q (q (q (w 0xbf439d80b500a6 0x19a415a82bb0eb2 0x19438d86cf0726 0x200c3c9827100e6) (w 0x5ec0744041902e 0x103c39d80f70eb2 0xe240a680bf018a 0x14e3c987ef1186)) (q (w 0x27e10c80a307a1 0x2de45ba871b00a6 0x9c40df80410156 0x3f444b800f0016) (w 0x203c3ba88030f26 0x12404b404180ae 0x1e4c138807300ee 0x43c17340739006))) (q (q (w 0x14c207881501ee 0x1c6c04f8389029a 0x2de45ba822b044e 0x1042de80730156) (w 0x1e4c4018775101e 0x230c007800b04e2 0x225c337865d0fde 0x227a020c05701fa)) (q (w 0x6cc24d80a903f2 0x4540b6862b0cea 0x6bc051807100ee 0x271a019c033030e) (w 0xcc3bb8d9909a6 0x19bc32e803b0bb2 0x3f444b841b10ae 0x3c02b81bf0082)))) (q (q (q (w 0x2f3c2a084bc80a7 0x1c4035822b044e 0x9c40d080a303e2 0x225c20d88570a8a) (w 0x1ce11281af01fa 0x23c411582271a8d 0x14c03987650ee6 0x2c13881bf0b42)) (q (w 0x106c42b800f0a8a 0x14e02081af00ae 0xce0d080331885 0xa74019812d11e5) (w 0x17640ee80850492 0x215c337865d0076 0x6bc07e88970836 0x122019c0630b7a))) (q (q (w 0x168462181f100ee 0x33a01dc5450342 0xa8417282570032 0x2144479832910fe) (w 0x4b43b287730eee 0x16f4019803b0456 0x68402081af00a6 0x225c007800b04e2)) (q (w 0x5d2019c05701fa 0xe240f481e1012a 0x106c456804d0442 0x5d201dc0fd0da6) (w 0x9c42d08051044e 0x1063d987810a8a 0x1ef401f8c9b0139 0xec04a80150082))))) (q (q (q (q (w 0x1efc09e8389029a 0x22b43f788c304e2 0x1e0407e86d30836 0x23543b487b50f66) (w 0x26401d403f8f6e 0x1da43da87b304e2 0x64260403b8f6e 0x25400a815f02ea)) (q (w 0x1fbc4618389029a 0x3f4369841b10ae 0x85c17284c0802b 0x89c5bc80150432) (w 0x1edc01f85bd0076 0x1ecc3da876911aa 0x106c42b80330f02 0x2c138800f00ae))) (q (q (w 0x3e2e4800b800a 0x1fa400780650399 0x3e00580f303ca 0x10ca00ac57300b1) (w 0x1c8a019cb6107d2 0x1943868719021a 0x2fc49480328077 0xee2019c0f3088e)) (q (w 0x4343f8808b01b6 0x1fcc3f387350f16 0x13f402f81e50066 0x111c06480c5036e) (w 0xf9401d403381e6 0x17c0db81fb0086 0x32420d885709fa 0x5043f8403b888e)))) (q (q (q (w 0x1cd43c58cc5021a 0xcc01d87f30fce 0x111c0db80c50192 0x3cc0f2800f00be) (w 0x129c09784fd0016 0x20c13d8192801f 0x7741dc85170752 0x129c00589290a3a)) (q (w 0x1dd41f0866f0cba 0x9ec1d44033801e 0x24a406d83b90a2e 0x95c0af403b894e) (w 0x6044798b79053a 0xcc03780750076 0x225c0f683e10ede 0x1dcc3ba81af01fa))) (q (q (w 0x3e005800f0eca 0x2ac3d783e50e21 0x1e043d9876903ca 0x3e00580f3001e) (w 0x744068830d02a1 0x205c408860b028e 0x197427e87931006 0x25e450140338cde)) (q (w 0x111c05f892916c2 0x3441e6403b81e6 0x1e2c0f688930462 0x6bc01d88ff0fce) (w 0x534064806b0066 0x129c0f28447036e 0x1fbc461800b01e6 0x106c456866f0cba)))))) (q (q (q (q (q (w 0xce00780fd112e 0x8c4068831103bd 0x1de40d781ed1126 0x1d943b987750efe) (w 0x19bc32e84fd0066 0x3f444b841b115a 0x7543dc4033801e 0x3c337865d0066)) (q (w 0x129c06d8930801f 0xadc14c83cc8067 0x224c118803b81a2 0x1e4c401881110da) (w 0x2efc5b0818e807f 0x24a44d782691706 0x3440134041894e 0x12440f686070462))) (q (q (w 0xfc0d780410a86 0x22b4337865d036e 0x2fc07e88970836 0x3c01984470192) (w 0x2a2013c00b01e6 0x18b46f1889303f2 0x331c47f878b07a2 0x3240a6806b004e)) (q (w 0x111c461865d115a 0xcc3f7866f0836 0x13f400580f303ca 0x107c4284027801e) (w 0x7b403c8779025e 0x3f432e88ad112e 0x1d9427e866f0836 0x9c3ba81af0ee6)))) (q (q (q (w 0x1ef2013c00f094e 0x1494305824b0082 0x111c3d786c3017e 0x1da407981e50cde) (w 0x3c01987b90f6a 0x5c2007c0270016 0x9e6cc832909ae 0x12c32b80290979)) (q (w 0x6bc20d88570f36 0x1fa41f1871a8053 0x1fbc461815303ca 0xd40ae403381e6) (w 0xd6005800f0066 0xd401481ed0089 0x5340358033035e 0x2c07981e5088e))) (q (q (w 0x3f444b87ef1186 0x95c0674033801e 0x2242b981ab0aba 0x3f436985790a3a) (w 0x36640d7832906ee 0xa8201ac41b10ae 0x22401a88b10032 0x15e43b98765112e)) (q (w 0xca41bb80fd0da6 0x106c42b8d99035e 0x85c4e38180806b 0xf843b783c50a12) (w 0x23c435a8545006a 0x215c6cc84d30efe 0x6bc3bb83290836 0x1e943bc40358eea))))) (q (q (q (q (w 0xcc3bb877f006a 0xce007866f0d86 0x4b201ac2e50651 0xfe0d785bd0092) (w 0x1e2013c1af004d 0x56c013880503da 0x5940d7803f0052 0x7940a680c500d6)) (q (w 0x1974079844702a6 0x192c43286370cde 0x9e07e86a5125e 0xa0436781cb02ad) (w 0x36643698013042e 0xd40f080fd0d4a 0x24bc32581af03da 0x95c00c815e8027))) (q (q (w 0x22415e887f0542 0x4c110823116f2 0x24bc325863703da 0x36641bb803503d2) (w 0x6bc19480fd0d4a 0x1d943b9877711e2 0xcc2de80270eea 0x1602009c00f0016)) (q (w 0x8c40828279037a 0x19bc32e886d0c16 0x1ee2013c0fd0da6 0x1ed446a802707ca) (w 0x7943d781530e22 0x2541e886db0c7a 0x53407e86d3088e 0x24bc432800b01e6)))) (q (q (q (w 0x4c3b48781001e 0x85c2a640278b7a 0x1b0c3dc81730a36 0xf943df87b70cde) (w 0x53438887af004e 0x4c3b4815303ca 0x3c079892f10ca 0xec305400b8016)) (q (w 0x1f9c3f6881b10da 0x111c05f80c9174a 0x19bc32e807700e2 0x3e497863702b6) (w 0x1f9400180d90ea5 0xf442e2809101ea 0xadc17e858b03ce 0x1334436860b01a2))) (q (q (w 0x197403b87e70fda 0x56c432866f0d86 0x524079892f0c6e 0xe005800f0822) (w 0x202c0678b790439 0xa840f682bd0572 0x18dc03883d10e1e 0x12a4092892f0c96)) (q (w 0x1c3c05140138292 0x12a4497864b0026 0x6240c28d228027 0x18dc0cb8013030e) (w 0xa02009c92f0c96 0x1dc3f880ed0432 0x9b448c84f0804f 0x9c0cb80130292))))))) (q (q (q (q (q (q (w 0x19743258003024a 0x12a4005866f125e 0x7b44038b788007 0x8840f4815f0462) (w 0x32c064864b0446 0x24bc31b81190712 0x2ac436807a8027 0x4c14d82990552)) (q (w 0x3f4369866f0cba 0xe2449786370232 0x2064402805c8027 0x24bc31b81190026) (w 0xa618e82208027 0x2f3c13880bd1915 0x146428285070072 0xce427582fd06ce))) (q (q (w 0x69414c82150996 0x89c11280f30172 0x2bc54540338456 0xd343f386b90d0e) (w 0x45e784b10696 0x7b40f480cf081e 0x89c11580330446 0x4942a285bd0052)) (q (w 0x19bc32e84a90026 0x1acc07e86d30c96 0x46406580c90d62 0x24bc432814d0c6e) (w 0x13dc38e40018712 0x4e402873d0156 0x4640098ba50001 0xe2431b80bf018a)))) (q (q (q (w 0x60058003125e 0x1a439484f70e15 0x19bc361865d13ee 0x1fbc340892f0c6e) (w 0xe00087790eee 0x2c00184110edd 0x233c60740038002 0x132c28384eb0262)) (q (w 0x1ddc25481a5042a 0x4e11283670a32 0x641b481390261 0x88c14e8257019e) (w 0xa443a3830b0026 0x24bc32586370ee6 0x1ac435987ef0d02 0xb7411580b90eee))) (q (q (w 0x91447980bf05fa 0x12a4092818107e2 0x2e44288d550e16 0x2c000866f0cba) (w 0x4c15040198006 0x1acc497864b0032 0x91417e88f30d62 0x12a4092818107e2)) (q (w 0x2e44288d550e16 0x2c000866f0cba 0xf943b740138006 0x21446aa870b0026) (w 0x19bc32e80030172 0x70428340038002 0x14640088b7904ae 0xd9c15081ed053a))))) (q (q (q (q (w 0xbf41128219042e 0x49447982450302 0x1dcc3b284a90016 0x1ac4359892f0c96) (w 0x4600180010eee 0x19744fb84f70e51 0x4e5f887790cde 0x104400080110006)) (q (w 0x2dc427a40018016 0x2fc21b83590266 0x10443d740038712 0x1a040a680f30006) (w 0x1da400587ef1186 0x31aa001c0010f6e 0x2c00080030822 0x2e403f88508003))) (q (q (w 0xa5469540038002 0x18dc36981f900f2 0x13415c82b70cba 0x19bc497860b01fa) (w 0x12cc11882810d9e 0x1dcc3b284fd0b7a 0xc3bc800b0002 0x4400180128023)) (q (w 0x91a001c00b0822 0x53c464883b0cba 0x4e43981388023 0x6627d841d0599) (w 0x2e043a9808f02b1 0x91c3f2865d1076 0x1e8c4058d2a8067 0xaf415b82970da6)))) (q (q (q (w 0x6407e82270456 0xcc27e85bd09f6 0x4405f80130966 0x4600080030016) (w 0x82403182411989 0x4403b8bf107e2 0x405c80030016 0xd5c06e8c688023)) (q (w 0x24042c78651175a 0x139c01685b30486 0x14b40088125187a 0x4600580010172) (w 0xa4118822f00f5 0x4449783890c6e 0xc01380138006 0x1b407587e48033))) (q (q (w 0xae415b81e70b8a 0x1b0c4328149056a 0x24bc00785250c16 0x1dc3c587e70cde) (w 0x4400c801311fe 0x6001800b0002 0x600084110015 0x1ecc3c0805d0f71)) (q (w 0x10dc1ac83ec8007 0x1da43d788c9017e 0x600584110002 0x2ebc008c0810739) (w 0x1a741cc811101c2 0x2b439f8a7d0272 0x2fc06280290462 0x4e49783890c6e)))))) (q (q (q (q (q (w 0x1a7c5bc849d0af1 0x201c3fd80198216 0xa40a688130462 0x219436980cb02b6) (w 0x24bc07e83890c6e 0x427e84b30026 0x2bfc2ae40138016 0x134110829503ba)) (q (w 0x149430585190b82 0x24bc31b81470462 0x1dfc3bc80fd0da6 0xe22009c0010026) (w 0x834109402d81ae 0xad403e8531108e 0x1582019c5b9022e 0x7741fb82230536))) (q (q (w 0x2a3468481350932 0x3f4369892f0c6e 0x34ba01ac0bf0272 0x42c173810f049a) (w 0x2034400882b03b2 0x202c00c87fe8073 0x15cc0fa80148033 0x1b8400c803b857a)) (q (w 0xe43f940198456 0x89c11580350032 0x534014811901e6 0x230c33386370da6) (w 0x24bc33780fd0196 0x13f425983890fde 0x5200cc02d0a8a 0x6400540158456)))) (q (q (q (w 0x1c2a00cc0130002 0xaec30c89a100b6 0xca016c92f0cce 0xb4394403389ce) (w 0x1dfc49786670066 0x4c016c00b0002 0x540c040338032 0x1df433787730eca)) (q (w 0x643bf8033002b 0x2c25980130a8a 0x26c1d340138002 0x65403c83d1052a) (w 0x149c15c82b70b82 0x149430586670c6e 0x23fc497800f028e 0x2a0c03b878b0fce))) (q (q (w 0x4c00080770fe6 0x29a007c00b09fa 0x199c47f8bf112f6 0xb400cc001125e) (w 0x151400a8013001e 0x4c007877f0032 0x3e000800b0966 0x4e406805d1049)) (q (w 0x44c5ba82b71341 0x13d41c7838b081e 0x201c40c843706b2 0x2fc08c80290462) (w 0x199c34080cb0192 0x1fbc4618013029a 0x24bc31b81190712 0x1fb2009c001001e))))) (q (q (q (q (w 0x46400987e700ba 0x51a009c92f0c6e 0x4c03b88ff1b62 0x1d12009c00f0002) (w 0xc6a00cc0c507f2 0x64392402d90b2 0xb449786671aaa 0x1fbc1c486811056)) (q (w 0x5ec23d89088033 0xb344d082fd0ec2 0x88a016c92f0cce 0xce15b8299019e) (w 0x42c3ff802d0271 0xcc166830d16f2 0x207440587430e46 0x31406480bf0232))) (q (q (w 0x230c0a680f30196 0xa4115822f0fde 0xec49786370712 0x1b8425980290456) (w 0x18dc08c83890cde 0x73c2a28019125e 0x1fc200cc4a914da 0x1fac3f980ff03e6)) (q (w 0x32406580190fce 0x12cc1c4814d0232 0x192c31b87ef1186 0x151433786e1125e) (w 0x73c01384a9039e 0x12a4000800b0026 0x157c0a34013801e 0x43bf800f0ef2)))) (q (q (q (w 0x73c00a40198026 0x2c25980190a8a 0x43bf800f0952 0x3e00584110026) (w 0x70c0da809301cd 0x5340e38037002e 0x20ec37c88cd1142 0x5fc3a6865d0626)) (q (w 0x1a0c3df87811372 0x1ee43d98231014a 0x1e0a009c7af0966 0x4e4205852f0022) (w 0x232405f84331546 0x19943a640118f5e 0x4c00887b11372 0x259c2b2845a8023))) (q (q (w 0x1a043498c39031a 0xc0f287ef01e6 0x2c3d78c6b0022 0x1044000800f0ed2) (w 0xc2c19c40018016 0x3040004003858a 0x12bc2a488068003 0x14000400b895a)) (q (w 0x331c38087348003 0xb344348724801f 0x1a447a4011858e 0x67426686cf1ad2) (w 0x199c3f7868112b2 0x19bc361892f0c6e 0x606980008027 0x406088bb0141)))))))) (q (q (w 0x11fc09d80e2802b 0x98200bc01f0946 0x60a00cc0010336 0x146461785d3011e) (w 0x125c21e898d0806 0x74436866311f2 0x6400280010336 0x8a00ac01516ca)) (w 0x560008015024e 0x22d46358077001d 0x21b4118865d071a 0x1f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1441218404769071133),(2,33),(3,1288072926284996630),(4,14698537099),(5,24698028133),(6,76473745650164371224649842),(7,38219483505852616068164119986576810006),(8,1134992877668466720),(9,74962256307217964133908512),(10,9335110960471377952920),(11,8671010146223574417522),(13,136903493304434),(14,121510666289266),(16,76171477274748770261057650),(17,16107061360),(18,370271081194294296269087961412092477669382),(20,11142081144890501292046),(21,9298275986130812846194),(24,932331994552188956),(30,86871687438366),(35,120408737988662),(39,2751725593),(42,1245208),(44,560806112327599525082808339945120527040544),(45,86871149625372),(48,1121528264046813298),(51,10268844146),(60,53175245398903426822932585592702386208),(67,8486213926214160539698),(70,945855989319712920),(82,15975330754185635553294),(84,1342130966025822218),(85,450378656582459409),(91,136904701599858),(93,136904970133618),(96,183),(99,409845160357314579),(105,159),(106,1360145918250639405),(119,139104932913266),(124,120410080436338),(126,420),(128,23878351220444054044270614),(129,2535583481010627643120239560114208),(131,129207314825355),(142,1080990366620844071),(144,139103456174248),(149,282280554021248159845097685010),(155,9335174026812032729202),(157,15167807602),(161,136903493353586),(162,3367548648061371598905735853203326744133820422),(170,1035927979517337616),(173,20268843043),(179,282280554353289553171869614098),(180,130870426294833414276374550),(186,31133529438102815655477258),(187,6715326478095076294686),(192,9150404802556759113758),(200,1135007165279764512),(202,14905419600110310195234),(205,139103993290866),(209,60150102410084754279964678472482504744),(212,76169927396925116330205216),(221,623992510003987372082644353078),(235,14698094739),(236,50033080918045),(245,111230473617527797913010224),(260,1139543212648104124),(263,139104932823154),(264,136901345615986),(282,139104396042354),(285,132506587021361),(290,9150404802557564420126),(293,13577348635934461501497),(303,16175120498),(304,129208120197234),(318,139104932405362),(319,270233571908861969),(320,66524144861216),(341,16711032864),(342,83566574952471),(363,1139547609553813618),(374,16979828889),(402,2066251526631850197006),(413,225322014140726817328243908630),(452,17594266599438),(454,2066251526631850164238),(486,50180385232885341968700090921890496518),(494,9187564045424867795058),(513,14295916658),(516,14698569842),(520,1892559),(525,424),(542,15436759246),(594,15705358563),(632,11437233557518913028111),(635,16979796113),(641,9150666050928169631776),(658,7583760416),(673,74962256185607575356833823),(735,68727060914224),(742,15975330746489054158865),(748,56628540211214),(749,139103389261938),(751,1139547607003398258),(759,14315123789751604543522),(764,16174522521),(766,30788406132753),(769,3318025),(770,3481873),(771,66528037232672),(773,7583793184),(778,1771076599854733148174),(780,3758301201),(785,3186987),(795,3547439),(800,1736911),(805,3547447),(812,136904366006386),(820,4026925088),(823,413),(828,16980582641),(839,1974484),(856,416),(857,3416427),(871,3758489632),(879,157232243326993),(957,14697947250),(989,1139547610761625714),(1015,428),(1051,1121528264047370354),(1053,3383583),(1087,1396182408629731366),(1088,1139547610090717298),(1099,3449143),(1110,3481903),(1121,3514655),(1124,43432857034774),(1145,1116992773749678110),(1153,139102516559986),(1175,432),(1184,32989040082969),(1207,136905372786802),(1208,115462614106247),(1213,1286289),(1220,14295416946),(1226,819734300642762767),(1232,1441220603993653277),(1244,12215099446),(1281,9298240006262598221958),(1391,1058472916629209118),(1431,16174973135),(1458,136351656902713),(1528,113260302041103),(1558,945855987910377618),(1559,1736849),(1645,8486186851288941322263),(1716,1116992772810154000),(1723,136905372786872),(1735,1117005969499996217),(1768,10551947454772330766350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1eba00ac0c10029 0x5a00cc7350576 0xaec3b440178002 0x5a4497401f8e52) (w 0x26e44d0874c804f 0x6bc11d402d8f7e 0x19740168101023a 0x1c007838d1076)) (q (w 0x7643d8400780ee 0xab44dc80470e9a 0x1e0008007001f 0x1ebc3f482ad004d) (w 0x5c00a8001000e 0xb61138102800f 0x1dfc0d780338d9e 0x1d943b987690eea))) (q (q (w 0x5c00a8001000e 0x400788c8800f 0x7c0038019001f 0x1e0608005000e) (w 0x1fa200ac0010469 0x14940118015004e 0x3c3d78019055a 0xab4464400f8002)) (q (w 0x11c4dc81ba802f 0x1c544bd81a88033 0xab415d80170bfa 0x15400380010032) (w 0xa82003c005001e 0x21c0d781670186 0x1de411380150eea 0x149436789410c96)))) (q (q (q (w 0x1d94000892f009e 0x1da439482bb0ee6 0x1c2c189805a801f 0x3c3bf86191282) (w 0x143b487290576 0x1e06980c1000e 0x97a007c2bb0a49 0x23448140158002)) (q (w 0x1c06086410806 0x104400340178002 0x1b0c00580a4803f 0x25c201ac66f125e) (w 0xe7c07c8a030812 0x1c0048001002e 0x102409d8c2c8013 0xde25280010182))) (q (q (w 0xf72004c01f0012 0x1c00480370002 0x9c39d4009803e 0xf3201bc001001e) (w 0x1ac161831102ea 0x182c063863700e2 0x24bc1c4804f0a4a 0x1cbc3da87b10f7e)) (q (w 0x8c401b87810f66 0x100c046801a806f 0x1ca400787688037 0x32415c83cc801f) (w 0x56c0c8827919b6 0x1b0c31b80710016 0x24bc292860b006a 0x8c406080370cde))))) (q (q (q (q (w 0x40608023001e 0x26004801f002e 0x4060801b165d 0x150a004c009000e) (w 0x2d94060852507c2 0x1e00380c10012 0x1dcc3b2802d02ed 0x6bc007c7690002)) (q (w 0x1da43ba877d0efe 0x245b2801f000e 0x34c00280170182 0x260008020800f) (w 0x1eea00bc001004d 0x9f42ef81210a6a 0x6e00380010422 0x4da00fc5cd0e21))) (q (q (w 0x2ea00dc0010036 0x2fc401a40218002 0x4011823100c2 0x441b8641004f) (w 0x84000825f0042 0xb6000819a8043 0x10240eb81070055 0xb400380010ef6)) (q (w 0x97c281402b8042 0xac130802d8002 0x1c2201bc0210002 0x1c5c0aa8d690676) (w 0xee30387228073 0xf8c01d80650069 0xf8400080230462 0x9201dc021006e)))) (q (q (q (w 0x6c40548373005e 0x88430186230412 0x22b40ca85ef0f72 0xc2c164824b0c0a) (w 0x1b3430982fd061e 0x374413f83250c2a 0x1c444ca822f0b9a 0x13f400380e509ee)) (q (w 0x1ed43de87b30f02 0x964dc874d01f6 0x8bc017c3e30e21 0xec3d880250322) (w 0x840158261006e 0x6c0c040218002 0x1c27b870b045e 0x1a3c3bc401b8042))) (q (q (w 0x23cc15b80790286 0xcc32e88ad056a 0x6c3bf866f0836 0x1da456f8775035e) (w 0x401087650ee6 0x6e00280c109fa 0x4440800d05ad 0x6bc0a28016801b)) (q (w 0x1c4005815b03d6 0xae415b86c3115a 0x182c337841b006a 0xa02005c2310a4a) (w 0xe243f88d8f09e2 0x5e07e88971192 0x1acc02c85c10345 0x69c0d78215044e)))))) (q (q (q (q (w 0x914358866f0a4a 0x1d943bf800f02ee 0x1df447987690ee6 0x3ba007c01b0eee) (w 0xbb400340218002 0x1024320843c804b 0x4107402b8002 0xd600080b68067)) (q (w 0x420882350025 0x8400384f70036 0xcc238800c806f 0x1ecc00f400d8cf2) (w 0x8ac095401f8f02 0xc06a80c910fe 0x1c6438e87090502 0x1c6c01c81550e1a))) (q (q (w 0x19bc32e80010e46 0x106c45680fd112e 0x8bc01486de8007 0x106c456800300ca) (w 0x7c001c7ef1186 0x3449785db0056 0x6c0008037094a 0x7e012800709ee)) (q (w 0x60401084a50019 0x13dc00f870b045e 0x19a006c01b000e 0x8a00fc0070002) (w 0x4415582b51aee 0x7424b817d0002 0x1c00680010822 0x62008c035003e)))) (q (q (q (w 0x3400d8001002e 0x446178989017e 0x1a3a00bc0010822 0xe2400980bf1312) (w 0x2fc4000801b0022 0x9a008c411002e 0x432c8641002a 0x4e00d8011094a)) (q (w 0x6c252800d0011 0x8a004c0110026 0xa005c0010016 0xb400585f907c6) (w 0x4c00d8009000e 0xba001c00d0022 0x1e043d980190156 0x3400d80010006))) (q (q (w 0x25bc2df87788007 0xf4385822f0002 0xc4c0184001800e 0x1dd42ec866917e2) (w 0xf4385822f0002 0x1da43bb877f001e 0x6c003800d0006 0x6980c1000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h104 h107 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),(R u107 Z2091 107),Z3341⟩,⟨(R Z347 u87 87),(R u82 Z1316 82),(R u112 Z2368 112),Z3686⟩,⟨Z627,(R u32 Z1502 32),Z2710,Z3884⟩,⟨(R u112 Z821 112),(R u104 (R u98 Z1838 98) 104),Z2991,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u98 Z2148 98),Z3496⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),Z2513,Z3774⟩,⟨Z654,Z1545,Z2761,Z3915⟩,⟨(R u82 Z910 82),Z1893,Z3071,Z4012⟩⟩,⟨⟨(R u65 Z232 65),Z1227,Z2277,Z3572⟩,⟨Z513,Z1404,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R Z2804 u114 114),Z3937⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3195,Z4051⟩⟩,⟨⟨(R u23 Z306 23),Z1265,Z2336,Z3616⟩,⟨(R u107 Z558 107),Z1452,Z2665,Z3858⟩,⟨(R u32 Z780 32),(R Z1770 u43 43),(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R u23 Z1027 23),(R u112 (R u104 Z2045 104) 112),(R u63 Z3269 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u107 Z2102 107),Z3445⟩,⟨Z353,(R u82 Z1328 82),Z2374,Z3704⟩,⟨Z632,Z1510,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,Z2997,Z3991⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,(R u23 Z1186 23),(R u98 Z2163 98),Z3519⟩,⟨(R u65 Z449 65),Z1370,(R (R Z2539 u97 97) u114 114),Z3792⟩,⟨Z663,(R Z1550 u96 96),Z2776,Z3919⟩,⟨(R u23 Z924 23),(R Z1900 u97 97),(R Z3092 u59 59),Z4016⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R Z2300 u61 61),Z3578⟩,⟨Z524,(R u32 Z1412 32),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z735,(R u34 Z1719 34),(R (R Z2880 u40 40) u55 55),Z3941⟩,⟨(R u18 Z983 18),(R (R Z1982 u40 40) u55 55),(R Z3201 u61 61),Z4059⟩⟩,⟨⟨(R u23 Z310 23),Z1282,Z2348,Z3620⟩,⟨Z597,(R (R Z1470 u31 31) u61 61),Z2679,Z3862⟩,⟨(R u32 Z789 32),(R u107 Z1789 107),(R (R Z2959 u123 123) u125 125),Z3964⟩,⟨(R u23 Z1039 23),(R u112 (R u104 Z2052 104) 112),Z3318,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),(R Z2115 u97 97),Z3463⟩,⟨Z406,Z1337,(R u63 Z2398 63),Z3738⟩,⟨Z638,(R u32 Z1515 32),(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z3004,Z3998⟩⟩,⟨⟨(R u1 Z205 1),(R u32 (R u23 Z1191 23) 32),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3539⟩,⟨Z471,(R u95 Z1384 95),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z674,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2783,Z3924⟩,⟨(R u23 Z936 23),(R u34 Z1922 34),Z3112,Z4040⟩⟩,⟨⟨Z287,Z1245,Z2311,Z3593⟩,⟨(R u107 Z542 107),Z1430,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),(R u104 Z2897 104),Z3947⟩,⟨(R u82 Z998 82),Z1997,(R (R Z3226 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u23 Z317 23),Z1288,(R u112 Z2358 112),Z3641⟩,⟨(R Z616 u108 108),(R u95 Z1475 95),Z2690,Z3874⟩,⟨Z805,(R Z1795 u97 97),Z2965,Z3971⟩,⟨Z1069,(R u104 Z2056 104),Z3324,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1135 23),(R u34 Z2125 34),Z3488⟩,⟨(R u1 Z423 1),Z1349,Z2488,Z3763⟩,⟨Z648,Z1533,Z2753,Z3910⟩,⟨(R u82 Z902 82),Z1886,(R Z3013 u114 114),Z4008⟩⟩,⟨⟨(R u1 Z212 1),Z1198,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3553⟩,⟨(R Z507 u66 66),(R u32 Z1399 32),Z2610,Z3810⟩,⟨Z703,(R u32 (R Z1629 u31 31) 32),Z2793,Z3932⟩,⟨Z963,(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4046⟩⟩,⟨⟨Z302,Z1254,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R u107 Z551 107),(R Z1443 u96 96),Z2654,Z3847⟩,⟨(R Z772 u111 111),Z1746,Z2922,Z3955⟩,⟨(R u82 Z1012 82),(R u104 Z2041 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4091⟩⟩,⟨⟨Z328,(R u18 Z1299 18),Z2363,Z3680⟩,⟨Z621,(R u95 Z1487 95),(R Z2697 u114 114),Z3880⟩,⟨(R u112 Z812 112),(R u34 Z1813 34),Z2972,Z3977⟩,⟨(R u18 Z1081 18),Z2070,Z3333,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4141,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1095 18),(R u107 Z2093 107),Z3357⟩,⟨(R Z349 u87 87),(R u82 Z1319 82),(R u112 Z2369 112),Z3688⟩,⟨Z628,(R u32 Z1503 32),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R Z824 u96 96),Z1852,Z2992,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2151 98),Z3498⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2525,Z3784⟩,⟨Z657,Z1546,Z2762,Z3916⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1894,Z3085,Z4013⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1229 u87 87) u96 96),Z2285,Z3574⟩,⟨Z515,(R u32 Z1406 32),Z2623,Z3826⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),(R Z2805 u114 114),Z3938⟩,⟨(R u18 Z972 18),Z1958,(R Z3198 u61 61),Z4053⟩⟩,⟨⟨Z307,Z1274,Z2337,Z3617⟩,⟨Z559,Z1453,Z2670,Z3859⟩,⟨(R u32 Z783 32),(R u107 Z1777 107),Z2946,Z3960⟩,⟨Z1032,(R u112 (R u104 Z2046 104) 112),(R u63 (R u32 Z3271 32) 63),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),(R u107 Z2103 107),Z3451⟩,⟨Z374,(R u82 Z1329 82),Z2375,Z3706⟩,⟨Z633,(R u32 Z1512 32),Z2732,Z3897⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2998,Z3993⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2166 u108 108),Z3521⟩,⟨(R u65 Z450 65),(R u95 Z1373 95),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),Z2779,Z3920⟩,⟨Z926,(R Z1901 u97 97),(R Z3093 u59 59),Z4034⟩⟩,⟨⟨Z244,Z1236,(R Z2302 u61 61),Z3579⟩,⟨Z529,(R u32 Z1413 32),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R Z747 u31 31),(R u34 Z1724 34),(R Z2881 u55 55),Z3942⟩,⟨(R u18 Z985 18),(R (R Z1983 u40 40) u55 55),Z3223,Z4060⟩⟩,⟨⟨(R u23 Z314 23),Z1285,Z2349,Z3632⟩,⟨(R Z613 u108 108),(R (R Z1471 u31 31) u61 61),Z2680,Z3866⟩,⟨(R u32 Z791 32),(R u107 Z1790 107),(R (R Z2960 u123 123) u125 125),Z3965⟩,⟨Z1048,(R u104 Z2053 104),Z3319,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,Z2117,Z3464⟩,⟨(R u1 Z417 1),Z1341,(R u63 Z2402 63),Z3739⟩,⟨Z643,(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z3007,Z4005⟩⟩,⟨⟨(R u1 Z206 1),(R u23 Z1192 23),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3540⟩,⟨Z486,(R Z1391 u123 123),Z2594,Z3803⟩,⟨Z694,(R u32 Z1617 32),Z2787,Z3926⟩,⟨Z937,(R u34 Z1924 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩⟩,⟨⟨Z288,Z1247,Z2320,Z3594⟩,⟨(R u107 Z545 107),Z1436,Z2647,Z3837⟩,⟨Z751,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z3949⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4064⟩⟩,⟨⟨Z318,(R u18 Z1290 18),(R u112 Z2359 112),Z3644⟩,⟨Z618,(R u95 Z1476 95),Z2691,Z3875⟩,⟨(R u112 Z807 112),Z1799,Z2966,Z3973⟩,⟨(R Z1070 u87 87),(R u112 (R u104 Z2057 104) 112),Z3325,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1141 23),(R u34 Z2131 34),Z3491⟩,⟨(R u1 Z424 1),Z1355,Z2499,Z3765⟩,⟨Z651,Z1534,Z2755,Z3912⟩,⟨(R u82 Z903 82),Z1887,(R Z3015 u114 114),Z4009⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1199 32),Z2239,Z3559⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z718,(R u32 (R Z1630 u31 31) 32),Z2794,Z3934⟩,⟨(R Z964 u87 87),(R u104 (R u98 Z1942 98) 104),(R (R Z3123 u108 108) u128 128),Z4047⟩⟩,⟨⟨(R u23 Z303 23),Z1256,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨(R u107 Z554 107),(R Z1445 u96 96),Z2655,Z3848⟩,⟨Z777,Z1752,(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z1021,(R u112 (R u104 Z2042 104) 112),(R u63 Z3265 63),Z4093⟩⟩,⟨⟨Z330,(R u18 Z1303 18),Z2364,Z3682⟩,⟨Z622,(R Z1498 u125 125),(R Z2699 u114 114),Z3881⟩,⟨Z814,(R u104 (R u98 Z1826 98) 104),Z2977,Z3978⟩,⟨(R u18 Z1083 18),Z2074,Z3335,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R u107 Z2094 107),Z3395⟩,⟨(R Z350 u87 87),(R u82 Z1323 82),(R u112 Z2370 112),Z3697⟩,⟨Z630,(R u32 Z1504 32),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2994,Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4164,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1182,(R u98 Z2152 98),Z3505⟩,⟨(R u65 Z446 65),(R u95 Z1368 95),(R (R Z2537 u97 97) u114 114),Z3787⟩,⟨Z659,(R Z1547 u96 96),Z2767,Z3917⟩,⟨Z917,Z1898,Z3086,Z4014⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1232 u87 87) u96 96),(R Z2297 u61 61),Z3575⟩,⟨Z518,(R u32 Z1407 32),Z2630,Z3827⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),Z2859,Z3939⟩,⟨(R u18 Z974 18),Z1971,(R Z3199 u61 61),Z4055⟩⟩,⟨⟨(R u23 Z308 23),Z1277,Z2338,Z3618⟩,⟨Z565,Z1455,Z2673,Z3860⟩,⟨(R u32 Z785 32),(R u107 Z1780 107),Z2948,Z3961⟩,⟨(R u23 Z1037 23),(R u104 Z2047 104),(R u63 (R u32 Z3273 32) 63),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),(R u107 Z2106 107),Z3460⟩,⟨(R Z378 u40 40),(R u82 Z1332 82),Z2380,Z3733⟩,⟨Z634,(R u32 Z1513 32),Z2736,Z3898⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z3001,Z3994⟩⟩,⟨⟨Z194,(R u23 Z1189 23),(R u107 Z2211 107),Z3524⟩,⟨(R u65 Z452 65),(R u95 Z1379 95),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2781,Z3921⟩,⟨(R u23 Z934 23),(R u34 Z1910 34),(R Z3094 u59 59),Z4036⟩⟩,⟨⟨Z277,Z1239,Z2307,Z3589⟩,⟨(R Z536 u43 43),Z1424,(R Z2643 u119 119),Z3832⟩,⟨(R Z748 u31 31),(R u34 Z1726 34),(R (R Z2883 u40 40) u55 55),Z3944⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),(R (R Z3224 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z315,Z1286,(R u112 Z2356 112),Z3635⟩,⟨(R Z614 u108 108),(R (R Z1473 u31 31) u61 61),Z2681,Z3868⟩,⟨(R u32 Z794 32),Z1791,(R (R Z2961 u123 123) u125 125),Z3967⟩,⟨Z1058,(R u112 (R u104 Z2054 104) 112),Z3321,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1130 23),(R u34 Z2119 34),Z3465⟩,⟨(R u1 Z420 1),Z1343,(R u112 (R u104 Z2476 104) 112),Z3741⟩,⟨Z645,Z1525,(R (R Z2750 u119 119) u125 125),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,Z3010,Z4006⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1196 32),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3542⟩,⟨Z497,Z1394,Z2598,Z3806⟩,⟨Z695,(R u32 (R Z1627 u31 31) 32),Z2788,Z3928⟩,⟨Z941,(R u104 (R u98 Z1932 98) 104),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R Z299 u66 66),Z1248,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R u107 Z547 107),Z1440,Z2652,Z3839⟩,⟨(R u95 Z753 95),(R u98 Z1739 98),Z2912,Z3951⟩,⟨(R u82 Z1007 82),(R u112 (R u104 Z2039 104) 112),(R Z3229 u128 128),Z4079⟩⟩,⟨⟨(R u23 Z319 23),(R u18 Z1293 18),Z2361,Z3651⟩,⟨Z619,(R u95 Z1484 95),Z2693,Z3876⟩,⟨Z808,(R u34 Z1801 34),Z2968,Z3975⟩,⟨Z1076,(R u104 Z2060 104),Z3327,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2134 34),Z3493⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2511,Z3771⟩,⟨Z652,Z1535,Z2756,Z3913⟩,⟨(R u82 Z906 82),Z1888,(R Z3016 u114 114),Z4010⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1200 32),Z2243,Z3560⟩,⟨(R Z510 u66 66),(R u32 Z1401 32),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z719,(R u32 (R Z1631 u31 31) 32),Z2799,Z3935⟩,⟨(R Z966 u87 87),(R u104 (R u98 Z1943 98) 104),Z3177,Z4048⟩⟩,⟨⟨Z304,Z1259,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨(R u107 Z556 107),(R Z1446 u96 96),Z2656,Z3849⟩,⟨Z778,Z1765,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨Z1023,(R u104 Z2043 104),(R u63 Z3266 63),Z4095⟩⟩,⟨⟨Z335,(R u18 Z1306 18),Z2365,Z3683⟩,⟨Z625,Z1500,Z2700,Z3882⟩,⟨(R u112 Z816 112),(R u98 Z1828 98),Z2978,Z3979⟩,⟨(R u18 Z1087 18),Z2083,Z3337,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),Z2096,Z3424⟩,⟨(R Z351 u87 87),(R u82 Z1325 82),(R u112 Z2371 112),Z3703⟩,⟨Z631,Z1506,(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,Z2995,Z3986⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2160 98),Z3517⟩,⟨(R u65 Z447 65),Z1369,(R (R Z2538 u97 97) u114 114),Z3789⟩,⟨Z660,(R Z1549 u96 96),Z2768,Z3918⟩,⟨(R u23 Z922 23),(R Z1899 u97 97),Z3091,Z4015⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1233 u87 87) u96 96),(R Z2299 u61 61),Z3577⟩,⟨Z520,(R u32 Z1411 32),Z2636,Z3828⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),Z2872,Z3940⟩,⟨(R u18 Z981 18),(R (R Z1979 u40 40) u55 55),(R Z3200 u61 61),Z4057⟩⟩,⟨⟨Z309,Z1280,Z2339,Z3619⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),Z2678,Z3861⟩,⟨Z788,(R u107 Z1781 107),Z2958,Z3962⟩,⟨(R u23 Z1038 23),(R u112 (R u104 Z2051 104) 112),Z3317,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4153,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z2109,Z3462⟩,⟨(R Z379 u40 40),(R u82 Z1334 82),(R u63 Z2396 63),Z3735⟩,⟨Z637,(R u32 Z1514 32),Z2745,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z3003,Z3997⟩⟩,⟨⟨(R u1 Z200 1),(R u32 (R u23 Z1190 23) 32),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3536⟩,⟨Z455,Z1381,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z670,(R u127 (R u95 Z1598 95) 127),Z2782,Z3923⟩,⟨(R u23 Z935 23),(R u34 Z1911 34),(R Z3096 u59 59),Z4038⟩⟩,⟨⟨Z281,Z1242,Z2309,Z3591⟩,⟨Z539,Z1429,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R Z749 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u40 40) u55 55),Z3945⟩,⟨(R u82 Z997 82),(R u104 Z1985 104),(R (R Z3225 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u23 Z316 23),Z1287,(R u112 Z2357 112),Z3639⟩,⟨(R Z615 u108 108),(R u95 Z1474 95),Z2682,Z3873⟩,⟨Z804,(R u107 Z1792 107),(R (R Z2964 u123 123) u125 125),Z3969⟩,⟨Z1059,(R u112 (R u104 Z2055 104) 112),Z3323,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1132 23),(R u34 Z2122 34),Z3467⟩,⟨(R u1 Z421 1),Z1344,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3756⟩,⟨Z646,Z1532,(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨(R u82 Z901 82),Z1881,(R Z3012 u114 114),Z4007⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1197 32),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3543⟩,⟨Z498,(R u32 Z1395 32),Z2604,Z3808⟩,⟨Z700,(R u32 (R Z1628 u31 31) 32),Z2789,Z3930⟩,⟨Z952,(R u98 Z1936 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4045⟩⟩,⟨⟨Z300,Z1251,(R Z2324 u111 111),Z3596⟩,⟨(R u107 Z548 107),(R Z1441 u96 96),Z2653,Z3841⟩,⟨(R u95 Z756 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2920,Z3953⟩,⟨(R u82 Z1011 82),(R u104 Z2040 104),(R u63 Z3235 63),Z4083⟩⟩,⟨⟨(R u23 Z320 23),(R u18 Z1297 18),Z2362,Z3668⟩,⟨Z620,(R u95 Z1485 95),(R Z2696 u114 114),Z3879⟩,⟨(R u112 Z810 112),(R u34 Z1802 34),Z2969,Z3976⟩,⟨(R u18 Z1077 18),Z2064,Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2137 34),Z3495⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),Z2512,Z3773⟩,⟨Z653,Z1536,Z2757,Z3914⟩,⟨(R u82 Z907 82),Z1892,(R Z3017 u114 114),Z4011⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1202 32),Z2276,Z3564⟩,⟨Z512,Z1403,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z721,(R u32 Z1632 32),(R Z2802 u114 114),Z3936⟩,⟨Z970,(R u104 (R u98 Z1944 98) 104),Z3194,Z4049⟩⟩,⟨⟨Z305,Z1260,Z2329,Z3615⟩,⟨(R u107 Z557 107),Z1447,Z2664,Z3854⟩,⟨Z779,(R Z1768 u43 43),(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u23 Z1025 23),(R u104 Z2044 104),(R u63 (R u32 Z3268 32) 63),Z4097⟩⟩,⟨⟨Z341,Z1311,(R u112 Z2367 112),Z3684⟩,⟨Z626,(R u32 Z1501 32),Z2707,Z3883⟩,⟨(R u112 Z818 112),(R u104 (R u98 Z1837 98) 104),Z2989,Z3980⟩,⟨(R u18 Z1089 18),(R Z2086 u43 43),Z3339,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
