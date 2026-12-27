import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2260842 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 9150562459341049888920) (lf 3539313)) (node (lf 11745222791) (lf 136901614297269) (lf 66527500754985) (lf 10469531676)) (node (lf 101715094462613) (lf 1035937878814244998) (lf 13872528070709319761976) (lf 12214829110)) (node (lf 88858040197222780681601030) (lf 12470512450370236071954) (lf 3408183) (lf 933994))) (node (node (lf 79187223900077411688054791) (lf 1466419) (lf 14832738461) (lf 3375485)) (node (lf 936845489248239752) (lf 68723570860085) (lf 1630362445917274154) (lf 1335354)) (node (lf 1269907) (lf 7181262859) (lf 778303) (lf 1876035)) (node (lf 7046766601) (lf 16443449557) (lf 3260741) (lf 7046766601))) (node (node (lf 5033271307) (lf 4094107701) (lf 15101296848) (lf 100065222246416)) (node (lf 46731190542357) (lf 1540272) (lf 13577380161132188991536) (lf 933923)) (node (lf 1261710) (lf 14832738445) (lf 3514795) (lf 15369683030)) (node (lf 1417261) (lf 118761685926086) (lf 3490135) (lf 1417261))) (node (node (lf 95118293049483) (lf 11437260579116744491030) (lf 1892455) (lf 10201022488)) (node (lf 12282175639) (lf 1679561) (lf 2007157) (lf 131953073193006)) (node (lf 1859747) (lf 53331750363153) (lf 3326245) (lf 868453)) (node (lf 15906349229) (lf 66526426767385) (lf 3211625) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 26941189333009) (lf 1728667) (lf 3506547)) (node (lf 82209907429036952849072136) (lf 16711622837) (lf 108807751456828358694338600) (lf 10469810204)) (node (lf 972861642219094152) (lf 99135754527527676485877768) (lf 136905573990584) (lf 15033172026)) (node (lf 127005875364007) (lf 1744981) (lf 3522871) (lf 136355548954736))) (node (node (lf 11208351879) (lf 32439284424723) (lf 794719) (lf 3473789)) (node (lf 5570453523) (lf 68723570745373) (lf 62129722712141) (lf 14362001443)) (node (lf 103914386186389) (lf 1679437) (lf 8658067553) (lf 868419)) (node (lf 58827026571307) (lf 16443416725) (lf 3424585) (lf 58827026571307))) (node (node (lf 5033517067) (lf 16443154611) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 117108525703317) (lf 581699) (lf 132506990739664) (lf 1015843)) (node (lf 53328528777241) (lf 1504253957957566534) (lf 3375377) (lf 14362230870)) (node (lf 4094042157) (lf 1777753) (lf 3440993) (lf 4094042157))) (node (node (lf 1171471) (lf 101167352135830) (lf 1612345848116297766) (lf 15369175064)) (node (lf 14429642899) (lf 1876173) (lf 68727597867093) (lf 12214288438)) (node (lf 1482925) (lf 132505178579089) (lf 3522857) (lf 933989)) (node (lf 25841409253391) (lf 136904298930391) (lf 3391851) (lf 25841409253391)))) (node (node (node (lf 1335443) (lf 11879702701) (lf 68725987057741) (lf 3375481)) (node (lf 97316511015049) (lf 33539064487963) (lf 136904835915977) (lf 10469916700)) (node (lf 1269787) (lf 14564335817) (lf 68727329366109) (lf 868410)) (node (lf 1035923583015338118) (lf 6241853525) (lf 3473723) (lf 16644014200))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 53332287299617) (lf 3441023)) (node (lf 14161191059) (lf 103915929829532) (lf 68727060930605) (lf 1876003)) (node (lf 990878240020267148) (lf 6241787981) (lf 3162371) (lf 933955)) (node (lf 58827026554891) (lf 12617996333166656897094) (lf 3457359) (lf 58827026554891))) (node (node (lf 10403045515) (lf 12685058197) (lf 827491) (lf 131951059927056)) (node (lf 30238247673875) (lf 1630403) (lf 1085497268139327664) (lf 11677491246)) (node (lf 1335331) (lf 1712209) (lf 3490073) (lf 15369764960)) (node (lf 11879686315) (lf 53332287348761) (lf 3539297) (lf 11879686315))) (node (node (lf 3154255887) (lf 31339772813337) (lf 127558852821158) (lf 10201481240)) (node (lf 14429905047) (lf 5839069255) (lf 136905641074869) (lf 123157516910646)) (node (lf 1368103) (lf 132506252353681) (lf 3408175) (lf 1015909)) (node (lf 11142112670088899641358) (lf 136903762043033) (lf 3342701) (lf 11142112670088899641358)))) (node (node (node (lf 1006706695) (lf 11879686289) (lf 15101305045) (lf 3473785)) (node (lf 114910844559497) (lf 11584834534455804051482) (lf 1117024664621449416) (lf 11678277678)) (node (lf 10537361547) (lf 14564270217) (lf 14020102025498824769596) (lf 1015866)) (node (lf 7046766631) (lf 14832804051) (lf 3547567) (lf 7046766631))) (node (node (lf 40133852274697) (lf 1482805) (lf 106390194929471083827036192) (lf 83572547584016)) (node (lf 12013756563) (lf 12685090993) (lf 1974385) (lf 868387)) (node (lf 990895282651824268) (lf 14832771277) (lf 3350935) (lf 1015875)) (node (lf 96218878664843) (lf 119311441748167) (lf 3195219) (lf 96218878664843))) (node (node (lf 15944059559947) (lf 31339772698647) (lf 1876195) (lf 85772107743256)) (node (lf 10256777027746147745798) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 11677769774)) (node (lf 811043) (lf 7584096337) (lf 3178789) (lf 15033319520)) (node (lf 12685025453) (lf 66526426865689) (lf 3359079) (lf 12685025453))) (node (node (lf 9731956871) (lf 66524279136281) (lf 66528037642343) (lf 10940022812)) (node (lf 48932092846103) (lf 98531217821732469624815622) (lf 66528306077753) (lf 12214681654)) (node (lf 30239724199943) (lf 63227757764691) (lf 3522863) (lf 15435972710)) (node (lf 96218744414351) (lf 123709622395033) (lf 3441009) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 1810643) (lf 3359091)) (node (lf 783705509597364358) (lf 12416639129) (lf 66528037642313) (lf 13087506460)) (node (lf 101715094462601) (lf 1646665) (lf 136904835801273) (lf 548922)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 3424567) (lf 16643981418))) (node (node (lf 9597689991) (lf 32439284441139) (lf 123709890928797) (lf 3391869)) (node (lf 1204243) (lf 68723570860077) (lf 1630361895557480490) (lf 1597475)) (node (lf 1269899) (lf 12175328511995280900106) (lf 210015311609918) (lf 1876163)) (node (lf 89464347826477860678582280) (lf 14564368533) (lf 3293509) (lf 89464347826477860678582280))) (node (node (lf 5033287691) (lf 12416622771) (lf 15101264080) (lf 9664151568)) (node (lf 86321931657363) (lf 1507504) (lf 13577380161132188794928) (lf 1335410)) (node (lf 1228942) (lf 5436432455) (lf 3547567) (lf 126458199326806)) (node (lf 3288703019) (lf 118761685926038) (lf 3318163) (lf 3288703019))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 57731273482311) (lf 13087473688)) (node (lf 14429659287) (lf 1745097) (lf 68727597867123) (lf 11677876270)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3162407) (lf 1876074)) (node (lf 15906218125) (lf 123709622509781) (lf 3309929) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 62125695688745) (lf 120960373571738) (lf 3277173)) (node (lf 82209907429036952849055752) (lf 16711622809) (lf 108807751488355205353373736) (lf 126454307012636)) (node (lf 972878684850667668) (lf 14027399367) (lf 136904768684216) (lf 827450)) (node (lf 127005338427527) (lf 6241820755) (lf 3359035) (lf 16107143280))) (node (node (lf 13355835527) (lf 63225878470707) (lf 778327) (lf 3359103)) (node (lf 10134659219) (lf 11658617006051033448476) (lf 68726792478797) (lf 14362632278)) (node (lf 121506572230805) (lf 5436448843) (lf 8658034801) (lf 1597546)) (node (lf 58827831877675) (lf 1761367) (lf 3244363) (lf 58827831877675))) (node (node (lf 9597722763) (lf 12685090997) (lf 106994141352965631956762658) (lf 15369109520)) (node (lf 954862087250813074) (lf 614467) (lf 132506990739632) (lf 1335420)) (node (lf 53328528777233) (lf 1504253957957566478) (lf 3522833) (lf 136353804124246)) (node (lf 7315267629) (lf 53332287348821) (lf 3473761) (lf 7315267629))) (node (node (lf 25839664226315) (lf 101167352037526) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 118209782145171) (lf 1876181) (lf 68727597867061) (lf 12214362166)) (node (lf 1876141) (lf 132506252353737) (lf 3162411) (lf 1876082)) (node (lf 91276186993368266130636814) (lf 123709622509721) (lf 3457387) (lf 91276186993368266130636814)))) (node (node (node (lf 1597587) (lf 97318524526737) (lf 68725987057693) (lf 3408249)) (node (lf 114908697059465) (lf 33539064422427) (lf 136905372803273) (lf 136349911810076)) (node (lf 32437539397651) (lf 15638077641) (lf 68726792364093) (lf 16107044922)) (node (lf 1035927981061849222) (lf 7852466261) (lf 3522875) (lf 1035927981061849222))) (node (node (lf 7305658333200028598407) (lf 92487031301390908245950482) (lf 106390194929471084095537232) (lf 3473791)) (node (lf 10403111059) (lf 4228341815) (lf 110016824881924623227781164) (lf 1876131)) (node (lf 990895282651873428) (lf 7315628109) (lf 3187075) (lf 1597554)) (node (lf 58827831861259) (lf 12617996333166656897046) (lf 3490127) (lf 58827831861259))) (node (node (lf 11476787339) (lf 16443220149) (lf 860261) (lf 9664610320)) (node (lf 30238247673863) (lf 1663171) (lf 64329148555347) (lf 13087653934)) (node (lf 319523) (lf 6510223437) (lf 3522841) (lf 126458870415456)) (node (lf 12684992683) (lf 66526426882073) (lf 3162467) (lf 12684992683))) (node (node (lf 3154239499) (lf 66524279136309) (lf 127558852591782) (lf 136349643374616)) (node (lf 7896026202252887867526) (lf 6912925767) (lf 134705476960436) (lf 12214640694)) (node (lf 30239724216359) (lf 1008921229187940496) (lf 3440943) (lf 1876092)) (node (lf 11142112669538808283150) (lf 136904298930389) (lf 3285391) (lf 11142112669538808283150)))) (node (node (node (lf 1543626759) (lf 16174686381) (lf 15101305037) (lf 3539321)) (node (lf 792713258540826760) (lf 11584834534455803985946) (lf 59930565173323) (lf 12214255651)) (node (lf 1286299) (lf 15638012041) (lf 14020102025498287898684) (lf 14362894422)) (node (lf 3825606697) (lf 16443416787) (lf 3178821) (lf 3825606697))) (node (node (lf 84122371432583) (lf 3825639475) (lf 123709890961617) (lf 85771570872336)) (node (lf 14161240211) (lf 12617973936) (lf 62129722695761) (lf 1335402)) (node (lf 10403111055) (lf 15906513101) (lf 3416479) (lf 1597564)) (node (lf 95669055742114) (lf 119311441748119) (lf 3277139) (lf 95669055742114))) (node (node (lf 24740957921293) (lf 11437260579666835947558) (lf 1908965) (lf 10939990040)) (node (lf 10268893331) (lf 1646787) (lf 1666395641519816754) (lf 15369355310)) (node (lf 1368227) (lf 6510223377) (lf 3195173) (lf 136354475212896)) (node (lf 11879686285) (lf 66526963769417) (lf 3424615) (lf 11879686285))) (node (node (lf 96216999387271) (lf 66524279119897) (lf 62129454243913) (lf 95667980976156)) (node (lf 84628054144109948558278664) (lf 127008023060679) (lf 13872528070710125199448) (lf 131953610063926)) (node (lf 56628540203047) (lf 63227623530515) (lf 3162419) (lf 136354877866086)) (node (lf 792729753094504590) (lf 136904298930329) (lf 3457393) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 14832787611) (lf 3391859)) (node (lf 1187857) (lf 16711622839) (lf 66528037642281) (lf 117658213859356)) (node (lf 119309428007063) (lf 7047028807) (lf 136905574121688) (lf 1597498)) (node (lf 88859811120682653817520134) (lf 14430134419) (lf 3473719) (lf 1015914))) (node (node (lf 11208302727) (lf 63225878454323) (lf 123709890863261) (lf 3416479)) (node (lf 5570224147) (lf 68723570860061) (lf 1941613) (lf 1335363)) (node (lf 1286173) (lf 13758980235) (lf 8658067577) (lf 15435874371)) (node (lf 1400875) (lf 16443482325) (lf 3342661) (lf 1400875))) (node (node (lf 2885902347) (lf 12685058227) (lf 123709823844560) (lf 13087408144)) (node (lf 99516339626131) (lf 12617973936) (lf 13577380161131920359472) (lf 16643981347)) (node (lf 10335993998) (lf 5436399631) (lf 3383707) (lf 14362165334)) (node (lf 4094009387) (lf 118761685827734) (lf 3375457) (lf 4094009387))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 57731273482279) (lf 117657945423896)) (node (lf 118207768879239) (lf 1876169) (lf 66528306159669) (lf 136351119769646)) (node (lf 1417379) (lf 132506252353741) (lf 3211559) (lf 16107044965)) (node (lf 1433647) (lf 136903762043093) (lf 3342697) (lf 1433647)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 1810525) (lf 3342709)) (node (lf 97316511015053) (lf 1116994424628740248) (lf 136905372803303) (lf 10469851164)) (node (lf 972878684850667656) (lf 14564270279) (lf 1121530463204868280) (lf 1876026)) (node (lf 127005875298439) (lf 7852433491) (lf 3391803) (lf 16643981426))) (node (node (lf 11208417415) (lf 63225610002451) (lf 1843297) (lf 3383707)) (node (lf 10403094675) (lf 12685058205) (lf 68726792478765) (lf 15033172003)) (node (lf 121508719730837) (lf 6241755211) (lf 8658034785) (lf 16107044931)) (node (lf 32438747488267) (lf 48934106488855) (lf 3359055) (lf 32438747488267))) (node (node (lf 10403029131) (lf 12416622741) (lf 125359560868002) (lf 126453501706256)) (node (lf 954862087519248530) (lf 680003) (lf 132506990543024) (lf 100067235512366)) (node (lf 53328528744465) (lf 1504253957957533710) (lf 3162391) (lf 14362312790)) (node (lf 7315365933) (lf 53332287348809) (lf 3490145) (lf 7315365933))) (node (node (lf 25839664226311) (lf 100617260679318) (lf 1612345298024710182) (lf 10201415704)) (node (lf 12282159239) (lf 1026937276964864194) (lf 112434528969722038816768052) (lf 13087719478)) (node (lf 1876149) (lf 123709085524113) (lf 3244331) (lf 16643981413)) (node (lf 11142112670088899674150) (lf 136903762043081) (lf 3178861) (lf 11142112670088899674150)))) (node (node (node (lf 873787397950750854) (lf 11879702673) (lf 68725718556701) (lf 3424633)) (node (lf 114910844559503) (lf 32439015923739) (lf 1080992019110461640) (lf 10469998620)) (node (lf 32437539397643) (lf 14027399305) (lf 14020102025498824900700) (lf 933946)) (node (lf 3288670247) (lf 7852499029) (lf 3244349) (lf 3288670247))) (node (node (lf 13745036271623) (lf 100617462112403) (lf 106390194929471084095537184) (lf 3506559)) (node (lf 12013723795) (lf 4228341807) (lf 132507057627309) (lf 15435874339)) (node (lf 990895282651873420) (lf 14027432139) (lf 3293443) (lf 16643981379)) (node (lf 90067113590792198824411146) (lf 12617996333166656798742) (lf 3539279) (lf 90067113590792198824411146))) (node (node (lf 13624270987) (lf 1499191) (lf 893029) (lf 136349106503696)) (node (lf 47832447000599) (lf 1728707) (lf 64329148555315) (lf 117659421818926)) (node (lf 352291) (lf 7583965261) (lf 3178785) (lf 15033253984)) (node (lf 11611234445) (lf 66526963769429) (lf 3309923) (lf 11611234445))) (node (node (lf 9731956875) (lf 31339772715033) (lf 127008761233574) (lf 10201563160)) (node (lf 1253401) (lf 5839052807) (lf 2039929) (lf 15369420854)) (node (lf 56628003282983) (lf 1080978823225868432) (lf 3457327) (lf 15435907174)) (node (lf 97318524510351) (lf 123709622493337) (lf 3375473) (lf 97318524510351)))) (node (node (node (lf 2617368583) (lf 16174686353) (lf 15101304989) (lf 3187075)) (node (lf 936828446616682632) (lf 11584834533905444192282) (lf 1630362445917470794) (lf 12215148598)) (node (lf 10537361555) (lf 1663051) (lf 1056863) (lf 15033172035)) (node (lf 7046832169) (lf 14295916693) (lf 3195205) (lf 7046832169))) (node (node (lf 109960827576454) (lf 4094074931) (lf 123709823844560) (lf 10939924496)) (node (lf 14161436819) (lf 12617973936) (lf 62129722695729) (lf 16107044899)) (node (lf 10335993998) (lf 14027432077) (lf 3449251) (lf 123159664394326)) (node (lf 94569476931722) (lf 119311441649815) (lf 3359063) (lf 94569476931722))) (node (node (lf 86321394720907) (lf 11437260579666835947542) (lf 1941733) (lf 95667712540696)) (node (lf 118207768879251) (lf 1679555) (lf 1666395641519685682) (lf 126455514972206)) (node (lf 1400995) (lf 7583965201) (lf 3227941) (lf 15033401440)) (node (lf 15906250925) (lf 53332287234073) (lf 3457383) (lf 15906250925))) (node (node (lf 11745239183) (lf 66524279021593) (lf 62129454243881) (lf 100066027552796)) (node (lf 84628054252200188107210772) (lf 127008023044231) (lf 13872528070710125199416) (lf 12214747190)) (node (lf 56628003266567) (lf 63227757748243) (lf 3326259) (lf 15436054630)) (node (lf 96768768688294) (lf 9150593986187843240136) (lf 3482023) (lf 96768768688294))))) (node (node (node (node (lf 1335431) (lf 62125695688749) (lf 1810587) (lf 3424627)) (node (lf 82209907429036952849072140) (lf 12416622745) (lf 108807456308923179341512744) (lf 123155772080156)) (node (lf 828746454143238280) (lf 7047159881) (lf 136905574121656) (lf 14362001466)) (node (lf 100617059360903) (lf 963886882651390098) (lf 3506487) (lf 16107061360))) (node (node (lf 10134610055) (lf 63225475784723) (lf 6510338135) (lf 3441021)) (node (lf 5570256915) (lf 68723570810909) (lf 68727060930667) (lf 1597603)) (node (lf 33537050976269) (lf 112163810721930) (lf 8658067569) (lf 15436636262)) (node (lf 32438747504683) (lf 14832803989) (lf 3211591) (lf 32438747504683))) (node (node (lf 5033385995) (lf 12148170901) (lf 63229100089443) (lf 117657408552976)) (node (lf 99516339658901) (lf 1597507) (lf 132506789224625) (lf 16644333688)) (node (lf 18143888220177) (lf 6375956551) (lf 3522823) (lf 131955757547606)) (node (lf 7315234859) (lf 118211594469526) (lf 3408225) (lf 7315234859))) (node (node (lf 918828891648401546) (lf 101167352135846) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 12282159251) (lf 1745101) (lf 68727329415221) (lf 11677958190)) (node (lf 1482915) (lf 123709085556881) (lf 3260711) (lf 16108003440)) (node (lf 34637770743847) (lf 123709622509769) (lf 3359083) (lf 34637770743847)))) (node (node (node (lf 1597579) (lf 62125695639569) (lf 68725987057749) (lf 3252619)) (node (lf 114908697059469) (lf 34638710399019) (lf 132506789404873) (lf 131951865233436)) (node (lf 972878684850651272) (lf 15638012103) (lf 70926889558125) (lf 15435874362)) (node (lf 819750800901554310) (lf 5704933397) (lf 3440955) (lf 1015922))) (node (node (lf 13355901063) (lf 63225878437907) (lf 53332555800657) (lf 3408255)) (node (lf 12013707411) (lf 12684992669) (lf 68727060930637) (lf 15033720928)) (node (lf 846763051944411276) (lf 7315497035) (lf 8657969249) (lf 16107724912)) (node (lf 58827831894059) (lf 47834326425623) (lf 3440975) (lf 58827831894059))) (node (node (lf 11476770955) (lf 16443187381) (lf 1876069) (lf 9664544784)) (node (lf 1237015) (lf 811075) (lf 132506722107568) (lf 11677417518)) (node (lf 1297089471455658000) (lf 1504253957554880526) (lf 3375385) (lf 15033213024)) (node (lf 7315234829) (lf 66526963769431) (lf 3514795) (lf 7315234829))) (node (node (lf 1140973575) (lf 1515577) (lf 127558852821190) (lf 131951596797976)) (node (lf 14429642887) (lf 1630279) (lf 112434676557187076642734132) (lf 117659958689846)) (node (lf 125356406571170) (lf 132505178546321) (lf 3359023) (lf 16644874360)) (node (lf 11142112670088899674126) (lf 119311441666201) (lf 3244397) (lf 11142112670088899674126)))) (node (node (node (lf 1105927) (lf 16174686383) (lf 68725718491165) (lf 3449251)) (node (lf 97316510998665) (lf 11584834534455804051498) (lf 1117020816129425608) (lf 11677319203)) (node (lf 10537361555) (lf 15638143177) (lf 14020102025498824900668) (lf 16643981370)) (node (lf 2751782921) (lf 14564368595) (lf 3350935) (lf 2751782921))) (node (node (lf 22541666230281) (lf 98968060313746) (lf 106390194929471084095471648) (lf 3539327)) (node (lf 14161207443) (lf 4228309039) (lf 130307430383788) (lf 15436374118)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 3326211) (lf 16644595832)) (node (lf 90068884478223274941366282) (lf 12617996332616565440534) (lf 3162451) (lf 90068884478223274941366282))) (node (node (lf 11476885643) (lf 34638441930803) (lf 958565) (lf 9664692240)) (node (lf 47832446984211) (lf 1859779) (lf 64329148424243) (lf 123156980039726)) (node (lf 417827) (lf 6510223433) (lf 3244321) (lf 131956428636256)) (node (lf 15906218155) (lf 53332287332377) (lf 3342691) (lf 15906218155))) (node (node (lf 96216999387275) (lf 66524279136297) (lf 1908841) (lf 10469269532)) (node (lf 48929945346057) (lf 56630687883271) (lf 66528306077785) (lf 126456051843126)) (node (lf 56628540153895) (lf 1728595) (lf 3506479) (lf 131956831289446)) (node (lf 97318524477583) (lf 136904298930377) (lf 3408241) (lf 97318524477583)))) (node (node (node (lf 4764852231) (lf 1080961229026328720) (lf 14832803997) (lf 3219847)) (node (lf 936845489248256140) (lf 1548349) (lf 1630362445917470762) (lf 475171)) (node (lf 10537361547) (lf 7181279307) (lf 1056831) (lf 15033983072)) (node (lf 7046897705) (lf 14832836821) (lf 3227973) (lf 7046897705))) (node (node (lf 109961364447366) (lf 7852171315) (lf 15101296856) (lf 95667175669776)) (node (lf 29139004497941) (lf 1540280) (lf 13577380161132188991568) (lf 16107462768)) (node (lf 1261718) (lf 15906611405) (lf 3482023) (lf 14362124374)) (node (lf 95668988559498) (lf 118211661586583) (lf 3424599) (lf 95668988559498))) (node (node (lf 112709673787531) (lf 11437260579666835849238) (lf 2007269) (lf 100065759117336)) (node (lf 10268893319) (lf 1745091) (lf 1666395090623021106) (lf 11677810734)) (node (lf 1466531) (lf 62128917192777) (lf 3309861) (lf 15436914790)) (node (lf 12684992653) (lf 66526963769369) (lf 3539303) (lf 12684992653))) (node (node (lf 11745222795) (lf 12416639157) (lf 66527500755017) (lf 10469457948)) (node (lf 84628054252200188107210760) (lf 963880284776317062) (lf 13872528070710125068344) (lf 136351656640566)) (node (lf 56628540137479) (lf 12470386349580669698066) (lf 3359031) (lf 16107044970)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 3506545) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4e324820d0dad 0x1e561ac84290691 0x1e5e16482cf08cd 0x1e660a9815908d1) (w 0x17623cdc31105d9 0x185c2b945d98c5a 0x1d6a3cfc5db0f3b 0x19aa3d0c75308f2)) (q (w 0xf7c33747a387be 0x1d4a3d2c7890eae 0x18523d1c77b0f46 0x185c2fc47a78c2e) (w 0x18b42b745f98c2a 0x185430b85c88adf 0x13ea3d5c4390f53 0x18ac29147ad88f2))) (q (q (w 0x18b430845458a8a 0x1ec631685c48f5f 0x17143d9c62d0c55 0x1ede21c87b58a46) (w 0x19322c5c62d0b15 0x17723dcc77706c6 0x1ef623687bb8a7e 0x148c3d9c7b30c21)) (q (w 0x1ebe3d7857e8f7f 0x17d23e0c3350f35 0x1f1631587c38c5a 0x17d23e3c17b03d9) (w 0x18d429147c98ade 0x148c2a186368f97 0xd8c0a684388f9b 0x1f4607283c48f9f)))) (q (q (q (w 0x15ea3e9c1af03dd 0x3c40a2457b8c3a 0x13ac15085168fab 0x121426047d78a4a) (w 0xc441e247d98416 0x17e426047db8616 0x149425384790a02 0x1f7e24684ca8fbb)) (q (w 0x171a3f0c3f90885 0x50a3f1c6230c4a 0x38c09f47e581c6 0x523f4c6d50fcf) (w 0x523f5c71b0d56 0x1b34376869d00fe 0x1fbe2e785cc8fdb 0x14322d8c5fd0b61))) (q (q (w 0x117c3b7828b07f6 0xdac221450d88b6 0x16ce2e785b28fe3 0x14f42c147f38aee) (w 0x1fde312858c8feb 0x1fe6365873b0029 0x1abe357871f0029 0x1a8638286a10029)) (q (w 0xb0c3fdc1d90561 0x14e42d247fd857e 0x148a3ffc56105b2 0x1f342c446318c62) (w 0x20060c481fc8f9b 0x1cf2401c53f0ae9 0x97a402c4290856 0x1acc00a480784de))))) (q (q (q (q (w 0x52404c2ed0d67 0x1aac405c1210246 0x15fa406c42b0e36 0x15042c3457f8c5a) (w 0x16fe30b85be8a83 0x52407c62d0b79 0x18ca34ec6ed0d3a 0x15d629185750bfa)) (q (w 0x384083481183e2 0x150c2bc48138506 0x20562df85ae8af3 0xb0240bc1b903fd) (w 0xf3c37f48198422 0x188a40dc6f10dde 0x8440b7481d8c4a 0x1dcc36586e7103f))) (q (q (w 0x1d04355816e9043 0x208e2cd82d88d57 0x1b2e3b986cb02dd 0x14e60b185390ac1) (w 0x5022b0c5bd0769 0x36c09f45bd80fe 0x56c0af826c904b 0xb4416a83c6904f)) (q (w 0x20ae3fb85809053 0x4fa416c2610532 0x18b42d6482f8242 0xd34419c5c51063) (w 0x1b9c10b878a906b 0x1d1c2468742906f 0x14a4292875a9073 0x160e3ce85829077)))) (q (q (q (w 0x764284825302dd 0x20f610d82c08f3b 0x20fe33a85270cdd 0x21060ad815f04cd) (w 0x13d41fd850d0f3a 0x1e7614182bf0586 0x9441d3812d0199 0x210e1228266825b)) (q (w 0x10fc422c0ab0259 0x207a423c10f021a 0x207e42081891086 0x94405681290199) (w 0x204c423813f0746 0x210614182bf01c2 0x210e16882d708e9 0x52423c47908d5))) (q (q (w 0x52424c6990da6 0x332413c829104e 0x33605683a70256 0x642095c4470ea9) (w 0xc4c24b419182b6 0x18d2425c4cd0996 0x117c28346358b9e 0xc5c267484d88b6)) (q (w 0x14fc2fd484f8622 0x1b92428c4c50bf7 0x179a429c6d5079e 0x17e428045e78c5a) (w 0xa940d7829a90ab 0x21660b4828c90af 0x26a303c6170c0d 0x180a027c04f00a6)))))) (q (q (q (q (q (w 0x18942c046038c5a 0x92c158485b8c0a 0x217e308850090bb 0x185428c853d0c4d) (w 0x3bc07480148c2b 0x218e22e84b690c3 0x96a432c81d0c25 0x187429848678b06)) (q (w 0x58c000855910d3 0x6c60d481b110d7 0x1812436c3df09fd 0x180c308486f8c4a) (w 0x972439c4db10e3 0x216e29084db10b6 0x21d612e87af09fd 0x41a43bc1af03e5))) (q (q (w 0xc6401e48798122 0x14cc298800090f7 0x14ce40e85f68a63 0x1aba43ec4e309b9) (w 0x1ebc280487f8242 0x7440de47af84be 0x220e31285709103 0x221638b81af0dc9)) (q (w 0x1bc2443c4290eb1 0x10a43ae48898852 0x1484115829c9117 0x150e2a18592911b) (w 0x5122c9c27910d9 0x5ec236486d819e 0x22462c58620911f 0xdca29fc53f0b09)))) (q (q (q (w 0xdce26584cd0626 0x16b2449c4e109b5 0x215426245ad8f86 0x215613c86648f87) (w 0x17aa302c8830c09 0x7640ff45eb8bfa 0x14fc2ee45fd83a6 0x177611582988a7f)) (q (w 0x1aba441c6250bd1 0x150c14b48958852 0x1f263e481ee912f 0x14022dbc61d0b6d) (w 0x28244cc4cf08ee 0x81426143198632 0x2276253851a9137 0x176c251834708d9))) (q (q (w 0x15cc29d853d0bd2 0x111c0d781f30ae2 0x10240a243478a42 0x14f625384c28a77) (w 0xbb22edc6170bb5 0xc41e345e98836 0x106421f489f805a 0x228e09081449143)) (q (w 0xbb2452c4970991 0x7b2453c3e307ce 0xfdc17645838b06 0x21c643884fe9153) (w 0x13ca455c3350881 0x22b6282850b049e 0x13fa457c4190bd1 0x20ac12e48b187a6))))) (q (q (q (q (w 0x97a459c2971057 0x142a29fc46b0a7e 0x125428248b588ee 0x198c32d8014916f) (w 0x2234115882a8cb7 0x92c160482b8a42 0x5a410f888d8586 0x1d401f809c9173)) (q (w 0x4434859a813b 0x91415f459b85b2 0x88c114886a90d3 0x22f614682be9177) (w 0x22b245fc36b05d9 0x502460c50508be 0xce421f48c380ea 0xb9c20088c58886))) (q (q (w 0x2cc0a148c785c2 0x10ac3a048c98282 0x233621587ea9197 0xafa3ffc7ff02c5) (w 0x10fa467c2c303b2 0x1c6a468c4410622 0x10ac3a248d38856 0x235e215864691ab)) (q (w 0x1d1a46cc42b0da9 0x160c13048db8856 0xbfa2c1c17b0a42 0xd8c21c48dd861a) (w 0x17fe2e785fe91bf 0x1102470c23504d1 0x1ecc27f48e386ce 0x239627187b38a46)))) (q (q (q (w 0x3fa473c7b50869 0xf0a474c03704fa 0xcfc25b48eb87d2 0x23b6253849c896f) (w 0xbb2477c48d099d 0x22a2478c3f907ea 0xd9445f48a987e6 0x13240ee84b6917f)) (q (w 0x1eac28048f3899e 0xfa3d5c47907be 0x23d6050809f0046 0x12fa2e6c5ff0b99) (w 0x130a2ffc47b06be 0x46c0a048f786b2 0x23ee1ac843691f3 0x17023e6c7cd04b9))) (q (q (w 0x18cc29145418a82 0x23f61ac84be8c67 0x10d247fc3570871 0x18d42e0490187be) (w 0x18d617983b50a46 0x239a481c62f0a45 0x18b42b049058826 0x188c312862e8ac3)) (q (w 0x1454316c5230c47 0x16962d282d88c5f 0x10ca483c6210a2d 0x1702315c62b0f62) (w 0x188c28d45c18b9e 0x150c31b46238a46 0xf023d8c523053a 0x1b4c40549098602))))))) (q (q (q (q (q (q (w 0x17e425f480b8d32 0x1b7437084790f5a 0x16262cc85888bf3 0x242e06a82790f99) (w 0xf0a486c2a50cf5 0xa62487c3c1005e 0x9bc1614911854a 0x242648789089227)) (q (w 0x1eb248ac3c90781 0xb40c849178f7e 0x148a48cc26704d2 0x11e423347c58f8a) (w 0x24761ac84329237 0xbfa2cfc59f05b1 0x247e23784710062 0x240a490c49908dd))) (q (q (w 0xa6c2c6c58d0c4a 0x248e24685048c4b 0x1a66369869910c1 0x142a430c2b30d9d) (w 0xd442204925892a 0x168e2d182d8924f 0x119c23681990915 0x122e31585228333)) (q (w 0x2422315c8350871 0x163414c483587c6 0x1ed63da84368b1b 0x24a6220839f0885) (w 0x50a3cac2f30f29 0x24b609f892b80a2 0x24be43082850d99 0x1422498c2ef0699)))) (q (q (q (w 0x57c11b4933850a 0x63e0ad818e846f 0x1132279c45f09e5 0xb4417f444d82c2) (w 0x6ee0ae81ba85ff 0xe1a0dec15d0379 0x56c0c9438785aa 0xc0616883008327)) (q (w 0xc9a0dfc15d037d 0xb4c3e0432785a6 0x24d622d84948f83 0x125a24cc45b0931) (w 0x574440449788b6 0x237616888dc9103 0x1eb20dbc155036d 0x114c24347ad8a56))) (q (q (w 0xbe616482f8890f 0x1222191c2cb0645 0x115c277448988a6 0x13b622b84ec89df) (w 0x8c2119c1570465 0x54c0c0423182ae 0x12ce22a84b28303 0xdfa1c0c2cd0701)) (q (w 0x5540da437f859a 0x6160a98184836b 0x112a0c1c1530305 0x564224444b82b2) (w 0x24de14186e88893 0x1f3a2c9c52d0b25 0x14ac3ec47cf8a5e 0x237e29788de8fb3))))) (q (q (q (q (w 0x20b240fc2b9103d 0x5540d8482d8566 0x1eae29687aa8363 0x229ac5350001) (w 0x151c01040018a6e 0x14de2ac81628043 0x58a2a3c55b02c5 0x157c0b145598aba)) (q (w 0x68e2b481a282c7 0xb622adc59d05b1 0x16a418442d98b42 0x148e31b85228613) (w 0x1542184c6170611 0x16642a545518b9e 0x154e2cc85528a97 0x68a010c5990041))) (q (q (w 0x18742e941a38b32 0x153630e854c8abb 0x15aa2afc61d0ac5 0x187c2dc45638c3a) (w 0x151e30f85468ad3 0x15622adc61f0ab5 0x183c2cf45598c1e 0x159e2f985668ad7)) (q (w 0x14d216cc5f305b1 0x170c2d145358b86 0x15f62cb857c8b33 0x52000c5970001) (w 0x59c00a415b82b6 0x5860b0801482cf 0x520a8c1510029 0x57c00a415d82ba)))) (q (q (q (w 0x5960b2801482bf 0x522cbc6a50029 0x1b0c00a459d8d6e 0x168635f80148b3f) (w 0x522d1c6790029 0x1aec00a45a98d8e 0x5631e80148b73 0x5ba003c00702dd)) (q (w 0x440b7400d801a 0x5be353816e8023 0x1122225c2cf0895 0x11442254449859e) (w 0x112622884488897 0x1132228c7230d65 0xb5c0b0444d88b2 0x546351815082c3))) (q (q (w 0x5ba163c2c70b2d 0x1c9c2ce416f8e46 0x1676399859e8b2f 0x168a2cfc72f0b41) (w 0x1cdc2d445a18d06 0x16a639585b88b47 0x215a00ac6450029 0x125c26745b9856a)) (q (w 0x170e452886303ba 0x173e15980f10d99 0x174e006800702bd 0x1ffa2f9c40d0881) (w 0x1b32240c47f0902 0x183e36782b31232 0x130a30bc90d0a31 0x4440a0461d8f8a)))))) (q (q (q (q (q (w 0x774431461f80d2 0x18ca0eec4c9099e 0x1b7c37088ed0bd6 0x18f61a884428c6f) (w 0x4640a0804b0261 0x1a8e15782c08cf3 0x32a352c7c5097d 0x4c409a80ab04a2)) (q (w 0x109447146a7827e 0x1ade29985168d67 0x1c42446bb8986 0x1b0e00686bf8022) (w 0xafc16082870436 0x5c423946c78db6 0xf1242bc2ef08ee 0x129c31148e381e2))) (q (q (w 0x23ca311c6df0dc2 0x129c30e490d891a 0x81414f82c08c3b 0x24ee13782be9273) (w 0x1b3a49ec2051225 0x106417645cf8b9e 0x250636986db127f 0x250e07680e71091)) (q (w 0x1ffa4a2c0d50765 0x1f5c24184850392 0x188425f84c30a2e 0x129c2fc49478bea) (w 0xa40ad45f989c6 0x185630a84fe9293 0x178a4a5c4e109b1 0x42f2494d8b32)))) (q (q (q (w 0x238e17788e2929f 0x151e2a385e1090d 0x10f22fcc5f90dc1 0x1e40a1495186ea) (w 0x25561f188d892a7 0x1afa4abc941087d 0xb0c15f821b055a 0x33c0a146bf8db6)) (q (w 0x12bc3ff495980d2 0x814262495b8962 0x257613784f90586 0xb0c15f81d9043d) (w 0x18444ae850092bf 0x257630884fb0bea 0x258608880cf027d 0x247a4b1c29f057d))) (q (q (w 0x1b9436985f90932 0x259600882368bf3 0xafc30781d9048a 0x11dc137891f0586) (w 0x1b6c36984fb09fe 0x111c11084da92cf 0x131c48f86dd0c1e 0x183e37186d30586)) (q (w 0x25a61a689590769 0x4fc0a181230105 0x6344b6c26312d7 0xbbc17986dd08ea) (w 0x203c301860f12d2 0xdc44b386111062 0x1b5415986cd0bf2 0x1b8c27186cf06a2))))) (q (q (q (q (w 0x12b43ff45f98dca 0x1b7428b847f0956 0x11dc15f891f053e 0x9bc13d827d09f6) (w 0x15143d986110c42 0x1b4436c86d30bf2 0x1b9437184e30d2e 0x110436f844d0dce)) (q (w 0xf8c1e489410712 0xbb44ab83f50cba 0x10fa2fcc6d30db6 0x1b4c36d82ed12aa) (w 0x12fa2fcc5f91282 0xfcc21f460f894e 0x1b4c36d82ed12ab 0xafa4a0c5f91282))) (q (q (w 0x2b406549578506 0x257a4b3c139026a 0xac1e3496f8506 0x1b0a4b9c14312e3) (w 0x25d60ec86c38db6 0x122a17cc01f05f1 0x67c243448b86b2 0x25e63d984fb12ef)) (q (w 0x17c24bdc0e30785 0x169c17c45f18a72 0x10bc2ad834b0692 0xd4445242f987b6) (w 0x13140cd84fc8b4f 0x129c28a48a5890a 0x25fe14f86c692fb 0x13324c0c21d0581)))) (q (q (q (w 0xc4c2654983843a 0xd0c2334985899a 0x1f4617e87d0930f 0x65c00c82590301) (w 0xc241a6846b0a02 0x159c16c835708fe 0x1e9c2ed86d10db2 0x60613789628033)) (q (w 0xe0427188e50a2e 0x1b9c20880190b76 0x16cc481881d094a 0xed4052838b0f96) (w 0xbcc31885bf0762 0xcc41968348832f 0x10c037800084b3 0xdbc1a683490c7e))) (q (q (w 0x1a5c36884c906a2 0x118436d85a68613 0x10c00d80008663 0xcc200dc34d0692) (w 0xec4052801b0612 0x1b541798853076a 0x11fc2d286d10d2e 0x1b9c27184fb08ee)) (q (w 0x96400c85bb0702 0xed41c580a5032e 0x16fc3d385b30762 0x1b6417986310f96) (w 0x214c36a86e50da2 0x65e08d813c8033 0xc2631887a712f1 0x65e0678069032d)))))))) (q (q (q (q (q (q (q (w 0xc262ad85e10611 0xbc41da81970699 0x138c33d830906ae 0x1b8c37384130822) (w 0x1b5437286d10db2 0x16fc00c84b910a6 0x663e585b30c62 0x6600c840f0dcd)) (q (w 0x65e27d897709fd 0x145a198c2ad0d85 0x58c25884c30392 0x175422484db0476) (w 0x229427d84830b32 0x1e9c30384e311ca 0x17ec481881d0c62 0x144427d436f8c66))) (q (q (w 0x72415543b1897e 0x239428b89470482 0x1f5c0da42ab89c6 0x127c19081c302c6) (w 0x130c155844b0c6e 0x1b4436c86df094e 0x207444185450d2e 0x1b8431985fb1206)) (q (w 0x15b42ca84790baa 0x1214241856b0b32 0x104c208840f0762 0x18c43d386d10db2) (w 0x1b841ac86330bf6 0x1b9442980190dce 0x1364054837e8033 0xab400640a989b6)))) (q (q (q (w 0xb0c35f82bf0436 0x1b8c36d88e504de 0xec6209867b0dca 0x18fc288c21d0585) (w 0xc8a2adc26f06b6 0x111c1a683490086 0x16dc2ad80a908c6 0x11fc2b588230b56)) (q (w 0x1b6447284e309f6 0x18c43d386070da2 0x103c20887cb0b66 0xd5c1ac83090dc2) (w 0x103c20886d10db2 0xaac261430989c6 0xdbc2b584a70b2a 0xec437087ad0906))) (q (q (w 0x1b8c27184fb0612 0x1b642098411081e 0xeac37286970da2 0x18c43d385450032) (w 0x18cc2fd8903103a 0x25fc28b42ab8dce 0x1b7c22382f90936 0xf541d586d10db2)) (q (w 0xf7c32e84e30822 0x126c4a386ce8613 0xeac34b82f90892 0x10442cc85d5085e) (w 0xf6c1ea86d10db2 0xbe422386de85f3 0x16cc05483090dc2 0x1f2c2a28607103a))))) (q (q (q (q (w 0x208c2db86311206 0x1b4436c841109c6 0x1b9c1ea83db0756 0x6600c86e50556) (w 0xaae199832d0939 0xb1200cc0190dc5 0x1464137829f043a 0xb16481881d0f66)) (q (w 0x1b9c16284e30dc5 0x1fbc219835b0c7e 0x1b9424586e10f96 0x1f8c21a42c58032) (w 0x1b1c32e42f98a32 0x138c28c829f07be 0x643718903103a 0xb1637386e5058a))) (q (q (w 0x1b9c184c4e312f9 0x240c40e86e30dbe 0x1b9400c82c50dc2 0x11d418784708033) (w 0xc8e17e83c4858b 0x1102199c0b904d1 0x1b4c173836f917e 0xec600c86d70db6)) (q (w 0x118e206841d0c2d 0xdac21e831703b9 0x6436b83b10bf2 0x249c44d82c08763) (w 0x1b842538517053e 0x138c00c86d70762 0x207437286e70dc6 0x1b7c31985fb1206)))) (q (q (q (w 0x1b5c481881d08c6 0x1b9c37184e30032 0x134200cc6cf0dca 0xbcc1da43b1894a) (w 0x11fe2ae844a88c7 0xafc0868845021d 0xdbc1f1843e8937 0xb8424781dc8ab7)) (q (w 0x159e0678462891f 0x1086210841f05d9 0x18fc32e828b0a21 0x141a2cac14b0292) (w 0x15b40db45a789c2 0x3bc19141b78ab2 0x15b618788ac8647 0x197403a814d0c7d))) (q (q (w 0x4fc3f481410d32 0x253424445ab8daa 0xc1c20784110b77 0x130c21b8439033a) (w 0x1f2c2fd87ef097e 0x1b841ac84a70c66 0x22b41dc840a8bc3 0x77448f82e7066e)) (q (w 0x1234237848f0992 0xe6c2054337889a 0xf2418e8923115a 0x16c43f784390692) (w 0xd4424686330f96 0xc4177880b066e 0x1b6c246847108de 0x1b4c22686d70032)))))) (q (q (q (q (q (w 0x185e3f1851a8bf3 0x18de20982a5086e 0x1b6423085f90bc1 0x1b5c00c84f50da2) (w 0x1b522f0c6e70dbe 0x1d4179884901d2 0x4fc0a08199004e 0x1b6420785990bc6)) (q (w 0xd4c1ac83570da2 0x19720ccc35b0c7e 0x3a406d86d507a2 0x50401380751092) (w 0x6644738353827e 0x176c373801909ea 0x6661ad863f0c62 0xa9428d84a51305))) (q (q (w 0x66408d867b0826 0xd641ad86e10c7e 0x240c40e86e706a2 0x102c1ce86a68bf3) (w 0xc7402586790fd2 0xd341a5808305e6 0x5041a98069004e 0x19ec1a9c11b027e)) (q (w 0x17e421b84390826 0x18cc3e585b10fde 0x1b3c2f086dd088e 0x1b9c36f86d70dc6) (w 0x1b7406786348bc3 0x46c2d58337027e 0xd6437085950cf6 0x6436d83510862)))) (q (q (q (w 0x1a41a643378da6 0x46c17781410bf3 0x1654246867b08de 0x202c03481408c6b) (w 0x11bc1778031069a 0x129c25f847708e2 0x16c42fd86350dc2 0x1a6600c86330c6b)) (q (w 0xd4c2d582f312d1 0xa9431143538236 0xd4c33d84130b2a 0x18c431985bf0b62) (w 0x1b3c19b86990dba 0x1b5c00c86e70bc2 0xcde36f86d3089a 0x11c42378031031d))) (q (q (w 0x9ac121823686a7 0x3b40c6824384da 0xf1417986d48bc3 0x9b40b8803108da) (w 0x88411586cd01da 0xd6448686e08c47 0x10da34cc6db06a2 0x18cc3e587ef0c6a)) (q (w 0x6434c80190dbe 0x244231ac6e7081a 0x46c367867b0c46 0xf24311c1111016) (w 0x1b9c21b88e70332 0x240c3fb86310bb6 0x4fa0ccc7cb0fde 0x19ec08d85ab0ace))))) (q (q (q (q (w 0x10c41ac86e10b2a 0x50417985f88863 0x10cc1e486230b56 0x16c43f781990862) (w 0x1f2c2df85db0fee 0x111c31889030c66 0x6437386350dba 0x113419b840d0dbe)) (q (w 0x66636b86e30da6 0x5141e280691261 0x103c1e58432866f 0x11bc186891e8863) (w 0x165614582c28acf 0x1e6a2d5c3a51159 0x22b22fcc39f0672 0x142a311c2e30926))) (q (q (w 0xc4c45646358516 0x10fc0cc469985c6 0x1b6c34c84428d7f 0x66435f841b1282) (w 0x158c0da46bf8032 0x11dc23741b58a6e 0xbcc25386dd097e 0x22fc4b486e105de)) (q (w 0x1b6c1e4844106a2 0x15142fa83f30da6 0x1b7c3e585c10b66 0x1b9c00c83e90daa) (w 0x1b6c454844d0836 0x66400c86bf0da6 0x66612984f28033 0x158e17182e71281)))) (q (q (q (w 0x123a35fc6070c61 0x103428d46c78622 0x183e1ac860e8f37 0x13ba278c4f10a11) (w 0x1f8e26c84df047e 0x10da3f4c3d11289 0x130a405c3630296 0x138c28c48458b9a)) (q (w 0x1ea63d484349137 0xafa488c285057d 0x11dc23949318516 0x251e0f082c0928b) (w 0xf24a6c3cf0871 0xc5c49049638122 0x184427d496988de 0x17362e684c492ef))) (q (q (w 0x4f24bcc36311be 0x39c09f413d822e 0x25fe110826692fb 0x644c1c5290dcd) (w 0x262e246846e9313 0x22a41f9841b06dd 0x149c29286e10dca 0x1b5c37386db0da6)) (q (w 0x1b5a4c4c0191312 0x262400c89830886 0x1b8445088be9307 0x1b9c29485270dae) (w 0x262400c86db0da6 0xe940cc40199306 0x262628482bf1307 0x1d44c6c1230281))))))) (q (q (q (q (q (q (w 0x6340738849131f 0xacc366826704d2 0x1b0c4af82450d9e 0xb0c15f81d9126a) (w 0xaf24c8c503062e 0x185c21a4993840a 0x264400c46178826 0x265618b84989323)) (q (w 0xe8427949919322 0x237a4ccc507132f 0x141a422c363108a 0x25d416148df84a6) (w 0x39c11b499b91be 0xbe24cec26704d6 0x52c17c499f8826 0x147c35d42f98826))) (q (q (w 0x26444cd82be8d77 0xcc24c8c019125e 0x17ec47b433183b2 0x19ec209851b0c52) (w 0x81436f84a70662 0xa7c00c851f0586 0x8c2198c6d7057e 0x136426d837b04ae)) (q (w 0x14dc2eb857b0892 0x1b82118c95b0a72 0x129c47b42578662 0x13fc30c85fb040a) (w 0x9bc00c851f09c6 0xcc616083c90dbe 0x1b8a2bdc3590989 0xabc36143318662)))) (q (q (q (w 0x138c30a499b8496 0x268637186158a3e 0xa7c4cd867b0826 0x9bc1e480190662) (w 0x13a44ad88f68663 0x13fc242848309d6 0x17242fd87a70a02 0x1a5c36886d90b96)) (q (w 0x247247bc0190a3e 0x14024cdc0190a3e 0x1e9c47b851b097a 0x266c2e385c9103a) (w 0x1b9419882569337 0x1b5c37386e11322 0x13ac274895a84af 0x121424182308663))) (q (q (w 0x1eb415482a7054a 0xc2428a84ff09f6 0x180c28f84e30a32 0x1e9c2e3881d0b8a) (w 0x147c2bd42318b92 0x147c24285010336 0x121413e85008337 0x120c26242a78a3e)) (q (w 0xcc21afc51f06be 0x1424372835f0336 0x1e9c28c851b09c2 0x171c2e485fb103a) (w 0x1a5c36886d90b96 0xa7c16182050a3e 0x147c48e8019057e 0xe74205419b8032))))) (q (q (q (q (w 0x212433c80550196 0x4fc4be80e1004e 0xacc47c811b0d9a 0x104c33d82ad0d9e) (w 0x94c361435f881a 0xafc16181d90a12 0x50c048895e873b 0xf7c32e80e3021a)) (q (w 0x66c1ce86e510a6 0x6416182bf06be 0x95c36b86e70dc2 0x66e4978018821b) (w 0x66c37288f71239 0x6428f82c1040a 0x266c372425784de 0x147c12b829f125e))) (q (q (w 0x87a12bc26f0032 0x23e409a81db011a 0xd7c33d82c10236 0x6412b840d0826) (w 0x218436642578dc2 0x1b941ef865d0506 0x43400c82570336 0x56a086c6d70dce)) (q (w 0x1a720cdc02d016e 0xf1212bc051022e 0x38c32f435f87d6 0x10b437f881b07be) (w 0x15ee10a8200873b 0x10da368c2a50a35 0x12144ad481b86b6 0x108c17648538906)))) (q (q (q (w 0x3434e48f7884a 0x63a48ec6f50022 0x24724c8c02903ee 0x3a434e499b800e) (w 0x17a24d1c3c701de 0x220410145e9873e 0x203c42f49a58402 0x266e37a899a934f)) (q (w 0x247615782ad1239 0x26a61568287057d 0xafa4d5c2190d45 0xab44cd49ad855a) (w 0x2b409c49af855e 0xc6c47a40ad826a 0x77c033431b8142 0x10024d8c1310266))) (q (q (w 0x24361cf86c7121a 0x26ce37d835d0c81 0x14124dac1710405 0x8ac26d45ab8b56) (w 0xf040cd83c4936f 0x11dc0b887ae8337 0x7ba3d7c46f08ea 0x6bc3e449b98af2)) (q (w 0x3a441747c98a7a 0x20440288951377 0x3a445149bd80fe 0x225444f89a49147) (w 0x26f440288a30246 0xa94445489f8812 0x1c7c3a884210d0e 0x26f444f81408843)))))) (q (q (q (q (q (w 0x227e07786ae9117 0x269205ac0b502bd 0x22520afc20300ae 0x50c0a080ef0246) (w 0xc02451c8051146 0x26f61e383c3061a 0x48444a49bf870a 0x62413549c18246)) (q (w 0x5740ad82029387 0x63e0c78474938b 0x50a4e3c1af0ea9 0x48c43f49c981de) (w 0x272e4e3870890ff 0x102a4e6c22b0e11 0xefc17d82970842 0x1d4c2b8818f0fee))) (q (q (w 0x1b5c290858303de 0x222407780cf1116 0x22ca1dfc80501e2 0xb04161829f04de) (w 0x272c22683bf040a 0x15444389cd0e12 0x3bc0748889112a 0x148409f80cf01e2)) (q (w 0x201444586d70e3e 0xf1a1dfc8a300d2 0x270409d802b0812 0xefe40288a3077e) (w 0xefa210c0e9027d 0x3a432d43bf8852 0x8dc13445838cca 0x221e0c88242900b)))) (q (q (q (w 0x5f60be817510d5 0x190a26cc44709b1 0x21343b74889841a 0x22562bc81ec9117) (w 0x90a451c22b04b5 0x11d2443c8870052 0x1faa459c0290056 0x3ca4e0c0ed01ce)) (q (w 0x25fa4e5c0030016 0x150c0f6829702e2 0x3b405a497f8af2 0x145a4e6c26b04ce) (w 0x5ec3a9486590ca 0x27462468470939f 0xacc11182a1052d 0x274e25385168447))) (q (q (w 0x16602c805b10d5 0xd3202dc44709b5 0xd7426249d585e6 0x27662ba81f293af) (w 0x1bc2408c17b1021 0xd7432449cf939e 0x27761ac834a93b7 0x148a47ec52f11f9)) (q (w 0x8543294897912e 0x34003859c93bf 0x84400349e18ed6 0x174e10885d293c7) (w 0x7f24f2c70d0021 0x5bc006800702ba 0x279e006800702b6 0x1c3400680070d41))))) (q (q (q (q (w 0x279e0b789e693d3 0xacc4f2c9e513d1 0xacc35049eb9336 0x37c03f87ed13db) (w 0x27be0f2813f0282 0x37c4f8c0810285 0x27b64f6869c93e7 0x27bc4f989f58246)) (q (w 0x27de090882493df 0x27ee14189f993de 0x1b32430c2b710c1 0xa0c4308937056a) (w 0x1fbc304493793f6 0x7f402889488c13 0x444f3494983fe 0x21ce43984fc93cf))) (q (q (w 0x27ee28f886509f9 0x218a4fec4a708f2 0x27fe26584cf0676 0x280603f808102cd) (w 0x13fa501c0e1027d 0xb1417f47a98f52 0x9b405c897c940b 0x28260148142940f)) (q (w 0x1972505c0f10285 0x19fa506c67b0292 0x209a507c6610292 0x1962508c0f10242) (w 0x2842509c69307be 0x1eaa495c0f11256 0x22fc26747ab86ba 0x285601b80589423)))) (q (q (q (w 0x148428f835b0c55 0x4fa50bc2ef0c57 0x1eaa50cc0f11256 0xabc4f447ab829a) (w 0x286400282429437 0x28640788a0901e2 0x20403f89ec9413 0x287e5048143143b)) (q (w 0x27a64f482b31335 0x6e44f680ef143d 0x28744f4821103f6 0xb0250fca090512) (w 0x288e1088a2183a6 0x444cd82b30e19 0x288e51181fc944b 0xa2450f8a250422))) (q (q (w 0xf2450b4a1f9412 0x1bc450bc3c3078e 0x19f41e1814707d2 0x190409f82570176) (w 0x3a40ff806900fa 0x7fa513c2b3000a 0x24dc32f8a27143a 0xa24159899b0422)) (q (w 0x266c1088a211412 0x289e50482890566 0xf0c50b83e90e11 0x4fc33f80bb028e) (w 0x190c0748a25055e 0x264403e8a1d0582 0x84440b4a1780d2 0x3a401689e913da))))))))) (q (q (q (q (q (q (q (q (w 0x289c3308a170286 0x28241448937143e 0x24bc15a86e893d3 0x27a650489e910c2) (w 0x3a44f6c0ef13e9 0x27d650481430282 0x224153803500b1 0x16bc2a587a7010e)) (q (w 0xbbc1e4834d0b6a 0x1bec1ae89a30786 0x92c1608205042e 0x1bcc37585210472) (w 0x1a44f486ff0d36 0x51c05d80a300fe 0x3a409f82570cfa 0x24dc32f80810fda))) (q (q (w 0x1b344fa807d0c82 0xa3450482b3056a 0x95e50489e9126e 0x7fc0fe80810325) (w 0x108608b8420854f 0x1a822dac9bb1439 0x3a407787ed8246 0x21842da81430282)) (q (w 0x95e12b8a090dd2 0x1094220833d0271 0x218608b812e8b6b 0x20403e807f0029) (w 0x27a614480069347 0x3c403a8079104d 0x285e271878093eb 0x287e32b84e30ca5)))) (q (q (q (w 0x1ea6290851f0f51 0x1bfa512c4470ded 0xbcc3154a278a0e 0x4cc1a080668c57) (w 0xf242214a29825e 0x28b604082029457 0x17320fac1f50581 0x21143e784e910a6)) (q (w 0x17360a3836305f2 0x28be20683c9087d 0x28c6459818b0401 0xbb203dc07b03f5) (w 0x802519c36706da 0x125251ac027005a 0x12562838509062e 0x13cc1d082e31249))) (q (q (w 0x11e42604925892a 0xb6c45f848e946f 0x181c26f448f85c6 0x149c25386a49473) (w 0x265628189948d4b 0x7c251dc1af093d 0x17d44eb47f38fe6 0xe401b87fe947b)) (q (w 0xb0c2468858947f 0x14b43c84a418996 0x99a41dc83b0eba 0x1ef43194a43850a) (w 0x24dc08547bd888e 0x1c5c1e98660948b 0x1bfc1e9865e948f 0x110c37a86989493))))) (q (q (q (q (w 0x293603e83749497 0x74c15385fd091a 0xa244cd82110582 0xbb41d285050a12) (w 0x2314221843f1496 0x266a1d2c6ed0dea 0xafc161825303b2 0xf4437782570a12)) (q (w 0x292e1e483a50de2 0x1b320cdc0310335 0x292e15982b51496 0x502527c3130931) (w 0xf040748405143a 0x8541ba830b0fb6 0x110c21f82c3042e 0x1bbc3788257118a))) (q (q (w 0x292c37f8a4907be 0xad41e486cd0cbe 0x98c0fd44058566 0x8541ba4a4b8586) (w 0x1c6c49f4a51842e 0x50249fca090e82 0x294e1e4843f080e 0x295632d83d30b45)) (q (w 0x295e0b581e11095 0x45c136885d0312 0x2954073897d0172 0xdd410b82c3050a) (w 0x294c040807f00fa 0x2e61e488c50886 0x24fc05c8a510581 0x10fc4628443080a)))) (q (q (q (w 0x6e452540b98792 0x101c0fb81408373 0x9fc15f824504ce 0x292e142850a927f) (w 0x34355801114a9 0xb0c0ec893f13c6 0xca528c2e5057e 0xce04080ed030e)) (q (w 0x6e2529c12112f9 0x1fc00681430422 0x6e452a87ea8373 0x294413f803314a6) (w 0xc2c18a8a091496 0x10fc05c82e50626 0xce20283c90886 0x4405cc15b1399))) (q (q (w 0x7644f1816f001a 0x142415f82c304a6 0x222a528c285109a 0x199a52cc751079e) (w 0x1d6a52dc3cf07a6 0x296e52d867307a2 0x199252eca090e95 0x282452fc73d07be)) (q (w 0xcc5288a5b14ba 0x281a019c4050792 0x2f411b4a0781ce 0xbcc23540bd8492) (w 0x29462fd89d688d7 0x297617182e706e9 0x2986090812302b5 0x296e52d8a5f0e95)))))) (q (q (q (q (q (w 0x2f61e180bd04d1 0x102a52fc8270fd5 0x2422192c41b064a 0x19b2187c3c1061e) (w 0x1d62531c75507a2 0x279a532c67107a2 0x14c0fe4a6783c2 0x7f40c4884a80a7)) (q (w 0x1f6a534c1d303c2 0x1b941e986d501e2 0x110c17683131496 0x1b4c1e48563118a) (w 0x3c405e4a6b8db6 0x1b9436a892f1266 0x29ac36b83df07a2 0xf2420280330cba))) (q (q (w 0x1b0a019c2b50a3e 0xafc16181d904a2 0xf2436680e1148a 0x29642e940bd926e) (w 0x91c057816f0d56 0x3845048a4504d2 0x24dc16182110792 0x2914284839c815f)) (q (w 0x1bc44cd825104a6 0x84415f83c9015e 0xad405e89370586 0xf2057c0330566) (w 0x126c10a80bd862a 0x27cc221843f0586 0xc542214405926e 0x158c462884105da)))) (q (q (q (w 0x101436986db0d9a 0xad428f83c9015e 0x802019c0330566 0x23c43f8405380a6) (w 0x442d440af85c2 0xa243b189e9001a 0xb2417885ba8ba7 0x8644cd45bb88a6)) (q (w 0x24be45384428da7 0x27a645f8a33043d 0x17a2522c0c7021d 0x10ac3778a5987ce) (w 0x29ae1df86f50dda 0x29b606d80df0d39 0x12da226c2d70899 0x3c44e044b788ba))) (q (q (w 0x29b60708a6c9383 0x226a29ec5270a79 0x149c44e489b8a4a 0x29c606f895294df) (w 0x188a218c4270861 0xefc086462385ca 0x23ee29788fa821b 0x183a2f0c0050bc1)) (q (w 0x213424a460f8a5e 0x16ee17985ba892b 0x27248bc52b122d 0x1494472409d8006) (w 0x122e297848a91cb 0x256a452c52b1149 0x14bc422495b88aa 0x214e2298852908b))))) (q (q (q (q (w 0xcc217cc52905f1 0x54c0be433188aa 0x1206229848082fb 0x25fa4aec52b12b9) (w 0x14bc2ff497f856a 0x10c629484308bff 0x27723f4c4270fd1 0x10a447d49dd8852)) (q (w 0xc26295830891f7 0x18da245c4290915 0x149c3e446378a52 0xd6c038834c8f93) (w 0x25c2213c42705e6 0x33c4174971804e 0xd342d785bf076a 0x92c4f345af8a42))) (q (q (w 0xb0c160893710b2 0xad4366821714e7 0x29d627a82b30dea 0x1c0444d841512b5) (w 0x25142624a778cfa 0x29e628f820503ee 0xfdc4ca844d123d 0x12e453c82c3074a)) (q (w 0xbbc1d580130bea 0x28742d782f30dee 0xad4366803300d2 0x11342374a7b8566) (w 0x29ec37d848d14fb 0x16bc17782f30dee 0x1b3450e80690066 0xe9253dc2b3056a)))) (q (q (q (w 0x1b3453d86ef07d2 0x29ca53dc2b3056a 0x1bdc53a86fb14f2 0x1bbc2d782ef05e6) (w 0xcc53d86ff1376 0x287403485f50dea 0x16be15982b50d9a 0x19f449b891d057d)) (q (w 0x10e40a6814b0cbe 0x20401985210a3e 0xad4366807d0c82 0x16bc378491d8566) (w 0x16be2e282b3123a 0x1bac14f82ad14ed 0x3ca539c2390d36 0xb0c1008937005a))) (q (q (w 0x85c53ac2c304ae 0x29de0a181410166 0x50c0a080b314e9 0x120c2428a7294eb) (w 0xafc12985070dfe 0xbc2394a7388ee 0x1bdc12b80f30316 0x24dc14486ff08f2)) (q (w 0x130c4f5847714e6 0x29d41028211098a 0x2cc37e8a770df6 0x1b3428f81430282) (w 0x18842fa82b3056a 0x27e4366402f8b5e 0x289a2d7c2b3056a 0x94c33e87010b9a))))))) (q (q (q (q (q (q (w 0x147c14f82b9135e 0x8e4379869b0dd6 0x81432f821113d6 0x85432085210066) (w 0xad436682170df6 0xcc438045cd8566 0x1bfc241848509fe 0x173415f826f0512)) (q (w 0x17ec3d384c508ee 0x1f3c42285cb0b92 0x27ac2d7865f029a 0x85c10886410df6) (w 0x148428f8205042a 0x1bac15a86cd0066 0x1b3453a82b30d36 0x1be22e6c2b3056a))) (q (q (w 0x1c0437d8637094e 0x26bc0f0867d1482 0x53417986f713d6 0x95c125865f0dde) (w 0xd3416182c1126e 0x1a4366807d0c82 0xad401788310a42 0x1f3e15986f10b9a)) (q (w 0x68402081cf10d5 0x5340448087006a 0x197c26184c50472 0x8442d786fb13d6) (w 0x17ec3e78205042e 0x19042e885cb0a96 0x1f448e834b0146 0x1bc42e68069143a)))) (q (q (q (w 0xad436685210a3e 0xacc379869b0dd6 0x28a2020c02f1062 0x2c15680c5022e) (w 0x22450a8086818b 0x1bdc53c86010a96 0x3a437782f305ea 0x814379869b0dd6)) (q (w 0x27ac11c82170df6 0x19040a380a30422 0xacc15a86cd042a 0x20c4290834d05de) (w 0x19f4464882f005e 0x85410889eb018a 0x1a415982b50d9a 0x237c15f41a19192))) (q (q (w 0xb44d241cf8512 0x173607989cb0b5f 0x68450e81430756 0xacc15a86cd0cbe) (w 0x1f3c4f686ee8f9f 0x68450e81410286 0xacc15a86cd0cbe 0x41c06d89ee8343)) (q (w 0xafc1fc803d04a2 0x68449b840513e6 0x1b3410a821113d6 0x68602082b3056a) (w 0x106c14688a90749 0x1bd405980b70816 0x4c49b82c10496 0x1a41a5831d143a))))) (q (q (q (q (w 0x29d401788310a42 0x1b340d082c30082 0x287441782b3056a 0xad436681a114ea) (w 0x111c234402f8566 0x85410b89b28083 0x1b340178a750343 0x13321d2c2b3056a)) (q (w 0x1bec160888d14ce 0x1f40d0864106ba 0x1bd40178351074a 0xbe15982b50d9a) (w 0x116c0f089e70d85 0x22340d0c4cf099a 0xace1a882b50582 0xe96290851f0c2d))) (q (q (w 0x18ea202c35b0cad 0x9fc4f344cf86b6 0x1f3e45489328c2f 0x110a422c2e110c5) (w 0x39c47048639152 0x2386122826890d7 0x9bc14285010dc9 0x129431b86e6923b)) (q (w 0x27b613f86c29367 0x27be28084770995 0x27b24fcc5c90f4e 0x285616182c1055e) (w 0x1b9421c89b313f1 0x9bc49b8285141a 0xbc01985210a3e 0xace15a867b0566)))) (q (q (q (w 0x26ce22d845d0995 0x125c4fcc2850585 0x7f426589850312 0x279c01781d303c2) (w 0x1df24c2c9b3111a 0x26141604a0d85e6 0x285415982c2930b 0xace15a8985005e)) (q (w 0x684463836b1281 0x223449b8257050a 0xad428f82c30582 0x1b5a0d0c985005e) (w 0xad44c281a10566 0xace013826a8343 0x267a422c845092d 0x25f24c2c5210a3e))) (q (q (w 0x62424a499f822e 0x289e4fc802e942b 0x28a6006816f02b5 0x12624a4c0571291) (w 0x114224cc471058a 0x288c50386170102 0x185e0298201005e 0x99c4ce82450575)) (q (w 0xed230bc02f0c2e 0x147c1798479134e 0x103449349a78a42 0x29064358010924f) (w 0x299e3be84790f21 0x29ce073833312f9 0x1fc53ac1190281 0x168c3d5865a94ef)))))) (q (q (q (q (q (w 0x1444d1859f0b2e 0x29e6290813f0286 0xb7c1ba84010885 0x1abc0ad88c705b6) (w 0x4fc0a1805100fa 0x24dc12b882f14f2 0x289c0c3818904de 0x185c16182630342)) (q (w 0x1f40a14617805e 0xa9427182f8905f 0x254253cc0330a42 0x254617182e70732) (w 0x185c15a81a10219 0x234420689a08343 0x95c14f88c71282 0x68416182c1126e))) (q (q (w 0x185c37280330a3e 0x185c37382b5144e 0x2220d0c913056a 0x432037c03500de) (w 0x185e21684b9056a 0xa3c29b847f093d 0x207428d87d70612 0x14f42fa85f70bce)) (q (w 0x684102851f094e 0xd7415a86d90d2e 0x103437284610dbe 0x95c463894111a2) (w 0x147c0178285126e 0x1b9424286e7056a 0x86415f863f050a 0xbc0d081c103b2)))) (q (q (q (w 0xa3e15a86170dae 0x1134237830d0bd1 0x11042f08849001e 0x17ec26183510886) (w 0x1b7c2538a6f0c52 0x147c36d81a1040a 0x1b9c15f829f14e6 0xc3615a802f13da)) (q (w 0x23444a082dd13d1 0xa3c186840d0882 0x147c30b86d70ac6 0x11dc15a86db0342) (w 0x231c45f81dc851f 0x173c4a180e1001e 0x94c122850704d2 0x1b6c28f8563057e))) (q (q (w 0x1b0c01789ed08ee 0x68414786e10436 0x29e4371447f856a 0xab4283867b0dca) (w 0x11dc15f883704a6 0xbc4f6821d0c7e 0xa3c370821b0d86 0xad423f86d70342)) (q (w 0x11fe026809c851f 0xc3618688c3062e 0x684314c975057d 0x147c48e4697856a) (w 0x1b6615a802f0066 0x185e15a86170dc1 0x1b9436fc48d0a0d 0xbe427086e314f2))))) (q (q (q (q (w 0x18fc0198521054a 0x19ec36b8617043a 0x12e441b82b50342 0xad40d086d70c2e) (w 0x3842e7890c85f3 0x3c4f484410886 0xafc12282691286 0x147c2b181a1005e)) (q (w 0xbe434b81690db6 0xc3410f45cf856a 0x110420685cf0dc2 0x38400789e90886) (w 0xafc12282691286 0x1a5c0b482f90ac6 0xad436d81a10a3e 0x294437042f9805e))) (q (q (w 0x86410d86190c7e 0x147c17c89ed0db2 0xa3c01781a1040a 0x26b431442f9856a) (w 0xc3615a82f90342 0x86430c8a510c7d 0x1b8418689ed0db2 0x684102802f0a3e)) (q (w 0x1b0a147c2b5051e 0xa3c10d89ed135a 0xad40d0802f05f2 0xbe61228918851f) (w 0x1b0c147830d857e 0xbc0d0821b13da 0x9fc1864563856a 0xbc0d0828f0c52)))) (q (q (q (w 0x294430c430d856a 0x86423c863f0db2 0xc3414289ed0dca 0x684102802f0a3e) (w 0x158c370828f0dba 0x3b4402428f856a 0xad64ce8191000a 0xc364e6818702b5)) (q (w 0x50c46480ed0029 0x268c0fb8a068ac7 0x684017835d0ac6 0xa3c0d08215051e) (w 0x6e41ae864a8ac7 0xd440178441127e 0x6841478563042a 0xa3c0d0821513b6))) (q (q (w 0x9fc13241b986b2 0x141c12482688ac7 0x185e152889a8b9f 0x18a63bc84790f19) (w 0x278c00680111389 0x165a31fc21102de 0x8444f1800d0022 0xcc28f87c28cf7)) (q (w 0x1a5e0dc81a1040a 0x1b0e3af827f0cf5 0x1c00680110b45 0x9fc14286d78ede) (w 0x281423a46d98422 0x68436c802e8db7 0x39c19946dd851e 0x14004830c8667)))))))) (q (q (q (q (q (q (q (w 0x1b9603f898c8dc3 0x242d146e7851e 0x1f0e3b78a41061a 0x103420984410d5d) (w 0xdd440e82a514de 0x1fe42d4853d0bee 0x8540dc84b9040a 0x26b42d082dd05b6)) (q (w 0x2904186800902de 0x1b7437387c3109a 0xbc0d0828f0422 0x1fac4e088288bef) (w 0x21a400646dd8012 0xa3c03f81428dcf 0x11c422c89648f87 0x11e4361818904da))) (q (q (w 0xbc137869708ee 0x68414782110bee 0x7dc199814484db 0x5bc136826b061a) (w 0x6841478211005e 0x9ac0fb814284db 0xbc3e1826d04fe 0x17d2136c28f0342)) (q (w 0x9b406782f30ac2 0x165a186c0330a42 0x39c1868333931a 0x6840c481f701da) (w 0xc36136802f051e 0xc3426284790665 0x17dc0dc82050a3e 0x6240fb80ed01ce)))) (q (q (q (w 0x9b4017828f0342 0xc344c687ea861b 0x3c407680e703ee 0x684147802f04da) (w 0x1d24271874c861b 0x158643482668667 0xbc2fb869704de 0x118c3af47c3861a)) (q (w 0x14843e189650d56 0x9b407880cf0066 0x17d4407828f0422 0x6e40d08205098a) (w 0x1a5c13782670a3e 0xce186802f0bee 0xcc0dcc44d0931 0xc342fb84f50972))) (q (q (w 0x8443af86e68067 0xc340d086c304ce 0x9b407380ed0b2e 0xcc23c802f051e) (w 0x13d418681b90bee 0x1b6a019c4b90bee 0x16f414741b9889a 0x4411a856284db)) (q (w 0x7dc2cf80e7046b 0xbc13681410102 0xa3c10b87670422 0x167a136c0330342) (w 0x2040fb813b046a 0x8d610b87670422 0x8d42cf80e70285 0xa3c019821704da))))) (q (q (q (q (w 0x9fc370802f0342 0x1d9c01782350c7e 0xcc0d0828f042e 0xbe136812304da) (w 0xce1ef84130f51 0x13120d0c47913ad 0x138c3b94235924e 0x2782136c76f0ed6)) (q (w 0x442d187f909c6 0xa3e1368007001a 0x1c006801102c1 0x440ad430d88b2) (w 0x1e2c271878688c7 0x17de27186fe8ac7 0x13f234bca490ddd 0x147c40546c388f2))) (q (q (w 0x14cc29e46e18a42 0x147c439453394de 0x148428f89008dcf 0xace01482b28f53) (w 0x27fa25ac4b50999 0x62413347c3908a 0x20161e989168faf 0x202e292862d1135)) (q (w 0x11b241bc9991495 0x8ac12e484585e6 0x141c144830c9093 0x13cc1cd890e90d3) (w 0xbc330439b932e 0x19a445383c089e7 0xc2c20186650cc6 0x19a420d841905da)))) (q (q (q (w 0x21ce2158663077e 0x21cc480c443077d 0xefc334841b114e 0x21ce21586650cc6) (w 0x160e1d580ef0b05 0x19a400680110cb5 0x16a2486c669000e 0x1d8c008800d000e)) (q (w 0x44003815c921f 0x6401786ce923b 0x24fe24683528d9f 0x181626d860503d9) (w 0x250e01782b70dd1 0x7f24bac9b313cd 0x14fa4cbc171034a 0x6bc37c453f82f6))) (q (q (w 0x1c35749998dd2 0x18e24d0c00d0022 0x19a4d1c14b0292 0x19e09c8133009a) (w 0x228a4e2c52d0f6d 0x240cd48a3805e 0x3400a419b8006 0x26863a889a093c7)) (q (w 0x3400880070b2d 0x444f049ed8ebe 0x225644a852293c3 0x18ca502c0a709bd) (w 0x1632513c02f0a4e 0x9c09f458d805e 0x13f423288a29493 0x151429186110b12)))))) (q (q (q (q (q (w 0x15f43064465805e 0x8ce11f823309da 0xf211fc4e702c5 0x1412049c3150126) (w 0x1dd222fc45f08b6 0x1f4c37c84ed82f6 0x129c51d457d83e2 0x29e610a82c094a3)) (q (w 0x187253dc2190581 0x13f253fc52706ba 0x103c2cc47bf8f7e 0x50408c87ea9503) (w 0x104420785a49507 0x23fe1ed88fe950b 0x247a540c4111501 0x612543c46f0616))) (q (q (w 0x6160f681ef003a 0x2a2613b82730a71 0x130626084f90a2d 0x26da27cc1171049) (w 0x10da412c7490666 0x502289c4c30a26 0x22cc17f49b780fa 0x127a162c2c508ea)) (q (w 0x182426d42ff8bd6 0x2a2e08c88c28c13 0xe92546c5b70151 0xbc2a243a58292) (w 0x2a461ac87b6951f 0x2a4e25382ff144d 0x2a5621f84231465 0x1640434a978886)))) (q (q (q (w 0x21e06d813c80b3 0x1a14209835b0f69 0x1fc4fb87ea827b 0x5c41304a998102) (w 0xabc3554a9b819e 0x2a7e4d482c1153b 0x2a72550c17103f9 0x2172551c2c1111a)) (q (w 0xb0454f82c30bfa 0x26a410886aa954b 0x1fbc2894a9f953e 0x289c3e583630bf6) (w 0x149c01783bf0e7a 0x2a761568a9c8a27 0x217412d81d31541 0x2a8616082c304de))) (q (q (w 0x1cf41b184130f69 0x2a640a04aa7877e 0x2712555c1111553 0x1cf41df874b14b6) (w 0x2ab62fd8a26938b 0x2aa2553c527154d 0x20362c689f3101a 0x2714554c2891359)) (q (w 0x1cf455383630d0a 0x31450088f8938b 0x2032557c6ab0e36 0x26a43428aab054a) (w 0x29743e0480d8a4e 0x1034220843f0816 0x4fc29980b714bb 0x1d04500812106ba))))) (q (q (q (q (w 0x2aae32387470e36 0x2aac0a188c90b99 0x2abc34282a50e8a 0x1d24115880d138a) (w 0x8443a386470d56 0xbc1028217042a 0x2a922e6c7070dde 0x2974537480d9532)) (q (w 0x2a9c09f8745016e 0x191c3f587470222 0x20403f87df0532 0x1fdc40e82a700fa) (w 0x74c0f085fd10b2 0x2a8434282b10b02 0x1d24406822b1546 0xb04161888d053e))) (q (q (w 0x1bbc01787410b9a 0x27dc50045cd8e0e 0x15c4da49c58e36 0x44406787eb105a) (w 0x27140a081431192 0x26a434282a513e6 0x51c5578684905b 0x191a4dac6470cca)) (q (w 0xac40a385fd00fa 0x20343328aa30d0a 0x8ac41689b4901b 0x85410886ab0e92) (w 0x20b62e687070dde 0x20b4160888d1019 0x9443d45cd8b9a 0x92c128810b020e)))) (q (q (q (w 0x203652d87b2804b 0x2842277c38d09dd 0x25541b744938926 0x20361df880c905b) (w 0x28ca2eec02f0bb9 0x26d621f844107ea 0x1b0a4e2c22b0b19 0xa2415f4a118a56)) (q (w 0x17362e6874c94bb 0x120254cca5d0d55 0xcfc1764aa18956 0x28ea19fc4cd109e) (w 0xc6c268444b8896 0x7ae43381ea8637 0x96e13b817304b5 0x6b40bc81731175))) (q (q (w 0x5e406c484f834e 0x9bc2a681ed0f9a 0xb0415f8537040a 0x88c14b829f0546) (w 0x148c2bc89030fee 0x6bc3a240d9805e 0x1aa439f80a701b2 0xefc291858904b6)) (q (w 0xbc115873d0a52 0x1574232844881b3 0xa8415f853704de 0x17740d781a7053e) (w 0x96c2c980d90f62 0x1624308882509ba 0x148c2a287f710de 0x1d24199822b1206))))))) (q (q (q (q (q (q (w 0xbc354873f0e96 0x1c1c2e686d50dde 0x1d3439e8529077e 0x86c54e8a9881b3) (w 0x21a41a941a79546 0x1d1c41c87df0436 0x146c53784e1094a 0x225a111c7430a32)) (q (w 0x1d1412dc02f035e 0x1cf429487490456 0x5342894465877e 0x1aac33282190c8e) (w 0x1d1c10282890516 0x1a140d382c1057e 0x364232829f054a 0x1b5437787070e7a))) (q (q (w 0x201a06cc74d0b9a 0x8140a182c3019e 0x11960f981ed00d2 0xa440a0806903d5) (w 0x7ae01781110526 0x33c148c11b027d 0xa4e2b987f504be 0xa6a289c8a90fe1)) (q (w 0x16040a087f70222 0xbc0f9846500d2 0x83429e4465835e 0xd941b387470c8e) (w 0x10fc22088a906a2 0x17ec3108223081a 0x1c6c3a085910b16 0x109445442238daa)))) (q (q (q (w 0x982212c4410886 0x1fdc3fa85dd12c2 0x21522a6c5710ae6 0xf2445f84ff07ea) (w 0x129c21f84410e8e 0x188444d8517081a 0xa5c2c7858b0f4e 0xbc38d8741035e)) (q (w 0x1d243a285250456 0x1d2c199874d0dde 0x162e03488f88ae7 0xbc0bd829303e2) (w 0x121445f87468527 0x10fc22185390846 0x6bc22483c90bae 0xa7441284ff09fa))) (q (q (w 0x15fc3fb886f0c22 0x1cfc45181eb0b02 0xbc38d86a90e82 0xa4c15082a30456) (w 0xa9434282c1040a 0x1494199829f1276 0x1ec20f5c74d0e92 0x11240d787cd12c2)) (q (w 0x8ac01786bf104a 0xa763a685250e92 0x6bc3e9861f1055 0x216c2c284491006) (w 0xa7414880cf04ba 0x7ac0b985390bae 0xb0434282050526 0xa9415182a11276))))) (q (q (q (q (w 0x1d2c1998573053e 0x1d3401786a90e7e 0x7ae37787490456 0xa4e115802f0a99) (w 0xa4e14984650e89 0x1b54377874902f6 0xa5a14ec5cd0e0e 0xbc3a281af0446)) (q (w 0x1bbc3a4822b0e9a 0x1b5406c81eb053a 0x11c2111c7070b9a 0x88c2938839089a) (w 0xa743a1829302e2 0x7ac37787490e9a 0x173406c87070daa 0x1d142c587c88447))) (q (q (w 0x69c212874706a2 0xa941608685040a 0x3640f58223053e 0xbc38d87410e9a) (w 0x3662e686d50e0e 0x112426d84ef09bd 0x14dc29c855d0c1a 0x112427284da834f)) (q (w 0x7c20f5c5d502c6 0xdc42204223840a 0xa761cf833e8527 0xa5a19fc21b0e8d) (w 0x28d405a439f835e 0x6244e1826700a6 0x13be2238a9288cb 0x14de24a82491249)))) (q (q (q (w 0x99a2a6c5f10965 0x245a2aec2450496 0x7fa2b9c80b145e 0x22a421f457f80fa) (w 0x10921b3c44106ce 0x1f82212c423117e 0x94132458186da 0x85c48c4025848a)) (q (w 0x7ba132c285091a 0x75409b45cd80e2 0x177647d87888baf 0x17c616482cd076d) (w 0x1f7a306c2f3111d 0x195230fc1e103b2 0x1aa640d8435079e 0x1afe34984cf1299))) (q (q (w 0x104c3c884051299 0x1942354c6a90d7e 0x1b8235fc35b06b2 0x1422118c4130462) (w 0x149c3ab46d59306 0x5bc006891c8dc3 0x5ec17987bc8ddf 0x201e3b589e08e7f)) (q (w 0x99a40dc0710ca5 0x99e003800d02b6 0x1fce0bd87f313a9 0x209616b82d108dd) (w 0x20ae003801113c5 0x107e20f80c90261 0x1e0a133c96504cd 0x214c2624839910a)))))) (q (q (q (q (q (w 0x216e179891a90ab 0x165a235c17b08d5 0x4c2433c00f0026 0x442cf48698bf2) (w 0x1ffa442c00d000e 0x225e35e87650e5a 0x22622a3c1730a8d 0x4642d4489986a2)) (q (w 0x132c0f089fe923b 0x99e52082669277 0x132a4a6c3790b35 0x744377496183c2) (w 0x260e0bd804083a3 0x4f6323813d0e99 0x109e38784270c85 0x1c3c38986c30e2d))) (q (q (w 0x101448284ce93c3 0x14a43c549e38f6e 0x83432b4a358a5e 0x276c03887c89483) (w 0x25fc2914a938c92 0x5bc1334a99835e 0x87e0b4821e84cf 0x1b3a444c8890e25)) (q (w 0x2a9c32349439286 0x2a8e3a386850e9a 0x2212552c3630f6d 0xbcc3bb48858ece) (w 0x2aae1ef8716954f 0xd6c32a83df0c71 0x191a557c435086e 0x20aa558c665029a)))) (q (q (q (w 0x53431d482b8c96 0x1e424d1c9a30cb2 0x1982559c67507be 0x104c3494aab9556) (w 0x1e2c209868e956b 0x19d41e8874c956f 0x86410e88849573 0x2ad655a87909577)) (q (w 0x267255ec8e5100d 0xccc28c4abf8aba 0x32a199c74d0e96 0x2b060978135074e) (w 0x26f2561c2190575 0x2b1613583c70062 0xaf2561c2af1585 0x28a2563c21b12c2))) (q (q (w 0x28a656182bf055a 0x2af63658abd0dad 0x20da564c11f0815 0x194a2e7c2850b9e) (w 0x23943c34acb86b6 0x6bc3c24acd8f16 0x13bc3c44acf8e32 0x1e343bd87831072)) (q (w 0x297a277c7170f22 0x2392568c243031a 0x88c15e4ad384de 0x2b5622d846e8447) (w 0x1eb2566cacd0f11 0x19543dc8651143e 0x5bc00384628f73 0x151442f4463801a))))) (q (w 0x190a56bc47910bf 0x1c5c38787130f56 0x26a415788848f57 0x440ad8a4295b3) (w 0x340b78965000e 0x24420adc9a9055e 0x56c15f496584a6 0x15b909a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(12,95663820357678),(13,8296332500252484392701897606357010),(16,130868802688602808906743815),(18,57128534202868601499861136),(23,516155),(25,2535600817008393585952042715947033),(32,13208386729564038815782),(39,792727552393306248),(41,96768768655499),(44,203543699298603833271004418297796624095009789440016390),(45,13651113095330943262770),(51,66498447197157976588845200),(55,82209907429036953385967623),(61,6494042137350181625991),(67,86321931640974),(73,114908562792582),(78,7674746338161263214731),(84,111838108835827811588161620),(86,990895282651816076),(87,8892357587951592947865),(90,873796744135131270),(92,7158165463545855164550),(94,114908629901446),(98,815246101091344528),(102,121508115734677),(108,14362787926),(134,131956429144110),(149,1008869545362612320),(150,121508719665298),(158,4340821935999766818880846909915168),(168,80273610948643),(173,1121497474567217305),(174,873792345753075846),(175,96218408771726),(176,124804368777350),(177,14905419600110310195234),(178,873793445264703622),(179,873797843311214726),(183,13087703212),(190,2089335797133173826439968242941962),(192,499769),(193,10847144907794660253702),(194,6126015639875800311292665824362536),(199,8523413684433464967302),(200,126455515504774),(201,126456052375686),(203,7627077366491404415415201427030088),(204,16443408573),(205,118761685573767),(208,111225898316026437949587473),(209,130870057148278909912268808),(211,4125806661722910743014263376384913609589063714),(216,2170465435547780508135207559380998),(218,2028384577127457100133599765872650),(219,2150183021712667094620374800023562),(220,127007955665030),(221,11678351531),(222,11544125578),(223,11678343306),(231,16712007861),(232,125356406612139),(238,132506722107596),(245,549957784193497929607120731413282958934050),(250,103365838463119),(271,1080963428250927248),(273,91280836185372636932784142),(280,1393961290683698279873004532226591023360614417),(281,36272091640008663909163026),(282,111229477015901935061671984),(283,12081062034),(287,1000293334991506301463919132706),(289,100616455241874),(299,14429921343),(300,1504253958830006342),(301,38689574254271261716135983),(306,9187564044322940010673),(307,1026921882392625324),(310,16644874357),(327,136351522848885),(328,1286294),(329,132506252443793),(334,72846193342493847952310448),(339,1035927981665935530),(341,1630361895557636173),(345,101167351849095),(346,1035929081647366318),(354,1040455773099180175),(355,80273610948675),(364,14794739153262386675778),(380,8486353555403318927534),(383,1914089222441812010),(384,126457260597382),(388,114852565094406983399596124),(390,15235186860),(391,8597218685024632193218),(396,8006823787225169404044),(397,72846488431829688402452620),(401,127008090284167),(402,1013425378637856907),(403,13691871370),(408,2535600817311215543840439949131810),(409,114857103412291026710872124),(411,100953275899619970961358928),(415,963867638647095382),(419,284758551601769308144737239054),(425,1044962122311057582),(431,1013428126947156118),(435,9187505493132220842129),(439,8892357587952868163778),(441,8892393616199057277072),(447,1522263958689046546),(448,1522279351851835410),(451,117661972979858),(461,134704604283015),(462,9150404798711757217846),(463,94904624722236330264117295),(466,309517654397539365418002784281),(472,1085495067505197165),(479,1835103),(514,79173159493713),(527,959353042628714636),(528,14429692051),(530,75264524628598619060584605),(531,100953792088667120975953967),(536,12987070831177098764368),(548,194620672491619),(549,896375582583995310105178890287),(550,227),(552,125903880405126),(559,16711983320),(561,125356406571175),(562,8523269561548874842287),(565,13208337187767973240879),(575,7674746339811000459403),(576,2454431560583041301546289728946210),(579,13282160193960348811304),(580,13282196222757367775272),(581,508960090381549630),(583,1085494519091962057),(585,616566985757479882396976824496),(586,1121530463741853880),(587,136355080093896),(588,1117024664487215270),(589,995414277253963912),(601,13429788193594314162220),(602,1085481873164337325),(603,15906611372),(608,63145794043468081231188187460934246448),(615,702640713217220636),(620,13651113095330943262802),(630,1035886192102858791),(631,9150666050926021640286),(632,1121515068766748853),(633,10201063448),(636,10537345171),(646,125909182128248),(648,16174743697),(649,75264524628598617919791298),(657,237503102304318),(664,14351864145614343323654),(665,37783101309053563100954672),(666,14942159955973048975366),(667,9187559539077065146547),(668,15089887040847405711394),(669,14161199246),(670,13577366650333239574576),(671,257522660594037598166517669910),(672,2810167),(673,3547451),(674,227057741840446),(675,152463948567078497995445275019153089290274),(677,3547409),(678,2515296122368525333366585419956258),(680,3514649),(681,3547417),(684,14647165183078376472610),(685,8892357587952868188354),(686,103916131229862),(687,3186983),(688,101167352160422),(689,131949516464240),(691,8560329705974532849858),(692,3219795),(693,14647165200672710262850),(694,9187505488183881703623),(695,3383599),(697,37387072982267767983313518090697293884),(698,166584602312766),(700,3547439),(701,96218408689806),(702,747785303677891625662605025294),(703,96768768688273),(704,123708548259985),(705,968357492902936600),(708,3547447),(709,1286159),(710,4722789854223926706202),(713,13872496542762679066649),(714,16711549081),(715,1035908187906162790),(716,14942313105852063088706),(717,2028448957264014187361744988487686),(718,80273610948722),(719,1080944184179867760),(720,702641815480746012),(721,1116972981198831736),(722,15052993570294320398402),(723,136904768422005),(724,80273610948714),(725,1121523865866707160),(726,3023183),(727,788212957448323207),(728,3481935),(729,3514703),(730,1013422628717961364),(731,3187027),(732,94905289007684416478355482),(733,36271648796553706417479720),(734,11745312907),(735,3449175),(736,3514711),(737,74962293182703809416757448),(742,11142112670088899674129),(743,136904768413846),(745,136901614207082),(747,66497856833793073716871316),(748,3383655),(749,3449191),(750,106394622792077815088644128),(752,15503646855),(755,3383659),(756,8412728729038313029826),(757,3481963),(760,1540282755446235158),(761,15101198429),(763,9150404784419448447030),(764,1026942225639678146),(765,3481969),(766,103915594293390),(767,13577312604388663763017),(769,3383667),(770,2353044269853599608671035514503206),(771,3449203),(772,1589834447854518322),(774,13208332681419566800943),(775,13577366650333239771233),(778,309521584070553927758970847288),(779,114852565094406981989916701),(782,316950433158366405036788400176),(783,1121528813870096557),(785,136905372664009),(786,38689094494810157191872538),(788,1117019159076413545),(789,255044967790932796163932430350),(790,209465555796030),(791,38690238436163497690366014),(792,230906032537662),(793,233105055793214),(794,136904768684185),(795,309517654397566396361548759069),(798,15101263953),(799,1026919682966675598),(813,684627416971264024),(828,120956816359563),(829,8486529193589360418918),(843,9150548930945954291766),(844,1121521666038046921),(846,819735405792378934),(848,80273610948666),(849,11812577437),(850,37783101309060161110409278),(851,8117522241875204046988),(852,7140022245898293741623633509015584),(853,117659825176662),(855,1008886590141939808),(857,123708816728209),(859,13614273655877214765116),(861,309520072839564486373655674928),(863,131951059804241),(865,113643749955257346237980728),(867,132506655072457),(869,12081004668),(871,11677712430),(872,114852675792881974466011165),(873,819754100107386934),(874,1121517817747185848),(875,136351522848888),(876,833266548257185912),(877,1040455773099180166),(878,878302542450212950),(879,1121530463808970936),(880,1080987064529297504),(882,1433739),(883,299616552599050415966396022834),(887,125356406571179),(927,2596433187819015579085187444039727),(969,8264925050529462878257),(970,12322934004627232448586),(971,196819561537603),(972,196819561537571),(973,14020520861914041778236),(974,136904298651801),(975,2941231),(976,9150621011627119288416),(977,9150621011629736509529),(978,9150666047626010296409),(979,3449209),(980,106389936675052950703570969),(981,5030631862443018974706120589246489),(982,13872496542763753201752),(983,38386042693122816755359914631568482326),(984,38689094494809606832078874),(985,38690090862203211029659704),(986,38689205319407381120532512),(987,38689205319405182097276960),(988,7626800101776548955743851886813200),(989,3481959),(990,316947410622438425180156444710),(991,38690090862208708990451768),(992,1026940026280878283),(993,9150670558377698263212),(994,202868486029374),(995,91277699689437103546294314),(996,2535581007247054731934273276076046),(997,235304079048766),(998,38689094494807957900247062),(999,75264635309063060177043639),(1000,1040450275608043655),(1001,91277847263391892245962766),(1002,118209782169742),(1003,1040432681274720431),(1004,13577348635934796931113),(1005,118211527385238),(1006,309521583996834513706558095408),(1007,1121528814205984944),(1008,123709018415257),(1009,921139219441970303187357958226),(1010,14429659278),(1011,14429667481),(1012,12618009843415447429145),(1013,963850593868234838),(1014,85221950144570),(1015,3514721),(1016,132506252411081),(1017,2089320948200596040081642684276750),(1018,3449143),(1019,3416379),(1020,80273610948732),(1021,103915929870492),(1022,12349505692),(1023,2028448957264014187371642338213922),(1024,1040432131049119914),(1025,3481903),(1026,299616552525258933874517852185),(1027,12081004658),(1028,64080595611984007657504902),(1029,37783396492988639789695036),(1030,5030592243526353851610422219096120),(1031,3383639),(1032,316943783365179566349508534286),(1033,100615582810248),(1034,2810191),(1035,792729753295634571),(1036,12617900205),(1037,79172487995407),(1038,3416445),(1039,8523422686684984516783),(1040,98967925784622),(1041,14315123807345938333762),(1042,15571148995),(1043,7932924192900087103622),(1044,14430003350),(1045,98967590404112),(1046,9187564041576979857602),(1047,11745280145),(1048,3383631),(1049,2892111),(1050,69521536631065378811347138),(1051,1121523862913605812),(1052,136351119769643),(1053,16644833409),(1054,16174776493),(1055,131951596937240),(1056,123707340300424),(1057,15503745190),(1058,1612345298024849446),(1059,13208413754460270542886),(1060,93695994050526330485137430),(1061,9150670557827942875312),(1062,16711983288),(1063,2028404386284037923464322595741730),(1064,15680308985534809243696),(1065,2535600816102142132265419658395682),(1066,4103511361873140064044612982703355929691553826),(1067,127000640020519),(1068,1116994424628682904),(1069,13208413754460270772311),(1070,103916265373852),(1071,38690090808160015501213752),(1072,846763051541749900),(1073,9187505493131415617730),(1074,13909421561056567590972),(1075,126456924520550),(1076,564566249851460306447029665932),(1077,101167352160403),(1078,10335928343),(1079,3416435),(1080,13688060629973029552184),(1081,121506236194840),(1082,2596448045819016551326959614181398),(1083,91277847263391892178780174),(1084,55617118538808251510825103),(1085,119306676412550),(1086,13651153631026661179442),(1087,123155705282656),(1088,11879669898),(1089,3416427),(1090,131953476337776),(1091,8486326528305781686415),(1092,1080943079298834479),(1093,15369437304),(1094,1482928),(1095,13208332681418425950255),(1096,3121467),(1097,1666466560019808306),(1098,38689094494803559316799526),(1099,594245071879327059109264850984),(1100,931003753817068189356342779960),(1101,14020088512500852293692),(1102,114852675792884724251983932),(1103,8265109701964690702432),(1104,15101264085),(1105,11437499272096421175334),(1106,113652604392412726822567977),(1107,8412728726839155589314),(1108,9187505493132019597506),(1109,123709823754443),(1110,1121523865866666196),(1111,1026944424931295426),(1112,113643749955257344492765209),(1113,127008760782983),(1114,136903694680169),(1115,75264635363109006095352008),(1116,131953543463056),(1117,16616688732438838669006218255830958086),(1118,1116996073896181912),(1119,8892357587952331268290),(1120,136904768684244),(1121,10335953035),(1122,15101264077),(1123,1117016417008984216),(1124,1204366),(1125,15369683039),(1126,963850593868234847),(1127,1507501),(1128,15101296841),(1129,14362894431),(1130,14362165343),(1131,117657408626704),(1132,117659421892654),(1133,131955757547615),(1134,119311374540934),(1135,1121523863249158325),(1136,851281496925184150),(1137,118761685704775),(1138,37783396492988639521259576),(1139,38689205319407381657403424),(1140,693282995252667918627511648273),(1141,1121520016703504534),(1142,13356005721448725102666),(1143,1121528813870252208),(1144,8412728726838417309849),(1145,1085495068847743184),(1146,7674746351355872551052),(1147,8412728729037172129949),(1148,1286286),(1149,1585329197751697440),(1150,1657386792527921249),(1151,106390195037559124553965600),(1152,14497218655),(1153,228707009282110),(1154,316950432568012044583183843357),(1155,15200693646216236204092),(1156,8486475169637500256450),(1157,316949223531480426020239458329),(1158,98967590469656),(1159,12081004650),(1160,16711647415),(1161,1441849),(1162,118211594469465),(1163,36574286196931022201487422),(1164,1035929081647349934),(1165,13208413754460270772294),(1166,707150363447312490),(1167,8560329705974331408578),(1168,74962256293719262832951494),(1169,1121530463808970968),(1170,9187559539077065146548),(1171,15100256337),(1172,15101239504),(1173,118209782177926),(1174,1228939),(1175,8412728725739174199490),(1176,16711647385),(1177,136905573990583),(1178,131957033582792),(1179,12416393279),(1180,499761),(1181,132506721951920),(1182,466993),(1183,9187564043226314096814),(1184,8301953677456122576942),(1185,100067235840063),(1186,127006881923177),(1187,15906242733),(1188,7158129430351393734795),(1189,1666466560019808338),(1190,156546505898354161178027518096747805097990),(1191,13318846477486608433158),(1192,8855450584058294853776),(1193,10067517575),(1194,136904298954965),(1195,12617965721),(1196,188431),(1197,2535581007851665260734022372622370),(1198,15200662114420969373776),(1199,131953744789648),(1200,1085495066230128813),(1201,900817241850847366),(1202,136905640829109),(1203,66498742345067553988214924),(1204,74962256293719262833090758),(1205,95667579125894),(1206,6826119561673062875270),(1207,1080964527561056400),(1208,118211594018951),(1209,118211594076295),(1210,1085466478055383212),(1211,15200693644017212915800),(1212,2596428235151942711924780267995153),(1213,118761685926041),(1214,12282183827),(1215,1072111691360620170398830813226),(1216,16174776465),(1217,108203104088588605979025455),(1218,309520072249178594676352221213),(1219,13208337187768711651403),(1220,136904030486712),(1221,1121528813870399686),(1222,1163403),(1223,1187979),(1224,100067437764751),(1225,12617973809),(1226,131957033476281),(1227,96768767647783),(1228,100059182391339),(1229,100067639132214),(1230,101167352152230),(1231,12282208403),(1232,123157383315552),(1233,702645114417979425),(1234,96218408665226),(1235,299615645461891783584133873686),(1236,12147990681),(1237,11611119761),(1238,12349513885),(1239,103916063924278),(1240,66498447057536491931697290),(1241,16175112368),(1242,8412728728487013326993),(1243,11745312913),(1244,15975159617400802197518),(1245,1761427),(1246,1035946125889290374),(1247,1035946121862733958),(1248,100615448510550),(1249,1040432681274695830),(1250,38689869402176441069002778),(1251,1008859097048932395),(1252,14429569159),(1253,963870386017198219),(1254,873799495061913738),(1255,8486511180284925698087),(1256,1121528813870399654),(1257,114852675792886373922201660),(1258,12322888963682485272590),(1259,13577380161131920097297),(1260,38689094494803009225408526),(1261,1008885488952279121),(1262,1504264404458881038),(1263,97318524043280),(1264,931005871798895127404382470200),(1265,386280818309348156135268925472),(1266,12081004602),(1267,1026919682899566764),(1268,564568667813847574484555776172),(1269,100067639132223),(1270,126455918198886),(1271,931003756030893654834108104760),(1272,11745280135),(1273,11745304711),(1274,968374534997680271),(1275,1253523),(1276,16711606448),(1277,309521584107519482296520900664),(1278,2535600817008984079946625629782072),(1279,132506721845420),(1280,873797845257437327),(1281,12282183833),(1282,13651108582381641228307),(1283,12282282131),(1284,1761463),(1285,14429905038),(1286,126452159406151),(1287,702645111263543329),(1288,13872496542763753201720),(1289,9150287705671201398812),(1290,75264635363083714307678375),(1291,68727597867114),(1292,14429905030),(1293,851279296156811322),(1294,819751349247926335),(1295,79172958330896),(1296,11812577451),(1297,96768768712870),(1298,8486321992267675230262),(1299,1909594969065898043),(1300,68915560872040447305982086),(1301,15101198425),(1302,96218677297287),(1303,15100256345),(1304,1040455770549117063),(1305,8412728724089973784721),(1306,16107184225),(1307,111225898316026438285582384),(1308,1896078671618916402),(1309,13355929156955920621615),(1310,15200693639618360639505),(1311,16617053857904990317674203731435069449),(1312,648586523645976623),(1314,7969822201690302128264),(1315,1116976276444995642),(1316,10335936647),(1317,136904768684215),(1318,8855378519866314449039),(1319,136355549880529),(1320,109412398870107956040917039),(1321,1499283),(1322,74959009283906837427200087),(1323,9150670554526656102573),(1324,8412728729038313152706),(1325,1117015867252736089),(1326,16711647413),(1327,6752183951195412414550),(1328,106663836344454),(1329,1008889886528970839),(1330,1008889887065841751),(1331,1117019159747502185),(1332,614091105678746976315996758189),(1333,995414826875084854),(1334,84122774093878),(1335,14020088508102268911676),(1336,10268844167),(1337,12349530259),(1338,10537255051),(1339,11745337483),(1340,12617900177),(1341,12617883793),(1342,15571148998),(1343,37783101309054661404524561),(1344,122408351372412926619615298),(1345,7895913608963064643670),(1346,123315045737123898500644930),(1347,8560329705974331482306),(1348,123617129618052973334986786),(1349,10537279627),(1350,117581687070618017579319380),(1351,227057741840443),(1352,38689795628729638756794400),(1353,37221304858479736205632439517893230639),(1354,68917073725759463754014865),(1355,8412728726287990104209),(1356,30575955900955525623474328461633781807),(1357,11437733509854981972018),(1358,117660429033558),(1359,963866538062061654),(1360,170161290244953076288807293888605725229090),(1361,594278926598790055445530132512),(1362,316946805790553200695659724817),(1363,1080990361923018823),(1364,16711590045),(1365,1116976276981882938),(1366,1661896989560520763),(1367,7140022244689367922009004334350368),(1368,7895891089862395871265),(1369,1116976278793887833),(1370,1116978477548707933),(1371,1080949679992873053),(1372,963853891463290969),(1373,98967925956720),(1374,74960042418644363130683448),(1375,103916198355110),(1376,56826155056903920744022156),(1377,101166680875153),(1378,8486470663287348846742),(1379,132506721910957),(1380,990907380299702411),(1381,79172488405073),(1382,74962255757717230634647608),(1383,8321884203),(1384,8523220003258792755286),(1385,55917431388193809857445950),(1386,127008962789574),(1387,316949224232528776009641082936),(1388,1080967824955089008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2260842,get4 s2260842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2260842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292a42ac8550985 0x1f144eb4a43891a 0x213449247c5841a 0x1dfc2b1805a924b) (w 0x129c50b405b8f0e 0x1dd427189d2942f 0x274e3bb877d0ef2 0x18ba4bcc20d12f1)) (q (w 0x2ad447d4a4b894e 0x1714354813c95b7 0xd8c55b413d8a8a 0x184447387b70f72) (w 0xf3c55147b98a8a 0x1ee627a842d0f72 0x286e4d68a1b057d 0x243a213c4270e0d))) (q (q (w 0xa7c15782051532 0x286c15f82c3005e 0xffa50dc99f135a 0x1b1c2e783a1077a) (w 0x290c24686df1316 0x268c09e45cf889a 0x1b1e21685cf1436 0x148c2bc82450445)) (q (w 0x1a4041800b046e 0x20a40b88a61028a 0x1b1c078826904d6 0x3ea111c5e103ca) (w 0x1a40938145019e 0xd8453080890116 0x11dc0cb84710072 0xaf427d85e5040a)))) (q (q (q (w 0x152c2a987a70a72 0x9f413d829f0552 0xcc4c285d10b92 0x2aac20984e30f52) (w 0x190c33f87150e2e 0x1a7c38587050e32 0x173c111802f0cc2 0x17842268a1b1346)) (q (w 0x22625c842d08c2 0x133a045c9ad0569 0x14ea07dc4050826 0x49e0788ac5110e) (w 0x1c3c38380710c55 0x49c4f1802f0c86 0x92443589330792 0x7940458919056a))) (q (q (w 0x2acc2098a12824f 0x17144d189e3155e 0x18243d441458a8a 0x1c5c223841309c6) (w 0x1c44387867f0e2a 0x51401786610e32 0x268c48c8221024e 0x257c04481e50116)) (q (w 0xd8c347408983ca 0x298c3a2408b8c76 0x19841e88706824f 0x1edc482808a828b) (w 0x195c552878a8117 0xf4434242238116 0x7944af42498cb2 0x195c4bc878a84d7))))) (q (q (q (q (w 0x46415980b884fb 0x9f215ec13f0286 0x22e045878b14ce 0x267c07888290579) (w 0xaf64d6816e84fb 0xd8605c818d1399 0xaf2202c0ed12a5 0x101454580b91586)) (q (w 0x138c48b42bd933e 0xaf615e8088899f 0xffc16f898f0171 0x142428380f10922) (w 0x91412988e11232 0x244416182190562 0x202a1ffca73080a 0x16842d1802f0826))) (q (q (w 0x14ee2ce86a10ff2 0x101415f829f131e 0x22415e83ff14e6 0x14ea044c1e5085a) (w 0x1a843fc85a1054a 0xffe4fa8a0a857b 0xb6c16f83fd0215 0x2e413e8237048e)) (q (w 0x50c02882690566 0x56c4cf80e1027e 0xb6c01e881282b7 0xacc05c8237048e) (w 0x50c0288a7304d2 0x1fea05cc0e1027e 0x56c15f82c3004a 0xa942c6423781c2)))) (q (q (q (w 0x1a843fc85a10442 0x1440888a7304d2 0x29c40ad813f0286 0x10b404480e1046e) (w 0x56e3d586608113 0x268c2168a5b0115 0x109c41986a88117 0x4f609e802f0e0e)) (q (w 0x88610d89610581 0x91e0028191140d 0x26c04f8315007d 0x26e017885e807f) (w 0x1a843fc802f11c9 0x2ad204fc59d0b46 0x239c3db86111132 0x138c019427d8a8a))) (q (q (w 0x1c6438a87170cfe 0x20f2019c02f0cc2 0x296c47243fd855e 0x1b2c36b880704de) (w 0x4fa213c9e5005e 0xeac0788ad10232 0x9fc4cf83fd084e 0x9f2213c2850506)) (q (w 0x10b452d8abd0436 0xa144d1803304fe 0x9f6044826f0506 0x9f229dc0f112d5) (w 0x14ec044842d084e 0x2af213ec1e50bc2 0x2b0415789e5005e 0x27c08c81410096)))))) (q (q (q (q (q (w 0xcc1114427933e 0x296c13e84271346 0x10b40f285e10a76 0xa14141827f04de) (w 0xf7c3d942238112 0x279436b828f005e 0x9fc13783fd121a 0x9f604482850506)) (q (w 0x9f44d182230279 0x4f60448283050a 0x91c13ec8870285 0x3b4148424781e2) (w 0x56c017808b084e 0x88c1238a5b027a 0x9fc137842d03ca 0x22e04482850506))) (q (q (w 0xce0178a0f0065 0x296a09ec9bb07fd 0x10144cf842707fe 0xfc10c8abc82b7) (w 0xaf403a8141009a 0xcc2028a5b14a6 0x10b413f808b02b6 0x2241378283050a)) (q (w 0x195201fc08b027a 0x8c049404d80e2 0x22e07185828113 0xa6a049c02f0531) (w 0xbc14b413d805e 0x88e172848e82b7 0x1f4a14bc00f0db9 0x1d7c33d4299805e)))) (q (q (q (w 0xaf621589d48537 0x2ba062c1690189 0x10a447f40af85b6 0x10a62958a36884f) (w 0x1a62247c9b31095 0xe5c4a8455385ca 0x6d60aa81b48b07 0x922e4c02f0f91)) (q (w 0xb8c24940258496 0x173e0ab884e8927 0x15322e8c2b71021 0xbc3d8454d88aa) (w 0x15f6017857c8bcb 0x22ea29fc2b70a7d 0xbc312415782ae 0x1896215873e8c13))) (q (q (w 0x14da315c285106d 0xbc5494537909a 0x1a6629288548cf7 0xa5a354c5211285) (w 0xb9405742978026 0x1b1e0178848815f 0xe7a213c52d084d 0xc442a9439f805e)) (q (w 0x124e16d84928dbb 0xa7230ec5270c39 0xadc312429d9366 0x1b7e15b87f28c4b) (w 0x16e3c4805b0eed 0x1e243a385631161 0x52432d473f8cde 0x23416047a98b42))))) (q (q (q (q (w 0x190c0a686608f57 0x29cc15988268f63 0x3c409f814300a2 0x1f4e25387548f93) (w 0x105427d88530a2d 0x202c13d87a7103a 0xa9447286311206 0x1d523f9c4e3005e)) (q (w 0x2b1c4ff467b8cf6 0x13ec4bf8477040a 0x2394291861104de 0x138c3aa81af0a8a) (w 0x2046017803f0eba 0x16b64eb85ad0579 0x111c24f81e708d1 0x17d42ec85e70a8a))) (q (q (w 0x8da0f3c4a70852 0x29cc1b042378506 0x2034137895e904f 0x1d6c3ac875d09c6) (w 0xfc384802f03ca 0x203414180b8901b 0x25f403a86ae8173 0x1aba406c4050282)) (q (w 0x21fc40648339516 0xa7c408480d880a 0x2b4c01f8709057e 0x1c24017823714b6) (w 0x1d643ae880d0172 0x79a05cc03f0eb6 0x24a420041e788f2 0x231c1ba82378886)))) (q (q (q (w 0x1d1c0f38744901b 0x2392408c74d0e86 0xa7c4058837945e 0x81444482c1005e) (w 0x1cfc54786109093 0xf4c04d473f8e26 0x26e33a871914ce 0x79e38781e70e21)) (q (w 0xf4c336863d0a79 0x289c3d985fb0792 0x26c27181e7005e 0x2124520409b9022) (w 0x79439f84ef0136 0x79e52387068137 0x1856405802f0c2a 0x79405c896f0135))) (q (q (w 0x217a04dc26b04de 0x1e1c1e9802f0c52 0x19c43a4878d0e2a 0x25bc135826f0136) (w 0x98c24c409b83ca 0x295404f4263827e 0x25bc1318123013f 0x7944af826f0bc2)) (q (w 0x18f409187ea8c7b 0x257c2f08a5304c6 0x26e04d844d03ca 0x21040a180910585) (w 0x209a048c0e10506 0x26b4158816f1516 0x1fcc48b85a10b2e 0x54416384e3005e))))))) (q (q (q (q (q (q (w 0x167c3fc86a114aa 0x16743f5865b0b46 0xb0c0ec898f14a6 0x26c0488405057e) (w 0xf4c3d941518172 0xa3c36b86ab005e 0x1faa0b7c9e5121a 0x10144c78a53013e)) (q (w 0x26c048815104de 0x24401e409b8172 0x2bc42081430046 0xacc0a1409181c2) (w 0x19e4041409f81da 0x10fc46884010746 0x23ca0a8c8f9083a 0x110c2208237062e))) (q (q (w 0xe5c205426382da 0x50421f8055058f 0x1a8445f81230832 0x154205463d8e0a) (w 0x2046091873f8282 0x10041cb82df02ce 0x202c39942df887e 0x106445f873b0e6e)) (q (w 0x18f401782df081a 0xac40b6826306d6 0xa7c0ec821d02a2 0x79415f82c3013e) (w 0x8da0a8ca530122 0x8de22184d1062e 0x27ba131c8370c29 0x98c33a874d07a6)))) (q (q (q (w 0xc74163843e84c7 0x22fc1a581230832 0x1cdc02685a3058f 0x18cc30885b104c6) (w 0xd4431e802f0a8a 0x178413e404d846e 0x16c4163426381da 0x18cc399859d1036)) (q (w 0x18f40178351009a 0x8dc1318371046e 0x86c160829f03c2 0x9bc13f816f02d6) (w 0x26c0488a5302a2 0x299a026c1e50172 0x5ba04dc85f11ca 0x23c422140b984de))) (q (q (w 0x10fc1fa836e82a3 0x148c4e3897e846f 0xa7c01f8709005e 0x244414282c3040a) (w 0x445144263809a 0xb1e158899d000e 0x1f3c519805f0139 0x1e7442687050d42)) (q (w 0x17e142850907e6 0x1a40a0872b14c1 0x225440181af03e2 0x29cc02f802f0c66) (w 0x6340b88263040a 0x94c283855d0922 0x257c16382451232 0xb0c488884d03b2))))) (q (q (q (q (w 0x17e02681e5050a 0x91412982650a0d 0x123415a4263850a 0xb0c02f82630c56) (w 0x79402682851222 0x17e2538428809b 0x1722132c35d0579 0xd742d642b586ba)) (q (w 0x190c387847900e2 0xb1e38387170e26 0xc66221831911e9 0x126218ec8650f59) (w 0x133c3a944018312 0x133e3ae87590eae 0x157638383cf0e11 0x26e42f809b0c51))) (q (q (w 0x16b63a183d30cd5 0x17263be82a513a5 0x245c2a28a3d143d 0x185c33a461588f2) (w 0xcca30bc6590ce2 0xf4c3a68685054a 0xd4421e840d0c2e 0x15142fa8621098a)) (q (w 0x18ae1e4802f08f2 0x1c2432182310cfd 0x1c4c38587030d3e 0x8c601787190e2a) (w 0x15142e28adb0f11 0xc7231ec717005e 0x1c3c2538a4709c6 0x1c1c38c87150e26)))) (q (q (q (w 0xcc384431d8e22 0x1f0c2474033805e 0x9bc13f816e8f87 0x268c3dc416f8422) (w 0x18f2118c231099e 0x854118875b1346 0x9fc15f423194b6 0x100422c830d103e)) (q (w 0x38401244cf8422 0xafc31ec2b1004b 0x84426782310506 0x2ad444e4231842a) (w 0x26c3ad87910f06 0xa7c2a28acd0c42 0x74c4008a5b0066 0xb0c158826f0506))) (q (q (w 0xce118888d0582 0xa3c14d802f122d 0xab44f288850dae 0xcc52d816f057e) (w 0x245a118c4cf0422 0xa3c14d802f079e 0x2b644f289a10dae 0x8c44ab8a9f1352)) (q (w 0x8c60198211099e 0xabc05cc2830171 0x8c444682c10586 0xce026810d0066) (w 0x1e1c3c5840d1135 0x8c61e4862b087e 0x20742fd82351135 0x11e43d686130c32)))))) (q (q (q (q (q (w 0x1c4c3878a4709c6 0xbc38387190e2a 0x234452982de846b 0x1e1c3c5889b081a) (w 0x8542a286210c2a 0xa7c11a82110562 0x5bc15f809f040a 0xcc02686cf099e)) (q (w 0x1a2c3f9870e85bf 0x1df43bc87770cd6 0x133c16f86b50e4a 0xcca16fc04d0d9e) (w 0x10fc2068231148e 0xb7c2d6862d0792 0xa7c1028033046a 0x1b3c267816f057e))) (q (q (w 0x28044c64231809a 0x1cdc529809f0b46 0xafc10882b10462 0x27e02686cf02de) (w 0x1b5c147802f1009 0x279414d890d110a 0xafc04f82ad153a 0x1b3c267821102de)) (q (w 0x2f4087409f809a 0x85431e40bd8886 0x5be14182bf0422 0xa3c403802f0ae5) (w 0x2b6441089e50536 0x844019816f055a 0xa7c02686cf099e 0x5be04f8283057e)))) (q (q (q (w 0xafc0b780250dad 0x854108809f0506 0xc72012c04d0d9e 0x26c566409f805e) (w 0x291c1e986168137 0x10fc206862d0666 0xa7c04f809b0792 0x234452685fc813f)) (q (w 0x29bc20688c70882 0xbc2a286210f06 0x27c3c887890e2e 0x1b3c01980b9055e) (w 0xb0414f888d009a 0x94161828304de 0x942268400804b 0x25d2012c04d0d9e))) (q (q (w 0x1b3c019c217111a 0xb0453486ce813f 0x9404f816b0436 0x249c25f4025809a) (w 0x20742fd829f14de 0x81430986190582 0x11e425387dd0a02 0x2e61578818809b)) (q (w 0x10fa0b7c7c90049 0x1e843df4231883a 0x1d5c3ad875d09c6 0x17c44242358eb2) (w 0x844102829b121e 0x13f423c89ec80bf 0x17a147c885051e 0x27944108885155a))))) (q (q (q (q (w 0x1a2a02fc21103ca 0x91a14dc70f0b92 0x5bc13f802500be 0x17c36c84ee80bf) (w 0xcac2cc405f82de 0xf840d781630942 0x1e0438a87d9097e 0x138c2758a170ce2)) (q (w 0x1ffa16fc39308ae 0x127c23484a902ea 0x2b3c272844707c2 0xb7c3c787850cea) (w 0x1e6427e84570726 0x28ea0bac4790f2e 0x111c1ec82251542 0x19bc02d871309fa))) (q (q (w 0x1cb43c585630efe 0xa6c0ba87870d7a 0xf2414781c10462 0x1884441886f0bb6) (w 0x26c11a85f50c22 0x95c2a289030c62 0x9bc01286cf007e 0x5d60b7828304fe)) (q (w 0x10a40ca80490369 0x17ec234849d093e 0x186411e85d90bce 0x7044f086e70c22) (w 0x11e4253844713fa 0x1c4438789e509c6 0x1c6438a87130e16 0x110c11a4195805e)))) (q (q (q (w 0x19c425f83df06a2 0xf242fa84e3142e 0x151430884fd0136 0x111c471891a836b) (w 0x11e40da878f0f0a 0x18c42ed8283004a 0x7940ca809b0792 0x5bc137827f02ea)) (q (w 0x1e8c118829a836b 0x8d61e485450c42 0x1a3c25584170c5d 0xf6411282310902) (w 0x16c38987a509fa 0x1e2c2b1877f0cde 0x6d43c386bd0e5a 0xf2414781c1046a))) (q (q (w 0x240c04d861110de 0x5d40f281950a8a 0x5bc141827f04de 0xe5427387fe82eb) (w 0xa9436885170556 0x6543518692832b 0x1cd4362847d08f6 0x70422384a70eda)) (q (w 0x289c2f58a8f0c42 0x6544c386a4832b 0x111c3dd85eb093a 0x1b5c0178a27094e) (w 0x1e243bd87170f06 0x17c0ba878d0f22 0xb0a02fc16f04fe 0x83415a416f840a)))))))) (q (q (q (q (q (q (q (w 0x65633d870882eb 0x4fc29d812107fd 0x17c0dac5e101e2 0x74c42e4235804a) (w 0x133c16182c103fa 0x8d602f82350312 0x267c09f811914bd 0x941d585e101e2)) (q (w 0x26b202fc23500be 0x91c012423584fe 0x106c11182ec848f 0x6d4123428f8832) (w 0x251c04f4025804a 0x9410b81e5091e 0x28844f341b580be 0x7f4421846504fe))) (q (q (w 0x85c4d981b50312 0x216a012c05f004a 0x6940ad405f888e 0x157438b41b5853e) (w 0x18408f8ac0848f 0xd6415e406182ca 0x42c43d8106856b 0xc7654585a285bf)) (q (w 0x9f2195c37d1299 0x142f08243030e 0x160c1c340ed81da 0x158c438805a830f) (w 0x113423a42438a3a 0xcce21589c084fb 0x3631f88170019 0x2452075c0eb137d)))) (q (q (q (w 0x136427d82ef06ee 0x176430187a71236 0x111c28e86210c4e 0x9b43b7830908f2) (w 0x1d9c3b587630ee6 0xfa422f43938ebe 0x3c009859e872b 0xb5416883c087c3)) (q (w 0x1006215874a87ff 0x1cfc0c3c187077d 0x3b446681231186 0x294c4c688cc8853) (w 0x68414d446581da 0x17d420088db0a3a 0xa642b8856f103a 0x236410682c711aa))) (q (q (w 0x235c232806900fe 0x10a409188c3083a 0x147446d8a53119a 0x3b450c80ed077e) (w 0xa6636e83748343 0xc94454829b8886 0x3c09188c3030e 0x294c46583bf119a)) (q (w 0xc020c3c1a101da 0x117c1e283830ada 0x61c07883e9137a 0x61e07683bf0342) (w 0x6860ee845b0b85 0x77622d845d0991 0x106c47983170341 0xb1e46583bf0882))))) (q (q (q (q (w 0xcca192c441077d 0x101c2f4813f001e 0x61c16383f7064a 0x2332163c8cb077e) (w 0x110a199c00f0026 0x2332163c3bf058e 0x3b41cb8a531022 0x10fc1cbc3bf0832)) (q (w 0xccc16388bf0832 0xefc0c380ed1196 0x297c03f8886830f 0xeac49580eb0faa) (w 0x3ae0c380ed01e2 0x2374078cad512d1 0x3b4075844d0886 0x12444564187877e))) (q (q (w 0x1064176818707ee 0x3ac1df83250836 0x61e07683331196 0xccc0c3828f0881) (w 0x3ac07683bf1196 0xee42268920830f 0x61e5048186851f 0xe1c46681230815)) (q (w 0x3b41cb8a530f82 0xb1e50488cb030e 0xb1c1cbc43f077d 0xc4c1858a7c858f) (w 0xb1c20d841905da 0x3b41df88cb0666 0x3ae504818701d6 0x3b6067826f0d8d)))) (q (q (q (w 0xf9c3b7873705d9 0x9e4439418787d2 0x14741e488f109fe 0x1c40ba42c7877e) (w 0xcce077895282eb 0x219a1dcc0eb14d5 0xf84395873b009a 0x1ebc0d083930bd2)) (q (w 0x4fc06780ef077a 0x148428e8407089a 0x21cc13c840d0792 0xf8c20d818707d6) (w 0x240419283b9077e 0xc964dd84508343 0x11021c9c42b01b1 0x232c46983bd915e))) (q (q (w 0x6861df81a107c3 0xefc0d083e70885 0x10a6215874c880f 0xee2215c42b0e91) (w 0xb9417082db058e 0x236c18488d4858f 0x207428a84a50992 0x10ac27182c70c26)) (q (w 0x24044688317081a 0x10040d083bf0a3a 0x28fa0d0c4070852 0xb1e07e80ff017e) (w 0x1be433e85b90dd1 0xe4e07583928773 0x110c1fb83e907c1 0xb0a0d0c3bf0342)))))) (q (q (q (q (q (w 0xf86102888d051a 0x14f2200c3eb087d 0x20742fd85171272 0xefa203c6130c32) (w 0x3cc0a144298802 0x22bc2ad40f39192 0x10ae0d083bf06d6 0x9e443a44518f16)) (q (w 0x33c04584e30456 0x1ccc382869d0792 0x3c1ff87371052 0x3ac290851d0012) (w 0xf0618583c08117 0xefc21d88af0806 0x48c2cf44038342 0xa3c078840b05fa))) (q (q (w 0x1f0433782790486 0x10a446883c907c6 0x1c4c1158403072e 0x10ac37d87890f0e) (w 0x26ec0d080eb0116 0x1142121c3bf089a 0xd1a121c2430e76 0xd4c3af870d02f6)) (q (w 0x1c407586f508b6 0xba44d982171282 0xdc432582e50a3a 0x1d9c3b581a1077e) (w 0x90e22682430ec6 0xbf420581230b39 0x1343bc80f1051e 0x1e343c0867104f2)))) (q (q (q (w 0x12e4075851d0dfa 0xf244688429089a 0xe5c1f181a10f82 0xefc4dd808b0806) (w 0xd4428e8406809b 0x14f2147c4a70342 0xafc102829f0d6e 0xa3c27f826f0586)) (q (w 0x6841a8851d094e 0x25c409185a8851f 0x33c1bb8143027e 0x162430186c709ba) (w 0x9e427f861b0c22 0x1be4388866d0456 0x3ac28e84e3051e 0x3bc4b940eb9376))) (q (q (w 0x102c09185a3051f 0xeec09f43479376 0x3ac1a383bb8812 0xf241f187c1009a) (w 0x22c20183970852 0x90c0d083bf1376 0x48c14787f8809b 0x1f041dd89bb0816)) (q (w 0x1cec201839707c6 0x1360d083bf009a 0xb0c160885910b9 0x263c19983248117) (w 0x13417282e906ea 0x1360d082430972 0x117c0d086dd115d 0x10fc1df83e907fe))))) (q (q (q (q (w 0xe4c1df804d07d2 0x1d9c39782ec809b 0x68606f814281d7 0x1e2a121c04d0a89) (w 0x19b2147c52b0a4a 0x9c1e2432584f2 0x149c3c443478056 0x24e453743938a4a)) (q (w 0x1fc447b43978a7a 0x1340bd89d88777 0x100e1b68442877f 0x22da203c1d30375) (w 0x134547440988be 0x10ae14787908853 0x1d5a228c04d0f69 0x26ac4f644658fa6))) (q (q (w 0xe6441a44699552 0xe4e1c9842a8733 0x10ae326817b0c81 0x11d223ec04d0ae9) (w 0x1bea17ec2fd0316 0x1d72240c77702f6 0x122a250ca350dc2 0x13431844ab8792)) (q (w 0x133e12185c4897f 0x226a26cc8b91179 0x10e226ec0931122 0x13421a4439809a) (w 0x10de0268436886b 0xed2219c04d0865 0x1341db43b5809a 0xece02683b2876f)))) (q (q (q (w 0xd321a5c04d0695 0x1341a4434d809a 0xd3e026834e8693 0x2392272c04d11cd) (w 0x1343e644e7809a 0x1406026890a89df 0x148a28ac04d0f65 0x134481451d809a)) (q (w 0x148e02687ca8a43 0x6a29dc04d0c65 0x1342f2401b809a 0x96602682588a8b) (w 0x18da19bc04d066d 0x13400c455d809a 0x158e02687b68033 0x1ef22b6c04d0d49))) (q (q (w 0x13448b456f809a 0x15d6026862e8ae7 0x202a2c1c04d0d9d 0x1342c645ad809a) (w 0x170e0268a7e8b1b 0x96a2e4c04d144d 0x13430e425b809a 0x179602688948bb3)) (q (w 0x1b7a2e8c04d0ba1 0x1343044603809a 0x17c602685f08c13 0xfa30ac04d1389) (w 0x13404d403f809a 0x185e0268ad68137 0x1f1230dc04d1495 0x13404f461d809a))))))) (q (q (q (q (q (q (w 0x18ae026885e813f 0x92316c04d1209 0x1345484025809a 0x18be294878e809b) (w 0x11042f4c3f70bd1 0x18c6399876b0886 0x18ce1fe8aa9100d 0x1dac47b8955117d)) (q (w 0x6231bc36b0e66 0x27e40c9463d83fe 0x74c2fe81fd0052 0x217427840298c3e) (w 0xfcc31b8029100e 0x1ccc3b58631117e 0x13c614484f08053 0x1d2417980d50a7d))) (q (q (w 0x1bf4338843f0732 0xb0c13782850516 0xa437184cb08ee 0x187c3bc81e106d6) (w 0x22fc1f984f1100e 0x86c399876b0c62 0x22fc1f984f1100e 0xa6399876b0c62)) (q (w 0xfcc278883d100d 0xa4399876b117e 0x17041da40298c62 0x1a2c152870e8733) (w 0x13c614489e68997 0x1b2a29fc6d50879 0xa24318c8850a4e 0x3bc074859c8c6f)))) (q (q (q (w 0x1a4233dca750286 0x201a351c41311f2 0x78c09b46a583b2 0x78e1ac8438826f) (w 0x29e1c580a70b35 0xe2e09f81170b39 0x1d603c80750b39 0xe1a03cc4cf0865)) (q (w 0xf3c03c441f883e 0x1a9415f40798a5a 0x1e3414585951552 0xe1c564407980f2) (w 0x1e420686790192 0x38407186a90e92 0x1540a68acb0ce2 0x2a2c53a865300fe))) (q (q (w 0x36c2ce40798016 0x1a8c3c740c981be 0x2604245878681c3 0x10b433d874914ca) (w 0x201a267c715005e 0x166e157852d855a 0x194c03a80e1099e 0x1e40648671029a)) (q (w 0x166c3d5812e81c3 0x38405580b30282 0x324338814d0ca6 0x263c064407980f2) (w 0x5240a586710ca6 0x201a03cc0790d22 0x1e409f40e1850e 0x4242fc80a0899f))))) (q (q (q (q (w 0x194c09080748b37 0x50c08d86910296 0x50a03cc079099e 0x133e09f811700ea) (w 0x19e64d589ad100d 0x19ee04682b9025d 0x2ac33d888d100d 0x19e44d5813b00ea)) (q (w 0x201a09dc4cf11f2 0x107422044cf855e 0x1a9a33cc0790eb2 0x229c1f1833d0236) (w 0x19e42fc80790eb2 0x1d6233dc76b0e66 0xc4425c8079101a 0xc4633d813b0cf2))) (q (q (w 0x45c06584cf0b69 0x22a41f9833d0d4e 0x17e403c87591552 0xc443b587330cf2) (w 0x133e2e7825e8623 0x231c1d1852d00cd 0x1ccc3b5855b06de 0xc443c3863307fa)) (q (w 0x14b609d80790eb2 0x7c428d81c50a8d 0x18ac2bc862103de 0x206c2e8851d0486) (w 0xadc29286c10ed2 0x85c37184c9094a 0x201c11c888d040a 0x149401286fd04f2)))) (q (q (q (w 0x23dc3c78303062e 0x1e34296840d0876 0xc443c3863307fa 0x1d64399876b0792) (w 0x4ee338813b00f2 0x71603c841d0eb1 0x10fa188c02f0e29 0x1e43ac813b038a)) (q (w 0x1ccc4508a328277 0x4ec34881470ca6 0x1dac03c87590ce2 0x130c102808a838b) (w 0x121424184eb12b6 0x90c31585150bea 0xc4409d86c10e62 0x19c401286fd04f2))) (q (q (w 0x7141e483f30f1a 0x1dac1a88a330712 0x194c03c87590e66 0x19c409d8691028e) (w 0x16641aa84c2838b 0xaa41608163040a 0x13a44ad851b053e 0x1884242848309d6)) (q (w 0x90c31585150bea 0x9437e831104f2 0x1b0439887690f1a 0x11041e4840d0bd2) (w 0x1ccc3b581c50886 0x19c434880790eb2 0x1e3a0e2c78f0276 0xc620e2c1c50a4e)))))) (q (q (q (q (q (w 0x2604446880703be 0x7143c3821d06e2 0x4ec34881470ca6 0x4ee03c87590ce2) (w 0x18242bc85cf03e1 0x1da440d851d0b1a 0x1dac1de41c58e62 0x1e43ac80af0e66)) (q (w 0x37c05e42a98276 0xfd445043558216 0x1ccc3b582a9117e 0xaa609d80790eb2) (w 0x55c371820f0389 0x27dc2ce801713e6 0x18242d9834b0092 0x1cc43b485230b1a))) (q (q (w 0x14ac14186fd126e 0x1e1c09d828b0f1a 0x14408880690552 0xd443298143027e) (w 0x12638a829f0382 0x1dac0e2c7e10779 0x4ec03c87590e66 0x28cc1d3859a841f)) (q (w 0x83c0448049136a 0x1ccc3b581d903be 0x1e43ac81430276 0x10fc06681088093) (w 0x14ac239809a819b 0x25ac01587870f1a 0x293c04480cd0792 0xa2c49b826f02d2)))) (q (q (q (w 0xa0c4c88a7b027e 0x1e43ac81430276 0xb040e282a90422 0x1d64399876b0092) (w 0x1e02024c13b00f2 0x17d4310878f072e 0x110c20683510486 0x14ac0248105087e)) (q (w 0x1d6449b828b0f1a 0xaa43c3813b00f2 0x1e6c2204049919e 0x129c12183510c42) (w 0x8143c787810bb2 0x38415f829f0586 0xc4403c87590092 0xaa43c3852b0276))) (q (q (w 0x2641aa41058f1a 0x10fc221849b025a 0xb0c06d810507f6 0x4ec02480e1057e) (w 0x126a04cc0790eb2 0x36e21f84430112 0x944083802312c5 0x50c06d83f9100e)) (q (w 0x38416182bf0132 0x4ec03c87590092 0x1e600589488093 0x9204cc1af0a89) (w 0x72429c40db8f3a 0x41627188b081c3 0x2860ec81df0141 0x147c0bd822b0c09))))) (q (q (q (q (w 0x4b624688248213 0x4ee0e681c70279 0xd820e2ca330881 0x209448f41c78502) (w 0x3c0098014839b 0x1c3c2e886e8841f 0x17ec29d42818afa 0xaa62e083b68507)) (q (w 0xa143a585250049 0x36410e874d0586 0x29cc4c787ea86ab 0x149c0128405050a) (w 0xd543a380d90e9a 0x1a140438a8286ab 0x1cf455886470296 0x280c06c408786aa))) (q (q (w 0x13e404387eb00a2 0x2ac4323814b0d0a 0x255a043c3550e7a 0x8c06c88130252) (w 0x21c06f813f0286 0x1cf40a58ab10d0a 0xcfa043c3550c8e 0x1d2c01286ab0a56)) (q (w 0x1e741c980da867f 0x1a140a386650122 0x21c1aa8647153a 0x244413f833e810f) (w 0x36404382c1057e 0x23e0478868810f 0x14ea048c24b11bd 0x90c48340db8bd6)))) (q (q (q (w 0x176219fc4a70a4e 0x11341a9435586b2 0xe9e10b82a686c3 0x1ba21dbc2790a29) (w 0xf342d243bd805e 0x74416043cb8796 0x14a4209845083a3 0xe661cc8522880b)) (q (w 0x2044e4443b85e6 0x146e27185748a2b 0x22ba1b5c36b115d 0xe4a296c7670e5e) (w 0x110c296854787ee 0x15d61a8852d8882 0x1d5a2a3c547115d 0x36c25145758aea))) (q (q (w 0x11f623e81f081b7 0x18322bec1e1096d 0x8ac2a2459b8f76 0xed42a086c68c0b) (w 0x1e322a0c3d301aa 0x149c29287870052 0xa762fc829c8c1b 0x1d4a2fcc9b90a39)) (q (w 0xf4431c412b8256 0x191e14184c48c67 0x199635f89db0ead 0xb0a33cc2171365) (w 0x222c133467b842a 0x1322133c4f5050a 0xd741a64685917e 0xc45989a48d47))))))))) (q (q (q (q (q (q (q (q (w 0xed2352c1890db6 0xf461e886b781aa 0x1afe1428abf1221 0x1b2a2b0c27f0ac1) (w 0x1e3a362c6d70a4a 0x20ec012460d8c1a 0x1b561e784348d9f 0x16a236cc3cf0871)) (q (w 0x27dc53886df931e 0x61e1f181868dc3 0x1e2249c2e50925 0xadc3e34079801e) (w 0x78e29781e28dcf 0xa72082c5250209 0x774479429d9366 0x1c1e1ff890883bb))) (q (q (w 0x16aa2b3c8250acd 0xffc18745ab88be 0x1c964128a86861f 0x15020aac155036d) (w 0x149c30d41b784f2 0x186e294862c8a83 0x29a030c16900c1 0xb3419540a7859a)) (q (w 0xcae1ff88ae859b 0xb1a04dc28f0135 0x18dc1c9428f828e 0x185e2958616858f) (w 0x146a15bc2b7077d 0x14bc02643bf8a4a 0x26e27a809a809b 0x1ff2003c287000d)))) (q (q (q (w 0xae4268451b85f2 0x15f422183170a36 0x941c986cf0446 0x9fc10d86c489a3) (w 0x146e1c982bf0582 0xdac20e84d189a2 0x106c20c877305da 0x941c985250e76)) (q (w 0x75c247452f8d9e 0xbb41b584d0891f 0x1064297876f0e6e 0x941c9841b083a) (w 0xa743f844198d9e 0x26cc39b84d1915e 0x941c98419042e 0x1cec268452f8d9e))) (q (q (w 0x85c4d9852f0a4a 0x1b3c01283930832 0x79415c82f88833 0x88404f87c30dae) (w 0x106446884970a36 0xae636780250726 0x1a942f0896d0db5 0x734268c4c70586)) (q (w 0x23441b882b9089a 0x1dbc39b855b0882 0x1b3c01283930832 0x7341b884d08573) (w 0x1dcc20c855b0882 0x88c15c85250e76 0x1b3c0128393089a 0x79413f82f889a3))))) (q (q (q (q (w 0x146c110809f0d96 0x234424b82b90a4a 0x941c984d10832 0x149432a40258d9e) (w 0x17f4160409f8cae 0x78418d427f8422 0x149438c42b983be 0x12c56042f98e2e)) (q (w 0x1ff412984948637 0x9414284611222 0x263c0e34419824a 0x1ff440f821f14a6) (w 0x13d444589110586 0x1cec0928025050a 0x71e20c85270efa 0x14b2133c2670049))) (q (q (w 0x24cc50a83f313d2 0x12843fe856104a6 0x1cbc48882c3119e 0x13d44458125038e) (w 0x1a3a0e3c025050a 0x8d420cc6950a4e 0x9414288cf04ce 0x20541da41c7838e)) (q (w 0x1df40388a0d04ca 0x8d629386570e9a 0x214224bc2cd0765 0x13461cc853b068a) (w 0x50441389e908fd 0x222c03484d10e36 0x8143ce81c709ea 0x9a4067831708ee)))) (q (q (q (w 0xfcc1f483c9048a 0x158424a8a1512be 0x99c12989330122 0x244414282c303b2) (w 0x28542c1847d004a 0x99c2b0817104a6 0xb0c102891103b2 0x11f60e38025050a)) (q (w 0x27a445483410139 0xbc38281c5104e 0xc5c3ce84f51116 0x94c49983f30122) (w 0xa1416181d904ce 0x125a04ec0251222 0xbd417885c1035a 0xca41cc85230bca))) (q (q (w 0x1c4c3c380eb0e8e 0x27423e87650d7a 0xfa41f9858312be 0x285418b80cf0792) (w 0x5c41348933092a 0x158412282530122 0x76410281c704ce 0x9448882850586)) (q (w 0x3ae4fc8024813b 0x9414285371231 0x9414289cc848b 0x71c086803f0e3e) (w 0x29cc3574269813a 0xfc1228269031a 0x71c0128285021a 0xacc4d2418d813a)))))) (q (q (q (q (q (w 0x1f5c4e18843016a 0x2d601282850312 0x9161ac84a70ab9 0xa1424a89651249) (w 0x2d60c68025016a 0x158c55c84050491 0x7dc129800c831b 0x13d444584950322)) (q (w 0x244416186bf0006 0x3605a8025050a 0x6520c8c6bf0049 0xfc3ae87570f26) (w 0x340c88189021a 0x8ca0cac09d038e 0x145c089841509aa 0x16e41cf8a5114de))) (q (q (w 0xa943fb8883103a 0x15c40b781ec8227 0x11943aa81af0226 0xbc0ca8a290d0e) (w 0x13d444582550e12 0x2c0018025050a 0x1d743ab8171016a 0x6440c4810d007e)) (q (w 0x3604e81c7001a 0x86c13382631221 0x36006802501d6 0x1392012c2170585) (w 0xb3201fc56301f6 0x3406c409d88f6 0x3ae034834e816b 0x50a07dc3590e25)))) (q (q (q (w 0x1dda086c0df0046 0x48c0b341138c06 0x6260a1814101be 0x10d421c83571509) (w 0x1140e181548323 0x2a52022c09302b6 0x24e359892f114e 0x11b20aac1af0c11)) (q (w 0x10ea0cac2f702fe 0x1cc15b41c381aa 0xcec4774073835a 0x7844d041ad8fbe) (w 0x111c38741c78496 0x289437c41e18e22 0x8ce0d786e683ef 0x22ba124c8f70881))) (q (q (w 0x173c30442638b02 0x5342b142678b1a 0x292447c426986b6 0x1b643a942858236) (w 0xeca159c7430ef6 0x14a43c2433b8b82 0xd3e4c785a08683 0x171421984bb077d)) (q (w 0xa8c33f43578486 0x12ec28b82410a72 0x10d60cf86770d12 0x145c261824101c1) (w 0x214c11d81ea81c3 0x10d407084a70962 0x67c2418a851502 0x19dc344857309f6))))) (q (q (q (q (w 0x17d420784e30d02 0x181c12186210c22 0x19f211dc52b097e 0x12c4120c00d1512) (w 0x10bc54288a501c2 0x1844310823b07b6 0x19dc34482430bea 0x386271852b0d02)) (q (w 0x1a2433f82a30481 0x139c349423b8cee 0x974052837e8483 0x3411e867d10fa) (w 0xcfc2ec81c90a72 0x162430380a90892 0x1b0c242851d097e 0x16dc121861109fa))) (q (q (w 0x2a1454088230baa 0x9041e783db085e 0x1a24207841101c2 0x138c29586810cee) (w 0x7aa052c6870d26 0x1b0c2428853047a 0x12c4271852b09fa 0x12bc2d285990476)) (q (w 0x12fc2d683bf0c0e 0x14ac34086770d12 0x90c30884e30a82 0x1a4c29583d507b6) (w 0x25da070c0a50d0e 0x294070824306ae 0x1a4c271852b0d0e 0x138c2a0868c814b)))) (q (q (q (w 0x129c34640e18d26 0x130c14f89928393 0x139c13781c90a2e 0x10fc22083c906a2) (w 0x90c31085f5081a 0x38405284e30a56 0x3a42d140a58d26 0xc344e840e181de)) (q (w 0xf0438341c988c6 0xab4157801083d7 0x16f404086a08023 0x2e44f2423b8282) (w 0x187c153423d9552 0xa9a12ec1d30483 0xdac49742a3891e 0xe3c07e43578ab6))) (q (q (w 0xa0c34c428f851e 0xdfe40d85f88507 0x16721c7c18b1459 0x14721e0c08100fe) (w 0x175422543d58622 0x8a40ab85350276 0x1ac0a081110a8a 0x7bc0bc817300d2)) (q (w 0x1cc436085e50466 0x6bc00686fd0ed2 0x17ac1ea85430af2 0x13ba035c3110a76) (w 0x7c42e782670302 0x8ce28e857903de 0xa7c137826704bd 0x8cc10282c10586))))))) (q (q (q (q (q (q (w 0x2b22119c51d0b12 0x1f9c02a804b083e 0x46c14280750106 0x1e3c209869111f2) (w 0x18202ac40d13ee 0xa145548807055e 0x10143c740618e66 0x1e344dd80610d22)) (q (w 0x19c453283df0e92 0x10b4228856300aa 0x156188862f0092 0xae401d89f70b39) (w 0x260444688070142 0x2b2c3c3898f043a 0x154030c35106b2 0x2bc457823680ab))) (q (q (w 0x1e04306806a80eb 0x1e1c4da8653041a 0x1ae3b5873300ea 0x28632981750f01) (w 0x1ac45785810f1e 0x1dac39980750f0e 0xf84141406b8e2a 0xf241db84eb09d2)) (q (w 0x1b04220843f06a2 0xc44306878f0e62 0x19c400686fd0f1a 0x1b8c02a875900d6) (w 0x3dc12f40af8f0e 0x214c0b9862b0346 0x146427584e90662 0x22c15286d1040a)))) (q (q (q (w 0x22bc20e83030d22 0x1b043c380af081a 0x14742c4878f0e62 0x1c543068521103a) (w 0x9e43b587330622 0x19c400686fd0f1a 0x1b8c02a875900d6 0x1404267837e815f)) (q (w 0x1d24102821d01aa 0x106c20e83570116 0x14742c487690e62 0x1ccc18887150c1a) (w 0x1bf43c682790ed6 0x253a07bc671001a 0xc1417a8487008e 0x23a41a582330452))) (q (q (w 0x35421d85010732 0x1d24329881b0c56 0x156c14983510792 0x12e407b8441087e) (w 0x1b043c68279015e 0x16cc2a887690e62 0x12438a860d0a46 0x1543ac806b0ce2)) (q (w 0x3437e876b0e66 0x22ba023c3110dc6 0x1ae416841b0a26 0x22bc45486dd0885) (w 0x2be3b587330836 0x1e1c05783670141 0x1dac3c7804700d6 0x1543ac87150e66))))) (q (q (q (q (w 0xf3c1da40478dc6 0x3241c5405585e6 0x28602389f314ee 0x19c2057c3d9076d) (w 0xcc446480af0312 0x130c242848310a6 0x18fc1ae89d70472 0x1dac39886c113be)) (q (w 0xc443c780470e66 0x97a057c00d0dfa 0x8040b880f79226 0x33c00686fd015e) (w 0x16243c785c90bf6 0x11c18887150a3a 0x33c18880f6815f 0x5ce00686fc81ef))) (q (q (w 0x814100817101ee 0xc4428e8589015e 0x15a42b240af808e 0xecc27481830702) (w 0x22c417a825f11d2 0x1bf413c83d304ca 0x39c33887490d46 0x32407486530146)) (q (w 0x1a403e807f0782 0x18442e08589015e 0x148c28e85b10a9e 0xc443c785c90486) (w 0x33c024804703ca 0x1e34295878d0e2a 0x18bc3068758815f 0x39e1e986b68193)))) (q (q (q (w 0x3de08e811f0b39 0x50a08ec0c90c11 0x11c06280af0782 0x85c3c388070512) (w 0xafc53c86910422 0x47414f82a50582 0x74c15340af808e 0x11c160888d0562)) (q (w 0x284338411d801a 0x2be057878e8143 0xa7c07b85d7054d 0x1d2419f839b100e) (w 0x2994270824f0752 0x18d4282850b1182 0x11c27a848908c2 0x1a4420683c9085a))) (q (q (w 0x2a042f18477080a 0x11442b18307001a 0x14f42b6819d0e62 0x1e043c782430bea) (w 0x1da418880490c5e 0x1e341ef80a0823f 0x1014348811f0143 0x12418885630f1e)) (q (w 0x340c9411f8c5e 0x11c0de800300a6 0x74c0ea81348307 0x69405781110306) (w 0x10143488715081a 0x12418884510f1e 0x3415340af8c5e 0x4da057c047015e)))))) (q (q (q (q (q (w 0x3dc49d89ff0752 0x12343ef892305da 0x188c05781ad1462 0x10341e487330ed6) (w 0x11c08f87870ac6 0x1e3c2028691089a 0x18bc024831108a2 0x1e3c20286910142)) (q (w 0x18bc02483110ac6 0x130c11c88528143 0x8443c38807098a 0x11c39886c1042e) (w 0xe4412185f5040a 0xc442b180a108a2 0x1e343c780490c5e 0x131414488b4815f))) (q (q (w 0x85c1088787100e 0xf2412185f5008e 0x12431783110ac6 0x18405780a1040a) (w 0x1a4415287148093 0x148440e8a6f083a 0x1d64188840d0f02 0x1e1c064878f0092)) (q (w 0x14c0e981bc80c3 0x11c16081fd00a7 0x33c530813e8143 0x32428e858904be) (w 0x9bc05081710316 0x11c18887330586 0x1e3a050c00d0dfa 0x8143c083110b86)))) (q (q (q (w 0x28410b878713be 0x17643c740a1808e 0xc4410282170f0e 0x2be1a88781008e) (w 0x18ac04d84771275 0x19c40e187488137 0x26c3c6859507d2 0x2843bc83110792)) (q (w 0x1d64161826f0582 0x47204dc0c90092 0x1dac04d843f11ee 0x28402487590e66) (w 0xa74220409b815e 0x85c02487590e66 0x10f2057c09b008e 0xa9c0eb80af096e))) (q (q (w 0x1d640238217099a 0x26c12a80a10092 0x1242218758815f 0x110405780608193) (w 0x18604d80490eb2 0x85c24982a30f85 0x9e451586168137 0x1de402487590622)) (q (w 0x26c3c3878d0142 0x19c402380a104aa 0x1d6403082e102a2 0x2be3b587330092) (w 0xb8405788a90191 0x1ccc024875900c2 0x1b7431440af8ed6 0x1e1c05783510ada))))) (q (q (q (q (w 0x1d64023878f0136 0x1e0412a80a10092 0x11e0b9831100c2 0x137a024c31b0281) (w 0x14c42b5822706f6 0x12cc2a685ed0bde 0x7c0e5819d097a 0x7cc2f283050086)) (q (w 0x1eec28e85790082 0xcbc290886f0a76 0x1a12021c44701b6 0x145c23b866f094a) (w 0x198c33484fb067e 0x26e271804680c3 0x19cc1f183c900c2 0x90c310861107d2))) (q (q (w 0x32a030c66d09e6 0x170c0568205111a 0xdbc220866f067a 0x196404985b50c72) (w 0x229c030829f054a 0x1984279866d07c6 0xf9c3348663115e 0x149433a40618cea)) (q (w 0x1861f4867300c2 0xcfa050c2a50b59 0xeec32c40ad89c6 0x19a42068519054a) (w 0x188421f80610cc6 0x19d429280610486 0x26c330802f0ce6 0x10fa057c6730cea)))) (q (q (q (w 0x188c19540c980c2 0x2bc03086690192 0x32e19c8298815f 0x3240658403115d) (w 0x2bc03086630cd2 0x10fa064c0610886 0x198c33482e3115e 0x2a6c23940f780c2)) (q (w 0x47618583130fb6 0x28cc08e88c506e9 0x8ac28e858901ee 0x1843318669008e) (w 0x19cc295866109e6 0x19bc006865f0192 0x21f433a40f7815e 0x11c11581eb06ee))) (q (q (w 0x197c25f86070cc2 0x324339852b001a 0x2bc33780f709e6 0x186030844300c2) (w 0x150c451899702b5 0x196a057c22b0b12 0x3261998a8b0842 0x5ec177827d0cd5)) (q (w 0x16cc130834d02e2 0x1474291822b0b12 0x19d402385290cc2 0x16f4067865d06b6) (w 0x46c32d8069027e 0x18e414289bb11f2 0x13cc32f86670192 0x26ec32d40c9801a)))))))) (q (q (q (q (q (q (w 0x3244d1898f0666 0x3426c40c98cce 0x1d8c395806a81ef 0x4763bf83410eaa) (w 0x47441c8525159d 0x149c3c2411f83ca 0x14a4567411f823e 0x4d608f81af0e12)) (q (w 0x5044e580270105 0x1cda013c00d027e 0x1b12041c73b0a4a 0xc5c0ee413782da) (w 0x5ce2cd858482a3 0x1bec32880710225 0x1c0406a86748227 0x3406c8527046a))) (q (q (w 0x60c2ba81128307 0xcaa089c00d01b2 0x149c328418388be 0x149c37d41898cae) (w 0x177a0c5c00d0e02 0xd40ca82f70042 0x14440d8864300da 0x9bc1388275045a)) (q (w 0x3540b9825f04c2 0x6bc381870b0a3e 0xd44301402182f6 0x2624321844500e2) (w 0xa2c1fd8511040a 0xa401086610b2a 0x860d7870f05f2 0xfa42ad87f10305)))) (q (q (q (w 0x24fc0f0802101b2 0x149c3898029089a 0x1c143868acf05f2 0x6bc0f2800d1332) (w 0x14a43654021823e 0x8409a40359342 0x1cec293872e8043 0x1d94293877080db)) (q (w 0x1d4c294877c823f 0x1b9c3cf8982826b 0x1bc4294870082e7 0x149437f4195801a) (w 0x149c3bb419d8e02 0x340ce41a38efa 0x1c242948718833b 0x20ec30f8034835b))) (q (q (w 0x1b9c49e88a28363 0x16442c788030fea 0x70e0bd822b02b6 0xa7c0ca8021008e) (w 0x2440d84195835a 0x20ec0ca8135091a 0x34226893e8123 0x24452e883a826b)) (q (w 0x24441e8034832b 0x295c3624035832a 0x2462308595111a 0x1aa0cac00d0519) (w 0x70c0d6c6f50dda 0x8400681950052 0x656125829f006a 0xbe4382870d00d5))))) (q (q (q (q (w 0xb0c0488035032a 0x1df4292877a8123 0x1d7c393806a832b 0x72e226893f0363) (w 0x79401a8091001a 0x3403a808a8123 0xabc36241d58106 0x2444d981d5055a)) (q (w 0xd2048c2c1006a 0x72e0f2800d0396 0xd40e5817b0359 0x340d641cb801a) (w 0x27942878108835b 0x127c23b81cf0d96 0x220c014844702e6 0x6c428f81ed0ae2))) (q (q (w 0x24fc0e581ad023a 0x12e40f2800d089a 0x24401a82050436 0xaf406c40298042) (w 0x34220855b06a2 0x4760a884428213 0x1c4084836b115e 0x65437385770b66)) (q (w 0x20c0108035040a 0x27c10d8137033a 0x27e0148091043a 0xd82084c083115d) (w 0x340848441098e 0x24410d813703ca 0xd404f82230052 0xd60ab815a8053)))) (q (q (q (w 0x3410283610225 0x2460148a3503ca 0x68c08981c31111 0xa7c023844d039a) (w 0xfa428180910582 0x84468843f0792 0x2142508a350316 0x8601483930516)) (q (w 0xa4250806d0a8d 0x110c2a988ae8123 0xe4c250806d0122 0x8401482c702d6) (w 0xa404281e512be 0x5b40b586308043 0x2442f483668123 0x62403684a10726))) (q (q (w 0x94c28480290042 0xe4c1638631057e 0xdb4457409f8052 0xa2c0ef83190213) (w 0x27c4678a7b0432 0x840c4809106ce 0xa4250839300da 0xb6c1f487068043)) (q (w 0xa34467402985aa 0x4da04fc00d0d8a 0xc84251411382d6 0x223404f41378366) (w 0x8400c8393042e 0x20c08980750a3e 0x1654041c83b0726 0x9444f980bc813f)))))) (q (q (q (q (q (w 0x128431883fb1262 0x27c10b8211042a 0x147c01080190516 0x1424041409f8106) (w 0x102a05ec2bf04a6 0x110409f8335016e 0x22a450088af0242 0x2f41fb809100da)) (q (w 0x12841088631058e 0x147c0108019042e 0xb410140b78106 0xfa405b814301e6) (w 0x128431882c7017a 0x6400682170422 0x27c041851f0042 0x147c010863c816f))) (q (q (w 0x225c29386c8817b 0xe405f80c1051e 0x3f41d98329006e 0x20c1e488a901fe) (w 0x24408f806d0942 0x17042f88551028e 0xe6462829a806f 0x5c412f8587006e)) (q (w 0x1064250818b0106 0x8400c807d0312 0x36401bc1fd0a3e 0x3413780cf01d2) (w 0x1fc0b280b90382 0xb0c16380bd0102 0x1b428f80210032 0x36406a80368123)))) (q (q (q (w 0x24409f80bb11d6 0x2f4040807f02ca 0x9bc16381c10172 0x1b441f818b0586) (w 0x8400c800d0942 0x2dc04f80830a3e 0xb0412084f0806f 0x26cc041800d0586)) (q (w 0x8400c8037016e 0x74c27840378a3e 0xdc04182c30582 0x8400c82171366) (w 0x74c163406d8a3e 0xdc03682c10586 0xdc372888080db 0x147c010801900da))) (q (q (w 0x196a01bc43b0043 0x8542ca406d829a 0x1c441aa87128107 0x8429140918e32) (w 0x2de0108646813f 0x2f60ed81d912cd 0x13fa05fc0710855 0x8427d40c18042)) (q (w 0x3f601084fc81e7 0x145a07fc0210985 0x8421b41138042 0x5460108432823f) (w 0x13920abc0210989 0x8427741658042 0x626010850082e7 0x65a0c5c0210485))))) (q (w 0x8428e41958042 0x67601084be832f 0x14ea0d1c0210a41 0x8421441ad8042) (w 0x70e01085628363 0x275a0e5c0210add 0x8422841d58042 0x3b7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026922431410020487),(6,183),(8,125357010428051),(10,657604719695413264),(12,11677450286),(13,1012735900393173226457181380626),(16,129),(18,16174743727),(19,963865988104913040),(20,1121522766153703619),(23,516155),(25,16174669996),(26,427411269541433626037819477481425268195334),(27,463919145969762326),(28,1121528263711850640),(31,47153420203777850687864864),(32,13208386729564038815782),(33,95792299224248597953014906984616354941461959855620130),(34,52174349017582079009859655311515041832),(35,114),(36,56826155056903920744022155),(38,508960090112901152),(39,792727552393306248),(41,851277098341720230),(42,12618117938603604238358),(44,203543699298603833271004418297796624095009789440016390),(45,13651707639209487368242),(47,108203325485551235583762519),(48,123709487775768),(51,66498447197157976588845200),(53,1121528813669064898),(54,45944568216195854193926161),(55,82209907429036953385967623),(57,4722830386070548766731),(58,1085492869622939801),(60,96768768565387),(61,6494042137350181625991),(65,136900942962833),(67,14362001441),(68,14026924169),(69,1116992774958448792),(71,4624926718783162830414067023356047),(72,1080917241044090928),(73,8412728725738234290321),(76,4722848400468722704410),(77,8389599349),(78,156548666258980209387730866219538066784262),(79,3506238),(80,37783396492987538264776733),(82,74959156763271189135605788),(83,2028471242300489109506482273075206),(84,111838108835827811588161620),(86,37783396492999086156791868),(87,1072109273214080734491128037431),(90,1753174),(91,508963937866727472),(92,11745468573),(94,66498742309037108775592088),(95,8486322008206566809615),(96,1693419988130136120),(98,99516339609744),(100,1008924524231794712),(101,1121528263443357840),(102,68010047157495888950247560),(108,14362787926),(109,4722848421910810181674),(112,1117010915222438008),(115,12618117929805699014681),(117,183628039012422),(118,11437814574651831443511),(120,9150666051479267909830),(121,1693419988130267224),(123,9150666027836277719184),(125,131947905556538),(126,1693419988130267192),(127,1657386792527724592),(130,113643639274792352479641625),(132,8412728729037776109713),(134,10268778631),(137,1711436585663037500),(142,1085491220087177417),(143,1585320401323032608),(147,1008923974476578905),(149,1035951067315855456),(150,136905372786883),(154,136905372786862),(155,1630361895557357579),(157,1414190210337841178),(158,1414163272302936090),(162,963853889651286074),(168,1585320401323098192),(170,4722848401019082498074),(171,1657386792259289136),(173,1414163272303001642),(174,873792345753075846),(175,96218408771726),(176,124804368777350),(177,14905419600110310195234),(178,436899747295903776),(179,873797843311214726),(183,1507377),(185,279253966913945622),(186,4612194984013112664081),(190,2089335797133173826439968242941962),(192,499769),(193,9187491980134047211720),(194,6126015639875800311292665824362536),(195,1013429227600052344),(196,4464503913093844582425),(197,3383358),(198,529885490529494440686328987680),(199,8523413684433464967302),(200,8276094666767776804783863443767328),(201,126456052375686),(202,931039717331005828323848421448),(203,3539006),(204,16443408573),(205,118761685573767),(206,3440702),(208,10268819591),(209,3407934),(211,4125806661722910743014263376384913609589063714),(214,3473470),(216,3383355),(218,1414234198319259698),(219,36574249186331140179812377),(220,127007955665030),(221,11678351531),(222,11544125578),(223,11678343306),(225,436897547735777312),(226,8412728728488221622417),(227,1067476269674209376),(228,9187564043226448298156),(229,4243233078742872473638),(230,1044962122311319752),(231,16712007861),(232,125356943507627),(234,1657386792259026961),(237,436899746759032864),(240,126451555524666),(241,1585329197751664672),(243,1117010365533331514),(250,103365838463119),(251,1035927977571672118),(263,107212048482320),(271,1080963428250927248),(272,16175136941),(273,132506655137993),(280,15101264029),(285,96217603391546),(286,136900942995514),(287,1000293334991506301463919132706),(290,37783101309056310470508573),(291,1117015867252219962),(292,8412728721890346549405),(299,14429921343),(300,183624683593798),(301,4722848401019082522671),(302,75264524452934591073083565),(305,8412728729036769140881),(306,12322934004626560786446),(308,4722803380416172728337),(309,131953744543791),(310,16644874357),(319,11745468558),(320,91282385702903913231278094),(321,174245343505405994484886526460796766388258),(322,1286279),(328,1286294),(329,132506252443793),(331,13087727702),(339,1035927981665935530),(340,1932092074401251350),(341,1630361895557636173),(345,7140022268266373270872677690245152),(346,12322934004627232448526),(347,4722830383870988599310),(350,1504258906229702670),(354,1040455773099180175),(358,2332724718724998253256490438705158),(364,14794739153262386675778),(367,6789090952341408055430),(382,1040455773166362759),(383,1914089222441812010),(384,126457260597382),(388,114852565094406983399596124),(390,15235186860),(391,1049465171511795922),(398,9150292205975515480184),(401,127008090284167),(402,684613670927802423),(403,13691871370),(409,14429593735),(411,12323397936965328486480),(413,1932092624492707862),(419,118761685377159),(420,183623811153990),(422,183623811121166),(423,702641815950508060),(425,1044962122311057582),(426,4612194984015662923824),(427,8892357587952532553922),(431,1013428126947156118),(435,9187505493132220842129),(439,8892357587952868163778),(441,8892393616199057277072),(451,117661972979858),(455,127005338452103),(458,136904567431383),(459,114861530230040104836759632),(460,4722762847470307754006),(462,9150404798711757217846),(463,11585037196439035723823),(466,309517654397539365418002784281),(467,1085493966248730794),(472,1085495067505197165),(473,1540279456911474710),(474,1540279456911376406),(475,38690090862199910749888537),(476,94907392157221485462020122),(478,12214329398),(479,4612231017211466842174),(485,123314123386405015691821122),(488,12618009843414642122777),(510,16174653597),(511,14497276099),(512,123709823836313),(513,123709555286161),(515,12685000875),(516,9187577558973267247304),(528,14429692051),(530,75264524628598619060584605),(531,1585333595798052896),(536,12987070831177098764368),(550,227),(559,16711983320),(564,1121522761589727334),(565,13208337187767973240879),(576,8855473083357954695207),(579,13282160193960348811304),(580,13282196222757367775272),(581,508960090381549630),(588,1117024664487215270),(589,995414277253963912),(597,977343248056680510),(602,1085481873164337325),(608,63145794043468081231188187460934246448),(613,1035913684591624253),(622,309521584070553912365539541018),(627,4612231017210124419128),(630,1035886192102858791),(636,10537345171),(646,125909182128248),(648,16174743697),(650,14429839495),(665,37783101309053563100954672),(668,15089887040847405711394),(670,13577366650333239574576),(671,9187491977384731058360),(673,3547451),(677,3547409),(684,14647165183078376472610),(685,8892357587952868188354),(687,3186983),(691,1044962122311344342),(694,4612194984016132833342),(700,3547439),(701,96218408689806),(703,96768768688273),(705,1425454),(708,3547447),(709,1286159),(713,13872496542762679066649),(714,16711549081),(715,1035908187906162790),(716,14942313105852063088706),(719,1080944184179867760),(720,702641815480746012),(721,1116972981198831736),(722,15052993570294320398402),(723,136904768422005),(724,80273610948714),(725,136904768725208),(726,4612231017210392854588),(727,788212957448323207),(728,3481935),(729,3514703),(730,1013422628717961364),(731,3187027),(733,36271648796553706417479720),(734,11745312907),(735,3449175),(736,3514711),(737,4612194984013313998865),(742,11142112670088899674129),(744,4722830383871055749134),(745,136901614207082),(748,4612194984014522073136),(749,3449191),(750,106394622792077815088644128),(754,4722645732437975711782),(755,3383659),(757,3481963),(761,15101198429),(763,9150404784419448447030),(765,3481969),(766,103915594293390),(767,13577312604388663763017),(770,4722884429266077171738),(771,3449203),(772,576493741612023834),(775,13577366650333239771233),(778,4722884429816101527578),(779,4464621029226359275576),(781,4612122915973915475997),(782,4722875446806303858705),(785,136905372664009),(786,38689869460746877603864623),(789,4722911475605067776056),(793,5608458770086332391440),(818,131956428898385),(828,16175112367),(829,12349464721),(843,9150548930945954291766),(846,819735405792378934),(848,80273610948666),(849,1504264402646474766),(851,8117522241875204046988),(852,12215238719),(853,117659825176662),(855,1008886590141939808),(861,309520072839564486373655674928),(867,11437499272096421175318),(869,12081004668),(872,114852675792881974466011165),(873,819754100107386934),(874,106390195037559124419862560),(877,1040455773099180166),(878,16711819465),(879,80274080710762),(880,10268844138),(882,1433739),(887,125356406571179),(899,1035946675981140168),(914,1044962122311319761),(970,12322934004627232448586),(977,9150621011629736509529),(979,3449209),(980,47153715432770366409023521),(982,13872496542763753201752),(984,684626314707550241),(989,3481959),(1000,1040450275608043655),(1009,921139219441970303187357958226),(1010,14429659278),(1011,14429667481),(1012,12618009843415447429145),(1013,963850593868234838),(1014,85221950144570),(1015,3514721),(1018,3449143),(1020,80273610948732),(1021,103915929870492),(1022,12349505692),(1028,64080595611984007657504902),(1031,3383639),(1038,3416445),(1041,14315123807345938333762),(1045,98967590404112),(1047,11745280145),(1048,3383631),(1049,8264848490437457002592),(1052,136351119769643),(1058,1612345298024849446),(1059,13208413754460270542886),(1065,2535600816102142132265419658395682),(1067,127000640020519),(1070,103916265373852),(1072,846763051541749900),(1073,9187505493131415617730),(1078,10335928343),(1079,3416435),(1083,91277847263391892178780174),(1084,55617118538808251510825103),(1086,13651153631026661179442),(1088,11879669898),(1089,3416427),(1092,1080943079298834479),(1093,15369437304),(1094,1482928),(1095,13208332681418425950255),(1097,1666466560019808306),(1101,14020088512500852293692),(1103,8265109701964690702432),(1105,11437499272096421175334),(1107,8412728726839155589314),(1108,9187505493132019597506),(1109,123709823754443),(1111,1026944424931295426),(1114,136903694680169),(1118,1116996073896181912),(1120,136904768684244),(1122,15101264077),(1128,15101296841),(1142,13356005721448725102666),(1144,8412728726838417309849),(1147,8412728729037172129949),(1148,1286286),(1149,1585329197751697440),(1150,1657386792527921249),(1159,12081004650),(1161,1441849),(1166,707150363447312490),(1168,74962256293719262832951494),(1174,1228939),(1178,131957033582792),(1179,12416393279),(1186,127006881923177),(1189,1666466560019808338),(1196,188431),(1197,2535581007851665260734022372622370),(1198,15200662114420969373776),(1201,900817241850847366),(1213,118761685926041),(1217,108203104088588605979025455),(1223,1187979),(1224,100067437764751),(1226,131957033476281),(1229,100067639132214),(1232,123157383315552),(1233,702645114417979425),(1234,96218408665226),(1235,299615645461891783584133873686),(1236,12147990681),(1237,11611119761),(1238,12349513885),(1239,103916063924278),(1240,66498447057536491931697290),(1241,16175112368),(1242,8412728728487013326993),(1243,11745312913),(1244,15975159617400802197518),(1245,1761427),(1253,963870386017198219),(1255,8486511180284925698087),(1262,1504264404458881038),(1266,12081004602),(1267,1026919682899566764),(1268,564568667813847574484555776172),(1269,100067639132223),(1270,126455918198886),(1272,11745280135),(1273,11745304711),(1275,1253523),(1277,309521584107519482296520900664),(1280,873797845257437327),(1282,13651108582381641228307),(1288,13872496542763753201720),(1289,9150287705671201398812),(1294,819751349247926335),(1295,79172958330896),(1297,96768768712870),(1303,15100256345),(1308,1896078671618916402),(1309,13355929156955920621615),(1314,7969822201690302128264),(1320,109412398870107956040917039),(1321,1499283),(1324,8412728729038313152706),(1334,84122774093878),(1335,14020088508102268911676),(1336,10268844167),(1338,10537255051),(1339,11745337483),(1340,12617900177),(1344,122408351372412926619615298),(1349,10537279627),(1350,117581687070618017579319380),(1355,8412728726287990104209),(1363,1080990361923018823),(1364,16711590045),(1365,1116976276981882938),(1370,1116978477548707933),(1373,98967925956720),(1377,101166680875153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2260842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17920eec02104b5 0x842e841df8042 0x7b6010860883d7 0x18520f9c0210c49) (w 0x8430e42018042 0x866010862a841b 0xada113c0210da1 0x8414042298042)) (q (w 0x8ce0108604845b 0x1b5206dc02101b5 0x841cc42358042 0x636010818c846f) (w 0x26201fc021007d 0x841db40998042 0x64601081908483 0x552039c02100e5))) (q (q (w 0x8415941558042 0x92e01082828487 0x10a127c02104d1 0x8426040438042) (w 0x96e13189b48043 0x26dc01cc3e90071 0x99e0c5862084c7 0x16f2134c2a50401)) (q (w 0x8ac0b9405780ae 0x6b422382fe84fb 0x6f402b81ba8503 0x11e4020405783ae) (w 0xebc1e380b48083 0x75e067837705de 0x1c4438789830dd1 0xa3e19988328507)))) (q (q (q (w 0xa66389804d0e11 0x1a7214dc22b0131 0xa762108a8b0666 0x1c020b2c14902c9) (w 0x1bfc33e86e90142 0x1bc2151c3bd081a 0xfc41f4865f02ca 0xef41e4840d0546)) (q (w 0x52430d41658cfa 0x105413d88528547 0x284273811301e6 0x1bac34d82a50bee) (w 0x1bfc1de867d0792 0x1ba40d886210c22 0xdbc37d87010567 0xfa41f5806107c6))) (q (q (w 0x59637686f502ca 0xef41e482a30e01 0xade33e81650de2 0x1c0415cc4130141) (w 0xadc32f83f10dfe 0x19f437481650de2 0x263c34e4165877a 0x190415bca7113ee)) (q (w 0x524163c14b0cbe 0x22a420d88aa85eb 0xb3217cc6f50dda 0x1a740d9801705e2) (w 0x4440918121027a 0xddc34d86f30816 0x19f437482a50df2 0x22a4194841b05f2))))) (q (q (q (q (w 0x65c2a186ed0dea 0x8dc04f85c10766 0x36438083bd0792 0xb1c30d401782ca) (w 0xf2400b86f10546 0x5e1de87010cfa 0xee434e80810031 0x4fc02881110242)) (q (w 0x4f60cb85430286 0xef43808017019e 0xef409e8700802f 0x2b437d413d819e) (w 0x1bb437a80750df2 0x19f415c86e88367 0x5c37f83bd0e02 0xb1e15286e88547))) (q (q (w 0xa8c378867d0366 0x5c1de87010dfe 0xbdc08a80a68367 0xacc29c84870276) (w 0x178c0d9865f04f6 0x105c2d285990dd2 0x1bcc163889b0226 0x188433e86eb0d36)) (q (w 0x139c0cf81970a86 0x1bfc0798237060a 0x5c2fb818b0c22 0x170409e83b306f2) (w 0xf241de8701013e 0xe1a00bc16501b2 0x46c20581310162 0x23dc1248335067a)))) (q (q (q (w 0xfac1fc88f107ea 0x29e00b86ed0dea 0x2c6176833d0d4d 0xe8c4e5808f1361) (w 0x4fc05882e707c6 0x107446884410282 0x1bb4053808f8236 0xb02053c0170dea)) (q (w 0x29c02340b1935e 0x1bc2079c8c5014f 0x19f4079813185ea 0x1bd41b3808a81e7) (w 0x197c0a486f10dda 0x92a09dc67d056e 0x4ec10286d30472 0xe2437d83510dfe))) (q (q (w 0x714149844106ce 0xadc32f81490de2 0x1bb437a86eb0d36 0x4ee33e8701077a) (w 0x197c37888f1087d 0x4ec32081470296 0x3cc33e86ed0dea 0x4c6098867c8277)) (q (w 0x11a084c10910c5 0x1c0437f82c70b5a 0x4ec09ec40d077a 0x1bd407981090cfa) (w 0x3ce098813b0dda 0xc5401e80890341 0xfec14584430936 0x4ec098813d007b)))))) (q (q (q (q (q (w 0x3cc32081470cbe 0x26bc15f40898cfa 0x12c4d7812e81e7 0x12e044811914ea) (w 0x12c084ca6d0521 0x424044404b8112 0x4fc08080f28213 0x12c04481090232)) (q (w 0x3ce05880888097 0x224080c9af1179 0x2f44cd41098096 0x4241fb83f311ee) (w 0x22437686f501e6 0x170c37c40bd8096 0x19041028701077a 0x1bd43768089152e))) (q (q (w 0x109437d4109817a 0x1bb437a843f0212 0x22408080bd0112 0x2c205ec0f30096) (w 0x2240a686410da6 0x12c32f80bd0de2 0x2f615682c08163 0x46c47c808d025d)) (q (w 0x190415689ad049a 0x224378814d01e6 0x236058804b0cbe 0x6142ac81a90df1) (w 0x65c2af84850af2 0x15542ab86170432 0x53c36686fb0d2e 0x21410a821d053a)))) (q (q (q (w 0x4941de869b0de6 0x81421682390096 0x26b41378aa90dfe 0x21604680890162) (w 0x280434e85af0285 0x2c404486ed14ee 0x3dc4f4811c81e7 0x19c47b842301e6)) (q (w 0x9342da8085018a 0x1bd41568aa9135a 0x5a402580890dda 0x22405e808d0162) (w 0x29c118404b8162 0x21645a815680cf 0x43a044c07103d5 0x1c22003c0070076))) (q (q (w 0x3a444f403b8f62 0x263c4dd86ae811b 0x52c32140a78666 0x178c0ca40b18cfe) (w 0x3161ad81c2817b 0x129c23b85a70225 0x20742e585fb0c1e 0x116c0e640f38b8e)) (q (w 0x6dc38c410185ca 0x42638086750f22 0x1bc438480d50d8d 0x40622c8100821f) (w 0x46638481450531 0x8ea08ec6330c91 0x4843f6412593ee 0x4ee1338a6e8263))))) (q (q (q (q (w 0x4f60b5816d13d5 0x25720a7c4a70501 0x214c0ab41658316 0x44c0228363081e) (w 0xa7c32585ad015a 0x9dc13982bf0cf6 0x113c137888b09c6 0x8ac36587210d62)) (q (w 0x6c431085f50dea 0x65c2a180470e1a 0x5b4006816b13d6 0x2a0411f404583ca) (w 0x111c2ff81ab09b6 0x113c3b184a7029e 0x8ac36587210d62 0x11c38681b10bea))) (q (q (w 0x5dc4f5819d0c0e 0x116c0b8847113da 0x1bd40b6816b08b2 0x12ac22f4177801a) (w 0x1bd402288a302ee 0x27ac02381970b12 0x5b40b5870d001a 0x1dbc1368a1082ef)) (q (w 0x5c423889ed02ee 0x116c22c80451146 0x1c340d886110dea 0x27ac0cb8589008e) (w 0x1160b6800d02d6 0x222c42381d710f9 0x5ec451826104de 0x11400c835313da)))) (q (q (q (w 0x8ac365845b08b2 0x162438686f5008e 0x67430385db032e 0x5b4006816b13d6) (w 0x7ac4ac8260808b 0x641a989ed02f6 0x1d9c4d98679040a 0x8ac0cb8589008a)) (q (w 0x116438689eb008e 0x5ac00686f508b6 0x354355404582da 0x9bc146825f072a) (w 0x4f437a816b02da 0x19a400680450ea2 0x2dc1a281ea82ef 0x222c0b78479108e))) (q (q (w 0x1bd40ce85db02f6 0x5be006813d0032 0x11ac177835f0e81 0x14340678479108e) (w 0x5bc137817704be 0x65c0ce85890bb6 0x4f400c86f502f6 0x5be00680450ea2)) (q (w 0xdc410280890c95 0x117422d84c91366 0x1143a8800d0dea 0x4f400c816f0ece) (w 0xd4c3af416f801a 0x3422c845b02de 0x19ec1f5828c82df 0x1a8c1a8882b0886))))))) (q (q (q (q (q (q (w 0x1d9c17785b1069a 0x5b433c846f035a 0x4f422d816b08b2 0x1d441ca816f001a) (w 0x6f40fd4177808a 0x6160b7816b042a 0x110c41883c912b9 0x192c1ba835d0d46)) (q (w 0xc018802b030a 0xba417282ef0602 0xe543b784790972 0x5dc4f680450ea2) (w 0x592015c16d02d6 0xdd41ae84430792 0x4f417482e50c96 0x1d441ca876f001a))) (q (q (w 0x7fa018c4b9008a 0x40c4048077009e 0xa341af80dd01ca 0xac018867b042a) (w 0xbac17482e508f2 0x1dbc0b7800d0e46 0x27b40228751072a 0xae0b6816b02ee)) (q (w 0x1d9a018c67902dd 0x1f92015c0310056 0x11a027c02b00d2 0x50438681110402) (w 0x5b402788bd053e 0x1d441ca800d0dea 0xae0158069008a 0x33c417404f8202)))) (q (q (q (w 0x20ac22183c9076a 0x5bc018876704ca 0xd44179819d0b7e 0x1aac02789ed057a) (w 0x6b42d8816d02d6 0x340228751027a 0xf2401b40778056 0xdd40a18443019e)) (q (w 0x1d4409e82e905ca 0xac355800d008a 0x5b40b5804f13da 0xae03b80690062) (w 0x26dc08882010e19 0xa7c023800d0dea 0xae0b7802b14f2 0x28e2018c2a9013d))) (q (q (w 0x1a84223819d0456 0x24a022c5a90b2e 0x86c25a404f8056 0x65c05f89b880ef) (w 0xac453409383be 0x3760158920817f 0xdba072c02b0ab5 0xac4f341018056)) (q (w 0x4f601586ee8207 0x23da0b2c02b115d 0xac0e8416b8056 0x5be01581c882db) (w 0x1d2008c02b0021 0xac03540758056 0x5de015835680d7 0x96a0c2c02b06cd))))) (q (q (q (q (w 0xac43141958056 0x23e015808e8343 0x2962003c02b000d 0x5ac080402b8056) (w 0x40616e82e705c2 0xd2057c0af008d 0x21dc08a820902f2 0x6bc038815503de)) (q (w 0x15e42a180af0032 0x1dc1b48649032e 0xb0c4d0826f0382 0x1d543a7871d111a) (w 0x3437882a5005e 0x7741158046806b 0xd410b801900e3 0x1a1c152802f0eaa))) (q (q (w 0x1c201ac00d0de2 0x1c600686f1054a 0x6bc0cb85790b99 0x85c10e80190c92) (w 0x1c240178755040a 0x64038875c80ef 0x4440aa4071805e 0x1c43aa40af853e)) (q (w 0xff444689a080e3 0x40a038c0710d0e 0x4561fe8103911a 0x71c03e803506e5) (w 0xb043ae89a10bfa 0x1c408a8071111a 0x1dc16180770e12 0x11c08780d8806b)))) (q (q (q (w 0x1abc4fb89bb0cce 0x6743fa807f0102 0x6f2038c709005e 0x1de03c81ff04fe) (w 0x85432485c30eb9 0xbc3ab8077040a 0x1c43aa8709006a 0x340384077801a)) (q (w 0x82038c0770282 0xb0c15f8205053e 0x19942ec402184de 0x1c2203bc205042a) (w 0x1dc1614079805e 0x1d7401a875700f2 0x1c63aa807104de 0xb2c2c181af01b5))) (q (q (w 0x1de381802f059e 0x16cc0d280eb03fd 0x40a03cc09f01b6 0x85c03c407f8172) (w 0xb24381802f00ee 0x1de39482cf0596 0x1ce203cc02f0e05 0x1ca40d685eb11da)) (q (w 0x1dc39682cf0596 0x84c03d407780f2 0x1084199831c80f3 0x2060e9813c80f7) (w 0xa32012c9370049 0x3444682c300d6 0x97414640db842e 0xb0444682c313d6)))))) (q (q (q (q (q (w 0x1aa4012800d042e 0x343544025801a 0x1f944fb8a1c81d7 0x7543214103801a) (w 0xbc3898205042a 0x18642fd82c3004a 0x138c23c827901fa 0x1ba401287130e2e)) (q (w 0xbc3878661001a 0xe0c1d0870681fb 0x24d2087c19905c6 0x43c284850707da) (w 0x52408f410f84ae 0x1c241ac80f30826 0x8f4098867f04c6 0x94389810f05fa))) (q (q (w 0x40c330871904ae 0xbc388829f01d6 0x59421f40f3889a 0xbec38483c9021f) (w 0x1e9c23785930182 0x44c4fd862708ee 0x1c5c07e84e304f2 0x1c4422684a701e6)) (q (w 0x1ba40128713053e 0x1c6412b8705001a 0xbc07581030cc2 0x27aa075c257057e) (w 0x3ce00686a90422 0xbc447683210599 0xf241d983b509a6 0x179c384806f087e)))) (q (q (q (w 0x105c209854b101e 0x1aec30085f5081a 0x1a7c253853d0a66 0x36406a87190e16) (w 0xd7400686e901d6 0x51c012802f0e26 0x190c4d6867f0e22 0xa7c102821501e6)) (q (w 0x198435482bf0586 0x1c2207ec00d005e 0x11bc21f84770c1e 0xc24177840d01e2) (w 0x203c40e85fb01ce 0x184430986190e1e 0x1c5c0f38105134e 0x35438c80250e26))) (q (q (w 0x1ba407580d90cc2 0x1c4407e826f001a 0x43a078c44d005e 0x1112081c491132a) (w 0x40c39285670b56 0x19840a283a48207 0x40c1534105805e 0xa7c33f81050e12)) (q (w 0x27ac16082af03a6 0x129c078828901e6 0x1c4c3548711089a 0xbc38c8705004a) (w 0x9607e80eb001a 0x9409289f30261 0x11c006802f0d52 0x56442286b4804b))))) (q (q (q (q (w 0xd6c08e402f82a6 0x3ae012818d007e 0x65a04fc025013d 0x940c540f1804a) (w 0x3f601281c281e7 0xaea081c02502e5 0xafa082c1fd036a 0x33c0b9826f0022)) (q (w 0x1bec1158121027e 0x94023871314a6 0x1d1c0758756821f 0x1dc037805881d7) (w 0x68420d844080b3 0x814075805906a2 0x9d413887890586 0x19440b9818904de))) (q (q (w 0x26dc06780690e8e 0x4c09f81411376 0x4843b286bd0146 0x27dc33781b10a92) (w 0x1c4c52986fb0456 0x94087868f008e 0x51c4db865080b3 0x484087868f00b2)) (q (w 0x120202cc9f70cde 0x33c13081710372 0x484002813f1376 0x1bec115819d0fea) (w 0x64023871314a6 0x7c2002c02500b2 0x9412f4019804a 0x1be012826080b3)))) (q (q (q (w 0x122a051c02509cd 0x940ce40eb804a 0x44e01281a2821f 0x208ac0250359) (w 0x1dc16c400180ee 0x47e03b8598823b 0x1692092c0771045 0x1dc00d413d80ee)) (q (w 0x51603b895a8037 0x15b20a9c07702f9 0x940e54155804a 0x5ae01281da82b3) (w 0x170a0b9c0771501 0x942ec4179804a 0x62601281de82fb 0x8320c5c0250c2d))) (q (q (w 0x9410c418d804a 0x666012861a832f 0xefa026c0250099 0x9401b419d804a) (w 0x68e03b83ca806f 0x90201fc025007d 0x1dc0c841a9804a 0x2de01280b68323)) (q (w 0x93a052c0250149 0x941aa41ad804a 0x1dc01280428363 0x1de01280908087) (w 0x24a048c0250159 0x940624093804a 0x3160128118815b 0x53a08cc0250571)))))))) (q (q (q (q (q (q (q (w 0x94050414f804a 0x11601280448143 0x9f2018c0250061 0x9414c41b3804a) (w 0x4ee012813a836b 0x26ba012c02510ed 0x3404541b7801a 0x2e00580488117)) (q (w 0x68a024c9a50b05 0x35c1d6801b04b2 0x122408f85e28037 0x55c07f819f0952) (w 0x27c26b833a81af 0x9e406a81a90206 0x19340a6866a81ff 0x1b60368014823f))) (q (q (w 0x55e15782ad1055 0x4443fa886d00dd 0x8ac0d28233021e 0x11d40fc81710d42) (w 0x63c0b0815d05a2 0x574168816104aa 0x58400686ec82c3 0x26920b0c04702ba)) (q (w 0x211414b418f8326 0x63c3dd844702e2 0x11c08a85a9134a 0x5840df80690b2e) (w 0xa942d0411582ba 0x63e088811b03da 0xa41a882bd0fd5 0x2843978737099a)))) (q (q (q (w 0x16a444085a1029e 0x11c02b840d083a 0x27c2d9818f0816 0x4542cb81a50ff2) (w 0x58416982d50d42 0x26dc1b9402982ba 0x1fe40a7818f0e5e 0x11c02b85a91102)) (q (w 0x1a842cb82dd034a 0xa40ae8161037e 0x50414f81f48053 0x8cc115811102b6) (w 0x4c0144057834a 0x53e14f8200822b 0x22a0adc3c901d5 0x26ec1a7415d843a))) (q (q (w 0xf7c0d441618666 0x6a20c7c655143e 0x1ec3fc83df09c6 0x10840c783331516) (w 0x11c0a6800d0096 0x9e4051869480f7 0x11c03d8a130d26 0x1ee006804b0292)) (q (w 0x40a0c7c67b0b05 0x60611582010302 0x19fc55489ab13c9 0x2da0c9c07b0292) (w 0xd64234835308ee 0x341028abb03d6 0x160c55489ab061a 0x9bc0d98046833f))))) (q (q (q (q (w 0x33c034819f0586 0x46c09f8141136e 0x1ec0c9800d0096 0x64c0a481608327) (w 0x1b40ab800a82c3 0x2aa4210811b050a 0x1ec0a681611346 0x199a005c42d0192)) (q (w 0x1084147406180c2 0xd40ba875680db 0x1b432487090eaa 0x23453b85830eba) (w 0x1b6005811b027e 0x1a1c0a380a70c91 0x1b6005806100da 0x4c4023829b0b51))) (q (q (w 0x34088804b1376 0xfa429f407b8666 0xafc16185a3012a 0x8ac081826f04f2) (w 0x33c07486a1008e 0x12c03d813f0282 0x1b40058061001a 0x19fa03dc98f0666)) (q (w 0x1a3a046c643028e 0x62a04ac651028e 0x5d434640a784f2 0x1ec046863b0d2a) (w 0x1952064c00b00c2 0x11c06586570142 0x32e21f8443081a 0x3dc045821f0ff5)))) (q (q (q (w 0x3240a380cb07d2 0x23403681e50972 0x326005806100f6 0x39401588c502ed) (w 0x2c03080c9012a 0x1a0a064c07b00da 0x1840648645028e 0x1cea064c07b0016)) (q (w 0x61c13c80470146 0x12c16e83ff0792 0x1b40058061001a 0x34146826a8197) (w 0x2fc08080f7055a 0x32c11881e507d2 0x1ee03d806d0192 0x32632b81470d29))) (q (q (w 0x195207bc3c90145 0x15fa0abc693028e 0x4c0048029042a 0x8140bc4013801e) (w 0xa34365890f0586 0x14542cf8167002a 0x341f480bf0202 0x8c405c8a770842)) (q (w 0x40636e81828053 0x85c04a80a10149 0x32408081570116 0x32c014808d008e) (w 0x2c030807b0b06 0x1b421f840d0886 0x2340158440811b 0x1a32015c06d0196)))))) (q (q (q (q (q (w 0x8140be864f028e 0xd9404a80c90116 0xfa405f802b06a2 0x2c0308029011a) (w 0x32c03d858300da 0x21740e981fe8017 0x29e410a807d009e 0x32c00580298cf6)) (q (w 0x2e036807b0b06 0x58a015c9130d8d 0x4a416f404f82e6 0x4344b14061857e) (w 0x944085810707de 0x38c3f2888d057e 0x21e2036c00b050e 0x1f9415880610252))) (q (q (w 0x38c15f82c303b2 0x100435740618fce 0xa9426e840d0826 0x4442d081310456) (w 0xa2c2d187f90522 0x12c023806d00c2 0x1f9402889bb001a 0x18600580e30fce)) (q (w 0x1ee13780f7068d 0x1ec38b82690d25 0x33203dc7fd0222 0xa4434a408d87d6) (w 0xccc32b875d0296 0x1f940308023011a 0x2c3f380e300da 0x236203816c8047)))) (q (q (q (w 0x46c3fe828b00f5 0x18401187e50fce 0x12c005804700da 0x23c21f400b801a) (w 0x107420582d30047 0x1b6088814e80c3 0x243a03dc2850dbd 0x3aa047c2af055a)) (q (w 0x1dfc0598133081a 0xf240638107043a 0xa1c15d8097148a 0x2560478063121e) (w 0x41c04a80df0b51 0xa1c06382bb012e 0x23c02e8063121e 0x2b0c003891c812b))) (q (q (w 0x4bc09c840d02b6 0x243c10e80c70efe 0x2540478ac30576 0xa1c4d5890e800f) (w 0x30c4304007800e 0x1e0478095000e 0x4fc0558011025d 0x65a008c07b022e)) (q (w 0x1643c18171128a 0x1be406a826f0ba6 0x25600680f10b12 0x1dfc075840d0815) (w 0xdc3ba80950a22 0x18c03d8117064e 0xddc008805d00ca 0x17041e887e905de))))) (q (q (q (q (w 0x19b409380d5013e 0x1be4043842d000e 0xafa003c00b001a 0x13ac0274011811e) (w 0x120c24281510f0a 0x7041fe877f06c6 0x243c1e780c1032e 0x9bc14582870f06)) (q (w 0x19b43f786110022 0x193c0a6809f01e6 0x21c3b086b9000e 0x1b8433640078016) (w 0x1a340a5864f0292 0x1dfc0268007800e 0x193c00380ac8023 0x814042404f8dc2))) (q (q (w 0x243a02ec28b0b2a 0x18e15f850904a6 0x14602880bb0b51 0x165415f81d900c5) (w 0xd1c02840638516 0x1d143f2897b0fce 0xf240318783079e 0x20c2c1404f809e)) (q (w 0xe1407483c280a3 0x66c1a389a480c7 0x1b942d440038006 0xf24093800300c6) (w 0x44001c04f085a 0x66403f868c8023 0x1c3c28011042e 0x4d43bf40038006)))) (q (q (q (w 0x35401b804d0eea 0x1c2168745024e 0x13c336800d0df2 0x6443c240118006) (w 0x34c06880f90002 0x1cc11588a300de 0x1ae43ba804702f6 0x3437c80070ec2)) (q (w 0x1714388804f0cda 0x160c078858901e6 0x81c0d340658006 0x11dc47e80b7028a) (w 0x9bc13a82710a16 0x11c067822b0d8e 0xc8c2d48123066e 0xf241eb83dd00c6))) (q (q (w 0x4d43bf81e306b2 0x21bc2c4806508c2 0x3c42e285f50b66 0x1ae4079809f0226) (w 0x3437c80070ec2 0x160c27a804f0cda 0xe38880110006 0x3cc308809b0b25)) (q (w 0x1e0c00686f90f0a 0xe027866d0006 0x1e00e801f02b1 0x6d2008c47b0279) (w 0xb34018401d848e 0x1be412286fa803f 0x160a018c6e90cfa 0x1a4101404f83fe))))))) (q (q (q (q (q (q (w 0x1960b980bc80c7 0x1ce38b82350e11 0x23f203dc2350bb9 0x1ba03fc45308aa) (w 0x24438c4083852a 0x21638b87110e26 0x23e0d584ad093d 0x2561c183e50e0d)) (q (w 0x141204bc3ed0c45 0xddc4a5409b861e 0x592052c7070812 0x160a055c43f0806) (w 0xc943c140ad80e2 0xb6c16880dc8167 0x3fc33040b785ae 0x75442b86a28177))) (q (q (w 0x6644486430032 0x2ac0c283f702c9 0x6600c8712817b 0x2fe22088d106e9) (w 0x1bc13781710209 0x150c08787f50206 0xc3aa40c181e2 0x26a405c89ec8007)) (q (w 0x5ec04182288173 0x89415081dc8107 0xf2405586428187 0x198405387168157) (w 0xafa053c70f0e26 0x44414f813f01da 0x31e115829b073e 0x4fa021c043111d)))) (q (q (q (w 0x9bc06782bf00da 0x1b611588a300de 0x8140a080af0581 0x15e4012818900d2) (w 0x168a012c1af01e2 0x19ba037c0e113e2 0x2be002859f13e6 0x50c01f83c9068d)) (q (w 0xfe14280ef0666 0x23604681690375 0x15ea064caab0369 0x27c409840cb80fa) (w 0x138c03240cd827e 0x1c5c0398247084e 0x1fbc05a870b0e32 0x1960798611013e))) (q (q (w 0x123411081cf02dd 0x5ec066858280e7 0x1c5c064804101c6 0x602020c70f0e26) (w 0x24b42de80cf0222 0x165c23c860e81a3 0x34e28a806f0ff2 0x34c06ec0c70b05)) (q (w 0x17d407885430b12 0x20c14d40d381e6 0x33c2c180690f46 0x24b437281410fce) (w 0x16c02680d30246 0x16244dd80410456 0x43c30385db01e2 0x162c55a40418006))))) (q (q (q (q (w 0xd641e78243057a 0x1ec115805b009a 0x16cc02080b5003a 0x43c303809f0fde) (w 0x11dc0aa87e28083 0x13d404d850506ee 0x1ec27080a880f7 0x49408e85b70c16)) (q (w 0xe4415580a50606 0x6d407d88fb0792 0x1fbc385871303c2 0x220c0878607013e) (w 0x26a03dc3ab0226 0x165c1bb84471126 0x14544dd86e5008a 0x43c303804d0792))) (q (q (w 0x14068859e808b 0x31c2c18515008a 0x150c2c4807b0456 0x16001804101e2) (w 0x9641908007003d 0xad447d83cd0036 0x6d407d82f30f2a 0x16cc385870f0e26)) (q (w 0x176c017809f0fde 0xaf406b4007821e 0xb0c0a0820500d2 0x1b1c0c0826f0222) (w 0x23ec1c883cd0036 0x16cc026835900fe 0x3c42c4809f0fde 0x2ba00dc0f30bea)))) (q (q (q (w 0x6c55383d10dca 0xbc00380c70b06 0x10427a8005016a 0x162404f85c10006) (w 0x43c2ed80f10a86 0x29440218a3a800b 0x4ac2c189cf035e 0x1ab43ab80710ea6)) (q (w 0xc006874f0e12 0x44c441810f0bb6 0x1f440984005800a 0x32400e83c90fce) (w 0x5c424c4007836a 0x3c42c4844d00da 0x160a003c005000e 0x8ec4c780690032))) (q (q (w 0x26ec09886a10282 0x15e404f85b30646 0x6607985f501e2 0xf2400c805d0189) (w 0x17d438981b501f6 0x57c0a0401981e6 0xbbc332834d00d2 0x160c0b884750196)) (q (w 0x113400180c700da 0x150c2c4809f0b66 0x14003801901e2 0x1c2403880dc800b) (w 0x3c42c48543000a 0x145409840058006 0x492003c9bb0476 0xe4427b82ab151a)))))) (q (q (q (q (q (w 0x43c30380fd02d6 0xec200cc1131106 0xd0c321849d043a 0x11dc00c835106b6) (w 0x1c2c18283111e 0x220c08785db001a 0x784387870b0226 0xeac04f87ef084e)) (q (w 0x6e00683a68033 0x1c5c01a80190005 0x160c06780cc8033 0x6405a81f300aa) (w 0x1704001870f0e2e 0xb0200cc035013e 0x5c410b801b00a6 0x64063806d0b06))) (q (q (w 0x3c42a185890006 0x223404082c08033 0x190a00ec2170036 0x263c1e48661035a) (w 0x4c435088c10fce 0x25c01f89bb012a 0x7cc14180b508ee 0x160c2ed800d0e1e)) (q (w 0x160c063810f003a 0x150c00c8035003a 0x6600180f10b12 0x198401f81310fcd) (w 0x19438c84e30b26 0xd423084b90e2e 0x3cc308801900e6 0x85c51180328033)))) (q (q (q (w 0x31c036858302e2 0x16242a18019003f 0x11c002800301e2 0x660bd8024800b) (w 0x6c410281b70581 0xc400686f10df6 0x1438080030de2 0x14443204031801a)) (q (w 0x28c07e826f06b6 0x19f408d813f073a 0xce00686ff0232 0x54c1178a050131) (w 0x23c09b80250186 0x7437b81f70b06 0x181c00686f300e6 0xcc0898883021e))) (q (q (w 0x1bc437487010062 0x11c00680050006 0x129c2098226800b 0x6e00d8582804b) (w 0x1b2018c1a5035e 0x150c2c480c709da 0x11e4141403381e2 0xcc389870f0e2e)) (q (w 0xd608785db001a 0x19b201fc1e7014d 0x10fa020c78301ce 0x1eb201ec3fb007a) (w 0x11e4271818d0156 0x1c6438787170b06 0xdd2021c713000e 0x231422183c50616))))) (q (q (q (q (w 0x168a022c0e307d6 0x2bc2d4859700be 0xd42c186e513e6 0x27dc07a810f0bb6) (w 0x14e1ae8154809b 0x134023405588f2 0x1160ca8045016a 0x543fc80530b51)) (q (w 0xa4037851508f2 0x8ac2c1805b0dca 0x11c4dd8043006a 0x43c30380f30c22) (w 0xc7c22b809c802b 0x4dc26d84df08ce 0x111c02d817f11da 0x34115806d0212))) (q (q (w 0x220c30380f10b12 0x43c2ed802f0226 0x27c2e082f30082 0xd610a85828053) (w 0x2d401f8029008d 0x18200ac045002a 0x21f426583770236 0x11c387822b0122)) (q (w 0x1ddc3bd87750efa 0x43c3038045002a 0x2e42c14015801a 0x2224044403f8d16) (w 0xf2401b40418c86 0x103405a80cf087e 0x160c1cb8007019a 0x1c44321804106ba)))) (q (q (q (w 0x8a003c7130e32 0xaf2011c00d083a 0xde220835100c6 0x59420d86dd0341) (w 0x5c405a8057006e 0xcc03680390b06 0x150c2c4809f0b66 0x188405e800701e2)) (q (w 0xaa003c0f30bea 0x19ac0bc80d5040a 0x1ddc3ba877d0c9a 0xe400380b50e1e) (w 0x162405e803d008e 0xd741cb400781e2 0xae05f8645081a 0x2cc13c80310cc1))) (q (q (w 0x7a40a180cf00b2 0x24c116883900d2 0x160c045815d040a 0x15e403a80db0046) (w 0xc600680f10b12 0x1c5a00ec01d0b05 0xce05a81e70176 0x160a01bc0570119)) (q (w 0x27cc2c1404180fa 0x11653c85828087 0x160a029c9b70b05 0x794013405794ee) (w 0x1661c78582804f 0x160a02dc0790b05 0x3042c140138026 0x17e057858280bb))))))))) (q (q (q (q (q (w 0x452030c6e50b05 0x21a007c009001e 0x37c09840638016 0xf440a081430cc2) (w 0x1c4c15a82f300d2 0x13a032c70f0e12 0x132027c0350082 0x63c446828d003a)) (q (w 0x47a037c00d006a 0x2b4032804d0052 0x1bc04f85c10b66 0x74023800500c6) (w 0x74c016805a8053 0x46c0a1885d0f52 0x104022818f0242 0xb6030805100a6))) (q (q (w 0x17c18f80010021 0xd2422b838d06fa 0x136c26f846707a2 0x111c179817f026e) (w 0x181c2ed85bf00c2 0x16cc0898883021e 0xfa000c22b013e 0x1df43bb811f004a)) (q (w 0x1b401780008023 0x43c2ed80f10b12 0xb43328011008e 0x18842df85b300ca) (w 0x3cc087809f003a 0x2b400180630052 0x2040274001800a 0x4601a8045111a)))) (q (q (q (w 0x16240f980c70e1d 0x18c02380f10a86 0x60018001000a 0x10c27c80570d41) (w 0x76384803b0162 0x1b40b882c50091 0x2c0308047089a 0x4400e80f10b12)) (q (w 0x2c2008c001000a 0x21428889e5135a 0xafc161829f03b2 0x1c5c38c80a304de) (w 0x150c06382470e12 0xc00580f10b12 0x2e02380050022 0xd34105832d0b75))) (q (q (w 0x183c4ee8431072e 0x1c6438980fb00ee 0x1cc27a80030e12 0x18842fa85c50002) (w 0x2c04f85b301e6 0x76002801100c6 0x74012c0c7008d 0x162400188f900d2)) (q (w 0x7600880f10a86 0x3ec33f8413072d 0x9438487190e26 0x40398003003a) (w 0x162407986210bea 0x4400580f10a86 0x402580048003 0xc400a4001801a))))) (q (q (q (q (w 0x15439740038002 0x64009801b041e 0x1cac39b87270e76 0xc004800f0e0a) (w 0x5c422684990007 0x16078858900da 0x11c0ce8a2f0145 0x3cc2fa86210042)) (q (w 0x1c5c3888713094e 0x11c00280010e32 0x2603a8000800b 0x11c0b280e50065) (w 0x1400182230012 0x162400f40098002 0x12005c0f10a86 0x28a008c00100ea))) (q (q (w 0xf243c187850166 0x594023843f0016 0xc00080050446 0x11a002c0110012) (w 0x1c1439580b70016 0x1b6a001c003000a 0x1c942f9400580b2 0x17d43108477072e)) (q (w 0x113401c80f302aa 0xd7438880010006 0x1c05e87130c86 0x2638c80010006) (w 0x50402e89910589 0x36408880d5004e 0x113411580390402 0xa94023803d001a)))) (q (q (q (w 0x1c3c2866d0d1a 0x2f401e80230012 0x12005c0010006 0x1b4063803702e2) (w 0xe407885890a86 0x11c0008003089a 0xc00380bd0016 0x31a002c0090002)) (q (w 0x1e07885890a86 0xc000806b0009 0x1cbc16e802a800b 0x4c00380468013) (w 0x1cac382873b0012 0x1407986210bea 0x6400d40078002 0x1cac003812d0e4e))) (q (q (w 0xc002800f0e0a 0x103405087008007 0x19c33e8017087e 0x1ba437f8047001a) (w 0x1600680030002 0x5c21f840d0275 0xa94023800d00ce 0x1c04033867d0dd2)) (q (w 0x3400186f90df6 0x1bb4002806b0002 0x800d0006 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h79 h80 h84 h95 h96 h109 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2260842 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),Z2273,Z3832⟩,⟨(R u79 Z343 79),Z1424,Z2656,Z3947⟩,⟨Z594,(R Z1795 u103 103),(R Z3096 u59 59),(R Z4049 u126 126)⟩,⟨Z938,(R Z2089 u45 45),Z3574,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨Z113,Z1235,(R u109 Z2364 109),Z3873⟩,⟨(R Z405 u80 80),Z1507,(R (R Z2724 u55 55) u61 61),(R Z3986 u93 93)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u39 Z1868 39),(R u63 Z3246 63),Z4088⟩,⟨(R u18 Z986 18),(R u98 Z2157 98),Z3637,(R u18 Z986 18)⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1299 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3901⟩,⟨Z472,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2881 u55 55),(R Z4011 u121 121)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1949 98),Z3337,Z4117⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3722,Z1076⟩⟩,⟨⟨Z281,(R Z1367 u59 59),Z2594,(R Z3924 u93 93)⟩,⟨(R u79 Z544 79),(R u98 Z1735 98),Z2965,Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),Z2029,Z3496,(R Z4143 u117 117)⟩,⟨(R u82 Z1120 82),Z2243,Z3794,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1188,(R u125 (R u109 Z2321 109) 125),Z3840⟩,⟨Z378,(R u96 Z1433 96),Z2671,Z3953⟩,⟨(R Z613 u80 80),Z1824,(R (R Z3120 u123 123) u128 128),(R Z4056 u93 93)⟩,⟨Z961,Z2117,Z3579,Z4163⟩⟩,⟨⟨(R u65 Z126 65),Z1247,(R u63 (R u39 Z2390 39) 63),Z3877⟩,⟨(R u1 Z426 1),Z1520,Z2756,Z3995⟩,⟨Z703,Z1905,(R u63 Z3267 63),(R Z4093 u117 117)⟩,⟨Z1027,(R u98 Z2163 98),Z3654,Z1027⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2511,Z3909⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4015 u126 126)⟩,⟨Z790,(R (R u39 Z1979 39) u55 55),Z3392,(R Z4121 u121 121)⟩,⟨(R u18 Z1087 18),Z2223,Z3760,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨(R u79 Z551 79),(R u98 Z1740 98),Z2977,(R Z4034 u93 93)⟩,⟨(R u82 Z910 82),Z2053,Z3515,(R Z4147 u121 121)⟩,⟨Z1141,Z2255,Z3803,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1210 96),Z2343,Z3858⟩,⟨Z385,Z1453,Z2681,(R Z3958 u121 121)⟩,⟨Z618,(R u98 Z1836 98),Z3194,(R (R Z4060 u93 93) u117 117)⟩,⟨(R Z966 u84 84),(R u34 Z2128 34),Z3594,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1256,Z2453,Z3883⟩,⟨(R u65 Z441 65),(R (R Z1551 u93 93) u126 126),Z2768,Z4002⟩,⟨(R Z719 u80 80),(R u34 Z1916 34),Z3317,(R Z4097 u121 121)⟩,⟨Z1039,(R Z2191 u59 59),Z3684,Z1039⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z515,(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),Z4020⟩,⟨Z830,Z2011,Z3437,Z4134⟩,⟨(R u82 Z1103 82),Z2230,Z3764,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1397,(R (R Z2642 u119 119) u123 123),(R Z3937 u121 121)⟩,⟨(R u79 Z557 79),(R u39 Z1751 39),Z3007,Z4041⟩,⟨Z917,Z2057,Z3538,(R Z4151 u126 126)⟩,⟨(R Z1154 u55 55),Z2259,Z3817,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1222 96),(R u109 Z2356 109),Z3862⟩,⟨Z398,(R Z1470 u61 61),(R Z2699 u84 84),Z3982⟩,⟨(R u79 Z646 79),(R u98 Z1840 98),(R Z3200 u61 61),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3620,(R u18 Z974 18)⟩⟩,⟨⟨Z159,Z1288,Z2460,Z3895⟩,⟨(R u65 Z449 65),(R u96 Z1643 96),Z2859,(R Z4007 u117 117)⟩,⟨(R Z723 u80 80),(R u98 Z1942 98),Z3328,(R Z4101 u126 126)⟩,⟨Z1052,Z2198,Z3699,Z1052⟩⟩,⟨⟨Z249,Z1349,(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨(R Z534 u15 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2019 39),Z3488,(R Z4138 u121 121)⟩,⟨(R u82 Z1113 82),Z2239,Z3784,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1404,Z2652,Z3942⟩,⟨Z575,Z1770,Z3086,(R Z4045 u117 117)⟩,⟨Z934,Z2067,Z3543,(R Z4155 u121 121)⟩,⟨Z1167,Z2267,Z3828,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u125 (R u109 Z2308 109) 125),Z3833⟩,⟨(R Z349 u103 103),(R u96 Z1426 96),Z2664,Z3948⟩,⟨Z599,Z1799,Z3117,(R Z4051 u93 93)⟩,⟨Z940,(R u109 Z2091 109),Z3575,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z115 65),Z1236,Z2368,Z3874⟩,⟨Z406,Z1509,(R (R Z2726 u55 55) u61 61),Z3990⟩,⟨(R u109 (R u79 Z659 79) 109),(R Z1877 u45 45),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4090⟩,⟨Z995,(R u98 Z2158 98),Z3639,Z995⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3902 u93 93)⟩,⟨Z486,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2883 u55 55),(R Z4012 u121 121)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z1959 39),Z3339,Z4118⟩,⟨(R u18 Z1077 18),(R (R Z2219 u111 111) u123 123),Z3756,(R u18 Z1077 18)⟩⟩,⟨⟨Z287,Z1375,Z2597,Z3927⟩,⟨(R u79 Z545 79),(R u98 Z1736 98),Z2966,(R Z4031 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3498,(R Z4144 u117 117)⟩,⟨(R u82 Z1121 82),Z2250,Z3799,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1189,(R (R u109 Z2324 109) u111 111),Z3847⟩,⟨Z379,(R u96 Z1439 96),Z2673,Z3955⟩,⟨(R Z614 u80 80),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨Z962,(R u34 Z2122 34),Z3589,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R u63 (R u39 Z2399 39) 63),Z3880⟩,⟨(R u65 Z434 65),(R Z1521 u32 32),Z2761,Z3996⟩,⟨Z704,(R u34 Z1906 34),(R u63 Z3269 63),(R Z4094 u117 117)⟩,⟨Z1032,Z2170,Z3665,Z1032⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),Z2512,Z3911⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),(R Z4016 u126 126)⟩,⟨Z792,(R (R u39 Z1982 39) u55 55),Z3399,Z4122⟩,⟨(R u18 Z1089 18),Z2224,Z3761,(R u18 Z1089 18)⟩⟩,⟨⟨Z303,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨Z554,(R u98 Z1742 98),Z2978,Z4036⟩,⟨(R u82 Z912 82),Z2054,Z3517,(R Z4148 u121 121)⟩,⟨Z1150,Z2256,Z3806,Z1150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1211,Z2345,Z3859⟩,⟨Z386,Z1455,Z2690,Z3959⟩,⟨Z624,(R u98 Z1837 98),Z3197,(R Z4061 u93 93)⟩,⟨(R Z967 u84 84),(R u34 Z2131 34),Z3596,(R Z967 u84 84)⟩⟩,⟨⟨Z139,Z1259,Z2456,Z3884⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2779,Z4004⟩,⟨(R Z720 u80 80),(R u34 Z1922 34),Z3318,(R Z4098 u121 121)⟩,⟨Z1043,(R Z2193 u59 59),Z3686,Z1043⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),(R Z3915 u121 121)⟩,⟨Z520,(R u98 (R u65 Z1692 65) 98),Z2920,Z4021⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2013 39),Z3439,Z4135⟩,⟨(R u82 Z1107 82),Z2233,Z3765,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1398,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨Z562,(R u39 Z1763 39),(R (R Z3016 u121 121) u126 126),Z4042⟩,⟨Z922,(R Z2059 u103 103),Z3539,(R Z4152 u126 126)⟩,⟨(R Z1155 u55 55),Z2261,Z3823,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1223 96),(R u109 Z2357 109),Z3864⟩,⟨(R Z400 u80 80),(R Z1471 u61 61),Z2706,Z3983⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1841 98),(R Z3201 u61 61),Z4082⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3632,(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R u18 Z1290 18),Z2472,Z3896⟩,⟨(R u65 Z450 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2871,(R Z4008 u117 117)⟩,⟨(R u79 Z761 79),(R u98 Z1943 98),Z3331,(R Z4102 u126 126)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2200,Z3703,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z261,(R Z1363 u59 59),(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨(R u79 Z539 79),(R u98 Z1730 98),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2020 39),Z3489,Z4139⟩,⟨(R u82 Z1114 82),Z2240,Z3787,(R u82 Z1114 82)⟩⟩,⟨⟨Z332,Z1410,Z2653,Z3943⟩,⟨Z587,Z1780,(R Z3092 u59 59),Z4046⟩,⟨Z935,Z2074,Z3553,Z4156⟩,⟨(R Z1176 u95 95),Z2268,Z3829,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u109 Z2309 109),Z3835⟩,⟨Z353,(R u96 Z1427 96),Z2665,Z3950⟩,⟨Z601,(R u34 Z1802 34),(R (R Z3118 u123 123) u128 128),(R Z4052 u93 93)⟩,⟨Z941,(R u109 Z2103 109),Z3577,(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨(R u65 Z117 65),Z1242,Z2370,Z3875⟩,⟨(R u1 Z421 1),Z1510,Z2753,Z3991⟩,⟨Z671,(R u109 Z1887 109),(R u63 Z3265 63),Z4091⟩,⟨Z1023,(R u98 Z2160 98),Z3641,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),(R (R Z2487 u80 80) u128 128),Z3905⟩,⟨Z491,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2884 u55 55),Z4013⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z1965 39),Z3341,(R Z4119 u117 117)⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3758,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,(R Z1388 u95 95),Z2598,Z3929⟩,⟨Z547,(R u98 Z1737 98),Z2969,Z4032⟩,⟨(R u82 Z902 82),Z2051,Z3500,Z4145⟩,⟨Z1129,Z2252,Z3800,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,Z2329,Z3849⟩,⟨Z382,(R Z1444 u84 84),Z2678,(R Z3956 u117 117)⟩,⟨(R Z616 u80 80),(R u98 Z1827 98),(R Z3123 u128 128),(R Z4058 u93 93)⟩,⟨Z963,(R u34 Z2125 34),Z3591,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1251,Z2435,Z3881⟩,⟨(R u65 Z437 65),(R u96 Z1538 96),Z2762,Z3999⟩,⟨Z716,(R u34 Z1910 34),(R u63 Z3270 63),Z4095⟩,⟨Z1037,Z2179,Z3680,Z1037⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),(R (R Z2539 u117 117) u121 121),Z3912⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z4017⟩,⟨Z795,(R (R u39 Z1983 39) u55 55),Z3422,(R Z4123 u126 126)⟩,⟨(R u18 Z1094 18),Z2228,Z3762,(R u18 Z1094 18)⟩⟩,⟨⟨Z306,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3935 u117 117)⟩,⟨(R u79 Z555 79),(R u98 (R Z1745 u66 66) 98),Z2989,Z4037⟩,⟨(R u82 Z914 82),Z2055,Z3521,Z4149⟩,⟨(R Z1151 u55 55),Z2257,Z3810,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1216 96),Z2348,Z3860⟩,⟨Z389,Z1464,(R Z2696 u84 84),(R Z3960 u126 126)⟩,⟨Z626,(R u98 Z1838 98),(R Z3198 u61 61),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3601,(R u18 Z971 18)⟩⟩,⟨⟨Z146,Z1264,Z2458,Z3885⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2795,Z4005⟩,⟨(R Z721 u80 80),(R u98 Z1932 98),Z3325,Z4099⟩,⟨Z1044,(R Z2195 u59 59),Z3688,Z1044⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u34 (R u18 Z2560 18) 34),Z3916⟩,⟨Z522,(R u98 (R u65 Z1694 65) 98),Z2921,Z4023⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2014 39),Z3469,(R Z4136 u117 117)⟩,⟨(R u82 Z1108 82),Z2235,Z3773,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1402,(R (R Z2646 u119 119) u123 123),(R Z3939 u126 126)⟩,⟨Z565,(R u39 Z1764 39),Z3071,Z4043⟩,⟨Z924,(R Z2060 u103 103),Z3540,(R Z4153 u117 117)⟩,⟨Z1158,Z2262,Z3826,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1228 96),(R u109 Z2359 109),Z3866⟩,⟨(R Z401 u80 80),(R Z1473 u61 61),(R (R Z2721 u55 55) u61 61),Z3984⟩,⟨(R u109 Z651 109),Z1852,(R u63 Z3235 63),Z4085⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),Z3633,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1293 18),(R (R Z2482 u111 111) u128 128),Z3899⟩,⟨(R u65 Z452 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2872,Z4009⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1944 98),Z3333,Z4115⟩,⟨(R (R Z1074 u93 93) u117 117),Z2205,Z3716,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z275,(R Z1364 u59 59),(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨Z542,(R u98 Z1731 98),(R (R Z2935 u59 59) u61 61),Z4028⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2021 39),Z3491,(R Z4140 u126 126)⟩,⟨(R u82 Z1115 82),Z2241,Z3789,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1414,Z2654,Z3944⟩,⟨Z588,Z1792,(R Z3093 u59 59),(R Z4047 u121 121)⟩,⟨Z936,Z2080,Z3561,(R Z4157 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2270,Z3830,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1186,(R u125 (R u109 Z2312 109) 125),Z3837⟩,⟨Z377,(R u96 Z1432 96),Z2670,Z3952⟩,⟨(R Z612 u80 80),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),(R Z4054 u93 93)⟩,⟨Z960,(R Z2114 u121 121),Z3578,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1245,(R u63 Z2388 63),Z3876⟩,⟨(R u1 Z424 1),Z1519,Z2755,Z3992⟩,⟨Z688,(R (R Z1901 u103 103) u117 117),(R u63 Z3266 63),Z4092⟩,⟨Z1025,(R u98 Z2161 98),Z3644,Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1322 82),Z2499,Z3907⟩,⟨Z497,Z1659,Z2904,Z4014⟩,⟨Z788,(R u39 Z1969 39),Z3349,Z4120⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3759,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨(R u79 Z550 79),(R u98 Z1739 98),Z2972,(R Z4033 u126 126)⟩,⟨(R u82 Z903 82),Z2052,Z3503,Z4146⟩,⟨Z1140,Z2254,Z3801,Z1140⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1201,Z2341,Z3854⟩,⟨Z383,Z1449,Z2679,Z3957⟩,⟨(R Z617 u80 80),(R u98 Z1828 98),Z3188,(R Z4059 u93 93)⟩,⟨(R Z964 u84 84),(R u34 Z2126 34),Z3593,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1254,Z2446,Z3882⟩,⟨(R u65 Z440 65),(R u96 Z1540 96),Z2767,Z4000⟩,⟨(R Z718 u80 80),(R u34 Z1911 34),(R u63 Z3272 63),Z4096⟩,⟨Z1038,Z2185,Z3683,Z1038⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2541,(R Z3913 u117 117)⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4018 u93 93)⟩,⟨(R (R Z801 u15 15) u32 32),(R (R u39 Z1984 39) u55 55),Z3432,Z4133⟩,⟨(R u18 Z1095 18),Z2229,Z3763,(R u18 Z1095 18)⟩⟩,⟨⟨(R u39 Z307 39),Z1394,(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨(R u79 Z556 79),Z1746,Z2991,Z4039⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2056,Z3536,Z4150⟩,⟨(R Z1153 u55 55),Z2258,Z3813,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1217 96),Z2349,Z3861⟩,⟨Z391,(R Z1469 u61 61),(R Z2697 u84 84),Z3981⟩,⟨(R u79 Z645 79),(R u98 Z1839 98),(R Z3199 u61 61),(R Z4063 u93 93)⟩,⟨(R u18 Z973 18),(R u98 Z2145 98),Z3613,(R u18 Z973 18)⟩⟩,⟨⟨Z158,(R (R Z1286 u93 93) u121 121),Z2459,Z3886⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),(R (R Z2804 u117 117) u126 126),Z4006⟩,⟨Z722,(R u98 Z1937 98),Z3327,Z4100⟩,⟨Z1046,(R Z2196 u59 59),Z3697,Z1046⟩⟩,⟨⟨(R u65 Z237 65),Z1342,(R u34 (R u18 Z2561 18) 34),(R Z3917 u126 126)⟩,⟨Z528,(R u98 (R u65 Z1695 65) 98),Z2922,Z4025⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2016 39),Z3471,Z4137⟩,⟨(R u82 Z1109 82),Z2236,Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1403,Z2647,Z3941⟩,⟨Z574,Z1766,Z3085,Z4044⟩,⟨Z926,Z2064,Z3542,Z4154⟩,⟨Z1161,Z2266,Z3827,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1231 u84 84),(R u109 Z2362 109),Z3868⟩,⟨(R Z403 u80 80),Z1500,(R (R Z2722 u55 55) u61 61),(R Z3985 u93 93)⟩,⟨(R u109 Z653 109),(R u39 Z1855 39),(R u63 Z3236 63),Z4086⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3635,(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1297 18),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3900⟩,⟨Z471,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2880 u55 55),Z4010⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1948 98),Z3335,Z4116⟩,⟨(R (R Z1075 u93 93) u117 117),Z2211,Z3719,(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨Z277,(R Z1366 u59 59),(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨(R u79 Z543 79),(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,Z3495,Z4142⟩,⟨(R u82 Z1119 82),Z2242,Z3792,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1421 96),Z2655,(R Z3945 u93 93)⟩,⟨Z590,(R Z1794 u103 103),(R Z3094 u59 59),Z4048⟩,⟨Z937,(R Z2086 u45 45),Z3572,(R Z4158 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,Z3831,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
