import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2573450 : Store4 := (node (node (node (node (node (lf 155659) (lf 127007083520135) (lf 1693419987324829752) (lf 155659)) (node (lf 47830433718291) (lf 1744981) (lf 3293509) (lf 47830433718291)) (node (lf 1532075) (lf 14966939803) (lf 117657945423896) (lf 1532075)) (node (lf 101167352037526) (lf 136355549880520) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7305658333200028598407) (lf 1663051) (lf 8389500989) (lf 7305658333200028598407)) (node (lf 101715631349911) (lf 1540278906820018198) (lf 3375457) (lf 101715631349911)) (node (lf 1062952877965000844) (lf 15101304989) (lf 1753174) (lf 1062952877965000844)) (node (lf 136351858475160) (lf 200119438647372) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 10537279629) (lf 183623408467982) (lf 3482023) (lf 10537279629)) (node (lf 121508719763613) (lf 53332287332377) (lf 3285391) (lf 121508719763613)) (node (lf 62126769446929) (lf 1585320401323098192) (lf 117660227125306) (lf 62126769446929)) (node (lf 12953559227) (lf 1657386792527921232) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638256168252850316) (lf 1080987069898653896) (lf 3326259) (lf 7674638256168252850316)) (node (lf 56628003282983) (lf 136904298930377) (lf 3244411) (lf 56628003282983)) (node (lf 102266796662930) (lf 1612345848116068390) (lf 136353804124246) (lf 102266796662930)) (node (lf 106115288670369) (lf 134156727763122) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1204363) (lf 126458200121478) (lf 136905574121656) (lf 1204363)) (node (lf 100615582834835) (lf 14832804051) (lf 3359055) (lf 100615582834835)) (node (lf 11745452171) (lf 122060556288154) (lf 136349643374616) (lf 11745452171)) (node (lf 35737953558553) (lf 15906463915) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 109961364447366) (lf 6241755211) (lf 139104664527069) (lf 109961364447366)) (node (lf 7969822190145161576596) (lf 999917878962176150) (lf 3514795) (lf 7969822190145161576596)) (node (lf 1360113478899417102) (lf 16980353181) (lf 1982578) (lf 1360113478899417102)) (node (lf 103916399648923) (lf 16980484301) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 96216999387275) (lf 6510223433) (lf 3522833) (lf 96216999387275)) (node (lf 123705863938201) (lf 123709622509781) (lf 3482023) (lf 123705863938201)) (node (lf 106114751783057) (lf 123710025212065) (lf 133053390143546) (lf 106114751783057)) (node (lf 16980091067) (lf 132507191877809) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013707411) (lf 1080987069898621072) (lf 3522871) (lf 12013707411)) (node (lf 127005338427527) (lf 8265118743802991411352) (lf 85771570872336) (lf 127005338427527)) (node (lf 7852171315) (lf 1071984270166999206) (lf 133055940280416) (lf 7852171315)) (node (lf 106115221553312) (lf 13724936101522781667380) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 9597689991) (lf 14564270279) (lf 1024059) (lf 9597689991)) (node (lf 118209782161559) (lf 14564368533) (lf 3539279) (lf 118209782161559)) (node (lf 1400973) (lf 68725987057749) (lf 117658213859356) (lf 1400973)) (node (lf 35737953542169) (lf 15235375275) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 5033287691) (lf 14027432139) (lf 139104597409980) (lf 5033287691)) (node (lf 10537361547) (lf 53332287348821) (lf 3309923) (lf 10537361547)) (node (lf 1071953480082866318) (lf 123709890863261) (lf 105565330604086) (lf 1071953480082866318)) (node (lf 103366643761306) (lf 16980517101) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 95667176464518) (lf 62128917192721) (lf 3178789) (lf 95667176464518)) (node (lf 106113677861009) (lf 136904298930391) (lf 3342709) (lf 106113677861009)) (node (lf 16174686353) (lf 1013431976714698912) (lf 123158187999296) (lf 16174686353)) (node (lf 139101174472861) (lf 1085498367919390896) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161207443) (lf 1522279351851835410) (lf 3440961) (lf 14161207443)) (node (lf 126455515504774) (lf 9150593986187708924056) (lf 105562780467216) (lf 126455515504774)) (node (lf 1396146674501828630) (lf 66528037642343) (lf 136354877866086) (lf 1396146674501828630)) (node (lf 1745097) (lf 139104933028053) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355835527) (lf 15638143177) (lf 8389566573) (lf 13355835527)) (node (lf 963853893275631750) (lf 48934106488855) (lf 3473751) (lf 963853893275631750)) (node (lf 1941681) (lf 68725987057693) (lf 1425454) (lf 1941681)) (node (lf 136901614297241) (lf 129757540335786) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476885643) (lf 15906611405) (lf 1949918) (lf 11476885643)) (node (lf 837755303000948874) (lf 53332287348761) (lf 3457383) (lf 837755303000948874)) (node (lf 35737416622121) (lf 1843423) (lf 131953610063926) (lf 35737416622121)) (node (lf 35738222026781) (lf 16175194287) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10035389090457605750792) (lf 132506252353737) (lf 3440943) (lf 10035389090457605750792)) (node (lf 1008894837687255184) (lf 136903762043033) (lf 3449251) (lf 1008894837687255184)) (node (lf 102816619585683) (lf 16309346531) (lf 138551351017536) (lf 102816619585683)) (node (lf 175926223011896) (lf 134706483716275) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 29139004497941) (lf 14430134419) (lf 3547567) (lf 29139004497941)) (node (lf 12550791339) (lf 14832787659) (lf 1245208) (lf 12550791339)) (node (lf 101717107957911) (lf 136905372803273) (lf 138555109113976) (lf 101717107957911)) (node (lf 5839069255) (lf 138555110105300) (lf 5839069255) (lf 5839069255))))) (node (node (node (node (lf 141838208024582) (lf 127008023044231) (lf 136905641238713) (lf 141838208024582)) (node (lf 47832447000599) (lf 6241820755) (lf 3342661) (lf 47832447000599)) (node (lf 1400971) (lf 14161633435) (lf 123155503644696) (lf 1400971)) (node (lf 100617260679318) (lf 16040960203) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 84122371432583) (lf 181424519471114) (lf 8389369917) (lf 84122371432583)) (node (lf 101715631349909) (lf 119311441748119) (lf 3440993) (lf 101715631349909)) (node (lf 1433647) (lf 16980353237) (lf 1835104) (lf 1433647)) (node (lf 1531963) (lf 16980517101) (lf 1531963) (lf 1531963))) (node (node (lf 1171471) (lf 1712209) (lf 3514795) (lf 1171471)) (node (lf 8117414155484147122316) (lf 66526963769417) (lf 3375473) (lf 8117414155484147122316)) (node (lf 12953460911) (lf 193520556802136) (lf 123157785346106) (lf 12953460911)) (node (lf 106115557187741) (lf 1657386792527921200) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252833928) (lf 1008921229187940496) (lf 3359031) (lf 7674638256168252833928)) (node (lf 56628540203047) (lf 123709622395033) (lf 3391869) (lf 56628540203047)) (node (lf 133053122240658) (lf 1612345298024710182) (lf 138552827412566) (lf 133053122240658)) (node (lf 106115490054320) (lf 1099011914909499570) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 9799024774) (lf 1646665) (lf 136905573990584) (lf 9799024774)) (node (lf 118207768879251) (lf 16443416787) (lf 3440975) (lf 118207768879251)) (node (lf 12550758539) (lf 120960373571738) (lf 138548666662936) (lf 12550758539)) (node (lf 66524816023607) (lf 16040878283) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1006739467) (lf 5436448781) (lf 139104664395965) (lf 1006739467)) (node (lf 7969822186296669536392) (lf 999917878962077846) (lf 3539297) (lf 7969822186296669536392)) (node (lf 1360113478899384334) (lf 139103322218709) (lf 2031736) (lf 1360113478899384334)) (node (lf 102816351084699) (lf 2072813) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 96216999387271) (lf 7584096337) (lf 3277077) (lf 96216999387271)) (node (lf 106113677893777) (lf 136903762043093) (lf 3506545) (lf 106113677893777)) (node (lf 132504104607919) (lf 123709890961569) (lf 136351925076026) (lf 132504104607919)) (node (lf 139100906021021) (lf 132507057856689) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161191059) (lf 1728595) (lf 3350935) (lf 14161191059)) (node (lf 127005875298439) (lf 9150593986187843240088) (lf 1179664) (lf 127005875298439)) (node (lf 7852204085) (lf 1071984270166769830) (lf 136354475212896) (lf 7852204085)) (node (lf 696397) (lf 139104933028083) (lf 696397) (lf 696397)))) (node (node (node (lf 11208302727) (lf 15638012103) (lf 942139) (lf 11208302727)) (node (lf 118209782145171) (lf 16443482325) (lf 3342675) (lf 118209782145171)) (node (lf 1941675) (lf 53332555767837) (lf 123155772080156) (lf 1941675)) (node (lf 66524816023577) (lf 130857723248842) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10403045515) (lf 14832738507) (lf 139104597278908) (lf 10403045515)) (node (lf 12550643867) (lf 48934106603545) (lf 3342691) (lf 12550643867)) (node (lf 1071953480082833550) (lf 139103322218653) (lf 117659958689846) (lf 1071953480082833550)) (node (lf 846779546229620890) (lf 16980484301) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 95667109314694) (lf 132506252353741) (lf 3326245) (lf 95667109314694)) (node (lf 123705863905425) (lf 123709622509721) (lf 3252619) (lf 123705863905425)) (node (lf 132504104607889) (lf 1013431976446263456) (lf 126456722931776) (lf 132504104607889)) (node (lf 16980091037) (lf 1085498367650955440) (lf 16980091037) (lf 16980091037))) (node (node (lf 12013756563) (lf 118211795902611) (lf 3473729) (lf 12013756563)) (node (lf 126456052375686) (lf 14967087315) (lf 123154966773776) (lf 126456052375686)) (node (lf 1396146674501730326) (lf 136905372803303) (lf 138553901154406) (lf 1396146674501730326)) (node (lf 1745101) (lf 138555110105330) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208417415) (lf 14564270217) (lf 8389566557) (lf 11208417415)) (node (lf 963870386017198226) (lf 1540279456911474758) (lf 3490135) (lf 963870386017198226)) (node (lf 1548429) (lf 15101305045) (lf 1490998) (lf 1548429)) (node (lf 136902151184537) (lf 130857051963562) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624369291) (lf 183623811153990) (lf 3326211) (lf 13624369291)) (node (lf 10478164998020038606868) (lf 48934106505241) (lf 3506535) (lf 10478164998020038606868)) (node (lf 35737416622097) (lf 15101321431) (lf 136351656640566) (lf 35737416622097)) (node (lf 68723839311931) (lf 1958119) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 88520417992841) (lf 123709085524113) (lf 3457327) (lf 88520417992841)) (node (lf 1008911880453062800) (lf 136904298930389) (lf 3473785) (lf 1008911880453062800)) (node (lf 133603213631667) (lf 16242229475) (lf 123159664394326) (lf 133603213631667)) (node (lf 175926223011888) (lf 134706483585203) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 10182981059645284720658) (lf 133605092909203) (lf 3178821) (lf 10182981059645284720658)) (node (lf 11745452171) (lf 14832787611) (lf 100065759117336) (lf 11745452171)) (node (lf 100617327796375) (lf 136355549880550) (lf 100617327796375) (lf 100617327796375)) (node (lf 6912925767) (lf 1693419988130267224) (lf 6912925767) (lf 6912925767))))) (node (node (node (node (lf 1138823) (lf 117661167575174) (lf 136905641107641) (lf 1138823)) (node (lf 47832446984211) (lf 7852433429) (lf 3162443) (lf 47832446984211)) (node (lf 102816082649227) (lf 122060556353738) (lf 126454038577176) (lf 102816082649227)) (node (lf 1515577) (lf 16040960171) (lf 1515577) (lf 1515577))) (node (node (lf 110511187435657) (lf 1679563) (lf 68727329366077) (lf 110511187435657)) (node (lf 101715631349897) (lf 122610110881943) (lf 3473761) (lf 101715631349897)) (node (lf 26941189316623) (lf 16980353229) (lf 1884262) (lf 26941189316623)) (node (lf 4094124075) (lf 16175177933) (lf 4094124075) (lf 4094124075))) (node (node (lf 3154255887) (lf 6510223437) (lf 3547567) (lf 3154255887)) (node (lf 88521223381137) (lf 53332287234073) (lf 3441009) (lf 88521223381137)) (node (lf 11879702673) (lf 193520556802128) (lf 126456320278586) (lf 11879702673)) (node (lf 139101174472891) (lf 1657386792527724592) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 3422724115) (lf 1080978823225868432) (lf 3473719) (lf 3422724115)) (node (lf 100617059360903) (lf 136904298930329) (lf 3416479) (lf 100617059360903)) (node (lf 133053390676114) (lf 131407277777063) (lf 126458870415456) (lf 133053390676114)) (node (lf 106115490054304) (lf 133605831098546) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1105927) (lf 7047028745) (lf 136904768684216) (lf 1105927)) (node (lf 100615582834823) (lf 14832836821) (lf 3457359) (lf 100615582834823)) (node (lf 1450155) (lf 122059885199514) (lf 1277980) (lf 1450155)) (node (lf 66524279136297) (lf 16040878251) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 5033271307) (lf 7315628109) (lf 139104127525053) (lf 5033271307)) (node (lf 7969822190145161576584) (lf 999917328870719638) (lf 3162467) (lf 7969822190145161576584)) (node (lf 792729753094504590) (lf 123709890928797) (lf 2064508) (lf 792729753094504590)) (node (lf 103366643826858) (lf 1941709) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 79174434898054) (lf 6510223377) (lf 3522841) (lf 79174434898054)) (node (lf 123705863938193) (lf 119311441764505) (lf 3539313) (lf 123705863938193)) (node (lf 12953460881) (lf 1013431976714764496) (lf 138550948364346) (lf 12953460881)) (node (lf 12953559197) (lf 1085498367919587536) (lf 12953559197) (lf 12953559197))) (node (node (lf 10403111059) (lf 63227757764691) (lf 3375425) (lf 10403111059)) (node (lf 100067236438150) (lf 9150562459341049888920) (lf 100065222246416) (lf 100067236438150)) (node (lf 1499191) (lf 1071983720075411622) (lf 138553498501216) (lf 1499191)) (node (lf 178126521466952) (lf 136905641320661) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 10134610055) (lf 14564335817) (lf 207816020082746) (lf 10134610055)) (node (lf 118209782145159) (lf 16443416725) (lf 3359063) (lf 118209782145159)) (node (lf 1548465) (lf 68725987057741) (lf 136349911810076) (lf 1548465)) (node (lf 106115288719513) (lf 130857723248810) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476787339) (lf 15906480331) (lf 139104060407996) (lf 11476787339)) (node (lf 12550627475) (lf 53332287348809) (lf 3359079) (lf 12550627475)) (node (lf 1071952929991475342) (lf 139103053717661) (lf 123157516910646) (lf 1071952929991475342)) (node (lf 102816283967642) (lf 1974511) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1187857) (lf 123709085556881) (lf 3162411) (lf 1187857)) (node (lf 123708011454617) (lf 136903762043081) (lf 3375481) (lf 123708011454617)) (node (lf 1466419) (lf 1859683) (lf 131954281152576) (lf 1466419)) (node (lf 1581121) (lf 1085497268139327664) (lf 1581121) (lf 1581121))) (node (node (lf 14161240211) (lf 16309199059) (lf 3506497) (lf 14161240211)) (node (lf 1400875) (lf 14967087307) (lf 136349106503696) (lf 1400875)) (node (lf 1396146124410372118) (lf 132506789404873) (lf 138554572243056) (lf 1396146124410372118)) (node (lf 14228750536) (lf 136355885498580) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355901063) (lf 15638012041) (lf 8389566525) (lf 13355901063)) (node (lf 1253401) (lf 1540279456911474710) (lf 3539287) (lf 1253401)) (node (lf 1941693) (lf 15101305037) (lf 1523770) (lf 1941693)) (node (lf 105565532897432) (lf 1941613) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 13624500363) (lf 183623811153934) (lf 3350935) (lf 13624500363)) (node (lf 10478164998020038606860) (lf 66526426882073) (lf 3539303) (lf 10478164998020038606860)) (node (lf 62126769446959) (lf 1827031) (lf 138550679928886) (lf 62126769446959)) (node (lf 68723839311925) (lf 1958063) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 6493974569610265067656) (lf 132505178546321) (lf 3506479) (lf 6493974569610265067656)) (node (lf 19596214312) (lf 123709622493337) (lf 3506553) (lf 19596214312)) (node (lf 133602945163411) (lf 1612345848116297798) (lf 126458199326806) (lf 133602945163411)) (node (lf 175926222979120) (lf 134156727894226) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 116558702747794) (lf 16309182611) (lf 3227973) (lf 116558702747794)) (node (lf 1433771) (lf 14832722075) (lf 102264782405656) (lf 1433771)) (node (lf 101167352135846) (lf 131957033582792) (lf 101167352135846) (lf 101167352135846)) (node (lf 127008023060679) (lf 1693419988130267192) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 1204359) (lf 126457260597382) (lf 136905574121688) (lf 1204359)) (node (lf 47832446984199) (lf 14564368595) (lf 3342667) (lf 47832446984199)) (node (lf 12550791339) (lf 122060556353690) (lf 131951596797976) (lf 12550791339)) (node (lf 66524279136309) (lf 15906660555) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 83572548509830) (lf 1663115) (lf 14020088509751603462204) (lf 83572548509830)) (node (lf 6789122479188201341064) (lf 999917878962176198) (lf 3490145) (lf 6789122479188201341064)) (node (lf 1360113478899417126) (lf 14832738461) (lf 1966192) (lf 1360113478899417126)) (node (lf 103916399648939) (lf 1974509) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3154239499) (lf 7583965261) (lf 3244301) (lf 3154239499)) (node (lf 106113677893785) (lf 66526963769369) (lf 3457393) (lf 106113677893785)) (node (lf 16174686383) (lf 193520556769360) (lf 131953878499386) (lf 16174686383)) (node (lf 12685107357) (lf 1657386792259289136) (lf 12685107357) (lf 12685107357))) (node (node (lf 5570224147) (lf 1080987069898653840) (lf 3506487) (lf 5570224147)) (node (lf 127005875364007) (lf 136903761928345) (lf 3383707) (lf 127005875364007)) (node (lf 3557187605) (lf 1071984270166999238) (lf 131956428636256) (lf 3557187605)) (node (lf 106115489988768) (lf 2007157) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1543626759) (lf 14027399367) (lf 1024115) (lf 1543626759)) (node (lf 118207768879239) (lf 16443449557) (lf 3490127) (lf 118207768879239)) (node (lf 1548459) (lf 1810525) (lf 105563585773596) (lf 1548459)) (node (lf 66524279136281) (lf 16040681643) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 2885804043) (lf 7315496973) (lf 139104597410012) (lf 2885804043)) (node (lf 1269787) (lf 1777753) (lf 3228003) (lf 1269787)) (node (lf 1071953480082866342) (lf 139103322218701) (lf 123156980039726) (lf 1071953480082866342)) (node (lf 103366643826842) (lf 139104396091597) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 95667176464522) (lf 7583965201) (lf 3391773) (lf 95667176464522)) (node (lf 123708011454621) (lf 123709622509769) (lf 3309941) (lf 123708011454621)) (node (lf 16174817457) (lf 1013431976714764448) (lf 117660629778496) (lf 16174817457)) (node (lf 16980123837) (lf 1085498367919587504) (lf 16980123837) (lf 16980123837))) (node (node (lf 12013723795) (lf 47834460741651) (lf 3408193) (lf 12013723795)) (node (lf 126456052433063) (lf 9150593986187843141784) (lf 102264245534736) (lf 126456052433063)) (node (lf 1396146674501828646) (lf 1908841) (lf 131956831289446) (lf 1396146674501828646)) (node (lf 1679561) (lf 139104664576213) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 15638077641) (lf 2072701) (lf 11208351879)) (node (lf 819738705199775878) (lf 1761367) (lf 3424599) (lf 819738705199775878)) (node (lf 1450125) (lf 53332555702301) (lf 138548935098396) (lf 1450125)) (node (lf 136902151184567) (lf 130857723052202) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624270987) (lf 14832771277) (lf 1958111) (lf 13624270987)) (node (lf 12550627467) (lf 66526963769431) (lf 3424615) (lf 12550627467)) (node (lf 1450033) (lf 139103053652125) (lf 126456051843126) (lf 1450033)) (node (lf 1548349) (lf 16175194343) (lf 1548349) (lf 1548349))) (node (node (lf 10035389090457605750796) (lf 132505178579089) (lf 3359023) (lf 10035389090457605750796)) (node (lf 123708011454609) (lf 119311441666201) (lf 3424633) (lf 123708011454609)) (node (lf 11289920815357093109778) (lf 23757471843) (lf 136352327729216) (lf 11289920815357093109778)) (node (lf 1441187618913452080) (lf 1990771) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 14161436819) (lf 16309215443) (lf 3522881) (lf 14161436819)) (node (lf 163831125205002) (lf 14967087259) (lf 138548129792016) (lf 163831125205002)) (node (lf 101717107957927) (lf 136904835915977) (lf 138554706460786) (lf 101717107957927)) (node (lf 1630279) (lf 138554908754132) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13356032135) (lf 8560262142083443769480) (lf 8389501021) (lf 13356032135)) (node (lf 10330573028832560988180) (lf 1540279456911376406) (lf 3318163) (lf 10330573028832560988180)) (node (lf 1941645) (lf 16980386013) (lf 1572928) (lf 1941645)) (node (lf 136352328261814) (lf 68727060930637) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 1207006482650996746) (lf 183623811121166) (lf 3449251) (lf 1207006482650996746)) (node (lf 121506840682651) (lf 66526963769429) (lf 3244397) (lf 121506840682651)) (node (lf 62125695688721) (lf 1843297) (lf 105565599039546) (lf 62125695688721)) (node (lf 68723839311901) (lf 16040911023) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7674638247921714299016) (lf 132506252353681) (lf 3522863) (lf 7674638247921714299016)) (node (lf 1368103) (lf 136903762026649) (lf 3187075) (lf 1368103)) (node (lf 133603213598867) (lf 1612345848116297766) (lf 131955757547606) (lf 133603213598867)) (node (lf 106115557105825) (lf 134156727894194) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1237015) (lf 1089988771796639890) (lf 3260741) (lf 1237015)) (node (lf 12550758539) (lf 14967005387) (lf 105563317338136) (lf 12550758539)) (node (lf 101167352135830) (lf 136355080093896) (lf 101167352135830) (lf 101167352135830)) (node (lf 118210990497927) (lf 1693419988130136120) (lf 118210990497927) (lf 118210990497927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba2bdc277054d 0x8ea297c4f3027e 0x8540fa457d8496 0x160627384b48aff) (w 0xdc42b5458388da 0x139c23645858aca 0x11de22284768b0f 0x11c42c4c4d909ad)) (q (w 0x16360ee83fd0b17 0x163e26b84d90989 0xd641b34591878e 0x165616b81f48b27) (w 0x128a2cbc4e708ad 0xd1c26bc4d709b2 0xfea2cdc3ff0b33 0x139c26a459d86e2))) (q (q (w 0x168627384a08b3f 0x13aa2d1c58109a9 0x12e22d2c52704a2 0x161c22b44b98882) (w 0x161e2cf846288af 0x130a2cfc2310afd 0x134c25f45a789ce 0x16a60f683a108fa)) (q (w 0x16ae04680e50301 0x7722d6c5970985 0x41c28e45af827a 0x57c00545b18a32) (w 0x16d62d384b48b67 0x16de0988037072d 0x16e608781130861 0x16ee2a8831f0ab1)))) (q (q (q (w 0x167a2dec3a30799 0xc1c1a78351050e 0x129a2cfc3390612 0x170623a85bf8952) (w 0x132424645c3868a 0x132612c8352891b 0x1174247c4a9091d 0x79408a81e88b8b)) (q (w 0x7b421e84828b8f 0xcac0fa45c988a6 0x4640f3432f865e 0x16522e5c1cf086a) (w 0x110422d4595859a 0x118a22dc4730256 0x162c1ff446389ce 0x173e231846c8b9b))) (q (q (w 0x110c23345d182e6 0x125e26c84968887 0x135424ac4e70929 0x1116222845e8ba7) (w 0x7d207dc0fb0261 0x1254250445f864a 0x138e27284e28bab 0x14d42a8818b0ad5)) (q (w 0x176623d81ec8baf 0x10f606e843d08a5 0x10e2229c3eb0815 0x2dc0d845db8676) (w 0x78c08681ac8bbb 0xe40d645df8382 0x17040ed45e1835e 0x17961ac83948bc7))))) (q (q (q (q (w 0x12222f3c45b03b5 0x17a625084e789ce 0xabc14f45eb847e 0x17be25b83608bdb) (w 0x17ba2f8c3eb080d 0xebc1e8443f887e 0x17be0a781e6875f 0x1044294815b0a39)) (q (w 0x145a2f9c52d081e 0xd820ddc1bb0372 0x9cc154451786e2 0x85c1bf4273859a) (w 0x5fa166c3d1079e 0x131a1bfc08902b2 0x4741cb45f58882 0x163c20045f7821e))) (q (q (w 0x16b62d683c28bf3 0x76a2fdc3d10a4d 0x100222bc12908ae 0x14222c3c1730b0e) (w 0xffa2fec1890316 0x38c1b145ff831e 0xd401b839a8c03 0x18160c581dc8c07)) (q (w 0x1222303c3a30729 0x110423944898b4e 0xe8c2174441898e 0x169e0c5851e898f) (w 0xc1422fc32308bd 0x182e2d681288c13 0x173e0ec85cf02e1 0x10ca306c2fb0361)))) (q (q (q (w 0xc1a307c30f07ce 0x4540984611816a 0xa2c13f4613821e 0x6dc1ce84348c2b) (w 0x18661ba83cc8c2f 0x10d230dc0e302dd 0x137c242461d8526 0x187e10d8062890b)) (q (w 0xc32310c18f0aad 0x136425b462384ee 0x13662d6812a896f 0x7d22d6c31d03e9) (w 0xb3c0fa4625851a 0xb840fa42c98592 0xc6e18d85ac8c4f 0x10322d6c2bd07fd))) (q (q (w 0xdf4203462986de 0x18b6113830c8c57 0xfe2317c0f10305 0x6840f246318856) (w 0x18d612c81f48c67 0xd3a31bc15b0305 0x6d231cc353046e 0x7040d8463b82b6)) (q (w 0x17262e480dc8c7b 0x18fe1a88215069d 0xd0a320c28f085d 0x9441a345e38bc6) (w 0x191625484ca8c87 0xd0a323c2770551 0xc7c21946498572 0xab410882a88c97)))))) (q (q (q (q (q (w 0x17961dd85e48c9b 0x193e1868233060d 0x194603981a90171 0xd42329c15b07c9) (w 0x76232ac0d704aa 0xf6c1fa4657837e 0x17362e681d887b7 0xd341a780cd04c9)) (q (w 0xd1a32cc1f303e2 0x79232dc29f0baa 0xb740fa465d818e 0xb6c313465f85c6) (w 0x94e129863485b7 0xdc416385990801 0x18400880288b33 0xea41c9402980c6))) (q (q (w 0x129e32284a68c4f 0xd1231ac24b0789 0x89c1cd46458496 0x110e221849a8cc3) (w 0x92c1e0466382e2 0x199e085863a8ccb 0x6b2334c249068d 0x120c0f6466b8bee)) (q (w 0x19b618783428907 0xd72337c0830cb5 0xdc412583c10b6a 0x126e254849a8b6b) (w 0xa9a254c0d306a5 0x11dc32b4671840e 0x11e423446738956 0xa9c00e82a888d3)))) (q (q (q (w 0xf0425383408ceb 0x19c633a86708cef 0x5f40bf801b01e1 0x19ee1d681f48cf3) (w 0x7b425684df08f5 0x12b613a81f488f7 0xd7233ec3b50871 0xeec21c467f86e2)) (q (w 0x11f623e81ec8d03 0xd9c1b4801f0409 0x1a161c083668d07 0xe5a343c3eb085d) (w 0x1a2e07a86898442 0x1a36112831d0609 0xd02347c45f0d0d 0x7b22eac29f0baa))) (q (q (w 0x89418244818902 0x1a4e1fc83dc8d23 0xfea34ac19303b1 0x17ac1a3469789ae) (w 0x1a6605b830c8bd7 0x10ba34dc38b0609 0x19cc1a1469d8646 0x10042c581d88ce7)) (q (w 0xfbc195842e8d3f 0x12d62d084b48657 0x16861a8828d06a5 0x15f2350c32f085d) (w 0xce421c46a383f6 0x1a9e11281f48d4b 0x2a354c3bb0d49 0xdcc1e646ab80de))))) (q (q (q (q (w 0x5fc00d817c8d5b 0x1a6034807c8d5f 0x18c2311c33d0c45 0x22c13946318526) (w 0x1966196865884e7 0xa337c2b90cdd 0x114406e40038876 0x7b623f81ec81bb)) (q (w 0x113a20ac4e10829 0x11e4224443b89ca 0x113623c844c8893 0x12ba227c4df08a9) (w 0x134c23e445189a6 0x7b626081ec88ab 0x118223cc49f0901 0x11ac001446188d6))) (q (q (w 0xf6e14583da8007 0x582235c2250725 0x6e40ec447d81d6 0x1c038862e88ff) (w 0x120623b81da80e3 0x127e1ef828b07c9 0xf820e6c1cd03cd 0xc25944af87f2)) (q (w 0x130606683508967 0x1002269c33104aa 0xdbc26fc1dd0b16 0x13861e883cd026e) (w 0xe6a272c1c50869 0x20c14e458b8226 0x1ac61ce83c0853b 0x2a359c0170015)))) (q (q (q (w 0xec154867500da 0x1a9235ac305060e 0x23c00546a5876a 0x1ae6247823a8d6f) (w 0x10ba1cfc39f0b91 0xe9c1e745c987e2 0x77422083c68d77 0x1af60fd835c8883)) (q (w 0x7d2038c07700e1 0x124219ac335066e 0x190235fc1d908ee 0xdd41b34641851a) (w 0x84c10783cc86eb 0xf4410b83ce8d83 0x164e1dd85928d87 0xeec362c3590725))) (q (q (w 0x10040b583e88d8f 0x3c001416b87f6 0xfee11f823b0062 0xa7c03382710926) (w 0x80400540678536 0xe94235427184fa 0x124e19e843888d7 0x88a364c15303d1)) (q (w 0x1b2e11f823b0062 0x16a22dec3b50b79 0x8b61b883c1045a 0x1ad22d4c10f0729) (w 0xd0a35ac33d04ee 0x1b3e0ec86cd8b82 0x18b2368c0910c8d 0x89c184462d816e))))))) (q (q (q (q (q (q (w 0xfec24346d3816e 0x162c36243fb8d96 0xeec36ac3590d8b 0xdb410983688daf) (w 0x1b6e0e281b08db3 0x178a36ec3a30869 0x16fc1a346df8372 0xf04265c4cb0dc3)) (q (w 0x7fe0ff82aa8783 0x1b8e10a82190b79 0x9fa372c33d0cf9 0x1a34373c30900ea) (w 0xce40f9831d044a 0x1bae12983508dd3 0x6c2376c1010735 0x1bc60e086ef8202))) (q (q (w 0xd12379c15b02f9 0x162c1c946f58632 0x1b2c24285d88b17 0x78a114c229090b) (w 0x54c1e845d9832e 0xd9c00f80ec8d97 0x5940c146f786d2 0xb5416581f48df3)) (q (w 0xc4415883408597 0xb9c16f81f48df7 0x1bfe0cd81e88dfb 0x15fe14682370afd) (w 0xc12380c3f70815 0x17dc21a46e78dce 0xcf434047038756 0x189e11286268e0b)))) (q (q (q (w 0x1c1e1d581c90869 0x6b40d8807302c5 0x1c2e08083988e13 0x121a386c3bb06b5) (w 0xc7c38340038006 0x1c3e0ac8182890f 0x1c461d581d30869 0xf92389c36f0b79)) (q (w 0x8d4182471584fa 0xc9434347178472 0xcf438b82ca8e33 0xeac343471784ee) (w 0xb2c38b87188e37 0x11ee23d83568e2f 0x7ac13780030445 0x19c14d8031001e))) (q (q (w 0x139c24a857d047e 0x92c1a085d50942 0x3e1d884308007 0x19e2018c1c103c5) (w 0xc7c1a6422382b6 0x7c41f8862a8afb 0x1c661d584308bab 0x1c761d3815107a1)) (q (w 0x7d214ec2b90539 0xf122e4c45f0b92 0x135c1a1471f894e 0x1c8e0cb81e48e43) (w 0x199a392c14d03cd 0x24c1544667816e 0x9d41ee472784f6 0x1b8c32081f48e53))))) (q (q (q (q (w 0x57c0da472b8746 0xf8c0d483068e5b 0x1cbe1f782750866 0xd1a267c479099d) (w 0x1a5c1a34731856e 0x1cce25383c68d2f 0x192a39ac2510c86 0x15fc203473787ce)) (q (w 0xa3c1fb4739885e 0x190a39ec4090e77 0xd1a321c2510e3e 0x17d431a471f8e66) (w 0x1a161ac86848e67 0x6c239fc10b0361 0xc643394741820a 0x6fc18c85e28ce7))) (q (q (w 0x1d160c9853a8e87 0x2a3a3c4e7047d 0xd641cd47498072 0x1d3612683448e97) (w 0x1d3e16381930d9d 0xcb6198832d03e9 0x6c2198c257075d 0xa1c1ee43af8166)) (q (w 0x41c0d84287851e 0x1d4e1ac82868ea3 0xbba3aac5e90479 0x5aa175c2eb03e2) (w 0x5340e6416b899e 0xbbe0af81ae839b 0x133e09e837109bd 0x137e20085a306c1)))) (q (q (q (w 0x128c20c85890b39 0xd061b883410cee 0x10660d880730359 0xb322d1c45f060d) (w 0x8c41314677828e 0x7d414683068eaf 0x1d6e0bd81b48eb3 0xf922e8c5d103b9)) (q (w 0x844103475d82c2 0xf92103c2ad0552 0x9dc3ae475f84ee 0x1d6632787588ebb) (w 0x17423b0c0e70301 0x3b41b645d18312 0x1d8e07886f881db 0x3723b2c13f09dd))) (q (q (w 0x10ac1fb40dd889e 0x5c00c836c889f 0xaa40fe87588ecf 0xa2418441fd855a) (w 0x1592144c69904fe 0xecc21a475981c6 0xbe40d383988ed3 0x18323b5c42f0862)) (q (w 0x10dc184460d885a 0xbfc21c476d8736 0x6a43b6476f8706 0x10ca306c60d0866) (w 0xe140d3843905e6 0x5843b5876f0c1a 0xfac1ef83dd00ee 0xe5411a839a834f)))))) (q (q (q (q (q (w 0xbce09e860a846b 0x8fa1c2c04509d5 0x93c1e3460b83f6 0xf0612583c08c1b) (w 0x13ca3acc7590a69 0x1d541a3476b849e 0x8641be47558496 0x89418e83088edb)) (q (w 0xeb41cc431d8672 0xb6c112831d0356 0xf741ef807702c2 0x8941d6870a863b) (w 0x1c2e03b816103ea 0x904021809b0041 0x7ec14d8499091a 0xa7204dc521055e))) (q (q (w 0x14dc28280830cc6 0x26c14ec55d0aca 0x10e400583bd01de 0x55411082ff044e) (w 0x26e03b818504d6 0x1212282c61b0a31 0x92c00186fb062a 0x141429c85350a7a)) (q (w 0x1254234848d0942 0x7ec14d849d0932 0x1b842334485855e 0x157c2ad85050496) (w 0xef414e84850a66 0xb9c10d809b0dda 0xc74385820b0422 0x5540d383d704ee)))) (q (q (q (w 0x61414382af04d6 0x1dc3b6840902c2 0x15b204dc3df07ba 0x1b52105c5430822) (w 0xf7434083bb05fe 0x58204dc09b0437 0x19f41da82ff0dda 0xf7c1ee80770136)) (q (w 0xed41d383948137 0xe543b783dc863b 0x1dc0b081010736 0xf72242c3df07ba) (w 0xc0c0d8449984ee 0x40408f811b0732 0x147c35f86a28a0b 0x148c29085270a4a))) (q (q (w 0x1bc40d8834d036e 0x614110830305f2 0xbe603b81610202 0x14b428f86570a19) (w 0x149c33284cd08ee 0x7ec29043038a46 0x199426184e7047e 0xa7429185270496)) (q (w 0xa760c283030336 0xa74021805f0709 0xbec059834d0a32 0xe7408e81190362) (w 0x126428282f90732 0xeec315821d042e 0xc742428437077a 0x101c0b0836f0202))))) (q (q (q (q (w 0x5540d3809b0816 0xf7c1ee807704d6 0xa7608e81b08137 0x10fc24542f9872a) (w 0x1aca17dc1fb0d46 0xc0e098812f0066 0x3e421fc1b10832 0x12660fd8524890b)) (q (w 0x1416218829307e9 0x60a299c24f09d5 0x19da0c1c0e5011a 0x127c1fc461b8772) (w 0xee4097462b87be 0x198e39083fe8773 0x19960da810f035d 0xdb233bc6d90409))) (q (q (w 0x7ec2a746a386b2 0x1414383454f8aa6 0xd7a282c1c90756 0x724384435f8b02) (w 0xfd630e83f48d67 0x186a30ec0fd0269 0xeac1ca46bf8762 0x1b861de80fd0dab)) (q (w 0xd1a1f9c3f507e5 0xe8c1e743f58496 0x1bee13d82068ddb 0xdaa385c24d068d) (w 0xfac21847218776 0xaa433a80968edf 0x95412d81f48ee3 0x5400d813284ab)))) (q (q (q (w 0x5f435584370ee7 0x117c21a47758302 0x1044080851c8eef 0x1dee1de84848ef3) (w 0xc723bec11d0232 0x7bc134477f81fa 0x464097426784ce 0xf0a134c4370226)) (q (w 0x72c1d7478186e2 0x1e160e281e28f07 0x17d40ed86170789 0xd1c25584a508ee) (w 0x18661db8618894b 0xdce1b983b7079d 0x8f23c3c3b50d85 0xd1425084e70d12))) (q (q (w 0x4341e48519070a 0x10d41878787028e 0x96429182430762 0x4543c3425984ba) (w 0x1c0a12cc3b104b2 0x98c3ab8237076a 0x104c294423784b2 0x94c21783ef04c7)) (q (w 0x72428e8237065e 0x8de1d882590eee 0x168c01dc03b0171 0x13e419e8273060a) (w 0x1a5c15b82c70a42 0xf9c29583cf06de 0xed4191842f0516 0x95c29181f50b92)))))))) (q (q (q (q (q (q (q (w 0x74c08a823704be 0x90c12c87770392 0x94c1a640b98762 0x94e12e81f4846f) (w 0x96610c82110b25 0x7f6102833d03f9 0x1bc07e86f70426 0x1c03b815d00e6)) (q (w 0x582102c3590776 0x9d41ee83ef0be6 0x2c100822503ea 0x40401e8359040a) (w 0x127c13886a6840b 0xd6401e820507ca 0x9f4113800a807b 0x9c62e2812a840b))) (q (q (w 0x80410283ab0d25 0xeec01e839503e2 0x1bc0fe427386b2 0xe020fec00700e6) (w 0x2c1018683063a 0x127c113827503fa 0xf411a827303ea 0xf636b83590776)) (q (w 0x14b20fec1130d8d 0x81436242738822 0x8161ac83bb0402 0x7d435381fd0469) (w 0xd641dd820503fb 0x7f2102c03d07da 0xd6401e83ed0776 0x16cc208851c83fb)))) (q (q (q (w 0x8141f281fd0402 0x86a0fec52d06b2 0x17920fec1fd06b2 0x8061f583ab0b72) (w 0x7f408183bb0cc1 0xf61ac803d0402 0x3b20fec47d0015 0xdb40fe800702ba)) (q (w 0x806187843483fb 0x40c07e81fd0e29 0xf41ac83bb0202 0x2e605c83d0840b) (w 0x49c2cb84c30c19 0x1d9c02f84eb027e 0x81410b821d0016 0xfac05c85270702))) (q (q (w 0x7f41ef87790a5a 0x44407e81010a32 0x3d40818113021a 0xeec1b680df06de) (w 0x40e01e859306b2 0x8161dd83590daa 0x86e073877d02c1 0x13ac1c2813f09b1)) (q (w 0xdbc0fe860300be 0xf41b680df0b26 0xd640818395073a 0x3720fec5190776) (w 0xbc07b8187031a 0x11a4093812b02de 0x4fc1e184cd088a 0x3b43b3805f09d6))))) (q (q (q (q (w 0x7f40d1815b0a36 0xf7c0aa821b0a32 0x7c410b821d07f2 0x37c1b7852b0702) (w 0xe7401e859306da 0x81408f81190a4e 0xeec1ac8103072a 0x7d41f68728805f)) (q (w 0xf42c9802f06ee 0xd641dd8103046a 0xbe1ac8103063a 0x3761ac81030639) (w 0xeec0f883ed0d09 0x1a4c1bb81f481db 0x1dc1ee83ab01da 0x8d41ca803d0b26))) (q (q (w 0xbc1ac83bb0206 0xeac1fc402f81ba 0xf7c24f81f506ee 0x40c1ca8235005e) (w 0xeec1ac803d0b26 0xf6139851c805f 0x13f206ec1970061 0xe02076c54b057a)) (q (w 0x65c20640f7842e 0xadc15e85028207 0x142415c856a830f 0xb1c2804187830e) (w 0xb1c27c418d8ab6 0x8160fd836083fb 0x61e0c3818d0ac1 0x63615382130ce1)))) (q (q (q (w 0x86e0a181cf03c5 0x59201ac035025d 0x8d60c0817d00de 0x1bd2153c3bd0871) (w 0x31c275850d04a2 0x4242db425181a2 0xd601a81328793 0x11f60f7865f0991)) (q (w 0x934094868b0479 0x4a628c84eb070a 0x1aaa24fc02f0a51 0x13260d781b1020a) (w 0xba226cc2c906a5 0x113a27ec1ef03e6 0xcf42bd444f8526 0x11ae1da846a8a03))) (q (q (w 0x1a72284c3b70d59 0xed4376457b87de 0xf261de83c88b27 0x142191c3230e5d) (w 0x1a32027c04f000a 0x11411f40518672 0x78a2d1c1fb049a 0x93427b45b38342)) (q (w 0x13a612684e88b6f 0xc0a2e2c4110ac5 0x1b641c040398072 0x35c275430386d2) (w 0x92c12783698a46 0x15cc1b885788703 0x1a1608685e48c07 0xdbc1b884090a55)))))) (q (q (q (q (q (w 0xdb633b836c8d13 0x25a05cc3b10171 0x53c06e467780da 0xec41f9800e81bb) (w 0x1a3608981ac8d17 0x13234ec31f0869 0xc2353c12f01ca 0xa2c1fb46ad8286)) (q (w 0x1b161b883fc8517 0xc2236bc2770ce9 0x16ac00546d98166 0x71c0d845ab86fe) (w 0x4d602581348ddb 0x1bd61cb870d0731 0x5fa381c15b0359 0x1bce0ad86f30036))) (q (q (w 0x1892386c3f30861 0x189615482ad0422 0x70408087030a09 0xfc4146840a8e2b) (w 0x1cbe04680aa8e53 0x10323c4c5bf07e9 0x2623c5c217042a 0x56c1fb478d85ca)) (q (w 0x1e3e08c839487ef 0xf1a3c8c13f09d5 0x103c29445338a66 0x1e5619c85228f27) (w 0x1cf408147978632 0x19e0fd80668207 0x7dc0fd85010a41 0x1cf6206836f06c2)))) (q (q (q (w 0x10323ccc40f093d 0x161a3cdc4090e76 0x161e0c782bd0106 0x1e760c0808d01b1) (w 0x73c3cfc14f03c5 0x1e8e1f584088f43 0x1bda3d2c25703e9 0xed430346f7876e)) (q (w 0x1e9e0e284308c0f 0x1e8421884030b25 0x100e1d181cf029e 0x9dc3278625060d) (w 0x8642804593867a 0x85428042138426 0x40436a4215841e 0x189608087028a03))) (q (q (w 0x1ada36ac13d03b5 0x103c2b446b78116 0x118426847a98ada 0x6b40bb812e88c3) (w 0x1eae0ad83e089a3 0x1b2a3d6c28f05d9 0x9a2365c3b50746 0xc4423c426981ce)) (q (w 0x6f60de843c88f3 0x120a116c22d0689 0x19a2188c3150622 0xc5423c46698586) (w 0xd9c107868288f3 0xd9e3998472841f 0xff61fe84250785 0x17d41e2841f0689))))) (q (q (q (q (w 0x109623a85bf08e6 0x18422eec10b0bb9 0xc64288461184fa 0x1a0e172840a8a23) (w 0xf141a2839d0401 0x11cc23a85f50b7e 0xce432f834e8403 0xea435047338752)) (q (w 0x3ce00b80f28f5f 0xc1a08fc11f0185 0xb7412a47b18672 0x10ca1a8c34f06a2) (w 0x92c2cc47b387d6 0x10bc12186b08f6b 0x1ac615783e7069a 0x1dba3dbc6c30eed))) (q (q (w 0xf2c37b47b98756 0x1a3a1e5c3590d0a 0x1a1617386fd0752 0x1e9237bc359034d) (w 0xed41e886c30af6 0xed416647a58746 0x1dc0b047bb8746 0xe8c1da83d080ef)) (q (w 0x1efe0cd86828f7b 0x35439981cf0869 0x4641cb4733863e 0x95c12947c1821a) (w 0xd43b986aa84a7 0x95e073876102fa 0x4ba01ac0350ee9 0x224005476181fa)))) (q (q (q (w 0x114c3b687a28ee7 0x1ecc10c83348edb 0x18a219ac4530f46 0xc3c2634629855e) (w 0x1f0e087868a8eeb 0x1f16361810f0eed 0x10323e3c30f0c89 0x1f260cc837705ce)) (q (w 0xd42190c3210981 0xe0c373435181a6 0x62c0ec44c187e2 0x1f2e20d85cc8dcf) (w 0x12123e6c1070dd9 0x1f3e0c581d9036e 0x1f3606d80b30f99 0x1c2a302c13b0c09))) (q (q (w 0x147a385c4750b7e 0x146c302c70b0c0a 0xadc295470b8a56 0x1f3428c870b0fa3) (w 0x182c3cc85248e17 0x9341a384a109ce 0x4c408285aa8f9b 0x1f3402183850a32)) (q (w 0x43437645ab8a5a 0x1c2c3e885ab0166 0x30a2d5c4eb01b6 0x2cc0e386ed0222) (w 0x28e2d580a301b6 0x19ca061c0b50015 0xadc28d850d0316 0x31428f852b0a5a))))))) (q (q (q (q (q (q (w 0x51409841118146 0x1bb60ad86648b57 0x17da385c1130361 0x1f3608581b1044e) (w 0x3ac080835b05f1 0x1f34005808d0302 0xe6a17cc37f0dda 0x6040d580eb06b6)) (q (w 0x2c379808d02fe 0xdfc17c80b70602 0xbe605b800a81d7 0x1432088c0eb0221) (w 0x147c15b81850ce6 0x314088852b0a5a 0x76a051c5230146 0x71c3774111884a))) (q (q (w 0xfb403444258166 0x17da3e8c40b0156 0x7ec30047d38602 0xc1d285268fab) (w 0xf6420582af0dfa 0xf5c0d5839b072e 0xe94080866a874b 0x1e5c3cc852503f6)) (q (w 0xc043c9852d0a1a 0xa64120466b8a5a 0xb403d81670b9e 0x112c01f80010056) (w 0x8ac22a81ed088e 0x16fc05d80bd068a 0x11bc23a84e70876 0x195c15a82b108da)))) (q (q (q (w 0x6fc33581850ce6 0x14b428687970a36 0x27405780db00aa 0x4d2000c4250146) (w 0x1bf4205402b820e 0x17dc1ca822507b2 0xb633281b1023a 0x28c20785290ef2)) (q (w 0xac28c403f8002 0x57c06f80e30016 0x14a40b785250f9a 0x36c23684630f32) (w 0x554207850d0cae 0x109401f81850cca 0xc6428640018002 0x6000851a8057))) (q (q (w 0x7e415a82490cb5 0x15611286fc807f 0x1cba000c0010a59 0xfdc14a800b0046) (w 0x1ee0cc837f0816 0x1bd417382df0cf5 0x2f60ad81ab00f6 0x5fc09ac08d0015)) (q (w 0x36c05b8301017a 0x17da05ec19906fe 0x40403d81b100aa 0x2f433280db0f9a) (w 0x147c05184250002 0x15617c86ec8003 0x4c2000c0010a45 0x4ca03dc1b103be))))) (q (q (q (q (w 0xadc1a140a38286 0xd0c15b84f4817b 0x13a439841338e9a 0x16dc39841678a2a) (w 0x4cc0b383190af2 0x52e0a584848267 0x8840d683a500f5 0x8ec02185190b62)) (q (w 0x1284273860b0b46 0x14a412681fb068a 0x13ac3cc840f0a4a 0x66c29681c10056) (w 0x1ee06880c70346 0xd0428c814b0a4d 0x1284273824d0b46 0x1e6415b85250686))) (q (q (w 0x704295802b09d6 0x344063807b0a5a 0x6b404687488057 0x7042f9817f035e) (w 0x203dc19506fe 0x4040d640018056 0x600085228297 0x30405f87790361)) (q (w 0x59e29680db0183 0x12e424d85ed0e79 0x7ec0ba846508ce 0x8e409b85fa82df) (w 0x15fc37e87430006 0x5bc03f87d1055e 0x2c2d8802301c6 0x7ec0af802d0f9a)))) (q (q (q (w 0x103c3cc85290a4a 0x59c062866b0a1a 0x554000830f0346 0xb628d851f0a5a) (w 0x181409b87cf0a31 0x11dc06281dd09d6 0xd0c33984ab0a1a 0xb429582b70316)) (q (w 0xc3c296851f0a36 0x103c296402d8002 0x19920b3c52902ab 0x4016816f85ee) (w 0x306060852c805b 0x1914121871d0a4d 0x195c23a85bf068a 0x147c06080db0a1a))) (q (q (w 0xc3c01681850a5a 0x40b785f30002 0xba2000c5230056 0x102c204828d0432) (w 0xb605986ee8057 0x3062fe874509f5 0x5be2fe862109fd 0xc720bac08309f1)) (q (w 0xd7c25041ad8202 0xffc307834283db 0x11c423a85890b7e 0x8ae0e4868c83f3) (w 0x10d41f3830f0cc5 0xeac00042398862 0x7243b74299886e 0xbe60e486ee85bf)))))) (q (q (q (q (q (w 0xbe21a0c24b0949 0xa6416f8163016a 0x76a14cc4370002 0x216fc13d06ce) (w 0xd7e14c84370456 0xd9e21a82f7035d 0x414c835f0392 0x4f41a04299886e)) (q (w 0xd7e0e4870a8683 0x13b21d2c1c90db9 0xc2a212c4f50316 0x10d41ed83898712) (w 0x72c0598433035e 0x149a1edc7830652 0x16ba223c2b70682 0x149c09e824b0402))) (q (q (w 0x111a100c51b0316 0x10b62958201085a 0x90c1e9c15107a5 0x16fc200834706de) (w 0x76423884750b12 0x112e15b84370316 0x10b628c83a30859 0x111c0ec830f0d99)) (q (w 0x1292223c2b70316 0x4f412585e3061e 0x8040db84470a72 0x112a100c52b056e) (w 0xadc0c58239036e 0x10b4100852b0a36 0x36c291851f0a32 0x10dc000829907b6)))) (q (q (q (w 0x10d430a83888403 0x72c05984330f66 0x18d20e5c7830652 0x3fc3554239827a) (w 0x7d401280ab011a 0x6c403e81990dfa 0xd9c17b83250526 0xdfc0e584350862)) (q (w 0xe5a149c2970332 0x18a41a34299844e 0x11d42fa85bf078e 0x4f412581db08e6) (w 0xa6621b82988713 0x36c1d581c90525 0x8040cc837f0396 0xa4e21b8001052e))) (q (q (w 0x6bc0ad835f0e19 0xd7e1d5870c852f 0x72414b82f70e0d 0x10dc00082010526) (w 0x8e425386448403 0xa5e19e85208527 0xa5403442018402 0x19142e085ae87b7)) (q (w 0xe8c21b87b6885b 0x119619487108897 0x119e100803d01b6 0x9c607182710c15) (w 0x4dc09e80b90a4d 0xd543ea449b886e 0x160437b81a70a4a 0x76c209846d0a52))))) (q (q (q (q (w 0x146c28681b90936 0x31428c803d0a3a 0x129e100852108ce 0x111c2df87750685) (w 0x1734296847507ce 0xadc0c5867303b2 0x148c28d851d0372 0x119c062850d0a56)) (q (w 0x8042908519094e 0x80428e44478a3e 0x129e20884f688cf 0x1e8c157836f0e69) (w 0x131c29344e988a6 0x14a419483eb09d2 0x104c06d84eb0936 0x111c233819904e6))) (q (q (w 0x54405c44c78a32 0x14340dc83890a4e 0x119c13984c7018a 0x111c0cc8519086e) (w 0xe8c09444478a46 0x1284293844509ce 0xca41a384a50956 0x13ac13982b7049a)) (q (w 0x147406d84370a56 0x36e1008521088e 0x149c0b582430e25 0x16fc1a08669068e) (w 0xc3c18b83130b12 0x14b4209847108ea 0xadc20881db0bc6 0x314286852b0372)))) (q (q (q (w 0x1484223851d01b6 0x7d2062c2010a32 0x1e9429440db8af6 0x149c208852d0826) (w 0x4dc09e813b09d6 0x80428c851d018a 0x1a1422940c58a46 0x316062851e8253)) (q (w 0xe5c3de86c30ead 0x3120b5c4370746 0x8c02e40c5867a 0xbbc07f810d0016) (w 0x8e0e380410362 0x1cfa020c4230f95 0xa4403440ff8392 0x170a034c0ad014e))) (q (q (w 0x4c03440a78632 0x4e04686af0302 0x1a6361875707a1 0x151a090c1b70241) (w 0x1aea100c5750822 0x2b2148c43702a2 0x1f2410e867902f6 0x103420583f103ea)) (q (w 0x1da2056c1990dfa 0x8d2177c1d3066e 0x74c17780ad066a 0x129c27740ad8332) (w 0xc4e207854885df 0x1b720fcc1f903b9 0x72431243178652 0xcc621b8330866b))))))))) (q (q (q (q (q (q (q (q (w 0xcde2f086af0015 0x36a1a0c4370e39 0x36e19883a30d86 0x442198c3f70815) (w 0x2cc0114111837e 0x92c088850d0047 0xfc6296840f0a52 0xd8c07a83550639)) (q (w 0x11b42cb8581024e 0x8c28681bf03b6 0x38c0fd83f10a4e 0x103c3cc85290a4a) (w 0x147428d852d070a 0xf4a011c0430a42 0x149c25b836106de 0x934125845909d6))) (q (q (w 0x7ec138812b0486 0x14b43cc852501c6 0x8c21b85210a36 0x8aa011c0c50a32) (w 0x2d43d9843502c6 0x62c0fc40f585ee 0xbe2093c52b056e 0x146c290812701ea)) (q (w 0xcda011c0230a3a 0x3d60cc837f0be6 0xadc3a1802d0a19 0x3d4290852d0a56) (w 0x4c2ee800a805b 0x4e0cc837f0396 0x8e207ac08d0ee5 0xe8c293824b0996)))) (q (q (q (w 0xadc312870d073a 0xb429080130a56 0x8c28e80c50a32 0xdbc1484013867a) (w 0x149407181fb06c2 0xc041cb4023805e 0x10dc3bc83a70362 0x1254033402d8a5a)) (q (w 0xb4293406789ce 0x1dda016c519027a 0xb43de83a304ba 0x4dc28e852709d6) (w 0x1464009813b027a 0xb607182048027 0x14b4093c6250f25 0x4440e3850c82c7))) (q (q (w 0x446293852d0496 0x13ac1c2824d04e1 0x8c24084bc8397 0x1e6429485250396) (w 0x148429681b7081e 0x44628d81110a32 0x12ec11082430d71 0x8c0fd85f70682)) (q (w 0x103c3cc85290a4a 0x148428d852d086e 0x4f4293813b09d6 0x4c28e81110a32) (w 0x4460c2842c8047 0x8c00981c90a39 0x1e6433c4023867a 0x8c0cc852d0be6))))) (q (q (q (q (w 0x19cc0c280ea83b7 0xadc29684370a1a 0x76c29081c70a56 0x4c0e480230026) (w 0x14a2009c33d0a3a 0x3ae20980238f72 0xe741ff858f0471 0xca4219843507ce)) (q (w 0x10d20e3c2b70316 0xc5c29341db8652 0x14ac290851b038e 0x16fc3368432838f) (w 0x7642e6847507ce 0xadc0e3850d0372 0x9cc075852b0316 0x4c29085190a36))) (q (q (w 0x71e139801281d7 0xe243b783a30a4d 0x14340dc84130a52 0x2b60d18199015a) (w 0x125403382830535 0xdc400183c70986 0xe0fd82b70496 0xc3c19486df0a19)) (q (w 0xc29383a3086a 0x14a40178525056e 0x4f4225852683f3 0x14ac20981f9026e) (w 0x14840628519015a 0x2b60e380eb0026 0x11dc0eb81850251 0x14941aa87d5097a)))) (q (q (q (w 0x104c294802f034e 0x148405681b70a36 0x14640e3849b0026 0x104c0948528818b) (w 0x4c0e380c50332 0x149c08a80b8818b 0xbc29284370006 0x36c27540eb8a52)) (q (w 0x4dc09e813b0a4e 0x14ac209852901d6 0x148428c8437018a 0x4e0e380ad0026) (w 0xf7a056c4370b51 0x4a03bc3dd00ee 0xe52009c523067a 0x4c28f40c5823a))) (q (q (w 0x36e17a84348027 0x3ae21b8393015a 0x1492094c4110a7d 0x73c34541c78c16) (w 0x8160e785ee83f3 0x128427381c70a41 0x8e63c885268457 0x1b2212ec4450256)) (q (w 0x1d942a3428381a2 0x9c41e585728523 0x1044209853d0aee 0x4dc28c84a7049a) (w 0xcde2e38012862f 0x72c292802f04c5 0xdfe20885748397 0x53c0b5810f03c5)))))) (q (q (q (q (q (w 0xe9c03485f68713 0x3440ef8069886e 0x148418b851c8727 0x4c0688519070a) (w 0xe241c981e3067a 0xc5e009833701a2 0x146c28e82390395 0xa5c28c80d10397)) (q (w 0xc5e19b83170026 0x72e19e81cb0a41 0x5aa18bc3170a45 0x81406881e10f8a) (w 0x15da0b5c4370746 0x1532102c4130822 0xd64102c2050626 0xe9c087831d059a))) (q (q (w 0x10dc068815303ce 0x1b1c10241538336 0xf4436182cd0eae 0x66c0a98437074e) (w 0x53c009831702d6 0x10442a141538026 0x8c4012826082d7 0x12ba012c06100ba)) (q (w 0x9841ad82ff03e2 0x18c07b82310e42 0x5c008801902c2 0x9401b8053000e) (w 0x47408d85f7015a 0x10dc06881e7039e 0x4c18b819b02a6 0xd1419e822a8023)))) (q (q (q (w 0xd6429183850b4a 0x10d4218830f07e6 0x14640e783ab01d6 0x4c18b819b02a6) (w 0x72c10540178022 0x54c28c8011002e 0xf417a85ca8023 0xc5c00881e10f82)) (q (w 0xb32008c013086e 0xe9c18087090e96 0x70421b86f10202 0x4c0a780310336) (w 0xc043e040178022 0x660e081e30de2 0x960088013086e 0x156c2ae81f70b69))) (q (q (w 0x13c010855f0ac2 0x34405080a50002 0x3bc1aa800b073a 0x1d2c1cd839703ce) (w 0xc0405b87070f82 0x1c2420c833d05ee 0x66c0e086f10202 0x440098437004a)) (q (w 0x4540344001802e 0x4c00081950506 0x8f42f482508023 0x3442d2852d0a4e) (w 0x5fc3578772802f 0x6043ce86aa8043 0x17dc1108016804b 0x3441c28011086e))))) (q (q (q (q (w 0x73c28c811503d2 0x82c0098001032a 0x1e7c008c013039e 0x5e0098001032a) (w 0x3441c285a50479 0x4ac22e8523091e 0x884010802501be 0x43408c87c10532)) (q (w 0x34409b8385002e 0x440f2865d03c6 0x40ca84370a32 0x65421b80190026) (w 0x14aa000c0130002 0x149c29085250006 0x4e0e087248023 0x7940f1814d01b1))) (q (q (w 0x660fd856e802f 0x16b2012c1970e29 0xc3c1f3834309ae 0x14841d584350862) (w 0x14ac16381cf030a 0xc619e84f9032e 0x5a027c2630a39 0xd82029c33f0002)) (q (w 0x440fd8371024a 0x14a40178525038e 0x128420984e70b02 0x1474293824b068e) (w 0x1a3a008c5210a56 0x73c029405d873a 0xcfc09180010062 0x61a018c51f08ca)))) (q (q (q (w 0x158a029c33f067a 0xf2030c33d0a22 0x70401e406382c6 0x4a42ac406380c6) (w 0xc4031851e80d3 0x2860ad85de8063 0xe3432940a5832e 0x264038806d0e5a)) (q (w 0xac0e787b280db 0xc434040ad87d6 0x76c06c40eb83aa 0x7940f1814d0232) (w 0x3de0e0862481df 0x3ba095c40303f1 0x3ba0a9c1c5032e 0x7c1034161838a))) (q (q (w 0x1a4a0b1c181055a 0x32c0e641c7850e 0x72e20885788197 0x1c437c801f0ec5) (w 0x7c410c8700839b 0x40e0cb810306fa 0x3ba0b1c27702c5 0x1c62077c33f039e)) (q (w 0x84417841db839e 0x76a0f0c2a9055a 0x7e60e783ab07e6 0x3c433c800702c9) (w 0x1741e04165846a 0x114c34482af0432 0x1e8429383eb0f46 0x3ac1318525032e))))))) (q (q (q (q (q (q (w 0x149a02ec03d0a3a 0x3bc01e420b8496 0x1ed429340ef813a 0xc407781850cfa) (w 0x149402e852b03aa 0x704093405d81d6 0x582077c05d0a5a 0x27402e80ef067e)) (q (w 0x9602e80ef004a 0x15d42bc80030ae5 0x9427c40038822 0x2760ca876c80bb) (w 0x1c6a077c09102c5 0x1e8c04e837708be 0x654077409d832a 0x6543d0809c81df))) (q (q (w 0xadc0778520813b 0x3bc00841278a56 0xc404e867d024e 0x3ac02e803d03aa) (w 0x3740814011809e 0x17617e86f48063 0x46408684e50db6 0x9403d84f881bb)) (q (w 0x3743c2407b8022 0x13e40ca80a100f6 0x13d2008c0250022 0xcf436b4025808a) (w 0x2861dd874a80f7 0xd206ec3bf04ad 0xbf40d84035886e 0x3be126860a81d7)))) (q (q (q (w 0xf1c081c4890c15 0x15942c28045024f 0x48c29786810ed6 0x443d4416389e6) (w 0x1c341ce878083ab 0x71429582390a4e 0x162439b859c8423 0x19f42938211098a)) (q (w 0x14ac0e286810a4a 0x846008852301ae 0x844115c4130a39 0x35427c82bd00c6) (w 0x148429580110a46 0x40c30642118a52 0x149c1c283710702 0xbc33e85250472))) (q (q (w 0x14ac06b84eb0422 0xbe00885210a46 0x1592081c41309dd 0x57401d42118d02) (w 0xee1f28307060a 0xabc22a826d0535 0xdbc1d0840d097e 0x18341e2820d045e)) (q (w 0x125c261805900ae 0x124424584e70892 0x1dac02281fb0c16 0x48c279852f0422) (w 0x105c2b4855b032e 0xbc0ea84030ace 0x54c2a140578022 0x75402b80d10826))))) (q (q (q (q (w 0x15e008802f0ad2 0x65c0ad86810cf1 0x15c091856d02d6 0x2b202cc011005e) (w 0x65c02b8059013a 0xc40174057805e 0x1392018c681040a 0x71418f864b0982)) (q (w 0xbc02b80310872 0x48c017819702ca 0x29401e40318d02 0xb6a02cc02f0062) (w 0xfac1a5842f0752 0x65c018805908a6 0x1642017c057005e 0xbb2018c4010486))) (q (q (w 0xeba02bc3530b42 0xb7437540598386 0x454391409d869e 0x7e40b340a583d2) (w 0x2b40e78722815b 0x1c0a056c02f02ce 0x17e43064153821a 0x13bc2a2837102d7)) (q (w 0x15042a5854701da 0x180c15e816a841b 0x158c2bc850b09ee 0x8341bf816b8822) (w 0x54c09b814d0d02 0x79c0f28185032a 0x54e33e80ad005e 0xa1c1a9420d822a)))) (q (q (q (w 0x9ac1aa82430d26 0x17d414d867f078e 0x135426d84950b02 0x15141b881fb0802) (w 0x15042a1854b01da 0xd4c30f80288423 0xa415e80308053 0x15b42b1850b0c06)) (q (w 0x8440b581cb0822 0x6540c280110236 0xbc10681e90382 0xc6056868102a6) (w 0x90c26a81250e8d 0x7ec014840109be 0x1514148811b06e2 0x15042a1854b01da))) (q (q (w 0x1354140806681db 0xa4200824304aa 0x180c2b9811b057a 0x15b42b184f70a16) (w 0x6540c283d70822 0x4fc07681cb03d2 0x6540c280110062 0xbc10681e90382)) (q (w 0x804056868102a6 0xa633e81530382 0x156c2b3814d02c5 0xc418f85ca8063) (w 0xa4017801103ce 0x10e41da8029039e 0x1e042c7859c8053 0xc60ac800a805f)))))) (q (q (q (q (q (w 0x2b62a082b70a85 0x1462076c3bd0729 0xb24338412583aa 0x18a0a9c27700a2) (w 0x7141af416383f2 0xea07bc0f700c6 0xc7c34d8277063e 0xa628c802904ee)) (q (w 0x148c01483330e21 0x14640b184390022 0x152a014c06301ee 0xa9c014403b815a) (w 0x18e02480fa8053 0x24c1f0828f03c1 0x2b613d872702ba 0xef403680f10c6d))) (q (q (w 0x1b601e81670872 0x89c085829d0de9 0x24c31740f7816e 0x3dc00540fb82b2) (w 0xa9c03680fb01ef 0x3ec056805481f7 0x11d207dc06d067e 0x6ec3a7410b8f12)) (q (w 0xc3c28e84f90a3e 0x89c31183050162 0xcfc13b80ad0016 0x3ec03682050052) (w 0x224078870e80db 0xa9c03680f70113 0x107420d85e2815b 0xef404480548163)))) (q (q (q (w 0x15603680ad0872 0x9dc1034089840a 0x108420f85e2815b 0x10440588545005e) (w 0xe0018520805f 0xa058c54d0122 0x153405880ad07ae 0x1a409e83d7005e)) (q (w 0x1b404480290a32 0x15410082a700aa 0xadc36885208007 0x1b40448003055e) (w 0xbe05b80c28007 0xa02ac031035d 0x72402a406981fe 0xe017800300d2))) (q (q (w 0xdc409e824b0e3d 0x149401485190a3e 0x1a604884f8805f 0xaa415582770399) (w 0xadc163852100d2 0x149c001802f055e 0xbe08486608007 0xa9c0014069877a)) (q (w 0x18e1de80628007 0x81a001c0030a55 0x1f0c303406d80e2 0x2261d3861a80e3) (w 0x143a02ac74100a9 0xf92048c5590632 0xa039c07300ea 0x7bc3d740758cfa))))) (q (q (q (q (w 0x2c608281b4815b 0x130c26a83fd03ad 0x30e25e858108ee 0x3c600480b70511) (w 0x3de2d7813d08b5 0x148207dc2270609 0x5bc298410982ea 0x59e000843882c7)) (q (w 0x12a20b5c25b06a5 0xe8c3c3417584b6 0x6d604a81fe835f 0x11020b5c0d702d5) (w 0x6dc21f41bb849e 0x7360ee81d9026e 0xd5c1d08451097d 0x75e1aa81ec83ab))) (q (q (w 0x146a0f0c3a30eed 0xb1424141098212 0x1d6c09641ed8582 0x1b2096c105016e) (w 0x2401c406d800e 0xe608585ae8013 0x55a085c24b0bd5 0x1b520abc3e908c2)) (q (w 0xbdc17c41ef837e 0x1f0408a80da83f3 0x58a06dc4370756 0x11fc28941638182) (w 0x11020ffc5510a86 0x3f42d54201827a 0x28e21b80a2840b 0x31621b80fd0189)))) (q (q (q (w 0x83623e832d0139 0x3e40e08143087d 0x8be00082e88423 0x4ba118c19d0819) (w 0x114a079c13101e6 0xb8c0ba42358dfa 0x8f61a8832f02eb 0x43408c876f0e11)) (q (w 0x41c1de81cc84a3 0x8f619c823c839b 0x1632064c0c90419 0xf441e6813706de) (w 0x6f60de81d8841b 0xd3a12bc2250db1 0x4340f3425b8636 0x9b615c834684c7))) (q (q (w 0xa6c0f5826f07f5 0x1284273849500ce 0xb32033c1fb068e 0x65c05241eb8762) (w 0x3e40e084d0814b 0x3e621b86ad0286 0x2a2130c65904c1 0x198a02dc0ab00b6)) (q (w 0x11ec1ae40a987ce 0x12e411f8249048a 0x1a0c04c40ab891a 0x454264423f85a2) (w 0x56019801501ba 0xdf40f882190661 0x5e4019c15b0f36 0x3740a383b881bb)))))))) (q (q (q (q (q (q (q (w 0x4140bd8179002a 0xa943c6822e802b 0x419e809881bb 0x8be1ad8500820b) (w 0x56c10c87210f36 0x5e421b801d02f6 0xddc117417b8062 0x5ec205840d07ee)) (q (w 0x7c40bc843702b6 0x8be299852682f7 0x5ec2f9845f0e0d 0x10e41dd803282f7) (w 0x5ec33e817b02f2 0x18541c1842e84df 0xc32140c3070612 0x10ac13f81b1071e))) (q (q (w 0x6c614087290056 0x176015842900b9 0x17421a84c10865 0x9bc0d881a90356) (w 0x5e40ac815b0872 0xc40bd8095011a 0x7d43c5857c80bb 0xcc37482db0baa)) (q (w 0x5ec04a815b0d02 0x19f4018817900ba 0x1bf404c403182f6 0x3fc00a405d8596) (w 0x4b200ac031016e 0x2dc02a8015022a 0x5628c8031000a 0xc202ac2a30d31)))) (q (q (q (w 0x1cec11f40958bba 0x37402a80f08133 0x17414682190466 0x14227840b0812) (w 0x1408286d280ab 0x54091809500aa 0x5e40ad81590062 0x102c14587b080bb)) (q (w 0x15402e80050132 0x5e401880150246 0x2540d4815b02b2 0xc404a81a901fe) (w 0x16943b58566800b 0x3e40ad8124802b 0x56c0cb85048063 0xc407c800102c2))) (q (q (w 0x15608380ec8063 0xc601881c10295 0x2a202ec4370925 0x1740c3821b030a) (w 0x10d4187821b032a 0x14ac1d581cf0862 0xc42a581cb00bb 0x15cc30182fa812b)) (q (w 0x17dc2b182210aea 0x7ec08540998822 0x15142a0803b0a8e 0x184c16680430132) (w 0x17421b81e3023a 0xee19e81430062 0xd8c29483550c55 0x12842c081fb0826))))) (q (q (q (q (w 0x1d8204cc5250686 0x5dc04c40a9886e 0xadc05480df0076 0x171402e80950286) (w 0xc428e805d067a 0x7dc08585268077 0x10041b7836b079e 0x14c1a184a30b12)) (q (w 0xd40218185032a 0xec13480e70146 0xd60a18095086e 0xee07381430151) (w 0x87c1d684ad0615 0x9c00483c9006e 0x2621b804d04ce 0x166a013c7550a4d))) (q (q (w 0x17dc0f181850416 0xf841f380270442 0x124005815d04fa 0xc3c02982eb0012) (w 0x2241bd835b0086 0x3f409780e50412 0xec19e8143086e 0x132004c095006a)) (q (w 0x78c068811d0792 0x394004819503d2 0x50c21b80fd025e 0x3f401786a68013) (w 0xbe0048143086e 0xadc1cd8221004d 0x25401a80610012 0x224065804300ba)))) (q (q (q (w 0x10dc07e812f01ce 0x4c401785230286 0x260a1843701fa 0xc40cb821b0079) (w 0x148a004c5230012 0x24008c5190022 0xdb43b3861c804f 0xa7a017c0e7077e)) (q (w 0xd615c80318106 0xce0cb80330cf1 0x60201bc1970d59 0x7431b4005800a) (w 0x140be401d803e 0x7e32481fe800b 0x136201dc77d00a9 0x45412840498676))) (q (q (w 0x1560f8826080a7 0x1b202ec33b02a5 0x7cc02a40618126 0x1b6169807a80ab) (w 0x5a4142806502ad 0x63c2ff809f02e2 0x11a422682bd0106 0x19624a84d5093a)) (q (w 0x2c2044c2b70cc5 0x169c28d4093816e 0x7642e080bc812b 0x148a04cc51f0a46) (w 0x724219409f87ea 0x2a6067834e8147 0xa2058c0270051 0x145a014c0b10672)))))) (q (q (q (q (q (w 0x14ac29385250932 0xdc01940b18a42 0xce354803d0052 0xcc01bc1cf0bb1) (w 0x86c0b240b78052 0x32e01481970eda 0x32c0e281190d39 0x103205bc033016e)) (q (w 0xd241a5843906ca 0x2940e28119086a 0xcc0148197000a 0x1dbc0274005816e) (w 0xcc01481df0232 0xa40cb85c7000a 0x160148033006e 0x42004c009054d))) (q (q (w 0x160028009000a 0x1435280270cfa 0x263c78130800b 0xf92008c0fd01e5) (w 0x14aa013c27b02be 0x64c2cc4029812a 0x13fc3da85548067 0xde2a885530aae)) (q (w 0x18a04ac28f07f1 0x5042754063828a 0x63c3da40a58a4e 0x32e033865a816f) (w 0x148a06ec7b9009d 0xabc23a85bf0686 0x19c14f40e585c2 0x154c2a780e78496)))) (q (q (q (w 0x15542508681092a 0x3940ec81ff003e 0xabc0c2804f07ae 0x7e16a852105c2) (w 0x7c27f86cf0a05 0xb9c17081d3039e 0x117c33e830f055e 0x7e06e8185036e)) (q (w 0x140c153842d0a31 0x752072c50709fe 0x8041ae83c3048e 0xa9c28c81fb027a) (w 0x16fc32485670aca 0x11cc23a85810bea 0x105c1eb81d908da 0x3b602785f106de))) (q (q (w 0x12842a7849501cd 0x16ec2a986490572 0xf5c07280ed0aaa 0x6dc20b867d061e) (w 0x3740e78377030a 0x117c1098521063e 0x396027801f0be2 0x153c32284b506b9)) (q (w 0x16ec2a981a706aa 0xdbc20b830f0aaa 0x2aa073c04f0be2 0x17c2b780190086) (w 0xd1415880150496 0x1af42b240198686 0x11d42c085bf0032 0x39c0ec846d08e6))))) (q (q (q (q (w 0x17c41b7830f07ae 0x69c1aa8521063e 0x84c0728199009e 0xddc0c281b70cfa) (w 0x4542f8821d042e 0x117c00f81cf0236 0x114a00cc0dd009e 0x117c00c87a30432)) (q (w 0x1dba00cc03d009e 0x6421b83ab0bee 0x6417a804f007a 0x7e114823a8033) (w 0x13c00c871b0079 0x13e23b86d48033 0xd0c1a382490621 0x13e40c9852a80bf))) (q (q (w 0xadc03d85208157 0xc6c1a840dd855e 0x95412f805481cb 0x12626980490592) (w 0x9c202ac371024d 0x13e2073c045027e 0x1bea076c52b057a 0x1a8a003c007067a)) (q (w 0x5d418d40f18776 0x114c16d802a81f3 0x7d2015c3eb046a 0x159207fc75304b2) (w 0x4162ae85710e62 0x7740ec81370241 0x42e0e38674820f 0x15aa090c0e90605)))) (q (q (q (w 0x49629a85030b0e 0xb6a024c0cd0091 0x272093c34f0caa 0x27619c847d0636) (w 0xc2096c18f02e5 0xcf41034031857a 0x5160d781e08283 0x47a0a5c19902fd)) (q (w 0x85418d411f852a 0x35c0b5825a82a7 0x1b8c32082ec81af 0x3c429441578746) (w 0x5663af852881e3 0x57e0a181c50ef5 0x58600281010d65 0x16e408683eb0b65))) (q (q (w 0x18ca0b2c1c5000a 0x71400281e700a6 0x1ecc08c85b280a7 0x5a60e2800509ca) (w 0x5ae3998161063e 0x5c629180890a55 0x464187843107ce 0x79c2e581850336)) (q (w 0x5ac0e2852103ca 0x166c1d285a482eb 0x148c0b882b7061e 0x5d4068816b0a42) (w 0x149a0b8c19b030a 0xadc11c84eb0c86 0x1e9c007839d0a46 0x714290817107ce))))))) (q (q (q (q (q (q (w 0x3440af851902d6 0x3e0cd852b02ea 0x10c407583d90731 0x1e14086811909ca) (w 0x5840e2800f0bbe 0x5a405f80d8801f 0x14c0b58785029a 0x58400781650c7a)) (q (w 0x6841f581da80a7 0x140b0800f00a6 0x159c1b88124801f 0x14e2b587590aca) (w 0x2fe0fd824d0cb5 0x14ec01282710ae1 0x3661f28528804b 0x14a2073c24f01cd))) (q (q (w 0x11f40724007800e 0xac000819c81cb 0x10c408c83b3090a 0x3c21b81c90146) (w 0x1bfa015c339067a 0x179429440a38292 0x4960fe852a8233 0x14a20a6c2770a51)) (q (w 0xf8c294415f87c2 0x5961ac852882c3 0x14a20b4c3eb0a51 0x9d4294416b87de) (w 0x5d613e852882e3 0x14a20adc15b0a51 0x574294417787da 0x5e6311852882bb)))) (q (q (q (w 0x14a20bdc3d706b5 0x1a1c294417d8ca6 0x65631b85288303 0x14a20cbc32b0a51) (w 0x1c5c29441998af6 0x6a61118528834f 0x14a20d5c3230a51 0x26c29441b18eba)) (q (w 0x7161eb85048137 0x1a2a03dc07b0a51 0x1bcc29441c787ae 0x73e38185288397) (w 0x14a20e9c76f0a51 0x189429441d58f56 0x77e10a852883b7 0x1bd20f1c5930a51))) (q (q (w 0x84c29441e587ae 0x7f63d9852883e7 0x14a20ffc4530a51 0x28429442018dee) (w 0x81e30885288143 0x14a203bc0770a51 0xf5c095405d80ba 0x1c61eb80708257)) (q (w 0x14a2039c0730a51 0x18ec2944209866a 0x85637685288427 0x14a200ec01d0a51) (w 0x1ad429442198e36 0x37606e85288437 0x14a2013c0270a51 0x1b429440ff81fe))))) (q (q (q (q (w 0x876333852880db 0x14a210fc6470a51 0x54c294410b8216 0xae015852882a7) (w 0xd42111c42509e1 0xea432f40f981f2 0x7440548633086a 0x2a61998339019e)) (q (w 0xf3201dc1650075 0x88a067c1f303be 0xadc0448697049a 0x15442eb820c83a3) (w 0x7461e6836f03a2 0x15ac27a824d0049 0x1b0c09b861903a2 0x59401241d1876a))) (q (q (w 0x2240b3816e804b 0x16fc0b2810482df 0x41c022847504e2 0x5bc2a885d709e6) (w 0x14840e88243004a 0x146421883e7019e 0x51c0868115022e 0x1b0c09b8151029e)) (q (w 0xc3c1d8816d076a 0x181a012c45f063e 0x9422f81af021a 0x10d408a87ba804b) (w 0x43c08c83b1004a 0x961d88025086a 0x17241bc873907a9 0x5a40e98325022a)))) (q (q (q (w 0x961d880250432 0x940bd81ad0031 0x51c0b38230808b 0xedc28483730afe) (w 0x117c1bc816d008a 0x94095831f0762 0x1141d28018808b 0x1140bd8070808b)) (q (w 0xedc05c4071804a 0x1140e3811500e2 0x1b041ba4025804a 0x1f403580d8808b) (w 0x78a035c29507b6 0x1c60ac807300de 0x1140fa40738362 0x59423583a30332))) (q (q (w 0x1f619c8320808b 0x4b205cc5d30801 0x18c40af40838106 0x4dc0db8144819f) (w 0x4160c581dd0dce 0xce418f86e3046d 0x344026410d83e2 0x47411380e903ce)) (q (w 0x464050812f0262 0x40a180fd01e6 0x28600283390342 0xb22024c33b0091) (w 0x1460a6821b00a2 0xcf4101814d0559 0xc043a8801881d3 0x10dc00887c1022a)))))) (q (q (q (q (q (w 0x22079c33f0002 0x484034804d01fa 0x2fa004c43702ca 0x13ac15b804d80ce) (w 0xcf429085250a56 0x40048339002a 0x2611587950672 0x13ac24f804d0a49)) (q (w 0x1e5400ac2b70456 0x13619e85210a56 0x10dc081804505dd 0x19c35f82ee80cf) (w 0xce4000804d049a 0x2600c80090f2a 0x148c295824d0029 0xcf419c80190a42))) (q (q (w 0x344051401589d6 0x6c10180f0809b 0xce407c401b81d2 0x20e071808280cf) (w 0x992051c153069d 0x18e43c5817704aa 0xb940cd87bf06a6 0x22c15440e981aa)) (q (w 0x3e6059821281e3 0x28e16980a306a5 0x87a081c3390c7d 0xef4102410f867a) (w 0x461de8010822f 0x14aa08cc3bf0241 0x143204cc0290132 0x47628f852d03de)))) (q (q (q (w 0x902013c02700e5 0x1405441218932 0x5543cc805c8153 0x28e19e80a28257) (w 0x9b2003c08b000d 0x17fa045c2430b7e 0x1c1c00c412d8836 0xac08981ce825f)) (q (w 0x1482015c1c90862 0x148c27c833d0572 0x71428e41138672 0x4c620784130a5a) (w 0x11d209bc24309c1 0xe8c08284e10116 0x11dc34a408b886e 0x51613681b70956))) (q (q (w 0x66427082530029 0x14920a3c4370746 0x51c293820b0066 0x14ac24f81130326) (w 0xce002851f0262 0x1d3c044c41d0111 0x4a40a3c1930082 0x1408980330a5a)) (q (w 0x512019c2970a56 0xe8c27083670486 0x127c29287b50a4e 0x10dc0c981470a5a) (w 0x44c019851f02b6 0xa5c29580050262 0x4a628d80338a46 0x127c24c820b0cb5))))) (q (q (q (q (w 0x14ac0a3852d0116 0x148409881130182 0x4a4019833d0212 0x82c36584ea8117) (w 0x149432d80bf0486 0xf424f84990a3e 0x42429081130116 0xce0198131067a)) (q (w 0x128426a812d0685 0x126401a849500ca 0x4c4089852b093e 0xcc0d1833d0a42) (w 0x13e419c85230252 0x4ba045c0190067 0x22c01980c183f2 0x304296408b82aa))) (q (q (w 0x127a060c019081e 0xac00c41298116 0x84a015c03302d2 0x643bc81db0fa6) (w 0xcc21b802b0a5a 0xd04275402b8116 0x19bc05f82430416 0x148c29284990212)) (q (w 0xac29083390a36 0xae0948113067a 0xce00281430021 0x4c2015c02b09f1) (w 0x10dc108408b8182 0x364037805a817f 0x1b8403580950016 0x46417f8117033e)))) (q (q (w 0xbc3bf807700d2 0xcf421b81650b16 0xac00480010116 0x47c1fc405b8032) (w 0x1b841ca830105ea 0x3f40178077018a 0xcf421b81650b16 0x16c01580010116)) (w 0x2f8032 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(1,74962256289212361784475745),(2,1581239),(3,1035946122064060530),(4,122608029999248),(7,139102583791803),(8,126456052449455),(9,106115422748817),(10,14966800528),(11,8265010643116403949720),(12,2039994),(13,127008022519922),(14,896319142465953906),(15,12322843922188183601222),(16,828762948696744074),(17,139104932561010),(18,16980516919),(19,1017931725500735602),(20,136352328237113),(21,1826968),(22,13208337187767973240879),(23,1040454674191745210),(24,12618117929805699014681),(25,15436619951),(26,12618009843414642122777),(27,614090803521236679886690058296),(28,4169401058205087760431),(29,127006143799410),(30,2064570),(31,53332153016342),(32,4612231005115496538168),(34,1139543212849684594),(36,123709487816849),(38,1121502421832638609),(39,1950120765420961839),(40,123709823836274),(41,5030631862445970836595770831593519),(42,36574175471421786637598734),(43,614086269754220192650973413528),(44,106115422830749),(46,1035951623783383154),(47,1837662170403053656),(48,8486502191233452327059),(49,11745239179),(50,849264348114804446113095409689),(51,15100747921),(54,1013428123927109746),(56,124259243548786),(57,1017931725769457778),(58,9150621010532305518689),(61,118761685311602),(62,123709018054801),(65,93696215596118192817561625),(68,37783396411922746649845816),(69,1826931),(72,9298023790046486437952),(73,102816284008587),(76,74961665822243220898897980),(77,1121530462801936498),(78,132506251952281),(79,193529079799896),(80,9150657039879751802994),(81,1013428124397019250),(82,131951059542065),(83,1445724206372880413),(84,1139547060267655325),(85,136349642924089),(86,139104597319885),(88,13208985781440458965030),(91,4464621029226963197977),(92,1544801199621603384),(94,1585333595798208599),(95,122608500039855),(97,888878731603387024313852297264),(100,1085491220153868441),(101,34458186325193663852445766),(103,9150580471538992431218),(107,1013431976446140561),(109,16980369585),(110,608052477799702617),(114,8892344075500691595409),(115,4169428079252425007121),(116,75264487721598021612544114),(117,995407130697097386),(118,136349643120727),(119,12322888965331752198158),(120,8191327264458147045523),(121,9187514499229413482593),(122,100615582834826),(123,4169256925423617753102),(124,842273747042017394),(125,122060556353675),(127,127008157302898),(129,123709823721632),(130,11807055750379109621815),(131,11806979150154056605752),(132,117659959230487),(133,623996741539576004203577925746),(134,139104395993289),(135,118761685434482),(136,6825804267362915459119),(139,11745239182),(142,11807051219843796574255),(144,1504328725218017294),(146,136349643186265),(147,75263934305763911932313745),(149,1135030815585534077),(153,106394770402078996147478615),(154,824242854582960266),(155,596759038729228549667041058872),(160,1035946125889290374),(165,1121496924475826326),(166,14430134386),(170,2064499),(171,9335169526510336524440),(173,102816619585650),(174,100617327632498),(176,1099002567986659442),(177,1116998272919207993),(178,15504007282),(180,139104933027954),(181,139104664330354),(184,14295916658),(186,14161174642),(188,118211057238130),(190,1017928977057505394),(192,1139547610761887858),(193,824256600088977543),(195,1117015867252736089),(198,8597218688323234226386),(202,842273746773524594),(203,1139540463198052466),(211,1139547609486778482),(212,8486344548204064129138),(213,9335070436872905252978),(218,8191327264457543311495),(221,4169432570757491589137),(222,15090877872899011051560),(229,842274297670066290),(230,1441254696840339512),(233,1139547610761625714),(234,1098993770350174322),(235,1589895470011703334),(237,103366643867762),(240,139104395788476),(241,118207835979890),(242,129755929460851),(245,9335169526511745941680),(246,1837521980254421017),(254,1139547609687883890),(255,1139547609419415666),(256,1139547610426032242),(259,999920076105867378),(260,139100771770482),(261,16106922065),(263,8781695141208057888977),(265,842273747041992818),(266,102816619380850),(269,120960776331378),(270,102816619257970),(277,1523827),(278,61151627521332319459810089664795770952),(279,1657456613932204080),(283,8892344075504718643412),(286,139103321661585),(298,123709286916241),(299,999920077314154653),(302,15975961310911032246286),(305,106115489947808),(312,31133049948863736691679246),(313,2064443),(329,4169450602750603173935),(339,1818799),(356,123709622509772),(357,136903762043084),(365,136904298930380),(367,4169450602748791193647),(377,34156139369243293977493518),(397,15101305032),(436,106113677393936),(450,9664061455),(463,37783101318056363772248104),(506,193521630584920),(522,217711624732730),(541,3416349),(542,27447951400),(545,2810167),(552,3252579),(555,2398346971951317467150),(561,3383607),(572,1824026575072108616),(579,16980385979),(583,3514703),(585,1949911),(586,3383639),(588,15435751495),(591,1892466),(601,195164521971718),(615,36574175471422335386845231),(625,3416445),(627,3383631),(638,1008925627905581208),(640,139104194674875),(651,13208413754460270542886),(704,3383655),(705,2941249),(708,3449209),(714,119311441690777),(719,123709823385754),(727,1441214007528063023),(734,139104396050640),(735,3514721),(736,2892097),(744,2398324453952576495638),(749,15973753047),(755,2398346971951317434382),(762,3481969),(768,13208332681418425950255),(772,1139532765609935048),(779,139102985756733),(787,139104194674893),(790,122059885076619),(799,1013431976714641568),(802,193521630584924),(805,139104597319868),(806,999917328870744214),(807,122059885224090),(808,851278746333962378),(811,1441220604597829661),(813,3579064714900986707990),(827,819740354534367366),(830,1974494),(832,1892574),(840,122060556353741),(847,4464580488581832212536),(848,1139544861982859464),(853,98416425255046),(856,7464553199813961816979552584138841),(859,118207768879242),(866,13872496542763753201720),(874,1441214007528095791),(882,1974487),(883,1441218405574606903),(894,136903761952921),(898,1892567),(899,16980345019),(911,4169432588351825379376),(917,139104395927756),(920,1585333595798167632),(952,67103352950441142543122578),(964,235852828254296),(982,9150688561780017922200),(995,193528878473313),(1002,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573450,get4 s2573450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x41c23684e70241 0x10d4010811b030a 0x2c11082f502ba 0x18c1cb80430096) (w 0x147c07e83ab022e 0x404584370012 0xbc19e85210056 0x36c0084021807a)) (q (w 0x84017802b0002 0x2d410a4011807a 0x24c0c1800b0043 0xac000808b02b6) (w 0x4045803a805f 0x14b201dc0110056 0x106c121820b0b7a 0xffc39880bd06de))) (q (q (w 0x11d42c485bf0802 0xac00081cd08e2 0xa419e8521056e 0x44017851f0a56) (w 0x3cc01540438a46 0x10c008802f0076 0x2840f440118a46 0x10dc004814901a2)) (q (w 0x4401580010116 0x2402680148013 0x26008802b0002 0xac00080bf0021) (w 0x12cc1ab40018012 0x619c80008013 0x433e4011854e 0xae0008680802b)))) (q (q (q (w 0xbe12283150689 0x10f401dc1ed00bd 0x1462021c02f0322 0x421c40118022) (w 0xd3410b820e8097 0xc7c31380ff03ea 0x13600081650776 0xed40f0811503d5)) (q (w 0x1ac4200405b821a 0x11cc2c485f50d8a 0x41b881d908e2 0x954081805680bf) (w 0xccc11e8049019a 0x16fc11640498002 0x11d415f82c30bea 0xdc4373869f08e6))) (q (q (w 0xc7c02840578496 0xabc187821a80a3 0x8da031c3f50c8a 0x193402e4069832e) (w 0xbca035c001029a 0x1be09e84570c2e 0x5a40d3818d080d 0x35a03bc001029a)) (q (w 0x4348408b8002 0x25606a809c8127 0x22c09382e10635 0x2e4018408b8002) (w 0x19441c38160813b 0x1a840b880fb060a 0x18fc3d682ed0c96 0x418f859f069e))))) (q (q (q (q (w 0xe8c0ab80688143 0x7a034c001063e 0xac4125864503f6 0x9e4078401f856a) (w 0x75c03940b58002 0xadc065407380c6 0x1cc05cc5210932 0x20c221803080e7)) (q (w 0x141b880728063 0x82c293849f0a4a 0xef424980b880e7 0x149403980e30a32) (w 0x64115820b0a56 0x433e85230056 0x20e115849e80e7 0xc1205cc0010559))) (q (q (w 0x432740bd8002 0x30600081aa817f 0x1dc2062c0010c11 0x431640cb8002) (w 0x35e0008206819b 0x6d2001c0010005 0x403a40d98002 0x186000806080eb)) (q (w 0x42a064c0010191 0x407240db8002 0x3c6000825681cb 0x1462000c00101d1) (w 0x28c29080e70066 0xce292823d09d6 0x2a401980510141 0x272019c5270456)))) (q (q (q (w 0x14429082bd0932 0x35427c818f0456 0x149c29283710066 0x48c0d440338a56) (w 0x1860918060813b 0x1ce00280730a35 0x20c03980250065 0x1428d8019007a)) (q (w 0x10043c484dc8067 0xca4286407386e2 0x148402b821b0372 0x8ac03982af056e) (w 0x14ac291851d0a4e 0xcc014851f0a4a 0xf4012841702da 0xadc09b8730804b))) (q (q (w 0x7dc03f80b880af 0x118c2c081730c02 0x2940dd408381c6 0x14340b5804909d6) (w 0x17c0db81b90c96 0x12618f852706e2 0x9401e822b00b6 0xa428f85250a3a)) (q (w 0x64295816d0066 0x170402b40258056 0x1f1c0c0403d820a 0xb7c23a839d0b7e) (w 0xe7414940578daa 0x6dc0fe81d3061e 0x147c291852700ae 0x96012851a80af)))))) (q (q (q (q (q (w 0x1c7a02dc0330a3d 0x14ac001837101ba 0xe29285270496 0x9ca02fc5bf00c5) (w 0x127c09e800300ae 0x16c28e85270a46 0xcc008822b004a 0x13340d2804e8007)) (q (w 0x8f41c2822f00de 0x4f418f80490156 0x147c293827306e2 0xcc29585250a3a) (w 0x6411580110006 0x34c07240038056 0x96017803a8033 0x68c001c0150005))) (q (q (w 0xce02c8002805f 0xa01dc1010005 0x70c00140498166 0x1660d98002809f) (w 0xa02dc15b0005 0x724001406f8382 0x2960be80028143 0x1052054c1950005)) (q (w 0x27400140b3805e 0x34e3838002813b 0xa060c0c10005 0x75400140cd819a) (w 0x3960ed800281bb 0xa06bc0d70005 0x4c00140e981d6 0x3ae10980028027)))) (q (q (q (w 0xa079c5010005 0xbc03240fb842a 0x7600e8002805f 0xa032c4870005) (w 0x3c00140fd843a 0x3fe1048002801f 0xa080c1cb0005 0x3e400140f181e2)) (q (w 0xe010800281f3 0x53401380db0015 0xa415b80728043 0x9e29385250a56) (w 0x30a00fc01f07e9 0x33c06b407386e2 0x16fc00f40cf82ea 0xb2404f401f891e))) (q (q (w 0x3a40f2409f855e 0xec05083ab01a6 0x10c0de40d382aa 0x11b425080250272) (w 0x1403a8550804b 0xcc02782628087 0x13e1c880588067 0x4202cc2b90cb5)) (q (w 0x3fa02bc0d300ae 0x6740ff407581a6 0x15c27e872a81af 0x1d4100807701ae) (w 0x2b416d405781a6 0x5a403a80d700ae 0x33c027405781a6 0x33404b86ab00e2))))) (q (q (q (q (w 0x34c0a6817903c6 0x27c03d404f80ae 0x16fc069814d017e 0x6c01b85af08ea) (w 0x15c0b18011009e 0x502027c0d30a4e 0x34c3828677029a 0x20c292404f809e)) (q (w 0x146c059845106ae 0x11b40698011029a 0x13c00d80370b5e 0x58c20b80d30a4e) (w 0x149a00dc01100ae 0x58c01b80530072 0xeec0b280f2809f 0x6c2908187009e))) (q (q (w 0x6e02b80d30022 0x1161da80d30089 0x1264295802f0069 0x105c27c85230a36) (w 0x6c3728521008a 0x13200dc05701a6 0x34c0b280c100a2 0x6c0698050805f)) (q (w 0x1494267852a806b 0x58c28f80ed0a4e 0xbc01a852100d2 0x15c06980110036) (w 0xdc0c281008037 0x49401c402f8086 0x149c05580110a46 0xac02880d3005e)))) (q (q (q (w 0x15c00d80d3002a 0x14ac05584ce8037 0x149c292852101da 0x54015801b0a3e) (w 0x148a00dc01100ae 0x16bc23a85bf00c6 0x34c29380110a3e 0x13e40c4851a805f)) (q (w 0xbe017851f006b 0x17440b984630049 0xbe00a802e804b 0x149429680e30049) (w 0x4427c85230a36 0x147c0178109006a 0x1432012c02b0036 0x11b412f865700fa))) (q (q (w 0x4ec231852709d6 0x442e88173027a 0x1ac084402f8a5a 0x1494071802f00fe) (w 0x6c06984f90a36 0xac012851f0022 0x11d2012c51f006a 0x34c00885af00be)) (q (w 0xd600a8526805f 0xd2017c523005e 0xd600882b90072 0x13e401a802f0a41) (w 0x61404e402f8a46 0x34c28f802f006b 0xbe012802b0022 0x4ac00582cf01b1))))))) (q (q (q (q (q (q (w 0xde296801100c2 0x109c05d8079073d 0xd8c05e80e1061e 0x3741aa838b07ce) (w 0xacc15d826b014a 0x1254008829f0542 0x138c21d846d0b02 0xe606981fb08de)) (q (w 0xd8c004c0470011 0x20405480df01ee 0x2bc286803900fe 0x39407580f9036e) (w 0xc005800d0076 0x16bc23685810096 0x3f400880150a4e 0xdc29080d303f6))) (q (q (w 0x149427c852d01fa 0x147c01a80d30056 0xbc00d802b0022 0x14aa006c0d3004a) (w 0xe8c28d8523007a 0x5e41c580708037 0x43c03d80cb0cee 0x34c0a6800d000a)) (q (w 0x20c1aa809a804b 0x128400b8185080a 0x14037852300c6 0xac00a85270a4a) (w 0xb2c04983270022 0x534006804b004a 0x34002851b01a6 0x14ac05b8522802f)))) (q (q (q (w 0x149c01584f90a4a 0x1428d8017002a 0x82c02c4017801a 0x5427c84990a46) (w 0x1400b81090a42 0x9200bc02b001a 0x34c2ed805d059e 0x22a012c0170056)) (q (w 0x149c07384eb06d2 0xcfc01580110a4a 0x540128521002e 0x34002851b001a) (w 0x1494018852a802f 0xac00884f90932 0x146c00b80250a42 0x8a006c00d000a))) (q (q (w 0x1ada00bc0d30142 0xb640a6810f019a 0x1802011c0d3001a 0x29a012c11d0b06) (w 0x14b4286811d0416 0x5c00885230a4e 0x7e00f84ba805f 0x12c420684790221)) (q (w 0x1f54016835706de 0x14b4292803f003e 0x4406985230a3e 0xac00b80230a42) (w 0x9c400487d4802f 0x148c105813d003e 0x149404280870a3e 0xac00880d3002e))))) (q (q (q (q (w 0x3c2004c0230a42 0x242934017864e 0x3401780170dfa 0xc09a40098a36) (w 0x3402d814b01fa 0x334005402d81a6 0xb400a8008805f 0x3435b810e8013)) (q (w 0xc6069814d019a 0x23c05c81f70049 0x314010800b06aa 0x165416b8225002e) (w 0x1c06685250062 0x34069814d0a4e 0x5e01580110012 0x5c29080270a45))) (q (q (w 0x5e28d80090056 0x14b402080890131 0x148c295801b056e 0x14841da851f0052) (w 0x5e00480170dca 0x15442aa80910c89 0x6e23684a103b2 0x1604058814d0171)) (q (w 0x3fc07281b70036 0x2a407d80df0092 0x74080808d030a 0x3f400180150016) (w 0x34c0158009002e 0xc940494003801a 0x34c0a680310b2a 0x1940014009801a)))) (q (q (q (w 0x53405a802e802f 0x34069806d05a6 0x6fc064850c8037 0xe1407385e70a4e) (w 0x13ac09d80e3001a 0x19c290801d8022 0x149428d800d0046 0x1ca012c0d3093e)) (q (w 0x6429380b1027a 0x14ac00d8521003a 0x19429680250052 0x38c28f8003001a) (w 0x146c069849f0a4a 0x30c28b40198022 0x5fc24c80df030a 0x6c07a85210152))) (q (q (w 0x14b402d800d01fa 0x14ac1b88011027a 0x149406980150a4e 0x5c016851f0056) (w 0x3a001c0030032 0x4a004c0030012 0x3e006800301a2 0x38c1b8801f06c1)) (q (w 0x149429585270932 0xac008851b0a46 0x149a009c003000a 0x5e275852501ce) (w 0x5401185210a36 0x3c0158003000a 0x12f430040158022 0x23c05c81f704ba)))))) (q (q (q (w 0x8400580e306aa 0x53400380cd0a4a 0x2400680d30a36 0x54008800f070a) (w 0x1e00180050056 0x1c29080150025 0x13ac0778524800f 0xca005c4a109ce)) (q (w 0x4e001800d018e 0x24291800b0265 0x1484008800f070a 0x4c00a802b0dca) (w 0x4fc02a4007800e 0x14e429d8537049e 0x254000801109da 0x35403380a30a42))) (q (w 0x1400680d3000e 0xac1c280170006 0x28c29080950022 0x34c00380d500ce) (w 0x3001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h79 h86 h90 h95 h109 h117 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2573450 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1782,(R (R Z3096 u59 59) u64 64),(R u1 Z12 1)⟩,⟨Z516,Z2117,Z3639,Z516⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u109 Z2317 109),Z3929,(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2699 u84 84) u114 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z139,Z1852,(R u61 Z3186 61),Z139⟩,⟨Z597,(R (R Z2196 u47 47) u59 59),Z3758,Z597⟩,⟨(R u86 Z1126 86),(R u109 Z2359 109),(R (R Z3970 u15 15) u79 79),(R u86 Z1126 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z2778 u22 22) u50 50) u53 53),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335,(R u86 Z287 86)⟩,⟨Z713,Z2236,Z3823,Z713⟩,⟨Z1202,(R (R Z2456 u47 47) u64 64),Z4054,Z1202⟩,⟨(R u86 Z1528 86),(R (R Z2880 u55 55) u64 64),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z403,(R Z2058 u103 103),Z3561,Z403⟩,⟨Z924,Z2266,Z3869,Z924⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2619 u55 55) u59 59),Z4122,(R (R Z1282 u81 81) u90 90)⟩,⟨Z1649,(R (R Z2961 u123 123) u125 125),Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1798 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),(R u65 Z28 65)⟩,⟨Z541,(R u98 Z2148 98),Z3680,Z541⟩,⟨(R u117 Z1065 117),(R (R u109 Z2326 109) u125 125),Z3938,(R u117 Z1065 117)⟩,⟨Z1400,(R u117 Z2736 117),Z1400,Z1400⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u34 Z1910 34),Z3220,(R (R Z191 u66 66) u84 84)⟩,⟨Z614,(R Z2219 u123 123),Z3763,Z614⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2365 109),(R (R Z3978 u15 15) u79 79),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1479,(R u117 Z2787 117),Z1479,Z1479⟩⟩,⟨⟨Z329,(R u39 Z2016 39),Z3399,Z329⟩,⟨Z816,Z2250,Z3830,Z816⟩,⟨Z1216,Z2465,Z4062,Z1216⟩,⟨(R u86 Z1535 86),Z2895,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2062 u103 103),Z3579,(R u65 Z440 65)⟩,⟨Z962,Z2271,Z3896,Z962⟩,⟨(R u18 Z1297 18),(R Z2642 u123 123),Z4138,(R u18 Z1297 18)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z2990 u50 50),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1827 98),(R u63 (R u61 Z3128 61) 63),(R u65 Z115 65)⟩,⟨Z548,(R u98 Z2158 98),Z3688,Z548⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2341,Z3950,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1406,(R u117 Z2745 117),Z1406,Z1406⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1932 98),(R (R Z3225 u125 125) u128 128),(R u1 Z207 1)⟩,⟨(R u109 Z653 109),Z2224,Z3773,(R u109 Z653 109)⟩,⟨(R Z1179 u95 95),Z2370,Z4035,(R Z1179 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u86 Z2794 86),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2031,Z3488,(R (R Z351 u79 79) u103 103)⟩,⟨Z820,Z2255,Z3849,Z820⟩,⟨(R u86 Z1224 86),(R Z2485 u128 128),Z4070,(R u86 Z1224 86)⟩,⟨Z1542,(R Z2909 u128 128),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2089 u33 33) u45 45),Z3616,(R u65 Z447 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2275,Z3903,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2652,Z4156,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1736 98),Z3003,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1839 98),(R u61 Z3182 61),(R u65 Z127 65)⟩,⟨(R Z560 u79 79),Z2179,Z3721,(R Z560 u79 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2345,(R (R Z3963 u15 15) u79 79),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1430,(R (R u117 Z2751 117) u125 125),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z237 65)⟩,⟨(R Z665 u79 79),Z2230,Z3789,(R Z665 u79 79)⟩,⟨Z1187,(R u127 (R u109 Z2411 109) 127),Z4046,Z1187⟩,⟨Z1503,(R u127 Z2841 127),Z1503,Z1503⟩⟩,⟨⟨(R Z378 u16 16),Z2054,Z3539,(R Z378 u16 16)⟩,⟨(R Z825 u79 79),Z2259,Z3861,(R Z825 u79 79)⟩,⟨Z1273,(R u117 Z2525 117),Z4078,Z1273⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z2947,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z471,(R u109 Z2103 109),Z3620,Z471⟩,⟨(R u86 Z1051 86),(R u109 Z2307 109),(R (R Z3919 u15 15) u79 79),(R u86 Z1051 86)⟩,⟨Z1370,Z2690,Z4167,Z1370⟩,⟨(R u39 Z1751 39),(R (R Z3017 u90 90) u114 114),(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1792,Z3112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z522,(R u34 Z2122 34),Z3641,Z522⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u109 Z2320 109),Z3931,(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u117 Z2729 117),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z172,(R (R (R Z1877 u33 33) u45 45) u53 53),(R u61 Z3187 61),Z172⟩,⟨Z603,Z2200,Z3760,Z603⟩,⟨Z1129,(R u109 Z2361 109),(R (R Z3972 u15 15) u79 79),Z1129⟩,⟨Z1447,(R u117 Z2781 117),Z1447,Z1447⟩⟩,⟨⟨Z300,Z2011,Z3337,Z300⟩,⟨Z722,Z2240,Z3826,Z722⟩,⟨(R u86 Z1210 86),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4056,(R u86 Z1210 86)⟩,⟨Z1529,(R (R Z2881 u55 55) u64 64),Z1529,Z1529⟩⟩,⟨⟨Z405,(R Z2059 u103 103),Z3572,Z405⟩,⟨Z935,Z2267,Z3874,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2620 u55 55) u59 59),Z4123,(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z2963 u125 125),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1799,(R (R Z3120 u123 123) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z542,(R u98 Z2151 98),Z3683,Z542⟩,⟨(R u117 Z1069 117),(R (R u109 Z2327 109) u125 125),Z3939,(R u117 Z1069 117)⟩,⟨Z1401,(R u117 Z2738 117),Z1401,Z1401⟩⟩,⟨⟨(R u1 Z195 1),(R u34 Z1918 34),Z3222,(R u1 Z195 1)⟩,⟨Z615,(R Z2221 u123 123),Z3764,Z615⟩,⟨(R (R Z1154 u31 31) u55 55),Z2367,(R (R Z3979 u15 15) u79 79),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1490,(R u117 (R u86 Z2788 86) 117),Z1490,Z1490⟩⟩,⟨⟨Z332,(R u39 Z2019 39),Z3417,Z332⟩,⟨Z817,Z2252,Z3831,Z817⟩,⟨Z1217,Z2474,Z4063,Z1217⟩,⟨Z1536,Z2898,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z441 65),Z2064,Z3613,(R u65 Z441 65)⟩,⟨Z963,Z2272,(R (R Z3897 u15 15) u79 79),Z963⟩,⟨(R u18 Z1303 18),(R Z2645 u123 123),Z4139,(R u18 Z1303 18)⟩,⟨(R u34 Z1723 34),Z2992,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1828 98),(R u63 (R u61 Z3137 61) 63),(R u65 Z117 65)⟩,⟨Z554,(R u98 Z2160 98),Z3706,Z554⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2342,Z3952,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1413,(R (R u117 Z2747 117) u125 125),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R u109 Z654 109),Z2227,Z3774,(R u109 Z654 109)⟩,⟨(R Z1180 u95 95),Z2371,Z4039,(R Z1180 u95 95)⟩,⟨(R Z1498 u125 125),(R u86 Z2799 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z2051,Z3496,(R (R Z352 u79 79) u103 103)⟩,⟨Z821,Z2256,Z3854,Z821⟩,⟨Z1228,(R Z2486 u128 128),Z4073,Z1228⟩,⟨(R u86 Z1546 86),(R Z2910 u128 128),(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u65 Z449 65),Z2094,Z3617,(R u65 Z449 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2303 109),Z3909,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2678,Z4157,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1739 98),(R (R Z3013 u90 90) u114 114),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1840 98),(R u61 Z3183 61),(R u65 Z128 65)⟩,⟨(R Z561 u79 79),(R (R Z2191 u47 47) u59 59),Z3722,(R Z561 u79 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u109 Z2356 109),(R (R Z3964 u15 15) u79 79),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1439,(R (R u117 Z2752 117) u125 125),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3327,(R u65 Z238 65)⟩,⟨(R Z694 u16 16),Z2232,Z3791,(R Z694 u16 16)⟩,⟨Z1190,(R u127 Z2414 127),Z4048,Z1190⟩,⟨Z1504,(R u127 (R u117 Z2843 117) 127),Z1504,Z1504⟩⟩,⟨⟨Z384,Z2055,Z3540,Z384⟩,⟨(R Z827 u79 79),Z2261,Z3862,(R Z827 u79 79)⟩,⟨Z1274,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4115,Z1274⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z2948,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z483 u2 2),Z2106,Z3632,(R Z483 u2 2)⟩,⟨(R u86 Z1052 86),(R u109 Z2309 109),Z3923,(R u86 Z1052 86)⟩,⟨Z1381,(R (R Z2695 u84 84) u114 114),Z1381,Z1381⟩,⟨(R u39 Z1763 39),(R (R Z3092 u59 59) u64 64),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1794 u97 97) u103 103),Z3113,(R u65 Z24 65)⟩,⟨Z528,(R u34 Z2137 34),Z3661,Z528⟩,⟨Z1063,(R (R u109 Z2323 109) u125 125),Z3934,Z1063⟩,⟨Z1394,(R u117 Z2730 117),Z1394,Z1394⟩⟩,⟨⟨Z185,(R u117 (R u109 Z1886 109) 117),Z3195,Z185⟩,⟨Z608,Z2203,Z3761,Z608⟩,⟨Z1135,(R u109 Z2363 109),(R (R Z3975 u15 15) u79 79),Z1135⟩,⟨(R u61 Z1456 61),(R u117 Z2782 117),(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨(R u39 Z310 39),(R u39 Z2013 39),Z3339,(R u39 Z310 39)⟩,⟨Z814,Z2241,Z3828,Z814⟩,⟨(R u86 Z1211 86),(R (R (R Z2459 u16 16) u47 47) u64 64),Z4059,(R u86 Z1211 86)⟩,⟨Z1530,(R (R Z2883 u55 55) u64 64),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z414 1),(R Z2060 u103 103),Z3577,(R u1 Z414 1)⟩,⟨Z960,Z2268,Z3875,Z960⟩,⟨(R (R Z1286 u81 81) u90 90),Z2627,Z4135,(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u34 Z1815 34),(R (R Z3122 u123 123) u128 128),Z88⟩,⟨Z546,(R u98 Z2154 98),Z3684,Z546⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R u109 Z2328 109) u125 125),(R (R Z3940 u15 15) u79 79),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1403,(R u117 Z2739 117),Z1403,Z1403⟩⟩,⟨⟨(R u1 Z201 1),(R u34 Z1922 34),Z3223,(R u1 Z201 1)⟩,⟨Z616,(R Z2222 u123 123),Z3765,Z616⟩,⟨(R Z1176 u95 95),Z2368,(R (R Z3980 u15 15) u79 79),(R Z1176 u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u117 (R u86 Z2789 86) 117),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z2020 39),Z3439,(R (R Z348 u79 79) u103 103)⟩,⟨Z818,Z2253,Z3832,Z818⟩,⟨(R u86 Z1222 86),(R Z2482 u128 128),Z4064,(R u86 Z1222 86)⟩,⟨(R u86 Z1540 86),(R Z2906 u128 128),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u65 Z443 65),Z2067,Z3614,(R u65 Z443 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z2273,Z3901,(R (R Z964 u81 81) u84 84)⟩,⟨Z1341,(R Z2646 u123 123),Z4140,Z1341⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2994,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1836 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u65 Z125 65)⟩,⟨Z558,(R u98 Z2163 98),Z3716,Z558⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2343,Z3959,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1426,(R (R u117 Z2748 117) u125 125),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R u109 Z663 109),Z2228,Z3784,(R u109 Z663 109)⟩,⟨(R Z1181 u95 95),Z2374,Z4041,(R Z1181 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u117 Z2834 117) 127),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z353,Z2052,Z3517,Z353⟩,⟨Z822,Z2257,Z3858,Z822⟩,⟨Z1235,Z2488,Z4075,Z1235⟩,⟨Z1606,(R Z2911 u128 128),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2096 109),Z3618,(R u65 Z450 65)⟩,⟨Z1023,(R u109 Z2304 109),Z3916,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z2679,Z4164,(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3015 u90 90) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1841 98),(R u61 Z3184 61),(R u65 Z129 65)⟩,⟨Z565,(R (R Z2193 u47 47) u59 59),Z3724,Z565⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u109 Z2357 109),(R (R Z3965 u15 15) u79 79),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z2753,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3328,(R u65 Z239 65)⟩,⟨(R Z695 u16 16),Z2233,Z3792,(R Z695 u16 16)⟩,⟨Z1191,(R u127 (R u109 Z2420 109) 127),Z4049,Z1191⟩,⟨Z1513,(R u127 (R u117 Z2847 117) 127),Z1513,Z1513⟩⟩,⟨⟨Z400,Z2056,Z3542,Z400⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2262,Z3863,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1277,(R (R Z2615 u55 55) u59 59),Z4118,Z1277⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u109 Z2109 109),Z3635,(R (R Z510 u66 66) u90 90)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u109 Z2311 109),Z3924,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2696 u84 84) u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1780,(R (R Z3093 u59 59) u64 64),Z1780,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1795 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),(R u65 Z25 65)⟩,⟨Z532,(R u98 Z2145 98),Z3670,Z532⟩,⟨(R u117 Z1064 117),(R (R u109 Z2325 109) u125 125),Z3936,(R u117 Z1064 117)⟩,⟨Z1398,(R u117 Z2732 117),Z1398,Z1398⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u117 (R u109 Z1898 109) 117),(R Z3203 u64 64),(R (R Z188 u66 66) u84 84)⟩,⟨Z612,(R Z2217 u123 123),Z3762,Z612⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2364 109),(R (R Z3977 u15 15) u79 79),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1478,(R u117 (R u86 Z2783 86) 117),Z1478,Z1478⟩⟩,⟨⟨(R u39 Z316 39),(R u39 Z2014 39),Z3375,(R u39 Z316 39)⟩,⟨Z815,Z2242,Z3829,Z815⟩,⟨(R u86 Z1212 86),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4061,(R u86 Z1212 86)⟩,⟨(R u86 Z1534 86),(R (R Z2884 u55 55) u64 64),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2061 u103 103),Z3578,(R u1 Z421 1)⟩,⟨Z961,Z2269,Z3881,Z961⟩,⟨(R u18 Z1296 18),(R Z2641 u123 123),Z4137,(R u18 Z1296 18)⟩,⟨(R (R Z1656 u95 95) u128 128),Z2965,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1826 98),(R u63 (R u61 Z3125 61) 63),(R u1 Z99 1)⟩,⟨Z547,(R u98 Z2157 98),Z3686,Z547⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2329,Z3946,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1404,(R u117 Z2742 117),Z1404,Z1404⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1924 34),(R (R Z3224 u125 125) u128 128),(R u1 Z206 1)⟩,⟨Z618,Z2223,Z3769,Z618⟩,⟨(R Z1177 u95 95),Z2369,Z4025,(R Z1177 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2793,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u39 Z2021 39),Z3452,(R (R Z350 u79 79) u103 103)⟩,⟨Z819,Z2254,Z3848,Z819⟩,⟨(R u86 Z1223 86),(R Z2484 u128 128),Z4068,(R u86 Z1223 86)⟩,⟨(R u86 Z1541 86),(R Z2907 u128 128),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u65 Z446 65),Z2068,Z3615,(R u65 Z446 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z2274,Z3902,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2647,Z4154,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),Z2997,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1837 98),Z3177,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),Z2170,Z3719,(R Z559 u79 79)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2344,Z3960,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1427,(R (R u117 Z2750 117) u125 125),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1942 98),(R u127 Z3260 127),(R u65 Z233 65)⟩,⟨(R u109 Z664 109),Z2229,Z3787,(R u109 Z664 109)⟩,⟨Z1182,Z2375,Z4044,Z1182⟩,⟨Z1500,(R u127 Z2837 127),Z1500,Z1500⟩⟩,⟨⟨(R Z377 u16 16),Z2053,Z3536,(R Z377 u16 16)⟩,⟨Z823,Z2258,Z3860,Z823⟩,⟨(R Z1260 u17 17),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4077,(R Z1260 u17 17)⟩,⟨(R (R Z1628 u31 31) u64 64),Z2912,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R u109 Z2102 109),Z3619,(R u65 Z452 65)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R u109 Z2306 109),Z3917,(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨Z1369,Z2681,Z4166,Z1369⟩,⟨Z1746,(R (R Z3016 u90 90) u114 114),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1850,(R u61 Z3185 61),(R u65 Z130 65)⟩,⟨(R Z588 u16 16),(R (R Z2195 u47 47) u59 59),Z3756,(R Z588 u16 16)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u109 Z2358 109),(R (R Z3966 u15 15) u79 79),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2767,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3333,(R (R Z270 u2 2) u22 22)⟩,⟨Z701,Z2235,Z3813,Z701⟩,⟨Z1192,Z2435,Z4050,Z1192⟩,⟨Z1516,(R u127 Z2850 127),Z1516,Z1516⟩⟩,⟨⟨Z402,Z2057,Z3543,Z402⟩,⟨Z917,Z2265,Z3866,Z917⟩,⟨Z1280,(R (R Z2616 u55 55) u59 59),Z4120,Z1280⟩,⟨Z1646,(R (R Z2960 u123 123) u125 125),Z1646,Z1646⟩⟩,⟨⟨Z512,(R Z2114 u97 97),Z3637,Z512⟩,⟨(R u86 Z1057 86),(R u109 Z2313 109),Z3925,(R u86 Z1057 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2697 u84 84) u114 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1781,(R (R Z3094 u59 59) u64 64),Z1781,Z1781⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
