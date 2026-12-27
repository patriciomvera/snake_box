import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133057014022256) (lf 155655) (lf 155655)) (lf 6862972516324592599178) (lf 1761367) (lf 3522875)) (node (lf 87420906365067) (lf 8929061900174174208146) (lf 63229100089443) (lf 3482023)) (node (lf 84122774184073) (lf 102266796621982) (lf 1941613) (lf 102265050841116)) (node (lf 319523) (lf 1062963875027697804) (lf 1999084) (lf 119858981978166))) (node (node (lf 79187223900077411688054791) (lf 15906349229) (lf 14430052505) (lf 3293511)) (node (lf 936845489248256136) (lf 170427993702438) (lf 1892455) (lf 3416479)) (node (lf 85231410240267290920763402) (lf 6912811079) (lf 13577380161132188991568) (lf 10603749406)) (node (lf 1482925) (lf 6510223377) (lf 3195139) (lf 128655343566906))) (node (node (lf 1138699) (lf 7583703085) (lf 51133398212635) (lf 3490139)) (node (lf 86321931657363) (lf 33539064487979) (lf 66528037642343) (lf 117657408552976)) (node (lf 1286173) (lf 15638012103) (lf 1666395641519816786) (lf 12483584058)) (node (lf 127004935774343) (lf 63227757764691) (lf 3244315) (lf 131955757547606))) (node (node (lf 7453250302387237781643) (lf 63225475784723) (lf 53332555767837) (lf 3539303)) (node (lf 47832446984199) (lf 4094124077) (lf 9150634525732254580904) (lf 10201096216)) (node (lf 10671579287) (lf 129207314768011) (lf 13724918087123332661300) (lf 100067235512366)) (node (lf 15637749897) (lf 120410953375891) (lf 3440943) (lf 136354475212896)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 1540282755446259734) (lf 3440961)) (node (lf 96217938927759) (lf 7852171315) (lf 133606435250403) (lf 3424627)) (node (lf 828746454143238280) (lf 614467) (lf 13429734148748914294828) (lf 10469810204)) (node (lf 1368227) (lf 5033746447) (lf 16376496316) (lf 126456051843126))) (node (node (lf 11208351879) (lf 25841409253391) (lf 16711852185) (lf 3490127)) (node (lf 3422740499) (lf 12416639155) (lf 1612345848116297766) (lf 3441023)) (node (lf 120407194837147) (lf 56630687883271) (lf 132507057856721) (lf 10604027934)) (node (lf 1368103) (lf 132505178579089) (lf 3293443) (lf 14362001475))) (node (node (lf 2885902347) (lf 132503030849709) (lf 12765570287955625000986) (lf 3318163)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 66528037642313) (lf 126453501706256)) (node (lf 103914386186381) (lf 14027399305) (lf 134706483716307) (lf 15033172003)) (node (lf 8486322024707362447522) (lf 50033618214931) (lf 3244321) (lf 14630559834))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 794719) (lf 3391851)) (node (lf 100615582834835) (lf 12685107381) (lf 58830516477995) (lf 10201374744)) (node (lf 2080579601) (lf 128657491845258) (lf 16443662517) (lf 119858445107246)) (node (lf 58827026571307) (lf 1089988771796639890) (lf 3162419) (lf 16107044965)))) (node (node (node (lf 89070240874630) (lf 11879686315) (lf 118211594469526) (lf 3178821)) (node (lf 3288473615) (lf 12148170901) (lf 827491) (lf 3309941)) (node (lf 50031738724379) (lf 1679561) (lf 15906726061) (lf 131951865233436)) (node (lf 434217) (lf 1504253957957566478) (lf 8658034801) (lf 136351656640566))) (node (node (lf 13356032135) (lf 1360112928808026126) (lf 16711753881) (lf 3293523)) (node (lf 10403094675) (lf 136901614297269) (lf 128108608413863) (lf 83572547584016)) (node (lf 120407060603019) (lf 127007083520135) (lf 132506990739664) (lf 131951999451166)) (node (lf 30239724199943) (lf 132506252353681) (lf 3482023) (lf 16107044931))) (node (node (lf 10403029131) (lf 132503030833297) (lf 14698561738) (lf 3162467)) (node (lf 47830836387863) (lf 12685107379) (lf 136905372803303) (lf 136349106503696)) (node (lf 103364630364300) (lf 1663051) (lf 134156727763122) (lf 15704342563)) (node (lf 11879653543) (lf 102158438002440724053245970) (lf 3260709) (lf 131956025983066))) (node (node (lf 2080514063) (lf 133602945179827) (lf 6376054815) (lf 3539307)) (node (lf 118208171548823) (lf 12684992669) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 794655) (lf 6241787981) (lf 2039929) (lf 126455514972206)) (node (lf 58827026554891) (lf 7852433491) (lf 3408183) (lf 16643981413)))) (node (node (node (lf 4764852231) (lf 12685025453) (lf 15101255881) (lf 3293509)) (node (lf 792713258540826760) (lf 12685058197) (lf 1876195) (lf 3424633)) (node (lf 50029859659787) (lf 1876181) (lf 8855504637150434525356) (lf 10940039198)) (node (lf 1482915) (lf 6510223437) (lf 1056881) (lf 123157785346106))) (node (node (lf 92919001325703) (lf 3288719401) (lf 1117015867118911640) (lf 3490135)) (node (lf 12013756563) (lf 136901614280857) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 120409073901723) (lf 1646665) (lf 1085497268139327664) (lf 11678277678)) (node (lf 88859811120682653817520134) (lf 1080987069898653840) (lf 3522823) (lf 14362124374))) (node (node (lf 13624270987) (lf 1080961229026295952) (lf 120410617757850) (lf 3408231)) (node (lf 47830836371475) (lf 12550824107) (lf 136904835915945) (lf 10939990040)) (node (lf 2080595991) (lf 6107521035) (lf 66528306159701) (lf 16241279011)) (node (lf 12416589993) (lf 118211795902611) (lf 3211559) (lf 126458870415456))) (node (node (lf 3154239499) (lf 133603213598867) (lf 6510321745) (lf 3342701)) (node (lf 118208171532435) (lf 1532063) (lf 129758144512170) (lf 10469269532)) (node (lf 204817) (lf 13758980237) (lf 206716776947816) (lf 136351119769646)) (node (lf 129204361732267) (lf 14295916693) (lf 3359035) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695816810658) (lf 47834326425623) (lf 3277117)) (node (lf 96216999387275) (lf 8929061901273685835922) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 10268893333) (lf 499761) (lf 62129722712141) (lf 117658213859356)) (node (lf 352291) (lf 5436432455) (lf 16376496316) (lf 123157516910646))) (node (node (lf 11208302727) (lf 15906218125) (lf 16711868569) (lf 3359055)) (node (lf 936845489248239752) (lf 170427993702422) (lf 57731273482311) (lf 3359103)) (node (lf 85232590957988797898440714) (lf 6912925767) (lf 13577380161132188991536) (lf 117658348077086)) (node (lf 1876141) (lf 7583965201) (lf 3227907) (lf 131953878499386))) (node (node (lf 1812062219) (lf 7583703081) (lf 52232909905947) (lf 3178845)) (node (lf 117108525670547) (lf 33539064487963) (lf 62129454243881) (lf 119856431841296)) (node (lf 6241361947) (lf 13490512009) (lf 1666395641519816754) (lf 14362001443)) (node (lf 127005338427527) (lf 63228026200147) (lf 3490079) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 53332555702301) (lf 3211625)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 9150666052578913616040) (lf 117657945423896)) (node (lf 10671546511) (lf 128657491853515) (lf 16712114419) (lf 102266258800686)) (node (lf 8560118009301034123400) (lf 133605092909203) (lf 3457327) (lf 15435874405)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 12617996332616565440534) (lf 3473729)) (node (lf 96217938911367) (lf 7852236853) (lf 1053968771944571042) (lf 3539315)) (node (lf 1269787) (lf 680003) (lf 16175177963) (lf 15369207836)) (node (lf 1400995) (lf 6375956495) (lf 16376496316) (lf 128655075131446))) (node (node (lf 13355835527) (lf 1360113478899417126) (lf 16711950537) (lf 3539279)) (node (lf 5570224147) (lf 12282290327) (lf 1612345848116068390) (lf 3473791)) (node (lf 102814874558611) (lf 98531217821732469624815622) (lf 132507057856689) (lf 15369224222)) (node (lf 30239724216359) (lf 132506252353737) (lf 3326211) (lf 15033172035))) (node (node (lf 5033385995) (lf 97318524493969) (lf 12765570287955624935450) (lf 3375457)) (node (lf 1237015) (lf 1414163272303001626) (lf 66528037642281) (lf 128652524994576)) (node (lf 846763051944411276) (lf 1908937) (lf 133605898215603) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 63227757748243) (lf 3178789) (lf 15369715802))) (node (node (lf 112711552966797) (lf 92487031301390908245950482) (lf 6376087639) (lf 3441003)) (node (lf 118207768879251) (lf 12685107373) (lf 1630362445917470794) (lf 15369175064)) (node (lf 253977) (lf 1679437) (lf 16712114389) (lf 123156980039726)) (node (lf 58827831877675) (lf 1089990970819895442) (lf 3277107) (lf 16108003440)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 15101255893) (lf 3195205)) (node (lf 44533509398537) (lf 16443154611) (lf 860261) (lf 3342709)) (node (lf 32437673615379) (lf 1745097) (lf 16175177933) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 1504253957957533710) (lf 8658034785) (lf 12482797626))) (node (node (lf 7305658333200028598407) (lf 792729753094504590) (lf 1117015867253227720) (lf 3342675)) (node (lf 12013707411) (lf 101717107875993) (lf 127008828350631) (lf 85771570872336)) (node (lf 120409073885339) (lf 127008023044231) (lf 132506990739632) (lf 133051511095326)) (node (lf 56628540203047) (lf 1080987069898653896) (lf 3514795) (lf 16241279043))) (node (node (lf 13624254603) (lf 132503030800529) (lf 120410617757850) (lf 3309923)) (node (lf 47830433718279) (lf 12685107371) (lf 132506789404873) (lf 85772107743256)) (node (lf 846763051944411276) (lf 6107537483) (lf 1099011914909499570) (lf 15704809578)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3309861) (lf 136354072559706))) (node (node (lf 3154255887) (lf 133603213615283) (lf 778271) (lf 3178861)) (node (lf 100615582834823) (lf 851282596235411612) (lf 130307900334283) (lf 133051108442136)) (node (lf 237593) (lf 7315628109) (lf 1693423836756607080) (lf 128654538260526)) (node (lf 58827831861259) (lf 7852499029) (lf 3424567) (lf 16644874360)))) (node (node (node (lf 2617434119) (lf 11879686285) (lf 16711950551) (lf 3342661)) (node (lf 936828446616682632) (lf 16443220149) (lf 1908965) (lf 3449251)) (node (lf 50031738740763) (lf 125358554317000) (lf 1974385) (lf 95668115193886)) (node (lf 1417385) (lf 6510223433) (lf 1056865) (lf 12483076154))) (node (node (lf 92919001391241) (lf 3288719377) (lf 1794139) (lf 3391835)) (node (lf 14161240211) (lf 136901614182553) (lf 127558852591782) (lf 100065222246416)) (node (lf 6862900449933387776138) (lf 7047028807) (lf 1990771) (lf 12214255651)) (node (lf 127005338443943) (lf 1080987069898621072) (lf 3162391) (lf 15369683030))) (node (node (lf 11476885643) (lf 1466419) (lf 53332555817045) (lf 3424615)) (node (lf 47832446984211) (lf 846779546229620890) (lf 136905372803273) (lf 95667712540696)) (node (lf 2080595983) (lf 129207314784459) (lf 66528306159669) (lf 16241680498)) (node (lf 11879653513) (lf 133605361361107) (lf 3309863) (lf 128657893703776))) (node (node (lf 2080497671) (lf 6863008549520194945170) (lf 12987084341976450695248) (lf 3285391)) (node (lf 118208171532423) (lf 1499311) (lf 1062978719843958954) (lf 10940022812)) (node (lf 794649) (lf 15906513101) (lf 16712114409) (lf 102266795671606)) (node (lf 129205167038635) (lf 2007253) (lf 3391803) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 1540282755446358086) (lf 3350935)) (node (lf 87420906365063) (lf 1482805) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 10268893321) (lf 175930450870320) (lf 62129722712109) (lf 119857237147676)) (node (lf 417827) (lf 5436432399) (lf 1999036) (lf 12214640694))) (node (node (lf 13355786375) (lf 1433647) (lf 16711950549) (lf 3408207)) (node (lf 1204243) (lf 170427993604118) (lf 57731273252903) (lf 3383707)) (node (lf 87421711769747) (lf 5839052807) (lf 13577380161132188794928) (lf 119857371365406)) (node (lf 1876149) (lf 132506252353741) (lf 3260675) (lf 133053390143546))) (node (node (lf 2885804043) (lf 7583703057) (lf 50033349713947) (lf 3244381)) (node (lf 99516339658901) (lf 33539064422427) (lf 66527500755017) (lf 123154966773776)) (node (lf 86322065875085) (lf 1712329) (lf 1666395641519685682) (lf 14362632278)) (node (lf 127005875298439) (lf 63227623530515) (lf 3522847) (lf 136353804124246))) (node (node (lf 95117487743115) (lf 63225878470707) (lf 12839352759550854397980) (lf 3342697)) (node (lf 84023517438318590189256710) (lf 11658617006051033448476) (lf 1925227) (lf 119856968712216)) (node (lf 87421510402190) (lf 119860459298954) (lf 136905641320629) (lf 11677491246)) (node (lf 1400875) (lf 133605361344659) (lf 3506479) (lf 15704342629)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 14430134471) (lf 3522881)) (node (lf 783705509597364358) (lf 12416622771) (lf 1089997568963535010) (lf 3228021)) (node (lf 50029859676187) (lf 811075) (lf 132507057873101) (lf 126454307012636)) (node (lf 1466531) (lf 6375923727) (lf 1056863) (lf 131953610063926))) (node (node (lf 11208417415) (lf 1360113478899417102) (lf 15101141145) (lf 3162451)) (node (lf 3422773267) (lf 828762948696850582) (lf 1612345298024710182) (lf 3506559)) (node (lf 120407060603027) (lf 127008023060679) (lf 132507057660081) (lf 126454441230366)) (node (lf 56628003282983) (lf 123709085524113) (lf 3350935) (lf 15435874371))) (node (node (lf 5033517067) (lf 132503030849705) (lf 12765570287405265141786) (lf 3490145)) (node (lf 30238247673875) (lf 1414163272302936090) (lf 108807456308923179341512744) (lf 131951059927056)) (node (lf 86321998758028) (lf 1646729) (lf 134156727894226) (lf 15435874339)) (node (lf 7046766631) (lf 63228026183699) (lf 3195173) (lf 126458467762266))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 778331) (lf 3457387)) (node (lf 87421443301511) (lf 12685107357) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 6509813785) (lf 6241755211) (lf 16712114357) (lf 11677769774)) (node (lf 32438747488267) (lf 1744981) (lf 3309875) (lf 16241279077)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 16711868629) (lf 3227973)) (node (lf 79724190736521) (lf 12685090997) (lf 893029) (lf 3252619)) (node (lf 50029859659795) (lf 1745101) (lf 16175177901) (lf 136349911810076)) (node (lf 1384611) (lf 1504253957554880526) (lf 1056889) (lf 117660227125306))) (node (node (lf 84122371432583) (lf 1450033) (lf 1008923978503880856) (lf 3424599)) (node (lf 14161191059) (lf 136901614297257) (lf 127558852821190) (lf 86871082516496)) (node (lf 120407194820755) (lf 117661167575174) (lf 132506990543024) (lf 136350046027806)) (node (lf 56628003266567) (lf 1008921229187940496) (lf 3547567) (lf 119861129461846))) (node (node (lf 10403045515) (lf 1080961229026328744) (lf 14698561690) (lf 3342691)) (node (lf 47832447000599) (lf 12685107355) (lf 132506789404841) (lf 86871619387416)) (node (lf 103364630315148) (lf 7181279307) (lf 133605831098546) (lf 16107044899)) (node (lf 11342766217) (lf 120410953392339) (lf 3326245) (lf 15033213024))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 1843297) (lf 3244397)) (node (lf 118207768879239) (lf 1532087) (lf 130307900137643) (lf 136349643374616)) (node (lf 237585) (lf 14027432139) (lf 1693423836756607080) (lf 131953073193006)) (node (lf 90067113590792198824411146) (lf 1745107) (lf 3473719) (lf 128658296356966)))) (node (node (node (lf 4764917767) (lf 15906250925) (lf 15101255833) (lf 3162439)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1941733) (lf 3187075)) (node (lf 50031738707987) (lf 1630279) (lf 62129722695761) (lf 100066161770526)) (node (lf 1482921) (lf 5436416017) (lf 3162371) (lf 15369453626))) (node (node (lf 110511187435657) (lf 7583703087) (lf 51133398278219) (lf 3440987)) (node (lf 14161436819) (lf 1116994424628740264) (lf 127008761233574) (lf 102264245534736)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 64329148555347) (lf 12215148598)) (node (lf 100616656707719) (lf 1728595) (lf 3277079) (lf 126458199326806))) (node (node (lf 13624369291) (lf 32439284441139) (lf 53332555817037) (lf 3457383)) (node (lf 47830836371463) (lf 1548349) (lf 136905372803241) (lf 100065759117336)) (node (lf 2080563215) (lf 120410282221707) (lf 64329148440629) (lf 16643981347)) (node (lf 15637815465) (lf 120410819158163) (lf 3309867) (lf 131956428636256))) (node (node (lf 3154239495) (lf 8929061901273753084066) (lf 1843408) (lf 3375473)) (node (lf 7896026202252887867526) (lf 1499295) (lf 129758144315562) (lf 95667980976156)) (node (lf 794641) (lf 14027432077) (lf 16712114361) (lf 12214362166)) (node (lf 129204227498123) (lf 1745045) (lf 3440955) (lf 131957099724906))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 1540282755446358038) (lf 3375425)) (node (lf 96216999387271) (lf 4094074931) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 10268876937) (lf 581699) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 811043) (lf 6375956551) (lf 1933500) (lf 15369420854))) (node (node (lf 10134610055) (lf 26941189349415) (lf 15101239449) (lf 3457359)) (node (lf 1812127763) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3408255)) (node (lf 87421711769739) (lf 6912794631) (lf 13577380161131920359472) (lf 123155906297886)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 3285391) (lf 136351925076026))) (node (node (lf 5033287691) (lf 97318524526737) (lf 12765570287955625001034) (lf 3342685)) (node (lf 117108525703317) (lf 32439015923739) (lf 66527500754985) (lf 15369109520)) (node (lf 103914386186389) (lf 15638077641) (lf 1666395090623021106) (lf 14631067738)) (node (lf 6715398561535624495238) (lf 63228026216531) (lf 3178785) (lf 123159932829786))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 12839366271999003951132) (lf 3359083)) (node (lf 87421443301523) (lf 103916399665309) (lf 59930564976683) (lf 123155503644696)) (node (lf 253981) (lf 128656552321162) (lf 16443662549) (lf 117659421818926)) (node (lf 32438747504683) (lf 981902380739747986) (lf 3522863) (lf 15705350250)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 118211661586583) (lf 3547567)) (node (lf 783713206178758790) (lf 12685058227) (lf 1089999767986790562) (lf 3277173)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 15906726093) (lf 128653330300956)) (node (lf 1859747) (lf 1504253957957566534) (lf 25636634718) (lf 133053121708086))) (node (node (lf 13355901063) (lf 1360113478899384334) (lf 16711950489) (lf 3277139)) (node (lf 5570256915) (lf 101717107974297) (lf 128108608643239) (lf 3539327)) (node (lf 102814874558603) (lf 118210990497927) (lf 132506789224625) (lf 128653464518686)) (node (lf 56628540153895) (lf 132505178546321) (lf 3449251) (lf 15704342595))) (node (node (lf 9597722763) (lf 132503030849681) (lf 120410684874907) (lf 3514795)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 133050571571216)) (node (lf 103364630364308) (lf 15638012041) (lf 134156727894194) (lf 15436374118)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 3227941) (lf 128657491050586))) (node (node (lf 1171471) (lf 100617462112403) (lf 778327) (lf 3506539)) (node (lf 100615985504407) (lf 12685058205) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 253969) (lf 7315497035) (lf 9150688575524852891828) (lf 15369355310)) (node (lf 58827831894059) (lf 6241820755) (lf 3359031) (lf 16242221170)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 14430150809) (lf 3260741)) (node (lf 114908697059469) (lf 16443187381) (lf 958565) (lf 3375481)) (node (lf 32437673615371) (lf 1876173) (lf 15906480301) (lf 10603487262)) (node (lf 1417379) (lf 1712209) (lf 8657969249) (lf 119859250413626))) (node (node (lf 92918464454791) (lf 3288719405) (lf 1117010369560772760) (lf 3473751)) (node (lf 14161207443) (lf 136901614297241) (lf 127558852821158) (lf 10939924496)) (node (lf 120407194820747) (lf 126457260597382) (lf 132506722107568) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 1080978823225868432) (lf 3383707) (lf 123159664394326))) (node (node (lf 11476787339) (lf 1080961229026328720) (lf 14698496154) (lf 3359079)) (node (lf 30238650327059) (lf 103916399648939) (lf 136904835915977) (lf 10200834072)) (node (lf 1302559) (lf 7181393995) (lf 2007157) (lf 16107462768)) (node (lf 15637749927) (lf 133605092925651) (lf 3162407) (lf 15369764960))) (node (node (lf 2080497675) (lf 133602945163411) (lf 70925010313297) (lf 3309933)) (node (lf 118209782161559) (lf 1532079) (lf 129758144512202) (lf 86871887822876)) (node (lf 794653) (lf 15906480331) (lf 206716776947828) (lf 133052584837166)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3522871) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 12684992653) (lf 16711868617) (lf 3211591)) (node (lf 936845489248256140) (lf 30239992635415) (lf 2007269) (lf 3219847)) (node (lf 50031738707979) (lf 5839069255) (lf 62129722695729) (lf 102265185058846)) (node (lf 1876137) (lf 7584096337) (lf 3187075) (lf 126456320278586))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 51133398278171) (lf 3473755)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1908841) (lf 9664225296)) (node (lf 8043618172539877081226) (lf 1646791) (lf 64329148424243) (lf 12482723875)) (node (lf 127005875314855) (lf 50033618231379) (lf 3293463) (lf 128657222615126))) (node (node (lf 13624500363) (lf 63225610018867) (lf 53332555816989) (lf 3506535)) (node (lf 47832447049751) (lf 4094124085) (lf 132506789159081) (lf 102264782405656)) (node (lf 10551960965571011592206) (lf 129206375243915) (lf 13724904574675183108148) (lf 16644333688)) (node (lf 15637881001) (lf 133605361377491) (lf 3359023) (lf 133055940280416))) (node (node (lf 3154370575) (lf 8929043885775664726162) (lf 1859683) (lf 3457393)) (node (lf 1253401) (lf 1433759) (lf 129207784521898) (lf 100066027552796)) (node (lf 10625756948515482959888) (lf 15906480269) (lf 136905574121656) (lf 117659958689846)) (node (lf 129204361715851) (lf 16443416725) (lf 3473723) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e122823d0d71 0x20261cf8469071d 0x202e183830d094d 0x20360c081870951) (w 0x195a407c3450635 0x1a6c2f046578d4a 0x1f6426087e09023 0x205635286069027)) (q (w 0x1a62306c5b50c19 0x206630488178d36 0x12d240dc11b0f31 0x108418d481d8912) (w 0x208635285de903f 0x163a411c4c10ae5 0x15da412c5b70d46 0x1a8a34cc5af0d32))) (q (q (w 0x195c34b48278d4a 0x17e635285f89053 0x12b4415c5b10cb9 0x209e4138696905b) (w 0x1a5c2ba482f8b1e 0x177e40a85de9063 0x203a40ac1d709c5 0x1a9433e480f86ea)) (q (w 0x17162da85c49067 0x141c30a86950ce9 0x6cc1154507861e 0x20de356858e906b) (w 0x1b1241cc1ef0459 0x4241dc17102de 0x17a241ec18d04f2 0x64c13585cb0d3a)))) (q (q (q (w 0x14dc1bd85328bd3 0x2106011803e907f 0x160a421c28d04f5 0x14c2422c213042e) (w 0x142c27e48478a16 0x11f41fa880e9093 0x1542425c45708aa 0x142c27b484d8ac6)) (q (w 0x21461598108909f 0x189a326c64f0c99 0x193c31446278d02 0x17ca2f2c5e50c53) (w 0x1a842fd45af8b5e 0x214e2cd87988bf7 0x4242ac59b0f8d 0x1d2c00847478e8e))) (q (q (w 0x1d063a080108e97 0x207a42bc6a90b1d 0x11bc3da481f882e 0x16c42f1485988da) (w 0x2176305822f10b7 0x217e234846f0f6d 0x2186239846f0e45 0xb2a2f7c6a50bdd)) (q (w 0x127c2c0486384b6 0x11444078865893a 0x1a6c31a486788fa 0x21ae1bd858090d3) (w 0x1aaa39ec73d0021 0x178e2c785e30d02 0x16d42f3486d845e 0x170a437c22f0bcf))))) (q (q (q (q (w 0x169c2f545b38b66 0x69a136c5d104da 0xc3a2d3c7bb0e8a 0x16b42ea45c38c22) (w 0x17ec2f845ad8326 0x17ae2b1854e8bab 0x18ea3a2c48909f1 0x16543e2463b8d42)) (q (w 0x21ce289853490e3 0x21d62cd85950fc1 0x21de0dd84d50975 0x17ca43cc82b0c6d) (w 0x11cc38d45f39022 0x21ee23987349023 0x1cba43ec7390021 0x2206399887f8902))) (q (q (w 0x220e24c849f0a99 0x72a0a9c2f102a5 0x75c29b41cb8312 0x193c356488583a2) (w 0xd141a585368d5b 0x19fe2d8867e910f 0x222602e84fd091d 0x222e109822109f9)) (q (w 0x1c9a333c6a50ccd 0x1a6c344488d88e6 0x1f1a448c5fd111f 0x1a94342489388da) (w 0x225634b85788d0b 0x3e400845b78b6e 0x1a742ce489781f6 0x64c00185cb1133)))) (q (q (q (w 0x22760f481f11137 0x15da44fc4bf0ae9 0x1a8434348a18ab2 0x2236234888c8d0f) (w 0x8c2451c6850d2d 0x167400148a583de 0x4d43a5459d8b3e 0x7260c481c88b3f)) (q (w 0x229e3d381ef0ef1 0x1e0a454c4690fbd 0x11a43f048ab88d2 0x224e2348892915b) (w 0x12b22dac5b50c01 0x126424646018366 0x16c42fa448d831e 0x16c02e84fe8b63))) (q (q (w 0x15c02c84fe915f 0x22c6260857880af 0x188a459c50b09f1 0x155c2c046239066) (w 0x155c16e85849067 0x22de2ea82a0916b 0x151a45cc50b0b01 0xfec2b748bb84ca)) (q (w 0x15042808832917b 0x17562ea82c8917f 0x17fc460c6810cd9 0x161c14d85808bff) (w 0xa842d8865c9187 0x99416545b1895a 0x231e0f784ee918b 0x1d2a334c6a10cd1)))))) (q (q (q (q (q (w 0x14b428c46a188d2 0x232e28085869193 0x13ac344869b0cd5 0x16d416446898a82) (w 0x233e2698530919b 0xa82468c4690fb1 0x140429848d38366 0x184434e862c91ab)) (q (w 0x1dd411d86cc8c5b 0x2366112823d11af 0x22c246bc80711ad 0xf7c22c48db8b1a) (w 0x196e34d865a91bb 0x138219bc33f066d 0x1386298853503ba 0xc6a46fc3fb0635))) (q (q (w 0x8aa470c4130832 0x10ac18d45f38be6 0x239619f831a91c7 0x95a451c8a30aed) (w 0x13aa12bc2590336 0xd8422c4259917e 0x239e46084ee917f 0x1f2a36cc6d90021)) (q (w 0x226430848e988da 0x226a308c30f0006 0x4244cc25d04c6 0xeac18d4195832a) (w 0x23ae23686e48757 0x1602476c34508f9 0x11bc3b348ef87f6 0x6cc2f982a691e3)))) (q (q (q (w 0x1d9c235876891e7 0x1e0c11e88f291eb 0x122a479c76b0fba 0xcfc19a448b8932) (w 0x23e61ad845691ef 0x64a47dc33f0821 0x209c2bb426d84da 0x18ec35348278b1e)) (q (w 0x23fe2c7844711fb 0x24061a983590c21 0x240e1a3833d0975 0xd9a482c4890a99) (w 0x241e22a845100ba 0x242625f85570ae5 0xfa485c4b50a9a 0x14da486c0250686))) (q (q (w 0xefc308490f89a2 0x1aac2c749118792 0x197632e86810d57 0x244e21684270635) (w 0xeaa471c42511c5 0x1a0431f43ab874a 0xd5c27884470cda 0x19b628784f68c7f)) (q (w 0x1b6a340c39f0a49 0x142c3ba491581aa 0x148248cc591122f 0x7440e5491b873e) (w 0x247e0b686da923b 0x1ab62c786ad0c71 0x1bf2353c6a70b1d 0x248e22f892185da))))) (q (q (q (q (w 0x186c18749258b0a 0x249e01a81088c37 0x1dd4260865d094d 0x129c41485788cbb) (w 0x24a63b887750982 0x1dac495c17b0db5 0x1dbc4708417125b 0x2454204492f862a)) (q (w 0x1aa434d86350852 0xc8c23687610b1e 0x10a436d46358ee2 0x18d417e871b02da) (w 0x5b4212876a82db 0x18d6327863882db 0x153423f850b1251 0x18e63b8832307f6))) (q (q (w 0x1de232ec65d0ee1 0x24bc3b3816d0c72 0x16d4357416d8ed2 0x1a6e2c782cf0c73) (w 0x15320b6c45102d9 0x5b427986a987f6 0x17de30785f682db 0x24562c782a30d5e)) (q (w 0xe5c23e492981aa 0x5b424486a8925f 0x165c471876a82db 0x1de4285876f0eea) (w 0x5b618a816d1232 0x1a8c352864b08f5 0x16dc35146a58b1e 0x1a8e26085b78b1e)))) (q (q (q (w 0xc6a48cc82f1045 0x1dbc0b689318a1e 0x24ce1fa831a82db 0x5b60b6876f0a1e) (w 0x101249ac3230809 0x24e619189378d5a 0x1dbc499493b91e2 0x13042cb88949267)) (q (w 0x24f626084a6912b 0x24fe26c81bf096d 0xc3a4a0c3f507cd 0xe7c35246158c2a) (w 0x12dc01883348d4b 0x251625f8943896a 0x205625a88150979 0x1c6a4a3c5630b01))) (q (q (w 0x225c075891f923e 0x251a44bc7390022 0xd6c228494982da 0x25360be86b89297) (w 0x153230cc619061d 0x20bc2b9494f88fe 0x5b42c0855708da 0x25243bc84c10b22)) (q (w 0x252c3b487710eea 0x1382417c76f0636 0x25343b54951874a 0x251c27083ab0752) (w 0x20bc3b7831b02da 0x4344908762905f 0x18b418749538236 0x190632786408c5b))))))) (q (q (q (q (q (q (w 0x129a31cc6390b1d 0x37c151464f897e 0x1dc448c877492ab 0x20be1fd882e92af) (w 0x20be417816d0b01 0x23c231cc6390595 0x17c1b249598826 0x16024adc4f909ee)) (q (w 0x23f4224495d8ace 0xc8c1c748fd8b1e 0x2586191880892bf 0x161c16b82130401) (w 0x12242aa84f700be 0x1ce40b6882f0e8a 0x1de444f894285af 0x20be26885308e73))) (q (q (w 0x1de244fc2cd0ec5 0xb5a4b1c9470b22 0x75442049339266 0x122e0c7848a9083) (w 0x71a140c18d0501 0x127c2b741c78312 0x123e0c7848e8adf 0x80213fc18d04fd)) (q (w 0x62c10142018316 0x8160c582048407 0x9f2141c18d0505 0x63413d427d831a) (w 0x146624e851884f7 0x210a271c49b09c5 0x127c45e4843831a 0x208e2c88822893f)))) (q (q (q (w 0x157a266c4930999 0xc1c195455f892e 0x7de0c181f68657 0x1582267c493099d) (w 0x6141354561892e 0x142624a850884d7 0xf3a1e9c30b07a5 0xc2c1e843cf8616)) (q (w 0x7d60c181f487a3 0x6da0dcc1810371 0x61c24241b78302 0x120e0c38482890b) (w 0x54a243c187090d 0x1274464406b80d6 0x17a60c285e882a7 0x2272444c18f1111))) (q (q (w 0xc24480489d8306 0x23261858910917b 0xa2d4c5a90005 0x168400145ab8b56) (w 0x168e2d180028b43 0x82001c5a50005 0x172c0c940218b72 0x16e62e681928b4b)) (q (w 0x64a2e5c5cf0325 0x174c0c945cd8ba2 0x173e309830e8327 0x163a187c617061d) (w 0x183c010458f8d5e 0x174634e86508043 0x16ea2e9c69d0c39 0x1a742eb45bb8d3a))))) (q (q (q (q (w 0x168634f85a08baf 0x173a2dcc69f0b71 0x1a5434645cf8d3e 0x168e34a85a28c1f) (w 0x18522e5c6950b95 0x19ec00146138d2a 0x173633d85cc8007 0x16fa187c67b061d)) (q (w 0x192431045bf8c92 0x185e32486308c2b 0x18622d4c6490b51 0x18142d546198c92) (w 0x6260c480108b57 0x420ccc1990021 0x62c008418f831e 0x6360c680108317))) (q (q (w 0x420cbc1970021 0x1d3c00846058e32 0x18863ad80108c3b 0x42318c7570021) (w 0x1d7c00846498df6 0x19ee3a980108ca3 0x69a008c6b70021 0x340d340098012)) (q (w 0x3e00781a6801b 0x120a0d3c30d0909 0xc342434483861a 0x69e24881a6890b) (w 0x1212241c4910905 0x126424744858922 0x54e1bd8152890f 0x129a247c05b1111)))) (q (q (q (w 0xef449b468d90f2 0x160234ec2d70d2b 0x138434fc5310af6 0x1a744b18775074a) (w 0x1dbc47a87670646 0x1a76499877102da 0x15e426089510ee9 0x106c3bc8857102e)) (q (w 0x24cc0b687710ede 0x106c27046af88da 0x1abc4b18775074a 0x24cc0b6876f0d3a) (w 0x15242c0469d8ed2 0x5b434e835b09ee 0xd9234ec93305ae 0x1abe02f831b07b6))) (q (q (w 0x11f235bc1c504f5 0x1d1435786fb86ea 0x122427b876f05ae 0x1de234ec69d02da) (w 0xd5c4af46af8b2a 0x1a74245854c8e33 0xfd43b7831b07f6 0x72a3a7c76f0636)) (q (w 0x240c640238046 0x11b43b441cb801a 0x1d5e1bd847c8ea7 0xd5c226475b8b02) (w 0x1d6e3ad874e8ebf 0x153a43cc35711fd 0x1602444c3e7017a 0x23fe3ba88f58a26)))))) (q (q (q (q (q (w 0x11f41d2846d12ad 0x1d6c3bc85570e9e 0x24063ad85630ed2 0x1d82488c8270ef1) (w 0x354499c71b05fa 0x20dc31a840701a2 0x158c35740d18db6 0x11423adc75b1202)) (q (w 0x24ec3b346fb8df6 0x1dc437d83bd07be 0x1abc37dc74f0eb6 0xe944b187748eb7) (w 0x166447f490186f6 0x1d3c37d875b0ac6 0x1d3e28984e08df7 0x1d6e2a783f70aa9))) (q (q (w 0x16020fac11d03e9 0x1aac46084eb0a02 0x1da41fd835708fe 0x1dbc18d8773120e) (w 0x1dbc18d86a90d3a 0x17740fa859c926f 0x82c1b986190b86 0x11340228325063e)) (q (w 0xe3c27584f1088e 0x189c46086410722 0x1d943b686ab106e 0x14620fac3570e6e) (w 0x16042c2893b8442 0xc6c1fa893692a3 0x241c3b449378ede 0x24dc478846d07ae)))) (q (q (q (w 0x1a763b7831b0d3a 0x184249bc31d1029 0x13aa4afc325063e 0x11fc4a2496388fe) (w 0x25962d58654928b 0x21f24b3c3a708f9 0x25a6006800f0012 0xc7425f81a90975)) (q (w 0x25b6065816492d7 0x251a4b7c3a30a49 0x155c41349718eae 0x1de41bd89738b02) (w 0x1dca4bac47d0d3a 0x14c43ba497786ae 0x1bf4094871a92f3 0x11524bdc17302d6))) (q (q (w 0xdd4228497d877a 0x1a744b8897492ff 0x3ec199841092e3 0xd74408813510fa) (w 0x23c41ef845508a2 0x1bec34e89710ea6 0xc6c21286ae8d3b 0x241a3a9c69d0ede)) (q (w 0x166434e481187b6 0x1344289853091e3 0x16543bc88f10eea 0x1a743a989010df6) (w 0x1bee1e688bc8d3b 0x161437e83ff029d 0x4360858953021a 0x1dc21ffc2ed0b09))))) (q (q (q (q (w 0x10c2264753902a 0x22f42ce88f18722 0x132406780d30b4a 0x148420382410486) (w 0x18a431a855b060a 0x209c303867d0c76 0x1db441286a7106e 0xe5c1e387370eca)) (q (w 0x16142c082dd0a02 0xfec3ba83ed08fa 0x104c3b384270db6 0x1a743bb876f0636) (w 0xc7c45e40d38ef2 0x15ca4a9c3251203 0x1ae24a2c541128a 0x1b6c23e83b102f2))) (q (q (w 0x34c3b7831b084e 0x25c645a857681a7 0x25d62dc86630999 0x18da4b2c9650905) (w 0x120420284eb1182 0x26061e383570646 0x1dbc18e83230ea5 0x1b6c4bd84548ea7)) (q (w 0x34c3b483f5084e 0xc6c4ac876f0636 0x4d443e40d38ede 0x10940694959826e) (w 0x1602069c76f0636 0xd44228497b8ad6 0x261614d85869307 0x18f24c3c29b0add)))) (q (q (q (w 0x2c4064463d911e 0x10424c4c15502a2 0x12fc298498b8056 0x25124c7c573131b) (w 0x255c42b888f102e 0x16044c38586928b 0x16140b6893a930f 0x1dbc18d85670b02)) (q (w 0xc9402288c89323 0x7d427888090722 0xe7c39b876d06ae 0x20dc31486a70cd2) (w 0x173c30f832a83eb 0x20241c884c90032 0x20dc40b86290ae6 0x1c6a4c9c39f10ae))) (q (q (w 0xe424cac2fd02e2 0x235c1ab809f00de 0xdec2928773046a 0x1604280837f0a1e) (w 0x20dc41286290cfa 0x25321bfc775073e 0xe5246bc5310752 0x4744af494d80de)) (q (w 0x96c1de82cb080a 0x7cc23f875b0a9a 0xb7427784eb0636 0x161428085130ec6) (w 0x11741f98581124a 0x1cdc3b2876d0ede 0x14224cbc3570aae 0x82e27884eb0416)))))))) (q (q (q (q (q (q (q (w 0x1534309847f0cea 0xef41df839b0732 0x19344cb844708f6 0x16d4434863b0cd2) (w 0x163c42b86a7106e 0x146c3b2876d06ae 0x22e43b949978aae 0x1d9c4888557132e)) (q (w 0x258a488c7770ed2 0x1dbc4b449998a02 0x25a426a88d692d3 0x16042c3856905e2) (w 0x266e22f86fd0a26 0x161a316c62d07a1 0x12243a949239246 0xef420283230ee2))) (q (q (w 0x20cc4a2475385ae 0x12405385aa928b 0x26761ab84ef089a 0x2a445e88f10b55) (w 0x14044ce84830a8e 0x186430d8653128a 0xc7c192845d08b6 0x1014203847b0646)) (q (w 0x18ec33486290c9a 0x1a9c41b8869111e 0x1db43ba839f10ae 0x1d9c1e387370eca) (w 0x111c1c1847a91e3 0x21a431d864d080a 0x251642b86a7106e 0x20244cfc0190655)))) (q (q (q (w 0xb324d0c39f0722 0x64c3b182dd040e 0x155c2ad89250b0a 0x1502103c7370eda) (w 0x11042418207087a 0x187c32989a106ae 0x132c26485cf0c32 0x1db429085250982)) (q (w 0xe7c22d845d0eca 0x215c447858f0b6a 0x209433e88370c52 0x12fc0d484b6840f) (w 0x1d8c13285790542 0x1c6c17e82f90ec2 0x11403d86109343 0xc741c783950736))) (q (q (w 0x14f42b984bf096a 0x2684086844d079a 0x13bc18d84810ee2 0x1dbc280851309d6) (w 0xd5c39b87650eda 0x43629d84e5090e 0x209a4d0c50b0ee6 0x184c33a820b0a7a)) (q (w 0x19a41ab88790786 0x9943b0420b8d4e 0x13aa4d1c2fd0ec6 0x142c3b983570902) (w 0xd4422349a58a02 0xb5c24483bd09ee 0x1dd4352876a934f 0x26ae2d686789353))))) (q (q (q (q (w 0x1dac103840111e1 0x261a103c7750ef2 0x1404478c58107f6 0x264a103c53b040e) (w 0x20941bf88950aae 0xd5c3ba87650eda 0x10043bc816d0ee6 0x7943a248958eee)) (q (w 0xd5c2208773059a 0x1db42c789930b6a 0x128422d845d0eca 0x1d8c2ab82dd12ae) (w 0x225449185810b0e 0x264418a84330802 0x117422d82070eee 0x1de43b587751352))) (q (q (w 0x11ec1cc810c840f 0x19342fb88170cd2 0x215c35386290c82 0x1dcc1f688370b1e) (w 0x1dbc289850b0636 0xbbc2c1410d8ef2 0x15cc0bb85570dfa 0x94c12884bf12d2)) (q (w 0xe8435c85350a62 0x193440b847b072e 0x434220c83710ae 0x13aa086c7790ed6) (w 0xd5c3538669129e 0xc6c2b383f5112b 0x14040b685130ee6 0x269c270494f8ede)))) (q (q (q (w 0xc744a649578ede 0xef4085841102ca 0x1dcc1ab88790896 0x1c6c1cb80f112ae) (w 0x18a4326817108f6 0x253635388370c76 0x2646129825112d1 0x10e4219894f1299)) (q (w 0x4343bb894f11de 0x4363b482070ed6 0x17dc40b86691341 0x215c35386290c82) (w 0x14ec47888370b1e 0x207c495494d8ef2 0x244628989110ede 0x205c2b984bf11ad))) (q (q (w 0x23bc2ab831b10ae 0x116c4a689110b02 0x1dbc103810d08ba 0x4363b487790ed6) (w 0x11ec1cd83990415 0x64c2ad8826840f 0x132c26482410c32 0x19fc1cf85210a4a)) (q (w 0x82e22d845d0d56 0x235e21d84750219 0x14ec4c385010415 0x1de435288d70626) (w 0x82e3b687650e6e 0x235e19684d30969 0x1dca220c50b0881 0x20dc3268441040e)))))) (q (q (q (q (q (w 0x1dd43bc87650eda 0x235c08642078416 0x142c4d284870ee2 0x110629d843b08ea) (w 0x24460868313130d 0x14ec21d844108ea 0x142c4ce87728883 0x244439b87650a02)) (q (w 0x1014192831f0c36 0x11043b383c7080e 0x1a9c31a86410cd2 0x11d43b2876d106e) (w 0x116c22e853b0876 0x81e1058775040e 0x82e244832d0969 0x235a220c31112b5))) (q (q (w 0xcf429849118912 0xd1c299494d8682 0x24440b6494f8a6a 0xf4430b86529223) (w 0x267c1c743d1834e 0x144c18d49938722 0x1b6a4cec76f07da 0x18b44ce817b0842)) (q (w 0x11ec057839b0732 0x20dc31d864d0896 0x1dcc1ab88790d4e 0x10043b2876d0a16) (w 0x11ec1cb8956933b 0x1a9c41b863b0c9a 0x1dd41038777133a 0xd2c29849578d4a)))) (q (q (q (w 0x20dc326847b072e 0x1a943ba899d12ae 0xfc44c74957840e 0xe5c1cd83990c5a) (w 0x1934225847b015e 0x1a9c41b88170c76 0x1dcc1ab887910ae 0x1db4200899d12ae)) (q (w 0x1dd410387790eca 0x10c1ca462d8d4a 0x6c45e859d0896 0x194c2428409095a) (w 0x11ec1cc86190b86 0x196c31d86290c9a 0x215c353883710d2 0xc8c4a283bf0792))) (q (q (w 0x22f635289168037 0xc9420480150729 0xe6c1cc88c9122f 0x112c277847b0092) (w 0x18ec33486290c9a 0x215c353883710d2 0x140445e877306ae 0x1d9c4a287370eda)) (q (w 0x12243b848bd8c5a 0xc4419c895b0036 0x1d943b684e505ae 0xef43bb843b0e6e) (w 0xc8c0d3401b928a 0x10c024839509e2 0x170c32989170b3a 0x11ec1cd83990c32))))) (q (q (q (q (w 0x19a4314864d0896 0x1a9c41b88690c76 0x6c3b9835710ae 0x25141e483bf117a) (w 0x1d943b6862d0ece 0x1dca00dc2070e6e 0x122427b42d7903a 0x1dcc105816c8c5b)) (q (w 0x173c30f899306ae 0x140429084bf0992 0x1dc420087650eda 0xc4449b880882db) (w 0x122427b895b06a2 0x1dc40b6899312ee 0x100421d87790ede 0x173c30f8775073e))) (q (q (w 0xce445887650eda 0x205c314867f021a 0x1dd442b88370d56 0x117421d84750ef2) (w 0x81c3bb801b08b6 0xfec1eb854c821b 0x11fc46b831b02db 0x24443b9835709d6)) (q (w 0x25cc4cd876f0a02 0x1ddc3bc86a70cd2 0x82e00d810d040e 0x15e42518479071d) (w 0x142c3b9835709d6 0x19a442b88170a02 0x1dc441b86290d4e 0x1de4086820b12e6)))) (q (q (q (w 0x10f4404410d8036 0x7d416b420b880a 0x194c3bb8771034e 0xc8c3b2876d0c32) (w 0xc7418f8579097e 0x21a440b86290416 0x116c22e8857106e 0xce44cb873883eb)) (q (w 0x11fc0d386530c32 0x142c3b9835709d6 0x11743b2876d0a02 0x1dd43b8877708b6) (w 0x6c086876703ea 0x215c40b8779040e 0x1de44b986a70cd2 0x142c27787728417))) (q (q (w 0xb7444f42d78a02 0x11416b85871246 0xe3c1ca839b1192 0x101421e843f122e) (w 0x16d443486690c52 0x163c42b86a7106e 0x7d43ba820b0646 0x1cdc3b6810d0ece)) (q (w 0x81c00d845d0ef2 0x9c42b4854e8037 0x142c2898906821b 0xc3c262857883eb) (w 0x81e40b87650eda 0x10141de81f50ed1 0x82e191885710d2 0xb5e1b8836d071d))))))) (q (q (q (q (q (q (w 0x14c429989910769 0x12fc4c38313062a 0x16042ab829b0ae6 0x16aa187c7790b0e) (w 0xe4c1c78047002a 0x187e29d830e898b 0xb5c103862f07a6 0x10241f780ab0416)) (q (w 0x21a440b8629080a 0x1de41918857106e 0x81e3b3801b08ea 0x13340c8855f104d) (w 0x186433186910af2 0x82e42b88170b9e 0xc741c189630969 0x12fc2bc44cd89a6))) (q (q (w 0x134c18e84b48b9f 0xfb41f7831b080a 0xc6c1ed81f48c5f 0x1db43b7820b0672) (w 0x1ddc289851b0eca 0x36c06c89328cc7 0x227e1f988268e73 0xf2c26246638cc6)) (q (w 0x184c18f84050812 0x22c623286450c8e 0x198c29d84870c5e 0x1cdc3b2876d0ede) (w 0x215c43487710ed2 0x5dc289850b0c52 0x173c25a462f906e 0x592331c47f0ee2)))) (q (q (q (w 0x22f60ae871b0252 0xb5c275831d0cc5 0x142c3b9862f06da 0x1a9c3348857102e) (w 0x18be41b85010c52 0x2ac1e984c50c65 0x13aa1e9c4050812 0x242c24487731306)) (q (w 0x19a442b8817077a 0xc743bb87690d4e 0x1de423c862e898b 0x18be10387670036) (w 0x242e1cd831f07a5 0x22f6065806f1179 0x242c28d876d0415 0x215c43488370c52))) (q (q (w 0x101a488c7650e6e 0xc7445e8663098a 0xdb416b86fd0722 0x2444231837306e2) (w 0x205c43487710ed2 0x187c41b862910ae 0x1d9c00d84750ef2 0x18bc42b8817040e)) (q (w 0x12ec0e8896886e3 0x12fc29982f105de 0x10142b98587063a 0x11841f783f30dfa) (w 0x21a440b862f06e2 0x1dc43b3877910ae 0x253440e4207840e 0xd6c4b4831b09aa))))) (q (q (q (q (w 0x18b4109829b0ace 0x142c2c385810e8a 0xd8422b43718ede 0x131605b887c88c3) (w 0x1d943b681771161 0xbbc4b4461f8e6e 0x155c41985850a22 0xa8c3b084bb037e)) (q (w 0xc7445e84070a7e 0xdb416b86fd0722 0x15e425f861f08c6 0x163c2fb8769104e) (w 0x18a442b881710d2 0x12d2317c39f106e 0x122418e87530696 0x1d94317877707a6))) (q (q (w 0x18a442b88690e6e 0x81c3ba839f106e 0x18be00d87790ece 0x13ac45e853d080d) (w 0xdcc1b686fd0722 0x1da4413861f08c6 0x1a9c334885710d2 0x118e1cf88370c52)) (q (w 0x1196309864508c9 0xdcc1b6866309d5 0x1d943b6817708ca 0x118c48583d3063a) (w 0x1d943b8862f0ee6 0x215c40b88690e6e 0x20dc31486a70cd2 0x1d9c1038775073e)))) (q (q (q (w 0xf4a231c01b0ef2 0x208c32e84050a7a 0x1d9423184a10646 0x1d9c00d87790e6e) (w 0x215c40b8869073e 0x81c3ba88370c52 0x150423f84b4840f 0x1de444f820687a7)) (q (w 0x118e3298482840f 0x187e286835b09ed 0x11921bcc3790135 0x13ac2ac835502ee) (w 0x235c3b884810a82 0xef41ea831b0672 0x144c3b98487120e 0x1dbc18785010a16))) (q (q (w 0x11d43bc87650eda 0x215c40b888f040e 0x6c3b486a70cd2 0x18544c943398a76) (w 0xdb412081930982 0x132c264817708ca 0x20cc28085210a4a 0x1d943b688270ab6)) (q (w 0x1aac33f86290e6e 0x1dd44508837073e 0x81c20087790672 0xce600d8857102e) (w 0x225c07d80f5123d 0x11e41c7831d0822 0x114422a835100ba 0x18a419c877707be)))))) (q (q (q (q (q (w 0x6c3b48207106e 0xdcc1b684ea840f 0x7cc17687628673 0x186c2ab85ab0b0a) (w 0x1cdc3b2876d0aee 0xc6c26983d28c2b 0x1ce430a83ed0ab2 0xc941c1877109de)) (q (w 0x1014203831d0646 0x5dc48386fd077a 0x140428585130ee6 0x11ec1cd8399061e) (w 0x223c40b86690c9a 0x215c353883710d2 0x1da423a87790ede 0x1a943ba87670036))) (q (q (w 0x1332187c53b040e 0x1604202831b0a02 0x209c2ab83f111ea 0x82c1b883ed0ee6) (w 0x1d943b6876f0ee2 0x19a442b88690eee 0x11ec1cc839b0d4e 0x1a943ba88370c9a)) (q (w 0x22f44c183948417 0x10241de81770dfa 0x21a41058323080a 0xc3c41b862910ae) (w 0x6c3b487790ece 0x23d440f401b840e 0x5ec36d88270aae 0x1de43b786a50eea)))) (q (q (q (w 0x80200dc01b040e 0xec0f142078426 0x4a4042816483c7 0x1b6c37e86b901da) (w 0x1c6c0bd817702fa 0x12f41a084b68417 0xb5616a8586861f 0x211a1a0c98d094d)) (q (w 0xf4e1a283718696 0x133622b80bb07d1 0x185618a835b1296 0x218a317c3ab08f9) (w 0x191622a85510216 0xf9a32ec33f1039 0x14e2331c3650016 0xef420245398a02))) (q (q (w 0x1cde209862e8d73 0x115a29cc4bf0a71 0xc544c3473986a2 0x11f4069875386f6) (w 0x34e00d876b11da 0x1d8e18a8513130d 0x2c05d836708ad 0x149a1b3c90707d2)) (q (w 0x1a723b6c3a3048a 0x6c3b580d311da 0x34e214831a8037 0x1bc0b280ed0989) (w 0x115c1a883610722 0x1bf436d812908aa 0x189c262c17702f6 0x218e3ba839f0d56))))) (q (q (q (q (w 0xbcc094880f08ad 0x14cc2b5856d0432 0x22e426885870a62 0x218c17c876f0a16) (w 0x802431c01b0e36 0xd8410981771242 0x142c2c384f709f2 0x1dd41cf84c490fb)) (q (w 0x1234355862710fa 0x1dac3b4871b10c6 0xc601881c6898b 0x962431c2f91345) (w 0x115422b83bd06a2 0x12dc01884b484b3 0x137415d857e8063 0x8841bb89690a32))) (q (q (w 0x155c2c2858105de 0x115c37e83bd0a8a 0x256436d817708aa 0x1c6c105817b10c6) (w 0x1ddc00d8857111e 0x82e26287690ed6 0x131628683a90a61 0x102a28cc1710ed5)) (q (w 0xc6a43ec3cb01b2 0x82a44bc41f082a 0xcfc4a1420b8a32 0x10c40694519896a) (w 0x1336266845081a7 0x222e288888b0b0d 0x15fa44fc12d08a9 0x19b2158c56d0562)))) (q (q (q (w 0xaec495466d86b6 0x150245ec9691163 0x12d246bc857111e 0x203c23e490b897e) (w 0x109420d8911899a 0x6c3b787690416 0x247e1d588468417 0x248617782f112d1)) (q (w 0x161237dc3c30df5 0x248e22f86fd1242 0x140437e89210b15 0xe7c352852108be) (w 0x136441287750cfa 0x82c25f857b09a2 0x108c495445f8036 0x1a1c35345218036))) (q (q (w 0x14641e3847f0a8e 0x1c6c43185210ece 0x117c3bb820b02e2 0x143c2c0445f8ed6) (w 0x218e1e389348a43 0x218c3b384231259 0x117c3b888370c6a 0x117e00d87770416)) (q (w 0x1d9c1e3842f01a1 0x1ddc00d845f0836 0x1ab443140d18416 0x117e1cb85348417) (w 0x1142356c2210b09 0xf7c44b892b86ee 0x24840bb86fc925b 0x1ae42a646fd89b2))))))))) (q (q (q (q (q (q (q (q (w 0x1ae63b8848b0646 0x144445ec2951179 0xd2c2bf89470b0a 0x6c2b1876b1292) (w 0x248c352492181a2 0x1dac26884d90eea 0x24ce068801b0ac6 0x158c3b586a511fd)) (q (w 0xdfa47fc0d10036 0x158c3b588ff1336 0x9ea1bfc0d10036 0x2494491819d132a) (w 0x153c1de83e310f2 0x225c1bf848b0a9a 0x6c2b1876b0ede 0xdfe490877301a2))) (q (q (w 0xe5c3ba88d51129 0x21e423d86a5077a 0x34400d85630ed6 0x24843b988250c96) (w 0x22c449148959266 0x1dac499857f112a 0x1ae4068801b0ac6 0x20dc31a837f0ece)) (q (w 0x2484068801b0ac6 0x1ae6496894686ff 0x88437e88bd0afd 0x158c3b589470b0a) (w 0x153237ec01b01a2 0x1dc424583230d2a 0x1da435c87670dfa 0x1dbc2b1892106fe)))) (q (q (q (w 0x2621bfc01b01a2 0x144c4a3469580ce 0x1bf61ed86b98636 0x16a2444c8890a99) (w 0x10ac34e4895814e 0x6e00d80d106fe 0x1582068c2170401 0xdfe2a085470512)) (q (w 0x261a458c97b0635 0x10ca45ec31b0a1e 0x235628583d311de 0x6be26381af0951) (w 0xc6a47fc0b908a9 0x142c1e9892191de 0x24960ec85369247 0x10ce18883150865))) (q (q (w 0x151a496c5570aa1 0xf9444f493384b6 0xfae1fa83ea926f 0x251625a834b1029) (w 0x24ea4a4c5570a89 0x24ee2c2858106f6 0xad626c82b50afd 0x5924a6c3c7080d)) (q (w 0x166c3b54957824a 0x238c2bd852092b3 0x6c2cc877492c7 0x218c240868c92d3) (w 0x258c3b887730646 0x1ddc29884bf09a2 0x106c34e85130ece 0x1da43b7842b11c6))))) (q (q (q (q (w 0x15a42c2468d92b2 0x6c34686ae8ed3 0x238c357468d92d2 0x1a343b783a50036) (w 0x1a3600d895912d2 0xa923b8c5b50599 0xfd448347738bee 0x144c28589598636)) (q (w 0x25a62cd801a92c7 0x16042bd859912f1 0x109434e84cd06ee 0x1dbc21588e30836) (w 0x25a43b5801b0d1a 0x1a744b188f092e7 0x25cc35749638ede 0xdd426646af8036))) (q (q (w 0x25ce471841b084a 0x1de44b185910ee9 0x1abc1a2869d12e6 0x6c3b789690ed6) (w 0x144c34f401b8d1a 0x1a761cf85268d1b 0x1a7e1a581dd09c5 0x622357c4891029)) (q (w 0x1cf205bc02d016e 0x122427f476f824a 0x1de61ab844a8eeb 0x16923b7c1270edd) (w 0x21ca4b1c2370472 0x8e40c948738752 0x3439e4969846e 0x25ce0048787001e)))) (q (q (q (w 0x25de1fd83f50a99 0x2ec22849798912 0x6ec25b497b88ae 0x117e280845e9307) (w 0x25ca4c6c35709e1 0x76c48649738f0e 0x12aa486c09b013e 0x552414c5791052)) (q (w 0x161a058c1510162 0xc6a4c7c219043a 0x86429a49918696 0x53c10f806c9327) (w 0x20ac1a04995829a 0x265e2f3822c8683 0x1d2a4cdc3750769 0xa4c13d499d81f6))) (q (q (w 0x10424cfc5550a9a 0xf7c2aa49a1866e 0x268e12d82650fbe 0xf7c2a682930aa9) (w 0x269e104889a934b 0xf7c4d2827b0aa9 0x26a617f888c934b 0x223409b81350d41)) (q (w 0x3e43a349ad9126 0x75c0e349af81f6 0x1b924d8c4b5097a 0x4dc2cf49b382f6) (w 0xa94037896c8b3f 0x25b641085ef045e 0x1d2c4dac3e108a9 0x223442f80850102)))))) (q (q (q (q (q (w 0xef423f88ba936f 0x237422c84ff1152 0x5e4362445990be 0x1f624dcc9b711bb) (w 0x151c0d9847f097a 0x1dac446868512da 0x25c4182496d9352 0x9944b686070d2e)) (q (w 0xf7c21188a9115a 0xa40158411077a 0xbf4455885f0b1a 0x22340b182f90f32) (w 0x1dac4db86c50476 0x224c4dc86e71352 0x22b602c845682c7 0x224c4db8163011a))) (q (q (w 0x142c47941639352 0xd8427b845903ca 0x26c446884810fb6 0x17c4343854708fe) (w 0x103c45482650546 0x1e644d483bd07be 0x3e435080cb05f2 0xbf4455885f01f6)) (q (w 0x58c0b28455111a 0x16a20b1c88d1126 0xc14166896903da 0x98c12e860d0b6a) (w 0x163425685b10cc2 0x22dc165440f8366 0x6cc207847f1346 0x104418e833311a2)))) (q (q (q (w 0x1dac3a487d50f56 0x4c455885f1352 0x1f6419984bc881f 0x11fc15081a90366) (w 0x17f42d7888f0a8e 0xf7c45482650596 0x1c1c171840f077a 0x42c09489ad02c2)) (q (w 0xbe4455879902c6 0x1dac449888d05fa 0x13da0b0c85f1352 0x582068c4ff01a2) (w 0x3e436c416188d2 0x6b444d41638dc6 0x22442a241ad836a 0x11661328544881f))) (q (q (w 0x8aa2a2c6870a89 0x994150458d8bce 0x17c62ef822a8b63 0x17f630385ef0541) (w 0x26d2330c2270591 0xac19b46a1826a 0xac25e43378822 0x4a422b476b8052)) (q (w 0x14041cb852490bf 0x1400580fc911b 0x22460d987d881fb 0x224e18d83db08a9) (w 0x14c2454c4d1096d 0xb442c244db89b6 0x15fa455c5630a9e 0x9ec42181a51322))))) (q (q (q (q (w 0x153c2a680bd1156 0x158c29089770ac6 0x13e41bb84fe9157 0x1cc03f86b4916f) (w 0x23ce1d1852691a3 0x1b12448c8910f05 0x37c20349698746 0x234e469801a92db)) (q (w 0xe424b8c0a31075 0x165c48d4991873e 0x2336466858e9237 0x1fbc00680090c41) (w 0x3400487409347 0x1cb24d4c00f0f3a 0x3430249ad8646 0x1cac007872b0012))) (q (q (w 0x26de1878334936b 0x12da4dcc4890979 0xc7425e49bb8912 0x1ab63568580937b) (w 0x26fe0fc851109f1 0xe3a4e0c50b0a65 0xd5c1c849c386ae 0x11f41be8154938b)) (q (w 0x27261f189a0938f 0x160a1bbc37711c1 0xd4c46449cb8ac6 0x17f4182435386b2) (w 0xe9c1d6831a8bfb 0x93412489b4874f 0x27360988456875b 0xeea4e7c2f10b05)))) (q (q (q (w 0x153a1dcc3b90622 0x148a146c297051a 0x274611e83bb8982 0x12dc25a833d1109) (w 0x94c4da44df89be 0x7444da488584a2 0x274e29885370a2a 0x22e22e9c5d30b49)) (q (w 0x14ca4c2c50b130a 0x14544c949d589a2 0x276628a858693af 0x1ad24edc8ef0755) (w 0xbc44eec6f702ea 0x1c9a4efc5150b0e 0x1bdc4ef83b102ee 0x277e28a858705e2))) (q (q (w 0x27862b682e90b05 0x1b524f1c88f0a8d 0x144c06989e582f6 0x5dc37b49e78e56) (w 0x279e4f3858705da 0x27a647183a50d19 0x279e39589e70e4e 0x1bda4f5c50b0b05)) (q (w 0x161417789ed82e6 0x160428980d30daa 0x13744da857b0e56 0x2496492857e93df) (w 0x7bc353866909d9 0x1c9c38d88810b36 0x14041d6872d02c2 0x14dc4e984b711c6))))))) (q (q (q (q (q (q (w 0x158c243868d0a62 0x1cac423872f124a 0x5f439343ad8e3e 0x1cac47783ab124b) (w 0xeb4442852d0d6a 0x1b540bd8726875b 0x14cc28980d311c6 0x279c4da872b075a)) (q (w 0x15b42c043ad93de 0x161414a857e93a7 0x27bc1d689e78ada 0x1a9c31d8778875b) (w 0x27c61d7831a93df 0x25024f9c2ef0b09 0x64413549f5912e 0x16a42ed85ed0372))) (q (q (w 0xb241668017015a 0x20842fc822b045a 0x6460f783050c0e 0x17e411680430599) (w 0x644303826b9042 0x9aa0c8c1ef060a 0x7bc276426b83de 0x19761a5865c8bdb)) (q (w 0x19b4392846d104d 0x15342ab87350b22 0x136425b49f78912 0x7e4271803093f3) (w 0x27dc1b249fb8336 0x115439249f78876 0x12dc26a873113ee 0x12244da82010376)))) (q (q (q (w 0x84c2c349f780be 0x2f413a80b913ee 0x8644da49f789ea 0x27f626a85870a6a) (w 0x138c0cd82fb0401 0x22242b4827b13fa 0x13d41b2831506ea 0x181419883331286)) (q (w 0x27f6244805f13ee 0x1aa618d83db0d51 0x181419889fd06b6 0x17c244872b13ee) (w 0x1c1f342d985b2 0xf8c30249f7866a 0xd6c4fb49fd8666 0xf9430249f78636))) (q (q (w 0x27dc188833112b6 0xb642aa875b13fa 0x122439584f500be 0xf941b0860485b3) (w 0x179411744f58cc6 0x234440383950cc7 0xd4402b8053013a 0xd9447f860480a7)) (q (w 0x7440dd871b00a6 0x142c2888731136a 0x13d42a685550526 0xd0c18788610352) (w 0xc4c19e832d0662 0xb6445b84f9063a 0x22dc35480538912 0xcb6244872b05b2))))) (q (q (q (q (w 0xd94002816d0669 0x22dc029831b065a 0x14e244872b05b2 0x18b439589791261) (w 0x1d12029c33f00a6 0x24fc4da8511108a 0x158c455854f04e2 0x14e029816d8912)) (q (w 0x7f44d8810d1369 0x12f40eb800503fe 0x436029881d0912 0x9cc30281c30401) (w 0x15a42a6854f017a 0x75c10b89b503fb 0x14c40e8489097a 0x6840fe4217821a))) (q (q (w 0x4340298489097a 0x9c635b860483fb 0x9c400382771361 0x11042714271897a) (w 0xf942a78563042e 0x4340fc82710aaa 0x75c0fe89b503f6 0x14c40e8489097a)) (q (w 0xb664ef853484e7 0x8ac410867d11e5 0x1dac04e86b5047e 0x16441a3834f0c0a) (w 0xb6439884e304e6 0x9c42a785630e6a 0x8540fc81fb0e36 0x85c0fe89b50422)))) (q (q (q (w 0x6a425f81e5021a 0x207424484bd03ae 0x142c4a2409d80a6 0x13e4029872b02da) (w 0xa82029c489013a 0x4fa04ec6830bee 0x20b4355410d80ba 0xc8c255416d8902)) (q (w 0x7e6029873283af 0x7ee41d89250d69 0x161a0fec56913e5 0x19f434e42158a1e) (w 0xdec27e4217904a 0xdec46f427186ea 0x9ce1a285870b0a 0xcb607380ed0e79))) (q (q (w 0xcb20a9c21d02a5 0x3c0e540ef81de 0xcb6238896c8397 0x123a198c46b1299) (w 0x11b438c43438932 0xd3e2368862868f 0x27421f2c47110f9 0x11b410544418b22)) (q (w 0x11ae2c889188417 0x245a238c46d0c7d 0x165c352448f88de 0x6b60c081ac89c7) (w 0x138a27ac4691321 0x11b443c446988d2 0x165e237898089c7 0x262a31fc79d1351)))))) (q (q (q (q (q (w 0x12042544027804e 0x1a7632a84848d07 0x14ca352c37506c9 0x1f62354c49b093a) (w 0x17c10046b7873e 0x161202fc4f909ee 0x3c328471985e6 0x1c6e3f98009001a)) (q (w 0xb623b5c9b70979 0xf1c2a042d98a2a 0x34007818e8f3b 0x62224cc4990012) (w 0x17343014189801e 0x201e34385428c07 0x1cba40ec23f0d69 0xa8a029c73300a6))) (q (q (w 0x18a41ca482d84ca 0x6cc437483b906e 0x100407d8162908b 0x217642e830490c7) (w 0x1bac006800f0db1 0xb3a437c6eb0012 0x114408583bd081e 0x2433d42cf88ae)) (q (w 0x103e3f3800f001a 0x177e11685df0609 0x1f9e00780090315 0x15fa43cc4d10061) (w 0xd5c3e3487d8ac6 0x3c004874a91ff 0x11b44e14917801a 0x1d7e236875e9233)))) (q (q (q (w 0x245a492c9c50f15 0x3c4d147d78fae 0x8b42f28390922f 0x16362c6858e8bcb) (w 0x24c63c881b30ff5 0xe5249fc3df08a9 0xa924a6c32300fe 0x1144d3496d81be)) (q (w 0xc124c0c22f0456 0x1fc39345f18be2 0x264613182a69317 0xf1c22c49a3814e) (w 0x1e2c0d987f488b3 0x9524d3c22f1072 0x165440149a983b2 0x76c12a49b78b32))) (q (q (w 0x1cb20edc09f0136 0x10da4e1c6ed02d6 0xc8c1c949c587f6 0x88c10e809e93a3) (w 0x206640c83048447 0xcf625a833d1285 0x8ac11680170371 0xc3e187831a93bf)) (q (w 0x277e2d285d713bd 0x13b2283c3730a0d 0x74401849f79182 0x45e08b859c93fb) (w 0x27e24ffc4d10afd 0x12fc25b49f98376 0x1dc63b8858e9403 0x1b04501c9671225))))) (q (q (q (q (w 0x1eec0b8816f0f6e 0xf9a502c16b0dc6 0xeaa1f3c5550eb6 0xbc42d3475b884a) (w 0x13544e04a0785de 0x169e3b485a69413 0x169a3b4c37b1225 0x9cc23e45a7940e)) (q (w 0xfc61f88560940f 0x16122b0c6550905 0x1c8a149c28f0526 0x155c45c4a0b940a) (w 0x283e08f869a941b 0x130428088330ae9 0x158c2c24a118776 0x282e17f8a0a9427))) (q (q (w 0x121250ac47f0bd9 0x7411884ad03de 0x17442dd80e5002a 0x16c412e826312c6) (w 0x16ee0d982a1054a 0x12a4256833b099d 0x98c4d18638899f 0x12b24d1c58f0bee)) (q (w 0xec423e438d871a 0x1f0450cc6c1142f 0xa8250dc23d0476 0x6ac15045d58baa) (w 0x287e0f787be943b 0x2262089c113022d 0x79c0f681b10356 0x23360f788cc822f)))) (q (q (q (w 0x226e0d881ab1135 0x22642d5869d035d 0x1744241469d84c6 0x16ec1824a218b4a) (w 0x179c2fb865b02f6 0x166c2c788570c1a 0x253c47c88929447 0x1f04381850b0252)) (q (w 0xc1411a823d02ee 0x288a449c59b0f76 0x5843a187b902e2 0x1f02511c77f0f6e) (w 0x288c3ca49c19382 0x1d12511ca0b0ece 0x7940f787bf0a16 0x16fc07280150462))) (q (q (w 0x8dc12e87c10326 0xa84152823d0472 0x179c2fb817b060a 0x163c0b889a30c1a) (w 0x1dfc3ca87430f72 0x166c0b08a0b0ece 0x17dc2c749a38f6e 0x1e544d187c30b62)) (q (w 0x1edc2cd81610efe 0x224c27887be9347 0x12c2e887b5034e 0x97444c8963023e) (w 0x8dc11382c9059a 0x19a43068723060a 0x1a9c2c781710bf6 0x1d0c3dc87a90a76)))))))) (q (q (q (q (q (q (q (w 0x1edc2cd81610f2a 0x1d9c3bf81ab0362 0x89c18247b59416 0x163c2fd860d0592) (w 0x1ed43e182650d4e 0x1d9c3bf87951346 0x1edc2cd81611416 0x1f023daca230f7a)) (q (w 0x140411a823d13aa 0x1efc0f784ed0456 0x151a449c47f0912 0x120c1f8c54307e2) (w 0x16942d685d10d26 0x288e24488aa9347 0x226403a817b0b75 0x8c411580150472))) (q (q (w 0x196c15082a50582 0x163c42b85e70bee 0x1d6170859b0366 0x5411c80791131) (w 0xa9416082310456 0x1d0c3dc87a90542 0x242425b45bb85c2 0x20e2484c4890a9e)) (q (w 0xdbc0238509047a 0x24243df84f109da 0x1ea412d82c11132 0xb843dc85ad0cf2) (w 0x12da276c2df0e86 0x1edc2cd84890b9e 0x12c44a45cf8f8a 0x1efc0f784f10d36)))) (q (q (q (w 0x69c27689150b9e 0x6ac0c985a50ba2 0x205c2dd81a90362 0x215c33485e70bee) (w 0x166c29d86a70b1e 0x1d43de82df05c2 0x5843db87b50f8a 0x1e543bf8a0b0ece)) (q (w 0x13b63d487b90e86 0xf3c2d481ed141d 0x150c2a385590156 0x156630b86a70d0e) (w 0x44c053817b01c9 0x156424181ef0d36 0x64c2d285bf0ba2 0x17dc2d88a1d0362))) (q (q (w 0x1f0c132858f122a 0x1ee43d4807509da 0x282c3b3877f0e86 0xb843db859b02c2) (w 0x1f143ca87b505be 0x6cc04e844080eb 0x44e2f982a0813b 0x17dc50985b10f85)) (q (w 0x166c0b081b30b1e 0x13ba220c2dd0f6e 0x1612276c04b1196 0x13b42d480af1292) (w 0xfc424181ef0d36 0x16942d685d10d26 0x16c40d881ab0326 0x163c33486870bee))))) (q (q (q (q (w 0x284c3e182650d4e 0x1d0c3dc87a90882 0xb743db859b02c2 0x1d42b882df05c2) (w 0x1d9c3bf87950f6a 0x13044e040759416 0x8bc2558235097e 0x17b2220c015003a)) (q (w 0x240c46744ab8a0a 0x12fc29187c08ab3 0x1d1425b88b30a02 0x156c2a145bb8912) (w 0x16fe32981930906 0x9ea2e7c0151131 0x159c2c245f3817a 0x19e628585348c2f))) (q (q (w 0x8ec3e086c10762 0xa923a2c235047a 0x17bc32b869d0882 0x181c0f681e71042) (w 0x1efc3a283050be2 0x16543a187b90f52 0x286c2f844418366 0x1654220869d83de)) (q (w 0x1d1450f44418366 0x11022eac5fd0baa 0x6cc2ca85d504ca 0x1ed631787c08883) (w 0x1ed244ac7bb047a 0x208440b867d1422 0x159c44a822b0bc2 0x99416087c30b0a)))) (q (q (q (w 0xb740d985950f76 0x2743e047b58882 0x2762c385010a16 0x1efc0f78a1b0455) (w 0xa842fa885b013a 0x6cc22082dd0f6a 0x1f0426585ce813b 0x205c4598575054a)) (q (w 0x7b40f385570bde 0x153c303860903ca 0x1224182885d0be2 0x1d0c3dc87a90e8a) (w 0x9943e1825b0b2a 0x110434e87be8883 0x1f1404e87bd0b2a 0x1dfc505876700ea))) (q (q (w 0x206448444418f2a 0x13c22bac5950e8a 0x16a432981a70716 0x181c333826b104a) (w 0x98c13283050bbe 0x16d408782cc84d7 0x17b42d386710e06 0x14dc280851509aa)) (q (w 0x17441d881a70a6a 0x258c3e086c11132 0x8d411e823b046e 0x45c2ba87bf04d6) (w 0x11040d481b10356 0x96c132825d0f86 0x16543a187b90f52 0x1d43e2809d0f7a)))))) (q (q (q (q (q (w 0x1e543bf8a0b0ece 0x16fc2dd87c2821f 0x7940f681e70b52 0xa8c16582c9014e) (w 0x17bc2fc86850cfe 0x1d1418286070c16 0x1d0c3dc87a90f7e 0x6c40d4809d0f7a)) (q (w 0xe2e2ca85d50356 0x17e43038a1b0609 0x43c1c581ef0592 0x1d9c03a87c50b2a) (w 0x43e3ca877f1416 0x143c1c5c65d0635 0x1f1404e87bd0f76 0x159c2c38a0b0ece))) (q (q (w 0x43c16e80750b0a 0x1e543bf82650f86 0x8ac34c85e08883 0x19aa2bac595112a) (w 0x16ee2f685a78d32 0x6ac2d285d1034e 0x159c22087bf0aea 0x161c2c285010aae)) (q (w 0x1ee413282c10f86 0x1f1404e85950e86 0xb743bf8a0b0ece 0x1e5408782df05c2) (w 0x159c187444180ea 0x228c2a1430f8912 0x1744241830f0f86 0x44c0d481ab0b4a)))) (q (q (q (w 0x16543a187bb0f72 0xc3e2ab87bf0f7a 0x17d433f892f0a49 0x33448986e28aeb) (w 0xa8c0d881930b52 0x7b42ba82a1143a 0x142c28787c1061e 0x1d142c385850a02)) (q (w 0x1eec3dc87a90f7e 0xc3e04e85950e86 0x16a2089ca1b0225 0x1a6c33480a709da) (w 0x1d0c3d486a7122a 0x14042ab85ba89db 0x14ec0d385870b0a 0x169c27745758b2a))) (q (q (w 0x155c28082cf06a2 0x1f0c42c85850b0e 0x7bc04e85950aea 0x1744276877f0f8a) (w 0x6c40d581930b4a 0x110418781ef0226 0x43c16e82e105be 0x1e543a187b90b2a)) (q (w 0x1d450587670efe 0x1da4478409d8f8a 0xb74509410f88fa 0xb3e51187be8227) (w 0x6cc0d887bd04d6 0x1dfc3a187a90be2 0x224c1c687bc84d7 0x11fc135811710ba))))) (q (q (q (q (w 0x1ee43d4825b0bd6 0x195c410877f0e86 0xc1430388250cce 0x7bc16787bc822f) (w 0x45c2fe82c90366 0xc1430385f90efe 0x9ae0bc8a18822f 0x1b8c08b85990f82)) (q (w 0x286c3ca8113085e 0x282c3b3809d00ea 0x157422183ce8227 0x18cc24185430a8e) (w 0x16a42d589a30ca6 0x29c0f781ed03ce 0x209441688c50592 0x6ac2f785f90d0a))) (q (q (w 0x17f430381b30362 0x322053c265060a 0xdec058858b0ada 0x10bc21289c706fa) (w 0xb8c381847d11c6 0x1b8a08bc7bb05ba 0x16643e0842f04d6 0x1d0c3dc87a9014e)) (q (w 0x1dfc3b38a1b0ae2 0x1e5408987c3022e 0x1d604e80751416 0x1daa04ec2fd0e45) (w 0xea44f840a78912 0x45e0f782c88227 0x151a135c067013d 0xb742c542cf8902)))) (q (q (q (w 0xe364d58508861f 0xf3e26983af0a6d 0x1204353866909e1 0x16b433284ce8883) (w 0x133e17e88608887 0x272276c357118d 0x8b204ec075140a 0xc7425d455d80e6)) (q (w 0x168c2e081228aeb 0xb9630182e48247 0x27522c5c3230c01 0x1b322d3c2210432) (w 0x12ea1d0c3a1073e 0x6a42ba45bb89b2 0x16fe00687e68aeb 0x1ffa2e7c1b310d9))) (q (q (w 0x5b22eac8030a16 0x245a2efc1b30646 0x1cc36745e18fde 0x17c611e86808bdf) (w 0x19ca1b0c36109f9 0x166c3db45f58b3a 0x111c057859c8bf3 0x1f403c83850896)) (q (w 0x6cc33189d0815f 0x125c2498572870b 0x9ae128826a8bfb 0x180e178806702a1) (w 0x18261c080b10219 0x53a305c0c50211 0x1ffa319c0c505de 0x7440504663914e))))))) (q (q (q (q (q (q (w 0x1a0623f89bc8ccb 0x18e2304c60902a1 0x1704090468584ca 0x5f435941218b46) (w 0x1bec22445a382ee 0x6cc0eb44498896 0x17062cd857883af 0x1a6615d84d90afd)) (q (w 0x1a7617882ef0c7d 0x18c2360c1ef1319 0x1bee0068009001e 0x1c0e13283c70a8d) (w 0x16a2011c1d50045 0x266429941d5823e 0x75608e81d48e87 0x1d1618e890b1235))) (q (q (w 0x1d9e1cc839b1191 0x16fa308c3c10c21 0x1dfe0ee87698422 0x1ffa3cac1b30d05) (w 0x1cc23d4c7a703de 0x72c1f347b5903a 0x1e8c0f787fc8f6f 0x1ef60bd86f08f77)) (q (w 0x1eda3dfc17113c9 0x1bea3dbc00f0932 0xc8c3fb46fb8fd6 0x1f0e25d879e8f83) (w 0x22223e2c1cb0bd5 0x142c02f47e792ee 0x207618a84389033 0x622410c49b0969)))) (q (q (q (w 0x10e20c4c00d0012 0x1cc219fc411067e 0x6b42c6485d873e 0x9662408258835b) (w 0xfa436c137127d 0xfe04c809f0692 0x1a721a4c0f110c5 0x11bc4e8469d85da)) (q (w 0x1db62cc876c90c7 0xeea449c46f1299 0x125428343bb8b22 0xe3624a838c8a0f) (w 0x177a44ac1851131 0x11b441d45df88de 0x2be23680ae9077 0x25423bcc46d0ef1))) (q (q (w 0x16642f848998ace 0x228e17889d88be3 0x9a224c46d0891 0xeec3e848a787d6) (w 0x2326088870e918f 0x18ba251c4a30ae5 0x252c47048cb884e 0xf7c22848cf87be)) (q (w 0x176400081b89207 0x60c285b90bd2 0x1f363e688c70fa5 0x1b7a115c23d0455) (w 0xbf439848c782f6 0x1cb2485c1711213 0x130410b491785fa 0x162210bc171122e))))) (q (q (q (q (w 0x8f410b45898a02 0x30408442178036 0x85e10b890a922f 0x1bde0bb81710ded) (w 0x1812485c1710e59 0x1bdc095892f82e2 0x85e17d82169293 0x85c0b882fd0e69)) (q (w 0x6140c38546842f 0xb3e1e382ce929b 0x27623a7c74f0635 0x20644ccc8b30426) (w 0x22cc10988189357 0x2e405d8554937b 0x5f40bd86b09383 0x1cbc360871e938f))) (q (q (w 0x1a9c33487251102 0x242c17a89ab02e2 0x123410b801b05fa 0x1bdc09789488d83) (w 0xb8416f81ac9293 0x1a6c466811d0606 0x1cbc1f381ef04b6 0x235439087250916)) (q (w 0x11d42fe81710e3e 0x10448588250d2e 0xe3c2ab84a2835b 0x13c428084790b02) (w 0xef41ab84ed09c6 0x1a5c39781ef1342 0x189c3538669104a 0x1d3a251c7250d56)))) (q (q (q (w 0x105c251811306e2 0x3dc0b8872b0e3e 0x1efc10b892f035a 0xbf4485847503f6) (w 0xf8c49a809c86e3 0x3a406080bf077a 0x215c434837104ee 0x1efc37b890b05ea)) (q (w 0xdc636082fd0036 0x5c438f88490945 0x43402d81ad01ee 0x242c3df8217125e) (w 0x24b42bb410d9292 0x1a5c08680b90176 0xdc417e801b104a 0x5dc324410d8d82))) (q (q (w 0x26ac12c872e835b 0x1a9c44786690e66 0x123417a817110ae 0x43417e890b042e) (w 0xf7c49c809c842f 0xbd44858455077a 0x85e08682fd042e 0x85c098812d125d)) (q (w 0xbec08682fd0dee 0x85e1e58610821b 0x27212cc41b02c1 0x964267437188de) (w 0x128e356871884b3 0x184623684730e49 0x5841ef841310cd 0x23840b046c1899e)))))) (q (q (w 0xc543ab89868e33 0x9640b088650e32 0x1caa12cc6c1099e 0x11cc39644cf88e6) (w 0x1d3e23987308d83 0xf7c4a588830e31 0x96612c86108e33 0x9623abc007114d)) (q (w 0x11b4361425985fa 0x9dc1f1855488db 0x2126239872e84ef 0x14c2239c4730e65) (w 0x251224dc49b093a 0x121c40a48219042 0x40ac3df081a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,11677712430),(16,130868802688602808906743815),(17,126455515504777),(19,118211594018951),(24,8560329705972183711912),(31,53198934853679317580349574),(41,1040418382992457758),(43,129207784038539),(47,8707921672960638042284),(53,923333041904107668),(58,117660227911766),(78,14362820694),(83,8966176092743229816966),(87,7890714018136336801451453955981327),(88,103364630306956),(91,116009685147786),(104,8670987639222433071242),(105,136904500150425),(119,716156463526002742),(126,963870386017198219),(134,614087779472288341232139903070),(135,1117025763797508249),(137,1085492868750647441),(139,11585037196439035723823),(144,1338782645162543749576811622776838),(145,1825580289944514897476308764278790),(169,130307833077937),(176,1835103),(177,48060409819999336426815512),(182,38689869460746878073749542),(196,1026919682631073959),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,174243515532930815652669529866404207386658),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(214,702641815480746081),(215,13208413748962376736809),(219,10847144907794660253702),(220,10847144912192706764806),(227,819750800968704134),(228,1035927981531660455),(229,1026919683100868776),(234,122407096840672632358789126),(235,13208337187767973240879),(237,72543223806133316550246540),(241,70124486732194071539032209),(250,132507057742034),(251,10994736881380184383498),(252,1058472916629209118),(253,15033680016),(254,16308936861),(256,837765199746654346),(257,1053944579064430763),(258,1053944578930204810),(259,851282595832750218),(261,576523981134979159),(266,15772262588),(267,19109680895795185690677187267669344262),(273,1067467472507117710),(277,1360149213027319846),(299,131953275027600),(300,1499231),(309,8892267487368790024334),(310,2312442300355490579888528234397714),(312,129206643695786),(313,15302533308),(315,1094498968694874259),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,1089973376620322962),(326,133605830893749),(329,1482931),(344,136904768413877),(346,1121530463137489065),(359,111829881547431942942285874),(362,15839223963),(363,1504253958830006342),(364,1085464278830661662),(370,247606446115881701997610811420),(391,16376496189),(405,12027736550504451858438),(406,1540278906819895327),(408,1540294300586926102),(411,1035946125889290383),(412,1630361895557636173),(414,1044962122311319761),(415,74961665925842512922214550),(416,128457260727661745998151750),(417,1090000867430719627),(419,12322906983029065572432),(420,968361341193633816),(423,1540294301392265303),(425,247615514129579596624601300998),(432,1062978719373934731),(435,8929278094399113953484),(440,14362820703),(443,1067478471113629899),(444,7674768884196946591880),(447,112443752355270242096283730),(450,255044061059643067450268180494),(453,8966176092744169717964),(454,33853944681719847509622818),(464,131951059804241),(467,1026944424327389329),(469,1085492869623087313),(470,1121528809910419486),(476,131956429430928),(477,13577348635934797389872),(487,1085494517279621265),(488,34458149440711615975153682),(489,16175161545),(498,12618090908207934595091),(499,8966135553199758000274),(501,133055538421906),(504,112443752355270242096021554),(511,16376094877),(519,1053941280395296874),(537,136354475983053),(544,38689869460746878073782314),(545,487304290122605574901487157182466651111458),(548,7017998479299053705291418459914246),(556,111829918476942290041921591),(559,132502963200081),(560,129207314366603),(561,222108463186019),(562,247616118703174372530829410332),(564,7584096348),(565,544999334170386526),(566,119856431882256),(568,3948044635120968810538),(569,133051511095391),(577,194620672491619),(578,194621209395299),(579,16242262243),(581,15705358563),(582,16242229475),(583,1540414696841625607),(588,124806650757288),(589,16175112400),(591,136355885498548),(593,134152902312092),(597,109411956121223638827786285),(610,1085496718383489169),(614,1089991520709935306),(615,15369224287),(621,1121528814205796553),(623,1085494518957547689),(624,74962293209726508034818248),(625,576519582350270546),(630,13355929156955450859567),(634,1504264404458881038),(643,32947139713123221101887532),(644,1639371844329504812),(652,127558852821206),(656,16376488141),(668,1085481871217631337),(674,1878064824006098994),(684,1085497268072161446),(686,1360113478899417105),(687,1675403390463148084),(688,224307486441571),(695,1117027414004367540),(698,127558851551271),(708,16376103021),(709,13208332681419566800943),(710,4722789847626051567654),(711,28992077918),(715,4243237584543737929815),(718,14351864145614343323654),(719,8265127720761850642528),(720,14499438098204019736582),(721,10470162529),(722,14315123789751604543522),(723,1121528813870096557),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,1396179110363324454),(729,3514655),(730,3547451),(731,70376865202270),(732,14499591230488700059682),(733,1121523314097201318),(735,1026919682631098536),(736,206716307046497),(737,14315123807345938333762),(738,3547423),(741,14647165183078376472610),(742,14794739135668052885538),(743,38689426680315922522431502),(744,3187043),(745,12064621012759039246370),(746,1117023007769755754),(747,3186983),(751,38689869460746877603864623),(752,1089970077414260850),(753,20335034462),(754,28412708573288342992797710),(755,3547439),(756,282280554095039643588122443794),(757,136905506963634),(758,13355929156955920621615),(759,1089950282311655439),(760,1657386792527863855),(761,950361788171845811),(762,13466420430076284846086),(763,3547447),(764,123159664664662),(765,3416379),(766,206716776947813),(767,2974011),(768,13208332681418425950255),(769,95118293155985),(770,711649014735487006),(772,4787188471190629277661340454068364),(773,6789217056979600720008),(774,3547457),(775,3252597),(776,14631026783),(777,14647165200672710262850),(778,1090000317138518221),(779,16309199036),(780,14942313105852063088706),(781,15052993570294320398402),(782,1035908187906162790),(783,1085496717980950733),(784,1089951383434608754),(785,3023183),(787,3481935),(788,3514703),(790,1094504467595583690),(791,132506453811412),(792,1080944184179867760),(793,99516339667097),(794,3514711),(796,4722789854223926706202),(797,3416411),(798,3039579),(799,837768498281513018),(800,3514715),(802,94909679945351480543248443),(804,702641815480746012),(806,3514721),(807,1612416766616289350),(808,1116972981198831736),(811,3383655),(813,3449191),(814,133606435250377),(816,94902890714777104454901799),(817,9150639005139001606187),(818,7674606734819151954056),(819,3383659),(820,3416427),(822,129207784661197),(828,132506923434160),(829,1053922586415644778),(831,3481969),(832,127004733890631),(833,13208386729564038815782),(834,38689869402176441069002778),(835,3416435),(836,35063092006408789468790858),(838,136905372598477),(842,6494033123002691993736),(844,1121530463137374361),(845,4722789853673566847002),(846,103915124400186),(847,136355549880497),(848,120410952949907),(849,576527280341049438),(850,119860794843274),(851,27918336094),(852,16175112368),(853,28455207006),(854,1999021),(855,614091710584585833374241325254),(859,1035951067181662289),(860,9187573055923261440200),(864,126454441230431),(876,684627416971264024),(891,10604478561),(893,1080962878159519856),(894,75264598474123358187970760),(897,111829881506892948957519927),(908,1094503916765896799),(909,1116991675178483832),(923,132506453811415),(924,14698102859),(926,819735405792378934),(928,837749804301860922),(929,109416679050727388246532170),(930,111229698818183583327068231),(931,981864992377716826),(933,1008886590141939808),(935,131951999451231),(937,136355683901645),(939,1089990971020664967),(941,1121528813669064913),(943,1558304301049856026),(945,136355684163789),(947,2028481148239060909712996319707142),(948,1026919682966642856),(949,1040455773099180166),(950,202317723664401),(951,6715331001493094449206),(952,4722789854223926640666),(953,238047958712342),(954,1094503917571096746),(956,1558304301117038618),(959,1049464069583937707),(970,108203104088588605979025455),(974,13651113095330339184727),(980,9150639005135377129515),(986,8855148803289835233310),(987,73450656238788712510881960),(989,8855491099955487432747),(990,131951596798049),(991,10604445793),(992,1080990361923018823),(993,8560181065193173598266),(994,75264598415575460902961320),(998,911198831170329092483483123760),(1003,1008905284121591904),(1011,1099011914909565142),(1027,1878064824006230066),(1028,1504264404458881094),(1029,196819561537603),(1030,196819561537571),(1031,125358554357963),(1032,1094503367010066636),(1033,9150621011627119288416),(1034,5030631863655155117829856425566408),(1035,3449209),(1036,8892389113697733558444),(1037,8264979067335235330075),(1038,1117015866649149592),(1039,125358755643545),(1040,1117024664487215302),(1041,1693419988130340967),(1042,27717009502),(1043,70376865300574),(1044,4722911475606074474534),(1045,3481959),(1046,1396179110363324438),(1047,1121528814205984976),(1048,1855553423341944936),(1049,1933429),(1050,11142297321521979711530),(1051,28723642462),(1052,11142315338119512449038),(1053,576510785049116686),(1054,1094477525801844870),(1055,132506722082992),(1056,109962371203209),(1057,837771247731761298),(1058,15975344268833882234894),(1059,132506923630800),(1060,128653464518751),(1061,125359426855066),(1062,136905506832562),(1063,132506923581642),(1064,6752269523437428572296),(1065,123157785616442),(1066,123159933100122),(1067,28186771550),(1068,14631485535),(1069,3481903),(1070,1080950778497736734),(1071,120410080534685),(1072,14362591327),(1073,1504258906229702670),(1074,229),(1075,123709756702930),(1076,3449175),(1077,16376275149),(1078,1094495120403980427),(1079,810742502202212376),(1080,136353804197974),(1081,132504909906065),(1082,16644833409),(1083,1085494517078286505),(1084,75264524642109965081100456),(1085,136350046027871),(1086,136905507012792),(1087,8633787858466026315806),(1088,8929278060856559296542),(1090,8892141388778314014750),(1091,16174882992),(1092,9003105606939157643476),(1093,15772237997),(1094,13577871106269472759856),(1095,3449203),(1096,8486511180284925698087),(1097,12322888959833321889823),(1098,2028404386284037923462673126735878),(1099,136904500240588),(1100,1094506666551582924),(1101,16616688722534411512784511945324773386),(1102,2170465435547780508135207559380998),(1103,120410617389203),(1104,1693423836756598869),(1105,16174653597),(1106,11142315338119445266446),(1108,1121528813870399654),(1109,1121529913650462902),(1110,120406859178123),(1111,129207784136843),(1112,1121526064889823432),(1113,132506923581610),(1114,958525),(1115,129207784546474),(1116,16376537323),(1117,13651108582383788974135),(1118,9150675060877680083144),(1119,1058466323049431179),(1120,3481963),(1121,1933493),(1122,11585073225236054728730),(1123,102264782725178),(1124,8633778846318163615771),(1125,132506453811353),(1126,38689574254271261716135983),(1127,8966176091094701007063),(1128,86871082655759),(1129,11437765008666241982514),(1131,4722888963654916227154),(1132,131951059410991),(1133,1693419987928932447),(1134,123154966773785),(1135,134705476894920),(1136,125359426822348),(1137,136904500322508),(1138,125358554316999),(1139,1914089222441615402),(1140,15369715807),(1141,119856968753176),(1142,1843401),(1143,1933525),(1144,16644980972),(1145,13577380161131920097297),(1146,16376537293),(1147,14362927238),(1148,129207314784410),(1149,118211594494102),(1150,4722789871818260496410),(1151,1008926170479853643),(1152,2028466291749552949036331521163270),(1153,133605361377482),(1154,1099011915513651410),(1155,128657559011532),(1156,131953677172766),(1157,126454441230433),(1158,7674741834561635860620),(1159,1121528813870252208),(1160,8929251076100220174548),(1161,125359426732185),(1162,576512433041326102),(1163,6789108968389319221384),(1164,1504261105521393734),(1165,1657386792527921249),(1166,1035925232752582790),(1167,8892389116999087431892),(1168,129757674569928),(1169,132506923598028),(1170,827014675118119710667733123086),(1171,6789090952341408063623),(1172,4722789869067065245721),(1173,130306826453197),(1175,711649014735487073),(1176,9150620988537844391975),(1177,1666430276136091730),(1179,133605360902291),(1181,134156526633169),(1182,13208413754460270772294),(1183,133605361377434),(1184,119861130453138),(1185,1044962122311319752),(1187,16712098028),(1189,129207314825421),(1190,203417369329699),(1191,132506990485680),(1192,134156526633164),(1193,247615514129584100224161562642),(1194,1396163716932059167),(1195,716158662482223246),(1196,1053967671828775112),(1197,1062978719844090060),(1198,16309387477),(1199,2028456387322249135360833805762570),(1200,12322934004627232448586),(1201,14315123789751940145186),(1202,262474119589653374185372729350),(1203,15101173905),(1204,1008885488952279121),(1205,127000640020519),(1206,1396163716931960863),(1207,13577380161132188532753),(1208,8265078190510791786527),(1209,819754099772031030),(1210,2271889873848535090615370251567138),(1211,16309305557),(1212,133606435250389),(1213,14698496147),(1214,14698102867),(1215,120410617815245),(1216,3367548648892260790728930442054176270729756678),(1217,1044962122311000233),(1218,16175161525),(1219,136355684122836),(1220,7822266262949379375244),(1221,1008893184392421391),(1222,1630361895557619754),(1223,1450157),(1224,11437247068317056942099),(1225,1085497266528559277),(1226,7526978731887322857610),(1227,1950085030084952078),(1228,132506923581613),(1229,1008921229120831632),(1230,67707778714526292569571424),(1231,8966135548799832473746),(1232,1035946125889290374),(1233,503637843795665278203456558679590902759458),(1234,73450582456316567458594962),(1235,747786514375139103323181146126),(1236,1080965627274182828),(1237,1085496717980680366),(1238,1035914781552861214),(1239,8043748777478558138458),(1240,8523413684433464967302),(1241,119856968769626),(1242,810742502202261534),(1243,16644964481),(1244,1094503917571063974),(1245,1094503917638443174),(1246,8892389113697934983342),(1247,129207784300717),(1248,133605830647955),(1249,126454441640038),(1250,1117027412125221016),(1251,10201727073),(1252,8966153565944704819334),(1253,136905507045564),(1254,120410080518283),(1255,134156257697949),(1257,16712040629),(1258,1121528814205984944),(1259,132505111339181),(1260,16174776493),(1261,1085497267871031505),(1262,86871888756766),(1263,411078048925814595148352666896638757109794),(1264,136905036882101),(1265,1896078671618916402),(1267,16712007861),(1268,136905372762337),(1269,134156593750204),(1270,86871887822873),(1271,4722848419712995123226),(1273,16376045725),(1274,9187505489283326247058),(1275,1914089222441812010),(1276,1121523315976298665),(1277,5030631863957386563715866889134251),(1278,70126220951324129169359015),(1279,1121530463808970936),(1280,127008760971369),(1281,125359426314385),(1282,14362001439),(1283,15302664380),(1284,1085496718316142761),(1286,16175161461),(1289,16712097980),(1290,13356465085861937504303),(1291,16175079569),(1294,1396146124410445865),(1296,262474119626695491017844785186),(1297,1121529913650503862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2382441c47d02c1 0x23823a9c41b0ea6 0x58420d84cf0ec6 0x205449548a790c2) (w 0x106420988a7130e 0x58420d84cf11c2 0x106420988bd10c2 0x21840b0841b099e)) (q (w 0x14041c384ea902b 0x195c333893d130e 0x229c3a788db0d2e 0x104c23988490902) (w 0x21840b0841b10f6 0x106445e88150d82 0x58420d84cf0826 0x25fc483438790c2))) (q (q (w 0x133e4cb868a88e7 0x11f21c3c3870c21 0xe1c1ef816108e6 0x1c641c3465790c2) (w 0xe1e30888610cae 0x22f2308c1750d61 0x195e2098865119e 0x2042333c25f0541)) (q (w 0x11bc03a468b862a 0x5cc0bc86b280eb 0x184630886d288df 0x1b0636681790de1) (w 0xe1a38cc13708c1 0x9144b7474f85f2 0x205626885189023 0x11b2424c41d11d5)))) (q (q (q (w 0x220c20983a702f2 0x21240b088e910b2 0x1d4a236c85902c2 0x584432847307be) (w 0xc6a239c46d1106 0x11cc03a47eb8fd6 0x256a239c74f04b2 0xc344b2474f8a16)) (q (w 0x5843a988829093 0x11b443288ce90b3 0xbe403a816108e6 0x216203ac38704b2) (w 0xe1c17c837110ca 0x11bc308407580ea 0x5bc0b386b282c3 0xdc60b887da84b3))) (q (q (w 0x1c921c3c17d0d95 0xdc4397446d82e2 0x11be0b586d286e3 0x1f6a239c17b0ddd) (w 0x23743734387870e 0x178c1184611938e 0x1f1a2f1c0750366 0x27bc3ed446d88da)) (q (w 0x59c23746b380ea 0x216601d80a288df 0x2092430c5950fa5 0x11cc3ed482580ea) (w 0x1c1c0b3872688e7 0x142c4a7487b8dee 0x1c160bb87049107 0x1ef2453c23d0609))))) (q (q (q (q (w 0x27b436a48cf873e 0x235620e846f88de 0x1aea46dc07f0bc5 0x18fa46ec6c90366) (w 0x16ea474c25104a6 0x70c25e45bb8376 0x6cc3c641c38666 0x236c39848eb8fee)) (q (w 0x215a46dc7f70f1a 0x5dc3ee485780ea 0x5c439a47118e22 0x5c438e492d8fc2) (w 0x1d447e49358f06 0x24e6285858691fb 0x14c23e2c4990f89 0x9644ee494589ba))) (q (q (w 0x101603a840484b3 0x112a0afc07502bd 0x1d4223444b80ea 0x11ee03a847a888f) (w 0x102a204c0750811 0x1d4203440b80ea 0x113603a844c880f 0xe4a1c8c0750721)) (q (w 0x1d41c7439380ea 0xe5603a8394871f 0x24a248ac0751229 0x1d4413492980ea) (w 0x163e03a858e904f 0x20da353c0750d4d 0x1d4355483780ea 0x1a6e03a869a8d57)))) (q (q (q (w 0x6a16bc07505ad 0x1d4469401b80ea 0x5b603a816c91a7 0x11aa46bc07511ad) (w 0x1d4492446b80ea 0x179603a85e4924b 0x233231cc0750c71 0x1d422048cd80ea)) (q (w 0x163603a858c8883 0xe122e7c0750b9d 0x1d43b8438580ea 0x1a1603a86848ee3) (w 0x16da351c0750d45 0x1d408645b780ea 0x43617d801a80eb 0x1a34471494980fe))) (q (q (w 0x1fbc3ad49658fde 0x219435c475b92ca 0x259631a84088d73 0x210a4b7c42b0d71) (w 0xbfc00d42a98552 0x1d6c212896e9087 0x25fe17f873292df 0x17924e3c2f70035)) (q (w 0xe4a2f2c35703de 0xe4a4b5c22f12d6 0x78a2bac22f0aea 0x6fe0df84d50566) (w 0x78e417821d121d 0x16a40c982df0609 0x6ac0d881e703da 0x18342f3822f045a)))))) (q (q (q (q (q (w 0x14dc0ef85e093a3 0x25404b82ef122e 0x228c060814d029e 0x274411a823d1002) (w 0x4940b2806f0b1e 0x1d643d987ed014a 0x1e9417e878f0b36 0x1b3c17f877705f2)) (q (w 0x1bcc0bb871302fa 0x27760b8873302f6 0x279604280810c41 0x27b623d88250c95) (w 0x5144f7c1130135 0xa5c2c249f1818e 0x26c12981490bc2 0x262135c0a104d6))) (q (q (w 0x23bc491814902a6 0x9ac08983a904e6 0x54e3f789f10212 0x9cc03389a90141) (w 0x42418282dd02aa 0x26c446858684d7 0x19f41358145028e 0x8f42c788250c1a)) (q (w 0x188401a81531002 0x27744f28165024e 0x166c3f782ff0eee 0x5dc389817d0d9e) (w 0x5c4399817b0de6 0xb84131889a82a7 0xc1415182a505be 0x1fb42c7860d0bee)))) (q (q (q (w 0x32c2cd87590f66 0x39c07686210082 0x5c4399817b0de6 0x1063bb8801047a) (w 0x31e08080c713dd 0x532082c1050135 0xbfc3d28041018e 0x1884031812705f2)) (q (w 0x54c07380ed13ca 0x1c4c36782fd0f1e 0x5dc0be87330de6 0x1063f7817102f6) (w 0x57a063c59313d9 0x16cc41b415380fe 0x12ec3fc426b82be 0x23cc1c981a9094a))) (q (q (w 0x1b3c11f85ef045e 0x53408380a28bc3 0x1fbc501462180d2 0x1782389c0410fbe) (w 0x1db41c984bf063a 0x1aac33e885b0c4e 0x165440085ef104a 0x10bc4898805074a)) (q (w 0x1f7c3f7847d072e 0x1ccc17f87770082 0x178638986cf02de 0x1784379816b12fd) (w 0x8f450b88008bdf 0x1043ef85ef0eee 0x178437981790d9e 0x162616e85888bdf))))) (q (q (q (q (w 0x181c33e83050a4a 0xe9c1fd8599104a 0x285c23e8801072e 0x1b3c02087df0fde) (w 0x17bc2f086f302f2 0x18c093814c8083 0x17be0f7869a8bc3 0x25b22c4c5890be1)) (q (w 0x18ec22646cf8b5e 0x151c31e844c8de7 0x1c4e31183908c7b 0x22c23acc3c711f9) (w 0xe3a1d7c3af0752 0xf1c226476d872e 0x17d62fa85088eef 0x1f723c7c59b0fad))) (q (q (w 0x1e3a3d2c59b0b32 0x67e0d2819f0346 0x27842c182eb0f1d 0x1ece2ca87a6834b) (w 0x6923f7c5951009 0x166c3ec47f989ba 0x20162cd87da9003 0x22364eb82950f1d)) (q (w 0x1f7a44dc59b0f05 0x10ac3d247df8b36 0x16543ff442b936e 0x25fe2ca871a91fb) (w 0x15442d3828f0f6d 0x12ec24381d31426 0x26a64ff84d1096a 0x17b42ffc5ff022d)))) (q (q (q (w 0x2c10282330036 0x11fc25982a910a6 0x1404296825b05a2 0x15442a682dd0b4e) (w 0x27fc4028a13128e 0x8ce2cc87ea840b 0x12ce3e781171191 0xd3c28083410c6d)) (q (w 0xd0624083230b2e 0xc2c309839d0d89 0x1de422683ef08ee 0x1e3c14283f1058e) (w 0x19d412782490c1e 0x7ac0f785090036 0x19a43438919131a 0x197c32c86290c82))) (q (q (w 0x146c43a8571094e 0x125424083570f4a 0x7541e6844c869f 0x142433986770b3a) (w 0x26340c181f303d6 0x197c32c86410cd2 0x9a431e439d86ae 0x7ac2fa4269879a)) (q (w 0xc3c16641eb83e6 0x263433885b5059b 0xc3e1ab826903d6 0x11c444783f30a81) (w 0x170c4c683c30cd6 0x47c08e859d03d6 0xc9c1ce880d061e 0x12541a783070642))))))) (q (q (q (q (q (q (w 0x7ae24087a50a36 0x10fc1bf83f30d11 0xc3e275866b111e 0xb321a7c59b0fa9) (w 0x9a20f9c11f03e6 0xc3c223411d823a 0x1a4c30d83c3089a 0xc840f9811d0b56)) (q (w 0x203425484a7003e 0x16d432d86411016 0x13ac338866b0cde 0x12fc2bd84dd03d6) (w 0xdac28985350a62 0x12041a085f9112e 0x21d42b8819f0f4a 0x225a00fc357069e))) (q (q (w 0x158c4bb888911ea 0x21d442a801f0fbe 0x15fa00fc19f0f4a 0x1bf405e82a90696) (w 0x4762b185eb0a9a 0xd9a0f5c68d12b1 0x7ac1888313083e 0x2014245801f023a)) (q (w 0x20040cf87a510ea 0x1a34491401f857e 0x67c3d28875003e 0x25142bd81a4803f) (w 0x1e9443a850b108e 0x14c42bd87f8823b 0x1f9a0d2c7a510ea 0x21542cb87df0ac6)))) (q (q (q (w 0x16120f9c5f910ea 0x15fc134c1d9111a 0xd9a166c7a510ea 0x221c1a582cd0ac6) (w 0x225c0f981eb0626 0x122c0d285010a26 0x7c429811d100a 0x67c3d288751002)) (q (w 0x158c134887c803f 0x144c44b8519090e 0x1344487882f108e 0x67c3d28875003e) (w 0x1cc2cd86c4803f 0x69617e81fa823b 0xe4440088450c55 0x20142438357096e))) (q (q (w 0x115c169885509fa 0x8643c782d503a2 0x251c11a83970b0e 0x1e94297852d13a6) (w 0x7c1a2899b10ea 0x150a0f5c1a51136 0x13f423f81e5099e 0x21542f288051032)) (q (w 0x155c179830110be 0x9942c385810432 0x69444d81eb10a6 0x8941a283971336) (w 0x251c3ef89d3046a 0x7c43a87a50a5a 0x94c128878e834b 0x21d429689d3034a))))) (q (q (q (q (w 0x21d20d2c01f0f4a 0x7ae0cf87a5075e 0x7cc134c8151001 0x189433484eb08fe) (w 0xe5c42a83570722 0x14041d48923100a 0x21d4089841503d6 0x241c00f87a5033e)) (q (w 0x44c1d483f51246 0x7ae0cf801f0f4a 0xdec2c0857b0a65 0x21d40d281eb076a) (w 0x69600f83450f4a 0x17e4280859704d1 0x241c42a8805082a 0x15343ef83a91246))) (q (q (w 0x7c08983f507f6 0x23bc43a819f0f4a 0x1e940cf801f0226 0x122c10289a883d7) (w 0x248c48381eb090e 0xea41fd841507ea 0x694037811d0226 0x67c00f87a510ea)) (q (w 0xcd40158204823b 0x121c24589071352 0xfec20a83f51246 0x21d408983a903d6) (w 0x1e9400f8345033e 0x9344e9878e833f 0x6963d288750492 0x694299857b11e9)))) (q (q (q (w 0x6c0cf83b506f6 0x1e9400f8345023a 0x238c47e401f90ea 0x1d6c3f7411d803e) (w 0x165447187fa833f 0x276c00f41a5803e 0x230c4bf41eb8d52 0x81643288e283e7)) (q (w 0x7ac124824d03e6 0x238a0f5c01f074a 0x7c1d281eb093a 0x14ec243851883e7) (w 0xbcc00589948493 0xbdc149827b0172 0x1fbc2a8858505f6 0x14a428a83b10492))) (q (q (w 0xfd41fe83fb11c2 0x127428581f30c5e 0x92600f83a503d6 0x7c24e89770c5d) (w 0x7ac28582490916 0x67c2cb887084d3 0x218412481a504d2 0x18bc47083f5120e)) (q (w 0x1404285811d03e6 0x7c1d281eb093a 0x165c28c81a483d7 0x47443885010a52) (w 0x23c400f83a51246 0x248c243890710c2 0xe9418c8413084a 0x7a0cfc01f033e)))))) (q (q (q (q (q (w 0xfd40cf41a58756 0x1eca0cfc865034a 0x11fc16884eb0bfe 0xd5c2a8825b12ee) (w 0x1614280886105ba 0xfd44ae811d120e 0x25bc317892307f6 0x6c432819f0a76)) (q (w 0x11f400f83a503d6 0xe9c23e411d803e 0x10bc2cc86c1033f 0x26dc2128233062e) (w 0x7e08e801f0856 0x2360b282ff0119 0x269c3cf85cf0ef5 0x6961e3840a823b))) (q (q (w 0x7ae27b837512b5 0x1aaa0f9c1f50b01 0x18d420541f58cfe 0x57c20183948467) (w 0x151435342498c52 0x57c1c4840a84d3 0xbe43914293889a 0x1aaa166ca05013a)) (q (w 0x3cc42842d191ce 0x7c41b40398072 0x15f414b82bc85ab 0xbde26a8536852f) (w 0xc3e03483a90145 0x952189c0c10299 0x1aaa18bc19d0342 0x2f413f43199182)))) (q (q (q (w 0xc8628085f0817b 0x25d21a0c56d0b09 0x2094418434b839e 0xd9e3148836869f) (w 0xd3e00f84bf069d 0x1d7a168c35705a1 0xd9c1a3436b878e 0xc8c4b28836868f)) (q (w 0x12140da84ac86ff 0xe7620c86568713 0x13c21d4c01f0d4d 0x99434d43198632) (w 0xc3427587ae8763 0xbfc4d543b58612 0x161c10984f88787 0xfc63898524879b))) (q (q (w 0x149a1bcc37506f1 0x10b445e441f847a 0x15ac4724425884e 0x1fc1ca442b8afe) (w 0x1cc447986b4885b 0x1b9c0b58726887f 0x25f420344718f7e 0x12764b388e288ef)) (q (w 0x13f20d2c3230349 0x1fc39644cf86be 0xe844b487dc89bb 0x14a604c81fa8743) (w 0x1cb444088070751 0x19401f452d8e66 0xeac21a403f800a 0x27fc48783fb110e))))) (q (q (q (q (w 0x35420440658d52 0x14be4348856886b 0x14da2a2c3bd0809 0xf5422a456b849e) (w 0x1516191854487ab 0x11f41fd87531221 0x15f603886d08af7 0xf6e2b383db0aa1)) (q (w 0x22622cac5630a99 0x94c0df4597862a 0x1d62c98074837f 0x138201fc19b007d) (w 0x124c1a5419b8936 0x109621784248697 0x85a24dc5130b0d 0x15c403a42178616))) (q (q (w 0x13862c886a280eb 0x6a1cec41b0739 0xccc0c7459190ee 0x21b449f8411026a) (w 0xccc410459387be 0x23c41bb84568b33 0x446088870686ef 0xe941fa8923120d)) (q (w 0x17d623e88650c5e 0x17e6226810b02a1 0x1e5a2ffc0730d99 0xdd41b1460f86ae) (w 0x189646387988c37 0x7ac29a877f0a61 0x1d7a315c8b70a1a 0x9e42aa46378236)))) (q (q (q (w 0x15409f427987c6 0x18f602c836880ab 0x1d3a32bc15110f5 0x8844a3462b8c56) (w 0x3ac05f46599426 0x19ae19184048cbf 0x1cb2337c4190335 0x13f2338c78901be)) (q (w 0x233c23d4207840e 0x1c1c0ba86c48cef 0x126c18d45a38b46 0x91c12589b48937) (w 0x1a36176846e8d13 0x1a52349c1331095 0x238234ac087006a 0x23b446f46a392ce))) (q (q (w 0x218c31185268d53 0x8fc1c246238982 0xd5c1c8423f80e6 0x9262d982488d83) (w 0x1aea362c1ef0ee1 0x5bc36146fd82de 0x1cce1268a088e27 0x1bca192c3250811)) (q (w 0xd5c1d482d50492 0x8f4292424980fe 0x86c04d82568de7 0x1b4450187e084af) (w 0x5cc0ba81770dea 0x5f4368474f8fe6 0x1c4e4475b8fc2 0x7b403c85e28ebf)))))))) (q (q (q (q (q (q (q (w 0x1dfe06d89908ef3 0x27021e6c5110799 0x5dc373478f8912 0x5cc38346d38da6) (w 0x1e7a3d2c6d302f6 0x20d23d9c7a10902 0x18a41ca47df83de 0x1fae00f83668fcf)) (q (w 0x14ba3f7c3df004d 0x74443c452f803e 0x1e523f9c8a913aa 0x5bc39847f98982) (w 0x1bf438e48018d9a 0x1ac436388ca8dfb 0xe2a363c16b02de 0x3b40b2438b92f2))) (q (q (w 0xa640a84805810a 0x32600580630192 0x1ee20fac1f50a4d 0x12443e487ed0f3a) (w 0x1c4c3924527892e 0x1c94167872e8e27 0x5ac39a479d8e5a 0x18d420347b98dea)) (q (w 0xabe157860a8f93 0x21ea385c1670e15 0x1c2c39547ed91aa 0x4d409c89a48e17) (w 0x59209cc93f0b26 0x22a22c9c1270102 0x12da395c1890932 0x26343a8480793fa)))) (q (q (q (w 0xe3a405c183030e 0x364149480d887a 0xcf429b42938792 0x7740e884ba8793) (w 0x77608d815e83a3 0x184c13083c50a8d 0xe3433986750b3a 0x8340e7851f0a12)) (q (w 0x163419d80470032 0x163c2f386830462 0x1a9c34386ab1056 0x66240831906de) (w 0x1bb420d84e10de9 0xeac286866e808f 0x238420d80470de2 0x11f2023c4130dd6))) (q (q (w 0xe7424481cf83d6 0x11c20988bd0a1e 0x106437588e10836 0x155c3468584808f) (w 0x1bd417c801f104e 0xf7c32241eb8836 0x24fc1bb42618aae 0x98402043778836)) (q (w 0xbec36e8265104e 0x1bd431c86c50036 0x1ac2130c58f0b6a 0x144c35186f11022) (w 0x98416e85870a02 0x238420d88250cfa 0x11c0f586df0dde 0x7c37583770216))))) (q (q (q (q (w 0xb74048830483d7 0xe9c13983910d62 0x1834313847d072e 0xd5c209858f0d56) (w 0x11c37781eb0dca 0x1bc2023c01f0dd6 0xd9c48c409189c2 0x98600f882483d7)) (q (w 0x28521b3c63b0751 0x26e402043778a02 0x1bc41cf841e873b 0x12fc2e086f509a2) (w 0x1a5c37683c58976 0x1066412837f0cfa 0x112a1e2c59b0789 0x170a20fc38f08f2))) (q (q (w 0x11ea22dc45b08ba 0xe241a9445d901a 0x1744057839506ae 0xe6c1cc84790b86) (w 0x1904326882b08ba 0xefc1e382d50d56 0xbfc3df40af8646 0x18a405743538dce)) (q (w 0x1b5c1a986db05aa 0x1b9c2cd86e90dc2 0x267c2248040815f 0x117423f839b08f2) (w 0x10440d9831d095a 0xbe40b286dd0216 0x1c07d808505fa 0xd4e1de86e90dae)))) (q (q (q (w 0x32c1c4c1b30549 0xef417e89a10dba 0x1efc2c785f70942 0x1b8c1a986e70b36) (w 0x19343208629015e 0x1efc355882b05aa 0x2be373859b0c22 0x8d437786790ced)) (q (w 0x8bc1ab843d072e 0x6d419383950726 0x19342f380af00fa 0x166c16a858f0c52) (w 0xbfc36d40af8dce 0x2be37387bf015e 0x3220dac0c90bc1 0x32609385e107fa))) (q (q (w 0x1b9c3df86110da6 0xc0c2228638864f 0x163c31489d1072a 0x3421a9c26505aa) (w 0xd441ab86ef0912 0xe6616a8629072a 0x59403783530082 0xccc36c80a5024a)) (q (w 0xc9c1a48411063a 0xbf431286db0dba 0x1b8436b82f905fe 0x1efc369859b0dd2) (w 0x2bc37683bd0dce 0x3f607e8592864f 0x1f403c876708b9 0x10437486d70732)))))) (q (q (q (q (q (w 0x18a4412864b078e 0xd4e36d859b106e 0x100c1e281a90549 0xbfc36d8353063a) (w 0x17dc05786ed05f2 0x209434b867d0b1e 0x3f42cd86e30dba 0x1b9c3df86d3064e)) (q (w 0xc0c3b840af8c22 0x1e40f6811f13a2 0x111c1c1847a864f 0x7418f859d08b6) (w 0x18d43208407080a 0x209441b83270c96 0x1b02193c59b0b1e 0x24e437784e308f2))) (q (q (w 0x163c4e8823d0de2 0x166c37486e10dae 0xe0e509804086a7 0x1bc41b862906a5) (w 0x294193816302ca 0x1ba437086d70db2 0x1b8a0b1c7bf0b36 0xd24017802d0832)) (q (w 0x58c04281650196 0x1b6c17e86dd0b36 0x542016c7bf05fe 0x1bc2016c02d00c6) (w 0x1b6c280850b0be2 0xd5c37782ff0b0e 0x20dc33e8641089a 0x42c3df859b104a)))) (q (q (q (w 0x1834453402d805a 0x2482017c59b0b1e 0x13b43774163929e 0x21cc0b185010a16) (w 0x1bac01786f104a6 0xb742cd86ab1182 0x1b6c17882ef10de 0x189401687bf05fe)) (q (w 0x1b4c17e80af05f2 0xb630886e70f7e 0x102017c0691219 0xf1437640af9156) (w 0x2dc205831d0646 0x18d422a80cb077a 0x209441b867d0d2e 0x4a417f86db0b36))) (q (q (w 0x19842d840b78f7e 0x24dc020416384ca 0x2744181816306a7 0x1bc04286d9014a) (w 0x2dc2fb85b502ca 0x1ba437086d70b1e 0x4a417f86db0b36 0x18943df82fd0dba)) (q (w 0x3f401686e505f2 0x1efc36982fd0dc6 0x1b6205bc6110dce 0x11540b283e1010a) (w 0xf540da40fd8692 0x1b9409480b701fa 0x18443df86d3005a 0x3543c640b78dce))))) (q (q (q (q (w 0x155402040fd8de2 0xe6e1d585348733 0x1021dfc8950591 0x1fc0ee43c5909a) (w 0x106c19882cc83bb 0xdfe00f837e87ab 0x10211fc3a3047d 0x1c2c50144198ebe)) (q (w 0x13242db425984b2 0x7c182443d803e 0x96612c846e860b 0x5c4344444590f6) (w 0x11e60b786c88893 0x7d223dc01f114d 0x8644c441f5803e 0x5ac358421b8436))) (q (q (w 0x5bc36a45098d6a 0x1132284c50902f2 0xa4a08cc11906b2 0x254c1c84115822a) (w 0xd6603988dc8527 0xa021efc3df0081 0x9d402042818a76 0x15562b2804084eb)) (q (w 0x1022b2c5690081 0x1534020454f8a9e 0x15462a880408a9b 0x1022a9c5530081) (w 0x14ec2b744898912 0x15be41e80408ad3 0x102243c53b090d 0x1524020454b8a96)))) (q (q (q (w 0x9fe29d827e8a93 0x1022b1c5630081 0x7c2bb45678ace 0x15e600f85788aef) (w 0x1022b9c01f0ae5 0x14ec1f443d787ae 0xf8e1f1804087d3 0x148a292c01f0a49)) (q (w 0x14ec1414523803e 0x9f629d827c8507 0x12321a1c53b0685 0x14ec24f448d8a76) (w 0x166e00f88a0893f 0x102309c01f1229 0x7c4944645928e 0x19864ae80408c9b))) (q (q (w 0x261a2cbc5970081 0x7c413466f8a76 0x163e00f858e8ce7 0x1aaa33ac01f10ad) (w 0x7c2714677803e 0x1a6e00f869a89c7 0x1332316c62d0081 0x14ec30a44cd8a76)) (q (w 0x82e00f820a8c2b 0x1d8a353c53b11e1 0x1abc02046ab8a76 0x1ac64d280408d5f) (w 0x235a0b6c01f02d9 0xa3402046b5803e 0x17ae2f58040851b 0x1020c8c01f0321))))))) (q (q (q (q (q (q (w 0x21f402046d39396 0x18e600f86388daf 0x20ea36cc93f0081 0x14ec08746db803e) (w 0x1b8e00f88cc821f 0x1021f3c3e70081 0x1dd402046e79446 0x110600f84408dd3)) (q (w 0x17f22c6c01f0b19 0x7c2e745fd803e 0x1bae00f87708b9f 0x20a22efc01f0bbd) (w 0x7c34246f5803e 0x1c2e48280408d0b 0x1022dbc01f0b6d 0x14ec3ab427784ee))) (q (q (w 0x1d4e29d87528eaf 0x178a3afc9c10081 0x1a2c02045e3803e 0x1d8e48180408d17) (w 0x1d623b3c01f11b5 0x1edc0204759803e 0x1dd600f89d08ee3 0x10208ec01f0239)) (q (w 0x1ae402045958b2a 0xec600f83b08d73 0xfc23dbc9bb0081 0x7c18c43f1803e) (w 0xb4600f82d08633 0x9aa1a3c01f068d 0x7c21f426b803e 0xfae29d83ea887f)))) (q (q (q (w 0x10922bdc53b0af5 0x14ec29644258a76 0x9a600f82688a5b 0x1021edc3db0081) (w 0x1f1402046598cb2 0x7f60fe80408f7f 0x2042311c01f0c45 0x7c2f747c5803e)) (q (w 0x9e613c80408bdf 0x1023bcc01f0ef1 0x197402046178c2e 0x1b1600f86c48cbb) (w 0x10209cc1390081 0xe2c020478f8f1e 0x1ace00f86b28717 0x1bca293c53b0a4d))) (q (q (w 0x14ec05e46f3803e 0x14ee3f78040817b 0x62020c0a70081 0x7c0f54019803e) (w 0x7e00f845c814f 0x10e4206834d0065 0x12044c641eb867e 0x92c123800c867f)) (q (w 0x19dc24089f6848f 0x1e840b6879e8497 0x2c409f8150881b 0x10e626086828163) (w 0x5e43e3849d0d85 0x117637287cb1366 0x1e843cf87950ef5 0x145e28b89ce8d87))))) (q (q (q (q (w 0x184a016c17b0059 0x9942f747cb84ca 0x1fbe2ab86728bdf 0x1ec0af480d8aa2) (w 0x20460bb86fe80f7 0x1aea40cc3111039 0x5d436e881d9406 0x1f120b9c78702e6)) (q (w 0x1aac353878d0a02 0x10bc4898a030d76 0x2086130867d0f0e 0x1bfc40881730f05) (w 0x11441fa84cc82e7 0x1b740b5871c899b 0x2044217810e9023 0x4a442548118f0e))) (q (q (w 0x13c04b806c904b 0x5340a78165043e 0x42c480877680db 0x7406580cf00da) (w 0x18d43208405080e 0xff416682d5078e 0x1e1418a83ed0826 0x20943c086dd0e76)) (q (w 0x5cc23e87871042 0x14bc198401d9022 0x1aec0bc86dc80db 0x1e1c410801d033e) (w 0x33e083809a803b 0x5dc0ba881d0f05 0x18c07741078f0e 0x1e220b9c1650136)))) (q (q (q (w 0x280c49a43ed89c2 0xc4c39e43fd8f0e 0x25c04080850ede 0x104c08181648827) (w 0x40c0a382728207 0x76408441038f0e 0xbbc17880ef12e6 0x26408181550bc2)) (q (w 0x52413941038826 0x40c03180ef02ca 0xa5a081c7870826 0x3bc084858503b2) (w 0x5cc03181450292 0x5ce08180a10136 0x1e241cf823d0c45 0x1e4416684bb0f1a))) (q (q (w 0x1a440f88f70a6e 0x76415d81d303be 0x30448b8973029a 0x1dbc39e86030c66) (w 0x204042876101de 0x40c0b9806f0112 0x2263c38a030f06 0x1dbc301863312e5)) (q (w 0xff404480350076 0x22408386fe8113 0x1e3438583ec8113 0x743c883f50b2e) (w 0x12740cf8a170d52 0x1e1c0bd878312ce 0x1bf4044c0890dba 0x1d84039892481df)))))) (q (q (q (q (q (w 0x18a43c482ff0c5a 0x1e040fa82d50982 0x1e4442f837b048a 0x203c00e89130f1a) (w 0x232c2178427072e 0x5e43c186dd08fa 0x1aec3c380ef02fa 0x5d437f401d8112)) (q (w 0x7604486bb003a 0x22618282610c0d 0xa5415e40ef846a 0x41e2f3858e8207) (w 0x15320b9c25b0aa1 0xdec2c34175877a 0x916176847d033f 0xeac08988a30b45))) (q (q (w 0x19842c381a313ae 0x17d43cc42738a2a 0xc1214bc70102ee 0x17dc306801b02c6) (w 0xbfc16c42bb8b6a 0x1a1410c882d02b2 0x163c2fb89d905ba 0xb742c782bb04e6)) (q (w 0xbac14b827313b2 0x1c52139c9d905e2 0x127c35642978e9e 0x19841cd42bb8342) (w 0x44a15ec5150346 0xaf42d189930cc2 0xaec4ec82f10432 0x1e6215dc5150346)))) (q (q (q (w 0x12ca15ec70102ee 0x99434289bd0dc6 0x16d415e8659091a 0x9cc17f801b0b1e) (w 0xbac17885a705ba 0xbc44f4887b0576 0x14542c382bb0346 0x1e9c3ef87fa8347)) (q (w 0x25b42d8871e84e7 0xb6611c84428577 0x1f1a175c2e30d09 0x19c05141118222) (w 0xbf400e425184a2 0xeae07c899c8737 0x58e3ba830302c5 0x1c321f6c1b1054d))) (q (q (w 0x1b621fec7d902ee 0x5ca209c6b10ebe 0x142c32241738aae 0xf041f986b4884f) (w 0x9f6147827c8783 0x1d2a221c88f0ce9 0x151a259c01102fa 0x4dc3a045158d02)) (q (w 0x130437a4135826a 0x16322a6c1b30646 0x219450145a78352 0x188e497874a8bc3) (w 0x1a06391852f080d 0x278a119c23305a9 0x1d04240867504ca 0x153c4d8867b0c3a))))) (q (q (q (q (w 0x18760c7873d05f2 0x225a351c8650d45 0xd644cb46a990ca 0xc6a1acc58d0b1e) (w 0x219440f431b90ca 0x1aee432884a8d63 0x244a36ec86511c1 0x219400746fd90ca)) (q (w 0x36432800c801f 0x22c2004c8650011 0x219449146ff90ca 0x1c2e43287368e03) (w 0x18ba386c865123d 0x2194069462f90ca 0x1abe43286ae81a7 0xe9a0e5c8650395))) (q (q (w 0x21944fa43a790ca 0x43e432810e8e6f 0x1d4a2dfc8650b7d 0x21941d7473b90ca) (w 0x44e4328112875f 0x281a39ec8650ee1 0x2194465474f90ca 0x1d7e43287688ea7)) (q (w 0x10aa0c4c8650311 0x21942bd442b90ca 0x109643284248af7 0x126a3b0c8650f7d) (w 0x2194349449b90ca 0x1276432849c8d27 0xe2a315c8650c55 0x2194395438b90ca)))) (q (q (q (w 0x1da643289e88e57 0x2092123c865048d 0xc54317476f90ca 0x1e0606a82a48ee3) (w 0x96c20383bd0789 0x35416a86130c6a 0xa4e14983928f07 0x129425f84bb0e59)) (q (w 0x10d42db81a9063a 0x163c2fb86d50f02 0x10d639182d50c6a 0xc2400d81ef0631) (w 0xed2252c793061a 0x18a4334838f08be 0xc2418382d50752 0x1c43f343b589ca))) (q (q (w 0xc1c17f872105aa 0xed412786bf0612 0x117e17c8720876b 0xb542528629085a) (w 0xed400d8309060e 0x285c0b486be876b 0x22ea0b4c7530dc2 0x1eaa185c30b061a)) (q (w 0x10b20b4c16902e2 0x1d9418483070fd6 0x117e0b4845e885b 0x117c24481a300bd) (w 0x1c841da87af05fe 0x14341c5445f82d2 0xed61da87af08be 0xc2e1da84430615))))))))) (q (q (q (q (q (q (q (q (w 0x1c8418582f90f25 0x15ac35f416982d2 0xe541c78071072e 0xc2418386770c4e) (w 0x1c625f82ff0e42 0x129c185c82b0ced 0x1eb4186830700e2 0xc2c256407182d2)) (q (w 0x1d940d98307061a 0x1c60b487ad00e2 0xe3c1cb847d0f55 0xc1c33b86271012) (w 0x1c603887b10612 0x5a603882fd0ef9 0xc1e2b188f50d51 0x5a439082fb0859))) (q (q (w 0xeda038c0710efa 0x1784122847d0ea6 0x143c1c5416991da 0x14d20e7c489039e) (w 0x140416842458226 0x115c4bd813a85a3 0xc2635185088277 0x8e41c6430d88e2)) (q (w 0xe2a106c20d047a 0x26f21c6c4890cda 0x1abc285858705a6 0xe7445b81c5015e) (w 0xccc0e1865d0716 0x6ec2df41c38912 0x12c442389fb00be 0xc444cc89fa8377)))) (q (q (q (w 0x7840ef8108873b 0x6ec3db839d0b7e 0xe6420882750166 0x20641f1827904ee) (w 0xdd41af86450316 0xc4445b850f0c5a 0x12241c6838b039e 0x1e42ce41bb8386)) (q (w 0x18aa0e1c07100fa 0x1c44af41e1930a 0x9de0b8873084eb 0x1ff4083c1071071) (w 0x18541ee831a84f3 0x58c00d439988aa 0x1c40b282ff00de 0xe7617f89b082c7))) (q (q (w 0x1e0207cc0f90375 0xf8c32f43b58366 0x10b6038889c87bb 0x16a2001c0710005) (w 0x1c42d5445f80e2 0x11960388464894b 0x170a258c0710c31 0x1c42ce453580e2)) (q (w 0x167603885a08ad7 0x26020c8c0710321 0x1c444a45a180e2 0x141e03885068b53) (w 0x752091c0710245 0x1c409041d580e2 0x16ae03887748243 0x62193c071064d))))) (q (q (q (q (w 0x1c41df401980e2 0x1c6038845a877f 0x6c47587730b1d 0x5cc309445b8f1a) (w 0x11d401641738ce6 0x86e0d0821a805b 0x7ea2e1c2c50459 0x99c15346198d8e)) (q (w 0x18b601a83788c57 0x1a0a2aec23b0ab9 0x14fc3e4465d8616 0x354339861305aa) (w 0x15dc29f82a28cbf 0x19ac2ab81748a7f 0x12416541759046 0x178437846838592))) (q (q (w 0x20040b8816b0fba 0x15ac2d246af8e62 0x1b1e07389568d7f 0x552370c1710e3d) (w 0x92a033c06705e2 0x1f9c16a40198032 0x7fc1b0424b8646 0xd8612982f683ff)) (q (w 0x1bac0f381ed0b51 0xb2e2c785b50596 0x19e0608067001d 0x1f6a378c0f5124d) (w 0x28842a147218d8a 0x22442c64765943a 0x1dd61ae84568ee7 0x41e3ed81070f31)))) (q (q (q (w 0xa2c10485d30655 0x16dc33980890676 0x8bc11681810356 0x1a5c2f383930bfa) (w 0xb54130858f0c52 0xcae03780130b9e 0x8e418182cb0d79 0x143408e423b8476)) (q (w 0xe5c1d084bb0a62 0x8ec2db832b097e 0xac014806f0026 0x1a5c2fe858f0bce) (w 0xcae3ad801d04c2 0x16dc16284bf0f85 0x1bc2e7822d0112 0x163c2f3802b0052))) (q (q (w 0x16dc25f883e858b 0xcac162823511b2 0x107400e875b0802 0x108c17e82f90d62) (w 0xb1617f801b010a 0x9ea195c3eb0821 0x1d6a13dc2a90c16 0x222154c5570ce6)) (q (w 0x8ec19dc673116a 0x1d6c13086970bfa 0xbfc00d80130846 0x42c17c82fd003a) (w 0x8ee07d82c502ca 0x15dc1c9c37b1065 0x1fec1fe80690136 0x3921d0c2610d2e)))))) (q (q (q (q (q (w 0xa9405480030b7a 0x6c0d9840111a6 0x173c41a8183008a 0x742c785f70bce) (w 0xdf404c43eb8036 0xfac1d0437d8142 0x1ac41be82350026 0xbfc07f81570846)) (q (w 0x107411d803505fa 0x132c2d043a1858a 0xa9404482870152 0x17f415085b70f76) (w 0x17dc0c186630226 0x163404d86970bce 0x4f403482610b1e 0x1c00281390376))) (q (q (w 0x59417f801b0026 0xbf400e8423082e 0x8d419980330352 0x107411d803506fa) (w 0xb1417c83a10d62 0x22d4134403381f6 0x4a415e82650d0a 0x10441de80330656)) (q (w 0x42c20e83a10666 0xbf40b2801d05f2 0xce07d8007058a 0x1e9409cc73b08f9) (w 0x1b4211dc1650252 0x106c25f85b702f2 0xa430884bb008e 0xcc11d8287810a)))) (q (q (q (w 0x1c07d83330656 0xdec2a485808477 0x1b74385847d0b32 0x8ec19984110836) (w 0xd9c22642c581f6 0x11cc0bd87c711fe 0x42c1628367816e 0xf7c0dd83bd0066)) (q (w 0x8ec07d83330822 0x8ec14381648477 0x8ee199803301f6 0x8b40f2827108f9) (w 0x163c2f3870b11b2 0xa1e30886dd00de 0x6c03782fd0239 0x1c2c46c82f90116))) (q (q (w 0x6c143858f0bce 0xcc04286110116 0x4e4308408b8476 0x18942f784728273) (w 0xa1c3518138850f 0xbe417e801d0066 0xbfc00d81650216 0x11f209cc0fb0116)) (q (w 0x58400281290d4a 0x3440b280330c22 0x8ec24680050272 0x3ec04582f905fe) (w 0x1a94017836482c3 0x1a8c3d281290656 0xbe409c80d102c2 0x1234045816505fe))))) (q (q (q (q (w 0xcc07d8007000a 0x113422e402f8476 0x210420881eb077a 0xc540348379121a) (w 0xd4435283650622 0xb54320810b000a 0x1a8c01987a50252 0x22e07d808502ca)) (q (w 0x14ac245828d0afd 0x2412a85550a1a 0x27c1c080370436 0xde03488190136) (w 0x7ac1a686650391 0x1c01b87370636 0x4a417f82fd0476 0x59401986a30f4a))) (q (q (w 0x10441fa808b010a 0x262201bc0fb005e 0x13f410082130342 0xecc034837b06ce) (w 0xfd401b8113068a 0xbfc0028411077a 0x1a8c3d281290216 0x2140b2803305f2)) (q (w 0x11ca01bc08b01f6 0x262427e82dd0d8a 0xdf410d83170402 0xecc18a806906f6) (w 0x4e631287a50036 0x89c3f180cd0b55 0x234c30981830452 0x154412d869b0542)))) (q (q (q (w 0x17dc00d83d707f6 0x44c09c40cd8b1e 0x33418d80690136 0x22c01b8025065e) (w 0x42c05b87a50c4a 0xbe40b2801d0d46 0x1404282fd05fe 0xbc11d803301f6)) (q (w 0xa8416086bc804b 0xbe1148179060a 0xbc117817911b9 0x984303801d06b2) (w 0xbf42c785f70bce 0x236402382f90476 0xcc308870b0036 0x1ac2012c2ff004a))) (q (q (w 0x11f423881fb0c5a 0xbe29d80250ec6 0x140429283bb0d6d 0x9c25d844f0702) (w 0x22019c02b0052 0x344129811d055e 0x12ec019848d0d5e 0xac01480f5000a)) (q (w 0xe0410e82610cfa 0x163c2f38027089e 0x4cc0178423125a 0x1bc11a80870036) (w 0x1ac403480a30136 0x7ec238803510f6 0x1a7a017c02508fa 0x113c1c0802f0a56))))))) (q (q (q (q (q (q (w 0x26c0518423004e 0xd443d86b100d2 0x9423e81fb08e2 0x94176887a805f) (w 0xd4427a82768067 0x23e43148457020e 0x24129803305aa 0x5340a880c50432)) (q (w 0x21c11a801b005e 0x1a404d80a300de 0x7ec01a887b0d62 0xbe012847d08e2) (w 0x5440ec82190011 0x242c3ec40338146 0x1bc40818154806f 0x94c00480c5055e))) (q (q (w 0x28c21180f504a2 0x21ec3588069006a 0x11e012841d03f6 0xdc408386e30dc1) (w 0x80412d854b116e 0xcc16e8219055a 0x1417a813f0162 0x8d4014806f000e)) (q (w 0x21c05183170036 0x7ec43d80690136 0x21603785ce8067 0xffc045c6e10f31) (w 0x163c2a485e71072 0xdc0dd84b906e2 0x1a7c019801d010a 0xbc0138757008e)))) (q (q (q (w 0xa4037842301ea 0x6c05182350056 0x1a401a809b010e 0x10740fd887b0d62) (w 0x9e012830d004a 0xc22015c41d03f5 0x24b2017c41d004a 0x21ac358403389c2)) (q (w 0x94017802708e2 0x7041a784b8808f 0xbc2388423125a 0xccc2088549004a) (w 0xbc4004846b006e 0x11c2ab829b0ad2 0x108c49680f510f6 0x11c420b81130d5e))) (q (q (w 0x94013802f03f6 0x11c401386b1033e 0x114a012c025005e 0x188a013c3e1025a) (w 0x21ec0128027139a 0x21ec1f0889e805f 0x188c1ae86b0808f 0xbc2388025008e)) (q (w 0xbc184841d005f 0x741758412805f 0xbf409a818f0c92 0x115408581370252) (w 0x72023c6a1004a 0xbf409a864905d6 0x9408581370252 0x1aec02383df0d42))))) (q (q (q (q (w 0x1ac430f861c808f 0xe5427a831d0c62 0x155c39c82fd031e 0xef416a82690c52) (w 0xbfc0b2845500de 0xa0c05b834904ca 0xbf40bd8413003a 0x943a5818f0e82)) (q (w 0x21601780470d42 0x21e07888ad02c9 0x18442c980cb0f95 0x189417e801d0db2) (w 0xbc0238085010e 0x2040d6874a810b 0x1e942d180f102ca 0x11c3508025010a))) (q (q (w 0x6b42cf4085805e 0x11c04281370252 0xbe012802f0d42 0xd5c023c1770e1d) (w 0x1c52042c705072a 0x39400e817702e6 0x1f403c80030b7a 0x2943c7880b010a)) (q (w 0x18a418e87050176 0x21e33b88c105aa 0x155c2b482850ec9 0xb7414b85850bfa) (w 0x17bc342818303ce 0x223c04383b104ca 0x163c33a86970bee 0x10044d084a104c2)))) (q (q (q (w 0x3fc15e802f004a 0x1e9420b801d0216 0xbf421180bb0822 0x3c417f801b02ae) (w 0x21e017813d0f4a 0x42c20c878f0e41 0x2c4342839a8163 0x4f4043870705c6)) (q (w 0x6c15e802f0216 0x21e3d280f105fe 0x1a143ed81bb0831 0x1c1c08882e30d8a) (w 0xbfc00d80250e96 0x212058c7a501e2 0x106420880f9063a 0x1c240b1408587c6))) (q (q (w 0x16d42fb81770df2 0xb542c78629010a 0x1bc05881ad014a 0x21c17e8165003a) (w 0x3c415e802f004a 0x144c0ed40858f4a 0xc6c1c08223010f 0x11a01ec09b007a)) (q (w 0x13f42c382dd0d8a 0xf41a2831b06f6 0xbfc00d82bd082e 0x16c028805d0216) (w 0x168c042808102ca 0x1c82023c7a501e2 0xd1418d837b09fa 0x42c17f801b007a)))))) (q (q (q (q (q (w 0x59402d805100ba 0x3c42d180850102 0x11c38382e30f4a 0xf63d28417057a) (w 0x11e1d589570e95 0x1462c980f10191 0x53c05f827d01f1 0x4941ec80c3066e)) (q (w 0x1441d5874b008e 0x11e01e82fd004a 0x1841018211007d 0x164c040806301e2) (w 0x96c371403f824e 0x30c0a780bf05ba 0xeac3a5812507b2 0x11c3ed8363007e))) (q (q (w 0x943cc82ff0036 0xfe18a803d005e 0x11e078802d135d 0x105c028c02d1365) (w 0x6d201fc03f005e 0x3c4023805b824e 0x1760178050808f 0x1942042c1250625)) (q (w 0x1a143b0854f0fde 0x5340aa810b05ba 0x1d040c782fd003a 0x7bc16840b1804a) (w 0x22dc1b4867b0702 0x1d1c0c7818b0e82 0x164c0178025010a 0x2fe17f801b00d2)))) (q (q (q (w 0x163c2fb85b502c5 0x1b8c3a887e50187 0x2fc02e40c984ca 0xf4017803f008e) (w 0x1d04042862480bb 0x5940a38586817f 0x6c11e85e500de 0x13ec058840f05fe)) (q (w 0x6340cb81950c62 0x1d1c0c7818b0332 0x2c62c9802f004a 0x2fc058808500a1) (w 0xe5c1ba811306f6 0x164c012806900ba 0xf4017803f008e 0x19d423f89e280a3))) (q (q (w 0x53c16e80c901a2 0xef41f180b504ca 0xc6c17f88fb0036 0xbf400e80a5024a) (w 0x1762c9802f06ca 0x1743a386b10059 0xb62c9802f004a 0x11c01686b10c49)) (q (w 0x14401e802f007e 0xfc02e8798805b 0xb401285930e96 0x2cc1e24047807a) (w 0xf8c042814d1032 0x49402380690186 0x942c9874b014a 0x1f543a482fd003a))))) (q (q (q (q (w 0x11e01e802d0f32 0x11c078805b0755 0xb601e803f005a 0x12cc01281250119) (w 0xfe30880f1004a 0x6c28988d90111 0x13c0a882dd05fe 0x49c30880f102ca)) (q (w 0x11e01e802d007e 0xee418382a911e9 0x13c02c80470702 0x1844078812702ca) (w 0x146016803d007e 0x23d40288423093d 0x16402383810772 0x13c0a681510532))) (q (q (w 0x49c30880f102ca 0x1ac401e802d007e 0x1d3a016c02d0c22 0x984303830505ba) (w 0xb43b888d9007b 0xb436e82ff0036 0x11e0bc86bc807f 0xb601f86a30059)) (q (w 0x46302816f0021 0xfe351841d0a11 0x5bc365404f805a 0xbbc006405180a6) (w 0x20cc339400d85e2 0x1ac41bd8423125a 0x16e016804f08e2 0x7202ec02d0619)))) (q (q (q (w 0x27a046c01b05f6 0xbbc31e8369048e 0x140400d86090702 0xd5c19f84eb03de) (w 0x11b404583710902 0x2c643d81fb00d2 0x1ac4058850f0cdd 0xdc1d48669082e)) (q (w 0x16c016802f009e 0x3ac20c404f80ba 0x2d627086ae8163 0x24b41af83810a1a) (w 0x42c07786208193 0xd5c2fc844d05ba 0x190435880c906e2 0x7ec031803705aa))) (q (q (w 0x11b402d89a1077a 0x1740588623005e 0xb40278445004a 0x1bc2e7801a8193) (w 0x28c04d8235048e 0x28e03180c50202 0x28c0a680550209 0x18c06480f7003a)) (q (w 0x940fd80370c46 0xbc016844500b6 0x107402e804f0162 0x108c238404f80ba) (w 0x13e027802d0836 0x113427583ef07a1 0xea432086690896 0xd5c1c0850105aa)))))))) (q (q (q (q (q (q (q (w 0x12843c7837106d2 0x11b408580a50016 0xbec047808680bb 0x941108685003a) (w 0x107c4c5408785ba 0xb5436d86290c82 0xbec342801c8147 0xe041a880a30036)) (q (w 0x104418e805d010e 0x2ec16e808b08da 0x5340aa841d0216 0x1004210831b00d2) (w 0x2c02d802d005e 0x304027841701d6 0xb43f6802d0056 0x13e224801a8057))) (q (q (w 0x33a02ec24f0035 0x21ec32b815500aa 0x18c017805b03f6 0x21ec012802b0c46) (w 0x156016841d03f6 0x140428784ed06e1 0x22c1d486690702 0x6c0fd887b00c6)) (q (w 0x11b402d80590106 0x105c210831b005e 0x7ec012802b0c46 0x32017c02d083a) (w 0x154017809b0076 0x21ec0fd862300c6 0xb4012802b083a 0x11f4238400d80b6)))) (q (q (q (w 0x36016805b001a 0x15bc09580c107b9 0x11c400680250c46 0xbb432b402b90f6) (w 0x7ec0158063025e 0x52a015c87b001a 0x26a016c0c505ce 0xb6a017c03b0c36)) (q (w 0x3401682f504fe 0x21ec176800c805b 0x4bc005802b005a 0xae006847110f6) (w 0x4bc01582d30cad 0xc4a015c87b001a 0x9401586230256 0x9643d8471001a))) (q (q (w 0x7ec01280690d61 0xbe401f847110f6 0x143c322400d801a 0xae147814a804b) (w 0x9bc0e580b900d5 0x2502016c18d0166 0x20343ff403f801a 0xbe413d8055878a)) (q (w 0x2014094803f05fa 0xe1c01a81770e1e 0x11d4239837101da 0x1f2c06d8326807f) (w 0x4a43e7803f078e 0x1e2c3f28751100a 0x1e8417f801b05fa 0xe1c0bb870f05f2))))) (q (q (q (q (w 0xdc400682cd08e6 0x96c02a403f88ea 0x1f2c19383bd0c26 0x6c17c87a10f9e) (w 0xdc417e878b05fe 0x1f9423a800d059a 0x98c15140558ea2 0x1e2c2c785f700aa)) (q (w 0x32c17c87a105fa 0xe1c0bb870f0b26 0xfc33d847506e2 0x164c065847680ab) (w 0x15416a8635024e 0x5dc387803f0cf6 0x11d41b882cd070e 0x3040a7403f801a))) (q (q (w 0x77c0074055824a 0x25c48b8537052a 0x154042821f012a 0x16ac11a823d0ffa) (w 0x39c363806f0b1e 0x6c3d0803f014a 0xbf417f82f90f16 0x11cc1c381770e1e)) (q (w 0x11d43f2875106e2 0xfe0f38506801f 0x1a442af82890c25 0x11fc32740558962) (w 0x16e2dd801a80b3 0x782035c3310fa5 0x14fc20340838912 0x21e40b85af10d2)))) (q (q (q (w 0x1c9204ac30b0b15 0x25e391872d0416 0x28e13283c70f2d 0x1aa052c81b0f8d) (w 0xb22035c869010e 0x8c2058c2650606 0x1daa059c1830302 0xbbc4f540bb8012)) (q (w 0xc8c00f40c58aca 0x200c3fd839f0cd6 0x94069401f8fa6 0x12142528654804b) (w 0x3362fe87f08193 0x1262067c15710f5 0x1ccc068c8a31186 0x18dc1b8850b03c2))) (q (q (w 0xb34236808b078e 0xea431d80cf001a 0x283435a40e582ae 0xdc425286550906) (w 0x77431b811901ba 0xb3404583c7022a 0xea431d84a1001a 0xb5431a85b302ae)) (q (w 0x39400d807f0166 0x55c236858f0bce 0x6c3a189828167 0x9241ab84d504a6) (w 0x7f445183710e7a 0x186400682cd0106 0x46c0ab83a90cd2 0x2cc06781570116)))))) (q (q (q (q (q (w 0x20c0ab846c8107 0x55c50b86188107 0x1b92041c0830167 0x55c236816b0ea6) (w 0x39612682f6819f 0x34628580d11355 0x39e04181570d5d 0xb0425285610a8d)) (q (w 0x54c23d822d01ba 0xbec00d898b047a 0x1d2416684a102ae 0x17142f3860d02e2) (w 0x1f2a075c00d0b1e 0x3be00e80ed81be 0x45431b811901d6 0x171431a86410d0e))) (q (q (w 0xf1c2c782d50752 0x55c045846d014a 0x39c0068171059a 0x3ae2f086de81cf) (w 0xf0423340f18d7a 0x129432186550906 0x6c0ee80dd0ad6 0x45431b811905f6)) (q (w 0x18d42c785c50942 0xdb41d48687129a 0xf1c16a8641089a 0x46c00682cd0eb2) (w 0x163c2e2815281eb 0x59c0b880f481ef 0x5bc0b580e701e2 0x1c4c2f086e481eb)))) (q (q (q (w 0x5ac0ab80f501f3 0x1f2c07840f581ce 0xb3406f816b02de 0x39c07a801d001a) (w 0x55c078808a81cf 0xd9207ac16b02de 0x10437488b7000a 0x8bc11681a903ca)) (q (w 0x8f403f858f0bce 0x122417d87dd0036 0x160b8800d039e 0x55c1b882490219) (w 0x3ee08d800d059a 0x4063dc85e10da1 0x55c02885e10ddd 0x6c124805182d6))) (q (q (w 0x46c00280fb05f6 0x34166808301ea 0x3e4236400581ce 0x5ac0ab800501eb) (w 0x6a40038040800b 0x17dc12d896d07ce 0x39c244858f0c26 0x34166801d01be)) (q (w 0x119c0d383388083 0x12941f786530c8e 0x1ec31b807708be 0xdc4359811504d6) (w 0x50404580a50e92 0xb3400e80df088a 0x190431a858f0b8a 0x55c1d4866905aa))))) (q (q (q (q (w 0x5bc07840a5801a 0x10405280fb82d6 0x12840738171000a 0xef412d880c8207) (w 0x19042be86370c26 0x37c08d826b05aa 0x41600682cd003a 0x165c088c3a708f9)) (q (w 0x40c0288105022b 0x10407384a1014a 0x3d40418171000a 0x1152002c16b02ae) (w 0x220c18d88b907ee 0x117c2ee40418d56 0x20e06f808680a3 0x12043c1a90455))) (q (q (w 0x42c23b40a5871a 0xb5431a85b302a6 0x6fc17d80d081cf 0x55c0fd887b08e2) (w 0x6e426585b681a3 0x36406e845f0bb6 0x8b411781ed01ce 0xbec00d898b047a)) (q (w 0x3443ee858f0bce 0xb3400284a1053a 0x1d24006892d0116 0xb34077815702e2) (w 0x2940ab800d0116 0x140411e83f081a3 0xe5c00d83511292 0x1abc17d84cd0d4e)))) (q (q (q (w 0x55c059800d08fa 0x1af206cc00501a2 0x3aa06ec01d0f96 0x7406f80dd02d6) (w 0x34406c800d059a 0x7406f87cb02de 0x29400682cd01b2 0xef4297832c814b)) (q (w 0xdcc3a282d681a3 0x124c24a891a81b3 0x6a4500857881bb 0xbec00d807f114a) (w 0x179c1308697090e 0x3bc16640e78b1e 0x3ae00681570116 0x22c496837101ce))) (q (q (w 0x24b2073c0a502ae 0xa2433940ef82ae 0x8e411b86e30002 0x262c08388a50606) (w 0xa7425082fb0036 0x5c42c785e70faa 0x2940ab808b06e2 0x1f5a000c0ef01ce)) (q (w 0x7f4180811301ca 0x7ec43d83db1146 0x3d623f854e81cb 0x184c12d817101c9) (w 0x34166815701be 0x132c2bc40e5803a 0x9ac03d80770b52 0x98434b82e10586))))))) (q (q (q (q (w 0x1de30982d50b66 0x175c192847b036d 0x22412082430b4a 0xb5431a82610c0e) (w 0x25b407287dd00ee 0x19d430985af04ba 0x7406f87490faa 0x34166808b02e2)) (q (w 0x1425081570002 0x1d52000c0ef01ce 0x11f203bc1810456 0x1ee2fa857b1276) (w 0x39600080a5000a 0xbc40a380390011 0x4c41bd80110b0e 0x1aec1d3831b086e))) (q (q (w 0x3423e88ed03fa 0x394345844506a6 0x2940ab80050002 0x165c06888668013) (w 0xb3400e80e50166 0x240028001001a 0x1d4c3764001814a 0x178436440058fb2)) (q (w 0x211a004c7d90dda 0x1e8a008c1e100b2 0x159c45c403989c2 0x4105803680b3) (w 0x11b400682cd02ae 0x17844e140d182ae 0x55c06880e588f2 0x82c07c40e78002)))) (w 0x340b582cd01ce 0x68c15701a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,1085493960879374360),(4,1035883995830878224),(6,215),(7,15704342625),(8,108207753244618612299063366),(12,2332742054721878693805620354924578),(13,1425454),(14,1490998),(15,58492969225639655777975734403423019095),(16,130868802688602808906743815),(17,126455515504777),(18,136904969494642),(19,986406529451401363),(21,6678527585338155761804),(22,61964200569817425712857222),(23,579421832332866252328286666892),(24,8560329705972183711912),(25,1117015863494320231),(27,126458870874214),(28,1080966173271318586),(30,1843248),(31,269902968529905427266192924715),(32,74962293205216857603391603),(35,102264245534745),(39,6641625090540633333806),(40,1346594981489491974),(41,1040418382992457758),(42,289712427268365160154757783574),(43,129207784038539),(44,132506923475058),(45,1121523314097201198),(46,132503030603822),(47,8707921672960638042284),(50,75264524642103368145567896),(51,6641584557594768466065),(53,127248593081348227099713558),(54,63228026216470),(56,14315123814493904920648),(58,1035928528602734689),(59,1360219032015683619),(61,128657961738355),(65,15532703508846111809567),(66,716158662683549836),(67,1360178904270495786),(68,491568),(69,123157785854010),(70,442414),(72,1080947481573646360),(74,463924643527843887),(75,8486484176283508826142),(78,14362820694),(81,65893319875754501448589363),(82,1117021915707818015),(83,58829979648070),(87,1121525514999611506),(88,11585073224686030430250),(89,16175079455),(90,131951999524967),(91,15033630744),(93,69823804974935439404499110),(94,950359589014364275),(95,554653358517234200967642136634),(97,3225284457851676931610231154425874),(98,1085496714960543858),(99,66526963794000),(100,34458297014635613919461382),(102,25234964581),(103,132505781616671),(104,1117012566838501407),(105,16711778457),(108,911224822743391341560359264333),(110,202317723639905),(114,1035951619957375007),(117,1008908583327129631),(118,517961789863288863),(120,1013412174632255504),(122,134152364900451),(123,25840603840534),(125,123707540848671),(126,8855256894083166822423),(128,1117016413250191376),(131,70730425426523139070091278),(134,1499182),(135,136354542592115),(136,15101231249),(137,132505379938449),(138,1080992568530051186),(139,11585037196439035723823),(144,143611321533501596293037899782),(145,222846737750257574251306500102),(157,8080583733674698309770),(169,1288055334031802390),(175,1288046537603203086),(177,4828538781645542729975934756489438383936126994),(180,123707608768665),(182,517972787932479526),(186,931034281038656337069954883671),(196,98967590600871),(199,124804368777350),(200,2312459644814519774912772210810914),(201,14905419600110310195234),(205,9150670557827942711496),(207,14027432124),(209,16174653495),(210,12618090917005437362198),(211,194621209362531),(215,13208413748962376736809),(219,10847144907794660253702),(225,1751926095852224527),(227,819750800968704134),(231,1058472921126355058),(232,127006882013353),(234,14942272559708702466054),(235,13208337187767973240879),(237,72543223806133316550246540),(238,10551947470166701629462),(240,132506923581658),(241,1121528813870252205),(249,134156593619154),(250,62129386946608),(251,10994736881380184383498),(252,1058472916629209118),(253,15033680016),(254,12147990642),(255,1062978719373975691),(257,1053944579064430763),(258,16711950540),(259,71335294236808805858263178),(261,63228831555671),(262,4021732510230953451554),(266,15772262588),(267,2332724718724998253256490438705158),(277,1360149213027319846),(281,47834259308566),(287,4169428079252425007121),(290,1085497266796888209),(293,56630687907854),(299,72543223819645216823033992),(300,15100788892),(304,413),(309,17044175241230),(310,2312442300355490579888528234397714),(312,129206643695786),(313,6125901788082387373775800200724527),(314,247614305093047990154204168202),(316,72544182757539843632652302),(320,837768498751094899),(329,6774572423133787505701352387002382),(331,16644276344),(343,6752323568832181616776),(344,136904768413877),(346,1121530463137489065),(349,93698613920561149874987046),(350,123157785837626),(357,247606143921333798935885725702),(358,1753174),(359,111829881547431942942285874),(362,428),(364,3991996744684384869592982791661288652735299618),(370,247606446115881701997610811420),(386,21475328048),(391,8892253978219175354504),(396,58830449360938),(397,14228750536),(400,1657454962584330287),(406,1540278906819895327),(413,991280),(414,1044962122311319761),(415,13355960682153648021546),(416,16711647413),(417,1062974317032202355),(419,481941791085092944),(421,277330306866150144393750085666),(432,1085494517749325969),(437,12765664871794137030682),(440,128657894129770),(443,13356510187279153061935),(447,6912925718),(449,16711647346),(450,31133049948863736691679246),(452,1396172513025056790),(453,129208120082546),(455,183623811153990),(456,183623811153934),(457,14027432053),(460,71032472540144030553628787),(462,8523413684433464844422),(468,416),(470,1121528809910419486),(471,1121528814205804689),(472,517946396431958042),(474,11437445244293988343833),(479,52174227224088951577941800193437548550),(480,517967839459205205),(481,1085496717980680351),(484,8892375605650315198640),(486,15772434605),(487,1085494517279621265),(489,16175161545),(490,12618694466427324948502),(498,12618090908207934595091),(500,963886882650996851),(502,11437229051170372370439),(510,126458870857830),(511,16376094877),(514,188022327492678),(515,188022327492630),(516,188022327394326),(517,1540278906820018198),(518,70730646787462470421659686),(530,129207717011571),(531,136905372819570),(533,1121523864255914168),(534,264949393471234821048244518918),(537,136354475983053),(538,7895918115859816964126),(540,108203325485551235583762470),(542,8121098313),(543,111230030553349177599197214),(544,517972787932512298),(545,371),(546,1294492),(547,1558296054712647754),(556,111829918476942290041921591),(557,8855473083362115977238),(559,1823976541990764550),(560,129207314366603),(561,222108463186019),(562,30226576990133590396829724),(564,7584096348),(566,123159933337690),(567,10604478616),(568,15033680024),(573,175929444237359),(579,15705333875),(580,129208120270962),(581,15705358563),(582,15436898419),(583,1540414696841625607),(588,124806650757288),(589,132505379864764),(590,16711950481),(593,134152902312092),(597,109411956121223638827786285),(610,1085496718383489169),(614,120410886193267),(615,1062978718434410635),(621,1121528814205796553),(622,1035914782559297551),(623,1085494518957547689),(624,8121098343),(625,58830046847058),(630,13355929156955450859567),(643,4021867640762111950892),(644,10604445840),(650,111834161457776018038775858),(651,134154177323165),(652,127558852821206),(656,16376488141),(657,1657386792527921200),(658,1657386792527724592),(659,1666451723256750181),(660,8264934065427245531272),(662,70730646661362233630933022),(663,343),(666,1747451636638908488),(668,1085481871217631337),(674,188030649163863),(676,134705409843314),(678,4464621029226292109359),(680,134154512908402),(681,1099002567986659442),(684,1085497268072161446),(686,166029410254865),(687,1675403390463148084),(689,16712114290),(691,16443416690),(697,206716307144808),(698,827035228702344553834146553870),(699,25233924212),(708,13577902578688225419311),(709,13208332681419566800943),(710,26391433527334),(711,432),(712,1085494517078237230),(714,136904365981810),(715,131957100552306),(717,206716307136597),(718,1769933346462318598),(722,14315123789751604543522),(723,91812442529834),(724,247605841542286926641138581510),(725,8782530964222715566986650928168974),(726,15089887040847405711394),(727,3449143),(728,1396179110363324454),(729,3514655),(730,3547451),(731,991336),(732,14499591230488700059682),(735,98967590625448),(736,206716307046497),(737,91276150149420264703877134),(741,14647165183078376472610),(742,14794739135668052885538),(743,463901001410535438),(744,3187043),(746,1117023007769755754),(751,4243233078744013266991),(752,15100747921),(753,463901001343385614),(755,3547439),(756,282280554095039643588122443794),(757,136904365719666),(758,13355929156955920621615),(759,4243233054552609906714),(760,1657386792527863855),(761,950361788171845811),(763,3547447),(765,3416379),(767,1080943082922696719),(768,13208332681418425950255),(769,95118293155985),(775,981886980529414202),(776,15033630864),(777,3691397142),(778,1058466323318284403),(779,14295728242),(780,132501755527199),(783,1085496717980950733),(785,1008893187748610182),(786,123157785804858),(787,3481935),(788,3514703),(789,11437499269896189689875),(791,16175079636),(793,99516339667097),(794,3514711),(795,12765628834200420835359),(796,32989308665882),(799,837768498281513018),(800,3514715),(802,16712040562),(806,47832447205401),(812,16711524466),(813,3449191),(814,517972787999858726),(815,544998782669348889),(816,15839436914),(819,1396179110094872614),(820,3416427),(821,188023401275474),(822,129207784661197),(824,8486322015906839584791),(825,991348),(826,420),(827,424),(828,132506923434160),(831,3481969),(832,963857187179053078),(833,1414163272303001611),(835,3416435),(836,6641625099887354978334),(837,128657559036018),(838,103916399476888),(841,123709756498077),(842,53199193202678539496857735),(844,1121530463137374361),(846,103915124400186),(851,16644931699),(852,16711868620),(854,1999021),(855,16107421808),(858,63779392733266),(860,1121528812595118194),(861,15101288602),(863,247603725516224686323537100806),(864,1504261105521393678),(865,7261682063565781206096727329161263),(866,481918149437284378),(871,1896063275570085919),(873,136905036890226),(875,136904768422002),(881,481918149437308975),(883,1121525515335155826),(885,32989308600346),(889,1657386792527724591),(890,544992736429260838),(891,10604478561),(893,1080962878159519856),(894,15101165721),(895,136905037021384),(896,16175161548),(897,111829881506892948957519927),(898,119857237205082),(902,1085496718383653076),(904,131956428996720),(908,129207314407563),(909,1116991675178483832),(917,9187564043223227007144),(937,16175079577),(941,136354475409528),(943,98967926169768),(944,1121495274805854322),(947,72544035498893657992716330),(948,16712081633),(949,1040455773099180166),(950,183632468197446),(951,123709756268701),(953,69521499588894111385903146),(954,120410281820299),(955,12765664862997775466522),(956,463903200903553035),(959,11437373171306787553299),(961,1121458985216958489),(970,108203104088588605979025455),(974,7505070978810781734718419558088734),(978,15033663640),(980,9150639005135377129515),(985,8634112156672665083962),(986,8855148803289835233310),(989,8855491099955487432747),(990,131951596798049),(992,1080990361923018823),(994,202317723697169),(997,63225878470678),(998,911198831170329092483483123760),(1003,1008905284121591904),(1007,91277847448039477437923375),(1015,2007161),(1017,75264524664630714949877934),(1020,886401642377635721902182293551),(1026,716157013416091783),(1027,8560329705972183736494),(1028,1504264404458881094),(1029,199027308847139),(1030,115460667285618),(1033,9150621011627119288416),(1034,1121528813870399702),(1045,3481959),(1049,1933429),(1050,11142297321521979711530),(1052,11142315338119512449038),(1057,1302574),(1059,132506923630800),(1060,32040297801453765893636102),(1063,132506923581642),(1068,7674638261116592070796),(1069,3481903),(1070,1080950778497736734),(1071,120410080534685),(1073,1504258906229702670),(1081,132504909906065),(1084,75264524642109965081100456),(1085,15033680028),(1087,8633787858466026315806),(1089,132506923376816),(1090,8892141388778314014750),(1093,15772237997),(1095,3449203),(1096,8486511180284925698087),(1097,12322888959833321889823),(1105,16174653597),(1106,11142315338119445266446),(1111,129207784136843),(1113,132506923581610),(1115,129207784546474),(1116,16376537323),(1119,1058466323049431179),(1120,3481963),(1121,1933493),(1122,11585073225236054728730),(1128,86871082655759),(1132,131951059410991),(1140,8892168412026620747834),(1141,8855473083357954695207),(1142,1843401),(1143,1933525),(1146,16376537293),(1147,14362927238),(1148,129207314784410),(1155,128657559011532),(1156,131953677172766),(1157,126454441230433),(1159,1121528813870252208),(1163,6789108968389319221384),(1165,1657386792527921249),(1166,1035925232752582790),(1173,130306826453197),(1174,136354475524216),(1176,9150620988537844391975),(1177,1666430276136091730),(1180,16175161532),(1182,13208413754460270772294),(1185,1044962122311319752),(1189,129207314825421),(1190,203417369329699),(1192,134156526633164),(1194,1396163716932059167),(1200,12322934004627232448586),(1201,14315123789751940145186),(1203,15101173905),(1205,827035228664883612133678768142),(1206,1396163716931960863),(1208,8265078190510791786527),(1217,1044962122311000233),(1218,16175161525),(1221,1008893184392421391),(1222,1630361895557619754),(1223,1450157),(1233,503637843795665278203456558679590902759458),(1237,1085496717980680366),(1238,1035914781552861214),(1242,810742502202261534),(1247,129207784300717),(1250,1117027412125221016),(1251,1531950),(1254,120410080518283),(1255,134156257697949),(1263,411078048925814595148352666896638757109794),(1267,16712007861),(1269,134156593750204),(1273,16376045725),(1276,1121523315976298665),(1280,127008760971369),(1286,16175161461),(1291,16175079569),(1294,1396146124410445865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f6c03783570495 0x19d432d80110142 0x22e41b840118646 0xe5c08983470ace) (w 0x1f5c129803b0022 0x3416688a303fa 0x7ec238846d088a 0x1f72008c17102ae)) (q (w 0x3440b8801109c2 0x55c4968001006e 0x55c00080e48023 0x5bc08040d18022) (w 0x2d2073c01102ae 0x34407380b302ae 0xdfc16640118022 0x55c01b8159001a))) (q (q (w 0x16cc0a9810c8167 0x92c1a884cc816b 0x3ac05a80d182ba 0xdc00880b305aa) (w 0x3416681570002 0x11540a48938816b 0x1bc1de8099120e 0x34166815f0816)) (q (w 0x26618786350b66 0x25c422b81450211 0x741cb83510566 0x57406f88630496) (w 0xec12980990196 0x228c05a81fd0fae 0x21ec23882d50c52 0xc8c00880b303f6)))) (q (q (q (w 0x55c000803702e2 0x15ca04cc00d059a 0x34166840b0a7a 0xb5431a82610d2e) (w 0x196c49e84c101a2 0x55c01b83230cea 0x11fc0ba800d059a 0xc8c04c87dd127a)) (q (w 0x18d41308697059a 0x3433a865b05aa 0x40ab892d006e 0x39204cc01102e2) (w 0x266000809902ae 0x92c1a8854508a1 0xb34191840902ba 0x26416a8635001a))) (q (q (w 0x152433640118022 0x211a04cc94b0a42 0x21e2059c50b075e 0xd84395824f0562) (w 0x2d626881e3121e 0x2d408984150679 0x1a741c140b589a2 0x39e177876081a3)) (q (w 0x2d2075c1310ee9 0x2d626880b3090e 0x3be28583af0cf1 0xef44a8892b0b01) (w 0x3e62a185470aae 0x41a080c4330715 0x1b7a081c839001e 0x23b41db41058cbe))))) (q (q (q (q (w 0x56c2e1410788fa 0x3e00787da8213 0x3da064c1870191 0x7400682cd01be) (w 0x64194842c81ef 0x466261826704be 0x6cc36182a7081a 0x1dec3cf873f0f36)) (q (w 0x19d432d85af0f42 0x47627985528237 0x14bc3cf81a50f2d 0x3844248702824b) (w 0x1c0c0ea8462824f 0x17ac2f985948257 0x4be3e08600825b 0x4d63da88d10b9d))) (q (q (w 0x1e7c3d384c103ad 0x38401041378f46 0x218c2e780c90126 0x17fc36687790b16) (w 0x17dc0d9877f0f82 0x153411f86d08043 0xb54314858f0042 0x322010c6750cb6)) (q (w 0xe940cd409381c2 0x1e9a09cc3d30e02 0x71a04ec09d020a 0x93400d4105844a) (w 0x4fe1128202827b 0x23a0a0c2250601 0x894018408f844a 0x51611281da8063)))) (q (q (q (w 0x17a0a3c22510f1 0x8944d5405f844a 0x52e112891c8293 0x6a011c2250045) (w 0x26fc00d414d93f2 0x5564c1801a82a3 0x95a0abc6950035 0x1a2400d4159844a)) (q (w 0x57611287f282b7 0x116a0afc225100d 0x7fc00d4161844a 0x5ce11282068037) (w 0x24a0bac00d0599 0x2ea049c58b0ef2 0x1c0c24440bb8932 0x1cc360417988fe))) (q (q (w 0xef42a841878746 0x35412d8557080e 0x1a5c166864d0aee 0x1bbc16a863504c2) (w 0x1cd427087308317 0x7ea0c6c0110e5a 0xec4085804100ba 0x52427c81e503c2)) (q (w 0x142c008871f091a 0x22141224041831a 0x1c9c37b81fb018a 0x63402080590a16) (w 0xe43cf40418022 0xd443bb87cc8073 0xc0c27c84ff0a02 0x42c1d888c503ca)))))) (q (q (q (q (q (w 0xa84293818102c6 0x16d444780cb01b6 0x184c33e86410bee 0x98416a858f0cea) (w 0x9940ba800d091a 0xff409480c280b3 0x36c42181b30fc6 0x60430980cb02ea)) (q (w 0x9942c785f70542 0x166020803900b2 0x25841a8885f003d 0x18a431a8175052e) (w 0x1fec13082d50c96 0x10402c87e11006 0x7e020848d0786 0x10201cc0390f4d))) (q (q (w 0xfcc28340419086 0x11ec17085f108d2 0x1dfc04940598992 0x1643fb88eb02c2) (w 0x181c33e85f70cb6 0x163c33a85b70ce6 0x5d414e803904c2 0x166272801f0082)) (q (w 0x224440983230de9 0x5d402c87d90fba 0x162a02cc041053a 0x17dc32d877f0192) (w 0x1f403c858f0cea 0xe7c11e8175070a 0x1f8440187fb1262 0xa7402080590f4e)))) (q (q (q (w 0x19ca00fc01f09ca 0x24e00f8059941a 0x5d404980950ff5 0x7c020814908fe) (w 0x59403785e2803f 0x384165810b058e 0x6cc15082a50196 0x22411c858f0bee)) (q (w 0x1cc428581388083 0x4400f872d09c2 0x99409b40939086 0x242061c6750cb6) (w 0x196c09b80210bc2 0x163c2fb83b50cea 0x13940d982a10186 0x24c2c785f702ea))) (q (q (w 0x1fbc2c24091803e 0x2443fb847b05ba 0x24604982610c0e 0x52424686610c5d) (w 0x7c04980910a16 0x1144147811c8123 0xfd433085850946 0x26437e831b138a)) (q (w 0x1cd2049c76f11da 0x26604880111086 0x23bc35381110041 0x11f41cb86f30a02) (w 0x7c272809902ea 0x19f440187fb0f4e 0x1c32010c09104c2 0x12342548661097e))))) (q (q (q (q (w 0x13942ea814908fe 0x19d432d87fb0a36 0x24414e80991262 0x5d200fc01f0042) (w 0x2c4292402181da 0x13fc27b81e50a02 0x1c9c42e896106a2 0x22c0ba848d0042)) (q (w 0x98433e83a90bf6 0xdc35782d50c52 0x210c00f8471004a 0x125c24885428123) (w 0x2c647585b08133 0x4bc3fb40c38f46 0x7dc0548050818b 0x11400a81830412))) (q (q (w 0x20d42d882a1054a 0x268a00ac1b30b9e 0xb842d882df0356 0x543cf874d04ca) (w 0x2da022c23d08f6 0x1460ba80d30f06 0x32611e801508f5 0x1f8c02240ed89ca)) (q (w 0x7c2b884e501da 0x984303829d0186 0x223c2c785f70bce 0x5d2061c0910cea) (w 0x14043224095812a 0x19f404a87d90be2 0xa74057847f04c2 0x2bc23f80c5003e)))) (q (q (q (w 0x19d432d81750186 0x24600f829d0122 0x81204ac8430e3d 0xd4427b80af8a1e) (w 0x5d43cf8323071e 0x1422061c47d072e 0x316217820512ce 0x24400f811d9086)) (q (w 0x158c2908204825f 0x18a40618090826f 0x30e246801f05aa 0x2c413280990089) (w 0x15c4272829d0186 0x17dc2f382610c0e 0x4bc33a888f0b1e 0x7c0488137003e))) (q (q (w 0x32c06d8162808b 0x2462da85f702ea 0x16c2058c42f0a11 0x15b44f540c38366) (w 0xb2409e875f05ba 0x22cc37f81e51106 0x3ba097c61f0a16 0x11400f81fb00ba)) (q (w 0xd443b684da81df 0x187c285884f0dfe 0x3be42180ee826f 0x11209cc61f01a5) (w 0x34a09ec01f084e 0xa740a04161898a 0x3bc246814882cb 0x1e7a077c13d008a))))))) (q (q (q (q (q (q (w 0x4bc0f0413d8b16 0xc8c09b81e0825f 0x1143cf841b059a 0xb54314848d01de) (w 0x99409740ef803e 0x7c2c785b501de 0x112077c045091a 0x109c077848d0292)) (q (w 0x1a0a00fc045003e 0x17642ce85b905c2 0x132c2ad82bb036e 0x17ec2fb80e101b6) (w 0x163c30985b70ce6 0x1284022c2650752 0x1c7c398873502ea 0x7c05287290e2e))) (q (q (w 0x1c5c022817481df 0x3ba097c71f0e52 0x16439a40ef9086 0x52650b8508826f) (w 0x3bc00f80a5026d 0x10c1d840ef9086 0x16ac0c9822908be 0xb8416f85b1143a)) (q (w 0x2242fb80e101b6 0x9942c7861302ea 0x1c7c38b8729047a 0x83c2f841378e62) (w 0x19f414584cb05ca 0x98404486730b6e 0x1e8c3cc823d02ee 0x636077873f0f36)))) (q (q (q (w 0xec418182290b55 0x6040b1810b0c72 0x32c06d85b10132 0x184c2fb85b5111e) (w 0x9940ba858f0cea 0x3bc09b818d02c7 0x2720c0c01f014a 0x58c0c0800d084a)) (q (w 0x7c05280ef026e 0x6040b187a68303 0x3bc00f80a5026e 0x60602c87a6826f) (w 0x1cd20c6c0e107d9 0x4dc0c0805902c6 0x3be00f80a501de 0x7c077800d0201))) (q (q (w 0x40404981ce8203 0x3bc00f80a503f2 0x2963548093801a 0x63c24c833300b5) (w 0x230c09d80271116 0x294287835b0036 0xa74049801f0282 0x34c28785828037)) (q (w 0x5ca013c56d05de 0x143c1ad85870e32 0x29626c851880b7 0x1b2077c23d0a45) (w 0x3bc3e880d301fa 0x19f414e8031097e 0x74c21540ef84c2 0x3f626c84b7096a))))) (q (q (q (q (w 0x143c07e850101dd 0x34c23840ef80be 0x9c37d41019086 0x140448d87110f7a) (w 0x98437f867d079a 0x40401884bf09ae 0x26d207ec66d01fa 0x11c443d802702e2)) (q (w 0x9e421814d02a2 0x24c00f80ef02e9 0xa7407e8027079a 0x34a013c01f0126) (w 0x1e92077c00d0c2a 0x3f62b680d313e6 0x24c0bd80d3016d 0x1c12080c00d0c2a))) (q (q (w 0x5d400f82bd02f2 0x4ee2b689f2826f 0x223c2a180a30d69 0x14444e740a38cea) (w 0x28c2ab86990932 0x4dc09d817b016e 0x11fc33a888f0202 0x5d400f8093004e)) (q (w 0x3f428788c2804f 0x2941e687d6816f 0x3400f8093016e 0x3bc23840a5804e) (w 0x3be0b18842816f 0x9c3cc8093016e 0x1f1c2218178816f 0x9c3cc80a5016e)))) (q (q (q (w 0x28a013c175003e 0x205423f80d300b6 0x7ec30885571086 0x134428580b30b02) (w 0x24c0068175004e 0x5342df4027803e 0x143c45b805f1186 0x230a02dc3cd040a)) (q (w 0x4a4179405f815e 0x185447c82150036 0x9c02f805b040a 0x81200dc093003e) (w 0x9c00d888b06b6 0x814013401b8126 0x106c013405f8126 0x28c16640a58126))) (q (q (w 0x16042ab801b08fe 0x24c02d805f0a1e 0x6e0528027003e 0x24a013c8430115) (w 0x6c14e801f0dce 0x1c0c07c846c8037 0xdc013848104ca 0x19d4447817506e2)) (q (w 0x103200fc8430036 0x49419182cf053e 0x6c3cf87a10f2e 0x44421879c80b7) (w 0x6c33a888f02ea 0x1ec02d811d04ca 0x7c00d8675111e 0xa2435a401f82ea)))))) (q (q (q (q (q (w 0x8ac201842d0a8e 0x180426180e101b6 0x1e843d1811b0366 0x1e6c3cf87b30d86) (w 0x196c2c785e7053a 0x7c00d8675111e 0x1ff406487f480b7 0x17dc2f382610c0e)) (q (w 0x17e00f801b0b1e 0x1dc08580910ce1 0x7bc2f780c30f96 0x16c132809900be) (w 0x17dc2f3829d02ea 0x7c33a888f0b1e 0x10c06d8120803f 0x1b04203832d091e))) (q (q (w 0x111c0a1847d072e 0x1e5c1ab83c70eee 0x1cfc3d0802700f6 0x190431a862902ea) (w 0x1cc202dc01b05aa 0x44968717008a 0x2640ba801f0942 0x19d4447805b04ca)) (q (w 0x40978734808b 0x4c431140018d5e 0x26d40ad860302ae 0x11b409d80670042) (w 0x86238887b03f6 0x47c40480d904e9 0x36c3bb83f30e4e 0x202c1ab84e30c6e)))) (q (q (q (w 0x841e3845900da 0x3c022814d0d5e 0x19f40ba801f090e 0xb54320862904c2) (w 0x99404c83a90cd2 0x6c33a888f00b6 0x8406280008043 0x49a000c01f0942)) (q (w 0x1ddc02680db09d2 0xb5432083b10f96 0x5d41e3894d0e06 0x2010c675111e) (w 0x3ec38f40019086 0x60c03b4045804e 0xfe406083e8809b 0x17c202dc455029e))) (q (q (w 0x132c2ad82e50a0a 0x1e9c2e0847b0aee 0x98434b867d0c0e 0x1e6400d87a10f36) (w 0x18422a802e80bf 0x18fc09f83e90102 0x18cc3018085017e 0xaf4006831500d2)) (q (w 0xbe0458625100a 0x42c094836b0f2d 0xbc06940618f42 0x5f435e805f00c2) (w 0x1e6431282bd02ee 0x5d416a86410116 0xf5404e402f8036 0x1af407885e101aa))))) (q (q (q (q (w 0xbc03d8797030e 0x18d431487a10f46 0x1340ba800d05aa 0x400d858f0bce) (w 0x36c0d586be805f 0x1f2c11582df05c2 0x17bc37180438086 0x179c007810303de)) (q (w 0x63433a888f0132 0x6c2c785f704ca 0x8202fc23d02ea 0x19d444787cf0256) (w 0x10c41c402182ea 0x840f785ef0dc6 0x179c11e805f00f6 0x63433a888f0132))) (q (q (w 0x6c2c785f704ca 0x244398402182ea 0x1f2c08583030212 0x843fe85ef0dc6) (w 0x13401782650132 0x163c2f3801f0942 0x6c0008675111e 0x7e00880948003)) (q (w 0x17ac096828f0681 0xbe000829d0043 0x112021c2dd0705 0xbc01c40459086) (w 0x1e9a01cc01b0916 0x1e8c022823d0676 0x158c34c80d080bf 0x189415e803900be)))) (q (q (q (w 0x139c1c840398002 0x15743e280730746 0xf611e803c80bf 0xe601c87a3008a) (w 0x1cb4022c4e10e69 0x1ce421873080cf 0x210c019c0330e59 0x1ce00880730022)) (q (w 0x1622019c0330e61 0x9cc339847b0aae 0x181c14e823d0ee6 0x163c2f382610cfa) (w 0x3c01c807303de 0xc0c3ef40778036 0x1dc3f487f70082 0x5d400780730066))) (q (q (w 0x4401c858f0bce 0x13c42c40338036 0x7f4034837b136a 0x155c4a886ad0b02) (w 0x11c4393892d0ce6 0x4421887b03f6 0x31a027c0110036 0x157c2f683f30a3a)) (q (w 0x17342e8868f034e 0x19cc16f82e10b4a 0x1ca42e0847b0996 0x181c393892d0e2e) (w 0xea433482610d2e 0x172c0d384aa80e7 0x1de2e385c90ba2 0x13b4277835508c9)))))))) (q (q (q (q (q (q (q (w 0x36c0e1407b83de 0x15429a88390103 0xfcc03d85030a3e 0x179c2db86730992) (w 0x11a41d486690b1e 0x156130867d01ba 0x1dc2d4864d02fd 0x17c03c80550faa)) (q (w 0x6c417182df05c2 0x8ac23d88390356 0x5d4250804d047a 0x179c130867d0c0e) (w 0x19a416a86290b1e 0x15600781ef0752 0xd4442f898d0fa5 0x16b432a81a709e2))) (q (q (w 0x1d743f882df05c2 0xa5c11581ab08f6 0x13c0f7807300aa 0xea430385e70cd2) (w 0x4401c82610b1e 0x3c00080330942 0xc7c202404f8036 0x974406834b077a)) (q (w 0xc0c11b811704b6 0x163c2da85b702ea 0x1694040861280ab 0xb7c170805f8b52) (w 0x22403e80790356 0x18d402a82790b1a 0x1cc442182d50f76 0x13c3aa87e91006)))) (q (q (q (w 0xe400d8175001e 0x401984a10022 0xbc417780ba8067 0x13e36b8383095e) (w 0x13c15c86590ec1 0x3443d84710d32 0x122c00085631086 0x13e00d8033005e)) (q (w 0x61412e820d0609 0xdbc36982dd022e 0x16d433485ed0a02 0x163c1d483190c0e) (w 0x13c00781ef04c2 0x6c019802f08fe 0x474017c0390002 0x11f41c981068067))) (q (q (w 0x165c39a81110ce6 0x44017801b0002 0x41a019c8430066 0x11ec16e847d033e) (w 0x9843038001022a 0x13e019801b005e 0x44446c85ff04f1 0x400d8597009e)) (q (w 0x6019802f0072 0x1e72017c377096d 0x151c1de817503e6 0x14b439685570902) (w 0x433a888f0e5e 0x7c13280110036 0x121c50085c08067 0x6a413086970e4e))))) (q (q (q (q (w 0x6c2c785f70542 0xcc13280110e6a 0x10d200fc843003e 0xce39a800d0ea6) (w 0x210c00f80010022 0xdc18e8590803f 0x1a2c2368347014e 0x12fc29b83970226)) (q (w 0x1740fe89b50b6e 0x5d439a887b03f6 0x68c00d8843001e 0x7e00f80010022) (w 0x400888430065 0xce0b2801f803e 0x1f44b182df077d 0xb343bf81c30ef2))) (q (q (w 0x24c43ae87f1001a 0x8e411b87fb053a 0x58c3d9813c8073 0x1632027c01b02ea) (w 0x384136842d046e 0xa8415282890152 0x17040d98673098e 0x1cfc3cd87990f3e)) (q (w 0x163c2fb82610d2e 0x334020805480bb 0x224130869702ea 0x10600786e3030a) (w 0x5c03c81ab00bd 0x20e42c6874d0fc6 0xc0c17082df0fbe 0x163c2f381750082)))) (q (q (q (w 0x13c02e800f03de 0xb5433a86350cb6 0x5d401980010a36 0x5e00f801b001e) (w 0xe7419a84df0061 0xa742438061100a 0x13aa018c0010036 0x140423f868b0c1e)) (q (w 0x14cc43989430636 0x106000801b079e 0xc402081fd11d1 0x5f42e086bd097e) (w 0xcc3cc8625057a 0x19040078175001a 0x19a4130869705aa 0x7c00d80010752))) (q (q (w 0x96c07a4031802e 0xb7428086e30bda 0x152020c5850b02 0x3c04486e3030a) (w 0x134c017855880ab 0x185c2c6849b0352 0x146c02a82dd0606 0x7bc25083a90cd2)) (q (w 0x5c0188163001e 0x416a86350066 0x229200bc01f0036 0xa7413989310072) (w 0x163c2da85f70bce 0xbe00d87a90f4e 0x21cc18d85670081 0x7f438d4031879e)))))) (q (q (q (q (q (w 0xbc0b1803104a6 0x5c3d3875b052e 0x6c00783a90cd2 0xcc00f80010346) (w 0x285c02386de802f 0x1040c5402f8ea6 0x155c1d486690ea6 0x6c00f81630ce6)) (q (w 0xcc00b802f001a 0x271402040318002 0x1ffc0b1875311da 0xbc1d480310cd2) (w 0x7c0198017001a 0x20d200bc0010036 0x19200fc1e9046e 0x144c0e980d30d52))) (q (q (w 0x12dc0ae814702be 0x279c395403189a2 0xa74243803102aa 0x5c26881a30036) (w 0x13c04540318002 0x9e33a865b004e 0x25541d6804f1085 0x163c2fb80010346)) (q (w 0x5d400b86750cb6 0xba013c02704ca 0x9c00b80c501de 0xa7424580210002) (w 0x6e01880170036 0x158c47a820500a1 0x600080170036 0x34c15a851701cd)))) (q (q (q (w 0x1c7200bc5630706 0x6e0008011021a 0x8617e80010039 0x19a013c0010119) (w 0xf0401f402f8022 0x12d40d4847f0b1a 0x85c202831d0976 0x12fc2ba807900fa)) (q (w 0x8f42f881f506e6 0x216c3138635004e 0xb5421e80c70cfa 0x13940fc82610cee) (w 0x217439487170e3e 0x222018c1750e4e 0x141426589df05be 0x8f42f881ef03ea))) (q (q (w 0x19dc33f885b004e 0x1c9c42e803106e2 0x1c5c38f87350002 0xbc25080110e52) (w 0xbc01e8026805f 0x2424000801d05fa 0xbe000801d0022 0xc6011814b0a51)) (q (w 0x8cc23683bd117d 0xb5431a8323034a 0xa44015403382ea 0xcc06582ad0502) (w 0x21ec45780570062 0x7423882b7006e 0xae311848d0002 0x110423683511399))))) (q (q (q (q (w 0xac1b881ef067e 0x22c43d862300c6 0xae01b86771182 0x6f40c4898f0a51) (w 0x34c15680690052 0x3cc01a82af0502 0x11c415b887b0056 0xa60178001003a)) (q (w 0xec18d802d0559 0x10a448b84310046 0xa4003800b01d2 0x7423882b710f6) (w 0x8e013802f0002 0xa644989610e4d 0x262c1b8832109f5 0x8bc0f281ef08fe))) (q (q (w 0xc8c045822b095a 0xdfa015c23d02ea 0x11c2016c2ad0196 0x10c3714025804a) (w 0xb412d802506e2 0xa41a8802b0352 0x189c41580270046 0xadc33b867f10b6)) (q (w 0x5d4238808b006e 0x12740178001003a 0x2c40fd4023805e 0x24ca014c02f004b) (w 0xae3b582ad08fe 0x8ac0f2850f099d 0x11b41e3802b0352 0x34214831b01d6)))) (q (q (q (w 0x19dc42d8027056e 0x10c40ba8675111e 0x1abc0118001003a 0xa443d8471005e) (w 0x774230846c805b 0x14041cf83430e4e 0x8f425f852303ea 0x32c155876b0976)) (q (w 0x19f40138623005a 0xb542d9808b04c2 0x400e8431066a 0xa401786af0046) (w 0x11b2016c00d08e2 0xac05c83c70732 0x5d415b800d055a 0x11c4000801d01d2))) (q (q (w 0x27c10c82148057 0x8ac0f28271028a 0xc6c034802b0352 0xb4005808f0852) (w 0x19dc42d802710f6 0x8c2188675111e 0x11c4014802f0d5e 0xab415782808017)) (q (w 0x1c0e280f3006a 0x12f2003c001003a 0xdc424381ef010e 0x10c400383350016) (w 0x8c006867710b6 0x1abc045887b0052 0x400e8471056e 0x21ec00b8027005e))))))) (q (q (q (q (q (q (w 0x8c000801d08e2 0x1274014802f0d5e 0x1e010802f0052 0x92c181804b0dd5) (w 0xc0f68079045a 0x19ac05580e30b7a 0x163c1bf86350bce 0x4c0ba800105aa)) (q (w 0x1c7439a872700ea 0x6c38b871f0002 0x1d4c07f80110e5a 0x5242384003800e) (w 0xe00380030017 0x12fc24382350791 0x1c2db8059060a 0x4439a82610c0e))) (q (q (w 0x7bc2d3876a8027 0x5e0068371090e 0x12da009c00d0025 0x12fc2438017038a) (w 0x4c18185b700b2 0x438e871f000e 0x17a2009c0110e6a 0xa2405682370472)) (q (w 0x5e37186c50322 0xc0c4ef81cd0b19 0x16dc00b82e105be 0x7bc2c785e70ce6) (w 0x1cd4000801300a6 0x128439487170e3e 0x6c00387530022 0x6003800b0006)))) (q (q (q (w 0x17b411a8539094d 0x1c1b881030902 0x4e400040038116 0x82c236400b800e) (w 0x218c1cb80030016 0x123423880370646 0xea433482d50c52 0x163c2f386771056)) (q (w 0x1da4013807f02ea 0xeb2001c001000e 0xc003887b1146 0x2d400080c50002) (w 0x1ae2001c001000e 0x11c406984290622 0x401280030ed2 0xafc000c021000e))) (q (q (w 0x1e17480008007 0x2005c1330001 0xbb4000401185b6 0x5e17a80008027) (w 0x200dc9c70001 0xb4c000402185f2 0xe00181228047 0x2012c6930001)) (q (w 0xffc00040278d1a 0x60b480008053 0x25b2015c02504b1 0x1372016c73111d6) (w 0x1d9c11e822d106a 0x6c33b885b003a 0x324004402f83ca 0x6c0b7817102d6))))) (q (q (q (q (w 0x3243964009803a 0x181c42d85af0012 0x6c13086770cea 0x1aec43d4009803a) (w 0x115405e80110026 0x5d406f806a8023 0x1cb43fc87348063 0x16bc01680090062)) (q (w 0x4433b86751056 0xbc00d8175003a 0xbe03f85ce8023 0x98430380ed0d5d) (w 0x19d42d7867710b6 0xc600e80c5006e 0x5b432e8119059d 0xf1c4a68031001e))) (q (q (w 0x16c0d9852708da 0x21ec23880370026 0x740ba800d018a 0x3e1d486870d5e) (w 0x1cbc0d989ad02d9 0x3c00d40318e5a 0x4c02d400f8022 0x31443d84710023)) (q (w 0x8c2c34033801a 0x8e24688b30a16 0x16485816b0009 0x5d400e80df0711) (w 0x1400d86750b5e 0x10b400c4039801e 0x199c0d782a501b6 0x19dc41587290e2e)))) (q (q (q (w 0x5b419486750b5e 0x177c39740198366 0x7401c872d0046 0x3e007801b02ea) (w 0x8e33b885b0459 0x18aa01cc985001d 0xbc002403d81ae 0x54044402f8036)) (q (w 0x19dc33a885b0b5e 0x7400d802f0e5a 0xbc018401589ca 0x7400a801b02ea) (w 0x6cc3678674802b 0x160ba801b000a 0x6cc00f801905b1 0x1ca4396872f10fe))) (q (q (w 0x216c41580050e2e 0x6c00a80390cee 0x740ba800f050a 0x39401b40058a36) (w 0xf422f40158e5a 0x130c0c983290e6a 0x7c421c804d0926 0x8ac3ca801f02da)) (q (w 0xd040d9802d0012 0x20ac2d78007002a 0x1433b867510b6 0x3c1428175003a) (w 0x2c43d40058036 0xf92003c0c50066 0xc13383cb0a2a 0x8bc02481a90362)))))) (q (q (q (q (q (w 0x37c4c581530046 0x179c16a86350b66 0x5d433a888f0b1e 0x314036846c8007) (w 0x42004c17501be 0x94237400f8016 0x3c2384011821e 0x1c006801110f6)) (q (w 0x10ec001801c800f 0x5c4357823d0056 0x163c2f3804d02ce 0x2403540038036) (w 0x7406f86750006 0x584243400382ea 0x24b2004c4d1102a 0x3423880090106))) (q (q (w 0x1aec0ba801d0c32 0x37c33a826b0216 0xc03f8175003a 0x1b4067400f8036) (w 0x7406f8003001e 0x3dc00d400382ea 0x5c00180050216 0x5640e884988007)) (q (w 0x1012007c0a102be 0xf1c08284bb063a 0x3a008c2d50c6a 0x3e006801b11ee) (w 0xcf423f88330a81 0xc39283c7001a 0x560ba8675111e 0x440ce803b001d)))) (q (q (q (w 0x1bc392847103f6 0x163c2f38575002a 0x17c428082d50c52 0x7d425f82610cfa) (w 0x2174003823d02ea 0xc393801b0e62 0x26c03480d2801f 0x7ec00a800f006a)) (q (w 0x17c4280847110f6 0x15d403782610cfa 0xb54314858f0bce 0x217400381f5097e) (w 0xc398823d0e4e 0x70c149400f8036 0x31c2cd80db00e2 0x3c39a8681087a))) (q (q (w 0xb5413086290d2e 0x740038725078e 0x1ca438b8175001a 0x1c9c42e801b0e62) (w 0x25a003c0170006 0x12005c00d0016 0x1643d800b002e 0xa2003c0070006)) (q (w 0x1cd4005c5770aae 0x3413086970012 0x98434b800a8013 0x7ec00180088017) (w 0x14003847110f6 0xe5c4b540058006 0x127423e88d1087e 0xb54314823d000a))))) (q (q (q (w 0x98433e858f0bce 0x1e001801b0e62 0x1b52004c2590009 0x1400e865f0002) (w 0x5d400187350012 0x72003c007002e 0x6c24e8017026a 0x1cb43988005008a)) (q (w 0x1cd2003c003000e 0x1c12c87690016 0xe0108003000a 0x142401386170221) (w 0x1601084710006 0x111400180130705 0x24b400584448007 0x422240038006))) (w 0x108003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4162,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1070,Z2170,Z3596⟩,⟨Z328,Z1286,Z2499,Z3830⟩,⟨Z593,(R (R u95 Z1600 95) u96 96),Z2753,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1955 u110 110),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4040⟩⟩,⟨⟨Z113,(R u82 Z1120 82),(R u108 Z2258 108),Z3649⟩,⟨(R Z404 u80 80),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2594,Z3875⟩,⟨Z639,(R u39 Z1752 39),(R Z2880 u55 55),Z3967⟩,⟨(R u82 Z910 82),(R u39 Z2020 39),Z3319,Z4060⟩⟩,⟨⟨Z194,(R u32 Z1197 32),Z2285,Z3739⟩,⟨Z486,Z1452,Z2652,Z3907⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3986⟩,⟨Z953,Z2067,Z3445,Z4120⟩⟩,⟨⟨Z244,Z1245,Z2342,Z3792⟩,⟨Z532,(R u32 Z1502 32),Z2697,Z3926⟩,⟨(R u95 Z762 95),Z1898,(R Z2991 u62 62),Z4017⟩,⟨(R u82 Z1012 82),Z2103,Z3539,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),(R (R Z2195 u44 44) u59 59),Z3616⟩,⟨Z334,(R u18 Z1297 18),Z2525,Z3837⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2779 u62 62),Z3953⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1971 39),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4044⟩⟩,⟨⟨(R u65 Z126 65),Z1141,(R u108 Z2265 108),Z3686⟩,⟨(R u1 Z420 1),(R u95 Z1368 95),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨Z648,Z1766,Z2897,Z3973⟩,⟨Z917,Z2053,Z3325,Z4081⟩⟩,⟨⟨(R u1 Z211 1),Z1212,(R Z2299 u61 61),Z3756⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),Z2664,Z3912⟩,⟨Z705,(R u98 Z1838 98),Z2946,Z3999⟩,⟨Z965,Z2077,Z3471,Z4125⟩⟩,⟨⟨Z288,Z1254,(R u63 (R u39 Z2390 39) 63),Z3803⟩,⟨Z541,(R u126 Z1533 126),Z2719,Z3932⟩,⟨(R u16 Z782 16),(R (R Z1904 u97 97) u103 103),(R u126 Z2998 126),Z4024⟩,⟨Z1027,(R Z2114 u97 97),Z3553,Z4145⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨(R u16 Z361 16),(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z628,(R u98 Z1735 98),(R u126 Z2788 126),Z3957⟩,⟨(R u18 Z891 18),(R (R u39 Z1982 39) u55 55),(R u63 Z3269 63),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u55 55),(R u108 Z2269 108),Z3704⟩,⟨(R u65 Z437 65),Z1424,Z2630,Z3895⟩,⟨Z653,Z1782,(R (R Z2906 u119 119) u128 128),Z3977⟩,⟨Z934,Z2057,Z3335,Z4095⟩⟩,⟨⟨(R u65 Z225 65),Z1224,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3765⟩,⟨Z519,(R u95 Z1474 95),Z2678,Z3916⟩,⟨(R (R Z721 u80 80) u110 110),Z1852,(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨(R u82 Z997 82),Z2088,Z3493,Z4129⟩⟩,⟨⟨(R u39 Z309 39),Z1265,(R u63 Z2401 63),Z3809⟩,⟨Z545,(R u126 Z1546 126),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨(R u32 (R u16 Z787 16) 32),(R u34 Z1916 34),Z3071,Z4028⟩,⟨Z1039,(R u34 Z2125 34),Z3574,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1113 82),(R u108 Z2254 108),Z3639⟩,⟨(R Z400 u80 80),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z633,(R u98 Z1742 98),Z2802,Z3962⟩,⟨(R u82 Z903 82),(R u39 Z2013 39),(R u63 (R u32 Z3273 32) 63),Z4056⟩⟩,⟨⟨Z175,(R u32 Z1187 32),(R u108 Z2275 108),Z3722⟩,⟨(R u65 Z449 65),Z1436,(R Z2644 u123 123),Z3900⟩,⟨Z660,Z1799,(R Z2911 u128 128),Z3982⟩,⟨Z941,(R Z2061 u103 103),Z3349,Z4116⟩⟩,⟨⟨(R u65 Z233 65),(R Z1233 u96 96),(R (R Z2328 u111 111) u125 125),Z3786⟩,⟨Z525,(R u95 Z1484 95),Z2682,Z3921⟩,⟨(R u16 Z725 16),(R u39 Z1867 39),Z2968,Z4011⟩,⟨(R u82 Z1007 82),Z2094,Z3500,Z4135⟩⟩,⟨⟨(R u39 Z316 39),Z1280,(R u16 Z2450 16),Z3817⟩,⟨Z551,(R u127 (R u95 Z1595 95) 127),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u32 (R u16 Z794 16) 32),(R u98 Z1938 98),(R (R (R Z3096 u28 28) u44 44) u59 59),Z4032⟩,⟨Z1053,(R u98 Z2152 98),Z3589,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1071,Z2185,Z3602⟩,⟨Z329,Z1287,Z2511,Z3832⟩,⟨(R u108 Z595 108),(R u32 (R u16 Z1620 16) 32),Z2756,Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1121 82),(R u108 Z2259 108),Z3680⟩,⟨(R Z405 u80 80),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2597,Z3880⟩,⟨Z643,(R u39 Z1763 39),(R Z2881 u55 55),Z3970⟩,⟨(R u82 Z912 82),(R u39 Z2021 39),Z3321,Z4061⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1200 32),Z2289,Z3742⟩,⟨Z492,Z1453,Z2654,Z3908⟩,⟨(R u16 Z675 16),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z962,Z2070,Z3465,Z4121⟩⟩,⟨⟨Z275,Z1247,Z2344,Z3794⟩,⟨Z533,(R u32 Z1503 32),Z2699,Z3929⟩,⟨(R u95 Z767 95),(R (R Z1899 u97 97) u103 103),(R u126 Z2992 126),Z4018⟩,⟨Z1021,Z2106,Z3540,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),(R Z2196 u59 59),Z3617⟩,⟨Z343,(R u18 Z1306 18),(R Z2537 u97 97),Z3841⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u126 Z2781 126),Z3954⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1973 39),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1151 u31 31) u55 55),(R u108 Z2266 108),Z3688⟩,⟨(R u1 Z421 1),(R u95 Z1384 95),(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨Z650,Z1770,Z2898,Z3974⟩,⟨Z922,Z2054,Z3327,Z4085⟩⟩,⟨⟨(R u1 Z212 1),Z1214,(R Z2300 u61 61),Z3758⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),Z2665,Z3913⟩,⟨(R Z718 u80 80),(R u108 (R u98 Z1839 98) 108),Z2958,Z4000⟩,⟨Z966,Z2080,Z3488,Z4126⟩⟩,⟨⟨Z293,Z1259,(R u63 Z2394 63),Z3805⟩,⟨Z542,(R u126 Z1535 126),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R u32 (R u16 Z783 16) 32),Z1905,(R u126 Z3003 126),Z4025⟩,⟨Z1032,(R Z2115 u97 97),Z3559,Z4146⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R u108 Z2250 108),Z3633⟩,⟨Z372,(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z630,(R u98 Z1736 98),(R u126 Z2793 126),Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u39 Z1983 39) u55 55),(R u63 Z3270 63),Z4051⟩⟩,⟨⟨Z139,(R Z1178 u119 119),(R u108 Z2270 108),Z3706⟩,⟨(R u65 Z440 65),Z1428,Z2636,Z3896⟩,⟨Z654,Z1792,(R (R Z2907 u119 119) u128 128),Z3978⟩,⟨Z935,(R Z2058 u103 103),Z3337,Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R (R Z2324 u110 110) u111 111),Z3773⟩,⟨Z521,(R u95 Z1475 95),Z2679,Z3918⟩,⟨(R Z722 u110 110),(R u39 Z1854 39),(R Z2963 u125 125),Z4008⟩,⟨(R u82 Z998 82),Z2089,Z3495,Z4131⟩⟩,⟨⟨(R u39 Z310 39),Z1268,(R u63 (R u39 Z2402 39) 63),Z3810⟩,⟨Z546,(R Z1547 u96 96),Z2732,Z3937⟩,⟨(R u32 (R u16 Z789 16) 32),(R u34 Z1922 34),(R (R Z3092 u44 44) u59 59),Z4029⟩,⟨Z1043,(R u34 Z2134 34),Z3575,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1114 82),(R u108 Z2255 108),Z3641⟩,⟨(R Z401 u80 80),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z634,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,Z3963⟩,⟨(R u82 Z906 82),(R u39 Z2016 39),(R u63 (R u32 Z3274 32) 63),Z4057⟩⟩,⟨⟨Z184,(R u32 Z1190 32),Z2276,Z3735⟩,⟨(R u65 Z450 65),Z1440,(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z665,(R u34 Z1802 34),Z2912,Z3983⟩,⟨Z950,(R Z2062 u103 103),Z3422,Z4117⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2330,Z3787⟩,⟨Z528,(R Z1498 u125 125),Z2690,Z3922⟩,⟨(R u16 Z726 16),Z1886,Z2969,Z4012⟩,⟨(R u82 Z1008 82),Z2096,Z3505,Z4136⟩⟩,⟨⟨(R u39 Z318 39),Z1282,(R Z2456 u44 44),Z3823⟩,⟨Z556,(R u127 (R u95 Z1597 95) 127),(R Z2749 u119 119),Z3942⟩,⟨(R u32 (R u16 Z796 16) 32),(R u98 Z1943 98),(R u108 Z3111 108),Z4034⟩,⟨Z1058,(R u108 (R u98 Z2157 98) 108),Z3591,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,(R (R Z2191 u44 44) u59 59),Z3613⟩,⟨Z331,Z1288,Z2512,Z3833⟩,⟨(R u108 Z600 108),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2757,Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1962 39),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R u108 Z2261 108),Z3682⟩,⟨Z406,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2604,Z3881⟩,⟨Z645,(R u39 Z1764 39),(R Z2883 u55 55),Z3971⟩,⟨(R u82 Z914 82),Z2051,Z3323,Z4062⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1202 32),Z2294,Z3745⟩,⟨Z497,Z1455,Z2655,Z3909⟩,⟨Z702,(R u108 (R u98 Z1836 98) 108),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z963,Z2074,Z3467,Z4122⟩⟩,⟨⟨Z276,Z1248,(R Z2354 u62 62),Z3800⟩,⟨Z534,(R Z1525 u62 62),Z2700,Z3930⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1900 u97 97) u103 103),Z2995,Z4020⟩,⟨Z1023,Z2109,Z3542,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),(R u108 Z2198 108),Z3619⟩,⟨(R Z349 u103 103),(R u82 Z1316 82),(R Z2538 u97 97),Z3845⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),Z2782,Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1976 39),(R u63 Z3235 63),Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1153 u31 31) u55 55),(R u108 Z2267 108),Z3697⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨Z651,Z1780,Z2901,Z3975⟩,⟨Z924,Z2055,Z3328,Z4091⟩⟩,⟨⟨(R u1 Z213 1),Z1215,(R Z2302 u61 61),Z3762⟩,⟨Z515,(R (R Z1471 u31 31) u61 61),Z2670,Z3914⟩,⟨(R (R Z719 u80 80) u110 110),(R u108 (R u98 Z1840 98) 108),(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u18 Z974 18),Z2083,Z3489,Z4127⟩⟩,⟨⟨(R Z296 u66 66),Z1260,(R u63 (R u39 Z2396 39) 63),Z3806⟩,⟨Z543,(R u126 Z1536 126),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R u16 Z784 16),(R u34 Z1910 34),(R u126 Z3004 126),Z4026⟩,⟨Z1037,Z2117,Z3560,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),(R u108 Z2252 108),Z3635⟩,⟨Z380,(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z631,(R u98 Z1739 98),(R u126 Z2794 126),Z3959⟩,⟨(R u82 Z901 82),(R (R u39 Z1984 39) u55 55),(R u63 (R u32 Z3271 32) 63),Z4054⟩⟩,⟨⟨Z172,Z1182,(R u108 Z2271 108),Z3719⟩,⟨(R u65 Z441 65),Z1429,(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z657,(R (R Z1794 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),Z3979⟩,⟨Z936,(R Z2059 u103 103),Z3339,Z4114⟩⟩,⟨⟨(R u65 Z231 65),(R Z1230 u96 96),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3774⟩,⟨Z522,(R u95 Z1476 95),Z2680,Z3919⟩,⟨(R (R Z723 u80 80) u110 110),(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨(R u82 Z999 82),Z2091,Z3496,Z4133⟩⟩,⟨⟨Z314,Z1271,Z2435,Z3813⟩,⟨Z547,(R u127 (R u95 Z1592 95) 127),Z2736,Z3938⟩,⟨(R u32 (R u16 Z791 16) 32),(R u98 Z1932 98),(R (R Z3093 u28 28) u59 59),Z4030⟩,⟨Z1044,(R u108 (R u98 Z2145 98) 108),Z3577,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1115 82),(R u108 Z2256 108),Z3642⟩,⟨Z402,Z1341,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z637,Z1746,Z2871,Z3964⟩,⟨(R u82 Z907 82),(R u39 Z2018 39),Z3317,Z4058⟩⟩,⟨⟨Z185,(R u32 Z1191 32),Z2281,Z3737⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨Z669,(R u98 Z1826 98),Z2920,Z3984⟩,⟨Z951,Z2064,Z3427,Z4118⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2331,Z3789⟩,⟨Z530,Z1500,Z2691,Z3923⟩,⟨(R u16 Z729 16),Z1887,Z2975,Z4013⟩,⟨(R u82 Z1009 82),Z2097,Z3524,Z4137⟩⟩,⟨⟨(R u39 Z319 39),Z1283,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z3826⟩,⟨Z562,(R u127 (R u95 Z1598 95) 127),(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨(R u32 (R u16 Z797 16) 32),(R u98 Z1944 98),(R u108 Z3113 108),Z4036⟩,⟨Z1059,(R u108 (R u98 Z2158 98) 108),Z3593,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R (R Z2193 u44 44) u59 59),Z3614⟩,⟨Z332,(R u18 Z1293 18),Z2513,Z3835⟩,⟨(R u108 Z606 108),(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1969 39),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z125 65),Z1130,(R u108 Z2262 108),Z3684⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z646,(R u39 Z1765 39),(R Z2884 u55 55),Z3972⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,Z3324,Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R Z2297 u61 61),Z3749⟩,⟨Z498,Z1464,Z2656,Z3911⟩,⟨Z703,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨Z964,Z2076,Z3469,Z4124⟩⟩,⟨⟨Z287,Z1251,(R Z2355 u62 62),Z3801⟩,⟨Z539,Z1532,Z2710,Z3931⟩,⟨(R u32 (R u16 Z780 16) 32),(R (R Z1901 u97 97) u103 103),(R u126 Z2997 126),Z4023⟩,⟨Z1025,(R Z2112 u97 97),Z3543,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1094 18),Z2211,Z3620⟩,⟨(R Z352 u103 103),(R u82 Z1319 82),(R Z2539 u97 97),Z3847⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),(R u126 Z2787 126),Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u39 Z1979 39) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4047⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1154 u31 31) u55 55),(R u108 Z2268 108),Z3703⟩,⟨(R u1 Z424 1),Z1423,Z2624,Z3886⟩,⟨Z652,Z1781,Z2904,Z3976⟩,⟨Z926,Z2056,Z3333,Z4093⟩⟩,⟨⟨(R u65 Z221 65),Z1218,Z2320,Z3763⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),Z2673,Z3915⟩,⟨(R (R Z720 u80 80) u110 110),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4006⟩,⟨(R u18 Z983 18),Z2086,Z3491,Z4128⟩⟩,⟨⟨Z300,Z1264,(R u63 (R u39 Z2399 39) 63),Z3808⟩,⟨Z544,(R u126 Z1545 126),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R u32 (R u16 Z785 16) 32),(R u34 Z1911 34),Z3015,Z4027⟩,⟨Z1038,(R u34 Z2122 34),Z3572,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),(R u108 Z2253 108),Z3637⟩,⟨Z383,(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z632,(R u98 Z1740 98),(R u126 Z2799 126),Z3961⟩,⟨(R u82 Z902 82),Z2011,(R u63 Z3272 63),Z4055⟩⟩,⟨⟨Z173,(R u32 Z1184 32),(R u108 Z2273 108),Z3721⟩,⟨(R u65 Z447 65),Z1430,(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨Z659,(R (R Z1795 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z940,(R Z2060 u103 103),Z3341,Z4115⟩⟩,⟨⟨(R u65 Z232 65),(R Z1232 u96 96),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3784⟩,⟨Z524,Z1478,Z2681,Z3920⟩,⟨Z724,(R u39 Z1866 39),Z2965,Z4010⟩,⟨(R u82 Z1000 82),Z2093,Z3498,Z4134⟩⟩,⟨⟨(R u39 Z315 39),Z1277,Z2449,Z3816⟩,⟨Z548,(R u127 (R u95 Z1594 95) 127),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R u32 (R u16 Z793 16) 32),(R u98 Z1937 98),(R (R (R Z3094 u28 28) u44 44) u59 59),Z4031⟩,⟨Z1048,(R u98 Z2151 98),Z3579,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1119 82),(R u108 Z2257 108),Z3644⟩,⟨(R Z403 u80 80),Z1355,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z638,(R u39 Z1751 39),Z2872,Z3965⟩,⟨(R u82 Z909 82),(R u39 Z2019 39),Z3318,Z4059⟩⟩,⟨⟨(R Z191 u66 66),Z1192,Z2283,Z3738⟩,⟨Z455,Z1447,Z2647,Z3904⟩,⟨Z670,(R u108 (R u98 Z1827 98) 108),Z2922,Z3985⟩,⟨Z952,Z2065,Z3428,Z4119⟩⟩,⟨⟨(R u65 Z239 65),Z1239,Z2333,Z3791⟩,⟨Z531,(R u32 Z1501 32),Z2692,Z3924⟩,⟨(R Z750 u31 31),Z1888,(R Z2990 u62 62),Z4014⟩,⟨(R u82 Z1011 82),Z2102,Z3536,Z4138⟩⟩,⟨⟨(R u39 Z320 39),Z1285,Z2488,Z3829⟩,⟨Z565,(R u127 (R u95 Z1599 95) 127),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u16 Z799 16),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z1065,(R u98 Z2163 98),Z3594,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
