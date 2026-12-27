import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 138554572243056) (lf 548871) (lf 548871)) (lf 33539064487979) (lf 123709890863261) (lf 3408215)) (node (lf 118757524684948) (lf 56630687899719) (lf 1925227) (lf 3219847)) (node (lf 127005875364007) (lf 6510206993) (lf 68727329415221) (lf 138548935098396)) (node (lf 7583703081) (lf 103972048137830297449857048) (lf 1056865) (lf 16107044931))) (node (node (lf 1400975) (lf 4094124077) (lf 8657838169) (lf 3408225)) (node (lf 14698373275) (lf 7047159881) (lf 68727060930667) (lf 85771570872336)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 2039991) (lf 102266258800686)) (node (lf 63225475784723) (lf 136903761928345) (lf 3490077) (lf 123159664394326))) (node (node (lf 1433743) (lf 139100906021037) (lf 860261) (lf 3309929)) (node (lf 1228942) (lf 129207314800843) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 3020251149) (lf 14295916693) (lf 136905641238745) (lf 113261912113206)) (node (lf 958517) (lf 990912328639266970) (lf 3211569) (lf 136354072559706))) (node (node (lf 47830433718279) (lf 11806492702015303843872) (lf 1908841) (lf 3359091)) (node (lf 1417385) (lf 1062970472097464460) (lf 64329148555315) (lf 136349643374616)) (node (lf 11142112670088899674126) (lf 1777753) (lf 139104060407996) (lf 123157785346106)) (node (lf 12282290327) (lf 53332555702301) (lf 3547567) (lf 16241279077)))) (node (node (node (lf 2617368583) (lf 11584834534455804051498) (lf 8265136760400524181660) (lf 3539287)) (node (lf 50031738724379) (lf 56630687883271) (lf 1630362445917470794) (lf 3441021)) (node (lf 335911) (lf 7584096329) (lf 112434676557187076642734132) (lf 13825064995)) (node (lf 132503030849709) (lf 123709622509769) (lf 3293443) (lf 117661569302606))) (node (node (lf 1663147) (lf 68723570860085) (lf 15101296856) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 15638143177) (lf 68726792478765) (lf 9664225296)) (node (lf 10994736881380184383522) (lf 133605361377491) (lf 1892567) (lf 119858445107246)) (node (lf 63225878437907) (lf 9150562459341049888920) (lf 3227941) (lf 128657222615126))) (node (node (lf 3288473613) (lf 851282596235411612) (lf 1908965) (lf 3441003)) (node (lf 2214830097) (lf 1679437) (lf 7584194665) (lf 102264782405656)) (node (lf 7315267629) (lf 16443416725) (lf 68727329366077) (lf 12214640694)) (node (lf 12685058197) (lf 1810525) (lf 3424567) (lf 126458870415456))) (node (node (lf 10256632912558071889926) (lf 811075) (lf 66527500754985) (lf 3539315)) (node (lf 1876141) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 96768768688294) (lf 53332287348809) (lf 1056831) (lf 128655343566906)) (node (lf 450601) (lf 123709890978005) (lf 3260741) (lf 16913309820)))) (node (node (node (lf 4765048839) (lf 103916399583387) (lf 6510338127) (lf 3391835)) (node (lf 1286299) (lf 127008023109831) (lf 130307900334283) (lf 3359103)) (node (lf 860201) (lf 50033618231379) (lf 139104933028053) (lf 1876003)) (node (lf 132503030833297) (lf 119311441666201) (lf 3482023) (lf 15369617486))) (node (node (lf 1171471) (lf 4094009373) (lf 63229100089443) (lf 3408231)) (node (lf 990878240020267148) (lf 58829174317131) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 12550791339) (lf 6241820755) (lf 2039929) (lf 126455514972206)) (node (lf 133053122248883) (lf 51133398278219) (lf 3162407) (lf 138552827412566))) (node (node (lf 1812127763) (lf 516143) (lf 1612345848116297798) (lf 3178861)) (node (lf 53328528744465) (lf 761933) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 14020102025498824769596) (lf 131953610063926)) (node (lf 4228309043) (lf 53332555816989) (lf 3506491) (lf 136354475212896))) (node (node (lf 118209782161559) (lf 1876169) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 30239724216359) (lf 13893157006) (lf 16309313747) (lf 123155772080156)) (node (lf 1450033) (lf 48934106505241) (lf 8658067569) (lf 138550948364346)) (node (lf 8120623129) (lf 139103053766869) (lf 3211591) (lf 136354877866086)))) (node (node (node (lf 1269901) (lf 103366643761306) (lf 1843297) (lf 3539291)) (node (lf 14698127515) (lf 5973286983) (lf 129758144512170) (lf 3473791)) (node (lf 15637815465) (lf 63228026216531) (lf 9150688575524852891828) (lf 16241279011)) (node (lf 1466419) (lf 136903762026649) (lf 3162391) (lf 133054732320846))) (node (node (lf 13892722831) (lf 68723570745373) (lf 133606435250403) (lf 3178857)) (node (lf 10335993998) (lf 12175328513094859710530) (lf 132507057873069) (lf 131951059927056)) (node (lf 1053944579064430763) (lf 7852499029) (lf 8121032793) (lf 136351119769646)) (node (lf 3557187605) (lf 12765570287955625000986) (lf 3244331) (lf 126458467762266))) (node (node (lf 5570256915) (lf 516157) (lf 128108608413863) (lf 3285391)) (node (lf 352291) (lf 14832738507) (lf 16175169712) (lf 126454038577176)) (node (lf 1433647) (lf 119311441748119) (lf 139104127525053) (lf 12482797626)) (node (lf 30239992635415) (lf 68725718605853) (lf 3375425) (lf 15704342629))) (node (node (lf 2214797335) (lf 125358554317000) (lf 132506789404841) (lf 3408249)) (node (lf 56628540137479) (lf 6510207049) (lf 68727597867123) (lf 128653330300956)) (node (lf 7583703087) (lf 66526963769417) (lf 8658034785) (lf 15033172035)) (node (lf 991273) (lf 139103053766813) (lf 3490127) (lf 136355146301546))))) (node (node (node (node (node (lf 548883) (lf 136355683172466) (lf 548883) (lf 548883)) (lf 33539064487963) (lf 139103322218653) (lf 3424599)) (node (lf 1269787) (lf 56630687948871) (lf 59930565173323) (lf 3375485)) (node (lf 126455515512999) (lf 7583948817) (lf 68727597867093) (lf 11677319203)) (node (lf 7583703057) (lf 123709622509781) (lf 3162371) (lf 16241279043))) (node (node (lf 1663119) (lf 4094124061) (lf 6510288929) (lf 3440993)) (node (lf 14698373275) (lf 14564270279) (lf 62129722712141) (lf 95667175669776)) (node (lf 58827831894059) (lf 102158438020455122562727954) (lf 1990887) (lf 11677491246)) (node (lf 32439284424723) (lf 9150593986187843240136) (lf 3522845) (lf 14362124374))) (node (node (lf 1695887) (lf 139100906021021) (lf 893029) (lf 3342697)) (node (lf 10335993998) (lf 14698537163) (lf 9298226494919463764140) (lf 10200834072)) (node (lf 7315234859) (lf 14832836821) (lf 136905574121688) (lf 117659958689846)) (node (lf 7852236853) (lf 120960977617050) (lf 3162419) (lf 138553095848026))) (node (node (lf 47832447000599) (lf 581699) (lf 66528037642343) (lf 3391859)) (node (lf 1482921) (lf 1695823) (lf 64329148424243) (lf 138548666662936)) (node (lf 11142112670088899641358) (lf 53332287348821) (lf 1139544861982818492) (lf 12483076154)) (node (lf 100617260679318) (lf 68725987057693) (lf 3178821) (lf 16242221170)))) (node (node (node (lf 4764852231) (lf 11584834534455804051482) (lf 9298154428528259072156) (lf 3178841)) (node (lf 50031738707987) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 3473789)) (node (lf 7046766631) (lf 6510157841) (lf 139104933028083) (lf 14362001443)) (node (lf 97318524493969) (lf 136904298930391) (lf 3326211) (lf 119860592590926))) (node (node (lf 10537279629) (lf 68723570860077) (lf 1843420) (lf 3309923)) (node (lf 85837127663781805736280076) (lf 14564270217) (lf 68727060930637) (lf 113259361976336)) (node (lf 102816082665643) (lf 133055269994707) (lf 1892535) (lf 123156980039726)) (node (lf 92484965266054652776169490) (lf 9150593986187843141784) (lf 3260709) (lf 131955757547606))) (node (node (lf 79724123619464) (lf 1135011022027194524) (lf 1941733) (lf 3457387)) (node (lf 53328528777233) (lf 630859) (lf 62129722695729) (lf 10201096216)) (node (lf 7315365933) (lf 1761367) (lf 68727329235005) (lf 15369420854)) (node (lf 16443220149) (lf 53332555817045) (lf 3522871) (lf 128657893703776))) (node (node (lf 10256777027746147745798) (lf 11953940565911115726914) (lf 66528037642313) (lf 3195253)) (node (lf 1876149) (lf 13893189830) (lf 1666395090623021106) (lf 102265050841116)) (node (lf 96768768688270) (lf 66526963769431) (lf 778303) (lf 131953878499386)) (node (lf 450585) (lf 123709890977997) (lf 3293509) (lf 128658296356966)))) (node (node (node (lf 110511187435657) (lf 846779546229620890) (lf 6376087639) (lf 3440987)) (node (lf 12550643867) (lf 126458200129735) (lf 130307900334251) (lf 3383707)) (node (lf 11879653543) (lf 63227757764691) (lf 139104933028021) (lf 15435874339)) (node (lf 132503030800529) (lf 136903762043033) (lf 3514795) (lf 126457662455886))) (node (node (lf 43433863553039) (lf 8389107757) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 990895282651873428) (lf 58829979623499) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 129205167055019) (lf 7852433491) (lf 66528306077785) (lf 128654538260526)) (node (lf 133053390684339) (lf 51133398278171) (lf 3211559) (lf 123159932829786))) (node (node (lf 3422740499) (lf 4228341815) (lf 1612345848116297766) (lf 3244397)) (node (lf 6509830169) (lf 893005) (lf 132507057856689) (lf 123155503644696)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 14020102025498287898684) (lf 133053121708086)) (node (lf 3691405351) (lf 51133398294557) (lf 3522875) (lf 138553498501216))) (node (node (lf 14429905047) (lf 1745101) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 56628540153895) (lf 113813011087502) (lf 16309313715) (lf 10469810204)) (node (lf 3288719405) (lf 66526426882073) (lf 8658067553) (lf 13825065027)) (node (lf 434201) (lf 121510733455517) (lf 3162443) (lf 138553901154406)))) (node (node (node (lf 1400973) (lf 102816283967642) (lf 6510321753) (lf 3244381)) (node (lf 120409073885339) (lf 7047028807) (lf 129758144315562) (lf 3506559)) (node (lf 1400875) (lf 50033618214931) (lf 2040051) (lf 16643981347)) (node (lf 32439284441139) (lf 136904298930377) (lf 3162395) (lf 136353267253326))) (node (node (lf 11745239183) (lf 95509714816837451367415836) (lf 133056343867619) (lf 3211625)) (node (lf 10335993998) (lf 120410416455883) (lf 139104127639757) (lf 133050571571216)) (node (lf 1417261) (lf 14564368595) (lf 13872528070710125199448) (lf 138550143057966)) (node (lf 7852171315) (lf 12765570287955624935450) (lf 3309867) (lf 128657491050586))) (node (node (lf 5570453523) (lf 499761) (lf 15504007335) (lf 3375473)) (node (lf 417827) (lf 15906480331) (lf 16175136944) (lf 128653061865496)) (node (lf 26941189349415) (lf 14430134471) (lf 139104597410012) (lf 113262180548666)) (node (lf 11437260579116744491030) (lf 68725987057749) (lf 3408193) (lf 15705350250))) (node (node (lf 48930482233367) (lf 1630279) (lf 136905372803273) (lf 3424633)) (node (lf 88858040197222780681601030) (lf 7583948873) (lf 66528306159701) (lf 131951865233436)) (node (lf 3288702993) (lf 53332287234073) (lf 1056889) (lf 1876035)) (node (lf 991257) (lf 139103322218709) (lf 3162451) (lf 138554169589866))))) (node (node (node (node (node (lf 1161964990027153414) (lf 138554706460786) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 33539064422427) (lf 139103053717661) (lf 3473751)) (node (lf 32437539397651) (lf 47834057990151) (lf 59930564976683) (lf 3391869)) (node (lf 126456052383911) (lf 7584096333) (lf 112434528969722038816768052) (lf 12214255651)) (node (lf 91882494582086001678942224) (lf 136903762043093) (lf 3187075) (lf 16643981379))) (node (node (lf 1400987) (lf 8389107771) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 1286173) (lf 15638012103) (lf 62129722712109) (lf 100065222246416)) (node (lf 10994520702001000833058) (lf 120410953392339) (lf 1990871) (lf 113261375242286)) (node (lf 63225878470707) (lf 8265118743802991411352) (lf 3178789) (lf 15369683030))) (node (node (lf 13892968591) (lf 139100905971869) (lf 958565) (lf 3359083)) (node (lf 2214830105) (lf 15772278987) (lf 9298240007367613317292) (lf 95667712540696)) (node (lf 4094042157) (lf 16443449557) (lf 2072701) (lf 119858981978166)) (node (lf 12685058227) (lf 120960977551514) (lf 3195187) (lf 15033213024))) (node (node (lf 47832446984211) (lf 614467) (lf 62129454243881) (lf 3424627)) (node (lf 1876137) (lf 5302214727) (lf 1666395641519816786) (lf 10469269532)) (node (lf 11142112669538808283150) (lf 66526426882133) (lf 1139544861982818492) (lf 15369453626)) (node (lf 450613) (lf 68725718491165) (lf 3195205) (lf 16643981413)))) (node (node (node (lf 2617434119) (lf 11584834534455803985946) (lf 6510338139) (lf 3211609)) (node (lf 1270046982634954770) (lf 118211393167559) (lf 1630362445917274154) (lf 3506557)) (node (lf 401449) (lf 7584096273) (lf 139104664576213) (lf 14630469667)) (node (lf 132503030849705) (lf 123709622509721) (lf 3350935) (lf 123159127523406))) (node (node (lf 13758505101) (lf 68723570860061) (lf 1843416) (lf 3342691)) (node (lf 121506572230797) (lf 1663051) (lf 68727060930605) (lf 117657408552976)) (node (lf 12550774955) (lf 1744981) (lf 1761463) (lf 11677769774)) (node (lf 92487031301390908245950482) (lf 1794139) (lf 3309861) (lf 133055269191766))) (node (node (lf 96766755192972) (lf 516155) (lf 2007269) (lf 3506539)) (node (lf 6509830173) (lf 6241755211) (lf 7584194609) (lf 113259898847256)) (node (lf 11879686315) (lf 48934106587207) (lf 14020102025498824900700) (lf 126456051843126)) (node (lf 16443154581) (lf 53332555817037) (lf 3359035) (lf 131956428636256))) (node (node (lf 12282175639) (lf 1679561) (lf 66528037642281) (lf 3228021)) (node (lf 125356406571176) (lf 113813011087502) (lf 16443662563) (lf 113260167282716)) (node (lf 96768768655502) (lf 53332287348761) (lf 210015311609918) (lf 133053390143546)) (node (lf 991287) (lf 139103322218715) (lf 3342661) (lf 131956831289446)))) (node (node (node (lf 109962438312073) (lf 103366643826858) (lf 6376087631) (lf 3473755)) (node (lf 14698127515) (lf 1646665) (lf 129207851638955) (lf 3408255)) (node (lf 15637749927) (lf 63228026200147) (lf 139104664330421) (lf 15704342563)) (node (lf 797232803100295312) (lf 136904298930389) (lf 3547567) (lf 128656685744206))) (node (node (lf 43433863536647) (lf 8389107741) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 990895282651873420) (lf 58829979639883) (lf 139104396091627) (lf 126453501706256)) (node (lf 15772016811) (lf 7852466261) (lf 8121131113) (lf 131953073193006)) (node (lf 1482805) (lf 51133398212635) (lf 3326247) (lf 14630559834))) (node (node (lf 5570224147) (lf 4228341807) (lf 1612345848116068390) (lf 3309933)) (node (lf 6509830161) (lf 630797) (lf 16175169768) (lf 10201374744)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 139104664527069) (lf 136351656640566)) (node (lf 3691405335) (lf 68725718605901) (lf 3277117) (lf 15435874405))) (node (node (lf 117659959230615) (lf 1876173) (lf 136905372803303) (lf 3252619)) (node (lf 30239724199943) (lf 6510207053) (lf 1099011914909499570) (lf 15369207836)) (node (lf 3288719401) (lf 66526963769429) (lf 1056893) (lf 14362001475)) (node (lf 991285) (lf 139103053766861) (lf 3440975) (lf 131957099724906)))) (node (node (node (lf 1663117) (lf 1548349) (lf 8657838173) (lf 3318163)) (node (lf 1532059) (lf 729161) (lf 129207784521898) (lf 3539327)) (node (lf 32438747504683) (lf 63227757748243) (lf 2040039) (lf 16912449571)) (node (lf 63225610018867) (lf 123709622395033) (lf 3244315) (lf 138552290541646))) (node (node (lf 13892722831) (lf 103916399665309) (lf 1876069) (lf 3228009)) (node (lf 1261718) (lf 129206509478091) (lf 139104396091597) (lf 136349106503696)) (node (lf 3288703019) (lf 14832804051) (lf 16712114409) (lf 102266795671606)) (node (lf 499765) (lf 12765570287405265141786) (lf 3457327) (lf 131956025983066))) (node (node (lf 116560313385109) (lf 499745) (lf 127008828350631) (lf 3457393)) (node (lf 811043) (lf 15906611405) (lf 1990771) (lf 131951596797976)) (node (lf 25841409253391) (lf 14430134423) (lf 139104597409980) (lf 117660227125306)) (node (lf 100617327796375) (lf 53332555767837) (lf 3440961) (lf 16107044965))) (node (node (lf 5972959257) (lf 47834058006599) (lf 136905372803241) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 5302198289) (lf 66528306159669) (lf 133051376877596)) (node (lf 7583703085) (lf 66526963769369) (lf 8657969249) (lf 15435874371)) (node (lf 8120508441) (lf 123709890928797) (lf 3277139) (lf 133057014022256))))) (node (node (node (node (node (lf 1543626759) (lf 138555109113976) (lf 1543626759) (lf 1543626759)) (lf 32439015923739) (lf 139103053652125) (lf 3490135)) (node (lf 50029725442067) (lf 56630151012359) (lf 58830516477995) (lf 3416479)) (node (lf 3288670247) (lf 6510190609) (lf 112434676543674628493180980) (lf 12482723875)) (node (lf 97318524526737) (lf 119311441764505) (lf 3227907) (lf 16912449603))) (node (node (lf 1663131) (lf 33539064504349) (lf 15101296856) (lf 3514795)) (node (lf 33537319477275) (lf 13490512009) (lf 68726792478797) (lf 102264245534736)) (node (lf 10994736874783114616866) (lf 133605361361107) (lf 1990839) (lf 117659421818926)) (node (lf 63225610002451) (lf 9150593986187843240088) (lf 3195173) (lf 126458199326806))) (node (node (lf 13892968591) (lf 139100905906333) (lf 1876195) (lf 3391851)) (node (lf 53328528777241) (lf 15772377291) (lf 1974385) (lf 100065759117336)) (node (lf 3288702989) (lf 16443482325) (lf 68727329366109) (lf 123157516910646)) (node (lf 16443154611) (lf 120410617757850) (lf 3309875) (lf 15369764960))) (node (node (lf 47832446984199) (lf 680003) (lf 66527500755017) (lf 3506547)) (node (lf 1482925) (lf 43435743043599) (lf 1666395641519816754) (lf 95667980976156)) (node (lf 792729753094504590) (lf 48934106603545) (lf 1056863) (lf 126456320278586)) (node (lf 8120623157) (lf 105181121517887267174711324) (lf 3227973) (lf 16644874360)))) (node (node (node (lf 4764917767) (lf 11584834533905444192282) (lf 6510338135) (lf 3359067)) (node (lf 1270064574820999186) (lf 127007486189767) (lf 1630361895557480490) (lf 3539325)) (node (lf 7046832169) (lf 1728595) (lf 139104664576181) (lf 15033172003)) (node (lf 132503030849681) (lf 136903762043081) (lf 3449251) (lf 13825253454))) (node (node (lf 112710479126669) (lf 8389107765) (lf 1859683) (lf 3359079)) (node (lf 121508719730843) (lf 50033081294923) (lf 110016382146554406048989228) (lf 119856431841296)) (node (lf 129205167038635) (lf 5973385299) (lf 1117025763931635894) (lf 15369355310)) (node (lf 102816619602099) (lf 52233044189267) (lf 3326245) (lf 136353804124246))) (node (node (lf 3422724115) (lf 516151) (lf 1892455) (lf 3539307)) (node (lf 2214797329) (lf 7315497035) (lf 7584161841) (lf 117657945423896)) (node (lf 12684992683) (lf 47834326425623) (lf 14020102025498824900668) (lf 128655075131446)) (node (lf 1499191) (lf 68725987057755) (lf 3391803) (lf 133055940280416))) (node (node (lf 14429659287) (lf 1745097) (lf 108807456308923179341512744) (lf 3277173)) (node (lf 1368103) (lf 13893189774) (lf 16443662547) (lf 117658213859356)) (node (lf 96218677297294) (lf 66526426882121) (lf 8658067577) (lf 136351925076026)) (node (lf 8120623145) (lf 123709890977949) (lf 3162439) (lf 133056342933606)))) (node (node (node (lf 1171597) (lf 103366643826842) (lf 6376054863) (lf 3490139)) (node (lf 12550643867) (lf 598087) (lf 129758144512202) (lf 3441023)) (node (lf 11879653513) (lf 63227623530515) (lf 9298276040563618513076) (lf 16107044899)) (node (lf 1080961228892078224) (lf 123709622493337) (lf 3383707) (lf 131955220676686))) (node (node (lf 1187983) (lf 68723570810909) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 8117414155484147122316) (lf 12175256455500821782594) (lf 132507057873101) (lf 128652524994576)) (node (lf 15772115115) (lf 5973385237) (lf 8121131097) (lf 133052584837166)) (node (lf 434227) (lf 12765570287955625001034) (lf 3162411) (lf 15369715802))) (node (node (lf 3422773267) (lf 4228309039) (lf 1612345298024710182) (lf 3342701)) (node (lf 319523) (lf 7315628109) (lf 132506990739632) (lf 15369175064)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 139104664527037) (lf 138550679928886)) (node (lf 4228309015) (lf 51133398229021) (lf 3350935) (lf 15436914790))) (node (node (lf 1253401) (lf 1876181) (lf 132506789404873) (lf 3375481)) (node (lf 56628540203047) (lf 7583948877) (lf 2007157) (lf 126454307012636)) (node (lf 3288719377) (lf 53332287332377) (lf 8658034801) (lf 14630469699)) (node (lf 335897) (lf 121510733389981) (lf 3457359) (lf 133056611369066)))) (node (node (node (lf 1269903) (lf 4094124085) (lf 6510321697) (lf 3375457)) (node (lf 1794203) (lf 860233) (lf 1941613) (lf 83572547584016)) (node (lf 58827026571307) (lf 63228026183699) (lf 2040023) (lf 100067235512366)) (node (lf 63225878454323) (lf 136904298930329) (lf 3375389) (lf 119861129461846))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 827491) (lf 3260777)) (node (lf 1261710) (lf 129207314784459) (lf 139104396091565) (lf 138548129792016)) (node (lf 4094009387) (lf 16443416787) (lf 16712016089) (lf 12214362166)) (node (lf 434197) (lf 120960977617098) (lf 3522863) (lf 133055537627226))) (node (node (lf 1237015) (lf 401441) (lf 15503777959) (lf 3482023)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 64329148555347) (lf 133051108442136)) (node (lf 11142112670088899674150) (lf 14430036119) (lf 139104597278908) (lf 119859250413626)) (node (lf 12282388631) (lf 68725987057741) (lf 3522881) (lf 16108003440))) (node (node (lf 119307280507017) (lf 56630151028807) (lf 9150634525732254580904) (lf 3187075)) (node (lf 100617059377319) (lf 7584096335) (lf 68727329415253) (lf 136349911810076)) (node (lf 3288670225) (lf 103972048106303450790821912) (lf 1056881) (lf 15704342595)) (node (lf 1531963) (lf 139103322218701) (lf 3359063) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a404c4430961 0x1e6a405c18302f2 0x20363ff87d105fe 0x203e131826908a1) (w 0x204606b80dd08a5 0xbba317c6930c5d 0x1a4c2ec48138042 0x1f341be86dc902b)) (q (w 0xfc17748178ffe 0x177e2ca85de9033 0x19ea40dc083042d 0xe4413c481d8cfa) (w 0x944127871e8723 0x208633e8622903f 0x15b2411c4630a75 0x1a422cbc5970d22))) (q (q (w 0x15b430f88258d26 0x173634985cc904f 0x37c2f5861d0b59 0x18d2415c26b1053) (w 0x20be22b882d8b22 0x208c2b688250ced 0x20c616083be904b 0xbaa419c27b05d5)) (q (w 0x7c17748358522 0xb0c41cc3c5106f 0x16a433a86529077 0x4cc0b744b18962) (w 0x20fe07b815e907b 0x21063de83d10df5 0x1bea421c69b0ad9 0x9ec17848458446)))) (q (q (q (w 0x934127873c908f 0x1034207879e9093 0x1e8420987b29097 0x48c0b0484b9096) (w 0x213e1268720909b 0x19fc2e1485184a2 0x37c0d685a50b87 0x214e03980c2835b)) (q (w 0x135240dc21d1035 0xfb42154855896a 0x21661ce842c90af 0x216e34286870c41) (w 0x30242ec39f0859 0x1bc05e485f80de 0x1d0a431c72710c3 0x219605e806d00de))) (q (q (w 0x1c7a433c047017d 0x93413048698082 0x1896313862490d7 0x150a2fbc65f0bed) (w 0x189c2fc486d873e 0x163e2c785c88bf3 0x187c2e4c6930c1d 0x164e2c985d08c1f)) (q (w 0x185a2e7c6870b9d 0x16043b045938b26 0x21be2ba87d28ba3 0x1a0a438c5810f65) (w 0x1a5c2b648738b92 0x21de1ff842a90eb 0x10b41ce839704f2 0xffc1fd827890f3))))) (q (q (q (q (w 0xe1e1c3839090f7 0xe4620a84170f3d 0x104c43ec7a510f1 0x2206021878a90ff) (w 0x1e32441c5910b79 0x10c3c448858086 0x1e82443c885081e 0x221c444c411082e)) (q (w 0x1e9420987b6910f 0x105c04f879e9117 0x11342ad488d882a 0x19f4301488f8896) (w 0x224e34985fe9123 0x16f444ac65f0d31 0x225e0b185bd8ada 0x17d22dfc5950b7d))) (q (q (w 0x7b43d745f59122 0xfd413c48998e86 0x1d0c1b587549137 0x224c30f489d8e8e) (w 0x22863438684913f 0x228e3a381ed0fa1 0x2fa452c0470185 0x11c0b548a78086)) (q (w 0x22ae3d280ec9153 0x1572456c5e304d5 0x3b2457c44b089a 0x7840b748b18fd2) (w 0x37c2c685ae9167 0x9ac0df88288b1b 0x20a602080be8b5f 0x30a45ac0a10185)))) (q (q (q (w 0x22e604e88b78082 0x1262258c4b101bd 0x1a1c30848bb8872 0xbc245ec6010c23) (w 0xa3417848bf8522 0x230e2bd87ae9183 0x1e9a462c87b0855 0x1f42463c7ab08ea)) (q (w 0x1812464c5810af6 0xb6421548cb905a 0xbac16c8278919b 0xc643dc48cf8856) (w 0x894111870091a3 0x98440a869091a7 0x235611a88158ada 0x235e3b382230ded))) (q (q (w 0x236637e82230ed9 0x236e37382350e75 0x1f2a46ec46308a9 0x189c34d48df8862) (w 0x238615484da8d37 0x1ce22c8c5910cb9 0x191232ec72706d6 0x238e33b86458d26)) (q (w 0x832472c09f017d 0x1992473c22d0246 0x1a4c33048e98cfa 0x23ae24f84d88cc3) (w 0x2fa476c49f09ad 0x3dc3dc48ef8042 0x191434148f18e8a 0x13643d548f38912)))))) (q (q (q (q (q (w 0x130a47ac49f0942 0x27405f48f78896 0x23ee02f80c091f3 0x23f63c684150f65) (w 0x169447fc67f0b05 0x47c480c0df000a 0x241604e821a9207 0x241e10c81c50361)) (q (w 0x1a1c33149098436 0x24360b884d89217 0x1352487c12302c9 0x1a1c3184911893e) (w 0x14a43d746638cc6 0x147c3d349138fe2 0x244e48989158a3a 0x136a48bc1ed0ff1))) (q (q (w 0x147c3d6491988fa 0x14943d7491b8a36 0x1eb248ec91b1006 0x24863a1891f8a4e) (w 0x248429685250ea5 0x16142c180049243 0x161616182ee8b07 0x13a2491c095017d)) (q (w 0x7b4370492589f2 0x48c39c492783d6 0x7b438f49298ede 0x1034208878a9257) (w 0x16542e9441191fa 0x174e27c85508b2b 0x23f63c4851f0f35 0xcaa496c05f0179)))) (q (q (q (w 0xf1c497c3c5067a 0xbba499c0a11263 0x3dc22b4935808e 0x24e604f83c6926f) (w 0x127249dc4470875 0x9c24e493d858a 0xb04177493f804a 0x84011849c9283)) (q (w 0x1e3420787889287 0x251e1868796928b 0x156a4a4c4b50931 0x12d42ad494b89ee) (w 0x1d1c29087d0929b 0x148428f8742929f 0x254e0d284ea92a3 0x255628e851b0875))) (q (q (w 0x255e293852b0875 0x226a4acc025114d 0xd6c49c43f187e2 0x2226444894486b7) (w 0x252a44dc3450a31 0x192a4a2c4e5093e 0x72c2ad494b8cbe 0x54c0b5495b8ac2)) (q (w 0x44c0b5414f829e 0x5bc089810492bb 0x940b7411382d6 0xbbc1ad841092bf) (w 0xd6e1af80c3004e 0x2fa1afc1a50415 0x1a1c3234961804e 0x30c1ae83c68c8f))))) (q (q (q (q (w 0x25841798411013e 0xbbc444435b86b6 0xb0c444496386b6 0xd6e4b1835b1096) (w 0x247219fc33f0655 0x1922425c9130862 0x139424486650cfa 0x22262ca82088ccb)) (q (w 0xd6a48ec47709a9 0x10344404887910e 0x104620882e3110a 0x136a440c30d0ff9) (w 0xd1c2b0488582e2 0x259604180bc92c7 0x8c1e3835d0179 0xd6c208835b003e))) (q (q (w 0x19fc2fd435b910e 0xc84208c5e306bb 0x118422845fb84d6 0x17ce33f85f2910f) (w 0x109a4b3c4f90f39 0x5dc35c496987da 0x5640bc896b8e6a 0x202e405896a92db)) (q (w 0x109a4b5c4a10aa5 0xa8c216496f8676 0xcf4213497184f2 0x18ca4b9c2790676) (w 0xfac13c46338cfa 0x25de1a1827892eb 0x11fa0cbc0e7032d 0x25e626a84d90232)))) (q (q (q (w 0x25ee1c1838904f1 0x10b24bec39b04f1 0xfa44ba497f92f6 0x260e34386009303) (w 0x5ba4a2c9450911 0x10b41ad4985826a 0x159c4798552930f 0x262602382f291e7)) (q (w 0x178a4c5c38b0859 0x23fe135800511fe 0x26363cd84150f81 0x1d024c7c037017d) (w 0x1b424c8c745082a 0x1ef24c9c6cd082a 0x1e224cac6af0606 0xe461c8878b0826))) (q (q (w 0x265e3d284170f21 0x1c9a4ccc3450ab5 0x1bba4cdc725082e 0x1ca24cec79f0112) (w 0x1b424cfc7270826 0xbaa4d0c6cf0826 0x117449d49a38582 0x2696413842488bb)) (q (w 0xedc4d3c6110d29 0x15cc1e789a98ada 0x14a421d49ab881a 0xabc47f443b8a4a) (w 0xf0c01383be855f 0x130e16e84c2935b 0x26be40f857f0ad9 0x26c6247820709d5))))))) (q (q (q (q (q (q (w 0x26ce23084f70a75 0x524dac4a10911 0x11d426d42a7854e 0xc6c18888fe936f) (w 0xe741cb82789373 0x25f61ca897c9377 0x136c26a81550985 0x26f612e84248987)) (q (w 0xedc325865f0c29 0x852325c2b5091e 0xeea4dfc1c70396 0x25740b749c1879e) (w 0x20de013883692bb 0xdac27c89bd0aa1 0xee43078424937b 0x139431386668c1f))) (q (q (w 0xbfc39546678c2e 0x2e601b80b89387 0x1cea4e2c3010d45 0x15dc2b78735096a) (w 0x180c4108424938f 0x272617f87349043 0x272e1e7873b096a 0xae01b802b0095)) (q (w 0x181a4e6c3c91349 0x15b234dc56d0d36 0xf8c4d246958d2a 0x1cec12186e6939f) (w 0x2024e8c3cf07a2 0x1a524e9c6c500be 0x15344eac6850d0e 0x27661e789a493af)))) (q (q (q (w 0x1b122f6c5ed04d5 0xd5403c80818102 0x1a1c3108601084a 0x1cec1e7854d0d0a) (w 0x13dc1a2850d0692 0x1a1e4e5842480f3 0x17c342898306a9 0x1cec1e780790a9a)) (q (w 0x1caa03cc4f70a1a 0x225431a4685884e 0x1cd423184510ada 0x260e03886c4912b) (w 0xbba4e5c0430185 0x8424e49db8072 0xa4c17549dd89e6 0x181a4f0c52513bf))) (q (q (w 0x17c1aa49e38c4e 0x1a5c33e80c10c06 0x1c8234bc4150ada 0x277434b8253026e) (w 0x149c38f84f5093a 0xbe403389b88d2f 0x181c1aa835105ea 0x1c0c39188430c4e)) (q (w 0x279e14189e58e5a 0x241439049e9882a 0x124c4f489eb84a6 0x149c38f869709e6) (w 0x105424f865d00f2 0x109a03cc7270506 0x10b21a2c345068e 0x2fa34bc6c5072e))))) (q (q (q (q (w 0x13d627a89dd127e 0x181c1aa80630d2d 0x105414188430c4e 0x13d4279849313d6) (w 0x146c03c872b068a 0x278439285250e4e 0x149c38f87310e52 0x13d62ca869c8927)) (q (w 0x10b234bc56d041e 0x1cac24989dd86c2 0x1c94292851b00f2 0x24e4398872913c2) (w 0x124e32e868480f3 0x124449f8023017d 0x278617f87248923 0x1a463498691135d))) (q (q (w 0x172a03cc49100f1 0x8b437344918bc2 0x26be216872a8b97 0x82a249c3610925) (w 0x197c30249e9845a 0xd84213465f86aa 0x1e6291807893d7 0x1e44e3851b0e71)) (q (w 0x27b601e86a280f3 0xbfc4f7c42b0e55 0xb6c29289df0e4a 0x9e425b873505ba) (w 0x1e6291872f00f2 0x20c05380b30dcd 0x154c1dc80a7843a 0x187c34186130d0e)))) (q (q (q (w 0x17fc30186930cfa 0x180e392828306a2 0x9ac314867f0bc5 0x178e17d8503086e) (w 0x19dc31b882308a2 0x17fc30386930c4e 0x17fe141846306a2 0x19c2343c72f12e5)) (q (w 0x9ac28385eb0c3a 0xc2429d83050382 0x15f6231857d0cee 0x17fa349c46308a1) (w 0x179c13545ff85ee 0x266c24985fe8bcf 0xb744ef873b0e4a 0x1c0c39182db0976))) (q (q (w 0x1c9c39884810e5a 0x124e39a8739138e 0x15f22ffc1511279 0x17fc26285450d22) (w 0x1c8c32e82ff0e4a 0x1ce439a872f0e5a 0xcf44cf86850e62 0x9e419683270676)) (q (w 0xc3c26e872f0926 0x149c291807909e2 0xbca249c51b0a4a 0xa4c162849d0042) (w 0x127c32e83cf0c06 0x1ce44e387270e62 0xcf4394899f0d0a 0x9e419383410676)))))) (q (q (q (q (q (w 0x124c25a84b70e76 0x148c292851b09e2 0x1e63978079061e 0x126a179c50b0ab5) (w 0x277a19ec11b055a 0x142e4f08493857a 0xefa249c49304f1 0x1cd22bec2bf07d6)) (q (w 0x270c39a450b8a16 0x17ac13545ff8e4a 0x180e34c856c8bd7 0x114422b810b08e5) (w 0x1a4606a89ec8d0b 0x33443180910dcd 0x104413546998696 0x114423084d48823))) (q (q (w 0x185e3138616927b 0x15b24b9c0a3078d 0x18dc44344f589ea 0x181e303862709aa) (w 0x1cc2443c8250e69 0x221c3984895912a 0x270e4bc8734910f 0x9ec18689ed05e1)) (q (w 0x125a4e3c735112a 0x27c624c89ed8052 0x10944e080a70aa1 0xf3c31186130d12) (w 0x13d627a820a814f 0x1a2639886930e69 0x260e49581fb1305 0x103c41883e90e55)))) (q (q (q (w 0x1cea4f9c727133e 0x27d61e483cf0ab6 0x197a4fbc0830771 0x75e344863503ae) (w 0x18d62b689a70771 0x197e21583430859 0x13cc4ef84951209 0x1c7c129872113e2)) (q (w 0x149439a89e10a4e 0x125632f872b00f2 0x12544e3842f13e1 0x197c395873513c2) (w 0x25e403c851b0e72 0x125628d80790e5e 0x75c21788cd092d 0x178c44a41d78e3e))) (q (q (w 0x1cb43818723110e 0x13ce39a87310506 0x13ca2f1c87b0ab5 0x12044ee84f383ae) (w 0x1cc439282830592 0x124c2f1873b12f2 0x1c9c293807909ba 0x9e428d87390a4a)) (q (w 0x142a344c72f092a 0x9e4344872b12f2 0x149403c872f092a 0x27cc24944958a36) (w 0x2092285c72f1336 0x1c9414189dd03ae 0x1cd41a282790926 0x1c9c29387310e5e))))) (q (q (q (q (w 0x125427b851b0e72 0x25e403c85250a16 0x75e03c851b0e5e 0xd241a380a70e75) (w 0xb0413c87290a1a 0x19f417f8725057a 0x13dc39788230cf6 0x1cac32e89c3055a)) (q (w 0x1254276849703ae 0x1ce439880790e5e 0x29e292850b0a36 0x1ce405385771385) (w 0x148c03c872f0a36 0x75e23a84d4814f 0x2f41a2c01f0181 0x125634d8350868f))) (q (q (w 0x1462276c687014d 0x113428b450b889a 0x130622584c08a1b 0x11fa262c44b0989) (w 0x113444d447f8892 0x49e06c81268a2f 0x11ba28cc5771045 0x1114283446f8882)) (q (w 0xae613282b88a0f 0x4a215bc265056d 0x1104238412981b2 0x11ce220847288e3) (w 0x1412284c4450a11 0x36c0d54505888a 0x3ee06b80fa8357 0x12ba259c4430965)))) (q (q (q (w 0x99c19144af8886 0xc8613383208647 0x3f2092c0d90249 0x98c14540fd81ae) (w 0x10d606e84348517 0x10da219c0dd0865 0x1044c2443781ba 0x19f620689c08cf7)) (q (w 0x6b22c2c0430b09 0x36448141ad81b6 0xabe13282ae8d0f 0x26e2344c40d13b1) (w 0x1034307482384ce 0x226e13688ce8c1f 0x12466c57511a9 0x162c00245898b12))) (q (q (w 0x162c380048b17 0x37a2c3c5a501bd 0x16a406f45a58b4e 0x16a62d580de8b4f) (w 0x9aa06fc5ad01bd 0x17a413545ab8bca 0x15b634e856c84d7 0x168a2d0c6270b41)) (q (w 0x19fc31445a38bc2 0x178633f85ee8b5b 0x166a2ccc67f0b31 0x19fc2d8459b8cfe) (w 0x16de33f85b68b63 0x19aa2e2c6810b89 0x1a042d245e58d02 0x16ae34085aa8b4b)))))))) (q (q (q (q (q (q (q (w 0x19b22f4c6750c79 0x19d400245ef8cea 0x169e33a85a6800b 0x18fa2f3c6750bcd) (w 0x19642d446278cb2 0x9ae32c826a8b53 0x17aa2c4c61d0b11 0x175c2da45eb8c3a)) (q (w 0x162e2eb858a8b6b 0x10ca21ac2690869 0x9a421b443384d2 0x10d621f8434886f) (w 0x10da219c43f0865 0x9544734437887e 0x175e2b9868884ab 0x114230ec2751135))) (q (q (w 0xd942f546299196 0x27ac279463d86de 0x15bc16c828312f2 0x125c39d899b0e4a) (w 0x178c39384930e72 0x13bc292851b09e2 0x13b413982c90a4e 0x120426e872f0e62)) (q (w 0x124e29180a700f2 0x554070847f09b5 0x2244f4447f91ee 0x134412d854e89db) (w 0x180c34a85911142 0x13c6200842a89df 0x1cea279c3c90855 0x184434a45e390ee)))) (q (q (q (w 0x196615a89a88c7f 0x20aa335c29d1055 0x1542336c46708d2 0x165c2ec45cb8b96) (w 0x154440d83b88ceb 0x165c34a86830c22 0x1a0602182f08cff 0x9e2344c2bb13bd)) (q (w 0xba234ec72f0cbe 0x149c40f45f58bea 0x3e417d88229037 0x18cc30b8455076e) (w 0xa0c40d88751086 0x1cd43928463056a 0xb7416c897913be 0x1c0c396872f0792))) (q (q (w 0x1c9c293871f0e62 0x1a74164851b0e72 0x1ccc3948525133e 0x25e207cc42b0926) (w 0x1cec39a8493897a 0x1ce4397856f0aee 0x10aa40dc69d0a36 0x206c07c889b87d6)) (q (w 0x22f41de40f98d3a 0x136c0aa88f69037 0x252c301415589aa 0x232e3998735136a) (w 0x233e2af81570981 0x163246ac093042d 0x72402e48e78466 0x6b202ec0b1016a))))) (q (q (q (q (w 0x48441540b1821a 0x7264d984d4816b 0x65247bc4a10e69 0x13642b0847902a6) (w 0x1b9a481c4bd09aa 0xc3c1e14905812a 0x3e629180f8930b 0xd5a4cdc8730771)) (q (w 0x185c31b499f80be 0xad41418451076e 0x5c44758552934f 0x236c34a88cd1142) (w 0x2244cd85509353 0x120c2a649b9845a 0x198445083b709ca 0x13e433b86790b92))) (q (q (w 0x19e614982f08907 0x270e4ef89c18046 0x154427684e30771 0x242c0cc84e889c7) (w 0x131233fc6950cfe 0x271e24b849d02a2 0x2064c181fb0101 0x190a4c1c4f709c9)) (q (w 0x17ac32a49d98b16 0x27ce0a589e1895e 0xd44244894b0c09 0xc6415a82830862) (w 0x146447189b493f3 0x1c7a471c4f90862 0x221c0f889fb8a56 0xf644dc49fd89f2)))) (q (q (q (w 0x12b4255882a9373 0x2806041892c93ff 0x156a467c8cf0ab5 0xb044e34a038a22) (w 0xf6404484e2938f 0x28160e5856089c7 0x85a0e5c1cb0a15 0x184a503c0830332)) (q (w 0x199c1db4a0991d2 0x282e09b849a8ccf 0x1a3426188f70a99 0xedc29d861708c2) (w 0x282c39982b50906 0x1c9c18c89b90e42 0x1cdc27c85450e5e 0xb741e4873901f2))) (q (q (w 0x1a7420086e705b2 0x1ccc15a88e28907 0x1cc44bc84970e6a 0xb6424185290876) (w 0x3e439b872f05ba 0xd8421587390d3a 0x1ca4392869d0bc6 0x72c2b0443b885a)) (q (w 0x50c25941cb8ab6 0x3b2241c48f0912 0x27442b045e38e5e 0x279c393468d8792) (w 0x148c292871f0e62 0x1c9439b88e38a4e 0x1442c548f78e52 0x17b44e8c2b5077a)))))) (q (q (q (q (q (w 0xedc13e8285079a 0x2244308835106a6 0xcb415a88750d2a 0x12f425a82790e66) (w 0x1c0c391872d0e5e 0x7ec4e9835293cf 0x72c1a488751122 0x279c26e83c913ea)) (q (w 0x1cac39287390632 0xd4417283b693a7 0x21d434a88910c22 0x72c1a480809417) (w 0xf2439c84dd13ea 0x11be088846e93eb 0x10c426f8a0d8a76 0x194c2418875103a))) (q (q (w 0xc542d585e70c76 0x1a5432382b50cb2 0xad421884888907 0x283e24f84b50e66) (w 0x1c9c29489f50e62 0x191c17f873513a6 0x274e392872b0d2a 0x12d44bc852b1255)) (q (w 0xbe417a84830e66 0x1cec391872d0e5e 0x27d639c82ff0e6a 0x27d2508c3191415) (w 0x1c9439588f713a6 0x9e247bc73b0e52 0x1584202c405080e 0x20c01880ba93a7)))) (q (q (q (w 0x2040e6855c9427 0x6442f18261043a 0x136435181710326 0x1cd450784230602) (w 0x191c294873105fe 0x1c942b686950bbe 0x20639c865d0e52 0x73639b85250cb9)) (q (w 0x1cac47b873b0102 0x23de2c686568103 0x15724fac36113e9 0x33427b86e7048a) (w 0x64423085e30a76 0x1a8c26c84d50326 0x21d44d2881d0602 0xd0c4cc4a158e76))) (q (q (w 0x27d64fa872a9333 0x1c7c393828513c9 0x17b429385250b16 0xeec02c82f905ea) (w 0x1cb434a86590c22 0xcb415a87030e46 0x1e425e873304f2 0xe8a02cc3610e5e)) (q (w 0x1cdc02c89990a4a 0x1cec392872b13ea 0x16639480810bfe 0x279650785290e61) (w 0x2794393831913cd 0x72a4f3c6950c8e 0x13744f389f59332 0x238c39249e786c2))))) (q (q (q (q (w 0x279c39b83610e52 0x2042ff80590792 0x1cec39487250e56 0x2064d883bc80b3) (w 0x120e17c82f50905 0x1b122ffc4a10a99 0x52c25746998d32 0x12ba471c54d0aa2)) (q (w 0xbd44f944af8ca6 0x24aa4d8c54d0aa2 0x1974495c7390a5a 0x1cec25a8a1493cf) (w 0x2446230891093e7 0x27cc27c853b0a9a 0x1a544508875103a 0x44425480de93e7))) (q (q (w 0x14ec2a68551037a 0x120c18a84f90bd6 0xbd44f987330cb2 0x207445089e705f2) (w 0x1c8c39688750d2a 0xbfc39a87390e06 0x1a6606986988907 0x1cea4f3c41b0905)) (q (w 0x9bc0e549e593ca 0x1064171805980b2 0x13741d689e50e76 0x12d44e8873293cb) (w 0x17b402c87030e46 0xd4c1a8828504fa 0x191c4f287270632 0x210c34a89e30c2e)))) (q (q (q (w 0x106417187230e5a 0xf341e484dd075a 0x120c1e7873b0796 0x1664f382ff0e6a) (w 0x135213ec5250e6d 0x1640e64483854a 0x9f602c827c839b 0xd5422b800d0b05)) (q (w 0x17ac456862b086e 0x21d4448863305ea 0xa0c50583110636 0xa54291873113a3) (w 0x1c8c396848100f2 0x1c9c02c87370e06 0xba203cc1cd04fa 0x27961428355000e))) (q (q (w 0x17e417c82f51046 0xad443a88431122 0x1c0c39680790e66 0x73413e87271416) (w 0x274421c873080f3 0x1204053829513e2 0x1cdc38187230e5a 0x160a053ca0b061e)) (q (w 0xbe417a88ad13ca 0x21d442188910bf2 0x1e40538733056a 0x1c9c505831b0622) (w 0x1c0c391872d04fa 0x125a03cc1cd00b2 0x70428340a78872 0x148c39b43118a76))))))) (q (q (q (q (q (q (w 0x16602c831b8e62 0xec44f282f91045 0x210c44885f906a2 0x1c9c02c828310ea) (w 0xf34381872d04fa 0x1ca202cc1cd00f2 0xc3c03cc3c9135a 0xa0c43a889106a2)) (q (w 0x1ce40e4855a839b 0x1c9c02c81cc8393 0x11bc18841cd8cba 0x16ac2f5863b0ce2) (w 0x37a13ec875103a 0x6d4118846f83f2 0x5c40c985e304c2 0x122a283c7030e5a))) (q (q (w 0x61409e820909c2 0x8fc390826103f2 0x178c27b855f043a 0x136c23084790a76) (w 0x170430d83e70a0e 0x1cb42d585e70bd6 0x1a8c26383c90e46 0x7544fd41858a8a)) (q (w 0xcc427483530a0f 0x1ccc18d818509f6 0x177c39884bf096a 0x23a4448856d0b2a) (w 0x1a543238875103a 0x1541914185893e 0x2832191c35106aa 0x16ac31d831b09f2)))) (q (q (q (w 0x107c0c2873b07b6 0x1cb417c82f50602 0x1c9c02c87390e46 0x20740e684c70cba) (w 0x1944fd418590ea 0x274604a80ba8b83 0x5c429d854b04c1 0x107c26a84d908c2)) (q (w 0x21d440e856d0bbe 0x21d440e8a0c93cf 0x17c01889d093e7 0x1cb44f3827c93a3) (w 0xb4439182f9098e 0x16ac31d89f284fb 0xf7c27c82f913cf 0x1cb413e81c90e76))) (q (q (w 0x19741e487390e46 0x21d440e81cd098e 0x72439d41cd830a 0x20740c281cd07b6) (w 0x61632e83c910ea 0xf0a0e6c4110645 0x18ec506427d812a 0x8c1e243238b56)) (q (w 0x186c1f349f3817e 0x141c27443e78bce 0x6160c289c88a0f 0x139c272805b0641) (w 0x12dc15f84968643 0x153c0a482608c37 0x107c0fa80df0466 0x119c2f587030e5a))))) (q (q (q (q (w 0x1cb427c853b08d2 0x20742b685df0e46 0xf7c34a88a110ea 0xca413e446987b6) (w 0x27ee1f186e70792 0xbe417f846913cd 0xf6c1ef87230e5a 0x1ce44fd873709f2)) (q (w 0x11a60c280590e52 0x1224156809f0789 0x1ccc29487310862 0xf240e4849f096a) (w 0x191c43a881d030a 0x1ca4234873b0d2a 0x1e20e4c9c900b2 0x72439487370652))) (q (q (w 0x122203cc059030a 0x1e20c2c2d7059a 0x17a432940798836 0x1c8c39688fe8393) (w 0x13ec28342cd8e06 0xa1439885c1059a 0xc3c1a883530506 0x23a417c82f5135a)) (q (w 0x1ca439c88751122 0x1b9a166c72700b2 0x1cec194c3f9019a 0x26944508625137a) (w 0x1ce416686951086 0x1e439380590e52 0x11a62c68642859b 0x1542283c2cd0635)))) (q (q (q (w 0x170634a88a104ba 0xa0c2e085030399 0x1ce4391872d0a0e 0x2694166872700b2) (w 0xbd417c88751122 0xab41df41cd80f2 0x33437389d105d2 0xa0c1a88355061e)) (q (w 0x21d444889a50636 0x1cec19488430bf2 0x1c9c16689a5039a 0x73603c80590e52) (w 0x73403c86991349 0xb3642d8424839b 0x1954471431b8aa2 0x12044d843298bd6))) (q (q (w 0xdd41bc87230e5a 0xc82281c4f9098e 0x1ccc21884a70822 0x23a4450854d0a06) (w 0x14a439888750d2a 0x1c8c396873709f2 0x14941ba836b06f2 0x73402c865d00f2)) (q (w 0xb1c24b40798e72 0x12d4294893b0823 0x17f417a826a8a07 0x14dc391872d0642) (w 0x23a429487310862 0x1cdc281873310ea 0x19741ba836b06f2 0x1643948739039a)))))) (q (q (q (q (q (w 0x197429280790e76 0x13e42ff4059839a 0x16602c89c880f3 0x21520e6c2c70789) (w 0x25c10c45038552 0xcac2be4507826e 0x1644f7453784e6 0xee410185508afb)) (q (w 0x23a430888a109d2 0x17061e488750d2a 0x15f41e483ef0b95 0x16439586951142) (w 0x1ce439d873709f2 0xc642e0842a8b97 0x1cdc27c85cb0e52 0x1cec02c872b0e72))) (q (q (w 0x22522e0c7210e4e 0x21aa2e5c7310506 0x1c7a2f4c2250cea 0xd5436280630a4e) (w 0x22442168361073a 0x148c398828310ea 0x16439580f90e4e 0x15422e0c5c10bff)) (q (w 0xfbc34a88a111b6 0x164395857d0792 0x1cec39c873709f2 0x15f41e4867e8d33) (w 0x1c9c34c87290632 0x170439c873709f2 0xa0c1a845c18e76 0x17062ff85c08cff)))) (q (q (q (w 0xd841ce89fd0d89 0xd522ffc73b085a 0xe2421646998506 0x23b221dc43b112b) (w 0x11dc0aa48e388c2 0xfac21d447784da 0x1704171869d0afa 0x170444a80590e56)) (q (w 0x10b22bec0590e56 0xa1415745c18a06 0xd4c1ab8365050b 0x20c04380bd00be) (w 0x224430883b9076e 0x1cb418c88750d2a 0x21e14a87390e06 0x1ca404388950e4d))) (q (q (w 0x21ec20183ed0dce 0x15f4397842b0792 0x21e39b80590e56 0x1a6244ac32b1359) (w 0x2f4398869980be 0x18441dd80830a46 0xad443a86951122 0x17041b087270e66)) (q (w 0xf24171842d0876 0x3e421583ed0e52 0x15f402c872b010e 0x170602c89ae8877) (w 0x7c403085b501f5 0x11541aa862d03fa 0x172c2318283086e 0x1ce424085230e62))))) (q (q (q (q (w 0x18cc448808709ba 0x208a030c73510ea 0xad432c89e505ee 0x1c9c36280610e66) (w 0x17041b08389073a 0x21d430188910bee 0xf2414a87030e5a 0x3e421583ed0e52)) (q (w 0x15f402c872b010e 0x9f202cc43b0e6a 0xd443738061861e 0x21d44d2889107c6) (w 0x147439840878506 0x2f4187899e83fb 0x6944f4427d8786 0x28404a87210dce))) (q (q (w 0x148438f827d0106 0x21d434a88910b9e 0x1640fe80590506 0x2f213ec73b0e6e) (w 0x137c1ab805f013e 0x17ac19486410d0a 0x22841b1836905ea 0x1a544d288910c66)) (q (w 0x1474398828310ea 0x14c4391872d098e 0x10ee4e4848100b2 0xfce1fb83f304f1) (w 0x2f402f842306a9 0x224406686e7012a 0x1474398828310ea 0x1cec1e4843b00b2)))) (q (q (q (w 0x9f6395827d0e6e 0x49e2d385b9024d 0xfde393851f00b1 0x344351427d84fa) (w 0x218c05f86c5006e 0x272425a81d68877 0x12d420844df80b2 0x1ca426f893b1392)) (q (w 0x9f6394872b04fa 0x1222208c51d00b1 0xc84156857d8a8e 0x21c04a835d078a) (w 0xf6c20d86e7115a 0x1ca4391872d07c6 0x191c43a88e90862 0x21e17a82f90d2a))) (q (q (w 0x1cea1aec09513e5 0x21c1ae86e71352 0xbfc39a873b0e52 0x21e39984110e62) (w 0x16d6180898f0d45 0x9f439580870e6d 0x3341ae86e6810f 0x172e01880be8b83)) (q (w 0x1cac39485c1010d 0x170625e855a810f 0x13ac431c30f1359 0xc3c156894491db) (w 0x1c7a4a2c3c3078a 0x1c844cfc1a50a42 0x191c47689450142 0x10c443a869511d2))))))))) (q (q (q (q (q (q (q (q (w 0x164399851d0e62 0x9f404387290e6e 0x1b9c4cf89e8810f 0x20c05080950e42) (w 0x173c39d80590b6a 0x1a6405e427d8d2a 0x33437380950876 0x15542a145b58846)) (q (w 0x23b623d84d50d33 0x269417f83610e6a 0x22442da80590792 0xfc4208873110ea) (w 0x1cdc397808704fa 0x9e2043c7290e56 0x9e213ec38f070a 0xefa1c2c3a10732))) (q (q (w 0x89443545b58656 0xb942be8320933f 0x157a2bec6850506 0x8524d4c513047e) (w 0x147c39341b18362 0x26c62168086935f 0x26f62c385b70249 0x272643a88e909c9)) (q (w 0x1cbc4e8c89b12f9 0x21c02c89b10e52 0xa0c4968356810f 0xee4041851d0e62) (w 0x16442189e30c2e 0x1cdc04383cf0632 0xfde1fb872b0e76 0x1caa4d8c46108a9)))) (q (q (q (w 0xd4226fc3f709be 0x26bc18c82830836 0x210c4f180590e56 0x137c3988737010e) (w 0x279e230885493cb 0x3417f84550e6a 0xda41b18051055e 0x28441dc83b706ae)) (q (w 0x1c0c39683190506 0x18cc421861713c6 0x26bc39b808710ea 0xfdc26f873113ca) (w 0x109a1fbc0590e56 0x9cc34e44df8792 0xf244fb49e584de 0xd5c02f8427017a))) (q (q (w 0xa0c42189e30c2e 0x21c18c851d0e62 0x26bc02c83f70e6e 0xc644d749e980b2) (w 0x1644f9c65913df 0x21c1e787330e6e 0x27de4f4872b0e76 0x27ee12282470bc5)) (q (w 0x1c84040831f0b15 0xf341e5868d0bda 0x127c38187230e5a 0xa0c4d749fd8912) (w 0x1c844f78080935f 0x10c4244849f0d1a 0x23a4323851d0e62 0x210c43a86950c2e))))) (q (q (q (q (w 0x27a439982b50e6e 0x1644fb872b010e 0x1ccc39b805913e6 0x24f2040c08713d2) (w 0x191c244849f135e 0x21d434a88cb0c66 0x1cec20887310862 0x27a439982b50e6e)) (q (w 0x1962346c059010e 0x20439b831909be 0x2064f48733010e 0x20426fc5290e4d) (w 0x1a140e484b28103 0xa7c16984c90286 0x191c2288489091e 0x26bc43a86950c66))) (q (q (w 0x151404087310862 0x27a439982b50d1a 0x21c02c85310e5a 0x34c36240818e6e) (w 0x175c50887270726 0x2041b08059079e 0x72639b80870e56 0x19fa346c0d30849)) (q (w 0x1a34395467f8632 0xe4c36285970c3e 0x278c33f87270d1b 0xd8420887311086) (w 0x1640408737010e 0xa1c13f89fc927b 0x27f24d7c431056a 0xba422b82f90012)))) (q (q (q (w 0x72439d893d135e 0xfdc39982b50862 0x185c31988e90c8e 0x210c43a86950bf2) (w 0x21c39584110e62 0x1a6c33f41c98e6e 0xe2c39381fd07ef 0x21c04083610392)) (q (w 0x1b9a040c0590e6e 0xf241e8855f13f6 0x72624f855c810f 0x7f616e82db077d) (w 0xbca1dfc4bf0ab9 0xc9c1f88279097a 0x16428d808085e7 0x206156883280b3))) (q (q (w 0xc9e18c89ab06a2 0x2fa208c22d09c5 0x2041db44e3807a 0x20644985c906a2) (w 0x185c1a98a010771 0x241421d483393c6 0xe4c36289a5018e 0xc9a21dc3610696)) (q (w 0x9e2193c84313c6 0x2542714905896e 0x31c06886e70d46 0x164193872481a3) (w 0x9e2193c72706c2 0x1b141d083990d12 0x1c9439789a501a2 0x277a49ec36100b2)))))) (q (q (q (q (q (w 0x20c24d7c2eb0546 0x24f439448318676 0x1cec28e851f064e 0x1a32193c7370e56) (w 0x20cc421468d86c2 0x1a3439388338632 0x16d2346c3610e6e 0xfc413c893d8576)) (q (w 0x26921ccc3a10732 0xd8402c872501a2 0x1ca421d83990d8a 0x164392872f0d1a) (w 0x24e2068c3270e56 0x17cc15c4327861e 0xe6616582b9915a 0x139427581bb0a11))) (q (q (w 0xda41b183988743 0x2062e48081076e 0x9e21ccc2731279 0xae221dc3f11406) (w 0xda41b183b7060a 0x1cd434a88330c22 0xc6402c87230e5a 0x1a3627b85428573)) (q (w 0x127c04086830a9a 0x1cb44ef849708f6 0x1c9c02c87250e46 0x152413040818902) (w 0xb4c26c832902e2 0x270a194c4c7093e 0x147c28e893988f6 0xd8c194854d0d1a)))) (q (q (q (w 0x1884341842506d2 0x186430885c90bbe 0x1cb404082ad076e 0x255402c87250e46) (w 0x120415c83190e5e 0x1cec28e851f0e4e 0xca616282ee8103 0xb1424b46198d22)) (q (w 0x1864040868d896a 0x255402c87250572 0x120428f87270e5e 0xa2403383568103) (w 0x69c15988ad0b06 0xda41b184eb076e 0x20cc44888e90c22 0x1ccc21888750d2a))) (q (q (w 0x1c8c39683190102 0x1c7c28e87310e06 0x20628f87270a42 0xb04159c8130939) (w 0x18661f983c48573 0x255402c82b90e49 0x34404087290e5e 0x150a15cc72b0e6e)) (q (w 0x21d447483271306 0xd3433783a0864f 0x13241b1845104d6 0xa94193434d884a) (w 0x16439289df05d6 0x1b9c1fc835c864f 0x10ec14a834d019a 0x122439d849f0946))))) (q (q (q (q (w 0xc9c15682bb1196 0x1c8c396872f0e6a 0x1c9c29880590e4a 0x21d447486330862) (w 0x165c30f86950c8e 0xc9e39b87330e62 0x120c2da869902a9 0xbac136826f08f6)) (q (w 0x674273434d93be 0x129c2f580df0a02 0x3cc140832d0e76 0x114c22882790876) (w 0x50c26a846108f6 0xaec244848f093e 0x1cbc193834d055a 0x1c9438187230e5a))) (q (q (w 0x18cc218872700b2 0x1a54323887511d2 0xae439b87330e62 0x147c38f80810e52) (w 0x1cac068851d0a42 0x3c14540818e6e 0x72a068c35306a2 0xaca145c2790976)) (q (w 0xd0c41842b3858a 0xb1616088388573 0x1294268813d0915 0x114c2f5810901be) (w 0xc2418284fb09fa 0x1cb439a888708c6 0x196c21887030e46 0x191c43a86330b2e)))) (q (q (q (w 0x1632193c7310d2a 0x24aa0c0c17d0302 0x2584177434d8102 0x209c212869106bb) (w 0xd3432e80590e4a 0x6b2040c72b0102 0x9ec228434d836e 0x19c428244838992)) (q (w 0xb644bb44a78bd6 0x125613d84949027 0x20c60e18335094d 0x153201cc0390651) (w 0x1352418c5531062 0x11ec0aa483385b6 0x266413c483984f2 0xbc2465c4b50a06))) (q (q (w 0x20d614888350046 0xe8e13682730745 0x55223fc2db08fd 0x11fc4bc492b9066) (w 0x25de25a84d888ff 0x260e02c86810e49 0x146c292865d1349 0x12c00e82ee93d3)) (q (w 0x1a8c4e180130d22 0x27a406986c501aa 0x1c9404085230a4a 0x19c200ec72b00b2) (w 0x11840aa40818bd6 0x27a614f84508d23 0x1c9400e83c90589 0xa7c19142c580b2))))))) (q (q (q (q (q (q (w 0x1cd2191c6770a76 0x10c46049ef861a 0x1cbc19282791183 0x2541e282bb0786) (w 0x1c941e483e30dce 0x1cec1e7872900b2 0x1a024f9c72b003a 0x1841a889f784f6)) (q (w 0x27cc393884313c6 0xf8c37380590e4a 0x1cac39d83cf0e52 0x1cac20d801d0792) (w 0xf417849f3803a 0x16401c87249403 0x1cac39a830d0d46 0x114c00884508073))) (q (q (w 0xec424489fd0992 0x151421883270742 0x191c42186170e62 0x21d431986951216) (w 0x1cd418485eb0ce2 0xf341e587230e5a 0x1cca193c01d0e56 0xe64f983270072)) (q (w 0xab4193c04305dd 0x118426a849f0912 0x18cc340827b08a2 0x10c434a88750c8e) (w 0x24ec01c868d0e66 0x1ca439b84df0e62 0xe602c872513e6 0xec600e841b0e55)))) (q (q (q (w 0x178406840398072 0x87413044df915a 0xc2434d84de93fb 0x164391872d0e6a) (w 0x741e583cd09bf 0x1cdc01c83190e56 0x27f2501c44f0e52 0x19a426b85df02e2)) (q (w 0x13dc4fd84e508f2 0x12d44a6842f0ac2 0x1b9c1e48a030d1a 0xc64395801d07a2) (w 0x1c9439487370072 0x2802334c9f300b2 0xd4435189fb84f6 0x1cd442189e3061a))) (q (q (w 0x1c94334893b0d1a 0xc6439589f300b2 0x19a639487370072 0x72e13984bd0395) (w 0x21c4fe84791109 0x177c19184f70abe 0x9ec1a886091126 0xf24391872d0d02)) (q (w 0x137c28e8739098e 0x741e683cb089e 0xe439b87290632 0x164392872b13e6) (w 0xa0402988fe810f 0xd4c1a884eb001e 0x210c34a89e31216 0x1ccc04387310862))))) (q (q (q (q (w 0x1c0c391872d0cd2 0x1cac00e83cb079a 0x1ca439b80390632 0xe600e872b0836) (w 0xf244314087858a 0x260a162c039003a 0xb142948727092a 0xb1428e865c858b)) (q (w 0x2512162c72b0a52 0x1a54323890b106e 0xf2404387330862 0x1c9401c89f3003a) (w 0x1cdc162873100b2 0x21e29289c28073 0xd441aa80671045 0x21c14a868104f6))) (q (q (w 0x1c7c393884313c6 0x1cb429385230a4a 0xe402c87250e06 0x1cac00e8729079a) (w 0x20ec39240398762 0xe400e83c900b2 0x76395801d083e 0xd4201cc31906a5)) (q (w 0x244424440878632 0x13e444342c588a2 0xec6215801c8647 0x10b420fc2a30d01) (w 0xec4200869d092b 0xec602c8725003a 0x137e1db88bd06ad 0xc8a304c69b010d)))) (q (q (q (w 0xe2c148873912f2 0x1cbc02c8725003a 0x1824393432386c2 0x187416e827b0646) (w 0x10ac1b0840b04da 0x1c9400e89e5085a 0xec439d872900b2 0xec62c9820c8647)) (q (w 0x744bd82bb064d 0x182639780590e4a 0x1a744be85ff0e71 0xc8c397801d07d6) (w 0x5522ffc01d0856 0x1a7415482a31346 0x5541f5893c82ab 0x744f286090bfe))) (q (q (w 0xc8c26e80590e4a 0x1b120aac01d085a 0xe74154c73903f6 0x55439b80f90736) (w 0x231400e842d003a 0xa2a07cc01d0e5e 0x107c07c415590f6 0x231202cc0590e4a)) (q (w 0x16421640f98736 0x1604395401d803a 0x1cec2ba801c80b3 0x3e607c842c8517) (w 0x157a02cc0590e5e 0x15ec39c43238a1e 0xa2c00e8059003a 0x1662ca820c803b)))))) (q (q (q (q (q (w 0xa2e13c833b1359 0x12f42ad854109a9 0xc6e1f1831a8a1f 0x6aa2ffc06d0181) (w 0x1394273831703a2 0x161c31685c30866 0x3020e8c9ff0b1a 0x11ac0e845c3807a)) (q (w 0x8e411b822d08da 0x1e42a6853b0a32 0x19842b484f90aa2 0x207431088a10c3e) (w 0xc142f641d18c46 0x8e604483b8846f 0x4a62c385b70251 0xf443ab82430dd1))) (q (q (w 0x4c410c446b879e 0x16de17f874088db 0x51c16a83370b5d 0x51e05580a9021a) (w 0x1d1a16ac3010e8d 0x1d5219bc75105fe 0x8b42a945af83f6 0x187608d816a8c13)) (q (w 0x86a310c5b70ea1 0x5d42c34623826e 0xff413c466982e6 0xb4c25943fd8802) (w 0x5cc0ba80de8d1b 0x1a760e2821a8d37 0x1632381c74b01d9 0x7142af472d83f2)))) (q (q (q (w 0x1cd621587468e5f 0x2fa411c34312e9 0x11c178483b8126 0xb5616a86a490c7) (w 0x17d614185f50cfd 0x206e18c881b0cfd 0xeaa442c0470225 0xc421d3c3a704de)) (q (w 0x45c15340818102 0x412153c04b009a 0x22412a4115822a 0x221e0c484d88757) (w 0x1344229815b0915 0x159c2c8882d1296 0x24464da87d28acf 0x92a2b3c5670d15))) (q (q (w 0x25d60a9893d838a 0x260e0b781dd0435 0x153a4f9c0250225 0xc0c35849fd8952) (w 0x282e09f89009407 0x115a507c1311211 0x10c42724a1184f6 0x285e0d284e8942b)) (q (w 0xab450cc49f0935 0x287623084529437 0x57a50fc90b09d1 0x10fc4804a218b7e) (w 0xa5c22a4a2384d2 0x289e0ab84c4944b 0x28a60bb822504c1 0x28ae04a83f90789))))) (q (q (q (q (w 0x1f22497c92f12e5 0x8a4104497381ee 0x26ea0cdc2530336 0xc4060425389e2) (w 0x2b415382f0945b 0xa9e215835a815b 0x241626c88e11209 0xa4a152c2a50525)) (q (w 0x24405f4a2f8546 0x28ce21884e69463 0x127251ac47b09a9 0x1a9a51bc49905b6) (w 0x59251cc75b0606 0x3dc44b45bd8b7a 0x25ce4b98746912f 0x1e8216ac2d50e81))) (q (q (w 0x24c05e4a3b85fe 0xcde19b8740947b 0x109251fc2ff0fd9 0x12e424c4a4187c6) (w 0x290e2bf88008973 0x862522c2ff0f11 0x289e51b8499144e 0x894444c8890ad9)) (q (w 0x29262938736948f 0x16ee09285890b75 0x5aa525c7e301d9 0x5aa526c1310082) (w 0xc043534a4f803e 0x27410c4a518eb6 0x295617f875a94a7 0x2f252bca4f0431)))) (q (q (q (w 0x258c2854a5980da 0x296e180879892c7 0x862443c4bf110d 0x1c920a7c12b029e) (w 0x258c28649c5938a 0x251e18089468a1b 0x1dac353830d0ec1 0x297604e8a5092c7)) (q (w 0x297e3c582ff0f79 0x29863e0837d0da1 0x1caa531ca390ed5 0x1baa351c6a313de) (w 0x135a4f7c76107a2 0xe244624a65896a 0xbfc35c4a67885a 0x564127886894d3))) (q (q (w 0x178e12885e290d3 0x1af2535c0a10431 0x1e2a536c79b0602 0x259c3cc4a6f8602) (w 0x1afc27c86ba92cf 0x2fc010821894e3 0x95c3934a73813a 0x208401c4a758e86)) (q (w 0x29de218874c9043 0x1a9253cc42d0e8d 0xc0c3664a7b8066 0x29fe16e84c094fb) (w 0x21a640f8869017d 0x21a2540c24f0e05 0x280c3e64869813a 0xc043564a038f1a)))))))) (q (q (q (q (q (q (q (w 0x251c53486aa9507 0x1d4a501ca03128f 0x9bc2054a69849e 0xc043ca4a8584da) (w 0x2a16542842a950f 0x29fe2ae8a7f0abd 0x19aa4f5c3c913d5 0x51408681bd05a2)) (q (w 0x15c4268854f0a9a 0x153623184d0828b 0x28144a6466b82f2 0x8fc2ae4a05896a) (w 0x63426d4a898a26 0x2a3625a855c9517 0xf0a547c2b50775 0x48c2454a918136))) (q (q (w 0x21be2c0886e9527 0x20be218882f0c05 0x1caa54ac31909bd 0xdcc393465d8cba) (w 0x1b14290852d0e72 0xdcc3694a978e3e 0xdb43e84a9986d6 0x1b3a54cca990dc2)) (q (w 0x13aa54dc7a106fa 0x1eba331c4510cc6 0x1e2254cca991536 0x5a254dc6cd06da) (w 0x10b254ec16d0042 0x93c3a14a9f9376 0x2a8e1f7842a9543 0x9e2552c401153d)))) (q (q (q (w 0xe2441145158a2a 0xb8c20b89910e86 0x25524c8c35b0e96 0x111c4ab4955888e) (w 0x21fe43f835a92af 0x174a4cfc575133d 0x15c44b545d38ade 0xe6209803892d7)) (q (w 0x288a33fc4150cfd 0x15dc3354a2381ba 0x129e22284a68cd7 0x28a21fbc41507ed) (w 0x3642dd4a2984a2 0x20962bb88248b77 0x1a22325c4150c95 0x110c4ff468984da))) (q (q (w 0x206e20a881a93ff 0x17a226fc41309bd 0x93452345e9849a 0x19b6220866c948f) (w 0x13ba4d3c417134d 0x104c04344ef8ade 0x1e62bb8078810f 0x1962514c5751451)) (q (w 0x105c2fa4659882a 0x17a62ba85e88beb 0x2a52523c575148d 0x105c4fc44138826) (w 0x2a56111881493f3 0x20aa553c3c90785 0x118c3a84aa98296 0x2ab621884529557))))) (q (q (q (q (w 0x3ea22cc4590229 0xc0435f4aaf8022 0xc043764ab18f3a 0xc3c1e04ab38d42) (w 0x2ade1418454956b 0x2ae6224844b09ad 0x2aee3ce82830fe5 0x40e071852b0205)) (q (w 0xc6e2b585690635 0x1af2527c025149d 0x1e6a55ec79b0606 0x204c2154abf8602) (w 0x2b0e01d80c09583 0x29e45d8029014d 0x2292234c46908e1 0x11c41b80291166))) (q (q (w 0x28dc2624471926a 0x1f9c07644c58932 0x1ecc01c87a0914b 0x1eb427c87b09167) (w 0x2b1615a848e9177 0x1392563c4bf09b1 0x14341df4ac98632 0x13e43f443bf897e)) (q (w 0x143607687e70fc6 0x1f02565c1af01d9 0x26f2566c6ff07b2 0x1752567c0d9027e) (w 0x13e43aa45d58b52 0x2b4e218869295a3 0x5aa04dc09b0789 0x6bc1094ad5831e)))) (q (q (q (w 0x74421241af847a 0x84e0c085ec83a3 0x6ba11ec2f70bd9 0x266c2e941af812e) (w 0xbde18c856b07b2 0x269a2b5c9431079 0xc3c553499b8632 0x15bc4ea85d2934f)) (q (w 0x109442d85d293ab 0x2a9e23c84da90b7 0x153a160c2c113bd 0x15c427c84630ace) (w 0x8fc10b45678942 0x14ac49386c695af 0x118c26186dc95b3 0x1b344d18ad90db2))) (q (q (w 0x25ec15186cf082e 0x14c436b83eb1046 0xc9a261c4610a8a 0x26841c483279026) (w 0x26ba56cc6d71326 0x1b3c20b86cd0586 0x1e429186de95b7 0x10b42618ad880f3)) (q (w 0x130e2b784d106b6 0x1e4345859102f2 0x24d256ec4a10792 0x5ac08d848d055a) (w 0x164402384c302e2 0x1a0c34586c50c8a 0x12841e4807915ba 0x147437040798db6)))))) (q (q (q (q (q (w 0x268c23b86dd00f2 0xfb413c86e3051e 0x14a44d083e907d6 0x261a03cc35b0dae) (w 0xbaa03cc07915b6 0x1e4146828f8586 0xfac36b83e904f2 0x2b644c3407986b6)) (q (w 0x261a03cc07906b6 0x105c1f586cf12f6 0xd6c03c86cd1326 0x12405540798dae) (w 0xa363c880ec8093 0x266a20bc84f0039 0x112c26a44778862 0x1a2e07684c38892))) (q (q (w 0x213e3c682b50f65 0x264e39e81230e9d 0x3b24cdc7c701d9 0x28842b649a18fae) (w 0x1d5407b87f09443 0x2b6e201842695b3 0x2b7612685710c05 0x13d2505ca0b02bd)) (q (w 0x5e413044f5849a 0x2b860d181da95bf 0x37a571c24d00a2 0x42622281090382) (w 0x2b9643785131191 0x157a50bc319142d 0x1ec43cf86ef07f2 0x1d3c07b87ea95cf)))) (q (q (q (w 0x1ffa574c163109a 0x26ea575c57f0af6 0xe343d286ef0802 0x934434875a95db) (w 0x2b5601d8ad495df 0xbaa1d8c3b10775 0x3024b8c7a512e2 0x153a578c06d008e)) (q (w 0xf6c2f54af38292 0x8be11788e695eb 0x239e26883051551 0x17b257bc1810ce5) (w 0x141257cc3df07b6 0x2bd257bc1c115ee 0xc2457c4af587be 0x58400480fc95f7))) (q (q (w 0x13ec29d40fd82be 0x1cb257ec8e706ea 0x5e41308221043e 0x7bc0f3858c8e5b) (w 0x134429a854e95ff 0x161c2d880fc9603 0x3f419c85189607 0x16fc1ba85b1134a)) (q (w 0x8842b685ed0b0e 0x7d413081230e5a 0xc3c27240fd83f2 0xebc19885fa8e5b) (w 0x17ee01d80be875f 0x118c3498aaf08a5 0x8de0c08236955f 0x263a582c94b0915))))) (q (q (q (q (w 0x31c18d4b078122 0x2c2612685968637 0x2b72257c5a7095d 0x122a2d3c4a1160a) (w 0x15b2475c94b11d6 0x624455405980b2 0x9bc4b84b0b831a 0x238c2a7497193be)) (q (w 0x2c3e2788a9e961b 0x11c4f9c9f3017d 0x10409a81129623 0x27ce02089f29627) (w 0x28ea58ac51b1131 0x7b44894a3b873e 0x1d0c4f9844f162f 0x2c66012816a93e7))) (q (q (w 0x12162a984850775 0x20a258dc24d1085 0xc043c4488d911a 0x91412388aa963b) (w 0x2c8623c8a64963f 0x22aa591c4030855 0x8e2191cb1f0646 0x93440a4b1f87a2)) (q (w 0x2c9e1998508964b 0x62e0c3818b0645 0x2f2191c0411461 0x2c6405f4b298122) (w 0x2c92595c0411633 0xc8c3778b258446 0xd7e126835e965b 0x2cbe36781eb0e85)))) (q (q (q (w 0x13d2598c1eb0d9d 0x5e42f44b33834a 0x1ab404884e2966b 0x2cde06680d50dde) (w 0x136c01e847b0cf1 0x17a451481710d5a 0x9342ba856d0bbe 0x19e40bc87aa8cf3)) (q (w 0x11ca33ccb370bd2 0x3c59bc45505f2 0xd7c0ed8ae300d6 0x190c28d87ad034a) (w 0x7ac334858d0b32 0x17a40ba817303ca 0x14c4112870b0f46 0x15b42ca849101ee))) (q (q (w 0x9342ba88750c66 0x68c04584f480d7 0x161c49185830f3e 0x79408e8031006a) (w 0x1dd40af816303d2 0x3dc112870b0f46 0x9342ba856d0b7e 0x2ce606686ef04be)) (q (w 0x2ce42f4817900d5 0x1ae3d386790f12 0x114c22b829b08e5 0x68c57184f488e7) (w 0x19e6126856d0922 0x22643d8851d00d5 0x1d0c3ae835b0f42 0x10b2035c9f30e4e))))))) (q (q (q (q (q (q (w 0x5e43d5865f120a 0x9e2482c7a502e2 0x2b8e26c88e105ba 0x2ce632f842b085a) (w 0x21743674b3b82e2 0x1d0c035889903d6 0x2cf61e7855080d7 0x222612681231111)) (q (w 0xfac59fc97d0859 0x2cfa5a1c42b1683 0x174a59fc42b0802 0x25dc3d54b4589e6) (w 0x1eaa5a3c17102f2 0x5c40bc846114ca 0x1c007816308aa 0x1ea408e80df0b12))) (q (q (w 0x694444820903b6 0x7a40f2851b0f5a 0x173c2df84910c66 0x1a542b688750cf2) (w 0x93438587a30eea 0x3dc3d0858106b6 0x1c9c3ae88990e86 0x13aa33cc06b13e6)) (q (w 0x10cc532c4e7164e 0x161c2c685ad0ce6 0x4740f481e5164f 0x1a542e7890b0412) (w 0x146c3d681a51112 0x1d74126870b0f46 0x15144f987270e86 0x1e842c0835b00d6)))) (q (q (q (w 0x19e633c88990a62 0x2b9c19a83390c1d 0x15427484f70a12 0x19cc10280070b12) (w 0x37c2c6815f02c6 0x76c0f4825d04b6 0x124428d87ad034a 0x1a542b6890b0b7e)) (q (w 0x1c2c3d1877501ee 0x16041ad8545049a 0x87c110821d0f42 0x226448a85310446) (w 0x1c9c3a1875d0cf2 0x139a102c06b13e6 0x18ac06f843309fa 0x19e608e815e8c1f))) (q (q (w 0x24561118b230ddd 0x3e21a1c34315c5 0x2264102806b0f4a 0x17fa102c52700d7) (w 0x25443249f38082 0xf3c1f1879f0dde 0x1b3c10287ad13aa 0x73c12687af03f6)) (q (w 0x8943d0835b00d6 0x22aa571c75d0f62 0x18341bf4ae788fa 0x644455437f8b56) (w 0x15c1a641918326 0x15e126820d0412 0xd36035852115c5 0x13aa2d5c52100d5))))) (q (q (q (q (w 0x1a34245460d8862 0x4d44a4468d8402 0x1e2209ac06b12ae 0xab4417893505ca) (w 0x127c54e848901de 0x1ea434a86470862 0x13643ae824d0f4e 0xc8c3778a9502e2)) (q (w 0x9342958921026a 0xd6c03581cf0eba 0x1eac1a687a10b02 0xf2410e8564826b) (w 0xc140fc84b095c7 0x196c110821f0a9a 0x16041268597102a 0x1d7438587a31693))) (q (q (w 0xec58c4b4b8902 0x2d2c0b881830d5a 0x1e841ad852b0f4e 0x1ebc03587270a8a) (w 0xdd44e6818a9633 0x2bf447386ad0f5a 0x20543778309061a 0x1e8c3ba8171152a)) (q (w 0x165c33b865b0e16 0x20920c5c581049a 0x239c2ae837509ee 0x153410e8309093e) (w 0x165c32d8463102a 0x187402b48e78b02 0x2abc3c48431007e 0x169435685b305fe)))) (q (q (q (w 0x1e8c0be818304b6 0x1ac39381cf0e16 0x15b42ca81f503f2 0x9341ad88750c66) (w 0x239c3d085810eba 0x118c0fc81f50316 0x1c2c3d187750f4e 0x1c9c3d0835b049a)) (q (w 0x1ea4295875d0f5e 0x4d41a6806b1632 0x15e03585210e4e 0x4d64558153077d) (w 0x1c2c3d18b490f4d 0x24ec4f6894882fb 0x62e1a684b5040a 0xeea30ec11910a9))) (q (q (w 0x17342e4820d067a 0x1bbc111886b0bb2 0xfc4202879f133a 0x24741e4824d0f4a) (w 0x28144bb84b502e2 0x1e842c0835b0eba 0x12d4053433d869a 0x4d423c8854814f)) (q (w 0x62c19e8977014e 0x5f43ae40a7869a 0x1ebc2a287a106b6 0x1eac0bc834d0902) (w 0x1aa053c057014e 0x29e05381358a56 0x7e40bec8f70965 0x93440a8221043e)))))) (q (q (q (q (w 0x123c24f82cf121a 0x8143d684311526 0x151438587a3098e 0x191c3d381230f5e) (w 0x1d74126835b0d2a 0x3f20c5c7a10b02 0x1eac0bc83050612 0x165c2ec86770316)) (q (w 0x93438587a30eea 0x16041ad806b039e 0x1ea43ae87af0f42 0x15c1a680a7026a) (w 0x29e3398a6480af 0x15e035852100ad 0x3f61268a2d1099 0x1b40e7834510c9))) (q (q (w 0x62e48e89d2826b 0x1b3a07ec5bf01f9 0x1e8403580d3026a 0x1a54323848e867b) (w 0xcf402b43458862 0x1634321847280af 0xb5c0a484ae867b 0x1eb445d89d50a9e)) (q (w 0x1a0c0fa81f90a4e 0x1e8c26385e90b2e 0x8942ba824d0e16 0x1204035875d0f62) (w 0x27544f58824869b 0x1eac29387ad1176 0x89402b824d069a 0x1e9c035875d0f62)))) (q (q (q (w 0x22ec47a854e869b 0x165c0b88683040a 0x9341a687a90bd2 0x1d743d882250aea) (w 0xd36035852b0f5e 0x2a7a2e4caf10721 0x7ec36785c90a6e 0x149c3d780570f4a)) (q (w 0x14ea29bc34d00d6 0x19b41d784510532 0x16c0cf81850952 0x28cc2e9854f0662) (w 0x1984450881d142a 0x176c2ee862f0c8a 0x23ca0c2c4310bb2 0x25c421382ad0792))) (q (q (w 0x1e9434488f51376 0xebc4468788875f 0x5c40fd86cf0b92 0x22ec2188185133e) (w 0x1e8c3ba85270f5a 0x8942ba80570e16 0x1ac3d7875d0f62 0x14dc3d487a7069a)) (w 0xebe035852b0e4e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652358),(14,95663820357678),(21,10537279624),(28,12618090910408166268950),(36,703177749821777115434740563985),(43,123159665131606),(44,38689094494810157191872538),(46,8117522241875204046988),(48,120960977182803),(53,117660227911766),(60,121506236194840),(64,4192714342501109059612010883309064809450373186),(67,12618090910408166268998),(77,990912328102273181),(83,1010270902270517682980094640178),(86,66800789192905141506941070),(88,282280554095039643588458020882),(90,145657470096019569166547312004427082432546),(92,10335994001),(104,6937391252185562137352696987500616),(111,14905419600110310195234),(124,139104932888801),(125,10846928735012546469894),(126,15975555966604409176111),(129,100617462071463),(132,1819518573841014818),(137,1035927981598785678),(138,128108541165735),(146,1342104577880981547),(147,262473513392659557448776220706),(148,262473513614047507931055063074),(154,12282175574),(162,4237642504136466491770432380115204790121152546),(163,3166841946426044125748030028568937427311501338),(167,842269349196808334),(170,626472622208501129055070486728),(190,2515296122368525333366585419956258),(192,15089945614031377539106),(194,1967820066862436306828083204944273230792986380419100794914),(197,76473450484245344258850973),(200,8892294512816187121750),(203,1080963428250878096),(205,11585118260682304167978),(213,11289668611578937106450),(214,282280554095039643588122443794),(215,842273747780321437),(216,8929070911221921120426),(228,139104597016685),(229,9335169527061703000269),(230,129207382007962),(232,784731264082012852254354709314246019338698154808688508957),(235,136905372827879),(254,130306826453197),(258,133605025595478),(265,2292159898610742275262896285294626),(279,15089999657227509891106),(283,2292159902540046336915620455915554),(284,104575551798932480008347677),(286,123314603015258981706301506),(297,1026944424662507673),(298,94905289007684416478355482),(309,14794739153262386675778),(318,1121521666105204940),(322,16617195862012337906097615703833329682),(325,8412706209940664582344),(326,927840490828922958),(327,14698537158),(338,128108541427911),(339,1802335),(340,136351120031790),(343,2028466290842674116885172300431366),(345,15772434639),(347,1486237360290627659),(348,1058466323519676623),(352,8671005662968670707912),(354,896376796195283413657660768326),(358,115154907121677145612156960),(362,1008919578443644982),(377,626472924476876542457144828104),(379,2535600816705940878209742134288410),(392,7627107077052457967525339046019156),(397,309520072249178594676352196633),(400,916177787583101432530488442964),(401,1433757),(403,1026942225639661768),(404,15772278926),(411,1080987069697146934),(414,487304290122605574901487157182466651111458),(415,134706416500947),(417,1085492869354692784),(418,316947410622438425180424880170),(419,150),(422,76171477184654779091697696),(429,1835103),(430,1695886),(431,11585073225236054728730),(447,2434136767347830231678982132613144),(450,1121521666105114777),(451,1026940026482163865),(456,119861130412127),(460,8929215044004330725581),(464,921139219441970303187357958226),(465,1117015867454570701),(467,1117015867454570648),(469,94905289007702009469853725),(471,76171477184654778554499104),(472,1906774311216278323433512003518490),(479,76473708765689468830515373),(499,2515266406971510306941989988876316),(504,1139536064883155144),(505,1026942225773822109),(507,316947410474810426097557692478),(510,1026944424931295389),(514,1139536064882999453),(520,517286693199637728055689100903967705489437),(521,34760011924705551143452694),(523,102266259095598),(527,14564319433),(537,194620672491619),(538,194621209362531),(539,194621209395299),(541,76473745632148873740386504),(556,128106460790951),(558,133056142303399),(564,2434149150677748454006948261855266),(565,57128644878783260614418486),(566,103366643802266),(567,14905514202091300945954),(568,13893034159),(569,891425031574052344718489354278),(571,284758551638698843234070356047),(575,623996742093032377857938645192),(577,13208765035231608365154),(578,517286689427102108695301729244003095109658),(584,3547447),(585,76473708761179824573751496),(586,15101190345),(595,297140974714950986839901093940),(599,2271899778577775211286597128749090),(600,2515288693821595256373964144181282),(601,13429788193594314162220),(604,1085496717980573866),(608,1080994218401956012),(609,1974501),(610,9298240006267967209642),(623,27808651550416138681237526),(625,13892796561),(630,94905288935628472513347613),(631,309521584107542002496432750654),(632,15101173917),(633,1843293),(634,4722789854223926706202),(641,1139543212648243401),(642,13724918087124272185396),(643,129205234262173),(644,13724936103172250435636),(645,1117027414004367540),(646,76171477310752275358351477),(647,9335174030110165246157),(650,9335156008563756302517),(651,1117027414004408500),(652,13872496542763753201752),(678,111225898316026438285582384),(691,20771641890461717504352015853178814511),(693,1058470169796796582),(694,237503102304318),(702,1247046469598402444111371694857565554346160134192789567782743683227720),(705,1751936541212688390),(706,1794255),(707,14315123789751604543522),(708,1823994135250616326),(709,1842008533760098310),(710,15089887040847405711394),(711,3449143),(712,3481969),(713,2842939),(714,3547451),(715,227057741840446),(716,3186967),(717,3186971),(720,3514653),(721,3547421),(722,14499591230488700059682),(723,37783101309056862575353898),(724,14794739135668052885538),(725,136903560478806),(726,3187043),(727,136351656099865),(728,3186983),(730,8929215044004330766538),(731,927841586380546102),(733,19949416053143706691321862),(734,38689094494803009225408526),(735,3547439),(736,1139544862318362829),(737,13892763793),(738,3219763),(741,1261583),(743,3416379),(744,123157785616442),(745,14020088512500852293692),(746,11695686131284848214050),(747,4612122917624927993888),(751,3547457),(752,3187015),(753,810743601982406719),(754,3219829),(755,14647165200672710262850),(756,563001634427633696),(757,14942313105852063088706),(758,15052993570294320398402),(759,3252597),(761,3187019),(762,284757342233196325944452268046),(763,3481935),(764,3514703),(765,11745312913),(767,12282175630),(769,233105055793214),(771,12655551931824233791558),(772,114852675792881974466011165),(774,13651108587333000773682),(775,549957784193497929607120731413282958934050),(776,3416411),(779,3514715),(780,8412701696994047139994),(781,1085496717980950733),(782,1139543212647915689),(784,1080977172481187894),(785,129205167079578),(786,3514721),(787,3285353),(788,1544791853705740358),(791,3383655),(793,3449191),(794,38689094629935189986885658),(798,122408203798455938494070850),(799,190773858123838),(803,3416427),(805,32342381650910976496230442),(812,38689574245281106435366974),(814,9150593984535890436142),(815,1843413),(817,34760454700612563551961138),(818,35063092006408789468790858),(819,287236849347507371761057022026),(820,14315123789751940145186),(821,13577348635934797389871),(822,2454431560583041301546289728946210),(826,176480206962750),(828,91276187042908412123127846),(829,15772016806),(830,12765709902292852490266),(831,103367400792108542938767439),(832,1695942),(834,7302553858654636807934968194465862),(835,2170465435547780508135207559380998),(837,132503232151720),(838,60487216347533177735584826015986638892),(840,1135039612953657449),(841,13208413754460270772294),(842,228707009282110),(843,38689094494809606832078874),(844,9335174027911947329752),(845,14905419600110645796898),(846,851283146058317978),(849,1080987067549351982),(897,819754099772031030),(918,1666447868389384290),(919,1139544860908757171),(922,120958493655094),(1028,13429788191944845393964),(1029,131953073455153),(1030,1117024664017289336),(1031,196819561537603),(1032,196819561537571),(1033,1026942225639629000),(1034,4722789855323505426464),(1035,9150666047626010296409),(1036,113813010899089),(1037,284757342233196325944452268058),(1038,3449209),(1039,12215238719),(1040,21269980649851854681295169527417667606),(1041,8412728729038447386824),(1042,36574286196931022201487422),(1043,194072393007166),(1044,1433754),(1045,2028448957264014187371642338213922),(1046,3481959),(1047,316947410622438425180156444710),(1048,4237315833064303522959802078134545244209348674),(1049,132506722083019),(1050,15503909071),(1051,1695899),(1052,76171514199766513722491084),(1053,12550643854),(1054,1058448728514674830),(1055,91277699689437103546294314),(1056,8855419025868775497821),(1057,235304079048766),(1058,1080949679992578107),(1059,13892698183),(1060,12483739711),(1061,65977879126102),(1062,91277847263391892245962766),(1063,8265123242997524987979),(1064,12483674175),(1065,118209782169742),(1066,139104396075240),(1067,16980386011),(1068,15101141145),(1069,21270183533375360128731592733323919392),(1070,16711950489),(1071,14429659278),(1072,14429667481),(1073,13893157039),(1074,84672663699510),(1075,13892968602),(1076,12550848575),(1077,11806492700915725107232),(1078,1121530463204941977),(1079,16913268865),(1080,123159933100122),(1081,3121499),(1082,230906032537662),(1083,16980385997),(1084,139103523578009),(1085,1139536065151606984),(1086,1139534415145410646),(1087,1139528363737342043),(1088,1090003058870198289),(1089,3481903),(1090,1035941725963935914),(1091,139104395583661),(1092,38689574254271261716135983),(1093,125908712865887),(1095,16980418780),(1096,3449175),(1097,3383639),(1098,1089992070801309908),(1099,316943783365179566349508534286),(1100,136353804632150),(1101,15101288653),(1102,9150593984536427307062),(1103,2892119),(1104,3416445),(1105,136354475720800),(1106,1116991675178483832),(1107,1695898),(1108,113811266068650),(1109,963869287847886934),(1110,14315123807345938333762),(1111,16980418748),(1112,1135006073687965820),(1113,846818694760842776950768074774),(1114,120409073827982),(1115,11745312918),(1116,12550791318),(1117,9298249001915302977622),(1118,2842967),(1119,127008023109774),(1120,14430101705),(1121,136353804197974),(1122,139103523578056),(1123,9187528005075795230806),(1124,16644833409),(1125,9335137998015148269772),(1126,4612109390880442679325),(1127,9335151511563212128460),(1128,8486484121853924925523),(1129,138548934582331),(1130,103366643826845),(1131,1035930179346415677),(1132,1089973374874959933),(1133,1135002774078464046),(1134,13208413754460270542886),(1135,8634085096041432768608),(1136,132505715417264),(1137,132502963200105),(1138,1794190),(1140,3449203),(1141,15680817926927519858730),(1142,9335174030110232346825),(1143,1400986),(1144,8486484158686758821927),(1148,1532046),(1149,1163287),(1150,113257751429198),(1151,247613398103517356855681761286),(1152,247607957051759260403119570950),(1153,76473450461721297264427152),(1154,8670983142213163556911),(1155,8929066404873313271962),(1156,1089973926376063130),(1157,3416435),(1158,16175169585),(1159,91277847263391892178780174),(1160,896344759033901351275193958474),(1161,8053899350),(1162,9335065928866707513403),(1163,136355146186807),(1164,136905372336297),(1165,16711041110),(1167,117660026028118),(1168,7651115062),(1169,14698127502),(1170,13651153631026661179442),(1171,16644243511),(1172,9150422825756194070571),(1173,1135039612953886923),(1174,1261591),(1175,8929210537655118815386),(1176,1089991520709853338),(1177,1089991520709853371),(1178,13893189807),(1179,13208332681418425950255),(1180,9187564044326094422223),(1181,16242229475),(1182,1135011021960085660),(1183,15772434587),(1184,129207314800782),(1185,15772434575),(1186,7505387898412236316570225952514146),(1187,131955220938849),(1188,1139543212648317098),(1189,3481963),(1190,1139544862318485724),(1191,123153356161078),(1192,16710811702),(1193,13651108582383788974135),(1194,2040035),(1195,1859767),(1196,1695915),(1197,139104060407989),(1198,96218677321870),(1199,96218408771726),(1200,1663118),(1201,1080987068354658362),(1202,1228827),(1203,9298248997517256466510),(1204,139103322202328),(1205,14020088508102268911676),(1206,131951059410991),(1207,123709823819987),(1209,8486511180284925698087),(1210,1135011021960126620),(1211,139104396075184),(1212,9150670557827942875336),(1213,1026944424662982860),(1214,1121521666642092236),(1215,125359426822348),(1216,1026944424931451080),(1217,56524034363538295227605134),(1218,120960977158227),(1219,1769567),(1220,113813011087535),(1221,16711950551),(1222,1117012568180719711),(1223,1261713),(1224,8154438261760695328822),(1225,8633913996085943459883),(1226,1080983767000760399),(1227,125908444364895),(1228,139104060383445),(1229,1008905284121591904),(1231,1441220604195110944),(1232,1035926881885814886),(1233,129207314800838),(1234,38689205319407381657403424),(1235,120406858768467),(1236,1139547609687875765),(1237,4612122917624525439038),(1238,14765744338),(1239,1035947225669820618),(1240,1612416766616059942),(1241,13873055053439984148568),(1242,13356005721448725102666),(1243,136905372786864),(1244,316950433268988321034756644893),(1245,1026944424662892697),(1246,247605539200129040543652315170),(1247,134702725243050),(1248,1035945575932584136),(1249,126458200187080),(1250,927837190414409774),(1251,76171182131347190535807180),(1252,38689906390261073732845630),(1253,13892796566),(1254,66797874337091978355261472),(1255,316950432568012044583183843357),(1256,1121521666642108633),(1258,37783396492988639789695036),(1259,38690238436163497690366014),(1260,1625835751646314502),(1261,13893189777),(1262,1843289),(1263,1035945575932575944),(1264,2271899778577775247328590166507564),(1265,3514711),(1266,123709353738286),(1267,139104396075113),(1268,1612345298024734790),(1271,8264979100320718872634),(1272,15839617250),(1273,12282355865),(1274,9335169527061367455961),(1275,1695815),(1276,284758853980834210783664201807),(1277,13892722759),(1278,114852675792886373519163437),(1279,2535581007851665260734022372622370),(1280,13893157009),(1281,131956429406352),(1282,1139543212648267957),(1283,103366642786331),(1284,3039579),(1285,27586958531725566733702461551460960173513735553030),(1286,7627077366491404415415201427030088),(1287,1089973926376104090),(1288,1612398074918617126),(1289,10066550799),(1291,111829918476942290041921591),(1292,129206173646957),(1293,129204025663563),(1294,1612416766616289318),(1295,1878064824006098994),(1296,38689094494803559316799526),(1297,3652689537967054798854),(1298,1612345848116092966),(1299,76171182131347188388020378),(1300,11806479189566281744401),(1301,139102919409821),(1303,126458401571015),(1304,1286286),(1305,13651113095330943262770),(1306,136905372827849),(1307,129207784546474),(1308,927843787484307514),(1309,75263639121793096551678031),(1310,12550643862),(1311,1080990361252012111),(1312,871548477895258300936769241117),(1313,138554572284028),(1314,963883577539043414),(1315,563001634427650090),(1316,100616991817774),(1317,1089970077414260850),(1318,12550799535),(1319,11812593819),(1320,927843787484176442),(1321,12617998506),(1322,927843785403801658),(1323,846779546095444138),(1324,12282183833),(1325,1089984367172526097),(1326,927826745053945914),(1327,1080983771161567322),(1328,9150566928848098377817),(1329,1080977172750008378),(1330,921139219441970303187357696050),(1331,139103523578071),(1332,133053121708095),(1333,120409141239978),(1334,1117005966950203489),(1335,981897974974726161),(1336,9298248963432396005392),(1337,1540283),(1338,963870387493060671),(1339,8486321992267675230262),(1340,118759470399542),(1341,6715263404610951700495),(1342,927825093705531409),(1343,9335151511563211866284),(1344,819754099772031039),(1345,963849491604750415),(1346,1135030815786868892),(1347,1053955569616691217),(1348,1139547610761617589),(1349,132506721837225),(1350,1139544862318485692),(1351,104576031423286146071388186),(1352,990912328639144093),(1353,13355929156955920621615),(1354,38689094494809606697779229),(1355,783709904019308590),(1356,1117015867252736089),(1357,7896134288640320413774),(1358,11812593830),(1360,117659958689855),(1361,15101288605),(1362,1026944424930943129),(1363,132506654736553),(1364,18112759891526742782501747786997104674),(1365,8855256877040266960950),(1366,13208386729564038815782),(1368,1135020365459718241),(1369,927827294809759772),(1370,990912328102002771),(1371,13208337187767973437478),(1372,16175112368),(1373,9298194954321929101383),(1374,1117005966950203505),(1375,1117005965339402257),(1376,1026944424662884552),(1377,11745280145),(1378,13355924648408021327914),(1379,139104395591853),(1380,13651113095330339184727),(1381,8412557571359201657000),(1382,9150566931049000927325),(1383,30225396254380090710122536),(1384,9150404784419448447030),(1385,108203325485551235583762502),(1386,132502896590993),(1387,1139513522210095258),(1388,9150620988537844391975),(1389,139103322177693),(1390,1909594969065898043),(1391,96718788444594050401951776),(1392,93694038682141518159069203),(1393,1139544861981777981),(1394,134705208270977),(1395,75264524651110567131840598),(1396,6125867125761139547940346212507662),(1397,16644964481),(1398,8302030247994227081244),(1399,113261912113215),(1401,114852675792886370364956717),(1402,122408351372412926619615298),(1403,297140974715081604424039538722),(1404,123315045737123898500644930),(1405,123315045795672343192510530),(1407,15089981642828597788706),(1408,7708226811946787259666526789664816),(1409,3367551376800435427685103380448792050972033058),(1410,1914089222441812010),(1411,1286289),(1412,227057741840443),(1413,8892294512816187367510),(1414,940907274131351233756438274108),(1415,125359426347161),(1416,126457730220207),(1417,129208052793519),(1418,133605025562710),(1419,6845808695),(1421,235304079048763),(1422,963883576465211409),(1423,104575662488404121520398365),(1424,9335137998015349260457),(1425,16980385949),(1426,4722789853673432547357),(1427,4125806661722910743014263376384913609589063714),(1428,1286294),(1429,1441967),(1430,529891232041540766200796413984),(1431,117659959230550),(1432,117657945423927),(1433,38689869402176441069002778),(1434,4612194976866287083552),(1435,59822521210098784730589738204687302694),(1436,132506453811376),(1437,132506453811249),(1438,114852675792886372848328764),(1439,136904500322461),(1440,1121521666642125019),(1441,136904500322523),(1442,14020538874663015440444),(1443,9335110964862981120047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c2ef8905133d 0x15c4f8849f0a9e 0x24ec3ae82250aea 0x81445d83af0f62) (w 0x14de035852b0f5e 0x159c4cf8b3b0f55 0x1e8c3ba8431030a 0x8942ba870b0f4a)) (q (w 0x61429587a6830b 0x1eb445d85370f52 0x1ebc1d7834d040a 0x1ac3ae80570f62) (w 0x21aa0c2c06b0a42 0x2cb2102c57b122a 0x5c4595434d8af6 0xd363ae87af069a))) (q (q (w 0x9345a386750409 0x1ebc2bd818500ae 0x8163ae834d0e4e 0xc40fd85ff0d9d) (w 0x1ac3ae824d109a 0x5e459c87aa875f 0x15b42df83af02e2 0x9343d282050f52)) (q (w 0x1ebc2bd80570eba 0x8162d5834d0e4e 0x21fc1a6c1fb0d9d 0x1ebc10281850f3e) (w 0x14840c2805710ae 0x275448f418580d6 0x1ac3ae8225049a 0x8142d587ae840b)))) (q (q (q (w 0x1ec402b842b0792 0x31442c86ce840b 0xfac3778279075f 0x1bba29bc3ef07d2) (w 0x10ac201887b075e 0x61402b82050f4a 0xebe3d28536840b 0x138a29bc07f0095)) (q (w 0x1ab4377803d015a 0x4d436780cf018a 0x81421583af0722 0x15e0c2805700d6) (w 0x2b6212836b157d 0x4d6131826706ad 0x1fd20c2c5d50475 0x24da102c79505fe))) (q (q (w 0x64c48c423b8506 0x10941b586bc875f 0xf8c55840ad815a 0x16ae05685679566) (w 0x17263cc83010d75 0x29ba2e6c1711029 0x5aa2eac425079e 0x1b1a0c3c12b030e)) (q (w 0x1b122d7c9270b5e 0x5e440a45db84a2 0x191623e84d48bbb 0x2b605683d11565) (w 0x5dc35e81ed0d49 0x19fc398466184c2 0x19d639487250e6e 0x1aba33ec2b50cf9))))) (q (q (q (q (w 0x1942344c6bf079e 0xf742f6468f8b06 0x16043d043e187c2 0x1114220853a90ff) (w 0x7e411080de911b 0xc2c40a85eb03ea 0x184416583ba9177 0x2b5a473c3cd0d2a)) (q (w 0x2be2479c0ed1596 0x2ae43ef48f5845e 0x241649487f891ef 0x129a48ac2f915f1) (w 0x64c553491d853e 0x17762bf85dc923f 0x236002859d0119 0x24a606680d50d41))) (q (q (w 0x2ada4b8c2ff0ed5 0xc644d5499d81ee 0x27ae141845693a7 0x27b63ca84a10f2d) (w 0x28563a081ed0f35 0x28b638181ed1149 0x2a524b8c9710eb5 0xfe42b04a6f819a)) (q (w 0x2a7e0918ac4952b 0x2a9e0d2831909d5 0x20aa537c58114dd 0x20ae38b87dd0f02) (w 0x2abe3fd83cf0f75 0x924559c153158d 0x2afe0458588956f 0xc42563c31311fd)))) (q (q (q (w 0x534076431188ce 0x2b2e07b8aac829b 0x2bc63b781230ff1 0x201c37f83ab0f81) (w 0x1fd257ec76f0ff2 0x27c258cc76b0246 0xc0c35f4b2b8896 0x1b72596c79d1002)) (q (w 0xa0c3f64b3b81a6 0x1b341be879a968f 0x2d2e40b82ff1693 0x1a7a5a6c7b701d9) (w 0x2d2418086bd06fa 0x1acc0764b49884a 0x1b8c1be8806969f 0x10941e78ab086fb))) (q (q (w 0x2d4e18086b296a3 0x2d445a483cf06f9 0x10645a5842486fb 0x132429d4827904e) (w 0x2d2e43a881d13ae 0x20251fca3f0f25 0xc24168881d0672 0x269443a8463104a)) (q (w 0x2d5625a89f08103 0x1a243e18a610ba9 0xf021becb4906fa 0x48c3fd45d58132) (w 0xf443764a618ee2 0x27bc3af4b498f16 0x13e41e78b4a93df 0x1b8436e86df0da2)))))) (q (q (q (q (q (w 0x10c44a24b4b8dc6 0x2d6625089d696af 0x229a5adc6f501d9 0xdb43ae4b5d8122) (w 0x10c4a34b5f8d92 0x2d8601b88e4928f 0x20924b0c03712c1 0x14b454c4b6389f2)) (q (w 0x1af4019879a96cb 0x42606b810896cf 0x832105c24d0415 0x934107420d849a) (w 0x8261268208841f 0x2132276c24d09d9 0x103458f484d849a 0x15362bb854c963f))) (q (q (w 0xefa234c44108d1 0x3644de43bf81ce 0x26f622189e08aef 0x12ba1d8c24d0761) (w 0x95c44b44af8886 0x5f6221817c912f 0x2ba234bc24d0d2d 0x93402c49e1849a)) (q (w 0x1036206882080b3 0x2972208c24d0821 0x103c2d54821849a 0x16ae2b98b3c881f) (w 0xd0a20ac415151d 0x8c49743439572 0x2a3e05080bf14bb 0x145255cc15101d9)))) (q (q (q (w 0x3ac1f8855f0396 0x172e2e5884c95d3 0x1f2259ec4a10f95 0x197c1d44b698a56) (w 0x2db65428b6b885a 0x1baa380c0890e01 0x78a5b7c75f07b2 0xf02081c1c50206)) (q (w 0xa0c3dc43c18046 0x1a7a5b8c3550072 0x4d43ba4a7d94fa 0x1bdc04487b8826b) (w 0x2dd6126896296e7 0x1d763ae836b0ec1 0x1b625bbc3730db9 0x20ba5bcc7a706e6))) (q (q (w 0x2dee3fd87f31576 0x1b1437384f90635 0x1cdc00e873b0e56 0x20145bd87b08637) (w 0x1cee18186b68d8b 0x15320a2c9ff0289 0x3fc54e41c98392 0x22941b5899a81ff)) (q (w 0x29543b04b7b9156 0x1d763ae876e94ab 0x2d2a0e8c3e303a1 0x106454c8a8f03f6) (w 0x106412886a29697 0x94446d831a8d47 0x2d2c20c86a3160e 0x1b7a18dc4191532))))) (q (q (q (q (w 0x1b7437186d916c6 0x2a6418d885103f6 0x10447c431b8832 0x274414831a8d47) (w 0x1b7c27c85188637 0x19dc36e86e30db2 0x74458386ea8a33 0x1d64383876d12c6)) (q (w 0x9343b8876b0ec6 0x74618d84191532 0x2a642cb81fb0a31 0x7460e885198832) (w 0x14624b1c0d30d91 0xc6c0e88963049a 0x1b420e8c52d0a4e 0x104060431b83f6))) (q (q (w 0x2d2e03688b88a33 0x251e05c89470185 0x205204bc09714b1 0x2be457a822f0d36) (w 0x24fc5134b63934a 0x1b41a34a278262 0x15a0e8c1d116fb 0x2e061b58b7f8a5a)) (q (w 0xb361e782cd0b55 0x16ae0368ac316e9 0x176a30cc0990c31 0x27452c45db83f6) (w 0x90447945db8bb6 0x1044c14b758432 0x176c09888b9013a 0x2e0e0fd86c88bb7)))) (q (q (q (w 0x214420c85ab049a 0xf406145ab8bb6 0x2dd409688f28bb7 0xc340fd869e91e7) (w 0x19ac24f856296eb 0x196c27b83c9043a 0x165c41289a5102a 0x7ec36c456382f2)) (q (w 0x7442d5801d0ac6 0x29ca5b2c41916ca 0x34c3608b858486 0x29640e88b65019a) (w 0x7ec36e4b65813a 0x251a5b2cb65170f 0x2d9604e8b6500da 0x158c5c4c8d70bb9))) (q (q (w 0x1cc54c8b75160e 0x16ac00e81d10832 0x2aa2039c06d16ca 0x20440fc81f50886) (w 0x18cc3358305101e 0x165c43a85dd0cb6 0x1cc4a3456388c6 0x29644c7869e80e7)) (q (w 0x1cc4a3c0d501a6 0x20427d882480e7 0x203c2b1844306ea 0x196c31983090cd6) (w 0x13ee231859710ea 0xf2c18485eb08dd 0x26944738221043e 0x1c4c04187b90bba))))))) (q (q (q (q (q (q (w 0x13ec3b387d50efa 0x15142d5801d00e6 0x2e22237cb6503a2 0x1cc27d846f0132) (w 0x15142d5801d16ca 0x2665b28b8103a2 0x304048806d0d81 0x264237c0d3019a)) (q (w 0x22ea039c073003e 0xf2c58386b912da 0x1c5c4d282d11082 0x2663de87dd0f02) (w 0x73c1b58865102d 0xd4c02b44fb8832 0x30c429805f0ac7 0xf141e18023061e))) (q (q (w 0x13ec4d280990792 0x210c4f1876b003a 0x13ee0398b650b56 0x2a42f581bf0d35) (w 0xdd41bc822314de 0x24404c86fb1082 0x167c3ee87810e2e 0x20c3de88e70b2e)) (q (w 0x13ec04f876b003a 0x2665b280730b56 0x35437d8b070d71 0x1ce0398099019a) (w 0x8740ee85cd02cd 0x266098846d0436 0x9ec04088630f25 0x223409a83550072)))) (q (q (q (w 0x210c17f867713c6 0x26141a940818b2e 0x2044f183c90636 0x15c2a28843134a) (w 0x17c0368a990132 0x106402080c310a6 0x20603985ab03a2 0x26617f8b491349)) (q (w 0x5c446e8a6f0ded 0x9ec0b7816b01de 0x11417782f10052 0x18cc20c809913de) (w 0x27c5c089a510ea 0x1cc2d5809d0122 0xfe41e140458102 0x26641480728103))) (q (q (w 0x24406680d30d81 0x1cc022809913e6 0x29bc2cf8048808b 0x2b0c35c82230b2e) (w 0x21040fd86dd00da 0x24404f876b0df6 0x16ac04c8083013a 0x2cea024c04500e6)) (q (w 0x1cc022804913e6 0x1264c786bc808b 0x1ce02287ff061a 0x84a04cc5271005) (w 0x13d4184832f036e 0x22458f89a511ce 0x185c11183d114de 0x16320dfc24d1086))))) (q (q (q (q (w 0x10442941d18442 0xde604e80728427 0x1f040df80910dfd 0x1dbc3f287850e36) (w 0x1ffc0398379013e 0x2c1c35e4073808a 0x33406a86ff06f3 0xd32022c04500e6)) (q (w 0xbc4449827b06aa 0x1b454c84250c3e 0x106402180c300be 0x109444f867480e7) (w 0x13ee20c865d0e4e 0x1e2403680b91505 0x9444d2836b1532 0x1ce20c807309f6))) (q (q (w 0x278c37689f7010d 0x9441b5884307ee 0x1b9c37b86ef0dfa 0x1b436844fb87a2) (w 0x167e02181fb0186 0x167c3c5892d16e1 0x9441b5884313c6 0x13ec394879f0f7e)) (q (w 0x1ce414852700e6 0x2da2cfc2511389 0x71c285801b0692 0x90c2af8219042e) (w 0x187c4d28b510792 0xa44c1401b8b2e 0x2d7403940b78186 0x6e2cf801a8693)))) (q (q (q (w 0x6bc4ae81890d15 0x6c0988041149a 0x296454c8b070692 0x1064022852700e6) (w 0x1ce14187988037 0x250c10d81df0185 0x6c18d41af826e 0x13aa00dc52d14b2)) (q (w 0x183218dc0db01ba 0x119c5b143498632 0x13e40fa853b03f2 0x2e0a285c875103a) (w 0x167e02080c300da 0x1fba2d5c24d10a2 0x1ce01c835500e6 0x173633f8a590d99))) (q (q (w 0x1a042e68a590db1 0x1b7a2e6c08704f6 0x278c0fd85cd14b2 0x16ac02b836b1086) (w 0xed402c45cd8036 0x2a4c247817d0296 0x1fcc0fa81f90862 0x29844028aaf0e3a)) (q (w 0x175c34a86470ee2 0x17321dac9a5079a 0x17c45b45cd8a5a 0x36c34b87068c1b) (w 0x149c2e640db81b2 0x124e24982788b9b 0xf244a689b310a9 0x197643a89a5103a)))))) (q (q (q (q (q (w 0xb3207fc18d01fd 0x1db43b884f904b2 0x7142b242cd849a 0x1e2a0e2c1b3038e) (w 0xa9422882eb0506 0x127c3dc84d508c2 0x10c41a2848b055a 0x1eec31986470246)) (q (w 0x1f0c32e88750d2a 0x1c343da87770a16 0x1efc3af824d0f72 0x524336456586d6) (w 0x17a40fa853b0a9e 0x19dc1ed84f9044a 0x269416885970d06 0x17ac084466b849a))) (q (q (w 0x19b435784530616 0x122c08d812115aa 0x13ac273849f0626 0x1ed43bb8199038a) (w 0x21d447486330e1a 0x1d7c12686950c8e 0x1e2a084c7bf0862 0x20bc13d82830d02)) (q (w 0x42403681e301de 0x2d343dd86d1036a 0x1f0c443865d03f6 0x26941e482d10cd6) (w 0x9343dc870d0eee 0x3fc1b587bf0ebe 0x11402b8565082e 0x14b400d85cd0213)))) (q (q (q (w 0xa4497401b8a4e 0x14b454741c594d6 0x8c05b45658036 0x2c3429d40b7925e) (w 0x86401088528b9b 0x9dc137847e8cbb 0x11401188530656 0x26941e483c3078a)) (q (w 0x11fe00d856510a2 0x11fc335c9cd0399 0x2e0400d856510a2 0x96442d447f8aca) (w 0x1634579881484b3 0x3741348af9045e 0xf0c14f830f1392 0x7d40fc853b111a))) (q (q (w 0x269433b86830792 0x19d62d584f90b2e 0x37c0778a2515e9 0x123408d812102d2) (w 0x7e42a38535055a 0xf240fa85cd078a 0x19dc34186330c8e 0x21d434a89a502e2)) (q (w 0x1fdc11285e90b2e 0x1fbc3f087830e32 0x17362d586750eda 0x13f409081f902f9) (w 0xab44e4848f0912 0xb441e183c5061e 0x269421886470792 0x20143b887fb0d2a))))) (q (q (q (q (w 0x16ac2e687f30e3a 0xf240e645ab898e 0x9343b6877104b2 0x159423f85ab0cd6) (w 0x2e020e6c0450036 0x1b6a0e6c1cd0aca 0x96636c86df16ae 0x1c602f80710ac5)) (q (w 0x40c1f380a50491 0x156c2af832d097e 0xf242a2833f0656 0x15c1a88263052e) (w 0xc3c16883ad0a5a 0x71e0e3872e8207 0x7ec12c80710205 0x22341e483c3061e))) (q (q (w 0x165c33b801b134a 0x21d4474884313c6 0x24ec5aa86950c8e 0x15944288045039a) (w 0x167a038c5651702 0x40e2b28071049a 0xf0c187860d06a5 0x210c4d289e30792)) (q (w 0x14b402b836b0206 0x149c2b2801b00e2 0x1f0a038c09d0037 0x1ddc3dc87bf0a16) (w 0x165c33b83b5111a 0x214420b80db1702 0x20c02284c700e2 0x175c36240db8036)))) (q (q (q (w 0x1c408482ef059a 0x7c0b780ef004e 0x14b400d802501b6 0x6c04f80711702) (w 0x24ec49f801a81b7 0x18bc50840db81b6 0x2084077861f1312 0x2b540b78431084a)) (q (w 0x1d9c3b6876913de 0x9c20c824d10a2 0x2b2081c025003e 0x42427d8ad5126a) (w 0x94013804500ae 0x187c296801b00e2 0x6c0818597134a 0x6c0488071008a))) (q (q (w 0x24ec5aa80711702 0x6a038c04501b6 0x6e2938071013e 0x1c606a80d30d3d) (w 0x11ba056c9470035 0x6e056801b003e 0xbc200fc4311589 0x2a6401c40ad807e)) (q (w 0x10c061805f00da 0x14b420c87af14da 0x1f0440188751122 0x149c00d873904a2) (w 0x2c6c3b740db931e 0xf3c4f1880711e6 0x3fc3f3840d0072 0x17c0368a990132)))))))) (q (q (q (q (q (q (q (w 0x36c10988b70f5e 0x1f044a380450832 0x2d5448240998036 0x5dc5148161100e) (w 0x36e3b7873904a2 0x12207fc65d0389 0x3fc10e881502ee 0x28aa024c73904a2)) (q (w 0x201c5b386ff0586 0x5dc51480db14de 0x1dbc39c82510d7a 0x15b42ec85bf131e) (w 0x24ec024876f1612 0x94404c8947008a 0x126293801b0e72 0xa24140831d158d))) (q (q (w 0x278c168835506a6 0x1dbc1268843134a 0x1e1438d8803016e 0x17c3d787f10fca) (w 0x106445b806d1532 0x6c02485270426 0x2caa024c099128e 0xa4c1474099888e)) (q (w 0xfa419540b784e2 0x36e1ad83c7078a 0x36a07fc1230419 0x149c04f88e50046) (w 0x10c1ae40db8a5a 0x40c29683908207 0xe2424940db81b6 0x1a02084c38b0706)))) (q (q (q (w 0x77c10d41c5945e 0x77e0218328839b 0x9e212cc2c31265 0xa3e1c583890fce) (w 0x1d02149c0c90d3d 0xa3a166c0db1322 0x1e41c183eb03e2 0x2632147c35b071a)) (q (w 0x1e4166828f03e2 0x261c1ad838d054e 0xa3e0378ac280f3 0xe44153c9810855) (w 0x1e61ad8079132e 0x1b32166c997054d 0x33c350432986e6 0xa4c360433f818a))) (q (q (w 0x1ae406786dc8527 0xd6c193842a86bb 0x1f9a03cc98700f2 0x36c193c74b03da) (w 0x21642d7407980f2 0x1e61ad807901b6 0x1cf206dc23512d5 0x9563a786e904aa)) (q (w 0x1ec21c1c4c31071 0x1bbc3d487ab01b6 0xed628e89de81b7 0xe2c1c8888b1026) (w 0xd6c216842b0736 0xe2c166439180f2 0xd6c03c842d0736 0x147405b8980859b))))) (q (q (q (q (w 0xe2c2158391059a 0xd6c03c842d0736 0x2de28d81b080f3 0x263a166c7df04f1) (w 0x250c05f435b813a 0xa4e19f82928723 0xcfe36480c50dd5 0x1f0a1e2c0790b2d)) (q (w 0x15c43ff43c78e02 0x35435b43e98ade 0x105e03c85e8881b 0x1d82237c0790c7d) (w 0x10343e5447f85fe 0x1b4c06786b0881b 0x3dc2de407180e2 0x21cc20a449380f2))) (q (q (w 0x1e458444fb92d6 0x158e59e87cc8a17 0x1f022b2c57b0f35 0x155426a456f8af6) (w 0x167e0fa85868b2f 0x21ea2d5c4b512f1 0x1e440a45bd8712 0x15d42bd88068b9b)) (q (w 0x18361c6842c8bd3 0x1f0a317c25115bd 0x3dc352463f8aea 0x11fc3b5465d8d6a) (w 0x158c3e9447f8eb6 0x19ae2ba8a428ac7 0x19d63f680f70ea1 0x209a340c07910e9)))) (q (q (q (w 0x1e431a468b80f2 0x16ae45785aa8c6b 0xd42362c9670f35 0x1e4212435180f2) (w 0xeee03c83ba884b 0xeda1dcc0790771 0x1e41aa43b780f2 0xd5e03c835686ab)) (q (w 0xef21a9c07906a5 0x1e417443bd80f2 0x1c0603c88cc85d3 0x26e2397c0791349) (w 0x1e4277477780f2 0x15b603c856c89df 0x210a34ac0790d29 0x1e4301481580f2))) (q (q (w 0x199e03c86668c07 0x104234bc0790d2d 0x1e400e441180f2 0x34603c80d0803b) (w 0x8e240bc079148d 0x1e4417423980f2 0x209e03c89c89043 0x2092417c0791649)) (q (w 0x1e44eb482580f2 0x210603c89d49073 0xec227ac07909e9 0x1e456e43b180f2) (w 0x169e03c85a69087 0x2222242c0790909 0x1e459a485380f2 0xd1603c834490b7)))))) (q (q (q (q (q (w 0x225a432c0791441 0x1e402c487380f2 0x21d603c8a6e80b3 0x2cca2eec0790bb9) (w 0x1e45ac488780f2 0x222e03c8b709113 0xdf244bc0791481 0x1e44e7437d80f2)) (q (w 0x4d603c8134913f 0x1ca00dc0790035 0x1e4022407380f2 0x6fe03c81be808b) (w 0x20ca024c0790091 0x135203cc97d0a7e 0x10ac4be82dd0a7e 0x72419c7e3085a))) (q (q (w 0x22be018803302d6 0x1ec245dc9e306a9 0x18a41a848cd8aea 0x1fa2314cabb0fe6) (w 0x146c41947e98aea 0xec604483b091cf 0x8e2479c28306ad 0x4540b442398b26)) (q (w 0x164e2e487ce822b 0xdde1bb837b0bd9 0x1bf21bdc3430859 0x2022497c805046a) (w 0x11a2404c123133e 0x79406f44698222 0x3c407a811d0b12 0x93c2df816302c2)))) (q (q (q (w 0x1bf458386ba81e3 0x1e624a1c0cd01aa 0x10ac3e742eb85d6 0x188a4b3c943128f) (w 0xf143414623813a 0x21ea4c1c5531303 0x250c3e787e310b2 0x32455286fc930b)) (q (w 0x1aec4a187cf0fc6 0x1a0c50c8608930f 0x1db453487f7078a 0x2743df806d09f6) (w 0x25840608083004a 0xf2401b898f16c2 0x2c1c37e82350aea 0x13ee4c28805130e))) (q (q (w 0x30400c85370859 0x13ec3cc803d017e 0x13ee4c389430f9e 0x7b43a9852b12f1) (w 0x200c4dd82dd10b2 0x13ec3fe842d073e 0x259c3f189430f9e 0x14de1bd842a89f7)) (q (w 0x10b41fe82ab0055 0x33c35d80c50dfa 0x250c3e784fb0dbe 0x250c3e7842b0fc6) (w 0x12ee25d849a89f7 0x1a5a2eec2510bb9 0xaf425d46978246 0xa8e15189a2857b))))) (q (q (q (q (w 0x12ee2758a090779 0x59a125c3ef0495 0x9ec431416792ea 0x25740a780ec90c7) (w 0x18441db40ed8262 0xc6431a414f8c02 0x250e18c83bc8c6b 0x258602b89a91155)) (q (w 0x17a433587e900f1 0xe6c1c583b510de 0x1fea03cc86f0bd2 0x11843148431092e) (w 0x135418c87f31276 0x208c16e863f03ae 0xe6c1b088e709ba 0x17a44be838b119a))) (q (q (w 0x1e4437866b0fd2 0x1e4215886e80f3 0x18a634784b280f3 0x17a41cd8ac100f1) (w 0x10b42ba886f0fd2 0x16044cd407990de 0x16042bf87cc8bd3 0x19ae55985e88c7f)) (q (w 0x3ac07280e90bd1 0x157412085e88d1f 0x21ea3f4c0791512 0x130c08484271182) (w 0x14a428f88c915d6 0x15ec401410980f2 0x21be21688c89047 0x1f222e0c53d0b81)))) (q (q (q (w 0x10b431f48c18b02 0x259e2c087ca919b 0x24e64db893909b5 0x10c44bac5810f9d) (w 0x259c09188c10916 0x16043a349858ba2 0x16fc0af80f7130f 0x7409189850c9e)) (q (w 0x17a44b388c1031a 0x155c0d884270ba2 0x148428e85130aaa 0x12fc25a84d30a86) (w 0x146c0b88569093e 0x256c335455580f2 0x270a335c0790ac2 0x24e42aa8a3503ae))) (q (q (w 0x23344ac886f0212 0x26260d2876a8aab 0x2636575839b0c7d 0x22924c8c57b0ff1) (w 0x107c2aa49978af6 0x107c4628078883f 0x107c1da88c90986 0x15fc16643b58212)) (q (w 0x155408489ae859b 0xed61da8aeb0a3a 0xed420f81091381 0x266e28e88c8918b) (w 0x269632f89a3918a 0x240e575890300f1 0x240c0c4895b132d 0xb6c26c84d508f2))))))) (q (q (q (q (q (q (w 0xea426189bb1026 0x1554084807915d6 0x268c46283b5083e 0x426462851d134a) (w 0x223c0e2c27d0389 0x1e4335851d097a 0x2324084863f075e 0x147c49c43b58856)) (q (w 0x2b941da854309a6 0xebc33584bf0bd2 0x42421588c90c7e 0x125443d410980f2) (w 0x1e408489a30986 0xb344c6842c875f 0x268c1fd83ff075e 0x1e32084c0790212))) (q (q (w 0x181a1d7c1090b02 0xa0c4fc867f093e 0xbf435843b58862 0xcc420e82670bce) (w 0x29941038415077a 0x6242f785e9036a 0x12cc00e8653031e 0x242c56281210246)) (q (w 0x18dc31886170c8e 0x1e42a2856908a2 0x18fc26388c90a62 0x110c21883af056a) (w 0x2afc18f83bc8313 0x12cc32886550b06 0x191c56280d90242 0xad431b86310c2e)))) (q (q (q (w 0xc7c0d484ba840f 0x107e0908628883b 0x185c1068ae30829 0x2b14327864d0b2a) (w 0xad42a2841d083e 0x23a419c84e488f3 0x2b1418a86490c96 0x22c2c1841f115a)) (q (w 0xa1c103881108f2 0x110c0c4826304fe 0x18fc26380790a8a 0x19920c4c431075e) (w 0x23a41d983a10672 0x1f12103c4890c92 0x22c20e43a18b02 0xef410383b68767))) (q (q (w 0x162c33985ed062a 0x1144008827f0766 0x185c407881108a6 0x1224324864d0c66) (w 0x11842a0847d0312 0xb2425e84d909aa 0x10c41da887f04fa 0x18fc1b080790a8a)) (q (w 0xe8446485310d1e 0x25d20c4c3af056a 0x21c40c483b38a36 0x143c14541899192) (w 0x8ec53d428b87e2 0x19242df8633109a 0x63400e89850c9e 0xebc31f85690326))))) (q (q (q (q (w 0x23044ba843103fe 0x27620c9c17112ce 0x2406b8267063a 0x21340af83510d0a) (w 0x19242df88910c66 0x15a409189850c9e 0x18fc26388c90a62 0x25d421881ff0742)) (q (w 0xebc460828312ce 0x107602f8518876b 0x42c31d81210b49 0x115c342848b01ae) (w 0x1814416894b08a2 0x17a40da841d06aa 0x131c29885210326 0x25d421883a10c7e))) (q (q (w 0xebc460828312ce 0xe3c43f83b5003a 0xd8414a81711192 0x28d424f84bf0ad2) (w 0x62428d828b11c2 0x18fc464807912ce 0x21520c4c8c10d1e 0x232403c81890a7e)) (q (w 0x15043f441898c7e 0x12d442a81938c8a 0xe3e31f88c900f2 0x18fc464819309a9) (w 0x21c44fc83b28327 0x21fc1d788c906c2 0x18ec08f85a4876b 0x1a1424580d70216)))) (q (q (q (w 0x20b44a5845108ae 0x29ac01088b4883f 0x107c302835500be 0x299220fc569003a) (w 0x46c2f282150332 0x242c342848b0c76 0x1814300882d1296 0x6d420f841d06aa)) (q (w 0x131c29883610a8a 0x21fc14183a10c7e 0x10c403c8295075e 0x259c464851b12ea) (w 0x10760148932842b 0x22542ac82150362 0x9f424f85210a36 0x232403c863f097a))) (q (q (w 0xed4145826f0d1e 0x64c24f84bd04fa 0x6242e8838f12ce 0x18fc46480791182) (w 0x626464851d0d1e 0x1fc20c9c8331045 0x8560c4857b12fa 0x2252145c65f0311)) (q (w 0xf241db438f87da 0x180424f861113ea 0xad433f89f90632 0x854461838f0ade) (w 0x6241b0807912f6 0x8564c881090aca 0x3ac07280e9132d 0x107e1ff81ca876b)))))) (q (q (q (q (q (w 0x8544dd852b0b5d 0x1e41da841f1196 0x8560c481930516 0x19fa23cc18912fa) (w 0xc643eb83b7117a 0x1edc0eb83c9056a 0x1e4444787a50fb6 0x1e41c784790896)) (q (w 0x64c14583610212 0x64e0c482150716 0x64c0ebc3ff0a1d 0x64e0c4821500f2) (w 0x11242a0887b1299 0xe6c03c819310aa 0x6220c9c189042a 0x149c2d742158856))) (q (q (w 0xed410a887b073a 0x1e40c984dd11ce 0x284c40d41938312 0x21dc03c42158bea) (w 0x2bac1ca898d059a 0x1e5a0c4c1890326 0x23320c9c1090afe 0x624216428b8312)) (q (w 0xe560c4886e859b 0x10b443f43b58a3e 0xed618c8189076a 0xe541d9c8e70765) (w 0x15ba1cac28b076a 0x62403c88c912d2 0x26b451a83f0876b 0x1e4438868f08f3)))) (q (q (q (w 0xc3c1ca83b5059a 0xfc423d86990516 0xb343478871135a 0x1e41878395076a) (w 0x2322166c28b0312 0x1e4347828b08f2 0x26b41f8847b0d32 0x2324145818900f2)) (q (w 0x147c19543958d1e 0xed6464851b04de 0xed413c85110a85 0x23240c484bd0d1e) (w 0x69433143b580f2 0x261c43f85d10506 0xc944ba89a90862 0xbcc2f488c10a42))) (q (q (w 0x11f423a827907e2 0x259c1da846108f6 0xa2c25f84bd096a 0x1e434788c9059a) (w 0xfc42e042f3872a 0x1a3c464847b0876 0xa2c17984d500f2 0xc9626a828a85e7)) (q (w 0xc9403c853d0ab5 0xa7434243259192 0x19bc4fc82830c4e 0xedc28f820710fe) (w 0x19343198617077a 0x151421884890c92 0x14c41d0828b098e 0x232428d8975056a))))) (q (q (q (q (w 0x2d5403c420780f2 0x10840ec894e872b 0x23a4043845709d6 0xa0c26f882d1122) (w 0xedc43f86150c26 0x10c419283c90a3e 0xb341ca8967056a 0x24ec46088710a62)) (q (w 0x23241d984dd1336 0x259a192c28b05e6 0xc9424f84b5040e 0xbcc438899b1182) (w 0x10b4166828b00f2 0x107409c42078312 0x81c21383ae8273 0x23b443d428b8312))) (q (q (w 0x1e43c881890516 0x64c0848565075e 0x21cc39e4079840e 0xee2084c9e10ece) (w 0xfc42af41898632 0x81e18c83568327 0x72145c47d0a85 0x22407f42cd903e)) (q (w 0xfc423d854281ff 0xc643c589ad05e7 0x13dc18788fd064b 0x14c40d284e709d6) (w 0x93c34088e90f22 0x1e408185210e82 0x1e441878324872b 0x40c29888fd0f32)))) (q (q (q (w 0x1e44179432589ee 0x2844a242f38206 0x191c34088e905e6 0x1d0412780790d2a) (w 0x1e641ca875b0a42 0xa2c14642f38206 0x157c4d482418482 0x85c56b82408517)) (q (w 0xa2c1e486350106 0x13ac0cc82f30f16 0x1a0447484f7064a 0x1e42908741049e) (w 0x23f43cc83950eb6 0x26b210bc1030a62 0x1e2c179853d0b2e 0x85c413830f0632))) (q (q (w 0x1d04127853111fa 0x40c3cc80790a42 0x1e4c28d87990862 0x1e5210bc51d0206) (w 0x2554081821716aa 0x9060fd86cc842f 0x153a140c28108a1 0x287c34a428b9302)) (q (w 0xbce03c85cc851b 0x2262192c5271629 0xe8629583958a3a 0x1e821d7c35b00ad) (w 0xece1d786ad01aa 0x1bba1dacaed0855 0x33c06486cf161e 0x1e941d786ad0766))))))))) (q (q (q (q (q (q (q (q (w 0x2941da842c875f 0x1ab40218b1c8767 0xecc3d08b07017e 0xecc04980568767) (w 0xed61e784248767 0x180a1f8c3b30d9d 0x15c4145441d9296 0x4140b4428b8942)) (q (w 0x1ac01888f8820b 0x1e40bc88728843 0x108621087270e86 0x1d0a21dc07910e5) (w 0xfc2210c421162e 0x1c0437783f183d6 0x11e63a183af08eb 0xf12192c3250f59))) (q (q (w 0x12ee550849580f2 0x41225fc9550989 0x3840d881530742 0x131c09984bf01ce) (w 0x54e44c806b0842 0x150c489884b1439 0x2bd459f87a08743 0x134437780df053e)) (q (w 0x153c12d82350466 0x18cc1d084f71112 0x54c3d484a10d02 0x1e943ba870b0f46) (w 0x7b444c8aa100f2 0x196c3a181e503d2 0x13743d884bb0d06 0xaec04d4153864a)))) (q (q (q (w 0x10943cf86ef0792 0x1e843c483b5112e 0xd841cf83851476 0xebc03587b102a6) (w 0x1b3c44c80790f4a 0x12ec30f874303d6 0x137412c806a8137 0xc941e88a450f3e)) (q (w 0x244c13d882082a7 0x8ce4a082f10f52 0x258212cc84b104d 0x4cc15e895d0812) (w 0x61c11982590f52 0xfc1968335065e 0xc2418286ad06fe 0xbfc18684250f12))) (q (q (w 0x1dd43d187a102a6 0x2a8403c8421075e 0x1d0c0f681eb1132 0x26c19284bb0c3e) (w 0x26c43e86ef00d6 0xecc3a181eb0d9e 0x26e3a181eb0d9e 0x21e40a9c4f301b5)) (q (w 0xf8c06d41878f4a 0x299206dc6ef0f62 0x14743d687a70862 0x1e8406d85450a36) (w 0x1b3c33983b3030e 0x7b40f281d30302 0x874130889903d6 0x1d0c1d7870b0f46))))) (q (q (q (q (w 0x1764240809b098e 0x2a8434088e90d06 0x13dc519418780f2 0x38428e8a7f0f4e) (w 0x4ac45581d30902 0x108426387430362 0x2a8434088e90136 0x3863d6807900d6)) (q (w 0x384073851314fd 0x226428d84c70902 0xfc406d40e1830e 0x1204263874301c2) (w 0xecc0a940db8d06 0x1a0c2408b2f098e 0xf1407080db0f42 0x15aa06dcaa100f2))) (q (q (w 0x3bc035842112aa 0x26e06d87a90136 0x226206dc1ed0e85 0x4cc4a4409b8136) (w 0x39e298852e81c3 0x127c5448ae709ad 0x54e08d812b0916 0x1b3c0c3c3850a85)) (q (w 0x7ac25e85570363 0x54c52b811509ae 0x252c03587a50e86 0x1eac03c8aa10c06) (w 0x134c0d841158136 0x144c54481eb097a 0x1e9c21881151616 0x1ea43d2874300d6)))) (q (q (q (w 0x1ebc28e809b0f56 0x1ac3d680e101b6 0x39a070c09b0f56 0xe1459840e7872a) (w 0x12644df84d30a86 0x45658587a5146e 0x190c0a9c1d308e5 0x23a40f4822f09ce)) (q (w 0x180c34085cd105a 0x1c2c3d187a90862 0x4520d8c7a7075e 0x1eac0b881b10266) (w 0x246408241b18f5e 0x2402117c09b0f56 0x4407984a9034e 0x6d4229848b09ce))) (q (q (w 0x20b44a588e908a2 0x180c34084611156 0x1ea426d89190862 0x8bc08d81330256) (w 0x1e8c03c8aa10362 0x1eb43a187750e16 0x1ec404d87ab00d6 0x1ebc1ca87a701c2)) (q (w 0x23ac301401181ce 0x46c09987a90862 0x26c3d5806b045e 0x1ebc55080790f4e) (w 0x122a073c7b109f2 0x180c2e6894b0a92 0x46c09987a90862 0x122a079c7a7075e)))))) (q (q (q (q (q (w 0x252c0f48549159e 0x1ea421886030b9a 0x39c0b880f3022a 0x14043d780791542) (w 0xe543d3801109f2 0xebc3d180e10f62 0x1eac03581ff0e86 0x460ac87ad0136)) (q (w 0x44070c3951275 0x22ac28988988023 0x26c3d584b50aba 0x46403588ab047e) (w 0x25244bb8855025e 0x38404d87ab00d6 0x3ce09b806a81cf 0x4560088a7508f1))) (q (q (w 0x17ac168825b0aa5 0x11e41e286830d36 0x6d422a832d04fe 0x11ec45580f704f2) (w 0x36c3d7847d118e 0x1dd438587a308c2 0x26c3d587a50e86 0x1c9c53a8603105a)) (q (w 0x11d206dc7b10022 0xebc06d84db02e2 0x29d407387b10e86 0x1eac25c87890022) (w 0x126424f8a370136 0x61a06dc0e101e6 0x144c54482dd09a6 0x21cc48940e19352)))) (q (q (q (w 0x3840c886ad0066 0x7b43d781eb0d9e 0x3863d587a502e2 0x118456588c71131) (w 0x1ac07084db01cf 0x1eb404d87ab0e86 0x36c301882d0f52 0x44393878914ea)) (q (w 0x26c073874280d7 0x180c41687270f5a 0x452008c01114ea 0x1ec400884db02e2) (w 0x1eac06d87a900d6 0x146c03c81030136 0xad41de40119132 0x1d043a7806b8632))) (q (q (w 0x1cf204dc7530e8a 0x126a06dc24d10d2 0xda42f640e18236 0xbec11e40e786c6) (w 0x45603c872e81e7 0x4c450785230225 0x44c22f816e8233 0xbc41778029008e)) (q (w 0x88c02c4029808e 0x11bc04d412b8112 0x14a449f80790022 0x5bc089845b0a46) (w 0x2fc041809f004a 0xa6014873d049a 0xa6014809d0231 0x26e064822305e5))))) (q (q (q (q (w 0x2052014c0410051 0x2052097c2831176 0x61e4f1816f80f2 0x1a020c8c183082d) (w 0x2d8435241b180f2 0x8ce1128982845f 0x9840bd817f0b3d 0x85615a8214847b)) (q (w 0x53e0438319029d 0x1dba11fc41d091d 0xb5c257425983da 0x188c09b890684ff) (w 0xaf603c823e8577 0x242c16bc0790d29 0xc9603c885285f7 0x1dfa0afc17902bd))) (q (q (w 0xcbe13282690912 0x8cc2a783390a09 0xdfe1e28683044a 0x150a1cac61d12ed) (w 0x5c459043a186c2 0xe5c1ce81548767 0xe5e12188d482ab 0x1e221cec13714a5)) (q (w 0x1e643ca87930692 0x237c3e443bd8f16 0x10261b6869e87e3 0x224439789a706a5) (w 0xa0c103441d8d02 0x1e41288814840f 0x126222fc8bb0843 0xa7c234446f8266)))) (q (q (q (w 0x11d60e7886888d3 0x136a013c02710cd 0x9c49a445988b2 0x9c0e78aee804f) (w 0x9c4348720804f 0x9e12681cf04ae 0x229c126809d0e41 0xa223cc2510e4a)) (q (w 0x732013c479004e 0x12e604e847b8262 0x11c623c8471004d 0x11c43ad88b908f1) (w 0x11c43ad84b9049a 0x9e1268479004e 0x2a2a1ccc3f50731 0x14440c9447188fa))) (q (q (w 0xdac212419384de 0x11f62258ab888f3 0x72a25cc1791631 0x15fc31744bb87ea) (w 0x131612b883e897f 0x64a1dac5730769 0x15e400d419384ee 0x57e128815e8037)) (q (w 0x25e205bc521016d 0x93443a44d38986 0x49e06c812689ab 0x8ca04dc24d0135) (w 0xe7c0aa4233849a 0x135e2b9889e82ab 0x1982076c09d01d9 0x50c40444df84a2))))))) (q (q (q (q (q (q (w 0x6fe06681be8287 0x6a288c07904c1 0x95c249401b8a62 0x8ce2ba82328927) (w 0x3b2051c0a314b9 0x16040df40ed8082 0x146601888be837f 0x17aa115c22b13f9)) (q (w 0x2db21e9c3d707a6 0xcc35c43d78a5a 0x14fe2b3872e8a5f 0x1dba2a0c9630ec1) (w 0x1cf22a1c6c903f6 0x7b43ff454984b2 0x1dc22abc7510aab 0x156646986eb046a))) (q (q (w 0x18e22b2c28306a1 0x12722b3c0d10bc2 0x186224bc49708fa 0x2d1c3cb449d8586) (w 0x1d3403186d88ad7 0x1ac21a9c56506a6 0x15be49486f10192 0x10922b8c80b0b99)) (q (w 0x4f40934575922a 0xa740a341278412 0x13c6278897e828f 0x1be22bcc9170e9d) (w 0xa0c569457b8446 0x100c37a887a8aff 0x162e11186ec8b03 0x1622cbc1770135)))) (q (q (q (w 0x7ac368459f8246 0x17462fb86028b83 0x1ef43fa83490fd9 0xa322f2c7ab0ffa) (w 0x17a618c8635140e 0x33437088790fa1 0x2c22f7c7e7018a 0x9840a0804f0372)) (q (w 0x168c2ef80ab0152 0x1f4406a86bc809f 0x2ae0fd86c08153 0x7a433486790b0d) (w 0x19457040b183ca 0xb2c16984888283 0x214c0e988648373 0x20e2165c2250246))) (q (q (w 0x33436945738ae6 0x31437845a38d82 0x1da421887668beb 0x184e53b874e8c0f) (w 0x9e230ac1230989 0x15b2151c2b90546 0x9456a42b980f2 0x17e417446198bf6)) (q (w 0x25dc1ca81948bf3 0x121c319823a832b 0x174417484930d02 0xa1c47f43958506) (w 0x6e414b831f062a 0xad432c843105d2 0xc56301894b0bee 0xb12243c7d71681))))) (q (q (q (q (w 0xfc448842c59296 0x1e8a249c7cd0f96 0x10fc3da87e11592 0xd2435b45d1888a) (w 0x189e357861d8d6a 0x1d843e6885b0fa5 0x78c29381b28c53 0x10ac16f89ba8367)) (q (w 0xa0c46e42df885a 0x105c26682328c5f 0x38e07181968c63 0x250a0cbc3030dd9) (w 0x1a7231bc2b50112 0x3b623680ed0262 0x1ce231cc1830d6d 0x944524463f8ba6))) (q (q (w 0x93c29580da8c8b 0x192e51e88508c93 0x20ec52c801700b9 0x2144395809313ca) (w 0xa0c209401784a2 0x86c0ee816680bb 0x104098809d08da 0xa445c83230a8a)) (q (w 0x14843b74131849e 0x776293884882cf 0x187c449867f0eda 0xc8c5b7833f084a) (w 0x1d9c02b8569075a 0x9345af80270c92 0x104e09888490a5a 0xc8c1d6854507ad)))) (q (q (q (w 0x93420987611092 0x4c442485210262 0x15c17b816687af 0x2594126876d0a5a) (w 0x15641eb806d03ba 0xc8c09888490dd6 0x1ce2098c545049a 0x1c9c04182f70a42)) (q (w 0x236c373852d14b2 0xb342a285270e6e 0xaa20b3c13104a2 0x9440b382cd0a42) (w 0x191416641678262 0x14b439341dd84a2 0x5a154c251059a 0x4c416683c9079e))) (q (q (w 0x18fa00bc16704a2 0x1ccc283821d0a42 0x17430082b51142 0xa0c166805f06ae) (w 0xc6401382510e62 0x21440b381dd0552 0x192c00b86490262 0xdfa00bc13102ce)) (q (w 0x604270805d8ce6 0x12840cd848b102e 0x15b42ca88431296 0x4c612682250516) (w 0x176126818100b9 0x4c4270891d09a1 0x16440cd848b102e 0x15b42ca88431296)))))) (q (q (q (q (q (w 0x934112828b0672 0x59e250823305a2 0xb440b3829f0169 0x210c2c884d103d2) (w 0x934112828b0672 0x1e6a05ac4a10466 0x7408d80f31152 0x5c40bc81310302)) (q (w 0x1f943c2871b016a 0xa2c19c84c707d2 0x1284119824d044a 0x2d60f2876f0ff2) (w 0x3ce04188291209 0x1d4a098cafb0e5d 0x7ac0b3c8030a42 0x7ec36f41dd83f6))) (q (q (w 0x1b4166c8030553 0x1d4c02080c30a42 0xbde128824f0e6e 0xbdc126809d0ed9) (w 0x1fba1bfc56d05ef 0x217440143d78a3a 0x216415343e98dbe 0x104e2908802854f)) (q (w 0x1b7a270c5df06fd 0x2ce43fe41dd83ba 0x1cdc3f1817102f2 0x7743f188788a0f) (w 0x1db404b86fc8ad3 0x15a4402899f046a 0x7b43a985070b9a 0xf142ec81dd1006)))) (q (q (q (w 0x217427d807905ee 0x2acc1df409783ba 0x10c52d4195832a 0x24c58380bf0d76) (w 0x89411a876d0dfa 0x9820eec0970f9e 0xbdc0ee826189c2 0x982270c07909f6)) (q (w 0x2c1c130c6bb02ee 0x13ec03c873705ee 0x2d84130450783ba 0x1e439b82f704c3) (w 0x51a2b4c1dd09f6 0xf8c40a84d70b42 0x1aec1ad876d0112 0x15a43df84e102ee))) (q (q (w 0x1c640ee85070dfa 0x1cdc17b87e10f06 0x25c27d87cf00f2 0x1bf407f876c83bb) (w 0xdfc583859506b6 0x5dc4bb86bb0fee 0x774402807902e2 0x13ec2ee87fd0f7e)) (q (w 0x7b43a940ff8e6e 0xbdc07f85cc89c3 0xbdc13084fb00f2 0x3fe27d80790e6e) (w 0x3fc10e89590431 0xc45184261906e 0x9843b688d9109a 0xdfc2df87f701fe))))) (q (q (q (q (w 0x2362130c73700f2 0xd6e07f8b0706b6 0xdfe1ad80970b25 0xd6c35d817704c1) (w 0x652130c37f0e6e 0x220442a8a8d0a7a 0x8741ad86bb04c2 0x1f3c0ee880501fe)) (q (w 0x116c49d4097812e 0x25c33d8829127e 0x65616984b081ff 0x3b20eec323012d) (w 0x3b604e80970fc6 0x1db440284fb082d 0x10447240ed81da 0xd6e295875284c3))) (q (q (w 0x1164178437f83da 0x7e40b3445982da 0x206435d416783d2 0xbfc18682db0f32) (w 0x11c43fe80ff0982 0x25c4d485611496 0x14ac00d40ff843a 0xb6e40181ed0ea6)) (q (w 0x59c0c2813b01fe 0x6f43f08719014a 0x13ec17b80790b9a 0x4ee07681ff0a8a) (w 0x17ac33983110fdd 0x1d4c06f858d0a56 0x1e0c38c81ed03f2 0x6f4340881d0fc2)))) (q (q (q (w 0x59e27d82f70b9a 0x3fc2b08151016d 0x8c40b388031352 0x87409d86fd07ba) (w 0xf2407685450b9a 0xbdc27d872f05a2 0x77446c40b780f2 0x1e417b85cd016e)) (q (w 0xdac49040b789f6 0x3fe0e785211006 0xbd418282170ff9 0x4ec073891a8277) (w 0x77437e82310b1a 0x1d4c0f681e91006 0x6f43f087830e32 0x13ec17b80790b9a))) (q (q (w 0x3fc07680b706c2 0x136c3fe40b7816e 0x9ec17282ea81db 0x2b435d40ff855a) (w 0x25c17f830d0f32 0x11540778a9c815b 0x41408d848d01fe 0x26dc24f87f70fde)) (q (w 0x25c23884d912ee 0x180c4a586810c66 0x5c429082f700f2 0x3bc22a83d681ff) (w 0x1aec13d803f02da 0xbfc18680ad0f32 0x18cc04b80ff0ffa 0x5c417b80790d02)))))))) (q (q (q (q (q (q (q (w 0x118426780ec81ff 0x2dc0b882db01fe 0x2bd4418872e81db 0x5ec185830701be) (w 0x11f401f81b50d76 0x3bc083816902da 0x13ec3f087830e32 0xbdc03c83c50d06)) (q (w 0x11c429880ed100a 0x5c404b84d9093e 0x218c22a40ff816e 0x1e4340863301fe) (w 0x11844db87ef05ee 0x2dc0b8809709b6 0x41e01d809681ff 0x26dc3f782831235))) (q (q (w 0x3fc3cc80b702e2 0x3bc01d816c8277 0x3fc2e4813b08aa 0x26dc26d87ef08c2) (w 0xbdc03c86810c66 0x3fe04b80b702e2 0x2bd42f583750e5d 0x5ec185830701be)) (q (w 0x6a09dc1f503f2 0x41c0b684e10202 0x4ec35d809702e2 0x3b440280ff1006) (w 0xbdc27d8079016e 0x3fe38c87830fc2 0x7943b6837f00b9 0x1fdc0808a270ea6)))) (q (q (q (w 0x46c22a848d0fde 0x5ac15680ef08ba 0x9ec01f82ef02da 0x133c05687990d76) (w 0x1ff417f830d099a 0x5c4076880501fe 0x25c3f08719016e 0x180c4a586810c66)) (q (w 0x1f3a01fc2f700f2 0xfa202ec03f085a 0xfc3e781ed03d6 0x24ba05bc35b015b) (w 0x1f3c3f1887b07fa 0x26ec15440ed807e 0x3fe01f87cf0fc6 0x1f8c4be89bb0599))) (q (q (w 0x1b7a080c03f0f9e 0x82a083c1fb10f2 0x2364044812b009e 0x165427d87e10eda) (w 0xbdc05680790ada 0x1f8c083404f8dfa 0x1d4c209803f0f9e 0xfc4a340ad815a)) (q (w 0x3fc13680ec820f 0x13ec17b88030b9a 0x41c1a1817100f2 0xe6c07685cc81ff) (w 0xbdc1a1817101fe 0x1f3c083807909f6 0x11bc3fb40ff807e 0x3b43df896b009e))))) (q (q (q (q (w 0x10041f582dd0d06 0x1ff408083c504da 0xbdc08383c901fe 0x24ec01f87cf012e) (w 0x2b44028079016e 0xdcc22f403f80ba 0x68418b84ea809f 0x194432985830bce)) (q (w 0x43c26584b302fa 0x219414d800b0292 0x15b42df8aad02ca 0x1a544858603105a) (w 0x176218823f059e 0xa2a04bc22d1081 0x14b42d740ad89f2 0x149401f40b78716))) (q (q (w 0x2de05b842c81db 0x72207fc1770d3d 0xea2080c21d04b6 0x41e25a85031332) (w 0x22420a861105ad 0x10ac1e484030d82 0x215c36d824d0da2 0x1b7436680b7020e)) (q (w 0x43c0eb897c821f 0x4ba087c6dd0dae 0xf34456413b8846 0x2c1c2d141518796) (w 0x148c01f416780e2 0x5ae28d803e82d3 0x1f020b6cb0700e1 0xd5c18c86d106e6)))) (q (q (q (w 0x2174364418586aa 0x6d628f80108343 0x72628f834f0021 0x2c9a0ebc3ed0785) (w 0x67c10541dd91d2 0x27a42f341ff844e 0x4942dd85b9050e 0x1a0431982b5047e)) (q (w 0xc64489412580f2 0x85e0f789fe8417 0x209a113c06302cd 0x8fe03c831909f2) (w 0x1e41ea84ab1071 0x6940f281268537 0xfcc2ea4127821a 0x14bc3cb42a98586))) (q (q (w 0xb36293803e8587 0x109201fc439007d 0x1e429d42db80f2 0xbae26e832a85cb) (w 0x134217bc0790aa5 0x1e42a7430580f2 0xc4603c8550860f 0x24ea18bc07910d5)) (q (w 0x137428b432b89ba 0xd6e03c87768687 0x180a1bfc0791419 0x1e432c43a980f2) (w 0xf1603c84108787 0x16d21eac4dd1129 0x1e41fb43d789ba 0xfae03c850a87d3)))))) (q (q (q (q (q (w 0x20820e5c4dd0395 0x1e441343f380f2 0x100626e8a7087ef 0xefa208c079105d) (w 0x137428643bf89ba 0x108e03c84f48827 0xd12212c0790909 0x1e4432434580f2)) (q (w 0x115603c888c8873 0x103a02cc07900b1 0x1e4443440f80f2 0x117626e8ae888b7) (w 0x18221bec07906f9 0x1374051445f80f2 0x1ce26e80728147 0x12ea022c0790089))) (q (q (w 0x1e4024447189ba 0x11f626e86c48093 0x18d220fc4dd083d 0x137409c448580f2) (w 0xe3e26e838e8273 0x137a084c0790211 0x1e411e44b180f2 0x4be03c812e847b)) (q (w 0x11e215dc4dd0575 0x1e420e447980f2 0xef626e83bc883b 0x24221ccc4dd0731) (w 0x13740aa44b389ba 0x12ee03c853e82ab 0x8aa146c0790519 0x1374498422b80f2)))) (q (q (q (w 0x132e26e85e48983 0x15c2266c0790d15 0x1e409544d180f2 0x136603c86968257) (w 0x17a226fc0790ae9 0x1e42cf44e180f2 0xc5603c831489eb 0x17421cac0790729)) (q (w 0x1e416544dd89ba 0x4c603c81308597 0x2c0202ec07900b9 0x1e409d44fb80f2) (w 0x4ee422876a80f3 0x462283c84f0925 0x46604e82130082 0xf6411684250419))) (q (q (w 0x8e427642138112 0x8e604888b6845b 0x1452147c28f1405 0x3ac2b0855f097a) (w 0xea42188b04884b 0x13b62df82b8897b 0x142e3b483f30ecd 0xc12286c4631559)) (q (w 0x604053446988d2 0x1d9c565873c814f 0xc2411b41818ed2 0x14561e48114846f) (w 0x136228bc66f14c9 0x31c08a451b834a 0x148e0448484818f 0xe2c36380c70e8d))))) (q (q (q (q (w 0x1ba41b083c90726 0x1d1c1b08514818f 0x1d1c066874b0b7a 0x21021c5c74b0b7a) (w 0x1d541c58757046a 0x31e37483c9018e 0x135c2d7838d0e8d 0xe2e06d86e906c2)) (q (w 0x145606d80c70855 0x1d2c292c3870b5d 0x196c27b81008a4f 0x1d4424a88250bba) (w 0xe2c3ab85270396 0x1d3428a8747019a 0x7428f87550a52 0x1ba41b080c70232))) (q (q (w 0x11c43a840c781b6 0xf441ee8745046e 0x1d5426a811503ea 0xd8439f87050e92) (w 0x1ba4066873d01b6 0x8dc28787508203 0x1c143a484d503e6 0x1cf41ee83c90e7e)) (q (w 0x4041c986c70dd2 0xd840668115018e 0x1d1a063c6e901b6 0x31e3ab80c710ee) (w 0x4063a5827d0a49 0xd841c5c0cd09ad 0x40406386e901b6 0x1d1c1c680b6818f)))) (q (q (q (w 0xcec1ea40b7818e 0x1d141e480b7135a 0x8ba063c6e907a2 0xfd41eb40cb8196) (w 0x452080c273057e 0x1ba41b080c7019a 0x13cc29140c781b6 0x1cf404e80bc845f)) (q (w 0x278c01c805f045e 0x1d14008836102de 0x36c05b80c70e8e 0x31c3a388570dd2) (w 0x1d143a589d0845f 0x36c0b789e30072 0xe4e05b801106c2 0xe4c3a380cb09ad))) (q (q (w 0x1ba41b080390e8a 0x8bc3ab816f13c6 0x32e06d80b70022 0x1ba41b0838b0e8d) (w 0x2594242438b8eae 0x25f444d874507b2 0x1d2c065805f0716 0x4411787570dd2)) (q (w 0x2d1205bc0db016e 0x125434186e9046a 0x8bc3ab80b70eaa 0x2de063874701b6) (w 0x2dc063c74b04a5 0x8be0c380388197 0x1d2c0658b3f0b5d 0xcec17540cb816e))))))) (q (q (q (q (q (w 0xd8408a83c91522 0x2dc06d80cb0e8e 0x344294805684a7 0x16342f885ed0662) (w 0x1d3428882210b4a 0x1d4441282ff099e 0x1cf439f87050e92 0x5bc4f184950bb2)) (q (w 0x32c3a3811505a2 0x7e40fa829f06c2 0x14421c5c7550a6a 0xc2411b85ed03a2) (w 0x100c06286e883a3 0x8de36380d30e8e 0x1d2c06688790e8d 0x1d1a1eec2370727))) (q (q (w 0x1ba420183f581aa 0x4c01544cf87ba 0x133c352874b080a 0x4e11b83dd0dd2) (w 0xae58383930dd1 0x1b1c00980d30e69 0x35439a402b8056 0xac3528013046f)) (q (w 0x95407080588027 0x1d1a015c7570e7a 0x38637480cd0cbe 0x1c7c041809d0055) (w 0xae456180bd0b2a 0x10b416c82dd00fe 0x8d406d80e10816 0x3343a382a70856)))) (q (q (q (w 0x1b1c3a580c90d4a 0x4c3ab86e9018a 0x32401b86a48027 0xb7c025402b8dd2) (w 0x1b1c35280130056 0x33406280c90e8e 0x28c4009c74b0dd2 0x8dc352402b806e)) (q (w 0x2a941fa407f8056 0x1a943a5801300fe 0xe6c2d7802b8056 0x4c3a5842b07fa) (w 0x34c3a34013885a 0x4e01586c70026 0x16ba015c0cb0859 0x1d2c59f842d018e))) (q (q (w 0x31e079820880ff 0x1bfa070c82d0751 0x91c1df40f38bde 0x8de1ff8278846b) (w 0x95637580cd0ec1 0x1fc216cc3190519 0x299216fc76f0c2a 0x1634337864302a6)) (q (w 0x54e0f281e90b52 0xe4e37f80890f81 0x6740d381e90d0d 0x7a418f86868737) (w 0xa1c1cd84eb03ca 0x2b1422b844104c6 0x18cc2188acb01ee 0xea44a581b111d2))))) (w 0x50f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652358),(8,14362787926),(9,12214255649),(11,8389353535),(13,126456119107681),(14,11677450286),(15,109412029908202684592807978),(19,639039),(20,12215246902),(21,123707272880182),(28,12618090910408166268950),(31,129208120270962),(34,1117024664419754081),(36,1117019163707261025),(39,4464503917491354017814),(43,14362820694),(44,32989308600346),(46,11327920130544305618217787722030965290764719144994),(48,120960977182803),(53,104576326629737570555781146),(56,123155504037921),(57,846820507706404471567714803734),(60,31133418915283603353247766),(63,123707273224246),(64,1139531116342124698),(67,12618090910408166268998),(70,19949415999091713996111878),(75,37783396492987538264776733),(76,1925349),(77,32438814482449),(81,986405978688839795),(83,503638508511097504924904710654718487437346),(84,1117015862554853409),(85,85772108505116),(86,37783396492999086156791868),(88,7870322672226009646551059661111330),(90,74962034730071763123576887),(91,977381185167450166),(92,10335994001),(99,6369290704535133238451958136061979),(101,1013429225384730678),(104,846849518089030855946956030024),(109,12214329398),(111,14905419600110310195234),(112,2940990),(113,131953543487632),(115,123314123386405015691821122),(118,1761394),(120,71946493676244855658828510660783128590),(121,1139547055636545569),(124,139104932888801),(125,10846928735012546469894),(126,15975555966604409176111),(127,684626311486234648),(128,9335110967620351402099),(129,207),(130,8486322025807343861928),(131,76473708761182572614697112),(132,747786514375157185341655736334),(135,626465669962570495073618190360),(137,1035927981598785678),(138,436899747295903776),(140,14429937839),(146,80076315231497168894443141128726044007952035598401554),(147,6368961373795883989433495669055534),(148,262473513614047507931055063074),(149,50031738830877),(151,3800425643785434152982),(152,8275532637455547067864766197776416),(154,188030850195478),(156,70730241085226080816947315),(157,1080966175620202557),(160,93694961032858202682998803),(161,7383589410300383433029353218596896),(162,284383374490713567236697926273087931102226819888513058),(163,386577386038335462755241181948123470340122),(166,1026919682966642856),(167,34760011924706101771714630),(168,117269494288334069109948482),(169,4126125166683064173642484422404038145540980770),(170,76473229087284363451900019),(175,1360149213027319846),(179,123155503128600),(180,1892466),(181,2039922),(182,123155839647777),(183,3506238),(190,307042983687456028022492430370),(192,7261682063565781206096727329161263),(194,846825948315481241548315213846),(195,2809918),(196,12765664863547799822362),(197,76473450484245344258850973),(200,563012079787966481),(201,1139547609620979900),(202,307042076882518938999410982946),(203,927827292728819729),(205,11585118260682304167978),(208,1121520014756102168),(213,11289668611578937106450),(214,282280554095039643588122443794),(215,1058470169796862106),(216,3440702),(217,837770148085809302),(218,16711598166),(220,199018786078797),(223,279804675603064522010156875805),(226,9187514501980541804748),(227,139102986346675),(228,1121496368343998487),(229,9335169526510537777267),(230,842273747041992855),(232,29231292874850840706016064454992245719700066287648),(235,1139534415481421978),(238,4694475664285441633123424192337446827991564322),(239,1925327),(254,130306826453197),(255,11585073224685896048666),(258,1080992567254663265),(259,103367400792108542871592982),(260,1414163272303001642),(261,540495184048906323),(262,1414163272302936090),(263,1414162721943142426),(265,940939013525403961419945697309),(266,371416772350995155627658633295),(267,20771641885508747572701023550449287202),(275,8264825939997686505495),(277,14020088509751536082989),(278,37782326473739374294351901),(279,4243161012903638188054),(281,68726725247035),(282,9335169526507383267443),(283,9335079445721964511432),(284,11745337494),(285,108202661326189092844003375),(286,7870367244415686439280907911430161),(287,37783396492990838746046526),(288,113259899199566),(293,76170628665970734161887404),(297,542283329328759390779826683936),(298,1008908581581832225),(300,136351924568119),(304,1794223),(309,14794739153262386675778),(318,1121521666105204940),(319,277331515939638287204440408098),(320,13208337187768711700553),(322,16617195862012337906097615703833329682),(323,284758551601751304742350807087),(325,4612208498113751007292),(326,522480784197009458),(327,8855446079908441612441),(329,85772108693537),(333,4612208498112677388350),(337,8670996655769617293516),(338,128108541427911),(339,125359426855065),(340,8412701701392563765405),(343,2028466290842674116885172300431366),(345,15772434639),(347,1486237360290627659),(348,3539006),(349,1058448728984338547),(350,481939041164967978),(352,8671005662968670707912),(353,8855364976076176875535),(354,1052357241145241328294950420550),(357,37782879745444551734984751),(358,1499250),(362,1008919578443644982),(363,3407934),(364,4280162589091381624882),(365,1585320401323098144),(367,6125901788082387373775800200724527),(370,1693419988130267224),(372,1504245711217672206),(373,117661972979827),(377,34088887386144),(379,1711436585126035516),(381,3039294),(386,1657386792527921200),(387,1711436585663037500),(392,1711436585662906428),(394,156547669297411121435583051938136097832974),(395,1441184870067208224),(397,203417369329699),(400,916177787583101432530488442964),(401,1433757),(402,481918149437308975),(403,16644874422),(404,7600743172038122463310),(405,15436898419),(407,199027308986435),(411,1080987069697146934),(414,487304290122605574901487157182466651111458),(415,837755302798901281),(417,1117027412326383731),(418,4243233078743140909098),(419,150),(420,111829881547431942942285874),(422,117657945710678),(424,1540279456911474758),(425,846820506821127387566534443087),(426,1540279456911376406),(427,1540278906820018198),(429,4612208486017445355549),(430,1080947483117223969),(431,11585073225236054728730),(443,123314123386405014953541657),(444,136349978918928),(445,132506252452016),(446,7140032177226632345236223594078240),(447,931039717331005828323848421448),(449,9298280541963685626060),(450,1121521666105114777),(451,1026940026482163865),(453,41210936184959467276519700287789121568),(455,9335065931624077754483),(456,15772434586),(457,9150566931048664883227),(458,264950301457015742814237351950),(459,139100771729565),(460,9335038907277064642675),(462,15772123323),(464,136905574121561),(465,1117015867454570701),(467,1117015867454570648),(468,3473470),(469,94905289007702009469853725),(471,14362001441),(472,27808651491857247890653213),(473,9335137998015349202993),(474,12987070831177367224352),(475,1558296054712647754),(476,1558296054712647706),(477,1558296054712582170),(478,7505070978810781986970028349177906),(479,9335169526508390031475),(480,990912328638873743),(481,3948017612972844769342),(482,940939013525403965817992208413),(483,9298140883638609731611),(489,122407429003680743806222365),(490,990912328907784307),(491,8117553798412569755763),(496,123314123386407213708361757),(499,2515266406971510306941989988876316),(500,34760417753075723381891134),(501,3383355),(504,8634112177563386011744),(505,4243233078742872473638),(507,522480785270915134),(512,9297807598024261525520),(514,1139536064882999453),(516,5608458770086332391440),(518,1053965467771551777),(519,7140032177226189398194071995605024),(520,32438814507037),(521,76171477031524700146016371),(522,12765628834750780792858),(523,68723436552224),(526,542264284430116438528821035030),(527,9335169526510873321587),(528,3506223),(529,32989308665882),(530,9335137989766931775669),(537,194620672491619),(538,194621209362531),(539,194621209395299),(540,279249568330498086),(541,463901001410535438),(554,206716307021912),(556,8892262988718240293006),(557,517946946456313882),(558,626472622171535567917967384691),(559,14020088505352482938909),(564,7464223873909382567507512227364898),(565,57128644878783260614418486),(566,103366643802266),(567,1062978719843836079),(568,9335169526510470668403),(569,891425031574052344718489354278),(570,12549873719),(571,284758551638698843234070356047),(572,12987052816778924843040),(573,842273747377537175),(574,9298276019114752237646),(575,1080987069697179706),(577,13208765035231608365154),(578,4243165518152533000218),(579,9187514500331542896742),(584,3547447),(585,7342856270845887814182767992504394),(586,3383358),(587,1058470170803470504),(590,1026941125456887965),(595,297140974714950986839901093940),(599,277331515939561726010775109666),(600,96723215973965194959642656),(601,842273197286178931),(604,8855491099951259574315),(605,623984045235574534627597467680),(606,4243237584543737692202),(607,1441214007192444960),(608,986405979695562867),(609,1974501),(610,11142297321521979711530),(613,7505085835300621971024521898885170),(614,614090802635468652944632037408),(616,8855220860884745682976),(617,1117025214578606280),(618,53330273763357),(619,4612122915973915475997),(620,481917599077490714),(622,1666451723256750181),(623,8276094665860160089353458796740640),(624,465521976333532556917394300990),(625,13892796561),(630,2482238),(631,37783396497502685851615294),(632,125359426822301),(634,481918149437284378),(637,940945655644524570919362330672),(641,1139543212648243401),(642,13724918087124272185396),(643,492770742851743850281249112283767907377248),(644,13724936103172250435636),(645,579425458482892557694504747046),(646,108203325485551235583762470),(647,9335174030110165246157),(648,1441185969645944864),(651,990463861641951598581708652594),(652,127008023109647),(653,4243233054552609906714),(667,16175079600),(672,1008908581313396769),(673,136351925338170),(676,136351925583930),(678,13577348635934797389872),(682,136355548889143),(683,136355549462640),(684,138550948626493),(689,9298240005718076661856),(690,12618036865563303231567),(691,893896075285153764909821575240),(693,8855473096552094556231),(695,123155772473377),(697,4612208495364301094974),(699,30225285546890752019488808),(700,136355146809450),(701,1053928081825701947),(702,1247046469598402444111371694857565554346160134192789567782743683227720),(703,886401642377635721902182555727),(704,1139534415615557660),(705,1751936541212688390),(706,1794255),(707,14315123789751604543522),(708,1823994135250616326),(709,927827290380279867),(710,15089887040847405711394),(711,3449143),(712,3481969),(714,3547451),(715,32438747373585),(716,3186967),(717,3186971),(720,3514653),(722,14499591230488700059682),(723,4612194984015730008106),(724,14794739135668052885538),(725,76473708761182573486997692),(726,3187043),(727,16644489368),(728,3186983),(731,927841586380546102),(735,3547439),(736,119856968712247),(737,13892763793),(738,3219763),(741,11142527033691016134703),(743,3416379),(745,14020088512500852293692),(747,4612122917624927993888),(749,113809789468817),(750,62126433886240),(751,3547457),(752,3187015),(753,810743601982406719),(757,14942313105852063088706),(761,3187019),(762,1008892084880678937),(763,3481935),(764,1932087675817869326),(765,11745312913),(767,12282175630),(771,8634112156672665083962),(774,15101255833),(775,549957784193497929607120731413282958934050),(776,3416411),(777,8634112154473641828406),(778,91277847448039477437923375),(779,3514715),(780,16174669969),(781,1085496717980950733),(782,7505070978808051422927532427984912),(784,1080977172481187894),(785,15772115122),(786,3514721),(787,7505070978810781671668024774901776),(788,76171182081785596146475040),(791,108203325476538537428508710),(792,563012082002780192),(793,3449191),(795,856689267750810177992959418397),(796,1053921485226065969),(798,122408203798455938494070850),(803,3416427),(814,8486322008206566809616),(815,1843413),(819,35063091961364546388115530),(820,14315123789751940145186),(822,2454431560583041301546289728946210),(826,8855473083357954695207),(829,15772016806),(830,104576695564622343550132250),(831,103367400792108542938767439),(834,7302553858654636807934968194465862),(835,2170465435547780508135207559380998),(836,9298140877039728304144),(838,60487216347533177735584826015986638892),(840,1135039612953657449),(841,13208413754460270772294),(845,14905419600110645796898),(849,1532079),(896,562984041503260701),(897,819754099772031030),(918,1666447868389384290),(925,1053921485226065999),(942,9150593984536695742522),(1030,1117024664017289336),(1031,196819561537603),(1032,196819561537571),(1035,68723436568618),(1038,3449209),(1039,12215238719),(1042,4464634545523806371902),(1045,594245071879327059109264850984),(1046,3481959),(1050,15503909071),(1054,1058448728514674830),(1056,4612231017210392854588),(1059,13892698183),(1062,11142315338119512449038),(1064,12483674175),(1067,16980386011),(1068,15101141145),(1069,563012079788089376),(1070,16711950489),(1071,14429659278),(1072,14429667481),(1075,13892968602),(1078,1121530463204941977),(1084,139103523578009),(1085,1139536065151606984),(1089,3481903),(1090,1035941725963935914),(1093,846820508149126327687409426454),(1095,16980418780),(1096,3449175),(1102,9150593984536427307062),(1104,3416445),(1105,136354475720800),(1106,1116991675178483832),(1109,963869287847886934),(1110,14315123807345938333762),(1111,6494019569317285339151),(1112,1135006073687965820),(1113,846818694760842776950768074774),(1114,120409073827982),(1116,12550791318),(1125,9335137998015148269772),(1127,9335151511563212128460),(1128,8486484121853924925523),(1131,1035930179346415677),(1134,13208413754460270542886),(1137,132502963200105),(1140,3449203),(1143,1400986),(1144,8486484158686758821927),(1145,12618036865013211848726),(1146,2535548817784198423396314847182882),(1147,15369371760),(1149,1163287),(1157,3416435),(1158,16175169585),(1159,91277847263391892178780174),(1161,8053899350),(1163,136355146186807),(1164,136905372336297),(1167,132506654679185),(1169,14698127502),(1170,13651153631026661179442),(1171,16644243511),(1173,1135039612953886923),(1174,1261591),(1179,13208332681418425950255),(1182,1135011021960085660),(1183,15772434587),(1188,1139543212648317098),(1189,3481963),(1191,123153356161078),(1192,16710811702),(1193,13651108582383788974135),(1195,1859767),(1199,96218408771726),(1205,14020088508102268911676),(1206,131951059410991),(1207,123709823819987),(1208,1080977172749623354),(1209,8486511180284925698087),(1211,139104396075184),(1213,1026944424662982860),(1220,8855274888140710928435),(1221,16711950551),(1223,1261713),(1225,8633913996085943459883),(1226,1080983767000760399),(1230,108202698242195238399959087),(1231,1441220604195110944),(1232,1035926881885814886),(1237,4612122917624525439038),(1238,14765744338),(1239,1035947225669820618),(1240,1612416766616059942),(1242,13356005721448725102666),(1243,136905372786864),(1245,1026944424662892697),(1246,277331515939597768003812868140),(1251,76171182131347190535807180),(1253,13892796566),(1257,37783175050993312379519038),(1261,13893189777),(1262,1843289),(1263,1035945575932575944),(1265,3514711),(1267,139104396075113),(1269,13208332681419566997542),(1270,8855491110951476633678),(1272,15839617250),(1275,1695815),(1277,13892722759),(1280,13893157009),(1281,131956429406352),(1282,1139543212648267957),(1285,27586958531725566733702461551460960173513735553030),(1290,136353267761230),(1291,111829918476942290041921591),(1293,129204025663563),(1297,3652689537967054798854),(1300,11806479189566281744401),(1301,139102919409821),(1302,1116992775227015336),(1304,1286286),(1308,927843787484307514),(1311,1080990368231374945),(1319,11812593819),(1320,927843787484176442),(1322,1008919578711826490),(1324,12282183833),(1327,1080983771161567322),(1329,1080977172750008378),(1330,921139219441970303187357696050),(1331,139103523578071),(1334,1117005966950203489),(1337,1540283),(1340,118759470399542),(1342,927825095786635288),(1344,819754099772031039),(1346,1135030815786868892),(1347,1053955569616691217),(1350,1139544862318485692),(1352,990912328639144093),(1353,13355929156955920621615),(1354,1139540462795194525),(1355,783709904019308590),(1356,1117015867252736089),(1357,7896134288640320413774),(1358,11812593830),(1359,109411734719758510718410799),(1361,15101288605),(1363,111829881506892948957519927),(1365,8855256877040266960950),(1368,1135020365459718241),(1370,990912328102002771),(1371,9335137972723561955484),(1373,9298194954321929101383),(1374,1117005966950203505),(1375,122407096840672632358789126),(1377,11745280145),(1378,13355924648408021327914),(1382,9150566931049000927325),(1384,9150404784419448447030),(1386,132502896590993),(1388,9150620988537844391975),(1389,139103322177693),(1400,9150639005135377129515),(1402,122408351372412926619615298),(1403,297140974715081604424039538722),(1406,6369300612288459218998474782474287),(1407,15089981642828597788706),(1409,3367551376800435427685103380448792050972033058),(1411,1286289),(1415,125359426347161),(1416,126457730220207),(1417,129208052793519),(1425,16980385949),(1427,4125806661722910743014263376384913609589063714),(1428,1286294),(1430,1135039061318303868),(1435,59822521210098784730589738204687302694),(1439,136904500322461),(1441,136904500322523),(1445,102816619552921),(1447,810742502202146832),(1449,125903745851471),(1450,139104396075234),(1453,810742502202245148),(1454,1695901),(1456,1794193),(1459,9150512881256066572303),(1460,123157584068704),(1461,1117016417008943256),(1463,8043618171438351753274),(1465,8486484144393913065499),(1467,8855121769051915493463),(1468,8486466127797655748697),(1469,74961665921321318558793817),(1470,1499289),(1471,12483747926),(1474,16980074653),(1475,131951596871792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c14381ed0fe1 0x1f4117428784ae 0x22ca03ec24d0b82 0x89c03e439b81a6) (w 0xa143c6407d875e 0xedc041808b09c6 0x278c30b83570772 0x1c40b787c50e1e)) (q (w 0xdc41b387b30632 0xebc0b3824d06da 0x89e20183c907f2 0x93411381870735) (w 0x89e20183f902ce 0x170c3c683e916d1 0x1ec06987b300e2 0x1f4009822700be))) (q (q (w 0xebc0b38541049a 0x1ee5c2840307f2 0x59c0f5852d0025 0x17d203dc40300f6) (w 0x1bd203ec16701a6 0x2fa069c6d7018a 0xaac01b804b0032 0x21ec149807d085a)) (q (w 0x6603d807d01a6 0x1ee5a780c916b5 0x394069c859046d 0x15bc1fd801900f6) (w 0x1ec07580d280f7 0x1ee2b783fb0032 0x6403d80e901a5 0x1bfa03dc56f07f6)))) (q (q (q (w 0x1272069c6bd0192 0x89e05b826d0e96 0x1d54568869105c9 0x15141b0874b04fa) (w 0x2a4211bc1b1103a 0x12244c985470e5a 0x8dc4d782ad068a 0xb5c1e488e90c8e)) (q (w 0x1d3430981150362 0x1d1c05b83610026 0x89c151874f0196 0x19041bf42378e96) (w 0xb9414f85eb050b 0x6c416883db103a 0x14743aa8ad1022a 0x4c39f8749089e))) (q (q (w 0xaae065874706c2 0xaa211bc751046e 0x2dc3a582790676 0x184c15b848884f3) (w 0x1d442f984a10e9e 0xa5428e8383115a 0x151439f874904de 0x1d0415182790e9e)) (q (w 0x1d2c16b864705a2 0x175c3a2811507b6 0x4c1b080cb0e8e 0x14440fb88f484df) (w 0x1c143a489b702e2 0x12542ec80130e7e 0x9e4030835284f3 0x9bc17f82f90ea2))))) (q (q (q (q (w 0xf2405b85d70e8a 0x1d1c1b08013022a 0x440d888910196 0x1d2c1c286c704fa) (w 0x19fc18983e680c3 0x1cfc3a4874d06a6 0x2941b082f90a3a 0xb440658747016e)) (q (w 0x1d2c13e8011070a 0x7163a581c484df 0x9e6189833907ed 0x71213ec29f0501) (w 0x18413787410a3a 0x1d1c1b08013022a 0x1860d888910196 0xc74336822b0355))) (q (q (w 0xfdc27382e5036e 0xf9c2f58ad10b8e 0x1d34309827904fa 0x29439f87050e92) (w 0x4c08a82d1016e 0x2074065874706c2 0x22840d888e90c66 0x6de3a7875505ae)) (q (w 0x19041bf88f50159 0xb9414f81110bd6 0x1c143a483db15a2 0x32c3a383610e7e) (w 0x342088c75505a2 0x20d400880d18632 0x11c20e2c44f0e82 0xaac3ab426f8a1e)))) (q (q (q (w 0x1d4408a83c904de 0x32c3a3801305fe 0x2b44142426f86c2 0x1d5439f874915ea) (w 0xcc42b3837e84f3 0x17840e2427d8672 0x4413e83e7115a 0x207444882d10a52)) (q (w 0xd842a281150362 0x4c39f8749089e 0x32c3a380b7014a 0x9e20e2c4c7004e) (w 0x1d5c08a81b1103a 0x113c1b084c7038a 0x1d5406587470026 0x4443a741c5804e))) (q (q (w 0x113c2eb87450546 0x4c08a87410e96 0x2074065874706c2 0x9e601380610362) (w 0x94c19c838b05c9 0x1cfc3a4874507ce 0xb440d8881d014a 0x1d5408a80b70612)) (q (w 0x9c06587470ea2 0x342129c3610026 0x4412981510bc2 0x224408a873f0e92) (w 0xd8400983090362 0x32c3a38751004e 0x3441488a0081a3 0x18418686a504f2)))))) (q (q (q (q (q (w 0x9c0658747089e 0x1d12068c7510e82 0x1c0c043824508ba 0x1a94294891f0022) (w 0xa541858297046a 0x3444488757038a 0x9c0d8806104f2 0x32c3a380b706c2)) (q (w 0x157c0e3834281a3 0x1d1c05b846b072e 0x83a0e2c3c90196 0x1a409081a90116) (w 0x5442f5859901be 0x232c00782970e9e 0x443a8822f010e 0x7e40fa838703a2))) (q (q (w 0x1c143a485af03f6 0xf341e5874b0e7e 0xb5c2e781b11122 0x1cf43aa84950bb2) (w 0x1842eb8757038a 0x32c3a380db022a 0x5463a2801306c2 0xb8c06882a3036d)) (q (w 0x1840a883ad0e96 0xc0458386a481a3 0x3440e2c741036f 0x1d1c3a583870022) (w 0xf02068c0b70196 0xe9c49180bd06b2 0x1841e4809501a2 0x2dc0098361022a)))) (q (q (q (w 0x36c0a880cb0e8e 0x3465c280b680c3 0x13a421181c30a11 0x166403481a90116) (w 0xa5c2f588ad0ce2 0xc6404383cb001e 0x23a44488115045e 0x9bc3a640698362)) (q (w 0x1d3c4c982ad068a 0xe6408083d70e82 0x34439e80690e8a 0xe94298807704a2) (w 0x1d241b080110746 0x32c3a380130e7e 0x1c7c164827304da 0x18405b8757080e))) (q (q (w 0x1de58380b680d3 0x1a9418681cb0ea1 0x101c065874700ee 0x1a428f8061016e) (w 0x10c408840698eae 0xa7c13585fd0642 0x1d243aa881d05ca 0x6c4474873f0592)) (q (w 0x175c568811507b6 0xd2c00983610e8e 0x1de06580610746 0x1d3c219861b1555) (w 0x17f4190842f00ee 0xa7c57a826b0c56 0xf6c40e88e905ca 0x175c08a81b10e8a))))) (q (q (q (q (w 0xe8c568834b04a2 0x1cfc3a483610eaa 0xb2406587470026 0x1de034871f00c2) (w 0x1d1403082270b6d 0xd8400980690bae 0x184a043c0cb0e8e 0x184217861b0556)) (q (w 0x32c3a385d70e8a 0x1d44009836100d2 0x15f43a6408b810e 0x1dc298874f0556) (w 0x191c0d888e90c66 0x2bd4320808b05ae 0x1d0417c826b0bfa 0x1d1438f8087046e))) (q (q (w 0x4541ed87490bae 0x32c3a3801306c2 0x1cfc03082c900d2 0xafc25b82e080ef) (w 0xc04352802f00ee 0x21c3a882370e82 0x175c08a87450792 0x1d1c05b801306c2)) (q (w 0x1a438f80610196 0xc8c05b402f903e 0x9741af402f805e 0x2c9a030c2d70b9e) (w 0x2a6c3c640698442 0x21e20486b080ef 0xa32045c24f0051 0xc6422d84850a96)))) (q (q (q (w 0x228416b40b7834a 0x93c3a540cb92d6 0x36e11787b681a3 0x277a080c3ed111d) (w 0x12842188489055a 0x130c4e387df0fb6 0xb5c09786470f22 0x18c06d81011162)) (q (w 0x10b41b0839f0dae 0x2684008874b01a2 0x5ac28e851f0a42 0x394138844701d6) (w 0x1d9206dc27501d2 0xfbc37a809714e6 0x36c3f38841043a 0x80c3b241118792))) (q (q (w 0xc6424284e1124a 0x87447481110f6e 0x1f9c20988410362 0x3a407288b101b6) (w 0x28b2088c3c901d6 0x3ac07280e901b6 0x4440d4c2cd02a3 0x1e9429681508223)) (q (w 0x79c0a241118222 0x10f4412836506de 0x2284231877b0e22 0x7bc1d4859105ae) (w 0x446088842a828b 0x178c1ea824b08d9 0x1edc05082cd0a5a 0x93400b80d10eca))))))) (q (q (q (q (q (q (w 0x39407588b10222 0x199a00bc27701d2 0x10c415a814f0a66 0x1f6c14184770632) (w 0x14b44f889a11156 0x9c06882cd0a56 0x3a4072844701d6 0xf2406d87e70896)) (q (w 0x5c08087b7111e 0x464143801c8143 0x14a4044874b0eca 0x18443d284150a5a) (w 0x36c1e182d70632 0x223c1e482710b02 0x5c08080a10f6e 0x27dc34940d18fb6))) (q (q (w 0x3ac29489a10862 0x36c3f380e901ca 0x130c3ef81b10c66 0x2843ed80d10f22) (w 0x1ec0c185108223 0xedc15689db0d66 0x184408888ab0632 0x1f7c15c82d70bbe)) (q (w 0x3ac06887910986 0x87420180e901ca 0xf24225844d0aba 0x40405087b7111e) (w 0x2964516407b802e 0x84400e85dd0032 0xec43ef876508de 0x1264156811b0986)))) (q (q (q (w 0x111c075807b092e 0x160406d80e901ca 0x11342ae821d04e2 0x1edc44783c90896) (w 0x6a405080170202 0x1ee5bd8114802f 0x3ac12480af10cd 0x112c226855d01d2)) (q (w 0x17ec5a940a1911e 0x5c3e380a10f22 0x3a40758249015e 0x223c225844d0aba) (w 0x5c40bc88f68143 0x7405f8031109a 0x1f6c15c85bf0142 0x1d9412480af0132))) (q (q (w 0x11342ae80e901d6 0x45204cc88f0896 0x223c1e484490742 0x157412186f5019a) (w 0x5c3e3844b089a 0x2be19380a18132 0x284057852d00f5 0x1bd4066888f0792)) (q (w 0x112c226855d0486 0x39404c80170f8e 0x12f203dc0e901d6 0x274c3db40998942) (w 0xab417f8791138e 0x1f1c13a8447092e 0x3ac03d88b1002e 0x2863ef80e901ca))))) (q (q (q (q (w 0xab417f89df0f21 0x2843ed8431136a 0x5c3e382710fbe 0x191c45589a11162) (w 0x394075807b05ae 0x147c26180a181d2 0x85a057c16b0a3a 0xdd42e98573037a)) (q (w 0xb5c41288a10836 0x22c43bd87110826 0x3ac07480e500f6 0x130c3ef83090fce) (w 0x13ea068c0170f8e 0x152c57f848d027a 0x4c432388a10b22 0xb5c1d48145022a))) (q (q (w 0x1edc16087db0942 0x2dec4ef85d7055a 0x268406880ed1156 0x1dec388843d04e2) (w 0x3a4072807b1162 0x1e4405787e701d6 0x1f1c26187df05fe 0x14a403dc74b002e)) (q (w 0x14ac51640d18a5a 0x3a407584c30142 0xb3403d40a181ca 0x2bc06880a102d2) (w 0x1bd45838b4e80f7 0x39407580cd01aa 0x1ec00b87c701d2 0x28601b885e80f7)))) (q (q (q (w 0x14ac290801b0fcd 0x5c3e3807b1502 0x5e07480e501d6 0x5c278407b90f2) (w 0x34600b887a815f 0x26ea06dc01712f5 0x5c46540e5802e 0x3ae00b80f881d3)) (q (w 0x62a07cc0170809 0x5c59f4101802e 0x46600b8b0e8223 0x552098c0170299) (w 0x5c1534145802e 0x53e00b8b42829b 0x16200bc01714cd 0xce457b40598236))) (q (q (w 0x32e14580cb05e6 0x99c13484f907ed 0x5560f6878482a3 0x62e1128127133d) (w 0xbec133826912a5 0x70e28e81548353 0x71e0e181cf1625 0x1c8c07b80e108ad)) (q (w 0x1df41348263038e 0x147c09a41c78386 0x71e12781c6826b 0x6c41d486330589) (w 0x93c134826504c6 0x71c3bf81c30efa 0x1df43498784838f 0x9a4131816902d6)))))) (q (q (q (q (q (w 0x98c49b40e181c2 0x14743be41cb84d2 0x95c0d886330396 0x4a20aac72302aa) (w 0x3843c04129827e 0x72e1718027038e 0x13ac3c281d90269 0x18cc474869308ae)) (q (w 0x9a413181b11122 0x9c0e3878104ce 0x4d63be81cb05c6 0x3820d4c24d0351) (w 0x71c3c081a9049a 0x20f419740e18eb2 0xba407780310992 0x17dc4a5845108ae))) (q (q (w 0x98c0d883a90c66 0x1df40aa826904ca 0x4d43b981c70f02 0x70c070847501c2) (w 0x384166873e81c3 0x98c0c38350826b 0x140c213415584ce 0x14b439f418787da)) (q (w 0x14843c241a981c2 0x38439f81c386d6 0x4cc247877e838f 0x1aa44a58ad50236) (w 0xbfc18086050f02 0x14b43ba81c706a2 0x9c12887590e46 0x9a41328263049a)))) (q (q (q (w 0x554070873f04ce 0x4ce070873f0386 0x556070852b0e7d 0x1cfc099852d0ee9) (w 0x203a099c77901c2 0x278c31983510a66 0x1e140b783f70362 0x1df40d487750a42)) (q (w 0x98c391825102aa 0x38439f826704d2 0x5c3ba4155826a 0x1e1c407853306a2) (w 0x6c40a889e30c66 0x9a4131816f07ee 0x4ce09a813304ce 0x9343ac8b4b02a9))) (q (q (w 0x6aa0a8c0e10e7e 0x3ec27e85b30b8a 0x203c27284eb0216 0x1804416890b08ae) (w 0x1b2c1b983510c0a 0x934296877502a2 0x9a4131877d0266 0x1cfc13380030002)) (q (w 0x1e140aa815901c2 0x38439f852b026a 0x6070873f0a42 0x5240bc817502f9) (w 0x401a85828007 0x114414c82e481c3 0x148439e410b88ce 0x150a099c24f049a))))) (q (q (q (q (w 0x934127873d0bfe 0x4ce09988510082 0x4d609980a31169 0x1814394894b1589) (w 0xd5408d812d0272 0x1c9c013805f039a 0x9443998133013a 0x4d410a8728825b)) (q (w 0xa0c3998431025a 0x6bc01382510e4e 0x93c04e8a59152e 0xcac398852d0266) (w 0x9e12882cd0a56 0x9a096c1331172 0x274096813308f6 0x22c40f40278266))) (q (q (w 0x160c3054027804e 0x21a045c0010702 0x21e01384bb0602 0xae2096c02702dd) (w 0x9c4d54133804e 0x4e60138494826b 0x743fa84ed1099 0x9c16b4151804e)) (q (w 0x5be295804482ab 0x121208ac0270229 0x9c0b1417d804e 0x586013816082c7) (w 0x14420b2c02702c9 0x9c0ed41a9804e 0x6be01387008357 0x175a0e1c0010d0d)))) (q (q (q (w 0x9c27741c7804e 0x6c601381b08397 0xf0a0e8c0270751 0x431e41db804e) (w 0x16000800483cf 0x17aa101c0010b11 0x42c1420f8002 0x85600084a68423)) (q (w 0x7210bc02707d1 0x9c1f9401d804e 0x8be01383f6844f 0x26f211ac0271049) (w 0x457a42378002 0x9c0008a0a8487 0x92e01388408493 0x10e2126c02705e5))) (q (q (w 0x41f0424f804e 0x94e0008abe84a3 0x2c0a046c0010119 0x9c26b4257804e) (w 0x6fe00081be84c7 0xdda132c027115d 0x407842678002 0x8f6013823c81e3)) (q (w 0x39a097c027025d 0x9c15e40e78002 0x9ae013841c84d3 0x12ea136c00107a5) (w 0x9c266426f804e 0x9ce01384d084e3 0x5020a3c001028d 0x426f4141804e)))))))) (q (q (q (q (q (q (q (w 0x2c601380b084eb 0x9de01380010629 0xb2a13cc0270729 0x9c03c427d804e) (w 0xa06013829a80f3 0x176000802700b9 0x600080270249 0x2b2092c027047d)) (q (w 0x9c04c40ad804e 0x25e01380968133 0x12f2030c02700c1 0x9c487423f804e) (w 0xa1e013850a850b 0x32a05bc027016d 0x9c16c40cb804e 0xa2e4f1812c804f))) (q (q (w 0xa360bb803302c1 0x1562148c82d03a1 0x281214bc09d0122 0x7ec403429987da) (w 0x64215429b8dc6 0x16cc0fa85a4853f 0x24443042a381f6 0x20b44748152854f)) (q (w 0x7440d884310442 0x1fd40f68417049a 0x822154c7170fba 0x694099859504ba) (w 0x17602e823e8557 0xaba15bc8fb040d 0x17e409642af86c6 0x26243a842b98506)))) (q (q (q (w 0x91407c8424857b 0xafe24881aa81f3 0x139c10884450b0d 0xb0606c81a5023a) (w 0x37a15fc2bf0265 0x3543e442c58486 0x156422d42c98d6a 0x1f4050856e8597)) (q (w 0x5216bcb070143 0x56025804d022e 0x28416b82a700e1 0x10b41c682928097) (w 0x52026c04b015e 0x10b41c480db005a 0x12c02680370c1a 0xb605a8806802b))) (q (q (w 0x12e27c8225060d 0x822026c18f0039 0x161c058811d03a6 0x79412e80f101c2) (w 0x1c62df825f03d2 0x10340668b070df1 0x2c11340a18832 0xe43e0400b8012)) (q (w 0x36e1fc86f0816b 0x2d2078c25b024d 0x6a205ac89103da 0xaf4265406980d2) (w 0x62a08bc1551216 0x5542e781390bb2 0x62e18c835a824f 0x1e6a065c2250195))))) (q (q (q (q (w 0x58a0c7c2ff08f2 0x1f920b2c1650972 0x12d408042a788aa 0x6a41d988a48203) (w 0x40410e8245048e 0x1d8433e87688203 0x201c112835e8353 0x1d741da42458eaa)) (q (w 0x99c13a42478ec2 0x99e17a81f30b1a 0x105c16bc1ed0ead 0x11e40c787fe85b3) (w 0xb860908208831f 0x18ec07c829506fd 0x16943748a2d09ee 0x88411183bf0abe))) (q (q (w 0x1c1415384c7043a 0x163207cc1f503f2 0x1c5a10ac2150456 0x1e72115c0d702be) (w 0x97405642a790b6 0x1dbc3b4876b0ee2 0x155c0f6802c815b 0x1f04035879a805b)) (q (w 0x1ae024801b0106 0x15a171c1ed0e99 0x78c29680ef13d6 0x484254848a83c7) (w 0x19cc3468a6485cb 0x87c110858d0cae 0x122a174c1b111d2 0x1b62090c1210292)))) (q (q (q (w 0x4ba0a4c6f70232 0x114407d8539001a 0x362188283044e 0x96c2a6814b0329) (w 0x2b6a07dc1f503f2 0x1bcc07d4145828a 0x16aa0cac13b0dca 0x61e0c38299156e)) (q (w 0x12b406f81e716fd 0x7d42a481f90956 0x1dac11a84630396 0x13e43b187070ece) (w 0x36e1f680da846b 0xa662228443060d 0xbce3f882070f81 0xbda15cc2b50571))) (q (q (w 0x1b8a17bc3bb1436 0x1ec3b842fb8232 0x4840a943018d92 0x49c3fd43138862) (w 0x205c3f943158fb2 0xc4e18982a88643 0xc3c46781fd0ab5 0x7f627384eb09ee)) (q (w 0x37438a85a70e39 0xca43cd40dd81b2 0x8b61ec822c864f 0xc92050c0a10f95) (w 0x1720cfc19f0452 0xa240e1405d8132 0x11940d3819d00ba 0x3dc0c081ab050e)))))) (q (q (q (q (q (w 0x1cf43b387070ec6 0x6c4319858f0ed2 0x1d7c103875a80bb 0x8a614580998ece) (w 0xa2e36481f10edd 0x91e3af82470ee1 0x9ae05e805f04d5 0xe42138c28f04e1)) (q (w 0x194157428f927e 0xbe40e3813500ce 0x278c3ad87710132 0x23a418c831b025a) (w 0xb1c26041358362 0x84c37d42af813e 0xbfc4b88a5f1002 0x4cc2ca812d0c2e))) (q (q (w 0x117a163c1390d06 0x10cc275432987c6 0x9bc0438076865f 0x21e05586fe80ef) (w 0x7f2137c08302f9 0x18c04c41fd834a 0x98400e43398d92 0x201c1e287c084c3)) (q (w 0x5c429b433b8ede 0x79c0ea80388687 0xa0401384330c56 0x1dbc3af84f9024a) (w 0x4b44f1876b0ee2 0xe60c6801c804f 0x72020c0410039 0x11c00e403b8076)))) (q (q (q (w 0x4964af801c808f 0x72089c1130039 0x2a7400e418d8cf6 0x79e561801c83ab) (w 0x72140c5fb0039 0xa400e4345949e 0x416082801c8053 0x72139c15904e5)) (q (w 0x186400e434b910a 0xc8e191801c86a3 0x721a9c4590039 0x1a8c00e43559626) (w 0x8e611c801c86af 0x720a8c15902a1 0x2c4400e415984e2 0x9c600a83ae803b))) (q (q (w 0xfa1acc26f0179 0x37a01fc42f154e 0xec501435b84a6 0xd9e00a82ae86cb) (w 0xd521b5c1ed1019 0x77c1b54355839e 0x18cc4f3845286db 0x9321b7c7f10362)) (q (w 0x2b641b74371843a 0x2d5421781cf03da 0x1c21b7c36d06aa 0x73c16b43738282) (w 0x5ec18582c485af 0x248a185c417022a 0x1bfc3e086bd0076 0x1c6c13181c70616))))) (q (q (q (q (w 0x2cdc3cd41c78fca 0x17c51185db001e 0x116c0d5808300a2 0x18ec2398437034a) (w 0x2c40b985ad0b4a 0x105c25881e903ca 0x8943f2871b039e 0x12442df81390bb2)) (q (w 0x3e0d886330266 0x50403881df0f35 0x12442ca800f04e2 0x1fc41aa8ad90266) (w 0x1f4438d87e5100e 0xdb426381ed0ede 0x3e24081cf06de 0x2b6c0578119020d))) (q (q (w 0x16602c82f680e3 0x136215804d06f5 0x2be007807b124d 0xe4c56680590f81) (w 0x1a0c30b8119029a 0x73c09c812d0b5e 0x4640694059844a 0x2bc02c8806820f)) (q (w 0x3e0f6876f001e 0x92202cc343082d 0x6ac0a080d900ce 0x1312057c0f7098a) (w 0x4a638387670252 0x8840578713164d 0x7a40de8129034a 0x12442df81790bba)))) (q (q (q (w 0x2be0d888e90266 0x6f6222843f09cd 0x11043ea899d0f1d 0x73c28f8011015e) (w 0x6c431985450a62 0xbde03382108493 0x147c008830b8282 0xdbe0d5836d8162)) (q (w 0x1f743b58675057a 0x16fc0e782490e2e 0x77c0b581330922 0x92600783550902) (w 0xaf6104811d164d 0x3c0b5832b0565 0x6ac17b85868567 0x6940a0811d037a))) (q (q (w 0x3640f481e514aa 0xbde0bc80f7098a 0x9740f481e50579 0x1d9c38987d5034a) (w 0x3c298848105ee 0x1e5a15ec2710a8a 0x1f743b5867506e6 0x16fc0e782bd0e2e)) (q (w 0x23a409985950922 0x92413883550362 0x926007816b0566 0x3ae12480eb001d) (w 0x17740f481e50251 0x16fc3b1876b02f2 0x2bc0da41298266 0x6ac0038210815f))))))) (q (q (q (q (q (q (w 0x161c07b843b0282 0x82406c811d164e 0x5e412e81e903ca 0x1e0d281bd04e2) (w 0x14c40e7885b015d 0x6940d888e9037a 0x17c04185da8283 0x8940d5827308b6)) (q (w 0x73c0a088010cea 0x120409481a501d6 0x92600781330922 0x8cc19483cf011d) (w 0x7942cd84af00a2 0xbd422d817302ea 0x89420b80b10356 0x200438b86750f2e))) (q (q (w 0x23a40de82490282 0x69434185bf0922 0x4a409c81330362 0x12040e783550c52) (w 0xa02124c0eb001e 0x95406a86a70122 0x20c03042b38ec2 0x1d840ef897080c3)) (q (w 0x12440038800857b 0x6c447481330b2a 0x18b418e832e85ef 0xcbe2c685870422) (w 0x7a40f280f701ea 0x474041892d0356 0x89440b845b01b2 0xaf40d281bd05ee)))) (q (q (q (w 0x4cc0d8849111d2 0x1204124827106aa 0x926075800f0a62 0x9ba0d0c1eb0341) (w 0xe7c21480bd0792 0x1d7c114833900be 0x2c418581aa84df 0x1c5c33a8011057b)) (q (w 0x16fc0e781411316 0x6940de81330922 0x12040d888e90252 0x4a600783550492) (w 0xe7c214848711e1 0x3d406f86d904a6 0x7ac0f481e501ee 0x474041892d0356))) (q (q (w 0x89440b845b01b2 0x6840d281bd05ee 0x6c424888e90252 0x73c12483550266) (w 0x3ac00785310902 0xcfa075c00f02d6 0xdba094c11110ba 0x73c38e87f301ee)) (q (w 0x6f409984910b7e 0x9260d888e9034a 0x14410880670369 0x3640ad85870356) (w 0x5cc0ba81e508b6 0xbde20b8225102e 0x4c410e85131519 0x46c4bb82090072))))) (q (q (q (q (w 0x4d40da40399292 0x147c15741318ebe 0x1d8c0984135801e 0x6f417b4131839e) (w 0x73c09881a50492 0x6c447481330922 0xbde03380108263 0x116c34d851f04a6)) (q (w 0x89420b81ab03ca 0x1f4c3d98973034a 0x4c43b0870f0f8a 0x4cc24881cf026a) (w 0xcac5aa800f03be 0xd9c098c35501d6 0x194046817c826b 0x1dc404c83cf00ce))) (q (q (w 0x23c2185c7070ebe 0x7a40f280f506b6 0x116c041892d0356 0x205c11280d9023a) (w 0x137418581a50492 0x12440e780cd026a 0x23a409689e30266 0x4c413880150362)) (q (w 0x77c1aa832b16aa 0xdca09ac00f01d6 0x1c3c3e2878d12e6 0x4c413881350ec2) (w 0x4cc2ca8491039e 0x1d6a098c1df06aa 0x5aa09ac7670476 0xd62098c00f0262)))) (q (q (q (w 0xce402f811916de 0x1dc40a7875f0132 0x73c28f801116aa 0xcac09881df01d6) (w 0x8ee007812d13c6 0x116a185c1eb0dc5 0x53c0888559078e 0x6940de8039024e)) (q (w 0x6c42ca88e90476 0x4c400784810266 0xc4201cc0eb0656 0x15645b7808b09fe) (w 0x19c03281190542 0x26419c821700c6 0x444ce814f0ebe 0x1d9c3ad851f0ee2))) (q (q (w 0x106429881cf0e0e 0xcac0758b550262 0x4b44f181390d06 0x77c01c81b10c66) (w 0x56c15e4099801e 0x92420b881701b2 0x6940de851f0022 0x16fc24888e90132)) (q (w 0xe45aa81330362 0x3ac00781cf0656 0x9ba01cc00f02d6 0x6aa04cc12d13c6) (w 0x12445b9892d01ee 0x116c04181a50266 0x26412482250222 0x77c1958b5506aa)))))) (q (q (q (q (q (w 0x4c401c814f04e2 0x3c0b5800f01d6 0xe65838a02801f 0x794078871b00d1) (w 0x6f409381ed03d2 0x6c42ec859511d2 0x9640d283eb0266 0x1a6007844f0902)) (q (w 0xa0204cc0ef0319 0xacc0f680a900c2 0x51401340a980d2 0x113c2408aa30516) (w 0x1a43b180a904e2 0x27c01340eb801e 0x324353828100f6 0x1d8c075833f0dd6))) (q (q (w 0x1a4138844f0902 0xa02013c0a9001e 0x34c12280eb8106 0x165419181ed01e6) (w 0x9c03481cf0266 0xa4c03a81e6804f 0xd442b74069802a 0x107c074842c824f)) (q (w 0x73c08c85ae81d3 0x1f04105822c8263 0x3a44038927029a 0x69409881ed0dfe) (w 0x9c007844f04b2 0x8840ee40278152 0x17740d881e903ca 0x1c6c3f287ff10b6)))) (q (q (q (w 0x3c227848103da 0x2a612c81a5004e 0x10cc101831d09d5 0x161c0d585ad01ea) (w 0x20c08e892d01be 0x165447484230412 0x9740f481e50922 0x1f940d281330362)) (q (w 0x9c40f6876f0e36 0x3c22784810152 0x5cc59340a9804e 0x1bfc26a81e903ca) (w 0x113c24085450202 0x23a40de83eb0bb2 0x40638d81a50362 0x14a421982f70581))) (q (q (w 0x16340d5862d00a2 0x5cc0ba81e502b6 0x201c122899f102e 0x7b438d87d10202) (w 0x12442ca88e9037a 0xfac09981b10bb2 0x12040e78259034a 0x2a4013800f089e)) (q (w 0x164074880680a3 0x2a4028825903da 0x19c07a81aa80a3 0x3cc0f7860e80b3) (w 0x80c2ce808f014a 0x36408e8059000a 0x2a3410e84230412 0xfc273831d09ee))))) (q (q (q (q (w 0x165447481bd09d6 0x120409981b10922 0x10bc0d28271089e 0x1442a4802716aa) (w 0x160e7800f0152 0x7a40f2811d065d 0x7b438d8807102e 0x12444748059037a)) (q (w 0x9c424081330362 0x73c2a48005034a 0x144013800f089e 0x140b4800e800b) (w 0x9e0bc8304800b 0x1201fc2a70f2d 0xb12002c00f0a3a 0x18c428082e50612))) (q (q (w 0xbc4241823e801f 0x11fc023834b0236 0x1d9c0d88633039e 0x143b587690c0e) (w 0x23e0e7801c80a3 0x42052c2050f95 0x7f2054c159031e 0x1fc2080c1b111d2)) (q (w 0x2a4451411d85c6 0x47421881010792 0x4e430f81cf014a 0x2a60028051011e) (w 0x83c33881c114c9 0xf2408a81b9053a 0x13ac27381010666 0x6940de81550c8e)))) (q (q (q (w 0x14c42a281b111d2 0x4c42188a3e8263 0x10440f280a68263 0x1f341f8810101b6) (w 0x14c405281310e1e 0x23a40d281bd0152 0x23c2a280050362 0xc8c37c40a580a2)) (q (w 0x1c543fa87bb037e 0x23a40d281bd0f96 0xe437640a78362 0x6f4384878b037e) (w 0x69417f81b111d2 0x1c5c18987ec8153 0x6f40aa86470c66 0x36e0d888e9034a))) (q (q (w 0x1f243d983490369 0x14c405380db0152 0x151404780a506d6 0x140d888e9039e) (w 0xb2a052c051034a 0x2ad2053c083012a 0x2a627582ad0792 0x139c17f800f0f39)) (q (w 0x6f40aa86470862 0x7a40d888e9034a 0x3e18a80dd147e 0xccc415829d04e9) (w 0x139c0f281e90b1a 0x10c409082f509d6 0x1fb440082a90f2e 0x4e430f800f0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x23a40de81550c8e 0x6942c283150362 0x3e0288005014a 0xfc424980a90465) (w 0x29c00785630fa6 0x55432381b111d2 0x29402881a5000a 0x1e7419182c6801f)) (q (w 0x116a053c005062a 0x894318868901d6 0x3c04780a7061a 0xb1a053c051014a) (w 0xc5405387970072 0x14052800f011e 0x23c18a850700a2 0x191c02880a5001e))) (q (q (w 0x2fa007c00502aa 0x741b2803980c2 0x3e0e7800f0566 0x1ad200ec1eb0db5) (w 0xb2028c7f30322 0x186002802d839e 0x139c199831f0001 0x12940d888e909d6)) (q (w 0x191c15a84890946 0x6742bb400182aa 0xad424484a50002 0x191c047875b003e) (w 0x181c3b3876302aa 0x7a4130875f0ed2 0x932000c0050ed6 0x1448b40a58306)))) (q (q (q (w 0x10a414a80d0814f 0x19c1b083350116 0x285c10b806300ca 0x14c428f8011040e) (w 0x1e543f587bb014e 0x4b44f181cf0e2a 0x140d888e90832 0x19bc0f68a6480c7)) (q (w 0x10c40f481bd0b52 0x87c0d281b111d2 0x7c384408b8442 0x116a053c0d90e1a) (w 0x4cc2ca81ed018e 0x22c054c1a5000a 0x191c0e7811d014e 0x1184436408b82aa))) (q (q (w 0xd2414184510b82 0x13dc28f8011077a 0x18cc0e7843109ce 0x29e0d281b111d2) (w 0x10a446883c903b5 0x147c36c8011073e 0x29c3c987b903d6 0x15140e780630116)) (q (w 0x3c1308001011e 0x3ac05b4063800a 0x443f987b900a2 0x73c030898b014e) (w 0x9840478315001e 0x18e000800500c6 0x18c08b898b0aad 0x3c00281cf04c2))))) (q (q (q (q (w 0xd240ec8286801f 0x1d7c114875b0506 0x18e00287670ed2 0xec4ca83030c39) (w 0x98408b83bd0072 0x9c400081a5011e 0x23a40e7800f002a 0x145a000c0050362)) (q (w 0x2c0e185a9034e 0x7940b2815f027e 0x3dc2318465097e 0x181c0c087690ed6) (w 0x73c38387630ece 0x4cc2df81390bb2 0x140d888e90c66 0x2bc3fa400b8002))) (q (q (w 0x23a40d281bd039e 0x140d880010016 0x140f687f90a62 0xc9412d8614801f) (w 0x2a54478408b834a 0x37c07a849f04a6 0x5e40f4815f08d2 0x22c3f682e311ae)) (q (w 0x8ac10e821f0442 0x3c091851b064a 0x73c00581a5037a 0x4cc2df81390cb6) (w 0x151400081b111d2 0x13ac0dd822e8017 0x1940af834f0386 0x3dc49b846500ce)))) (q (q (q (w 0x6043b4876b00ba 0x73c3b187670c0e 0x23a431981330b7e 0x3e00080050362) (w 0x12443fa81ed000d 0x6c447481330b2a 0x3c2a28001000a 0xaaa003c00b04e2)) (q (w 0x9c400780070246 0x1d6a003c0010016 0xab4173803105da 0x24dc4da816504f6) (w 0x1da43b5877101ee 0x4cc2df87670c0e 0x55432381b10c66 0x2e0038001000a))) (q (q (w 0x73c3fa81410af1 0x3e0058001000a 0x694091808b0641 0x3dc15e827080bb) (w 0x17438a87eb001e 0x1c00581a5037a 0x16fc24888e90002 0x600281330362)) (q (w 0x1bfa003c2590a3a 0x7b405482230646 0x4003851d0017 0xe60208038801f) (w 0x5e42e540658566 0x20c2aa81330b7e 0x29e0e785790a36 0x2be0c982eb0101)))))) (q (q (q (q (q (w 0x3c000851d014d 0xbaa000c007000a 0xfe404080b30682 0x7ac42e86da800f) (w 0x206000816a801f 0x1412053c1cf0a92 0x23c1b540b3866a 0x245c0bc82de816f)) (q (w 0x1409985bf03da 0x40b48555016e 0xd8c10a40b78102 0x9f2063c0e706d2) (w 0x1ec05b40d184be 0x20604081cf0b5e 0x32a016c005005a 0xa6436d86dd0d86))) (q (q (w 0x4e4341822503d6 0x2dc053885d0616 0xb429880050102 0x2c8c03440cb8002) (w 0x73c06580b700f6 0x6000816b00c2 0x2174371827d0039 0x2dc053817903d6)) (q (w 0xb400080050102 0x1b740a687bc803b 0x44437d80c50756 0xb400e88010fea) (w 0x404081330b2a 0x1405380b70196 0x136c1528a008003 0x2e0058258803b)))) (q (q (q (w 0x44a016c17106a5 0x5a402080bf004a 0x1a2005c00b039e 0x9659181cf00f6) (w 0xde2030c0e10509 0x7450a406982ee 0x2c40d180ed01c2 0x1a437f8223064a)) (q (w 0x5dc142808b0d7a 0xb7c56c87f102e2 0x1fe43f2876f039e 0x4cc2df800b0e36) (w 0x76000800503da 0xa3442685191429 0x16fc58386bd02ee 0x94c3e040698266))) (q (q (w 0x1640f4800701be 0x87c04180690022 0x69428d821d0442 0x1f943b781cf0152) (w 0x2c578871b0ff2 0x140f681330922 0x74c0304007803a 0x93419286690346)) (q (w 0x1660f281330b7e 0x1e00e800702d1 0x1bfc11180a902d1 0x7b43b7801d000e) (w 0x4d44fd86a6800f 0x1d9c30380d5126e 0x1bac062830080c3 0x1a9a034c5451646))))) (q (q (q (q (w 0x8c41a8824d02f6 0x23a40b5860702a6 0x143b381b10c66 0x1c2988545098e) (w 0x1bac00087630e0e 0x206003851d0646 0x29e08f81730989 0x4263860702a5)) (q (w 0x1d8c38385310a8a 0x29c0d888e90c66 0x1d9c00381330b7e 0x1c0b580050ed2) (w 0x20600380810a3a 0x2a1a058c2e102a5 0xd4437c86b716ba 0x143e580f109aa))) (q (q (w 0x6940de81330b2a 0x2de00081b111d2 0x165421882e90161 0x55432386330266) (w 0x6c447481a5037a 0x19c0d540b183d2 0x161c07782111226 0x5c40bd808503aa)) (q (w 0x1bdc46b841106be 0x2c41a886b50646 0x12442988545098e 0x6940de81330b2a) (w 0x400381b111d2 0x6aa033c1e903ca 0xc6c38982270392 0x69405b806701ae)))) (q (q (q (w 0x23a40998491039e 0x5ac00380810362 0x216003851d000e 0x22c0d5871506d9) (w 0x12442df81cf01ee 0x23a40d281bd0266 0x2bc3dc408b8362 0x2405d825300de)) (q (w 0x37c426824f0062 0x874110825b11ae 0x48c26c83250106 0x22c3f587130db2) (w 0x6f40f281eb03d2 0x4cc2df8005034a 0x1c04081b111d2 0x1474003816b010a))) (q (q (w 0x4642bd4009800e 0x165407886db049a 0x23a40d281bd0266 0x6aa037c1eb0362) (w 0xc6c3898227069e 0x44037806701ae 0x124400481cf0a3e 0x6940d888e90266)) (q (w 0x19e00280070102 0x1fac0a482230649 0x6940f580670116 0x2400380050102) (w 0x1c28e800702d6 0x1d9c05381528013 0x1c1c3b182b30c0e 0x14c42a28001098e))))))) (q (q (q (q (q (q (w 0x4cc2df80050142 0x1c0d888e90c66 0xc9401c40678012 0x28403381a504ba) (w 0x94033c009000a 0x57408440258012 0x20c49681ab004a 0x97c12e845b0412)) (q (w 0x12442ca8069034a 0x140e781330b7e 0x1c0b5800900ce 0x201a003c0070a3a) (w 0x2a4112800985ae 0xb2012c00704b2 0x1564528824d008e 0x73c3b083510646))) (q (q (w 0x1fca016c001000e 0x412023c71d0162 0x205c0b8811b1232 0xc54023c047082e) (w 0x131c0e7802d034a 0x14c400280070002 0x7a419e402d804a 0x1d9c07b80a703ca)) (q (w 0x1c1c3b187690c0e 0x4cc2df8001098e 0x19e00281b10c66 0x174034c08b0fd5) (w 0x94298802d00ce 0x1400381330b7e 0x1d8403082b2805b 0x6c4319802d04e2)))) (q (q (q (w 0x1940164061800a 0x4cc2df806100ba 0x1401680a1000e 0xb40d08258805b) (w 0x11e298804680c3 0x156440381f105f5 0x11c00380a9044a 0x73c03081a5062a)) (q (w 0xb40028007098e 0x53414540478002 0x23c1388063029e 0xb40d888e9008e) (w 0x15e2016c0470072 0x73c030805d00d2 0x1400381330b7e 0x5ac12c402d805a))) (q (q (w 0x26c44954039805a 0x11e17882ef04f6 0x42004c0070011 0xc441ef80ed018e) (w 0x5ec2d4866f0166 0x7a41a881c70d7a 0x105c38d87d103ca 0x24112829903da)) (q (w 0xb400081cf0af2 0xe400281390d06 0xb62008c02d02d6 0x1c0e788070686) (w 0x17600080110072 0x1c02e885d0615 0x84c3e0405d8022 0x1b8408c814d0dfe))))) (q (q (q (q (w 0x5ac00281cf0af2 0x4402e81ed03d6 0x165409c8683005a 0xe409686170266) (w 0x1642c28a148023 0x89414c81ed0e36 0x4e42bc86830012 0x4401c81cf000a)) (q (w 0x12c45838afc80bb 0x174004822503da 0x165409c85d9039e 0xe400280070266) (w 0x26016816b0022 0x6c4319803d008d 0x1d9c0008005000e 0x76c02a808c8023))) (q (q (w 0x1d7c1e780790352 0x9e401a80311246 0x33435380110eb6 0x1d8412a80f701aa) (w 0x1c1c15987670ee2 0x9c4003812d0c2e 0x4600480050142 0x20c106811b0225)) (q (w 0x73c02080bf04ba 0x4400481330b2a 0x1fcc12f8614806b 0x4401a803981a2) (w 0x1c09985bf0142 0x249a008c009000a 0x4402681ed020e 0xb40b580010012)))) (q (q (q (w 0xd61a1827c805b 0x16fc0948039001d 0x7400280070266 0x260048011005a) (w 0x10d417782ad04d1 0x19a450a85ad007a 0x105c0cd84b100b2 0x1f94403871b044a)) (q (w 0x964091802503da 0x4cc2ca8009089e 0x1c09c85d90af2 0x3e00581cf000a) (w 0x7b43b780d1100d 0x3c00280070142 0xd43fc400f8016 0x3c0f6876f100e))) (q (q (w 0x400280070016 0xa2000c0090a3a 0xa2002c001059a 0x2629080078002) (w 0x2e3fd8639082d 0xf44044814705b5 0x18942d0822309aa 0x24437f800f825a)) (q (w 0x1243f2871b0f82 0x5cc13f40118036 0x7d4025824b03f2 0x763e98225133e) (w 0x1204263832b16aa 0x2d52012c70f0fa2 0x5dc0b0402992ae 0x50a016caf10d7a)))))) (q (q (q (q (q (w 0x139c29a802705a6 0x80431686570866 0x16fc47482570b1a 0x8840fc85d90cb6) (w 0x4e409981b1043e 0x2962013c1790bba 0xd0c12640358122 0x150401a82548073)) (q (w 0x177201ec0010026 0x1d4403f86e90446 0xaa023c0010e7a 0x1484009402b8002) (w 0x419b404b8002 0x188202ac16f0206 0x79a02cc1030002 0x148402c405d80da))) (q (q (w 0x7ec369405580aa 0xc0c358805d00c3 0x1e3400087470fa2 0x15408187cd00bb) (w 0x4290874680c7 0x16202ac05500c6 0x18e02c852102de 0x1b407e80fb004d)) (q (w 0x1f143a381fb0da6 0x4cc42d81790e1e 0x253c2ee83eb0cb6 0x15403187610f9a) (w 0xb3402c40278002 0x27c05c4055804e 0x176081805c80b3 0x402a82cd0e8d)))) (q (q (q (w 0x1560158027804e 0x18e20b80fb0499 0x1e6a032c10314c5 0x26c37f40678482) (w 0x15429682ae80d3 0x1e744f681ca80df 0x20b4231857f08fa 0x644403407983a2)) (q (w 0x14400580790d7a 0x9c032806f10ae 0x15429680570206 0x2c04f82808017) (w 0x196296805480a3 0x18a037c1031471 0x20b423188110b22 0x26446e406383a2))) (q (q (w 0x18c0c186ab0506 0x18e0e8882d0902 0x1a4c0a582890545 0x10c4286854d049a) (w 0x1aac3ca818303f2 0x20442c881030002 0x1e60e8882d08c6 0x18c03c857f0e75)) (q (w 0x2af40e8882d0206 0x235a031c1e70206 0x1ad40c1824d0646 0x18e0f3806f00c6) (w 0x1ce3c5832700e5 0xa0c1798b791115 0x1b403cc18500e6 0x15c26e806300be))))) (q (q (q (q (w 0x6c44f188e900ca 0x1540818051025a 0x75407181b280a3 0x2ddc097406383ce) (w 0x3bc031805f00da 0x15ac15787f5044e 0x1e5c02a852d00ae 0x1443ff87ed0206)) (q (w 0x17c02080c080c7 0x1ef42968057040e 0x1fb409689e300c6 0x40c02a80510f2e) (w 0x162c05240518012 0x1202ac1030d56 0x9c023800580a2 0x11e023802680a3))) (q (q (w 0x4ea031c57f0329 0x2d84139800b1546 0x1441668027000a 0x162a005c0510a42) (w 0x40c3ad803f1646 0xfe01380050bba 0x1dbc11a81fb0601 0x18c46b4065804e)) (q (w 0x216c1118b070dfe 0x14b402b803f00ca 0x164400280510bba 0x15a01fc1d1105a) (w 0x1ef42968037056e 0x278c01f87970fda 0x1440058103025a 0x2cb2005c051059a)))) (q (q (q (w 0x1442d81031646 0xc0c02a403f804e 0x1bc111803f0d42 0x65201fc0050bba) (w 0x120440085911646 0x105c0e882730136 0x1ffc35c82c302a2 0x25b401f876b0fda)) (q (w 0x1408180270016 0x142908050800b 0x1a941a28280800b 0x88c12681710306) (w 0x1cf43a8807f0dd2 0x1429580270002 0x16002852b008e 0x2e01b85ff170d))) (q (q (w 0x4c166832b051d 0x59a013c001000a 0x3f402f806d009e 0x174099828302f2) (w 0x2843c687d10f92 0x9c40138045007a 0x1408180010026 0xec0f08124806f)) (q (w 0x1400981e70502 0x1ec14f403b8002 0x2df4009403d800a 0x1b6a01fc001000a) (w 0x11e3fc804583f6 0x2fc041829709e9 0xfc023884d0062 0x744441803d015a)))))))) (q (q (q (q (q (w 0xec01b8179000a 0x400982cd004e 0x1042ff4027800a 0xfc0fd8a7c806f) (w 0x9e0138103157a 0x9a01dc2cd0025 0x400280130a56 0x4c00587fe804f)) (q (w 0xd72005c001000a 0x14009800b16fa 0x1402580270002 0x174c121869a800b) (w 0x2e20b81f5044a 0x1a12013c58d04a1 0x99a01ec43105fa 0x1201fc41702e6))) (q (q (w 0x416a404186a2 0x2d5400240478206 0x5ec25783068097 0xf9427c81f503f2) (w 0x1f4c3588317012e 0x1d8438787d10de2 0x176430f8683081e 0x1426381030272)) (q (w 0x1b411c40518ab2 0x1540288b7e80ab 0x2541354051808e 0x18e03087d080bb) (w 0x2a64031805d00ed 0x11c081852d00ae 0x18a02ec48100a2 0x4e4081861f06fa)))) (q (q (q (w 0x1204025805100ba 0x29b2025c0410656 0x32028c1030036 0x88c0fc823d0b62) (w 0x1bc43e487cb0d62 0x1f14387878d0fa2 0x14b402b80510ec2 0x20b409c85d90002)) (q (w 0x11c02a810303a2 0x1560cc81e280a3 0x18c081801114a1 0x104023805104c2) (w 0x7d4001404b8096 0x28ac37484d500a3 0x7c16782ad0e8a 0x1d3c4c98a93091e))) (q (q (w 0x2c3ab8b550c26 0x744341894b05f2 0x1d043a6875507d6 0x1cf438287490e8e) (w 0x40c19580050002 0x1660368058803f 0x1b8440381f7007d 0x1dbc3f2871b0f36)) (q (w 0x189402c803f8036 0xcac0028b550842 0x743e8405d8206 0x1426387610e1e) (w 0x7609c86830bb2 0x2ac400d8a290d79 0x176400e805d14a2 0x142408b550272))))) (q (q (q (q (w 0x12c00f81030656 0xac40018316803b 0x7dc0f9848f05d2 0x1fe45788431047e) (w 0x1c6c3cd87f10dc2 0x151400d876f0fca 0x4e42ec8005098e 0x16408181d11296)) (q (w 0x10843128059007e 0x14420840038206 0x1d842a28a2b0de2 0xcc4107403f8e1e) (w 0xc44272810b0d36 0x67c27c8417044a 0xab4158803f0fa6 0x1f2c5498123091e))) (q (q (w 0x1e343e887c907e2 0x19dc3b087c50e1e 0x252c41681390d06 0x40c0d888e903a2) (w 0x1adc2cb86f8807f 0x1aac2cb86ec80a3 0x88c02a820880b3 0xa3435a86a10862)) (q (w 0x16fc028812300b2 0x74441681330b2a 0x2d9c01640558206 0xc00d802d8206) (w 0x7409985bf007e 0x91a001c04b003e 0x1ac3fc40118022 0x140088b550036)))) (q (q (q (w 0x185c29680570656 0x7c08184210c4a 0xfc454f87ca8023 0x1d843c687b3004a) (w 0x4e434185d9000a 0x4408181d11296 0x11a001c04b0006 0xc02080118a56)) (q (w 0xc5c107869a8037 0x247c1ea80f9065a 0x11e416883c903ea 0xc2278057113a) (w 0xbe400587570cee 0x1a0c2ec84210c4a 0x6c081874107d6 0x1cf438287490e8e))) (w 0x14a400280010eaa 0x44001852b0006 0xb8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,9150621011632018317344),(2,1966266),(3,12483739694),(4,16711630894),(5,9150593987285475024928),(6,487333201014085295931335507339718091456552),(7,30226724568576032986365981),(9,12214255649),(10,1761313),(11,16980386007),(12,1139532211961094177),(19,2028481148842970277566170609762333),(20,139104396075191),(21,123707541864563),(22,91283050019909639678656559),(23,119309226369078),(26,12282208409),(27,12282175534),(28,132506251132960),(29,7650852897),(30,490066093753136674873678984771723961352209),(34,128653061988458),(36,1117019163707261025),(38,132506251829294),(39,4464503917491354017814),(40,8633778867209891176495),(42,38884584291486637893102466042253762607),(43,14362820694),(44,7600761199080277237807),(48,123155503849568),(51,136353267515470),(52,9150287688076464881681),(56,9335169526511544574109),(57,56829527426905171310089983228375580694),(60,56829527426905171605481103130450649110),(61,16980385945),(62,123155772538913),(63,123707273224246),(67,136349912072220),(75,4612231017210392829981),(77,32438814482449),(81,986405978688839795),(85,85772108505116),(90,1042420474522404676952757035030),(105,1116978479159509025),(111,14905419600110310195234),(114,123709622419609),(116,9335169526511544574067),(118,1761394),(121,1139547055636545569),(127,684626311486234648),(129,207),(135,626465669962570495073618190360),(136,16711950493),(138,53332488683552),(140,15100780697),(147,1085490665967960097),(149,50031738830877),(150,428),(153,432),(156,413),(166,15101288601),(177,1360113478899384334),(180,1892466),(181,2039922),(182,123155839647777),(190,517964540790104090),(194,846825948315481241548315213846),(195,5132063720829809803322679857987740),(196,12765664863547799822362),(197,37783212025546253091168285),(203,927827292728819729),(213,1396146124410372118),(214,282280554095039643588122443794),(215,68722698223645),(216,420),(219,819741450354417718),(226,927841589333336118),(230,842273747041992855),(232,424),(235,1139534415481421978),(237,481935743771099215),(255,11585073224685896048666),(283,33853944816845430664527916),(286,960738189015586722443776229393),(288,113259899199566),(293,563016481593065532),(294,4026925088),(305,563003285641101341),(306,792726998207307791),(310,14942313110800872046621),(312,704545),(315,2332742054721878788405404268511246),(326,1360130521329647633),(328,359),(329,85772108693537),(333,138555109343356),(343,129207314858099),(348,3948067152569081389070),(349,1058448728984338547),(351,30239925518358),(356,1035951069262037025),(358,1499250),(381,1135030811692597272),(387,1711436585663037500),(401,1286190),(404,14020088505352818483229),(405,15436898419),(413,63145348291008883589319002928257589277),(419,150),(422,117657945710678),(427,1531950),(440,12683968544),(444,136349978918928),(455,9335065931624077754483),(457,9150566931048664883227),(462,15772123323),(501,3383355),(512,9297807598024261525520),(523,68723436552224),(528,3506223),(529,32989308665882),(599,277331515939561726010775109666),(600,96723215973965194959642656),(601,842273197286178931),(617,1117025214578606280),(618,53330273763357),(673,136351925338170),(684,138550948626493),(690,12618036865563303231567),(695,123155772473377),(706,1794255),(710,15089887040847405711394),(711,3449143),(714,3547451),(727,16644489368),(728,3186983),(735,3547439),(745,14020088512500852293692),(751,3547457),(777,8634112154473641828406),(779,3514715),(785,15772115122),(787,7505070978810781671668024774901776),(791,108203325476538537428508710),(795,856689267750810177992959418397),(814,8486322008206566809616),(815,1843413),(1046,3481959),(1059,13892698183),(1067,16980386011),(1068,15101141145),(1070,16711950489),(1089,3481903),(1093,846820508149126327687409426454),(1102,9150593984536427307062),(1137,132502963200105),(1140,3449203),(1143,1400986),(1145,12618036865013211848726),(1158,16175169585),(1182,1135011021960085660),(1189,3481963),(1192,16710811702),(1206,131951059410991),(1207,123709823819987),(1223,1261713),(1225,8633913996085943459883),(1238,14765744338),(1253,13892796566),(1262,1843289),(1265,3514711),(1300,11806479189566281744401),(1304,1286286),(1324,12282183833),(1337,1540283),(1340,118759470399542),(1346,1135030815786868892),(1361,15101288605),(1373,9298194954321929101383),(1388,9150620988537844391975),(1411,1286289),(1425,16980385949),(1428,1286294),(1450,139104396075234),(1456,1794193),(1461,1117016417008943256),(1468,8486466127797655748697),(1470,1499289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d1400781b70dd1 0x1c143a487470e82 0x2c08180010e7a 0xe2001c0030a56) (w 0x215c551800b8ab2 0xc640ed400f800a 0x3a403d8057008a 0x1421583c9002e)) (q (w 0x15642e987708023 0x40c3ad875f0022 0x43a008c42b0792 0x131c081807b03f6) (w 0x4e43418011085a 0x24341264011800a 0x44205855905ba 0x10ac0078b070cbe))) (q (q (w 0x15a008c003000a 0x1bfc0c4833b002e 0x443b787c10726 0x1a0c2ca8617160e) (w 0xf2409c8133025a 0x3e001842b001e 0x10c42b2853908a1 0x7ec03386d90506)) (q (w 0x26b402b8045061e 0xfb4295852d030e 0x5342d78aa30206 0x7444168003000a) (w 0x12ba008c12d13c6 0x16c418383e5001a 0x8f40bd84f9012e 0x1b3434f86e300ae)))) (q (q (q (w 0x14b436a86d90d86 0x7e40fd85430156 0x1564126852b03ea 0x1764341882d0022) (w 0x40c000813903a2 0x16bc551800f098e 0x360018005029a 0x156412681fb01fd)) (q (w 0x34551800f0022 0x1fe2006c003029a 0xa0c32182af007a 0x14b43f8858d00ae) (w 0x20b40bf817b03e6 0x131c0e8809b0a56 0x40c3cd871b0fca 0x1bfc370800f0d7a))) (q (q (w 0x140a685af1546 0x36006876f0006 0xc8c1958b550015 0x902005c0050006) (w 0x18dc36840118206 0x14b402b81fb0156 0x4400580450a86 0xc8c0968617006e)) (q (w 0x14ac00680030056 0x9b2005c0030056 0x37c3fc827705fa 0x5c40868b5504ca) (w 0x26c19d811b027a 0x165430b81ff0256 0x4b41c986ff0d06 0x1fc419181390266))))) (q (q (q (q (w 0x1f943b780050656 0x1f04081879b0e36 0x3c00586bd001a 0x2e001802b0a56) (w 0x7ec17d8a290d3d 0x150c59181390bb2 0x2c001800f0232 0x1a840c586be8023)) (q (w 0x5dc35386af0802 0xae200bc559049a 0x1d7c3b387690066 0x6e081875b0d4e) (w 0x48c036828d0d3d 0x16402881fb00aa 0x4400b8b550036 0x40c195852d00ae))) (q (q (w 0xac005800f000a 0x3409985bf0006 0x36001802b0a56 0x16fc40380710059) (w 0xc0028133082e 0x3c35e81770ede 0x5dc034800b001a 0x2c006876f0d7a)) (q (w 0x49c0024003801e 0xdc149400b8646 0x14191800b009a 0x2e00080030026) (w 0xc009803502d9 0xa0c5bc400d8002 0x3e03981851116 0x278c007805f068d)))) (q (q (q (w 0x40c00a82710842 0xc0068aa30232 0xc009852b0016 0x33c1bc400f8002) (w 0x3408c800f0dc2 0x2df403e400d8006 0x3400180010026 0x5f412587c2801f)) (q (w 0x10ac03d83c90ab2 0x9c40a68a590106 0x3400080030026 0x2d845424011801e) (w 0x54215801916d6 0x3400180110526 0x53419d4011801e 0x1a0c30b85950dc2))) (q (q (w 0xfac2108133018a 0x443b780f30dfe 0xc005800d001e 0x4440db87468007) (w 0x408187410006 0xa005c0030a42 0xd8c11b40098012 0x98c17a832906d2)) (q (w 0x131c2408b550eae 0x1a0c0818741000a 0x88c12681730272 0x3600080130e7a) (w 0x264c24588e308a1 0xa0c00686130e9e 0x1d04195800512a2 0x7444a5882d0e9a)))))) (q (q (q (q (q (w 0x1cf4111824d02e2 0x1ba400080130206 0x400480030016 0x1484000802f14f2) (w 0x147400140058006 0x40c0e24003800a 0x9a002c0010e8e 0x4540ba817303ea)) (q (w 0x3b444e82f909aa 0x40c3a087490e0a 0x1ba43aa8747000e 0xc000873d000a) (w 0x140a685ae800b 0x16c4798056800f 0x7d40d680ed00a6 0x108c4f1813d021a))) (q (q (w 0x4ac044812d049a 0x1ba411180070e8a 0x1d543a6800500fe 0x439e87490e82) (w 0xb32002c0030206 0xc0b480050006 0x5ac00180010076 0xe09b80018006)) (q (w 0x2002c09d0001 0x86400040078126 0x2e10d80008013 0x2006ca730001) (w 0x188c000400f8146 0x5e0e680008023 0x200cc2bb0001 0x12cc000401b873a)))) (q (q (q (w 0x61ab8000803b 0x75c1f6896f071d 0x964ee80b4803f 0x72013c005131d) (w 0x14ac024402b91de 0x182016c02b0a42 0x148401687d114b2 0x5dc313402d8056)) (q (w 0xb6002802c805f 0x6a00ec0210039 0x4014896d06e2 0x8c00b80c28053) (w 0x6c49e81570936 0x263c01480030022 0xc00b40118032 0xe0088b290032))) (q (q (w 0x30a008c51f0b5d 0x460088075003a 0x93200cc34d0f5d 0x2c10e8199005e) (w 0x17c06180210012 0x14ac00f801900f2 0x4b40d889e311d2 0xb44c780010a42)) (q (w 0x1a7c0fd86bc8013 0x6e04381af02ee 0x1b8c4038abb009d 0x2a8c061801b00be) (w 0xa6a00ec019001e 0x1e402f8b290036 0x278c00c852b003a 0x263c0048521025a))))) (q (q (q (q (w 0xb400180110a5a 0x211c0c240038002 0x16144e5804300be 0x148400c812d13c6) (w 0xe00180110a5a 0xe0018a590055 0x8400a801700e9 0x2600180bf017a)) (q (w 0x4c012802d10ba 0x3c0d8800914b2 0x17c1388015005a 0x1400180bd017e) (w 0x5aa002c2cd0007 0xc0b440098006 0x3610e800c801f 0x1600280090b5d))) (q (q (w 0x163c0d581ed15b1 0x3425840118362 0x400481330bbe 0x66415f4009804e) (w 0x2fc02f80210016 0x4c00380f7017a 0x9c00482c90ade 0x1ad2003c001001e)) (q (w 0x1ae432e86ab0c5e 0x3240cb86fa8017 0x34148800a801b 0x42005c27101a6) (w 0xc402f816303a6 0x7445188b291106 0x3c4b6816b0016 0x9c00980030002)))) (q (w 0xb7426940018012 0x10b4215839f01ca 0xc000816910b2 0xb340818005000e) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h40 h55 h59 h61 h69 h79 h80 h95 h96 h111 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4164,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1452,Z2370,Z3718⟩,⟨(R (R Z614 u80 80) u92 92),Z1754,Z2700,Z3868⟩,⟨Z961,(R u40 Z2020 40),Z2972,Z3960⟩,⟨(R u32 Z1200 32),Z2249,(R u63 (R u32 Z3274 32) 63),Z4095⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1502 32),(R u40 Z2452 40),Z3759⟩,⟨(R u79 Z660 79),(R u34 Z1813 34),Z2755,Z3896⟩,⟨Z1032,Z2086,(R u127 (R u123 Z3051 123) 127),Z4018⟩,⟨Z1245,Z2269,Z3456,Z4115⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1535,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1892,Z2802,Z3918⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),Z3111,Z4038⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z2324 u111 111),Z3546,Z4131⟩⟩,⟨⟨Z521,(R u32 Z1630 32),Z2647,Z3833⟩,⟨(R u82 Z906 82),(R Z1955 u104 104),Z2921,Z3938⟩,⟨(R Z1153 u55 55),Z2223,(R (R Z3227 u125 125) u128 128),Z4056⟩,⟨(R u123 Z1387 123),Z2344,Z3620,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1469 u61 61),Z2377,Z3724⟩,⟨Z628,Z1766,(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨(R u28 (R u18 Z972 18) 28),(R u40 Z2028 40),Z2991,Z3993⟩,⟨Z1212,Z2254,Z3325,Z4103⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1507,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3765⟩,⟨Z694,(R u98 Z1839 98),Z2762,Z3904⟩,⟨(R Z1048 u5 5),Z2102,(R u127 (R u123 Z3061 123) 127),Z4024⟩,⟨Z1254,Z2273,Z3491,Z4119⟩⟩,⟨⟨(R u40 Z369 40),(R Z1547 u96 96),(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R u32 Z791 32),Z1905,(R u40 Z2871 40),Z3924⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3195,Z4042⟩,⟨(R u82 Z1331 82),Z2329,Z3575,Z4135⟩⟩,⟨⟨(R Z533 u15 15),(R u34 (R u1 Z1669 1) 34),Z2656,Z3841⟩,⟨(R u82 Z912 82),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨(R (R Z1177 u95 95) u119 119),Z2228,(R u63 Z3236 63),Z4060⟩,⟨(R u32 (R u28 Z1399 28) 32),Z2356,Z3637,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1481,(R u63 Z2390 63),Z3735⟩,⟨(R u79 (R u69 Z646 69) 79),Z1789,Z2732,Z3880⟩,⟨(R u28 (R u18 Z985 18) 28),Z2065,Z3003,Z4002⟩,⟨Z1224,Z2258,Z3335,Z4107⟩⟩,⟨⟨Z300,(R u32 Z1514 32),Z2499,Z3786⟩,⟨(R Z719 u80 80),Z1855,Z2778,Z3909⟩,⟨(R u69 Z1063 69),(R u34 Z2122 34),Z3071,Z4028⟩,⟨(R (R Z1285 u73 73) u81 81),Z2281,Z3498,Z4123⟩⟩,⟨⟨(R u1 Z417 1),(R u63 (R u32 Z1562 32) 63),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z795,(R u40 (R u34 Z1916 34) 40),(R Z2881 u55 55),Z3930⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),(R Z3200 u61 61),Z4046⟩,⟨(R u28 Z1342 28),Z2333,Z3595,Z4139⟩⟩,⟨⟨Z548,(R u98 Z1737 98),Z2671,Z3848⟩,⟨Z922,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u123 Z2952 123),Z3952⟩,⟨Z1182,Z2232,(R u63 Z3266 63),Z4064⟩,⟨(R u28 Z1404 28),Z2361,Z3644,Z4156⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1497 u95 95) u125 125),Z2435,Z3741⟩,⟨(R u69 Z653 69),(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨(R u82 Z1009 82),Z2076,Z3015,Z4011⟩,⟨Z1235,Z2265,Z3422,Z4111⟩⟩,⟨⟨(R u69 Z330 69),Z1520,Z2525,Z3793⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1875 u5 5),Z2783,Z3914⟩,⟨(R Z1071 u81 81),(R u34 Z2134 34),(R u28 Z3091 28),Z4032⟩,⟨(R u18 Z1296 18),(R Z2299 u61 61),Z3521,Z4127⟩⟩,⟨⟨(R u1 Z424 1),(R u32 (R u28 Z1607 28) 32),Z2630,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3934⟩,⟨Z1129,Z2200,Z3223,Z4051⟩,⟨Z1355,Z2339,Z3614,Z4143⟩⟩,⟨⟨(R u28 Z571 28),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3859⟩,⟨Z937,(R u40 Z2016 40),Z2966,Z3956⟩,⟨(R u32 Z1191 32),Z2240,(R u63 Z3270 63),Z4085⟩,⟨(R u32 (R u28 Z1412 28) 32),Z2365,Z3686,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4165,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1453,Z2371,Z3719⟩,⟨Z618,Z1763,Z2706,Z3873⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2021 40),Z2977,Z3981⟩,⟨(R u32 Z1202 32),Z2250,Z3317,Z4097⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1503 32),(R u40 Z2453 40),Z3760⟩,⟨(R u69 Z664 69),(R u98 Z1827 98),Z2756,Z3900⟩,⟨Z1038,Z2089,(R u127 (R u123 Z3055 123) 127),Z4020⟩,⟨Z1247,Z2270,Z3458,Z4116⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1536,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u69 Z1893 69),Z2804,Z3920⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),(R (R Z3123 u92 92) u128 128),Z4039⟩,⟨(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3553,Z4132⟩⟩,⟨⟨Z522,(R u34 (R u1 Z1663 1) 34),Z2652,Z3835⟩,⟨(R u82 Z907 82),Z1958,Z2922,Z3939⟩,⟨(R Z1154 u55 55),Z2224,(R Z3228 u125 125),Z4057⟩,⟨(R (R Z1388 u92 92) u95 95),Z2345,Z3632,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1470 u61 61),Z2380,Z3725⟩,⟨Z637,Z1769,(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R u18 Z974 18),(R u40 Z2029 40),Z2992,Z3995⟩,⟨Z1214,Z2255,Z3327,Z4104⟩⟩,⟨⟨(R u69 Z275 69),Z1509,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3773⟩,⟨Z695,(R u98 Z1840 98),Z2767,Z3906⟩,⟨Z1051,(R (R Z2114 u73 73) u97 97),(R u127 (R u123 Z3062 123) 127),Z4025⟩,⟨Z1256,Z2274,Z3493,Z4120⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z1552 u96 96),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z792,(R u40 (R u34 Z1906 34) 40),Z2872,Z3926⟩,⟨(R u18 Z1094 18),Z2170,Z3196,Z4043⟩,⟨(R u82 Z1332 82),Z2330,Z3579,Z4136⟩⟩,⟨⟨(R Z534 u15 15),(R u34 (R Z1729 u2 2) 34),Z2664,Z3843⟩,⟨(R u82 Z914 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3945⟩,⟨(R (R Z1179 u95 95) u119 119),Z2229,(R u63 Z3246 63),Z4061⟩,⟨(R u32 (R u28 Z1400 28) 32),Z2357,Z3639,Z4153⟩⟩⟩,⟨⟨⟨Z185,(R Z1494 u95 95),(R u63 Z2394 63),Z3737⟩,⟨(R u79 Z647 79),(R (R Z1796 u67 67) u97 97),Z2733,Z3881⟩,⟨(R u82 Z997 82),Z2067,Z3004,Z4005⟩,⟨Z1227,Z2259,Z3337,Z4108⟩⟩,⟨⟨Z310,(R u32 Z1515 32),Z2511,Z3787⟩,⟨(R Z720 u80 80),Z1860,Z2779,Z3911⟩,⟨Z1064,(R u34 Z2125 34),Z3085,Z4029⟩,⟨(R (R Z1286 u73 73) u81 81),Z2283,Z3500,Z4124⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1566 63),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u32 Z796 32),(R u40 (R u34 Z1917 34) 40),Z2898,Z3931⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),(R Z3201 u61 61),Z4047⟩,⟨(R u28 Z1343 28),Z2336,Z3596,Z4140⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z1739 98),Z2673,Z3849⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),(R u123 Z2953 123),Z3953⟩,⟨(R u32 Z1184 32),Z2233,(R u63 Z3267 63),Z4079⟩,⟨(R u32 (R u28 Z1406 28) 32),Z2362,Z3661,Z4157⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1499 u95 95) u125 125),(R u40 Z2446 40),Z3745⟩,⟨Z654,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3885⟩,⟨Z1023,Z2077,(R u127 (R u123 Z3045 123) 127),Z4013⟩,⟨Z1236,Z2266,Z3441,Z4112⟩⟩,⟨⟨(R u79 Z334 79),Z1525,(R (R Z2538 u81 81) u97 97),Z3794⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1880,Z2787,Z3915⟩,⟨Z1076,(R u98 Z2145 98),(R Z3092 u59 59),Z4033⟩,⟨(R u18 Z1297 18),(R Z2300 u61 61),Z3524,Z4128⟩⟩,⟨⟨(R u1 Z426 1),(R u32 (R u28 Z1617 28) 32),(R u123 Z2635 123),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3935⟩,⟨Z1130,(R u123 Z2210 123),(R (R Z3224 u125 125) u128 128),Z4053⟩,⟨(R Z1367 u59 59),Z2341,Z3615,Z4144⟩⟩,⟨⟨Z572,Z1746,Z2690,Z3860⟩,⟨Z938,(R u40 Z2017 40),Z2968,Z3957⟩,⟨(R u32 Z1196 32),Z2241,(R u63 (R u32 Z3271 32) 63),Z4088⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2367,Z3697,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4166,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1455,Z2374,Z3721⟩,⟨Z624,Z1764,Z2710,Z3874⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2025 40),Z2989,Z3983⟩,⟨Z1205,Z2252,Z3318,Z4099⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u32 Z1504 32),Z2458,Z3762⟩,⟨Z671,(R u98 Z1828 98),Z2757,Z3901⟩,⟨(R Z1044 u5 5),Z2091,(R u127 (R u123 Z3056 123) 127),Z4022⟩,⟨Z1248,Z2271,Z3488,Z4117⟩⟩,⟨⟨(R u69 Z342 69),Z1545,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u32 Z789 32),(R u69 Z1894 69),Z2805,Z3922⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3177,Z4040⟩,⟨(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3555,Z4133⟩⟩,⟨⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2654,Z3837⟩,⟨(R u82 Z909 82),(R u40 Z1959 40),(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨(R Z1155 u55 55),Z2226,(R Z3229 u128 128),Z4058⟩,⟨(R u32 (R u28 Z1395 28) 32),Z2349,Z3633,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1471 u61 61),(R u63 Z2385 63),Z3726⟩,⟨(R (R Z639 u5 5) u15 15),Z1777,(R (R Z2724 u55 55) u61 61),Z3878⟩,⟨(R u28 (R u18 Z981 18) 28),(R u40 Z2031 40),Z2997,Z3997⟩,⟨Z1215,Z2256,Z3328,Z4105⟩⟩,⟨⟨(R u69 Z277 69),Z1510,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3774⟩,⟨Z706,Z1852,Z2768,Z3907⟩,⟨(R u69 Z1057 69),Z2117,(R u127 (R u123 Z3063 123) 127),Z4026⟩,⟨Z1259,Z2276,Z3495,Z4121⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R u32 Z793 32),(R u34 Z1910 34),(R u40 Z2875 40),Z3928⟩,⟨(R u82 Z1103 82),Z2172,(R Z3198 u61 61),Z4044⟩,⟨(R u82 Z1334 82),Z2331,Z3589,Z4137⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1735 98),Z2665,Z3845⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2006 u104 104) u111 111),(R u123 Z2940 123),Z3949⟩,⟨(R (R Z1180 u95 95) u119 119),Z2230,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4062⟩,⟨(R u32 (R u28 Z1401 28) 32),Z2358,Z3641,Z4154⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3738⟩,⟨(R u79 Z648 79),Z1799,Z2745,Z3882⟩,⟨(R u82 Z1000 82),Z2070,Z3010,Z4007⟩,⟨(R Z1229 u96 96),Z2261,Z3339,Z4109⟩⟩,⟨⟨Z319,(R u32 Z1516 32),Z2512,Z3789⟩,⟨(R Z721 u80 80),Z1866,Z2781,Z3912⟩,⟨(R u69 Z1065 69),(R u34 Z2131 34),(R u28 Z3086 28),Z4030⟩,⟨Z1288,Z2285,Z3506,Z4125⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1568 63),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1918 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3932⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3220,Z4048⟩,⟨(R u28 Z1344 28),Z2337,Z3602,Z4141⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u98 Z1740 98),Z2678,Z3854⟩,⟨Z934,(R u40 Z2013 40),(R Z2963 u125 125),Z3954⟩,⟨(R u32 Z1187 32),Z2235,(R u63 (R u32 Z3268 32) 63),Z4081⟩,⟨(R u32 (R u28 Z1407 28) 32),Z2363,Z3683,Z4158⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1500,(R u40 Z2449 40),Z3756⟩,⟨(R u79 (R u69 Z658 69) 79),(R u40 (R u34 Z1810 34) 40),(R (R Z2752 u119 119) u125 125),Z3886⟩,⟨Z1025,Z2080,(R u127 (R u123 Z3049 123) 127),Z4015⟩,⟨Z1239,Z2267,Z3445,Z4113⟩⟩,⟨⟨(R u79 Z335 79),Z1532,Z2541,Z3795⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1881,Z2793,Z3916⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),(R u123 Z3099 123),Z4034⟩,⟨(R u28 (R u18 Z1299 18) 28),(R Z2302 u61 61),Z3540,Z4129⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 (R u28 Z1618 28) 32),Z2636,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z2912,Z3936⟩,⟨Z1141,(R u123 Z2212 123),(R (R Z3225 u125 125) u128 128),Z4054⟩,⟨Z1381,Z2342,Z3616,Z4145⟩⟩,⟨⟨(R u28 Z584 28),Z1751,Z2691,Z3861⟩,⟨Z941,(R u40 Z2018 40),Z2969,Z3958⟩,⟨(R u32 Z1197 32),Z2242,(R u63 Z3272 63),Z4091⟩,⟨(R u28 Z1414 28),Z2368,Z3703,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1464,Z2375,Z3722⟩,⟨Z625,Z1765,Z2719,Z3875⟩,⟨(R u18 Z971 18),(R u40 Z2026 40),Z2990,Z3985⟩,⟨Z1211,Z2253,Z3321,Z4101⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1506,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3763⟩,⟨Z674,(R u98 Z1829 98),Z2761,Z3902⟩,⟨(R Z1046 u5 5),Z2096,(R u127 (R u123 Z3057 123) 127),Z4023⟩,⟨Z1251,Z2272,Z3489,Z4118⟩⟩,⟨⟨(R u79 Z346 79),Z1546,(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z790,(R u69 Z1898 69),Z2859,Z3923⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3194,Z4041⟩,⟨(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3560,Z4134⟩⟩,⟨⟨Z532,(R u34 (R u1 Z1668 1) 34),Z2655,Z3840⟩,⟨(R u82 Z910 82),Z1971,(R (R Z2934 u59 59) u61 61),Z3943⟩,⟨(R Z1176 u95 95),Z2227,(R u63 Z3235 63),Z4059⟩,⟨(R u28 Z1398 28),Z2354,Z3635,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1473 u61 61),(R u63 Z2388 63),Z3733⟩,⟨(R (R Z640 u5 5) u15 15),Z1778,(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨(R u18 Z983 18),Z2064,Z2998,Z3999⟩,⟨Z1218,Z2257,Z3333,Z4106⟩⟩,⟨⟨Z288,(R u32 Z1513 32),Z2488,Z3784⟩,⟨Z707,Z1854,Z2776,Z3908⟩,⟨Z1058,(R u34 Z2119 34),(R u123 Z3068 123),Z4027⟩,⟨Z1262,Z2277,Z3496,Z4122⟩⟩,⟨⟨(R u1 Z414 1),(R u63 (R u32 Z1560 32) 63),Z2594,Z3809⟩,⟨(R u32 Z794 32),(R u34 Z1911 34),(R u40 Z2878 40),Z3929⟩,⟨(R u82 Z1107 82),Z2185,(R Z3199 u61 61),Z4045⟩,⟨Z1341,Z2332,Z3591,Z4138⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z1736 98),Z2670,Z3847⟩,⟨Z917,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u123 Z2941 123),Z3950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2231,(R u63 Z3265 63),Z4063⟩,⟨(R u28 Z1403 28),Z2359,Z3642,Z4155⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3739⟩,⟨(R u69 Z652 69),(R u40 (R u34 Z1800 34) 40),(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R u82 Z1008 82),Z2074,Z3013,Z4009⟩,⟨(R Z1234 u96 96),Z2262,Z3341,Z4110⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1519,Z2513,Z3791⟩,⟨Z722,(R Z1874 u5 5),Z2782,Z3913⟩,⟨(R u69 Z1069 69),(R u34 Z2132 34),(R u28 Z3087 28),Z4031⟩,⟨(R u28 (R u18 Z1290 18) 28),(R Z2297 u61 61),Z3517,Z4126⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1571 63),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3933⟩,⟨(R u82 Z1120 82),(R Z2196 u59 59),Z3221,Z4049⟩,⟨(R u28 Z1347 28),Z2338,Z3613,Z4142⟩⟩,⟨⟨Z565,(R u98 Z1742 98),Z2679,Z3858⟩,⟨Z935,(R u40 Z2014 40),Z2965,Z3955⟩,⟨(R u32 Z1190 32),Z2236,(R u63 Z3269 63),Z4083⟩,⟨(R u32 (R u28 Z1411 28) 32),Z2364,Z3684,Z4159⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u32 Z1501 32),(R u40 Z2450 40),Z3758⟩,⟨(R u79 (R u69 Z659 69) 79),(R u40 (R u34 Z1811 34) 40),Z2753,Z3895⟩,⟨Z1027,Z2083,(R u127 (R u123 Z3050 123) 127),Z4017⟩,⟨Z1242,Z2268,Z3451,Z4114⟩⟩,⟨⟨Z336,Z1533,(R u34 (R u18 Z2551 18) 34),Z3797⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1886,Z2794,Z3917⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),(R u123 Z3105 123),Z4036⟩,⟨(R u28 (R u18 Z1302 18) 28),(R (R Z2323 u111 111) u125 125),Z3543,Z4130⟩⟩,⟨⟨Z512,(R u32 (R u28 Z1623 28) 32),(R u123 Z2640 123),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z2920,Z3937⟩,⟨(R Z1151 u55 55),(R u123 Z2216 123),(R (R Z3226 u125 125) u128 128),Z4055⟩,⟨(R u123 Z1383 123),Z2343,Z3619,Z4146⟩⟩,⟨⟨Z600,Z1752,Z2697,Z3866⟩,⟨Z948,(R u40 Z2019 40),Z2971,Z3959⟩,⟨(R u32 Z1199 32),Z2247,(R u63 (R u32 Z3273 32) 63),Z4093⟩,⟨Z1447,Z2369,Z3716,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
