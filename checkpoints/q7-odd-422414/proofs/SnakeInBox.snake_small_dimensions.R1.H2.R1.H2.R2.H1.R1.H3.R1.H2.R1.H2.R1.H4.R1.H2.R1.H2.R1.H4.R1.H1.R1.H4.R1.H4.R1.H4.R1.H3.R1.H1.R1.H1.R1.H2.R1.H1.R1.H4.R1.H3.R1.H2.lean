import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128653464518686) (lf 155655) (lf 155655)) (lf 102815948431499) (lf 7583965257) (lf 8121131061)) (node (node (lf 5301723147) (lf 126457662455886) (lf 5301723147) (lf 5301723147)) (lf 1499191) (lf 118761685926086) (lf 3490079)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 778327) (lf 3277139)) (node (lf 10604478616) (lf 50033081294923) (lf 9150634525732254580904) (lf 3359103))) (node (node (node (lf 4764917767) (lf 1335397) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 63228026200147) (lf 136905641238745)) (node (node (lf 1225023080250851340) (lf 128657491050586) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 828762948696850582) (lf 8120901705) (lf 3440943)) (node (lf 50029859676187) (lf 630857) (lf 1859683) (lf 3514795)) (node (lf 1482915) (lf 1053962173398221003) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 133605361344659) (lf 3162371)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 136901614297257) (lf 51133398278171) (lf 3391803)) (node (lf 120409073885339) (lf 118211393167559) (lf 1941733) (lf 3457387)) (node (lf 88859811120682653817520134) (lf 13758980237) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 8929061900174174208146) (lf 14832836821) (lf 3244301)) (node (lf 47832447049751) (lf 12550824091) (lf 6241869909) (lf 3293509)) (node (lf 14832607389) (lf 7047028807) (lf 62129454243881) (lf 3539315)) (node (lf 12416524455) (lf 114912858300615) (lf 1666395641519816754) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 837764100167843978) (lf 132505178595533) (lf 134706483601589)) (node (node (lf 5301854223) (lf 136353267253326) (lf 5301854223) (lf 5301854223)) (lf 1396146674501828646) (lf 118761685827734) (lf 3227941)) (node (lf 1253401) (lf 1499295) (lf 6376087631) (lf 3424599)) (node (lf 319523) (lf 99740291179273090748661770) (lf 59930564976683) (lf 3473791))) (node (node (node (lf 13355786375) (lf 15704342563) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 102157552558725185994768402) (lf 136905573990584)) (node (node (lf 7674638247921714299016) (lf 15435874405) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825655849) (lf 119311441764505) (lf 3162419)) (node (lf 32437673615371) (lf 1876169) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 1482925) (lf 1679437) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 63225878437907) (lf 1089990970954113170) (lf 3260675)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 833265998702641304) (lf 12765570287955624935450) (lf 3350935)) (node (lf 120409073868947) (lf 118210990497927) (lf 1612345848116297766) (lf 3285391)) (node (lf 127005875298439) (lf 14832738445) (lf 202317723664464) (lf 128653061865496))) (node (node (node (lf 112711552835723) (lf 14362001475) (lf 112711552835723) (lf 112711552835723)) (lf 7852171315) (lf 16443416725) (lf 3522833)) (node (lf 118207768879251) (lf 1548349) (lf 6241869901) (lf 3293511)) (node (lf 10551960965571011592206) (lf 5973286921) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 15637815465) (lf 936862535504150670) (lf 134706483716275) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 132505178595473) (lf 2039929)) (node (node (lf 113810124972175) (lf 126458199326806) (lf 113810124972175) (lf 113810124972175)) (lf 12416639155) (lf 66526426882133) (lf 3162407)) (node (lf 12416393367) (lf 2621500) (lf 6375989279) (lf 3473755)) (node (lf 1368227) (lf 113813212455051) (lf 1630362445917274154) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 20267221006) (lf 133605092925651) (lf 7852630077)) (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 66524279136281) (lf 136903762026649) (lf 3359031)) (node (lf 50031738707979) (lf 125358554317000) (lf 1089999767986790562) (lf 3506535)) (node (lf 1368103) (lf 6241787981) (lf 7584194605) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 133602945179827) (lf 6241853525) (lf 3350935)) (node (lf 30238650343447) (lf 32439015923739) (lf 121510733373595) (lf 3473729)) (node (lf 51129237069837) (lf 127007486173319) (lf 127008828350631) (lf 3457393)) (node (lf 1035927981061849222) (lf 44535523139655) (lf 132506722107568) (lf 86871887822876))) (node (node (node (lf 17043571204103) (lf 15704342595) (lf 17043571204103) (lf 17043571204103)) (lf 12416622771) (lf 12617996333166656897094) (lf 3326235)) (node (lf 118207768879239) (lf 499771) (lf 761885) (lf 3293515)) (node (lf 1302683) (lf 13490512009) (lf 132506789404873) (lf 3539321)) (node (lf 3959791659) (lf 1712209) (lf 134156727894194) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 1080978823225868432) (lf 1693419988130267224)) (node (node (lf 927828394321764490) (lf 136353804124246) (lf 927828394321764490) (lf 927828394321764490)) (lf 12416639127) (lf 66526426882121) (lf 3309867)) (node (lf 7969822186296669536392) (lf 680003) (lf 193520355475544) (lf 3408225)) (node (lf 368681) (lf 129207314800843) (lf 129207851638955) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 102266795671606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030800529) (lf 133604958691475) (lf 208914994790460)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 8120639529) (lf 1117012018962530456) (lf 3506487)) (node (lf 102814874558611) (lf 56630687948871) (lf 893029) (lf 3309929)) (node (lf 3691307015) (lf 7315496973) (lf 130307900154029) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 12483076154) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 14564368595) (lf 3547567)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 120960977617050) (lf 3178821)) (node (lf 10537361557) (lf 1035945575462789254) (lf 127008761233574) (lf 3359091)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 64329148555315) (lf 10469531676))) (node (node (node (lf 43432789811215) (lf 117661569302606) (lf 43432789811215) (lf 43432789811215)) (lf 16443187381) (lf 119311441748167) (lf 3359007)) (node (lf 118208171532423) (lf 4094009373) (lf 121510666338460) (lf 3490127)) (node (lf 10671595673) (lf 14564270217) (lf 136905372803273) (lf 3391869)) (node (lf 7181131819) (lf 5436465169) (lf 2007157) (lf 119857371365406))))) (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (lf 129205167038635) (lf 5436416017) (lf 112434528969722038816768052)) (node (node (lf 2080497671) (lf 128656685744206) (lf 2080497671) (lf 2080497671)) (lf 31339772796967) (lf 972895731106496662) (lf 3522847)) (node (lf 7896026205551489900690) (lf 103916332548268) (lf 778319) (lf 3342675)) (node (lf 10604478608) (lf 58829979623499) (lf 9150666052578913616040) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1876131) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 1225023080250851336) (lf 131956025983066) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1515577) (lf 5973286937) (lf 3457327)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 63229100089443) (lf 3539297)) (node (lf 1417385) (lf 981897982156300426) (lf 129207784521898) (lf 15369109520))) (node (node (node (lf 1006739467) (lf 12214640694) (lf 1006739467) (lf 1006739467)) (lf 32439284424723) (lf 981902380739747986) (lf 3187075)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 136901614297241) (lf 51133398212635) (lf 3473723)) (node (lf 120407194820755) (lf 127007486189767) (lf 2007269) (lf 3506539)) (node (lf 100616656707719) (lf 14832771277) (lf 1657386792527921232) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 16443449557) (lf 3326221)) (node (lf 47832446984199) (lf 12550758555) (lf 6241869901) (lf 3342661)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 66527500755017) (lf 3309941)) (node (lf 11342766217) (lf 114912858267791) (lf 1666395641519685682) (lf 128653330300956)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 1053944578930204834) (lf 114912858316945) (lf 136905641074869)) (node (node (lf 81605370651179753903570950) (lf 119861129461846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1396146674501828630) (lf 118211594469526) (lf 3260709)) (node (lf 48929945346057) (lf 12483739806) (lf 6376087583) (lf 3490135)) (node (lf 352291) (lf 99740291233316286277107722) (lf 58830516477995) (lf 3506559))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 3825655833) (lf 136903762043081) (lf 3277107)) (node (lf 50029859659787) (lf 1745101) (lf 133606435250403) (lf 3408231)) (node (lf 1876141) (lf 5436448843) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 92484965266054652776169490) (lf 1744981) (lf 3285391)) (node (lf 117108525703317) (lf 1531963) (lf 12765570287405265141786) (lf 3375425)) (node (lf 120409073868939) (lf 127007083520135) (lf 1612345848116068390) (lf 3375473)) (node (lf 819747502366670982) (lf 15906480269) (lf 132506990739664) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 1761367) (lf 3211543)) (node (lf 100615985504407) (lf 4094124085) (lf 6241869853) (lf 3342663)) (node (lf 1288081172555055126) (lf 14027399367) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 15637881001) (lf 114363102478478) (lf 134706483585203) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 13825064995) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 132505178579089) (lf 66528306077785)) (node (node (lf 113810124955787) (lf 128657222615126) (lf 113810124955787) (lf 113810124955787)) (lf 101717107957927) (lf 5973401673) (lf 3211559)) (node (lf 14563877013) (lf 2621496) (lf 6376071249) (lf 3490139)) (node (lf 1400995) (lf 129207314784459) (lf 1630361895557480490) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 20267188238) (lf 118211795902611) (lf 7852499005)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 3825639449) (lf 136903761928345) (lf 3408183)) (node (lf 85231410240267290920763402) (lf 1630279) (lf 1876069) (lf 3539303)) (node (lf 3691323431) (lf 7315529805) (lf 110016382146554406048989228) (lf 10200834072))) (node (node (node (lf 11476770955) (lf 113262180548666) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 7852466261) (lf 3449251)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 120410684874907) (lf 3506497)) (node (lf 51131384569877) (lf 127008023044231) (lf 127558852821190) (lf 3482023)) (node (lf 1384489) (lf 44535523139599) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 1140973575) (lf 16107044931) (lf 1140973575) (lf 1140973575)) (lf 12148170901) (lf 12617996333166656897046) (lf 3375389)) (node (lf 118209782161559) (lf 4094124077) (lf 121510733455517) (lf 3342667)) (node (lf 1302679) (lf 14564335817) (lf 132506789404841) (lf 3187075)) (node (lf 7181017131) (lf 5436465229) (lf 134156727763122) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 1728595) (lf 1693419988130267192)) (node (node (lf 927828394321764486) (lf 14630559834) (lf 927828394321764486) (lf 927828394321764486)) (lf 101717107859607) (lf 66526426882073) (lf 3326251)) (node (lf 1269787) (lf 811075) (lf 193520355475536) (lf 3440993)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 129758144512202) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 97318323159184) (lf 133605361377491) (lf 208914994659388)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 8120639513) (lf 1117012018962432152) (lf 3522871)) (node (lf 120407060603027) (lf 47834057990151) (lf 958565) (lf 3342697)) (node (lf 6912663591) (lf 14027432139) (lf 132507057627309) (lf 10201096216))) (node (node (node (lf 13624270987) (lf 15369453626) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 14832804051) (lf 3383707)) (node (lf 47832446984211) (lf 12685107371) (lf 120960977551514) (lf 3195205)) (node (lf 14832345243) (lf 1646665) (lf 1908841) (lf 3391859)) (node (lf 7046897705) (lf 12322848423588720623630) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 5301739535) (lf 119860592590926) (lf 5301739535) (lf 5301739535)) (lf 16443220149) (lf 119311441748119) (lf 3408159)) (node (lf 118209782210711) (lf 499757) (lf 121510666272924) (lf 3539279)) (node (lf 10671595665) (lf 15638012041) (lf 136905372803241) (lf 3416479)) (node (lf 7181000715) (lf 62127843434513) (lf 8121131123) (lf 10604027934))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204227498123) (lf 7583965201) (lf 136905641320661)) (node (node (lf 43432789794823) (lf 131955220676686) (lf 43432789794823) (lf 43432789794823)) (lf 31339772698647) (lf 118761685926038) (lf 3178789)) (node (lf 7896026205551489900678) (lf 1532087) (lf 778271) (lf 3359063)) (node (lf 10604445840) (lf 58829979639883) (lf 1925227) (lf 3408255))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 14026940557) (lf 133055537627226) (lf 14026940557) (lf 14026940557)) (lf 3825655861) (lf 8120901657) (lf 3506479)) (node (lf 32437673615379) (lf 1679561) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 1482921) (lf 1053955576194228362) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 1812045835) (lf 15369420854) (lf 1812045835) (lf 1812045835)) (lf 63225878470707) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 136901614280857) (lf 12765570287955625001034) (lf 3506491)) (node (lf 120407194820747) (lf 113812943986823) (lf 1892455) (lf 3244397)) (node (lf 127005875314855) (lf 15906513101) (lf 202317723697256) (lf 15369175064))) (node (node (node (lf 9887797121271134789642) (lf 136351925076026) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825639475) (lf 14564368533) (lf 3244303)) (node (lf 84023517546404981246148614) (lf 102816351084699) (lf 761947) (lf 3162439)) (node (lf 1302559) (lf 7047094345) (lf 66527500754985) (lf 3342709)) (node (lf 15637749927) (lf 113813078204559) (lf 1666395090623021106) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 1053936882281627786) (lf 132505178595529) (lf 1103514964915290292)) (node (node (lf 113809185431691) (lf 14362124374) (lf 113809185431691) (lf 113809185431691)) (lf 1396146674501730326) (lf 1777753) (lf 3309861)) (node (lf 48932092846103) (lf 21475328056) (lf 6376054863) (lf 3359067)) (node (lf 417827) (lf 120410416455883) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 2886000655) (lf 102158438020455122562727954) (lf 136904768684216)) (node (node (lf 1543675923) (lf 15704342629) (lf 1543675923) (lf 1543675923)) (lf 8120639543) (lf 119311441666201) (lf 3309875)) (node (lf 50031738740763) (lf 1876173) (lf 1053968771944571042) (lf 3424615)) (node (lf 1876149) (lf 6241755211) (lf 7315742765) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 133053121708086) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 5973385299) (lf 3293443)) (node (lf 954862087519248530) (lf 33539064487979) (lf 121510733439179) (lf 3408193)) (node (lf 6862900449933387776138) (lf 127008023109831) (lf 1612345298024710182) (lf 3408241)) (node (lf 1035927981128999074) (lf 8707854109071898132620) (lf 132506990739632) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 1876035) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 48934106587207) (lf 3424537)) (node (lf 118208171548823) (lf 4094124077) (lf 761941) (lf 3162443)) (node (lf 1288081172555055118) (lf 14564270279) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 15637749897) (lf 114363102445710) (lf 133605898215603) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 132505178546321) (lf 66528305946681)) (node (node (lf 113810124955783) (lf 131955757547606) (lf 113810124955783) (lf 113810124955783)) (lf 101717107957911) (lf 8120901719) (lf 3162411)) (node (lf 14563877001) (lf 581699) (lf 6241853521) (lf 3318163)) (node (lf 1466531) (lf 120410282221707) (lf 130307900334283) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 166029074677774) (lf 133605361361107) (lf 7315628093)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 8120639541) (lf 1117012018962530504) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 47834058006599) (lf 827491) (lf 3178857)) (node (lf 6912548903) (lf 5436448781) (lf 132507057873101) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 117660227125306) (lf 13624254603) (lf 13624254603)) (lf 133602810945683) (lf 7852499029) (lf 3482023)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 120960977617098) (lf 3522881)) (node (lf 10478164998020038606868) (lf 963883583378350214) (lf 127558852821158) (lf 3506545)) (node (lf 3825541159) (lf 44535523106831) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 43431850270727) (lf 16241279043) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 12617996333166656798742) (lf 3391773)) (node (lf 118208171532435) (lf 4094124061) (lf 121510733389981) (lf 3359055)) (node (lf 1302671) (lf 15638077641) (lf 136904835915977) (lf 3219847)) (node (lf 58827831877675) (lf 5436465225) (lf 1099011914909499570) (lf 113260301500446)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 50033618231379) (lf 1693419988130136120)) (node (node (lf 927828394254614662) (lf 15369715802) (lf 927828394254614662) (lf 927828394254614662)) (lf 12282388631) (lf 8120901717) (lf 3359023)) (node (lf 17044376608787) (lf 598083) (lf 193520355442768) (lf 3473761)) (node (lf 1384611) (lf 129206509461643) (lf 129758144512170) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 120410953375891) (lf 208914457788476)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 94300641405253634983526424) (lf 1117012018828214424) (lf 3211577)) (node (lf 102814874558603) (lf 98530627489893313900199942) (lf 1876195) (lf 3359083)) (node (lf 6912532487) (lf 14832738507) (lf 1067481769849749676) (lf 113259898847256))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 6863008549520194945170) (lf 16443416787) (lf 3211529)) (node (lf 30238650327047) (lf 103916399648939) (lf 120410617757850) (lf 3227973)) (node (lf 14832345237) (lf 5436416071) (lf 66528037642343) (lf 3424627)) (node (lf 7046766601) (lf 12322848423588720590862) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 2080497675) (lf 13825253454) (lf 2080497675) (lf 2080497675)) (lf 16443154581) (lf 119311441649815) (lf 3440927)) (node (lf 118209782145159) (lf 499741) (lf 121510263619740) (lf 3244369)) (node (lf 10671562897) (lf 8560262142083443769480) (lf 132506789159081) (lf 3506557)) (node (lf 58827831861259) (lf 7583965261) (lf 66528306159701) (lf 15369224222))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 101553901283135817486237712) (lf 136905641320629)) (node (node (lf 5301723143) (lf 133054732320846) (lf 5301723143) (lf 5301723143)) (lf 30239992635415) (lf 972895731106496662) (lf 3195173)) (node (lf 7896026205551422750854) (lf 1532063) (lf 6376087639) (lf 3408215)) (node (lf 1335331) (lf 99739700883462732043010058) (lf 59930565173323) (lf 3441023))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 63227757748243) (lf 136905574121656)) (node (node (lf 14027202705) (lf 136354072559706) (lf 14027202705) (lf 14027202705)) (lf 66524279136309) (lf 136903762043093) (lf 3522863)) (node (lf 50029859659795) (lf 1745097) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 1876137) (lf 1053962173263995018) (lf 7584194667) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 12765570287955625000986) (lf 3522875)) (node (lf 120409073901723) (lf 127008023060679) (lf 1612345848116297798) (lf 3309933)) (node (lf 127004935774343) (lf 15906611405) (lf 202317723697232) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 16443482325) (lf 3490065)) (node (lf 100615582834835) (lf 846779546229620890) (lf 6241869853) (lf 3211591)) (node (lf 17044242358287) (lf 7047159881) (lf 66528037642281) (lf 3252619)) (node (lf 12416589993) (lf 114363102478534) (lf 134706483716307) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 114912858284177) (lf 1117027413064843444)) (node (node (lf 113809185431687) (lf 15369683030) (lf 113809185431687) (lf 113809185431687)) (lf 1396146124410372118) (lf 5973401685) (lf 3326245)) (node (lf 10330573028832560988180) (lf 21475328056) (lf 6376054815) (lf 3391835)) (node (lf 811043) (lf 129206509478091) (lf 1630362445917470762) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 20267221030) (lf 120410953392339) (lf 7852630109)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 136903762043033) (lf 3326259)) (node (lf 50031738707987) (lf 1876181) (lf 1089997568963535010) (lf 3457383)) (node (lf 1026919682631073954) (lf 7315497035) (lf 7584194637) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 92487031319405306755432466) (lf 6241820755) (lf 3326211)) (node (lf 1237015) (lf 33539064422427) (lf 121510733439131) (lf 3440961)) (node (lf 1286173) (lf 118211393151111) (lf 128108608643271) (lf 3441009)) (node (lf 1035920284480454790) (lf 1695823) (lf 132506990543024) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 48934106587159) (lf 3244315)) (node (lf 100615582834823) (lf 4094124061) (lf 761933) (lf 3244363)) (node (lf 1288081172555022350) (lf 15638012103) (lf 136905372803303) (lf 3506553)) (node (lf 1400875) (lf 113813011087502) (lf 134156727894226) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 941365585509941392) (lf 66527500640313)) (node (node (lf 711647915559436422) (lf 133055269191766) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416639143) (lf 5973401625) (lf 3244331)) (node (lf 14564139161) (lf 614467) (lf 1585318752055656528) (lf 3375457)) (node (lf 1859747) (lf 129206375243915) (lf 130307900137643) (lf 102264245534736))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 120410819158163) (lf 208914994790492)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 3825541145) (lf 977398781112287384) (lf 3473719)) (node (lf 120407194837147) (lf 56630687899719) (lf 860261) (lf 3211625)) (node (lf 56628540153895) (lf 7315628109) (lf 132507057873069) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 119859250413626) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 7852433429) (lf 3514795)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 990912328639266970) (lf 3547567)) (node (lf 10478164998020038606860) (lf 1035941177416278150) (lf 127558852591782) (lf 3539313)) (node (lf 2751782921) (lf 43435743043599) (lf 64329148555347) (lf 102265050841116))) (node (node (node (lf 2080514063) (lf 16643981379) (lf 2080514063) (lf 2080514063)) (lf 12685090997) (lf 12617996332616565440534) (lf 3490077)) (node (lf 118209782145171) (lf 499765) (lf 121510666338508) (lf 3457359)) (node (lf 10671579287) (lf 15638143177) (lf 136904835915945) (lf 3375485)) (node (lf 3959775243) (lf 7583965263) (lf 133605831098546) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 1876003) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 63227757764691) (lf 1693419987324829752)) (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (lf 12282290327) (lf 5973385241) (lf 3408175)) (node (lf 32437673631771) (lf 630851) (lf 193520221225040) (lf 3490145)) (node (lf 1417379) (lf 129207314768011) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 117659958689846) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 133605092909203) (lf 3129438)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 136901614297269) (lf 1794139) (lf 3359035)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 1908965) (lf 3391851)) (node (lf 56628540137479) (lf 15906480331) (lf 1080994217999302828) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 8929043885775664726162) (lf 14295916693) (lf 3227913)) (node (lf 47830836371463) (lf 12550824107) (lf 1810525) (lf 3260741)) (node (lf 14832345229) (lf 5973286983) (lf 62129454243913) (lf 3506547)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 43432789794827) (lf 15369617486) (lf 43432789794827) (lf 43432789794827)) (lf 9002857885867424759956) (lf 118211661586583) (lf 3473695)) (node (lf 6715326495144419672198) (lf 4094009373) (lf 778331) (lf 3162451)) (node (lf 10537345169) (lf 1663051) (lf 8855486620552901755048) (lf 3539325)) (node (lf 90068884532266470469812234) (lf 5436448785) (lf 7852679253) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf62465c43b0901 0x233e1fb88cd8a06 0xfaa468c3730661 0xdac1f548d387e2) (w 0xccc2a348d587de 0x236603b823091af 0x1b2c46dc7830e51 0x19e63c1867891bb)) (q (w 0x23860b588df8d96 0x1a86396876d0d41 0x213c0dd854d045e 0x1e0c36548e3917e) (w 0x239e46f831091cb 0x23a646384a50f95 0x25a475c12d02d5 0x102c1f548ed80b2))) (q (q (w 0x1b5632c86d491df 0x1a0418986570da5 0x23ce3b6876a91e3 0x1db43a746cf8d9e) (w 0x14ac2a9474f8ed6 0x23de256833091eb 0x1c6a47cc7830d39 0x1dae3b588fb8eda)) (q (w 0x186247ec5050a39 0x19e438b48ff8aba 0x18fa481c16f1203 0x1a0432b89058f16) (w 0x18fa484c16f120f 0x1da4485c65b0f02 0x243e3c18768921b 0x18fc38b87830f01)))) (q (q (q (w 0x1da2489c51d1223 0x157447f854711b6 0x245e3c186be922b 0x246640184050f1d) (w 0x66c37087150d19 0x243430e491b8646 0x1cbe32a872e923b 0x243447f491f8a9a)) (q (w 0x1a76472869c9243 0x243c35848e58626 0x248e1cc84d4921f 0x1352492c1e50b05) (w 0xac1f649278876 0x24ae1dd88d09253 0x1e0c3a5492d87da 0x18fc2e48781125f))) (q (q (w 0x103c19849318aba 0xe4419849338816 0x1a0e32c8682926b 0x1d54333c7210ccd) (w 0x24e60dd822e926f 0x1f9249dc8f90e95 0x19fa49ec8a309ce 0x8ba49fc6a30ea6)) (q (w 0xbbc3f248e591ca 0x250e19983ec9283 0x12224a2c4050a39 0x1404445494781e2) (w 0x4b40b6494989fe 0x24b649683ee9297 0x253627f85050ff1 0x1fc44a7c1f90461))))) (q (q (q (q (w 0x219424a891292a3 0x185c2e4495390aa 0x1d2c189851d12ab 0x4a4abc6cb0e2e) (w 0x1aa24acc19504b6 0x93434286a98ee6 0xab4144495b8336 0xc36178830c92bb)) (q (w 0x12224afc2790c1d 0x1ca24b0c36b06e6 0xcc2394c5c3125e 0x258e1b583570812) (w 0x9724b2c93f02d9 0x245c365496784e2 0x1954351823292d3 0x25b60b7867f12d7))) (q (q (w 0x18b24b7c4591255 0x237c0b74971895e 0x1dec38c49738622 0x25de28d89758ef2) (w 0x1dda4bcc8190025 0x1c8438f497b8cb6 0x146c4bfc6d312fb 0x1bda4c1c3111303)) (q (w 0x1c8437c49858ea6 0x1ad24c3c6a50df3 0x240428d46538ca6 0x1de43bd86cc8d6b) (w 0x1fe24c5c3111313 0x4fc009498d8a0e 0x1e0c386498f8276 0x1b124c9c7171323)))) (q (q (q (w 0x1dec36049958cae 0x1c4a4ccc67b132f 0x263c42b4995932a 0x2074009498f901e) (w 0x50409c813d103b 0x26443bb498f931e 0x203e40780129337 0x18fa4cec34d07cd)) (q (w 0x12a447b47878f0e 0x267e4bf831091ef 0x1b424d0c6550d45 0xa8c146496b92d6) (w 0x1fd428788789347 0x144428687f6934b 0x208c00949a5934a 0x22724d3c3311047))) (q (q (w 0x1e0c35849a989fe 0xa344d6c6cb1357 0x26c611e82d4935f 0x1a0414686570d71) (w 0x26ce3b687088d73 0x26de23a89b58cfa 0x1da4382c7830e09 0x26ee329867c9373)) (q (w 0x26f62e486590ead 0xc444dfc90b0d95 0x202e40580129383 0x18fc35187530f11) (w 0x1a9a4e1c2330d47 0x125442749c58cb2 0x1c1438b49c7907e 0x272e3bd87789393)))))) (q (q (q (q (q (w 0xb5232bc6570d01 0x1a06365865b0d7e 0x66c35e87750d0d 0x93c32586aa8d7b) (w 0x20640d7464b8d16 0x1b64191468b911e 0x66c328868e8d7f 0x1a3e06184d88ca3)) (q (w 0x1c5a40cc9110a35 0x21524e6c23311f2 0x10f424249cf8a02 0x274e4ba851e93a3) (w 0xc424eac52b0b39 0x1e0c37a496b92d6 0x1c3a4ecc71713af 0x1c1e38389db8ef6))) (q (q (w 0x19fa4eec34107d9 0x15bc44849df930a 0x16c04b49e1912a 0x5ba4f1c3ed07ce) (w 0x26343fb49e5936e 0x143c285888a931b 0xe6c26a498d931a 0x27a6211889e93cf)) (q (w 0x5ba4f5c2fd1381 0x1af415e48f191e2 0x1af640a8012857b 0x205628085050fed) (w 0x20024f6c5050ffd 0x141440289ef8a46 0x27ce13980cc93e3 0x1fb24fac5050ff9)))) (q (q (q (w 0x150c2f749f78a0a 0x10cc24249f98a7a 0x73a4fdc4a90867 0x7942e841cf8322) (w 0x1c843c549fd83be 0x14fc2a186268f17 0xdcc1bb85d093ff 0xdcc1dd84189403)) (q (w 0x1d42501c3ed07de 0xf142df4a058caa 0xcac20c4a078a82 0x1e0c39e4a09864e) (w 0x187a505c7690e7b 0xfb23a7c5c30e9e 0x7e416b4a0d86a2 0x24ec2e24a0f85ea))) (q (q (w 0x1d763b6875c9423 0x732509c7830eb1 0x262418741cd83c2 0x285627882fd0c76) (w 0x285e42081bb113d 0x28662c6873d0eed 0x1aca50dca130e95 0x1d6250ec75b0ef6)) (q (w 0xbd42f0863b12f6 0x1dac28f4759848a 0x287e48b876892f7 0x16f2510c3f107d9) (w 0x15743a74a238a82 0x1a04187474f8b4e 0x28963b986408d03 0x289e0cd80050d0a))))) (q (q (q (q (w 0x1872514c1f303f6 0x17ec4034a2b894a 0x1d6e3bd875a945b 0x28be2f08a1d0515) (w 0x230a518c1f90469 0x1a741884a33855a 0x28d6178869d8462 0x190632186410009)) (q (w 0x147a321c36b06b1 0x1ac4145451f894a 0x1ac63b4823d0cb6 0xfb251bc9cb0e99) (w 0x17ec2f14a398066 0xa34487861e9477 0xfbc32183ea921f 0x1b043bd869e8c87))) (q (q (w 0xaac15687ce8d3f 0x25a64b482d6947b 0x285251fc1f910c9 0x17ec28187db055a) (w 0x29062818886942b 0x2222521c5031079 0x140c43d4a458a06 0x10341984a4789fe)) (q (w 0x196632c86c69493 0x18ea363c5fb0c75 0x28aa525c4f105ea 0x12944bd8a2b8562) (w 0x29360dd854c92f7 0x14be0cb853d0a5d 0x293e16a89170eed 0x294602e805f0b45)))) (q (q (q (w 0x168a529c39907dd 0x21e252ac05900b6 0x25241cc88798a02 0xab41894a578a06) (w 0x296e20285c894b3 0x1b4237ac92f0de9 0x14143fa46558caa 0x25341cc892f8a06)) (q (w 0x1a06177868094bb 0x1a0232ac6550ea1 0x14143d84681848a 0x298628287ee94bf) (w 0x21e2531c2450bc9 0x284411848798a06 0x52421e84dc94cb 0x27de4fb801294cf))) (q (q (w 0x29a618789ad0515 0x120e47b80e90905 0x2002535c14909b1 0x1d4c3a04a6d8a0a) (w 0x29c612282d494df 0x1af239fc77b0e7d 0x11742224a738a06 0x29de20683ec94eb)) (q (w 0x8c253cc65905a5 0x29ee52d893b9276 0x227a53ec4ff10ad 0x13fc4504a7f89fe) (w 0x2a0e28188809503 0x1bfa542c2ad1489 0x2a1e36c86ff8ee6 0x1bb2544c55b0a8d))))))) (q (q (q (q (q (q (w 0xe6426e46ed8ee6 0x2a362d3863c9517 0x1d2c547c5a70b8d 0x2a4e1a084889523) (w 0x1cb254ac43b09b9 0x2844119472d8eda 0x8bc350854a9423 0x2a5e1a683ee8d43)) (q (w 0x122a54cc05707d5 0xcc254dc031006a 0x25842428a9d88c2 0xd041f34a9f8786) (w 0x2a8e1b684849543 0x1222552c3bd09b1 0x7a42c0496f92de 0x122a553c5cb0b9e))) (q (q (w 0x118426c4aa9869e 0x116c1984aab8662 0x18b413c860c955b 0x2ab454f4aaf8c4a) (w 0x2ac61a084db0786 0xa8c559c55b0c59 0x18a40f5857e956b 0x286431e4ab78c4a)) (q (w 0x24ee49d85c69433 0x1a9a55cc9a10461 0x1ed400946a7937a 0x196c3bb863c8f6b) (w 0x1451286d88cb7 0x67400946d98646 0x18942a18aae833b 0x289622c84d4937b)))) (q (q (q (w 0x14b255dc1bb0f8d 0x140c441452d8a7a 0x2afe1b68354957b 0x13ea4cfc99f0a31) (w 0x1d5227cc4f90656 0x10ec24244fb8e42 0x2b0e47b89469583 0x1364562c4670bdd)) (q (w 0xe641f34ac7886a 0x18940f586289593 0x2a8e551848a83d7 0x66a565c0770f29) (w 0xf24054464b8c96 0x85c48d4acd8786 0xad415c84570772 0x5540ab863b0c7a))) (q (q (w 0x1b2c3398777061e 0x19ce55284dc8773 0x2a9628780d302d5 0x14ba567c2570bed) (w 0x1dec33d45518aa2 0x2b4e2fd891c95a3 0x1e1256ac9110a31 0x18fc2628ad793b6)) (q (w 0x2b6e27f84e515b3 0xee617e81210771 0x2b761ba836b0aad 0xe9256fc52b0bdd) (w 0x2b8626c84d500be 0x16f2571c2fd061d 0x196c38645bd878e 0x169c2c6465b898a))))) (q (q (q (q (w 0x2b962b785d08e1b 0x2b9e23a89c90a39 0x1b62387cad10e1d 0x18fa20ec425083a) (w 0x1e263a984258f12 0x2b461c281210991 0x17442e582250b79 0x1d043a987108b7b)) (q (w 0x1d061c28593098a 0x122a3a9c11f02d5 0x13942644ae9869a 0x2a6602f8a9895d7) (w 0x1d7a576c9930a31 0x1d7e38985df0e42 0xe2432786c90de5 0x13ec38f4aef800a))) (q (q (w 0x157c20085c289f7 0x2bc62b385c48e3f 0x2bce28e89d907b1 0x1462483c90702d5) (w 0x170a384c70911f6 0x26dc0b548fb87ee 0x15cc2aa49b781c2 0x2bde1fa851c95eb)) (q (w 0x2b5257cc4e515a9 0x4b44834afb89be 0x18fc3c5870a95fb 0x146257fc4750f17) (w 0x2c063bc877b0e32 0x18fa581c4e50c6e 0x13c456a4b058f0a 0x1de43bd8784960f)))) (q (q (q (w 0x1e1631b87798c7e 0x2bd2371c6e30645 0x71e0d785bf038e 0x18f257ac1110591) (w 0xbc418789899312 0x1ca639485469613 0x1d42585c0e102dd 0x146a3a8c5c30f12)) (q (w 0x1e063c087830e2e 0x1c2a3c1c4e51031 0x38457f470b8e42 0x2c36103895895ff) (w 0x18fc16c86590f19 0x2c463bd8b04961f 0x1c8c589c6d515c5 0x1aee36b86ba962b))) (q (q (w 0x2c5e31f828b0f1a 0x2c6624080330909 0xf9a58dc2c30c55 0x145a58ec3eb005e) (w 0xb0c3144b1f9222 0xd3c01583ee9643 0xbd416a4b239552 0x233c37a85c2964b)) (q (w 0xd5c2404b2787ee 0xfdc28d4b299632 0xf9c58e83589657 0x2cbe1fb85c6965b) (w 0x5aa4bbc9770c79 0x1e2c2384b3181c2 0x1c6c4d984728f17 0x15540f0862c9667)))))) (q (q (q (q (q (w 0x7142aa41e18aee 0x9442f84b358aee 0x13fc5814b378c0e 0x1b7636e83229607) (w 0x2c7a576caed0989 0xd41aa4b1f87ee 0x2cee2a98b398aaa 0x156259ec3510ab1)) (q (w 0x1b02492c553124a 0x2c4616b86c19622 0xfb259fc56f0c49 0x13fc57c4b41805a) (w 0x2d0e09682d895f3 0x2b52243c333090d 0xe3c5964b45891a 0x2d260f2857e968f))) (q (q (w 0x2d2e30382510be5 0xc8a5a6c12d0991 0xe4c26a46e18dc2 0x2d46285863e969f) (w 0x183a5a9c5210bdd 0x2d562f785f704ea 0xc3a486c90d0c3d 0x1dac30c4b578576)) (q (w 0x15340ec856c96b3 0x276428d41d98a8e 0x2d6e1fc807907b6 0x18a2543ca870645) (w 0x1c843894b5d8962 0x2d7e0a584dc8e27 0xa2a37bc7890ded 0x1b0416a478981c2)))) (q (q (q (w 0x2c5658a85188d83 0x16742cd80610745 0x13943c08b5096c3 0x2d4626f88188f03) (w 0x2b5e31f8ad7098d 0xb7616e821b0411 0x12025b1c55b0c31 0x15bc2e54b65869a)) (q (w 0x2da6155831296cf 0x14b24f9c0bb13e5 0x654130452d832e 0x72e0c881ca84c3) (w 0x18320e8c19103a1 0x65c298460d8a86 0x97e0ca825e8a63 0x82a104c1930411))) (q (q (w 0x64c106420b8326 0x9760ca825c841b 0x183a4afc54312bd 0x14fc2bf460f8a86) (w 0x160e29f85828aff 0x16022dfc5410b7d 0x6544b345818a7e 0x7360c881cc92cf)) (q (w 0x15a216ec19505b9 0xc5c1c545698a6e 0xe2618b83888717 0x7fa1c3c317070d) (w 0x14dc2b541ff8316 0x15b629b856c8ad7 0x93a301c53b0c05 0x634126424f831a))))) (q (q (q (q (w 0x92e0c6824a849b 0x10b22d9c5390b65 0xc64214442d8632 0x10ae18c842a8853) (w 0xcfa0e0c1890381 0xc5419e433f862a 0x149e0c78526867b 0x14a2292c18f0a49)) (q (w 0x3a44fd4529831e 0x23ae28588ea93f7 0x252a575c4ff15d5 0x6344ad494b8a0a) (w 0x2bbe18b8aee92b7 0x2b9a514c18b1451 0x140c5794ae78a02 0x107618c841c95e7))) (q (q (w 0x71a3c0c5050f01 0x193400241c78016 0x193e32780048c9b 0x12322c6450009) (w 0x192400246478c8e 0x1926342819a800b 0x66a342c6870335 0x1a340cd46878d12)) (q (w 0x1a2636d83228337 0x18fa191c6df0645 0x1dec33a463f8f1a 0x19b63b6866c8ceb) (w 0x19a233bc7210ced 0x1dcc37246698dae 0x1a463b986908d1b 0x191234ac7730d29)))) (q (q (q (w 0x1dd434246458eea 0x1a263ba86888d0b 0x191a32fc7670cbd 0x1d9c34346478ece) (w 0x1b5e3b386dc8d0f 0xc8a002c7490009 0x1c5437443238e92 0x1b7638a86f08db7)) (q (w 0x1b82326c7150c99 0x1b2433146df8e2a 0x19c636486708cc7 0x1aba34dc6c90d35) (w 0x1b2432746af8d92 0x6460c880128c9f 0x4a0d0c1a10025 0x61c0094197832e))) (q (q (w 0x64e0c98012830f 0x4a0cac1950025 0x2044009419f833e 0x1b8641080128d93) (w 0x4a372c7ed0025 0x20cc00946e9904e 0x1c5641780128de3 0x4a390c7d30025)) (q (w 0x20ac0094749906e 0x4e3c980128ecf 0x6ba005c00b035d 0x440d7400f801e) (w 0x6be18d85268023 0x14a2292c31b0a49 0x14d40d745278636 0x149629a8524835f)))))))) (q (q (q (q (q (q (q (w 0x14c2293c5350a4d 0x143c59845298a7a 0x1db62878afe8a63 0x254a0e3c541038d) (w 0x72412e4773939e 0x6541a984428eeb 0x169c2e1477b8192 0x68c2c085d08f1b)) (q (w 0x2a9c2c0ca23044a 0x1f4e0918b248f27 0x6523f6c29512cd 0x2b62408c00f0016) (w 0x3242f84821870a 0xf1c2e748278886 0x158c2b2891a9057 0x20ce32686ac905f))) (q (q (w 0x20de177811f05a9 0xa2a4a9c38d1659 0x116c5624aff8d76 0x17c422e85f6958b) (w 0xf9c02d83a6964b 0x8945114b3187da 0x19425b5c5cb0ba2 0x266c2644b6d85f6)) (q (w 0xbd427581230c7a 0x2dbe3028b3e9337 0xcee19d83350db1 0x2dc617886550621) (w 0x2d4a568c4eb15a1 0x26fc1894b538836 0x26264c4831096e7 0x1c9a5bac0c30885)))) (q (q (q (w 0x1b3c30f4b778c9e 0x193c38146cf8626 0x2dee20d85f296f3 0x26225bec56f0b79) (w 0x26262b785cb0b4a 0xe1a548c90b1521 0x106c26c405180a2 0x122a5bfc4730236)) (q (w 0x1de431d4b8186a6 0x169c1c2865a9707 0x26fe4df830e970b 0x13142ef85870c6d) (w 0x26141ef4b879396 0x1c1ac83ec9713 0x2e2e59683a700b6 0x18ea5c6c5db0c75))) (q (q (w 0x87c2df4b8f9316 0x166c5c9c5a31723 0x2d941f0852f172b 0x33c2444b978902) (w 0x2e6e01681909733 0x1d1a5cec6df0e71 0x2e7e10a85b30dbe 0x136a5d0cb770a49)) (q (w 0x282c3864ba38732 0x23fe2fd852311fe 0x246a505c06f1285 0x1f4a5d2c5b10b5e) (w 0x1bac19f4ba78cb2 0xe645ca4ba98c9e 0x2eb608d85309757 0x27025d7c41b0909))))) (q (q (q (q (w 0x13ac2634bb185e2 0x1d7c2624bb38242 0x2ed6017848a8ebf 0x15a2543ca870855) (w 0x30c2234bb783b6 0x16ca5dcc4890902 0x15c42a947458e8a 0x154a5dec3471777)) (q (w 0x14ac5de4bbf868e 0xdbc1b585ca9783 0x2f1607684889787 0x251a5e3c2fb0335) (w 0x14ac5aa494786a6 0x2f2e295859a9793 0xf625e6c0f30911 0x10b25e7c3b1075a))) (q (q (w 0x2f4623884750166 0x18725e9c13709b1 0x1cdc5dbc619176e 0xfdc48946898d12) (w 0x177c05c84288e6f 0xe4c2cd44298bc2 0x12c1c54bd58b6a 0x14721c5c3dd07b2)) (q (w 0x3f45c04bd787ee 0x2f6619984889703 0x11c25edc6510e75 0x4fc27e47098e12) (w 0x2c06580863a97bb 0x2a525efc97f0a31 0xdbc2aa4be1827e 0x2ccc28c4be38ab2)))) (q (q (q (w 0x2f96177899e9667 0x2d825f3c27b0c1d 0x2fa62958bcb077a 0x5aa5f5c3530911) (w 0x31c22246b58d6a 0xddc5b54bed89b6 0xe8c006844297df 0x2fce20d847097e3)) (q (w 0xee25fac6150c75 0xd1c5dc43b989d6 0x15c45b54bf7864e 0x33c5d74bf9864a) (w 0x31c1d284da97f7 0x2ff65708445001a 0xb4a5ffc2a3061d 0x13cc1984c0183de))) (q (q (w 0xf1c5c84c0389ea 0x189a5c8c59b0b46 0xc3c31d82a30bf2 0x1c8c38c86d51396) (w 0x15bc4c483f10a36 0xe2c37686be980b 0x92612485e2980f 0x16325cecb9d0ad5)) (q (w 0xbd44bb4c098c5e 0xd40e5497789e2 0x18a2605c5550aa6 0xa5c6054c0d8222) (w 0x303e2aa81e10c5a 0x30462da84130b95 0x304e21380d908ed 0xcc260ac5b50b35)))))) (q (q (q (q (q (w 0x129c1984c178af2 0x1741044c198956 0x306e2cd85a30b72 0x2efa60ec5750aa5) (w 0x3f45f54bbf8aea 0x13b42478516983f 0x154c1b68b3a9843 0x12cc25883309847)) (q (w 0x309e2338aae984b 0x2342614c56f167e 0x2aba468c4610786 0x1352615c3270af2) (w 0x42c0b74bed97da 0x4ec26c4c2d8146 0x30c61788310985f 0xce41e88c090851))) (q (q (w 0x15bc6074c0983b2 0xc9c1ba8aae9867 0x1e1c3ae85de986b 0x30e62ad854a986f) (w 0xafc3144c3b8c4a 0x30fe160862c987b 0x166a620c2190475 0x2dc42e44c438a5e)) (q (w 0x15fc0d2860c96e3 0x311e290859c988b 0x30f2624c48d15f1 0x7846054c3d8c0e) (w 0x313622085f69897 0x2fe2627c2f11809 0xb8412e4c5186e6 0x314e13880c50522)))) (q (q (q (w 0x135262ac0d102d5 0xcc262bc3c7077e 0xfdc3c64c598786 0x181c12985f28f1b) (w 0x317617b830e98b7 0x2efa413c8270bdd 0x14ac6074c5f8a56 0x318e2da833098c3)) (q (w 0x2cb2632c34d0aa5 0x248a633c3e706da 0xe345f64c6988b2 0x31b61c7833098d7) (w 0x2bbc3758321067d 0x8402780af0c9e 0x11cc23884c5098e 0x31c610f820898df))) (q (q (w 0x24a61a789290911 0xcc2639c08d07dd 0x1bb41c44c7588ba 0x11744914c778d7e) (w 0xcac6354c7988ce 0x31ee0278c7698d7 0x136a63ec4fb0b8d 0x8419f4c7f9806)) (q (w 0x31ba640c47308e2 0xd045dc4c6f8846 0x1641f54c83864e 0x321e1ce85a3190b) (w 0x3052634c46118d1 0xf8426a4c15871e 0x1dae3b585189913 0x322e2b281b70a91))))) (q (q (q (q (w 0x72a646c4390661 0x1d8c3014c8f805a 0xef454e47638dbe 0x17cc06284d89923) (w 0x9bc22987629927 0x1d8e1ce83ea84df 0x325621f80f70909 0x10c464bc6050bdd)) (q (w 0x18f413786369933 0x11040a484dc84df 0x23be1c788ee9937 0x267464ec3bf0b95) (w 0xf9a64fc4090ade 0x10245244ca1871e 0x10342bc8b6a9493 0x10345504ca38662))) (q (q (w 0x31862b78c609543 0x17425a3c325168d 0xcac25a4ca583ce 0xefc2c04ca7864a) (w 0x327664e8b6a8b03 0x2ab22c0c581154d 0x26446374aad877a 0x31be28c87170e0a)) (q (w 0x3192355c6ab0495 0x156c5b54ca98ade 0xccc1c685471957 0x1a22656c3ed07d6) (w 0x29a2344c61906ca 0x72459e4a69848a 0x30be2208c2e967b 0x32be0e483510aad)))) (q (q (q (w 0x2d92658c459088d 0x32ce1a684890186 0x2ba265ac1df0aad 0x249265bc0c7017e) (w 0x147265cc55306ee 0xb1c3164b5996b2 0xd0c60e4cbb8aee 0x15cc4fe8554983b)) (q (w 0x32fe1e28330997b 0x1722660c3bf07cd 0x10144a28cc389f6 0x331e2118472998b) (w 0x11c25e2c8f71789 0x10fc2404cc98846 0x265416b4ccb8682 0x10ec1a08480932b))) (q (q (w 0x333e354824e999b 0x172a668c6bb0519 0x1472669c331078e 0x48c2634cd59986) (w 0x3366295892499af 0x336e01880c30321 0x7fa66ec34f0911 0x270266fc6490d2a)) (q (w 0x13c458a4ce185de 0x338e15d884e962b 0x30c2672c0ed0f6d 0x33924c0c4e51302) (w 0x339642789c7094a 0xe9a673c52b0b45 0x18f2674c3ef0816 0x11644964ceb85ea))))))) (q (q (q (q (q (q (w 0x33b6554834f0912 0x2a3a677c4a5109d 0x4a43274cf18caa 0xad462e4cf3824a) (w 0xc3c136863a98bb 0x25a4618426d85ee 0x49c095864c92d3 0x44007880a99eb)) (q (w 0x11646494cf7908a 0x324e598846108c6 0x12d4074843f15d1 0xcac64944b5897a) (w 0x33da25ac4b51927 0x11642f74cf78016 0x33ee2958cf988c6 0x167a67ec4590885))) (q (q (w 0x272447e4cff878a 0x340e0258aee9a03 0x13522a8c5d50aa1 0x2792682c4db018e) (w 0x11645ba49e581a6 0x341e1dd83a696eb 0x1c1e265870708e1 0x12e625c83270975)) (q (w 0x1b3a25dc84519ed 0x2344054cf78aba 0x14ac5c94d09811e 0xddc1984b939796) (w 0x14ac67d8c231a17 0x202c4ac8c4c9a1b 0x94c30385f09a1f 0x344e30986369a23)))) (q (q (q (w 0x202a5a9cb530e19 0x5b268ac0bf1532 0xcc268bc1210a16 0x46c3404d198686) (w 0x33c5168a2e8d03 0x1f4409d89f71552 0x134c1cd82450d02 0x297c60c88070562)) (q (w 0x2534497838d11ee 0x148c28289f5102a 0x25ea340ca5d14da 0x201c51684f11442) (w 0x27dc1a78aa90056 0x1fc40a08a6b0fa2 0x134c268839b0d02 0xe3447b8a5f1832))) (q (q (w 0x27d440a894d125e 0x33c57f46818a0a 0x27dc5158aa90ee2 0x17bc11e80c50bf2) (w 0x14b434088050bee 0x134c1cd8a5d0a8a 0x297c60c88070562 0x2534497838d11ee)) (q (w 0x1a0628289f5102a 0x118c30f86b10be5 0x155c49685290ab6 0x27dc54d802b0ab2) (w 0x2ba465b834d019e 0x297c15886810ffe 0x134c60c88f7100e 0x27d452e838d0736))))) (q (q (q (q (w 0x14144a6892f102a 0x7bc53d4681891a 0x10241e2859f1006 0x1e3c19885290ab6) (w 0x10bc4b085590aae 0xac016808f0876 0x1bc02b89f71646 0x32dc4ce834d07de)) (q (w 0x2534497881513ea 0x258465f46b18a0a 0x29824bdcac90b36 0x254411981bb060a) (w 0x27b41f7806f145f 0x10ec297897b14da 0xd3c554842f0d62 0x2054497894d0a0a))) (q (q (w 0x1d5c5474a7b93ea 0x14bc4e2897b14da 0x10243588a7b1006 0x2584468833109b6) (w 0x10ec2178b1d07e2 0x27d41a78aa90912 0x25ee4a6892f102a 0x29ee2458a9f1911)) (q (w 0x17cc31e823d149d 0x167c5cb85a5149f 0x1ddc48b8a0e9537 0xbd454d8a6d151a) (w 0x27dc0a5805d0fe2 0x46c05f8b190fa2 0x137c23084671806 0x29ec40184d509ba)))) (q (q (q (w 0x24bc4a68331085e 0x298254dc9f5102a 0x2fc34089f701fa 0xf8424088d109b2) (w 0x24bc53d8a9b0736 0x20544fa8331085e 0x102c2078411129a 0x2fc4fb4a9b925e)) (q (w 0x144c3944aff89ae 0x15742918a2d122a 0xbd43e84513900e 0x245626a894c8e53) (w 0x2a6c497808d07d5 0xd3c04783e8972f 0x32de26e894c9913 0x7e45078ab90d85))) (q (q (w 0x245c3bb8a4a8d87 0x7bc2f982d70bf2 0x306c68dc59f0a5e 0xcc41e386c314da) (w 0x1f4417a84d508c2 0x31409d84850fe2 0x32dc08d80bf0292 0xf9c1f5834100de)) (q (w 0x26744a689f5087a 0x1b0e40a8a9b125e 0x32243618b9713ed 0x1b0e54d892f102a) (w 0x2e5e1a7808f07d9 0xcc44fd813b0301 0x27d41c683ed0682 0x205454d8b9713ee)))))) (q (q (q (q (q (w 0x24bc4a686c30736 0x1ccc1518b129913 0x2c4e2c08cad0c52 0x300c23084670fa2) (w 0xcc456389f109b2 0x27b452e852d071a 0xfb41a08c89069a 0x2a6c5cb89f7087a)) (q (w 0x205449786c30736 0x2aaa644c9f5129a 0x6943074d1d871a 0x155c29481cb0be6) (w 0x1da45154d1f8aa6 0x20144d58a2d1457 0x14b40dd85f7051a 0xc9c1bb8d1f13da))) (q (q (w 0x2fc0678a5d1a3a 0x306440382b10182 0xe342418a5f0902 0x122c07b8a6113ea) (w 0x27dc21e8c8907ca 0xe6c40a8a9b172e 0x3226497894d0d86 0x27da68ec5f71009)) (q (w 0x348640a80f701fa 0x15741be8c19100d 0x34845304d238ab6 0x349e5cb89f69a4b) (w 0x120424586811a49 0x24bc4a6839b102a 0x306428988048d03 0x2fc06284850bee)))) (q (q (q (w 0x1f42289c43d0b4e 0x137c6018a1905fa 0x144c56389f109b2 0x14b44fb8331087a) (w 0xd341a7834113da 0xdfc40a89f50666 0x24bc4a6839b071a 0x29b464488030b4e)) (q (w 0x347250cc6c314ba 0x3064060880711fe 0x10f4240848b091a 0x10ec5638b549a3b) (w 0x201c25288ff100a 0x14b468e8d2691ff 0x2a6c40a89f50a8a 0x25341cd838d06fe))) (q (q (w 0x1b0c52e8a6d125e 0x347650c8c891006 0x324c25a83771a3d 0x34840608cb90a52) (w 0x10f4659848b1832 0x20544fa8b9713ee 0x27b225ac94d125e 0x322450c84b51a3a)) (q (w 0x1b0c52e838d0736 0x12d64a6892f1536 0x1602361c4050e9d 0x120460c874f97de) (w 0x24bc1f389f5102a 0x20545918afe93db 0x136250cc94d125e 0x27b44688a190d02))))) (q (q (q (q (w 0x298415886c31006 0x12d43c7894d1a42 0x122c246854514da 0x23dc52f8c19100e) (w 0x1b0e4fa88150902 0xfbc468805709ad 0x2f724f6c39b07ce 0xe6c26a84dd08c2)) (q (w 0x12044a6892f0d86 0x234450c46c3902a 0x1b0c1c683e713da 0x20544fa84810916) (w 0x2a32361c94d125e 0xfaa4e9c40513a6 0x11f448a8a9f012e 0x1b0c1a784b513ea))) (q (q (w 0x137248ac92f102a 0x27dc48a8485017e 0x24bc361834f129a 0x2ffc3144915902a) (w 0x272c52585f9145a 0xbd4399872b0daa 0x286661386248e57 0x25f41f8851f14bd)) (q (w 0x29843be85bd01e6 0x15743ac8a4b1006 0x156c50c8807145a 0xccc23e872b0a8e) (w 0xd0460187d109be 0x27d44a68815125e 0xcc456289f1100a 0x52c1e18a9f0fe2)))) (q (q (q (w 0x25344fa8cb71532 0x1b0c1a085450a5a 0x279c48a8815125e 0x147e4a6892f122a) (w 0x15144018ab711fd 0x119c3e889f11626 0x13446018461158a 0xdfc2a2852d14da)) (q (w 0x27ec52f83e507c2 0x27d41a0838d0662 0x253428f839b13ee 0x24bc40a86c3069e) (w 0x200c60c85808e57 0x136405f8513090a 0x15142968a6d0e56 0xd041c683e10666))) (q (q (w 0x147c1cd89f713ea 0x2054361834f129a 0x311455b4513925e 0x286c2e1451f955e) (w 0x201c516855d0bbe 0x1cae20683e68d87 0x151c39989c5145d 0x136c03785bd0ab6)) (q (w 0xcc41c88a9907d6 0xd3c1a089f712c6 0x29b42a289f50666 0x10ec4f8842f087a) (w 0x24bc40a894d0a26 0x27dc3a789288e67 0xf9c1c6839b1946 0x24bc4a6881513ea))))))))) (q (q (q (q (q (q (q (q (w 0x24bc4fa87331492 0x144c217843d0a8a 0x18aa399c815129a 0x306461a474f8bf2) (w 0xac4bd47598662 0xbd427889d291ff 0x52c09f87f10fa2 0x123423d897b13ee)) (q (w 0xe341e184db0a3e 0x24bc4fa8759064a 0x10bc21e84b50f1e 0x200c40a894d0876) (w 0x24bc1c683e68eb3 0xdfc1f34915929a 0x170c3a5873d0e1a 0x12d43c78405125e))) (q (q (w 0xe6c4fb497b8b4e 0x25ec691802507ce 0x24541988c190912 0x151449789f50eb2) (w 0x1014361842f087a 0x29b42d384b50f1e 0x20144f887331006 0x106c40a894d0876)) (q (w 0x11e428f40258a26 0x169c36180250682 0x27c43998803080a 0x106c21d842f100a) (w 0x20544fa8a6d0a26 0x12d43c7894d125e 0xf1464340258a8a 0xd044fb8331096b)))) (q (q (q (w 0x166c40a89f5069e 0xcc2289ca5d125e 0x2b241e28a071542 0x166c2d1821f0a26) (w 0x10f421d842f0a5e 0x2534497881513ea 0x2344240451394ba 0x293a361c9231592)) (q (w 0x1fc429785a505ea 0x1740a585a30b3e 0x2fc19889f718f2 0x137c5918a7b0786) (w 0x1f4452e84dd0236 0x205436183411806 0x27d44a6892f1246 0x315c68d859a8e67))) (q (q (w 0x1fc423082f50662 0x2fc0a480c5090a 0x1f443998a9913ee 0x46c36183411806) (w 0x144c4918b2309ba 0x20544fa802514ba 0x962a2894d125e 0xa32289c5a50b8d)) (q (w 0x17e415185df143a 0x32e2399c6250c5a 0x14a460c8331177a 0xd344fa8a5d071a) (w 0x10ec49780250ffe 0x1d664a68815085e 0x23e42cf874b0a25 0x200c63282330a52))))) (q (q (q (q (w 0x120466d84888a27 0x1dc41588cd0922b 0x33c690861914c2 0x2ba44038a2d14be) (w 0x12343ac8c1911ee 0x15642ad81b1122a 0x27d440285290aa6 0x205401287ff069a)) (q (w 0x25341cd838d14ba 0x17e45154759925e 0x30414685f31356 0xac2ab89f70362) (w 0xcc449682b106ee 0x201c52f846114c2 0x23dc26c80cf1a42 0x232c57486811832))) (q (q (w 0xe341cd87590876 0x1ffc1a6894d13ea 0x1a0640a892f004a 0x23444fb843d09ad) (w 0x25344fa8915005a 0x20541a683ef133a 0x1ffc34086b1125e 0x10f44fb4759804a)) (q (w 0x156429486c311fe 0xd341f789f50eb2 0x1ffc3588a95125e 0x20544a68681004a) (w 0xf1c60184fc8eb3 0x1b0c2cf84db085e 0x27d456e85590a52 0x25343588a95133a)))) (q (q (q (w 0x1a041f7875900b2 0x943ff8815069a 0xdd428946c3925e 0x136c1e183311542) (w 0xfbc037899d07e2 0x1ac44fa8a95069a 0xfbc3ac8059129a 0x1ffc40a834d0d02)) (q (w 0x1b0c0d8892f004a 0x10bc4f68b648a27 0x1ffc1a687590a26 0x24bc40a89f5004a) (w 0x6c44874025929a 0x144e2a985590ab6 0x8ca012c5050049 0x87c51146818d4e))) (q (q (w 0x1ac63398aaa8d4f 0x652361c9af0625 0x116c62c47598182 0xdac40ac4dd09b6) (w 0x243e13a825c91ff 0xfb2497c5f70bde 0x25bc1f6494d9a0e 0x26be2d6863892f7)) (q (w 0x122c242836d06ad 0x27b621d85f693a7 0x10ec2f782750bed 0x27d61088a2693e3) (w 0x10ec4f8825d0bed 0x27ee6788c3093ef 0x72a50dc2ab0d85 0x28762a9855903ca)))))) (q (q (q (q (q (w 0x258c55383bf07d5 0x9145bb85269457 0x7e40fb80190162 0x8cc14682890a9a) (w 0x23e44d588db045e 0x7de0dd83130d96 0xb5a517c1f9045d 0x1164244469f8d3e)) (q (w 0x166a525c34f1552 0x1ac2527c5a318e2 0x156252ec4851546 0x23fc1f54a5f869a) (w 0xd1c19848ff87de 0x29b61a68a1c94c3 0x289a53dc3990b45 0x9254dc1bd036a))) (q (q (w 0x16942cf4a9f82e2 0x2abe0b980249557 0x7dc42d8a5d10ad 0xccc23c854d0636) (w 0x5cc1838a9f1406 0x6ec117818b11b6 0x9418986cb11f2 0x10ec217851e95ff)) (q (w 0x7dc42d885710ca 0x152c2a6855d0636 0x121424483330682 0x6ec117818b15fe) (w 0xc1c27f85450b82 0x1b2c46d88f902e6 0x153228fc0250626 0x199432383150636)))) (q (q (q (w 0x12405880190116 0x8cc14682890316 0x26ac46d81bb045e 0xf3c18986cb11f2) (w 0x940b2851f013e 0xfac55883ee8117 0x33b43da839b013f 0x1f043e28a5d087a)) (q (w 0xcc41a08bc48a3f 0x22da332c09f071a 0x10bc33247c593fe 0x2acc5b8466594ba) (w 0x1e7c4538405095e 0x5f43e2866510ae 0xa8c15582ad0a3e 0x9418381730116))) (q (q (w 0x1722045c4ff153e 0x1a54324451f946e 0x10f41cd880a8ccb 0x2abc52e8ced013e) (w 0x13fc04588451082 0x22e0128a9f0612 0x8ba3e2c75b0bc5 0x13fc3e04a37938a)) (q (w 0x1ba40c88be29563 0xe341cd85290662 0x10ec217843d0732 0x2ace6768a5d013e) (w 0x14f429f8c651155 0x2bfc0b98ab295ff 0x2ace0458025153e 0x2ba2589c4ff1081))))) (q (q (q (q (w 0x2a5c1f68aaf12de 0x2bfc5598a7f069a 0x25ec574408b8116 0x24b24b7c34d152e) (w 0x228a4bdc45908f2 0x7e44724ab389fe 0xe3c5588a810556 0x258c51583eb095e)) (q (w 0x33b40458ab30662 0x29fc0dd830714fa 0x122c1848b1312de 0x944d4897b1546) (w 0x28ae27f88a491cb 0x8f412285210bea 0x26ac46d82890a9a 0x1b2c18645f58376))) (q (q (w 0x129c2318a3d0bea 0x122c19988e50952 0x29f41848b1312f6 0x944b78a7f060e) (w 0xbc453e45f59352 0x229a472c025060e 0x28aa558c2ad09fe 0x18945588289048a)) (q (w 0x26ac46d854b0ab6 0x117447283110d96 0x941838a7d0862 0x156c35048e58376) (w 0xefc54085cb03f2 0xcc44b183eb071e 0x1224199834111ca 0x29fc0dd85f5090a)))) (q (q (q (w 0xc1c6768a7d12de 0x941848b131352 0x289a2fac08b1566 0x155a350c31b0a6a) (w 0x5cc2fa48e5869a 0x2a4c4d345f5804a 0x208c52e842f12f6 0x15042e588b0934f)) (q (w 0x122c52e83e10a7e 0x104411d85cc9353 0x6ac29f85411162 0x33b41f68a2b834e) (w 0xe3404f4a7d869e 0x1372411c9a71046 0x28ac04f49a79352 0x10f4411839b07d6))) (q (q (w 0x17d45578a7d134e 0x21fa045ca9f0116 0x258440a409f8a06 0x82c4c48c428beb) (w 0x173c0318a450432 0xbc41e383c9142a 0x27c5238c030662 0x29041848a4302e2)) (q (w 0xc1c281885309be 0xddc2444823804a 0x12224d3c5cb1786 0x2c224d4c37706de) (w 0x12245e28c19147a 0x214c26f83091486 0x169419283070a06 0x13742178823134e))))))) (q (q (q (q (q (q (w 0x5c42fa8a9509b6 0x22c523809f004a 0xa8c3168a84934f 0xd1c1b68a8303ee) (w 0x208c4d489a70666 0x136c54a83091486 0x5c42fa84dd085e 0x204c4338a47013e)) (q (w 0x94183850310a6 0x26ac14441f78116 0xdc18981b10d96 0x12243de83790556) (w 0xde619283491586 0x2f5447c8a2f1579 0x2a0c29786cb0376 0x285452289891862))) (q (q (w 0xde4601833105e2 0x221412281f714e6 0x290c183850310a6 0x137c54a8a410612) (w 0x17d426e842f09b6 0x291c04f802502e2 0xe5435e41f78116 0x15645de83530662)) (q (w 0x291c0d881bb1506 0x12bc3de4379813e 0xa8c54282ab0c52 0x14842fc83790512) (w 0x26ac50985e50bc6 0x1ef40bc87da86f3 0xc4c18882ab05de 0x9141bc86cb0bc7)))) (q (q (q (w 0x7dc2818853110a 0x106c1848a43060e 0x297421d8a41085e 0x291c0128171013e) (w 0x167455e41f78116 0x171c0f781f90b4a 0x1e6c177840505a6 0x940bc817d0fb6)) (q (w 0x169c55e43798a06 0x1af41ca85a50b36 0x156c1a983310b8a 0x2a0c2aa855917c6) (w 0xaac14481b10376 0x179429083790f7a 0x26ac48b8a13140a 0x9142f186cb0da2))) (q (q (w 0x290c183850310a6 0x2904217841b0612 0x5c404f8a5d0876 0x22c01281f7148e) (w 0x50c21e8a5c83ef 0x27c523802503ee 0x22e01281730116 0x22a04fc48d17b1)) (q (w 0x1562045c02502ea 0x186a0fbc02d005e 0xd1c35843798bf6 0x12222f1c48b090a) (w 0x26a419845f5868e 0x295c55585c68d63 0x1b440f78893140a 0x22c6188a3513f6))))) (q (q (q (q (w 0x22c4e784050a02 0x171a411c025060e 0xfac4c4c5a507e2 0x28144498a570b3e) (w 0x1a7436881ef03f2 0x22c43c82ef0622 0x269c1838854934f 0x1e74048817b0fba)) (q (w 0x22c43c80251046 0xc1c01248238a02 0x167c4c48b1c934f 0x7bc0fc889314ae) (w 0x1b4448b8a0505ae 0x25e417783110d96 0x4dc0a281430fba 0x273c4a488790236))) (q (q (w 0x22c0128501134e 0x21e452b88fe9313 0x1a8250ac08b1292 0x11c05a823f0b56) (w 0x16442c9801b0366 0x1cf411782d705a6 0xc4436588f9122e 0xdfc184883f05e2)) (q (w 0x205c4a4887911fe 0x262450a889303f2 0x273c447882300de 0x22c0128501134e) (w 0x208e22d8444847f 0x8fc04585011129 0x26263658310847f 0xbc412282d3122e)))) (q (q (q (w 0x29da44bc897134f 0xcc44bc8a2b868a 0x14842fb8ac70882 0x1cf41698593047a) (w 0x225c18886cb122e 0xe6c50a889303f2 0x223c47f837f071a 0x273c184883f02ea)) (q (w 0x8fc43c8171060e 0xbc4012808b1292 0x22c0128307139e 0x2dac1b783ec804b) (w 0x1404012408b881a 0x5c62b78554804b 0x318a0bac1b1045d 0x2a24312423f9402))) (q (q (w 0x223e182884090f3 0xd6244bc36f06b1 0x15e42e5494986da 0x6b46858626939f) (w 0x16fa50ac25d12ce 0xb240d181e70ba2 0xcc449583770c4e 0x16742d18541184a)) (q (w 0x32450a82df1a22 0x79e67c85f10bde 0x28562ce83bf0b45 0x321c50e847906a9) (w 0x6a41044a2f800e 0x28bc06482df04ba 0xc941e285b50afe 0x285416f825d034a)))))) (q (q (q (q (q (w 0xe5c1044a2f8192 0x6a43138a2f0b36 0x285416f825d12ce 0x17c42f780c903ce) (w 0x1ec044878e83cf 0x1fd403b879a945f 0xce41ee4a41945e 0x291635182349487)) (q (w 0x270a523c0891211 0x38423949c38376 0x200c08f87e494af 0x16dc2ce4a7390c2) (w 0x2784298880294ef 0x26ec14449e19096 0x170a4ddc84b13c2 0x278614486b7140a))) (q (q (w 0x21043ea84eb15b1 0x26ec4c689e193c2 0xfb42ac83f10362 0xe740ca81f706a2) (w 0x15141bf855b047a 0x1c1aa8a1c9377 0x4843f24a7d8746 0x26ec4f088a31006)) (q (w 0x26341bf855b047a 0x6c40fb83ed07e2 0xe740ca83510ab2 0xc1c170816314fa) (w 0x3264562843508be 0xa8c20d8ab70662 0x16942d18a1514ee 0x80c2ce8229044e)))) (q (q (q (w 0x18a4138881112ce 0x79c312853f03d6 0x26ee2f885ef0192 0x1ffc3fa8339164d) (w 0x23c24f0c7f71006 0x290404c8037019e 0x225253ec9a50546 0x28142e2884b1616)) (q (w 0xc4c36586d10cf2 0xa8c53e80a900de 0x6544f081cd134a 0x209c5d5839f060e) (w 0x17c42f780c912ce 0x26a20e6c5a506fe 0xdec1ba81cd15ea 0x26ec193857506de))) (q (q (w 0x168c2ce8229044a 0x80c53b855b142a 0x18a4138881112ce 0x79c312853f03d6) (w 0x7362f885ef0192 0x1f420f3c3f707b5 0xcac41346d195c6 0x2e442cd84db0b7e)) (q (w 0x18aa4b3c06100ba 0x18fa4d4c37306ea 0x278617889bb94f2 0x216c007800b101d) (w 0x3c3724a798022 0x1ff400887fd0016 0x17441e28a2294fb 0x1dac30e4a238b9a))))) (q (q (q (q (w 0xde1a880368ed7 0x155253fc52b0ab1 0x10144424a818a56 0x12943d74a8387f2) (w 0x12943e04a858fd2 0x275c1ed4a89914e 0x194439381ae953f 0xf661c283d8955f)) (q (w 0xe924e9c43f13a5 0x1c421d2c4dd0ce6 0x2ac626283331712 0x2ace27284f10fbd) (w 0x2dea55ec523108d 0x169c4004ac38bf2 0x121458c80fe95b3 0x2c9e10f8a7c9627))) (q (q (w 0x2d225bbc5b70b3d 0x2d26313862906ee 0x5e1b480170071 0x1b925bdc32b082d) (w 0x17125c4c08d011e 0xdac4fe4bc58aba 0x15f62be85550aa6 0x2f6611b823914f9)) (q (w 0x17325eec68d0c91 0x17c0a64bef8ade 0x309e0128ad497ff 0x1322621c57b1949) (w 0x10541984c45870a 0x31660a084d8882b 0x33f23a8c5a70ea1 0x32414886291832)))) (q (q (q (w 0x16541df81cd0be2 0x31c60fc858e98c7 0x9426f8b1f0fe9 0x17402c84db11fe) (w 0x110c1c9859f0412 0x68c150847b0186 0x11642bf8b490662 0x188c2f885f30a56)) (q (w 0xc143fe848d0c42 0x14ac55b46239006 0x137c5c74b498be2 0x322618287f105e2) (w 0x14c1e683f116e1 0x167c2bf81a30412 0x200c18287f11796 0x147c31d4b718ab6))) (q (q (w 0x1fd43fc84e507ee 0x200c5b8838f0726 0xc143f882f10ab6 0x18141988c890a3f) (w 0x1ff43118b490bf2 0x2d2627287f88c47 0x2dc61bb836d11e9 0x71412e800d149d)) (q (w 0x181c5868a7d1913 0x324e29585ef0bee 0x3242f589670dc9 0x106c012878a92cf) (w 0x14ac50a848d1926 0xe3c5e585b90fee 0x1e2e3fe8cfb0662 0x259e2f789670be1)))))))) (q (q (q (q (q (q (q (w 0x259c310878b0aa9 0x1ff467d8331182a 0xd441a683330a56 0x78453e478b8686) (w 0x3296295860712cf 0xe745e5852b0969 0x324372839d1726 0x1e2c65285f1167e)) (q (w 0x323225ac3510a56 0x8145e586e5071e 0xd443fe84b5043e 0x10e437244b58686) (w 0x168c50a839d0662 0xd4429587fd096a 0x15dc2aa44b58686 0x2f2c2dc8c9314fa))) (q (q (w 0x181c1988a15071e 0x1ff425a85ef0c0a 0x12d61a183510a56 0x131c248849918f5) (w 0x1c144c88471098a 0x1f4427586370eee 0x31c3fc898d02c6 0x1fdc3fd87f30882)) (q (w 0x321c372478b8836 0x183c13d878a98f7 0x110405e88270bf2 0xf2c1e28b5518f6) (w 0xe3c5e585a5078e 0x16143fe832b0752 0x2f640383cf0a56 0x1c2627284950e11)))) (q (q (q (w 0x1e2e3e882e902c5 0x10d43fc898d0e11 0x1552384c7f70836 0x2c3453e85731912) (w 0x2f2c2d18b93043e 0x287c30c48278a56 0x302c3e8855b0fa6 0xb740d1821d02c6)) (q (w 0xb763f8823d0412 0xb7453b8cbd14f9 0x1f4216ec39d092a 0x266c114822702c6) (w 0x302a3e9c5a50b7e 0x275410481a30b06 0x3143f882dd0fa6 0xe74372895904b2))) (q (q (w 0x2634413837f07c2 0x17e430484690ff2 0x2c9438485ef1246 0x201c05e8331158a) (w 0xd441a187f7096a 0xccc29587fd069a 0xb760308208817b 0x178c1d1832b16a9)) (q (w 0x68c605836f06aa 0x96406280c105ba 0x14ac3fe80090192 0x82225ac061017a) (w 0x1dec5aa47098346 0x1ff43bdc3a30656 0x263629580bd00c2 0x46c16981630e51))))) (q (q (q (q (w 0x86c5828b0f132e 0x11a43848a7d043a 0x2b1421a85ef0c12 0x26944c683930662) (w 0x12d437283530696 0x2f429587fd0fe2 0x12d611e806103de 0x1ff41c98ac70661)) (q (w 0xb941a5877b0a56 0x14ac3fe84b512b2 0x110a172c061017a 0x1b9225ac3550012) (w 0x12d2384c353087e 0x1b92394c3310726 0xc941a58b610882 0x17dc59287090e52))) (q (q (w 0x1ff42cb806105ca 0x1b92172c0bd0a56 0x1dee5f88441073e 0x2d524c6c9870465) (w 0xc9c1a3834b0ef6 0xb9450a80bd0ffa 0x178c1aa499b8a56 0x178e00480c50182)) (q (w 0x2cec0d18a770b05 0x178c3728353038e 0xe7c21a85ef0c12 0xcc4592859d017a) (w 0x1ff41728a151336 0x13ac3c545e38a56 0x242c3bb86370c72 0x10c42f785f908d2)))) (q (q (q (w 0x1c02a805f06aa 0x178c3fc83a30a12 0x16944cd8331158a 0x1ff4172859d142a) (w 0xb9605e87f50a56 0x10c42f78609104d 0x178e295832b164a 0x2acc17a83f71305)) (q (w 0x9ec13e81630fa2 0x160c60582510be2 0xf1c3fc8509034a 0x28bc532478b9006) (w 0x156c0f481ed0152 0x17c412e81c50aaa 0x200c3c5860f14fa 0x178c19885b5078a))) (q (q (w 0x81c02983550fe2 0x1c0068a5500ba 0x169405e87f50ffa 0x168c0f78bcb043e) (w 0x2d523c5c52b05ca 0x1ff41a987090bc6 0x2d522f1c2e50a56 0x2c2225ac52b096a)) (q (w 0x4643d882b109ca 0x9c413987f10fde 0x16940e3825304a2 0xcac2d18bcb043e) (w 0x12d42958b2519f6 0x178c1aa80290066 0x2f43fe87f90f16 0x71a25ac2e5100e)))))) (q (q (q (q (q (w 0xcac21a85ef0c12 0x124424c86d68f17 0x1c141c584710dde 0xfec2e1874b13ae) (w 0x7a420d80a90f1e 0xf14401858316aa 0xcc41d48bd50796 0x156c0fb80290f16)) (q (w 0x1fdc4d28b3b06aa 0x16143fd87f30ffa 0x201c05e87f50666 0x168c5e5821f0b4a) (w 0x12d425f852b05ca 0x2a5402e85e28053 0xb942d184b50052 0x174440140298a56))) (q (q (w 0x1e3c51783dd07f6 0x1a8c117438b8152 0xb942d181ef07f7 0x6c41a380bd134a) (w 0xa6295802917c6 0x2f2c2d1821f12cd 0xc941b6834b0ef6 0x181c30280bd0a56)) (q (w 0x15dc59342e58052 0x1ca459d8a151796 0x1ff438482e50662 0x181c30280bd0a56) (w 0xd464942e58052 0x87c53e85770aaa 0x1246014852b1796 0x155401a8b0d0411)))) (q (q (q (w 0xa42958a7d0aee 0xd412c86e48933 0x1bea25ac5551816 0x58c46787d1174e) (w 0xccc37280c50176 0x9722f1c23d0fea 0x12d42f180090a3e 0x68c10d82030fe2)) (q (w 0x1fe45b388030932 0xeec1de83bf0782 0x2854248837f0726 0x17e405e87fd0662) (w 0x17dc01486070c0a 0x68c25a43c18a56 0xdb42ba89670a56 0x181c17285f70782))) (q (q (w 0x732172c0290a56 0x14ac1e0c5f104a2 0x293c67d87288923 0x32412e82910c52) (w 0xa4629585ef0be2 0x124414882570399 0x1c2406486e50696 0x1ff417285ef0be2)) (q (w 0xa4601480bd0a56 0xe7c3fe8c630bdd 0xa44102859d0b46 0x18b2172c52b0052) (w 0xdb42ba8be30526 0x285417286050662 0x94459a8a7d040a 0x14ac01482910ffa))))) (q (q (q (q (w 0xdb42ba8c4a8527 0x9745868a150662 0x14ac3fe86050c0e 0xa4148800d000e) (w 0x14ac14981cd0526 0x261c11742938052 0x281c0ef81e30716 0x7bc10f805314fa)) (q (w 0x1dea0f1c1b10fea 0x168c50a8331068e 0xa4400380bd0ffa 0x14ac1498b250bee) (w 0xccc01281e285cb 0x1845e58a55017a 0x81453e85770aaa 0x17c4303829105ca))) (q (q (w 0x2f629580290526 0x16d41988a0103c1 0x15dc2aa81df017a 0x1841028bcb14fa) (w 0x17c4592860705ca 0x1ff401482910526 0x15c419840298a56 0xc945c940bd8b6a)) (q (w 0x181c0f1c0bd0b06 0x29f412885f1164a 0x1841028bcb143a 0x15640f287fd000e) (w 0xa4601488f50a56 0x822149cd110411 0x78a172c5f104a6 0x29f414982e50c12)))) (q (q (q (w 0x7943fe821f0b2e 0xa447a852b0ab2 0xc1410441e38522 0x186c51b87708717) (w 0x6c447a855b055a 0x1fbc40385f903de 0x6a414982e50716 0x14ac01485590522)) (q (w 0x15bc3118a1c8527 0x110c30780090aea 0xa4c0f1845d0bd6 0xb96295802911ea) (w 0x3241c5c7750dc9 0xe4c48a82e48923 0x183c2ba86210662 0x1ff424885f1164a))) (q (q (w 0x80c0f18bcb0522 0x15640f2829314fa 0x78e01488f50a56 0xe2c00482591439) (w 0x78c2fb42e58ab2 0xa4c53e820305ca 0x14ac2ac81e50522 0x28420f1c02911ea)) (q (w 0x29541ce80a91482 0x6c447a855b05ca 0x16942d180290ab2 0xa4629581e30b3a) (w 0x7fc15382af0cc9 0x8bc11982890092 0x17143ab89c50d76 0xa4416582570fde))))))) (q (q (q (q (q (q (w 0xdec30785f1047a 0x201c2c1832706ea 0x156c2c287fb0fd6 0x23d42ac81e50362) (w 0x6a440185a50052 0x16fc1148225041e 0x14ac0f1859d142a 0xcc430281cc8523)) (q (w 0x285401488f50aea 0xa4e3fe852b03c6 0x1fc4172805f0fa5 0x943fc829304ae) (w 0x2c942f7843508be 0x15d41988605158a 0x1ff42df81a90522 0x28542ce802911ea))) (q (q (w 0x14ac0f185a306fe 0xac406a851284af 0x9c08c87b1092a 0x1fbc2ac8a1d0062) (w 0x9cc2f784310fee 0x2c94304825104e2 0x2f44038a7d19f6 0x1ff412b856f14ee)) (q (w 0xa447a855903ca 0xa629581e30b3a 0xfaa0f1c29f0911 0x18b440342578732) (w 0x2dca138c48d092a 0x247c21242738556 0xdd42c142918a46 0x125424b87ce8527)))) (q (q (q (w 0xe2e25287be85cb 0x9d42f580c904c1 0xb941c5889888bf 0x12041b78b2885cb) (w 0x124624b87c88717 0x243a24cc0f30fed 0x12142f780c1053a 0x12d65928cf90862)) (q (w 0x8fa289c0291009 0x18b4511862708c6 0x22e192808a847f 0x189228fc57b1445) (w 0x150c197853f096e 0xcd45ce45978652 0x1fc22f1c537062a 0x20f2311c3050612))) (q (q (w 0x20f2377c84b07ee 0x11ec5ba47058112 0x5e0eb80168e13 0x2d320ebc0911711) (w 0x4440847298a16 0x1dd620689ce8ee3 0x331a3bdc50f14ad 0x142c5d9478b8a0e)) (q (w 0x1f4e2848ad08a17 0x30aa280c5011841 0x143c60947fd8652 0x209e2878b0a9023) (w 0x1a8244cc5051209 0x150405e46a1831e 0x243e4fc8b54817b 0x31da48fc319150d))))) (q (q (q (q (w 0x68c28f4967862e 0x178e19c85e28a3f 0x254a3a0c5090e81 0x14e45d24953864a) (w 0x260627f89809307 0x2a6a383c5070e0d 0x14dc417499b8312 0x269628789e4905f)) (q (w 0x31ba4e7c50317ad 0x1c04d49e589fe 0x2408240998132 0x141c664409b8206) (w 0x4162558c828207 0x2caa0f3c50303cd 0x140c58f45078a06 0x208628488209403))) (q (q (w 0x284602f84d1074d 0x17c242dc85b14f1 0x2ed250fcb250c1e 0x240a64a2f8056) (w 0x137c26c414d800e 0x23d42958b38946f 0x29962ae884a94af 0x23fa53cc5230a91)) (q (w 0xce42a54a878732 0x14fc2a085cc9537 0xccc1bf870695a3 0x2f8c2c1470787d6) (w 0xb742cd4b098aaa 0x2f6c2b542dd8b3a 0x9ee13d86269617 0x2c362ce8a150b7d)))) (q (q (q (w 0x22f645e855d1191 0x232645c855d1185 0x2c00780110e91 0xe743214b1f916e) (w 0xf2c5b54b27800e 0xdec01f43cb8b96 0x126624c87b09657 0x28a59cc4230bbd)) (q (w 0x440cb4937926e 0x2d3629e800b001e 0x18325aac0110321 0x17ec4274b7588ba) (w 0x2e7621d85ee9713 0x136a5d2c43b1631 0xe7c5af4ba78282 0x122c1b68a9c9767))) (q (q (w 0xdcc3164a9d890a 0x3cc3d84bb586ea 0x28de20d8a3697af 0x18ea3bcc7790d8d) (w 0x1b1a561c4c71586 0x1fd24bac51912ea 0xa44004bdb8672 0xb045a64029900a)) (q (w 0x18454a42c1857e 0x2c0c94bf180ba 0x2c35e4c138022 0x308643f8011001e) (w 0x30ae44081bb1079 0x252c625c11f0fbd 0x15bc6054c6382da 0x312e0968c4a98df)))))) (q (q (q (q (q (w 0x31de07080d10f7d 0x31ee41c81f91091 0x320e091812d0fa1 0x2152644c1210fad) (w 0x32363dc87f101a6 0x31dc3db80d3107d 0x6ec06887c698ef 0x4400586e89927)) (q (w 0x22fa455c8ab001e 0x2972652c84f0376 0xddc4654cb78876 0xdcc465436f86de) (w 0xe6c1c5437786d6 0x17cc2a780c1032a 0x119c5628ba51196 0x2a541b783311922))) (q (q (w 0x10ec26c8673196e 0x141c044890286df 0x32f6070828c9207 0x8cc117804913e9) (w 0x33263ac8484998f 0x8ba668c2bb19ed 0xaac1874cf183de 0x90e121828e9a0f)) (q (w 0x342e07480f10325 0x1c16282bf01fd 0x2244b64d1b801a 0x347e044816e9a3b) (w 0x1892690c07711e1 0x22e2691c5430a7e 0x8cc4a788490376 0x349e006825c9a4b)))) (q (q (q (w 0x1212694c2ad16e5 0x26542644d2b8182 0x4b403b816c932b 0x34be03b87f69a5b) (w 0x1b7a2d9c7470b65 0xbdc5b6474789da 0x34c601289be96db 0x1b8a699c04903fd)) (q (w 0x8ca69ac4ef09da 0x2bda699c22f1a66 0x13bc3a34af78942 0x17ec3008aae8e8f) (w 0x2abe1b286188c03 0x8bc118801b0381 0x344e68985169a6f 0x34e615782a70ca1))) (q (q (w 0x2e8a69dc0b7123d 0x1bc12b4ba38282 0x19243488d369a7b 0x34de20d85de8d23) (w 0x29aa69fc06f07d9 0x23c5064d418882 0x163e537858e941b 0x34126a1c4e50a35)) (q (w 0xfc458e4d458732 0x35261cd8cda9a8f 0xfaa6a5c3991639 0x10aa6a6c08d0736) (w 0x4a4320442b889a 0x35462b786269a9f 0x288a343c6870e89 0x26fa3a2cbef043e))))) (q (q (q (q (w 0xe3c2cf49bf8a0a 0xe4c2cf4d538b6a 0x2c942214d558b6a 0x276c5614d578bee) (w 0x10146a14ac39396 0x356606e86409a87 0x2b400c83630db1 0x18ec1da804308ae)) (q (w 0x5b40b585190a36 0x25f43bb815702aa 0x1b1448b86770cae 0xbd408f84f105aa) (w 0xa8c4df40438a0a 0x55612286c0815b 0xed62fc848d167d 0x15b2056c2f10159))) (q (q (w 0x115e2a4854d06c2 0x21542b6c0251761 0x8d40b3828e8cef 0x353e0928d4e8d8b) (w 0x18ea6acc0d71ab1 0x139431d426984d2 0x26ee0fc89ba9ab7 0x19326aec4d30b45)) (q (w 0x15aa6afc08300fa 0x8542e385c506ca 0x358e63b87f69ac3 0x2b0e272812d1585) (w 0x23fa6b2c2f11a61 0x359e2d18a5500ba 0x26c609689b11585 0x167a3dfc17f0f7d)))) (q (q (q (w 0x305a561c219044a 0x305e2e785d10b76 0x305c20ac4130829 0x28d60fc8a34982f) (w 0x25e26b4c1f905a5 0xdfc1f4497981ce 0x35b61b685569ad7 0x148c582873f0b25)) (q (w 0x194439d84569adf 0x151c1af86189ae3 0x313612c8c4c9ae7 0x1a7e0fc869f129d) (w 0x210211fc23f0b99 0x20cc1274d7595f2 0x20ce27288a6849f 0x35de323866f0269))) (q (q (w 0x10b409a86710e05 0xc6423b4703816e 0x2d41274d79862a 0xccc1f4424f831a) (w 0x35f615483129af7 0x25ca6bfc05302c5 0x16e42cf497380ee 0x360617e87da8b73)) (q (w 0x35da6c1c3391499 0x7326c2c07f010a 0x2fba6c3c5eb0bda 0x2b9a6c4c2270442) (w 0x362e19a849307ea 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(18,95),(20,1040418382992457758),(27,69823103782471361639809159),(33,30225580726323327115976733),(40,12175256455500821782571),(69,1085496166949920910),(76,113260302041231),(77,963870386419859607),(79,118207567044679),(86,12415623199),(94,8892398125847945208020),(129,12618090910408166268998),(130,9187568539678377894089),(166,837756402579759239),(170,4243174508307478405146),(184,1121528813870399654),(186,20268245034),(195,80273610948643),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(224,10847144912192706764806),(227,71637378225854510466957447),(229,100066833784966),(230,9187577560622870315190),(231,126455112851590),(232,126456052375686),(235,932325396946477086),(236,7302553858654636807934968194465862),(240,1121523315976634537),(241,972895730301067431),(243,1504264403250921486),(245,136905573990569),(251,127008760782983),(255,10994736881380184383498),(260,102266125508746),(261,128655344107691),(262,128654404575370),(287,75264524646614664354332844),(289,11437247068317056942099),(292,13651113095329265180691),(293,11289668611578937106450),(294,11289920813158069854226),(295,282270278373146871828672757766),(299,1058466322915647630),(302,837769598330101906),(303,1089971177462849682),(304,1089973376486105234),(308,1711418439962632243),(310,208928684867637),(311,63140763971218915807341201539184787522),(312,8560117999400060117022),(313,6308683801),(317,1121523863249158325),(328,4243233078744483151910),(329,1117024664621293736),(350,2434136757675242939008448914014232),(352,1121521114201645228),(366,1062978719843827884),(370,136353804386393),(390,21475319864),(401,14794739153262386675778),(413,16617114724944771795730637837180223498),(414,12027664488512367419398),(415,12027736546106405347334),(439,8966167083895043580058),(443,1094495120404390089),(444,1693419988063158328),(451,12175256455500821782538),(452,12175328513094859710474),(453,8597218685024632193230),(466,8634062630277010899082),(474,1121528813869506649),(476,8356652368420498398775396960296989),(480,9187577560622870315189),(485,1085496168627699853),(492,100949253964441708053258310),(509,6308577318),(522,1085492868750647441),(526,2028466291749516060052333485178886),(530,3473502),(532,916177787583101432530488442964),(533,12470512453119216607250),(534,12470512453668838203410),(537,972895731307430035),(555,891425031574052344718489354278),(559,134704335896755),(577,68916704763853643288092819),(579,972895731106103367),(584,1053925882802675799),(588,6752219982737719935000),(602,1094498968695120058),(604,136354006220952),(605,819754099772031030),(636,14832844956),(637,3023201),(640,193519885656144),(643,193521630543951),(645,1558295504352436253),(649,1058472916629209118),(655,1121528814071316649),(658,194620672491619),(659,194621209395299),(660,16242262243),(662,15705358563),(663,16242229475),(664,1288077325875011610),(680,124807925784691),(692,13282160193960348811304),(693,13282196222757367775272),(694,59),(702,1085494518957547689),(703,1080992019110232232),(704,614091105900292577526392905928),(705,1117024664621220008),(711,1914089222441812010),(715,136904567341208),(729,14905473674646081077292),(732,1058458625931321514),(734,8892384613399460028624),(735,131957301805228),(753,297137346941367964621597106216),(762,1040450275608436886),(768,299616854350871959857212489762),(769,13724918087124272185396),(774,134706416484532),(775,136355885252788),(785,12281397278),(799,3539038),(800,14351864145614343323654),(801,8486466158039661658246),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3023169),(811,3514655),(812,3547451),(813,32644465531862044113453116),(815,3252489),(817,3350797),(818,11031603344631304355874),(819,3514641),(820,3547409),(822,3449113),(824,3350811),(825,120410617782426),(826,3416349),(827,14362820694),(828,3383583),(832,508963937866530830),(833,3547423),(834,14499591230488700059682),(835,2271899778577775211286597128749090),(836,511804786775564539325184919369362681987138),(837,963869287847886934),(838,3187015),(839,990912324880752787),(840,6125540270295956658545212006924322),(842,3186987),(845,3350827),(846,4026875918),(847,481918149437112334),(848,29922832695026112912244742),(849,2482270),(851,130307833036971),(852,3186995),(853,14757656497436332810258),(855,3350835),(856,8597209677275420262550),(858,3468402261005659488278),(860,1292563883072208918),(861,3547447),(862,927821796849270862),(863,14315123807345938333762),(864,423371354281492506),(865,30790016876566),(866,767614100285683726121861111835),(867,1711434386572542012),(868,80273610948675),(871,66527433523256),(872,1441238752646594590),(874,3547457),(875,14647165200672710262850),(876,2028448957264014187361744988487686),(877,3318087),(878,3318091),(879,14942313105852063088706),(880,80273610948709),(881,15052993570294320398402),(882,711649014735487006),(884,1035908187906162790),(886,3187019),(887,1080977172481056822),(888,1089951383434608754),(890,3023183),(891,2744414),(892,3514703),(895,3187027),(897,282277532887434866873424109578),(898,927841582420582415),(899,4219253764885110406635521900691482),(900,119861331779735),(901,3514711),(902,1630365194696540234),(903,2842911),(905,3514715),(906,1080944184179867760),(911,1657386792527913033),(912,702641815480746012),(916,12765561280205473407007),(917,1085481323207401670),(918,3449191),(919,3481959),(921,5050894460773731803735194545209366),(923,62128715923535),(926,3383659),(927,3416427),(928,32342381650910976496230442),(930,75264524655624065786445995),(931,1824012830908153922),(932,1116972981198831736),(935,1121523865061097589),(936,508965588745044048),(937,10551960980964509982742),(940,98416425255046),(941,3416435),(942,3449203),(943,287236849347507371761057022026),(945,1058460275534053515),(947,1053922586415644778),(949,4464634535077707710520),(950,396364600662482975),(952,1026919683100868776),(953,1117010367814959162),(954,1121528814205788361),(956,544998783139414076),(957,12617969311018801094687),(960,6107562015),(961,6308978768),(962,63778922938460),(963,3440734),(964,11437373169657520209951),(965,12618090910408166268950),(966,1657386792460812367),(969,614091105900292577526392914120),(986,684627416971264024),(991,963856641651556376),(994,1878064824006098994),(1001,12765628834200219279389),(1014,837771247530205330),(1022,1121529364297220297),(1029,819735405792378934),(1031,837749804301860922),(1032,12618090908207934595091),(1034,8412701700842472407194),(1036,6308986960),(1038,981864992377716826),(1040,481935743771099215),(1041,1089992620221554834),(1043,1288077325875011598),(1045,1085489020191482032),(1047,2454431560583041301546289728946210),(1049,136354072559709),(1051,1414162721943052317),(1069,837768498281513018),(1084,108208048433055081740124230),(1095,119859317522486),(1099,1049465171377447046),(1100,3506207),(1109,1035926881885814886),(1118,9150675058121249792105),(1124,9150639029324163661929),(1125,1094495120471548102),(1126,1504246261309063238),(1127,1504264403250921542),(1128,125359158403281),(1129,113813010628689),(1130,113813011112078),(1131,1612398074985767010),(1132,166029074620433),(1133,3383655),(1134,2941249),(1135,2629919),(1136,1445707159513022486),(1137,74961887138102024681865258),(1138,1044962121573064870),(1139,2351164),(1140,1117024659184681049),(1141,1288079525166702614),(1142,770202407363797126),(1143,1058459725644046478),(1144,423369153378959374),(1145,3449209),(1146,1094503917638443206),(1147,1026940026482163865),(1148,3383599),(1149,1657386792527921231),(1150,193519952723999),(1151,8412701699742960402574),(1152,2892063),(1153,4169387549606168223766),(1154,3506270),(1155,51679127093270),(1156,51679127060494),(1157,3383390),(1158,544992735825428536),(1159,1117026313418997970),(1160,2891870),(1161,6308954192),(1162,972895730300936330),(1163,3383611),(1164,1080950781651853342),(1165,2028448957264014187371642338213922),(1166,544999332895195192),(1167,282280555275775397087943393298),(1168,4464634545523806421080),(1169,1058466873409683663),(1170,74962256293719262832951494),(1171,1094495670428688586),(1172,972895730972352647),(1173,1026940026280878283),(1174,8412692695292820635790),(1175,8966135548799832473746),(1176,544997684231782480),(1177,1026937277300465809),(1178,8412670174545636294795),(1179,1661872244105789448),(1180,166033168457770),(1181,508966136889819150),(1182,1080983767806247005),(1183,2482463),(1184,1080949679992578107),(1185,114363101986887),(1186,1585329197550338065),(1187,1040450275608043655),(1188,1035947225669755014),(1189,1288079525166702606),(1190,70730204160228680669446282),(1191,166033436925966),(1192,11142671176919859576846),(1193,8486488679886492393677),(1194,13577348635933522133049),(1195,1855549574514196560),(1196,1094477525801844870),(1197,282280554095039643588122443794),(1198,1396182408629731366),(1199,136355885252793),(1200,118211527385238),(1201,72846267160992591470190726),(1202,1364642366220353550),(1203,262473514573395310948597170186),(1204,32989308600346),(1205,4026843150),(1206,423359257774309390),(1207,8523422700980246069390),(1208,1121523864993988761),(1209,423371352402214929),(1210,4464630031478080340028),(1211,486440442171711517),(1212,64684283546847403920375894),(1213,8412692696942356586638),(1214,3514721),(1215,2892097),(1216,6107562043),(1217,279807395206457740615961870370),(1218,3481935),(1219,2744623),(1220,3375164),(1221,3121212),(1222,22481780750),(1223,707150362641645626),(1224,3383643),(1225,2892123),(1226,232760536037143348928926007322),(1227,3416379),(1228,2580767),(1229,255045873673483131460744527882),(1230,1040449725382910154),(1231,51683221241916),(1232,3481903),(1233,1396217593001721878),(1234,3247018808625449869326),(1235,63225878470698),(1236,1121530461661241528),(1237,3383607),(1238,2629943),(1239,1711431637256339501),(1240,1032536902406387905875705028639),(1241,3449175),(1242,2810143),(1243,28413003779752412666126362),(1244,3088727),(1245,481936841202163762),(1246,1121529363693240532),(1247,4026990623),(1248,770108),(1249,56631157514254),(1250,3547439),(1251,1117010367546597430),(1252,2892119),(1253,3416445),(1254,23689740302),(1255,193521630511183),(1256,986407080079573139),(1257,73450730012249808406995078),(1258,1094504467595583658),(1259,3383631),(1260,2892111),(1261,3416411),(1262,968388282987126926),(1263,2744607),(1264,51681006338090),(1265,7674777888648294695046),(1266,19109802627393729415829663466943692834),(1267,990912328639307915),(1268,8486484121853924925523),(1269,770077),(1270,1094498968963571890),(1271,8633787858466026315806),(1272,1094498968963571893),(1273,116560246309013),(1274,16616688737389691836617105506075492358),(1275,73450582456316567458594962),(1276,16309330130),(1277,62129588273211),(1278,132505111175335),(1279,16711983288),(1280,62128581705807),(1281,8855414550312466382990),(1282,3481969),(1283,131957301846188),(1284,131955691233424),(1285,114363101405199),(1286,1040445877024596103),(1287,1414189110826082330),(1288,1053963822531436699),(1289,3383667),(1290,129207784546474),(1291,1035947773277192231),(1292,9187568547375831818456),(1293,30239120105494),(1294,1040455772025569414),(1295,1117026313418735794),(1296,113812742193233),(1297,1085496168627437740),(1298,990912329109119178),(1299,2028404384168011861222355525255174),(1300,264949393987766173110248816646),(1301,1085481323139809415),(1302,1116979576859156510),(1303,118211594018951),(1304,1360145915297710094),(1305,1117021357562339383),(1306,7181131790),(1307,120406858768467),(1308,936862532081139847),(1309,1666398390298755122),(1310,136349642858551),(1311,1116994970223206443),(1312,113260302041103),(1313,100949106390486919353589774),(1314,51679865389070),(1315,51682348359702),(1316,1085492868750647503),(1317,968391031765778567),(1318,1612345298024710199),(1319,1058470170803519626),(1320,129207784136843),(1321,1058466322848465038),(1322,129207784038539),(1323,73450914556265487358607560),(1324,21475827767),(1325,202317723664401),(1326,8412701704141543784598),(1327,1040455773166624934),(1328,8523422700980582056135),(1329,13651108582383788974135),(1330,8855256877040266960950),(1331,986406529451647123),(1332,4243021385370190667798),(1333,990912328639144083),(1334,8523413693780991590534),(1335,3481963),(1336,11585073225236054728730),(1337,8855274911783164182555),(1338,1103514963975757970),(1339,1085496717980573866),(1340,13208386729564038815782),(1341,1058470171944542378),(1342,810742502202261534),(1343,1094503917571063974),(1344,1094503917638443174),(1345,131955220422673),(1346,1116978479696125980),(1347,8670996655768945770638),(1348,1117012564556595289),(1349,1058466323049865370),(1350,1711429987989159996),(1351,202317723689040),(1352,62129588387920),(1353,972895730905194646),(1354,1094495120404332698),(1355,1040449725315760270),(1356,114363102093451),(1357,13208337187767973437478),(1358,8412710711340798935190),(1359,15237433987234829778958),(1360,1085485721589465289),(1361,118211594494102),(1362,1288077324264357913),(1363,74962293209726508034818248),(1364,968389382498336903),(1365,129206173646957),(1366,1026942225236975816),(1367,13872496542762075299913),(1368,492728548786953075409384194062),(1369,14631010397),(1370,136903694032953),(1371,75264635363109006095352008),(1372,28521611278),(1373,1035911480870232088),(1374,8486321992267675230262),(1375,977398780709625990),(1376,1094495120471548054),(1377,129206173704365),(1378,133605831188693),(1379,1094498968963555482),(1380,1058466322915647686),(1381,819734300642762767),(1382,8154384215269987958920),(1383,1094498968359362743),(1384,16175112368),(1385,544998783139381304),(1386,6308986968),(1387,423388948615282714),(1388,1053929181807484958),(1389,6107578442),(1390,127007620407462),(1391,1099011915513651410),(1392,8634067138824709456076),(1393,21475295261),(1394,1121528813870252208),(1395,396364601333694486),(1396,1040449725517127830),(1397,190221619118106),(1398,3468402267056799105098),(1399,262466865186225991416331452422),(1400,1657391190910009385),(1401,396360752975921222),(1402,833265998702641303),(1403,1585333595596775497),(1404,745560),(1405,14831829080),(1406,423388396711567382),(1407,125908511481958),(1408,522469239996219452),(1409,63778922913880),(1410,3407966),(1411,6308954141),(1412,9150666051479267508390),(1413,2434149150677748454006948261855266),(1414,1080993118353195178),(1415,423370803921633306),(1416,423371354281426970),(1417,65289927304997658451706002),(1418,51682952544285),(1419,423369154989801494),(1420,118761685926023),(1421,9187577554574280941721),(1422,114363102478471),(1423,1116991675178483832),(1424,1121530462130856089),(1425,968389382498762887),(1426,133605831123122),(1427,8671005660219421343883),(1428,8486475169637500305608),(1429,1049431082355728518),(1430,8486466158589753508040),(1431,202317723697231),(1432,8634058125577939419334),(1433,3468402265407464554518),(1434,1121523315976364201),(1435,1121529913046130869),(1436,13651113095330339184727),(1437,8560329705974331457736),(1438,1040455772629557383),(1439,1121530463808970968),(1440,936862535235461255),(1441,11584965138294637936671),(1442,14563393628),(1443,8671005660219488985293),(1444,119857371389982),(1445,1121529911972389045),(1446,124806650757288),(1447,1058466873409683661),(1448,14831829072),(1449,109416789780668749611425866),(1450,68915413320611904489603206),(1451,175929981108249),(1452,4464634540575400067152),(1453,3468402260458789396497),(1454,1121530461929537689),(1455,986403780672577675),(1456,8707921672962785788108),(1457,1693481561117065304),(1458,1040450275608510671),(1459,1121528814205984976),(1460,21475287065),(1461,1085496168627699916),(1462,1842027227269890082),(1463,9187573055923462799573),(1464,1094503917571219657),(1465,770104),(1466,134706416476340),(1467,1085496716369961130),(1468,12507189738243388162054),(1469,959381633421082768),(1470,75264524655623515829674192),(1471,846817485871376203669716557846),(1472,1040449725516931207),(1473,63777983397948),(1474,279806791112572900514021892156),(1475,69293514628531661270652851772896010322),(1476,1116992770998689846),(1477,579425459663930110651060027592),(1478,14020043460559512240179),(1479,7785381948),(1480,1080993118353596618),(1481,8966198612941531087050),(1482,1080993118353457354),(1483,968388282986668167),(1484,118761685827607),(1485,91819019985034),(1486,1099011914909573335),(1487,2271899778577775247328590166507581),(1488,262474119589653374185372729350),(1489,8670960626971927077021),(1490,1094495120471548039),(1491,990912328102273181),(1492,2068998919981883390543564107759622),(1493,8855495625552529318092),(1494,1288114711418036255),(1495,118761685434451),(1496,770107),(1497,1058466323049701515),(1498,136903225057464),(1499,931039717331005828323848421448),(1500,8929206035155875692742),(1501,1085494518957547718),(1502,1085494518957662409),(1503,1121523315976626377),(1504,8966203116541158547657),(1505,132506990485703),(1506,1657391190910009447),(1507,14905419605058649391138),(1508,74962366992199753001500882),(1509,1094504467595583690),(1510,972895730301067417),(1511,12322848430735546228806),(1512,6937420966373282454330931436748870),(1513,990912328638914717),(1514,1085496717980950733),(1515,7932924197298468274200),(1516,8892141388778314014750),(1517,7600770183740147687454),(1518,12064621012759039246370),(1519,176477925245016),(1520,8966104026352293486731),(1521,127008761258150),(1522,423388948413767709),(1523,136355885252797),(1524,73450951463264434129682638),(1525,1040450275608019079),(1526,8929215044004330766538),(1527,1121528814205984944),(1528,1094495120404078731),(1529,12618523257621661278278),(1530,14020070482157679116345),(1531,8929264583050610270409),(1532,1085496168560591049),(1533,118761684885527),(1534,599233709292125307270466224332),(1535,7490215850328657715346),(1536,1414224295265525810),(1537,1026942225773822109),(1538,9187564043217454989372),(1539,3724368744495445259213762556098501381221564482),(1540,1247046469598402444110914919839952431605977935049799202810015844524104),(1541,1044962122311057576),(1542,1121530462130610327),(1543,1121523866068074712),(1544,1085496718383489169),(1545,8412526040113959207050),(1546,1085496717980852429),(1547,75264524628591469214933137),(1548,1121521666105204940),(1549,8670987640872774353051),(1550,1121523315976560841),(1551,1040450275608289415),(1552,927840490828922958),(1553,8560329705974532849870),(1554,1121521666105114777),(1555,753752),(1556,75264561580636860640370904),(1557,1035941176207327271),(1558,5801442614438789629812379194892302),(1559,1094495670428213395),(1560,2621499),(1561,1121528813870399704),(1562,9187568545176003158217),(1563,522480785271013458),(1564,1612416766616059942),(1565,108208048433055081739894822),(1566,1121529912375042229),(1567,1121523865061089449),(1568,97318256050320),(1569,1121528812326559913),(1570,104576031423286146071388186),(1571,129758144053347),(1572,1777755),(1573,981870484633411611),(1574,1094498968963309715),(1575,9187564043217454989371),(1576,1085496168560664777),(1577,12416606363),(1578,10551960978765486702617),(1579,130306826453197),(1580,990912328639144093),(1581,1121529911972421813),(1582,21475827765),(1583,9187573052624927908041),(1584,9187573055923731357912),(1585,86446239585475346231975950),(1586,1044962122311327951),(1587,8486479672687237652682),(1588,1058466323519676623),(1589,8929215044004330725581),(1590,8670996651920655474888),(1591,9187564043226314096808),(1592,1630362445917470779),(1593,932356186828841099),(1594,1103507267192979656),(1595,963870386016215063),(1596,1103511116020621519),(1597,1053944579600334891),(1598,194071386488912),(1599,8412701696994047139994),(1600,6937391252185562137352696987500616),(1601,711654509138894875),(1602,936862535503929483),(1603,1058470171206344843),(1604,6862891406993494630427),(1605,13208413748962376736809),(1606,7896044219949998620695),(1607,100066833784975),(1608,1026942225639629000),(1609,8486186851288941322263),(1610,1094493471136735379),(1611,1121529913046376658),(1612,1121529913046393045),(1613,1094495119531794579),(1614,1085496168627699915),(1615,9187564043225576104141),(1616,1058460275534569670),(1617,75264524655621865488376012),(1618,1117019163639873575),(1619,136354006221005),(1620,9187564043226314367183),(1621,1085496167017054313),(1622,7261699395936474623288240319029346),(1623,1044962121035997319),(1624,1089990971155439762),(1625,1040450275608486035),(1626,1044962120431968425),(1627,8966144560948835467414),(1628,74962256293719262833090758),(1629,1121523315305160857),(1630,11437373169657520111647),(1631,1067478470241165512),(1632,1067467474789310662),(1633,194071386456144),(1634,508963938806464529),(1635,50180385245267462592221979176201240582),(1636,7969961829223145488518),(1637,8966090515553747280019),(1638,8966104026902922125513),(1639,14352080331592878678034),(1640,544997684231733273),(1641,72846340947973834312122568),(1642,508963938806464592),(1643,104575551798932480008347677),(1644,614091710584585833374241325254),(1645,116009685147786),(1646,972895730904776839),(1647,2150183023526277184971203076702218),(1648,6308716573),(1649,1116992766971658265),(1650,9150404803113427607606),(1651,1094503917571096746),(1652,579421832554398342737652990090),(1653,1711427238203187229),(1654,8412683685340961161351),(1655,1116992769119141913),(1656,20268277798),(1657,123615100291544634567647238),(1658,122407096840658888262115334),(1659,544997684231733304),(1660,133605831155925),(1661,1094503917571219669),(1662,981904030141407378),(1663,1058460825156141226),(1664,188572150399007),(1665,262466865186225991416331493382),(1666,120960977551507),(1667,175925887426585),(1668,7637771781922016583734),(1669,968367938397724810),(1670,601709892008019875145216278732),(1671,601707171482019217629267410998),(1672,1121529913046163637),(1673,940940819793613608618845503568),(1674,62871780391747587306209334),(1675,1288079523287638030),(1676,8523422699330979070151),(1677,9187311814154826997899),(1678,423381798232514582),(1679,1288081175776321558),(1680,423369153378959377),(1681,16711983320),(1682,11142887389289425362958),(1683,837769598330101899),(1684,8120942647),(1685,972895731106341011),(1686,10551960998558575091729),(1687,963857187447382031),(1688,491576),(1689,11143175551487534530598),(1690,1837523629790265410),(1691,1666447868389384290),(1692,123617129618052973334986786),(1693,282280555275775397087943393307),(1694,1058466322915647503),(1695,114363102445583),(1696,1094495670428459155),(1697,1585329197550362641),(1698,1058466873409659027),(1699,113813010571345),(1700,8080624277619236724887),(1701,1058466322915647623),(1702,986402681496150155),(1703,117570471193471488694116358),(1704,1121530463808970936),(1705,1085496716705767594),(1706,1085496717511073962),(1707,8966135553199758000274),(1708,117570471175457090184601610),(1709,208914994651196),(1710,8670987648569959596187),(1711,14942159955973921456143),(1712,911232676665532739478851264552),(1713,7896026205551489368087),(1714,483384),(1715,71032804635591001771688075),(1716,1414189110893436978),(1717,936862535235256395),(1718,1044962121707233446),(1719,4243233078744483184682),(1720,487304290122605574901487157182466651111458),(1721,931039112868096016611281748041),(1722,119858981961782),(1723,1825580289944514897476308764278790),(1724,1540282755446235158),(1725,936862535503691847),(1726,21475287081),(1727,66497856824778177679360139),(1728,113260167282749),(1729,13208332681419566997559),(1730,14955417426364607916704153666395979791),(1731,9187573052623585460403),(1732,1121528813870096557),(1733,47834058006550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a2dcc2030b71 0xfdc3d44d8d80de 0x33d2541ca830f36 0x13945c14d8f8106) (w 0x15ec11c85d09707 0x1c143f74d918822 0x28f467187b68e0b 0x364e40d8d7699c7)) (q (w 0x11ac63b80d50f61 0x29de1018a769b2b 0x18a2609c00f1825 0x11bc2634d97858a) (w 0x384425446f8e26 0x31b6636859a9b33 0x1dc2577c3ad15dd 0x241a6cdc2370472))) (q (q (w 0x11be56a890508de 0x241c38584c108e5 0x1e526cec90515aa 0x141a6cfc7ad055a) (w 0x141a27dcb2f09f6 0x1e7a6d0c3f71986 0x11a44f94da389ca 0x369617e87e493e7)) (q (w 0x141c6d3c97f0625 0x21ac41088709b53 0xae45b64dab8632 0x11be096846e9b5b) (w 0x26360dd898d1485 0x36be29d85370c31 0x8c232fc65f0cc1 0x15bc3164661859e)))) (q (q (q (w 0x222c07088409b63 0x18ec1d98b9e9117 0x26b465e4b9f8c6e 0x36ce1af833e935b) (w 0x13226dac9ad0625 0x2c1440c89db0756 0x72401b4db789c6 0xde01d80ef011e)) (q (w 0x20e201dcb6d1a69 0x28fc4614db9825a 0x39633580e4947f 0x1ac10185b70455) (w 0x191c337813280d7 0x14842a64133816e 0x39e07386e48457 0x19ae16286070c51))) (q (q (w 0x2212337c1bb1535 0x222254dc8830b4e 0x2c7a6ddc83d055a 0x2d9a6dec4bb055a) (w 0x108c2f24dbf8b6a 0x21ac48d4dc1848a 0x288a48dc89b1036 0x19322e6c5cd044e)) (q (w 0xfa2097c12f0262 0x107c36c413180de 0x2d0e0fc8b429b87 0x12c46128a491b7d) (w 0x12c6161856f0c5a 0x7a46dfc2191825 0x371e0dd8a789b8b 0x34b63fa8d2d0f35))))) (q (q (q (q (w 0x355a6e4c1cb1611 0x47c5074dcb8ee2 0x373643287e9100e 0x373e43081f91181) (w 0x374642980890fe1 0x24ee0f785a51275 0x367624b80d31b39 0x372e0088b4d1b95)) (q (w 0x44007800b1039 0x374e19c88ba8023 0x37563de84a51111 0x375e3fa87371005) (w 0x2192008c89d0021 0x19a46164dd9894a 0x37643dc4c2d8d06 0x376e27887e89bb3))) (q (q (w 0x23a26eec4f10fb5 0x146428d8dd507ee 0x241c4d98b7e9bab 0x293a5bfc0d30f0e) (w 0x2bec5bf4ddf8732 0x17b45c84b7f892e 0x243a6f0c4db09ba 0x31e44af4de399f2)) (q (w 0x379663c860e92bf 0x2a166ec87531509 0x12226f3c0771b45 0xf0c27b4de99972) (w 0x1e7c09687969bd7 0x37b60b7816b00ee 0x65a6f7c32b0979 0x230a6f8c0f701fa)))) (q (q (q (w 0x4fc26b4dcd9b9a 0x214c696887a9be7 0x22d402187e89a5b 0x37d64328877106a) (w 0x3772462cad31189 0x37de28c851d07ee 0x37a61a68aff1bd1 0x2672639c39d18e5)) (q (w 0xa4c5b28bf71a92 0x2bfc6328cb9124a 0xa4e5848545069a 0x249611a804d02d9) (w 0x24925fbc5451bd1 0x241431f8657138a 0x2314463492580fa 0x24464888df6918b))) (q (q (w 0x2a7e38b83f9153d 0xd345b2845d1771 0x35261a684889973 0x2d526f4c2070b45) (w 0x21ea005c00f0016 0x5ac0448dd1025a 0xdb425e4b5582de 0x24b225ec4850916)) (q (w 0x11f455f4df7869a 0x1bc4964abf8066 0x1f5c09088569bf3 0x37f609d87489bf7) (w 0x296a6fac23d1be9 0xd40e74a5b8aba 0x1d4c47587de9bff 0x380e2d387849c03)))))) (q (q (q (q (q (w 0x38160e281e90aa9 0x8c2703c1930b45 0x125c44a496592ca 0x125c42a4e098f96) (w 0x17ec4904e0b8f72 0x5144fc8cb69c1b 0xef45084e0f8876 0x2cae0f68b2a9423)) (q (w 0x36521b7c53f06dd 0x14345214d958502 0xf6628483d88a1b 0x34723a9c5050ea5) (w 0x140c57b4a438a22 0x347627f8d4295ef 0x30d2035c23700d5 0x14dc58543298652))) (q (q (w 0x18060c786009617 0x26da343c5390d0d 0x21ac6c9450f8a1e 0x141628286b4936f) (w 0x3582281c5031205 0x6ac60b41998332 0x14462888a468d6b 0x32b211fcad1047d)) (q (w 0x13fc4d8490384ae 0x1ae180806a9363 0xca2284c5091889 0x14ec300432986e6) (w 0x1ad611b86b48c03 0x2dea27fc4ff1705 0x87c6094a47864e 0x2dee10c820c843f)))) (q (q (q (w 0x2e0e4ed875b170d 0x14362e486f50a19 0x2ffa37acbdb0ffd 0x17dc26c84d504b2) (w 0x2f6e6bc8868970f 0x1aaa42ac49510a9 0x2b4c45e46ab800a 0x1f5a45ec8c5121a)) (q (w 0xccc5cc48c5960e 0x2e66375833c921b 0xa4a5ffc9830b89 0x319452f8bf703ca) (w 0x1a7e044869e8527 0x243a5d7c48d175d 0x10ec5c38bf7958a 0x1a4c00081c0970f))) (q (q (w 0x60c6868512b6 0xf320e0c9511001 0x125458f406980d2 0x1bc52946858d16) (w 0x231c24a88948d17 0x254642a88648d27 0x218442e8e0d10c5 0x30d60c98b0c982f)) (q (w 0x3dc2f984630979 0x12f621f8c9504b2 0x1ed24e8c0f713a1 0x3116374871519a2) (w 0x1f2c3e38e0d0f99 0xb9445ec8bd0576 0x32b65d88856992b 0x4fc0c04cd195f2))))) (q (q (q (q (w 0x350e1728cd1028a 0x1ef26b0cbb110c1 0x136c1cd8dd716fe 0xb9456a873709be) (w 0x358466886770612 0xc146a182e5060a 0x110457d84d896ff 0xa840d281ce9a87)) (q (w 0x4ec488895f1bca 0x17dc2968d43017e 0x311412c84410be6 0xc146b08cd116fe) (w 0x35ea488c2e5192a 0x2ec46ec495f87e2 0x311245ec8bd16ff 0x12f426c84d500be))) (q (q (w 0x2b5466884df0876 0x2dfc1828911117a 0x2db44e044bd860a 0x22f62b18ad51a6a) (w 0x24461828bb1182d 0xbc4428880d1305 0x185c15c82b50b8a 0x1d2c36583131382)) (q (w 0x2dfe250849d1216 0x24445bf8c3110c1 0x2446182890b0d96 0xc3c60bc2f110c5) (w 0x2172622c6150bf6 0x1d2c5d88635178a 0x325648589c115aa 0x3252668c08d164d)))) (q (q (q (w 0x4fc63f4c95860a 0xc1464a8d609a87 0x5f60be8a82992b 0x2dfe1828b7f1929) (w 0x13fc36586150619 0x228c43082f11216 0x3cc242843b16fe 0x325424684950cee)) (q (w 0x12f625e83051222 0x39a488c0f312f1 0x137c59940e781d6 0x3ae26e84db0836) (w 0x1f1a3b1c08d0ec5 0x121433b497982fe 0x1ed2599c48d092a 0x1ec25bfc0bf1222))) (q (q (w 0x2a1606780f3150a 0x1ec46ec88eb1511 0x126264ac0cf01e6 0x1ea224cc0cf120e) (w 0x2ec44324d6182fe 0x364e25e8d79860a 0x131a6ebc2ed0ca1 0x24143898ad5175e)) (q (w 0x379648380cf175f 0x38360c6818f0bc9 0x22f2642c0611909 0x17ec56986190572) (w 0x2be245ec78711e6 0x384e33b8e11892a 0x1e0a64ac0fb1929 0xcbc195879307e2))))))) (q (q (q (q (q (q (w 0x2c3c4064783864e 0xc4a3c9c18b031a 0xe0c37189c11b5a 0xe0e48586cb15b6) (w 0x2164428880d10be 0x1fec3f583829c2b 0x2b6c5d78317025a 0x4b4400438389ca)) (q (w 0x38542728383175e 0x128464a8b330836 0xc2457c84a5093a 0xc1470989050cae) (w 0x2e7c30a83128707 0x1ddc36584e51032 0x384e250849d1216 0x170442c885115f2))) (q (q (w 0x384a70acd930b0a 0x2b6c18b83090ff6 0x2ccc5d7841b025a 0x17044828657192a) (w 0x12942728d930b0a 0x385457c84950cee 0x2b6a1c1c3050706 0x65450f4baf86fe)) (q (w 0x32b270ac1970342 0x1bc21c1c3050706 0x1ba40c386c9117a 0xcbc2c04e178dc2) (w 0x244c1f88445064e 0x2d5c319891c888b 0x242c3658ad50576 0x16045d887b88b03)))) (q (q (q (w 0x14fc358458181e6 0x1114217858116d6 0x364c1c1800d072a 0x1116182891307e2) (w 0x160651d818d1179 0x218a358cc3110b9 0x1ac42c08b579762 0x1b2c33b8471062a)) (q (w 0x1e1c3ae89050e16 0x386648587691b5e 0x111470c843d1c2d 0x137c26c84db0836) (w 0x11161c1830515aa 0x1ac419c8581110d 0x106c1cc8471062a 0x137c6d784d909b6))) (q (q (w 0x1b2c3b4870b0eba 0x242c482878715aa 0xe7c70b45818cee 0x2bec26c84db087a) (w 0xe0c18284450b02 0x148c5d8885e888b 0x31145ab86b10bbe 0x1e1c3ae890b0d96)) (q (w 0x1de41788dd88b03 0x136459984df01e6 0x19dc5ab85810836 0xe7c3da4887892a) (w 0x129459984dd01e6 0x123424a867713a2 0x1b2c62286368f6b 0x136c2d284df0eee))))) (q (q (q (q (w 0x203a57dc90b0b36 0xe7c57d4b579762 0x19dc4e8888716ae 0x14bc222848d092a) (w 0x1e6a222c383060a 0x27f40e7488782fe 0x19dc19c86b095f7 0x31165d888528d63)) (q (w 0x1ac4622839b16ad 0x2414365870b08e2 0xc1433b84951216 0x136c20d84410876) (w 0x31161c1844509b2 0x2a1429684f3121d 0x10ec24287b501f6 0x125425286570cee))) (q (q (w 0xc1456a8905091a 0x311426f8383088a 0x1ed652483e6888b 0x12945998c950ced) (w 0x22f44524a85892a 0x2be46d7886b113e 0x32b2452c90b0ed2 0x2a1406384470f06)) (q (w 0x1e4c4828657114a 0x111408d8d93060a 0xbf427887788f07 0x5240a587210de2) (w 0x2c1c3f146f18282 0x23141788b1103f2 0x1e4e08d813f0e43 0x1e4c5ab813b0e41)))) (q (q (q (w 0x1602390c6f10236 0x46c24c8b330836 0x12660a28495094a 0x203c37280ad0541) (w 0xc245bf81950322 0x129433b89d10932 0x1bc4390848d092a 0x2312056c4450f06)) (q (w 0x29445ab813b1762 0x64c6ae44998a5e 0x19dc5bf89d11666 0x12642468495094a) (w 0x2b4182838314a2 0xa82056c52f088a 0x1606151849995f6 0x1bc602f80570c85))) (q (q (w 0x1c8606280c70bed 0x19dc24a879316ad 0x1e0e2228383060a 0x2b3c0ca813f170d) (w 0x1e0c21d89ed0612 0x2b429683830e42 0xfc42c04783888a 0x2fca2c0c913123a)) (q (w 0x137c6ee84d50d62 0x18fc56a89b30daa 0x2c9c33b84950f0e 0x119c14e85f28d63) (w 0x10ec26a84fd153a 0x167c29e85b50d62 0x15c02e813f14a2 0x11141828e1500be)))))) (q (q (q (q (q (w 0xe0c05687831b26 0x2ccc2fc8580853b 0x2fc06381490be6 0x11146c9829d018a) (w 0x1fd2056c383015a 0x1fe45a488010a12 0xe0e2088762853b 0x370a222cac509ed)) (q (w 0x2b46bc4581884e 0x1e0e2088d4c8d63 0x1e4e1cc88151591 0x294c52783510a5d) (w 0x2aa2452c0070732 0x22f60048a4b088e 0xfb2462c2f11ad1 0x10fc2fb4a8580b6))) (q (q (w 0xe5426a4acf84b2 0xcac1df8bec95f7 0x14fc2a085ca9623 0xe540a584da96af) (w 0x24540cb8a5e872b 0x2b825bfc34d1966 0x78c2ab4afb95f6 0x2b841cf84d483c7)) (q (w 0x78e1ba81e295c3 0x15625c3c41b1475 0x2ec65f583530062 0x72a5f9cd951ac5) (w 0x155c1be89fd004e 0x2ab45c8437d8ae2 0x30d2556cac5121e 0xc1c33b4c35833e)))) (q (q (q (w 0x6440ce8b08988b 0x30d60cb8c34992b 0x20e2530ca611195 0x283e42487d5141e) (w 0x328a656c56f1845 0x77c28f4cb396ae 0x147e637856f0aaa 0xaac2aac2f114d1)) (q (w 0x3536458833094d3 0x2e826aec3c50b35 0xef41d04ba18636 0xbc01584888743) (w 0x1fd44108800805f 0x4b42634d638ff2 0x23ac3878d69804a 0x2a265448c269af3))) (q (q (w 0x24126caca471bd5 0x385e4be8dc3804a 0x212445c80891385 0x265270cc0251002) (w 0x48e012812305ea 0x23824cac17b0f2d 0x23860128d0701a2 0x386e192832709ed)) (q (w 0xfe403d8a9f0a35 0x181c59f4a9f804a 0x26fc4e58bf49c3b 0x26fe0128b0515aa) (w 0x291601281bb1489 0x2fa429583c70889 0x15ec2db8a7c888b 0x20aa5f4c5d10b9e))))) (q (q (q (q (w 0x14845fb482b8786 0x2df45b78dea97eb 0xf0c1e38aa697ef 0x30fe2bd8c3e9bd7) (w 0x1d425c2c0251709 0xfdc5008e030c26 0x6dc1464613804a 0x3043f642af855e)) (q (w 0x2ade6918ab68fdb 0x26c270fc97d0a0d 0x17ba4d8c67b132e 0x140a710c6250a9e) (w 0x2b644014e2381a2 0x2d460128b5095b3 0x2062712ce210901 0x12346134e27804a))) (q (q (w 0x21ec1fb88a29c53 0x38b61c2870c9c57 0x302a717c0251215 0x38c629e81a70a7e) (w 0x121449780c10bed 0x9435c816a9c67 0x1fd41fb88029c6b 0x195632a85c49c6f)) (q (w 0x338c1894e398626 0x38f601285189c77 0x2d4a4e0c0251381 0x380c410873f0bf2) (w 0x38ea5a9c385160a 0x38fe012863f0daa 0x1f025a9c02516a5 0x945824e418556)))) (q (q (q (w 0x18da722c9db1c87 0x6ec3ca4e479536 0xe1454f4e498f4a 0x2a7e429885f0f2e) (w 0x2df45444e4b860e 0x5ec6ca8e4b113a 0x13e42b684df02f2 0x2a266958b12913b)) (q (w 0x173a5fbcd2317ed 0x1a9e620882b0d4e 0xb9c031894712b1 0x2d5c2de85730d4e) (w 0x36540c28099153e 0x5841d0856d09be 0x227427c815f02b6 0xaec6d3851882bf))) (q (q (w 0x943dc88651bb2 0xc140bf8e3e8b7b 0x137c0af817f0b7a 0x57e27c8bf70ada) (w 0x229c1828d291081 0x15b45fb815f10ae 0x94351415f804a 0x137c5a2815e8b7b)) (q (w 0x1d4099415f804a 0xf6c2628509008e 0x146c38b89d71322 0x1d6012838507f2) (w 0x34ea099c02516b5 0x1fec6b1829d093a 0x8e442d429d900e 0x34a441e4509846e)))))))) (q (q (q (q (q (q (q (w 0xa72351c0251112 0xfd456a8b0513b6 0xa760128e2707e6 0x20841ef841b090d) (w 0x230a243c025070a 0x33c24388ad1c26 0x14446d5848d130a 0x940448ad5084a)) (q (w 0x122420d8ab08d4f 0x217a44ec025090a 0x1a8a4a3c8531042 0x243c20d8d630d4e) (w 0x251c18283070a5a 0x15b426f890f0836 0x57c2968ac50b82 0x137c0bd8a9e8d4f))) (q (q (w 0x2d6e01289c29563 0x20e459b85091055 0x2ac46e88a9f16b6 0x15b426f885d09ee) (w 0x57c2968ac509f2 0x2ac61838a9f8d4e 0x2914362801d049d 0x2b6c2c385890a9a)) (q (w 0x9bc1368b290836 0x1cb44d0848d06c6 0x20644e586cb0ca6 0x1e1c2128de515aa) (w 0x30ac4928b051216 0x220c44087f5107a 0x1626012887d10ce 0x2ca420d88211c31)))) (q (q (q (w 0x1b160128ad5091a 0x137c30885d50b12 0x13dc1d48e1b0ada 0x57c2968ac50d4e) (w 0x162654f83051562 0x1a9e01282730f81 0x5b406b80dd1aed 0x1fe404489250a22)) (q (w 0x241432b86a702f2 0x206c435814f0376 0x227c44786a7804a 0x57c2c4887b10ae) (w 0x18020afc4f90ada 0x1ddc716863715e2 0x1c444c88a0514de 0xe145c284c505f6))) (q (q (w 0x1e322c4c0250b4e 0x25f43a587771a26 0xfdc2d387430e7a 0x2fd47164601804a) (w 0x21942c4841b0c02 0x137c429885f10c2 0x4e40cb45898a8a 0x11ac288829c8c03)) (q (w 0x121c46047118baa 0x33c044898507ee 0x1c4414e84251032 0x137c23583070d46) (w 0x15b40af85890baa 0x9426f8b45004a 0x15b40af8589060a 0x121e1fb88c0853b))))) (q (q (q (q (w 0x25622c4ce1f0e85 0x38b2388c5f71632 0x214c42f88610b12 0x4e410682e68b13) (w 0x2d3465d8b13001a 0x1d0c0d18af48e87 0xc1c712862d0bd2 0x121424083050a9e)) (q (w 0x13e4290858918b6 0xa7426f856d02be 0x1ef45ef8b688e87 0x18023c6c025107a) (w 0xe142434601827a 0x121e01283df07ba 0x2244018ad909f5 0x146438b89d7090e))) (q (q (w 0x1e3407f848b0666 0x8c240cc025091a 0xccc5208487130e 0x72c01f8557159a) (w 0x7bc10682190346 0x2742f982e70c42 0x180440c800d04b6 0x137c182878d060e)) (q (w 0x14f460c84af091a 0x20047168802807f 0x1c5c341873d1a3e 0x3e43c685190e46) (w 0xd4c182848b019e 0x1d0c24684af007e 0xa7429085891c36 0x137c2b6815f09f2)))) (q (q (q (w 0x346c244403f804a 0x7ac314854f169a 0x388c3e4409d8c4a 0x1d0440088491182) (w 0x1234257878d0a33 0xc1c0f78201013a 0xc14300819705ce 0x6a4164409d8a42)) (q (w 0xb9c10681eb0c52 0x1c5f580f102b6 0x264438b8e3c83d7 0x836012811b098e) (w 0xb9c18381ef0a31 0x1234257878d041a 0x179c04e830503d6 0xfc20d843f0bda))) (q (q (w 0x13e414e85210b12 0x58426f856d02be 0x169c27d403f89f2 0x214c42f8861013b) (w 0x272c2fc8e4683d7 0x1714151874d0c52 0x2a6c607855b1c72 0x262c546420d910a)) (q (w 0x83626f820c89f7 0x4f409c8da10e29 0x10fc0c982e68a33 0x121a2c4c71112b2) (w 0x804031806f0dee 0xccc28c8589001e 0x303c50e81e10ab6 0x7ac1068d110792)))))) (q (q (q (q (q (w 0x2ec4012832d09be 0x58426f81eb060a 0x1f2c0688d1e82c3 0x7ae012884b1006) (w 0x13dc0b084df1c51 0x15b414e803f158a 0xfe0af83a109f2 0x21ec450809d1145)) (q (w 0xfe0af84df007e 0x220204ec4df128d 0x222454d8885178a 0x242c3a583070d8a) (w 0x106c04e84df060a 0xfc2968ac5121e 0x9470d856d02be 0x228c30988a6813b))) (q (q (w 0x137c04e887b1142 0x137c5a9409d82be 0x586430885310be 0x1d2c38f826f184d) (w 0x2204582890b1396 0x21f44338a9b110a 0xc1c3624201804a 0x18442ea84df0402)) (q (w 0x386c2b6809d02c2 0x14b456284f70752 0x584182815f007e 0x1fe204ec56d02be) (w 0x210418389c30112 0x215c43d8025060a 0xfc04e889f0ada 0x21647098ad4807f)))) (q (q (q (w 0x9443284df10a2 0x15b401f85850b82 0x21841fb8930813b 0xfc222885d013a) (w 0x942b6885310ca 0x116c2308b28813b 0x57c6f584f682bf 0x58601f84451c36)) (q (w 0xa240dd8c930ffd 0x943c38653162e 0x1edc6778ad48403 0x8060128ce30402) (w 0x231a106c02516e5 0x141c425429d9402 0xbdc13443a1907a 0x2c144e58201049e))) (q (q (w 0xab41064201804a 0x122419988e304d3 0x13c00a82011a16 0x13142638c35062e) (w 0x1754594841b087e 0x25f41d08b0513b6 0x80601281ef120a 0x1234134829d1111)) (q (w 0x167c29082070402 0xc1c26f83a1155a 0xef4012890512fa 0x15b40af84f7078e) (w 0xfc2228e1b013a 0xcbc27b416182c2 0xc140b04201865a 0x167a04ec09d0402))))) (q (q (q (q (w 0x6ec1de83c719e2 0x20e431f89c510ba 0x11140af84f70ada 0x5860128e1b007e) (w 0xa7601282a316e5 0x9414e8b450c51 0x167c2bd8c130c0e 0x80426f85cb0b72)) (q (w 0x13dc1de83c70786 0x22ec0dd884a865b 0x2ca42f38ab6865f 0x137c2cd8e290743) (w 0x146670f86a48793 0xf1c04e832d0791 0x57c27b8161077a 0x58601f8e1b088a))) (q (q (w 0x13dc60c8467156d 0x1262100c2011c36 0x2d2c61e80070e12 0xb0442d820904a2) (w 0x166c2cf8ac30af6 0xf1c1de882b0b96 0x15b40af84f70786 0x5842228e1b013a)) (q (w 0x146411842c1807e 0xc242d08dd103de 0x218442984df0742 0xcb42468a00865b) (w 0xef4429886109be 0x15b41608201078e 0xfc2228e1b013a 0x2760b0830502c2)))) (q (q (q (w 0x13e422286a7113d 0x21042b6887b007e 0x15b442b8305013a 0x943c3403f813a) (w 0x9435c8d1e813b 0x8060128ad682c3 0x172a099c3850265 0x943b542c18af6)) (q (w 0x5ae012816a865b 0x11c20b7c02502dd 0x9428e43a1804a 0x5b6012816c8793) (w 0x25120b4c02502d1 0x942644445804a 0x126601284c688e3 0x146a262c0250989))) (q (q (w 0x9428b44c7804a 0x11d601284748993 0x11ca23bc02508ed 0x942654473804a) (w 0x13de01289568997 0xf721edc02507b5 0x941ef43dd804a 0x13e6012890887bf)) (q (w 0x23c228bc02512d9 0x944f54519804a 0x1476012865a8a37 0x2b4a2c4c025133d) (w 0x9458b45a1804a 0x184e012891c8c03 0x109231fc0250c7d 0x943af4425804a))))))) (q (q (q (q (q (q (w 0x1a9e0128b0e8cb7 0x241a35cc02517a1 0x945e746c5804a 0x1c260128c4e8def) (w 0x3012388c02512ed 0x94603473d804a 0x1d0e0128c808e83 0x27823afc0251225)) (q (w 0x94583476b804a 0x1e360128cd68f0f 0xa423a8c0250ea1 0x9461b4291804a) (w 0x223e0128b589033 0x3382139c02504e5 0x945f248e3804a 0x2416012892091e3))) (q (q (w 0x1e12483c02518a9 0x946314785804a 0x1de601287789213 0x1b02485c0251989) (w 0x944dd46c1804a 0x24760128a909227 0xfea490c0251add 0x9423743fb804a)) (q (w 0x2496012898c88df 0x36da4a2c0251629 0x944b94947804a 0x25b60128d2092af) (w 0x30b24b9c0251ba9 0x946ce4977804a 0x5560128154930f 0x380a4b2c02512c9)))) (q (q (q (w 0x94696498b804a 0x267e0128e00931b 0x2d524ddc0251bd9 0x945ed49c3804a) (w 0x27ae0128b8293c3 0x25d2500c02519a9 0x940564975804a 0x2a360128b00815b)) (q (w 0x12f2548c0251b25 0x9439b44bd804a 0x24c601289308e6f 0x347a54fc02515f9) (w 0x940754aad804a 0x2ac60128aec81d7 0x1f4a012c0250d61 0x1c2c23a46b19c8a))) (q (q (w 0x31dc5f987ee8fa7 0x48e2758122959b 0x2b0e2db8ac30b9d 0x12624dac9b508ed) (w 0x322224cc67b13b6 0x1e72569c16b11d6 0x1e40b7479d9a5e 0x2b5e03b816e95ab)) (q (w 0x2dfa576c38d1339 0x102c0468af19832 0x2dfa205ca97133a 0x24341ee402f805e) (w 0x2bd648084c6921b 0x2cfc6d8827916e9 0x127c25186e295fb 0x2c164bf83c89603))))) (q (q (q (q (w 0x10ca583c08d07d9 0xedc2e3443381ee 0xff438b874b098e 0x2c5607e8cdc961f) (w 0x18b4314857918e9 0xf7604483dc962f 0x117a034c5bb00d1 0x16ee31482a1060a)) (q (w 0x2d161f984e3098d 0x4025a5c11f02d9 0xf225a9c007001a 0xfdc5aac6790e2e) (w 0x2dc36c4b59955a 0x754117444f889e 0x7c0ea89f496e7 0x8cc11880af009a))) (q (q (w 0x1a0c4e2816f02da 0x10f457449f584d6 0x27664ec84c69707 0x8965b3822515c9) (w 0x2fba582cb050625 0x76c5854b858b6e 0x2ec65b986909617 0x1b5418989f50621)) (q (w 0x370c4be84c893eb 0x1a0c31f44c9892a 0x2f3e4e58e42978b 0x1a9a2c1c1a50b05) (w 0xbf41884bd183f2 0xdcc1b68ac897b7 0x284e50985e497bf 0xe925f2c94d07dd)))) (q (q (q (w 0x1c5a5f9c1490186 0x108c1004a139426 0x5a64da816897eb 0x230a5fbc4230995) (w 0x1c3c2654c058a46 0xccc03789a48e1f 0x1bec341816c934b 0xcc45b38b468df7)) (q (w 0x21823bac7751492 0x26642984b47848a 0x30b6621862c980f 0x189261bc2a10615) (w 0xf6a1c5cb3f0716 0x15bc59d46fb8df6 0x313e03b816c9887 0x349442e8b5b1071))) (q (q (w 0x316e1de8b1c98ab 0x267e4cf8ad310ad 0x2b4e2cd83bb16c1 0x5aa631c4df098d) (w 0x154a63ac07d1ab2 0x109263bcb3b06d6 0xcdc2a34c81940a 0x8345028954866f)) (q (w 0x1c2c23b4547884a 0x2f3e5e7863892ab 0x32266e1865702d9 0x1f147214cc58112) (w 0x62c0c785928f8b 0x335e4c2842499ab 0x38f266ec4110b9d 0x237c0b54ce189ca)))))) (q (q (q (q (q (w 0x33be4fa863e91bf 0x36a22e8c5730ba1 0x9dc13d4cf18546 0x9ee06381a084ef) (w 0x1092689c54f0c49 0x169c5e74d1b94de 0x347e3978424979f 0x8343ee82ab0f7d)) (q (w 0x34623dfc83f0a36 0x24cc1f583ed071a 0x20fe20284c68fbb 0x1fdc3df879d19dd) (w 0x21a440b888d188a 0x192e133864a8f3b 0x34c23dfc2b10c25 0xfc43af4817855a))) (q (q (w 0x33be246875e988b 0x13625d1cc031745 0x4d22f5c5eb05c2 0xe4c5d34135816a) (w 0x34660b787ee974f 0x137456e84411735 0x119c4994b9b902a 0x50c06280970be6)) (q (w 0x2e6c2678a1d032e 0x34861f383ef1c62 0x53423382e10be5 0xb456e8c030662) (w 0x2e6c2678d21012a 0x38c41f383c307de 0x2e6e174896a899f 0x34860d885bd0465)))) (q (q (q (w 0x133c02b881515ba 0xfbc03783e71c62 0x113402586d8899f 0x251c3c687290166) (w 0x195c0b680190e26 0xd8c08f86c51b86 0xe1a08fce27184e 0x7d451346d98756)) (q (w 0x5b416b80490032 0x265c6e186570d8a 0x124c37141f59c86 0x10ec12f42d7891e) (w 0x13c47134729887a 0x1f4e3e98dc28f1b 0x10741d04a278672 0xffc20186be9a4b))) (q (q (w 0xfb41b68c908807 0x148c45d4c9187d6 0x164e68d85929a53 0x40c23a888b0ff1) (w 0x346e15688649117 0x34ae451812d10c1 0x20da353c2450d4d 0xdcc20c48379332)) (q (w 0xc6c2c688708833 0x16d43ba4999862e 0x34b62b688628eeb 0x2f144a54d2f860e) (w 0x358e1cc8d669a77 0x462347c0bf0d1d 0xe6446a403d807a 0xaac06885189acf))))) (q (q (q (q (w 0x244607789109adf 0x26620a8a490131 0x145a6c9c08907bd 0x26d44134d9580ee) (w 0x140c35e4d9d81c2 0x309c51b84728a07 0x33fa35ec09d1366 0x32042e44a378776)) (q (w 0x306461281009903 0x1d4428a898a99ff 0x111e22e84469b43 0x18a26d2cda50621) (w 0x364a658ccb1088e 0x1fe24efcaad13be 0x13fc43d4da989fe 0x1f4417e8da889ff))) (q (q (w 0x36ae04487fe9b53 0x14a26dbcb491c4d 0x375652f8a97073a 0x165e4ff82c30b2d) (w 0x4ca6f2c90102dd 0x13942374deb89ca 0x38061b28b0a9bdb 0xafe15f86071aa1)) (q (w 0x64a6f2c06f1bc9 0x1c3784e03818a 0xfbc1dd83ec8de3 0x20de41b87529c27) (w 0x2d060e78dff1681 0xb546b485db1ab5 0x19ec4cb89db1396 0x356e272894b025a)))) (q (q (q (w 0xd3421f80f70915 0xb0c612803c9ad3 0x37fe24a8e3c807b 0x87a70cc4950791) (w 0x3bc073421f8a82 0x2c461e38b1081cf 0x2b8257dc9e715f5 0x345f949e793ce)) (q (w 0x2fce5ab8aa695c3 0x270a50ccd231431 0xc9c0af49c382ca 0x113e18c844e82bf) (w 0x1602445c46b1115 0x184405645818632 0xf6077803c815b 0x1d225ec6110979))) (q (q (w 0x239c0b640758266 0x31d40b6413380ee 0x31d62578ba491cf 0x386e6bb8047104d) (w 0x33270fc97d139d 0xab43f740cd82b2 0x50c1a9819682b3 0x10ec7078cb70916)) (q (w 0x388e4998b969c1f 0x2452158c2b10659 0x7dc1a680071bee 0xfaa6fbca6d14be) (w 0x26ba65fc8d5197e 0x16c40a42f385e6 0x33fc58b49af80ae 0x1fb42f94b17801a))))))))) (q (q (q (q (q (q (q (q (w 0x125c27287c08fdb 0x388267fc3c9098e 0x26c44a54e218c0a 0x16fc5b049b185e2) (w 0x173c6e285ca9c4b 0x2b4e50a85b515a6 0x37163e080d11081 0x38a63dc82bb10c9)) (q (w 0x26063fc89810fe1 0x1fd443d812d10a5 0x228c4d888609c5b 0x349e69382089363) (w 0x24264848dfb02d9 0x37ee21f825b0bed 0x93a718c3f91c4d 0xa3c1468e3984ca))) (q (q (w 0x391e07981849c8b 0x20e2725c159100d 0xab44634d1b9a36 0x139c08f4e4d9096) (w 0x139e13488c6823f 0x1cdc4634e4f9096 0x394e52089649ca3 0x229c72ac2ad0619)) (q (w 0x39664d888029caf 0x22125aacb5502d9 0x1f5a72dc8030112 0x21ea72ec2f105fa) (w 0xce41d04e5f89ca 0x398e04681829cc3 0x208e26d882309b9 0x32fc0f7806f1489)))) (q (q (q (w 0xe3c195859b0b46 0x166c10f85a29ccb 0x350e1cd8d429ccf 0x1ffa6e9cdd31109) (w 0x334a734c84701c2 0x2f82669c46111a2 0x27241d04be1873e 0x39b61fb88609cd7)) (q (w 0x39be29581e11ccd 0x17da1e0c6070781 0x13643ac80bf032e 0x10ec58c839f090a) (w 0x33401e4e71924e 0xeb418b8740819b 0xf0473343ad919a 0xf241fa8d348e83))) (q (q (w 0xaec4034e739c7a 0x3ec5eb4e758f62 0x29245428aa097af 0x334c6144a858682) (w 0x17e45c74aa18ade 0x14362ae850c971f 0x215c0908c830fad 0x12640b541219896)) (q (w 0x312e0fc89688933 0x2102287cdd30a1d 0x21cc4fa4c839b72 0x1ec26dcc82d115e) (w 0x2dfa24dc8070936 0x24a44ce83ed00b6 0x374e728888896ff 0x274a01fca95007d))))) (q (q (q (q (w 0x17543fe49d38012 0x19cc60c838a8ffb 0x90e06d82428717 0xece1d583b30b19) (w 0x39460ed81d50a91 0x39de5f783c515c9 0x18a23bac32b0ee9 0x10d463485f318a6)) (q (w 0x103452488150c0a 0x24dc2e44c538732 0x12121b4c36706d2 0x2f8a49bc4310952) (w 0x14ac1a38b71122a 0x2c9467c8cc8922b 0x2f545694cc98862 0x217c291885c95a7))) (q (q (w 0x2af655e88489cf3 0xcc273dc1f91271 0x32225efcc6917be 0x10ec5174c898236) (w 0x39f60378d9c945f 0x5c45f781df18dd 0x166c49d85a298df 0x33ec5b883308b37)) (q (w 0x2dc624a875e9277 0x10d40a68c031245 0x235a0a6c327150e 0x1dc4fa48d78ab6) (w 0x39fe17e87e099f7 0x226c4598b391119 0x200a446c53b0a6a 0x22fa59cc7a900ee)))) (q (q (q (w 0x18a2448c8911c32 0x27ce08c817f13e6 0x3a062b68af910ad 0x12341828b1d071a) (w 0x293a741c48d188a 0x33ec31f4e85871e 0x214440687971d0f 0x366c2b688590fe2)) (q (w 0x368442f4e898b9e 0x3a04744856d10c2 0x156c1c683bf0776 0x320443043bb8bf2) (w 0x2c741f88a490ada 0x156c2f48e850776 0x944741862d0c52 0xa844ff80070612))) (q (q (w 0xcac18282c301de 0x12341828e808777 0x98463582750c52 0x3bc15080090776) (w 0x1e5a1ddc3050586 0x32042028c6b8ada 0x27cc26c806f1cb2 0xdec2bc80cd07da)) (q (w 0x1814198834506ea 0x16ec2ad827504c2 0xeec612862d0c52 0xa844ff83090012) (w 0x33618282c301de 0xf2130c3c318b5 0x119c19884fd02ba 0x3341308c250c52)))))) (q (q (q (q (q (w 0xcc201ec2c313fe 0x4645da862908d2 0x2d047098597184a 0x72401682c301de) (w 0xf401380350386 0x11d40698622804f 0x23c016c3ed0666 0x1d7c22283f10f2e)) (q (w 0x19dc43087b91c16 0x370c4be870b004e 0xb201ec56d060a 0x1d7c44c83f10e16) (w 0x32343f8816f00de 0xc1433b87b91c16 0x242c635402d804e 0x1b54618802c819b))) (q (q (w 0xc246e1863f0cae 0x4664a98cb2805b 0x6120aec02b1471 0x33b45cb84af012a) (w 0x2d5c0168b1501fa 0x70e1518da6805b 0x123460c89ff0792 0xb420483f1162a)) (q (w 0x1d7c2b68e0a84c3 0xfc41308305004e 0x3344d84027805a 0x117c03786270ab6) (w 0x10ec24682a11406 0x6c46f38232805b 0x18fc613802d138a 0xc14184843b1232)))) (q (q (q (w 0x123407e8aa9069e 0xb6013803d162a 0xcc46a684050f45 0x2c7401688bd071a) (w 0x12ac07e8a4b07e2 0x1d7c013803d162a 0x9c01e8b15091a 0x3f4676402d853a)) (q (w 0x27fa01ec03d011e 0x9c016803d053a 0xb607e8aa8804f 0xf61ce8c850b3d) (w 0x23e06180bf1515 0x15c3c9837303c5 0xe6454b834d133a 0x78e2a3875e819b))) (q (q (w 0x2c62130c3331cf9 0x10440ae42759bc6 0xae430b8bfe868b 0x1d444014373856a) (w 0xeee4fd880286f7 0x383c0a1814713ed 0x11fc497445f996e 0x18145304547943a)) (q (w 0x5dc339838b1832 0x10ec4fc843b08be 0x2c5a6817082ef 0x323c0188cec8717) (w 0xcc222fca5f14da 0x2b0c10445979c26 0x16ee2048d53071e 0x2ca230bc57b1859))))) (q (q (q (q (w 0x1e8e19384a70862 0x242e38b89d71199 0x165e1a68aff0b2d 0x165a4c9c9930989) (w 0x12024d8cb650862 0x1fb431549f39a26 0xcc471084808fdb 0x153c71949f99832)) (q (w 0x30424549fb8902 0x17be2f785f30a9e 0x12044fd854f1bf5 0x131a2f7c5ef0c42) (w 0x1c46a749fb9986 0x352a038c16f02d6 0x273441f49ff87e2 0x1976322865c939b))) (q (q (w 0x2012501cd631bbd 0xb2c69648059a5e 0x2136182884c9473 0x1f3451c886304e6) (w 0x13841fa86e28f9b 0x2d145808c270ebe 0x832431cdc312fa 0x129458242b7856e)) (q (w 0x47432044a58576 0x2134154864911ce 0x1f340bf87e705f2 0x27041358dc30cae) (w 0x27d4041807d041a 0x22cc41888750c7e 0x132a08ec9c1182e 0x1c4c09386c50166)))) (q (q (q (w 0x27641ed42f99b86 0x137426c837f09be 0x1c5c63184d48f9b 0x5b437d867906fe) (w 0x3a1a37dc7cd0236 0x1eac45988751062 0xdfc575411d823a 0x47608e88048f57)) (q (w 0x9fa3f3c3f70f19 0x15bc3a2427f858a 0x20165b688168e8b 0x32d2395c3430e55) (w 0x362418141e983d2 0x205e70d816a8607 0x2702418c5fb179d 0xc9c542484d85f6))) (q (q (w 0xf6666b83d890eb 0x2b523d7cbdb0f5d 0x343203cc079121a 0x472459c52b17aa) (w 0x138c35f48e794fe 0x306453044e389c2 0x472486c4f509e6 0x24ec73849d993da)) (q (w 0x1f2c06a884a93db 0x292e1998d6a9473 0x17742fbc5f70239 0x35b253fc41b0a42) (w 0x274c08e4a858aea 0x2b5607084f893a7 0x218457fc9411381 0x8043bb8b8c9603))))))) (q (q (q (q (q (q (w 0xe2a582ce2f0d82 0x214a5a0c2251c3a 0x2e366628b578ada 0x16325ffc3bb0fe1) (w 0x23244604c178c62 0x13a42d787849193 0x2f243048ade89d3 0xe6c6018df28c13)) (q (w 0x27564ea811c985b 0x18b262dc52b0781 0x10ec08e4c639872 0x946128811c8877) (w 0x472129c2530239 0x181c08e425584aa 0x17c62f8811c8c0f 0x4722f9c5f30239))) (q (q (w 0x1754306452b8a56 0x25664ac811c8c1b 0x472294c5d50a51 0x17b408e45e98bd2) (w 0x179e2f3811c8bdb 0x47212fc5d504bd 0x10d408e44318862 0x10e621c811c886b)) (q (w 0x472224c5d50891 0x10fc08e44418882 0x1816302811c887f 0x47212dc25b0239) (w 0x2a5408e425984b2 0x29d62ea8a74952b 0x26f2297c5d50a5d 0x2b1c08e49bd8baa)))) (q (q (q (w 0x243e487811c958f 0x2ee25e4cbc90239 0x2dbc08e4bb98baa 0x2f065e0811c96df) (w 0x47247ac8f50239 0x2c9408e4ac5958a 0x31ae64c811c964b 0x472614c5d51851)) (q (w 0x318408e4c5f98be 0x2f2e5e5811c98c3 0x2ff2465c8cb0239 0x17545f64bfd8baa) (w 0xca62ea832897db 0x47261ecc3d0239 0x336408e4c859936 0x326667c811c991f))) (q (q (w 0x47264dcccb0239 0x17540824cb5999a 0x30be617811c820b 0x4724fbc9f70239) (w 0x73408e49f193e2 0x2e4e5c9811c839b 0x472661cd110239 0x175450c4ccb9a1e)) (q (w 0x287e50f811c9433 0x47252bca570239 0x2e7408e4ba5974a 0x12d625a811c973b) (w 0x472497c92f0239 0xdbc08e4bf197e2 0xdde1bb811c86df 0x47265bccb70239))))) (q (q (q (q (w 0x355c08e4b37966e 0x3366673811c999b 0xa4a673cd410239 0x2b7c08e42938baa) (w 0x32e62ea8cb895bf 0x47267ccde10239 0x313408e4acf959e 0x2c462ea8b10989b)) (q (w 0x22f2686ce150239 0x175445248bd8baa 0x1c86390811c914b 0x472493c9270239) (w 0x361c08e4a6194c2 0x2bf62ea8afc9a1f 0x2dd2688cdcb0239 0x2a0408e4b758baa))) (q (q (w 0x133e267811c9503 0x4722f5c5eb0239 0x175465842bf857e 0x31d663a811c9963) (w 0x111a689c5d51ba9 0x35a408e44478baa 0x325e64b811c9a5b 0x472411c5d51045)) (q (w 0xfc08e4d2f9ce2 0x3506737811c807f 0x4721e0c3c10239 0x314c08e4be197c2) (w 0x35366fd811c98a7 0x4723a0c7410239 0x17545504915922a 0x24ee49d811c9543)))) (q (q (q (w 0x4720bbc1770239 0x175444649f993f2 0x151e2a3811c8bab 0x4723f6c7ed0239) (w 0x332408e488d9362 0x2b06560811c9363 0x47249bc9370239 0x1e8c08e427584ea)) (q (w 0x5360a6811c8f47 0x4722f7c5ef0239 0x22cc08e4a2f945e 0x2436486811c9167) (w 0x4724f6c9ed0239 0x19ac08e4b419682 0x1826304811c8cd7 0x24e208ecc5b0239))) (q (q (w 0x1ce40cd856b0426 0x17241db83670dbe 0x20d450289a10b8e 0x21822b5c8b510ee) (w 0x245784c5b9282 0xab43674af1801a 0x354e02e8d7e9993 0x163e21285230b1d)) (q (w 0x18e26abc495114d 0x14b459b4d698bb2 0x24642e342bf857e 0x157453c4d6b9006) (w 0x171c70085c494f3 0x28860378a209adb 0x217c42e8dc71071 0x361e1fb8af29aff)))))) (q (q (q (q (q (w 0x3686430873710a5 0x212a6e5c7371079 0x2f42534c7cb14d2 0x1e1c3ea4dd5848a) (w 0xc946f74de1891a 0x28965128bec9bc7 0x379e4278ce30b41 0x1e2c6f7c9b30139)) (q (w 0x379e2468de69be7 0x17ca6fdc04b17ed 0x1bc27c4e01847a 0x20244218e869c1f) (w 0x38563ca87ef1076 0x389a70dc4e51c4d 0x18541374e1d8c5e 0x389c3c28c270802))) (q (q (w 0xea30ace2f0eee 0x171c1b28e2183b6 0x83458785c50c2a 0x1856717874b1382) (w 0x1782719c495184d 0xab41874e598506 0x2eee5e18bba9cdf 0x131a738c07716b5)) (q (w 0xc4273ec6d312fa 0x30465b46558caa 0x1c864fb89d90e42 0x30644278ce30659) (w 0x2e742fc848d11ee 0x137c339852d108a 0x2a24fbc43b09b2 0xfe442587951b36)))) (q (q (q (w 0x131a6cdc84507ee 0x16c02a8d9b1216 0x202c1998371107a 0x27dc5d288cb196a) (w 0xcc426f837f06ee 0x2b1c26c8a950ce6 0x276412d89f10876 0x156422852d0e42)) (q (w 0x1c844ec85eb1739 0x2ecc02a4377908a 0x30645d28a611016 0x276412d843b0ce6) (w 0x60202ac8450e42 0x52c6658c75028e 0x10ec48780550282 0xddc56288450e42))) (q (q (w 0xfdc553884a80ab 0x165460c8af307e2 0xd4c41e852d0726 0x122c55483330692) (w 0xdfc02a843b108a 0x51e5d2848d124e 0x33c07c86c50fdd 0x10ec26c811b028e)) (q (w 0x172c6c3884a828f 0xe3441e83570a9e 0x118c495833118ae 0x17cc199836d091a) (w 0x2fc062848b1582 0xdfc02f81471016 0x10ec422892709b2 0x17e4700414780aa))))) (q (q (q (q (w 0xbd454682d50303 0x23c43ea43499072 0x51c24684df026e 0x13d41a487d486db) (w 0x1fbc0b580cf153a 0x1a0c21d811b06da 0x211471e87230cb2 0x20e40a384df091a)) (q (w 0x306447b8e3a8693 0x10ec1a4867306db 0x211471e87230daa 0xd260a384df091a) (w 0x1c8c36a83bd06d9 0x137c24688451c7a 0x1c140b6436d828e 0x1fbc1b6803f0236))) (q (q (w 0x1c8c3418349060e 0x51c26f848d1c7a 0x33c07a8d188693 0x13441cd8cb7032e) (w 0x38f4391868300aa 0x51c26f848d108a 0xdb6517806f0692 0x5b40cb81430fdd)) (q (w 0xdb454a811b1532 0x154648806f145e 0x38f4391868311a2 0x51c26f848d108a) (w 0x14143f741438692 0x202c68a814507e2 0x14b4545808f0236 0x137c02a843b16ca)))) (q (q (q (w 0x2b040678ba5028e 0x272c67543498286 0x167c3a985a50cf6 0x2fc441c87ef0faa) (w 0x202c5d9814517c2 0x51c26f84d1017e 0x50c56080cf174a 0x127c5cf436d8876)) (q (w 0x1ddc2638e3d0a0e 0x277c3f743778e2e 0xdfc1cf819701ea 0x2e9402a836d152a) (w 0x2b0406788cb0666 0xdb61a4883d0286 0x1fbc425817719c9 0x1a0c4be87530a0e))) (q (q (w 0x18ec546877f0efa 0x20f456080cf09be 0x300c3ea82f50692 0x232c02a852d068e) (w 0x5de0a388450286 0x10c3f78ce5184d 0x17e42f987ed047a 0x2024421883902ee)) (q (w 0x2b0426f843b1076 0xd1c60187d50a9e 0x50c46580550a5a 0x10e1b68147108a) (w 0x202c5af837f13bd 0x10c1838ae10fde 0xccc5d2843b06da 0x50c56080cf1196)))))))) (q (q (q (q (q (q (q (w 0x21e2021c349107a 0x2450e40558a42 0x350c682880a8287 0xc940a3cb1d108a) (w 0x5de1c68de109ea 0x13d41c68409028d 0x18620a3cde1064a 0x30644278b891956)) (q (w 0x274479848d108a 0x18bc69b8c588693 0xdfc490858d18f6 0x1d7439f834918ce) (w 0x309c04e8e4309be 0x37842468847157a 0x21140a38bdf1092 0xdb639c8bb68693))) (q (q (w 0xec427688f30d11 0x2e24613809d0ebe 0x210c2a2851f109e 0x14a4425848d1076) (w 0x118c622834888c7 0x2114425814717be 0x12346224147891a 0x2a941678bce8693)) (q (w 0x1c342c887ef0bae 0x4ec26b837f02f6 0x151450687431016 0x1c2c32b83490b4e) (w 0x1cfc5ef88491b86 0x1a3420287951c86 0xec427684010d7e 0x1e7441d88430ebe)))) (q (q (q (w 0x30b461287b71832 0xcc422c8c591072 0x309c26f8de1108a 0xe1a167c3cf091a) (w 0x2af42c7858d03fa 0x316441c82cf108e 0x12fc6f0833108b2 0x21145ef88490b4e)) (q (w 0x1bb4721873f09be 0xec427684010d7e 0xf3c246875f184e 0x16320fec83b1086) (w 0x211c55e858f00a2 0x212c37685a71092 0xd6c60e8cb30d7e 0x20f441d8843064e))) (q (q (w 0x51a028c5291092 0x20f45ef805103fa 0x1cfc3af83b10692 0x309c27688451c86) (w 0x1462468af91082 0x210c18882b70075 0x38bc365883b1012 0x1d7c613805107ea)) (q (w 0x211461287b7091a 0x107c22a881880a3 0xb3e1b2833683fb 0x109c41782f30495) (w 0x20642f0861904ca 0x1b7c5c485a10d5a 0x211c55e81fd059e 0xec441d88091086))))) (q (q (q (q (w 0x23cc246875f184e 0x272c04e875d0e5a 0x7f6424884f1c86 0x1ce45db803b1061) (w 0x18641b281db0dbe 0x210c2768b890b42 0xec4246883b1012 0x108c3a142cf909e)) (q (w 0x1d1c5c4836c85e7 0xcde427883b1086 0x21045ef82cf1091 0x20f4422854515f2) (w 0x23cc246875f184e 0x21021a4c051013a 0x23dc6f3436d9892 0x7f220fc051108a))) (q (q (w 0xfe441e834917be 0x1e7425c817f0f2a 0xdb46f08845083e 0x146028848d0ebe) (w 0x1c042148523059d 0x23cc30c83650646 0xea4421875f109e 0x13b404e875d1076)) (q (w 0x123457c8b89184e 0x7f60288ca708d6 0x21242928bd514c9 0x1c04214852103fa) (w 0xd943a383230e4a 0x13b4479875d0c32 0x309c04e875f1082 0x329c5c4846b15f2)))) (q (q (q (w 0x20ec421848d109e 0x372a0fec0510752 0x2be4420805102ee 0x5de246875f07e2) (w 0x14845ea84631579 0x123457c884100a2 0x211a167c1771096 0x184442484631812)) (q (w 0x2743ae872d03fa 0x1ce41678e430e7e 0xfd419187010e8e 0x21040bb8147107a) (w 0x13b4421875f15f2 0x1441d4848d184e 0x16d41e641fd9076 0x1e5403681fd0726))) (q (q (w 0x212c0a3883d07f2 0x210426f83f102ee 0x123457c8c270ebe 0x1e52028c0511bc2) (w 0xb1442d406d82fe 0x5de3ae809c828f 0x36820fec9c90791 0x25546e142cf9c16)) (q (w 0xd2621187c48647 0xdb64208e410519 0xf366218cad0ff9 0x186a20fc5a70b1d) (w 0x84c0ff44298aca 0x45e08b82c888ab 0x6ac0d380a70475 0x150429f85cb15a2)))))) (q (q (q (q (q (w 0x118e1f88e1a8593 0x22dc6de8b150979 0x123443f862b18ca 0x150c29e8c270a0e) (w 0x69c10682a30a7e 0x38bc38b81ab035a 0x388225cc2c91162 0x18d42e385c50802)) (q (w 0x2704436881f0a66 0x22c4717874b041a 0x12e625c82c98592 0x6b42468d230d09) (w 0x309c25c81ab034e 0x2ae421241a78592 0xaf20d6c06f0357 0x26841358233036a))) (q (q (w 0x109410689c10422 0x391c08081ad0212 0xa0403787ff015a 0x30c01587eb0ff6) (w 0x8440ea8bdc835b 0x8cc2498023067e 0x9ac23984770462 0x8344e089b31342)) (q (w 0x1fec20d809d084a 0x33c3fb85450fd6 0x32e4314402380de 0x201c0d380cd0532) (w 0x26741f88bd7094a 0x8c23d86e500b6 0x30c0d683cf0056 0x200c2ad8680819b)))) (q (q (q (w 0x297c6548c650362 0x754066852883ab 0xfc45eb84a5100e 0x8c372805b133a) (w 0xf3c06181ad0056 0xc144c040cd80de 0x26741f880cd0876 0x1b9402d81ad0046)) (q (w 0x8e061802b079e 0x1b9407380270935 0x18ac2ad837a819b 0xfc4208893308ba) (w 0x11dc2468333160e 0x200404e89b308e6 0x69c3fb841b19a2 0xcac58b8a08835b))) (q (q (w 0x29241dd41d5834e 0xfb40d383f103aa 0x2744d984770666 0x6b40118b271002) (w 0x33c05688070586 0x1fc407787f70836 0x11ca0d6c0e7060a 0x2d4c06681d59bde)) (q (w 0x30c20d80cf035a 0x12540ea41ad8fee 0x117459087f7100e 0x106c0678cfd0886) (w 0x26e430f41d58186 0x201c73a855b08e6 0x4040668027195e 0x30c20d80cf16a6))))) (q (q (q (q (w 0x8a066c1ad0fee 0x11dc19983ef03ae 0x7541cd809d1366 0x1fdc061841b019e) (w 0x344a066c0cd01ce 0x39e55b86290536 0x39d410641ad811a 0x6b401180e683ab)) (q (w 0x10c422e80f303aa 0x30c58a86e5064e 0x131a011c0cd08f6 0x391c06640e79326) (w 0x6b42088b06835b 0x11ec58a86e508fe 0x8e01180c3019a 0x69c43a89350f69))) (q (q (w 0x69c4998b0683ab 0xa6c48c8bfe8537 0x7541ce8801060a 0x11ec58a86e50046) (w 0xaf6066847f0186 0xb26046893307d1 0x1b9401182bd035a 0x33423d8b1508fe)) (q (w 0xfba011c1a70186 0x6b606780cd9c1e 0x1bc01180cf09f1 0xdee03b84f8857b) (w 0x1c3a15ec2bd07dd 0x1e5c4dd83bb825a 0x4c1cd83050f3e 0x126e20d837b06fe)))) (q (q (q (w 0x15146898add1119 0x2c5424d82bc894b 0x33c061802308f6 0xeee1dd88ea8937) (w 0xa7c65884a50049 0x30c1f689330862 0x23414c847b162a 0x69c15e839b0936)) (q (w 0x48609086c4804b 0x24cc14ccd3f09f1 0x203c1dd881d085e 0xdfc24d8025060a) (w 0x33c23d8b15057a 0x69c01180c30836 0x26cc1728472804b 0xc1414fc677013a))) (q (q (w 0x106c0678101004e 0x2c6a080c0250186 0x103c342845d0afe 0xfb423989330822) (w 0x3a1c03789b30026 0x67420d84f9013a 0x67c36481870dc2 0x37e20cfc1a70342)) (q (w 0x24440cf84f908b2 0x30c067810101de 0x4060d380250046 0xc14013841b053d) (w 0xcc20cfc559032e 0x384c2948add086a 0xac2ac8a5302ba 0x3bc0cf429f834e))))))) (q (q (q (q (q (q (w 0x33c0808559032e 0x3be66d80250186 0x5fc080cbc51375 0x2d4c06783050242) (w 0x8e011802501de 0xaf2012c1a70591 0x8e07780230736 0x19dc199841b0645)) (q (w 0x8c23f80cf060a 0x1e946e387a68047 0x303404d40ef8f2a 0x384c53a809b184a) (w 0x30c08380330056 0x2ce2090c1a70046 0x18520cfc16f123a 0x1fcc3f5880315b2))) (q (q (w 0x2f140cf42bd8ff6 0x1e9c73888b8833f 0x67e15e819f1092 0xcc404d81111769) (w 0x5747098121086a 0x30c083802b0066 0x67a04dc1a70046 0xfc421a8a49019e)) (q (w 0xac0198a5302ba 0x69c01180c3020e 0x148c60b88188243 0x390c38b873f1122) (w 0x106c09089c11c5e 0xfbc1bf815d07e2 0x30c083802b0066 0x11ca090c09b0046)))) (q (q (q (w 0x67e461849503fa 0x1e7420d80cf0242 0xfc4015803314a6 0x8c061810702ba) (w 0x148c38641218136 0x11cc349819f1122 0x390c38b870b0e7e 0x24cc21a8e2f1b86)) (q (w 0x33c04d81210822 0xfc4529879d0836 0xcc1f7837f02ba 0x8c06181070056) (w 0xcc018829f034e 0x26e01180c3020e 0x131a090cb3909f1 0x1dc38b819f9b46))) (q (q (w 0x5741f884f91c5e 0x30c083809b019e 0x2ebc1f741fd8046 0xfc41bf80e6853f) (w 0xac019815d07de 0x7f414f87f881cf 0x41c01580330836 0x7f6061809b0046)) (q (w 0x11ca14fcadb0ff1 0x2b6c45384951a02 0x39a164c79d019e 0x2adc164440f89ca) (w 0xdfc1d388e7053e 0x106c0ae83ef07e2 0xac0198031000e 0x117419583270892))))) (q (q (q (q (w 0x7f467e83450886 0x8c06181070136 0xf9c5d7881c8067 0x106c4998e23160e) (w 0xcc218847f0186 0x171c197409b834e 0x18fc3a589c50466 0x41e2cf85a51c5e)) (q (w 0x1fe43cf8a171b29 0xf9c1f8810682bb 0x34341ce81d500b2 0x2872083c06f0862) (w 0x30c08341d58a56 0xcc23f80f103aa 0x14646db41078046 0xf1419889a90546))) (q (q (w 0x29541f8859f0bce 0x25c4f188ed073a 0x41c0d3806f0862 0x3c404d847f019e) (w 0x292461a41078066 0x41c1f783ed073a 0x10c423f80c301e2 0x572083c1a70066)) (q (w 0x26c20d80cf081e 0x3fc23f803111ce 0xcc0618023020e 0x1fe45a480e68137) (w 0x1c5c27284c681cf 0x278c0b783f10cf2 0x37941f7410780ee 0x4c6d1839d098e)))) (q (q (q (w 0x4e4f1810707e2 0x4c40e839d0199 0xe7423183e68027 0x3c400987f90dca) (w 0x11fc06180cf030a 0xba428e40138066 0x168c17385a506fe 0x35e408d880f0b3a)) (q (w 0x1d6440e84e50932 0x3c468586e5032e 0xcc061841b019e 0x1aec50b836c819b) (w 0xfc406787810c7e 0x3fc0738013172e 0xcc0618023019a 0xfc43c041078836))) (q (q (w 0x1d2c70e85c282bb 0x5744518e2f1032 0x297c2ab85210ab6 0x26c20d80e7020e) (w 0x2e5c20883f119b6 0x8c06680ff0026 0x31cc019847f0186 0x4e019847f0026)) (q (w 0x1a0c502816f1ad5 0x169426387230e3a 0x16426d859f09be 0x294c037839900ae) (w 0x168a04dcac907e2 0x24cc04d8193032e 0xe64564802b0f6a 0x33c009842f14a6)))))) (q (q (q (q (w 0x69c019847f0186 0xac0b786e48027 0x26e06180cf00de 0x11fc6e1865707de) (w 0x156c39940cd8066 0x320429181bb100e 0x200c48c87ff14b6 0x39e3f788010f1e)) (q (w 0x156c40c874f0f59 0x1e9c077852314f2 0x6ec04e872d1ce2 0x57659c816e820f) (w 0x1aec0dd89a3020d 0xdec3d241078c7e 0x41c56584f883ab 0x39c083c15d03aa))) (q (q (w 0x38bc6e1874b0cae 0x334003802514da 0x8c20d80cf0f6a 0x14a4217847f08f6) (w 0x69c00980330876 0x106c0678106819b 0x297c6e1865708f6 0x14a4066839b19b6)) (q (w 0xcc21d80230026 0x39c524829881cf 0xcc217847f019e 0x26c1f640e7834e) (w 0x39c4998dc30cae 0x3341cd842f08fe 0x163204dc1a70066 0x27bc39f8a2b15b2)))) (q (q (q (w 0x1b943ff8e430056 0x336c52f809b1002 0xdfc1c6839b0662 0x10ec2178529019a) (w 0x69c00980330186 0x13141bf83ee8137 0x1fe423f841b1692 0xcc04d8dc30e26)) (q (w 0x3340378b5a819b 0x33601187ef0ffe 0x336c0178add0b2d 0x11fc23d8b7f0a8a) (w 0x9941688cce805f 0xa3414780b509c6 0x1c4c35d84cb098a 0x14846e1863f0b26))) (w 0xdfc1ad837518ca 0x129454b85970362 0x1fe43f987fb0836 0x73c4310a8a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073959),(7,1026919682631073931),(8,981883686357368922),(9,1058461924801626263),(11,1188999232510689289),(17,950373333110866071),(18,7822351843439678726283),(19,136903090692231),(20,1040418382992457758),(22,968389382498607239),(23,69823399137575663318524042),(25,963886332626845847),(27,8523328107792261324935),(29,30226576909058900492615714),(30,1062978718636040331),(31,8154429267762761384050),(33,986406528108871734),(40,119309226369078),(42,108208048433061136637419590),(52,72845898136035275971076235),(53,8892389092256384262289),(54,819741454112309264),(56,963203791195364248658964037649),(58,2170445636063934524398860685770769),(60,827030392408698227366784393233),(69,1085496166949920910),(71,1058466322848080019),(76,8892357580805303943311),(77,986404330763698327),(78,420),(79,118207567044679),(86,126456119214201),(94,8892398125847945208020),(102,8486452647237826830366),(114,118477903405421912725274630),(115,1416189026459503352492310274822598498266410526504722350102),(117,8080583716077814079510),(119,886435798775101740845624000528),(128,981886983012081686),(129,12618090910408166268998),(130,9187460451637516640371),(139,977382836180254888),(140,5050916749138848424991060429242575),(142,1121525515335147634),(143,30226503095057157787475997),(144,8855148803294062960662),(145,409868251980709917),(151,122407096840672632358789126),(152,936862535504150543),(153,32987429421073),(154,85232590958001442349342730),(161,1040455772025569427),(163,75262495293066586417733690),(166,39050697307853656492086834695792287858),(170,517946946456313882),(172,819742001720664094),(175,1035949424760234190),(176,2914837795464362057750),(180,26297162157915291007500302),(181,157232243359766),(182,157232243359758),(183,157232243326990),(184,1121528813870399654),(186,20268245034),(187,371),(190,1080977170938142801),(192,115456573587507),(195,80273610948643),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,111234457600773039487164461),(205,14905419600110310195234),(206,92918531571846),(207,1585386925266173968),(208,99515601338502),(211,229),(213,344078),(214,932356186828890143),(215,194621209362531),(224,11142887365098558701582),(225,2891961),(227,71637378225854510466957447),(229,100066833784966),(230,9187577556224219463794),(231,126455112851590),(232,126456052375686),(235,932325396946477086),(236,7302553858654636807934968194465862),(240,1121523315976634537),(241,8121098320),(243,1504264403250921486),(244,127006882013353),(245,86447051359343370377756751),(250,145657469730896578290034604044681771958290),(251,127008760782983),(255,10994736881380184383498),(256,50583642456090),(260,102266125508746),(261,128655344107691),(262,56),(271,130304208887976),(274,1121528813870252205),(277,1612413468081176614),(287,9187564043773251289260),(289,11437373171306787553299),(292,13651113095329265180691),(293,11289668611578937106450),(294,11289920813158069854226),(295,282270278373146871828672757766),(296,100617462112370),(297,102816485367922),(298,99517816004722),(299,1058466322915647630),(300,100617327632498),(301,102816350888050),(302,837769598330101906),(303,819754100241612915),(304,7342448203917374709791),(308,991287),(310,208928684867637),(311,63140763971218915807341201539184787522),(312,8560117999400060117022),(313,450585),(314,9150602992287317287026),(315,136904768463029),(317,950359037580492934),(319,75264635128894884081246356),(328,517972787932479526),(329,74962256293718162583183475),(332,936862535234347030),(333,954876933744763019),(334,185),(343,11437526317883373985814),(344,4464634533977927376921),(347,335897),(350,1080992564033503262),(351,9187564044872695849074),(352,1121528814205796521),(359,8855401038963023216698),(363,15052993573043837698114),(366,1062978719843827884),(370,136353804386393),(377,6937391256114866212516770131591240),(380,50032745373715),(385,9187564043223831101620),(390,21475319864),(401,47834259308566),(404,136903225057395),(406,544999332760977464),(407,1080990366620844071),(411,62478746290117686690466502209677361206),(413,16617114724944771795730637837180223498),(414,12027664488512367419398),(415,12027736546106405347334),(420,522480784801194034),(436,4169365025010558836750),(439,1049459124130234482),(441,7464226349788760080939464094326818),(443,8356639990833826405867060426457113),(444,1693419988063158328),(446,72846304000435343800713398),(449,1085496716705276043),(451,12175256455500821782538),(452,12175328513094859710474),(453,75264524642111064458494120),(458,990912328303599755),(464,1540279456911474758),(466,8634062630277010899082),(470,55497419007054343473973257905663180870),(473,1630361895557537869),(474,1121528813869506649),(476,8356652368420498398775396960296989),(477,3357676757270472679446),(480,1121525514999603314),(484,23623041104),(485,1085496168627699853),(486,75264524642109967228846195),(492,481935193277063238),(493,1504246261309063182),(494,1504246261309030431),(495,1504245711217672206),(509,344102),(513,14315123807346273828881),(517,616563963442885807079053992070),(522,1085492868750647441),(524,1080983221607956624),(526,2028466291749516060052333485178886),(527,517976086736068650),(530,424),(532,13872496542763081728041),(533,12470512453119216607250),(534,12470512453668838203410),(536,118211795902578),(537,972895731307700371),(538,120410819158130),(540,117112149532786),(541,120410953375858),(543,118211661160562),(544,120410684416114),(546,193521630511121),(547,1103501769634365555),(551,2028471242300489109506482273075206),(554,10994750418568285085706),(555,891425031574052344718489354278),(559,69823878815974173573562536),(561,1712219),(567,414381199336103967),(568,1558296054712582170),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(577,68916704763853643288092819),(579,100954161428869262558674958),(584,1053925882802675799),(588,3394610782210705539094),(600,616566986015761329823170355353),(602,1017931727581429874),(605,819754099772031030),(610,1558296054712647754),(611,23623073872),(612,66526628208720),(615,571995099381985655736910659698),(625,14315123812294747291714),(627,136355548889143),(628,63779258458189),(635,226507516420176),(636,2080555022),(637,62129588371516),(639,981897976249696316),(640,193519885656144),(641,510075427069897516045801086998),(642,414375148263784470),(643,193521630543951),(644,8892168412026620747834),(645,1558295504352436253),(646,36574175471421786637852686),(647,4868347819558284353864306998370330),(648,5301854230),(649,1058472916629209118),(651,20892801482766),(652,30788406132750),(653,29),(654,3984911101120263831612),(655,9187564044875917443254),(659,194621209395299),(660,15705333875),(661,129208120270962),(662,15705358563),(663,15436898419),(664,1288077325875011610),(675,4685796232327918672635962653196402),(680,124807925784691),(682,517946396499173398),(692,13282160193960348811304),(693,578521232267633675277685002300273474306088),(694,59),(702,1085494518957547689),(704,2332724718724998253256490438705158),(705,1117024664621220021),(708,6174736444),(711,517973337956999210),(713,58830449360938),(715,69823399137573463825432678),(717,8670987639217533353998),(720,66528171720760),(729,14905473674646081077292),(732,1058458625931436205),(733,8892389103253648261258),(734,303),(735,131957301805228),(742,1085496168627544240),(744,1085494517749383337),(746,1666451723256750181),(753,297137346941367964621597106216),(755,134705409843314),(756,134705409581170),(758,124808731189362),(759,616564568016476080483823935602),(760,134155586650226),(761,134154512908402),(762,1040450275608436886),(763,124258908258418),(768,30790016974870),(769,13724918087124272185396),(770,136905641074802),(771,136905640812658),(772,74962071826278524663537778),(774,134704402956403),(775,136355885252788),(777,66528238829624),(779,1121528812863619241),(785,12281397278),(799,432),(800,14351864145614343323654),(801,8486466158039661658246),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442301262406305528384630046738),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,62129655578684),(811,3514655),(812,3547451),(813,35063091961364546388115530),(814,9777071615334374522886),(815,2203913),(816,1360120626530181134),(817,3350797),(818,11031603344631304355874),(819,3514641),(820,3547409),(821,1121515066619011186),(822,3449113),(823,13208337187767973437495),(824,3350811),(825,120410617782426),(826,3416349),(827,14362820694),(828,3383583),(832,508963937866530830),(833,3547423),(835,277331515939561726010775109666),(837,1058466322848464911),(838,3187015),(839,120960977133715),(840,6125540270295956658545212006924322),(841,1117024663345430617),(842,3186987),(845,3350827),(846,4026875918),(847,3947959049133714825242),(848,29922832695026112912244742),(849,136353267761230),(851,517946396431958042),(852,3186995),(853,1338782651207984607975840436797446),(855,3350835),(856,481935193209561117),(858,1121528812594897041),(860,846853145309220565352855535686),(861,3547447),(862,986372986695770134),(863,14315123807345938333762),(864,32989308665882),(865,30790016876566),(866,2080587798),(867,1711434386572542012),(868,80273610948675),(871,66527433523256),(872,1441238752646594590),(874,3547457),(875,14647165200672710262850),(876,12175256457150223441930),(877,3318087),(878,3318091),(879,14942313105852063088706),(880,80273610948709),(881,15052993570294320398402),(882,711649014735487006),(884,1035908187906162790),(886,3187019),(887,1080977172481056822),(888,1035945575932190859),(890,8486430102296889712670),(891,1504253408134668358),(892,3514703),(893,8080619704192298377230),(895,3187027),(897,282277532887434866873424109578),(898,927841589400092687),(899,4219253764885110406635521900691482),(900,1121528813869301819),(901,3514711),(902,1630365194696540234),(904,59378997092381),(905,3514715),(906,1080944184179867760),(911,1657386792527913033),(912,68917110632761708053446770),(916,8080642294215360282803),(917,1085494517682487497),(918,3449191),(919,3481959),(921,5050894460773731803735194545209366),(923,7584022607),(926,1121528813869301820),(927,3416427),(928,9187537018878160076914),(930,9187564044875917033643),(931,1824012830908153922),(932,1116972981198831736),(935,1121523865061097589),(936,62129588469840),(940,98416425255046),(941,3416435),(942,3449203),(943,720976),(945,1058460275534078091),(947,1053922586415644778),(949,3959832618),(950,396364600662482975),(952,1026919683100868776),(953,1117010367814959162),(954,75264524660125465249964237),(956,66528171753532),(957,12617969311018801094687),(961,1085487920612253835),(962,7785513052),(963,720925),(964,11437373169657520209951),(965,12618090910408166268950),(966,655389),(969,71032804604059206840533146),(974,14362787926),(977,9187514494833447780466),(981,190229135450138),(983,175932330672152),(986,8892357580805170086086),(991,544999332492271641),(994,63779392602162),(998,8080619744874296107022),(1001,48384350666774),(1006,69823878784447326914224270),(1011,7583948829),(1022,1121528812863561843),(1026,15089981642828597755938),(1029,819735405792378934),(1031,837749804301860922),(1032,12618090908207934595091),(1034,8412701700842472407194),(1035,3189129079498663883898924197566310465832894470),(1036,63779392733266),(1038,981864992377716826),(1040,481935743771099215),(1041,8080637785666051260531),(1043,1288077325875011598),(1045,132505983885488),(1047,2454431560583041301546289728946210),(1049,136354072559709),(1051,265739867886166038),(1055,193521630543889),(1062,45),(1066,963872582959571002),(1069,837768498281513018),(1073,15052993574142812373017),(1091,927827845169397776),(1093,846816880043695580120248672326),(1095,544999333566283856),(1099,1049465171377447046),(1100,3506207),(1102,534855082268526168386226962446),(1106,71032472508611135775236211),(1109,1035926881885814886),(1113,4888642616122395485350566311870578),(1118,8043748803866770071667),(1122,172630506692658),(1124,9150666053128802877545),(1125,986407080079966322),(1126,1504246261309063238),(1127,1504264403250921542),(1128,125359158403281),(1129,113813010628689),(1130,113813011112078),(1131,1612416773058781282),(1132,166029074620433),(1133,3383655),(1134,2941249),(1135,176473696845846),(1136,270246216292581401),(1137,483357),(1138,1044962121573064870),(1139,1058472919313989746),(1140,1117024659184681049),(1143,1058459725644046478),(1145,3449209),(1146,1058473471284658290),(1147,1026940026482163865),(1148,3383599),(1149,1657386792527921231),(1150,193519952723999),(1151,8412701699742960402574),(1152,2892063),(1153,886437913989574825051809439842),(1154,544999334170386520),(1155,1288059732078313497),(1156,10552519497145680912398),(1158,616563963442912835274760495218),(1161,58827899101234),(1162,8671010164368401842290),(1163,3383611),(1164,1080950781651853342),(1165,539769061058762446553242501160),(1166,7584178256),(1167,282280555275775397087943393298),(1168,517972787932512298),(1169,1058466873409683663),(1170,3800421136337516027918),(1171,990912328974811250),(1172,972895730972352647),(1174,8412692695292820635790),(1175,8338874179505261527154),(1176,66528037625936),(1177,1026937277300465809),(1179,968391028141899890),(1180,166033168457770),(1181,8671010171516301705330),(1182,1080983767806247005),(1183,2482463),(1184,1080949679992578107),(1185,114363101986887),(1186,5906038813),(1187,6107537434),(1188,1035947225669755014),(1189,1288079525166702606),(1190,70730204160228680669446282),(1191,166033436925966),(1192,1117010367815032890),(1193,8486488679886492393677),(1195,32987429388305),(1196,842271545871089778),(1197,282280554095039643588122443794),(1198,1396182408629731366),(1199,932356183070220359),(1200,118211527385238),(1201,72846267160992591470190726),(1202,23091824771086),(1203,262473514573395310948597170186),(1204,32989308600346),(1205,4026843150),(1206,30788406132753),(1207,8523422700980246069390),(1208,1121523864993988761),(1209,12987624852554333225052),(1210,544998783005163580),(1211,130869503854033742759862286),(1212,1035914235689615384),(1213,8412692696942356586638),(1214,3514721),(1215,2892097),(1217,279807395206457740615961870370),(1218,3481935),(1219,50033617788953),(1220,3375164),(1221,63779258589276),(1222,86446239810705911780081742),(1223,707150362641645626),(1224,3383643),(1226,837756952401887248),(1227,3416379),(1228,199027308986435),(1229,255045873673483131460744527882),(1230,1040449725382910154),(1231,10552519497145680912406),(1232,3481903),(1234,7342448204467465871385),(1235,63225878470698),(1237,3383607),(1238,11843201539279130247199),(1239,8412701700842337722507),(1240,8338896712343852466290),(1241,3449175),(1242,1292580927314640918),(1243,539769060099315557196938428422),(1246,1121523865061326963),(1247,66526627987487),(1248,60),(1249,10552519508142810456086),(1250,3547439),(1251,1117010367546597430),(1253,3416445),(1254,508957337978019854),(1255,193521630511183),(1256,986407080079843475),(1257,8486470661086043594866),(1258,1062978720179241074),(1259,3383631),(1260,1017933926738837618),(1261,3416411),(1262,968388282987126926),(1263,355825057190371350),(1264,188030850195478),(1266,19109802627393729415829663466943692834),(1267,990912328639283339),(1268,8486484121853924925523),(1269,126034796857422979273547858),(1270,581901642342917683977958031474),(1271,8633787858466026315806),(1272,1017933926738862194),(1273,75264635322574959376261330),(1274,15975330764081374421006),(1276,616563963442885808728456102002),(1277,62129387044944),(1278,132505111175335),(1279,1058466322847948881),(1280,62129387012176),(1281,8670996659618042208442),(1282,3481969),(1283,131957301846188),(1285,114363101405199),(1286,1040445877024596103),(1287,94909310753744483003056154),(1288,128657693171867),(1289,1589833896957722674),(1290,129207784546474),(1291,1035947773277192231),(1292,1121523865396904051),(1293,30239120105494),(1294,1040455772025569414),(1295,1117016964482875506),(1296,113812741693455),(1297,1085496168627437740),(1298,8117553800061971415155),(1299,463919145969901590),(1300,264949393987766173110248816646),(1302,1116979576859156510),(1303,986406525491798130),(1304,1360145915297710094),(1305,1117021357562339383),(1306,7181131790),(1307,129206643695786),(1308,8855256894083166822423),(1309,1666398390298755122),(1310,136349642858551),(1311,1117021362931564587),(1312,113260302041103),(1313,43433259687958),(1314,56628540162062),(1315,117112015798416),(1316,1085492868750647503),(1317,936862531476611143),(1318,1612345298024710199),(1319,1058470170803519626),(1320,129207784136843),(1321,1058466322848465038),(1322,129207784038539),(1323,71032952232058840738758770),(1324,21475827767),(1326,8412701704141543784598),(1327,1040455773166624934),(1328,571997215002210520882378014834),(1329,13651108582383788974135),(1331,986406529451647123),(1332,72542264476330953554747414),(1333,990912328639144083),(1334,8523413693780991590534),(1335,3481963),(1336,11585073225236054728730),(1337,8855274911783164182555),(1339,1085496717980688557),(1341,1058470171944542378),(1342,810742502202261534),(1343,97863179329587),(1344,1058473471284396146),(1345,131955220938833),(1346,1121523315372531878),(1347,8670996655768945770638),(1348,65289927304997659861041304),(1349,1058466323049865370),(1351,202317723689040),(1352,1117024664419754118),(1353,972895730905194646),(1354,986406529451376754),(1355,1040449725315760270),(1357,1080992567254687822),(1358,8412710711340798935190),(1359,50031738740758),(1360,75264524642111067210186867),(1361,118211594494102),(1365,129206173646957),(1366,157235464626198),(1367,13872496542762075299913),(1368,414381199403401290),(1369,14631010397),(1370,136903694032953),(1371,9187577558973267247304),(1373,1035911480870232088),(1374,8634112154473641828406),(1375,119310837670039),(1376,986407080079573106),(1377,1085496716772851885),(1378,124259646742642),(1379,1017933926604423282),(1380,1058466322915647686),(1381,819734300642762767),(1382,963870386419859479),(1383,1017931725567844466),(1385,72846451628441024945823924),(1386,47832447049742),(1387,157232243326993),(1388,1080992564033462302),(1389,6107578442),(1391,1099007517198532722),(1393,21475295261),(1394,1121528813870252208),(1395,396364601333694486),(1396,1040449725517127830),(1397,190221619118106),(1398,8523382168583667310797),(1399,262471398731836522570574807046),(1400,75264155693711646371971219),(1402,19260997712),(1403,193522167308361),(1404,745560),(1405,1053963273782313099),(1406,9187564043225643245683),(1407,131951865233467),(1408,131953878859888),(1409,63778922913880),(1410,4243165518150721036314),(1411,936862535235281035),(1412,9150666051479267508390),(1413,297137347494716231541116469282),(1414,1080993118353195178),(1415,27649777741),(1416,1067473522573025395),(1417,65289927304997658451706002),(1418,972895730905047175),(1420,118761685926023),(1422,114363102478471),(1423,1116991675178483832),(1425,968389382498762887),(1426,124259109585010),(1427,8671005660219421343883),(1428,8486475169637500305608),(1429,128103306305670),(1430,8486466158589753508040),(1431,202317723697231),(1432,8634058125577939419334),(1433,945858186396508249),(1434,1121523315976364201),(1435,1121520564311597170),(1436,1080950781652107279),(1437,8560329705974331457736),(1438,1040455772629557383),(1439,1121530463808970968),(1440,616566985868173859837609050226),(1441,11585037213481465954335),(1442,193520154042445),(1443,8855274888140710928435),(1444,119857371389982),(1445,1288061931101593614),(1446,124806650757288),(1447,1058466873409683661),(1448,1810512),(1450,396360749754302478),(1451,13825949774),(1452,508955141706342422),(1453,6912663566),(1454,1121530461929537689),(1455,986403780672577675),(1456,8707921672962785788108),(1457,1693481561117065304),(1458,1040450275608510671),(1459,1121528814205984976),(1460,21475287065),(1461,1085496168627699916),(1462,1842027227269890082),(1463,9187564043225643262066),(1464,8120885328),(1465,166030081343529),(1466,134704335847539),(1467,1085496716369961130),(1468,12507189738243388162054),(1469,128654740119690),(1470,75264524655623515829674192),(1471,8523368657784785199302),(1472,1040449725516931207),(1473,8523382168583599734931),(1474,9187564045425672847533),(1475,1666447868724928562),(1476,1116992770998689846),(1477,579425459663930110651060027592),(1478,113262180163610),(1479,16442425404),(1480,1080993118353596618),(1481,8855495628300301713522),(1482,1080993118353457354),(1483,968388282986668167),(1484,15052930516600733884422),(1485,12683886606),(1486,1099002568590942322),(1487,63140682836628136580608174587552268354),(1488,32040297801453765893636102),(1489,71032804604059206840443037),(1490,986407080079450226),(1491,8670960626971792859293),(1492,2068998919981883390543564107759622),(1493,8855495625552529318092),(1494,1288114711418036255),(1496,6125540270296067348021251699720226),(1497,1058466323049701515),(1499,931039717331005828323848421448),(1500,8043753311868605218931),(1501,1085497268072366281),(1502,1085494518957662409),(1503,1121523315976626377),(1504,8892389116448459006066),(1505,132506990485703),(1506,287),(1507,14905419605058649391138),(1508,74962071826278524797993074),(1509,1062978720179503218),(1510,972895730301067417),(1512,58827831918618),(1513,990912328638914717),(1514,1085496717980950733),(1516,8892141388778314014750),(1517,2621469),(1519,8670996655769617293516),(1521,127008761258150),(1522,8634058125027579117706),(1523,136355885252797),(1524,616566986015657720641381187614),(1525,1040450275608019079),(1526,8117553798412569755763),(1527,1121528814205984944),(1528,986406527370879090),(1529,9150670557827942711496),(1530,517964540790104090),(1531,12765664862997775466522),(1532,1085496168560591049),(1533,118761684885527),(1534,579422437386274564424498511987),(1536,1414224295265525810),(1537,1026942225773822109),(1538,9150638968851158327395),(1539,1418681715068755994),(1541,1044962122311057576),(1543,1121523866068074712),(1544,1085496718383489169),(1545,1026919682631098536),(1546,1085496717980852429),(1548,1121521666105204940),(1549,8670987640872774353051),(1550,1121523315976560841),(1551,1040450275608289415),(1552,927840490828922958),(1553,8560329705974532849870),(1554,1121521666105114777),(1555,753752),(1556,75264524642111067210317939),(1557,1035941176207327271),(1558,68916852337807882366197899),(1559,990912325082046578),(1560,2621499),(1561,1121528813870399704),(1562,1080993112984207494),(1563,6863017555619065610390),(1564,1612416766616059942),(1565,108208048433055081739894822),(1566,1121515066753458290),(1567,1121528812863414441),(1568,97318256050320),(1569,75264524642109967228846280),(1571,129758144053347),(1572,1777755),(1573,58827899101210),(1574,1017933924591100018),(1575,157232243359761),(1576,1085496168560664777),(1577,616566986015747814076620333170),(1578,11142887389289694806030),(1579,130306826453197),(1580,990912328639144093),(1581,1080966175620202557),(1582,21475827765),(1583,9187537021627811831922),(1584,9187564045425673175154),(1585,108208048306936699987476518),(1586,1044962122311327951),(1588,1058466323519676623),(1589,1121520566459342962),(1590,71335294353922738880110792),(1591,9187564045975429071030),(1592,1630362445917470779),(1594,9187464955233519591538),(1595,8560329705974331482318),(1596,1103511116020621519),(1597,1053944579600334891),(1598,194071386488912),(1599,8412701696994047139994),(1600,7584153680),(1601,8043618185727237677083),(1602,986399381619105906),(1603,1058470171206344843),(1604,10402127886),(1605,13208413748962376736809),(1606,7896044219949998620695),(1607,614090803705735665615608791154),(1609,8486186851288941322263),(1610,74962256293718157952106630),(1611,1121520566325100658),(1612,124259378307186),(1613,7969961827575354515570),(1614,1085496168627699915),(1615,9187564043225576104141),(1616,1058460275534569670),(1617,75264524655621865488376012),(1618,1117019163639873575),(1623,1044962121035997319),(1627,8412701704137785655410),(1629,1121523315305160857),(1630,11437373169657520111647),(1631,8744783628215493673102),(1632,1067467474789310662),(1633,1121520564580032626),(1634,5301854234),(1635,50180385245267462592221979176201240582),(1636,66527433523255),(1638,8338910223695174844530),(1641,8892375604000712237256),(1642,199018785882147),(1643,335),(1644,1058472919582457970),(1646,1085497266461343889),(1647,2150183023526277184971203076702218),(1648,23623065688),(1649,136351656902713),(1651,990912327095312498),(1652,579421832554398342737652990090),(1654,8412683685340961161351),(1655,1777744),(1656,101712409624655),(1657,123615100291544634567647238),(1658,122407096840658888262115334),(1659,544997684231733304),(1660,72544220132991775053922418),(1661,15975330764081374421009),(1663,1585386925803102288),(1665,262466865186225991416331493382),(1666,120960977551507),(1667,175925887426585),(1668,7637771781922016583734),(1670,1116972981198831730),(1671,9187537010630480781426),(1672,68916815462319288170643570),(1675,1288079523287638030),(1677,1116994974383554617),(1678,193521630535697),(1679,359),(1680,1368078),(1682,465522895143708307142464802077541291606022),(1683,6863008549520195027115),(1684,8855473046524315656291),(1685,8855419042361449373723),(1686,8523364149785433104498),(1687,8670960626972531286130),(1688,491576),(1689,11143175551487534530598),(1690,1837523629790265410),(1692,123617129618052973334986786),(1693,50031738740750),(1694,1058466322915647503),(1696,75264303281175584350568562),(1697,8412701699742826209419),(1698,1058466873409659027),(1699,113813010571345),(1700,1040450275608486038),(1701,1058466322915647623),(1702,1017931725836279922),(1703,117570471193471488694116358),(1704,1121530463808970936),(1705,8117414163180929843339),(1706,1085496717511073962),(1707,1117012560395837527),(1708,117570471175457090184601610),(1709,4243160997508596097038),(1710,1058470171273437386),(1711,14942159955973921456143),(1712,1080950232500273168),(1713,8670996659618042208395),(1714,483384),(1715,1058466322848489614),(1716,14020043469356679004211),(1718,7464223873909382567510261274869794),(1719,30238650343438),(1720,487304290122605574901487157182466651111458),(1721,931039112868096016611281748041),(1722,119858981961782),(1723,1825580289944514897476308764278790),(1725,936862535503691847),(1726,21475287081),(1727,886435798775119776134854410298),(1728,113260167282749),(1729,13208332681419566997559),(1730,14955417426364607916704153666395979791),(1732,1121528813870096557),(1733,47834058006550),(1734,1288108114348269599),(1735,122407096840658888262115343),(1736,1121528812259319953),(1737,1504245711217672223),(1738,20892801482769),(1739,1121530462130839705),(1740,8855256872091256086551),(1742,3210102802481504575502),(1743,1116992772810154000),(1746,175937967849584),(1747,2891832),(1748,981871590655295518),(1749,1035914782559559695),(1750,15089981642829000548386),(1751,206716307021912),(1752,1121528813870317752),(1753,12027736552154121953286),(1754,391843957598109727),(1755,119857371283486),(1756,1950190587563204622),(1757,1117005969499996217),(1759,1026919682966642856),(1760,111829881506892948957519927),(1761,428),(1762,8043600154838469697559),(1763,13208386729564038815799),(1764,74962256293718160368271494),(1766,94909827478753528142594168),(1767,1080992565912535083),(1768,927843788423381007),(1769,1117024662808625240),(1770,517972784979566618),(1771,123616354679162591376637986),(1772,1116994972370542650),(1773,136349911810141),(1774,113260167405646),(1775,8670987648569691291786),(1777,136354006147224),(1780,1058470170803527819),(1781,481935193209561105),(1782,50033618018335),(1784,1022435325195247754),(1785,517963990832963606),(1786,9150422828507389165599),(1787,69823878815974173909311670),(1789,104576326557677773400432651),(1790,74961481197161656525832312),(1791,193522167414871),(1793,806238351946498182),(1794,1040455771018895529),(1795,8670987639219748421766),(1796,1080981568514555993),(1797,963872585039945786),(1798,203417369329699),(1800,8120918103),(1801,113813212414094),(1802,100066162507830),(1803,353),(1804,193522167373904),(1805,745552),(1806,7852630096),(1807,235852828180559),(1810,72544220164525770350887084),(1811,753744),(1812,1116994972370288697),(1813,1080983771161509969),(1814,8043708259925788049435),(1815,413),(1816,6174662673),(1817,8120926295),(1818,2066283055127776673814),(1819,1080977170870444062),(1820,282270278373169389826809610246),(1822,23623073880),(1823,16644489368),(1825,416),(1826,51509897194785923004818461721001803782),(1828,1035927979517337616),(1829,1116992773749678110),(1830,1117024661197946937),(1831,136355549462640),(1832,1612345298024603689),(1833,7600770206277115830298),(1834,175929981100087),(1835,11807033219734508625975),(1836,111829918476946136319320103),(1837,1080977170870697999),(1838,12483526717),(1839,119860592615502),(1840,12618036865563303231567),(1841,932331994754441355),(1842,71032804635584404566892599),(1843,1058470170803470504),(1844,8486322015906839584791),(1845,1589819052812550214),(1846,1080966170586767418),(1847,175929981108279),(1849,15054128486197316149314),(1851,1121528813870227632),(1852,8634112156672665083962),(1853,1360145918250672183),(1854,21542699088),(1855,126454307012669),(1858,8670987641972487307402),(1859,450396248902721553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34842ab855b1901 0x200c01780e700de 0x26c06784311492 0x4c40080230fde) (w 0x11fc23d8b7f07e2 0xbe0d38033019a 0x14a452f803114d9 0xcc01180cd005e)) (q (w 0x29b40e8402f8026 0x4c29480230062 0x6b401740cd8066 0x11fc5dc832b074e) (w 0x4c04d803308f6 0x131428d87de81cf 0xdfc6e187131566 0x41e27c806f07de))) (q (q (w 0xa342ad862b1b3d 0x2b2c72480ef0222 0x13e403b810702fe 0x18fc04e86bb0e5a) (w 0x297c073800701fe 0x33c2238529019a 0x11ec01180c30836 0x4c019809b08fe)) (q (w 0x392472240cd805e 0x2b2c03b80830f32 0x67a073c2cb0082 0x39c5bf83f100ee) (w 0x1b1427c87170d76 0x33c0bf8e2f0c7e 0x11fc017809b08f6 0x8c00380ff0066)))) (q (q (q (w 0x60a073c0cd0186 0x33421880e70536 0xa62073c03308fe 0x24cc08040ef819e) (w 0x39c07781a70862 0x334017809b019e 0x2f92066c03308fe 0x11fc06784f900de)) (q (w 0x33401780130136 0x392c10640138066 0x4e0b98012805f 0x24b2019c1bb1435) (w 0x26e0d3847d0952 0x2c4a066c57b12e1 0x2b4a073c1a71832 0xcc2077cc15034e))) (q (q (w 0x69c4b14101834e 0x4460d388f6820f 0x2f220aec1a70905 0x69c5be4173834e) (w 0x3e0d3800e8307 0x30a20d6c1a71945 0x69c60c41d1834e 0x7f60d388d083ab)) (q (w 0x309214cc1a71805 0x69c647429b834e 0xb260d38a5c853f 0x25ba168c1a719d9) (w 0x69c40a4331834e 0xdb60d388fe868b 0x25ea1bac1a70ee1 0x69c524437b834e))))) (q (q (q (q (w 0x110e0d38a9c881f 0x31b2223c1a7196d 0x69c6094449834e 0x11ee0d384b088bb) (w 0x1ed223ec1a718fd 0x69c3c94483834e 0x12960d38a608937 0x102a20ac1a70829)) (q (w 0x69c688440b834e 0x12e60d38ba28963 0x24ca25ec1a71b7d 0x69c3ee44cb834e) (w 0x135e0d38d6289a3 0x26ba005c1a70015 0x69c04c4525834e 0x14ce0d38df68133))) (q (q (w 0x334a29ec1a7197d 0x69c6a1453f834e 0x150e0d387748a83 0x2a1a2abc1a718a5) (w 0x69c7324565834e 0x170e0d38aa08aff 0x117a2ebc1a71275 0x69c4fc445f834e)) (q (w 0xe2e0d3838a8bd7 0x53230ac1a71405 0x69c5ef414d834e 0x18be0d389ec8c57) (w 0x1822342c1a71219 0x69c5a04609834e 0x1c3e0d38c2c8d13 0x2bc238ec1a71165)))) (q (q (q (w 0x69c3904743834e 0x2dc5bc842c834f 0xce45138323089a 0x13e43628047010a) (w 0x1c8623c8948885b 0x137c41f8cfb0e45 0x22b4414887109b6 0x5b40a880648ea7)) (q (w 0x19633386570142 0x16a437186631b86 0x11442e385390b56 0x197400b415186d2) (w 0x28c0c4801f015e 0x25dc119816f02da 0x1d5c4e286830cd2 0x385c22284c702a2))) (q (q (w 0x1a9433380a0803f 0x7ec4b288d9008a 0x19432f8038808b 0x172410b81dd0216) (w 0x5bc22284c70b8e 0x25f43a580a10146 0x1a9447c86670cae 0x5c32f80648073)) (q (w 0x5bc22284c70216 0x199c051865712fa 0x8cc46c81f31b86 0xc7c001831d0072) (w 0xe0378045003e 0x21a200bc2850419 0xc1441d401f9b3a 0x214411984f9002e)))))) (q (q (q (q (q (w 0x364a01cc5bd129e 0x196433804599ae 0x28643480e113c1 0xc6c18b81f90b25) (w 0x3841dd40a390a2 0x3522085c86b10d2 0x21da0a8cb650026 0xfc42d2826916ce)) (q (w 0x1be439f88cd1332 0xc5c18a8dc31c86 0xe20eec8670b0a 0x172c208879900ee) (w 0x7540a840398fe6 0xe218fcc9f063b 0x1cfc4cc85a50ade 0xda62c281dd1c86))) (q (q (w 0x1b3c24681510141 0x21dc15680390ab6 0x370c38587f306d2 0x390c39f89990b4a) (w 0x28c183858503ba 0x77607083228073 0xda618c831b14c5 0xeee2958c150bad)) (q (w 0x42a222cc690905 0xc5c1dd861502a2 0x21c429582cb0632 0xc5c18a80650072) (w 0x42e0bb836880cb 0x267400f406580ca 0x136c037845b081e 0xc541cc85651516)))) (q (q (q (w 0x7e01c88710632 0x2e7408084670c5d 0x5de2958bc117aa 0x11618b83150089) (w 0xe640a8834d0889 0xd4434581688597 0x52443486c901c2 0x7c08d814b0596)) (q (w 0xc6418a804510ce 0x194428803910e2 0xc6418a81dc803f 0x5a62728ab080cb) (w 0x5442468319062e 0x7c435806510d2 0x7c0228866803f 0x7c18387f2803f))) (q (q (w 0x3bc0d482dc80cb 0x2f0425a81010b6a 0x19401c88710a56 0x21ac09187d886d3) (w 0x3145628ac702c6 0x287c080825d0176 0x6a410d821d01de 0x2eec63782dd03de)) (q (w 0x14ac140831713aa 0xe4438806510a2 0x2a041f089fc8177 0x33642b9857d06aa) (w 0x71c6938375143a 0x16dc2da852b143e 0x21ac272851c8247 0x182460580bd086a))))) (q (q (q (q (w 0xbc46308123034a 0x2ec2d285b50bae 0x14ac1408319062e 0x194428803910e2) (w 0x214201cc10b06d2 0x7c3f98039060e 0xe656d886a803f 0x2142032ccd707bd)) (q (w 0x347c2a640bb8216 0x21bc18d83150376 0x1814080401f803e 0xc6c18a8a4c817b) (w 0x48e13488768217 0x5442578b690f75 0x219c050810b10de 0x27402289b30e5a))) (q (q (w 0xc1c3f98e2f0d96 0x84466f40458246 0x10944c288ce8143 0x7c4398317062a) (w 0x2ee02280ba803f 0xe2091c52b0c29 0x42c437852b0c2a 0xc6418b809d0e5a)) (q (w 0x21c405d801f10ce 0x14ca00fc0450146 0xe629581511932 0x20ec182856d10a1) (w 0x30f45a6401f803e 0x1c72022cac3187e 0x5a2051cc610776 0xa7415040bb891a)))) (q (q (q (w 0x5440fe899c8217 0x86e21c8c96838f 0xd0c10ec38f0201 0x6941288c0a862b) (w 0x71412e43178a56 0x14ac54083171cce 0x1fc095816c838b 0xc664808ce0862f)) (q (w 0x40218dc4150b9d 0x35746a543558c16 0x38f21b4cbab0732 0xe4c08043df92fe) (w 0x10bc0af84d887c3 0x10e6266844282bf 0x18b2221cdab1855 0xe6454a444583aa))) (q (q (w 0x14762088b96896b 0x38e2299c44f08e5 0x209c1478cbd008e 0x7c34186bb0a62) (w 0x12de30284b68b57 0xccc1a6876d0f39 0x3de07b8b828b7b 0x17d2305c00914da)) (q (w 0x21022fac1010bae 0xdfc0b488a71992 0x156c14f85b51796 0x18840e6416991ea) (w 0x72420d843b02d2 0x175c47a88e70916 0x2fac1a98915091a 0x5ca0b4c52b000e))))))) (q (q (q (q (q (q (w 0x14ac006843f1362 0x231c72a88608393 0x160c0e2429f9096 0x6946e4425d84ba) (w 0xc941df825d143e 0x14ac49784310bea 0x121212ec1690392 0x160e2eb85f50862)) (q (w 0x30d41df8de904b9 0x7242c1852b0b6a 0x166c695425d82d2 0x2a45418e531482) (w 0x3c0e28e0503da 0x144c2958a55143e 0x8d449f8908838b 0x354c72e84ff0112))) (q (q (w 0x6c42fc8be704fa 0x6941288b090be2 0x9741848513038a 0x321c029803f0b6a) (w 0x8141038bcb078a 0x7240c9805d00c2 0x28540f7832b02d2 0x3a01fc52b0b06)) (q (w 0x14e2958b35166e 0x24bc23c83c11a81 0x8141038053143a 0x28540b4800d072e) (w 0x14e01f852b0b06 0x9540e581a31a4d 0x2b3c2f785f71502 0x14c0c9843f1a9a)))) (q (q (q (w 0x160c50a8169007e 0x380c4ec403f8a56 0x285401f8bf1088e 0xfe29581690b06) (w 0x62400b884313e9 0x18fc28880890466 0x14e00f84251342 0x213c42383f71261)) (q (w 0x141c228856a80c3 0x9a41548dd307ee 0x1094106826b00c2 0x1a8c4e08dc312fa) (w 0x64e183880280c3 0x316a030c0611c9d 0x33c19841a5860e 0xadc32841c58f3a))) (q (q (w 0x5aa0e4c01f10c6 0x7b600f816f1b1e 0x11c093801d1751 0x13e436283230926) (w 0x81600f84231be6 0x2332128c5631ae5 0x17ca12ac4c50a2a 0x7c19d425d8c0a)) (q (w 0xf0626587628677 0x1062228c35311cd 0xfbc1f38481011a 0x5a401884508833) (w 0x5a64a68a968063 0x2f1418281eb1109 0xac07880f902d2 0xae0188353000e))))) (q (q (q (q (w 0x122c20d80bb17d5 0x228c1c283530056 0x1f2a05dc0311182 0x200c72784af1ade) (w 0x2214198806f012a 0x212c0158beb0176 0x335c1ee402b860a 0x5240a58714812b)) (q (w 0x3e63658da48177 0x5a6401816d0cf2 0x12c10b864d0b65 0x18f40598019075e) (w 0x5ac285847102ae 0x19e44c886751396 0x7c27586cb0d9a 0x4ec0a48b0082af))) (q (q (w 0x248c1e182568277 0x2b044e9852d0c56 0x31c06280bf13b2 0x31607086c4817f) (w 0xac446340c7912a 0x52626f848d0956 0xe942c28e2f06ed 0xd6c0a48c9b110a)) (q (w 0x17cc2fc84670202 0x111c07480c10f96 0x137c33988af001a 0x7c220813b09b2) (w 0x28e470486bc8183 0x212c06088950276 0x17dc11e876a8293 0x23046e785930a42)))) (q (q (q (w 0x389c0be88611516 0x136426f84dd06fe 0x5f6220813b0292 0x358400f80710805) (w 0x1b1432b848f14e6 0x20b46e18e27184e 0x200c43084df115e 0x5240be880301c2)) (q (w 0x2254220813b09b2 0x2e3a038c84b0182 0x110412c85f305e2 0x4ec26c84df10c2) (w 0x2e6a038c44100e2 0x166419782e71cb6 0xc1454583070a56 0x1c400489590bee))) (q (q (w 0x3409d844109ba 0x13e403784d08183 0x384401852d0242 0xc144258743112a) (w 0x19cc26c85f308ce 0x17dc060852d074a 0x3403889590882 0x393c401813b0012)) (q (w 0x1c41838071060a 0x30639d856880e3 0x4863e983d50ebd 0x396c0a4cdb90c7d) (w 0x7ae3ac82c882fb 0x230445d8dcf1241 0xbc448942179516 0x200c72d8ad484b3)))))) (q (q (q (q (q (w 0x200c6c6836c8563 0x209a1a9c6570276 0x25f432b84c71442 0x3e21bbc4df1006) (w 0x3e653582991c5e 0x3e41d2cc1d0d25 0x200c070870b08ea 0xe6429488951096)) (q (w 0xccc1bb40f980e2 0x212c44a8a6b01f2 0x1dec1d2810081f3 0x14a407c841b086e) (w 0x1c2c038838d0732 0xd4c44a884b1006 0x131a07cc84b112a 0xc1c07c435387e2))) (q (q (w 0xd0c1a98ac881f3 0xbd432c8c0086a7 0x1f9458887610b3e 0x148423e81010bca) (w 0x21840068ddf06a6 0x10dc20d84df00e2 0x16421a9c13b099a 0x28d446043a58c62)) (q (w 0xdb40378353075f 0x2184122813b099a 0x14a40a143dd80e2 0x13741f280711516) (w 0xc1443041438276 0x15640d88a310807 0x137403783e50286 0x10944d085291182)))) (q (q (q (w 0x50e038813b1516 0x397446285d90c75 0xf9643084df09e6 0xf94080817517c5) (w 0x164c3bb89a1132e 0x373c71784251c86 0x13741bf84d90ce6 0xc1403885291182)) (q (w 0x85a0bac13b1516 0xc140ba80710276 0x5d609d84dd06fe 0x132210bc2991281) (w 0x30741f688c707e2 0x137c0a182170686 0x2254430813b09b2 0xdfc1d241438c16))) (q (q (w 0x106c1ee87c509b6 0x109438b8a6f0286 0x373c489860b1c5e 0x91409d88c10a52) (w 0x284a0a1c07110c2 0x71c20d83530a42 0x35141cc8a8b1bbe 0x91409d800d0286)) (q (w 0x5220a1c07110c2 0x52618388031672 0x85e2b282611591 0x38427c8a0b0645) (w 0x132c18388030836 0x212c21e8895086e 0xfea0a4c149060a 0x14bc1978ddf1b9e))))) (q (q (q (q (w 0x34184884b0286 0x2ce4130c0710292 0x1594130809686a7 0x4ec0068009075e) (w 0x9861a9814910c2 0x30c1fd81b10215 0x30e0a48dcf0192 0x9140a18d290bc9)) (q (w 0x390c3ad80c31096 0x524430841b1182 0x29cc0b440c380e2 0x244297834308fa) (w 0x15946ef8ac900de 0x98426580c30732 0x4ec00684370292 0x30e0ba809180e2))) (q (q (w 0x373c06189a71095 0x4ec0488a8b00e2 0xc1c1bb40c390c2 0x22ec19782910666) (w 0x29ac460889501f2 0x370c06183051096 0x1c409d80911516 0x212c1748d068193)) (q (w 0x5743e58e2f0d96 0x22ec19782910666 0x14a4004830514da 0x19cc54588c100e2) (w 0x324048813b0186 0x3e40f582e681f3 0x22ec291859303de 0x13741bf80c914da)))) (q (q (q (w 0x230429480c3060a 0x3400480911516 0xac4048c0710276 0x225418383051096) (w 0xb2406785108187 0xc1c40180c3087a 0x30e04888850276 0x5f2064c5231181)) (q (w 0x2bfa048c8030122 0x244061886102f2 0x246184809081f3 0x28e444a843d0591) (w 0x3e40488a69019e 0x1c406188610276 0x5e40d2831080e3 0xfa048ce2f0d96))) (q (q (w 0x9cc42540c381ea 0x24604887cb0612 0x3a1a07ac2f10805 0x15b443040f9803e) (w 0x3d607a89c08277 0x200c07a80c71095 0xc640b540c78122 0x1c427288a28287)) (q (w 0x3a42424149984e 0x52424688e902bb 0x11c20a4c0c7087e 0x19ec48f89db0756) (w 0x13940b584990a0a 0x3a43e5849f0946 0x2ac2468485019e 0x24440188a3115e)))))))) (q (q (q (q (q (q (q (w 0x1c4063843f08d6 0x5d6068814282d3 0x5d43e584af02b9 0x31c21f814902d2) (w 0x1c445180f51096 0x28a2048c0911006 0x7c1dc40c7803e 0x52600f864681eb)) (q (w 0x193a002c01f0009 0x7c36b4169803e 0x5e600f86de82eb 0x1b8a0bec01f0d7d) (w 0x7c32041a5803e 0x98600f864483d7 0x260a137c01f04dd 0x7c67a42b1803e))) (q (q (w 0xc6600f89e48593 0x266a1a9c01f19e5 0x7c4174377803e 0xeae00f8746874b) (w 0x34d21d7c01f198d 0x7c6af43b9803e 0xf9600f8d5887bb 0x35da201c01f1a9d)) (q (w 0x7c5cf4437803e 0x93e00f824e88a3 0x4ba24cc01f1b09 0x7c03a412f803e) (w 0x127e00f89f480eb 0xb5a0fac01f03e9 0x7c08f42d7803e 0x128e00f8e72823f)))) (q (q (q (w 0x33ea1b9c01f06e5 0x7c35544c9803e 0x13ae00f8816899b 0x138a01dc01f0075) (w 0x7c21644e3803e 0x212c19786c2803f 0x13fe05d8446885b 0x212c71e8a3d1b4d)) (q (w 0x3f407884df01ce 0x10ec22384d90ce6 0x5945d2848d00e2 0x43c0a98e3c81cf) (w 0x19f433c866d0e2e 0xaac06888e1120e 0x31d47268944821f 0x5043f2810f0f96))) (q (q (w 0x2e9424680e70236 0x39e0c983051096 0x444240833313bd 0x2214183880301fe) (w 0x33c1bf839b060a 0x13fc38a84dd0ce6 0x1c421d80e70176 0x2b6c2c3826e8177)) (q (w 0x184457c836709ca 0x14842bf88c11c9e 0x1cb4197854d0a96 0xea4721809d1396) (w 0xc1445d81011096 0x228c45781510682 0x396a073c3330176 0x24f4541848702f6))))) (q (q (q (q (w 0x370c41083d90df2 0x228c1ab803f1182 0x39c44283330176 0x1214244841b0862) (w 0x43e548806081ff 0x230413782071555 0x20844e5837f0702 0x106c4578e4315b6)) (q (w 0x43c57c84e50c22 0x1c5407f835b068e 0x10c407388851146 0x1224242841b087e) (w 0xf4c5ad40ff8176 0x228c57c82551c36 0x1c4c37c88bb110a 0xc1442580bb1b86))) (q (q (w 0x10c407380ff0056 0x122424283330836 0x2ec4518c490176 0x17dc199822a8057) (w 0xa3c257823d0902 0x3934329872d0f96 0x10b4197809d0556 0xac00980cf1176)) (q (w 0x393a05dc3051096 0x2ec0a88305095e 0x1efc31088c681cf 0x17cc0d885f911ca) (w 0x1804329823d051a 0xaac0a8848d013a 0x4c06780e70f96 0x2ec182884b0056)))) (q (q (q (w 0x184c0c086008177 0x1f2c076880281cf 0xac06782730a22 0x3b605d88851096) (w 0x3ec4018e5b09f1 0xac06780bb01da 0x22bc41680f88057 0x3b672e89c08177)) (q (w 0x3e207dc305027e 0x3fe3cb8859101a 0xc42087c56d0fe1 0x27140b681538cc2) (w 0x370c31f86570daa 0xc1408780ff02f7 0xc243c1836d00de 0x86410540ff8736))) (q (q (w 0x19c1b880630152 0x23426583c1004a 0xe6c1b640258736 0x5ec202879680c7) (w 0x18fc15e8e271b72 0x73c0854067860a 0x2e4c67c85bf0346 0x1bc02c80670b3e)) (q (w 0xc14003802500c6 0x10d407f84df0046 0xc241cd84db09ba 0x398c0314023864a) (w 0x1e9a011c3090046 0x23e427d81c10ea6 0xc4434e86cb1b9e 0x136c26f806f011a)))))) (q (q (q (q (q (w 0xf1c01e836d0736 0xd142a081011cba 0x10d407f83050046 0xc241cd84db09ba) (w 0x3e4311402381f6 0x1e0c3cb880d10b2 0x1062012c3050ada 0xe6c38783250682)) (q (w 0xd044b083e680cf 0xe6c03380130a82 0x8c1cd800d1046 0x8e01280ed027e) (w 0x8a012c0bb1005 0x26d42984023860a 0x2f6c3e8406781c2 0x3ee07c87948177))) (q (q (w 0x3fe425883f0f29 0x946e1897d107d 0x217c72a88c2804b 0x384403410b9092) (w 0x11dc31289c7092a 0x1e7419988970742 0xf9c4b085248303 0x64e031839b0026)) (q (w 0x27140128e490465 0x24c046806f0c7e 0x3152012c02300c6 0xb9a0e0c63f138a) (w 0x8ec0d482210e52 0x7045f9882b0c2e 0x1c8408083c7004a 0x135c0c983e30682)))) (q (q (q (w 0x136c26f81c70a5e 0x2340378023000e 0xe6c54a806300b2 0x961cd84dd085e) (w 0x212c42484050005 0x6ec4e640038f2a 0x1fbc401878f0ffe 0xc0378ad48327)) (q (w 0x36744e38c268007 0x120c4a98333035a 0x2340378003081e 0x106c012879d00c6) (w 0x137426d845b09be 0x3fa001c0230736 0x309c38b89c716ce 0x367408083c71c5e))) (q (q (w 0x133c19983e30686 0x18c046806f0006 0x3441180230f3a 0x116c26f841b004a) (w 0xe1cd84dd09b6 0x16940c18bc306b1 0xffc13788070906 0x124c24a83f11232)) (q (w 0x38bc6138e270eee 0x1c00187fb0f1e 0x1e740318093011a 0x9400688230046) (w 0x137426d845b09be 0x1c2c0c040038736 0x120c199854d0e62 0x1fbc3ff81930376))))) (q (q (q (q (w 0x271c7358dfe8303 0xccc44b8625109e 0x1e742078483042e 0x179c1e3862b0302) (w 0x167c66c84d70a42 0x137c22d800300b2 0x208c26e841b09b6 0x2340498025001a)) (q (w 0xe6c011806300de 0xfc457a4183800e 0x31f20c9c217104e 0x1e5442580ff080a) (w 0x16943ce81830326 0x179c1e3862b0302 0x167c66c84d70a42 0x137c22d800300b2))) (q (q (w 0x208c26e841b09b6 0x2340498025001a 0xe6c011806300de 0x2d444934003800e) (w 0x95c593852f07e2 0xc02b839b09ae 0x1663c687d0804b 0x1e9c72482910f49)) (q (w 0x370c32b8059189e 0x190c19983f1034e 0x1c3c183ef07d6 0x4fc08d80230736) (w 0xc0a2814b00ae 0x1bc2031c0250a5a 0x52c012852d034e 0xe1a049c0230006)))) (q (q (q (w 0x31c42c986f30b52 0x212c63d883902d2 0x3644048abd1092 0x3fe721873f01c2) (w 0x196409f811b141d 0x8c001814b0c7e 0x2e641484181804a 0x35fc0dd81690abe)) (q (w 0x3754430885d101a 0x1f8c17781548307 0x60406b818310be 0x1cb40b6801901fe) (w 0x370c04e86c50cae 0x10425f83cf0126 0x94031813f0236 0x18e01180030296))) (q (q (w 0x7e4049c1bb07f5 0x1fbc40087ff0fe2 0x606123828e81ff 0x8c012806301fd) (w 0x9600181450296 0x20042cf85a50e21 0xfc402e811b1baa 0xe6c01187ef07d6)) (q (w 0x1fc409f87d100ae 0x18e001814b028a 0x18c01482f51895 0x4fc08d87d10fe2) (w 0xc01281450296 0x20e417a896880c7 0x46c0628c7b0faa 0x1e74031814b027e))))))) (q (q (q (q (q (q (w 0x15c1cd8025152e 0x141207fc0230006 0x19c20d892309be 0xfbc199811b01c2) (w 0x1e7403183eb07e2 0xe6c07f8023152e 0x18e012800300ae 0x18c5b88625109d)) (q (w 0x153c29e862b18f2 0x3fc26b859f146e 0xfbc1f5879d07e2 0x17402b8025152e) (w 0xe1cd80230006 0x65c0018d451c0d 0x1362011cd050006 0x7ac0be40258876))) (q (q (w 0x1766a681a680af 0x10242da803d0b75 0x18e24f863e807b 0x3fe1ae83b1089d) (w 0xab430e85db0515 0xbec15c8648827f 0x1b2c62e89c1041a 0x3f416841839c5e)) (q (w 0xb4c02682d4835b 0x73e19886768383 0x8a105c1eb0c91 0x399a10bcd4b0732) (w 0xfdc37d4219969a 0x19619c80648443 0x8ae0a88de30c55 0x1ec212acb471095)))) (q (q (q (w 0xd9c58542bd92e2 0xc4418989cf04d6 0x1742177c6cb0e2e 0x85417742f58472) (w 0x1c8a10ac5c90b8e 0x7ac2714357893e 0x23341ed801d06be 0xd6e18b81270986)) (q (w 0x302a072c26101c9 0x98437343718a56 0xe06109868684c3 0x5421c3c5b719b9) (w 0x287a04dc3310136 0x5421cdc197032a 0x2a8c08043a1891a 0x976218825c8783))) (q (q (w 0x274a1e3c0130901 0x97c17343d381d2 0x12241bd848a84bf 0x17c26983a686f7) (w 0x28341a88ce887b3 0x2fec10043db800e 0xd741e442018d8a 0x13bc1dc82d708ea)) (q (w 0xf8e08d86bc8793 0x1204151833318c5 0xffe0678013051a 0x50a204c12b12cd) (w 0x1ce42b44143825a 0x49c362441982f2 0x6c00e8290885b 0x13402785928037))))) (q (q (q (q (w 0x36c413c8b3e809b 0xa3c11e8a7e88b7 0x2ab2240c1bb1b06 0x48427c44838d06) (w 0x121e1768bb08243 0x34c2261c2ed0621 0xaec61386130c66 0x1bd471b8ae6899f)) (q (w 0x26cc09f847289a7 0x14ca09fc8f30ca6 0xd7400e80470762 0x1b1427c8c270e16) (w 0x226c3af8dc30fa6 0x3fa26bcdf31036 0x309c3af887d1026 0x13e4023801d0242))) (q (q (w 0x370c38584730d8a 0x10d464b40ff8fa6 0x226c0b483c8886b 0x25f461384c11036) (w 0x1b1423980b7008e 0x370c3858475003a 0x37cc42b447389f2 0x2f61c780bc8983)) (q (w 0xd74179868d09c5 0x309c3af870b0206 0x1bfc0be41039b86 0x1bdc27683f50d72) (w 0x309c3af89b3130a 0x192179c09d084a 0x160403f816d009e 0x261437b83f51cc2)))) (q (q (q (w 0x1d7c06f86831366 0x18fc04e8425184e 0x1f5203fc339144e 0x340c0b6435d82fe) (w 0x1c4c32b894717ee 0x46c5aa43f59b86 0x2164406807e89ff 0x1fe432885310aa)) (q (w 0x3382282c0710e29 0x1fc3f8450b892a 0x37c0b4407f8cee 0x8144a382d701b2) (w 0x5fc3cb41038206 0x62c0c482348a2b 0x40c6fd8d3a8a4b 0x370c38988391906))) (q (q (w 0x108c721875b1c1a 0x14cc07082048a67 0x390c3ad85d51c1a 0x389a299c79d0846) (w 0x37fc44445419232 0x210c17945638a0e 0x5a43934569907a 0x36bc45a456b8a4e)) (q (w 0x1f5408f88408aff 0x47e42188091072 0x195c4a58859093d 0x271404485251b86) (w 0x54c66245838c7e 0x2714044858310ae 0x7aa0a9c63f0daa 0x15b442b458385f2)))))) (q (q (q (q (q (w 0x166e714820c8b23 0x16a642782f114e1 0x19da2d9c12d1989 0x16ee06780e1007e) (w 0x3645fb8e0d15dd 0xcc433b842317ea 0x33c037807d0106 0x2a7c69d87130eb6)) (q (w 0x17460968dc31c86 0x17542118e0d0205 0x1bc03e83310cee 0x2a7c69d875b019e) (w 0x176609685451c86 0x19da2edc15316ad 0x142c2728c270742 0x370c4be85d910ca))) (q (q (w 0x20f20a9c5db02a6 0xe8642988891caa 0x142e4328d1b0b41 0x1ab22ecc70707d9) (w 0x64452f45ef87ba 0x1474583880e8be3 0x1c8c67045f58822 0x12342fa87970992)) (q (w 0x21640a8834d1a5a 0x176e0a985db101a 0x1c5c2fac95119c1 0x176e2b685db1c5e) (w 0x176c305c1650615 0xfdc0f145918b22 0x2194309c8610bb7 0xe2417c462390a6)))) (q (q (q (w 0x1bb4312c1f90713 0x40c3248bb101ca 0xad415c82ed138a 0x251c03e80830576) (w 0x8344e08a9f0c7e 0x21f4409888900c6 0x4b414085450b66 0x229c2ed88a28c5f)) (q (w 0x1644311862f10f6 0x188e1fb8e1a8bb7 0x1922317c85310c2 0x16cc351463387ca) (w 0x18be2c885db0c5e 0x18ee45382691081 0x18a2edc5db0c5e 0x3314288862f82ce))) (q (q (w 0x216440688530c7b 0x13de20284f68c83 0x19dc04d8e290625 0x151427c820500de) (w 0x18fc36a880d079e 0x190e40688590c5e 0x1f419881030ced 0x5b4081c0cf00de)) (q (w 0x370c32b86430d8a 0x203442c83cf0a8a 0x12340a889508c87 0x191e07c87968c8b) (w 0x190e2ed864310ad 0xcc454b839d1be1 0x34ec0818a9e8c9b 0x20d409683cf0a8a))))) (q (q (q (q (w 0x19341494103916a 0x7e40c68bb08c9b 0xad417685d517a2 0xc4c18883310ba2) (w 0x27143ad806f019e 0x390c69d8a9f0daa 0xa041e785450c7e 0x190c2ed8103025a)) (q (w 0xc5622583148207 0xfb41f5891b1142 0x2c3c1f8840103f2 0x78c03782b91762) (w 0xbb41758063041a 0x38bc36a89c50622 0xa042ed85450c7e 0x229c44d881b0c86))) (q (q (w 0x40e08185911146 0x18ea225cd1b0419 0x26a081c10302a6 0x22120a9cd3b00de) (w 0x17462c88d2b198a 0xbbe1fb82ef0b91 0x175644485b310c9 0x389c34186f906b5)) (q (w 0x331431f8dc30e6e 0x16cc42c880d07ee 0x1b7431283dc86b7 0xae4176819b0d22) (w 0x8344e0807d056a 0x34ec31f8947138a 0x21f440988531c5a 0x15140b285d506b6)))) (q (q (q (w 0x78c453435b8502 0x17421adc35b1c56 0x17441ad86a30c46 0x359442b45d58b22) (w 0x17544538841055a 0xd6e2e8859106b6 0x138427189670b05 0x20c03e83fd0802)) (q (w 0x191403181e3184e 0xf3c42c880d10ca 0x62c16c44e38b0a 0x15fc2ec895b083a) (w 0x386424a83f10802 0x1c5c31f8659128e 0x138a16cce2f0ed2 0x191457c441d8ada))) (q (q (w 0xbb4175800089c7 0xc4c5a183fb16e6 0x271432c8a3f0622 0x22d4461863f0daa) (w 0xb62000c2810a8a 0x33c198867701b2 0xad415c82ed00de 0x5ec041807d153e)) (q (w 0x4b4000820d1382 0x164409d841d09c6 0x61ad82810206 0x4ee29b85390b89) (w 0xfb41f583151235 0x1bc1f883fd0802 0x78c15a82b905da 0x229c10689c102f6))))))))) (q (q (q (q (q (q (q (q (w 0x7e45d842d99146 0xc4417682eb041a 0x228431f86d5138a 0xd6c140854505b2) (w 0x442b889b1036 0xb6622580018b22 0x4c0a1803f0d25 0x244425892f0b76)) (q (w 0x14ac000835b0b22 0x4e16c812d0206 0x442785bb153d 0x367a048c2d90206) (w 0x38bc08f84f702fe 0x4c0008ce3055a 0x393a009c20d0122 0x73a048c0010b22))) (q (q (w 0x2a7c03780cf01c2 0x338a081c84f1a76 0x7d208fc20d02a6 0x100406c81a51bae) (w 0x2dc454f894709c2 0x210c404884908de 0x4b415682b50572 0x40c08f8677041a)) (q (w 0x4c000835b0122 0x6000863b05b2 0x4e1f984ef098d 0x1902048c08902f5) (w 0x27444a841038ada 0x1d2c177411f891a 0x2cc2fe82488287 0x100c0f581a50d8a)))) (q (q (q (w 0xbb43ad86490ca2 0xff4200808300fa 0x270472182b50572 0x54e10681e300c6) (w 0x50a0e7c01305ad 0xa820a1c6cb0986 0x154404782991bea 0xf9c10b87490686)) (q (w 0x18541cc8411006e 0x2404b408f8006 0x4cc08d85651046 0xc1cc81650f5a) (w 0xb944d287ce8267 0x1044047825707ce 0xb2c33b83990266 0x1fa2047c86505e2))) (q (q (w 0x1bc1a18b4b0532 0x104412b83e7042e 0xc3436586790266 0xb2c178808f0546) (w 0x223a047c39910ca 0x8c1f88caf0ab6 0x25d2099c399042e 0x4cc26f82991cba)) (q (w 0xb2c33b84950bf6 0x404783990e56 0xfc427f408f8206 0x12b424d813380de) (w 0xd34326899d091a 0x7d61cc822b02a2 0x1fa41b688a51bf9 0xe6403188e300de))))) (q (q (q (q (w 0x219441a88b50006 0x92608180010457 0x18c0f1806f11a5 0xa8642c880d10c2) (w 0x352c099c1331149 0xe6403885051046 0xfc469e42b58006 0xa8415a81e302f6)) (q (w 0xe640fa8677092a 0x4081808f0492 0x46c60385a8811f 0x38441b87e908fa) (w 0x213c16582450cee 0xe64395808f10ca 0x2eb20bdc1030002 0x38409f80eb0cfa))) (q (q (w 0x191441c82cb0cee 0x12544ba413f8732 0x4cc26d41f585e2 0x125426f82170046) (w 0x4fc165867703ea 0x40c0008399011e 0x38cc33b413382f6 0x4fe1cc84df038e)) (q (w 0x85c1f881e31c9d 0x23c099822b027e 0x40c09180010206 0xbc4363408f8002) (w 0x19643bc8dcc8267 0x23c72e81650c7e 0x37fc432413f89be 0x230c0448a3082f7)))) (q (q (q (w 0x27140bd8dff1112 0x6c4717863f0e2e 0x14a45de8be30cee 0x12b45e641c7811e) (w 0x231a0fac34712e6 0x7d433b8dff0ac6 0xa7a0face2f0e2e 0x1b2c38b83a10a0e)) (q (w 0xa640e381f51c5e 0x4fe26f8001027e 0x71e1938bbd17f9 0x28ea0face310a29) (w 0x203c20d8041026a 0x123408f8b33183e 0xeac3388739176e 0x151407981f50772))) (q (q (w 0x17ec42c814f097e 0x1d747178769198a 0x2cea020c865013a 0x166c020895116c6) (w 0x38bc4be876915ee 0x214c43288990bf6 0x3b42b685290b82 0x71a020c001011e)) (q (w 0x14a40008041064a 0x962020c13f011e 0x219442780ed848a 0x23c71786cb0216) (w 0x9a441c411f8082 0x106020811f0ada 0x2240a188f90461 0x222443288c7147e)))))) (q (q (q (q (q (w 0x184c429411f906a 0x204c0a98884826b 0x47c09a809110fa 0x106020808f0a8a) (w 0x24629b853911f5 0x2bdc0d2849d0945 0x15b4432411f8026 0xae41b28418826b)) (q (w 0x17ec2d084ed0c32 0x1914613875f0762 0x1da42e0854510b2 0x3dc0c8413f9c5e) (w 0x3de59e800314be 0x10409a856d027d 0x50e5578336827f 0x20d44328a3f090d))) (q (q (w 0xea0a9c26b116a 0x20343b9817b0802 0x38bc38b867710b2 0xa044e081530572) (w 0x8342a2863f138a 0x40018b3d0a0a 0x14a409f80410526 0x112a020c56d011e)) (q (w 0x106020808f8ada 0x10ec07b8df115d1 0x46c01240f78006 0x33c61386c509be) (w 0x54421d848d15d2 0x397427889be827f 0x5ee09a81538fae 0x376471e84830e45)))) (q (q (q (w 0x9406780f309be 0x10ec5c0898f088e 0x482079c853097e 0x19dc4a88cc50c5e) (w 0x4020817b01e6 0x15b4429880d10b2 0x6540cb89d881e7 0x5ee06e816e8243)) (q (w 0x191a079c0f30c15 0x30bc3dc880f006e 0x309c26f8153099e 0x3dc33b84950006) (w 0x1b1201bc80d10b2 0x15b401b40f787c6 0x10409a80f30002 0x54e0c4822e806f))) (q (q (w 0xab457480cf01cd 0x544021843b091a 0x71e2b6883881cf 0x19dc24a80f701c2) (w 0x4d4000804101ce 0xdf2000c03701e6 0x3da01bc343081a 0x32c0b14041892a)) (q (w 0x39e0d680ac8197 0x1852079c0d907e9 0x10840be41ad8a5e 0x11420fac2f903d6) (w 0x386c57c8af7093a 0x215c42985fb09ca 0x1ddc38b885910ca 0x16cc444422b9c5e))))) (q (q (q (q (w 0xae41c04249914e 0x317431c835312d2 0x4c08f82f1061a 0x16cc40d889b0bf6) (w 0x1ddc38b86cb0b82 0x397c09940139c5e 0x92405680150026 0x38bc3bb85c10456)) (q (w 0x16cc72a88408027 0x8ac00982490742 0x471786cb0b82 0x13641258b868027) (w 0x1444662811b015e 0x1c07e8a4f0872 0x1e2978281015a 0x20e468d84291009))) (q (q (w 0x47c62e86af000e 0x2174429807f0bf6 0x59442c880d10ca 0x38bc3b487170d96) (w 0x15b4000809d0eba 0x14bc2c2801317aa 0x4b458240078002 0x185445388330027)) (q (w 0x114203fc86505e2 0x386c57c849d0942 0x4ce717877709ca 0x17ec09981ad10ad) (w 0x1fc2b6858510b2 0x1c2e080010a5e 0x12841b9861a800f 0x24143a58769093a)))) (q (q (q (w 0x21742ae85fb1c5e 0x15b4406886510c2 0x60a003c0070002 0xecc713407f8d52) (w 0xbec01d849d074a 0x39bc645850b0c36 0x1fc1258281055a 0x317412885e10172)) (q (w 0x1da4396875d0e7e 0x38bc04e8e430daa 0x39e431f85fb1032 0x2034432885f10ba) (w 0x4003856d10b2 0x1fe58a80ac800f 0xfb2099c1b712b9 0x59c00f41ad881e))) (q (q (w 0x3f405641b780ca 0x1bbc70c40fd888e 0x132c4ee81008457 0x92e4bc87e08493) (w 0x10ec05f802d101d 0x6544ec40bf8006 0x3134001843b005a 0x17dc57d8194805b)) (q (w 0x137c1f8821684b3 0x5a210bcdff1c32 0x1c5c056811f002a 0x38bc0958127023f) (w 0xa6642c880d10ae 0x206c44d8e2f023d 0xa640968129024a 0x1fe624807e823f))))))) (q (q (q (q (q (q (w 0x59408f8e2d10ae 0x2b400a80e48533 0x11ac073806f02de 0x34c432b82bb0502) (w 0x4a4092881b1b86 0x38b414c82f1025a 0x4d46628165023e 0x1fc42940158002)) (q (w 0x400a856d10ae 0x9a46414015826a 0x5409a8cc500ff 0xe3c23183ea815b) (w 0x3443dc89370202 0xdec1a088571072 0x12407240e7819e 0x25a415d88090162))) (q (q (w 0xbc41868e550d82 0x6405683a101ce 0x1fc362816d00de 0x38bc6e186cb0cae) (w 0x4d4003846b002a 0x1c5c2fa885680ff 0x1fc056c56d1c5e 0x4ac0df824e80ff)) (q (w 0x346c2988cbd0f12 0x442e88571072 0x17bc0b640e5800e 0x5405640e7849a) (w 0xabc325828a802b 0x93c0998648815b 0x49c05680dd07ca 0x123410040ad8256)))) (q (q (q (w 0x2b408fc4e515f2 0x346c62e8e6f05f6 0x219442e88571072 0x2743298859101a) (w 0x540008e2f0d96 0x4b472b40ad800e 0xbc4625812b9906 0x38bc365810b015a)) (q (w 0x39203fc01500fe 0x2102056c86518ba 0x2b409585311bda 0x195c329807f0cee) (w 0x38bc6e1809d0d96 0x3f44324015802a 0x1af40b3849e80ff 0x18fc406885912a2))) (q (q (w 0x10da056c6770236 0x13c05780df17b6 0x1b2c25f81b7003e 0x1fc056401f9c5e) (w 0x400380150236 0x111c05f8dd0809f 0x7ac0c1407f80de 0x19dc06c80ad80fa)) (q (w 0x5b4067801900fe 0x370c32b804f0d8a 0x21640b28015000e 0x15b40008865101a) (w 0x13e405a8498809f 0x203427e814f0c02 0x57c42980cf1072 0x94339852d096a))))) (q (q (q (q (w 0x421d81a7088e 0x346c0038015097e 0x192a03fc11b009e 0x194c17d80b5055e) (w 0x38404e8d310c02 0x2164003807f0cee 0x442e8865101a 0x1fe0278d1b1072)) (q (w 0x13d43eb40af8d8a 0x4441c98945124e 0x34456087b9091a 0x69c29680af019e) (w 0x20e400a80070002 0x19da000c04f1a36 0x20e403f8001018a 0x872000c56d009e))) (q (q (w 0x2a4c08040078682 0x46c07540158222 0xe14032404f82d6 0x291c67789bc80ff) (w 0x612057c56f07e2 0x834151862d0536 0x5940578b670b6a 0x116a05fc0010ade)) (q (w 0xbd42da838b03aa 0x1ee2062c22516ce 0x18b4069829b0ada 0x19dc10682a31386) (w 0x15bc5b380c50b6a 0x58a069cdc30cae 0x267c181811b014a 0x33c13c84690d8a)))) (q (q (q (w 0x2bf42428db1167e 0x10546e18657094e 0x29600083290b86 0x108c06fc2f110ad) (w 0xa8c2fc8d310bbe 0x2743ae8db1167e 0x19dc63b852119de 0x2fc06983f1014a)) (q (w 0x8ea05fc0010ade 0x2bc1128ae513fa 0x405f852902e2 0x2acc72e8588815f) (w 0x2284178869e81a7 0x46c581885710f6 0x17e413e80d302c6 0x303c14b848d1aa2))) (q (q (w 0xe2c2d282770a3e 0x8945b383cb05ea 0x2efc2e1856f02e2 0x2fc29480af079a) (w 0x2bc1e680a50002 0x29600080bf0a52 0x2d840f085b70015 0x14ac54080ef0bae)) (q (w 0x1a22005c56f023a 0xb1431340af8c2e 0x17a461b40bf8c0e 0x77c6a88abf1886) (w 0x2fc1c582c703d2 0x2b940578185095e 0x15bc0b2822517f2 0x67a05fc0010016)))))) (q (q (q (q (q (w 0x275c4be898d00f2 0xc4c36586d30cf2 0x1e66d882a302ca 0x1b4c161897d19fd) (w 0x36c415183130616 0x2fc1f880790cee 0x1e600080a502ca 0x215c4298deb10bd)) (q (w 0x1c8c36a8c310f2e 0xfc403c848d11fa 0x4052800b017e 0x181c14e862680f3) (w 0x15bc11282f50716 0x2fe03c8001014a 0x34e5598e5d0e79 0x34c0b1811b1719))) (q (q (w 0x2fbc51185cd0452 0x2dbc2308465014e 0x2c03c80bf082a 0x1e6000856f014a) (w 0x2964e28525093d 0x218417880891ab5 0xbc400940bf87ee 0x38ac05f88531cbe)) (q (w 0xc4470d80de8027 0x4c05fce2f0d96 0x39b4429401380f2 0x2fe05f856d00f3) (w 0x216a042c08502f5 0xdda069cc3f187a 0x2b6a06fc129024a 0x3962358af90856)))) (q (q (q (w 0xce407082d708e9 0x5a438080e50cee 0x2d1418b8085000a 0x1c5c32b870b05f2) (w 0x217c7178dc3070a 0x203442e88531072 0x12ac0e8400590b2 0xe4c0ea40858b86)) (q (w 0x21426c84db15fa 0x3f65c884da81cb 0xc9419384ab0949 0x4a60448220824b) (w 0x4ae21784a71651 0x2702096c4ab0ff9 0x4ce717874b042a 0x119c34789e7032d))) (q (q (w 0x10bc4f984851632 0x58e2ba810082bf 0x4ca0afc15f137a 0x3774613416580f2) (w 0x60e0cb85f082f7 0x16f427c8a210ebd 0x13e480804e830b 0x1bc6e2894b0f71)) (q (w 0x19dc0a88331095e 0x6de06780e101a2 0x15140a884a70b2d 0x77e3028b5c837f) (w 0x370c27c8657036d 0x85c24a804e836f 0x15f41b8404f8732 0x3c40c142018ae2))))) (q (q (q (q (w 0x2bf449140e981d2 0x1cac2a185c30c56 0x8020c1c3990596 0x330459842018a56) (w 0x9ba10ac41119ba 0x47c43d421d87fa 0x8ee0c7856a8443 0x294c080814d06b1)) (q (w 0x99c073414d9ace 0x312c36286570162 0x64a073cdc317a2 0xcf20c9c41b09be) (w 0x38406e80d704c2 0x91c12080c6849b 0x194c27c828f0106 0x9941274277813a))) (q (q (w 0x69c0028856849f 0x14b441c80e10cee 0xa3c127828c800b 0x69e02381bb0106) (w 0x52127c16716b5 0x4041a08111078e 0x5ac0d3816e802b 0x37020b7c6830d76)) (q (w 0x17ca0d3c0e31742 0x2d446a2427988ce 0x294c56481d707e2 0x9f62118ada83af) (w 0x215c3cb8d1d10c1 0xe341e189268517 0xfc4057429795da 0x309c713848d138e)))) (q (q (q (w 0xce404883ac8533 0x124c24783f70a0e 0x5141cf88228123 0x38dc6db4145801a) (w 0xa8621e815c853f 0xabe21e868f0909 0xbca048c0910e6d 0x4140df42b595f2)) (q (w 0x6fe0cb8c94820b 0xda15cc5790201 0x5443ce403798a2 0x1dba15dc48d092e) (w 0xb0e2ae861f1c3e 0x4d2097c12f0335 0x38c1d7413584d2 0x24e414782430316))) (q (q (w 0x282121c2cd0376 0x21745ad89390092 0x14d42f040a1901a 0xa9405042cd8a76) (w 0x216410689c11afa 0x18fc4e28e2f0d96 0x1f142ad874e8143 0x1214199841b0a96)) (q (w 0x1aec14780cf0912 0xb6604e872d0c7e 0xe641b48b910045 0x16142b680a085cb) (w 0xbce25782d88143 0x2a2c26d806f0325 0x7320c9c3990aca 0x46c0c9405580aa)))))))) (q (q (q (q (q (q (w 0xaa412142f58a62 0x2704106893904d6 0x90e31f86bb138a 0x1ee470580d50981) (w 0x18b2181c2810f3a 0xae614d81df0572 0x40213ec27d10ad 0x4ae0ea87fd0256)) (q (w 0x35615580d50aa9 0xae40ef85b50635 0xc3218ac7bd0f36 0x4dc23e43178daa) (w 0x245c0e081a6826f 0xc5c36580db0ec2 0xbc4122830d0aaa 0x38c0dc828e834f))) (q (q (w 0xfc06185468383 0x4ba061c52b0062 0x70416982d503e2 0x412097c9ab122e) (w 0xa0400981b700de 0x782009c1350142 0xb720dbc5771846 0x29440c841c18b7e)) (q (w 0x2140ea80e5055e 0x60c2a983cd006a 0x4d40e0856f02e2 0x306c07e40358142) (w 0xd601a8bd50726 0x179408d841b09b9 0x2743ae82450d4e 0x39608187f0810b)))) (q (q (q (w 0x2034430816510a5 0x7bc2cc808482cb 0x8242cf40858a42 0x57a0e0c0030732) (w 0x36c399415f83aa 0x178c19d85810366 0x20404383350ab6 0xa6c2808c810b5e)) (q (w 0x1e459781e7119e 0x216443082cf10a6 0x1e7409a8611101a 0x167c1bf856d0502) (w 0xc2c0e081450412 0x370c38b874b0df2 0x57c2df85211c5e 0xa040508135006a))) (q (q (w 0x2bf40e884d480f3 0xca40538416828b 0x1e40c18b6717de 0x208a053c0a1026a) (w 0x13f40e5815b0012 0x7f42308a8513fa 0x16540a28a250a7e 0x1e42b7815f014e)) (q (w 0xd405081350502 0x1f9c09b87d680f3 0x214430885301ca 0xc9401a859f0382) (w 0x214a042c0790726 0x179412a8245165e 0x38bc04e874b0eba 0x281c62b8aed0836))))) (q (q (q (q (w 0xa0404285a51622 0x1e401a85210142 0x2fb423c81e8806b 0x170c0a28c41169e) (w 0x15bc6aa8e771822 0xc941958393006a 0xd6050813500f2 0x14ca03cc29b1b2d)) (q (w 0xa0442b87f10026 0xf3c2b680a10a8a 0x397420289948027 0x218442b89c11c36) (w 0xaa40978988810b 0xbc412281a7054a 0x4c2b68084814f 0x21619983228027))) (q (q (w 0x2fe01a8013017d 0xa6c6d88cbb028d 0xc7c2a180350606 0x3960508135017e) (w 0xe2a097c4e50e11 0xa6c6d88cbb058a 0x1f0c3d980a6826f 0x1e7409b80d50f82)) (q (w 0xa0418f854301ca 0x2fc01a85450b0a 0x1ee2053c0a1026a 0x72430b8db1028e) (w 0xbdc17d83f1091a 0x139439e8e27184e 0x203442c885710a6 0x4d405080a70ada)))) (q (q (q (w 0x396201ac0bf006a 0x1a546b68d330c62 0x19243a589c50eba 0xaa4717863f013a) (w 0x218410689c1054a 0x15142c2880d10b2 0x15b409a86110142 0x83c00986150a42)) (q (w 0x70c6d84013806a 0xc0c272829b098e 0xc7c2a1818310ae 0x4d4009822507e2) (w 0x2aca053c0350142 0x1c2409787c10196 0xbc406a81550236 0x88c3ce85c3014e))) (q (q (w 0x362418f8329081e 0x4c0c18225170a 0xd405081350502 0x29e2b681648027) (w 0x4d400985450c22 0x45c6a840bf8142 0x8dc52389bd0c1a 0x2fc2b78225170a)) (q (w 0x28409a82810026 0x4e01a81a30352 0xaa41fe8b6d0349 0x386c4e0848f0926) (w 0xe43ce8473041a 0x203442c886110ae 0x4c29582e50b76 0x1d0201ac2810142)))))) (q (q (q (q (w 0xd205ec1cd017a 0x4c2c280290ada 0x161401481030142 0x35b2014c0a10026) (w 0x10043a5848f0562 0x2be417b82fb0552 0x27041068e1b1c5e 0x1514406886110ae)) (q (w 0x15b405081350c22 0x14ac17280c30f3a 0xa400982810142 0x4d43088545014e) (w 0x3a1408040298142 0x2ba01ac00d0436 0x18142eb810106d6 0x4740e688f501de))) (q (q (w 0x4c29580290ade 0x4e14080a1026a 0x22ea014c4af0541 0xfa442940a18192) (w 0xdfc1eb83f100de 0x1c3454782330666 0x217c43081bb149a 0x38bc3a5885d1cf2)) (q (w 0x274396863f138a 0x15b40098e430e7e 0x2be0c58152814f 0x2fe2d382fb1ad9) (w 0xc4c4e08269054a 0x1514406885f10c2 0x38bc3a586cb014e 0x180a053c56d0026)))) (q (q (w 0x30e4c58c2708a6 0x10043af83670ea1 0x2db43b280c30076 0x112c30889c105ee) (w 0x1b2c6be8859101a 0x4c42f88611c5e 0xc72053c281014e 0xeba064c34d1c26)) (q (w 0x1d2c6b640cb81ae 0x270471782a505f6 0x309a06ac269041a 0xaa43bb803b04de) (w 0x2704717840107fa 0x169c134891d041a 0x1cb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,14698537099),(2,4746653361939104872796741085421591),(3,8670938105125499658439),(5,75264524660127114785833074),(7,98967590600843),(8,981883686357368922),(9,15772106807),(10,968390482010407065),(11,3691307031),(13,517972787932028935),(15,4442129984661722833908910424055835),(17,8670960626971927199878),(18,990912328974418034),(19,136903090692231),(20,1121516718168154259),(21,1080982120619196528),(22,8338914727846504489074),(23,136351656951838),(24,1058472920454586482),(25,56628540022806),(26,616565172294882412767007105138),(27,8892384612848294764726),(28,8671010164368804855922),(29,3689767689093768347682),(30,1085496716705767610),(31,1058472920454709362),(32,986354844686344214),(33,986406528108871734),(34,5050916749440969185916177377321074),(38,58830448975883),(39,71032472508575397955493910),(40,119309226369078),(41,12214460447),(42,7261719206000008070234621592002630),(43,247613398103517339262421909510),(44,86871888232478),(46,8338914727844826472562),(48,1117024664419942582),(49,54977863344142),(50,463918595677175822),(51,3210102802481504575514),(52,72845898136035275971076235),(53,8892389092256384262289),(54,819741454112309264),(56,131956093378672),(58,264946977058585752973250625553),(60,1121530461325533337),(63,3948067152569081389070),(66,109407246106646),(69,1085496166949920910),(71,16644522166),(72,7464798344880947003146503293952079),(73,6912663594),(74,43985767284767),(76,1085484072455880847),(77,1040449725315358862),(78,420),(79,118207567044679),(80,8855491124144945102947),(81,75264524660127114853007474),(82,238050978553870),(83,131953878057015),(86,36573695545296705414094854),(87,2474019),(93,175932464922654),(94,616565172294882412766738841714),(95,7464223873909345674024313214631970),(96,15053047625036465766440),(97,112434528956210690648670260),(98,75264524660127114584522897),(99,32342455257716895141478406),(100,1121523315238363278),(101,411077715827804150256752676728406389481478),(102,9187564034427402395801),(105,616566985314582368297614721082),(106,508966138366320674),(111,255045873415228714428810911771),(114,4206366614394254057506),(115,34458333727990772433936410),(116,8523364149783419871370),(117,8080583716077814079510),(118,63229099728951),(119,1085496717980836020),(121,19109802600157536914418208046552637446),(122,1020099166066955370942114816029),(123,986336702744485910),(124,54977863344145),(125,6715263416155823685663),(126,8855495625552529277082),(127,927789907588669462),(128,14228750536),(129,13825949727),(130,75264155648675650097758323),(131,8892366588004559020166),(133,11807033228537045106794),(135,12483543070),(136,119311441690777),(140,5050916749138848424991060429242575),(143,118203607146522),(144,8080642258478279213170),(145,8671010166567828144242),(146,9187519000632232583282),(148,986403774699003935),(149,616566985831239838743653875827),(150,1121528812796452979),(152,936862535504150543),(153,4427727540528647626786),(154,16644522039),(155,9187564043224837619865),(157,24696987749),(159,8523382168583599439903),(161,4192877687674134084470198527603607687471439926),(164,1787947744971800582),(166,39050737872673166026963666435117793394),(168,127008090284239),(171,53337545223216151992012019755085152271),(172,819742001720664094),(174,972895731106128019),(176,2914837795464362057750),(177,1121524415823773900),(180,1841990940500246534),(181,157232243359766),(182,157232243359758),(183,130870426294835065087320086),(184,1121528813870399654),(185,9150643533480191475826),(186,1787984033285242952),(187,8892389116448727556210),(188,1824012830304206920),(189,113260167364686),(190,1747451636638908488),(192,11437499269896189689875),(193,75264524660127114852950131),(194,69823103854494864977944598),(195,80273610948643),(200,91819019944070),(201,71032472508593539897548831),(202,98416089710726),(203,124804368777350),(204,111234457600773039487164461),(205,14905419600110310195234),(206,92918531571846),(207,1585386925266173968),(208,99515601338502),(210,1837523629186318408),(213,344078),(214,1085484072321990798),(215,194621209362531),(219,9187519004480456212649),(223,9150666051473898553478),(226,8523328107241766830103),(227,12483739702),(230,9187577556224219463794),(231,15054128486197383323727),(232,9187564043225978830963),(234,136903762043084),(235,8670956116774625615902),(236,7302553858654636807934968194465862),(238,391858252256043039),(239,1121513417552896114),(241,8121098320),(245,1751918947952836614),(246,14943150779228225789974),(250,156546505979483799592708013790430285086726),(251,127008760782983),(254,14832836817),(255,10994736881380184383498),(256,8892389116447519326322),(258,284757040001736913736708644886),(261,247603725516224686323537100806),(262,56),(266,72846414689906435355443345),(267,12987566294214372171863),(268,1058456975187476648),(270,63140763971220427259799655452164890696),(271,130304208887976),(272,8043748803312181567514),(277,106394327491084334876254262),(285,4206335084793312657414),(287,9187564043773251289260),(289,463925743039504439),(292,7933054828629254611086),(293,1035907635733561368),(294,193140409412957761349448032266),(295,463901000269520919),(296,113652235457531251960594505),(297,102816485367922),(299,1058466322915647630),(300,579424250811919991410277793906),(301,102816350888050),(302,1121514519010885746),(303,465521978768795551508016021619),(304,1472695771055865862),(308,991287),(310,208928684867637),(311,7707612789455434058513330266013768),(312,8560117999400060117022),(313,450585),(314,9150602992287317287026),(315,2332742053813523996023376488685590),(316,995412629731557490),(317,950359037580492934),(318,8043618148895813091386),(319,75264635128894884081246356),(325,12987588811661344112698),(328,517972787932479526),(329,74962256293718162583183475),(331,8523382168583600185458),(332,72846303991413845055471670),(333,136903761952921),(334,185),(335,1080983771162066974),(336,986407080079597715),(344,34156176172663297475412002),(346,4206308057152865558598),(347,335897),(348,9187564028380088311922),(349,1040445325590601753),(350,75264192528635952915267608),(351,9187564044872695849074),(352,1121528814205796521),(353,4464621029226359414840),(356,14942272545964605792262),(357,8892389116448727556303),(358,203417369485362),(360,968387729405624455),(363,1837523629521952844),(364,5050854846392788943917650935169062),(370,1080993118353580239),(375,1020173817974285432929531559970),(377,5050852361142391573011155040747558),(378,86446867058562753167286303),(380,50032745373715),(394,41377110011414071529736563980801081360),(395,29058621496),(396,2332739578539273610330769466179618),(398,1121523315238363340),(399,1121528813870309583),(401,47834259308566),(406,544999332760977464),(407,1080990366620844071),(408,1040449725315334286),(414,12027664488512367419398),(415,12027736546106405347334),(418,986403230916870298),(420,522480784801194034),(426,1121531011081502901),(427,1589825646325129230),(430,819739254552182812),(438,986402131404865678),(439,1049459124130234482),(440,8671014676762847412338),(442,98968060395688),(443,31133529438102815655477258),(444,1693419988063158328),(449,1085496716705276043),(451,8892389103251701997713),(452,817072465820229513076147380234),(458,990912328303599755),(461,9150395788766475239538),(469,222657816272968),(471,6125535306748698934758688518455302),(473,1630361895557537869),(474,1121528813869506649),(476,224307083714632),(477,8892389116448593272946),(480,968390482211733654),(484,123323421648806121728303126),(486,75264524642109967228846195),(489,8486470661086244921458),(492,1053958324973297819),(493,70730683825116388485349511),(494,1823976542863245327),(495,21542699096),(496,1058466323184050376),(498,14351814606019314769930),(509,344102),(511,59489240974911546821687636308655530022),(516,17614299410440977953203345825040949275),(517,75264155635160452833616006),(519,132505379938511),(522,132505379938449),(527,517976086736068650),(530,424),(534,50029859618835),(536,118211795902578),(537,972895731307700371),(538,1121520566727778418),(539,222846737750257574251306500102),(541,120410953375858),(543,118211661160562),(544,120410684416114),(545,69520835506141546326319119),(546,1121523864994152632),(547,986406526230118514),(548,8707921672962383143112),(551,2028471242300489109506482273075206),(554,10994750418568285085706),(555,891425031574052344718489354278),(558,98967590625448),(559,8523413693780991590568),(568,1558296054712582170),(571,1540278906820018198),(573,75264524660127114047447193),(576,886458763679773548575596142614),(584,1053925882802675799),(591,1950113616514768910),(593,1837662168725258319),(594,69823546729544850863652978),(600,8043744285425212391538),(602,8670956121173276180594),(603,75264672153005564112339058),(604,8670956116774760177821),(605,819754099772031030),(606,98967926169768),(608,65893319875755051472863254),(610,1558296054712647754),(611,23623073872),(612,1950113616514768913),(613,116562259992721),(614,143617366974359995321851920390),(616,8523382166934332252302),(617,594280739692380548622935375894),(619,8043298378478862458902),(627,136355548889143),(628,63779258458189),(629,389297983337219435691907687651816637612038),(636,2080555022),(637,62129588371516),(641,510075427069897516045801086998),(642,1080984316354281584),(644,8892168412026620747834),(646,36574175471421786637852686),(647,4868347819558284353864306998370330),(648,5301854230),(649,1058472916629209118),(651,20892801482766),(652,30788406132750),(653,29),(654,1085485721588998279),(655,9187564044875917443254),(659,194621209395299),(660,15705333875),(661,129208120270962),(662,15705358563),(663,15436898419),(664,1288077325875011610),(670,1067469673812541582),(671,1085495068377948360),(672,1080950781651943454),(673,9187564045424532250829),(683,75264524660120517112094834),(690,1058466322848104590),(692,510086306516632160042480091190),(694,59),(711,517973337956999210),(713,58830449360938),(720,66528171720760),(725,8782565635006407006921443971874822),(732,1058458625931436205),(755,134705409843314),(756,134705409581170),(757,75264155635162102235725938),(758,124808731189362),(763,124258908258418),(770,136905641074802),(772,9150643533480057020530),(775,136355885252788),(778,1058470171944542394),(779,1121528812863619241),(789,1058466323519627468),(793,2028377149487147582856308617043978),(798,54980883267615),(799,432),(804,14315123789751604543522),(808,15089887040847405711394),(809,3449143),(810,62129655578684),(811,3514655),(813,35063091961364546388115530),(818,11031603344631304355874),(821,1121515066619011186),(823,13208337187767973437495),(825,120410617782426),(827,14362820694),(828,3383583),(832,508963937866530830),(833,3547423),(834,75264155662188648540119154),(835,277331515939561726010775109666),(842,3186987),(845,3350827),(848,29922832695026112912244742),(849,136353267761230),(856,481935193209561117),(858,1121528812594897041),(861,3547447),(862,986372986695770134),(866,2080587798),(872,1441238752646594590),(874,3547457),(876,12175256457150223441930),(877,3318087),(880,80273610948709),(882,711649014735487006),(884,1035908187906162790),(887,1080977172481056822),(890,8486430102296889712670),(892,3514703),(897,282277532887434866873424109578),(898,927841589400092687),(901,3514711),(902,1630365194696540234),(905,3514715),(906,1080944184179867760),(911,1657386792527913033),(917,1085494517682487497),(918,3449191),(919,3481959),(923,7584022607),(926,1121528813869301820),(927,3416427),(928,9187537018878160076914),(930,9187564044875917033643),(932,1116972981198831736),(942,3449203),(943,720976),(945,1058460275534078091),(947,1053922586415644778),(956,66528171753532),(957,12617969311018801094687),(962,7785513052),(963,720925),(965,12618090910408166268950),(966,655389),(974,14362787926),(977,9187514494833447780466),(981,190229135450138),(983,175932330672152),(994,63779392602162),(998,8080619744874296107022),(1022,1121528812863561843),(1029,819735405792378934),(1031,837749804301860922),(1032,12618090908207934595091),(1036,63779392733266),(1038,981864992377716826),(1043,1288077325875011598),(1049,136354072559709),(1062,45),(1069,837768498281513018),(1091,927827845169397776),(1093,846816880043695580120248672326),(1099,1049465171377447046),(1102,534855082268526168386226962446),(1109,1035926881885814886),(1118,8043748803866770071667),(1124,9150666053128802877545),(1125,986407080079966322),(1130,113813011112078),(1131,1612416773058781282),(1133,3383655),(1134,2941249),(1135,176473696845846),(1139,1058472919313989746),(1143,1058459725644046478),(1145,3449209),(1146,1058473471284658290),(1153,886437913989574825051809439842),(1164,1080950781651853342),(1166,7584178256),(1170,3800421136337516027918),(1171,990912328974811250),(1172,972895730972352647),(1179,968391028141899890),(1180,166033168457770),(1185,114363101986887),(1195,32987429388305),(1196,842271545871089778),(1199,932356183070220359),(1205,4026843150),(1206,30788406132753),(1208,1121523864993988761),(1210,544998783005163580),(1214,3514721),(1218,3481935),(1219,50033617788953),(1220,3375164),(1223,707150362641645626),(1226,837756952401887248),(1230,1040449725382910154),(1232,3481903),(1238,11843201539279130247199),(1241,3449175),(1243,539769060099315557196938428422),(1247,66526627987487),(1248,60),(1250,3547439),(1251,1117010367546597430),(1253,3416445),(1258,1062978720179241074),(1260,1017933926738837618),(1263,355825057190371350),(1268,8486484121853924925523),(1269,126034796857422979273547858),(1271,8633787858466026315806),(1272,1017933926738862194),(1277,62129387044944),(1279,1058466322847948881),(1280,62129387012176),(1282,3481969),(1286,1040445877024596103),(1288,128657693171867),(1290,129207784546474),(1291,1035947773277192231),(1292,1121523865396904051),(1294,1040455772025569414),(1298,8117553800061971415155),(1302,1116979576859156510),(1303,986406525491798130),(1305,1117021357562339383),(1312,113260302041103),(1313,43433259687958),(1314,56628540162062),(1317,936862531476611143),(1318,1612345298024710199),(1320,129207784136843),(1323,71032952232058840738758770),(1324,21475827767),(1327,1040455773166624934),(1331,986406529451647123),(1334,8523413693780991590534),(1335,3481963),(1339,1085496717980688557),(1341,1058470171944542378),(1342,810742502202261534),(1344,1058473471284396146),(1345,131955220938833),(1348,65289927304997659861041304),(1351,202317723689040),(1354,986406529451376754),(1357,1080992567254687822),(1366,157235464626198),(1369,14631010397),(1370,136903694032953),(1371,9187577558973267247304),(1373,1035911480870232088),(1374,8634112154473641828406),(1376,986407080079573106),(1377,1085496716772851885),(1378,124259646742642),(1379,1017933926604423282),(1380,1058466322915647686),(1381,819734300642762767),(1382,963870386419859479),(1387,157232243326993),(1388,1080992564033462302),(1389,6107578442),(1391,1099007517198532722),(1393,21475295261),(1396,1040449725517127830),(1397,190221619118106),(1404,745560),(1405,1053963273782313099),(1406,9187564043225643245683),(1414,1080993118353195178),(1415,27649777741),(1417,65289927304997658451706002),(1422,114363102478471),(1423,1116991675178483832),(1425,968389382498762887),(1426,124259109585010),(1429,128103306305670),(1430,8486466158589753508040),(1434,1121523315976364201),(1435,1121520564311597170),(1436,1080950781652107279),(1439,1121530463808970968),(1444,119857371389982),(1446,124806650757288),(1447,1058466873409683661),(1452,508955141706342422),(1453,6912663566),(1455,986403780672577675),(1460,21475287065),(1461,1085496168627699916),(1462,1842027227269890082),(1464,8120885328),(1466,134704335847539),(1467,1085496716369961130),(1469,128654740119690),(1476,1116992770998689846),(1477,579425459663930110651060027592),(1480,1080993118353596618),(1482,1080993118353457354),(1486,1099002568590942322),(1490,986407080079450226),(1491,8670960626971792859293),(1496,6125540270296067348021251699720226),(1497,1058466323049701515),(1499,931039717331005828323848421448),(1507,14905419605058649391138),(1513,990912328638914717),(1514,1085496717980950733),(1516,8892141388778314014750),(1517,2621469),(1521,127008761258150),(1524,616566986015657720641381187614),(1530,517964540790104090),(1538,9150638968851158327395),(1544,1085496718383489169),(1546,1085496717980852429),(1550,1121523315976560841),(1552,927840490828922958),(1555,753752),(1557,1035941176207327271),(1561,1121528813870399704),(1562,1080993112984207494),(1564,1612416766616059942),(1565,108208048433055081739894822),(1566,1121515066753458290),(1571,129758144053347),(1574,1017933924591100018),(1575,157232243359761),(1576,1085496168560664777),(1578,11142887389289694806030),(1580,990912328639144093),(1583,9187537021627811831922),(1584,9187564045425673175154),(1586,1044962122311327951),(1589,1121520566459342962),(1594,9187464955233519591538),(1600,7584153680),(1602,986399381619105906),(1604,10402127886),(1605,13208413748962376736809),(1606,7896044219949998620695),(1609,8486186851288941322263),(1614,1085496168627699915),(1616,1058460275534569670),(1618,1117019163639873575),(1629,1121523315305160857),(1630,11437373169657520111647),(1633,1121520564580032626),(1634,5301854234),(1638,8338910223695174844530),(1642,199018785882147),(1646,1085497266461343889),(1648,23623065688),(1651,990912327095312498),(1656,101712409624655),(1659,544997684231733304),(1668,7637771781922016583734),(1670,1116972981198831730),(1671,9187537010630480781426),(1675,1288079523287638030),(1682,465522895143708307142464802077541291606022),(1687,8670960626972531286130),(1688,491576),(1689,11143175551487534530598),(1692,123617129618052973334986786),(1699,113813010571345),(1701,1058466322915647623),(1702,1017931725836279922),(1704,1121530463808970936),(1706,1085496717511073962),(1707,1117012560395837527),(1715,1058466322848489614),(1716,14020043469356679004211),(1718,7464223873909382567510261274869794),(1719,30238650343438),(1720,487304290122605574901487157182466651111458),(1722,119858981961782),(1725,936862535503691847),(1726,21475287081),(1728,113260167282749),(1729,13208332681419566997559),(1733,47834058006550),(1736,1121528812259319953),(1737,1504245711217672223),(1738,20892801482769),(1740,8855256872091256086551),(1742,3210102802481504575502),(1743,1116992772810154000),(1746,175937967849584),(1748,981871590655295518),(1750,15089981642829000548386),(1752,1121528813870317752),(1753,12027736552154121953286),(1754,391843957598109727),(1755,119857371283486),(1757,1117005969499996217),(1761,428),(1762,8043600154838469697559),(1763,13208386729564038815799),(1773,136349911810141),(1774,113260167405646),(1780,1058470170803527819),(1781,481935193209561105),(1791,193522167414871),(1796,1080981568514555993),(1797,963872585039945786),(1798,203417369329699),(1800,8120918103),(1801,113813212414094),(1802,100066162507830),(1805,745552),(1806,7852630096),(1810,72544220164525770350887084),(1811,753744),(1815,413),(1818,2066283055127776673814),(1819,1080977170870444062),(1822,23623073880),(1823,16644489368),(1825,416),(1828,1035927979517337616),(1829,1116992773749678110),(1830,1117024661197946937),(1831,136355549462640),(1832,1612345298024603689),(1837,1080977170870697999),(1838,12483526717),(1839,119860592615502),(1843,1058470170803470504),(1844,8486322015906839584791),(1847,175929981108279),(1852,8634112156672665083962),(1853,1360145918250672183),(1854,21542699088),(1855,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a08bc4af02a1 0xd0c08040a78ada 0x4be0f98938823b 0x1f2417982430f39) (w 0x271414081bb1cf6 0x1d7412282cd0c7e 0x51615582a3013a 0x3b40a3ca5910c9)) (q (w 0x38bc36582810216 0xaa46b8410b8026 0x4bc10682a502a7 0x217c73c885d0376) (w 0x29c2e0880d10b2 0x274396863f138a 0x51418b41558026 0x18440aa80ed1172))) (q (q (w 0x3b6009863f0216 0x12bc33586b510b5 0x36443ce87b9126e 0x33c00280e101a2) (w 0x4264816f0f2e 0x18fc07680a70502 0x217442c880d0026 0xccc61c8c9c800b)) (q (w 0x42e20781ad07d6 0x42c429807b1329 0x270472e8c5500de 0x143f8814703be) (w 0x38bc36580a70502 0x1ee4151809d0e5a 0x3b40dd820d0556 0x4c42e863f138a)))) (q (q (q (w 0x103c08c40058ada 0x302076c43500f7 0x12346d840c196da 0x2f4c18541198546) (w 0x1e1c57c87d710ae 0x1234628853f0bce 0x8341518db11aa2 0x29c28f85290ade)) (q (w 0x4c09a8281000a 0x14a428f40058ada 0x65c0c881708027 0x2be438f821c814f) (w 0x215c2d384e51c36 0x216442f886110ba 0x4d671787770e96 0x4b40ea84330201))) (q (q (w 0x5161f88a4a825b 0x23a000c001021d 0x5f2000c0010612 0x2ac56d81eb089a) (w 0x1d8c1f5880f06fe 0x2be470d836307e2 0x1f4047c859101a 0x2c3c3cb806f0106)) (q (w 0x215c71780f900c6 0x203442c88610fe2 0x1854000830b004e 0x5320a3c56d0a5e) (w 0x23c42b898f096a 0x1bc041807d11de 0x18c58787971cba 0x9c71780f91382))))) (q (q (q (q (w 0x216440680010616 0xa2a047c8610fe2 0x1bc04680a50e46 0x51c047408d90b2) (w 0x59c079408f8ada 0x215c03182050106 0xf3c40688590fe2 0x2b242a78a1881e7)) (q (w 0x309c713848d07e2 0x18541cc802309be 0x23c000830b004e 0x23420580968047) (w 0x19dc18e8105071e 0xc2c01387f101e6 0x23c2a285850002 0x3332011c56d0046))) (q (q (w 0xe3c1ce831d032a 0x307459b80351cce 0x8c2958123166a 0x41858027011e) (w 0x2ac04180c68047 0x203c0318e51083e 0x216442f885d1cf2 0x2704135809d0e5a)) (q (w 0x2714057856d041a 0x1414011810f0c7e 0xc1858001004e 0x66c2ff8178806b) (w 0x7cc3c2871f07fa 0x27041358e5109ca 0x215c20f85a7151e 0x218442e8e79041a)))) (q (q (q (w 0x15b4057885910be 0x2743a589c50e5a 0xd40118e2f0c7e 0xbac17680de806b) (w 0x27040fc80e707f6 0x203c37481870dc2 0x140018c4d0ece 0x2362968001004e)) (q (w 0x15b400086110269 0x9bc71e408d811a 0xff44be89cb011f 0x27ec3aa874d0802) (w 0x2c3c04740978b8a 0xc2a047c7170eee 0x43c01a8023011a 0x23613580be806b))) (q (q (w 0x217c4308311041a 0x1d2c36585450c22 0x18fc4e280af1c5e 0x8c01a856d0002) (w 0x14bc60a812c8047 0x2cb41bf827c806b 0xe0c40780350cee 0xfc424687970ffa)) (q (w 0x215c70d8af901f2 0xc2c013880d10b2 0x429780230c2a 0x1bc05240358ada) (w 0x1e5c2088903017f 0x216442e8e7901f2 0x1cb431f8023101a 0x37e2b68035013a)))))) (q (q (q (q (q (w 0x5d422685ff13d5 0xd8c1d984070dfa 0x3e470d8af909ca 0x216442f8e7910ae) (w 0x15b439f83cf101a 0x37c01185c11c86 0x2fc1f54035806a 0x3e43cb8411193a)) (q (w 0x2fe40688590c7e 0x406fc56f0ada 0x8c01a818301cf 0x382c26040f38002) (w 0x11ec2b68677191a 0xd418f830b01e6 0xd407380010046 0xe6402240358046))) (q (q (w 0x42ab862b0c2a 0xe1a022c0230616 0x1e5c61e80d30a12 0xc2c61380f9091a) (w 0x216440680010046 0xf4022885709ca 0xf62b680350046 0xb6296802d01d9)) (q (w 0x97421882950909 0x85430288970c52 0x123442d85090d6a 0x3e457c857b0f2e) (w 0x203415f8027017e 0x8c016885710b2 0xf401a80010616 0xeec63040278ada)))) (q (q (q (w 0x8c01380df005b 0xfaa000c0350002 0x40874023993a 0xc2400281c68003) (w 0x3542000c001000b 0x2102013cdb1096e 0x2ad464040359c36 0x20d4099403d841a)) (q (w 0x40a022c3f703c6 0x6002810f0002 0x22fa002c9c715f1 0x28cc1bc40bf883e) (w 0x1da442488c31192 0x2fc46340d39c5e 0x37e1298000817f 0x2073c2030001))) (q (q (w 0x256400040ed840e 0x40e0a5800081e7 0x2082c1410001 0x4e4000410f827a) (w 0x4b617380008247 0x2099c56d03fd 0xc1c0004135860a 0x4f616f80008273)) (q (w 0x20a0c2e10001 0xb6c000414785c6 0x53612d80008297 0x263a0aac3010001) (w 0x3214000415b8ada 0x5965af800082bf 0x20b8ccc30001 0x2ecc000417598b2))))) (q (q (q (q (w 0x61e2b68d3282fb 0x20c8cce70001 0x15b44db41958b72 0x69e2b684368347) (w 0x20d6c56d0e05 0xe54000406b80d6 0x1d62b680748383 0x20e1cde90001)) (q (w 0x29dc00041c78972 0x72e6a680008393 0x13aa0f0c56d0999 0x15b422a41e78ada) (w 0x7ae5d3800083d3 0x16aa0f8ca670001 0xac00041f98ada 0x612f80008057))) (q (q (w 0x5ba00fc56d003d 0x2af42f2416f8ada 0x2c606b80b10166 0x1744f882750735) (w 0x1254161405d8876 0x1fd43ff88071c96 0x2b1457d41ff9006 0x2e7421d805d0c1e)) (q (w 0x2e242ef420393e2 0x301445f4207957a 0x85620f88468413 0x76201ac6ef0069) (w 0x7661f2824d0e6a 0x86e29d85390f09 0x43e08781230341 0x48e01188d707d9)))) (q (q (q (w 0x854425421d8a46 0x56436842159092 0x181455b4159900e 0x89621188188447) (w 0x195c0b680190d89 0x108c0ee42439b86 0x1e744458d57138e 0xc3a0eecdc30e16)) (q (w 0x13c44ba4245935a 0x94e42787d5138e 0x20f442086b10fa9 0x369212ac7ef1092) (w 0x19e450286cb0b92 0x24e4221425b8cfe 0x18212fc22f0462 0xe2213ac52f05ca))) (q (q (w 0x17ec37983dd09d2 0x285c328819b00fa 0xbdc09d8231194a 0x2704057822f05f6) (w 0x10944d08e2f0e96 0xbc03083cf1c9e 0x39c22e81d304ea 0x852118c1ef0b0a)) (q (w 0x2fe06980bf04d2 0x5b2118c1ef0462 0x171213ac4f9049e 0x16940cd827d83b6) (w 0x4ec2ce8b0d041e 0x169c13e80c68503 0xf7414080d3017e 0x127c00080830156))))))) (q (q (q (q (q (q (w 0x2bc174826b0276 0x1d2c4d089c1041a 0x38bc212863f005e 0x8c672782310a5e) (w 0x8b400080ab075d 0x19940c3427d83de 0x7a2145c2110503 0x2702109c2130cca)) (q (w 0xb240cd4295875e 0x1b1417d82af913e 0x24e412f801705ca 0x1b2c6be89c107f6) (w 0x18c041820d054a 0x2bc717874b0276 0x9f412fc4251342 0xba415280630106))) (q (q (w 0x8340578d7d0276 0x1d2c365852f1382 0x9f621289a11c5e 0xff41bf81f50989) (w 0x2e5470d84e50802 0x1c1417288ef1082 0x1e54037808300fa 0x202442180f900c6)) (q (w 0x370c389852f04fa 0x9f634a813283eb 0xbec17b86490092 0x27046be822f0466) (w 0x1fec3ff87ef0376 0x1b2c4d081f50fd6 0x7d62c28e2f084a 0x215fc08d1171)))) (q (q (q (w 0xb0e1d781ef0156 0x20c15f81bb1272 0x4ec24f82e9054a 0x270410680af1afa) (w 0x38bc3a586cb0c7e 0x1c12166c4251342 0x8b4148806f028a 0x21240318a8f0e1a)) (q (w 0x210c4238abd042a 0x390c39f82cd1012 0x1fd20a2ce2f0e96 0xf44119837f0262) (w 0x2a3c386833307e2 0x20040dd89ef0522 0x26840a287ff0fde 0x38bc212873f0e96))) (q (q (w 0x4c630881f51c86 0x51612082a50511 0x1a5c4e082fb030d 0x2e541bf82f90292) (w 0x1f417288ef1146 0x9d40378e5b0106 0x20b407c87a90b0a 0x10944d088af1006)) (q (w 0x4bc0a9820c83eb 0x7d40a9c0a11182 0x26843978653028a 0x370c212809d0cae) (w 0x22bc42588bb065e 0x18442978131105a 0x8b405241318462 0xb3620883ec8463))))) (q (q (q (q (w 0x1e74066c2c70199 0x195c13a42cf8f8e 0x213435042759b86 0xdfc19982f90a9a) (w 0x104445383eb07da 0x1eb40a281d30aca 0x1dc1348b1f1112 0x1bc041808900fa)) (q (w 0x14bc0e481bb04ea 0x194c212872f0262 0xd9c06042d3813a 0x74c2d0861b0183) (w 0x22ac2fd82ad1cde 0xb4c41288a9117e 0x170471786cb0ed2 0xb4e29781310392))) (q (q (w 0x39bc30d80c10c39 0x30615686cb0ed2 0x292169c2d3005d 0xbe216ac63f1086) (w 0x104442083eb06fe 0x20c38280ad0aca 0x3e43ca82d500de 0x202442187ef109e)) (q (w 0xa22169c13105a6 0x186a153c241054e 0x2c415680ad0a6e 0x2743ae8e2f0ed2) (w 0xb6e13a80830bf6 0xb6a16ec4111285 0xab41468289031a 0xb6e0dd809d0ca6)))) (q (q (q (w 0x1bc04482cd1111 0x29345ad87ad0666 0x22d441a820901f2 0x826212872f05b6) (w 0x824166c269117d 0x16b4025820a85b7 0x29142c785930036 0x31c00e8b5a8097)) (q (w 0x178415382470096 0x27bc0dd8c8b149a 0x1ffc51688071002 0x1cbc16d87eb0ff6) (w 0x2743ae8653084a 0x18e41db844e803b 0x2e40f082670ef2 0x6f401082908417))) (q (q (w 0x13e40b6804d0416 0x17843bb8dc30cae 0x1cbc128809d0eba 0x867178769084a) (w 0x5a413383b90ef1 0x84041807d03c2 0x21242f082510172 0x81c55e884f1712)) (q (w 0x202442188470fde 0x1da4397875d003a 0xb4c7178425013a 0x75416c40218262) (w 0xa3c15180e10f3a 0x27432981bb0512 0xcf40ed8cbc809b 0x29342a4845706c2)))))) (q (q (q (q (q (w 0xccc61d40b98376 0x754242848916ea 0x6ec06780e10f3a 0xfc4208819e837b) (w 0x156c222879c833f 0x1094397854b0646 0x15940cf83ec83c3 0xaa414a420780de)) (q (w 0x1ce437580b90a6a 0x18442e083dd02d2 0x2244d0807d0106 0x134120824704ea) (w 0x109439781bd051a 0x6340dd809d0ca6 0x344167420b809a 0x370c32b84f9104e))) (q (q (w 0x22046c887a48483 0x904128c08900ee 0x3bc0e4820b1156 0x3be29781310042) (w 0xb0a105cb5b0ffd 0x51418883fb05d2 0x10944d08e2f0d96 0x1fec3f5809d0ca6)) (q (w 0x29f400c824183a6 0x1ffc10581bb0392 0x66297813101de 0x364412080730f1d) (w 0x29045ec823e80e7 0x6414682a300e6 0x15ec04e86530416 0x3bc3ff8a7d0376)))) (q (q (q (w 0x4c4010852f0392 0x1e9c16e81e08033 0x1bac05c85230bba 0xa8c1ee81690e72) (w 0x134146818d048e 0x1704085832b037a 0x194c212872f0c22 0x20c03781bb013a)) (q (w 0x1ce03b807d0112 0x99472880c70095 0x1b14146828f016a 0x371c148836103b2) (w 0x220c43e88130a46 0x20c044807d00e6 0x18442e081bb04ea 0x27432984250e5e))) (q (q (w 0x1e940bf8e7e8097 0x18a415180f91a62 0x1f1c257848516ea 0x209c06780d10f3a) (w 0x20946e1865709f2 0xe9a039c04b1152 0x2cac08a83590542 0x40548009001a)) (q (w 0xcac113821f0452 0xfac1f680230b9e 0x22c20882370d6a 0x94444087a51156) (w 0x1cc037808900ee 0x106c40c40018096 0x16342798e1d09b2 0xfc41bf8db700b2))))) (q (q (q (q (w 0x1cbc085821d07de 0x27bc400842514de 0x36da006c06f0ffe 0x16942e984130256) (w 0xf5c1ea879d0b1a 0x29043fa86f517b2 0x156c1998b5b001a 0x27bc0dd8dc7149a)) (q (w 0x29bc00087ff1002 0x8400c84250e5e 0x1c1416a40018262 0x3e43ca8d910033) (w 0x210c40481c90976 0x104410e404b8fde 0x1ce03787051596 0x1cbc025884905aa))) (q (q (w 0x442387ef084a 0x6098852f0042 0x97a010c1a91619 0x6ec0fa404b8a5e) (w 0x12c45d8dc30cae 0x4297802103de 0x22e13e86488097 0xc4c154828b045d)) (q (w 0x1ffc0dd80a99382 0x98c02587eb0ff6 0x268471786cb0002 0xdda025c585084a) (w 0x7bc1bf822f05f2 0x21040108b9505f6 0x1c14565856511de 0x2704031806f00fa)))) (q (q (q (w 0x202442188470fde 0x4131852f0096 0x932010c4251342 0x93413b404b86c2) (w 0x7ec0c585610c7a 0x1cbc6e383610a6e 0x2d60dd8291084a 0x2fe06980bf09ce)) (q (w 0x84405a807d0115 0xaa41178b5b0276 0x1b2c4e08313015e 0x10944d08e2f0e96) (w 0x22bc0a9408b8376 0x2fc308808b105a 0x1cbc4d082630376 0xab415f40b5884a))) (q (q (w 0x209445d89c10626 0x38bc3a586cb016a 0xa3c05985e4816b 0x2d6c00d80c7048e) (w 0x6ec6e38561045e 0x1ffc401880113de 0x268413180b50ff6 0x1d7432984250e5e)) (q (w 0x35ec148401b813a 0x1c3411883f106fe 0x1bc3828215151e 0x212c55e884900c6) (w 0x202442188470fde 0x1d2c53780210036 0x471784250c7e 0x863fe83548037)))))))) (q (q (q (q (q (q (q (w 0x22040b58565055d 0x6cc00b806f05f6 0x270402986570372 0x98c6e183fb0356) (w 0x1ffc45488250002 0xa6c01080788167 0x8413987c68043 0x14bc05981ef142a)) (q (w 0x1e6166801b0002 0x1bac39d8d690171 0x91c096816905d2 0x28542d2804d047a) (w 0x24c0c581ef0b3a 0x1cbc71787770a5e 0x20c04e8653084a 0x184413a807d0112))) (q (q (w 0x13603c801b0b82 0xaa417d88b50501 0x62c10689c104d2 0x10944d081bb0126) (w 0x35c0c040b38b0a 0x98c02680b2816b 0x1ec2026c0790002 0x7bc1558a150042)) (q (w 0x42978093041a 0xbc02680790036 0x1a640c3404d809a 0xbe4164837700f3) (w 0xfac272837f08e2 0xbec2b284111082 0x1bc041807d0e0a 0x3e405289c10f2a)))) (q (q (q (w 0x210c404858504c6 0x370c389863f0fde 0x6c00084251342 0x18ca026c04d108e) (w 0x13e40f981fb0366 0x10944d081ab0466 0x146c155824a8167 0x2cc03b87a5041a)) (q (w 0x4454882504c6 0x2ce02688b90ffe 0x148c09982110621 0x1a5c375873b0172) (w 0x20c044814902d2 0x18440dd85c1016a 0xaf2024c0490316 0x2e610682a30556))) (q (q (w 0xccc00686f50f3a 0x20046e382910ab6 0x1b2c0498b5b0092 0x194c212872f1c5e) (w 0x7405981bb013a 0xdda006c01b009a 0x13e40fd81f30162 0x10944d081ab0466)) (q (w 0x1ca00ec09d0eba 0x21243f784250e5e 0x211c4218263003a 0x13400688490fde) (w 0x1c12000c0010036 0x2006c06f0aca 0x27a4033401b9912 0x39fc0ab8310803b))))) (q (q (q (q (w 0x1e7428e810f0fc2 0xfb444f8333003a 0x1dc3d2841104ae 0x17042c2801b00de) (w 0x46c6628881104a 0x17ec060401b8002 0x322412888bf1c5e 0x22a400d88ab03a6)) (q (w 0x14bc0e485c1104a 0x9ec242401b8002 0x1eb200ec1d505a2 0x1dc3c887a1015a) (w 0x2b428d87e8809b 0xccc526818f0a6a 0x104428e83ed021e 0x294460a801d009a))) (q (q (w 0x1cbc13a806f0486 0x1b1406b80cf084a 0x51c50a401d8236 0x204c05688890042) (w 0x331400e887d0f7a 0x35c068824304ea 0x229a00ec11b0d8a 0x63c29a80ad15d6)) (q (w 0xfac199837f149a 0x134208825707da 0x1bc1218c15037a 0x1cbc6e1871304ea) (w 0x8636280d7084a 0x308405680cd1111 0x8443e87bd1026 0x34406b879d003a)))) (q (q (q (w 0x9d4362824301c2 0x408d8cc50036 0x11c200dc52f0392 0x29ec1bf87f91692) (w 0x14bc000811b0b46 0x740f78092803b 0x4ac0ac401d8ffe 0xe8c03281050f3a)) (q (w 0x7bc50a85a306fe 0x14bc0008a51148a 0x743fa8e2f0d96 0x6c3ff8dc30e26) (w 0x13624084768043 0x36c0b481cf0945 0x134032c7fb0fd6 0x19e3fa87ff0dea))) (q (q (w 0x28542d1812b0745 0xbc2978a51028e 0x20404380670f3a 0x194c00e87f50042) (w 0x1c2c389897d0e5e 0x6c6e18425013a 0x1eac420401b8002 0x5b4037825707d6)) (q (w 0x1e5432b87130822 0x331407c8dc3107a 0x6c40488430fde 0x84a00dc0010236) (w 0x35412f8d7d05ee 0x209445488bb1382 0x7671786cb0b0a 0x27041ee82fb00f1)))))) (q (q (q (q (q (w 0x10944d08585015e 0x195c0b686c501ae 0x740dd811b1b86 0x46c297816d00fa) (w 0x6c6e186570002 0x6ec0a280a8803b 0x743f587fb0ffe 0x268471786cb0b0a)) (q (w 0x7604e8653084a 0x23bc42087ab1729 0x1bc3828acb05ca 0x202442187ef00c6) (w 0x6c6e18713003a 0x6e000811b0a5e 0x35f41528285075d 0x22a400ec3130622))) (q (q (w 0x1d2c0484021904a 0x1522033c6f912fa 0x20b40508a4d0096 0x12e0dd84250e5e) (w 0x268471786cb0041 0x46c3628243084a 0x82402480928043 0x10943978e2f0d96)) (q (w 0x195c010816d0ca6 0x46c36280b11b86 0x400d809d0eba 0x12c0a2808a8093) (w 0x1f401081bb0092 0x3314362816d0162 0x370c32b80010236 0x6c04e875d0ca6)))) (q (q (q (w 0xe9c0ba80588093 0xfc402f8a1107b2 0x12e1f78e1307da 0x1bd43ce80b9005d) (w 0x156c5ad806f0096 0xccc212872f1b8e 0x1ffc0dd88010522 0x12600d80010092)) (q (w 0x171c1bf895f0a99 0x8542d3870d045a 0x1cb4717874b1096 0x2af4721873f013a) (w 0x12e0378849108e 0x1bc02584110245 0x33140b68795107a 0x2af43f78847189e))) (q (q (w 0x274341872d0092 0x400d811b0c7e 0xcc443e801c8003 0x14c406780d70f3a) (w 0x224041806f0d8a 0x2bc3418e2f0d96 0xa4a00dc63f138a 0x814451401d8192)) (q (w 0x1ce40cc819a8093 0x71202cc2c90097 0x18fc34186c50a62 0x1ce134888880bf) (w 0x7dc53640798112 0x5c119401d803a 0x20446d9877a8117 0x12c36d83dd084e))))) (q (q (q (q (w 0x27143a580af0276 0x38bc15482a50e16 0x8344e08dc30c7e 0x22a048c2690106) (w 0x24e31f84f9138a 0xa0c0f78c470bc1 0x169431881ab0466 0x271406a820d1382)) (q (w 0x28604e875d0c7e 0x151404987eb1006 0xa8c18940b18002 0x2b8c3ed40b392e2) (w 0x2bf46d881750546 0xe4c51240b983a2 0x2fe14d84b30a7e 0x108c3c583b50bbd))) (q (q (w 0x2ce2b780b28183 0x1b5405982730f61 0x36c2059c0010c7e 0x1ec410682a3017e) (w 0x1fe205fc56f04e6 0x370c38580bf0182 0x14843fb809d0eba 0x2cc1e6808b017f)) (q (w 0x431f89c50162 0x22e049802f0126 0xf7414180b70f89 0xa94318819b0152) (w 0x1b544e285b10552 0x6c06a820d1382 0x21f42a28e5b0c7e 0x21ea058c0891026)))) (q (q (q (w 0x7541f880b91c36 0x42b78c11018a 0x2de31f86d51482 0x21ea060c48d01fd) (w 0x2cfc05c85f9044a 0xf3407085210182 0x18fc36a80b70f3a 0x161404580890162)) (q (w 0x2c604580790002 0x184418882fb05dd 0x1d2c3fa87eb0a8a 0x18fc36a8e5b005e) (w 0x2fa05bc0011c5e 0x2cc3fb83cd00ca 0x370c4be80870102 0x2c405b80010fea))) (q (q (w 0x196058802f0116 0x396c4098a9b01a9 0x42a280930112 0x123444e408780ca) (w 0x229c4198385184e 0x147c03c80928117 0x1942948001010e 0x200c56c80d480f3)) (q (w 0x21e3f580010a8a 0xba049c07900ca 0x404980b18a3e 0x19603c80650a52) (w 0x106c2f282870465 0x1e7400e8ae90a42 0x27143ae80cf01c2 0x1e631f809d09f2))))))) (q (q (q (q (q (q (w 0x194064809b1c7d 0x242049c06f0002 0x1e740248091879e 0x59c05785650126) (w 0x18fc00d89c50236 0x1e403783cf0a8a 0x79a024c00100ca 0xfc40d8878d016a)) (q (w 0x1c541a88a0d0ab2 0x195c25f800300e2 0x1c631f86bb1b86 0x228c50e84230109) (w 0x24459c807107b6 0x1e744e28167015e 0x14a400e863f0036 0x1e403780830092))) (q (q (w 0x7600080650a8a 0x1260cd80dd0591 0x10b419f8e0d04c1 0x7746ab835f08da) (w 0x1e7404e875d09ae 0x4442fd87ce80e3 0x103c2908ca11032 0x22f420d845914da)) (q (w 0xd340a8831f15d2 0x344070879d0596 0x19400e84f9019e 0x146c0d140798002) (w 0x1e7440884770846 0x81c2b280930666 0x1c2c4be811b02ce 0x19400e8dc300be)))) (q (q (q (w 0x20c03e806f0002 0x283203cc07900ee 0x2163d687490822 0x376c3a489ff098d) (w 0x117a048c003009e 0x24e52f8c6503ca 0x69a059c0411185 0x12fc04280ab0a36)) (q (w 0x2cc66a80410006 0x1cfc08d836d06fe 0x1f40378e4300be 0x38427c80770106) (w 0x147c29480930f3a 0xf3c038405f8a52 0x20c03e879d01c2 0x147c2a284f900be))) (q (q (w 0x24c3ce80e1003a 0x403280790a52 0x1fe40eb8918803b 0x5442468af90ebe) (w 0x1bc46a405f869a 0x151405d80a1038e 0x431f86d50fd6 0x200c0328399003a)) (q (w 0xa0c1a44071803a 0x83417b86310152 0x271436a80d50622 0x1fdc03887f90c7e) (w 0x1942a2880300be 0x7400087fb0fd6 0xc845db405f8b0a 0x76c69c86870e76))))) (q (q (q (q (w 0x18dc30c826b05fe 0x272c4798975065a 0x1f4438c871b09e2 0x201c0e38495042e) (w 0x60c39587f7145a 0x1942a283990596 0x7400087fb0fd6 0x1c602f85c10b0a)) (q (w 0x28b44038e4b0659 0x54418f8b49091a 0x17c00e80650002 0xdfc5bb407980e2) (w 0x14842fc80e70cb6 0x2cfc3d880a1826e 0x123415d85431866 0x2d247088319100e))) (q (q (w 0x1fac03283cf0a8a 0x108c02f85850002 0x1c43fc80790fee 0x74043805f803a) (w 0x7402f85290162 0x14c41e401d8002 0x20f402987ee80bf 0x1f52038c01d00cb)) (q (w 0x18c5ed800d020a 0x1b5442188090fde 0x1024262400d8c7e 0xd8c1fe8bf5091e) (w 0x386c2728af90846 0x210c3f7800d1082 0x1e746e18713079e 0x144000807102a2)))) (q (q (q (w 0x37fa006c585003a 0x100404685670076 0x2a3c18989c10b8a 0x18fc36a8dc312fa) (w 0x1e62d38e2f0e96 0x212c42188090a8a 0x212402881510f3a 0x4038884b001a)) (q (w 0xbf4129400d803a 0x60c39581c70faa 0x21e02881510732 0x30cc59f80a10f6d) (w 0xc6442782bb0a86 0x21042728e110846 0xf3c4048545010e 0x161402881510f3a))) (q (q (w 0x2dc40a18dfe810f 0x2e24427879d138e 0x4c71787170ed2 0x54400685c1010e) (w 0x151400e805100e2 0x33c04f40018002 0xfdc2888737012a 0x4e0528722801b)) (q (w 0x8344e0874b0119 0x20c056401d9c5e 0x14e42e288ae80a3 0x1a6c16b40718a6e) (w 0x16bc31a81e9184e 0xbec4498d6d1762 0x8344e0826b011a 0x1c431f89c50c22)))))) (q (q (q (q (q (w 0x8a043ce2f0e96 0xe740e14023833e 0x609a8000812b 0x27e07381550259) (w 0x1eba000c1390001 0x1a8a050c3130556 0x1160308545008a 0x7c2026c3390099)) (q (w 0xaac41e40618732 0x15d41f040ab8f7a 0x2b60db83710e82 0x428985110d45) (w 0x2ae02980aa8163 0x2ac3d882ab0fdd 0x5bc31f40ab841a 0xf040a38d548167))) (q (q (w 0x1ffa05ac43b088e 0xce3d887ef0066 0x8ea055c1350155 0x11401540b78102) (w 0x1ec413987ee8173 0x2ae09c80aa817f 0x295a060c4970ebd 0x389422e83250aee)) (q (w 0x316295817101ce 0x1e1f5800707d9 0x18fc3a580710149 0xd5c67040d39c5e) (w 0x1f0c3d987c101cf 0x418e82971ade 0x54424680c900de 0x210c073884081df)))) (q (q (q (w 0xa5c09a80ef1012 0x3240378001063a 0x2da2064c151091a 0x1ec43f78b4907be) (w 0x54414b848d0192 0x40558135063a 0x39e29582e48193 0x382415d87b30039)) (q (w 0x3dc3ce85450922 0x407381350f3a 0x32456680bf0c22 0x352077c0ab026a) (w 0x1ecc3e487cb0b4e 0x1f402b40ff84e6 0xd8c24785af0106 0x35427c8e1b085a))) (q (q (w 0x1ecc3e587c115f2 0x210202bc2730f86 0x144c02b87b7130e 0x3bc566879d0a8a) (w 0x15e00081350192 0x3fc03e80871095 0x271405780bf09f2 0x32456680570c7e)) (q (w 0x9a02bc545026a 0xdc000831f053a 0x15c000802d026a 0x10ec59140278156) (w 0x28408d88de806f 0x30d46a581c7068a 0xc000839902be 0x145c6b78aba80af))))) (q (q (q (q (w 0x2ac02b8d6700de 0x1edc1f880c080af 0x2b343ce8d4b00ae 0xc0af8c35006e) (w 0x9c00081350732 0xdc56680330156 0x4d41cc815f186a 0x9c05580030002)) (q (w 0xfa40fe892680af 0x7541a78a2f071a 0x72c4ec8b1301e6 0xc00081350876) (w 0x405980fe810f 0x157c1d580c28143 0x2db42e2819b0eca 0x27043a582b305f6))) (q (q (w 0x169c717820d056e 0x1edc42588471092 0x2fc05088091086 0x15c2968087159a) (w 0x184400080ab026a 0x67410c4057804e 0x2b0c0af8d4b0342 0x400183990aae)) (q (w 0x10d4043807a8143 0x402b80a10a5a 0x1f1a02bc0270156 0x21e00082730166) (w 0xacc17d8377075d 0x10b44e2808300fa 0x13e415b820d1382 0x1edc42388410c7e)))) (q (q (q (w 0x30604388091086 0x9242188a8904b9 0x1bc56588ef03aa 0x47a061c001026a) (w 0x3443e380c9849e 0x2b34060803281a3 0x35c15483ae8067 0x2be206ac26b1926)) (q (w 0x2bc06a87b7021a 0x1d2c4e2808300e2 0x8344e080d31b8a 0x4d40608e2f0c7e) (w 0x15c0138135017e 0x21c0688dc48183 0x1ad44554087826a 0x5bc56b82510f4a))) (q (q (w 0x18fc341800109f2 0x31ac35a84ba81a3 0x127a06ac00102e2 0x364406a852d0186) (w 0x210c31f80f90f2a 0x21e09a80871012 0x30e09a8d9101a9 0x9c0608057010d)) (q (w 0xcc09a80bf0156 0x38fc09a802700ae 0x2c9408e4027826a 0x409a80f3143a) (w 0x37c0f283748067 0xd4466688f511ce 0x3432004c0330012 0xc1cc8061006e))))))))) (q (q (q (q (q (q (q (q (w 0x4e401340338002 0x1ffc0948880804f 0x14440b7888080af 0x9d2043c0010c7e) (w 0xdc61a40ab8112 0x4001839900c2 0x1860278ca4806f 0x41433c87170121)) (q (w 0x2ce00080b28123 0x49421d86730bd5 0xef45c840bf8002 0x12bc6978177094a) (w 0x42958435004e 0x28c07380ac8183 0x14ac09a84350182 0x5f407940a38002))) (q (q (w 0x14ac21d89d90062 0x50459240ad8002 0x271c3c340c1958e 0x39c05880e10faa) (w 0x2b43ce80010a26 0x2f5410081008163 0x356000852b0182 0x2a0c28b86811b31)) (q (w 0x6c42ad817f1482 0x4041a58be311ea 0x3f41cf8393037e 0x39c0b981050882) (w 0x1e7406080d50162 0x144c29580a3015a 0x28e0138001026a 0x33c26f85030dc9)))) (q (q (q (w 0xdc697817d015b 0x10ec56080290056 0x40138c75095e 0x30619382228163) (w 0x1bd405d88dd1499 0x30aa06ac0e11cd2 0x37e6da85190112 0xc42073cb5902f5)) (q (w 0x96c36583f71b02 0xac432a40ef8cf2 0x3bc55688131b02 0xaa4152862d0ab6) (w 0x124c24780df0546 0x13c473e40ef81ce 0x3bc3e880bb1c6e 0x396c19785168177))) (q (q (w 0x249205dc0bb1006 0x1fd471b823b0102 0x39a406d80e301aa 0x143a040c00101c2) (w 0x3ac08d84d301ce 0x2ec246829b0726 0x1e742c280270102 0x20603280a30162)) (q (w 0x19a05dc0a3010d 0x33c2033c73111b6 0x156c392862d0756 0x19c6c1866f0a4e) (w 0x1fec3ff87f51b16 0x425f85850176 0x2ee05180b10f3a 0x19c49280b71b05))))) (q (q (q (q (w 0x36c07187f51c6e 0x405d80e11cd2 0x1e7405184bf0b0a 0x38452140678162) (w 0x2de4018885065e 0x2da05dc4f503d5 0x28c058879d00ce 0x9c04080bb0536)) (q (w 0xfc401e406780ca 0xb940018197163a 0x19c1cc800102be 0xd140a3859e807b) (w 0x9c14d84b3078a 0x1ea40708d948103 0x1e7401e8803065e 0x20406084cb0162))) (q (q (w 0xc0cb8b1d0146 0xe64000815f05ca 0x3042658e1500ce 0x57c0cb8b1d0102) (w 0x19c17283990006 0x48201ec0a30002 0x31d421d802902fa 0x2622033c001004e)) (q (w 0x1cb402680b19cfe 0x19f433c86531366 0x3552026c0e1155a 0xc5415c8239097a) (w 0x255c122879b0546 0x40268c2b1b02 0x38405080270212 0x22aa026c0670f3a)))) (q (q (q (w 0x2de0dd8e4900d6 0x25b405b8161110d 0x2ec15c82a3058e 0x38405080270002) (w 0x13602680670f3a 0x181438b88db00a9 0x2fa41f88415098e 0x13c44b58a4117b2)) (q (w 0x4013866b05fa 0x1e3c1fc87cc80ab 0x27c0358d0f1482 0x2ec15c82c714fa) (w 0x6ec02a87d1020a 0x13437a87ff0fea 0x28401380010cd6 0x4d4033879d007a))) (q (q (w 0x44c13f404d8146 0xb042e58b4d0c42 0x654040813d0296 0x2f542da83931aaa) (w 0x12ea02ac0270536 0x19e35a84150c2e 0x28402a804d00c9 0x34ba01ec135007a)) (q (w 0x5f45608ba5015a 0x38f2026c0010876 0xccc526873112fa 0x343429080f10916) (w 0x4445a784df00ba 0x5f402b804d091a 0x421d802b07a6 0x136051803d004e)))))) (q (q (q (q (q (w 0x36ec1568ca51485 0x7fc3ce80e101be 0xf4051804d0f3a 0x1bbc286879c809b) (w 0x212c41e88470e0a 0x40268043109e 0x2a2026c03d0146 0x1564d086cb054a)) (q (w 0x46c33f86791c6a 0x64c17a88b5106a 0x1840708585009e 0x13e01b879d01c2) (w 0x200c403849519ed 0x280202bce4b0ffe 0x211c405855d1a8e 0x13c42789c71096))) (q (q (w 0x57c01b879d00ae 0x402683990006 0x2d201bc03d0146 0x34345d280f10952) (w 0x421d83d302fa 0x384043404d804e 0x13402bc79d009f 0xbc051803d006e)) (q (w 0xce42b4405d807a 0x1744e3883d108e 0x12fc000804d0f3a 0x13601b803d0146) (w 0x57c0c9809105e9 0x1e7407080010732 0xf4026802f0066 0x186264879480bb)))) (q (q (q (w 0x85c58e87230822 0x2024421884f1016 0xcc3ce805d0fde 0x1341cc800302be) (w 0x4d401e8001006e 0x30d41cb87408067 0xc40e58cbb0202 0x14ac01384af18be)) (q (w 0x58c1b840378002 0xdc06281b7142a 0x429581cd0c0a 0x106c6ce8d74807b) (w 0x123403783330bee 0x32ec29e83e7027a 0x2f41df83c5142a 0xf460e84490202))) (q (q (w 0x73430280370f3a 0xcc01385130a56 0x93c11040378002 0xac0068881010e) (w 0xf614f80350002 0xa7c01e80570069 0x1a01ac0370066 0x320406983f100de)) (q (w 0x25c42ad80010056 0x19ac0ca8219058e 0x12bc0608015071e 0xdc01380350002) (w 0x36a40bf8540807b 0x2adc2fc803d1692 0x12bc0608015064a 0xdc0008033004e))))) (q (q (q (q (w 0x12c1884035806a 0x227c45d80830592 0xaa415288a9104a 0x13e436286cb0e96) (w 0x384717820d0166 0x1363ce8611007b 0xbec4d081b5030d 0x2704212869b16da)) (q (w 0x386c57c83fd05ae 0x210c420884b108e 0x1e742c2804d1012 0x8340dd8054809b) (w 0x1fbc3ff8e2f084a 0xd402687eb0ff6 0xd60198585006e 0x1c405781790095))) (q (q (w 0x2c3c4d08493091e 0x61415482a50e96 0x8344e08e2f084a 0x262201bc0e10a8a) (w 0xaa415283dd178e 0x38bc10684f9085a 0xe405c404b81c2 0xd402240398002)) (q (w 0x1341348036809b 0x428980390f3a 0x14420404d806a 0xd401c804d000b) (w 0xe601a8e4f0066 0x22fc45380c90165 0x9a401e404d84d2 0x69201ec04d0f3a)))) (q (q (q (w 0x8344e083fd1b5a 0x2be470d84a1093a 0x20244218841109e 0xe4727802f007a) (w 0xd609a8033006a 0x2e000802d0015 0xb643d80ab113d 0x22ac010809f0fc1)) (q (w 0x370c32b82751a2e 0x22435a8c208043 0x343c01680211482 0x34406780d7090a) (w 0x12bc06687a30cd6 0xd40058001004e 0xd400580570066 0x337200cc0190066))) (q (q (w 0x16dc3d28021846e 0x22a441288ab01f2 0x67c49b8006805b 0x9d41ff806f00ee) (w 0x194c396802d0376 0x2c6e1809d12fa 0x9c257866b019a 0x1e01980350002)) (q (w 0x16dc01080b30f49 0xb1c162896d0962 0x150c07082b90546 0x6401380070f3a) (w 0xcc00080350016 0x12ec2db8020800f 0xfc43ca866b0c2e 0x2be470d80f9091a))))))) (q (q (q (q (q (q (w 0x1c40488431082 0x401a8019004e 0x1a1c13740078066 0xae453e83a9041e) (w 0xa8c154866b0c2e 0x834246836304da 0xfc461389cb0d96 0x36dc5a48e431c5e)) (q (w 0x1c3f587fb0fde 0x161401380010c22 0x1e01a85c10066 0x272c6c98e5f0c6d) (w 0xa3c35b86b3130a 0x16942b98a810362 0xdfc2fc800f047a 0x2b7c30485f713aa))) (q (q (w 0xccc23f80ed0386 0x72c0678a1d1a1a 0x14ac0e4803f0062 0x3844444400b8002) (w 0x1e74070851110f6 0x1c01a80330016 0x254004400b80be 0x7240058093182a)) (q (w 0xd401980010a56 0x2e02880a48013 0x213c08f863f024e 0x13440488431082) (w 0x3e00380090066 0x2cc45f8e11113d 0x1e74002801981c2 0x1c0198009001e)))) (q (q (q (w 0x1609a8007005e 0x4013843f02b9 0x2fc08180a6800f 0x40138c750052) (w 0x434280248013 0x111c3ce400f820a 0x13ea010c0cf01c2 0x4a44418d811bba)) (q (w 0x408b843b0056 0xdc6c0402d804e 0x38bc36589c11b4a 0xb43ce80e10a22) (w 0x19cc14d402d8c22 0x17a42f68141167e 0x3da018c001004e 0xce070820d0232))) (q (q (w 0x2601680090f3a 0xcfc3758b6d1381 0x20c1918071015e 0x11c0d6874b1342) (w 0x13e4249848f0552 0x8343628e2f084a 0x12fc00085110d7a 0x84082814f0a8a)) (q (w 0x3c3ce8001020a 0x3c3ce80330012 0xef427e40098012 0x2764079825902ca) (w 0x9c63a843b0052 0x2c2007c001086a 0x1e740708e2f0166 0xa6004852d001e))))) (q (q (q (q (w 0x544ef8a9b0f09 0xccc2fc84df06fe 0x2e740128a950ce6 0x9c257843b1196) (w 0x96000852d086a 0x209445c80791175 0x943ce80b31152 0x401481050042)) (q (w 0xdbc5b540258012 0x3c0ad8673020e 0x31d4257843b1196 0x14b421a84bf004e) (w 0x1ec027400f8002 0x10d4012800f0f3a 0x1400080090a5a 0x184400e884a8013))) (q (q (w 0x151400ec8491012 0x13c417e873c804b 0xb60bf80268053 0xce01487d501f6) (w 0x964218809004a 0x171404785610075 0x38bc48e874b0802 0x184442585a71382)) (q (w 0x1442488431012 0x331201ac001108e 0xd403d883d003e 0x942968847086a) (w 0x2440480430f3a 0x232004c0050002 0x27043a588831026 0xac717820d001a)))) (q (q (q (w 0x43088027022e 0x1b64386400d8a8a 0x6bc71388a11146 0x1c9c37983c903da) (w 0x270417d8b6d0336 0x195c03e8071015e 0x1c5c3a589b31342 0x13e415482a50e7e)) (q (w 0x2742128dc30a22 0x3841068e431c5e 0x1514000800d0f3a 0x25c2006c009000a) (w 0x7e2b78027053a 0x2acc1068119184d 0x2902012c009001a 0x1c5c03780770046))) (q (q (w 0x940168e2f09f2 0x15bc00f879d01c2 0x360048005001a 0xafc0dd80cb0165) (w 0x26840418071015e 0x34c15482a50e96 0x8344e08e2f084a 0x1844000802b003f)) (q (w 0x7c05988ba8047 0x1844011879d01c2 0x8d200fc005001a 0x153456d81670b16) (w 0x21ec44182211856 0xccc20d80531102 0x21c0678489090a 0x2743968027095e)))))) (q (q (q (q (q (w 0x1a2011c4251342 0x1394008881d0722 0x31c109401189be 0x8bc154807d0316) (w 0x9bc10680a5002e 0x309c10d826d06c6 0x35c06e8011098e 0x103c49480d10752)) (q (w 0x5c43088023002a 0x9c06684af000e 0x1b2c31f800118d6 0x10944d08e2f0e2e) (w 0x7c72189cb0a5a 0x1e004800d000a 0x83415181df01a1 0x7c003879d01c2))) (q (q (w 0x9c006852d02e2 0x72003c001000a 0x20240198545000a 0x38bc047400d9086) (w 0x13942d380970abe 0x210c30880011096 0x952008c8471082 0x5601380c302fe)) (q (w 0x5e382807f1079 0x19c193832b1715 0xfc400a879d002e 0x2be470d8795091a) (w 0x2104421880901f2 0x440008171108e 0x1c00688490a5a 0x200a003c0050012)))) (q (q (q (w 0x43fd87eb01ca 0x1c40087ef0013 0x14fc0e0400d800a 0xae43a28b7b0966) (w 0xba4151812d1b62 0x41401889c1041a 0x42b7851f004e 0x83415182708023)) (q (w 0x1fd408b879d15f2 0x443fc8b4900ea 0xa43e8802d0f1e 0x1fac013800d0ade) (w 0x3600280071002 0x2600280091001 0xb5c37a82b50fe9 0x1fec007879d00f6))) (q (q (w 0x113456d400f8002 0xd8c13781790b0e 0x1fe45a48db715f2 0xea439d8457001e) (w 0xae40ef819b0ca2 0xa8c15482a5025e 0x8344e5872d1342 0x1704721809d084a)) (q (w 0x343ff81bb0012 0x1fac3fd87ef1002 0x9c0008611000e 0x4fc0224007800a) (w 0x1a8a004c0010056 0x1042888e4d006e 0x243ce80e1041a 0x20c02c801a8013))))) (q (q (q (q (w 0x18c6be88a7054a 0x27042a28269041a 0x38bc3a580710d96 0x393c21289a1015e) (w 0x8aa004c0070012 0x3642187050026 0x137c50681911015 0x3e461383f11b3e)) (q (w 0x3400181e3041a 0x4021879d138e 0x1c42788431012 0x2ba2006c0091096) (w 0x16c68480e9087e 0x9c000899d0136 0x1f44a18d24801f 0x18c4d9806f0106))) (q (q (w 0x3c3ce89c7013a 0x101420083fd0f2a 0x21040f183f10dde 0x210c427884b001a) (w 0x2600380091012 0x5ea006c51100e5 0x46c082848d198a 0x3406780211582)) (q (w 0x442008c0070002 0x40088151052e 0x9e40c84011804e 0x214268814d0882) (w 0x9a400180010f5a 0x13e40378077001a 0x1c008879d01c2 0x36400540038012)))) (q (q (q (w 0x1e74005c63f0082 0x2024421884f0086 0xe00380010006 0x230c44480890115) (w 0x1c00680cf04d2 0x20ca008c0050006 0x38bc61386cb14b2 0x1c0088151091a)) (q (w 0x22d402540118006 0x7e41568d570312 0x431f820d030a 0x38427c808301c2) (w 0x443ce80e1001a 0x1b2006c003000e 0x46013883d1bd6 0x338400780610e45))) (q (q (w 0x26c24684a90132 0x2024013801102a2 0x1f5414c88411086 0x210427289bf05fa) (w 0xc0068849109e 0x1c00280010012 0x38405982cc8007 0x210c005884e8013)) (q (w 0x80c3ce80091012 0xc002852d0002 0xaa40244001800e 0x2cc097811f04da) (w 0x230c4538833041a 0x1b2c45a88bf106a 0x1e7421289a11c5e 0x390c4e582690032)))))))) (q (q (w 0x1c00180050002 0x128407a835c8007 0x210407c8af90f2a 0xc4048843109e) (w 0x1c01380011c5e 0x4e409a8007005e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h23 h24 h32 h48 h55 h59 h61 h62 h80 h95 h97 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,(R u48 Z2028 48),(R u62 Z2978 62)⟩,⟨⟨(R u23 Z316 23),Z4108,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨Z560,Z1534,(R u63 (R u48 Z2388 48) 63),Z3703⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),Z1854,Z2697,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2070,Z3111⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4128,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R Z1391 u123 123),(R u48 Z2240 48),Z3539⟩,⟨Z622,(R u34 Z1719 34),Z2488,Z3763⟩,⟨(R u82 Z903 82),(R Z1899 u97 97),(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,Z1239,Z2109,Z3317⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1429,Z2283,Z3591⟩,⟨Z654,Z1777,(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z941,(R u98 Z1938 98),Z2859,Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1286,(R u98 Z2154 98),Z3375⟩,⟨Z531,(R u95 Z1485 95),(R u48 Z2330 48),Z3639⟩,⟨(R u80 Z713 80),(R u34 Z1802 34),Z2654,Z3841⟩,⟨(R u82 Z998 82),Z1985,(R (R Z2934 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u87 87),Z2040,Z3001⟩,⟨⟨(R u23 Z320 23),Z4112,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z565,(R u127 (R u95 Z1598 95) 127),(R u63 Z2396 63),Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2710,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,(R u32 Z1399 32),Z2253,Z3553⟩,⟨Z632,(R u98 Z1737 98),Z2513,Z3784⟩,⟨(R u82 Z910 82),Z1905,Z2756,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1254,(R Z2116 u97 97),Z3323⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1441 u96 96),(R Z2300 u61 61),Z3613⟩,⟨Z663,Z1781,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z963,(R u98 Z1949 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨Z283,Z4081,Z283,Z283⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3399⟩,⟨Z542,Z1500,(R u62 Z2337 62),Z3649⟩,⟨(R Z746 u16 16),(R u34 Z1814 34),Z2670,Z3858⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z2947,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z2047,Z3071⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R u95 Z1368 95),Z2226,Z3498⟩,⟨(R u80 Z597 80),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R u63 Z2402 63),Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R (R Z2724 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2093,(R u62 Z3195 62)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1404,Z2265,Z3572⟩,⟨Z638,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2539 u97 97),Z3791⟩,⟨Z917,(R u34 Z1916 34),(R u62 Z2768 62),Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1265,(R u34 Z2128 34),Z3328⟩,⟨Z518,Z1464,Z2311,Z3617⟩,⟨Z680,Z1791,Z2636,Z3829⟩,⟨(R Z969 u87 87),Z1959,(R (R Z2910 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3449⟩,⟨Z547,(R u62 (R u32 Z1504 32) 62),(R u62 (R u48 Z2345 48) 62),Z3668⟩,⟨(R u95 (R u80 Z753 80) 95),(R u98 Z1829 98),Z2679,Z3864⟩,⟨(R u23 Z1025 23),Z2011,(R (R Z2960 u123 123) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R Z2063 u112 112),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z350 u87 87),Z4122,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u95 Z1373 95),Z2231,Z3524⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3759⟩,⟨(R u18 Z890 18),Z1892,Z2745,Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4034,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1227,Z2100,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1412 32),(R Z2272 u112 112),Z3578⟩,⟨Z650,Z1763,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u23 Z934 23),(R u34 Z1924 34),Z2789,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4057,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,(R u98 Z2145 98),Z3339⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R u80 Z698 80),(R Z1796 u97 97),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),Z2921,Z3947⟩⟩,⟨⟨⟨Z309,Z4103,Z309,Z309⟩,(R u82 Z1329 82),Z2198,Z3460⟩,⟨Z556,(R u32 Z1514 32),(R (R Z2378 u112 112) u126 126),Z3686⟩,⟨(R u80 Z804 80),(R u98 Z1840 98),Z2690,Z3874⟩,⟨(R u23 Z1038 23),(R u48 Z2020 48),Z2965,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3977,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1058,(R u48 Z2029 48),Z2989⟩,⟨⟨(R u23 Z317 23),Z4109,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1343,(R Z2218 u111 111),Z3467⟩,⟨Z561,(R (R Z1548 u96 96) u126 126),(R u63 (R u48 Z2390 48) 63),Z3706⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1860,Z2699,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),Z2076,Z3117⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4129,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1394,(R u48 Z2241 48),Z3540⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),Z2499,Z3764⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),(R (R Z2752 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4042,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1247,(R Z2112 u97 97),Z3318⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1430,Z2285,Z3594⟩,⟨Z657,Z1778,(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨Z951,(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1288,(R u98 Z2157 98),Z3380⟩,⟨Z532,(R u95 Z1487 95),(R u48 Z2331 48),Z3641⟩,⟨Z722,(R u34 Z1810 34),Z2655,Z3848⟩,⟨(R u82 Z999 82),Z1991,(R (R Z2935 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1071 u87 87),Z2041,Z3007⟩,⟨⟨Z322,Z4114,Z322,Z322⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z574,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2398 63),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2719,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,Z2088,(R Z3121 u123 123)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R u32 Z1400 32),Z2257,Z3559⟩,⟨Z633,(R u98 Z1739 98),Z2525,Z3786⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2757,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1256,Z2117,Z3324⟩,⟨Z498,Z1447,(R Z2302 u61 61),Z3614⟩,⟨Z664,Z1782,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R Z964 u87 87),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R u18 Z1299 18),Z2170,Z3424⟩,⟨Z544,(R u32 Z1501 32),(R u62 Z2339 62),Z3651⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1826 98),Z2671,Z3860⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z2948,Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3993,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),Z2053,Z3085⟩,⟨⟨Z341,Z4119,Z341,Z341⟩,Z1369,(R u48 Z2228 48),Z3500⟩,⟨(R u80 Z604 80),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R u48 Z2440 48),Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2726 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2094,(R u62 Z3196 62)⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1406 32),Z2269,Z3574⟩,⟨Z639,Z1746,Z2541,Z3792⟩,⟨(R u23 Z922 23),(R u34 Z1917 34),Z2776,Z3920⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4053,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,(R u34 Z2131 34),Z3333⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),Z2320,Z3618⟩,⟨Z690,Z1792,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨Z970,Z1962,(R Z2911 u128 128),Z3942⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4095,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1322 82),(R Z2193 u59 59),Z3451⟩,⟨Z548,(R u62 Z1509 62),Z2362,Z3670⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1836 98),Z2680,Z3866⟩,⟨(R u23 Z1027 23),(R u48 Z2013 48),(R (R Z2961 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z351 u87 87),Z4125,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1375,Z2233,Z3525⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R (R Z2747 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R (R Z1229 u87 87) u96 96),Z2102,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1413 32),(R Z2274 u112 112),Z3579⟩,⟨Z651,Z1764,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u23 Z935 23),(R u98 Z1932 98),Z2795,Z3926⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,(R u98 Z2148 98),Z3341⟩,⟨Z528,(R u95 Z1475 95),(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R u80 Z701 80),Z1799,Z2647,Z3835⟩,⟨(R u18 Z985 18),(R Z1982 u55 55),Z2922,Z3949⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4104,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1332 82),Z2200,Z3462⟩,⟨Z557,(R u62 (R u32 Z1515 32) 62),(R (R Z2379 u112 112) u126 126),Z3688⟩,⟨(R u80 Z805 80),(R u98 Z1841 98),Z2691,Z3875⟩,⟨(R u23 Z1039 23),Z2021,(R u62 Z2966 62),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1059,(R u48 Z2031 48),Z2994⟩,⟨⟨Z318,Z4110,Z318,Z318⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z563,(R u127 (R u95 Z1592 95) 127),(R u63 (R u48 Z2392 48) 63),Z3716⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z1866,Z2700,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1115 82),Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u80 Z394 80),Z4130,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u32 Z1395 32),(R u48 Z2242 48),Z3542⟩,⟨Z630,(R u98 Z1735 98),Z2511,Z3773⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),Z2753,Z3912⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4043,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1248,(R Z2114 u97 97),Z3319⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1436,(R Z2297 u61 61),Z3595⟩,⟨Z659,Z1779,Z2594,Z3813⟩,⟨Z952,(R u98 Z1943 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4063,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z3385⟩,⟨Z536,Z1490,(R u62 (R u48 Z2332 48) 62),Z3642⟩,⟨Z724,(R u34 Z1811 34),Z2656,Z3849⟩,⟨(R u82 Z1000 82),Z1997,(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u87 87),Z2043,(R Z3016 u126 126)⟩,⟨⟨Z330,Z4116,Z330,Z330⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3495⟩,⟨Z575,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R u63 Z2399 63),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1141 23),Z2089,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1401 32),Z2258,Z3560⟩,⟨Z634,(R u98 Z1740 98),(R Z2537 u97 97),Z3787⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R u62 Z2762 62),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4047,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,(R u34 Z2119 34),Z3325⟩,⟨(R Z510 u66 66),Z1452,Z2307,Z3615⟩,⟨Z665,Z1789,(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R Z965 u87 87),Z1955,(R (R Z2907 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨Z288,Z4088,Z288,Z288⟩,(R u18 Z1303 18),Z2172,Z3434⟩,⟨Z545,(R u32 Z1502 32),(R u62 (R u48 Z2341 48) 62),Z3661⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1827 98),Z2673,Z3861⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),Z2958,Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,(R u18 Z1094 18),Z2056,Z3087⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,Z1370,(R u48 Z2229 48),Z3517⟩,⟨(R u80 Z609 80),(R u34 (R u1 Z1663 1) 34),(R u48 Z2446 48),Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,Z2732,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2096,(R u62 Z3197 62)⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1407 32),(R Z2270 u112 112),Z3575⟩,⟨Z643,Z1751,(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R u23 Z924 23),(R u34 Z1918 34),Z2782,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1271,(R u34 Z2134 34),Z3335⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨(R Z694 u16 16),(R Z1794 u97 97),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u18 Z972 18),Z1965,Z2912,Z3944⟩⟩,⟨⟨⟨Z307,Z4097,Z307,Z307⟩,(R u82 Z1323 82),(R Z2195 u59 59),Z3452⟩,⟨Z551,(R u62 Z1510 62),Z2364,Z3680⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1837 98),Z2681,Z3868⟩,⟨Z1032,(R u48 Z2016 48),(R Z2963 u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),Z2065,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4126,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u95 Z1379 95),(R u48 Z2235 48),Z3536⟩,⟨Z619,(R u34 Z1714 34),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3761⟩,⟨(R u82 Z901 82),Z1894,(R (R Z2748 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,Z1235,Z2103,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1418,(R Z2275 u112 112),Z3582⟩,⟨Z652,Z1768,(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u23 Z936 23),(R u98 Z1936 98),(R Z2804 u126 126),Z3928⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1282,(R u98 Z2151 98),Z3352⟩,⟨Z529,Z1478,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R u80 Z710 80),(R u34 Z1800 34),Z2652,Z3837⟩,⟨(R u18 Z986 18),(R Z1983 u55 55),Z2932,Z3950⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4106,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1334 82),Z2205,Z3463⟩,⟨Z558,(R u62 (R u32 Z1516 32) 62),(R (R Z2381 u112 112) u126 126),Z3691⟩,⟨(R u80 Z808 80),Z1850,Z2692,Z3878⟩,⟨Z1043,(R u48 Z2025 48),Z2968,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2034,Z2995⟩,⟨⟨(R u23 Z319 23),Z4111,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1355,(R Z2220 u123 123),Z3489⟩,⟨Z564,(R u127 (R u95 Z1595 95) 127),(R u63 Z2394 63),Z3718⟩,⟨Z830,Z1874,Z2706,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u80 Z399 80),Z4131,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1398,Z2252,Z3543⟩,⟨Z631,(R u98 Z1736 98),Z2512,Z3774⟩,⟨(R u82 Z909 82),(R Z1903 u97 97),(R u62 Z2755 62),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,(R Z2115 u97 97),Z3321⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,(R Z2299 u61 61),Z3596⟩,⟨Z660,Z1780,(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z953,(R u98 Z1948 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3397⟩,⟨Z541,(R Z1498 u125 125),(R u48 Z2333 48),Z3644⟩,⟨Z735,(R u34 Z1813 34),Z2665,Z3854⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2946,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,Z2044,(R Z3017 u126 126)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2224 48),Z3496⟩,⟨(R Z588 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u63 Z2401 63),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R (R Z2722 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2091,(R u62 Z3194 62)⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1403,Z2259,Z3561⟩,⟨Z637,(R u98 Z1742 98),(R Z2538 u97 97),Z3789⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),(R u62 Z2767 62),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1260,(R u34 Z2122 34),Z3327⟩,⟨Z512,Z1455,Z2309,Z3616⟩,⟨Z671,Z1790,Z2623,Z3828⟩,⟨(R Z966 u87 87),Z1958,(R (R Z2909 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,(R u18 Z1306 18),Z2174,Z3445⟩,⟨Z546,(R u32 Z1503 32),(R u62 (R u48 Z2343 48) 62),Z3665⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1828 98),Z2678,Z3863⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1095 18),(R Z2059 u112 112),Z3091⟩,⟨⟨(R Z347 u87 87),Z4121,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u95 Z1372 95),(R u48 Z2230 48),Z3521⟩,⟨(R u80 Z610 80),(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2456 48) u64 64),Z3758⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,Z2736,Z3902⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,Z1224,Z2097,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1411 32),(R Z2271 u112 112),Z3577⟩,⟨Z648,Z1754,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z926,(R u34 Z1922 34),Z2783,Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4055,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,(R u34 Z2137 34),Z3337⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3620⟩,⟨(R Z695 u16 16),(R Z1795 u97 97),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R u18 Z973 18),Z1971,Z2920,Z3945⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4099,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3456⟩,⟨Z554,(R u62 (R u32 Z1513 32) 62),(R (R Z2376 u112 112) u126 126),Z3684⟩,⟨(R u95 Z762 95),(R u98 Z1839 98),Z2682,Z3873⟩,⟨(R u23 Z1037 23),(R u48 Z2019 48),(R (R Z2964 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z2067,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R u95 Z1384 95),(R u48 Z2236 48),Z3538⟩,⟨Z621,(R u34 Z1715 34),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3762⟩,⟨(R u82 Z902 82),Z1898,(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4039,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,Z2106,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1424,Z2276,Z3589⟩,⟨Z653,Z1769,(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨Z937,(R u98 Z1937 98),(R Z2805 u126 126),Z3929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1285,(R u98 Z2152 98),Z3353⟩,⟨Z530,(R u95 Z1484 95),Z2329,Z3637⟩,⟨(R u80 Z712 80),(R u34 Z1801 34),Z2653,Z3840⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z315,Z4107,Z315,Z315⟩,Z1337,Z2211,Z3464⟩,⟨Z559,(R u62 Z1520 62),(R u63 (R u48 Z2385 48) 63),Z3697⟩,⟨(R u80 Z814 80),Z1852,Z2696,Z3879⟩,⟨Z1048,(R u48 Z2026 48),(R u62 Z2971 62),Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
