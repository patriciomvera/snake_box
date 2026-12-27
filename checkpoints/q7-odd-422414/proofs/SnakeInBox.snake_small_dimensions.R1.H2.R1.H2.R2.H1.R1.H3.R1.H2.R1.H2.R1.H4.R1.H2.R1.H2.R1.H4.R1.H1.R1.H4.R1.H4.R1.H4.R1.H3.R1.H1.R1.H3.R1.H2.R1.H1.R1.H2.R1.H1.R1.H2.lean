import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (lf 127005875298439) (lf 99740291233316286277107722) (lf 7315742797)) (node (node (lf 25840603750411) (lf 14362632278) (lf 25840603750411) (lf 25840603750411)) (lf 11812593830) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 100615582834835) (lf 15435874371) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 66526426882073) (lf 3522863)) (node (lf 10478164998020038606868) (lf 811075) (lf 106994141352965631956762658) (lf 3178857))) (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 14832738507) (lf 132507057856689)) (node (node (lf 14027202705) (lf 100067235512366) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 120410953375891) (lf 208914457788476)) (node (node (lf 7895918115861830975622) (lf 131955220676686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136281) (lf 14564270233) (lf 3506497)) (node (lf 10671562897) (lf 1876173) (lf 56631493189671) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 133051376877596) (lf 900812294652502150) (lf 900812294652502150)) (lf 783720904639398026) (lf 114363102478534) (lf 16443662547)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 102816619585683) (lf 16443416787) (lf 3244303)) (node (node (lf 14564139161) (lf 133055537627226) (lf 14564139161) (lf 14564139161)) (lf 1116994424628740264) (lf 14698569931) (lf 3408207)) (node (lf 1859747) (lf 127008023060679) (lf 66527500754985) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 131951999451166) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 114912858316945) (lf 136905641320629)) (node (node (lf 17044108140563) (lf 1523813) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 12617969311018801217558) (lf 3178789)) (node (node (lf 102814874558603) (lf 16107044970) (lf 102814874558603) (lf 102814874558603)) (lf 499741) (lf 14832803997) (lf 3539287)) (node (lf 30239321546759) (lf 14564270279) (lf 9150666052579048063176) (lf 12483428368)))) (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (lf 8486322024707295297670) (lf 120410416439435) (lf 62129722466349)) (node (node (lf 43432789794823) (lf 1335397) (lf 43432789794823) (lf 43432789794823)) (lf 3288719401) (lf 50033618214931) (lf 1121530463204868280)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 828762948696850582) (lf 136903762043093) (lf 3391797)) (node (lf 1302559) (lf 1859779) (lf 827491) (lf 3359083))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 15906611405) (lf 132506990543024)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 8929188018558074372242) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 14362124374) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639529) (lf 1794139) (lf 3195205)) (node (lf 1286297) (lf 47834058006599) (lf 1612345298024710182) (lf 3252619))) (node (node (node (lf 2885804043) (lf 95668115193886) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 13893189830) (lf 16309182643)) (node (node (lf 15944596496403) (lf 12214640694) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 16443482325) (lf 3490073)) (node (node (lf 17044376608779) (lf 868453) (lf 17044376608779) (lf 17044376608779)) (lf 12685107379) (lf 1810525) (lf 3211601)) (node (lf 1417379) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3408255))) (node (node (node (lf 112710479093899) (lf 11678277678) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349415) (lf 16174948559) (lf 1117027413064843444)) (node (node (lf 30238650343447) (lf 16107651184) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 119311441748119) (lf 3309861)) (node (node (lf 120407194820755) (lf 136355548954736) (lf 120407194820755) (lf 120407194820755)) (lf 103916332482716) (lf 6376087631) (lf 3539291)) (node (lf 56628003266567) (lf 15638077641) (lf 9150666052578913616040) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 1679437) (lf 130307430383788)) (node (node (lf 1187857) (lf 868387) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 102158438002440724053245970) (lf 16242131130)) (node (node (lf 100615985488019) (lf 16643981379) (lf 100615985488019) (lf 100615985488019)) (lf 100617260679318) (lf 14564384921) (lf 3506487)) (node (lf 1288081172555055118) (lf 11953940565911115726914) (lf 1876195) (lf 3285391))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 58827026554891) (lf 44535523139655) (lf 64329148555347)) (node (node (lf 5570256915) (lf 15369355310) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 5973385299) (lf 3293443)) (node (node (lf 10330428896601853558792) (lf 131955757547606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107974297) (lf 12765570287955625001034) (lf 3342661)) (node (lf 1335331) (lf 47834057990151) (lf 1044962122311188646) (lf 3449251))) (node (node (node (lf 5033517067) (lf 13087522846) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 44535523123217) (lf 66528306159701)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 48934106587159) (lf 3375389)) (node (node (lf 50029859659795) (lf 16241279077) (lf 50029859659795) (lf 50029859659795)) (lf 12550824091) (lf 6241869853) (lf 3293523)) (node (lf 1876137) (lf 8486466154191170060422) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 25839664226315) (lf 1523875) (lf 25839664226315) (lf 25839664226315)) (lf 1360113478899417126) (lf 14027432081) (lf 66527500640313)) (node (node (lf 47832447000599) (lf 13826023502) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 118761685926038) (lf 3162411)) (node (lf 120409073868947) (lf 21475328056) (lf 6375989279) (lf 3309923)) (node (lf 100617059377319) (lf 1663051) (lf 1630362445917470794) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 10201415704) (lf 1597587) (lf 1597587)) (lf 7046766601) (lf 7315529805) (lf 1657386792527921232)) (node (node (lf 10035389090457605750796) (lf 16241279011) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7583703057) (lf 118211795902611) (lf 7315628093)) (node (node (lf 118208171532423) (lf 13825253454) (lf 118208171532423) (lf 118208171532423)) (lf 3825655849) (lf 16711885013) (lf 3375425)) (node (lf 10671571094) (lf 1679561) (lf 1892455) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 15369207836) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664843) (lf 12322848423588720623630) (lf 1666395641519816754)) (node (node (lf 14161191059) (lf 133052584837166) (lf 14161191059) (lf 14161191059)) (lf 102816619602099) (lf 7852433429) (lf 3482023)) (node (node (lf 12416393367) (lf 15369715802) (lf 12416393367) (lf 12416393367)) (lf 136901614297241) (lf 121510733439179) (lf 3342663)) (node (lf 811043) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3219847))) (node (node (node (lf 13624369291) (lf 10604027934) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 12396716465226540220488) (lf 8121131093)) (node (node (lf 954848893111279762) (lf 1597626) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094074901) (lf 52232641470535) (lf 3440927)) (node (node (lf 87421711769739) (lf 15435907174) (lf 87421711769739) (lf 87421711769739)) (lf 4094074909) (lf 14832853197) (lf 3408215)) (node (lf 1026919682631073954) (lf 7047094345) (lf 136905372803273) (lf 9663963152))) (node (node (node (lf 43431850270727) (lf 1597603) (lf 43431850270727) (lf 43431850270727)) (lf 97318524510375) (lf 132505178546321) (lf 1693419987324829752)) (node (node (lf 47830836371463) (lf 14631329882) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 66526426882133) (lf 3391789)) (node (lf 8043618172539877081226) (lf 1597507) (lf 14765719760) (lf 3424615)) (node (lf 127005875314855) (lf 50033081278475) (lf 1941613) (lf 136349106503696))))) (node (node (node (node (node (lf 548871) (lf 95667712540696) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 120410416455883) (lf 7315742765)) (node (node (lf 43432789794827) (lf 14630469667) (lf 43432789794827) (lf 43432789794827)) (lf 11745444006) (lf 63227757764691) (lf 136905573990584)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 66526426865689) (lf 3162419)) (node (lf 10478164998020038606860) (lf 1630403) (lf 1035953273856082082) (lf 3211625))) (node (node (node (lf 2617368583) (lf 10469269532) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 15906480331) (lf 132506789224625)) (node (node (lf 936845489248239752) (lf 12483674158) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849681) (lf 133605092909203) (lf 3129438)) (node (node (lf 7896026205551489900690) (lf 133054732320846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 3825639449) (lf 16711884953) (lf 3522881)) (node (lf 1302681) (lf 1876181) (lf 1612345848116297798) (lf 3424627))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (lf 837764100167843978) (lf 114363102478534) (lf 16443662515)) (node (node (lf 14161240211) (lf 113261912113206) (lf 14161240211) (lf 14161240211)) (lf 133603213631667) (lf 14295916693) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424628740248) (lf 14698569883) (lf 3457359)) (node (lf 368681) (lf 118210990497927) (lf 66528037642313) (lf 3539325))) (node (node (node (lf 95117487743115) (lf 133051511095326) (lf 95117487743115) (lf 95117487743115)) (lf 15906349229) (lf 14027448521) (lf 136905641074869)) (node (node (lf 30238247673875) (lf 1876154) (lf 30238247673875) (lf 30238247673875)) (lf 16443154611) (lf 12617996333166656798742) (lf 3195173)) (node (node (lf 120407060603019) (lf 16241279082) (lf 120407060603019) (lf 120407060603019)) (lf 103916399665309) (lf 14832738461) (lf 3359067)) (node (lf 56628540153895) (lf 15638012103) (lf 9150666052579048063144) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 981897982156300482) (lf 110016382146554406048989228)) (node (node (lf 43433863536647) (lf 1876131) (lf 43433863536647) (lf 43433863536647)) (lf 3288719377) (lf 63227757748243) (lf 1990875)) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135846) (lf 119311441764505) (lf 3359031)) (node (lf 17044242358287) (lf 598083) (lf 860261) (lf 3391851))) (node (node (node (lf 4765048839) (lf 12483526684) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 14832738445) (lf 132506722107568)) (node (node (lf 3422740499) (lf 117659421818926) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 8929206032956583854226) (lf 3227907)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 8120639513) (lf 51133398278171) (lf 3227973)) (node (lf 1286289) (lf 56630151028807) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 5033287691) (lf 100066161770526) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 29139004497941) (lf 15369420854) (lf 29139004497941) (lf 29139004497941)) (lf 8929061900174174208146) (lf 16443416725) (lf 3522841)) (node (node (lf 50029859676187) (lf 1876074) (lf 50029859676187) (lf 50029859676187)) (lf 12685107371) (lf 6241869909) (lf 3244369)) (node (lf 1482915) (lf 127008023044231) (lf 108807751456828358694338600) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 12214255651) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349391) (lf 14027448465) (lf 2039929)) (node (node (lf 47830836387863) (lf 16241868914) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 119311441649815) (lf 3326245)) (node (node (lf 102815008776331) (lf 136355683172466) (lf 102815008776331) (lf 102815008776331)) (lf 103915929829532) (lf 6376087583) (lf 3318163)) (node (lf 56628540137479) (lf 15638143177) (lf 59930565173323) (lf 119856431841296)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 5436448843) (lf 1974385)) (node (node (lf 44531361898509) (lf 1335402) (lf 44531361898509) (lf 44531361898509)) (lf 7583703085) (lf 102158438020455122562727954) (lf 7852630109)) (node (node (lf 118208171532435) (lf 16644595832) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 136903762043081) (lf 3522871)) (node (lf 1288081172555022350) (lf 1646787) (lf 1908965) (lf 3375473))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 10994466657705893576714) (lf 52232104534087) (lf 64329148424243)) (node (node (lf 5570453523) (lf 126455514972206) (lf 5570453523) (lf 5570453523)) (lf 63225610002451) (lf 6241820755) (lf 3326211)) (node (node (lf 10330573028832560988180) (lf 133055269191766) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3162439)) (node (lf 319523) (lf 56630151012359) (lf 127558852591782) (lf 3473785))) (node (node (node (lf 11476770955) (lf 113260301500446) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 62127843434513) (lf 66528306159669)) (node (node (lf 99516339626131) (lf 133053121708086) (lf 99516339626131) (lf 99516339626131)) (lf 7852171315) (lf 52232775721031) (lf 3391773)) (node (node (lf 50029859659787) (lf 16242221170) (lf 50029859659787) (lf 50029859659787)) (lf 12550758555) (lf 6241820701) (lf 3342675)) (node (lf 1482925) (lf 5436416071) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 43431850270731) (lf 548899) (lf 43431850270731) (lf 43431850270731)) (lf 1360113478899417102) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 118761685827734) (lf 3244331)) (node (lf 120409073868939) (lf 21475328048) (lf 1810649) (lf 3342691)) (node (lf 96218610196615) (lf 50033081294923) (lf 1630362445917470762) (lf 9664544784)))) (node (node (node (node (lf 873787397950750854) (lf 131951596797976) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 7315628109) (lf 1657386792527921200)) (node (node (lf 10035389090457605750792) (lf 16241680498) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 97318524526737) (lf 133605361361107) (lf 208914994790492)) (node (node (lf 118209782210711) (lf 15369617486) (lf 118209782210711) (lf 118209782210711)) (lf 3825655833) (lf 14564368537) (lf 3408193)) (node (lf 10671595673) (lf 1745097) (lf 57731273482311) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431499) (lf 12322848423588720590862) (lf 1666395641519685682)) (node (node (lf 10403111059) (lf 136351119769646) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 102762974726248130400632852) (lf 3514795)) (node (node (lf 14563877015) (lf 126458467762266) (lf 14563877015) (lf 14563877015)) (lf 136901614280857) (lf 14832853203) (lf 3244363)) (node (lf 1368227) (lf 118211393167559) (lf 62129454243913) (lf 3375485))) (node (node (node (lf 13624500363) (lf 15369224222) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 12396576851988690042896) (lf 8121131061)) (node (node (lf 954862087250813074) (lf 13825949774) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 52232641470487) (lf 3473695)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 499765) (lf 14832853149) (lf 3424599)) (node (lf 1368103) (lf 7047159881) (lf 136905372803241) (lf 10939924496))) (node (node (node (lf 25840603766799) (lf 13825064995) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 16174948497) (lf 136905641238745)) (node (node (lf 47832447049751) (lf 1876035) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 48934106603545) (lf 3359023)) (node (lf 1286173) (lf 581699) (lf 1859683) (lf 3457383)) (node (lf 100617059360903) (lf 58829174300683) (lf 7584194667) (lf 85772107743256))))) (node (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 113813212455051) (lf 7584194637)) (node (node (lf 43433863536651) (lf 14631067738) (lf 43433863536651) (lf 43433863536651)) (lf 1450033) (lf 63228026200147) (lf 1121530463204868280)) (node (node (lf 87421443301511) (lf 868419) (lf 87421443301511) (lf 87421443301511)) (lf 101717107859607) (lf 66526426767385) (lf 3277107)) (node (lf 10478164998020038557708) (lf 1663171) (lf 1089996469384528034) (lf 3309929))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 14832771277) (lf 132506990739664)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 8929206034056162730178) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 136353267253326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639541) (lf 136903761928345) (lf 3547567)) (node (lf 1302673) (lf 1026937276964864194) (lf 1612345848116297766) (lf 3506547))) (node (node (node (lf 1812045835) (lf 10603487262) (lf 1812045835) (lf 1812045835)) (lf 1417261) (lf 13960339658) (lf 134706483585203)) (node (node (lf 14161436819) (lf 117659958689846) (lf 14161436819) (lf 14161436819)) (lf 133602945163411) (lf 14832836821) (lf 3375385)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 1116994424628641944) (lf 14698504347) (lf 3490127)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 66528037642281) (lf 3359103))) (node (node (node (lf 112709673787531) (lf 136350046027806) (lf 112709673787531) (lf 112709673787531)) (lf 15906218125) (lf 132505178595529) (lf 1117027414004498644)) (node (node (lf 47830433718291) (lf 15436562534) (lf 47830433718291) (lf 47830433718291)) (lf 12685090997) (lf 12617996332616565440534) (lf 3227941)) (node (node (lf 120409073885339) (lf 16643981418) (lf 120409073885339) (lf 120409073885339)) (lf 103916399599773) (lf 995415378645057692) (lf 3391835)) (node (lf 30239724199943) (lf 13490512009) (lf 8855486620552901755048) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 113259898847256) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 927853687049044106) (lf 132507057627309)) (node (node (lf 43433863667727) (lf 15435874339) (lf 43433863667727) (lf 43433863667727)) (lf 7583703087) (lf 63228026183699) (lf 1990843)) (node (node (lf 118207768879239) (lf 16241279043) (lf 118207768879239) (lf 118207768879239)) (lf 101167352135830) (lf 14564384969) (lf 3424567)) (node (lf 1288046537603203086) (lf 630857) (lf 893029) (lf 3457387))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 119858445107246) (lf 5570224147) (lf 5570224147)) (lf 1080961228892078224) (lf 8929206034056095482002) (lf 3260675)) (node (node (lf 48932092846103) (lf 126458199326806) (lf 48932092846103) (lf 48932092846103)) (lf 66524279021593) (lf 51133398212635) (lf 3260741)) (node (lf 1253521) (lf 56630687899719) (lf 127558852821190) (lf 3408249))) (node (node (node (lf 2885902347) (lf 12483543070) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 62127843434573) (lf 2007157)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 1761367) (lf 3244315)) (node (node (lf 50029725442067) (lf 16107044965) (lf 50029725442067) (lf 50029725442067)) (lf 102816351084699) (lf 51133398294557) (lf 3162451)) (node (lf 1417385) (lf 7896134315035445444742) (lf 108807751488355205353373736) (lf 3473791))) (node (node (node (lf 918828892453732493) (lf 12215148598) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189316623) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 30238247673863) (lf 16644522104) (lf 30238247673863) (lf 30238247673863)) (lf 16443154581) (lf 118211661586583) (lf 3162407)) (node (lf 120407194820747) (lf 4094107697) (lf 6376054863) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 59930564976683) (lf 9664503824)))) (node (node (node (node (lf 1597579) (lf 15369175064) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 6241755211) (lf 62129722695729)) (node (node (lf 44533509398543) (lf 16107044899) (lf 44533509398543) (lf 44533509398543)) (lf 3288670225) (lf 120410953392339) (lf 7852630077)) (node (node (lf 118209782145171) (lf 117661569302606) (lf 118209782145171) (lf 118209782145171)) (lf 3825655861) (lf 119311441666201) (lf 3211577)) (node (lf 10551960965571011592206) (lf 1679555) (lf 1941733) (lf 3408241))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 10994736873683535806474) (lf 43435743043599) (lf 63228563054643)) (node (node (lf 10134659219) (lf 11677810734) (lf 10134659219) (lf 10134659219)) (lf 11289650596080848748562) (lf 6241853525) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 136353804124246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101717107875993) (lf 12765570287955624935450) (lf 3211591)) (node (lf 352291) (lf 98530627489893313900199942) (lf 127008761233574) (lf 3539321))) (node (node (node (lf 13624254603) (lf 117658348077086) (lf 13624254603) (lf 13624254603)) (lf 90673421238059478307651596) (lf 62127843418129) (lf 7852679253)) (node (node (lf 99516339658901) (lf 136351656640566) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 52232775720983) (lf 3359007)) (node (node (lf 10404098780955983101962) (lf 16643981413) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 846779546229620890) (lf 6241755165) (lf 3391829)) (node (lf 1876141) (lf 5973286983) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 17043571204103) (lf 1597475) (lf 17043571204103) (lf 17043571204103)) (lf 1360113478899384334) (lf 16174948553) (lf 1693419988130267192)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 118211594469526) (lf 3309867)) (node (lf 8043492070650799079562) (lf 21475295280) (lf 1810641) (lf 3359079)) (node (lf 127005338443943) (lf 58829979623499) (lf 1630362445917274154) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 7315496973) (lf 1657386792527724592)) (node (node (lf 10035389090457605734408) (lf 16643981347) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030849709) (lf 133604958691475) (lf 208914994790460)) (node (node (lf 118209782145159) (lf 126457662455886) (lf 118209782145159) (lf 118209782145159)) (lf 8120639543) (lf 136903762026649) (lf 3440961)) (node (lf 10671595665) (lf 1876169) (lf 57731273482279) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 10469851164) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (node (lf 12013723795) (lf 12483739702) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 14564368595) (lf 3547567)) (node (node (lf 14563877013) (lf 14630600794) (lf 14563877013) (lf 14563877013)) (lf 136901614182553) (lf 121510733439131) (lf 3260747)) (node (lf 1400995) (lf 127007486189767) (lf 62129454243881) (lf 3391869))) (node (node (node (lf 909820593553113227) (lf 126454441230366) (lf 909820593553113227) (lf 909820593553113227)) (lf 12685025453) (lf 14027448525) (lf 112434528969722038816768052)) (node (node (lf 954862087519248530) (lf 14362820694) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 3490079)) (node (node (lf 102814874558611) (lf 133056342933606) (lf 102814874558611) (lf 102814874558611)) (lf 4094009373) (lf 121510733455517) (lf 3473751)) (node (lf 30239724216359) (lf 7047028745) (lf 132506789159081) (lf 95667175669776))) (node (node (node (lf 43432789811215) (lf 13825761358) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 8855378520966094717072) (lf 136904835801273)) (node (node (lf 47832446984199) (lf 1597541) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 66526426882121) (lf 3457327)) (node (lf 33537051025421) (lf 614467) (lf 63229100089443) (lf 3506535)) (node (lf 127005875364007) (lf 58829979607051) (lf 62129722712141) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483493912) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 120410282221707) (lf 7584194605)) (node (node (lf 25840603750407) (lf 1876003) (lf 25840603750407) (lf 25840603750407)) (lf 3288719405) (lf 63228026216531) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 1597546) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 14564384981) (lf 3309875)) (node (lf 8117414155484147122316) (lf 1728707) (lf 1876069) (lf 3342697))) (node (node (node (lf 2617434119) (lf 95667980976156) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 15906513101) (lf 132506990739632)) (node (node (lf 1812111379) (lf 13087653934) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 119861129461846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3825541145) (lf 9150562459341049888920) (lf 3178821)) (node (lf 10537345169) (lf 1630279) (lf 1612345848116068390) (lf 3342709))) (node (node (node (lf 1812062219) (lf 10940039198) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 13960339654) (lf 16309313715)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 16443449557) (lf 3424537)) (node (node (lf 17044376608787) (lf 15436914790) (lf 17044376608787) (lf 17044376608787)) (lf 1116994424494424216) (lf 990912328639266970) (lf 3539279)) (node (lf 1384611) (lf 118211393151111) (lf 62129453998121) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 11677319203) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 114912858284177) (lf 1103514964915290292)) (node (node (lf 17044108140551) (lf 1523818) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 119311441748167) (lf 3260709)) (node (node (lf 102815008776339) (lf 133057014022256) (lf 102815008776339) (lf 102815008776339)) (lf 103916332548252) (lf 6376087639) (lf 3490139)) (node (lf 56628540203047) (lf 14564335817) (lf 9150634525732254580904) (lf 113259361976336)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 981896882577490058) (lf 131957302001836)) (node (node (lf 81605370723237347941498886) (lf 15436374118) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 1794235)) (node (node (lf 118209782161559) (lf 16241942642) (lf 118209782161559) (lf 118209782161559)) (lf 101167352037526) (lf 16711885015) (lf 3473719)) (node (lf 1288081172555055126) (lf 696397) (lf 958565) (lf 3244397))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 1695823) (lf 1990771)) (node (node (lf 3422773267) (lf 11677769774) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 1744981) (lf 3285391)) (node (node (lf 48929945329673) (lf 14362165334) (lf 48929945329673) (lf 48929945329673)) (lf 94300641405253634983526424) (lf 50033349713947) (lf 3293509)) (node (lf 86871888822416) (lf 56630687948871) (lf 127558852821158) (lf 3424633))) (node (node (node (lf 5033385995) (lf 10603749406) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 62127843434569) (lf 8121131123)) (node (node (lf 99516071190675) (lf 12214681654) (lf 99516071190675) (lf 99516071190675)) (lf 3825639475) (lf 52232775721043) (lf 3293467)) (node (node (lf 50029725442059) (lf 16108003440) (lf 50029725442059) (lf 50029725442059)) (lf 12550824107) (lf 6241869901) (lf 3277139)) (node (lf 1482921) (lf 8486430125394151096454) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 17043571204107) (lf 1523747) (lf 17043571204107) (lf 17043571204107)) (lf 25841409253391) (lf 16174948557) (lf 66528305946681)) (node (node (lf 47830433718279) (lf 13825065027) (lf 47830433718279) (lf 47830433718279)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3260711)) (node (lf 120409073901723) (lf 175925887434800) (lf 6376054815) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 58830516477995) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 6241787981) (lf 62129722499121)) (node (node (lf 44531361882121) (lf 16107462768) (lf 44531361882121) (lf 44531361882121)) (lf 7583703081) (lf 133605092925651) (lf 7852499005)) (node (node (lf 100615985488007) (lf 119860592590926) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136309) (lf 136903762043033) (lf 3350935)) (node (lf 10671579287) (lf 1745091) (lf 2007269) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 10469810204) (lf 13745036271623) (lf 13745036271623)) (lf 102816082665643) (lf 12322848423588720623686) (lf 1666395641519816786)) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (lf 11289920812058490978322) (lf 7852499029) (lf 3449251)) (node (node (lf 10330573028832560971784) (lf 14630559834) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 136901614297257) (lf 12765570287405265141786) (lf 3293511)) (node (lf 417827) (lf 98531217785703672605851654) (lf 1908841) (lf 3187075))) (node (node (node (lf 11476885643) (lf 119857371365406) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 62127843385361) (lf 7852679221)) (node (node (lf 117110136348821) (lf 1523779) (lf 117110136348821) (lf 117110136348821)) (lf 7852204085) (lf 48934106488855) (lf 3408159)) (node (node (lf 10404368996933625331722) (lf 16644874360) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 1548349) (lf 14832853205) (lf 3359063)) (node (lf 1876149) (lf 7047028807) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 25839664226311) (lf 1335363) (lf 25839664226311) (lf 25839664226311)) (lf 1360112928808026126) (lf 14027399313) (lf 1693419988130136120)) (node (node (lf 30238650327047) (lf 14630469699) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 1777753) (lf 3326251)) (node (lf 8043618171440365453450) (lf 175925887434800) (lf 1777873) (lf 3408231)) (node (lf 100616656707719) (lf 58829979639883) (lf 1630361895557480490) (lf 133050571571216)))) (node (node (node (node (lf 1006706695) (lf 136349643374616) (lf 1006706695) (lf 1006706695)) (lf 11342766217) (lf 14027432139) (lf 1657386792259289136)) (node (node (lf 114910844559501) (lf 16644333688) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 133605361377491) (lf 208914994659388)) (node (node (lf 6715326495144419672198) (lf 13825294414) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136297) (lf 16711885001) (lf 3473729)) (node (lf 1302685) (lf 1745101) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 131951865233436) (lf 900812294115631238) (lf 900812294115631238)) (lf 837765199746654370) (lf 114912858300615) (lf 16443662563)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 14832804051) (lf 3383707)) (node (node (lf 14563877001) (lf 131956025983066) (lf 14563877001) (lf 14563877001)) (lf 833265998702641304) (lf 14832853195) (lf 3359055)) (node (lf 1466531) (lf 113812943986823) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 10604068894) (lf 24740957921293) (lf 24740957921293)) (lf 11879686285) (lf 132505178595533) (lf 136905641320661)) (node (node (lf 1237015) (lf 14631256154) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 12617996333166656897046) (lf 3522847)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 499757) (lf 121510733389981) (lf 3490135)) (node (lf 56628003282983) (lf 14027399367) (lf 136904835670185) (lf 100065222246416))) (node (node (node (lf 43433863553039) (lf 14362001443) (lf 43433863553039) (lf 43433863553039)) (lf 11812593834) (lf 1728595) (lf 136905574121688)) (node (node (lf 87421443301523) (lf 1876163) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 48934106505241) (lf 3506479)) (node (lf 51129237020685) (lf 680003) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 62129722712109) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f724b6c49f09dd 0x168a4b7c299051a 0xe924b8c37b0702 0xf7c222497387ce) (w 0xe9c2d149758892 0x25e64b7861e92ef 0x1c644bdc7c70ee9 0x1b563e386d492fb)) (q (w 0x1f1c38c497f8e32 0x1c8e35e87229303 0x1b741ba86bb0e41 0x260e3d887ae8e43) (w 0xdd433a89858e3a 0x1ebc3d88796930f 0x262e14c83749313 0x1bea28ac5150749))) (q (q (w 0x16e4339498d8f8e 0x1afc3e286a2931f 0x264e3e387aa9323 0x1eaa4cac7c70f89) (w 0x16e44c785a312f6 0x1cbc3b586e8932f 0x1dea4ccc391038a 0x26762d4899b8d72)) (q (w 0x1a8c4cac9950f55 0x1eac33a499f931e 0x1bee4c086fa9343 0x21524c9c9930e15) (w 0x8842f449a38336 0x269e20f8972934b 0x1f1c3c949a9888e 0xe924d6c7c51357)))) (q (q (q (w 0x1b7a233c46108ce 0x79c13849af8d7a 0x26ce14683749363 0x1f424dac7cf0d45) (w 0x1b7e36f86a30d7a 0x26de37e879b0db5 0x11224dcc1db0621 0x16e44bc49a99352)) (q (w 0x19c6338861e92f3 0x1c0a4ddc46b088d 0x46c0cc47038f6e 0x26fe18e82f8937b) (w 0x19a24e0c4050881 0x109c313466985d2 0x26ac3ba49c38c56 0x186a4e2c6190eeb))) (q (q (w 0x17ec2dc86791312 0x24fc14e8626938f 0xb1a4e4c5f90bf6 0x173c31342c785be) (w 0x27363d4872a9397 0x1a1a4e7c1fd0b5d 0x220400d49d18a2e 0x1afc3dd49d391ea)) (q (w 0x275e3cd874293ab 0x1db43a249d98f9a 0x1c3635b870c8e8b 0x276e3de87bf0e35) (w 0x159c42b49dd86e6 0x57c0b1801a93bf 0x27863e3876282bf 0x2364438815f11bd))))) (q (q (q (q (w 0x23e4442801a82bf 0x5940ae8161110b 0x27843dd415f82be 0x2364438801a82cb) (w 0x278e23183a490e3 0x278a4f2c3c50881 0x1f2c35149e38ab2 0x142e28585148f97)) (q (w 0x14562b4856d124d 0x9d44f3c6b90df9 0x11741d249e98e3e 0x214c2b7891493d7) (w 0x15c42b6885493db 0x159c46349ed93da 0x159c49c49ef918a 0x222c00d49f19256))) (q (q (w 0x27ce3e3870a9117 0x1c624fac9850ced 0x27e617e89f793e6 0x1b7417e86bb0e21) (w 0x1d6e3d8875a93f7 0x1f1c3ab49fd8db2 0x6a500c7ab13ff 0x1f32436c8c110da)) (q (w 0x1bf635186fd0f36 0x1af43804a0384ea 0x1c0618e89348d7b 0x7f41884a05918a) (w 0x28263df87bc940f 0x1a0a35dc6bb0db9 0x26043ab46dd8a2e 0x1c543dc86e28eaf)))) (q (q (q (w 0x1abc3824715838a 0x762357c6e7056e 0xe42440c92b1102 0x1ad43754a0b8e4e) (w 0x128427846b5838a 0x6ec0df83108dd7 0x5ac0b38884941b 0x5ac0cc4a0f82de)) (q (w 0xe0c1c384f49423 0x28563e3873e9427 0x1d6450bc7bf0ec9 0x286e4eb86da9433) (w 0x287649885cf1259 0xf4250fc3130d05 0x15bc4954a218706 0x15c44244a2390b6))) (q (q (w 0x277c42a4a259152 0x15bc2b5892693bf 0x15bc47a49df93be 0x7f41414a2790a2) (w 0x11141e8805b1453 0x121c49d43d1888e 0x26043e24a2b92ba 0xd843e2c6a306e6)) (q (w 0x28b61b088269303 0x16d2517c3611079 0x9f2518c3830712 0x11a414e862904b6) (w 0x21942b589429467 0x28de2dc85a6946b 0x28e643285711249 0x28ee432856f1269)))))) (q (q (q (q (q (w 0xcba390c7210325 0x6a197c9550e2a 0x6a38ac869114e 0x6a434ca13141a) (w 0x217a43ec8f110fa 0x28f64318a0d8afa 0x9fa06ec2e101b9 0x26dc0c942e1847a)) (q (w 0x12642784a3f84ea 0x8160dd82049483 0x18a431383e90bcd 0xb8c32182ca9487) (w 0x1f3e3b687ce8c87 0x1a02522c6df0325 0xc32523c5930b2e 0xfac3154a498582))) (q (q (w 0x1ae43cc4a4b87ce 0x1e263e38788949b 0xf242234a4f8f56 0xd140e7834294a3) (w 0xd1614583748687 0x27a614589e906e9 0x1e7a3d1c7b10f45 0x88c15447c78f8e)) (q (w 0x29564ed837094a7 0x79c4f44a578d3e 0x296e4ed869e94b3 0x1e7a52ec7c70f25) (w 0x1eac33c49d593aa 0x1a7c35b87c094bf 0x165430846b78f5e 0x1a6c50487ac8f5f)))) (q (q (q (w 0x1c641b84a618cea 0x29963db86a494c7 0x299e0e280070dc2 0x19da534c22f0462) (w 0x193c4324a6b8ca2 0x29be3df87a094db 0x1dda538c7c70f55 0x25923bbc7a10f7e)) (q (w 0xd841b947a1863a 0x9cc37d837294e7 0x1a9c35280068df7 0x1a9e1ef8a208d4b) (w 0x111a53aca090f29 0x193c31d4a778066 0xbf44c9867894f3 0x112435384449327))) (q (q (w 0x298a53dc4090d4f 0x1c2e17e870b0d7e 0x207a531c2570485 0x228253ec31b063a) (w 0x11941d24a7f863a 0x2a0e06f81989503 0x1c3a542c1e70b51 0xc741ba470f8d72)) (q (w 0x2a262dc8678950f 0x1c7a39fc9ab0e7d 0xdd435cc7990d72 0x26ae18e89128f33) (w 0x9fa3c6c79b0f19 0x9fa12cc25904ba 0x1c3c3bd4a8b8436 0x1dee3df878a8e1f))))) (q (q (q (q (w 0x111a3c5c4c10951 0x76c2d84a8d88ca 0x2a3e2fc86248b63 0x1c9c3a6c7b70e99) (w 0x2a4e2db85a29523 0x15e24f1c55713c5 0x5a44384a9588d2 0x22dc14587f4952f)) (q (w 0x2a6e28086789533 0x2a76133828d1531 0x1a8254cc96f1531 0x27fc3c94a9f8bf6) (w 0x2a8e01881989543 0x13c41dd85070749 0xeec2794aa589ea 0x10fc2794aa78a1a))) (q (q (w 0xe9425e84bf0af2 0x1872554caa7154a 0x1ec43bc4aab8bf6 0x81410e830c8ef3) (w 0x2abe1e28448955b 0x13d2558c5590749 0xe92559c031006a 0xeec2204ab5898a)) (q (w 0x2ae62318446956f 0x179a55dc1d30559 0x2af63128629044a 0x2afe283850d0749) (w 0xe92560c3c709e9 0xabc1884ac38a3e 0x2b1e0e68346958b 0x18da564cabf09e5)))) (q (q (q (w 0x1e7e2be86bf0f3e 0x199a565c4bf0749 0x2b3633f868705d2 0x19da558c5571561) (w 0x2b463278acf8a02 0x2b4e2db864d0cfd 0xc4c56ac5b70d0d 0x1a0c11485e495af)) (q (w 0x1dd42d34ad98cfe 0x8943434adb8c3e 0xa0c11c82ad0446 0x1e342fa4add8502) (w 0x27ae23189ea95bf 0x1122570c4690881 0x159c4e94ae38706 0x2ab41884ae5910a))) (q (q (w 0x202c400801a955b 0x2b9e1c28ae29003 0x2ba648d85691271 0x1afe35f87bb0d41) (w 0xe440038a650e4d 0x32401d80370e4f 0x29960998135019a 0x2bae49285691285)) (q (w 0x21f20e3c1c70035 0xe92576c8850ad2 0x165c5664aef88ea 0x15a44614af18cfe) (w 0x15a44084af3918e 0x159c48a4af5901a 0x274a57bc515122e 0x23c257cc87d0ada))))))) (q (q (q (q (q (q (w 0x24ba57dc8f50ada 0x1f9a57ec91f0ada 0x22aa57fc7e90ada 0x2482580c8a90ada) (w 0x237a581c9310ada 0x24ea582c8dd0ace 0x22b2583c92d0ace 0x2042584c8ab0ace)) (q (w 0x200a585c80f0ace 0x1a82586c8a10636 0x24fa587c5fb0aa2 0x160a588c9310ace) (w 0xf841e645838b22 0x19fc11486829627 0xbec4fb8374962b 0x2c6603d87de962f))) (q (q (w 0x28a357c6af0389 0x2662215c4250856 0xca425c841d04a6 0x60c34f86a1064a) (w 0x1b443dd83710302 0x3ac0c741838e32 0xaec18642538ade 0x1b463df86d6883b)) (q (w 0x193c35189950ced 0x2c6e50b87c8932b 0x4d258ec6a30a62 0x1c9a01cc039065a) (w 0x60a196c3f307f2 0x16ca0c1c3610296 0x13c21f9c3e907be 0xd841b843f98a1e)))) (q (q (q (w 0x27d64fa8370963f 0xe6c2bc81ab08f9 0x10a43084b21873e 0x1afe35f87628c23) (w 0x1023b1c5fb0be1 0x89c017c02f07ca 0xf962e7862a844f 0x1d2a368c6d10ec9)) (q (w 0x116e22d8391139a 0x120624484810e4d 0x1486290851b0749 0x19e414285b70c55) (w 0x2b0a3a5c32b06ea 0x11bc57747658a32 0xfdc0a58534939b 0x189413086109587))) (q (q (w 0xf1427a4aef8c56 0x2a2e54582829647 0x64a592c0590889 0x16ba593c4df13fa) (w 0x1d7a594c1f90ba6 0x138c3e7c6a30f9e 0x2cb63e486a29657 0x1ef63de87bf0f91)) (q (w 0x2cbe34d87c98d46 0x168a398c7310721 0x1db43af49c5938a 0x1a8c3de86a08ebf) (w 0x2cae07d8b2a8f7b 0x1862598c1a30249 0x1c4a599c98f1312 0xbec3e887138e4a))))) (q (q (q (q (w 0x112c30c4b358d46 0x13bc01984f0966f 0x2cee23484449673 0x1a1a59ec71305fd) (w 0xf3c2774b3f89ee 0x13dc2774b419672 0x2d162878ad89687 0x8125a3c50f0af1)) (q (w 0x2d26185830d0062 0x15e25a5c0fb031d 0x1a8a5a6c429084e 0x6b440149ad935a) (w 0x2d462dc85a2969f 0x1a1a5a9c0bf0619 0x2d562eb85af043a 0x175c5abc1f90b5d))) (q (q (w 0x1cae395839096b3 0x16b42d780350799 0x2d761e485b496b7 0x26962d689a50b69) (w 0x17925afc5cf0cfd 0x6ac3ee4b618442 0x3ac4014b6388a6 0x2d9627b852309c6)) (q (w 0x200a397c72f0721 0x68c2934b678656 0x2dae195837096d3 0x168c2d4820f0b99) (w 0x2dbe2878b4096db 0x1a0a548ca910721 0x1db43b34b718a3a 0x2dce07d82fa8ecf)))) (q (q (q (w 0x61a5bac99f116d 0x2dd44594b7780d6 0x2de62838b4096eb 0x14ca5bdc8a71602) (w 0x10da58dc6a31636 0xf142774b7d875e 0x2e062e7862496ff 0x276621b89d90d45)) (q (w 0x6425c1c32b13e9 0xe9c21d4b8580fa 0x37c3cd84f30e86 0x1d0e3518a450f9a) (w 0x1d0a5c3c31b06e9 0x1f43ee474380fa 0x112c23589789713 0x2de05b80dc92f3))) (q (q (w 0xb2a06ec1c10b05 0x6ec10142cb837e 0x8260dd82088407 0x129a2c1c5970cc9) (w 0x165c33344a7870e 0x16160e085848ccb 0xb221e6c3830799 0xe1c25542c9837e)) (q (w 0x8fe0de823e8957 0x902121c1bd0485 0xe1c2524241837a 0x12a61c384a8894b) (w 0x81a256c3870959 0xe0c1e742078376 0x199e2cb8668879f 0x1032207c385081d)))))) (q (q (q (q (q (w 0xe14205440d870a 0x19a61c289a68817 0x17822f1c5930bc5 0x164c2f245e18b26) (w 0x17a62c985e88bcb 0x179a307c5950c1d 0x6fc16345e78b26 0x190e0df8642858f)) (q (w 0x298a3c5c3870f15 0xe0c58949a7837a 0x17262c585c894c7 0x10021dcc37b0771) (w 0xdf41ff440186fa 0x8d60da823487ff 0x17322e5c58b0b95 0x163c32e45cd8b16))) (q (q (w 0xade0db82b68cbb 0x7b215ac1b70569 0x163430541ed8366 0x124e1bf84928c17) (w 0x1242247c37f091d 0x6d4119449186fe 0x7be0d981ee8467 0xed21dbc37b076d)) (q (w 0x6e42c043b586f6 0x15fe0dc857e8b03 0x2c82197c89d065d 0x541e84b138ac2) (w 0x2a965098aa487a3 0xcb2534c1b514d1 0xdfc240432d86fa 0x2aa65098aa88903)))) (q (q (q (w 0x1a590c56f16c9 0x1acc00346b18d62 0x1aa635480068d67 0x1a355c6ab000d) (w 0x1b840e240078d5a 0x1b8637181c48d5b 0x712371c6e50389 0x1ba40e246e58dce)) (q (w 0x95637c8254838b 0xe4216ec70905b9 0x1cb41c846e78e52 0x12ee3aa84ba8723) (w 0x1a8a374c7d10d45 0x1efc36946a38f9a 0x9563df82548da7 0x12ea16ec7bf05b9))) (q (q (w 0x1ec436344bb8f7e 0x1b0e3cd86c28d8f 0x1b2a364c76d0d91 0x1edc3b746cb8e4a) (w 0x1c263db87328df3 0x1bc2376c7b70dd9 0x1ee435446f18f6e 0x1b863dc86e08d53)) (q (w 0x1aaa373c7b90dcd 0x1ea437146ab8f52 0x1c963d4872a8dc7 0x1cf2377c7910ddd) (w 0x1e4400347298f22 0x1b963c886e4800f 0x1b3a1c8c7910721 0x1dac39b46cf8ed6))))) (q (q (q (q (w 0x1cb63b587508e57 0x1cba358c76b0d61 0x1c5c37b472f8ed6 0x1ace38b86b28def) (w 0x6a0ddc1bb0035 0x70400d41cb8396 0x6c60d8801a8383 0x6a0dec1bd0035)) (q (w 0x72400d41bf837e 0x1c5e43b801a8393 0x6a399c8890035 0x223c00d4737908e) (w 0x1d4644d801a8e7b 0x6a3aac8970035 0x227c00d476b904a 0x1dbe449801a8edb))) (q (q (w 0x76200dc7db0035 0x4c0ec400d801a 0x5e00b81d88027 0x16020ecc87903b1) (w 0xe042bf45818702 0x16062c485808aff 0x222a2bfc5890afd 0xe2406e479191fe)) (q (w 0x16162c8858481bb 0x6c20e0c3890381 0xde438b41b190ea 0x1c5e47e873286f3) (w 0x1cda0ecc8ff03b1 0x240c39e473390a2 0x1cf648787508e6f 0x1daa3a8c90b0ea9)))) (q (q (q (w 0x244c3b64755905e 0x1db6483876e8ed7 0x2d2a00dc7e50035 0x241e8476f8ade) (w 0x1e6e2b78b2a87a3 0x11023d4ca171659 0x62c21e47b1874e 0x1d6c4eb853709ca)) (q (w 0x2cb43e586a3142e 0x1ee61fb8b7c8f6f 0x22a23a0ca170e81 0x1efe22584690f72) (w 0x9840e685e70c55 0x1f4655e87cd8f5e 0x29fa3edc68d1145 0x19d2412c8490236))) (q (q (w 0x186c34e884786da 0x26445268a090f56 0x81243bc6a3165a 0x340df402d805a) (w 0xcac58f48798026 0x222e1fb8b1c9113 0xdd2447c4290c51 0x17044cc48938656)) (q (w 0x2fc55648978b7e 0x264438c489b8016 0x23fe4d6861c913f 0x1c1a368c6d10321) (w 0x280426f4a7f8d62 0x2da42bc4a018cee 0x2cae2018444963b 0x6425a5c14b0edd)))))))) (q (q (q (q (q (q (q (w 0x22a25b2c43d1436 0x9843d74b7d96fe 0x1a8a5c5c6250c56 0x22d445b87630f1a) (w 0x2e3e14c861c971b 0x112c235896f0c39 0x3e407a86b29723 0xd7c35a4b938326)) (q (w 0x25bc5168372972b 0x2e6632f8b5e972f 0x2e6e1d883a90e4d 0x18625cec49716fd) (w 0x2e2421c4b9f935a 0x2b0a5c4c44b08f6 0x293430e4ba18aa2 0x154435f8ac29747))) (q (q (w 0xdd235fc827145a 0x2d8c4134ac3913e 0x2e9605f84a696c7 0x1a725d3c26114a5) (w 0x1afc4244ba994ea 0x22422784808d7f 0x261433c4bab8106 0xa142db8bad86ea)) (q (w 0x1c525d7c6290c4a 0x2ec60098017001a 0x1ef25d9c6df031d 0x1ef645a88b70bf6) (w 0x2ed616281110619 0x13d247fc5fb11fd 0x14645cc4bb78796 0x2eee504869e9773)))) (q (q (q (w 0x2ef603c83b30875 0x121c3df87410a61 0x11a445483f70ad2 0x2c242b48b7c8e83) (w 0x3c450047bf915a 0x14c43b3877c9403 0x1df61fb83af0b46 0x2cb25bec5f90c51)) (q (w 0x17ec5974bbb9776 0x22ec32788b5177f 0x2f0645b87db1172 0x2f0e34d85fb1169) (w 0x19d25e0c5491781 0x16e440188a10642 0x212445981090236 0x15ac3df8b7b154a))) (q (q (w 0x1f044c18bc11612 0x13142a488b71786 0x193c2ab88ad097e 0xe943ed88b91176) (w 0x1a6a5e0c8a71162 0x2af43d185f90f82 0x22d42be87410c6e 0x22ec32788b1090e)) (q (w 0x2f0e45987db1172 0x2e2c30881cd0bcd 0x2d045e2c469157a 0x13142a48bc31156) (w 0xe942ab88ad097e 0x2f0e5e088a71162 0x14c431b85eb0d35 0x27843e385eb9412))))) (q (q (q (q (w 0x2f1e32787ab0f5a 0x60c0a589e10a65 0x13f440181a31092 0x16dc5e386730a02) (w 0x121c45a85751716 0x219c45288af1156 0x22b42b088270a92 0x22e445d864f0aae)) (q (w 0x229c45883a50fb6 0x2e8441241839782 0x2cb43d58a170cea 0x15d45c585b71322) (w 0x2dfc27888a9116a 0x12fc2628bc30306 0x155c4568561104e 0x1f6c45c88bb0c9e))) (q (q (w 0x2f0445388b1074a 0x1efc5e28b7a8307 0x12fc2628bc10306 0x229c45883a50aae) (w 0x1f0c39183768307 0x15241b087bc86ef 0x288422347bd904e 0x103c5e0c009104b)) (q (w 0x1df445484451787 0x22cc45a857d0e82 0x22ac24387bd16be 0x155c45685610a92) (w 0x19fc2db87db1172 0xe9426284c90306 0x10da3a0c8a71162 0x1afa3bec6190e7e)))) (q (q (q (w 0x114c3ee86bf834a 0x22d42fd83f70efa 0x22dc56c8b7f1152 0xe9c33f85b71162) (w 0x1de43e5477d89de 0x22cc45a857d0b46 0x13bc1d3877d16be 0x22b42b084bf0e82)) (q (w 0x16dc3ed88b90aae 0x131426481830cfe 0x1d0645388b1074a 0xb7c17283550d21) (w 0x65c222833f00b6 0x424089811b0e2a 0x2ce44248ad908d2 0x15ac3df8b7b09e2))) (q (q (w 0x2c5434187411612 0x12fc26488ad0306 0xe943ed84c50aae 0xdd20c1c8a71162) (w 0xcac07584df0eae 0x25bc40188490a02 0x1c560d581a9033e 0x10d419684fd09b9)) (q (w 0x2ecc0c880f501f2 0x14dc4da875f0d76 0x1a7a196cb2d142e 0x15441b0874193ba) (w 0x2224401477d8c9e 0x25bc3e181ad0e46 0x15441b0877d0d3e 0x37c27947bd8c9e)))))) (q (q (q (q (q (w 0x22260a588268f7f 0x19da500c3211401 0x193c2a883610d6e 0x2dee32686368d6f) (w 0x2f1628080eb164d 0x2f1e2e486b30f0d 0x2124413814b0659 0x219c45781a30352)) (q (w 0x212407584de865b 0x1e0c2e44bc993fe 0x154452d4bcb8dc2 0x209c5168a5b963e) (w 0x193c3a18849033e 0x293c3b147438656 0x293e327857d131e 0x2e225e2c07d1789))) (q (q (w 0x1d2a5c4c9b50e8a 0x1b6436a89830e32 0x25bc1958798979b 0x68c0d2880312f2) (w 0x22dc2b588490af2 0x1e662b488a9152a 0x67c3ee8bc51091 0xcac35b88270356)) (q (w 0x121c19688030a02 0x22d41fb89d8865b 0xcb445584ef074e 0x1ef441349d99152) (w 0x1c5645b84870e2a 0x2dfc45989ad12f1 0x2a5445b87151156 0x25e62bc844b13b2)))) (q (q (q (w 0xcb44548a950e29 0x2c4c44485368e2b 0xfdc4da8b890ece 0x22264548849116a) (w 0x69440187430fb9 0x112c45488890346 0x22ac4bc847f0af2 0x12bc0c188bb0e2a)) (q (w 0x22e445388b1074a 0x17ec5c847158fb6 0x1d0e45a89910f26 0x1c5454a88b70af2) (w 0x1a3c45147158306 0x1c54444c8ad0fbb 0x181c30289988e2b 0x25e615786388c0f))) (q (q (w 0x209c3d5819f1791 0x121c32786b70cee 0x22ac40188890656 0x1c5427b85070a36) (w 0x22ec45388b1074a 0x269228dc7db1172 0x2a5445983c50b0a 0x15a428388a90f32)) (q (w 0xe943ed88ad1612 0x22ec0c188a71162 0xd845c1451b8a36 0x146e3ee851a8e2b) (w 0x1afa3cccba70c49 0x22dc23e8b130bf6 0x14640c185791152 0x146c45388b1074a))))) (q (q (q (q (w 0x276623f84f08d7f 0x1a0a35fc6bf1169 0x2c7c34f83130c9a 0x67c413855106c2) (w 0x2e2438c87bb1092 0x1afc45a83f71322 0xe9428c85791152 0x146c0c188a71162)) (q (w 0x1d0e3a188b68d7f 0xdd435cc6b90c3d 0x1afc54a87429707 0xe9428c81830af2) (w 0x1afe28d88a71162 0x22223a1c3af0b45 0x80c2d746bf8d7e 0x16142e78b550236))) (q (q (w 0x12545a084f11672 0x15a40d288ad08fa 0x1f6c4548a251602 0x22c41d285190af2) (w 0x27745874b01914e 0x2b4c30f49dd86c2 0x1c7c5048a4d0d3e 0x28b42a883730e36)) (q (w 0x1ae41b94b89904e 0x67c4b78b888d73 0x112c456856b1092 0x2a5445b857908d6) (w 0x1afc58087dd0a32 0x22c41d281830a36 0x15442994183914e 0x31444d451b8296)))) (q (q (q (w 0x25bc44988028d7f 0x1c8c449c1ab0352 0x1ef63de86e9104e 0x209c44dc2850ef9) (w 0x15e421485630c52 0x60c3de88b708de 0x1f6c45c88bb115a 0x2c062db86248f7b)) (q (w 0xee25c4c8b11761 0x76c2d743b9804a 0x2ec62fd869a974f 0x13cc27780bf0955) (w 0x182e3c7860a978b 0x18e23c7c5d10b59 0xf7c3124bc98af6 0xee421b4bcf87c6))) (q (q (w 0x8421e43b98872 0x10da5e8c3b109c6 0x16b220bc417082a 0x108c2064bd3874e) (w 0x2f5617a82b4881b 0x123a5e4c2af1791 0x2f5e31c86370166 0x13ca5dbc11d176d)) (q (w 0x10542f84bd9874e 0x1cc3594bdb8836 0x2f7e35a878697bb 0x2ec2548ca9117ad) (w 0x2dc0a14be18c9e 0x16d41f185ae97c7 0x2c0658085a297cb 0xe925f3c3cb09e5))))))) (q (q (q (q (q (q (w 0x1c641ba4be98786 0x2fb61f58b8a97d7 0xcb25f7c5f90c59 0x22b4243888b0a96) (w 0x22ac45d88b50fba 0xebc26e432d9172 0xcb63ed832c97e3 0x2daa5b3cb671329)) (q (w 0x224c5cb8b4f145a 0x22dc37487231127 0x13dc2888b66969f 0x11d4237818296cf) (w 0x224c45b4b6b8af2 0x1ba43918b6716d6 0xcb645d88b9065a 0x15242ad8a2d1775))) (q (q (w 0x22ec45c864f065a 0xe6c1ef8bc49127 0xe6c1e08bc4945b 0xa142db8bee96cf) (w 0x28241ba86750d36 0x1f2c59687231306 0x6a4401832b0dd2 0x1ef41cc839b0aca)) (q (w 0x22e432785730aea 0xcb45a785491176 0xcb63ed88bb1126 0x17461cc85d11715) (w 0xc2a3dec0df13b1 0x15741d248938586 0x4645f3455d8abe 0x2d3e08c84f28abf)))) (q (q (q (w 0x80a5b5c3e31599 0x2e5e2d785ad006a 0xc4418782df0595 0x2fbe08b82011777) (w 0x19a25f9c31306e9 0x3d42724bf5897a 0x17641d24bf78916 0x144c28483a497f3)) (q (w 0x2ff62ea85ac97f7 0x2d6a5f3c11d17cd 0xe925ffc5ad07c2 0x2b32292c5250a3a) (w 0x173c5af8c018992 0x131421289729807 0xe6c2ec8acc92e7 0xe6c1f48acc980b))) (q (q (w 0x1ab43788232980f 0x1f2c3d186369813 0x303616083109817 0x19fc607c5b70b4d) (w 0x304e19986829823 0x60a60ac3370d0d 0x2d1a60bc39b073e 0x199260cc41f0842)) (q (w 0x2d8a60dc5e5039e 0x18c434d4b638aa2 0x1eec30c8b631116 0x22e44c88b8d0f26) (w 0x22dc2fd888907ee 0x2b342db85cf116a 0x2d8e60b832d1162 0xe9c1d78bc51155))))) (q (q (q (q (w 0x27342f885f91602 0x2cb45c687790ef6 0x2d8c459857d0f96 0x22e429488b1114e) (w 0x305c44488b507ee 0x1f3c2438bf09603 0x53c2a6872696c7 0xea4424819f104e)) (q (w 0x137429b80e501d6 0x1d7c3b38bd109be 0xfdc44589b50e8a 0x22ac4018487116a) (w 0x1d9428785230822 0x22e44448b0109ee 0x229445788b1114e 0x304a196c32d10ce))) (q (q (w 0x3a40c7454d8cc2 0x22261ad837090cf 0x2c7a196c7db0659 0xfc43d848af913e) (w 0x2e361e285ac9603 0x111a5e8c6630d05 0x13041d24bf1878e 0x176c2e782049827)) (q (w 0x195c1588638983b 0xe6c1dd8bc4983f 0x308e08a8b229843 0x1a7a068c0d1018d) (w 0x11fc27a4c258c9e 0x30a63738734984f 0x30ae14982970d69 0x30b62e081e30b49)))) (q (q (q (w 0x64a617c2f30ce9 0xfc42224c3181f6 0x30d62108ab49867 0x13c261bc3e30881) (w 0x189261cc4a3022a 0x173c4f28c3b8846 0x117c5404c3d88be 0x11942ec8b8a9503)) (q (w 0x119455b4c3f874a 0x310625184f0956f 0x111a621c2230c55 0xeec2234c45878a) (w 0x1f3621187cc988f 0x2af261dcc3b1715 0xf8c5c547cd8f9a 0x11962328399088e))) (q (q (w 0xad2624c4211595 0x173c5c64c4b8e0a 0x313e2db8b8a989b 0x2d72628c3d90b45) (w 0x12f42554c538402 0x13cc05f8b7e98ab 0x2ec5914c57878a 0xfac4d24c598186)) (q (w 0x1d7c3d24c5b8b5a 0x3176326863a8f4b 0x1a025fec3bd17f9 0x137a62fc5d7066e) (w 0x121c26e4c61890e 0x31963278b7498c7 0x13ba633c64f13e9 0x2dd2634c3bb0946)))))) (q (q (q (q (q (w 0xcac32783c5175e 0x200c27b88bb0a4e 0x60c21187db1172 0x27ac222844707c2) (w 0x22a445388b1182e 0x1f3c5904b75865a 0xe9c5ba850f1156 0x22a460b89eb088e)) (q (w 0x2c8645388b1065a 0x2c9e0758487164d 0x21223edc7db1171 0x15e40cf81a91642) (w 0xcb44548c1713d6 0x1392590c8a71162 0x22e250cc5311432 0x228c50c84870d1a))) (q (q (w 0xe9c1dd88ab01d6 0x27ac222844707e2 0x22c419688a9182e 0x21244018183114e) (w 0x156c456819f0352 0x2c8659085490ac6 0x111c1d387cf18c5 0x22ec55e8c648f9f)) (q (w 0x305c4f5850f078a 0x229c458832d1152 0x17e45974b7589ee 0x22ec327844716ea) (w 0x305c4f5850f0a1a 0x229c458832d1152 0x2c8441388ad0aa2 0x22ec3e788aa9177)))) (q (q (q (w 0x22a460b89eb09ee 0x22b445388b1065a 0x22ee21084448f9f 0x27ac3e785790aca) (w 0x22c419688a9182e 0x1102196cb21114e 0x1f7419647cf8a7e 0x1f761de87ce865b)) (q (w 0x111a196c32d0fb5 0x1b445d047db87c2 0xe9421486248da3 0x22c62e785ac914f) (w 0x1a02590c4c70cc9 0x19643034b7585d6 0xd241854c658cb6 0xc405f81ba98d7))) (q (q (w 0x31be1e384f298db 0x31c635686f10469 0x2352639c51109e5 0x11842074c758656) (w 0x12f44d444618892 0x31de56083c709e6 0x1a7a444c3251111 0x31e61ad837105ae)) (q (w 0x31ee14382890d59 0x31f60a881530d61 0x31fe2b185610749 0xa240e24c818af2) (w 0x4c4364c83850e 0x20a2642c8cb002e 0x193c31b4c8786c2 0x32160068c849913))))) (q (q (q (q (w 0x9fa645c2a304fd 0x12f42534c8d853a 0x2a2c1038282991f 0xa044d382829923) (w 0x324e0fa85ae934f 0x103a5d2c4bd1749 0x25f42d24c95883e 0x32164658c8492fb)) (q (w 0xa345d6c5b91759 0x32661108206992f 0x64264dc1f504f9 0x1f3264ec14b0ad6) (w 0x10242244bed97da 0x3006600867e993f 0x306e5668c1b15b1 0x18da52eca5d0c31))) (q (q (w 0x193434247778eee 0x328e17182c89943 0x32962778c6d09e5 0x16d42db81db1325) (w 0x1c3c2d449938b5a 0x188c13f470f85fa 0x169413485f2994f 0x29344cd878d0c36)) (q (w 0x32ae35e82729953 0xdd258bc31b162d 0x315427949f993f2 0x32be1e38ac1195b) (w 0x90a658c0bd037d 0x269c6488207039a 0x111a659cc9100ae 0x13ca64ac449192a)))) (q (q (q (w 0xf3a5fac44717ea 0x32d627a84f107c2 0x9245334cb78942 0x32ee0fe830e9973) (w 0x2372385ca7d0e15 0x6ec1414cbd8d1e 0x2abc1034cbf837a 0xa0413f821d00b6)) (q (w 0xf1402d8c909983 0x27e2661c447088a 0x8841014cc58636 0x1112663c5ad0b6a) (w 0x332e55e8cc98846 0x331a666c3c50b69 0x5b454b4ccf878a 0xb2c1864a9782de))) (q (q (w 0x2eec10281cf043a 0x334e65684f499a3 0x77e0f481df14cd 0x306a66ac57d0c6d) (w 0x2ea430d4cd78776 0x1a1c34185b70c9a 0xdec61483b49753 0x336634787e09853)) (q (w 0x22f266dc68f100d 0x18ea66ec8c70d1e 0x1af41384cdf94de 0x164c5c6894699c3) (w 0x1a3c4724ce38b22 0x2abc5fa8b2299cb 0x139c4d44bf5878a 0x10142224ce7897a))))))))) (q (q (q (q (q (q (q (q (w 0xe042c48a6699d3 0x1654312894e99d7 0xf8c2794ced8b26 0xb9419f4cef87d6) (w 0x2f62678c683162a 0x193c33a4bd989ee 0x33d6347887099e7 0x274a67bca6f0c79)) (q (w 0x49267cc1170222 0x66267dc0090022 0x45c6584cfd99f2 0x4da67fc30f0616) (w 0xefc5464d018196 0x340e2e785ae951b 0xa2c682c0f11989 0x6940d187eb1616))) (q (q (w 0xffa683c56713be 0x1d3c03886010e52 0x124c37d85f30bee 0x15ec49e84e114d2) (w 0x16dc2d985af074e 0x19e4633865b0cb2 0x23dc49b85010cee 0x1c643c489ff0ace)) (q (w 0xa2c1ba871d1306 0x12e401d860687ff 0x173c09981351622 0xb4c341868109ee) (w 0x23dc44189370c9a 0x1b9c3a484588927 0xec03880990c0e 0x4cc09a8a6502fe)))) (q (q (q (w 0x2c4201dc5550aa6 0x13dc27f8a950c0e 0x24dc57b85150076 0x15242b388f71106) (w 0x1a344a0403b8aa6 0x1166158817f960a 0x159c249803b0d3d 0x173c30d8b108077)) (q (w 0x193434084938b6e 0x250c22c803b0d3a 0x159c28a836107fe 0x1c6c50480f1162e) (w 0x1b0c526871d0d8e 0xa2c18d83750e3e 0xec159817e8077 0x2c2c14580f1162e))) (q (q (w 0x6940d188350fd6 0x7940ee8b07033e 0x277c68381db03ce 0xb04582403b8ace) (w 0x277c088830d03cb 0x67c1a8817687ff 0x22140188aa3061a 0xec4638cff07fe)) (q (w 0xee2b388f913be 0x277c08b811115c9 0x1166327894087ff 0x24f225cc1db1589) (w 0x29342348b111556 0xec18983750e3e 0x6943f5828b0896 0x1bee57b856713be))))) (q (q (q (q (w 0x1114394c421081d 0x1bec551c5790e93 0x18bc2c246fb95ee 0x9d40ed85af11f2) (w 0xc4c1ba8719131a 0x159c0d287eb0516 0xec37d867d13be 0x341e3468b04958b)) (q (w 0x5fe2b38ac502fd 0x231c1ff81e50621 0x76c0bf8b0703ce 0xdd438c898d04ea) (w 0xc4c0d287eb0516 0x5fe2b389df0076 0x7960cc81671609 0x5fc0388a6501be))) (q (q (w 0x20d447b8883126e 0x1b1c0d18b0b033e 0x1fac14583750e3a 0x277c01d8313034a) (w 0x1bec3b2841109ee 0x5fe2b388f913e2 0x18f431b82d30569 0x5dc34689410afa)) (q (w 0x39435887070332 0x299406f84db01e2 0x20d447b8883126e 0x2b162b38885003a) (w 0x2b14038823104e5 0x22145288b07127a 0x15dc3b2841102fe 0x2bdc4f886fb09ee)))) (q (q (q (w 0x68c585819f11f2 0x1b1c38c87c7131a 0x1fac14583750e3a 0xec1898567034a) (w 0x1e64315407193be 0xb142c2417f88d2 0x16cc18883c915ca 0x2bdc1ff88f90b5e)) (q (w 0x79457246fb8686 0x325c58386fb0402 0x19e42db817f1622 0x250c1a1850107fe) (w 0xdd438e898300e2 0x68c3f58b0b0516 0x277c01d8313034a 0xee133856715ee))) (q (q (w 0x187435286090d59 0x115401b80cb0192 0x1c653281350266 0x7960cc8a0f1609) (w 0x14042e2807101be 0x23dc44189371286 0x20d401d80430012 0x1b1c0d18b0b033e)) (q (w 0xdd438f8a4d0e3a 0x6943f5828b0626 0x71237dc9df0ace 0x172c12283dd1a02) (w 0xccc19b87870026 0x3bc46386b30d62 0x24dc03880f101ca 0x10c2b388f71106)))))) (q (q (q (q (q (w 0x2721eec66b0626 0x1acc398806108aa 0x33406480ef0f33 0x8642e38137026a) (w 0x23dc441893707ba 0x4de18980430ace 0x9d406480770f31 0x1de10c820f0262)) (q (w 0x4bc37083590309 0x187404e841b0c12 0x1e0c373806108aa 0x13fc26a80770b96) (w 0x1bec335813709f6 0x220c49b89f10b32 0x20d401d804311ee 0x26340d18b0b033e))) (q (q (w 0x1b1c38d86d30e32 0x1c7c3618a4d0e3a 0x1fac145831306ea 0x1864ef8567034a) (w 0x8bc02f85ff04a9 0x110a02fc28b06ba 0x1d9428f84051442 0x1de57b800913e2)) (q (w 0x1acc13a80270261 0x6040578093012e 0x32c1ac82dd030a 0x1b4c38c898d0d6a) (w 0xdd438e86c70e36 0x136c03840938516 0x1cc406684fb0976 0x15e432685490126)))) (q (q (q (w 0x2e4422a80770cfe 0x23dc44189370c3a 0x2c2c021826711f2 0x293438e86c70346) (w 0xec49e805f0e3e 0xa2c1ba871b15ee 0x67c41a81a50fd6 0x24f42fd856713be)) (q (w 0x16e42de85bb1286 0x159c1898061160e 0x277c0d2817f1622 0x24f202fcaf704ce) (w 0x17c30d80618bf6 0x2bdc133817f1622 0xc4c1ba871f149a 0x159c0d287eb0516))) (q (q (w 0x17ec30d405f93be 0xdd438f8a4d0127 0x6943f5828b0626 0x159c49e805f0b6e) (w 0xf8c5e0409793be 0x25c5888469088e 0x17c57b803b0b32 0x124c0308b10812f)) (q (w 0x2a6c4a180618b9e 0x17c2db8097160e 0x1c7438f8983149a 0x68c585831306ea) (w 0x159c0d287eb0516 0x1764412405f93be 0x24c588809788d2 0x2a6c4a18061127a))))) (q (q (q (q (w 0x1c7438f8983149a 0x2bdc01d800906ea 0x1fac14581a31616 0x16dc4ef8567034a) (w 0x2761f18a2080c3 0x132422184050ac9 0x2bdc03b85790d06 0x1a7203bc009013a)) (q (w 0x193450483610bf6 0x15dc30f8ad90f2a 0x2c4403b844b08c6 0x23e44f8893d012e) (w 0x67c41a8af70012 0x29ca03bc5b713be 0x112c30f879d0e46 0x1a0c2648578812f))) (q (q (w 0x111420283a50eca 0x173c2ea8b11012e 0x184195894300ee 0xec47c89f10b6e) (w 0x2c2c0cf883515ee 0x6943f5828b0346 0x18602f89df0ace 0x1de2bb8ce90ec9)) (q (w 0x159c47c89f10d0e 0x18402f8af70076 0x32401b8bc680bf 0x4cc09a8071071a) (w 0x2c94541803914ca 0x23dc44189370b32 0xe628080430ace 0x17d42f8822f19d5)))) (q (q (q (w 0x32c0648037151e 0xfc45418133026a 0x24f458886a7164a 0xe458385b90b82) (w 0xec02180091106 0x1840cf883515ee 0x1b1c38c87890a02 0x260c54d871f149a)) (q (w 0x1fac14583750e3a 0x17c4a1832b034a 0x277c0d18b0b0ace 0x170c6328b90806f) (w 0xdc2348b110b8a 0x260c5268a9b0cee 0xcac1ba871d0e3e 0xa2c02f89430a02))) (q (q (w 0x6940d187eb1616 0x159c47b8883126e 0xde57b89df04ce 0x15e201cc3e11441) (w 0x2e04293403b8aca 0x17ec51085791622 0xe641cf84210846 0x8b449e840f0bea)) (q (w 0x1e2417e81db0506 0xfc458f871913e6 0x27bc18d80df088a 0x2c24223803307fe) (w 0x68c585803715ee 0x159c4ef819f106a 0x1861a9828280bf 0x6642238a0f006a))))))) (q (q (q (q (q (q (w 0x2bdc584805f160a 0x17e2b389df006e 0xf441cd83e10075 0x164202819919f6) (w 0x2c24222844700be 0x68c0cf8af7006e 0x14045d6403b93be 0xc140f2405f8656)) (q (w 0x2c1c02f89430d0e 0x7c40fd81fd0bca 0x2c240ed8d05118e 0x118c0d18b0b006e) (w 0x11a458882990aee 0x6943f58af70076 0x1a1a038c9df0ace 0xab411282230aee))) (q (q (w 0x11a40d2828304ae 0x2c2403882810076 0x25e4ef803715ee 0x19dc30e85c318c9) (w 0x1c7c4c18a4d1536 0xcac28083750e3a 0xab410580971286 0x1c4141828104ae)) (q (w 0x112c2348b110532 0x68c3f58b0b0076 0x23dc01b8b09034a 0x277c2b389371106) (w 0x15f431c403795ee 0x1fc04687d68077 0x214c03d87e680e3 0x143c4f6407180e2)))) (q (q (q (w 0x3261d7843a812f 0x2912065c4530c3d 0x3ec26f40cd811a 0x4c658f8820825f) (w 0x4de11986b10de9 0x254c009800d0e79 0x4c006887082ff 0x6ec13e418191c6)) (q (w 0x764009800d037a 0xd5434682c8830b 0x61600b818483cb 0x95629e84bf0955) (w 0x216c00680130e65 0xe3639f843885bb 0xb7642d801705b9 0xd842a88377153d))) (q (q (w 0xf760fd828286ef 0x189c31584270f5d 0x3fc0b381988927 0x13565f283cc8977) (w 0x129a26dc3a70b69 0x1a3c255451f897e 0x171e47180168b83 0x19fa2ffc50f068d)) (q (w 0x179a304cb4519de 0x273431546c799de 0x1b9e2c285ae8da7 0x10da37dc1fb134d) (w 0xfdc21c479587ee 0x2acc01a8cac8f33 0x2a3e089819894cb 0x21a2562c1190331))))) (q (q (q (q (w 0x7ec1884ae58236 0x315c33e8b8c960b 0x2e4624c83a49613 0xc425d6c5ab0cfd) (w 0x193c4914bc1869e 0x31963278962978f 0x334a656c64f0fed 0x2f40f24cd38d1a)) (q (w 0x15f44664d0186aa 0xe641cd85649a0b 0x342e2fd885e9a13 0xa02686c1ff0501) (w 0x1a3437341f383e6 0x11c423b83a48dcf 0x344601882809a1f 0x1a0434183eb16c1))) (q (q (w 0xe6c5b086869a27 0x34566898665098e 0x345e111821d0501 0xa3468cc5b90c35) (w 0xa9415382dc9a37 0xb3c0558bd49a3b 0xe4c4e685d097ab 0x1c2435645d18736)) (q (w 0x26d43a284389a3f 0x15e2690c56907ee 0xfdc42b4d23939a 0x349e1fb85349a4b) (w 0x271223cc4790749 0x1ddc2d14d298bf6 0x2f1400583ce8eef 0x17ec5cf4d2b8956)))) (q (q (q (w 0x8a41f585e8973f 0x175c2d74d2d8cfa 0xf3400584a69a5f 0x28062808a00879b) (w 0xda2698c46b0889 0x1a8a1b3c36703a6 0x28621b4c57d133a 0x1404403499d890e)) (q (w 0xfa42f44d3391da 0x191406282ca9a6b 0xc1c141464585c6 0xfa465385e49a6f) (w 0xe6c1cf847c994f 0x6ea69dc5791a73 0xc2a69ec16902da 0x21a44e94d3f85c6))) (q (q (w 0x156420385469a83 0x13bc1f18b40880f 0xc2c05e82ca9a87 0x11ec03842cb861e) (w 0x31ac1654d4588d2 0x31843d2863c98d7 0x88414047a5890e 0x44c65f4d47844a)) (q (w 0xa0c030823d0332 0x5ac0b38d409a93 0x111a6a5c11b137a 0x71a653c09d194e) (w 0x81c1a9823d151e 0x1a446a48d4b1922 0x103c4ba4d4995ce 0x176c2494d4d8732)))))) (q (q (q (q (q (w 0x13bc1f186869a9f 0x29260888a489aa3 0x354e0dd8ae710f9 0x16126aac08d1185) (w 0x133401b45858712 0x31b61c38c6c806f 0x9525d2c4e91749 0x165430842558186)) (q (w 0x2d862c98b608c23 0x30d267cc11b19f1 0xe1c6244c35870a 0x21e600b88789893) (w 0x3182097c56f025d 0x4745824c618ace 0x6062e38180960b 0x146a2e3c5690f71))) (q (q (w 0x15c45c2451b8ad6 0x2e162b48ba08f73 0x2d9a516c3e71459 0xe746024ba18a26) (w 0x2fde2b78bf6980b 0x33f2618c56f1861 0x6e46754cfd937a 0x35462898d5099d7)) (q (w 0x2d8a5f7c00b17dd 0x246604b638ad2 0x330e0048cc29983 0x339a09bc1b5026d) (w 0x291c6894ce7870e 0x353e0e68d4e9a27 0x2862303c58d0c0d 0x15ac5934a198ace)))) (q (q (q (w 0x31de0078c76964f 0x225a0efc1b303bd 0x5042ff48978b16 0x2e4e2b78b928bff) (w 0x49a3dbc5710f6d 0x21e2091c1230016 0x159c631412783b2 0x318e2898c2090f3)) (q (w 0x222a669c68f19a5 0xa641bb488b8ad2 0x26762b3899c86ef 0x23a653ca8b194d) (w 0x2eea047c6ab0d82 0xa8c36946c183f6 0x35661b08a569aaf 0x26626adc57d0b49))) (q (q (w 0x16ac64c45fd8bfa 0x2742204d5d806a 0x35861cc87ae9abf 0xa026b1c3af0b4d) (w 0x16dc2494d6583b6 0x164c2ca86269acf 0x35ae1e784f29ad3 0x2a7a6b0cd610bcd)) (q (w 0x7f46894d6d9412 0x32546a68a209adf 0x35ce02d86a69ae3 0x17a26bac05704fd) (w 0x15e22f4c5af17ca 0xe6c1cf84bf08fa 0x35e65ef85ca9aef 0x1a022d9c3a70b65))))) (q (q (q (q (w 0x7ec0dd4d7b8b9e 0x45c65f4d7d99fe 0xb8c1864d7f8222 0x16e44b54d818d02) (w 0x16e44b24d8392ba 0x5c65f4d8592b2 0x4c00b876a9b0f 0x16d26c4c957001a)) (q (w 0x4440cc44d589aa 0x274c67c8a129b17 0x193c4994d8d801e 0x135431184449b1f) (w 0xfdc2fb4d918b5e 0x3656326864a9b27 0x1a7a6cbc0bb02e9 0x1020b2c51b02ca))) (q (q (w 0x14fc54a43ef87de 0x15f44754d998882 0x3676087830c9b37 0x2afa6cfc4870c6d) (w 0x14e42774da18ac6 0x36962818c289b47 0x369e4ab864f12a5 0x5c3b5864f02fd)) (q (w 0x36a66d3800d0026 0x3400980170381 0x7f42f44dab8b22 0x36be15c81269b5b) (w 0x19926d8c0170375 0x114c4914db38982 0x193c4b34db58fee 0x210c2a889429b6f)))) (q (q (q (w 0x21042a889409b73 0x36f61248c089b77 0xbba6dfc1b500a2 0x130417740d981b2) (w 0x193c46a4dc18986 0x31826e2c8d31b87 0x15f45a84dc781d6 0x372e2648c1a9b93)) (q (w 0x30da3a1c57d0e85 0x111261bc5e507d2 0x16e433a4dcd8aee 0x1bde37b87309b9f) (w 0x1aca6e8c49f1671 0x2aaa0a3c149028e 0x2aaa53aca9f14ea 0x342c4304dd3949a))) (q (q (w 0x3756019830e9a17 0xb0c44980310619 0x375e6d7830c9127 0x16d26ecc03103ee) (w 0x8dc13e4ddb8b0a 0x7f451886e69bbb 0x3786346884c9bbf 0x13d450983e11569)) (q (w 0x8f41414ab589e2 0xfa41f386869bc7 0xb0c15c86649bcb 0xd5405d830c9bcf) (w 0x43c3fe4de98582 0x37b653786389bd7 0xc326b0cd610925 0x7f41854def822a)))))))) (q (q (q (q (q (q (q (w 0x37ce02d84449be3 0x214a3e4c7c91849 0x2c843434df5875e 0x36426fcc6811bef) (w 0x28a414089a700b6 0x36462c28bef03fa 0x2c8433284c11671 0x26d43a2843c8ccb)) (q (w 0x37f60d287d29bf7 0x25cc25f8b7f1615 0x202c40a89eb13c6 0xe926ffcc4513c7) (w 0x2c2c2ab85590fba 0x202c40a89e31bfe 0x37fe29f844493c7 0x14e627785390881))) (q (q (w 0x111a700c29913b9 0x25ec701c5a3074e 0x200c14583730e32 0x15f460085b71a92) (w 0x278c40b88150c5e 0x1f4c5f88361006e 0x1ff40cf87fb034a 0x2c2c28788110ad6)) (q (w 0x1a344034d499bfe 0x20646a4881d1c0b 0x206c70087d29a93 0x342422287cd034a) (w 0x20644f188150ff6 0x20442b587fd1a92 0x15ac3fe819f1bfe 0x1ae24f1cdff1022)))) (q (q (q (w 0x278a35cc3610532 0x29f452b49e38aea 0x13b40cc4d4986c2 0x2bd429e85710ffa) (w 0x278c406856d101e 0x207c3278d488a7b 0x206c22986b89c03 0x38045668c050b6e)) (q (w 0x46c40281a50fa6 0x127c40e853d09e6 0x155c1d2855b0ff6 0x205457a8559157e) (w 0x15c43fe880f1016 0x15244f1880d0ada 0x19341898d588a7b 0x2072700c67f0d0e))) (q (q (w 0x207c6a4864f0d16 0xf8c08d88051c02 0x2afc29e84ef09e2 0x203c3fe87fb074a) (w 0x15c42ad85570ab2 0x278c4068af50ada 0x14f62a4880b102a 0x5c009800d0ed9)) (q (w 0x340de49e39296 0x3443e4d49802e 0x380648d80170026 0x381e48e81e71185) (w 0x24ea704c5cf172d 0x2b2c59c4e0b8afa 0x1fc4914acb801e 0x3ec074880e9c1b))))) (q (q (q (q (w 0x15a42b588529c1f 0x384e0a5882a9c23 0x201c42680eb11b9 0x201407588c49c2b) (w 0x1e644614e179c1e 0x4c00d4799919e 0x5c00687369c33 0x5fa70dc9470026)) (q (w 0x3384374417f802e 0x23540f3895e99c3 0xf7c1f3896c9c3b 0x2d962b88b649c3f) (w 0x32e2710c0fb05f9 0x388e13a82710092 0xdca64bc32b192d 0xc6c1b84e25851a))) (q (q (w 0x83416b81c49c4f 0x4340de4e298b1e 0x2340c9410d8206 0x38b626385829c57) (w 0x1c86145807b0e41 0x38be2cb85930cfd 0x10e41d783f712b1 0xc745614e318876)) (q (w 0xd842a881649c67 0xb845248d7c82cb 0x2b1e0e98ac69c6b 0x215271bc45311fd) (w 0xd6c5ca4e3980f6 0x38ee0d4880e972b 0xb5c32e8c2b0f4d 0x38fe0ee85c89c7b)))) (q (q (q (w 0x2d72720c62f0595 0x351c2f44b5d83fe 0x295434e4e438b5e 0x39163c685f294ab) (w 0x31b2723c1fb0501 0x1f1c5484c6d8812 0x392620484449523 0x1a0a725c16713a5)) (q (w 0x7d46974e4d8a46 0x182e371860a9a5f 0x1b8e4e5825b0925 0x2202727c47b0c51) (w 0x32a728c2a1053a 0x2ee44e64e538532 0x395e22e8b2a9cab 0x1a9272cc1db04f5))) (q (q (w 0x1a2c4ef4e5b81ee 0x397e4f585789cbb 0x1b4a730c6ed0d59 0x1b7c3dc4e638bb2) (w 0x16a41eb85cc8dbf 0x10a41d24e658b4a 0x396a733c6291496 0x2043584e5b81e6)) (q (w 0xf642e54e69810e 0x934128861d0c36 0x39ae0cf89de8b97 0x399a736ce1710a9) (w 0x13dc2bc4e67898a 0x39c6234862a9cdf 0x203a4dbc9b704e5 0x18345fc4e73834e)))))) (q (q (q (q (q (w 0x11e25fcc6290c56 0xa02239cbf908e6 0xb8c68a447983fa 0x15f431e4e759a26) (w 0x2d5e1148b569cef 0x17da73cc1db0b4d 0x39ee2be8b2d0ef6 0x1ad473ec7871cc9)) (q (w 0x2b4e569869c9cff 0x346271dce3b1065 0xb2a740c5b9108e 0x30cc2fa4e8383e2) (w 0x374e6e9871e9867 0x20a2742c64f1081 0x121c53c4e87863a 0xade53f82b69d13))) (q (q (w 0x19da53fc07d1861 0x3a2e3d583710d2e 0x55a746cb7d12d1 0x1392747c6ab0d9a) (w 0xcb2748c37b06fe 0xa140ed826d0502 0x6dc05782b69d27 0xc6414a8374856f)) (q (w 0x3a5e1b088309d2b 0x3a6604180891d1d 0x3a6e131825d1395 0x3a7646685cf11a1) (w 0xbba74fc4870a35 0x13246f34ea1827a 0x3a9603e8a449d47 0x3a9e3ef831b0fa5)))) (q (q (q (w 0x11b42ed82a70c55 0x8dc14d827e9d53 0x35566aa884a9d57 0x31d653e8c751009) (w 0x1ff22d9c1db0b65 0x3ab62668e1701e2 0xa02757c0eb1c55 0x3ace14f8eb183e2)) (q (w 0x352275ac28d0f89 0x5d26a4c1d90026 0x187a75bc0170026 0x79c50149ad935a) (w 0x2e5e10d8b969407 0x3ae615282a7024d 0x3aee0f383af06d1 0x1f7a0bfc95302fd))) (q (q (w 0x103275ec7f9063a 0x6ec185440d80b6 0x2de26580b69d7f 0x24fa760c361107d) (w 0x3272761c83f0296 0x7e41654ec5935e 0x163c2c586729d8f 0x76c189830e9d93)) (q (w 0x1a1a765c27506ea 0x3ec4634ecd8b9e 0x5443934ecf924e 0x3b4e35d8c9c9da3) (w 0x3b561c483830b59 0x26ca1dbc3d5076d 0x2c0ba4ed7913e 0x26cc76041758012))))) (q (q (q (q (w 0x5c70c4ed986e2 0x2c0bc4e19801a 0x6fc75f41798012 0x3b6e27b8c609d7f) (w 0x1a0a76ec28d1c65 0x1b340aa4edf9bce 0x2a4c34341558d56 0x247c2fd89208d9b)) (q (w 0x3a1e74388429527 0x3b86461831d1249 0x3b8e642831d1b11 0x4c00680170ea9) (w 0x3400b87509dcb 0x23dc4cc4ee78026 0xb2774c9371106 0x98c249402d843e))) (q (q (w 0x76c26d421f8c4e 0x120e24187269dd7 0xff60a983fd0a6d 0x356a776c2571a91) (w 0x3b143b44eef83ce 0x3b1664e88de8ed3 0x36723b4c7691709 0x21325f1c10f17c6)) (q (w 0x20aa778c8db011a 0x344424ec59d8a 0x3b9a779c0170026 0xebc4ad4ee7929e) (w 0x3bce49c8ef29deb 0x1f8270cc7ef1c31 0x1fc3f54ef780f6 0xa3c13a4ef9922e)))) (q (q (q (w 0x3bee49f87eb1df2 0x316a77ec0cd11b5 0x2dfc08a8c9f0382 0x3bfe5db8b23078a) (w 0x3c0618284ed0b69 0x13ca77bcef70325 0x18c0514f0398b6 0x3c1e0b185469e0b)) (q (w 0x9d2784c99512cd 0x338c7814f0b9de2 0x31b44f24f03878a 0x269469a8b7f16ce) (w 0xf146718b8d18b6 0x3c0a636c5e90b32 0xd46684f038b32 0x3c3627986bf1776))) (q (q (w 0x16b2763c1cf1d8d 0x3c244b44f0f8b26 0x2dfc2608bc49e13 0xf142794f11878a) (w 0x7640068db09e27 0x264452f4db18026 0x26a278ac5b914bf 0xf145578f17870a)) (q (w 0x3c6e2e984929e33 0x298a77fc49f1dfd 0x1122531c03309d6 0x52c46f4f179e2e) (w 0x40420e4f1d9056 0x291c68a82ca883b 0x3c7e01a82048597 0xea4d6c5b91359))))))) (q (q (q (q (q (q (w 0x3c864b389611b6e 0x2062632c5fb18c9 0x1a3c4084f23953e 0x7e411285ae9e4b) (w 0x3b9641c8ee49e4f 0x33fe75f820119fd 0xfba706ce0d0fed 0x6cc71443ef8456)) (q (w 0x3ab61788eac9c53 0x36322e8c39d0ba1 0x13346a54d8d802a 0x3262b680c89a97) (w 0xff23cac5690f29 0xccc6c043fd8ad6 0x290e6b48a429b03 0x35e2603c39d180d))) (q (q (w 0x12f46bb4d798b16 0x30260da8c089aef 0x182a6dec1b51b79 0xe6c731460b8b1a) (w 0x3abe2b68eae9cc7 0x172a718c5671c61 0x7545fc41c38386 0x11ce0ea84728b97)) (q (w 0x3aea066c5710199 0x291c68a4bf98ada 0x37ee2b48dfa9a2b 0x1b7a73aca471ce9) (w 0x646c646df8ae2 0x349e2b48d269b1b 0x398a1f3c3e7180d 0x159c3d24c078726)))) (q (q (q (w 0x1e966b48e668acf 0x6f2239c2a508e5 0x256a731c1170222 0x1fca733c9691e42) (w 0x2b3a75dc61b0bf6 0x206c4b489311b6e 0x5bc5328d4a959f 0x96c6a44a658236)) (q (w 0x285c53785ea9e43 0x37d66fa885c8bd7 0x3ca63fc85010fa5 0x159a795c68d11b9) (w 0x154441545678afa 0x12f42a34f2d91be 0x31841d7893a9e5f 0x17ec68c4f3189c6))) (q (q (w 0x3cd622980c89e67 0x263a79bce9111e5 0x6fa4c4cd191312 0x1a3c4764f398582) (w 0x1e0038c4a9e77 0x312e52f89951b05 0x3cf64968501102d 0x3a126b0cd611485)) (q (w 0x1164350869d0aa2 0x98c6b04f3f8d3a 0x312c7844f419486 0x16940158c289897) (w 0x2aac3ba85a88057 0x1114224844b074e 0x1efe1d387be8eeb 0x1db2614c7390769))))) (q (q (q (q (w 0x17ec549844b1c92 0x16e468c80cb0c3e 0x39260288c088197 0x3a0a7a1cf2d1849) (w 0x8846364e83839e 0x31b65c68ccd1e06 0x23b2781c68f1d85 0x154448b4f458d1a)) (q (w 0x15642e883a49e8f 0x128c6114f498aae 0x18f425c85a89847 0x13c4279847f074e) (w 0x3d2e1608dee8973 0x37ba7a6c2371a91 0x4543754f4f858a 0x3d4622587b08dd7))) (q (q (w 0x3d4e16081151559 0x50a7aac68f127d 0x24143034f57819e 0x3145dd46079122) (w 0x2b9c65f4f598622 0x59c0ad87549eb7 0x3d7e0d388169ebb 0x21a60b48cf910d1)) (q (w 0x1daa7b0c1151819 0x61a7b1c16702d6 0xebc4914f658996 0x227e44f83449ecf) (w 0x12ac1cd84bd1ad5 0x1b622f806c9ad7 0x257273bc4871ced 0x3d9e63084e31ece)))) (q (q (q (w 0x3ac26b5cd6b1969 0x7c413e4f698542 0x3145a94f6b8542 0x3db62be88e496a7) (w 0x1a9a35fc6bf19a1 0x5b44344cd180b2 0x349c4294869899a 0x100c2a34f6f90be)) (q (w 0x3dce2be8d929ee3 0x120a7bac46d088d 0xe9c7ba44838916 0x3de634789a69eef) (w 0x67c0bb4f7b8012 0x2f9e2878be69efb 0x11227bdc1fb1ef5 0x2c5dd80350a8a))) (q (q (w 0x3e0634581171eff 0x3e0e426856f11b9 0x15b446d4f819f02 0x3e067c08f8591ba) (w 0x1c7c5048ad31951 0xd842fd83730e36 0x3e1e2be8ad3851a 0x13c27c0c68f1f01)) (q (w 0x3e0408e850f0a86 0x3e2601a8c949f03 0xffc46e83510622 0x3e0401b800915ee) (w 0x5dc0cf81789f17 0xc420bcc00b0012 0xd40bc8f8d86a2 0x3e2c08e850f09e6)))))) (q (q (q (q (q (w 0x45c0cc4f819f02 0x24ba7c7cf811f17 0x1d927c8c85f0ade 0x3e3c7c14f938806) (w 0x348c60d4f8f8d1e 0x12541e183a50ab2 0x13c46e884f31c5e 0x3e3c08e850f17ce)) (q (w 0x33f44ef43c3801e 0xf0c01b8f810012 0x215c2b8891697cf 0xf1c67e8dd19c22) (w 0x2f9c08e850f09e6 0x247c083c3006e 0x2f9e3478f848787 0x6640b7868b1efd))) (q (q (w 0xab2708c11717ce 0x38447c14f7f8446 0x133c26987769c23 0x134e3478e10899f) (w 0x15f42fd8ca90f65 0x253c6d385b9131e 0x255c4a3894b12a6 0x395c27b8abf0306)) (q (w 0x2a9c34583c3001e 0x134c08e83c709e6 0x246a0c1c0090df6 0x2fa23bbc85b0ae2) (w 0x2afc59c84f3092a 0x325c3fe4be9801e 0xa344c44ca990c2 0x247c4908bc70bf6)))) (q (q (q (w 0x24724c4cca90ae2 0x2622654c85d0ae2 0x2ce24c4c51109ee 0x28e408e89891e1a) (w 0x1b045128ca90786 0x134c08e800b0306 0x15c449041838d16 0x88c7a6498990c2)) (q (w 0x60a708c2810506 0x150c4de41838d1e 0x4740058bbb1566 0x60c34784d30a87) (w 0x150459d41838d16 0x2b06269811d1582 0x3c363fe85711019 0xdd438c898d1e15))) (q (q (w 0x1b1c4e182850656 0x2c5dd81db03ee 0x3c341e1868b1472 0x15641cf8d230a22) (w 0x3c3bb811d17d2 0x60c5608a2509a6 0x1b1e1b08c668307 0x20aa0c1c68f0305)) (q (w 0x23ac6338a2586c2 0x60c34585429583 0x60e34784d31ef6 0x2edc1e5849f1bb5) (w 0x60e26981830402 0x260c2d18da50cf1 0x115c38c871d12f6 0xa645c1898b08aa))))) (q (q (q (q (w 0x1f3222ac32b0b72 0x2c4459d8a8d08d2 0x1a34499857d08aa 0x14544f8801d160e) (w 0x1fa449483c3126a 0x24bc0d18b0b034a 0x2457b8cfd02f2 0xf0e0c1803713be)) (q (w 0x5e41e182011f19 0xffc4ef803719fa 0x237a1e1c1830012 0x15ac42e43ff8ad6) (w 0x47463b44579276 0x134e0c18dd10786 0x145642d856b1271 0x5e2269c18309a6))) (q (q (w 0x26f22a1c9bd0d1a 0x5e61e1818302f2 0x2ede49d85691239 0x60c26985430785) (w 0x150e0058cae8307 0x2c4de8a651f19 0x134c0bc83c3023a 0x15a449041798306)) (q (w 0x15a43f54183927e 0x2f1c2b484588787 0xdd43ab84e088b3 0x662269c32b0a02) (w 0x15c443e44e182da 0x15ac44247578e66 0x15ac4304be98e66 0x15ac4244caf927e)))) (q (q (q (w 0xffc4264849915a 0x20442b587fc87ff 0x16e41958b8299fb 0x3c2e34683fe9b4b) (w 0x197c5a24f0d8236 0x1a2c7868d069e9b 0x36e06d81869e1b 0x11744f584971549)) (q (w 0x143c28386669ef7 0x30e4333cf4f0c96 0x3c2a7a7c2c50946 0xcac1bb4f818d16) (w 0x1fbc717894b1b12 0x24e44a788151072 0x15dc0eb81d103aa 0x56459281a51ef6))) (q (q (w 0x3d3c6a089bd0346 0xdc0bc8f8101ba 0x1a2c6838f0d1426 0x3d3e4c587e082b3) (w 0x74c56385ff0c11 0x68c02b827f055a 0xc340d281991a2e 0x35043248641155a)) (q (w 0x2ba46e88cb50946 0xdc6838f0d02b2 0x21820acc1790d16 0x17fe42e8863149e) (w 0x1826496856f10b9 0x3c36498856f10c1 0x265c3d584d90f3d 0x28f453684cf131e)))))))))) (q (q (q (q (q (q (w 0x28ec2b785b910c6 0xd1c75f456f9f22 0x5e40e381cb021e 0x645c88aa48f3f) (w 0x11fc5a14a3b954e 0x33543398b43874e 0x25ec3e3898316a2 0x16e42be87bb0f82)) (q (w 0x17fc2b589409723 0x17fe6578457149e 0x3e3649e856b10bd 0x255c7c7cb9117c1) (w 0x253c4a9894b1b4e 0x255c5c8869a9f23 0x2e462fd89531b4e 0x248a7cac50f1c5d))) (q (q (w 0x15c448f4f978ae2 0x3e5c4314f9990be 0x3e6e23f8cd49f2f 0x306c7cec4951681) (w 0x3e3e3278f8e9f3f 0x275634d89d519a9 0x13ba7d0c50d1841 0x15ac4314f9b9f36)) (q (w 0x293459b4fa39282 0x263c1f887b3088a 0x16e42fd84f7149e 0x3c342b788dc8f67) (w 0x15be34781590c12 0x265a304cb2b157d 0x15f45278b379602 0x3c364a9894b1b4e)))) (q (q (q (w 0x3e961c183850881 0x13dc78686098c12 0x369c2fd8b329e1b 0x2b8a599c5b91296) (w 0x112c59989eb0cd2 0x23b428384f71e1a 0x643a846698d1e 0x27ac3044ae3802a)) (q (w 0x5e4334894f15c6 0x15bc0ac8ce50a0e 0x2b8e13f8c168cd3 0x16e42fd8d9b1389) (w 0xa141478ae29b37 0x63403d8c16851f 0x1e740ed89af0506 0x1fcc147861f15b6))) (q (q (w 0x1a3c2dc8d9b10be 0x5143cf805711d2 0x37c1d3843f0a8e 0x56424a84f109de) (w 0x112c2b786eb0d1e 0x27ac334857908d6 0x1a3c334857911c6 0xe1c1c184ee831b)) (q (w 0xeec7c883a4851f 0x15642ab853b09de 0x23b23cfc28f0a92 0x1a3c0ac879f031a) (w 0x33942b78669051e 0x293c21988da831b 0x193c2be84f7132e 0xe9c3e38f9a8867))))) (q (q (q (q (w 0x112c30c89c50f26 0x17ec2a484330af2 0x16e42be864f1f1e 0x26247cc8f971472) (w 0x5642b7818d1952 0x1a3c7c1418d8d1e 0x151c0af81ae8867 0x13c4277810f087e)) (q (w 0xa3c23589eb092a 0x10cc2878b471c5e 0x15be0c6852902f2 0x27ac3b28d5f1599) (w 0x335a334ca271446 0x19a428784ef1c5e 0x15642ab853b0a7e 0x6340ac81790ade))) (q (q (w 0x19a61478f9e8adf 0x15e43cfc53b1a85 0x19a41cd83e7159a 0x27b43bb8097051e) (w 0x25e0ac818d0ade 0x270427a811517d1 0x6366e889df02f2 0x15be00a801917d1)) (q (w 0x19a623f8cd51f19 0xe9c4cb857d1f19 0x1eac3e38669031a 0x2afc4f5864f0ce6) (w 0x37444ef84f70a0e 0x5e42b78fa30a2a 0xffa0c6c4570b72 0x9fc54c43ff812e)))) (q (q (q (w 0x297466a4669850a 0x11fc7c689c18bf6 0x15e422584570b72 0x3e8c3278caf031a) (w 0x34a252ec159012e 0x13bc1d38f8d0afa 0x6342bc844b14ba 0x16e40ac8fa313be)) (q (w 0x63604b8457195e 0x6342a48f8f1f19 0x277c7d18caf08ae 0x1720c6c09702b2) (w 0x6bc11d806702c2 0x27142db8c150026 0xffc7c6857d0bf6 0x43c1d3843f17d2))) (q (q (w 0x13bc225846b022a 0x13043318b4709e2 0x143c5a28c1b0992 0x3e8c7d0818d146a) (w 0x115c6e88caf0a2a 0x5640bc809713be 0x63602f880c812f 0x24921ffc56d1019)) (q (w 0x193c3d94a5d8ada 0x1dac3b687370e7a 0x41c1a347b38ea2 0x6ec0df8ebf0622) (w 0x270256dc1cb038e 0x133c4cb844b09b2 0x193c2dc857d0af2 0x1db439b873d0f66)))))) (q (q (w 0x133e3a889d30ed6 0x25c26cc1691b15 0x1ecc53d84ce8f67 0x1a9a267c15902f2) (w 0x133e0bc84cf0a7e 0x21a608d88690331 0x133e04b8179099e 0x15b448e818d1249)) (q (w 0x27060b48198831b 0x41c14c818d1979 0x69457f8b030332 0x1ecc57c809702da) (w 0x5e443484cf02f2 0x18d812e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,163424407602926079720237907974),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(21,487301631484064890391735115939970007236679),(22,126455515504777),(23,109412682498185),(27,14630510679),(28,1035947225669755014),(29,13651113095330943262770),(47,4464621029226292051993),(48,102816082608283),(54,72845492303143909704466573),(56,927828394320977935),(59,9187505488733301915787),(71,1582191371073917348503010435743750),(73,1657386792460812336),(75,1080990366688329823),(78,1049465171377447046),(91,134702188167317),(100,12322888959833724805134),(101,61149356126672874498161775922288918545),(102,43433863667734),(104,64383048328715367900954771),(108,4949432886693967323635782427803794),(109,4462655056206179551408873255616652),(110,1884387),(134,7932973744041330139274),(145,963870386419859607),(147,1026919683100868776),(151,12617969311018801094687),(152,1441238752646594590),(155,19948973322278186973741062),(163,123615100178952994481725446),(170,163418362162067680691423887366),(172,1094506666282901599),(175,86322065752154),(178,522467590057222173),(186,981871590655615111),(188,12282028127),(191,1089970077414260850),(192,102266662387880),(193,1080983771161690207),(194,8412526042313250930856),(198,9150666050929042055263),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,111234457600773039487164461),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,873797843311214726),(236,107214464712872),(239,2089335797133173826439968242941962),(242,56826413423925238221193362),(246,10846928735012546469894),(247,10847144912192706764806),(249,96768768680071),(257,819750800968704134),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(271,132506721951920),(275,109413823348873),(281,1342097980676988938),(282,1342130966025822218),(287,102266259734699),(288,95669055742090),(289,102266125508746),(297,1288077324264357913),(298,133055739748507),(300,12685009069),(327,14497276099),(346,1378131176279400466),(347,34456821063449881121734662),(355,837771247731761298),(356,1089971177462849682),(357,616567288431679147526644490420),(366,810742502202261534),(368,102816149790859),(406,11677712430),(407,614054529363309102598229131288),(417,136351858475160),(418,175925618925585),(435,12685099164),(436,4243233078744483151910),(443,4169446095850024706065),(444,80273610948675),(454,13614120508748389236750),(456,14794739153262386675778),(474,12027664488512367419398),(475,12027736552154121953286),(476,6775131975356348764950071230414920),(481,981863889979957264),(486,65894353330339971014918343),(487,1035941177416278150),(488,64685206127272410331078795),(494,100617059385479),(498,1121528813870252208),(499,136905439715529),(503,128103306305670),(505,127007620407462),(508,136903627784342),(510,12765628834200420605963),(511,927825092498087960),(512,12175328519691929477130),(515,986403780873633931),(517,119860593524939),(518,130305953980587),(519,119860459298954),(523,12322848430735546228806),(526,828762948898070675),(533,995408229403074696),(537,120410885832799),(554,20106865603577940070655881082380099590),(555,1035947771666677855),(556,8929206029652008542303),(557,247613398288011824690650169360),(560,8043721782272227156106),(562,16174932169),(563,8412670175645416308881),(569,9187564032778806075537),(572,127005875372207),(576,2028466291749516060052333485178886),(577,19109680895795185690677187267669344262),(583,12470404365078758055954),(584,12470512451469814947858),(585,132506721845420),(594,1089990970954121427),(595,981902380739747986),(596,1089988771796639890),(597,1089990970819895442),(598,1089990970954113170),(604,7505377983709173572520184189345890),(605,102815008759955),(617,36573216146145013569626134),(618,8523413693231168536710),(620,120408805466259),(621,127008760971335),(624,120407194779787),(645,8412692696941886718105),(650,125908712407135),(653,1558295504352436253),(655,995415378779332754),(656,1026940025743884441),(658,9187505488733100589209),(668,66801232180508277658476742),(670,121506236194840),(673,8929206034605582499975),(678,1121529912375042229),(686,8412710713539151020189),(687,1040450275608092807),(691,284758551601751309691830812694),(695,981891931754774623),(703,194620672491619),(704,194621209362531),(705,136355885498580),(706,1982691),(728,1044962122311188519),(729,127558851551271),(736,1089987672217706642),(739,100949254004974105169363023),(740,13282160193960348811304),(741,75264524556531677361733805),(742,13282196226605859799080),(744,16175128777),(752,1117024664621465800),(753,1117024664621465768),(754,1080992019110232232),(755,1117020816129196200),(756,9150666051479267508390),(757,1032477055856009047308482863186),(766,153825742750172195952898288667683769876514),(767,40214015220316891914401956334785986634),(771,34156176271749087689605160),(772,8412701705241391399119),(773,277331515939561726010775109666),(775,16108069036),(776,15906611372),(801,134702658117778),(802,134704335896755),(814,13724918087124272185396),(818,1103514964042612871),(819,601707171408358357520178626707),(820,131952805019697),(824,111225640025567413313937456),(849,3473502),(850,14351864145614343323654),(851,1035945575932575878),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,282280554021248159845097685010),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,4464630029828544200733),(860,508963937866457105),(861,3514655),(862,3547439),(863,599232500034115663481835536518),(864,73146875099735434166681735),(865,3481873),(867,544998782736465949),(868,3514649),(869,3547417),(870,108208048306936699987705926),(871,3318043),(872,264947581521495545444095442958),(873,8892375604000108069040),(874,3383583),(878,1121530462063755417),(879,43432789884945),(880,14499591230488700059682),(881,9187564043776405405867),(882,14794739135668052885538),(883,1044962120163614886),(884,3539038),(885,986407080079843475),(886,3186983),(887,3285287),(888,3186987),(891,11031603362225638146114),(892,3187043),(893,837770147750035591),(894,2482270),(896,1117010361103884343),(897,3186995),(900,3187015),(901,9150269640692338049046),(902,3449143),(903,31133455732197912253612054),(905,3547447),(906,544999332492058649),(907,80273610948709),(912,3468240113277132259345),(913,3547457),(914,14647165200672710262850),(915,2028448957264014187361744988487686),(916,121510666264714),(917,3318087),(918,3318099),(919,14942313105852063088706),(920,15052993570294320398402),(921,711649014735487006),(923,1035908187906162790),(926,1089951383434608754),(927,3023183),(928,63777848918064),(929,108203104088588605979287631),(930,3514703),(932,995415378376646794),(933,113650834045464184061886489),(934,3187027),(936,1080944184179867760),(938,702641815480746012),(939,7600770207383070752863),(941,3449175),(943,3514711),(945,1630365194696540234),(946,1121521666105114818),(947,3514715),(948,3948013102772724670478),(949,1116972981198831736),(950,80273610948714),(951,1288077325875011610),(954,512568231187484075031473291302),(955,125907907100767),(956,3449191),(957,3416427),(958,544998782937727005),(964,3383659),(965,1103514963975757970),(966,3481963),(967,1085494518957547718),(968,125903880405126),(970,12322906976431257542726),(972,827006212637382408263510179854),(973,396364600662482975),(975,576949579696062336940239339714),(976,136346555850807),(977,3449203),(978,8892326058356624605360),(980,2842718),(983,15906472108),(984,114363102478407),(987,27506272499040244306853919),(988,1288072926217846801),(990,118761684885527),(991,118761684787223),(994,6308724784),(995,3383667),(996,544998783139414076),(997,3440734),(998,74962293182703809416749256),(999,995415928132460742),(1000,74962293182703809416757448),(1005,119310971953353),(1006,8523391177981945307337),(1024,684627416971264024),(1042,8486466158589753491590),(1059,13872496542763148877873),(1060,981880386882363438),(1075,10551960978765486702617),(1076,986406528176349318),(1078,819735405792378934),(1080,102264380407942),(1083,4464634545524142047326),(1084,12618090910408166268998),(1086,927821796849270862),(1088,963869287847886934),(1090,981864992377716826),(1092,21475827765),(1093,481935743771099215),(1095,1085489020191482032),(1097,1094477526137757831),(1099,2454431560583041301546289728946210),(1101,797203662216323101),(1103,51680804986897),(1107,596757225045801650684908077250),(1111,6308691997),(1112,1121528813870399686),(1117,121509995208909),(1151,508965588073840688),(1206,1094495120471548102),(1207,95667176218673),(1208,196819561537603),(1209,1026942225639678146),(1210,13893189833),(1211,1612398074985767010),(1212,1666430276203339874),(1213,3383655),(1214,1445712661903589414),(1215,2629919),(1216,6308626461),(1217,3449209),(1218,3088705),(1219,544999333566021680),(1220,1080977170870698079),(1221,175929444204561),(1222,3383599),(1223,13872496542763753201752),(1224,3383390),(1225,571996609764109550677930729494),(1226,544998783139381304),(1227,36574286196931022469922886),(1228,2028448957264014187371642338213922),(1229,3481959),(1230,34760011924705551143452694),(1231,4464634545523806421080),(1232,1855549574715605048),(1233,963856642188427294),(1234,74962256293719262832951494),(1235,102266326794378),(1236,8412692695292820635842),(1237,136352528539703),(1238,4464621029226762076208),(1239,3547423),(1240,11142297321521979711530),(1241,175929444204591),(1242,3506270),(1243,1292559484488859662),(1244,100617260548135),(1245,13893157009),(1246,118209782210714),(1247,1396182408629731366),(1248,120407194779795),(1249,132506722082992),(1250,34156139369264188121284678),(1251,36574175489444981777039408),(1252,70125741106289679358845018),(1253,1121528814205984944),(1254,1085492868750647490),(1255,1044962122311065775),(1256,1121523864993988761),(1257,963850593868234838),(1258,35063092006408789804417106),(1259,3481935),(1260,118761685434451),(1261,3121473),(1262,508965587872251933),(1263,119861130018911),(1264,3383643),(1265,98967590600810),(1266,1040449725382910154),(1267,3481903),(1268,252227420206276622),(1269,1026937277300465858),(1270,117661569892447),(1271,981902378725531702),(1272,125908712865887),(1273,3383607),(1274,544999332492312632),(1275,2629943),(1276,252231818924048406),(1277,1292563883072208918),(1278,2810143),(1279,3383639),(1280,36574286111353832382849049),(1281,3800452647788931833870),(1282,1117010367546572857),(1283,1040432131183337622),(1284,3416445),(1285,14315123807345938333762),(1286,711631969956159518),(1287,842260551895662682),(1288,102815008735371),(1289,14430003350),(1290,3383631),(1291,3416411),(1292,27808651550416138681237526),(1293,2744607),(1294,9187528005075795230806),(1295,136905573990457),(1296,1035945575462789254),(1297,125908443971679),(1298,12483526717),(1299,117660831694943),(1300,127005875364010),(1301,8929260079443331440723),(1302,1089990971021205705),(1303,10469851197),(1304,15503745190),(1305,1085481321395232934),(1306,1117012564959494239),(1307,13208413754460270542886),(1308,1117005967889727583),(1309,8412683685344585105555),(1310,1089957978155278366),(1311,28411527860064937010446350),(1312,972895731307430035),(1313,9150670557827942449320),(1314,51679127060494),(1315,16711983288),(1316,842274297670262931),(1317,132505715417264),(1318,3481969),(1319,36574249303445074409619530),(1320,127007553347719),(1321,833263249520951440),(1322,63778922659896),(1323,63777848918072),(1324,3800281511003024400398),(1325,522467588581031965),(1326,1117005965339385943),(1327,544992735825428536),(1328,4464634542775094444088),(1329,119310837670039),(1330,599227965676834873488390185106),(1331,2028404384168011861222355525255174),(1332,2170465435547780508135207559380998),(1333,13872496542212319518776),(1334,1116979576859156510),(1335,3416435),(1336,3088755),(1337,21475229725),(1338,4169446096401391386672),(1339,114363102060679),(1340,1666398390298755122),(1341,8486488679886424727686),(1342,136349642858551),(1343,10551929466763845296145),(1344,8892357580805304344770),(1345,10671570967),(1346,13208332681418425950255),(1347,175929981067312),(1348,13872496541113814548536),(1349,11745444009),(1350,132505044328583),(1351,118208171557011),(1352,562165746292053944971454513336003915743298),(1353,131955220652110),(1354,132505916866767),(1355,120407194820742),(1356,131953073455153),(1357,13872496536164938219545),(1358,131951059410991),(1359,1711429987989159996),(1360,3023191),(1361,981903479982907530),(1362,8412683686994054316182),(1363,118211393167510),(1364,8412683685344585539734),(1365,1657386792460615728),(1366,8486326530506415587462),(1367,127008023109834),(1368,1026942225773822146),(1369,118211594215559),(1370,8412710711340798935190),(1371,1085485721589465289),(1372,13893181638),(1373,1080963428250878096),(1374,74962293209726508034818248),(1375,1026940026482163906),(1376,8929061886976141754424),(1377,6308692016),(1378,118208171556999),(1379,136351858401432),(1380,8412683683694915371158),(1381,68916926151810173283926151),(1382,9187568547375831777492),(1383,931005871872727186976910737464),(1384,13872496542212252172313),(1385,616559425727824669325111189533),(1386,136903694680169),(1387,136903694032953),(1388,75264635363109006095352008),(1389,74960558977053760920043654),(1390,75264487681039784630943883),(1391,1914089222441615402),(1392,132505044336838),(1394,7932924197847889428614),(1395,1695939),(1396,125908712800351),(1397,1117012568180719711),(1398,8043708237934213775455),(1399,1085495068847743184),(1400,1121529363693240532),(1401,981897980679020598),(1402,981897978665754648),(1403,119861130412127),(1404,7896134285344537362527),(1405,117661570195551),(1406,117661569466463),(1407,963883579619401744),(1408,114363101438023),(1409,1080981572138434655),(1410,968374537145409671),(1411,1035947775424774239),(1412,75264155684704447117074579),(1413,981902376712265752),(1414,819750799894061102),(1415,14020034461607131578397),(1416,1080983771698561119),(1417,1080982672120594589),(1418,136905573990569),(1419,247725470517501974),(1420,6715263390866586460175),(1421,423388948615282714),(1422,74961518347386323484606623),(1423,21475295261),(1424,134706416525492),(1425,1040449725517127830),(1426,114363102093451),(1427,34759975017706601956188174),(1428,1085494518957400233),(1429,120410483581133),(1430,3407966),(1431,63778922938460),(1432,7896026206101178564742),(1433,614091407946789084858241712208),(1434,423369154989801494),(1435,4219253741310097792545858974842955),(1436,118761685926023),(1437,16174932170),(1438,1950088878576943126),(1439,136904768421977),(1440,69521204589670402503540930),(1441,118203473354823),(1442,75264635363109006095343816),(1443,136903963369680),(1444,8486331036855090659496),(1445,10551947485560401289245),(1446,15906570445),(1447,972895730300870791),(1448,13208413754460270772294),(1449,116010826260627),(1450,1121523315976634537),(1451,1040455771153162409),(1452,1121523315976364201),(1453,70126220951341723301773506),(1454,1040455772629491847),(1455,1121530463808970968),(1456,1080992019110232231),(1457,4243215057748501389391),(1458,2914918868503522131982),(1459,8929264583050610270409),(1460,9150562459341049888927),(1461,75264561522081818073440455),(1462,7302553858654636807934968194465862),(1463,75264118741673954950840514),(1464,1121530461929537689),(1465,11437373169657520209951),(1466,1121523863249158325),(1467,4462635249165255837419295248351370),(1468,69521167687175055829696706),(1469,1666466560019808338),(1470,132505111232621),(1471,1040450275608510671),(1472,1121528814205984976),(1473,508963937866678320),(1474,12765628834200219279389),(1475,175925551824921),(1476,810743601982406702),(1477,132506722107596),(1478,1044962122311327951),(1479,1657386792527724561),(1480,614091407947212423223483097180),(1481,1012721393541574235948121702410),(1482,1842027227269890082),(1483,70126220951324129169359015),(1484,9187573055923462799573),(1485,16617114724944771795730637837180223498),(1486,8966158070098450620623),(1487,508965588745044048),(1488,9187568546825404866761),(1489,1914091971287842864),(1490,119861331779735),(1491,127558852821031),(1492,75263602093174969743147056),(1493,153824247044126197521193770264095659122703),(1494,9187577554024525258919),(1495,8892393607397393498168),(1496,1711431637659377756),(1497,51679127093270),(1498,1094475876803010707),(1499,1035947774887903327),(1500,1121529914053157077),(1501,8929061901822569136274),(1502,100949106390483070995275783),(1503,522479686363365468),(1504,842273747109200022),(1505,569518312424587249826945130696),(1506,8929206035155875692742),(1507,1089984367642452046),(1508,1666456668710273139),(1509,2271889873848535090615370251567138),(1510,10589516580176809099289),(1511,132506990485703),(1512,1121515068766748853),(1513,127558852821063),(1514,168229104672791),(1515,916177787583101432530488442964),(1516,118207567044679),(1517,1630361895557636173),(1518,1012658830855501803807421095942),(1519,13318999609771288756258),(1520,14020070494803673833564),(1521,534855084556336815274632355976),(1522,127008761258150),(1523,120410886226015),(1524,8043492065152099991647),(1525,27649310768),(1526,614091105752709611690147807435),(1527,8929264565456209174663),(1528,118211460325511),(1529,21476352048),(1530,1040456872678252694),(1531,12618090908207934595091),(1532,34760565381070958293868591),(1533,9187505488733838868674),(1534,1121523315976560841),(1535,70126220951343373106135234),(1536,9187568547375831818456),(1537,75264561580636860640370904),(1538,1121529364297220297),(1539,1121528813668868272),(1540,30225064158939170161885194),(1541,522480785271013458),(1542,842273746773524627),(1543,1612416766616059942),(1544,108208048433055081739894822),(1545,9039931532844889342146),(1546,1121523865061089449),(1547,14295613486),(1548,136903627743435),(1549,616567288431679170618536394952),(1550,9187564044322335940742),(1551,1666395090622799925),(1552,8929206035155875651785),(1553,8966158069548157690003),(1554,1711434386572542012),(1555,118210788769875),(1556,15052930516600733884422),(1557,15089945614031377539106),(1558,13208413748962376736809),(1559,113643491678315715204898855),(1560,1288077325875011598),(1561,13356379571894910541866),(1562,1026942225639629000),(1563,8855486620551492485288),(1564,1094493471136735379),(1565,132506722107595),(1566,9187564043225576104141),(1567,75264524628591471295561922),(1568,1094493471136465043),(1569,1085495067505270953),(1570,127008023118031),(1571,118211460325577),(1572,1026942225236975816),(1573,614091408353108351236677763128),(1574,9187564043226314367183),(1575,132505111461993),(1576,13208332681419164295238),(1577,1040455772629557383),(1578,1089990971155439762),(1579,1040450275608486035),(1580,1040449725315375251),(1581,74962256293719262833090758),(1582,1666466560019677234),(1583,1121530463137489065),(1584,12618090910408166268950),(1585,9187568539678377894089),(1586,1089937638129803373),(1587,544998782736498744),(1588,8966090515553747280019),(1589,8929075413172348158118),(1590,74962330121229603585056975),(1591,972895730904776839),(1592,262473513392650549699564290058),(1593,118210788794518),(1594,136351656902713),(1595,1026938926433222791),(1596,208928684867637),(1597,14315123789751940145186),(1598,122407096840658888262115334),(1599,1026942224498704541),(1600,8412688189493700214941),(1601,14905419600110645796898),(1602,819754099772031030),(1603,100066027610166),(1604,1666398390298886226),(1605,132502896590993),(1606,132502896615594),(1607,981904030141407378),(1608,1035927981598785670),(1609,1044962122311000233),(1610,119860660584586),(1611,4464621029226359152665),(1612,1049465169229701254),(1613,1040428282691272873),(1614,1288079523287638030),(1615,120410416398475),(1616,1121523865061097589),(1617,1103514961828012178),(1618,7969961822627082592394),(1619,70428415458710187276583046),(1620,1035941174596911199),(1621,1950085030084952078),(1622,1089950282781990928),(1623,1080983767940464735),(1624,873796744135131270),(1625,8486340043504388104326),(1626,8486470663288824971398),(1627,69521315270132641979064454),(1628,16616688737389691836617105506075492358),(1629,1040432681274695830),(1631,873794544776331398),(1632,64987400589598832329089163),(1633,7933036814229268979851),(1634,247724370334785558),(1635,8523413684433464967302),(1636,130306088231117),(1637,614091105752709606742278381768),(1638,1040455773166624934),(1639,69823804979453883109982342),(1640,8486466158036507517062),(1641,968382784086392978),(1642,13651113095330943262802),(1644,14698020880),(1645,14698086424),(1646,12214550582),(1647,1878064824006098994),(1648,423364756406353958),(1649,125908511481958),(1650,15436832870),(1651,1026940026482221263),(1652,114363102503051),(1653,29922832695026112912244742),(1654,15369633904),(1655,128107534688406),(1656,9187577545776375971992),(1657,1693419988063158328),(1658,120406322266246),(1659,1878064273109434418),(1660,824246153117778006),(1661,963870386017198219),(1662,981871590386688024),(1663,69822624248208381566926986),(1664,56826413423925238221193367),(1665,1121528813870399654),(1666,8486321992267675230262),(1667,133605294260319),(1668,121510666248348),(1669,131951999426590),(1670,127005405601927),(1671,1026937277300359313),(1672,96768768532615),(1673,9187577558973266985127),(1674,75264561576132708304060583),(1675,12416573609),(1676,13577348635934797389872),(1677,13577348635934797389871),(1678,8892141388778314014750),(1679,12064621012759039246370),(1680,481935193277063182),(1681,8892357585203820658882),(1682,8043492043707663343646),(1683,12765628834750780792858),(1685,4908912642396202648349303235002568),(1686,131957033476281),(1687,1121523315976298665),(1688,13893189777),(1689,1116994972370542679),(1690,1117024664621293736),(1691,824257149844930711),(1692,1080981022584717456),(1693,8855428066060157960336),(1694,8080547694432385982598),(1695,1103483076057931942),(1696,6752183951195412414550),(1697,70428415467721786926940354),(1698,1085482419764977679),(1699,15637799081),(1700,1026919682631098536),(1701,968376736504078470),(1702,119860660609162),(1703,136905372336297),(1704,1121514518809747640),(1705,752181411381821518),(1706,7600878300365559554063),(1707,72846340947968885301567633),(1708,63777848885277),(1709,13208386729564038815782),(1710,128106460790951),(1712,9150670554525783654568),(1713,13208337187767973437478),(1714,11812593703),(1715,132502963716201),(1716,16175112368),(1717,599232500292500697545736077446),(1718,1878063174201868348),(1719,75264635363083714307678375),(1720,8486484176286797348998),(1721,8486466158037581258886),(1722,96768768565387),(1723,1080981022718935184),(1724,297137347494716228791800496162),(1725,1121530463808970936),(1726,58639691477383589835980938),(1727,7158160955549053804682),(1728,1121523862846480534),(1729,9150675058121249792105),(1730,1117019159009247337),(1731,564559297458000805908477722758),(1732,1116991675178483832),(1734,107214665932886),(1735,1089988765688963158),(1736,599235825318115469099886043295),(1737,13355924648408021327914),(1738,1094498968359288949),(1739,8043492070650799120522),(1740,8892317050607614156998),(1742,968375087236792473),(1743,13651113095330339184727),(1744,8412710712440646025373),(1745,8154447287659701821638),(1746,4464621029225822289945),(1747,136355684065397),(1748,9150675030637351862389),(1749,124806650757288),(1750,74962256293718160435437736),(1751,8412557571359201657000),(1752,1026919682631073959),(1753,134706416476340),(1754,8929151952371149840465),(1755,1090003059340124272),(1756,1117012564825276509),(1757,1089990967061004381),(1758,30225396227355194209665034),(1759,30225912776724953459679272),(1760,7859263338288086687922),(1761,1116992770998689846),(1762,1117025760709615670),(1763,103367400738063698075312153),(1764,108203325485551235583762502),(1765,5050926655077383331691285249196232),(1766,14564319434),(1767,13872496542763753201720),(1768,119860593147999),(1769,1445717609974202416),(1770,896317493198766215),(1771,68915671629080378624770198),(1772,68915671629080378624761991),(1773,133056410730662),(1774,842269899086995622),(1775,1044962119693820079),(1776,16308748318),(1777,102816082608267),(1778,136903225057464),(1779,1103498469489172659),(1780,6936818046012461760659),(1781,7932924197298468274200),(1782,1878064824006230066),(1783,968375087236792467),(1784,1040432681274720431),(1785,114363102224523),(1786,8486430102296889712670),(1787,9187582063672540201140),(1788,1121529363692978356),(1789,409871001766641678),(1790,87421375152144),(1791,121510733414607),(1792,927840490828922958),(1793,13208805619304965660770),(1794,16308699160),(1795,8486430115490425069607),(1796,75264524642109965081100456),(1797,8486484121854260568154),(1798,8929151952371149299727),(1799,963853886832238615),(1800,8412557572458780418214),(1801,837755298705039387),(1802,963872585443115031),(1803,963870386016215063),(1804,810742502202146832),(1805,1035926881885814886),(1806,9150620988537844391975),(1807,1094495120404390089),(1808,11437373169657520111647),(1809,3367548648892260790728930442054176270729756678),(1810,175929444237359),(1811,175925887426585),(1812,1819518574713471015),(1813,10551960991960700018710),(1814,136355885498585),(1815,16711983320),(1816,100953791849970842697588750),(1817,66526762164272),(1818,58639802162356030908260511),(1819,4169446097500835807249),(1820,7895918079570966880271),(1821,117653515763736),(1822,2434178864865948503441732438204450),(1823,891350682082698669771368816679),(1824,6863017558368784269427),(1825,9150666051479267565734),(1826,1914089222441812010),(1827,100617126535303),(1828,30225912736189258144243752),(1829,64684431147823790384267350),(1830,136905573728409),(1831,132506990280849),(1832,8892294512816187367510),(1833,1657386792259280913),(1834,75264598474125008059375810),(1835,14698537165),(1836,96768768688167),(1837,117570471175457090184601610),(1838,133605025366111),(1839,8412706208291061620930),(1840,10884029392041627942946),(1841,7158160953350030549130),(1842,891425031574052344718489354278),(1843,111834788989416825252872242),(1844,122406174417886809864421391),(1845,119861130010719),(1846,7896026205551489368087),(1847,14765654105),(1848,132506722099376),(1849,963856641651556376),(1850,75264561576132708304052391),(1851,111829881547431942942285874),(1852,1612380482799722566),(1853,4243233078744483184682),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1856,931042135182645058132356423741),(1857,8929061902373466005673),(1858,1089956879851757596),(1859,1116992773615460380),(1860,13651135613328006242354),(1861,15201558335144124416056),(1862,9150521906047507890285),(1863,222849155601896803509655912454),(1864,1540282755446235158),(1865,51680335159311),(1866,175925551767569),(1867,113260167282749),(1868,1825612478803387970104063732891663),(1869,1121528813870096557),(1870,9187527987483609186358),(1871,12765664862997775114269),(1872,73752481730198266766049433),(1873,1103503417291497651),(1874,423381797762678801),(1875,819738704729284624),(1876,1121528812259319953),(1877,102816082665617),(1878,711652309847171095),(1879,10551929466763308425241),(1880,100617126535337),(1881,100617059377297),(1882,62128715694127),(1883,564566551012904980684949651611),(1884,8892357563211104788625),(1885,13577452218725958025232),(1886,1116992772810154000),(1888,131951865233469),(1889,8855419025868774957083),(1890,10552519497145680912398),(1891,8929264565456276480169),(1892,206716307021912),(1893,96725208226832052948164622),(1894,1121528813870317752),(1895,8043744286519219970071),(1896,136128068440738034159215693611858126782470),(1897,1932094270001618958),(1898,15571148995),(1899,62128715661359),(1900,1441283832623333423),(1901,12618550290764498919446),(1902,544997683627483183),(1903,75263602219316446341030067),(1904,1117005969499996217),(1905,9150404814659709632569),(1906,810742502202245148),(1907,1080962878159519856),(1908,539769061058762446553242501160),(1909,127008760193063),(1910,1026919682966642856),(1911,108203104088588605979025455),(1912,927843788423290895),(1913,981883686357368922),(1914,8855473044873370263623),(1915,86445058939811432486920214),(1916,8043708236831480209423),(1917,747788327321254800621033611302),(1918,7600896279579227054102),(1919,5030639293108779559533449582338231),(1920,69823804979456082334638231),(1921,8855279414280326471707),(1922,7674638263315078406280),(1923,8117553796212875042955),(1924,74962330121164173783793720),(1925,133605293801567),(1927,127008962789574),(1928,74055635715979087561023695),(1929,1040450275608486038),(1930,4464621029226762141752),(1931,1026940026280861894),(1932,8523422702080295076047),(1933,1085494515601866921),(1934,981886983817388059),(1935,1035937327380496551),(1936,1067478468093370536),(1937,14020210105291201019928),(1938,102814538481688),(1939,1040455771018895529),(1940,9150269686874108518416),(1941,16309207126),(1942,119859250954333),(1943,8117553800061904306330),(1944,6937153602757642903437406078885910),(1945,13577348635934730281008),(1946,100949475365900790123339790),(1947,1540348726613663766),(1948,7158178974346951868550),(1949,16644792440),(1950,8486466127797655748697),(1951,114856882069391935814860860),(1952,9150670554526656102568),(1953,114855996481561209680584764),(1954,16644989048),(1955,981897974706192413),(1956,8892371100401084883138),(1957,968376736571383955),(1958,616567590663134074275762970824),(1959,1441254145004544056),(1960,113813010128967),(1961,69521167570066619963170950),(1962,131953945608282),(1963,65288783476244755810246792),(1964,8929174493463661822102),(1965,932341339932147846),(1966,6899798441129537486876),(1967,1035914235689615384),(1968,968376736504135827),(1969,9150427321111833264248),(1970,74054823978158554413744268),(1971,6937183316948720518830955654995990),(1972,132503433502889),(1973,1085468127255675049),(1974,1035930176594993251),(1975,104579684166843116713918490),(1976,8117553796213210980506),(1977,109412029908202684592807978),(1978,132505044304017),(1979,132505043869767),(1980,120408268652682),(1981,73450656225275166661820566),(1982,8043618173089632895114),(1983,1080965627274166416),(1984,16308748383),(1985,117660227715167),(1986,117661570121823),(1987,616559425801638669417072418845),(1988,981898529428553863),(1989,100615985512583),(1990,119857371496543),(1991,64984227434328242588016732),(1993,75264044972715906979946690),(1994,16711983319),(1995,1089984370125455455),(1996,113260301729887),(1998,569518614729860658275137683650),(2000,1089990971021189321),(2001,1089990967195222111),(2002,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fc7728ad31711 0x72c0e38765033e 0x5e43c88ae70392 0x133c6a98bba899f) (w 0x1cf42be868f1cae 0x5e43a8876d0e6e 0x63404b842f02b2 0x25c26c817914f6)) (q (w 0x13843758d40899f 0x133c266811b0a1e 0x133e0c6809702f2 0x2dac1e746eb97ce) (w 0x32d471784f3092a 0x133c375811b0a1e 0x25c0ac8179031a 0xa644ee8832831b))) (q (q (w 0x24bc0d287e9033e 0xdc4938097099f 0x1a42375c18d1622 0x5640bc86eb1a96) (w 0x26f204bc18d012e 0x2fb46e641598186 0x2cac5118a270eca 0x2746cc89df08d2)) (q (w 0x5e44ef8b2b1716 0x30ea0c6c09708d2 0x368a375c7cd0b26 0x1e461d28ab70776) (w 0x10a45c585930fa1 0x1ece22383bb157a 0x14343e6c6eb0889 0x63404b84690a1e)))) (q (q (q (w 0x2adc2c983a48fa3 0x15642ab853f1716 0x11a43e88a95051e 0x2afa4eec18d012e) (w 0xa947824a239996 0xccc0d78be90026 0x1a0c08a810f044e 0x159425f84c909e2)) (q (w 0x176464085db088e 0x5e42b78a9515de 0x1112113c51508d2 0x1ecc1138a279832) (w 0x277428a818d08d2 0x63604b87d1152a 0x111437583eb1875 0x28841cc8b8a844f))) (q (q (w 0x1ada375c447013a 0x249c73588330656 0x5e437547d1806e 0x21a2375c09708d2) (w 0x165431249dd82f2 0x143c5114a7b8b26 0x46c553846914f6 0x1bac0c684cd1b1a)) (q (w 0x31242224a23812e 0x288c54a8ad389e2 0x1bac08d8aa714f6 0x25e04b8469031a) (w 0x1c520c6c36113e9 0x249440688310c9e 0x67c46e856d1246 0x2972375c9ed0346))))) (q (q (q (q (w 0x1bae37588dd0a02 0x1c5600a801915f1 0x68c46e86eb07fd 0x1a3c57b43ff93da) (w 0x1bae04b8f85012e 0x21324f6c115196d 0x25c511c8db0ae2 0x297604b8dd10d1e)) (q (w 0x2b8e29d8d4315dd 0x1bac0bc886914b9 0x236c2b488de95f3 0x352c04b8af91657) (w 0x25e375817914ba 0x12a4293814116a5 0x2c942a346eb897a 0x10cc4ef4a5d8812))) (q (q (w 0x297426c8ada95f3 0x1bae1c183bd0dd6 0x29763758f0f18b5 0x111456dc3851f25) (w 0x5e42bc8a5d16a7 0x25c57c868b0b0a 0x111a52ec68f11c6 0x1a2c54a81790dd6)) (q (w 0x1bae57c8a5d012e 0x173c31582610551 0x161459486eb1702 0x694347868b1b22) (w 0x1bae04b8af914ba 0xe0c1de88e30749 0x25c347853f0882 0x1bae37585570ab2)))) (q (q (q (w 0x133e01b84cf124d 0xaa252ecaf90dd6 0x1d9431589cf0c1a 0x1f4449a8b810b9e) (w 0x1a342c289331652 0x13dc0d18b0b11ba 0x23d44f88579034a 0x2974498809715f2)) (q (w 0x35623e8c6eb006e 0x2374195868d1b1e 0x68c0cf8b0b1066 0x2dae49a89f1806e) (w 0x1524375803715f2 0x10a45c54b898fa2 0x1f445c48b810b9e 0x1bac01b8a5d1262))) (q (q (w 0x2f9c57b4429812e 0xffa214c4290dd7 0x297634587d18d1e 0x315c65281c11999) (w 0x311404b4b89878a 0xcac4d94be78852 0x5400c875697db 0x288e3478a228eaf)) (q (w 0x14ec2774c5b97ce 0x21a462d4cb78782 0x71262dc1790852 0x23bc48f872f045e) (w 0x15a422987ea997b 0x29ac3298cbc9997 0x3bec70681b50ad2 0x3b2433b827504e2)))))) (q (q (q (q (q (w 0x60c33c85c30b8a 0x22a42b488ac94d7 0x2a640ed8a6b1153 0x19e42db89cf0b5e) (w 0x1c6438e898d1306 0x1f9a535c585012e 0x1a3459543c38786 0xf0c4c58a6b197b)) (q (w 0x69457a84110656 0x15e427b8511157e 0x37446c68ae90306 0x10a45a38aeb099a) (w 0x26f2535cbe718b6 0x46c2b984f104aa 0x10a45f38c5b1ba2 0x2f9c62d8cbd14d6))) (q (q (w 0x20c42b4883494d7 0x1a3479686a098b7 0x1c6c22c8a0919af 0x316c1b08b1f13ea) (w 0x2bd41958baf0bf2 0x67c5a38be715d6 0x10a42bc84f70346 0x10a40bc886914d6)) (q (w 0x11641958a569a53 0x14f4601836115d6 0x67c0d1857318b6 0x34a47a48be70a92) (w 0x13346c68a6b14f6 0xc426a0c0970852 0x13c427986490b56 0x350457785731aa7)))) (q (q (q (w 0x29ec214811b1a52 0x3742214ca6b012e 0x10a45f38a6b9446 0x10a42348a6a8853) (w 0x34a624a89ea97cf 0x31b42878b7f051e 0x338c5f384290b0a 0x350653580970b32)) (q (w 0x2dfc6368f010d05 0x2afc78884f30b0a 0x338c1e28d410ade 0x25c5f3859902f2) (w 0x2be42148a6b08ba 0x3bfc287896c95f3 0x16646718af917ce 0x2f9e5358097078a))) (q (q (w 0x35064f58abf1739 0x5e46718be70ade 0x29ac22e80970b32 0x2be472e8af90852) (w 0x294a4eec9dd14d7 0xc3431389cf158e 0xabc2bd85f90b6e 0x29e431b869d0cea)) (q (w 0x25043e38a091306 0x154438c871b0e3a 0x11641958a57163e 0x13041b08b5f15d6) (w 0x13c462d8af508fe 0x273455f819f0346 0x46c214846f08f6 0x25c53584cd1b1a))))) (q (q (q (q (w 0x10a2563c9dd15d2 0x5642554af98aee 0x10a456381a51a72 0x46c4ee8af909e2) (w 0xf14564415994d6 0x36340ac845d19c6 0x25c2cc84cd0236 0x20c20acca6b0852)) (q (w 0x173c2b68b030d72 0x2d6c57f88dd0b6e 0x16140cf81a507ce 0x112c04b868f07fe) (w 0x5e438a8a6b0852 0x201a1ffc15915ee 0x3b1a269c8ed09a6 0x2a64269471596ae))) (q (q (w 0x134e214846b08d2 0x16dc1898b8311d1 0x2a64269867f0d06 0x10a423584690896) (w 0x36b2269c47f07fe 0x1e2c26981fd15ba 0x37c2248547074e 0x11a4270816d0812)) (q (w 0x23740d1842908d6 0x161438a815915f2 0x25c53583ff0d1e 0x1364347817910e2) (w 0x5e6214857514d6 0x11a40bc84cf1621 0x29ac214815907fe 0x2cac0bcc68b02b3)))) (q (q (q (w 0x3dea1ffc1590d1a 0xffc46e811b19c6 0x56421485990d1a 0x29ac0bc80371b1a) (w 0x15c44614097812e 0x1d5a0acc0971096 0x16dc2d84179801e 0x10a618e815887ff)) (q (w 0x134e1c28403157d 0x29ec26984451445 0x254c30444d99446 0xe9c4cb45719446) (w 0x134c2be864f0882 0x239447388ed11d2 0x15c427b868f11c6 0x143c2c28a2318da))) (q (q (w 0x134e3478f8309b2 0x2a940078019023d 0xe1c22e809713d6 0x2ccc4ab44d993d6) (w 0x31b426c8947129e 0x161428785110a0e 0x3e0c234844b09ee 0x134e3478a2309a6)) (q (w 0x22f418e81e713f1 0x32cc60b8a9d19ca 0x13bc06f843f0a8e 0x25c24a8b3909e2) (w 0x15e42358a950d1e 0x27aa26cc4d31446 0x15e434784d911c6 0x2a542c28c6d051e))))))) (q (q (q (q (q (q (w 0x1a3c4768a2309a6 0x79c2be877489b3 0x23ac47288e711d2 0x32cc60b8a9d117a) (w 0x2dfc277843f0a8e 0x38bc4f584951672 0x1a3c04b828f09b2 0x288c2bc846b152a)) (q (w 0x134e3478f8309a6 0x231a26cc2991705 0x15ae04b884b0ad6 0x1442c581e71b79) (w 0x168c2d4869d0be2 0x17e461685f30562 0x2af42be803b074e 0x282478c8457088e))) (q (q (w 0x1eb44bd87890f8e 0x33f419086770f56 0x13dc28885070a1a 0x14546e889df152a) (w 0x3e8c51a864f0ad6 0x17fa028c4d31f1a 0x32bc3278dd1166e 0x39bc7d184570afa)) (q (w 0x37444ef805118da 0x16142698f8d146a 0x1694617803a80a3 0x1e5c4bd87c71306) (w 0x16e42be86190f26 0x32bc63685fb08ae 0x1614028844b08d2 0x15ac6e889df1f1a)))) (q (q (q (w 0x134c7d18a350c9e 0xc409c811e80a3 0x315c66684f30d06 0x374404b83c51e22) (w 0x21222b8c9df0a1e 0x14540ed81e71c22 0xc4c38786910ad6 0xe9c4e285b70d0e)) (q (w 0x198c55284ef01be 0x115c56c857d0982 0x3e342c285fb0ae2 0x112c1f3856b1f46) (w 0xa3c4f58caf08ba 0x374428a89df0a1e 0x1442878b47152a 0x1462698dd113be))) (q (q (w 0x262a269c00f0add 0xa64555879d0e46 0x15c67568e6c8adf 0x1422d8c68b00a1) (w 0x3652028c5b11e16 0x16c617d8675055e 0x17542fd89d51951 0x1a1c4c4847f0c9a)) (q (w 0x28e46028d510d06 0x3e5c02885490852 0xffc33a44298626 0x1f04389898305fa) (w 0x13cc5f080df0f86 0x15242e883c11312 0x193c7cc815900a2 0x2afc6a18b8a82b3))))) (q (q (q (q (w 0x1442ac81790eee 0x1eac627867487ff 0xffc23f8cd50f8e 0x15642a48f8f1312) (w 0x3e6465480510c9e 0x2afc2ab83a502b2 0x1442ac81790eee 0xffe2ea879e82b3)) (q (w 0x3e5c0ac8a39159a 0xe947cc84290b0a 0x5e43bb8abf0aae 0x1e420acc0510ab2) (w 0x156453d8573051e 0x2e444a341798aae 0x244c1d244299296 0x17fe287850d12ae))) (q (q (w 0x23344678f871141 0x234446988d51052 0xeec29c470f812e 0x15cc0284757874a) (w 0x14e61e285388eeb 0x1d5c4a78e2f0851 0x15240bc828f0a72 0x5643ba85570ab2)) (q (w 0x1442ba868b00a2 0x14fc61b41598866 0x31143d941798bbe 0x277c02884690853) (w 0x10ce0ac85151ba2 0x32bc6368f8f08ad 0x15247c685850866 0x277c6e88fa3146a)))) (q (q (q (w 0x10ce7c0815900a2 0x1a0c26488bb0749 0x10cc2878dd10626 0x56428a84d313be) (w 0x37c569453980a2 0x16943bf871305fa 0x14546e8805103ce 0x277c219850f0ad6)) (q (w 0xcec7ab456b82b2 0xa8c01f81af0206 0x18445f48629002e 0x14404b8a331986) (w 0x2fc426985151902 0x277c219850f1ba2 0x14e42b5884902b2 0x115c7d1857d0bb6))) (q (q (w 0x300464c85b71f1a 0x2fc462280510a2a 0x277c6e884330a1e 0x2b6222bc09702b2) (w 0x145422b85399b96 0x10cc2878c4500a2 0x3c2c0ac89df1ba2 0x6a4684445782b2)) (q (w 0x15ac5f8811e8ad7 0x115c6108c69154e 0x143c6e88051012e 0x115e0ac89df0866) (w 0x12fc2648b7f15b1 0x115c234846313d6 0x145426984330a1e 0x1440ac89df1ba2)))))) (q (q (q (q (q (w 0x14454b854680a3 0x10ce04b88bc82b3 0x1440cf8ac111d9 0x13dc347843314fa) (w 0x1b1c41d44578a22 0x65c2a344d392ba 0xe1c1c28a130a2b 0x3b044fa456b80a2)) (q (w 0x1b1e028819f1b6e 0x1b1c54489851e9d 0x115a3abc051034a 0x11640c644578d16) (w 0x5400c8aec8eeb 0x1dd462d4777801e 0x29f457584f7033e 0x144404b845715e6))) (q (q (w 0x17e466b477f80a2 0x1c6c5048361175e 0x26fa3c4cc5b163e 0x67c3c4479183ce) (w 0x332c7a3478980a2 0x181a3cbc61d0d42 0x196432d87970bf6 0x170c1e1829906c2)) (q (w 0x293433c86770b8a 0x1c7438f8a091306 0x1e240c1898b0e36 0x316c1e18a7d0efe) (w 0x69422b8af315d6 0x13dc0288097033e 0xa645d144578a22 0x2f1c656871f08a6)))) (q (q (q (w 0x20e22e2c9f506e2 0x24f20c6cda7031a 0x2a4c2fd86078ad2 0x181c48f465b8306) (w 0x25c0d18c748c0f 0x31942e2477f80a2 0x1440d2836113ea 0x258a3cbc6c70f13)) (q (w 0x1d342fd857f17ae 0x16e45058a550df2 0x18622bfc58b0cda 0x1866632864f1b6a) (w 0x24142bf474d8cea 0x262c2298dd28aff 0x20c43ea883d0532 0x115c2bc479f907e))) (q (q (w 0xd846d38a568f5b 0xe9441c868b0f67 0x15242ac85570ab6 0x115c147877f0f5a) (w 0x295433686188eff 0x171602881a50b8a 0xc7452b8cbd08b1 0x1524575809715e6)) (q (w 0x320462d83610f5a 0x1dfc57484570eee 0x17e14c805e88af 0x186622b868b15ed) (w 0x186422b87d115ed 0x1866280880c88af 0x20a43ef837711a1 0x1eb645d84568eff))))) (q (q (q (q (w 0x2c5c463877f119d 0x32c41578cc31532 0x2b2c278864b01be 0xe8c25f84c90852) (w 0x1eb4622856501ba 0x15cc29e8c75051e 0x25c0cf81a3034a 0x2c7a3bfc45700a2)) (q (w 0x14404b81a318ea 0x1f0c3e0c7230f5b 0x2eba3e1c361153e 0x144463a84f71992) (w 0x1dfc2bc8abf012e 0x25623e8c45715ce 0x23a4544893b161e 0x1c6c38e8a091306))) (q (q (w 0x271a424c3610f5a 0x1f5441e883b0532 0x1a3478c8849107e 0x6940cf850709ee) (w 0x25c288805118ea 0x23443c8895a9093 0x115c3e888488f23 0x33b23e8c77f0af2)) (q (w 0x252c41c87ef06ee 0x1f447a248499272 0x31d40d2819f1092 0x1dfc2bc851100a2) (w 0xddc4a0477f812e 0x193c6568db712c6 0x16e453047d19d0a 0x3b0441e883b0bf6)))) (q (q (q (w 0x1f463e88a5706c2 0x16142a4842918da 0x68c63a81a5033e 0x115a450c09700a2) (w 0x293c3fb48bb8f9a 0x11144c583f10fe6 0x1b1c54487b50e46 0x141c78c84d31176)) (q (w 0x31d4450857909ee 0x25c0cf81a3034a 0x1dfe3bf845700a2 0x17e42838f191579) (w 0x282421486a10af2 0x1eb41bb871b12d2 0x36e43fc8a7d06c2 0x67c0d181a51086))) (q (q (w 0x23544a1845700a2 0x10a63bf8965012e 0x68c0d28a7d1091 0x25c4658051033e) (w 0x59c65944298852 0xf1c2758cbf0332 0x14404b84471986 0x3b4662477f9f4a)) (q (w 0x1fbc14c845503d6 0x1440d181a5102a 0x115604b88cb0b0e 0x44c62048498afa) (w 0x15443e848a180a2 0x3cfa45dc83f127e 0x35643ea498586c2 0x44c51d4989995a)))))))) (q (q (q (q (q (q (q (w 0x29f43d9499780a2 0x68c34588391196 0x15e42a4855b1562 0x115c7d28051012e) (w 0x182422b47b38852 0x253a304c7b30852 0x15f422a82a90c56 0x1334217894b0efe)) (q (w 0x2e344a381d503a2 0x1440d285910b26 0x18244ab868b12a6 0x10a621484570f66) (w 0x1524214803716d5 0x115a22ac57900a2 0x1a2c0c646099f4a 0x2ac449589570a02))) (q (q (w 0x31d429e84550c12 0x25c2bc819f0346 0x341a22ac42900a2 0x1adc41946098852) (w 0x24d4028819f0e02 0x249c4f7845509ee 0xdc3048933012e 0x33ec0cc46098852)) (q (w 0x14404b840f164a 0x1c0634586088d6f 0x16dc33c87c10f69 0x31d422a84f71876) (w 0x1dfe04b80510346 0x16bc0ed82fd1b89 0x260c33b86790b6e 0x1c6438e80df13e6)))) (q (q (q (w 0x1dfc3638f4f0332 0x67c34785451056 0x161404b8c75034a 0x149c25e8a5102b2) (w 0x2ac40d187010852 0x14430484571f4a 0x1d5a0acc45509ee 0x56411384d30d1e)) (q (w 0x31d422a819f09ee 0x1c0404b80510346 0x182479d860908ae 0x5641d18b6882b3) (w 0x566214805108aa 0x71e0dd81c70bd1 0x89e49185691281 0x1442bc819f1a11))) (q (q (w 0x10a60ac8af70a1a 0x27c222ac159188e 0xdc22a89350a92 0x1f6c2bc445580a2) (w 0x10a60ac842908aa 0x29d222ac50d196d 0x36dc34f44578532 0x293406584d39d82)) (q (w 0xdd438d871f1412 0x114c1b08a748197 0xa64065892512ca 0x31d40d2819f0f3e) (w 0x32e04b80510346 0x32c2b4c9890ff1 0x2ce408988e511d2 0x1a3c29d8ae3156a))))) (q (q (q (q (w 0xe741cc83930d16 0x25c63a81a5033e 0x115402881a30a92 0x564214850d0af2) (w 0x115614c8da48197 0x32e0658a5d0851 0x1826419856d1061 0x1b1e5818d6d0e35)) (q (w 0x1c060ac8c470195 0x3b04419805f1075 0x1f54028819f06c2 0x1440d2819f06c2) (w 0x1d5e345842880bf 0x5623bfc361153d 0x1ece21480cb0fba 0xe7457783e30f9d))) (q (q (w 0x10a621480cb02b2 0x36dc4c18d831535 0x295c38e864f1b1e 0x68c63a805f06e2) (w 0x25a202fc09700a2 0x17c42189650f86 0x152429e87b30852 0x1440d1819f0e02)) (q (w 0xf844d4405f8eae 0xe6c1c9805f0af2 0x17e0658159073a 0x22da065c36114a9) (w 0x15b446141598f22 0x32f21f0c097118a 0xb1c32544298d16 0xb1e32f84970d06)))) (q (q (q (w 0x25c1638a270ac9 0x3744508051033e 0x15cc02f8429188a 0x2ec441e42c78d1a) (w 0x1c6c1b08ec11412 0x1440cf837514ae 0x1441e38b4e8853 0xdc1638f2a8adb)) (q (w 0xb1c5a38f2a858f 0x2ea2163c05f006e 0x20a446883610bf6 0x10a4189831b119e) (w 0x10a6028819f012e 0x75c0e8833f148d 0xb1e34582c68e03 0x168c25f83a71789))) (q (q (w 0x300c5db8b6f0afa 0x89c3bb86070cb6 0x2ba457b8c010b6e 0xd8438d8a090d42) (w 0x2c7c38c897b0a92 0x25c579831b18b6 0x14f40cf85731a12 0x2ac232dc0510346)) (q (w 0x1c04600828f07fe 0x1440d185730cb6 0x1b1c1b843ff812e 0x2ac41b0831b180a) (w 0x2bec30483e115fa 0x15cc2a4819f07fe 0x68c380865b0a7a 0x23421f0c09700a2)))))) (q (q (q (q (q (w 0xffe46187df1ca6 0xf8616383e100bd 0x17d2304c5cf17fd 0x2d1c375465b8bf6) (w 0x103a1f0c05f07c2 0x25c2228cc31832 0x294c31446c780be 0x1a8419f85f903a6)) (q (w 0x1c6c3268a090d06 0x25c1b08b1f14ae 0x1440d281a300be 0xd12375c5730a92) (w 0x209c2be81e712fa 0x1f5441e88411076 0x16dc0d2819f0dd6 0x1c0460085db1806))) (q (q (w 0x17c04b80510346 0x20a23abc573058e 0x176c0cf87570dd6 0x1440d187011802) (w 0x15cc163805f012e 0xd8414587408dd7 0x1a0c41487df0c9a 0x1bac1898b0d0636)) (q (w 0x15240d2819f0d8e 0x1440d183e10a7a 0x14f62b9809700be 0x318c29e8c450a71) (w 0x1c042b983e1058e 0x25c02f80510346 0x111421086b68a7b 0x14f41f080510346)))) (q (q (q (w 0x1ade7d28c3e8a7b 0x3e9455885d502f1 0x1adc2b982c71802 0x25c02881a30e02) (w 0xf8429e85590aae 0x29ec61f417980be 0x239c3bf88e88a7b 0x15f470145599056)) (q (w 0x2e043128b070b6e 0x25ec50486a10bf2 0xddc38c871b1622 0xf842a88361163e) (w 0x20cc1638933124e 0x69401b87e9033e 0x2c2c04b89ef0636 0x17c0bc8b470346))) (q (q (w 0x2d1c01b892f00a2 0x353a01bc05f02f2 0x38242e785af0436 0x1ade18d8806858f) (w 0x68c04b870116a5 0x5e42bc83e100a2 0x115201bc03700be 0x1a9202fc0370896)) (q (w 0x26c05580ed00e6 0x83c10c89bf13f2 0xa8477982cd038a 0x189c505872f050a) (w 0x23dc44189171392 0x180c28285510b6e 0x19d42fc858d0c02 0x11644c28775184a))))) (q (q (q (q (w 0x2bcc2258cbd044e 0x12bc23d83c3012e 0xdc5748777139a 0x316c1b081a315ea) (w 0x38fa0bcc051033e 0x1cbc4f48a590f0a 0x180428288f71df2 0x1dd43be86750b1a)) (q (w 0x1a341138459130a 0x5e4454828b1656 0x27cc50489830d86 0x1c6438d871d0e3e) (w 0xf0c3098aeb0f5a 0x1ddc4e684af08f6 0x67c62d803715d2 0x1440d18a7d15ea))) (q (q (w 0x15ba0bcc09715e6 0x68c0d283c314fa 0x2bcc01b844b00a2 0x112c2b743e1812e) (w 0xf840c14455806e 0x1420bcc60702f2 0x68c02843e18abe 0x2e6424b8b6e88b3)) (q (w 0xcfc343455f8a1e 0x2d7c5aa85cf0cc6 0x79c14088a88adf 0x16dc31185a503b6) (w 0x2dbc2be84c10cfe 0x1614113856f176e 0x60c4bd89cd0abe 0xdc58f84550e32)))) (q (q (q (w 0x316c3bb8ae90c0e 0xc6c0d283c3033e 0x116457a80510a1e 0x25c5798af702f2) (w 0x37941898454844f 0x11dc0c183c302f2 0xdc303822708ea 0x17e02f895882f3)) (q (w 0x11ac23488bb12d1 0x25920c1c03702f2 0x60c2b484550fa2 0x11ac234809718ea) (w 0x89e095803702f2 0x11742cc8ce31a81 0x25921e1cae7006e 0x4ac63a845500be))) (q (q (w 0x16e42d8405f812e 0x17c3ef87f90fe2 0x1c6438e89f31306 0x11a434688e91e9e) (w 0x37401b817908d6 0x37c04b812b18ea 0xdc4f58f7b092e 0x15a60bc83c315ce)) (q (w 0x253c3f7832108a9 0x15a44ab88cb1296 0x5e42358469012e 0x16e426c4455806e) (w 0x205c3e9881b18ea 0x25c7bd8109103e 0x11ac234844b00a2 0x13661e18ae7006e))))))) (q (q (q (q (q (q (w 0x13642b4c1a31029 0x11560bc845500a2 0x17c3f585510fa9 0x1440cf8183044e) (w 0x31d401b817908d6 0x161463680970256 0xdc0bc846908aa 0x206c53e837680bf)) (q (w 0x204440c88050fa6 0x25c0cf81a30ff6 0x5e4235846900a2 0x1f8202fc05f006e) (w 0x133c02841838532 0x5e401b84691622 0x1d4202fc05f044f 0x23a222ac16702d6))) (q (q (w 0xb7c0cb805b06aa 0x2d1419f8bf5155e 0x19343418b1519e2 0x206c2a8831b1ab2) (w 0x118c0cf81a3107e 0x11a43a8809711a2 0xdc22e8e2f132e 0x24fc028850f0ada)) (q (w 0x17c0bc803708d2 0xc4c1428b82899f 0x16b43418cc10b6e 0x2e242c28f11199e) (w 0x112c04b83c50786 0x5e401b8ae70ada 0xf0e267805f0a1e 0xdcc18d83610ff5)))) (q (q (q (w 0x2aac3ce87231316 0x136614c80370896 0x24f441e85510851 0x116414c84d91032) (w 0x19342678051033e 0x11a423183c315b2 0x5e402f850f1c5e 0xc6c0654429806e)) (q (w 0x1fcc3e987d50bf6 0x67c22c846b0852 0x2b6432684cf00a2 0x143c71784630786) (w 0x17c01b817908d2 0x10a611e8c908197 0x1a44065870f10da 0x265c2b6866b012e))) (q (q (w 0x1447a6819f08ba 0x27ac23484630786 0x17c2878ae71c5e 0x112202fc03702f2) (w 0x17c11340cb881e 0x23ac67988ec80bf 0x76c4c185af0b6e 0xd843d6870b0e3a)) (q (w 0x25c02881a318ea 0x20ac02f868b0b0a 0x37c2198051033e 0x273424a84f10d1e) (w 0xdc2ba856b0aee 0x1a2c02f417980be 0x38c0768bdc844f 0xa5410c870b0136))))) (q (q (q (q (w 0x1cc43c285c9041e 0x140c33a85550e5e 0x1e5c6db84d30a0a 0x1c7c50489830d86) (w 0x206c3d6871b0e3a 0x24244a6883f1d82 0x24844688969112a 0x31d40cf844b02f2)) (q (w 0x166404b80510346 0x69466c8037044e 0x273204dc05100be 0x15ac2bb84751f3a) (w 0x2a42071c0370aea 0x140c6ac87190aaa 0x36dc3d6857d0a0a 0x206c4b3895b0f2e))) (q (q (w 0x25a4484894d107e 0x17c294809b01c6 0x68c63a819f099a 0x26e113809700a2) (w 0x17c04d868f11cd 0x34f4541870a8137 0x17241f085af041e 0x19d45eb857d128e)) (q (w 0x1f1c4c187850e9e 0x1c74282872f0722 0x6342a985550e32 0x20546ac83610f5a) (w 0x252c4a98da71072 0x164c47d89571196 0x89c2c2809b0b0e 0x68c2bb856b18ea)))) (q (q (q (w 0x14404b8575033e 0x133402f8529006e 0x38e1ef84ee8137 0x18142fd85530afd) (w 0x1e242e28c250b86 0xd8402f85290e9a 0x1440d2819f0f3e 0x13643fc40ed8c26)) (q (w 0x22f447580ed12ca 0x1c6c50487190f8e 0x1c7c526871d1306 0x25c63a879f0f5a) (w 0x1440d281a3033e 0x133402f868f0c26 0x2ac204dc2270136 0x3b601b846315ce))) (q (q (w 0x13c4277843f0a29 0x2b9c1d28abf092a 0xdc231845d00a2 0x26c02f80ed81da) (w 0x2e34424894682f3 0x252c4a7868b02fe 0x7440ea859312ae 0x11a40bc81d70b22)) (q (w 0x17c01b809b085e 0x387c1f3409b899a 0xa3c71780371562 0x15bc1d241798a1e) (w 0x65c2a38c1908fa 0xdc04b8b6f09e2 0x116471780ed051e 0x1442878179034a)))))) (q (q (q (q (q (w 0x5e634788e881db 0x1254717828f139a 0x161401b83e701da 0x26c287805f0d16) (w 0x1ae426c883c831b 0x112c34784330fc2 0x1440d2819f08b2 0x12547178acd0b6e)) (q (w 0x161401b83e701da 0x26c287805f0d16 0xd8422b409b831a 0x26e04d8f8481db) (w 0x67c3f084d911cd 0x23a404b88bd00a2 0xdc04d846b08d2 0x1440d1805f0d1e))) (q (q (w 0xa1471988ec806f 0x2b0a028c0370c52 0xdc53e80510cd2 0x2bbc6a988bc80a3) (w 0x14cc77d405f8d1a 0xdd438c898d13c2 0xc44196831303b6 0x22f43348a29061a)) (q (w 0x1a342a4805100be 0x15941d0864908fe 0x14601b84f1097e 0x17e38d8a090ab1) (w 0x17c4d98ec106dd 0x357456e832d153a 0x1a0c33f83131aa6 0x2d341e7805116be)))) (q (q (q (w 0x5dc2b2800900ae 0x13cc25184bf0c82 0x6940cb8d0909e2 0x1a342a4819f0346) (w 0x1462ba8037028a 0x664089811910e1 0x20aa02fc0510d1a 0xdc3468c75115e)) (q (w 0x20ac1bb88e8812f 0x26e46f88e70fc2 0x6640d1811b012d 0xa144c0882a812f) (w 0x157c2b28b4d0c52 0x14404b85751a12 0xab20bbc0370d1a 0x69404d418d84be))) (q (q (w 0x1a340bb88bd0d6e 0x354c33f409b8346 0x13c42798641079e 0x14404b809b0236) (w 0x67c684805f0012 0x17e4d388a280a3 0x239c41587a91709 0xdc42688df11b6)) (q (w 0x205204bc0510d1a 0x3a9204dc8cb01d2 0x6ac67787e101be 0x21342b089cd15de) (w 0x5de01b88e318fe 0x1f4229838d1555 0xdc0d587e10532 0x239c1fb817711d2))))) (q (q (q (q (w 0x25c42688df11b6 0x23642b9868d00a2 0x19845af40518d1a 0x79c37e8276812f) (w 0x10944474177806e 0xc7c0f182fc8433 0xc7e19c8d9c844f 0x6a1b7ce2f15b1)) (q (w 0xfdc3b1437780fe 0xe462dc8e52871b 0xf0e01b89fb031d 0x1f121f0cc7506e9) (w 0x12fc5bc4425806e 0x20c428d88528867 0x3b622980ec88af 0x1b4222cc9db1c49))) (q (q (w 0xdc4b088611d86 0x1fc40f387de88eb 0x7360e68f1a88fb 0xa9e15282a70301) (w 0xf2e1e581ff0b69 0x133e0b0815d10f9 0x6f222cc459153d 0xdc76b44d3847a)) (q (w 0x256c0f388d089b3 0x154e0748cc48a2b 0x2c6a2aac07d0fc1 0x349442f4559806e) (w 0x15965d2830c8abf 0x1445a084331a55 0x15ae5e389248867 0x15b663f8da116cd)))) (q (q (q (w 0xdd417e82851cb1 0x6f22bfc7230e26 0x16c61888b05022a 0x64a0c7c037031d) (w 0xdc26e4193806e 0x64601b819089bb 0x14d20cac0370329 0xdc2994535806e)) (q (w 0x14c601b85308a67 0x1392271c03709c5 0xdc26f44e5806e 0x14de01b853689bf) (w 0x10ea21cc0370871 0xdc21b443b806e 0x10f601b843c886f 0x28fa2e2c0371489))) (q (q (w 0xdc4c04607806e 0x192601b89948c83 0x264235cc0371669 0xdc43b46c7806e) (w 0x1ba601b86e88da3 0x2cb2375c0370f95 0xdc4da46fd806e 0x1a8e01b86a28e17)) (q (w 0x28021dcc0370771 0xdc5d9470f806e 0x1cbe01b8bbc8e3f 0xcb220bc037082d) (w 0xdc5cf432d806e 0xda601b83688e83 0x267a3a6c0371815 0xdc433474f806e))))))))) (q (q (q (q (q (q (q (q (w 0x1dd601b87988eaf 0x1f223bbc037165d 0xdc7194789806e 0x1e5e01b8e368f23) (w 0x39ea3ccc03711fd 0xdc670479d806e 0x1ea601b8a028f3f 0x3a423d6c0371d25)) (q (w 0xdc39047b3806e 0x1f0601b8ea48e43 0x3ad23e1c0371db9 0xdc62547c5806e) (w 0x1f2e01b8f148f93 0x2efa3e7c0371e11 0xdc79847d1806e 0x1f7601b8ef68fb7))) (q (q (w 0x3bf2424c03714bd 0xdc79b4867806e 0x17ae01b85ea90ef 0x3d9a447c037113d) (w 0xdc4d6489f806e 0xde01b8e2a9143 0x228e6bd85cf1bed 0x1c2a454ced30e15)) (q (w 0x22de5c288af8ece 0x2f0a45dc1ad1039 0x11a431484450846 0x25ee347894091ff) (w 0xcb2219cab10865 0x260603f897d84fe 0x138a4c2cc3110c5 0x15c442549898ebe)))) (q (q (q (w 0x29ec56d45719c2e 0x18a24c5c469088a 0x1594325498d84c6 0x264622380708acb) (w 0x182645883830c11 0x1ca24cac0351ba9 0x1ca641284450012 0x15e24cbc9fd09c9)) (q (w 0x81c140499f9562 0x26b62bb86829353 0x14ce36b8a170a65 0x245448b848708ad) (w 0xfdc718892e88af 0x24ec06489268daf 0x2716709818e936b 0x39924e3ce390fd1))) (q (q (w 0x1f40c949c983b6 0x276e20189e493ab 0x36ca4eec7bf0875 0x277e5af8ecd05d2) (w 0xcfa2b6c55b0ad9 0x11e4196433f85d2 0xdcc712828513c3 0xccc69f868293d3)) (q (w 0xf742c284d493df 0x27c60fe847904ae 0x376a4fac19f1081 0x23aa4fcc2010792) (w 0x27f64a089fb8d1e 0x37ba500c1ab1081 0x45452042bb8576 0x288e08e8c6e9407))))) (q (q (q (q (w 0x304a519cad50c35 0x28d634386830bb2 0xab251cc08d0875 0x27c1564a3b8142) (w 0x28fe2758686813f 0x1792520c3611081 0xa643fb4a4599de 0x29561118e82949f)) (q (w 0x4824dbc9b70325 0x1c9a52bc0090022 0x32e252cc4b30162 0x2a40268027041a) (w 0x64c0c8827504e6 0x297616a89af0d7a 0x9865c0826107c9 0x186c52fc2171af1))) (q (q (w 0xdd452e837294c3 0x29c0c74a5d8e46 0x3b2a053c0e10266 0x1cf2535c7230d7a) (w 0x1ba207fc10501fe 0x29d60ca8105935e 0x3882544ca090df9 0x1c8c3744a918e26)) (q (w 0xfb61f68040952f 0x2a6e43181a51b69 0x2a962808bcd04a5 0x17255ac3611c49) (w 0x6ea036c44500da 0xc3c18681fb0582 0x2b0e0d282ac9583 0x10e2563c1a319f5)))) (q (q (q (w 0x7f42da4ac98e7e 0x2b3603081989597 0xc3a569c46904c1 0x4640b3889314ca) (w 0x2b66243855894cb 0x14da56ec3a71471 0x15f44b24ae3890e 0x2bae237844695d3)) (q (w 0x361a576c2750659 0xe92579c013001a 0x101402e4a27944e 0x37cc207844495eb) (w 0x90c0048d7295ef 0xcf419d8d4895f3 0x2bee13e832c867b 0x3b52344c33b0d11))) (q (q (w 0xa3c47a4afd8b9e 0x2c0e69584a495ff 0x173c583ced516b5 0x5400c801a9617) (w 0x2c3e3638bea961b 0x1ec0c84b118626 0x2c6e1428b10962f 0x1392394c7291529)) (q (w 0x271446f4b2b890e 0x2cbe54b8370965b 0xd4599c0090195 0x1e8c3754b35983a) (w 0x27de4fb8e20966f 0xf7e5ad83df0b59 0x19c259cc1ad1019 0x19c63518b0f149a)))))) (q (q (q (q (q (w 0x1a725a7c75f09c9 0x2a5c4f44b579512 0x1b5e36b843896b7 0x1c2c5b4c6bb0321) (w 0x337c37e4b6b811a 0x14dc1fe8ed096df 0xea450b854f0a96 0x1edc37e888b0762)) (q (w 0x16243a643a987ee 0x6e42fb43fd8b1e 0xdec1d44b79836a 0x2de424387b707fa) (w 0xea61fb86fd0ef6 0x14dc0ca843509c9 0xff62368628832b 0x24c23dbcadf0d45))) (q (q (w 0xb945ba4adf9366 0x19fc19f868696eb 0x2de63c686a2867f 0x17ca5abc5fb16ad) (w 0xbf25c1c7631c92 0xc6c7394b918f5a 0x23143208b0f1066 0x2e7e06282c89733)) (q (w 0x1aba5d1c1ad0ae1 0xbe417e835b0156 0xa4c391871306e2 0x2e9658786e9052e) (w 0x20ca5d8c2d10d5d 0x193434e83610352 0xc4c49785fb0d06 0x231418d880f140a)))) (q (q (q (w 0x281429186c70f76 0x2ece462831b101e 0x15c25dbc1ff0505 0x1fa417e81a7033a) (w 0x2c7c14c87131066 0x1b1c38c8b0f0dd2 0x55a5d9c8c51766 0x8c0578c7d008e)) (q (w 0x15c40c982fb0e3e 0x7140cf86cf10aa 0xdc458f835b1066 0x21fc494880f0636) (w 0x1aec5d988c511e6 0xa5c37487130e16 0x6b44078b870526 0x38ea0abc719118a))) (q (q (w 0xdd41b9831b06c2 0x23140ab87e90532 0xa020abc6c70e32 0x1b3e4408e5103ea) (w 0x392a5d9c2151795 0x154c1aa885502d6 0xb7c249828504f2 0x154e0ed81d316ea)) (q (w 0x3944367823704fd 0xcec2a9880e8d9f 0x16b401a86810d9e 0x154e49a85cf0b5e) (w 0x1112367c2e90d9d 0x131c5408bbd9876 0x154c3678ecd17fe 0x24ac46288f511ba))))) (q (q (q (q (w 0x55c49889350b9e 0x1b3e14287908aa7 0x1b9a5dfc8c504fe 0x1c744c186750b6e) (w 0xa1413c8a0506ea 0x1c7633588f511ba 0x28144d0c6c71341 0x124c2db8a058cd6)) (q (w 0x2efc11b871d1787 0x24c446e85531b1e 0x8dc5e1455382ae 0x9fc0ab893111ba) (w 0x3992367c8c50d9e 0x2e5431c878705e6 0x10944cd87a30632 0x15f435186eb161e))) (q (q (w 0x24b443f8929125e 0x1d1438542f3850a 0x266c6b285a48e3b 0x124c2be86a30b6e) (w 0xbcc13f8237125e 0x24c446e8933118a 0x1b3c2a9892d02ae 0xeac234891485e7)) (q (w 0x180431486b50e62 0x17cc0f185f90c06 0x266c3c685a30b4a 0x124c2be86a30b6e) (w 0x9fc1168237125e 0x23cc43f892911ba 0x24b40ab8931118a 0x17ca367c6550cae)))) (q (q (q (w 0xc6434a85f11b7e 0x1a8c58784250f1a 0x1b3c142892f0afa 0x154c49682f30cae) (w 0x99c49988c51252 0x16dc4c342f38b0a 0x154e3148625050a 0x24c2022c0451d1d)) (q (w 0x24ba367c15708f6 0x10e4347892707ee 0x1c2c3a287e900fe 0x237436789150896) (w 0x24c423482f31156 0x363c50246cf82ae 0x203c52e89a2930f 0x1fa4419831b00fe))) (q (q (w 0xa145cc8641161e 0x287449a49a38c56 0x23142db89871dde 0x266c455893302ae) (w 0x1ba44d182f30d46 0x21fc4948915125e 0x55c49888c511e6 0x2ef436782f31156)) (q (w 0x1b3e36781571262 0x173c49a85b7130d 0x55e0ab89310d9e 0x3bbc4c3c7790dd5) (w 0x55c4968933125e 0x22ac46286cf0b6e 0xfdc3db415785e6 0x2374346815685e7))))))) (q (q (q (q (q (q (w 0xd941b1818482af 0x121c1fb85368d9f 0x231c46188cf0f6f 0x217c3db8862918b) (w 0x171a3dbc85310ae 0x1eac3a549a38e3a 0x11343984a058e32 0x2afc54a4b99889e)) (q (w 0x26264c4870a977f 0xb645334bc3875e 0x4cc109801f049a 0x64c09a8375014e) (w 0x84e32787768267 0x10ca16ccf0311d1 0x111a533cb470a1e 0xb941864bc7877a))) (q (q (w 0x7c44a78daf1dce 0x12e44984bcb84b2 0x13dc28087790f46 0x25a43e7881b0dd6) (w 0xc3419983130662 0x259c4a78daf1dce 0x39d459b8e668973 0x8dc1aa82af0602)) (q (w 0x259c4b0857d0972 0x7f44ad81f10d1a 0x309c49844b99796 0xda456c8559074e) (w 0x5740b087509797 0x9fc1428640979b 0x12e45e68237107e 0x2f2c4b04bd783f6)))) (q (q (q (w 0x24fc346855112ce 0x2f2e0a2895b02e6 0x1a344b48db71ab1 0x2b0441f83130666) (w 0x1d440b8893f0aa2 0x242c5eb8ee71796 0x20fc0f881fd03b6 0x12e60fd84b9179a)) (q (w 0x253c7084bcb861e 0x12e45e582b9179b 0xcc419a8ee69797 0x12e45e58310866b) (w 0x4ce09983708973 0x11c36486bb0e32 0x171438586c70e3e 0x253444a890910c2))) (q (q (w 0x398c49885010d93 0x25a46f182830b62 0xc1418980df1216 0xcd440d84b90606) (w 0xccc19b8ee6866b 0xc145e64335866a 0xcd619a81d30972 0x11545e5c71f10c1)) (q (w 0xa0c1838355028a 0x2f3625c83dd01be 0x1b3c4308ec31795 0x37c4a7890b1c6a) (w 0x1e225e5c3350972 0x3b9c1b1883f0aa2 0xc2c0f88bcb04ba 0x24fc5e683570692))))) (q (q (q (q (w 0xcd4346868f12ce 0xcac3644bcb92d2 0x1b2640d89310a02 0xc2c658810b023a) (w 0x8f4731896901be 0x2f2c25c83351216 0x4047a586c897af 0x37c5eb81fb0ea2)) (q (w 0x242c11e8e6312d2 0x1b265e584b9066a 0x2f0c3bc84f70d99 0x1b361d7857d0dd6) (w 0x36bc15c8d471bf1 0xf7401882370616 0x1b2419a84b9129e 0x1d342438f5487bb))) (q (q (w 0x35bc4ad864d0afa 0xf74658830b03fa 0x1b2419a84b91216 0xf764b0868d12ce) (w 0x2f2e08a811d0ea1 0x12e45e583dd1261 0x12e61758d6e87bb 0xf725e5cde307b9)) (q (w 0x12e47734bd785c2 0x1b2419a8bd704ba 0x8f45e68bcb03e2 0xf76474833587ba) (w 0x17da25cc5511079 0x3b3c42b46c996f2 0x23b25bcc87909c6 0x26144694bcb863a)))) (q (q (q (w 0x2cf659e86e8930b 0x326a138c28d04e1 0x17c44824bcd8542 0x19725ebc37d0702) (w 0x6b43fb465d896e 0x2b26564861c97bb 0x181a5f3c08d0879 0x25cc3d2460780f6)) (q (w 0x143c72681208f4b 0xe6c1f58ede97d3 0xae41618df90bca 0x2fae14e812687d7) (w 0x302e15c8f6b04fa 0x1a0c7518d3b1bcd 0x49c1f589f10a1e 0x291c60582b90586))) (q (q (w 0x27c6183823d0606 0x379c4428edb0d05 0x37c375875b0d1e 0x1cf40df83970606) (w 0x304e67c82c30582 0xb040df83971bcd 0x30965f486829833 0x306616083031832)) (q (w 0x3062613c34f0505 0x1b3442f4c139826 0x334431885510ba 0x11d623a893e9833) (w 0x247c48e8e771229 0x1a0a617c9171246 0x31066d984a9097a 0x30ba625c28d1555)))))) (q (q (q (q (q (w 0x306437587a3192a 0x186a60cc5850b6a 0x2caa627c8611a16 0x30641964b2b875e) (w 0x37c157868f184e 0xc0c019811d060e 0x304e1618c13022e 0x77a60cc469088d)) (q (w 0x18f42d28657091a 0x1a3c51e88570c72 0x266c4318859109e 0xcb437e86a314de) (w 0x49c122823b1816 0x228c2db85db10ba 0xc1c15c82af1bf2 0xc0c5238c130086))) (q (q (w 0x8f46054c278586 0x2fec292812098af 0x250401d893c8a4b 0x210401d883c98b7) (w 0x24ea632cc5b0296 0x29bc632883b0296 0x1a0c32686fd0e3e 0x228c61380df055e)) (q (w 0x1a3c18182c30572 0x2c865908be898cb 0x304c00482c118ca 0x2fa615c83030586) (w 0x11cc2e28af500e1 0x37c3418525073e 0x2bd652380150012 0x2bd47518f651bcd)))) (q (q (q (w 0xd446358be900ce 0x176c093823b065a 0xb041618c271bf2 0xc0c5238c570572) (w 0x67c033c3071826 0x22cc2b388ac95eb 0x22b645c88ab116a 0x22ce3f88bc30fd1)) (q (w 0x22d65e18a2b09bd 0x20ce419828b0c81 0x1e8c61788b3116a 0x2bac45686eb0eb6) (w 0x541d281a5080e 0xabc57a851909ee 0xb04620816b01be 0x2741838c570bb2))) (q (q (w 0x304c033811b0012 0xae44518a471bf2 0x18ea203c2c30606 0x1a3c20548b39456) (w 0x18c051805d08da 0x41c1f7816b1d72 0xae4093823b0012 0x13942438e0c80c7)) (q (w 0x41e1d78c5b0192 0x41e08388b312b9 0x2874499803b125d 0x1e8c3a28c2f020e) (w 0x1a3c375870b0eb6 0x15e454a8c170896 0x3a8c6f3839f00c6 0x176c20386830c9a))))) (q (q (q (q (w 0xb0c1578df91146 0x315c30980df0572 0x46c1838303148e 0x111a01dcc1300ce) (w 0x304c00480390aee 0x27434340638236 0x16dc30f8ec080cf 0x2a74212819f0d0e)) (q (w 0x19c22381a50896 0x2418186c70f26 0x22b4031803b00cf 0xc1c6098de30236) (w 0x18e15782c301be 0x27630f8641107d 0x46c01d80671825 0x378c196806309ee))) (q (q (w 0x272031c3071826 0x2a7422586c70f26 0x379c7518c170af2 0x16dc01d83030d06) (w 0x540cf81a500ee 0x16142d785931bc6 0x304c18380630586 0x19e5508e5280c7)) (q (w 0x24ec48e87f118c2 0x15f43f9407792ba 0x29344cd8e530b46 0x2763ed83af0eba) (w 0x27448b8567123d 0x1fdc033889e813b 0x1dc04e89231282 0x18ec2438c5a80cf)))) (q (q (q (w 0x1a0c3e38c5c813b 0x1dc72984f70f26 0x257448e87f11456 0x8944f8407792b6) (w 0x694183823d04f6 0x2cdc04e41079826 0x9ee16182af0c9a 0x9ec34184f700cd)) (q (w 0xae46fc85b700ee 0xc0c01d8063034a 0x19e15782c301be 0x19c4b086cd1241) (w 0xae46fc85b700ee 0xc0c01d8063034a 0x19e15782c301be 0x36d4729873f0b8d))) (q (q (w 0x248c4a089670fee 0x69403b806712c6 0xec0318df90b6e 0xb0c15c80df0606) (w 0x1f1445c4067855e 0x2a64212407792ce 0x2426a806684f7 0x304c08d80630b0a)) (q (w 0x22aa033c2c3060e 0x285421c807f020e 0xfdc72984530f26 0x24c448a89270fd2) (w 0x37e42db8067125e 0xae41618063034a 0x1a3c08d803b0606 0x304c11e8d3680c7)))))))) (q (q (q (q (q (q (w 0x41e26084aa80cf 0xcb2203c50f0d05 0x3b041b9456780ce 0x293438c861b0b8f) (w 0x2ea2366c6db0daa 0x1b3401b89211d2e 0x1cfe01b8a928d9b 0x1d764908ab51061)) (q (w 0x2ad411a882d0ded 0x92c2c685fb0c0a 0x26dc2e3861f089e 0x293438c875d011a) (w 0x1b3439f86db0daa 0x2b72366c04301be 0x1bde5a384ef0896 0x275c37b81ad0241))) (q (q (w 0x2a7406f80370db6 0x1b6e1468920806f 0x37e42db86cd006e 0x2459086831b66) (w 0xa346858ba8806f 0xdc430882106c2 0x12bc751803b0ace 0x18c59086831bce)) (q (w 0xb0415c8c130012 0x379c58983030586 0xb041618b210d06 0x304c00483030572) (w 0x1a0a01bc0630076 0x33322b3cc55020e 0x37b437e46cd8b0a 0x1bde431885d147a)))) (q (q (q (w 0x1b1c2e28793189d 0x10ac29285388e7f 0x14960048b208857 0x10ac292846b0af1) (w 0x10ae52380150012 0x313c03d8ebb0fe9 0x1e4c2158a9d0e7e 0x8942ef822b0d8e)) (q (w 0x304c06f82c107d6 0xae41818df90b6e 0xdc1618063065a 0x1faa115c03b00ce) (w 0x139403d87f7090e 0x1d7c3c989c7189e 0x2a7438586c70e7e 0x16d409083a7035a))) (q (q (w 0x161411586cd0d1e 0x2418380df0582 0x16dc01b803b1826 0xae418182c31bf2) (w 0xde0318067065a 0xe9201dc3610fa9 0x11dc235891b11e2 0x2184046847480c7)) (q (w 0x2182033c921107e 0x1c8c4d789b3031e 0x75472a82608457 0x10ae229843a87d7) (w 0x35ea1ecc3d914bd 0x153223ac3330cc2 0xccc15e86610aca 0xce42918686857b))))) (q (q (q (q (w 0x153657e890a8a4b 0x3b341f284c71399 0x138a263cd691af6 0x1a3c64a456581e2) (w 0x19861a5827e8bbf 0x334239fc7650d0d 0xe23aec0571452 0x3ac40c247c789d6)) (q (w 0x112420f84469157 0x22b61cc840e883f 0x271a459cb61186e 0xc3a45ac07b1e52) (w 0x5f402249b7806e 0x275404c80a901f2 0xc2a022c7b900fa 0x176c3154099936e))) (q (q (w 0x7dc19b809882fb 0x26de2ca8f2083ef 0x3d722ffc5070bfd 0x118c5e349c782d6) (w 0x18e238806293e3 0x1072238c39d180d 0x2c7a9441d8662 0x27b600589ec942b)) (q (w 0xfaa50ec2391919 0xa3c65243eb95fa 0x1e966b487a4947b 0x2af252fca7b15dd) (w 0xa3c5a04a7b94f6 0x2af676a8bfe9543 0x350a56ece2f1801 0xe6c7a64aeb851e)))) (q (q (q (w 0xf7e76a83de95df 0x28d20ecc1d915e5 0x162c5d94a35870e 0x22d60c488b495e7) (w 0x2de252cc37f14b1 0xdfc2414af5899a 0x2c867178c1a8907 0x10ca29cce2f0a71)) (q (w 0xcc3e34433851e 0x2bbe1d18aee8f8f 0x1d72451c1d31145 0x19ac3e4475d8012) (w 0x3a3c0238c308f93 0x2d06046832c966f 0x2bca5b0c31d1095 0xa141404b79850e))) (q (q (w 0x290e12d8a429753 0xb7236bc6d71369 0x1b5a4dace1900fa 0x27451546d78e3a) (w 0x2cba04ecb6f14de 0xcac4764a2b8636 0x86c0e64bb3900e 0x89464d41cd8406)) (q (w 0xb3c15b4bc79926 0x19c25f4c2ff05fa 0x2d844324bff8532 0x2f2e5e588bc9803) (w 0x301e468831d12d1 0x304e42e8dcf10c9 0x305e43082990fad 0x306e430808d1241)))))) (q (q (q (q (q (w 0x2faa613c103018d 0x1c243c04beb8542 0x28c0d3802e8e13 0x31062348df2986f) (w 0x315e53d850d0af1 0x248262dc13b0331 0x25cc4534c5d9dea 0x11c09944c5898a)) (q (w 0x5f6150817c914f 0x1ab2632c5b71cf1 0x8443508c79049e 0x2192634c37306e2) (w 0x46c635c7fd0656 0x31be189830d1b3a 0x111a63cc11b1bd5 0x326e1dd8c999502))) (q (q (w 0x218a652c31f035d 0x262c4cf4ca99bc2 0x308c06e8666995f 0x128e61c82c50946) (w 0x2184333ca890efd 0x214463f88210a92 0x305416e4c2390b6 0x11d42e783eb098a)) (q (w 0x214442d885f1846 0x173c2628c02982b 0x20841b08b5a898b 0x3054262886118fe) (w 0x21925adc85b10a2 0x208460ac3610f12 0x214463f8b5b1952 0x217a5adc54910b6)))) (q (q (q (w 0x31fc41085490cce 0x308e42d885110c2 0x2682387c4870e1d 0x30042ba8a5f0b6e) (w 0x308c262886514da 0x21445ad8de110c6 0x152460a4b5b90b6 0x216c4288c7f1042)) (q (w 0x2a2434f4c1590c6 0x20841b085490c9a 0x308e42d885118fe 0x214a61cc3391c99) (w 0x30d442a8b63088a 0x215c27b850f12e6 0x217442d88511562 0x2d6e60a886316b6))) (q (q (w 0x1ba43918a1f163d 0x30546118b5b143f 0x216c4288c7f1042 0x21e409684e496b7) (w 0x2a1c4b24c15890e 0x17f44b24c23919e 0x16f42dd889d1222 0x187c30e858b0b72)) (q (w 0x30d64578d268bfb 0x3722659c3f70871 0x1aec0224cb7875e 0x1a8c38584250d86) (w 0x14ce299818e808b 0x1f7a361c5231d99 0x3ec35d88c30f72 0x281265cc71f0e16))))) (q (q (q (w 0xc6c4084cbd8a02 0x330e0d587e09983 0x2e3a665c78d0be1 0x39dc4ad4cd188a6) (w 0x24c44b3893f12c2 0x249c65b893a99ab 0x168a493c943127a 0x1a2c028402b8056)) (q (w 0x335e19587fa996f 0x323266cc62f1809 0x10642f84cdf846e 0x8342d24ce18826) (w 0x109c1f2420d842e 0x3db447349cb9396 0x33b668288ce99cb 0x1732678cb250331))) (w 0x1bd411a4cf98f0e 0xdeb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,163424407602926079720237907974),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(21,59485062437019639940397353020015870024),(22,126455515504777),(23,109412682498185),(27,1121499123834839191),(28,1035947225669755014),(29,85771571142672),(34,1825632290076917269443280634109969),(40,1094496220117393614),(47,102265722585134),(48,102816082608283),(49,116562259484750),(51,72543592885122282973691951),(54,4888573282713417055802934101672075),(56,927828394320977935),(59,1090003062896869436),(71,1582191371073917348503010435743750),(73,1657386792460812336),(75,9187573055923462799541),(76,1121499123901980838),(77,1031424380426772503),(78,1032515141262577956735492481074),(79,8855378505021028368525),(83,86448526675474818955157523),(91,134702188167317),(100,12322888959833724805134),(101,981898531912073354),(102,43433863667734),(104,64383048328715367900954771),(108,4949432886693967323635782427803794),(109,4462655056206179551408873255616652),(110,1884387),(113,972895731106586825),(118,4169446096401324023825),(127,8928940288138948984946),(130,287),(131,1103514964244193426),(134,7932973744041330139274),(145,963870386419859607),(147,1026919683100868776),(151,12617969311018801094687),(152,1441238752646594590),(153,3568508561317665567577733999289327069268459530),(155,19948973322278186973741062),(163,123615100178952994481725446),(170,163418362162067680691423887366),(171,14362787926),(172,767595368392434672892147269682),(175,86322065752154),(178,522467590057222173),(186,981871590655615111),(187,463901001343385614),(188,16107921520),(190,1121528812326477993),(191,1089970077414260850),(192,102266662387880),(193,102264245985329),(194,8412526042313250930856),(198,1080961228623446157),(199,157232243359766),(200,157232243359758),(201,157232243326990),(202,57496048109911269118111202800784588822),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,111234457600773039487164461),(226,14905419600110310195234),(227,614090803558139176332473483398),(228,873793445264703622),(229,873797843311214726),(230,8892371075109162901638),(236,1026919682832433320),(239,2089335797133173826439968242941962),(242,56826413423925238221193362),(246,10846928735012546469894),(247,10847144912192706764806),(249,96768768680071),(251,1121499123834757255),(257,819750800968704134),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(262,1612345298024603689),(265,66528171884636),(268,132505983885488),(271,132506721951920),(275,11437526317883373985814),(277,130875075122038519351164950),(281,1342097980676988938),(282,1342130966025822218),(287,102266259734699),(288,95669055742090),(289,102266125508746),(297,1288077324264357913),(298,133055739748507),(300,12685009069),(304,1121528813870252205),(312,1360149213027319846),(317,131953073455164),(327,14497276099),(339,1085469776858718353),(346,1378131176279400466),(347,34456821063449881121734662),(349,968375087236817043),(350,9187573047676252905653),(355,9187564043226314096814),(356,1089971177462849682),(357,616567288431679147526644490420),(364,1080949679992332315),(366,810742502202261534),(368,102816149790859),(377,486447589735653418),(399,1121514516997619865),(406,1425454),(407,614054529363309102598229131288),(410,1080966727188471920),(414,9187505471138766872729),(415,9187523502580377649304),(417,136351858475160),(418,175925618925585),(435,12685099164),(436,517972787932479526),(439,9187577558973267247304),(443,44131105699797614385815567),(444,80273610948675),(454,13355951674954057736271),(456,13577348635934461648913),(468,4243233072146943696927),(474,12027664488512367419398),(475,12027736552154121953286),(476,827042477460455760500823244872),(481,2066283055127776673814),(485,1040455773166362759),(486,65894353330339971014918343),(487,1035941177416278150),(488,64685206127272410331078795),(492,297137347494756763937762803746),(494,131953677688944),(495,8560329705974331482318),(496,1441288232415461424),(498,1121528813870252208),(499,136905439715529),(501,1121529914053157037),(502,977373488317800582),(503,128103306305670),(505,127007620407462),(508,136903627784342),(510,1085497266461343889),(511,111230030769542853118722102),(512,12175328519691929477130),(515,136905573982392),(517,119860593524939),(518,130305953980587),(519,119860459298954),(523,1504253408134668358),(526,100617461899411),(527,13893214406),(530,491568),(532,8486344547104015343750),(533,12322933991431280402446),(537,69521647338553068435914952),(539,1504246261309063238),(540,1504246261309063182),(541,1504246261309030414),(542,1504245711217672206),(554,8855279415932480438384),(555,856720401538786439463030382670),(556,508965587939459119),(557,247613398288011824690650169360),(560,8043721782272227156106),(562,16174932169),(563,8412670175645416308881),(568,136905372541104),(569,9187564032778806075537),(570,9187573055923462529205),(572,127005875372207),(574,8486322008206566809616),(576,2028466291749516060052333485178886),(577,2332724718724998253256490438705158),(583,12470404365078758055954),(584,12470512451469814947858),(585,132506721845420),(593,1094492920844050579),(594,1089990970954121427),(595,981902380739747986),(596,1089988771796639890),(597,1089990970819895442),(598,1089990970954113170),(604,85769021268059),(605,102815008759955),(610,616567288468577162365918314690),(611,9187564043224166629552),(615,7600900817820719300686),(617,7158178969948368552070),(618,8523413693231168536710),(620,7583760431),(621,127008760971335),(622,1540279456911474758),(623,1540279456911474710),(624,120407194779787),(625,1540279456911376406),(626,1540278906820018198),(645,8412692696941886718105),(650,8855473083357954695207),(653,1558295504352436253),(655,995415378779332754),(656,1026940025743884441),(658,136904768413849),(664,1558296054712647754),(665,3394610782210705539094),(666,1558296054712582170),(667,1558295504352788506),(668,75264561576132710787383496),(670,75264524556531678234378434),(673,8929206034605582499975),(678,136904701403248),(681,8892393607397393727544),(682,837748700829966351),(684,50583642456090),(686,8412710713539151020189),(687,981871585487577118),(690,12617969311017995788313),(691,9187568539678109270162),(692,15369232408),(693,1117025762320228430),(694,73148535509389344387907741),(695,616566985868164852638689968280),(696,963870386419859479),(703,15975668591229508444182),(704,194621209362531),(705,136355885498580),(706,1982691),(728,532372856547274895651708911754),(729,127558851551271),(736,1089987672217706642),(738,2080555022),(739,1441283832623792176),(740,13282160193960348811304),(741,75264524556531677361733805),(742,13282196226605859799080),(744,16175128777),(751,113812742561930),(752,1117024664621465800),(753,1117024664621465768),(754,1080992019110232232),(755,1117020816129196200),(756,9150666051479267508390),(757,126034796857422979273547858),(766,7464540786559255076367749446238252),(767,119311441690744),(771,1771099121151404851217),(772,75264524642109967430238414),(773,277331515939561726010775109666),(775,16108069036),(776,15906611372),(780,7600743172038122463310),(800,393245),(801,134702658117778),(802,134704335896755),(804,66528171720760),(813,1630365194696343594),(814,13724918087124272259124),(816,103916399624367),(818,1103514964042612871),(819,62129588371485),(820,131952805019697),(824,544997683292143664),(836,9187577554574280925337),(849,424),(850,14351864145614343323654),(851,1035945575932575878),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,282280554021248159845097685010),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,102264782397495),(860,30790016974870),(861,3514655),(862,3547439),(863,599232500034115663481835536518),(864,73146875099735434166681735),(865,1121528813870055577),(867,413),(868,58830449360938),(869,3547417),(870,1089998117846769830),(871,68915745429563624255717533),(872,544999334170427496),(873,8892375604000108069040),(874,3383583),(875,8486484176278274039822),(877,1080977165501472815),(878,1121530462063755417),(879,43432789884945),(880,14499591230488700059682),(881,9187564043776405405867),(882,14794739135668052885538),(883,1044962120163614886),(884,432),(885,420),(886,3186983),(887,3285287),(888,3186987),(890,1819512526527094794),(891,8929260046458921828382),(892,3187043),(893,837770147750035591),(894,416),(896,136904567079064),(897,3186995),(900,2957639),(901,428),(902,3449143),(903,36574286205931623916429337),(905,3547447),(906,8929264587446643253417),(907,80273610948709),(910,335),(911,2080587798),(912,252227419736555537),(913,3547457),(914,14647165200672710262850),(915,2028448957264014187361744988487686),(916,596756620213934444997504524488),(917,3318087),(918,3318099),(919,12322888955985366491143),(920,15052993570294320398402),(921,711649014735487006),(923,1035908187906162790),(926,1089951383434608754),(927,9187523509178924023992),(928,62129588469840),(929,108203104088588605979287631),(930,3514703),(932,995415378376646794),(933,113650834045464184061886489),(934,63779392733266),(935,544999334170386520),(936,1080944184179867760),(938,702641815480746012),(939,1288059732078313497),(941,3449175),(942,7896138809287613046923),(943,3514711),(945,1630365194696540234),(946,1121521666105114818),(947,3514715),(948,3948013102772724670478),(949,1116972981198831736),(950,80273610948714),(951,1288077325875011610),(954,100952906816085069752877070),(955,7785513052),(956,3449191),(957,3416427),(958,544998782937727005),(959,1711429987989159965),(964,66528171753532),(965,1103514963975757970),(966,3481963),(967,1085494518957547718),(968,8120623152),(970,12322906976431257542726),(971,508965587066945553),(972,62129588273200),(973,396364600662482975),(974,517972787932512298),(975,26391433527334),(976,136346555850807),(977,3449203),(978,1085489020795371696),(980,463901001410535438),(982,3288653839),(983,15906472108),(984,114363102478407),(985,188022327369750),(987,856727655241278079823123824666),(988,1288072926217846801),(990,118761684885527),(991,118761684787223),(992,43432789852177),(993,66528037232687),(994,7583793199),(995,126458401448087),(996,8929305122037949988920),(997,544997684231733304),(998,9150670554527931424968),(999,9150675063618673508408),(1000,63779258589276),(1005,846820508149126327687409426454),(1006,10552375358860546007062),(1024,684627416971264024),(1042,8486466158589753491590),(1049,963856087936000017),(1059,13872496542763148877873),(1060,66527433523256),(1075,927843780974075926),(1076,986406528176349318),(1078,819735405792378934),(1080,102264380407942),(1083,188030850195478),(1084,12618090910408166268998),(1086,927821796849270862),(1088,963869287847886934),(1090,981864992377716826),(1092,21475827765),(1093,481935743771099215),(1095,3758481425),(1097,1094477526137757831),(1099,2454431560583041301546289728946210),(1101,797203662216323101),(1103,846824135369716858559388114966),(1104,544997684231667760),(1105,9187568552323835166893),(1107,29233222134314316329596796922178167352546933522447),(1108,50029859676174),(1109,8412539555311223431340),(1110,119860392173706),(1111,347),(1112,1121528813870399686),(1113,594281647272459256536895905930),(1114,614082942625356764696279244815),(1115,481935193209561117),(1117,133050638680088),(1122,856720401243530424248489656346),(1151,72846267115957694573904048),(1171,7261716725888061932480330596040783),(1206,1094495120471548102),(1207,95667176218673),(1208,196819561537603),(1209,1026942225639678146),(1210,13893189833),(1211,1612398074985767010),(1212,1666430276203339874),(1213,133053457252442),(1214,11812552750),(1215,2629919),(1216,792726998207307791),(1217,3449209),(1218,86447125146319662665621518),(1219,359),(1220,48384350666774),(1221,1121528813065019599),(1222,1085481872090595501),(1223,13872496542763753201752),(1224,7674737334260475486223),(1225,571996609764109550677930729494),(1226,109413756493959),(1227,1292580927314640918),(1228,2028448957264014187371642338213922),(1229,3481959),(1230,34760011924705551143452694),(1231,8412701704691165757634),(1232,66528238960696),(1233,3948067152569081397327),(1234,74962256293719262832951494),(1235,102266326794378),(1236,8486322025807343845510),(1237,136352528539703),(1238,136905573933240),(1239,3547423),(1240,11142297321521979711530),(1241,175929444204591),(1242,54408008319311277428695055),(1243,130304208887976),(1244,100617260548135),(1245,13893157009),(1246,118209782210714),(1247,1396182408629731366),(1248,120407194779795),(1249,132506722082992),(1250,10552375365460568563734),(1251,842260551895662620),(1252,891425033308082321392344514600),(1253,1121528813870227632),(1254,1085492868750647490),(1255,1044962122311065775),(1256,1121523864993988761),(1257,963850593868234838),(1258,1288072926217814033),(1259,3481935),(1260,118761685434451),(1261,8523382168583667310797),(1262,100953275899579284265820174),(1263,9187568552323835429075),(1264,127005875372078),(1265,98967590600810),(1266,1040449725382910154),(1267,3481903),(1268,1441278886633414716),(1269,1026937277300465858),(1270,8486488680436113793171),(1271,1121515066753458342),(1272,15503843529),(1273,3383607),(1274,133051578204188),(1275,11843201539279130247199),(1276,1089998117309702279),(1277,16242139250),(1278,16241279066),(1279,3383639),(1280,133050638680092),(1281,972895731307700371),(1282,15201202598604197003289),(1283,1040432131183337622),(1284,3416445),(1285,14315123807345938333762),(1286,711631969956159518),(1287,842260551895662682),(1288,102815008735371),(1289,14430003350),(1290,8486470650642897944723),(1291,3416411),(1292,27808651550416138681237526),(1293,2744607),(1294,132502896615563),(1295,136905573990429),(1296,1035945575462789254),(1297,972895730905047175),(1298,12483526717),(1299,616563056268892239941934317762),(1300,127005875364010),(1301,4026982425),(1302,1089990971021205705),(1303,10469851197),(1304,15503745190),(1305,111230362855973273595641904),(1306,75264524628593670587252920),(1307,13208413754460270542886),(1308,12322785372643577421855),(1309,1080978821413699752),(1310,972895730300936330),(1311,9187523502031762817175),(1312,133051376877629),(1313,74962293182675219765354664),(1314,8855486620552029077654),(1315,16711983288),(1316,842274297670262931),(1317,132505715417264),(1318,3481969),(1319,1089950282312196145),(1320,127007553347719),(1321,833263249520951440),(1322,8929061901823307538601),(1323,963857191877664907),(1324,2028471242300489109506482273075206),(1325,522467588581031965),(1326,1072086299601816100144589037582),(1327,132506722214096),(1328,500915584819737903047570367344312033050658),(1329,119310837670039),(1330,64986662715332832934453383),(1331,616563661211430903971785015490),(1332,2170465435547780508135207559380998),(1333,15975704609030874193934),(1334,1116979576859156510),(1335,3416435),(1336,3088755),(1337,21475229725),(1338,17044175241230),(1339,114363102060679),(1340,1666398390298755122),(1341,9150670557827942711496),(1342,136349642858551),(1343,10551929466763845296145),(1344,8892357580805304344770),(1345,10671570967),(1346,13208332681418425950255),(1347,175929981067312),(1348,381),(1349,11745444009),(1350,132505044328583),(1351,118208171557011),(1352,15975272211790069809183),(1353,131955220652110),(1354,132505916866767),(1355,321),(1356,131953073455153),(1357,8929151935878408052766),(1358,131951059410991),(1359,1711429987989159996),(1360,8486475169637500305608),(1361,981903479982907530),(1362,72845455022299456697745433),(1363,118211393167510),(1364,8412683685344585539734),(1365,1657386792460615728),(1366,8486326530506415587462),(1367,127008023109834),(1368,1026942225773822146),(1369,118211594215559),(1370,175929444130845),(1371,1085485721589465289),(1372,13893181638),(1373,1080963428250878096),(1374,8560329705974532849870),(1375,1026940026482163906),(1376,58639802162356030840946826),(1377,1080961228892078239),(1378,118208171556999),(1379,963870386486960267),(1380,34156139261164601313984526),(1381,1040455772025577647),(1382,842269348727087254),(1383,931005871872727186976910737464),(1384,13872496542212252172313),(1385,1121528813870244013),(1386,136903694680169),(1387,136903694032953),(1388,517964540790104090),(1389,9187505489833484738763),(1390,1121529363693281496),(1391,11806997188738197946415),(1392,132505044336838),(1393,12765664862997775466522),(1394,7932924197847889428614),(1395,1695939),(1396,1116958686003912803),(1397,8597218685024632193230),(1398,1360182748199043086),(1399,9187573055373639868629),(1400,1121529363693240532),(1401,277330306866150144393750085666),(1402,846816880043695580120248672326),(1403,981899081869263019),(1404,8486466158038588162219),(1405,96768433111086),(1406,136905372786883),(1407,14497112150),(1408,114363101438023),(1409,599232500292505204447992463560),(1410,968374537145409671),(1411,8560329705974331457736),(1412,75264155684704447117074579),(1413,75264524642109967228846280),(1414,107212048482320),(1415,458800),(1416,1515568),(1417,1080982672120594589),(1418,136905573990569),(1419,1288055334031802385),(1420,6715263390866586460175),(1421,1515697),(1422,74961518347386323484606623),(1423,21475295261),(1424,75264561576132710451806408),(1425,1040449725517127830),(1426,114363102093451),(1427,34759975017706601956188174),(1428,1085494518957400233),(1429,103367400792108542871592982),(1430,10552519497145680912406),(1431,491576),(1432,7896026206101178564742),(1433,981898531912073351),(1434,616566985941915795188102840487),(1435,389297983337239242732536253736215359143942),(1436,113259429085208),(1437,16174932170),(1438,30239925518358),(1439,136904768421977),(1440,95662813470735),(1441,118203473354823),(1442,75264635363109006095343816),(1443,136903963369680),(1444,8486331036855090659496),(1445,10551947485560401289245),(1446,15906570445),(1447,1932092074401251350),(1448,13208413754460270772294),(1449,9187505489833484746959),(1450,1121523315976634537),(1451,63779258589244),(1452,1121523315976364201),(1453,1089992619281596446),(1454,1040455772629491847),(1455,1121530463808970968),(1456,819742001720664094),(1457,4243215057748501389391),(1458,2914918868503522131982),(1459,8929264583050610270409),(1460,235847324745742),(1461,43433863667738),(1462,7302553858654636807934968194465862),(1463,63779392602162),(1464,1121530461929537689),(1465,11437373169657520209951),(1466,136904768463029),(1467,4462635249165255837419295248351370),(1468,277330306866150144393750110242),(1469,1666466560019808338),(1470,132505111232621),(1471,1040450275608510671),(1472,1121528814205984976),(1473,60149858988980046828762202321497456680),(1474,12765628834200219279389),(1475,175925551824921),(1476,69823436044572409723961478),(1477,132506722107596),(1478,1044962122311327951),(1479,1657386792527724561),(1480,11437233557518913028111),(1481,1012721393541574235948121702410),(1482,1842027227269890082),(1483,70126220951324129169359015),(1484,123314603015258981840576578),(1485,16617114724944771795730637837180223498),(1486,8966158070098450620623),(1487,1089987120515678387),(1488,9187568546825404866761),(1489,963870386419802135),(1490,34458555273568342591717410),(1491,127558852821031),(1492,11745411121),(1493,153824247044126197521193770264095659122703),(1494,9187577554024525258919),(1495,8892393607397393498168),(1496,282280554353289553171869614098),(1497,136351925338169),(1498,1094475876803010707),(1499,127005338452103),(1500,1121529914053157077),(1501,8929061901822569136274),(1502,132506722107599),(1503,72846193337989148746285250),(1504,842273747109200022),(1505,463919145969901590),(1506,8929206035155875692742),(1507,1040455770481967273),(1508,1666456668710273139),(1509,136351925583929),(1510,1085494515534741673),(1511,132506990485703),(1512,1121515068766748853),(1513,127558852821063),(1514,168229104672791),(1515,24294293571),(1516,118207567044679),(1517,1630361895557636173),(1518,133051175550992),(1519,13318999609771288756258),(1520,14020070494803673833564),(1521,534855084556336815274632355976),(1522,127008761258150),(1523,12322780866295170981919),(1524,6287829247410280234767445055848454),(1525,8892357563211104788655),(1526,1441218408795725849),(1527,8929264565456209174663),(1528,118211460325511),(1529,21476352048),(1530,1040456872678252694),(1531,12618090908207934595091),(1532,34760565381070958293868591),(1533,9187505488733838868674),(1534,1121523315976560841),(1535,544997683292143633),(1536,1116992773749678110),(1537,75264561580636860640370904),(1538,1121529364297220297),(1539,1117024661197946937),(1540,30225064158939170161885194),(1541,596756014607177867081553363110),(1542,842273746773524627),(1543,1612416766616059942),(1544,108208048433055081739894822),(1545,931005871429635980159749652510),(1546,103367400738063147178860569),(1547,1080950781651591198),(1548,16174932166),(1549,8855364983772758269967),(1550,9187564044322335940742),(1551,1666395090622799925),(1552,8929206035155875651785),(1553,1441288232415084592),(1554,75264635110867839376048262),(1555,64987511238522682488291475),(1556,15052930516600733884422),(1557,15089945614031377539106),(1558,13208413748962376736809),(1559,916148777569752264777151397938),(1560,1288077325875011598),(1561,13356379571894910541866),(1562,481935743771074586),(1563,62871485216827957417484428),(1564,136905573720217),(1565,132506722107595),(1566,9187564043225576104141),(1567,75264524628591471295561922),(1568,132505044082827),(1569,1085495067505270953),(1570,127008023118031),(1571,118211460325577),(1572,1026942225236975816),(1573,1657386792460615727),(1574,9187564043226314367183),(1575,13577884589029197217822),(1576,13208332681419164295238),(1577,1040455772629557383),(1578,1089990971155439762),(1579,74962293209726507498004688),(1580,1040449725315375251),(1581,119307683184793),(1582,8855473096552094556231),(1583,1121530463137489065),(1584,12618090910408166268950),(1585,9187568539678377894089),(1586,1612416770911297606),(1587,544998782736498744),(1588,117279825469321911720181794),(1589,1116979579207491614),(1590,74962330121229603585056975),(1591,9150553435097082044446),(1592,262473513392650549699564290058),(1593,118210788794518),(1594,136351656902713),(1595,1026938926433222791),(1596,968374535332282392),(1597,14315123789751940145186),(1598,122407096840658888262115334),(1599,1026942224498704541),(1600,8412688189493700214941),(1601,14905419600110645796898),(1602,819754099772031030),(1603,100066027610166),(1604,1666398390298886226),(1605,132502896590993),(1606,132502896615594),(1607,981904030141407378),(1608,1035927981598785670),(1609,1044962122311000233),(1610,119860660584586),(1611,4464621029226359152665),(1612,8892357580805170053314),(1613,72846193315469501341966530),(1614,1288079523287638030),(1615,120410416398475),(1616,1121523865061097589),(1617,1103514961828012178),(1618,75263565195218960180805776),(1619,70428415458710187276583046),(1620,10604134430),(1621,1950085030084952078),(1622,1089950282781990928),(1623,616566985757452858600592048322),(1624,873796744135131270),(1625,12322906976431257542670),(1626,8486470663288824971398),(1627,133605495595214),(1628,7600878292671192621082),(1629,1040432681274695830),(1630,15201202598604196995097),(1631,873794544776331398),(1632,981868287690743863),(1633,12483534864),(1634,247724370334785558),(1635,8523413684433464967302),(1636,130306088231117),(1637,1914089222441812042),(1638,1040455773166624934),(1639,69823804979453883109982342),(1640,1657386792527716369),(1641,968382784086392978),(1642,916148777938741191646431281202),(1643,702645112874147868),(1644,1121528812863561843),(1645,14698086424),(1646,12214550582),(1647,132503701938349),(1648,1630361895557537869),(1649,125908511481958),(1650,126456320385123),(1651,1026940026482221263),(1652,114363102503051),(1653,29922832695026112912244742),(1654,1035927977571672118),(1655,128107534688406),(1656,936862532618076299),(1657,1693419988063158328),(1658,120406322266246),(1659,1878064273109434418),(1660,15053083657681976754216),(1661,963870386017198219),(1663,69822624248208381566926986),(1664,56826413423925238221193367),(1665,1121528813870399654),(1669,131951999426590),(1670,127005405601927),(1671,1026937277300359313),(1672,96768768532615),(1673,9187577558973266985127),(1674,75264561576132708304060583),(1675,12416573609),(1676,13577348635934797389872),(1677,13577348635934797389871),(1678,8892141388778314014750),(1679,12064621012759039246370),(1680,481935193277063182),(1681,8892357585203820658882),(1683,12765628834750780792858),(1684,68916852360328080130695362),(1686,131957033476281),(1687,1121523315976298665),(1688,13893189777),(1689,1116994972370542679),(1690,1117024664621293736),(1694,8080547694432385982598),(1698,1085482419764977679),(1699,15637799081),(1700,1026919682631098536),(1701,968376736504078470),(1702,119860660609162),(1703,136905372336297),(1706,7600878300365559554063),(1707,72846340947968885301567633),(1709,13208386729564038815782),(1710,128106460790951),(1712,9150670554525783654568),(1713,13208337187767973437478),(1714,11812593703),(1715,132502963716201),(1716,16175112368),(1717,599232500292500697545736077446),(1720,8486484176286797348998),(1722,96768768565387),(1723,1080981022718935184),(1725,1121530463808970936),(1726,58639691477383589835980938),(1727,7158160955549053804682),(1728,1121523862846480534),(1729,9150675058121249792105),(1730,1117019159009247337),(1732,1116991675178483832),(1734,107214665932886),(1737,13355924648408021327914),(1739,8043492070650799120522),(1742,968375087236792473),(1743,13651113095330339184727),(1744,8412710712440646025373),(1747,136355684065397),(1748,9150675030637351862389),(1749,124806650757288),(1750,74962256293718160435437736),(1751,8412557571359201657000),(1752,1026919682631073959),(1753,134706416476340),(1754,8929151952371149840465),(1755,1090003059340124272),(1757,1089990967061004381),(1758,30225396227355194209665034),(1760,7859263338288086687922),(1761,1116992770998689846),(1763,103367400738063698075312153),(1764,108203325485551235583762502),(1767,13872496542763753201720),(1771,68915671629080378624770198),(1772,68915671629080378624761991),(1773,133056410730662),(1774,842269899086995622),(1775,1044962119693820079),(1777,102816082608267),(1780,6936818046012461760659),(1784,1040432681274720431),(1785,114363102224523),(1786,8486430102296889712670),(1788,1121529363692978356),(1789,409871001766641678),(1790,87421375152144),(1791,121510733414607),(1792,927840490828922958),(1794,16308699160),(1795,8486430115490425069607),(1796,75264524642109965081100456),(1797,8486484121854260568154),(1799,963853886832238615),(1800,8412557572458780418214),(1802,963872585443115031),(1803,963870386016215063),(1804,810742502202146832),(1805,1035926881885814886),(1806,9150620988537844391975),(1808,11437373169657520111647),(1809,3367548648892260790728930442054176270729756678),(1810,175929444237359),(1811,175925887426585),(1812,1819518574713471015),(1814,136355885498585),(1815,16711983320),(1818,58639802162356030908260511),(1822,2434178864865948503441732438204450),(1824,6863017558368784269427),(1825,9150666051479267565734),(1826,1914089222441812010),(1827,100617126535303),(1830,136905573728409),(1831,132506990280849),(1833,1657386792259280913),(1835,14698537165),(1837,117570471175457090184601610),(1839,8412706208291061620930),(1840,10884029392041627942946),(1841,7158160953350030549130),(1842,891425031574052344718489354278),(1843,111834788989416825252872242),(1844,122406174417886809864421391),(1848,132506722099376),(1850,75264561576132708304052391),(1851,111829881547431942942285874),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1856,931042135182645058132356423741),(1857,8929061902373466005673),(1859,1116992773615460380),(1860,13651135613328006242354),(1861,15201558335144124416056),(1862,9150521906047507890285),(1863,222849155601896803509655912454),(1866,175925551767569),(1867,113260167282749),(1868,1825612478803387970104063732891663),(1869,1121528813870096557),(1870,9187527987483609186358),(1871,12765664862997775114269),(1872,73752481730198266766049433),(1875,819738704729284624),(1876,1121528812259319953),(1877,102816082665617),(1879,10551929466763308425241),(1881,100617059377297),(1883,564566551012904980684949651611),(1884,8892357563211104788625),(1886,1116992772810154000),(1888,131951865233469),(1889,8855419025868774957083),(1890,10552519497145680912398),(1894,1121528813870317752),(1895,8043744286519219970071),(1898,15571148995),(1900,1441283832623333423),(1904,1117005969499996217),(1905,9150404814659709632569),(1906,810742502202245148),(1907,1080962878159519856),(1908,539769061058762446553242501160),(1909,127008760193063),(1910,1026919682966642856),(1911,108203104088588605979025455),(1912,927843788423290895),(1913,981883686357368922),(1922,7674638263315078406280),(1923,8117553796212875042955),(1929,1040450275608486038),(1931,1026940026280861894),(1932,8523422702080295076047),(1934,981886983817388059),(1935,1035937327380496551),(1937,14020210105291201019928),(1938,102814538481688),(1939,1040455771018895529),(1942,119859250954333),(1943,8117553800061904306330),(1945,13577348635934730281008),(1946,100949475365900790123339790),(1948,7158178974346951868550),(1950,8486466127797655748697),(1951,114856882069391935814860860),(1952,9150670554526656102568),(1953,114855996481561209680584764),(1956,8892371100401084883138),(1957,968376736571383955),(1960,113813010128967),(1964,8929174493463661822102),(1965,932341339932147846),(1967,1035914235689615384),(1968,968376736504135827),(1969,9150427321111833264248),(1972,132503433502889),(1973,1085468127255675049),(1975,104579684166843116713918490),(1976,8117553796213210980506),(1977,109412029908202684592807978),(1978,132505044304017),(1979,132505043869767),(1980,120408268652682),(1981,73450656225275166661820566),(1982,8043618173089632895114),(1983,1080965627274166416),(1988,981898529428553863),(1989,100615985512583),(1994,16711983319),(2000,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364c02683b30e4d 0x33841e9848d090a 0x222c2be8d27087a 0x1e344eb83f71966) (w 0x33f638587670d46 0x341623584691539 0x25da683cdaf0621 0x1ec52e49778b6e)) (q (w 0x243443187f71a13 0x34261458d089a4b 0x24bc42f82531031 0x34de1b0883a9a57) (w 0x27e269cc64f0c71 0xfa422349f98d1a 0xfa62f283bf877e 0xfa423485d90e51))) (q (q (w 0x27e4114868f0cfa 0x179c4568b3a87d3 0x1a3c00483e90bc6 0x103a1f4c22913f2) (w 0x2422286290c1a 0x7dc45980988bc7 0xefc2f0460d8012 0x107c59a43bf8c1a)) (q (w 0x178604c81fb006a 0x240444689451a11 0x367c494460d8fe2 0x163c2c4893712a2) (w 0x179c11288fe8e53 0x27e41df85e11a9a 0xefe34783e90012 0xfa63f58e890ff1)))) (q (q (q (w 0x20d22f0c8330fd1 0x304a419cae30c82 0x2a7458748b394da 0x8dc7bf49298626) (w 0xcb40fd82830502 0x27437e49299252 0x25ac7998962813b 0x3054197493792ba)) (q (w 0xb54327835f1286 0x1d7c1788425013a 0x3724497432f8e16 0x24dc197892d126a) (w 0x266c18482af161e 0xe9c019820b0f26 0xa1415686c70d46 0xa0404c8237192a))) (q (q (w 0x240fd8283066a 0x24a44fc868f0d1a 0x3e2c0ad85e08417 0x23cc43f8d0910aa) (w 0x1ca4374832d0fd2 0x1a3c10586fd14de 0x39dc3f943098d1a 0x39dc42f432f8fe2)) (q (w 0x29722f0c85d10ae 0x39dc03d89051122 0x1faa197c60d065e 0xcbc44188f71a12) (w 0x1a5430e432f8bc2 0x20cc1f884450896 0x3e2c0ad81450f8a 0xcb4184809d065e))))) (q (q (q (q (w 0x1c2c3b386e91532 0x335439486c70f26 0x27e410586fd14de 0x210204ec68d0d1e) (w 0x34947c5815b156a 0xcb466a809d1132 0x1ca437487231532 0x27e410586fd14de)) (q (w 0xc2a04ec68f0d1a 0x274157830d0062 0x1ec430409d9252 0x11a404e420b8fea) (w 0xcbe211840e8613 0x2418484450c4a 0x27604e83bf0d1e 0xc3c18882291b5d))) (q (q (w 0x2a6458742298b26 0xefe235809c8613 0x257c4ad8bed102d 0xcac64b8ace8bc3) (w 0x1c8c2f086c70f56 0x371c432460d8dd2 0x24d44b58943103e 0x1064328845a90ff)) (q (w 0x228468d898f075a 0x207440d8879051a 0x1834408880f1012 0x1c2c3af809110fe) (w 0x1ca436387ab0f26 0x2740d286fd14de 0x1a3c37487230bc2 0x106422d460d885e)))) (q (q (q (w 0x13e414688a11a36 0x203c404881b09fa 0x14041958ade8833 0x168431e44198832) (w 0x11c0a88e23000e 0x297416a8327182a 0xa343e289b304a6 0x207c4b48865090e)) (q (w 0x24444b58943113a 0x17843068419126a 0x1aec048801d05e2 0x1af4391870b0ebe) (w 0x1ca436387930dd2 0x1a3c21786fd14de 0x1a34196809d034a 0x2a341978a7a803b))) (q (q (w 0x7434780091676 0x7604e81ad077e 0x7600e83bf14a1 0x2bdc53b83a11a0d) (w 0x7ec759828308d6 0x7404e868f1d56 0x69c05b8682803b 0x147478b40918286)) (q (w 0xc3404e803d0122 0x7419c89950216 0xf600e8339148e 0x2462368eb90bc5) (w 0x2d246ec82b91cea 0x27434788930132 0x335205bc01d03ee 0x1ba439182af1366)))))) (q (q (q (q (q (w 0xcb416186fd14de 0xc4c04e868f0122 0x7dc05b8333001a 0xa942f14091803a) (w 0x45c188432f88da 0x3940ed822b077f 0x1e1c15a8e65015e 0x15f463d86b50e06)) (q (w 0xbc466a896105a2 0x1a8c4cd86e9165e 0x1bf453787290512 0x2254498896712b6) (w 0xa3440d8b0f051a 0x244197868d161e 0xc4c199800d048a 0x7dc335868f016e))) (q (q (w 0x27400e803d065a 0x2463468584801b 0x371a006c9f90019 0x694717885b09ee) (w 0x1a340bf870b0ebe 0x7544958939102a 0x274347800d03ae 0x3601e801d03ee)) (q (w 0x7ec1408b1b0131 0x1ba2006c01d001a 0x14ac26f401d9a12 0x2763af84de807b) (w 0x2de629868b0b09 0x24072c3c91929 0x42c18640b7816e 0xce472686430672)))) (q (q (q (w 0x2c360417f8016 0x3c740d587dc8457 0xcbe385871f0d76 0x213220cc0090df5) (w 0xcb40bf8e15065e 0x143c511417f8832 0x5fc7be8f8a88b7 0x5fe22d800b0012)) (q (w 0x13e61428e471531 0x2c3c1898a4716a5 0x116c006817f0af2 0x2c3c18982ca89fb) (w 0xe941b7865f0cc6 0xb2e22e84630eca 0xdca28ecbf3148d 0xb2c27e855b144a))) (q (q (w 0x3c37487230a3a 0x116c00680b702fe 0x346ff817e816f 0x395c3b242cb88b6) (w 0x3c165857911c6 0xb2e22d800d02fe 0x2dc165846b09f1 0x395c2ab853c816f)) (q (w 0xb2e234898b152a 0x116c006817f016e 0x2421440b7801e 0x10a678f84f282ff) (w 0x367415c8beb05c1 0x116e08783831582 0xe8c01f81a917c5 0x8f4645845b073a))))) (q (q (q (q (w 0x7c40fd83831582 0x43c279810f061e 0x13c426185c0807f 0x3d2c01f802d0286) (w 0x3674161810f061e 0x1946f9805c805b 0x11201fcb25080a 0x73c55d40458532)) (q (w 0x50e0878cba80cb 0x3a2a161c1ff1c85 0x116e3b089ff0e46 0x210c32787d11079) (w 0x16dc6ef883a89f3 0x1a6441486d11d02 0x209c21287911056 0x20843ea8d090532))) (q (q (w 0x208c41b81a3035a 0x1eac3c986e9105a 0x210c32784f90d8e 0x10541dc883089fb) (w 0x1f5439c873108d6 0xf845ff88891856 0x20b4411883705e2 0x140c38587450e32)) (q (w 0x1b1c3d58dcf0a0a 0x14042bc844b0c9e 0x13dc27c85490ff6 0x210c27e8cd70c92) (w 0x209c2c289ce8773 0x16dc1dc88291db2 0x335c6e786751076 0x1b1c38c87ab09fa)))) (q (q (q (w 0x210c327862f0c26 0x335c56887fa8773 0x13e62258b46882b 0x340a27ec2990fe5) (w 0x31da281cdb11b56 0x14766668ccf0062 0x14229ec41f0749 0x25cc5ce45a1988a)) (q (w 0x170602885a11502 0x17862ed8c430d0d 0x14f2071c0e31541 0x125c29ec3c519c6) (w 0x2f045dd45e396fe 0x376c26a800b0066 0x2b345f7460d8b0a 0x7f456584d50066))) (q (q (w 0x1ad6531833e8c87 0x32d2360c1a50fc1 0x364c44846d18186 0x9fa37dc1b50372) (w 0x36ec61a47d19486 0xc745d247d59282 0x273c2d788d303b6 0xa342db8d831172)) (q (w 0x254444c87990e82 0x28023eec96b0b0a 0x36d43858767170a 0x10bc54d8967085e) (w 0x6ac52748238c26 0x3ac22d803c904f 0x25ac499832b154a 0xf643183e5188a))))))) (q (q (q (q (q (q (w 0x1b1c5a38a0512d5 0x13dc525803d11fe 0x14a42a48469152a 0x248c03e8d20807b) (w 0xf61428863007a 0xf40a984510e4d 0x1a3c4a0854f0a96 0x1ee405480e711d6)) (q (w 0x6ac43187f70f82 0x25444868899033e 0x2f0a01ec70b0d76 0x13dc499895d01d6) (w 0x11ec2bc8b4707ca 0x114640e8863035e 0xa2c45c8e3511d5 0x234c22881a50fee))) (q (q (w 0xc4c195831b12d6 0x152401e8841163e 0x1c8c1428967121e 0x18a201ec81d0dd2) (w 0x17e4326896b135a 0x1a8434f83130656 0x1bf401e8b2f1412 0x21041b0881d050a)) (q (w 0x1fdc14c8967033e 0x1e346194451834a 0xc9c587445b8d46 0x67c52047278512) (w 0x6943fb828b084a 0xd6459748379172 0x5243528c7b0646 0x38407381ab1082)))) (q (q (q (w 0x2340668a5d0322 0x218c68487f7135e 0x22644868951106e 0x21fe45c881d0dd2) (w 0xc3c04c80df065d 0x18ac2388c1d195e 0x234c142896b016e 0x1dc21283130656)) (q (w 0x243c4a983711c4e 0x21fc491846b0e46 0x20dc4318d090fee 0x1ba444c890d12a2) (w 0x290203bc8b9103a 0x34243fb80770356 0x2264374883710c6 0x1de45c8951121a))) (q (q (w 0x1dc45c828b17b9 0x6b40d18d24865f 0x1dc45c89511132 0x14da03bc6e9065e) (w 0x1d9c0a8871f015a 0xd5c1b9432f8e16 0xa140188cb106aa 0x1c640a2827f0506)) (q (w 0x1dc48786c70e3e 0xa84140483781be 0xe9c64a487f83ea 0x224e13c84929107) (w 0x5140b5871f10c5 0xb8403b48a181be 0xc1c17f88d29173 0x24a60ed80df055e))))) (q (q (q (q (w 0xd544c7c3570849 0x22e414282831252 0x1dc11e86e90e26 0x28ac46948a19142) (w 0x218c07f8111103a 0x16ac61d40ff906e 0xd5c07f4111888a 0x2ec4878cb106aa)) (q (w 0x149a07fc8a10e7a 0x4ec3e384eb0b9e 0x30ec1cf84211cbe 0x35342348445081e) (w 0x1fdc2258b8e906f 0x17d41f88d31088a 0x325441b89670bf6 0x22844b1890f12a6))) (q (q (w 0x1e4c34780ff045a 0x20de351878d0d8e 0x282c3b883ab0b01 0x1cc03c86a50d62) (w 0x32cc3ca87f7095e 0x2264225847b139a 0x243c4a98951121a 0xd844fa886280e7)) (q (w 0xa8c3fb842513aa 0x259c0398629050a 0xbcc2fc85fb0c02 0x1dc41b89231b26) (w 0x1cf4052896301be 0x250407f822d1142 0x1c2c3a286bb0d1e 0x2072039c6a30f1a)))) (q (q (q (w 0x234c18d80798352 0x42c40e40ff8132 0xeae18e832b11a6 0x21041d580ff12d5) (w 0x109458783610626 0xc403b8d11050a 0x5143ea407380e6 0x1f44318199033e)) (q (w 0x234a07fc9411966 0x54c4bd43ab88f2 0x111a257c90d056e 0xa141b941118222) (w 0x68c22883728ee3 0x248c4b186e90e46 0x159628085648fab 0x65624480f50329))) (q (q (w 0x1d414081db17d1 0x1dc48685c5008e 0x10ea244c6eb0e1a 0x173c1ef44d789ae) (w 0xb7c503483784c2 0x112402d8c949143 0x2d5c16b8b2e9173 0x1b8a494cc2b172a)) (q (w 0x7f460646e38b9e 0xa046ae844692f7 0x20724fac62b135b 0xc7419588d30286) (w 0x3b320a1c31300ee 0xc4c0a1896b0a1e 0x27e61428933161e 0xd7c0a1844f14c1)))))) (q (q (q (q (q (w 0x1e642fd879306b6 0x258c3638425161e 0xa1449185991132 0x2fd449989f912ce) (w 0x24cc4a988eb00e6 0x212419083aa8287 0x20744e1896b0b6e 0x13dc2888abf0a1e)) (q (w 0x24cc0a1890f12a6 0x1cc07f432180ee 0x1a8c4eb89630d22 0x112c23d87f713f6) (w 0xc8454a85791246 0xc8603988ea81ff 0x2d9c1d284bf09e2 0x3fc7a482190f4a))) (q (q (w 0x50c499890f12a6 0x2a7c2b68a4081ff 0x15244b186fd1412 0x259c499890f12a6) (w 0x222c491414381fe 0x13c4789896308fe 0x250449988eb00e6 0x2aaa10cc9fb1b76)) (q (w 0x1e965a3844b104e 0x31b43ee81ab1b69 0x16143518a4d0f4a 0x50c07f89671266) (w 0x248a0a1c9630432 0x258c63687dd1046 0x143c07f89670b0a 0x1a3c4a089330286)))) (q (q (q (w 0x39c41ef40ff91d6 0x26b20a1c5cf07ca 0xb84234873d12f6 0x23ac0398e711a1a) (w 0x2e443c8421980ee 0x234c4c280fb063a 0x1c4c4d7818901fe 0x183413e473d8dd2)) (q (w 0x25ac10c873d03fa 0x3fc26680770286 0x377411442198b0a 0x22ea13ec1fd139e) (w 0x1fdc0ed8ba50636 0x3ec3b784890502 0x1ba44d7827d11a6 0x23ac039821912ce))) (q (q (w 0x3fc03b89511132 0x68c40e42198b0a 0x9f2244c31b04fb 0x1ba438982fd01e2) (w 0x218c24480ff03b6 0xeac03b82810432 0xc8465d40ff80ee 0xa14587831300ee)) (q (w 0x6a4520421981fe 0x234c13ec31b103a 0xa142128b0f0432 0x31fc52040ff81fe) (w 0x2c3a10cc90f12a6 0x2f0a13ec42504fa 0x9f2190c92301e2 0x259c13ec7f70532))))) (q (q (q (q (w 0xd6404484ae8757 0x389c2e286b911d6 0x207407487570636 0x6b443188411246) (w 0x1c640d281ab08d6 0xd6637489af0d8e 0xbf43d68cb313f9 0x1d14374871312c6)) (q (w 0x122658789230e16 0x1224074845110c5 0x258c40e831b161e 0x32744fe44899246) (w 0x68c420886300fa 0x11a449184890352 0x26bc1ac87f70756 0x267a1acc44b0dd2))) (q (q (w 0x327449989410a22 0x1f0403e81af01f6 0x1fdc48789530312 0x114458743ab9082) (w 0x258c0d1881d0636 0xeac074807888a3 0x218a03cc7f70f82 0x26bc1ac807908a2)) (q (w 0x1dc45be40798dd2 0x152410c83ab8d42 0x25ac291881c8433 0x114658787910636) (w 0x6b403c84451245 0x9fc11685f507e2 0x17e4351878d12c6 0x15e422882850c52)))) (q (q (q (w 0x1b1c38c87bb0432 0xc8203cc35900ee 0x25ac2878933088a 0xfc403c881d140a) (w 0x9fc2fc822d0bea 0x13dc22882850c52 0x1eec3c682190af2 0x257436386a30e32)) (q (w 0x1dc1ac896301fe 0x1524333884080f3 0x243c4a985791902 0x1e44b3835912c6) (w 0x64c18d88a68643 0x218c40e80e90eae 0xa643fb81a5035a 0x114438c86c5135e))) (q (q (w 0xc8427b86c70dd2 0x259c4a8890d1132 0x2c7c500407980f2 0x1c640d6881d0636) (w 0x358213ec27d0d8e 0x25ac3c882850fa2 0x27345c585d90bba 0x243c4a9827d12ce)) (q (w 0xe6c1cc80ff00ee 0x281440e407980f2 0x243c4a984f70a42 0xcac45d87f684fb) (w 0x25ac49b87c90532 0x259c363879309ee 0x19745ab432181fe 0x24a41b687a7153e)))))))) (q (q (q (q (q (q (q (w 0x1b1c3dd89511132 0x1cc6c08df886b3 0xd6430d88eb0b6e 0x1e4c1898323064e) (w 0x17ec03c88d30d8e 0x209c42043598cd6 0xd641ba8451963e 0x258c1908523103a)) (q (w 0xc864b386c70e32 0x172c039867d1bad 0x2c3c14288eb0c56 0x1e4469890f12a6) (w 0xd6628c807702fa 0x1a84222803d1245 0xdb431485f90846 0xd642918613050a))) (q (q (w 0x1d944b186c70f76 0xf6190890f12a6 0x58403482b901b5 0x2b04420830d0022) (w 0x23ac1ab836100e6 0xd64189803d084a 0x254c3b285190a46 0x1e44698077121e)) (q (w 0x1a3c79f403d8642 0x17e442088eb06c2 0xe6440e8a7b0352 0x3fc3dd827d140a) (w 0xf44b5832109ee 0xf62bb85730d8e 0x3ac21d87bf1265 0x207443189d500fa)))) (q (q (q (w 0x26bc01e81a9033e 0x112c38587450dd2 0x11ec3fb84691246 0x1a3c4ca8d6a80d3) (w 0x218a06dcf4b09e6 0x24cc064807d0faa 0x2c7c1b0831301b6 0x3fc4ae80691082)) (q (w 0x1d143638719007a 0x112c03c88d30e16 0x11ec3fb84691246 0x2e2a034c8eb00e6) (w 0xe64475807319de 0x1b1c3dd87190432 0x9f601e80690af2 0x1b1c3dd87190755))) (q (q (w 0xf403485790a92 0x25ac2ec8adc8643 0x21040d4881d197a 0x9f4499832106c2) (w 0x1eec03485790432 0x1a601e86c70e32 0x258c49b85fb1465 0x1e4c01e8b0f0626)) (q (w 0x3fc03489670d8e 0x2b041898450807b 0x1b1c38c8077121e 0x1e4469806912ce) (w 0xa1403b82e100e6 0x63a01ec8eb007a 0x1ec45a84069966e 0x20344f586a31336))))) (q (q (q (q (w 0x207c28388151016 0x92444b40738a1e 0x19cc34e85f305aa 0x12cc3d587bb0f1a) (w 0x84c3a686c70d46 0x29ec2fc864f0c92 0x207c20888090ffe 0x2bea03bc8170afa)) (q (w 0xf4c2fe828504d2 0x17c4116824b03b6 0xac36485a516a2 0xfc43c9899b0f1a) (w 0x1b1c35186530ca2 0x206c2dc874f00e6 0x381401e857d00ee 0x13dc2668813102e))) (q (q (w 0x1044287881f0a1a 0x202c40689eb157e 0x3c6440c8507102a 0xae40a880d0a0e) (w 0x2f9c03f8dfd0ff9 0xcb44e78c7480e7 0x16b41d38dfb00e6 0x1eac4eb86730b6e)) (q (w 0x19241fb86c70d46 0xf42c288110c9e 0x207c27b868d0d1e 0x1ce01588190a1e) (w 0x201a03bc68b0079 0x193c5ab407380e6 0x1cc46158d1880f3 0x113c3c982d70cb2)))) (q (q (q (w 0x1d0436388490e9e 0x204c40487ff0bf6 0x202c55f841109ee 0x16e40158819102a) (w 0x1cc40b850f103e 0xfdc66540ff9036 0x204435185f90afa 0x1a343478a7b007a)) (q (w 0xac2868819102e 0x141c07f89cd00e6 0x143c40388151016 0x1ce346803c8057) (w 0x2f1207fc81f0c9e 0x156c2b08bcf0d1a 0x17e41b087fb18fe 0x20542a4869b0d3e))) (q (q (w 0x3a3a10cc02b1016 0x10e465980a907f6 0x1ff403e87b90f82 0x20243ff817b033e) (w 0x1a8c4eb86e9135e 0x31e434680da84fb 0x2c7c0c4831318ea 0x1cbc13e87fb035e)) (q (w 0x2034225847b0fa6 0x275c10c8a950af2 0x1b1c35187230f76 0x206407f802b0dd2) (w 0x125c07140db902e 0x3fe54a85791a46 0x201a10cc2851ce1 0x14b421c40db81b6)))))) (q (q (q (q (q (w 0x67c3fe807d0f72 0x206213ec5510ff6 0x26bc4eb827d1116 0x11fc40886e90d46) (w 0x11ec07184950fa6 0x20545a38d230896 0x203406d802b1016 0x10cc65b8c0484fb)) (q (w 0x36c015881504fa 0x20541cd8c9a84fb 0x132450f42d79016 0x1fec513802b152a) (w 0x2a5423482d718fe 0x202c40a80db04fa 0x11a462240db8056 0xb5e4b685c084fb))) (q (q (w 0x12fc16b8f491789 0x84a16bc57909de 0x207c44d86290bf2 0x20442d0803d1806) (w 0xf0463f8ab10ff6 0x20542bc854905ae 0xb5e405802b01b6 0xc862a883610f11)) (q (w 0x20621acc03d103e 0x67c3fe807d1a42 0x9f440683590ff6 0x11ec3e9844b01b6) (w 0x1c743ca435985ae 0x13bc1d388190757 0x9f4406835913be 0xb5c225802b01b6)))) (q (q (q (w 0xd6466d881086b3 0x1a2c1d5881086b3 0x13bc1d3880d1032 0x112c4e68359092e) (w 0x205406d827d05ae 0x2b0206dc02b1016 0x1f4c14c880b1622 0x284406d881b034a)) (q (w 0xf8216bc8050236 0x112c2db857915ba 0xd662fd87990c36 0x1e4c1ac82991bf9) (w 0x206437486c70e46 0x36c40d802b0d1a 0x190216bc2d705e2 0x1fec06d881b051a))) (q (q (w 0xb5e16b8803033e 0xa643e94359900e 0x1bf45048f228783 0xf4e2a480db1036) (w 0x2064219c57d0719 0x205c40686fd0ef6 0x381401e856d1842 0x1fec2ad8c7f1022)) (q (w 0x202c40a83d306c2 0xf4e06d881b0056 0x114614c87991031 0x1fec40c88b71e49) (w 0x1f4c23581ab101a 0x201c1ac87fd08a2 0x15e422580db1036 0x2752015c3d30056))))) (q (q (q (q (w 0x230a1acc07d13ba 0x24921e9c7df00fa 0x10ea228c7f900fa 0x14044a1443b8e8e) (w 0x138c27284871022 0x12be074802a8913 0x201a264c64509e1 0x2b8447844e381d2)) (q (w 0x3262286c383070a 0x14b62f3839b07c6 0x2a822b0cb970b5d 0xe1c1c985738a1e) (w 0x177607d81568b43 0x55a257c4af1c1d 0x179e27b850f18c2 0x11222fec07d1e69))) (q (q (w 0x31641e2876b00b2 0x242a28c948c8b 0x1daa328c3c70892 0x194e7b08283047a) (w 0x19661d3836912c9 0x112232ec0c309ea 0x19743b580590cb2 0x1a3401e865303b6)) (q (w 0x3534510864512be 0x440058c91192a 0x5c62cc81710176 0x2354329c0fb0e3d) (w 0x257c62c8a07126a 0x3040b3886502e2 0x1aba060c1450176 0xc5424380b306ba)))) (q (q (q (w 0xbfc27283730632 0x1b54386875b0e32 0x3ec3b783c30db2 0x112446a81db074e) (w 0x24d44a188430506 0x5cc0b080590eba 0x3d8c3b5864510ca 0x51444e8955176e)) (q (w 0x21920b8c27f050a 0x51464a816f0ca6 0xa14212435d91aa 0x19161ab827f0787) (w 0x36f42fb83f10891 0xda42be83a7041a 0x37a43b5804312ca 0xc4c16a899b0f1a))) (q (q (w 0x257c58784250d46 0x28a414281db03f6 0x99c4aa827f0506 0x1966322868d007a) (w 0x235414181db1679 0x19141aa82af0cb2 0x19767c482828c8b 0xd4004865906b9)) (q (w 0x32443228651126a 0x1914060865902e2 0x37a464841718506 0x28821aec5990016) (w 0x32546a68d890576 0x16641ae82591922 0x1a3c008800b1516 0x24d407d817086bb))))))) (q (q (q (q (q (q (w 0x1a3c64a83c50c8b 0x441a48df111aa 0x19121a4c35d12be 0x235465880c51646) (w 0x257c1a48de906aa 0x44005891306ba 0xafc1a043498182 0x9646c443418582)) (q (w 0xd241a0835505ca 0x5c2172c0c11516 0xb94432819901be 0x19743b540c18182) (w 0xfc43b1896885cb 0x1e34224844708d2 0x15f41b486a3074e 0x188c69a434192be))) (q (q (w 0x21921a4c5ad088e 0x5c406f80fb1422 0xf1449a81fd11aa 0x2a2c2c2827f0692) (w 0xb9414181db0682 0x1a3401e89650182 0x34844a140c18d1e 0x6ac421417192ca)) (q (w 0x222c349874c85cb 0xfdc351878d0be2 0x1c9462883aa8683 0x8cc09b86f30766) (w 0x1bac3bc83f70d92 0x15242258c568467 0x1340248d2702e2 0x121c24289350466)))) (q (q (q (w 0x18043018341091a 0x10cc2f889690bf2 0x1a8c36487670f1a 0x15f44a183f70e16) (w 0x1a3401e89650d1e 0x99c4aa891112be 0x10f21aec0c1124a 0x114c746464587ee)) (q (w 0x250c0b882f30896 0x305c587417192ca 0x38b417746519802 0x25c28146598282) (w 0x198c726409784c2 0x121c0b2465d8676 0x19f66c289608ccf 0x121c345c64f0e99))) (q (q (w 0x153c30287768d1b 0x6560a881948c0b 0x1a4e204855d1e0d 0x381a1bbc37710f9) (w 0x23c2357c47d00fe 0xf2362c851011a 0x192c01e449f893e 0x160e31785828c97)) (q (w 0xf22c2c62f0b09 0x18fc01e46478c8e 0xb2631782c88c7f 0xf2255c62f0955) (w 0x126c01e4497892e 0x127624e803c8937 0x12a2252c62f0949 0x18bc25644a98c5e))))) (q (q (q (q (w 0x1a463178690895b 0xf232fc65f0079 0x18bc3c542c5858a 0x1c963178af08dab) (w 0xf239ec62f1789 0x2ed401e47479772 0x1d5e3178c028e9f 0x28b21f3c62f07cd)) (q (w 0x18bc5d0476b8c5e 0x1dde3178c628ee3 0x2c823c5c62f1775 0x18bc56e47958c5e) (w 0x95631782548f33 0x32b23d2c62f1a29 0x18bc6d347a78c5e 0x1efe3178db68f73))) (q (q (w 0x19923e8c62f1b51 0x18bc73a46658c5e 0x1f2631787c88fab 0x31b23e7c62f0f9d) (w 0x18bc79f47dd8c5e 0x1ffe3178e668fef 0x3e82401c62f1d05 0x18bc44f48138c5e)) (q (w 0x208e577803c903b 0x3d6235fc62f0d7d 0x18bc2a148278c5e 0x21067bd803c8a87) (w 0x1c52431c62f1ad5 0x14401e47158c5e 0x14e6317853880a3 0x277a2b5c62f0ad5)))) (q (q (q (w 0x18bc45148998c5e 0x227e3178a549137 0x328a451c62f1605 0x18bc6d948a78c5e) (w 0x1ede31787b69177 0x37e223ac4750079 0x18bc2b348d38c5e 0x23ae3178c2e8acf)) (q (w 0x31521f5c3eb0079 0x18bc37b490d8c5e 0x1b3631786cc8def 0xf2083c62f020d) (w 0x18bc5ad42bd857a 0x128e251803c921f 0x13122e0c5c10079 0x18bc39444c58c5e))) (q (q (w 0x8ae317822a8e53 0xf2321c62f0c85 0x18bc5cf45e38bc6 0x1836317860c9227) (w 0xf22b6c62f0ad9 0x18bc32c40ff81fe 0xf604b803c8c5f 0x132204bc96f15d9)) (q (w 0x1b7418f810f0a2e 0xa64587431f8672 0x196638686ea8993 0x2c566803519a5) (w 0x35dc25549238232 0x24a62a88c348957 0x1db450789c7028a 0x248c0b58f5b10fa)))))) (q (q (q (q (q (w 0x67c3aa493382ce 0x78417c49379252 0x1b2460481370632 0x180c32b86310c66) (w 0x534350888b0d3e 0x1d541b08551029e 0xde41338937033e 0x1c3436387bb0e2e)) (q (w 0x3d6c43e83f70dd6 0x1a3c442414d9246 0x1db40398923029a 0x5364998a8f1246) (w 0x28ba0a7cd670ce9 0x2b9443641e1833e 0x248c0a68a8f0c63 0x3a7419f414d9266))) (q (q (w 0x2354504850f153e 0xdcc3be85510e36 0x331446788c71052 0x42406f819f05ae) (w 0x1a3c0398a8b1422 0x32442cc82e1050a 0x76c4918933137a 0xb5e0a6823d0506)) (q (w 0x35ec63a86b9190d 0x37c0d2819f00ca 0x248c6488a110212 0x1cc45382af05c2) (w 0x444de81e505be 0x8f416b835706aa 0x1a7a0a6c933029a 0x196417e42d78c9a)))) (q (q (q (w 0x1c6e63a8b0e8d43 0x3912306c1fd0c19 0x247c491c6a30afa 0x382c2f94933923a) (w 0x24de351878d05e6 0x24da4a0c4f71699 0x17ca4a8c22d0bf2 0x1a3c351878d19ca)) (q (w 0x24cc11685f912a2 0x2a822f9c5f9045a 0x241c53348a39146 0xac195867492a3) (w 0xd7c1ad81a9112e 0x84c34e84b90a96 0x16544a889650c9e 0x256444889050bf2))) (q (q (w 0x1eec3758983127a 0xe642f9868f0d8e 0x96c3d784270822 0x24bc4a08b629123) (w 0x1a3c3d7893d1122 0x17e4116893304b6 0x12a2448c5f312b2 0x18443d78547073e)) (q (w 0x250602b801104b6 0x17ce2f9889111cd 0x26dc31089ef1b59 0x1c54140878b09d6) (w 0x16140fe89cf1596 0x13ae12d823f0022 0x18360fe85b10c19 0x1b8a448c0d3030d))))) (q (q (q (q (w 0x16ba371cd0304f2 0x2f2c4d048939126 0x224c2db88ed0c9e 0x183c4a084eb0dc6) (w 0x17cc2c2840d0d22 0x61a11fc25b047e 0xbcc46f40d781ae 0x67c038440d91b6)) (q (w 0x14442bc44eb986e 0x25041a180d89283 0x5c43fc40d98b06 0x15e427b8849124a) (w 0x35461b84eb18ea 0xcb434780d9030e 0x16dc2e98621136e 0x73466385af09aa))) (q (q (w 0x17cc2c2822d058e 0x14c02b80110012 0x184411e834f0696 0x183c3d78427073e) (w 0x1e7a06cc25b047e 0xa1431086e703b6 0x352c0d7832d0146 0x5411e8053045a)) (q (w 0x1844213857907da 0x17cc2c280d91652 0x8fc3d780090c1e 0x2c2c293417184b6) (w 0x183c2f9858502e2 0x109c2bc839f0732 0x5c612d86110f5e 0xcc4361813d0c5d)))) (q (q (q (w 0xd3c1a5857902e2 0x26dc3d784270c22 0x17cc2c280d91652 0x4f612d823f0c1e) (w 0x9dc2d5819f1321 0xa1435e84930146 0xcb40ed879f0dd2 0x35417380410616)) (q (w 0x2ca44db813d030e 0x183c1cc842701b2 0xd3c11e86110f5e 0x15c029823f0696) (w 0x161412d822d0012 0x6640d740538be6 0x10417780b50146 0x2244686834f0686))) (q (q (w 0x15e206ac3530696 0xe6406a80cf0c5e 0x1b8c1cf8583084e 0x34340de834f0c1a) (w 0x174c4db83950c42 0x17cc2c282411126 0x18443d7842d0c1e 0x96c02982430696)) (q (w 0x17e420688e680a7 0x14c0398077045a 0x11d406e82bc80a7 0x1ebc22f8cc881ab) (w 0x239206cc05304b6 0x183a09ec8e706d2 0x356a06cc25b01b2 0xf6430d41718b72))))))))) (q (q (q (q (q (q (q (q (w 0x3bbc45e423f8c3a 0x31d2120c8e711ca 0x13dc32482438a22 0x1b2212dc50f11aa) (w 0x318466e42bd845a 0x55c27b870b0ebe 0x7b4732433184b6 0x1bb43c188cd19da)) (q (w 0x1ab4370846f07ca 0xa2c148832311a2 0x2c7c1428299052a 0x23240d287df0c82) (w 0x1b1c38c882910d6 0x3bc33586eb0ef2 0x1d9429188050ae2 0x55c46088cb0662))) (q (q (w 0x11bc31640ef84b6 0xa1430a85f911a2 0x16dc1b086410d3a 0x31d4324425b8a42) (w 0x96c27b80ef11aa 0x3bc46a8dc30ce6 0x20a436387ab0f76 0x3be27b88c11196)) (q (w 0x19ac3248c750352 0x3dc4461425b89ee 0x1f7c12989d5028a 0x137c463847f0356) (w 0x1c2c35d875f18c2 0x55c70b8563100a 0x235428787650a46 0x13dc46088cb04b6)))) (q (q (q (w 0x1baa12dc84b01de 0xcc663082958eb6 0x3be077819f04b5 0x96e2fd83f71591) (w 0x233c67685fb1705 0xc9c191837306be 0x1f7c00e829906ea 0x1e340d481ab100a)) (q (w 0x232436386a30e32 0x67c42588bf10d6 0x2b5430f432791a2 0x1c6c58787930626) (w 0xd621cac2990d8e 0x1d141ecc5790896 0x171438585710d76 0x212c54a88c307a6))) (q (q (w 0x1f43ba43ed8fbe 0x2cec461440d885e 0x1c2c3a2884b081a 0x55c623840a881b) (w 0x231c1f88531090e 0x230c30182328817 0x33b455b8ce10be2 0x121c2428157119e)) (q (w 0xcbc29a853102a6 0x1d9c46688bf1192 0x109e351878d0e16 0x2cec46183f7119d) (w 0x1d9c205840d084e 0x21ac464870b003a 0x231c3ef884b117e 0x31fc2b1855b0aea))))) (q (q (q (q (w 0x232c0d483ed0a92 0x6ac077819f1182 0x15b41ec4327864e 0x1f7c4ea81a90ae2) (w 0x212c46088cb0356 0x1aec461832701de 0xf660cf870b0e8a 0x112c07781a90729)) (q (w 0x11a4468846b0fbe 0x27c4640439587b2 0xc9c07788c11196 0x142193c3d9072a) (w 0x1cc45e43958ab6 0xc741b843d9864e 0x102e3b588a287db 0x201a206cbcf0f1d))) (q (q (w 0x121c5b744278352 0x13ae11c827e885b 0x762290c2891cfd 0x12f425245359a8e) (w 0xe742c98b068ac7 0x72c4d5886c873b 0x15d62c8839c8adb 0x223a2e9c32b111d)) (q (w 0x37c53545f38636 0x2d7c17485028c1b 0x183e150829d1d9a 0x2b8c3b683f710f9) (w 0x5140b38a0f0c23 0x3947b14615915e 0x1c8c1f040e582de 0x134c27284bb0ec2)))) (q (q (q (w 0x250c1d383c9090e 0x66406f8ae7192a 0x2b0c2e7868f01ca 0xa042d78285044a) (w 0x3962c28de30506 0x1c443af868f0911 0x12ec06f8c7505fa 0x3047b184d30332)) (q (w 0x2622112cae711aa 0x18860fa833f09ee 0x1882317cb4f0e15 0x59c25d819901be) (w 0x1a1a310c5ab074e 0x5ac67d8c5b0272 0x8943108f5b1422 0x16145ae83a70b56))) (q (q (w 0x192072c0e503b6 0x111c17086230142 0x16b42c985350bbe 0x134a050c58501ca) (w 0x28a46f18e6312f6 0x39657381fd001a 0x1222112c39f0b05 0x1a3c64a83a7052a)) (q (w 0x4406f866b0976 0x55c05081670332 0x16145ae429581ca 0x10fc2d58b8a8a6b) (w 0xab40368349080a 0x33ec0d0819b0b0a 0xb84508816b1516 0x14d47ad84d31bc6)))))) (q (q (q (q (q (w 0x2b9c050866b052a 0x662036c0e502ae 0x12ec2b640a18c2a 0xf0c33040e598ea) (w 0xf0c140419b86ae 0xe740ec429583ea 0xa5603682951b56 0xb840ff80e5165d)) (q (w 0xa5421282850502 0x76c350886c852b 0x19d417e88d48693 0x16dc37589830e1a) (w 0x19342c1839b160e 0xafc05a834305de 0x39406f83490976 0x76c2c281570142))) (q (q (w 0x2b1c50840e583fe 0x136c24440e581ca 0x55c375875b0d1e 0x250a1a4c5850346) (w 0x20cc74b839d87ee 0x56c4628c230f22 0x285c0cc814502de 0x10fe37487230dfa)) (q (w 0x55c21f80df0691 0x3960728281050a 0x7641b0819f1071 0xd246a38c928693) (w 0x66c2c2829501ca 0x340c56140e580da 0x66e2c28d2f0502 0x2860ff8a110141)))) (q (q (q (w 0xa5617986991115 0xd264638cc105f9 0x78221fc19f1d2d 0xd24243843f052a) (w 0x76c0ab86eb0e1a 0x28434781a301be 0xbfc43641e182ae 0x8b41aa82af057e)) (q (w 0x1bac386861503c2 0x28406f81ff03b6 0x3b3415641e182ae 0x33ec19d81a10276) (w 0x182466c41a185c2 0x6dc4cc42959616 0x18ec12784b507aa 0xcc434e869f09ca))) (q (q (w 0x12ec2088349090e 0x1d6c38681bb074a 0x1bf450486eb0f46 0x2d5c2a6424f83b6) (w 0x1934331824f120e 0x2cbc18982110d06 0xd22108c2cd084a 0x1c3427b813b0662)) (q (w 0x782127c0df0dd6 0x175439241e186ae 0x93c0f082110736 0x21dc0d0868f0e52) (w 0x76c0ff80a101be 0x1d6c3d181d90336 0x55c2c286eb1a5e 0x286072806d0aea))))) (q (q (q (q (w 0x1b405085850c85 0x2a2454f406d865a 0x66e19889388143 0x2a0a0d0c5fb1245) (w 0x1a9c6b8819b00b2 0x246c392800d09ee 0x121c3a687b90682 0x252c4408e1b0afa)) (q (w 0x7440eb814d139e 0x24e42c983a303aa 0x66a0f0c59100e6 0x3427b8aad01be) (w 0xabc4ab891b0e4a 0x15f473b868d0682 0x121c2c983a31c36 0x220437587a31272))) (q (q (w 0x1cc0e881d703aa 0x255c28085688423 0xe9c43c84f71c5e 0x8442c985910b5a) (w 0x24e40f086eb0eb6 0x7440eb81d51102 0x1c920f0c94b00e6 0xe8c1d089570bfe)) (q (w 0x15441b087890b26 0x24e40f0819f1072 0x11ec70c41e180e6 0x75c142828b0c5a) (w 0x16542c981d503a2 0x7860f088e28423 0x8461468211129d 0x1ca127c07311c5)))) (q (q (q (w 0x220407588e30336 0x38bc7ca881509ee 0x78416e85971872 0x66e0eb81d503a2) (w 0x1cc4a5857d0d19 0x386c0cd89571272 0x7440eb81d51102 0xcac40a434991c6)) (q (w 0x1cf427b85110cf2 0x252c2be8b51074e 0x66c4ab83a30b72 0x1bac3bc89830692) (w 0x75470d88e300e6 0x35a2208c1d703a2 0x1444016443f850a 0xdd4189832b102a))) (q (q (w 0x1c8c208894f087e 0x255c1a488e30dd2 0x11ec154402d8336 0x7540e886251ad2) (w 0x1fba0cdc5950b26 0x23ec4438587003a 0x9d42d98a388693 0x112c1a48063011a)) (q (w 0x273c19682110746 0x9d2031c5910b26 0x164c2c8808d174e 0x28c0d6802e8693) (w 0xbe0ea81d10556 0x38640178055081d 0x76c13a807b088a 0xd2448d85af0b5a))))))) (q (q (q (q (q (q (w 0x1a8c4f389d700c6 0x273c19682110336 0x16440f082dd005a 0x75c0e885930742) (w 0x1a14771402d83aa 0x1c3427b8e210626 0x164c2cb86eb0f36 0x232c0ea81d703a2)) (q (w 0x75c0e88b8d1102 0x16bc0ed802d03aa 0x26a017c5910b26 0x1bac38682fd035a) (w 0x6240eb81d5136a 0x3e5477188cb03a2 0x744017891b0aea 0x16bc0ed81d503ae))) (q (q (w 0x2f4c2c88593005a 0x26a017c5930b22 0x3b8c17e80df18e6 0x7540eb81d11f2a) (w 0x291c77140639196 0x7540e881d70626 0x1c042918e2e8137 0xbc322891a8337)) (q (w 0xbe49c894719c6 0x255c465843f0f21 0xbc4a541e18336 0x275c0f0894f146e) (w 0xe9c37586a30ef2 0x1964710892b00c6 0x232c0cd89570136 0x16bc4a3402f805a)))) (q (q (q (w 0x164412787d11b9e 0x75c0e8809b0b26 0x260c01781db03aa 0x253c0cd89570dd6) (w 0x15a2017c02d03c2 0xbc04d885b15a2 0x66c4ab86eb1306 0x754440824f005a)) (q (w 0x1e42031c1d103ae 0x238c0a6832d0422 0xb40cd89571196 0x1a3c031802f10b6) (w 0x13dc339402d91c6 0x18e08e822a805f 0x12b204dc11d0a85 0x21340cdc0730d1e))) (q (q (w 0x102422041d1817e 0xe1c4f58ca90e7a 0x13a4511873309da 0x75601680bf03a2) (w 0x2c3c1898c2518d5 0x2a542bc846b182e 0x43c0ea84c1097e 0x2fc0e884e91446)) (q (w 0x75603d85c483a3 0x29a4135832306e9 0xcbc36480870e32 0x15f42e286c70e4e) (w 0x1fac3f087f300e6 0x1f4c00d87f10812 0x7541f887ed0fc6 0x1b341f985e283ab))))) (q (q (q (q (w 0xa2c30341d78b32 0x1fe41958b2e83c3 0x1cc1aa83570ace 0x78418287d30fc2) (w 0x1640eb81db060e 0x7545c4840900b6 0x43c2248447070e 0x2fc0e884e91446)) (q (w 0x130c4f541d581be 0x14c478e8549030e 0xb423f83870a6e 0xd5c1aa88df115e) (w 0xc1c2238055084a 0x16413f82850506 0xe1c65f840900b6 0xcb405f84e91446))) (q (q (w 0x74422483f103aa 0x3c7438f40559376 0x137c23588b4830f 0xcb42e286eb0eb6) (w 0x3453b88dd0832 0x11fc06f8121016e 0x48602a81d1017e 0x1c5c00e89bb0035)) (q (w 0x32fc19683790362 0x2fc1c381210216 0x126c1d2412183a2 0x29dc20f858507e6) (w 0x6c601685b5070e 0x295c06f81a9030d 0x2fc02a819b03a2 0x1560908c9f0242)))) (q (q (q (w 0x2372090c7151b59 0x11fc06f819b0c5e 0x15427680bf074e 0x61e54c837280ab) (w 0x341403d8ebd161d 0x150422441d188d6 0x15405f81290066 0x4a40198b3283ab)) (q (w 0x754253839f00aa 0x15fc3744129817e 0x111a0eac8bd1796 0x13b41c38c951a52) (w 0x17120ebc02d0252 0x11ac196865103a2 0x300426c41d188d2 0x74422341e190c2))) (q (q (w 0x4a402a84ed01be 0x846276844683a3 0x4e42b3424f8252 0x93c4f58495092e) (w 0x47c094838703a2 0x2fc02a81d70012 0x5fc0ea41d1805a 0x161409c86dd0fba)) (q (w 0x27ac23484970982 0x744224844700b6 0x13b40eb8009023e 0xe1c06f80550252) (w 0x1a4202ac02d017e 0xe1c4f5814d092a 0x3de2094c02d00aa 0x68c0928cfb0062)))))) (q (q (q (q (q (w 0x2fc09484ad00aa 0x33ec0198c948253 0x125c24d81a3024a 0x27ac02a80bf0252) (w 0x32a094c02d070e 0x15422e81a319f6 0xe1c4f5849b092e 0x68c0928033005a)) (q (w 0x27ac24b8055017e 0x1c6a065c02d070e 0x49466781d186de 0x7420eac585017e) (w 0x12b401980310362 0x75402a8119017e 0x130423484630346 0xe1c4f584bd1a0a))) (q (q (w 0x32c094832d00aa 0x2fc5984031805a 0x4a601882108197 0x1540948a770195) (w 0x14ec28f40318062 0xc408d80bf0af2 0x12a403b40cb80aa 0x2fc0658c8f097a)) (q (w 0x32e02a80310236 0x67c13d819b1449 0x2be2094c46908d6 0x19a414084eb03fa) (w 0x289421241b1850a 0x6c40cd819f03a3 0x11a40948cbf0336 0x45c08d80cb08d6)))) (q (q (q (w 0x15405f83870062 0x156189830a8063 0x1cdc3b681e706d1 0x37432540bf90da) (w 0x3762ed89d08197 0x1e7c37486af1955 0x66e01683a48253 0x2aa20d8c02d0a15)) (q (w 0xb44f541d5805a 0x8460168abe83af 0x2732127c02d1349 0xb478b42ab805a) (w 0xde60168b448693 0x5a1c3c02d0ec9 0xb40094017805a 0xe860168c3e8027))) (q (q (w 0x2fea1d1c02d0ead 0xb44b943a5805a 0x1046016855c87e7 0x31da21fc02d1901) (w 0xb45fa445d805a 0x49e016812688c7 0x343a24dc02d19cd 0xb469144a7805a)) (q (w 0x12ee0168a80895b 0x1b4a25fc02d1891 0xb40c244c3805a 0x13a60168dae830b) (w 0x3ada276c02d1bb1 0xb46a44501805a 0x147e01688408a17 0x3842298c02d15b5))))) (q (q (q (q (w 0xb46ab4535805a 0x150e0168ab08a77 0x31fa2aec02d1b41 0xb419e4569805a) (w 0x76601681d8867b 0x1b3a2b6c02d1469 0xb47764575805a 0x16460168a668b0f)) (q (w 0x22aa233c02d08cd 0xb46d84593805a 0x165e0168c0a8b2b 0x1cfa2d9c02d195d) (w 0xb45f545d5805a 0x170601685c08bbf 0x1472262c02d0989 0xb4281451d805a))) (q (q (w 0x178e0168e5e8a07 0x14b207fc02d01fd 0xb401e452d805a 0x17fe0168692807b) (w 0x183a303c02d177d 0x12dc71e402d805a 0x2d5c0508b2f084a 0xccc2768098896f)) (q (w 0x139c01c44ed83a6 0x185617b8b0e8c1f 0x3222310c71d17cd 0x3c4a31dc37f0702) (w 0x9fa321cb7f0062 0xe041be86c9045a 0x1e445c089108c8b 0x2f5c325c44b0bf2)))) (q (q (q (w 0x1bf43a2877b086e 0xa141be837b0e16 0x9ac32546458c8a 0x1dec21e843717ae) (w 0x1c2c37e86c90e8a 0xcb41c0837d06f6 0x190a322c8ef0c8a 0x196661e864b874a)) (q (w 0x6a434b8e271011 0x1c8c537882d0c6e 0x28643b087590aa2 0xdf41bd80fb0f66) (w 0x1b2330c37f0702 0x1334330884f19be 0x1a3c47b826700e6 0x18ec53886788cc3))) (q (q (w 0x13dc2db8911063a 0x23cc3218b8d189a 0x1cc2c286450cc2 0x213c0d188088c77) (w 0x23cc43b80fb01e2 0x18ec385875f0a3a 0x191417880730b0a 0xdec31040f191ae)) (q (w 0x3c4482462186fa 0x16dc4e8887681e3 0x1de42d485a305ee 0xc6c48888090dd6) (w 0x24041c0837b063a 0x1d6c1ba831301e2 0x189c14286e90e46 0x1bac3bc85a30b6e)))))))) (q (q (q (q (q (q (w 0x1e342f885f906f6 0x240448283810d46 0x1d8a078c37d01e2 0x1a2a313c6a30f1a) (w 0x190a31dc37f0702 0x69442746458a1e 0xdf431389048cc3 0x3c607889090702)) (q (w 0x235a313c6610fc5 0x33dc37e466180e6 0x19e6330837f0702 0x18ba342c361165d) (w 0xdd2345c37f06f6 0x10f2349c7231752 0xdf41bd86978e3a 0x23403f862686fb))) (q (q (w 0x141c1a4437d86fa 0x1f8a1a4c3c50c86 0x1a14447882d0356 0x244461c88088a0f) (w 0x1374283866f025a 0x1c2c3a6875f0c9a 0xdfc1c0837b0d16 0x141e07888bf0cc2)) (q (w 0x136442482d316f1 0xcac33c874d161e 0x143c28889111012 0x141c479864309ee) (w 0x21cc1c0837d11de 0x1664330838b06fe 0x17e45eb437d914a 0x19fa1c5c4690c4a)))) (q (q (q (w 0x24245a889110a1e 0x1de44b885b70716 0x1d34375877b0c9a 0xdfc1c0837b0dfa) (w 0xe2e1be89010cc2 0x213c2d4811b1371 0x1bac31082af0ef2 0x24041c0837b0cf2)) (q (w 0x3c445f88a506fa 0x24421c5c38b11de 0x13dc33685b70cfe 0x19343bc84dd12e2) (w 0x1c2c3a686eb0ebe 0x19841bf838106f6 0xe2c479837d1202 0x198431d891086fb))) (q (q (w 0x25c410781ec8717 0xc1c0837b0b52 0xe1be826701e2 0x7f46f883330a69) (w 0x1c1437780031202 0xabc1698779056a 0xe0433c874d0dd6 0x3c445f837f000a)) (q (w 0x235c1c5837d0cc2 0x13b40fb850a8007 0x3c627383cc800b 0x7de04181530321) (w 0xdc2107c4a7168d 0x24520c7c18f12fe 0xab2169c80d04a6 0x32fc5a0425d84ba))))) (q (q (q (q (w 0x1a1a1bdc87d0e66 0x1264068437d874a 0x38946038b2e81a3 0x13621bfc6c70e32) (w 0x29721c0c9211dc2 0x9d40d986151192 0x279c37480cd011a 0xffa1c5c0030d46)) (q (w 0x1e4446685b9035a 0x279c52682751c3a 0x136463a828d0d46 0xffe0d68c74879b) (w 0x13641e6807f1d7a 0x21435243cd8702 0x396a042c0030116 0x22e0018b6b009a))) (q (q (w 0x22c430819f1d81 0xb4463d808504ee 0xbf417c87910156 0x234428a8969180e) (w 0xe041e6894d112a 0x1a8c4f386eb0e1a 0x674760408586fe 0x99c1bf8c070612)) (q (w 0x9dc02681908117 0x22c0f08e5b1cd2 0x2ac1688c7b1906 0x279c35d815905fa) (w 0x1c2c1bf87910e1a 0x99c28a86eb0d46 0x25a44688895129a 0x55a045c003180e)))) (q (q (q (w 0x171461880df08c6 0x56638586bb11a2 0xbe472d82d10d59 0x564136808105fa) (w 0x1e4438682870512 0x22544a686eb06fe 0x22c603896911a2 0xb6c216408b8006)) (q (w 0x6ac3fa415985a2 0x14bc15e8354833b 0x51431c8637055e 0x206a15ec6fd14de) (w 0x388407481570a2e 0x1a0433f831305fa 0x1c3446885a50b6e 0x55a16dc6eb0ef2))) (q (q (w 0x19fc27b879b0a1e 0xc2646885b70b3e 0x143c49880fb0661 0x317449843cd89ee) (w 0xe6c1f3873d088e 0x168c1d383cd06de 0x193c4b482db0612 0x25842be88d10a52)) (q (w 0x1934375877912b6 0x168c1ea867285b7 0x53419643098b7e 0x10f404a8374879b) (w 0x1a8c4eb83f70756 0x2e6a04ac6e90e46 0x84427743ab8006 0x190c28b87dc8423)))))) (q (q (q (w 0x129e38e8a3887ab 0x1f3a283c7870b91 0x7ac358452f980e 0x3ec5b982ff1c52) (w 0x15f44b045358006 0x115622a88e88b73 0x61a1a2c31b0689 0x1c6446883dd034a)) (q (w 0x206c76086c71456 0x28aa0c3c19f0346 0x144427843dd86ae 0x172603988e88b7f) (w 0x253444a801d0339 0x23a419a832d0006 0xaf20cec18710c2 0xb6c2be871f07ba))) (w 0x1f04490864312b6 0x5e449f88e912c2 0xaf60c3886111a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,9187320822454533054599),(3,163424407602926079720237907974),(6,963884132261617799),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,3689646078158121984017),(21,14429650968),(22,9187564043225642967215),(23,1693472765024043112),(24,14161666199),(27,1121499123834839191),(28,1035947225669755014),(29,85771571142672),(30,75264524642104469267742834),(31,936862535705043083),(34,2292135140716798537846156043739153),(40,995415378846400626),(41,15906488491),(42,100617260679225),(47,102265722585134),(48,102816082608283),(49,7932937721842857205875),(50,131953543487632),(51,72543592885122282973691951),(52,389297983337239242732536253736215023599622),(54,69823362131476081516896302),(56,927828394320977935),(57,1532018),(59,1794162),(60,544998784414605372),(66,9150666050928169631791),(69,74962256185607575356956703),(71,1582191371073917348503010435743750),(72,1859771),(73,1657386792460812336),(74,3948013102775342137361),(75,11142617126028152455182),(76,1121499123901980838),(77,8043748803868984664179),(78,1932092624492707862),(79,8855378505021028368525),(80,62129588371516),(83,86448526675474818955157523),(91,136903090692231),(95,569507429583138232027809628207),(96,9150517408498885935224),(100,12322888959833724805134),(101,1099004767009914994),(102,43433863667734),(104,64987621918987124745617555),(106,9187564036076602826866),(107,66498779238556251163148428),(108,1941675),(109,132505580797976),(110,9187564034427402395801),(113,8486475169637500330190),(114,5030609574688195362243500926296179),(118,4169446096401324023825),(119,119309226369078),(120,65894464010804413272228039),(127,72846267124965993877094514),(130,287),(131,1103501769634365555),(134,7932973744041330139274),(136,1085494517749637287),(144,614090803558139171936910303347),(145,963870386419859607),(147,98968060395688),(148,69520835506133846121111594),(151,12617969311018801094687),(152,1441238752646594590),(153,3568508561317665567577733999289327069268459530),(155,19948973322278186973741062),(158,1035930176594690086),(161,9187564043226314358960),(163,123615100178952994481725446),(166,118210050777247),(167,113647919167146770964578360),(170,163418362162067680691423887366),(171,14362787926),(172,517963990765641781),(175,86322065752154),(178,522467590057222173),(184,108203325485551235583762470),(186,981871590655615111),(187,463901001343385614),(188,16107921520),(190,1121528812326477993),(191,1035930730847658123),(192,102266662387880),(193,102264245985329),(194,810744701695393960),(195,16107430000),(198,1080961228623446157),(199,270246766048395286),(200,157232243359758),(201,157232243326990),(202,856757880895007686586643243027),(205,116561924391106),(206,131953677541488),(208,517976086736068650),(216,977399330331181209),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,111234457600773039487164461),(226,14905419600110310195234),(227,614090803558139176332473483398),(228,873793445264703622),(229,873797843311214726),(230,8892371075109162901638),(232,12483526704),(234,968387733030002838),(235,116562259992770),(236,98967791960232),(239,2089335797133173826439968242941962),(240,9150666024536668233758),(242,56826413423925238221193362),(246,10846928735012546469894),(247,10847144912192706764806),(249,96768768680071),(251,1288079526508879883),(257,819750800968704134),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(261,8855148803294063091727),(262,1612345298024603689),(263,9187469458837106868369),(264,968389382297403586),(265,66528171884636),(268,132506722099249),(271,132506721951920),(274,136355885195379),(275,11437526317883373985814),(276,8597025012095827361942),(277,6863013050369096867955),(281,9774940824157369249809953751065190910142424694794),(282,1342130966025822218),(287,61146921975065661993044060364001869858),(288,108207347195552811497357359),(289,1117012019029393465),(295,9150666051479267770566),(297,1288077324264357913),(298,121510196109427),(300,12685009069),(301,34156102417216599887314958),(302,1080967826297389200),(304,1121528813870252205),(312,1360149213027319846),(317,131953073455164),(318,132506655056079),(327,14497276099),(330,75264524642109967228846195),(339,1085469776858718353),(341,132505379938498),(346,1378131176279400466),(347,34456821063449881121734662),(349,968375087236817043),(350,4868313159959850123130776624218129),(353,9150666051479267565703),(354,100617327632498),(355,9187564043226314096814),(356,819754100241612915),(357,1121528813064937666),(361,86446092236734625036361754),(363,208923651702844),(364,1080949679992332315),(366,810742502202261534),(368,102816149790859),(370,136349173612572),(377,486447589735653418),(388,113652235457531251960594505),(399,1121514517198987417),(400,66528171745309),(403,100066095161398),(406,1425454),(407,50032745373715),(408,517963990832963606),(410,1080966727188471920),(414,1121498023584948377),(415,9187523502580377649304),(416,4243233075995502854223),(417,136351858475160),(418,1441182120482643985),(420,15503909071),(428,827030392408698227366784393233),(430,9150620991290315456632),(435,12685099164),(436,517972787932479526),(439,9187577558973267247304),(443,62265066808017147323080719),(444,9187577558973267239112),(445,62266837758503016538882063),(446,9187523502032098443448),(447,1117024661197520943),(448,9150666037732418633775),(451,136903761952962),(453,819698566112337951),(454,13355951674954057736271),(456,13577348635934461648913),(458,995413728974577778),(462,9150566911256583331915),(464,9187564032779678744770),(465,9187564043225978830963),(466,1121515618656944322),(468,4243233072146943696927),(469,2028456387322359838346022978994186),(474,12027664488512367419398),(475,12027736552154121953286),(476,1116978477213294620),(479,824256599485046919),(480,684626315781218328),(481,1450044),(485,1040455773166362759),(486,118210050646062),(487,1035941177416278150),(488,64685206127272410331078795),(489,7600878292668978028559),(490,72544072590571531473723507),(492,12215099446),(495,8560329705974331482318),(496,1441288232415461424),(498,1121528813870252208),(499,136903225057395),(500,916150590515426508145647042576),(501,1121528813869965426),(502,175929981108279),(503,128103306305670),(505,121510599205058),(508,136903627784342),(510,1085497266461343889),(511,136351656845369),(512,12175328519691929477130),(515,136905573982392),(517,569518312498405754068289568883),(518,1085497268072366281),(519,119860459298954),(520,995415927595483293),(522,113644783112539811334512668),(523,1504253408134668358),(524,102266863739015),(526,100617461899411),(527,13893214406),(530,491568),(531,12483534872),(532,69521204589650608743833750),(533,12322933991431280402446),(534,522480784801194034),(537,109412029935226482185691215),(539,1504246261309063238),(540,1504246261309063182),(541,1945599024791339022),(542,1504245711217672206),(543,972891882144678045),(552,9150512881256066441231),(554,1080951332146298992),(555,856720401538786439463030382670),(556,508965587939459119),(557,936862529195171882),(558,118211392749703),(560,8043721782272227156106),(561,127008023109782),(562,16174932169),(563,954878033860771985),(568,136905372541104),(569,9187564032778806075537),(570,9187564043223428407410),(572,127005875372207),(574,8486322008206566809616),(576,2028466291749516060052333485178886),(577,2332724718724998253256490438705158),(580,846825948315481241548315213846),(583,12470404365078758055954),(584,12470512451469814947858),(585,132506721845420),(587,118211795902578),(589,119311441748175),(590,117112149532786),(591,120410953375858),(593,968387731620257906),(594,981902380739747955),(595,360331405596942367),(596,963886882650996851),(597,72543592907666668718784627),(598,1085488470972596418),(599,83566574952471),(603,36271980955053269495283746),(604,85769021268059),(605,1085484072456282306),(607,121510196502728),(609,1085495067773780144),(610,75264524642107217510154355),(611,9187564043224166629552),(612,7583760401),(615,7600900817820719300686),(617,7158178969948368552070),(618,8523413693231168536710),(619,100948589850123809736286222),(620,7583760431),(621,127008760971335),(622,1540279456911474758),(623,1540279456911474710),(624,120407194779787),(625,837753097265864727),(626,1540278906820018198),(628,842273747646120104),(629,96768768712843),(630,1121499123834855559),(636,136903963369553),(638,79172421369905),(640,65893098771575330949005467),(641,9187564043223227007144),(643,15053047625036465766440),(645,98967590625448),(646,16174833742),(650,8855473083357954695207),(653,1558295504352436253),(654,8523413693780991590574),(655,7933041317829701451890),(656,3991996744684384869592982791661288652735299618),(658,136904768413849),(662,74962293196215707743305896),(663,9150666024533783085144),(664,1121516718302814411),(665,3394610782210705539094),(666,421969577030705656456758333513648002187274),(667,1558295504352788506),(668,75264487744115471537471603),(669,8892375595202806931601),(670,69823399137573463825858662),(673,121510733349058),(678,136904701403248),(681,8892393607397393727544),(682,837748700829966351),(684,50583642456090),(686,995414829090488477),(687,981871585487577118),(688,8560329705972183736494),(689,981904030141407347),(690,12618117929805699014681),(691,9187460449436949430387),(692,121509458231453),(693,1117005965138223182),(694,9187564034978970435768),(695,616566985868164852638689968280),(696,963870386419859479),(697,9187514494833246453960),(698,6973711529761297465501),(703,15975668591229508444182),(704,194621209362531),(705,136355885252723),(706,1859699),(707,98967926169768),(712,75264118741672855439212738),(713,824257699667894444),(714,98967590600871),(715,72844680538322124993282214),(720,1121522765482541251),(728,532372856547274895651708911754),(729,75264524588056875625939138),(732,1080927140004552803),(735,118211594100886),(736,72846304022958840435196018),(738,2080555022),(739,1441283832623792176),(740,16107061360),(741,75264524556531677361733805),(742,13282196226605859799080),(744,16175128777),(745,66523607801873),(746,1121523864255873208),(750,963870379506655255),(751,1085466478256726191),(752,1121528812863619241),(753,990910679506084034),(754,1080992019110232232),(755,103372345032980684209872918),(756,9150666051479267508390),(757,126034796857422979273547858),(761,30239724085265),(766,100949475365900790123454481),(767,66196437188766992375718027),(770,63779258458189),(771,8892321553657418580162),(772,75264524642109967430238414),(773,277331515939561726010775109666),(774,15975704552955713871886),(775,1035947225468428422),(776,7018223798290547864202894191026202),(778,30239791308823),(780,7600743172038122463310),(791,47834259308566),(792,7932816104309470052406),(799,16443531378),(800,393245),(801,127008090284239),(802,136904701567183),(803,15235178610),(804,66528171720760),(805,9187518998432672481474),(808,9150666024536669028382),(809,47832447049754),(812,9187564043225576104130),(813,1630365194696343594),(814,136903493329049),(815,136905641074802),(818,1103500118286458995),(819,4280162589091381370909),(820,131952805019697),(824,544997683292143664),(830,1117024664419123305),(836,9187577554574280925337),(838,544998783407841367),(840,14631256179),(841,238056012824632),(843,43435675926542),(848,30790016876566),(849,424),(850,14351864145614343323654),(851,1035945575932575878),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,616564264862611900152912478359),(859,102264782397495),(860,30790016974870),(861,3514655),(862,3547439),(863,569516195771272647961903939699),(864,12483551248),(866,927848736225615887),(867,413),(868,58830449360938),(869,3547417),(872,69521167655619618109808774),(874,1103499570611110003),(875,8486484176278274039822),(877,1080977165501472815),(878,1121530462063755417),(879,43432789884945),(880,14499591230488700059682),(882,14794739135668052885538),(883,1044962120163614886),(884,432),(885,420),(886,3186983),(888,3186987),(890,1819512526527094794),(891,8486213906426910621726),(892,3187043),(893,199017712181283),(894,416),(897,3186995),(900,2957639),(901,428),(902,3449143),(903,36574286205931623916429337),(905,3547447),(906,8523413677836462268531),(909,136351656902704),(911,2080587798),(912,252227419736555537),(913,3547457),(914,1121523865061326963),(916,1666451723256750181),(917,3318087),(918,3318099),(919,12322888955985366491143),(920,15052993570294320398402),(921,711649014735487006),(923,1035908187906162790),(926,8043753311868605218931),(928,62129588469840),(929,108203104088588605979287631),(930,3514703),(931,1121528813870293106),(932,995415378376646794),(933,113650834045464184061886489),(934,63779392733266),(935,828762947421626482),(936,1080944184179867760),(938,702641815480746012),(941,3449175),(942,7896138809287613046923),(943,3514711),(945,1630365194696540234),(947,3514715),(948,3948013102772724670478),(949,981902930294153331),(950,80273610948714),(951,1288077325875011610),(952,9187519000082476769395),(955,9187460451637516640371),(956,3449191),(957,3416427),(958,544998782937727005),(959,1711429987989159965),(964,66528171753532),(965,6863013045421294633075),(966,3481963),(968,8120623152),(970,75264487744112722489966707),(971,508965587066945553),(972,1121523865396904051),(973,396364600662482975),(974,517972787932512298),(975,26391433527334),(976,136346555850807),(977,3449203),(978,75264487744095128156168307),(979,648584874647511056),(980,463901001410535438),(982,3288653839),(984,114363102478407),(987,856720401243422337857432567834),(990,118761684885527),(991,1080930438875078768),(992,43432789852177),(993,66528037232687),(994,7583793199),(995,126458401448087),(996,8855473049823051710520),(997,544997684231733304),(998,9150670554527931424968),(1002,75264487744095128089059443),(1005,846820508149126327687409426454),(1006,74962256293718162583183475),(1019,114855996346433979003273276),(1023,111834788980404120722473010),(1024,684627416971264024),(1025,6863017558368448749683),(1033,981902930159935603),(1038,846820507706404471567714803734),(1041,9187559539076192968818),(1042,8486466158589753491590),(1043,7785363769252576936051),(1051,75264524642109967228846253),(1059,13872496542763148877873),(1073,569518312461471699435135221875),(1075,927843780974075926),(1076,986406528176349318),(1078,819735405792378934),(1080,102264380407942),(1084,12618090910408166268998),(1086,927821796849270862),(1087,132506654728361),(1089,119860660092999),(1090,981864992377716826),(1092,21475827765),(1093,481935743771099215),(1095,3758481425),(1096,66497856869814173953056908),(1099,2454431560583041301546289728946210),(1100,9187564043225643245683),(1101,9187564043223495450739),(1103,6863013051470286495859),(1104,8523229028602338467990),(1105,569518312498405754068088193139),(1107,1103481976277581939),(1108,50029859676174),(1110,119860392173706),(1112,1121528813870399686),(1113,931005871429635979609993838622),(1115,481935193209561117),(1116,119860660584619),(1117,134704335847539),(1122,856720401243530424248489656346),(1129,1121523862913581171),(1141,916145150349553544317935140914),(1151,72846267115957694573904048),(1158,981904029939548275),(1159,995405479415799838),(1161,950359589014364275),(1169,517973337956999210),(1171,7261716725888061932480330596040783),(1172,481935193209544730),(1177,8486430078658799058986),(1179,69521277926230652866912298),(1210,13893189833),(1211,1612416773058781282),(1212,1666430276203339874),(1214,11812552750),(1216,792726998207307791),(1217,3449209),(1219,359),(1221,1121528813065019599),(1222,1085481872090595501),(1223,1548336),(1225,571996609764109550677930729494),(1227,1292580927314640918),(1229,3481959),(1230,34760011924705551143452694),(1233,3948067152569081397327),(1235,102266326794378),(1236,8486322025807343845510),(1239,3547423),(1240,11142297321521979711530),(1241,175929444204591),(1243,130304208887976),(1245,13893157009),(1246,118209782210714),(1247,1396182408629731366),(1248,120407194779795),(1250,10552375365460568563734),(1251,842260551895662620),(1252,891425033308082321392344514600),(1253,1121528813870227632),(1255,1044962122311065775),(1256,1121523864993988761),(1257,963850593868234838),(1258,1288072926217814033),(1259,3481935),(1260,118761685434451),(1261,8523382168583667310797),(1264,127005875372078),(1265,98967590600810),(1266,1040449725382910154),(1267,3481903),(1268,1441278886633414716),(1270,8486488680436113793171),(1273,3383607),(1274,8892267506062165672111),(1275,11843201539279130247199),(1279,3383639),(1281,972895731307700371),(1282,15201202598604197003289),(1283,1040432131183337622),(1284,3416445),(1285,14315123807345938333762),(1286,711631969956159518),(1287,842260551895662682),(1288,102815008735371),(1289,14430003350),(1290,8486470650642897944723),(1291,3416411),(1293,2744607),(1294,132502896615563),(1296,1035945575462789254),(1298,12483526717),(1300,127005875364010),(1301,4026982425),(1303,10469851197),(1304,15503745190),(1307,13208413754460270542886),(1308,12322785372643577421855),(1309,1080978821413699752),(1310,972895730300936330),(1311,9187523502031762817175),(1314,8855486620552029077654),(1316,842274297670262931),(1318,3481969),(1320,127007553347719),(1321,833263249520951440),(1324,2028471242300489109506482273075206),(1325,522467588581031965),(1326,1072086299601816100144589037582),(1327,132506722214096),(1329,119310837670039),(1330,64986662715332832934453383),(1332,2170465435547780508135207559380998),(1333,15975704609030874193934),(1334,1116979576859156510),(1335,3416435),(1337,21475229725),(1338,17044175241230),(1340,1666398390298755122),(1342,136349642858551),(1343,10551929466763845296145),(1345,10671570967),(1346,13208332681418425950255),(1347,175929981067312),(1349,11745444009),(1350,132505044328583),(1351,118208171557011),(1352,15975272211790069809183),(1353,131955220652110),(1354,132505916866767),(1355,321),(1358,131951059410991),(1360,8486475169637500305608),(1361,981903479982907530),(1363,118211393167510),(1365,1657386792460615728),(1366,8486326530506415587462),(1367,127008023109834),(1369,118211594215559),(1370,175929444130845),(1372,13893181638),(1374,8560329705974532849870),(1376,58639802162356030840946826),(1378,118208171556999),(1381,1040455772025577647),(1385,1121528813870244013),(1387,136903694032953),(1388,517964540790104090),(1392,132505044336838),(1393,12765664862997775466522),(1394,7932924197847889428614),(1395,1695939),(1396,1116958686003912803),(1397,8597218685024632193230),(1401,277330306866150144393750085666),(1402,846816880043695580120248672326),(1405,96768433111086),(1406,136905372786883),(1407,14497112150),(1408,114363101438023),(1410,968374537145409671),(1411,8560329705974331457736),(1412,75264155684704447117074579),(1414,107212048482320),(1415,458800),(1416,1515568),(1417,1080982672120594589),(1418,136905573990569),(1419,1288055334031802385),(1420,6715263390866586460175),(1422,74961518347386323484606623),(1423,21475295261),(1425,1040449725517127830),(1426,114363102093451),(1427,34759975017706601956188174),(1428,1085494518957400233),(1429,103367400792108542871592982),(1430,10552519497145680912406),(1431,491576),(1436,113259429085208),(1437,16174932170),(1438,30239925518358),(1439,136904768421977),(1441,118203473354823),(1443,136903963369680),(1445,10551947485560401289245),(1450,1121523315976634537),(1452,1121523315976364201),(1454,1040455772629491847),(1455,1121530463808970968),(1456,819742001720664094),(1457,4243215057748501389391),(1458,2914918868503522131982),(1460,235847324745742),(1461,43433863667738),(1462,7302553858654636807934968194465862),(1463,63779392602162),(1464,1121530461929537689),(1465,11437373169657520209951),(1466,136904768463029),(1467,4462635249165255837419295248351370),(1469,1666466560019808338),(1474,12765628834200219279389),(1475,175925551824921),(1477,132506722107596),(1478,1044962122311327951),(1481,1012721393541574235948121702410),(1482,1842027227269890082),(1484,123314603015258981840576578),(1489,963870386419802135),(1493,153824247044126197521193770264095659122703),(1494,9187577554024525258919),(1495,8892393607397393498168),(1496,282280554353289553171869614098),(1497,136351925338169),(1499,127005338452103),(1502,132506722107599),(1505,463919145969901590),(1507,1040455770481967273),(1508,1666456668710273139),(1509,136351925583929),(1510,1085494515534741673),(1512,1121515068766748853),(1514,168229104672791),(1516,118207567044679),(1517,1630361895557636173),(1519,13318999609771288756258),(1520,14020070494803673833564),(1522,127008761258150),(1523,12322780866295170981919),(1528,118211460325511),(1529,21476352048),(1531,12618090908207934595091),(1532,34760565381070958293868591),(1534,1121523315976560841),(1536,1116992773749678110),(1540,30225064158939170161885194),(1543,1612416766616059942),(1544,108208048433055081739894822),(1548,16174932166),(1549,8855364983772758269967),(1550,9187564044322335940742),(1551,1666395090622799925),(1555,64987511238522682488291475),(1556,15052930516600733884422),(1557,15089945614031377539106),(1558,13208413748962376736809),(1560,1288077325875011598),(1564,136905573720217),(1565,132506722107595),(1568,132505044082827),(1573,1657386792460615727),(1575,13577884589029197217822),(1579,74962293209726507498004688),(1580,1040449725315375251),(1583,1121530463137489065),(1584,12618090910408166268950),(1586,1612416770911297606),(1587,544998782736498744),(1588,117279825469321911720181794),(1589,1116979579207491614),(1591,9150553435097082044446),(1592,262473513392650549699564290058),(1594,136351656902713),(1596,968374535332282392),(1597,14315123789751940145186),(1598,122407096840658888262115334),(1601,14905419600110645796898),(1602,819754099772031030),(1603,100066027610166),(1605,132502896590993),(1606,132502896615594),(1608,1035927981598785670),(1610,119860660584586),(1616,1121523865061097589),(1618,75263565195218960180805776),(1619,70428415458710187276583046),(1625,12322906976431257542670),(1628,7600878292671192621082),(1629,1040432681274695830),(1630,15201202598604196995097),(1631,873794544776331398),(1632,981868287690743863),(1633,12483534864),(1635,8523413684433464967302),(1639,69823804979453883109982342),(1640,1657386792527716369),(1641,968382784086392978),(1644,1121528812863561843),(1646,12214550582),(1647,132503701938349),(1650,126456320385123),(1652,114363102503051),(1653,29922832695026112912244742),(1654,1035927977571672118),(1656,936862532618076299),(1657,1693419988063158328),(1658,120406322266246),(1660,15053083657681976754216),(1661,963870386017198219),(1662,19109822912281631034617071769791774734),(1663,69822624248208381566926986),(1664,56826413423925238221193367),(1665,1121528813870399654),(1668,130869909619361766283927569),(1669,131951999426590),(1670,127005405601927),(1672,96768768532615),(1673,9187577558973266985127),(1675,12416573609),(1676,13577348635934797389872),(1677,13577348635934797389871),(1678,8892141388778314014750),(1679,12064621012759039246370),(1680,481935193277063182),(1683,12765628834750780792858),(1685,10552501467353740820506),(1686,131957033476281),(1687,1121523315976298665),(1688,13893189777),(1689,1116994972370542679),(1690,1117024664621293736),(1691,126454307012669),(1692,1666398390298886194),(1694,8080547694432385982598),(1698,1085482419764977679),(1702,119860660609162),(1703,136905372336297),(1706,7600878300365559554063),(1709,13208386729564038815782),(1710,128106460790951),(1712,9150670554525783654568),(1713,13208337187767973437478),(1714,11812593703),(1715,132502963716201),(1720,8486484176286797348998),(1722,96768768565387),(1725,1121530463808970936),(1726,58639691477383589835980938),(1727,7158160955549053804682),(1728,1121523862846480534),(1734,107214665932886),(1737,13355924648408021327914),(1739,8043492070650799120522),(1742,968375087236792473),(1750,74962256293718160435437736),(1758,30225396227355194209665034),(1760,7859263338288086687922),(1761,1116992770998689846),(1780,6936818046012461760659),(1784,1040432681274720431),(1785,114363102224523),(1786,8486430102296889712670),(1789,409871001766641678),(1792,927840490828922958),(1796,75264524642109965081100456),(1802,963872585443115031),(1805,1035926881885814886),(1808,11437373169657520111647),(1809,3367548648892260790728930442054176270729756678),(1824,6863017558368784269427),(1825,9150666051479267565734),(1830,136905573728409),(1831,132506990280849),(1833,1657386792259280913),(1835,14698537165),(1837,117570471175457090184601610),(1840,10884029392041627942946),(1841,7158160953350030549130),(1842,891425031574052344718489354278),(1844,122406174417886809864421391),(1848,132506722099376),(1851,111829881547431942942285874),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1859,1116992773615460380),(1863,222849155601896803509655912454),(1866,175925551767569),(1867,113260167282749),(1868,1825612478803387970104063732891663),(1869,1121528813870096557),(1871,12765664862997775114269),(1872,73752481730198266766049433),(1875,819738704729284624),(1876,1121528812259319953),(1877,102816082665617),(1879,10551929466763308425241),(1889,8855419025868774957083),(1890,10552519497145680912398),(1894,1121528813870317752),(1895,8043744286519219970071),(1898,15571148995),(1900,1441283832623333423),(1904,1117005969499996217),(1906,810742502202245148),(1907,1080962878159519856),(1908,539769061058762446553242501160),(1909,127008760193063),(1911,108203104088588605979025455),(1912,927843788423290895),(1913,981883686357368922),(1922,7674638263315078406280),(1934,981886983817388059),(1939,1040455771018895529),(1942,119859250954333),(1943,8117553800061904306330),(1948,7158178974346951868550),(1950,8486466127797655748697),(1952,9150670554526656102568),(1953,114855996481561209680584764),(1957,968376736571383955),(1960,113813010128967),(1965,932341339932147846),(1967,1035914235689615384),(1968,968376736504135827),(1969,9150427321111833264248),(1972,132503433502889),(1973,1085468127255675049),(1975,104579684166843116713918490),(1977,109412029908202684592807978),(1978,132505044304017),(1979,132505043869767),(1988,981898529428553863),(1989,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf427b850f0a5d 0x12bc40d81ab0fea 0x17240ce88d10352 0x4ca15ec18710c2) (w 0x1bc39189af0d96 0xc6308b270ec2 0x153c1fa899c8267 0x325435283a71416)) (q (w 0x54c490896100ea 0x4412989d51862 0x24fc4a68895014a 0xc0c3886102f2) (w 0x4cc27f84fb020a 0x12bc0d587f50636 0x21842e4819d11a2 0x25340bc893f030e))) (q (q (w 0x24c40d4881b112a 0x3b0c38f4105857a 0x5e40c38861020a 0x15444ec85588267) (w 0x24c428880df127e 0x3b0c41f84af01f6 0x21840998179020a 0x2c243ee4133830e)) (q (w 0xcb450a858500ce 0x61c0bc83351e96 0x4cc468810511d2 0x206c61c896880cf) (w 0x594075864d0f7e 0x19c49884870a66 0x3b0c41f893f0aa2 0x4cc468817910c2)))) (q (q (q (w 0x19e2e48187020a 0x29a2081c10309e1 0xc35541058006 0x59600186b08267) (w 0x2e4a0cec0030d65 0xc39842bd8006 0xf7600186a485b7 0x31f21fac0030d51)) (q (w 0xc09b452f8006 0x77e00181de826f 0x51a299c003112d 0xc71141478006) (w 0x17260018e688a9f 0x3a3a310c0031cb5 0xc15b46258006 0x189e0018e98856f))) (q (q (w 0x29720aac00302a9 0xc5cc463b8006 0x23e001808e8cc3 0x33f200ec0030039) (w 0xc684466d8006 0x1e00180068cdf 0x8ca034c00300d1 0xc02242338006)) (q (w 0xcb428a86a08007 0x16842c8404591a2 0x7360e682088b23 0x2c8a072c14d01c9) (w 0xcb2104c643121a 0x102459d422b8456 0x1a163e288608cf3 0x23a2345c3c31ae9))))) (q (q (q (q (w 0x1a2c19686790f8a 0x2894342468b944a 0x1a6651287c48d0b 0x2d6411c82ad0501) (w 0x1a8651481fd1c86 0x28fa352c89f0559 0x4f2354cd810666 0x1a9414086ab83b6)) (q (w 0x9fa357c3a70472 0x1abc02e8a8b031a 0x161420484490d42 0x289433c827b00ee) (w 0x1024698418d8d16 0x1a9a0c6c18d04ff 0x178a345c4090012 0x7f4345860f092a))) (q (q (w 0x17fc2088031104e 0x54004844912ea 0x10460c680770812 0x17fc1cc83bb0421) (w 0xc435f4211802a 0x1a2c03b80090422 0x110469a85ac8c1f 0x23b2220c3bd17fa)) (q (w 0x112c1968a9d0ce2 0x16ac26e867f0356 0x12f42248445074e 0xc425486d5104e) (w 0x1d7c22085ff08fe 0x161438a81790e16 0x1024008801511ba 0x634208860f00ee)))) (q (q (q (w 0x12f40eb44418cf2 0x110432189e50422 0x540c684110c1e 0x32420c6c68f0812) (w 0x1024557800900ae 0x12542a34057831a 0x25d400a854303ae 0x15e02b8409088a)) (q (w 0x84607d89970edd 0xa140b9816303a1 0x97c02e41639aea 0x2a2c04f425f8472) (w 0x3cba02ec25f00ba 0x175c51d409f87e6 0x17413c85af1c86 0x24353844504be))) (q (q (w 0x102403b858500ae 0x18ba02ec67902c6 0x66433f865101f6 0x11fc01886d5117a) (w 0x150c0eb8547013e 0x1741408d5d04fe 0x58c34780770cf2 0x11141d3805702ae)) (q (w 0x4400a844912ea 0x1a1202bc18d0812 0x18bc2b880fb0352 0x55c22483a7117a) (w 0xc424a868f09c2 0x6342ab854708fe 0x15c2048b3b065a 0x27e55a882080bb)))))) (q (q (q (q (q (w 0x102402e81d70889 0x17d44ac405d802a 0x9fe35e86e882c7 0x1fcc23e83690fe1) (w 0x104607d88bc87e7 0x63402e81731179 0x16ec61483688883 0x21bc12081e7033a)) (q (w 0x3cc47388e911ca 0x64401084110882 0x1bac38f86bb0ef2 0x10c21780770e16) (w 0x19e402b832d028a 0x15e0c6805d02e6 0x2132120c2b305fd 0x1740b6817300ae))) (q (q (w 0x5cc0b6884c80af 0x194c45e416d80ba 0x55c0b68173028a 0x1742048057155e) (w 0xa2c1b94057831a 0x37c0c9405d8036 0x1f2c5ec8a3682db 0x17c41258136831b)) (q (w 0x9ca204c3f71b26 0x356a208c28b00fe 0x18ec3744441930e 0x19dc31982fa88fb) (w 0xca435644a9863a 0x22242128b0f06be 0x201a25ec6c70e32 0x137646d884d1d5e)))) (q (q (q (w 0xdd2270cb11061d 0x2fdc3134557850a 0x11722ffcb2b075e 0x7c312460f823a) (w 0x7e0238135014e 0x31a053c3dd0d59 0x17ec17941358ac6 0x6941b0805c8c67)) (q (w 0x1b1c38c819f0eaa 0x7041c18acb065a 0x222c286890a80bb 0x22143aa85510efe) (w 0x202c0d387e48ca7 0x23c2338ceaf0822 0x1aec4f386710892 0xcb41c2870b0d46))) (q (q (w 0x19c60e083831596 0x9da33cc385155d 0x1b1451881db04fe 0x19c413fc9d30cf2) (w 0x7041c18acb065a 0x121c32946718e66 0x1b1c3dd868f110a 0x1db402e867104fe)) (q (w 0xcb44388073045a 0x7040de83831596 0x8dc110859480bb 0xe0c6638ed50b6a) (w 0xa3c288811e84ff 0x21f41d489d31426 0x22141c1876d192a 0x21c402e807319ea))))) (q (q (q (q (w 0x1b2329c189037a 0x331c0e98267029a 0x1cc329885104fe 0x21c40de83830382) (w 0x6941bb405d80ba 0x9fe0398870829b 0x1db40d08ae11215 0x9fc1c28383045a)) (q (w 0x6f4478805d0e6e 0x1e347b9890686ef 0xddc0de822d0d46 0x9fc442805d0e6e) (w 0xebc34b405d8d1e 0x17602e8870837b 0x9fe2d88b050032 0x1ff21bbc10f18d5))) (q (q (w 0xe945af438593a2 0x226c24945b19396 0xe9476646538b9e 0x16c2338cafd1396) (w 0xba63388afd05d2 0x1a338c8a11975 0x1aec0fb85c50112 0xecc21e46798e16)) (q (w 0x193434e46858112 0xfd61fa87348d17 0xbfa1dcc3b9107d 0x22cc430469783b6) (w 0xa0c11185868d43 0x322c19642238502 0x1abe50d8a388b0f 0x32a358c28515f5)))) (q (q (q (w 0x1ace24b80cb8cbe 0x2a9c1dd803109dd 0xcee19d86dc8777 0xcb235fc64f0ce5) (w 0xa3423e46c38546 0x13cc24d84f48d9b 0x29441e484608d9f 0x1ef42ac43c98012)) (q (w 0x1cec20044618e3e 0x54438f44018266 0x8c01283688ab3 0x13402786c88047) (w 0x1b5607d82fe8da7 0xcb214ec29d0659 0x7c6184237846e 0xb0c196401f8ede))) (q (q (w 0x21941d489248587 0x137a371c94312ca 0x260c386875b0952 0x137e36981908953) (w 0x1bbe19887db122d 0xcb2380cc8d0659 0x29fc3f8417d82fa 0x114c0014711919a)) (q (w 0x1c5663d84bc8007 0x1ba41968a9d0c75 0x217c24383408e2f 0xd0642a8a0d10ae) (w 0x1c7646783a9118d 0xf644638e9f1051 0x6d40d982768e4f 0x1cd61ec88288e63))))))) (q (q (q (q (q (q (w 0x32ea39bc76f1189 0x17642b4473b8446 0x12060a984808e7f 0x19c60fe86710e75) (w 0x19c239dca25165d 0x1f82338c71f01be 0x14145794755835a 0x2c3c324867506be)) (q (w 0x21bc4038bb3165e 0x23b432786c70f56 0x6a45128f428a0b 0x1c8c50488890a0a) (w 0x166447686e90dfa 0x22415b45058c26 0x12bc2e2871f0d72 0x2c3c1428479117a))) (q (q (w 0x222441581a91766 0x1c8c37e8a17170a 0x1c2c35d81f70dd2 0x3b123abc8e711da) (w 0xcb4046801d1986 0x1c2c35d88e10eae 0x141437e877b0df6 0x2a52282c8db11be)) (q (w 0x2f2c324475789ee 0x6a4699475991da 0x1d416882b68eb7 0x171438f86b900de) (w 0xd242824075965e 0x1d960fe86928ec3 0x174423483d1134d 0x32f4403477583fa)))) (q (q (q (w 0x1f8423681ad0f1f 0x1dd419686c7003a 0x21bc476876111ba 0x2eba3b0c50511c2) (w 0x11a43038ae10846 0x170427b88ed1796 0x14143488643078a 0x28940c744238ec2)) (q (w 0x27fc2b2418f9e3a 0x63c0d48807197a 0x3ec2348c19074e 0x141447688bd1796) (w 0x2364211876111ba 0x2dac338832c831f 0x141631086ac8847 0xcb431c857b0241))) (q (q (w 0x54417880cd0cf2 0x2f2450345658846 0x62c366832d0242 0x193c444856501be) (w 0x1bf43918a6f0846 0x236c47688e90dd2 0x108e0c788e110de 0x6b425781ab1389)) (q (w 0x1c2c26486bb0fc2 0x108c45e8bcb11d2 0x3902211c8df031e 0xc4c0fe847900ca) (w 0x1f8400e84c9065a 0x11e6474886f11c2 0x2eca2b2c5850241 0x159419684d9035a))))) (q (q (q (q (w 0x63c23cc8e908f2 0x15ee0c788e88acb 0x121c10881ab1e39 0x111c1a483a711ba) (w 0x2f2c26487e108d6 0x108c2b2857b117a 0x30ac25e421191be 0x22242c087730df2)) (q (w 0x238447383f70ec6 0x1ba439185990df6 0x1bf4476877b11b6 0x108e46f82110af6) (w 0x17ec555844b08b5 0xc94194836d1b7a 0x99c338876502a6 0x1b1c3c988e711c2))) (q (q (w 0xdb6374872313d2 0x18ec03d87551765 0xdb419684d9051a 0x238443788ed0dd2) (w 0xdb60c7842311d2 0x116e2c5858d0c35 0x2dca1b6c36d11bd 0xd2419788dd1762)) (q (w 0xa5c3f08d3107e2 0x2cbc26487130526 0x2f2c47486e90f22 0x238443788ed117a) (w 0xdb42118211031e 0x13413b418f91be 0x234366421183de 0x108e07d84a886db)))) (q (q (q (w 0x3852254c3a7094d 0xacc31345658eaa 0x28943c488ec8af7 0x181e565832c8b83) (w 0x189e514805b134d 0xf140d884e31325 0x6c64ed88d90c86 0x6ce0d982711129)) (q (w 0x63c2a4855b0b81 0x13c424a82aa89c7 0x1444087857915fe 0x35144f04511899a) (w 0x125427880df0326 0x156e0c48579095a 0x156c27b85770e95 0xcac587828511b2))) (q (q (w 0x1eac38c85110056 0x144638586bb0d8e 0x1f8403e84d70f81 0x11ec385874511b6) (w 0x1afc27b85790896 0x2c1c2db86c70f56 0x1744271851111ba 0x135e0c7858511da)) (q (w 0x21bc4748ef10d99 0xcb40c4c18911c2 0x4862c284d70242 0x1da26bc0df0b89) (w 0x1afa090c18f0242 0x1eac27b8b8b0b6e 0x100e2018b3a89c7 0x100c36384e311d9)))))) (q (q (q (q (q (w 0x2b9c2a18a9508d2 0x11e40c781210ba2 0x2cba090c18f00ee 0x100e51281211796) (w 0x1c7c437857b11b5 0x12bc0bd86b90b8a 0x100c19381a918ea 0x1dc090818f0a52)) (q (w 0x1b2c00f4327831e 0x6a43da86d9100e 0xd8433b842301f6 0x319c32788dd144a) (w 0x21bc4768bcb0362 0x13dc23485850a52 0x17442a18a9501de 0xc9c217850d031e))) (q (q (w 0x1e4474401f8242 0x6c651288ed11ce 0x1f7446e875b0eb1 0x7c0d88585064e) (w 0x7e0c780770242 0x2812090c9371265 0x1eb4270418f89ee 0x1b3c1d38a3703b6)) (q (w 0x23a0d8c6eb0ef2 0x112402183f1065e 0xc9e2178267192a 0x248a201cd1f0769) (w 0x16dc2fc844104d2 0x108e1428e7107fa 0x11e626481ab0fe1 0x1c1434e86030dc9)))) (q (q (q (w 0xca40d482b5144a 0x21bc4708bb3063a 0x18045ed821289c3 0x19d41af84b10a66) (w 0x2cc2708b2f0c92 0x1e8c3bd88890c72 0x1d3438c87ab0f76 0x339436386eb0dfa)) (q (w 0x193c43788e511ce 0xbe2db802e8963 0x12c600f84b111d9 0xeea141c2830659) (w 0x26fa1ddc5690aba 0x12ec22344e183c6 0x14460d3884289c7 0x1a9c51080431159))) (q (q (w 0x99c20c8327011e 0x3d7c41d408f885e 0x12440ce8752864f 0x14ce0d58a248923) (w 0x1da20cc4190659 0x11a43c7455b8962 0x15dc502455d8352 0x3fc0d484f7100e)) (q (w 0x30222bbc6c711b2 0x34641798293052e 0x15dc47481890bf6 0x2394470842f00a2) (w 0x1c64444879311ce 0x54c78e88ed0d8e 0xa64661418991be 0x15dc47485fb1a32))))) (q (q (q (q (w 0x3c740c488db0776 0x239c47288ed11b2 0x12420c4c6c70f26 0x349c19785370a96) (w 0x843b3808307ee 0x1c7c38586bb0322 0x1f340d888e88043 0x8446d8aa70a3e)) (q (w 0x62438f819101be 0x237c473870b0d76 0x236443788ed11ca 0x8626684b1003e) (w 0x6f40c5875b1785 0xfc4698418987ee 0xa6460487e10bea 0x346c68c8293052e))) (q (q (w 0x236c2ae88e90bf6 0x1e4c78e81530312 0x23b444488df11c2 0x20aa0c4c6c70e32) (w 0x94c40389290352 0x11a423287cc8363 0xcb414c808e84a7 0x23a42fd8d1b1a32)) (q (w 0x3e40d888db04a6 0x62438f819101ea 0x23b447288df11ce 0x1b1c3c988dd10de) (w 0x1bf43bd870b0d76 0xbea010c01f0042 0x1ab2047c2271762 0x3dc31082b709c2)))) (q (q (q (w 0x23e0a98151011e 0x23c38f80e9084d 0x22241f68a2506be 0x239446f88bd1796) (w 0x1c34470886f11da 0x7c36387190dd6 0x12f200fc4b10042 0x2042e483dd1906)) (q (w 0x8636387191112 0x10f4209804f0801 0x156c00f404f8192 0x163c2c6869c803f) (w 0x32615183fc811f 0x250a0a8c54905ad 0x10da0c4c95f1656 0xebc29b81bd1756))) (q (q (w 0x3b340168a528363 0xf7c41b860907ca 0x178401e42278b9e 0x1af4398863a807b) (w 0xb5e2c289ce856f 0xcbe18c829706e9 0x18a215dc3330575 0x144c1d143bb81b2)) (q (w 0x22ec27843a3898a 0xf7e4e585b1074a 0x76c24985b70881 0x239c64582810472) (w 0xa8e03182a310e2 0x200a1fec51319b1 0x27241874401866e 0x171415e80df0f0e)))))))) (q (q (q (q (q (q (q (w 0x1bac3bc870b0d76 0xa3c28b811e857b 0xa3e00780191426 0x2a841b7847f16f5) (w 0x190c284853c8827 0x2dc2213cae70b32 0x186449244918cbe 0xe4c1c1824e8963)) (q (w 0x2bf432c43898712 0x138623689f4897b 0x1bac3868d6505fd 0x3cc1fa83b48a13) (w 0x4121fac0fb01ee 0xbfc04382b30562 0x144e375870d0b8a 0x13412381650de9))) (q (q (w 0x3dc0c581770f52 0x2cac46d424781e6 0x1f8229ec8e511be 0x1c2c35d88db13aa) (w 0x40e25081028ab7 0x1d0220ac4151085 0x157646d87e108a6 0xe342cd8453086d)) (q (w 0x239c2ae87e107ee 0xe3647488df11b6 0xcb20e0c1c1038d 0x99c10141c783e2) (w 0x7ee0fd832c83e3 0xcb20ffc1ff0659 0xa8419642038502 0xa8613382a88503)))) (q (q (q (w 0xcb211ec23d0659 0x7d419641fd83fa 0xa7e14f832c83eb 0xcb214dc29b0659) (w 0x8e4196427984f2 0xaa6170832c8473 0xcb2102c2670409 0x99c52942e187a2)) (q (w 0x96612c832c87a3 0xcb221bca8b0659 0x99c556455d9922 0x15ee65f832c8aef) (w 0x333a2cdc267198d 0x18419645b184ce 0x170668b832c80c3 0xcb20c2c1850659))) (q (q (w 0x35fc19645e19afa 0x18261338c1c8beb 0xcb230ccd110659 0x329c19646599452) (w 0x19e61338e088ce3 0xcb2365ceab0659 0x99c50a46cf9b5a 0x1b967b5832c8db3)) (q (w 0xb1a37acf690659 0x15fc19642c784ce 0x14ee29d832c8aff 0xcb237ccd2f0659) (w 0x9fc19643cb8796 0x1c164d4832c84ff 0xcb23a0cac10659 0x287419641d983b2))))) (q (q (q (q (w 0x15d62ba832c8e97 0xcb219ac3350659 0x2edc1964753979a 0x1d663ae832c8eab) (w 0xcb22c9c5930659 0x165c196475b9be2 0x9ee133827a8b2f 0xcb20e6c2670399)) (q (w 0x7cc19645df8bbe 0x1d765e3832c83e7 0xcb228ec2670a39 0x3434196476190fe) (w 0x10a613384288ecb 0x15820bfc17f0659 0xd74196456184ce 0x306060832c86bb))) (q (q (w 0xcb204bc267012d 0xb419644d389a6 0x1dd65ae832c805b 0xcb23c7ccdf0659) (w 0x3d6c19644eb89d6 0x396072832c8f5f 0xcb2349c6930659 0x99c02246a58d4a)) (q (w 0x97e12f832c808b 0xcb2133c2670e2d 0xb5c19642238446 0x1386270832c85af) (w 0xcb2284c5090659 0x189c19644018802 0xa8e151832c8c4f 0xcb2031c0630659)))) (q (q (q (w 0x154405040c98192 0xcb600f884c8143 0x1b0238bc2850405 0x76c14147b38532) (w 0x1ee60cf8a248f6b 0x162431c47bd965e 0x68c403458f8b1e 0x6a43fe47bf8636)) (q (w 0x2dbc2db8ca08f83 0x13c41d3847f0b4e 0x1c4c17f80df09e6 0x11fe37587790dd2) (w 0x13823e5c31b0d25 0x1cfc19f44e18d86 0x2894515473f835e 0x1f360d1819f100e))) (q (q (w 0x175e2eb8abd16a9 0x18ba3e7c28d0c35 0x1ecc58747d1874e 0x16e44ad47b38f7e) (w 0x1f8e18d88168b73 0x6a47268a250d15 0x1a2e189831b100e 0x1a2c2648cc30e75)) (q (w 0x239c2fd86c70f76 0x1a2e42688e9003e 0x1a2e34587b311d1 0x8fa0d9c1b50365) (w 0x8fa39dc5fb06be 0x1b1c18a835f0f26 0x1f0c14684d90f8a 0x114c2f684388f67)))))) (q (q (q (q (q (w 0x10462088cd100fe 0x66a04ec09d0e15 0x1c642ab43bd877a 0x155e5ef85cc8873) (w 0x173611782871361 0x19e42b0821d098d 0x137a10ec5cf0b5e 0x1be37489af00de)) (q (w 0x59431082b30d71 0x1ab43c38e6503d6 0xd6c1af8b95038a 0x1de4363871906e2) (w 0xa4432041eb8dd6 0x122c01180690a6a 0x55c73b80fb1862 0x18e431e864d0dba))) (q (q (w 0x1ba438989af05e2 0x1a603786eb0f46 0xdc4587835b0a41 0x1bac3bc86c70e32) (w 0x131e18c8e7e8523 0x1f8474a806f03d5 0x184c1b88a250356 0x21bc36387190d16)) (q (w 0x7c33588e711c2 0x3c74796846080df 0x148c16588df11fe 0x2894212828508e2) (w 0x1bc18d88070352 0x7c46c8ce511ca 0x1a20f5c68b109a 0x6b43f0855b05ea)))) (q (q (q (w 0xc4c18d880703d6 0x21bc426801f00de 0x1a64728ce511ce 0x1a2037c7b907d9) (w 0xa742e540698f9a 0xbd61dd897c83d7 0x6ac25780750fc1 0x1a41b88a250352)) (q (w 0x12b203ac6c70e32 0x39342488a2502a2 0xc6c40381a90a46 0x1a400f80750626) (w 0x1a2c46c86c70f76 0x28943df8370803f 0x1c6400f884d033e 0x303c61d401f8d8e))) (q (q (w 0x12ec2718445074e 0x1c6403788ec80d3 0x141a037c32d0d8e 0x4e41ef4075972a) (w 0x130c28782e90ade 0x184c2a681430ca6 0x148c35b41398b9e 0xa140168151961e)) (q (w 0xbc42c282c70272 0xba6345801f00de 0xaac14281510079 0xba41f587470926) (w 0x1bc2e786130a9a 0x2ef200fc68b003e 0xb409c406f8b9e 0xb62c282950a1e))))) (q (q (q (q (w 0x15ea09cc01f1179 0x2b9c02b85f51382 0xba6275859282a3 0xe663258399084d) (w 0x143c3bb8a030f29 0x1f845d984c88777 0xfe2213c1a511d2 0x31a248c1150942)) (q (w 0x17542658301060a 0x178c1f385e506de 0x15142a0853f0af2 0x12443538e570a62) (w 0x1a4402b805f0af6 0x15e200841915ce 0x109a1b7c139065a 0xdbc0d1813900ae))) (q (q (w 0x111c287803880af 0xc4c22585b70d0e 0xa642648aab0c36 0x17ec51281ab0fc2) (w 0x238447388e9096e 0x1b1c3c9866b10de 0x4e402b832d0832 0x1ebc28f8cf08073)) (q (w 0xdbe57384a30236 0x16c1f3c3c312f9 0x28941b786a71ae2 0x15c01c819f02a2) (w 0x1d6a01cc1390832 0xab479385c10c8e 0x189c11c8d310d4a 0x7f4141805f0406)))) (q (q (q (w 0x66a01cc0390272 0x15e1fe83a517a2 0x66e4268e150b89 0x8e6348850d0595) (w 0xdbe01c842f065a 0x4e420c81510d21 0xa74174415186de 0xe4174c6f50026)) (q (w 0x32e24e80ca86df 0x12ec0f5817d002d 0x35400c82c50196 0x3541b7887100ee) (w 0xe2065c0b700ee 0xe40a880cb04a6 0x310402f40cb8272 0xe406581fd0506))) (q (q (w 0x112c58040398272 0x32e14587e080bf 0x1f820a8cab9049d 0x68c0d28bb3111e) (w 0x1f82162c32d0072 0x1ba433784250a66 0x2384474884d051a 0x106601c836f90de)) (q (w 0xef2213c2d50e75 0x542338447007e 0x1f842368bbc807f 0xe443788e1003a) (w 0x125c18184f0877b 0xe9432f86830d66 0x33642d943038742 0x7421d0c4691316))))))) (q (q (q (q (q (q (w 0x743f081ab0846 0x21bc47088e711ca 0xb1403780390832 0x11820e8c41908d2) (w 0x3cb478e88ff0a32 0x6040d582a708e6 0x742ed85d90fc2 0x21bc09c80d5077a)) (q (w 0xb1416588df11c2 0x106401c8ae703a2 0x2ca431f8c5e8303 0x60456984750a06) (w 0x1064162813903a2 0x46422e4181909a 0xc0c22f8cf08233 0x46c2518d8d0c62))) (q (q (w 0x1a620e8c0b7099a 0xe40c088e9033e 0xb142178238854f 0x7444124239854e) (w 0x8e409c80b708ca 0x60400f82a708d2 0x18fc68141d1858a 0xf441508d7b0436)) (q (w 0x2b4c1f28239034a 0xe40e882a708d2 0x236c01cc181058a 0x7f443488628303) (w 0xe4031811b0f16 0x746535843a80c7 0x86e01c89ed00c5 0x236c47283910fc1)))) (q (q (q (w 0x29340d2803911da 0x12c440e42398d46 0x3cf43ed42a7922e 0x122415383af0312) (w 0x8e611c832c8313 0x61e11c81870659 0xfe452284950e49 0x15243bf42398a1e)) (q (w 0x104c4158477168e 0x1f844738ce50356 0x143c42688db13aa 0x1b1c3dd86e9135e) (w 0x8e406f86eb0f46 0xe40c381390802 0x217c4ea87f28473 0x209c1d386aa854f))) (q (q (w 0x4e428783f909e6 0x2cb442642c5830e 0x12ac57587248597 0x143c16581ab1626) (w 0xb1406f81150072 0x61c09c86e9135e 0x289463442398472 0x120c0bd83dd082e)) (q (w 0x17fc023808909fe 0x1c7c2e28bc30c5e 0x2fdc0d68e15100e 0x236c00183af0fc2) (w 0xe443788e1109a 0x1c8c35189d711ba 0x1d7c36387bb0dd2 0x239411c85290e16))))) (q (q (q (q (w 0x14f42fe85648007 0x275c46e884d11b6 0xe4385875f0d46 0x23a447280030472) (w 0x7c10d88bc8007 0xc8c730421b8006 0x2c3c21281ed04a2 0xa64229872f19a2)) (q (w 0x14940d288070fc2 0x33942d185b70b7a 0x22f446d83af027a 0xe400f886f11c2) (w 0x1a8c4cd89d7149a 0x61c10d88dd0006 0x694001413d91ca 0x280c522872483db))) (q (q (w 0x100428780630236 0x13dc56b8b0e8237 0x1f845b182991ca6 0x1e4c01c88db11be) (w 0x45c115421b8d8e 0x46c10d88dc8457 0xc0c3813903da 0xe47488e5027a)) (q (w 0x144107411b80ee 0x1f412d413d9046 0x237c3f088e70532 0x13e401c884d11b6) (w 0xe402885a1027a 0x6c2001c11b0006 0xfdc4d18f1d089a 0x236c46f88e70356)))) (q (q (q (w 0xe443788e1109a 0x1c2c3b386a313ae 0x46c196800311ba 0x1a8c4eb878d071a) (w 0x2394474811b0072 0x6940c188e88007 0xc0cf8a25084a 0x46e0d2836f0007)) (q (w 0x1fc215859f04e9 0x236c47287e11ca6 0x275c54e8a4d0072 0xc08d86a313ce) (w 0xa643cb400391d2 0xe446d87e111ce 0x1b1c38c89e90a66 0xe47480030272))) (q (q (w 0x1fe08581fb061d 0xc3a028c05101fd 0x3fe0ed87ad09ae 0xe446d8d6311c9) (w 0x1a8c212899b01fe 0xc7c2db8a2511ba 0x6a409c83390a4a 0x10a418740ff865a)) (q (w 0x37619c851701ba 0xe54085c5d90f31 0xc01c8b470b22 0xd643f0411b8a1e) (w 0x143c0d5811b0896 0x1a8c4eb86e9135e 0x124415181ae827b 0x10220c1c32d0006)))))) (q (q (q (q (q (w 0x2cb40fb808901c2 0x33940c188df1d8a 0x3fc01588e511ce 0x1dec37489af0272) (w 0xcb40c0813d0dfa 0x38403b805081c3 0xcb428780030072 0x3862aa819a80a3)) (q (w 0x18ac1d78c650405 0x38436188e508f6 0x23740c086a31336 0x14602880ff0006) (w 0xaac256810b0b21 0x143c0018039092a 0x3b14225811a81c3 0x1aec0c0808d094e))) (q (q (w 0x37c27983a70e16 0x143c028803910ce 0x38424f410b865a 0x219c06f83f90216) (w 0x38601c8051065a 0x42e38586bb09b9 0x237401c805101fe 0xe4085405181c2)) (q (w 0x37207fc8dd01c3 0x213206ec7fd18f2 0xb5c09c405180a2 0x1f9a085c0030b9e) (w 0xe9c39081930d5e 0xc4c1fc84ef01be 0x2264225847b1a8a 0xe8c2878b471d9a)))) (q (q (q (w 0xcb4028810b0072 0x4e429280ff0006 0x14419685cf0216 0x11d41ec40ff8006) (w 0x14ec0be81af0a06 0x148c1f585cf003e 0xc3a382ab007a 0x148c46e80e1065a)) (q (w 0x1d1c155803d0a1e 0xc028832d01fe 0xf60cf801f909a 0x67c5128bb3165d) (w 0x7a028c01f0346 0x2cac40b40e18346 0x1bba07fc80d1022 0x1e2a08dc70b0ebe))) (q (q (w 0x4e41158d3d02d2 0xaac0f5413d803e 0x143c15d8a03002e 0x4e4200800300c6) (w 0x662031c051003e 0xaaa09ec01f027a 0x16c31485471b82 0x25f4183854300a6)) (q (w 0x1094142820308e2 0x65c3a581d90666 0xd9c512813d0bea 0x4e420080030072) (w 0x14e028801f007a 0x2d8c1d7812d0129 0x239429e880711ce 0x1d7c01c87e111be))))) (q (q (q (q (w 0x38400f81a50e16 0x18c029818111ba 0x109201cc0510216 0xf40d28a250196) (w 0x178201cc039003e 0xc4c3de403d8e9e 0x1dc06a82e9007a 0xc02880390272)) (q (w 0xa2c3604003803e 0x67c5128003084a 0x1a3c001c8d9003e 0xe60d0895e803f) (w 0x259433e87a119e5 0xf636387ab119e 0xa01cc03912d1 0xafc00140518572))) (q (q (w 0x16e1b1800280a7 0xa031c3510005 0x5bc001407782e6 0x3560b580028197) (w 0xa070c34d0005 0x56c001410b82c2 0x4e61a98002825b 0xa09ec1670005)) (q (w 0xd54001415b82ba 0x1ce039800282bb 0xa0b0c34b0005 0x8f40014167846e) (w 0x5ae1a7800282d3 0xa0b7c2c10005 0xd9400141738476 0x60e50780028303)))) (q (q (q (w 0xa0c3c2a90005 0x334c001406180c2 0x65e68080028327 0xa0cdc1e50005) (w 0x13a400141b18dce 0x7ae6f4800283cb 0xa048c0910005 0x1b6400141ed8d96)) (q (w 0x86e7a58002841f 0xa115ca110005 0x3d8c00142379492 0x8ee4e380028473) (w 0xa11ec4cf0005 0x1d0400142519ec2 0xa8e532800284b7 0xa154c5750005))) (q (q (w 0x26400142b9866a 0xde01b80028133 0xa15fc5970005 0x5fc00142298452) (w 0x36006800282ff 0xa160c35d0005 0x134c00140c18182 0xb2e3c78002858b)) (q (w 0xa16bc3cd0005 0x1b400140e581ca 0xc0e276800280db 0xa18fcf390005) (w 0x10dc0ec4003800a 0x2b4676863c800b 0x2592191c0f30156 0xa7c0f9432d8cb6))))))))) (q (q (q (q (q (q (q (q (w 0xcd6307800c83e7 0xd2e19b81c70131 0xd366768dc30c6d 0x80a1a7cae912bd) (w 0x243455943519f12 0x2c1018035147a 0x1e41f688d086a7 0x5c44df88cc86ab)) (q (w 0xd760d088cc86b3 0xcb4492839d12c9 0x231c7b988c2865b 0x3dcc4904363919a) (w 0x212a1b2c95b127e 0x249c49f43678f22 0x1e045b6436f922e 0x24ca1c6c62107ea))) (q (q (w 0x51c3c343919526 0x42c0ad81ca828f 0x5743388b74872b 0x35c40f281690eb2) (w 0x2dc1a581ed03b2 0x32406c897c873b 0x117c67440c98d86 0x1c042ca833300ae)) (q (w 0x111a1d1c34b0506 0x15f41decbbd12ee 0x59c00182c4879b 0x15f434284088007) (w 0xf760fb83d187ee 0xd401980610331 0xd60bf8c951ae2 0x8ec0c1892910f9)))) (q (q (q (w 0xf9609e80d5028a 0x66464a80331ae1 0xc7a1f5c2d702fe 0x662200c0370456) (w 0x1782209c1691cc6 0x263c0ae4237846e 0x8ac0c38037050a 0x10665b086a0882f)) (q (w 0x10a64668a3711a9 0x10ae42e81a110bd 0x75c2f184bf0889 0x24f20ebc4990936) (w 0x34da21bc93b0342 0x10a40b8831d08f2 0x1e420b8c6a31336 0xe9c0b881db0e2e))) (q (q (w 0x1c6401c83551172 0x8b401e835d0d8e 0x5c600f82c500ce 0x10a60ab85710911) (w 0x194401c87910e4d 0x55c21481ad007a 0x22e414283a7078e 0x1d7c3b3817106a2)) (q (w 0x5a4116801f0e16 0x884101417184a6 0x160a110c4931ac2 0xd5c02982ef01a2) (w 0x142c08680cf0626 0xa041f08375084a 0x1c640b48167050a 0x10dc49f40d18d8e))))) (q (q (q (q (w 0xd460b48352821b 0xf409085fb06c9 0xd4e351878d045a 0x217c4298f7310ad) (w 0x1904743436590ba 0xf1e1f083750352 0x8821f0c6c70e32 0x5c41a983e1050a)) (q (w 0xa0a0b8c01f02ce 0xa141e343539f12 0x1ffc1ac81db15f6 0xd541ab815d055e) (w 0x1b1c38c82c1007a 0x1a8c4cd86e90e26 0xd560b886eb0f46 0x297c54a879101dd))) (q (q (w 0x22a21acc4690a5a 0x231c1ec882907a6 0xa041ac83670f22 0xd544be82850d86) (w 0x5c600f81710582 0xd561ec8a731051 0xbca1acc36710c9 0x217c42988571a16)) (q (w 0x3b3c0a5873485e7 0x55c2e281911862 0x230a1b3c70b0d76 0xf644678829170a) (w 0x5c403943c7918e 0x233c1ae88d082e3 0xf86215886086bb 0x1fd43f981a10fe1)))) (q (q (q (w 0x10ae06181068343 0x5c21b1c363119d 0x1e446844378272 0x219221dc8d5119e) (w 0xd4c2ae44198832 0x7c21b835382fe 0x1144334879088bb 0x1c7c0c884af035a)) (q (w 0x10dc0b88145078e 0x117438587670d76 0x1b1c3d58419003e 0x81c0d481748833) (w 0x25f41e98281095e 0x1c7c0c885870506 0x5d638586bb028a 0xd0462b844b1a41))) (q (q (w 0x17e412582330092 0x152420d8485091a 0x3dbc50685370be2 0x214c42b855f06ca) (w 0x5d442c885d10be 0x1a8c3b3878d0832 0x10dc00f845d0e16 0x5c60398171028a)) (q (w 0x55c65c8ba30e3d 0x81e54b835482eb 0x4c64328b610261 0x214a119c88309c9) (w 0x2bea125c85d0682 0x1c4c2e283d30d2e 0xf1c25783418dd2 0x8ca1e9c70b0ece)))))) (q (q (q (q (q (w 0xf841ae848701f6 0x5fc385875f021a 0x2ddc0d7423382ae 0x2d1c1628c2708d6) (w 0x132c332839f0982 0xde43ca85390cc6 0x584119850f0eee 0x5fc116816702d6)) (q (w 0x7c1a98171003e 0x102c2608378835f 0x38e287876b01c6 0xe6c3cc83e30e79) (w 0x143c0718591168e 0x2cac1d4895881c7 0xdca119c10d0722 0xa1418a83191b7a))) (q (q (w 0x8cc116897d0afe 0x5d41b380fb008e 0x1c2c3af8a17078e 0x1ca40ab86e90e46) (w 0x29bc0b881af01c6 0x38c125801f0dfa 0x6be00f8171035e 0xf8e0ab81750f6d)) (q (w 0xf8a205c13906a5 0x6bc0a2840b01c6 0x7c0b886fd142e 0x33c0eb8c26835f) (w 0xd4c28582c502d6 0x9546cb83f886a7 0x2fc439f843f06a6 0x7c2878777168e)))) (q (q (q (w 0x5f4270817f0596 0x5f60d7817108d2 0x95623487491529 0x5fc0ab88830f35) (w 0xcc442b435389ee 0x3bc29183530ae2 0x5fc00f825509ee 0x5f40ab81af02e2)) (q (w 0x25f41a8870482fb 0x130433f8b150c46 0x33642c885731146 0x1a2407f417f8a1e) (w 0x9e40ec87cb0cc6 0xcfa0ecc2810c46 0xa0431185950cba 0x956165897d0506))) (q (q (w 0x76c07f831b1c41 0x353c0c282030cba 0xb2c155825503b2 0x1ba4389870b0ebe) (w 0xa9a0ecc11b09ee 0x115c2db87110e86 0xbd421f87990d86 0x1aec66c81d90af2)) (q (w 0xf1c351899b0e16 0x46c27b86fd142e 0x92c1b381750316 0x7c0d7817f02ae) (w 0x5c6039817d02e2 0xfaa01ac2d70069 0x8aa0bac171003e 0x81a0bec2d719f6))))) (q (q (q (q (w 0x186407f8285170e 0x55c0cc857b01be 0x1ba4391870b0ebe 0x5f416b8175003e) (w 0x5c40d1807302e2 0x9343008ee882fb 0x3dcc09082b103c6 0x3a5c35c82fd161e)) (q (w 0x28ac18d8a2f1a6e 0x3fc1b184ff09f6 0x157406f822d0236 0x1c2c3af81570332) (w 0x1a8c3c686e90e26 0x28ac406411b85ae 0x2c08d41219d2e 0x1cc0cf81a302fa))) (q (q (w 0x46e0b88175003e 0x278c77384331c01 0xd20bacef31c36 0xd608d81710196) (w 0x2b6457183f70971 0x20d46608b1e82fb 0x1d9c090817d02ff 0x48637487230e16)) (q (w 0x5140ab88c50346 0xd43858767025a 0x5c416b811b0196 0xc7c185403580e6) (w 0xa140c28187038e 0x60459784250626 0x46e19a835700b6 0xd1c0eb80d3018d)))) (q (q (q (w 0x86c08a8813038e 0x5a40d4807304fe 0x35c401a8335058a 0xcd400f816902d6) (w 0x39dc40c4171806a 0xac4078811102e 0x61c14283750656 0x3040ae82af063e)) (q (w 0xcd408d81a902e2 0x1e8c3748723003e 0x46e01a80730dd6 0x71c06382e70a15) (w 0x37c13f821b03ae 0x52c38f8d711a9a 0x5ac162810d07c2 0xcd4116816702d2))) (q (q (w 0x1cc08d83b9003e 0x3674015414b806a 0xd5c59783130656 0x10140ea417182ba) (w 0x61c183800504be 0x5c4028831f0506 0x6160608035066a 0x5740d7c35707cd)) (q (w 0xca4604879c83ab 0xfc416a8a2f1a6e 0x1a9c2128375048a 0x10c0c38285000a) (w 0x1ca40ea8051063e 0x46c0a580c1030a 0x1ba437587230f46 0x7c01a8073066a))))))) (q (q (q (q (q (q (w 0xb141dd8d70800b 0xd4039833502d2 0xfe418282228237 0x1e5408386870cc6) (w 0xeec3bb83790bca 0x41e1a580730a1e 0x41c0a5c3351ae1 0x61601a8005003e)) (q (w 0x5740c2825d030d 0x41c1ce811b0696 0x61601a8005003e 0x75e14183010fa9) (w 0x1cc002811b030a 0x35c2002c01f006a 0x5a4162850b0576 0xd41a5833502ce))) (q (q (w 0x10fc18f8ca48237 0xcd428787770746 0xe8408d80c908d2 0x52a064c03500e6) (w 0x46e01a80730742 0x32408d846505c1 0xd4002846904a6 0xee40d581a0800b)) (q (w 0x96c1898b1f0992 0x1ba439182b9023a 0x6343f8411d806a 0xf4469b41858ff2) (w 0x13240c281ab145e 0x4540ed8313165e 0xb1405282510436 0x266c3c681f7023a)))) (q (q (q (w 0x1c2c35186bb0e8a 0x1408683e10722 0x5a4116801f0572 0x1fa208ac073006a) (w 0x114c36b411d87d2 0x1e449a418580fa 0x96c06f8189125e 0x1d7c0398b2f0626)) (q (w 0x24da03cc0350e16 0x7142978d2b0bf6 0x92c03c835b06be 0x1e3437d870b0d76) (w 0x1bac3d187290d46 0xc4c349407980e6 0x195434d418d8616 0x1b5c33086170a96))) (q (q (w 0xa5c61580790112 0x1bec36387bb0496 0x1e8c39486a30f1a 0x24b203cc0730dd6) (w 0x37c0c4892f07a2 0x1e41ba831304b6 0x1d7c3a280a5083a 0x1a8c3c686e90e46)) (q (w 0x92c38586bb03ee 0x1e6166803500e6 0x1e40c4c1fb0375 0x59c0c681c702ea) (w 0x1ba41c8810d02d2 0x45403986a30f1a 0x1415c801f045a 0x7cc08e4079806a))))) (q (q (q (q (w 0x1e415781e5063e 0xe4437587a3030a 0x5a408a80730496 0xae4002822d02ce) (w 0x218a03cc01f006a 0xcac015807f021e 0xc1c431407f8626 0x2c3c1428afb03f6)) (q (w 0xb040b8816f00fe 0xa6c0f2407f80e6 0x7ec18f4115853e 0x47408a818715f6) (w 0x75415788eb030a 0x1bac3d1807f0496 0x1400f807900e6 0x24b203cc0350572))) (q (q (w 0x8cc086892f07ba 0x1aec3a2875f0f1a 0x1c2c35180df003e 0xaec18683e10722) (w 0x79405280730666 0x8b40b380030a16 0x1e9203fc0350696 0x6341898d1305d6)) (q (w 0x5741ab86e9165e 0x1f5404c410d80e6 0x5c63588b0e822b 0x1fc03981d70219) (w 0x16002803500f2 0x59c0e382791ac1 0x1fe0c686e880f3 0x1fc02885df0441)))) (q (q (q (w 0xd4002816700f2 0x10941428f4080f3 0x177c4be407f86ae 0x1fc0ae810d80a2) (w 0xd400280790dca 0xbbc33182aa80f3 0xc3413c80b50c52 0x5ac0b083330132)) (q (w 0x59c001850b01b2 0x7540bac0350696 0x5d4086800500f2 0x1601a800500f2) (w 0x1203cc28517e5 0x28dc69b41858272 0x1640858449074e 0xd419a82b90376))) (q (q (w 0x35c20c6c1db0182 0xc4c3e484f709e2 0x4405d80c303d6 0xf9c1ab8061031a) (w 0x7c351899b000a 0x6140608035066a 0x2c3c38f8c6a831b 0x218c14280df021e)) (q (w 0x140a2803512fa 0x2ec368410f830a 0x25f205dc005021e 0x1c7c06f830d00f2) (w 0x2ec087c24b00f3 0x140a2806103f6 0x6343748723030a 0x1bda0d0c035003e)))))) (q (q (q (q (q (w 0x7ec14141c794da 0x5f4494892e83af 0xee4431836f08ae 0x75c18f80770216) (w 0x6140a2871f01be 0x1a8c4cd870b0ece 0x71c0c6800502de 0x1cc01a81a1055e)) (q (w 0x1ba4391807880ef 0xe9c60c80ba80f3 0x2834346836910aa 0x217442b886510be) (w 0x7c0ed81fb00f2 0x1cc002814500c2 0x43401a818500ee 0x1de01a818500ee))) (q (q (w 0x7c08387591ae1 0xd403b8005066a 0x7c071810e80f3 0x514374872300f2) (w 0xd403b8185000a 0x1e6002806300e6 0x11a40648b250235 0x2ee03c8077000a)) (q (w 0x30c2b383050325 0x30e1fe8573079e 0xc3438083330b29 0x30c125871f01be) (w 0xd2c0a2806103f6 0x2ec031801f00e6 0x1403b807902ea 0x104c01a4005806a)))) (q (q (q (w 0xcac1e04061800a 0x5741ab8b2f06e6 0x1c8c0d281a30572 0xb0401a80050dd2) (w 0xc1c141406380c2 0x184031831f0456 0x18e00280351f16 0x6240708e630621)) (q (w 0x18c03bc0d5027a 0x52a03cc035000a 0x2ee06a80cb05ae 0x4f40c480790505) (w 0x1401a806301aa 0x1b9403f815c80c7 0x18601a806300c2 0x18402882e9063d))) (q (q (w 0x18c00280351f16 0xd4002807700a3 0x60c30889d280c3 0x1d9c03082bf077e) (w 0x4f40c480bb0e16 0x1cc028814501aa 0x1416b803500c6 0x105c189823680a3)) (q (w 0x104c0ae8357165e 0x186002803500a2 0x14400284010069 0xd40028f8b00c2) (w 0x624189817080c3 0x35409e82370006 0xd4002805100c2 0x2d2c1f689428007))))) (q (q (q (q (w 0xee409883610876 0x10a477582fc800b 0xf640d4857118ea 0x1d7c3918713000a) (w 0x55c38586e90d76 0x7c2c280030fba 0xb12028c073006b 0x18600185850586)) (q (w 0x13f43f386330fd5 0x6ac58f83b880c7 0xc743c884c900c6 0xf1c19686e90e46) (w 0x8b4033801f05e6 0x1a8c3c6870b0ece 0x146039806100a2 0x1860c0805b0b29))) (q (q (w 0x5ac028c05103a9 0x1f7c14c877c80c7 0x6b42144077918e 0x93c1d3870b0ebe) (w 0x61c032803f0736 0xc3ee81c10592 0x3ec59e40798b0a 0x16143ee81570ca2)) (q (w 0xf6403b882880ff 0x5c0f6806700fe 0x17a40ed807900a6 0x1d54060801f0eba) (w 0x18c02882af0006 0xffc17c40778b0a 0x1e60c38285040e 0x12ac1e980df0b7d)))) (q (q (q (w 0x1e403286510682 0x1c4c15781c10592 0x17a40ed82c30dd2 0xbe203cc5850006) (w 0x2f427880ef0486 0x1c4c1578079018a 0xc2f481db0dd2 0x3ec60040798b0a)) (q (w 0x141ec82f905fe 0x17a40ed807902ae 0x161402882af0006 0x1c2c35d8063003e) (w 0x1dc37487130e46 0x140fa8282800b 0x1603980630006 0x22e2028c9f706e1))) (q (q (w 0x16ac45c4063878a 0x59c24980778406 0x149c0a08ea080f3 0xe7c2108583095a) (w 0x6c43118445081e 0x1034031807904f2 0x5a400f80d902c2 0x16140b387610a16)) (q (w 0xb140298003000a 0xc3b0850b0eea 0x1fe2c28167000a 0x1aa05dc71d1185) (w 0xd0c44882ef044a 0x34c0d581a90ad2 0x3443d5814e817b 0xf2c16281670d8e)))))))) (q (q (q (q (q (q (w 0x2f2061c5850006 0x59c3b0850b02d2 0x1406c840d02c2 0x161400183cb058a) (w 0xc7432780c2817b 0x22dc41440c3800a 0x212c46788c3118e 0x250c45b8842818b)) (q (w 0x3264328965124a 0x1fc05e80c50186 0x1ac06b40bd803e 0x193c2a9846f0556) (w 0x6a42b48c750356 0x38843d6836680d7 0x1e4439187130262 0x1ac062831d0dd2))) (q (q (w 0x103405e81570dc6 0x142c00f80d902c2 0x59c00280030ec2 0x5ac03f858502d2) (w 0x1fe13e800280d7 0x2632030c0610505 0x1ed402840bd853a 0x370c3334051863a)) (q (w 0x7c02888c71052 0x29b452d882080a3 0x752061cc0110ae 0x1c0409340d180d6) (w 0x1ae206bc0030ea6 0x6a41ec8c75095e 0x19245a1809481b3 0x29b442987d716de)))) (q (q (q (w 0x3004432885f10ae 0x1fc157858701b2 0x14068806b003e 0xbe40ed8afa812b) (w 0x1ba43c88713050a 0x25406280c9063a 0x34400f82af00fe 0x2a1a03fc00500d6)) (q (w 0x3ec17f89f30e32 0x61c0ed828507b2 0x35c02981cb0506 0xc3aa8157055e) (w 0x1c3c3e040958182 0x254425885714da 0x25f204ac0c102ae 0xc7417d89f30872))) (q (q (w 0x14464380c981f6 0x20841b080c280a3 0xabc060809500a2 0x32405d405182ae) (w 0x215c536842c812b 0x55c02886e3012a 0x344157801f00fe 0x16039806b000a)) (q (w 0x14642b855115b1 0x312035c1390009 0x70203fc6e90f96 0x256001815b0216) (w 0x254060c6410771 0x55c1e5897d050a 0x140a280030e6e 0x1aec00f858500d6))))) (q (q (q (q (w 0x30e01a870b0ece 0x24a41e580951041 0x215c42987b702ae 0x1c2c3b380c310be) (w 0xc2c2801f006a 0x25f201ac005028a 0x444141409580d6 0xc035803508d2)) (q (w 0x24944948842806b 0x3143c889651286 0x42c3aa857a8187 0x25414280c302b6) (w 0x5140018035003e 0x16039806b000a 0x2443678f2713c1 0x12b201ac003000a))) (q (q (w 0x103c1cf84210a4e 0x7c03c8623088a 0x72c13f84d50202 0x142c0f282290066) (w 0x2ca42d7860717ca 0x7f40b381690b0a 0x19640018005006a 0x160398003000a)) (q (w 0x158c063813b0245 0x14c340868705da 0x48c09a833e806b 0x1dc01a833d05ce) (w 0x59c37c850b00a6 0xc002801f00c6 0x198c25240358b0a 0x18e02982ef018e)))) (q (q (q (w 0x13d433d80b905dd 0x5fa035c05309e6 0x1a0c3af87230bce 0x1c2c37480c50ae2) (w 0x18c06980cf05da 0x1be428585ad00d6 0x58400f81670b0a 0x31a031c003000a)) (q (w 0x1a1c1768abd09ce 0x14c03185ab0d02 0x142c286f90a16 0x1092031c1670006) (w 0x1e1c0e281c30526 0x115c044819d02ca 0x1ca418c81a91d86 0x1e8c0db804705fa))) (q (q (w 0x17143b387130f26 0x1bac05d85090e3e 0xbcc38586e90d8e 0x19ec39e81570246) (w 0x8b433585990b5a 0xd400f80a5059a 0x1be4285866301be 0x140b380030b0a)) (q (w 0x16ac5318686808f 0x18c05a82ef008e 0x1be4285816100a6 0x140b380030b0a) (w 0x2ea023c1db006a 0x18e17986e91522 0x1ae2d68d2d09e5 0x1ac2d580f10e49)))))) (q (q (q (q (q (w 0x1ae3b880c70932 0x1de2d68d2d1479 0x1ac03b85ab0d69 0xcf4173806302ae) (w 0x8b40ed80470626 0x142c00f805302d2 0x59c00185850df2 0xb141018035000a)) (q (w 0x13dc2258aa2806b 0x1d7c3c98af50c3e 0x7c033870b0d8e 0x16dc14282c502d2) (w 0x9e42da83a70b5e 0x141cc81570b0a 0xab2023c003006a 0x6b401540538356))) (q (q (w 0x7c029806500fe 0xd413c804709aa 0x142c286f90a16 0x24fa01ac1670006) (w 0x18bc243893d0126 0xbcc3c980bb01f6 0xa142db83a70d8e 0x16bc2da801f02ae)) (q (w 0x7fc3ba83cb0eca 0xd42c2822d0006 0xf5408f40358272 0x28477240478412) (w 0x96477389e31de6 0x1d740cd835700c2 0xc00f80350122 0x26ec1c38bac80a7)))) (q (q (q (w 0xab401f839f0cc6 0x74c0e581870506 0x14048875d00a6 0x1201fc0350006) (w 0x2bd2029c0030c8a 0x2c3c3af8313167e 0x32541d385ab0e16 0x55c4be82850506)) (q (w 0xd4001800500a6 0xfe01f8011003e 0x66c1ab83c30551 0x1861fc800480a7) (w 0x552031c6d50175 0x1edc17f804d01fa 0x18c422884b05e6 0x1c2c37487670e26))) (q (q (w 0x1840ab84d503b6 0x5740cb82af1226 0x14c05280170302 0xc0bd85850eba) (w 0x5e01f801f006a 0xfe2029c25906d5 0x14c0ae81971226 0x14e00b8035000a)) (q (w 0x13542ca825902b9 0x16143ae803f00a6 0x4da030c0350006 0x3f417987b7009a) (w 0xb2417f8063014a 0x16541228061055e 0x1c4c0ab84d503b6 0x1c2c37480530ece))))) (q (q (w 0x5c2c2875d018a 0xfc00f80350006 0x14e2038004802f 0x76c17f85230ae1) (w 0x1ba4389805309aa 0xb8c16f868301de 0x1402d815d055e 0xd400b80910006)) (q (w 0x15c434b4053807e 0x1a0c2878e4d09aa 0x57415782e305be 0x3143748713035e) (w 0xfc00b80530122 0xd40018005003e 0x2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15436628014),(2,136352462258222),(3,16322417255883433553510406),(6,117661637206151),(9,98967590600843),(11,594269858474560337709343072302),(13,657604719695413264),(14,450385803542257681),(15,219),(16,299611714386699474614622478342),(17,517972787932028935),(21,14429650968),(22,75264524642098969964339246),(23,1693481567559557236),(24,14161666199),(26,72542707333327500818145326),(27,136901480046743),(28,74962256289156282127835178),(29,85771571142672),(30,9150666050926558470250),(34,72544035498868365467181078),(35,326709458286843591640476238250135180591219),(39,3724368744993824620565539639631362904876498950),(40,65892286858086370156716058),(42,100617260679225),(43,616566985277769950991608094835),(46,94018043199622),(47,113804889907271),(52,108207753141029772616065062),(54,8523359626942741372974),(55,1121528813870252239),(56,927828394320977935),(57,114),(58,277330306866276256179238010914),(66,9150666050928169631791),(69,74962256185607575356956703),(71,25502195772),(72,227),(75,11142482000992471924750),(76,136901547188390),(77,8043748803868984664179),(78,48384350765078),(79,11806627861684728225822),(83,247603725516224686323537100806),(91,136903090692231),(94,1085481872090570798),(95,569507429583138232027809628207),(96,1117024659453141040),(98,8043708257726765432886),(101,14698143899),(102,43433863667734),(106,10671579275),(109,132505580797976),(110,5050916747929369040893835982651416),(113,75264487744113822202970227),(114,74961924031618763497300014),(118,4169446096401324023825),(119,119309226369078),(127,6937153602761000472082443011293206),(129,986407080079597715),(130,264949393471234821048244518918),(133,10537361547),(138,75264487744095128357593203),(140,118211392823431),(142,916150590515741776064360628240),(144,539804122564204714627013468186),(148,69520835506133846121111594),(150,10671595675),(151,12617969311018801094687),(153,1787947744971800582),(158,10671579283),(161,9187564043226314358960),(163,13318702360650003472390),(166,62265546432370263026163727),(168,9150666051479267827910),(171,14362787926),(172,517963990765641781),(173,10537361555),(174,103366039781530),(175,86322065752154),(177,13356478596660484194346),(178,1823976541990764550),(179,11611234350),(182,157240296464398),(185,11611234443),(187,463901001343385614),(188,16107921520),(190,104577839298780411757977626),(191,11806898077664988053559),(193,87421577379930),(199,15201202603557838069785),(200,157232243359758),(201,118210788769938),(202,856757880895007686586643243027),(203,6936795525814429106327),(205,6936795525814429106322),(206,1841990940500246534),(217,166042362306595),(221,873790146729820294),(222,463918595677175822),(223,873796743799586950),(225,111234457600773039487164461),(226,14905419600110310195234),(227,9150620975343369338910),(228,873793445264703622),(230,1085467576962695215),(232,453131392048519603857350057998),(239,255045873156951779398740230154),(240,9150666024536668233758),(246,11611021358),(247,10847144912192706764806),(248,819747502366441519),(254,127005875298350),(258,1035920284480225327),(259,12214255664),(261,8855148803294063091727),(262,1612345298024603689),(263,1035946124077326383),(264,50184320121860138040179832348880232454),(265,66528171884636),(268,132506722099249),(270,75264524642109965886472239),(271,132506721951920),(273,101716906524718),(275,75264524642109967228846224),(282,1342130966025822218),(284,1116980129165262968),(285,87421577379868),(286,927827845304074318),(287,61146921975065661993044060364001869858),(288,11437499269896189689875),(291,262474420197709230964178378775),(297,136355616964815),(300,12684992558),(304,1121528813870252205),(307,72540862289556782375493646),(312,1360149213027319846),(317,131951059501103),(327,1121514517802959006),(328,19940691821695221934737356222617665570),(330,75264524642109967228846195),(336,797231703320035375),(337,7932928714642528886919),(346,1378131176279400466),(347,15975330754186642186254),(350,2051917664898095277671158337223403857565040650),(355,9187564043226314096687),(361,86446092236734625036361754),(363,14429708334),(364,1080949679992332315),(365,1837523629186318408),(366,810742502202261534),(370,136349173612572),(385,136901480063111),(388,113652235457531251960594505),(399,873798945037435014),(400,66528171745309),(401,111834124636345461234655251),(403,1035907635733561368),(407,175929444196393),(410,13893034119),(413,1121530462063730841),(418,1441182120482643985),(420,15503909071),(422,111834788935341736169455670),(423,1117019159479083107),(426,175934074699824),(428,1116992773749604382),(430,8855473083358156079146),(433,896338109720951417928390459434),(434,896338109720951404734250827806),(436,517972787932479526),(438,4169414564054959407135),(443,74961333740304307300278302),(445,62266837758503016538882063),(446,9187523502032098443448),(447,1117024661197520943),(448,9150666037732418633775),(450,75264192528635952915267608),(452,136355549864131),(453,819698566112337951),(454,32702437332454480851705722888155690388986840408074),(458,873797844049551494),(460,1121523315238363330),(466,1121515618656944322),(468,4243233072146943696927),(469,2028456387322359838346022978994186),(474,12027664488512367419398),(475,12027736552154121953286),(476,1117024659453141020),(478,13208954238649336914018),(484,1040451374582734983),(486,108207753123015368805015655),(492,12215099446),(495,5050916748231600545349192463335539),(496,8855473070164016447518),(498,927828944815702123),(502,175929981108279),(503,128103306305670),(505,69519949891265580780347408),(506,193140409412957761349448032266),(508,136903627784342),(510,1121528812796452979),(513,16617094427677771867898303765843034118),(516,7342497225312352008637223834566662),(519,119860459298954),(520,911224825362320089969479507985),(522,113648177331480814831722524),(527,13893214406),(529,596749666196792103724871196719),(530,491568),(531,7464223873909345674024313214599202),(533,1103501769634439283),(537,109412029935226482185691215),(542,1504245711217672206),(544,517972787999858726),(554,1080951332146298992),(555,856720401538786439463030382670),(556,508965587939459119),(557,202317723639856),(561,127008023109782),(562,16174932169),(569,9187564032778806075537),(574,3689565013364829315086),(575,5050854846392788943917650935169062),(576,16617195862012035563948715911994892294),(577,2332724718724998253256490438705158),(580,846825948315481241548315213846),(583,12470404365078758055954),(596,896260311613825055),(606,1121528813870309583),(610,75264524642107217510154355),(611,3991996744684384869592982976155753736374108194),(618,8523413693231168536710),(620,7583760431),(621,127008760971335),(640,65893098771575330949005467),(641,9187564043223227007144),(642,2028377149487147582856308617043978),(645,98967590625448),(648,1116976829959176220),(649,19109822904840388723010964683852341270),(650,8855473083357954695207),(653,1558295504352436253),(654,8523413693780991590447),(663,14942272545964605792262),(673,121510733349058),(679,411077715827796721407849408258558233034758),(683,2434166482744992814041768730624034),(684,50029859618835),(687,981871585487577118),(693,1117005965138223182),(694,9187564034978970435768),(699,8486326530504804843567),(701,873778601320824878),(704,194621209362531),(706,1859699),(707,132502560841774),(711,203417369485362),(712,9187514494833112236232),(717,8523413684433464639535),(728,69823804979453883109654575),(732,1080990362124550243),(738,2080555022),(739,1441283832623792176),(740,14942074387581001416719),(742,11142315362309238022189),(744,16175128777),(745,66523607801873),(747,9187519004480456212649),(750,963870379506655255),(757,126034796857422979273547858),(761,30239724085265),(770,63779258458189),(771,1040455772025577518),(772,9187564044321865908271),(773,277331515939561726010775109666),(774,15975704552955713871886),(778,30239791308823),(784,14351814606019314769930),(786,27202085446041802861789190),(791,47834259308566),(792,7932816104309470052406),(797,130869909538296972991258638),(800,393245),(801,127008090284239),(809,9187564043223495475315),(812,127005875322926),(822,2332742054721878788405404268511246),(849,424),(852,9187523502031762809013),(861,3514655),(862,3547439),(863,1693419988063158360),(866,927848736225615887),(867,413),(868,58830449360938),(870,4169414546461900922894),(873,58830448975883),(877,1080977165501472815),(879,43432789884945),(880,14499591230488700059682),(884,432),(885,420),(886,3186983),(888,3186987),(894,416),(897,3186995),(900,2957639),(901,428),(902,3449143),(905,3547447),(906,14315218391732595318818),(909,136351656902704),(911,2080587798),(913,3547457),(915,104580126996799920915529759),(916,1666451723256750181),(917,3318087),(918,3318099),(920,166029410197518),(921,711649014735487006),(922,12214255644),(930,3514703),(934,63779392733266),(936,1080944184179867760),(938,127005002620974),(939,132505916792921),(942,1040455770146414638),(943,3514711),(945,1630365194696540234),(947,3514715),(948,3948013102772724670478),(950,80273610948714),(951,1288077325875011610),(956,3449191),(957,3416427),(964,66528171753532),(966,3481963),(968,8120623152),(975,26391433527334),(977,3449203),(978,75264487744095128156168307),(979,648584874647511056),(980,463901001410535438),(984,114363102478407),(985,4169450605496899067938),(992,86871954931736),(993,66528037232687),(994,7583793199),(995,126458401448087),(999,1657386792527921199),(1000,109407246106646),(1006,74962256293718162583183475),(1009,1035911484024496183),(1019,114855996346433979003273276),(1023,111834788980404120722473010),(1024,684627416971264024),(1059,13872496542763148877873),(1078,819735405792378934),(1084,12618090910408166268998),(1086,927821796849270862),(1092,21475827765),(1093,481935743771099215),(1095,3758481425),(1107,1103481976277581939),(1108,50029859676174),(1112,1121528813870399686),(1117,134704335847539),(1129,1121523862913581171),(1141,916145150349553544317935140914),(1151,72846267115957694573904048),(1159,995405479415799838),(1169,517973337956999210),(1212,1666430276203339874),(1214,11812552750),(1216,792726998207307791),(1229,3481959),(1239,3547423),(1240,11142297321521979711530),(1241,175929444204591),(1243,130304208887976),(1246,118209782210714),(1252,891425033308082321392344514600),(1267,3481903),(1286,711631969956159518),(1296,1035945575462789254),(1303,10469851197),(1318,3481969),(1320,127007553347719),(1324,2028471242300489109506482273075206),(1333,15975704609030874193934),(1334,1116979576859156510),(1338,17044175241230),(1340,1666398390298755122),(1342,136349642858551),(1345,10671570967),(1346,13208332681418425950255),(1350,132505044328583),(1351,118208171557011),(1353,131955220652110),(1354,132505916866767),(1358,131951059410991),(1360,8486475169637500305608),(1365,1657386792460615728),(1370,175929444130845),(1378,118208171556999),(1385,1121528813870244013),(1393,12765664862997775466522),(1394,7932924197847889428614),(1395,1695939),(1406,136905372786883),(1414,107212048482320),(1415,458800),(1419,1288055334031802385),(1420,6715263390866586460175),(1422,74961518347386323484606623),(1423,21475295261),(1428,1085494518957400233),(1431,491576),(1436,113259429085208),(1437,16174932170),(1456,819742001720664094),(1458,2914918868503522131982),(1460,235847324745742),(1461,43433863667738),(1463,63779392602162),(1478,1044962122311327951),(1482,1842027227269890082),(1502,132506722107599),(1514,168229104672791),(1520,14020070494803673833564),(1523,12322780866295170981919),(1531,12618090908207934595091),(1532,34760565381070958293868591),(1534,1121523315976560841),(1544,108208048433055081739894822),(1548,16174932166),(1549,8855364983772758269967),(1551,1666395090622799925),(1558,13208413748962376736809),(1560,1288077325875011598),(1573,1657386792460615727),(1575,13577884589029197217822),(1580,1040449725315375251),(1591,9150553435097082044446),(1592,262473513392650549699564290058),(1594,136351656902713),(1597,14315123789751940145186),(1601,14905419600110645796898),(1602,819754099772031030),(1610,119860660584586),(1625,12322906976431257542670),(1630,15201202598604196995097),(1644,1121528812863561843),(1646,12214550582),(1653,29922832695026112912244742),(1654,1035927977571672118),(1660,15053083657681976754216),(1663,69822624248208381566926986),(1665,1121528813870399654),(1669,131951999426590),(1673,9187577558973266985127),(1678,8892141388778314014750),(1680,481935193277063182),(1691,126454307012669),(1692,1666398390298886194),(1698,1085482419764977679),(1703,136905372336297),(1706,7600878300365559554063),(1709,13208386729564038815782),(1715,132502963716201),(1761,1116992770998689846),(1785,114363102224523),(1786,8486430102296889712670),(1789,409871001766641678),(1805,1035926881885814886),(1808,11437373169657520111647),(1831,132506990280849),(1842,891425031574052344718489354278),(1854,1010267275345448851108805279782),(1855,487304290122605574901487157182466651111458),(1867,113260167282749),(1869,1121528813870096557),(1875,819738704729284624),(1876,1121528812259319953),(1889,8855419025868774957083),(1900,1441283832623333423),(1904,1117005969499996217),(1911,108203104088588605979025455),(1922,7674638263315078406280),(1960,113813010128967),(1975,104579684166843116713918490),(1978,132505044304017),(1979,132505043869767),(1989,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c0ad810b0af5 0x11e62c8046807f 0x2082029c76f0e4d 0x1aec3b3805300a2) (w 0xfc02381570e16 0x5140018585003e 0x136c5b2403f802e 0x1ccc3b6837b07ee)) (q (w 0x42c0af823d0376 0x11e0a2800302b6 0x1b7c2fd87d9047d 0x2c3c74b8a2f062a) (w 0x7b414285c7084a 0x1ba4391824512fa 0x3dba028c6c70f26 0x14e42b88210aa2))) (q (q (w 0x314385876700a2 0x16143ae80470a02 0x514001866b0b32 0xd400b801f007e) (w 0x10ac19d4047800a 0x37c07483f90056 0x1dbc0ab81450e3e 0x1c2c35d876700a6)) (q (w 0x11c1ca8145018a 0x1400b803f003e 0x1cc00180350eaa 0xb4234806e802f) (w 0xc002801700e6 0x2641998222802f 0xc002801703fa 0x66412c8196800b)))) (q (q (q (w 0x59c3aa81c8802f 0x1409e80d50006 0x1b40e98167002e 0x1cc001800505ae) (w 0x1b40b38658802f 0xc00b800505ae 0x22c042400380e6 0x2143e1808a800b)) (q (w 0xf401c83e106ba 0xae1168003002f 0xb62e282470321 0x17ec08282170f9d) (w 0x21c052803d002e 0xb5422d863b0336 0x136414681b306ae 0x7843c989e706fe))) (q (q (w 0xc36386a30dd2 0xc0f080050056 0xae2138958800b 0x153c11680a50335) (w 0x21c01581e71362 0x116c31d8357062a 0x1f1426c81b3065e 0x1e4c38c86e9051a)) (q (w 0xd635189e70d8e 0x9bc1b4805f1aa9 0x233c3668c4b0ec6 0x23244668ced06ba) (w 0x1bf43bd803510d6 0x214a01ac6c70f26 0x10c41f880398886 0x312c3b183a70896))))) (q (q (q (q (w 0x217c0f38a0d06d2 0x1e4c01a885d1096 0x19ac37e86c70ef6 0xac418a82f8806b) (w 0x17342638290807f 0xfc023c5b912c2 0x1bac4f3899b0e1a 0x23444ad85150d46)) (q (w 0xc01a8895129a 0x412002c0050cd6 0x3dc14484410b16 0x17143d4802d0646) (w 0xfc3d1870b0d76 0xd60da86eb0e1a 0x1461378269056d 0x1c2c35d87310059))) (q (q (w 0xbf2016c6a313ce 0xfc3c88c7b0c42 0x1c34770891910f6 0x16e040808d0dd6) (w 0x19d433b83db00e9 0xc7438c87ab07da 0xac418b82f880bf 0x30b42c581c480c3)) (q (w 0x8bc2be8eef02ca 0xb419180f70462 0x279c2e2873102ee 0x1843d186a31336) (w 0x18e375870d03ce 0x854118819d1cf9 0x1ea40bb832301ee 0x169437587a30b8a)))) (q (q (q (w 0x196351899b03ce 0x84033c58b0ce9 0x1b1c3d58323063a 0x21c32786eb0f46) (w 0xbf417c81b700c6 0x79c375870d063a 0x2347ba892480d7 0x2a1403287f9074e)) (q (w 0x22741a78965003a 0x266c309806b12aa 0xa2402f406b8d46 0x25144af864f0f22) (w 0x1b1c309806b111a 0x87c0ae406d8006 0x180c02580a680df 0x5dc49186c90046))) (q (q (w 0x1ea410c88528097 0x12c08280250766 0x18e403085b70566 0x79c7778c2d150a) (w 0x29b4432885f141a 0x1b4422885910ba 0x1e8c38686a31336 0x2962012c0030dd6)) (q (w 0xb443c4869d0836 0xda2030c0b3000e 0x1b4c03081e90052 0x1c2c35d85c50322) (w 0x1bac3d186390f76 0x1eac351899b0612 0x94c6aa40618d8e 0x23546e188cf00c2)))))) (q (q (q (q (q (w 0x2334425834d19da 0x1e8c012886b1192 0x1b600280030dd6 0x3ec0ab83a508fd) (w 0x79c17c82ff0626 0x1d600186eb0e1a 0xf5c1da82171c41 0x79c54285a51cca)) (q (w 0x22ec1d38c1080ef 0x55c1d284f109e6 0xc0f380df01f6 0x16dc1be815680f3) (w 0x1a8c4cd85a70c5e 0x247475487f080ff 0x192042c08d00f6 0x279c398802d0afa))) (q (q (w 0x3ddc03f402d8d46 0x1dc2be86350fe6 0x17240ce87850e72 0xbf40db82b30626) (w 0x1a41cf807900ea 0x1a8c4cd866b0c26 0x21c0f386eb0e1a 0xc03d8081011a)) (q (w 0x834082804a80cb 0xbf417f80af059e 0xda41eb838d0e3e 0x246443d857d1dde) (w 0x2340408065123e 0x184c0f3802d010e 0x1c34351899b0cd6 0x34da025c0030dd6)))) (q (q (q (w 0x7459787f1034e 0x13c445d86830626 0x3a40ab88170a2e 0x1aec2e28c3101be) (w 0x251444680030e16 0x40c20740658096 0x441f7813f1442 0x9940cd80a30016)) (q (w 0x18a41cf8263136e 0x11cc2228447177a 0x386c232846d054a 0x1ec042891d0fe2) (w 0xc0258065011a 0x85411785568017 0xf32032c7a902ee 0xc351899b1a8a))) (q (q (w 0x18b2034c85d10be 0x10d42f885f91a8a 0x1a403888531a3a 0x16dc1eb8c1f00ca) (w 0x217c5068eef150a 0x2c422885910ba 0x1bac4cd878d0f46 0x19ac30980030d46)) (q (w 0x3372005c00500da 0x1d34168869f0a56 0x9140ef86570c72 0x1e8c36387bb1192) (w 0xa1431d40758dd6 0x23244358c851a9e 0x8540ce8cf880f3 0x110413a802907ae))))) (q (q (q (q (w 0x1d403c407f86d2 0x64419186d300fe 0x21ac33586130b8a 0x279c38586bb0dd2) (w 0x233437587a30d46 0xf3203ac8cf19da 0x1e66aa8b1908da 0x1a8c4cd88cf00ea)) (q (w 0x1b400588cd1096 0xfd2002c0050006 0xfd4289400b87ae 0x8c40da85bd06da) (w 0x266c77783d70b16 0x1b60f383690d46 0x25a4031808b00b5 0x79c01e801700da))) (q (q (w 0x1b40408c70802f 0x9c401a845b0492 0x1f144d981b30632 0x1b1c3c98719051a) (w 0xd60f386a313ce 0xd444a894d008d 0xb340f380170cd6 0x5e351899b13ce)) (q (w 0x1f144d9831d0055 0x5c446895b051a 0x5e36387930e32 0xacc17f80ad0c79) (w 0x9c43d48023020a 0x79c77785bd051a 0x2174430885f141a 0x279c166801710b2)))) (q (q (q (w 0x1e8c38686a31336 0x1ec41b440178dd6 0x1d8c028844b07e2 0x1b346aa835d1896) (w 0x212c4688ced119e 0x5c43588c9119a 0x1a8c37487930f1a 0x5e00280030d8e)) (q (w 0x9ca015c1e70f3d 0x90201ec6a313ce 0x774282404781e6 0x9d42e2822f0462) (w 0x14635189e7007a 0x2c3c320831b064d 0xc028807b0fe2 0x1464a2888d059a))) (q (q (w 0x205c0a481a71075 0x17140c880e90c42 0x18e446870b0d76 0x18c13680470b91) (w 0x746418c7b0fe2 0x1c3400282cd00a2 0x251444680030dd6 0xdca028c95910ba)) (q (w 0x1dc2be82350492 0x67437987390f0e 0x11c043808d0266 0x6d433581e70c26) (w 0xc6c1c240498092 0x55c031cb0f0626 0xda42db80691bea 0x1ea4024885f1dde))))))) (q (q (q (q (q (q (w 0x266c36387190056 0x79c375870d0d46 0x5c012800300a2 0x33ac6b385a480d3) (w 0x21c0408289050e 0xb340e98047005a 0x1c34351899b0c26 0xb614281e70dd6)) (q (w 0x283414482871cfd 0x1a4016884510b2 0x1416680250cd6 0x1a8c4cd80170c26) (w 0x96001805103ce 0x8c4117832303bd 0x279c01e82750b8a 0xf637587a30d46))) (q (q (w 0x212c351899b00f1 0xa1c0ef4047919e 0x184c166866b00fe 0x182028c8c910d6) (w 0x14446a834d1b86 0x64401e83230da6 0x1aec16680470b8a 0x1e8c35189e70e16)) (q (w 0x2334464886b0dd6 0x944678ced1096 0x160028003002e 0x1fe200bc64f00bd) (w 0x1ec3ec87ed0042 0xc5417b854e804b 0x2c2d2403d865e 0x266c44a85b9150a)))) (q (q (q (w 0x205a005c1e70d46 0xc58b87f1035a 0x1c7c074870b0d76 0x1240154047828a) (w 0x1ac335804b005a 0x1a8c4cd86c70e32 0x1aec02381910e1a 0xc37581450e16)) (q (w 0xfc01a402b800a 0x11c0f3802b0016 0x2dac38f81910102 0x1c2c35d8005028a) (w 0x2e00186eb0e1a 0x30b431c82b30209 0x307c0bb80650c9e 0xda41eb86eb0f46))) (q (q (w 0x1a8c4cd8eef03ce 0x16400f840e8057 0xbf2016c449083e 0x1940158b610052) (w 0x307c42c88450e1a 0xda41eb86eb0f46 0x1a8c4cd8eef03ce 0x9ac0318358806b)) (q (w 0x37d421a81570bee 0x184c01a802d10a6 0x3bbc2db8a0d0f1a 0xda41d386a31336) (w 0xb642e81e710be 0xfc421a844b0071 0xa343b18c4b0f52 0xda41d3802d10c2))))) (q (q (q (q (w 0x217442f8a0d03ce 0x1b1c3c980050016 0x2e00186a30f1a 0x18741f88f510b51) (w 0x17ec3b1826f04d6 0x1b1c3c988d106ba 0x1bf43bd86eb0ef2 0xb646788cd19da)) (q (w 0x230c016846d0779 0x2c5c5b581910fbe 0x2c676884b119a 0x1ba437589af0ef2) (w 0x160018005028a 0x1b6c4d9803d0f89 0x55c23189191242 0x1c7c3b780df01e6))) (q (q (w 0x1b1c38c808d010e 0x1ba435e81b3135e 0xb61cc87dc8017 0xd63c281c30389) (w 0x249402d826d0f21 0x9b417e4039811a 0xfe30a8274807b 0x122c5fb83b7025d)) (q (w 0x116c01a872b0b92 0x1d7c35e87930366 0x1ba43638319062a 0xa3426c87c50e16) (w 0xf201ac7c3010e 0x29f4374871b0e26 0x253400b8968807b 0x1af414682890366)))) (q (q (q (w 0xe0437486c70716 0x193c0338016808f 0xa2400b4049863a 0x1b1c42c884506b2) (w 0xc5458f401790ca 0xfdc310862518f6 0x13cc1d38be707f6 0x25344b0881b0a2e)) (q (w 0x37c398803f051a 0x1d1407b80e901e6 0x30c40ab81910e46 0x1af42e2870b0d76) (w 0x2482025c0030dd2 0x1cc402589190d9a 0x12e00186e90d7a 0x306c43d8a930f65))) (q (q (w 0x142cc804b011a 0x1664023404b8006 0x11e002804b0006 0x1ba43918b1f0a21) (w 0x14608282768097 0x1fe4025831505ee 0x3cc4b28955103e 0xa2414580f701d2)) (q (w 0x1ba435e85c5007e 0xfc14480490006 0x171436387ab0b32 0x1ba435e80030e62) (w 0x161400182c70c26 0x1402382c70072 0x1eca01cc0030b0a 0xfe2cc88611a16)))))) (q (q (q (q (q (w 0xe44228003000a 0x184c1638016808f 0x142cc8047002f 0xe601c80030b0a) (w 0x161401685dd0b89 0xc2178034808f 0x166c24387d0806b 0x82c0bc83c9127e)) (q (w 0x2c0ab818b006a 0xc0238585005a 0x2e00280390b32 0x6b43f585590049) (w 0x21c03d801f007a 0x3ec00582c70b8a 0xe42c2851d02ae 0xfa005c003000a))) (q (q (w 0xc0058005108a 0xc0058585002e 0x1cd2005c0050b32 0x230c00f88c70ed2) (w 0x212c0018d55119e 0x2ad441440178016 0x2344374872307b2 0x1c9a016c00b0006)) (q (w 0x1d9c2e88a950a86 0x190c0ab802d0e16 0x2c077884b002e 0x7e404c4005800a) (w 0x1834066400b866e 0xa3400bc08d0dd2 0x76c0388096805b 0xd600180990356)))) (q (q (q (w 0x13643e28793084d 0x1b6c48f80398d8e 0x5b4535403d90f6 0xb4002403f935e) (w 0xc2cc803d0006 0xd422b403d8cd6 0x1d9c35e8313002e 0x1c2c37484d9051a)) (q (w 0x1401e801f01c6 0xcac59c40358006 0x249400e84d90fce 0x14016891910f6) (w 0xb62016c0350006 0xd61338b6b0356 0x248201ec0610e99 0x253444a8c1b006a))) (q (q (w 0xe2016c003005a 0x6ac04f40358cd6 0x1e4c20887d70006 0x1b1c3a287230d7a) (w 0x218442f870b0dd2 0xb6001802d10a6 0x9d40a28b690dfd 0xa9412b807102ba)) (q (w 0xc1418083df050a 0x1aa428188d31d36 0x2c458829503b6 0x142c285cf1a06) (w 0x24ea01cc003005a 0x7bc0284047803e 0x1261448c7b0dda 0x39941eb87090769))))) (q (q (q (q (w 0x21c13683691ab6 0x195c4bc404b8afa 0x1fc0ed81df0622 0x64406f80a90da6) (w 0xa1c144804b0b8a 0x1af438586bb0afa 0x1bac3d187790dd2 0x2643c189c88097)) (q (w 0xd6c189820d0dc2 0x19ac2128b0f06be 0xaf2028c6eb0ef2 0x3ac369880d0672) (w 0x21ec33585c50322 0x11a02cc70b0d76 0x1fc40d5883b0ed2 0x11e001808d12b2))) (q (q (w 0x1644279844b0951 0x20f202dc3fd0a1e 0x3e40d5804f1152 0x1d1449787f3075e) (w 0x3345b580a90e16 0x23437486bd0e62 0x1a54491404f8006 0xabc31c8269165e)) (q (w 0x76c04c83110626 0x13c2be86d300fe 0xa2c398804700b6 0x1af43d180df0152) (w 0x1bac0668b6b002e 0x184c046866b0dd2 0x51c16940478006 0x21c13681ad1cca)))) (q (q (q (w 0x12c41884cd00b2 0x1f9c02881ab0512 0x742be86bb0ef2 0x21ec48f870b0dd6) (w 0xe4023891d1232 0x184c00280030cd6 0x1bb41084039805a 0xa246418c7b02ca)) (q (w 0x17bc31c40478e62 0x9c15a8be704ee 0x31ec02487030052 0x13e11a82768053) (w 0x11c3788001004e 0x614380a918f6 0x250c3fc88a905c9 0x252400040278072))) (q (q (w 0x1d1401440018e62 0x1cc437587a30e16 0xa604686e90d7a 0xa42c58847011d) (w 0x9c444864f0002 0x1eac3dd80a90516 0x2dac00b87230d7a 0xbc437486c7019a)) (q (w 0x7c001808d0b32 0x2bc53c4001800a 0x171404380210162 0x5e37587a30e3e) (w 0x9e05580ad16dd 0x11f402cc0870041 0x6ac74b87f680b7 0x16a02fce4f0bf2)))))))) (q (q (q (q (q (q (q (w 0x1eec013805f050a 0x7436380170fce 0x21ec492864f003e 0xb400180011232) (w 0x182c10940018072 0x29e4247838f0966 0x31ec3968703056a 0x18ec14382891906)) (q (w 0x1c8c44486bd0e62 0x77c378804e80b7 0x1cc431d828718f6 0x1674339404f8d7a) (w 0xad453c863909a2 0x134381805b04ee 0x18ec0278c7b02a6 0x1af438586bb0322))) (q (q (w 0x1bac3d186c70f56 0x9c37487231112 0x2f54597404d802e 0x195c1ad87070c72) (w 0x1fc0f481df02ca 0xd3c31d86d3050e 0x1e8c4aa896512be 0x1af404687310dd6)) (q (w 0x3345b580a90dd2 0x2564014863a809f 0x1af40468731128a 0x3345b580a90dd2) (w 0x1342be803c8053 0x193c37486bd0e62 0x1b4c0f48006807b 0x16244a4858f1ab6)))) (q (q (q (w 0x2224014803d0b16 0x1cc4054804f0c9e 0x1c8c04680cd16d6 0x1e8c3bc86e90d7a) (w 0x9c02c40298dd6 0x24942b5803d002e 0xa448e891910f6 0xbc400180390002)) (q (w 0x60168613000a 0xa14152807103a1 0xc1413083df0896 0xe9c35488d305ba) (w 0x24445885af052a 0x442985cf0016 0x2e002802d0006 0xe9c2bc802f0b59))) (q (q (w 0xa66908dfb0896 0x6b42bc818f0ff9 0x157c01480711a8a 0x161442f890f10ae) (w 0x1b1c3d585d1003e 0xb4005886514da 0x2e001800110a6 0x7c42b852b0cd9)) (q (w 0x217c4298859108a 0x7c0d580528053 0x1c2c3b3874d0052 0x2834028828b0fae) (w 0x2c42e8859108a 0x14001802d0c26 0x1a5459740298002 0x9a404c89230626))))) (q (q (q (q (w 0x1b843c18e6503b6 0x1bac3bc866b0cae 0xbe0288289050e 0xa4135801f06c9) (w 0x1bf43bd8051005e 0xb4309885f141a 0xc0028859108a 0xa6000800b10ba)) (q (w 0x2cc15a87030e29 0x193c44481c70e9a 0x21943748a0d0e46 0x2164005885d0052) (w 0xbc40018001108a 0x1f3c4a64001800a 0x1fca005c58b0b1a 0xa342138a2f0356))) (q (q (w 0x1e4c33584d90f8a 0x20fa014c0030d8e 0x24fc24381ab0a36 0x7c01487f51262) (w 0x6cc005801d0732 0x1af438587670006 0x166436387930dd2 0x194c180806e8053)) (q (w 0x9dc0a28285045a 0x173c35e8191007e 0xb62c28d0303b6 0x173c0168d451779) (w 0x1aec37480030052 0xa600280010e16 0x16e42bb802f12f1 0x1b3406f896112b6)))) (q (q (q (w 0x6cc37587a30b8a 0x1e4c00586e90d7a 0x73c3d2402d8d8e 0x13641898099040a) (w 0x180424140398006 0x1d341b48923075a 0xbc136826b0096 0x25844ad85b900a2)) (q (w 0xb404080870072 0x10bc00181b30016 0x1ba435e80b70cd6 0x2062016c6c70f26) (w 0x3e407388170096 0x2cbc1ad8c8302ca 0x10c04c83130672 0xabc18f82050b1e))) (q (q (w 0x2a414285771a9e 0x644398803f01be 0x1aec33580030b8a 0x1e8c37486bd0e16) (w 0x58a01cc6130dd6 0x9ac31485a70bf2 0xc4c587828504da 0x18241d383f10132)) (q (w 0x2ef422384450b6e 0xa401680391a8a 0x1bac37e87790ef6 0x405b842f0006) (w 0x73c4694029800a 0xb604c8609040a 0x7141928159165d 0xa1c14480f90a5e)))))) (q (q (q (q (q (w 0x11f44b48931127e 0x64400f87290d9a 0x1e8c38586bb0b8a 0x1ba435e81b30dd6) (w 0x9c01040398006 0x21c49a864f002e 0x6ac55a83b8807b 0x1f1416a8007023a)) (q (w 0x20439182f109b2 0x5441d38bf7010e 0x1ec01e870b0ebe 0x1bac3d1801f0e52) (w 0x1ba435e81b30072 0x1e00185850fba 0x2fdc003802112d1 0x1ca401e8151074e))) (q (q (w 0x6cc01c8087003e 0x1bac3af86bd0f46 0x16143ee870b0dd2 0xa400280010006) (w 0x1e9c0138558800f 0x6ac01287f90fd6 0x1b340438ab50772 0x1e4c005801d0e46)) (q (w 0x7c00181b30d8e 0x1ffa012c6e90d7a 0x1c7c06f8577055e 0x943fa81ab1d86) (w 0x1b1c3c9800b003a 0xc0d986eb0f46 0x1c37486bd003e 0x419a80050052)))) (q (q (q (w 0x11c23e4007800a 0x3d407c80210322 0x1af438586bb002e 0x2e37487231112) (w 0x13dc36387ab0d7d 0x146c17240218c86 0x250c00e84870ff2 0x1d9c001889d126a)) (q (w 0x1bac3d187290e16 0x6dc0dc8d38804b 0x124073880e8073 0x1fa4013847d035a) (w 0x2c00b892f007a 0xe400e88890c9e 0xd2400f8729004a 0x1bac39186bd0f46))) (q (q (w 0x166417880030dd2 0x2e0008029000a 0xa40058253000d 0x211401a40078002) (w 0x152c16d400b851a 0x2f845ca86050b86 0x21941948a6d189e 0x1eec00f88570016)) (q (w 0x1b1c26c87c50f26 0x21644228861051a 0x1664001800710be 0x21942db80208017) (w 0x161400084bd171a 0x21e200bc00b000e 0x131442b83a70eae 0x16145fe801f1162))))) (q (q (q (q (w 0x1c2c3af88550016 0x760008007002e 0x11a44108cbd0f81 0x215c24385eb0aa2) (w 0x744328a6d003e 0x5c42a86c70dfa 0x1c42f80010016 0x8bc01184028017)) (q (w 0x16a413882750b76 0xc3a00bc28d0b4a 0x5c0ed809906ee 0xc4c42c8845099a) (w 0x344c04c4017841a 0x121c31b864d14da 0x5c42a801f10ae 0x13643e2831305aa))) (q (q (w 0x1af4506842f10c2 0x1bac3d187790dd2 0x1c42f800b10ba 0x5e00280010006) (w 0x104009846d1e09 0x4ac19b83330fae 0xb439982850516 0x2dc02883fd01ba)) (q (w 0x184c42e8859108a 0x108c3eb4013841e 0xabc637888f161e 0x21745068013038e) (w 0x2114017401390be 0x121c31b8a6d10b2 0x4c42a801f10ae 0x1bac3d180170c26)))) (q (q (q (w 0x217c005885d141a 0xc0028001000e 0x161b084588003 0x1e26a85d703e1) (w 0xc6c40d8ab50ff5 0x7c64a400b9db2 0x5e0cc80330027 0x31d42d884d90089)) (q (w 0x66406f81090b0a 0x3604d800c803b 0x1fca010c21d0005 0xa2c3f387f117f2) (w 0x1352011c3630252 0x117c02b4025839a 0x5740b98df30a16 0x1a0c34388a70bb6))) (q (q (w 0x223c212831306ae 0x1f1c05f83f30516 0xc2c285b1074e 0x4a013c0010226) (w 0x2009c4651442 0x6940004029958a 0x81c391800a805f 0x12019ca9d0dd2)) (q (w 0xcc00140058aa2 0x223c01d8b2e806b 0x15b401dc3130073 0x33642c88aa108de) (w 0x143c01a81cd1a06 0xd601780030b0a 0xd401ecc750071 0x40cf8003005e))))))) (q (q (q (q (q (q (w 0x2a740058354806b 0xd543d487e28017 0x1c8c01c8ea70516 0x4940cc403f8dd2) (w 0xd600080350083 0xe4135831b06a9 0x1d7c01f80ff0046 0x1dec37487230e16)) (q (w 0x3b62011c1570dfa 0x8c012800718ea 0xbc0cf819901be 0x7c54786e90e46) (w 0xc2c28001006a 0x1fa42e9880e800f 0xdc0ae4025926a 0x76c3cf822d0332))) (q (q (w 0x2c3c1ab83130132 0xb201aca9d04f6 0x67c14a802d8076 0xc2c28001006a) (w 0x1f4c19587f8806f 0x105401c86410516 0x67c01fc6c70f56 0x26f40d28037004a)) (q (w 0x1e0018001000e 0x143c27780270065 0xc40018001034a 0x94c00e4027800e) (w 0x14740cc819f004e 0x400385850006 0x9e0008041003b 0x67c00582c70025)))) (q (q (q (w 0x1c0d285850006 0x1c8c01380110002 0xe2008c01d0dd2 0x4463a8013833e) (w 0x4600081a50006 0xa8200ec9bd0001 0xb40a18ad31652 0xc0d28585006a)) (q (w 0x302013c001033e 0xe9c60c402d953a 0x37c0cf8489005a 0x1c2c3af801f0332) (w 0x4400e8027004a 0xc0008007034a 0x8a008c029000f 0x67c01982271506))) (q (q (w 0xc00f80170b0a 0x400381a50012 0x69400940098022 0x4001800918ea) (w 0x68c00080071f16 0x45418640078002 0xd1406d81568013 0x3a9c14582070242)) (q (w 0x1ba439180390016 0xbc00180cb028a 0x2e0008007025a 0x6ec00d8055111d) (w 0x11542a880ec8023 0x8ec3b6887d0036 0x4e09e80d50306 0x4f406a8cff0011))))) (q (q (q (q (w 0x45c01d8001000e 0x4003812d0026 0xf943b640098006 0x4003813d01aa) (w 0x5e1008d028027 0x7649784411259 0x5f449e84411275 0xabc2db88eb003a)) (q (w 0xa8c18688d303b6 0x1d9c3d183130132 0x45c38586eb0072 0x4b406581450606) (w 0x2c0048013002e 0x16140008007005e 0x6fc00840098006 0x4f406a80030017))) (q (q (w 0x92008c001000e 0xe418982a3007e 0xf4008812d007a 0x4b40018009005e) (w 0x40d18001000e 0x21b42f9801a8013 0x4e09e80d51002 0xca006c00d0021)) (q (w 0x1152008c12d034a 0x60c11d876d000a 0x3540018011016e 0x40038009027a) (w 0x81c571817e800b 0x1ba414287670e46 0x23fc1f881570e16 0x845468b3b0232)))) (q (q (q (w 0x6940a280030026 0x4003812d0196 0x162c28009000a 0xc00280b70015) (w 0x240d2813d01aa 0x32002c001000e 0x32c0018011005e 0xe0048001000e)) (q (w 0x2e2348a5104a5 0x60c11d83210471 0x400380030016 0x40d180050012) (w 0xe007800180e6 0x2002c3930001 0xe5c00040078706 0x2e00a80008013))) (q (q (w 0x2006c0190001 0x23f4000400f90ea 0xc006805c8023 0xa3c1c440138016) (w 0x1c04880010c0e 0x3c00886cc802b 0xc42887510d8a 0x5e005800d0002)) (q (w 0x120444584b50139 0x113c22683b10756 0x29d4659843d02a6 0x6543a280fb07ee) (w 0x1c2c3b3875f0d76 0x160200cc011001e 0x10240ce87730752 0x65400c80830112)))))) (q (q (q (q (w 0x1aec3af87670ef6 0x230447a870b0dfa 0x5c3038015120e 0x23c4428801f11f2) (w 0x3c00085990ea2 0x2c04880070006 0xa145554015801a 0x2c342298cb31302)) (q (w 0x1a8c3a28a4d034a 0x7c47c89070e16 0x43a888f1002a 0x3400580030026) (w 0x23e42198072802b 0x241c37e877b003e 0x54481875111e2 0xc005800d0002))) (q (q (w 0x5e2c38b0c802b 0x21442e280df0325 0x4003800d11ea 0x23c403e80168033) (w 0x4c0018001002a 0x43628018802f 0x761d480728037 0x23e4000890711e2)) (q (w 0x4428801b003e 0x6c00b80188037 0x23e200bc00110a2 0x214400b801f003a) (w 0x5e00088f1120e 0x1c04880030b35 0x184c2be802a8033 0x23e41fb843d0766)))) (q (q (q (w 0x23c43858745003e 0x18c457280191206 0x3c00a8907002e 0x3400580010022) (w 0x2c72007c0730006 0x1cc243888b0a92 0x23d40de890315fa 0xfdc659844b001e)) (q (w 0x1d1400b801f11f2 0x5447889070e16 0x5340008009000a 0x34001800b002e) (w 0x2f40a2819a800b 0x1cc0728ae303a6 0x112c4818afd0c0e 0x23e41fb8cb3037a))) (q (q (w 0x1c2c3b38745003e 0x5c00282d711ea 0x4c00a88f1120e 0x40488007001a) (w 0xa14320882e800f 0x2c340038981033e 0x5400b80050b0e 0xc000801311e2)) (w 0xc57380008007 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h62 h71 h80 h96 h112 h117 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3921,(R u1 Z8 1),(R u1 Z8 1)⟩,Z963,Z1877,(R u62 Z2761 62)⟩,⟨⟨Z314,Z3996,Z314,Z314⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z541,Z4091,Z541,Z541⟩,Z1369,Z2233,Z3543⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1669 1) 34),Z2512,Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3940,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2898⟩,⟨⟨(R u80 Z399 80),Z4017,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1215,Z2103,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z560,Z4110,Z560,Z560⟩,Z1404,(R u112 Z2267 112),Z3618⟩,⟨(R u80 Z808 80),(R u98 Z1740 98),Z2610,Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3958,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1072 u117 117),(R (R Z2005 u111 111) u119 119),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z449 65),Z4037,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1273,(R u98 Z2151 98),Z3385⟩,⟨⟨(R u80 Z610 80),Z4130,(R u80 Z610 80),(R u80 Z610 80)⟩,(R Z1442 u96 96),(R u125 Z2319 125),Z3682⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,Z2656,Z3876⟩⟩,⟨⟨⟨Z262,Z3977,Z262,Z262⟩,(R u82 Z1115 82),Z2041,Z2995⟩,⟨⟨Z513,(R Z4057 u29 29),Z513,Z513⟩,(R u82 Z1322 82),(R Z2194 u59 59),Z3488⟩,⟨⟨Z652,(R Z4158 u117 117),Z652,Z652⟩,(R u62 (R u32 Z1516 32) 62),(R u112 Z2368 112),Z3724⟩,⟨Z925,(R u98 Z1827 98),Z2694,(R Z3902 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3926,(R u65 Z24 65),(R u65 Z24 65)⟩,Z969,Z1893,Z2769⟩,⟨⟨Z318,Z4003,Z318,Z318⟩,(R u32 Z1187 32),Z2077,(R Z3123 u128 128)⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,(R Z1388 u95 95),Z2252,Z3564⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2551 18) 34),Z3801⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1229 u96 96),Z2114,Z3319⟩,⟨⟨Z564,Z4116,Z564,Z564⟩,(R u32 Z1412 32),Z2276,Z3633⟩,⟨(R u112 (R u80 Z816 80) 112),Z1751,(R (R Z2620 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3963,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u125 Z2957 125)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1285,(R u98 Z2160 98),Z3437⟩,⟨⟨Z620,(R Z4143 u117 117),Z620,Z620⟩,(R u125 Z1480 125),Z2329,Z3690⟩,⟨(R u82 Z902 82),Z1791,Z2670,Z3882⟩⟩,⟨⟨⟨Z282,Z3982,Z282,Z282⟩,Z1130,(R u112 Z2045 112),(R Z3017 u126 126)⟩,⟨⟨Z518,(R Z4061 u29 29),Z518,Z518⟩,(R u82 Z1329 82),Z2200,Z3495⟩,⟨⟨Z657,Z4163,Z657,Z657⟩,(R (R Z1550 u96 96) u126 126),(R u63 Z2396 63),Z3741⟩,⟨Z936,(R u98 Z1837 98),Z2699,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),Z1905,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z353,(R Z4007 u117 117),Z353,Z353⟩,(R u32 Z1196 32),Z2088,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2256 112),Z3578⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,Z1959,Z2920⟩,⟨⟨(R u1 Z424 1),Z4027,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,(R u34 Z2119 34),Z3325⟩,⟨⟨(R Z586 u16 16),Z4120,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1423,(R Z2297 u61 61),Z3641⟩,⟨Z830,Z1764,(R Z2643 u119 119),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3968,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2018,Z2968⟩,⟨⟨Z489,Z4046,Z489,Z489⟩,(R u18 Z1293 18),Z2174,Z3451⟩,⟨⟨Z631,Z4147,Z631,Z631⟩,(R u125 Z1492 125),(R u62 Z2339 62),Z3704⟩,⟨(R u82 Z909 82),Z1796,Z2679,Z3886⟩⟩,⟨⟨⟨Z303,(R Z3986 u29 29),Z303,Z303⟩,(R (R Z1151 u31 31) u55 55),(R u112 Z2052 112),Z3091⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3517⟩,⟨Z663,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u63 Z2402 63),Z3773⟩,⟨Z948,Z1852,(R (R Z2721 u55 55) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3935 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z986 18),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4011,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1202 32),Z2094,(R u62 Z3197 62)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R u32 Z1399 32),(R u112 Z2261 112),Z3614⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1735 98),Z2594,Z3829⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,Z1052,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4031,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1262,(R u34 Z2137 34),Z3335⟩,⟨⟨(R u80 Z597 80),Z4126,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1430,Z2307,Z3651⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,Z2652,Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3973,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R Z2032 u48 48),(R u62 Z2977 62)⟩,⟨⟨(R Z507 u66 66),(R Z4052 u29 29),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1305 18),Z2181,Z3463⟩,⟨⟨Z646,(R Z4153 u117 117),Z646,Z646⟩,(R u32 Z1512 32),(R u112 Z2357 112),Z3718⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2690,Z3898⟩⟩,⟨⟨⟨Z307,Z3992,Z307,Z307⟩,Z1156,Z2056,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z530,Z4084,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3528⟩,⟨Z670,Z1659,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3787⟩,⟨Z952,Z1867,Z2753,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,Z964,Z1880,(R u62 Z2762 62)⟩,⟨⟨Z315,Z3997,Z315,Z315⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2067,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z542,Z4092,Z542,Z542⟩,Z1370,Z2239,Z3553⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1689 65) 98),(R Z2537 u117 117),Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3941,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z2904⟩,⟨⟨(R Z402 u71 71),(R Z4018 u29 29),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1218,Z2106,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z561,Z4111,Z561,Z561⟩,(R u32 Z1406 32),(R u112 Z2268 112),Z3619⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨Z194,Z3959,Z194,Z194⟩,(R Z1074 u117 117),(R (R Z2006 u71 71) u111 111),(R u125 Z2945 125)⟩,⟨⟨(R u65 Z450 65),Z4038,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1274,(R u98 Z2152 98),Z3395⟩,⟨⟨Z615,Z4131,Z615,Z615⟩,(R Z1443 u96 96),(R u125 Z2321 125),Z3684⟩,⟨(R u18 Z890 18),Z1781,Z2664,Z3879⟩⟩,⟨⟨⟨Z276,Z3978,Z276,Z276⟩,(R u82 Z1120 82),(R u112 Z2042 112),Z3007⟩,⟨⟨Z515,(R Z4058 u29 29),Z515,Z515⟩,(R u82 Z1323 82),(R Z2195 u59 59),Z3489⟩,⟨⟨Z653,(R Z4159 u117 117),Z653,Z653⟩,Z1532,(R u112 Z2370 112),Z3733⟩,⟨Z926,(R u98 Z1828 98),Z2695,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R Z1899 u117 117),Z2776⟩,⟨⟨Z319,Z4004,Z319,Z319⟩,(R u32 Z1190 32),Z2080,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3572⟩,⟨Z735,(R u34 Z1714 34),(R u34 (R u18 Z2557 18) 34),Z3803⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3945 u29 29),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4023,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1230 u96 96),Z2115,Z3321⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,(R u32 Z1413 32),Z2283,Z3635⟩,⟨(R u112 (R u80 Z818 80) 112),Z1752,Z2630,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3964,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),Z2011,(R Z2962 u123 123)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,Z1286,(R u98 Z2163 98),Z3439⟩,⟨⟨Z622,(R Z4144 u117 117),Z622,Z622⟩,(R u125 Z1482 125),(R u62 Z2335 62),Z3691⟩,⟨(R u82 Z903 82),Z1792,Z2671,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3983,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1132,(R u112 Z2046 112),Z3071⟩,⟨⟨Z519,(R Z4062 u29 29),Z519,Z519⟩,(R u82 Z1332 82),Z2205,Z3496⟩,⟨⟨Z658,Z4165,Z658,Z658⟩,(R (R Z1552 u96 96) u126 126),(R u63 Z2398 63),Z3756⟩,⟨Z937,(R u98 Z1839 98),Z2706,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u34 Z1906 34),Z2859⟩,⟨⟨Z357,(R Z4008 u117 117),Z357,Z357⟩,(R u32 Z1197 32),Z2089,(R u62 Z3194 62)⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,Z1394,Z2257,Z3579⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1730 98),(R u98 (R u82 Z2583 82) 98),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1044 u29 29),Z1969,Z2922⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1251,(R u34 Z2122 34),Z3327⟩,⟨⟨(R Z588 u16 16),Z4121,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1424,(R Z2299 u61 61),Z3642⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R (R Z2645 u119 119) u123 123),Z3862⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3969,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2021,Z2969⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,(R u18 Z1297 18),Z2175,Z3452⟩,⟨⟨Z633,Z4148,Z633,Z633⟩,(R u125 Z1493 125),(R u62 Z2348 62),Z3706⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2680,Z3895⟩⟩,⟨⟨⟨Z304,Z3989,Z304,Z304⟩,(R (R Z1153 u31 31) u55 55),Z2053,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z524,Z4081,Z524,Z524⟩,Z1343,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z664,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u112 (R u80 Z2474 80) 112),Z3774⟩,⟨Z949,Z1854,(R (R Z2722 u55 55) u61 61),(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3936,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4012,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1211,Z2096,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u32 Z1400 32),(R u112 Z2262 112),Z3615⟩,⟨(R u80 Z804 80),(R u98 Z1736 98),Z2597,Z3830⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,Z1057,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,Z2140,Z3337⟩,⟨⟨(R u80 Z598 80),Z4127,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1436,(R u125 Z2308 125),Z3665⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2653,Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3974,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),(R Z2033 u48 48),(R u62 Z2978 62)⟩,⟨⟨(R Z509 u66 66),(R Z4053 u29 29),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),Z2183,Z3464⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,(R u62 (R u32 Z1513 32) 62),(R u112 Z2359 112),Z3719⟩,⟨Z917,(R u34 Z1813 34),Z2691,Z3899⟩⟩,⟨⟨⟨Z308,Z3993,Z308,Z308⟩,(R (R Z1176 u71 71) u95 95),(R u112 Z2057 112),Z3111⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),Z2227,Z3536⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2488,Z3789⟩,⟨Z960,Z1868,(R u62 Z2755 62),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z966,Z1882,(R u62 Z2767 62)⟩,⟨⟨Z316,Z3998,Z316,Z316⟩,Z1182,Z2070,(R Z3121 u123 123)⟩,⟨⟨Z543,(R Z4093 u117 117),Z543,Z543⟩,Z1375,Z2243,Z3559⟩,⟨(R Z697 u16 16),(R u98 (R u65 Z1692 65) 98),(R Z2539 u117 117),Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3942,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1224,Z2111,Z3317⟩,⟨⟨Z562,Z4112,Z562,Z562⟩,(R u32 Z1407 32),Z2269,Z3620⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 (R Z1745 u66 66) 98),(R (R Z2616 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3961,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1076,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2948⟩,⟨⟨(R u65 Z452 65),Z4039,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1277,(R u98 Z2154 98),Z3432⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R Z1445 u96 96),(R u125 Z2322 125),Z3686⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,Z2665,Z3880⟩⟩,⟨⟨⟨Z277,Z3979,Z277,Z277⟩,(R u82 Z1121 82),Z2043,(R Z3012 u126 126)⟩,⟨⟨Z516,(R Z4059 u29 29),Z516,Z516⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3491⟩,⟨⟨Z654,(R Z4160 u117 117),Z654,Z654⟩,Z1534,(R Z2380 u126 126),Z3735⟩,⟨Z934,(R u98 Z1829 98),Z2696,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R Z1901 u117 117),Z2795⟩,⟨⟨Z320,Z4005,Z320,Z320⟩,(R u32 Z1191 32),Z2083,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2254 112),Z3575⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1234 u96 96),Z2116,Z3323⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,Z1414,Z2285,Z3637⟩,⟨(R u112 (R u80 Z821 80) 112),Z1754,(R (R Z2641 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3965 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),Z2014,Z2965⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,Z1288,Z2170,Z3445⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,Z1490,Z2336,Z3697⟩,⟨(R u82 Z906 82),Z1794,Z2673,Z3884⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3984,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1135,Z2047,Z3085⟩,⟨⟨Z520,(R Z4063 u29 29),Z520,Z520⟩,(R u82 Z1334 82),Z2211,Z3498⟩,⟨Z659,(R u32 Z1617 32),(R u63 Z2399 63),Z3763⟩,⟨Z938,(R u98 Z1840 98),Z2710,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3933,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2872⟩,⟨⟨Z363,Z4009,Z363,Z363⟩,(R u32 Z1199 32),Z2091,(R u62 Z3195 62)⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,(R u32 Z1395 32),Z2258,Z3582⟩,⟨(R Z750 u31 31),(R u98 Z1731 98),(R u98 (R u82 Z2586 82) 98),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1048 u29 29),Z1971,Z2932⟩,⟨⟨(R u65 Z434 65),(R Z4029 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1256 u29 29),(R u34 Z2128 34),Z3328⟩,⟨⟨(R Z590 u16 16),Z4122,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1428,(R Z2300 u61 61),Z3644⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,(R (R Z2646 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3970,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1100,Z2027,(R u62 Z2971 62)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R u18 Z1299 18),Z2177,Z3460⟩,⟨⟨(R Z639 u29 29),Z4149,(R Z639 u29 29),(R Z639 u29 29)⟩,(R Z1494 u95 95),(R u62 Z2349 62),Z3708⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),Z2681,Z3896⟩⟩,⟨⟨⟨Z305,Z3990,Z305,Z305⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2054 112),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,Z1344,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z666,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u112 (R u80 Z2476 80) 112),Z3784⟩,⟨Z950,Z1860,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u82 Z998 82),(R u34 Z1924 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4013,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1212,Z2100,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,(R u32 Z1401 32),Z2265,Z3616⟩,⟨(R u80 Z805 80),(R u98 Z1737 98),Z2598,Z3832⟩⟩,⟨⟨⟨Z172,(R Z3956 u117 117),Z172,Z172⟩,Z1063,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4034 u29 29),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,(R u98 Z2145 98),Z3339⟩,⟨⟨(R u80 Z604 80),(R Z4128 u117 117),(R u80 Z604 80),(R u80 Z604 80)⟩,Z1440,Z2309,Z3666⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2654,Z3874⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3975,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1113 82),(R u112 Z2039 112),Z2989⟩,⟨⟨(R Z510 u66 66),(R Z4054 u29 29),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1311,(R Z2191 u59 59),Z3465⟩,⟨⟨Z650,Z4155,Z650,Z650⟩,(R u32 Z1514 32),Z2362,Z3721⟩,⟨Z922,(R u34 Z1815 34),Z2692,Z3900⟩⟩,⟨⟨⟨Z309,Z3994,Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),Z2060,Z3117⟩,⟨⟨Z532,Z4089,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3540⟩,⟨Z679,(R u34 (R u1 Z1666 1) 34),Z2499,Z3791⟩,⟨Z961,Z1872,Z2756,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3924 u29 29),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,Z1887,(R u62 Z2768 62)⟩,⟨⟨Z317,Z4002,Z317,Z317⟩,(R u32 Z1184 32),Z2076,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z544,(R Z4094 u117 117),Z544,Z544⟩,Z1381,(R u112 Z2250 112),Z3560⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),Z2541,Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4021,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2112,Z3318⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,(R u32 Z1411 32),Z2273,Z3632⟩,⟨(R u80 Z814 80),Z1746,(R (R Z2619 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3962,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,Z1282,(R u98 Z2157 98),Z3434⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,(R Z1446 u96 96),(R Z2324 u111 111),Z3688⟩,⟨(R u82 Z901 82),Z1790,Z2666,Z3881⟩⟩,⟨⟨⟨Z281,Z3981,Z281,Z281⟩,Z1129,Z2044,(R Z3016 u126 126)⟩,⟨⟨Z517,(R (R Z4060 u29 29) u117 117),Z517,Z517⟩,(R u82 Z1328 82),Z2198,Z3493⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,(R (R Z1549 u96 96) u126 126),(R u63 Z2394 63),Z3739⟩,⟨Z935,(R u98 Z1836 98),Z2697,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3929,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z974 18),(R Z1903 u117 117),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z323,Z4006,Z323,Z323⟩,Z1192,Z2086,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2255 112),Z3577⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1723 34),(R u34 (R u18 Z2561 18) 34),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,Z1958,Z2912⟩,⟨⟨(R u1 Z423 1),Z4026,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,Z2117,Z3324⟩,⟨⟨Z580,(R Z4119 u117 117),Z580,Z580⟩,Z1418,Z2294,Z3639⟩,⟨(R (R u80 Z824 80) u96 96),Z1763,(R (R Z2642 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3967,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2017,(R u62 Z2966 62)⟩,⟨⟨Z488,(R Z4045 u117 117),Z488,Z488⟩,(R u18 Z1290 18),Z2171,Z3447⟩,⟨⟨Z627,Z4146,Z627,Z627⟩,(R u125 Z1491 125),(R u62 Z2337 62),Z3703⟩,⟨(R u82 Z907 82),Z1795,Z2678,Z3885⟩⟩,⟨⟨⟨Z302,(R Z3985 u29 29),Z302,Z302⟩,Z1141,(R u112 Z2051 112),Z3087⟩,⟨⟨Z521,Z4079,Z521,Z521⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3503⟩,⟨Z660,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 Z2401 63),Z3765⟩,⟨Z941,(R u98 Z1841 98),Z2719,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),(R u34 Z1916 34),Z2875⟩,⟨⟨Z366,Z4010,Z366,Z366⟩,(R u32 Z1200 32),Z2093,(R u62 Z3196 62)⟩,⟨⟨Z555,Z4104,Z555,Z555⟩,Z1398,Z2259,Z3613⟩,⟨(R u80 Z751 80),(R u98 Z1732 98),(R u98 (R u82 Z2587 82) 98),Z3828⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,Z1051,(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1260 u29 29),(R u34 Z2134 34),Z3333⟩,⟨⟨(R Z591 u16 16),Z4125,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1429,(R Z2302 u61 61),Z3649⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,Z2647,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3971,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2030,(R u62 Z2972 62)⟩,⟨⟨Z504,(R Z4051 u29 29),Z504,Z504⟩,(R u18 Z1303 18),Z2179,Z3462⟩,⟨⟨(R Z643 u29 29),Z4150,(R Z643 u29 29),(R Z643 u29 29)⟩,Z1500,(R u112 Z2356 112),Z3716⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),Z2682,Z3897⟩⟩,⟨⟨⟨Z306,Z3991,Z306,Z306⟩,(R (R Z1155 u31 31) u55 55),(R u112 Z2055 112),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z529,Z4083,Z529,Z529⟩,Z1349,Z2223,Z3525⟩,⟨Z669,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u112 (R u80 Z2479 80) 112),Z3786⟩,⟨Z951,Z1866,(R (R Z2726 u55 55) u61 61),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3938,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z999 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z395,Z4014,Z395,Z395⟩,Z1214,Z2102,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z559,(R Z4109 u117 117),Z559,Z559⟩,Z1403,(R u112 Z2266 112),Z3617⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1739 98),Z2604,Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3957,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1071 u117 117),Z1985,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,(R u98 Z2148 98),Z3341⟩,⟨⟨(R u80 Z609 80),Z4129,(R u80 Z609 80),(R u80 Z609 80)⟩,(R Z1441 u96 96),(R u125 Z2310 125),Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2655,Z3875⟩⟩,⟨⟨⟨Z261,(R Z3976 u117 117),Z261,Z261⟩,(R u82 Z1114 82),Z2040,Z2994⟩,⟨⟨Z512,(R Z4055 u29 29),Z512,Z512⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3467⟩,⟨⟨Z651,Z4156,Z651,Z651⟩,(R u62 (R u32 Z1515 32) 62),Z2364,Z3722⟩,⟨Z924,(R u98 Z1826 98),Z2693,Z3901⟩⟩,⟨⟨⟨Z310,Z3995,Z310,Z310⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z539,Z4090,Z539,Z539⟩,(R (R Z1367 u31 31) u59 59),Z2232,Z3542⟩,⟨Z689,(R u34 (R u1 Z1668 1) 34),Z2511,Z3792⟩,⟨Z962,Z1874,Z2757,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
